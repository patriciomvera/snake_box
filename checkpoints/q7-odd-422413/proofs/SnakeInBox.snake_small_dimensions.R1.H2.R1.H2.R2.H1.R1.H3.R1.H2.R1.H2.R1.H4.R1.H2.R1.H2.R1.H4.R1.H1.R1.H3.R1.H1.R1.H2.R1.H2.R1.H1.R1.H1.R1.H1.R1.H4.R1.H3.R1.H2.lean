import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2577747 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14362132566) (lf 90119) (lf 90119)) (lf 96218744414351) (lf 1540279456911474710) (lf 3195173)) (node (lf 46731190542357) (lf 12282290327) (lf 105181121531399715324264476) (lf 3490145)) (node (lf 120409073885339) (lf 139100906021045) (lf 15235375275) (lf 10469531676)) (node (lf 1466531) (lf 14698520779) (lf 2040023) (lf 131953073193006))) (node (node (node (lf 4765048839) (lf 131956428636256) (lf 4765048839) (lf 4765048839)) (lf 1466419) (lf 66526426882073) (lf 3359031)) (node (lf 47832447000599) (lf 101717107974297) (lf 139103053652125) (lf 3482023)) (node (lf 10478164998020038606868) (lf 175926223011896) (lf 9298240007367613317292) (lf 105563719991326)) (node (lf 56628540153895) (lf 13624729743) (lf 16712016089) (lf 136351656640566))) (node (node (node (lf 11476787339) (lf 16912449638) (lf 11476787339) (lf 11476787339)) (lf 6863008549520194945170) (lf 136904298930377) (lf 3522881)) (node (lf 118208171532423) (lf 1414163272303001626) (lf 13060754226330580041762) (lf 3219847)) (node (lf 157232243359766) (lf 581699) (lf 64329148424243) (lf 12482723875)) (node (lf 12416589993) (lf 120410819158163) (lf 139104597410012) (lf 13087801408))) (node (node (lf 3422724115) (lf 16443187381) (lf 120960977617098) (lf 3408215)) (node (lf 50029859676187) (lf 35738222026781) (lf 6913024071) (lf 13087473688)) (node (lf 106113677910169) (lf 1876181) (lf 68727597867093) (lf 16241279011)) (node (lf 7315234859) (lf 7852466261) (lf 3211529) (lf 15033983072)))) (node (node (node (node (lf 1335431) (lf 138552827412566) (lf 1335431) (lf 1335431)) (lf 96768768655502) (lf 119311441748119) (lf 3326245)) (node (lf 99516071190675) (lf 66524279136309) (lf 123709890977949) (lf 3195235)) (node (lf 120407194820747) (lf 106115557138589) (lf 129757540335786) (lf 123155772080156)) (node (lf 1384611) (lf 14698504331) (lf 1761463) (lf 102266795671606))) (node (node (node (lf 11208417415) (lf 835685) (lf 11208417415) (lf 11208417415)) (lf 63225878470707) (lf 12691900403601495457816) (lf 3522871)) (node (lf 47832447049751) (lf 101717107875993) (lf 9298167940976811278492) (lf 3506547)) (node (lf 103914386186389) (lf 21475369016) (lf 201218144911406) (lf 119857371365406)) (node (lf 88859811084653856798556166) (lf 13557612686) (lf 1121530463204868280) (lf 13087752250))) (node (node (node (lf 13624500363) (lf 136355683172466) (lf 13624500363) (lf 13624500363)) (lf 4094074931) (lf 9150593986187843240136) (lf 3227973)) (node (lf 7896026205551422750854) (lf 103916399648923) (lf 893029) (lf 3441021)) (node (lf 157232243359766) (lf 1630403) (lf 1666395090623021106) (lf 1335363)) (node (lf 1400875) (lf 133605361344659) (lf 3162371) (lf 12885729344))) (node (node (lf 5570453523) (lf 1499191) (lf 1810525) (lf 3211609)) (node (lf 32437673615371) (lf 33539064438813) (lf 66527500754985) (lf 15369175064)) (node (lf 123705863938201) (lf 1468229558381068294) (lf 112434676557187076642734132) (lf 16912769148)) (node (lf 15906218155) (lf 16443416787) (lf 3424537) (lf 16107044931)))) (node (node (node (node (lf 1597579) (lf 14630568026) (lf 1597579) (lf 1597579)) (lf 106114751783081) (lf 14430134423) (lf 3309867)) (node (lf 117108525703317) (lf 66524279136297) (lf 121510733389981) (lf 3211625)) (node (lf 6862900449933387776138) (lf 139101174472861) (lf 16980517101) (lf 133051376877596)) (node (lf 1482921) (lf 893005) (lf 1693419988130267224) (lf 117659958689846))) (node (node (node (lf 145138219417606) (lf 16241279077) (lf 145138219417606) (lf 145138219417606)) (lf 100617462112403) (lf 123709622509769) (lf 3440955)) (node (lf 87421443301511) (lf 106115288604825) (lf 6510321753) (lf 3252619)) (node (lf 6936696433977169445004) (lf 106115557105825) (lf 925801) (lf 10604036126)) (node (lf 100617059360903) (lf 50033618231379) (lf 1711436585663037532) (lf 12483076154))) (node (node (lf 11745222795) (lf 7852236853) (lf 1558296054712647754) (lf 3162439)) (node (lf 828750302635278484) (lf 103366643826858) (lf 1941733) (lf 85772107743256)) (node (lf 720663361889681550) (lf 1459221260487196738) (lf 16309313747) (lf 14630469667)) (node (lf 11745468587) (lf 8929206032956583854226) (lf 3293443) (lf 133053792796736))) (node (node (lf 14161191059) (lf 1396146674501828646) (lf 53332555816989) (lf 3440987)) (node (lf 50031738707979) (lf 35738221912093) (lf 132506789159081) (lf 136349643374616)) (node (lf 1008894837821505688) (lf 963880284776317062) (lf 139104933028053) (lf 11677491246)) (node (lf 12684992653) (lf 14564368533) (lf 3522845) (lf 16643981379)))) (node (node (node (node (lf 1105927) (lf 138553095848026) (lf 1105927) (lf 1105927)) (lf 132504104607913) (lf 53332287348821) (lf 3162419)) (node (lf 1237015) (lf 66524816023577) (lf 139103322218701) (lf 3309933)) (node (lf 8043618171440365453450) (lf 9298023808194401697964) (lf 16980484269) (lf 10940039198)) (node (lf 1876149) (lf 13758980237) (lf 1693419987324829752) (lf 15369420854))) (node (node (node (lf 9597722763) (lf 16913309820) (lf 9597722763) (lf 9597722763)) (lf 102816619585683) (lf 119311441666201) (lf 3375425)) (node (lf 118207768879239) (lf 9150418326558640242840) (lf 123709823844512) (lf 3449251)) (node (lf 8117414155484147122316) (lf 106115490054304) (lf 16175169712) (lf 138549069316126)) (node (lf 860201) (lf 102157552558725185994768402) (lf 139104664527069) (lf 133053390143546))) (node (node (lf 11745353871) (lf 12148170901) (lf 121510733439179) (lf 3342667)) (node (lf 972878685320454294) (lf 102816283967642) (lf 57731273482279) (lf 100065759117336)) (node (lf 87421510402190) (lf 1745097) (lf 68727597867123) (lf 835619)) (node (lf 11745452171) (lf 6241820755) (lf 3482023) (lf 14362894422))) (node (node (lf 12013756563) (lf 101717107957911) (lf 68725987057749) (lf 3318163)) (node (lf 102814874558611) (lf 106115557187757) (lf 1117020815994978472) (lf 95667980976156)) (node (lf 417827) (lf 1663051) (lf 9150688575524852891828) (lf 123156980039726)) (node (lf 166029410254886) (lf 9003002018649834406036) (lf 3473695) (lf 119861129461846))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131955757547606) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96768768688294) (lf 1540279456911376406) (lf 3227941)) (node (lf 10182981059645284720658) (lf 828762948696850582) (lf 123709890978005) (lf 3514795)) (node (lf 102815008776339) (lf 103916399599773) (lf 15839543498) (lf 13087506460)) (node (lf 1859747) (lf 1794251) (lf 2039991) (lf 133052584837166))) (node (node (node (lf 10134610055) (lf 133055940280416) (lf 10134610055) (lf 10134610055)) (lf 63225610018867) (lf 66526963769429) (lf 3408183)) (node (lf 30238650327059) (lf 106115288719529) (lf 9298167940976811344076) (lf 3359091)) (node (lf 1279072875734867994) (lf 175926223011896) (lf 925799) (lf 10603749406)) (node (lf 30239724199943) (lf 1654982) (lf 16712016057) (lf 138550679928886))) (node (node (node (lf 13624270987) (lf 133057014022256) (lf 13624270987) (lf 13624270987)) (lf 8929043885775664726162) (lf 123709622395033) (lf 3547567)) (node (lf 118209782210711) (lf 1414163272302936090) (lf 1089996469384528034) (lf 3375485)) (node (lf 157232243359766) (lf 614467) (lf 1666395641519816786) (lf 12483584058)) (node (lf 15637815465) (lf 133604958691475) (lf 139104597409980) (lf 117660629778496))) (node (node (lf 1812127763) (lf 12685058197) (lf 120960977617050) (lf 3424599)) (node (lf 50031738724379) (lf 68723839311931) (lf 6912794663) (lf 117657945423896)) (node (lf 123705863954585) (lf 1026937276964864194) (lf 68727597867061) (lf 16241680498)) (node (lf 7315365933) (lf 7852433429) (lf 3178773) (lf 1876163)))) (node (node (node (node (lf 1597575) (lf 123159932829786) (lf 1597575) (lf 1597575)) (lf 96218677297294) (lf 14564384967) (lf 3162407)) (node (lf 117108257235091) (lf 35737953558569) (lf 139103053766869) (lf 3309923)) (node (lf 120409073901723) (lf 139101174472885) (lf 15168258218) (lf 15369207836)) (node (lf 1417379) (lf 630859) (lf 136355683942582) (lf 105565330604086))) (node (node (node (lf 13355901063) (lf 1876070) (lf 13355901063) (lf 13355901063)) (lf 92487031301390908245950482) (lf 123709622509781) (lf 3326265)) (node (lf 87421443301523) (lf 106115288703129) (lf 9298154428528259072156) (lf 3539315)) (node (lf 121506572230805) (lf 175926223011896) (lf 1974385) (lf 123155906297886)) (node (lf 100617059377319) (lf 794701) (lf 2072701) (lf 117660227125306))) (node (node (node (lf 112161729912970) (lf 138554706460786) (lf 112161729912970) (lf 112161729912970)) (lf 3557187605) (lf 9150562459341049888920) (lf 3260741)) (node (lf 1253401) (lf 103916399583387) (lf 958565) (lf 3506557)) (node (lf 88521357615255) (lf 1663171) (lf 16443662563) (lf 1597603)) (node (lf 10994466657705893576714) (lf 8929206034056162730178) (lf 3187075) (lf 15369502784))) (node (node (lf 10134659219) (lf 31339772796967) (lf 53332555817045) (lf 3293529)) (node (lf 50029859659787) (lf 68723570860077) (lf 13282160193960349040680) (lf 10201382936)) (node (lf 123708011454621) (lf 14430052551) (lf 139104933028083) (lf 100067235512366)) (node (lf 12685025453) (lf 14295916693) (lf 3522841) (lf 16107724912)))) (node (node (node (node (lf 1335443) (lf 131956025983066) (lf 1335443) (lf 1335443)) (lf 132503030849705) (lf 14430036119) (lf 3326251)) (node (lf 117110136316053) (lf 66524279136281) (lf 139103053766813) (lf 3309929)) (node (lf 8043492070650799079562) (lf 139100905971869) (lf 16175177933) (lf 136349911810076)) (node (lf 1876137) (lf 7315628109) (lf 1693419988130267192) (lf 119858981978166))) (node (node (node (lf 2885902347) (lf 16242221170) (lf 2885902347) (lf 2885902347)) (lf 102816485367955) (lf 136904298930391) (lf 3506491)) (node (lf 100615985504407) (lf 136902151184553) (lf 193520556802136) (lf 3375481)) (node (lf 8117288054694580748428) (lf 106115288670369) (lf 132507057856689) (lf 131951999451166)) (node (lf 783718705347707014) (lf 63228026200147) (lf 1711436585663037500) (lf 15369453626))) (node (node (lf 96217938911367) (lf 7852171285) (lf 1558296054712647706) (lf 3293511)) (node (lf 972865490711134356) (lf 103366643826842) (lf 2007269) (lf 86871619387416)) (node (lf 87971601793174) (lf 1646787) (lf 16309313715) (lf 14631067738)) (node (lf 12550774955) (lf 8929206034056095482002) (lf 3326211) (lf 136352327729216))) (node (node (lf 10403111059) (lf 1396146674501828630) (lf 68725718605909) (lf 3490139)) (node (lf 87421711769747) (lf 68723839311917) (lf 136904835670185) (lf 138548666662936)) (node (lf 1008911880453062808) (lf 14564270279) (lf 139104933028021) (lf 13087653934)) (node (lf 15906349229) (lf 16443482325) (lf 3359007) (lf 16644595832)))) (node (node (node (node (lf 319495) (lf 15033213024) (lf 319495) (lf 319495)) (lf 864788446912544936) (lf 48934106603545) (lf 3195187)) (node (lf 30238247673875) (lf 66524279021593) (lf 123709890863261) (lf 3342701)) (node (lf 8043618172539877081226) (lf 9298010295745849426076) (lf 139104396091597) (lf 95668115193886)) (node (lf 1026919682631073954) (lf 15906611405) (lf 16712114409) (lf 12214648886))) (node (node (node (lf 10403029131) (lf 16107044966) (lf 10403029131) (lf 10403029131)) (lf 133603213631667) (lf 136904298930389) (lf 3408193)) (node (lf 100615985488019) (lf 1531963) (lf 15101296800) (lf 3506553)) (node (lf 8117414157133615890572) (lf 106115489988768) (lf 16175136944) (lf 11677319203)) (node (lf 11879653543) (lf 102158438002440724053245970) (lf 139104664527037) (lf 136351925076026))) (node (node (lf 783713206178758790) (lf 16443154611) (lf 121510733439131) (lf 3162451)) (node (lf 972878685320454292) (lf 1548349) (lf 7047274567) (lf 102264782405656)) (node (lf 88521357631641) (lf 1876169) (lf 66528306159701) (lf 1335398)) (node (lf 12550758539) (lf 7852433491) (lf 3514795) (lf 14630469699))) (node (node (lf 14161240211) (lf 12416639155) (lf 68725987057741) (lf 3375457)) (node (lf 120407060603027) (lf 106115557187741) (lf 15906660555) (lf 100066027552796)) (node (lf 811043) (lf 1486229663507824650) (lf 9298262528114529304756) (lf 11677769774)) (node (lf 97318524510375) (lf 1761367) (lf 3490079) (lf 123159664394326))))) (node (node (node (node (node (lf 1138823) (lf 133055269191766) (lf 1138823) (lf 1138823)) (lf 792729753094504590) (lf 1540278906820018198) (lf 3260709)) (node (lf 10182981059645553156114) (lf 1515577) (lf 123709890977997) (lf 3539297)) (node (lf 120407194820755) (lf 139100906021037) (lf 15839543466) (lf 117658213859356)) (node (lf 368681) (lf 14698504331) (lf 1990871) (lf 136351119769646))) (node (node (node (lf 11208351879) (lf 136354475212896) (lf 11208351879) (lf 11208351879)) (lf 63225878454323) (lf 66526426865689) (lf 3424567)) (node (lf 47832446984211) (lf 106115288719513) (lf 8265136760400524181660) (lf 3391859)) (node (lf 103914654638235) (lf 175926223011896) (lf 925743) (lf 13087522846)) (node (lf 56628540203047) (lf 1654926) (lf 136905641238745) (lf 105565599039546))) (node (node (node (lf 11476885643) (lf 136355548954736) (lf 11476885643) (lf 11476885643)) (lf 8929061900174174208146) (lf 136904298930329) (lf 3178821)) (node (lf 7895918115861830975622) (lf 1414162721943142426) (lf 827491) (lf 3391869)) (node (lf 19193389082) (lf 680003) (lf 1666395641519816754) (lf 12885426211)) (node (lf 15637881001) (lf 133605361377491) (lf 139104597278908) (lf 119859653066816))) (node (node (lf 3422773267) (lf 16443220149) (lf 120960977551514) (lf 3490135)) (node (lf 32437673615379) (lf 33539064504349) (lf 1908841) (lf 119856968712216)) (node (lf 123708011454623) (lf 1630279) (lf 112434528969722038816768052) (lf 16644333688)) (node (lf 11879686315) (lf 14564368595) (lf 3277077) (lf 835651)))) (node (node (node (node (lf 1204363) (lf 14630559834) (lf 1204363) (lf 1204363)) (lf 106114751783085) (lf 14430134471) (lf 3326247)) (node (lf 99516339626131) (lf 35737953558553) (lf 121510733455517) (lf 3342691)) (node (lf 120409073868947) (lf 106115557073053) (lf 1941613) (lf 10469818396)) (node (lf 1482915) (lf 6241755211) (lf 2039929) (lf 12214362166))) (node (node (node (lf 13356032135) (lf 16107044965) (lf 13356032135) (lf 13356032135)) (lf 92487031319405306755432466) (lf 136903762043093) (lf 3359035)) (node (lf 100615582834835) (lf 136902151184565) (lf 9298167940976408625308) (lf 3309941)) (node (lf 121508719763613) (lf 106115557171377) (lf 7584194665) (lf 10604027934)) (node (lf 96218610196615) (lf 925793) (lf 68727329366077) (lf 119859250413626))) (node (node (node (lf 96217938911371) (lf 138555109113976) (lf 96217938911371) (lf 96217938911371)) (lf 7852171315) (lf 9150593986187843141784) (lf 3293509)) (node (lf 48932092846103) (lf 102816351084699) (lf 1876195) (lf 3539325)) (node (lf 88521357615247) (lf 1728707) (lf 16443662515) (lf 14362001443)) (node (lf 10994520700901422022666) (lf 8043744303020015894674) (lf 3260675) (lf 12885737536))) (node (node (lf 10403094675) (lf 31339772698647) (lf 53332555817037) (lf 3359067)) (node (lf 50031738740763) (lf 68723570860061) (lf 136905372803273) (lf 131951596797976)) (node (lf 123708011454617) (lf 13490512007) (lf 139104664576213) (lf 102266258800686)) (node (lf 11879686285) (lf 14832836821) (lf 3391773) (lf 16241279043)))) (node (node (node (node (lf 1597587) (lf 133055537627226) (lf 1597587) (lf 1597587)) (lf 132504104607919) (lf 972895731106496662) (lf 3359023)) (node (lf 954862087250813074) (lf 66524816023605) (lf 139103322218709) (lf 3342697)) (node (lf 8043618172539944263826) (lf 139100905906333) (lf 16175177901) (lf 138548935098396)) (node (lf 1482925) (lf 14832738507) (lf 1693419988130136120) (lf 123157516910646))) (node (node (node (lf 5033385995) (lf 16644874360) (lf 5033385995) (lf 5033385995)) (lf 133603213615283) (lf 123709622509721) (lf 3522875)) (node (lf 118208171548823) (lf 136902151184537) (lf 123709890961569) (lf 3408249)) (node (lf 8117414157133615939732) (lf 869298094524989600) (lf 16175169768) (lf 133051511095326)) (node (lf 819747502366670982) (lf 63228026216531) (lf 1711436585662906428) (lf 12483084346))) (node (node (lf 10671480967) (lf 12416622771) (lf 1558296054712582170) (lf 3342663)) (node (lf 7969822190145161576596) (lf 103366643761306) (lf 7047274595) (lf 10939990040)) (node (lf 87971601793166) (lf 1679555) (lf 1099011914909499570) (lf 15033172003)) (node (lf 102816082649227) (lf 1744981) (lf 3350935) (lf 138551351017536))) (node (node (lf 12013723795) (lf 1396146674501730326) (lf 68725718605901) (lf 3539291)) (node (lf 87421711769739) (lf 68723839311901) (lf 1117024664621449384) (lf 86871887822876)) (node (lf 319523) (lf 15638012103) (lf 139104664330421) (lf 117659421818926)) (node (lf 1433647) (lf 14832803989) (lf 3408159) (lf 16912449603)))) (node (node (node (node (lf 581639) (lf 15369764960) (lf 581639) (lf 581639)) (lf 1080961229026328744) (lf 66526963769431) (lf 3277107)) (node (lf 30238650343447) (lf 94300641436780481642561560) (lf 139103322218653) (lf 3211631)) (node (lf 1286173) (lf 9298023808193998979228) (lf 139104396091565) (lf 100066161770526)) (node (lf 1368103) (lf 14832738445) (lf 16712114393) (lf 131953610063926))) (node (node (node (lf 13624254603) (lf 16241279078) (lf 13624254603) (lf 13624254603)) (lf 133602945163411) (lf 123709622493337) (lf 3440961)) (node (lf 118208171532435) (lf 33539064487963) (lf 15101264032) (lf 3539321)) (node (lf 1302559) (lf 106115221553312) (lf 132506990739632) (lf 11678277678)) (node (lf 12416524455) (lf 120410953392339) (lf 139104664395965) (lf 138550948364346))) (node (node (lf 1204243) (lf 12685090997) (lf 121510733373595) (lf 3293523)) (node (lf 1269787) (lf 35738222026805) (lf 7047274535) (lf 105563317338136)) (node (lf 106113677910173) (lf 1745101) (lf 68727329415253) (lf 16107044899)) (node (lf 6862972516324592599178) (lf 5704933397) (lf 3547567) (lf 14631329882))) (node (node (lf 14161436819) (lf 100617327796375) (lf 68725987057693) (lf 3408225)) (node (lf 102814874558603) (lf 139101174472891) (lf 15906660523) (lf 102265050841116)) (node (lf 1368227) (lf 14698520779) (lf 9298276040562678857908) (lf 15369355310)) (node (lf 97318524510351) (lf 1540279456911474758) (lf 3522847) (lf 14362124374))))) (node (node (node (node (node (lf 1204359) (lf 136353804124246) (lf 1204359) (lf 1204359)) (lf 96768768688270) (lf 14564384979) (lf 3309861)) (node (lf 86321931657363) (lf 35737953558581) (lf 139103322218715) (lf 3162467)) (node (lf 102815008776331) (lf 139100906021021) (lf 15839346858) (lf 119857237147676)) (node (lf 10773348927599370633250) (lf 1663115) (lf 1990839) (lf 138550143057966))) (node (node (node (lf 13355835527) (lf 138553498501216) (lf 13355835527) (lf 13355835527)) (lf 32439284424723) (lf 66526963769369) (lf 3506487)) (node (lf 30238650327047) (lf 136902151184567) (lf 9298167940976811344028) (lf 3424627)) (node (lf 121506840682651) (lf 21475369020) (lf 843823) (lf 117658348077086)) (node (lf 56628540137479) (lf 1622158) (lf 136904835801273) (lf 12482797626))) (node (node (node (lf 13624369291) (lf 138554572243056) (lf 13624369291) (lf 13624369291)) (lf 1482805) (lf 136903761928345) (lf 3195205)) (node (lf 7896026202252887867526) (lf 103916399648939) (lf 860261) (lf 3416479)) (node (lf 19193389078) (lf 811075) (lf 1666395641519685682) (lf 12886237248)) (node (lf 1044936280432255142) (lf 120410953375891) (lf 139104060407996) (lf 123158187999296))) (node (node (lf 5570256915) (lf 9002857885867424759956) (lf 120410617757850) (lf 3539287)) (node (lf 50029859659795) (lf 68723570860085) (lf 66528037642343) (lf 123155503644696)) (node (lf 106113677893785) (lf 56630687883271) (lf 112434676543674628493180980) (lf 16912449571)) (node (lf 12684992683) (lf 14832804051) (lf 3375385) (lf 1597542)))) (node (node (node (node (lf 1335435) (lf 15369715802) (lf 1335435) (lf 1335435)) (lf 132503030849709) (lf 118211661586583) (lf 3244331)) (node (lf 99516339658901) (lf 66524816023607) (lf 139103053766861) (lf 3178857)) (node (lf 120409073868939) (lf 139101174472877) (lf 13429734148748914294828) (lf 131951865233436)) (node (lf 1417385) (lf 7315497035) (lf 66528305946681) (lf 13087719478))) (node (node (node (lf 335897) (lf 16108003440) (lf 335897) (lf 335897)) (lf 102816619602099) (lf 119311441764505) (lf 3391803)) (node (lf 118207768879251) (lf 136901614280857) (lf 1843297) (lf 3342709)) (node (lf 121508719730837) (lf 106115557171361) (lf 925805) (lf 15369224222)) (node (lf 100616656707719) (lf 1728595) (lf 68727329235005) (lf 123157785346106))) (node (node (lf 10671480971) (lf 7852204085) (lf 1794139) (lf 3342661)) (node (lf 10330573028832560988180) (lf 846779546229620890) (lf 1908965) (lf 3383707)) (node (lf 88521357582479) (lf 1859779) (lf 134706483716275) (lf 14362632278)) (node (lf 102816082665643) (lf 8929188018558074372242) (lf 3285391) (lf 131954281152576))) (node (node (lf 12013707411) (lf 30239992635415) (lf 68725987057755) (lf 3391835)) (node (lf 50031738707987) (lf 68723839311925) (lf 136905372803241) (lf 133051108442136)) (node (lf 864779649745649816) (lf 14430036103) (lf 139104664576181) (lf 105564793733166)) (node (lf 15906250925) (lf 16443449557) (lf 3490077) (lf 16241942642)))) (node (node (node (node (lf 873787397950750854) (lf 136354072559706) (lf 873787397950750854) (lf 873787397950750854)) (lf 132504104607917) (lf 1777753) (lf 3457327)) (node (lf 954862087519248530) (lf 66524816023593) (lf 123709890928797) (lf 3244397)) (node (lf 8043618172539944263818) (lf 7084401006900703232156) (lf 16980484301) (lf 10603487262)) (node (lf 1876141) (lf 15906480331) (lf 13872496542763149099064) (lf 12214640694))) (node (node (node (lf 5033517067) (lf 16912449637) (lf 5033517067) (lf 5033517067)) (lf 133602810945683) (lf 136903762043081) (lf 3350935)) (node (lf 100615582834823) (lf 136901614182553) (lf 15101296856) (lf 3424633)) (node (lf 8117414157133615939724) (lf 106115490054320) (lf 132506990739632) (lf 136350046027806)) (node (lf 1384489) (lf 50033618214931) (lf 1711436585126035516) (lf 131953878499386))) (node (node (lf 11745222791) (lf 12685058227) (lf 1558295504352788506) (lf 3162443)) (node (lf 972878684850667668) (lf 846779546229620890) (lf 57731273482311) (lf 95667712540696)) (node (lf 87971601760398) (lf 1679561) (lf 2007157) (lf 15033720928)) (node (lf 12550791339) (lf 5973385299) (lf 3449251) (lf 14362001475))) (node (node (lf 14161207443) (lf 1396146124410372118) (lf 68725718605853) (lf 3244381)) (node (lf 102815008792731) (lf 106115557187765) (lf 1080992018976014504) (lf 10940022812)) (node (lf 352291) (lf 15638143177) (lf 9298276040563618513076) (lf 119858445107246)) (node (lf 3154468903) (lf 16443416725) (lf 3440927) (lf 16913031292)))) (node (node (node (node (lf 4764917767) (lf 15033221216) (lf 4764917767) (lf 4764917767)) (lf 1080969475564863656) (lf 53332287348761) (lf 3309875)) (node (lf 47830836387863) (lf 106115288719541) (lf 139103053717661) (lf 3285391)) (node (lf 1279072873654468628) (lf 1581121) (lf 139104127393965) (lf 102265185058846)) (node (lf 30239724216359) (lf 15906480269) (lf 16712114361) (lf 133053121708086))) (node (node (node (lf 10403045515) (lf 16643981414) (lf 10403045515) (lf 10403045515)) (lf 133603213598867) (lf 136903762026649) (lf 3506497)) (node (lf 100615985488007) (lf 1414163272303001642) (lf 123709823844512) (lf 3187075)) (node (lf 157232243359766) (lf 1597507) (lf 1990771) (lf 12215148598)) (node (lf 15637749927) (lf 133605361361107) (lf 139104127525053) (lf 12885450816))) (node (node (lf 1543675923) (lf 12416622741) (lf 120410684874907) (lf 3359063)) (node (lf 32437673631771) (lf 35738222026797) (lf 57731273252903) (lf 10201096216)) (node (lf 123705863954589) (lf 1876173) (lf 68727329415221) (lf 16107462768)) (node (lf 4094009387) (lf 6241853525) (lf 3383707) (lf 15033172035))) (node (node (lf 7748434236364146507923) (lf 12282388631) (lf 105180088500219139439820828) (lf 3440993)) (node (lf 120407060603019) (lf 103916399665309) (lf 15906463915) (lf 105563585773596)) (node (lf 1400995) (lf 1679563) (lf 2040051) (lf 11677777966)) (node (lf 97318524477583) (lf 12617969311018801217558) (lf 3178789) (lf 15369683030))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x213e41d85250efd 0x213c29185270f01 0x214636785f2909f 0x21560a188538c72) (w 0x1baa42bc0410749 0x1b3c31c4859884e 0x2176429832690b7 0x211441084270dd9)) (q (w 0x2186076814290bf 0x1902431c04100b5 0x219619486418bba 0x216641f8859103d) (w 0x17ec19485db0c7d 0x21a635c86b690cf 0xca42c9886b8c7a 0x21be07687ae90db))) (q (q (w 0x185221cc43906c5 0x1ae433f46158d9e 0x1642439c6b710e3 0x3b43da487589ce) (w 0x214433d48779022 0x1aca43dc14710f3 0x1b3c316487d8d9e 0x20ea43fc67b0c5b)) (q (w 0xeb43994881875a 0x175c31e83289107 0x18f2442c5950d6e 0x21f431048878d72) (w 0x22261c1846090fb 0x222e1a5834f0a05 0xe92446c3650745 0x17742fe488f807e)))) (q (q (q (w 0x22460eb820a8bfb 0x224e42283ad1049 0xb4244ac0dd05a9 0x11c438748978476) (w 0x226e1d688999026 0x17e244ec0f302a9 0x2182350c6170d42 0xb84387489f8152)) (q (w 0x228e1b283a69143 0x229638d81d70e3d 0x229e3d783ad0f6d 0x1f3a454c0b102ad) (w 0x3b40a248ab875a 0x60411f8016915b 0x186635f8618915f 0x9c2458c0c302b1))) (q (q (w 0xdd427c48b3851e 0x22de1718322916b 0x90245cc09d028d 0x7a42e148bb84aa) (w 0x18b431c48bd83ce 0xb8c19282bf117f 0x230e0b281569183 0x1f52462c5f7028d)) (q (w 0x231e3e287c7090e 0x12ea464c5110a69 0x1ac432448cb82da 0x140a466c3510cee) (w 0x214c0a348cf8a22 0xaac0cd48d1864e 0x235622184bc91a7 0x235e2f2869f0c95))))) (q (q (q (q (w 0x236636286c70cf9 0x55246dc0b502ad 0x1d3c00b48dd80b2 0x1643b548df8fb2) (w 0x238e2ef86c291c3 0x18fc472c6830d01 0x23a610c833c91cf 0x17ca475c5d70c49)) (q (w 0x1b1c31d48e391c6 0x23be19388ed8d8a 0x23c607d80ff002d 0x19ec479c6cf0cd9) (w 0x23de2ed863291eb 0x17d4317c6c70c5d 0x23de47b867291f3 0x1ea43a188f10f59))) (q (q (w 0x1f743a9801691e3 0x40407c80fd0ea7 0x23cc36148f191e2 0x1da43fb801691f7) (w 0x1f043a3801691fb 0x1d5c3f080168e8f 0x1ea43a180168eaf 0xd4446b80828e87)) (q (w 0x235e0f5831a8107 0x18241a885d50c9d 0xd8c24c84ba91ff 0x240625e8443087a) (w 0x240e24c849506c5 0x171c482c1ef0675 0xac44694907861e 0x10be217843891a7)))) (q (q (q (w 0x185a21cc0590eed 0x13c3ab45d98bb2 0x242602c87788c2f 0x45608b800d0229) (w 0x44600880150221 0x45e1a5834d08c1 0x1652485c6cf0c41 0x242c31c490d90d6)) (q (w 0x189a488c275121f 0x17ec13a89138bb6 0x134426985c0922b 0x246635c8662922f) (w 0x2476201891b8bee 0x1acc48fc6cf0cbd 0x248e47585f69243 0x1cfe3c7873f002d))) (q (q (w 0x249615280b301a1 0xc3c493c20d0675 0x1e4414788069253 0x123c1b1492b8f86) (w 0x1e4420e87a0891f 0x1b1c362492d8f2a 0x176e2ed85fa925f 0x20922fdc85b0cbd)) (q (w 0x24c63ca87c7051e 0x1dd417b82110335 0x7ac3d587ff0e9e 0x24d602781549267) (w 0x1da44694937820e 0x24e617c82fd1072 0x50249dc059040d 0x173c30e493d923a)))))) (q (q (q (q (q (w 0x66a2e7c605045a 0xd42302c7ff0e9e 0x604168474f8c8a 0x134c2e1493f82fe) (w 0x24fc469894189a2 0x20e43b4819a91a7 0xaac15888d30ed3 0x61c2ea860891a7)) (q (w 0x182632f84028bab 0x54a32fc04d02a9 0x250e081893f8156 0xbe419b81e505a1) (w 0x251e17e82d2928b 0xc9a4a4c04505a1 0x13c3a3494b91ce 0x253e0eb8202929b))) (q (q (w 0x41c4a8c04d02b1 0x25560eb850692a7 0xcda4abc05902b1 0x1b1c3374959842a) (w 0x114c4aec66112b7 0x2586491813e92bf 0x258e3c38215108d 0x189631286b91189)) (q (w 0x1641d283950975 0x259610b833a918b 0x4bc04b4967861e 0x16a097c26307ea) (w 0x25a61d383a30086 0xd8a4b5c34906e1 0x12ec1d1834b072a 0x25be48e814692db)))) (q (q (q (w 0x1faa4b8c71b0eea 0x4ba4b9c7e70a46 0x36c06c84b900d6 0x1b40948096825f) (w 0x4bc0a983f104c6 0x5b419c80b3124a 0xed44084129854a 0x1c52492c83d025f)) (q (w 0x1c324bac2e305c2 0x1ee24bbc7b505c2 0x1e1a4bcc71105c2 0x51a4bdc6f905ea) (w 0x1dcc00b486790ce 0x4ac04b497d8e7a 0x81a04bc06d07ea 0x5f40d9412b83aa))) (q (q (w 0x6ac10882088367 0x1cc406f870c92ff 0x8bc16849818f6a 0xddc29d498385ee) (w 0x1dd420e8784930b 0x209c23b880a930f 0x7cc28349898e12 0x65415c498b83ce)) (q (w 0x18e4194498d831e 0x1a9a4c8c5df131f 0x264e31886a78d72 0x14e2351c6cf0d45) (w 0x71429d49958a1a 0x26661b783a6932f 0x266e05a815b02a5 0xe8a4cec1c10435))))) (q (q (q (q (w 0xc924cfc3490696 0x268e2da89a191da 0xdf41d0842f0829 0x26961e380af08ce) (w 0x119a4d3c6c70c45 0x200a206c3a3081a 0x175c36449a9875a 0x210a2ebc6b70b6a)) (q (w 0x20f24d5c8030b0a 0xe9a4d6c8010b0a 0x97416949af8056 0x24bc35a49b184aa) (w 0x26d62c985b11367 0xb024dbc6390649 0x1afc2e449b9917e 0x26f621385949377))) (q (q (w 0x1a924dfc5590e6d 0x143429a46a58d8e 0x270e2ed813e9383 0x20fc4e2c5811001) (w 0x272631c8326938f 0x20124dfc9bf0e71 0x201a4e5c57f0b02 0x27364e588490b0a)) (q (w 0x273e3c885871009 0x273c2c485850f3d 0x172c2e48002939f 0x172e1c283a48b93) (w 0x9dc14982291399 0x8544d449d184ea 0x275610a853a93a7 0x151a4ebc02d074d)))) (q (q (q (w 0x21f42cc49d98ab2 0x22fc19349db84ea 0x277e171832693bb 0x82a4f0c8ef0b69) (w 0xf9c25649e393ae 0x26464c8862093cb 0x5fc10549e784e6 0xa3c37849e982fa)) (q (w 0x22fc19249eb851a 0x27be45f82c293db 0x64410c831b066d 0xa3c3b749f1831e) (w 0x177431a49f38ed6 0x18d628685b68bbb 0x26f24fac5590b69 0x1641d249bd8526))) (q (q (w 0x60c26684c293ef 0x27ee31686c293f3 0x16c24fec05502ad 0x11c28549ff88fa) (w 0xe0c1d44a01808a 0x10361c1840c9407 0x281602080430a15 0x1662503c28f0651)) (q (w 0x14442824a0990e6 0x28362ab85449417 0x283e0ce81c90415 0x1292508c02d0411) (w 0x81a509c5c707e6 0x284c2e14a1583ae 0x155c16d85c49427 0x286628885c0942f))))))) (q (q (q (q (q (q (w 0x1c8250dc3ad0dd9 0x16043c84a1d851e 0xa3c3f94a1f8b06 0x8a42a44a218f82) (w 0x28962bf84c29447 0x123a513c5870985 0xf1c233448b8916 0xdac1d1448f821a)) (q (w 0x28ae48782729453 0x2744b0c96104e5 0x2bc20a4a2d8526 0x1712517c015085e) (w 0x7ac1034a3184b6 0x6ec1034a3383ce 0x6ec01481b4946b 0xb0251bc2070416))) (q (q (w 0x5843714a398452 0x28ee134892b0526 0x17142aa82570481 0xfa41e74a3d8b0e) (w 0x28fe151833687d3 0x210a443c8870649 0xfcc2e34a41875a 0xd2c1a684669487)) (q (w 0x191435f865a948b 0x195e35f86568cb7 0x25f2523c16502a5 0x414524c05500b2) (w 0x55c0a9803f0872 0x22a602a88a88873 0x1712525c4e50b31 0xdd40e34a4d85fa)))) (q (q (q (w 0x293e14987d2838f 0x562528c5c70fa9 0x119a529c0550052 0x12141b14a55878a) (w 0x296617686fe94af 0x118252dc3ed06c5 0x1544a64a5d890a 0x297e0ca821e929b)) (q (w 0x14d429c81c309f1 0x10ac218836294c3 0x29960af84ba94c7 0x19ba533c44106c5) (w 0x120c52b49a7934e 0x29a6363866094af 0x1564535c4210b29 0x29be53184b694db))) (q (q (w 0x2412538c1d90415 0x1641d4490583e6 0x1b8436a801694e7 0xcf412e833a8dab) (w 0x6440ca821d14eb 0x177c36185b694ef 0xc4dd86448bbf 0x9942be464586a2)) (q (w 0x62400b49bb8b7a 0xce40e082b88313 0x59425d4a798676 0xd7422584bc94f7) (w 0x1cc4614a7d86ae 0x8ec16c4a7f82aa 0x2a0617c82d48477 0x170247fc8ff030d))))) (q (q (q (q (w 0xf942304a8387de 0x1fe40718704950b 0x1dac14686d6950f 0x2a2e0e383709513) (w 0x12a24a5c94b0965 0xc9a253c4a706ba 0x58c4a144a99372 0x2a361c183a29373)) (q (w 0x1dbc3c289f313cd 0x17143c349e78ed6 0x173e2e78186951f 0x50a548c8790965) (w 0x1b1c2fa4a93813e 0x2a5e47c8144952b 0x16142614a998582 0x114c4d382728987))) (q (q (w 0x9ca4d3c3b50452 0xbd41924a9b8c4a 0x24364868324953b 0x177e22885df0cd9) (w 0xce254fc2190a6d 0x2a543374aa182ce 0x3b422a8861152b 0x110c21e83629547)) (q (w 0x2a9e14c8328954b 0xb42533c43b14cd 0x50a554c25b04ca 0x107c48e4aab81be) (w 0x115248eca93013e 0x28d41054aad88de 0x2abe023888e946b 0x114c47ac8f50965)))) (q (q (q (w 0x150c34186a89563 0x145c2814ab38ce6 0xc9255bc37f156b 0x142a55cc76f13e6) (w 0x244c3324abb870e 0x9ca55ec2731227 0x14443c349239246 0x198c43884b2957f)) (q (w 0x2b06271827690e3 0x2a434086830c4e 0x2b1648d81469587 0x2a449e4ac78802) (w 0x193e32783509593 0xce2565c1bb0365 0x4e437c4acd8622 0x2b4655f884e959f))) (q (q (w 0x1b3c33d84b308de 0x12ca2f9c8610be6 0x2b4e36286c70cfa 0x2b5e2378ad58b62) (w 0x17ce38d85f30ed9 0x11c43c383070df1 0x1b3c3044ad988de 0x2a3a304c67b1586)) (q (w 0x1e1a547c46f15b2 0x2b0e2ab856d15ae 0x12ca547c469151d 0x2a82304c0a90c12) (w 0x29a42014adb85f6 0xbb45674a698d8a 0x2b7625b8778959f 0x2b7e2c984dd04e9)))))) (q (q (q (q (q (w 0x16da570c04f02b1 0xb8c1928ae391da 0x2b9e0b6890095cb 0xe8a574c2930b31) (w 0x2bae3b9858506e2 0x1992576c3ad0f01 0x11dc37c4aef8d06 0x2bce0b184bc95e3)) (q (w 0x2bd616089fb0b6d 0x1ddc56e850d1585 0x2b8a561c3f307de 0x1be44bd8a9d08ee) (w 0x5b40b4876f13e6 0x10843bc86d70972 0xfcc3c38ac3130e 0x161c28683ef0ada))) (q (q (w 0x15fc3c285850eea 0x190454e4ac38eee 0x27cc37c8af78d0a 0x5840ad84b30ede) (w 0x182438d4af982a6 0x5c03c807515f2 0x1dac3bf87730e7a 0xe1c57dc46f0442)) (q (w 0x1e142c287750b0e 0x16142268ad10afe 0x1dba226c7790afe 0x2b94253815302ba) (w 0xfe405082930be6 0x1bc03a876d0dae 0x5c4578afb00f2 0x1cf42d5846f070e)))) (q (q (q (w 0x161c3b5850d0ee6 0x1ddc2bf87850eea 0x13ec56185550b0a 0x1ddc2268ad10ef2) (w 0x2bac27d8ac30aaa 0x129e3218628889b 0x1dba2f9c04302a9 0x1b3c5238639154e)) (q (w 0x9cc54d86210e36 0x10f436b80a10526 0xbb40718af48c53 0xfe423484970df2) (w 0x1bc03a876d0c52 0xe1c00b88af00f2 0x1dd43b587730e7a 0x8842bf87850b0a))) (q (q (w 0x113456885870aaa 0x13ec56187770a1a 0x58c02d43f995d6 0x1b5c1c383a7097a) (w 0x105c4c384210ef2 0xdc43ba8aeb07f2 0x15fc3c287730b0a 0xe8a1fccaeb0706)) (q (w 0xb02226c3a5004e 0x2224561462985da 0x2c457c4ac387e6 0x2b9622683f895a3) (w 0x11bc5478a3d0f0d 0x56251ec73d08d2 0x71401583370592 0x2a3e10c853b074e))))) (q (q (q (q (w 0x16dc55682db1129 0x1a0c36786cb0cda 0xcf2340c6810cf6 0x86429d8895838a) (w 0x1ddc34084b295d7 0x1a062c2857f130e 0x19b437c80e31559 0x19ec38d86cf02ba)) (q (w 0x182619c84b30c12 0x188c2cc84dd1165 0x16dc36286c70d6a 0x18243b789f305c6) (w 0x1db412088bb04ae 0x2bb428887870d02 0x13fc2aa8221147a 0x261c572837909f6))) (q (q (w 0x1dfc286873d0ef2 0x1dd42c3876b000e 0xfe4561857f0f0a 0xce2304c5850eee) (w 0x2c4069462382da 0x1b1644386b68d03 0x1ae433848878b32 0x3842cc84550d6e)) (q (w 0x1b5c37c829308ee 0x14ec0b6816b09ca 0x100a35bc21915d6 0x1acc332859909b6) (w 0x188431386cf0d06 0x2a435b89f304e6 0x2844f346218ed6 0xac0ab81630dae)))) (q (q (q (w 0x1c6c5248a8f074e 0x1cf411a819b0c42 0x1dac00380050efa 0x1e142c287750b0e) (w 0x18863c382210afe 0xce40b58af11545 0x27cc51588b68ccb 0x1dac05486650ede)) (q (w 0xac461821a8ccb 0x199438d8a49074e 0x64412b84f90a76 0x18843b682411176) (w 0x213c28885150f0e 0x143bf877d0e7a 0x1e143ba8587000e 0x8842c287770afe))) (q (q (w 0x19960b188a88c43 0x2a425e816d13cd 0x108436b86650e36 0x15541108621082e) (w 0x1824572837909f6 0x16143ba85870ed6 0xfe4561857f0f0a 0x1826168876c87f3)) (q (w 0xcda310c417096d 0xe0c57246658432 0x11341b843f987f2 0x21e40a246b78746) (w 0x22ee21984b68d9f 0xfe41b18513109d 0x18221fcc77d0ee6 0x1de2304c2db05c6)))))))) (q (q (q (q (q (q (q (w 0x50a515c781075a 0xe6c25b4a3d8152 0x193433c86ac951f 0x1002561c3510ace) (w 0x2bc633f8ae59232 0xd4257ac3790a15 0x19ec25946498c92 0x23d647a845095f3)) (q (w 0x1b5a57dc26505a5 0x1dac4f9829302da 0x142c02083a895fb 0xdc61b88017070e) (w 0x114457fc3790d6d 0x198c35c86711603 0x2b4406e8ab08cc7 0x28405486d70e36))) (q (q (w 0x1cf41b886630802 0x11bc3ba876b0ee6 0x1ddc56e8785130e 0xf0c1df83e507ce) (w 0x1444289878706c6 0x16142bf8551109e 0x1df41fc83af0b0e 0x215c28343718ee6)) (q (w 0xf0e1bf86b6877f 0x25ec3b743f986c6 0x1cf61c08a5c8cc7 0xd4252ec0ed08a9) (w 0x59425e464d8c9a 0x2b7614c832495a3 0xd42581c1e50a71 0x1a0c339465b8cb6)))) (q (q (q (w 0x2c1608784668ce7 0x19b2581cb030a0d 0x2a4139466d90b6 0x2c1e025813890b7) (w 0x12ca584ca61109d 0xe1c1df4af795ee 0x15b424a85c0877f 0x2c363be8b089617)) (q (w 0x12f2587c5c10f0d 0x2c32588c4bb07da 0xb4a1b8c57f06e2 0x2c4e07b8b0d85f6) (w 0x77258ac9030b81 0x164258bc2c703ce 0x27ec2da4b1989ca 0x2c7657e83249637))) (q (q (w 0x1b1c58fc5f50289 0x2c86229866f8cde 0xca2591c0e10289 0xd3c4fc4b25851a) (w 0x27e61a489f8964f 0xf32122c1810489 0x134c2bc43cd869a 0x15ee269857a8af3)) (q (w 0xf42121c1810485 0x5fc0ee43d1869a 0xf2e1a683ca83bb 0xf4a1e7c34d079d) (w 0x5f40da43d3869a 0x22d626788b4836b 0x9022bbc4d30aed 0x134c2be42418302))))) (q (q (q (q (w 0x13d626784f48afb 0x148227bc4cf09ed 0x133c27c452189a2 0x29260278a4889f3) (w 0x28921f4c34d07d1 0x60c5134a258306 0x26ee1f989ba944f 0x2c5a261c1830985)) (q (w 0x5dc0e54b178302 0x13ae26384ea8397 0xdea2b3c4cb0acd 0x5dc0e6437b8686) (w 0x15a62658568839b 0x8b22b2c4cb0ac9 0x5e4115422d82f2 0x143e264850e8457))) (q (q (w 0xeea1dcc3450771 0x5d40d443bb868a 0x6a61a0836882eb 0x29c21b4c17b0981) (w 0x24e446944c1809a 0x24e651d880691a7 0x172a4f4c9e9146d 0xd2454545cb809e)) (q (w 0x269652289a4946f 0xa51dc35712d9 0x174c00145d18ba2 0xe2e680028ba7) (w 0x61a2e6c5ff030d 0x180c0c345ff8c02 0x61e30381868c03 0xd42301c64706a1)))) (q (q (q (w 0x1a7429443518c96 0x17b636385ec8a53 0x17ba2f4c6b90bd1 0x190c2f545ef8d06) (w 0x17c632185f08bd7 0x1942303c6bf0d0d 0x1afc30546438d7e 0x191e36086888c17)) (q (w 0x17fa30dc6c10c35 0x1b0430145ff8d82 0x180635886008c07 0xa324c6b10c91) (w 0x1a7c1a840038d3e 0x192e33c865286a3 0x19aa328c6790cb9 0x19e42e846538cf2))) (q (q (w 0x193633c864c8ba3 0x184a306c6370c19 0x18dc31546138c6e 0x174e31b85d28c57) (w 0x5a0bec17d002d 0x60c00b418d831a 0x5fe0bf80168307 0x5a0c0c181002d)) (q (w 0x1d2400b418b8316 0x197638c80168c6f 0x5a335c75b002d 0x1d7c00b46798ec6) (w 0x1a1e37b80168d07 0x66a00bc765002d 0x3c0cd40098012 0x4e009819a801f)))))) (q (q (q (q (q (w 0xda20cdc74b0335 0x22d21b4c4c5068e 0xd3c5124689837e 0x1a7e1a78a268d3b) (w 0x130a358c4d31375 0xd3c0c144c3869e 0x18de19f86368307 0x19720cdc7e30335)) (q (w 0x1f9c335465d8e4a 0x19e63f786788cd7 0x1a1a341c7eb0d05 0x1fcc00b46878e06) (w 0x1ae61af8a3a802f 0xb0235fc641064d 0x38c31446c18c5e 0x3c00481808c53))) (q (q (w 0x1bde0768a928d8f 0xc92381c49b0975 0xe6c29c471985c2 0x1d2e28d8b148e93) (w 0x23fa3adc09d1535 0x174430f44e989d2 0x165449084008c3f 0x1d8e04f81468ebf)) (q (w 0x17d23b2c37d0d6d 0x21a42cc46c18d82 0x23fe0708a3c916b 0x29824ddc6f90e36) (w 0x2a454d4a258a36 0x28ee0a2871a944f 0xe92538c2f30ba9 0x25ec1934a8b86f2)))) (q (q (q (w 0x2ca647d8454962b 0x11dc0718b2b8b6e 0xb8c56e4b2d85da 0x1dbc55386d6965f) (w 0x2cce35f86749663 0x51259ac8ef0b6d 0x51259bc5b711c6 0x2cee31c8b3990a2)) (q (w 0x21ac2cc4b3d864a 0x14d42728b3f8652 0x4c004897c9683 0xaac10b8b43801e) (w 0x1df419c833b0562 0x2d1e0038118968b 0x1be45a4c0e11525 0x2d2e0b6816b0dae))) (q (q (w 0x2b925a6c09f12e1 0x171a572c5f70842 0x2a44334b4f85fa 0x2d4e28685b096a3) (w 0x10025aac8fb08a5 0x108404f845312ba 0x27456f4b57876a 0x1dd42c4876b15fa)) (q (w 0x1c6c36b80e116ae 0x2c025acc16502da 0x1e0c3b98775076a 0x162458e4b0186e2) (w 0x2d643b7897b1602 0x190425388f310d2 0x16c436686c30d92 0x11a425e8a610a1a))))) (q (q (q (q (w 0x1ddc24b86f907da 0xdc43c185590906 0x1df41b184950f0e 0x1e14427877f0ee6) (w 0x1d7e050875e9603 0x2d0a58ec2850671 0x2d663be82ad0566 0x3845498a9508a5)) (q (w 0x5940b6871b0dae 0x2d764ca85b696b7 0x1adc1bc8b3308a1 0x2c445ad876f12f6) (w 0x11a42c08775076a 0x1ddc24b86f9092a 0x1dcc3be83630906 0x120e1b887831602))) (q (q (w 0xbb40718b550b69 0x18a42a084529603 0x120c25b4b558b6a 0x17ee2fd832896bf) (w 0x108414c809f0802 0x2d8e286850296c3 0x27825b2c22912c1 0x27862ac847705ea)) (q (w 0x14825b3c3070b89 0x140c2858b6983d2 0x2b9604f8ae496d7 0x59438d83b51696) (w 0x10025a5c16d0dae 0x940be4b6d8142 0x2dc624184ba96df 0x16523afc2930ebd)))) (q (q (q (w 0x27c56345d78bae 0x193434c4b738842 0x13842a14b758a1e 0x1dfc5bcc3fd16ef) (w 0x1654359891f0d46 0x2d0455f82990ab2 0xed45a5876f0532 0x10ac21e87750dae)) (q (w 0x213c5b88b5f082e 0x1e143b9877d06c6 0x25f255fc3710f06 0x117e22f8aaf089a) (w 0x2dc613985410b29 0x2144553c639154d 0x2df61f2888896f7 0xd8c55f877716be))) (q (q (w 0x120e24187730efa 0x2afe51780b912f9 0x55a44ac1c31129 0x37c0a24b7f935e) (w 0x2c0623b8b009703 0x2e0e084810512f9 0x2e1610b82f90675 0x174c5c3c6550351)) (q (w 0x120c21d8b5e9713 0x120e3b9877d06c6 0x17025afc0dd08c9 0xe0c5b545718ae2) (w 0x11dc0718b5496d7 0x38423b845296ab 0x155c2ac8b0e9717 0x2e3613285c6961f))))))) (q (q (q (q (q (q (w 0x11425c7c2650af1 0x2e3c2e34ab39566 0xe542814b8f8b82 0x2d0e3be8b429723) (w 0xeea5c9c94b0edd 0x2b642e34b958cb6 0x12841b14ad988d2 0xde4228449f893e)) (q (w 0x2e5e0f585c68943 0xfb45414b998a72 0x143a5cdcb8f1507 0x2e762d885b503c6) (w 0x270234bc6970a1d 0x27062c885b109ca 0x198e0ad81610cc5 0x159a5cfc3750a69))) (q (q (w 0x93e2c88599049e 0xee22b3c3091685 0xee62a2854300d2 0x2e8628983810a05) (w 0x86410b85671689 0x16244f98167067a 0x14445cf4567850a 0x2e9656985b49747)) (q (w 0x2e9e19288e70965 0x1a6632686991739 0x7721dcc65b0771 0x118c2e382cb03ce) (w 0x2e7c55f84148cb7 0x1df43b9865b0916 0xef422c8b8e8cb7 0x14141c083890cb6)))) (q (q (q (w 0xef62888b270a06 0x51a32dc2fd05a9 0x2bc42594abf8152 0x2e76170894a95e3) (w 0x12ca5d4c10105a5 0xbf455c4bab88fa 0x13c429a4ab985b6 0x95c1214bad94c2)) (q (w 0x2ec616c8baf85aa 0xb525d9c3771191 0x2bc4be4bb581fa 0x1ec1e74bb78172) (w 0xe0439e8bb988ca 0x12ea5ddc35d090a 0x2d4c29a4bbd82d6 0x2b764bd8adc96a7))) (q (q (w 0x15525dfc1d30a41 0x190456e4bc189fa 0x110c2cc86d70d7a 0x2efc2814bc3882e) (w 0x21a44e04bbf8a16 0xda42a149c1925e 0x2f1e5d984bc978b 0x1be25e4c51b171d)) (q (w 0x14445a04bcb9646 0x12442468362979b 0x142c1cd8b68891b 0x183c0e544918a06) (w 0x23642db460f8c02 0x2f3e28d85c096d3 0xd8a5e8c5130a05 0xd8a216c437085a))))) (q (q (q (q (w 0x14d221bc447087e 0x37c161443f8a26 0x2ee65dc8460888f 0x171a55ac3811569) (w 0x90a5e9c519060a 0x2f5616882d500f2 0x14ea5ebc487096d 0x14545a18bd98382)) (q (w 0x9942bd4bdb8a6a 0x146418a85c697bb 0x2f860f2821a97bf 0x2f8e1ac835d0905) (w 0x12da5f2cb270a05 0xc545a14be788d2 0xb8c4a54be98626 0x11c45ef86f897d7))) (q (q (w 0xb7c2e64bdf88d2 0x2fbe0f985c497db 0x50a5f8c8650d09 0x11a45af4bf3813a) (w 0x11bc3618b5297eb 0x2fde177832496a7 0x170a5fcc3070949 0xbe419b4bfb8a3a)) (q (w 0x2ffe1bf83a297fb 0xff4600c3791119 0x2c9c5e8884e9807 0xbb45aa4c0586fe) (w 0x301e1bc83a296ab 0x23cc1fe8c0108a1 0x2be657c8c09923e 0x2ee2605c3b5082e)))) (q (q (q (w 0x30365b5849106ba 0x1ada605cc0b0ee9 0xe0c607c3a306e6 0x160460587771823) (w 0x302e3c187790ee6 0x2e22609ca491475 0x114c00f803500c6 0x18e20083fd08a2)) (q (w 0x119c06e8b831475 0x11341b283fd075e 0x77251dc3830746 0x214445c4b8383d2) (w 0x1d3c32b837a9713 0x15a260ac38b0caf 0x305e2a18549049a 0x114c20c80351829))) (q (q (w 0x30664798c0908a2 0xe8a60dc5190b85 0x107c5b64c1d870a 0x122c2b8836296db) (w 0x30361c18c0c8ae3 0x2bea59ac97b1669 0x16a45a1810304b6 0x25f45ac821900b6)) (q (w 0x2d662ab85a895f7 0x1b0c19485b1050a 0x2bec3b78c190c72 0x1454020853b03ba) (w 0xe9422684ed0a1a 0x1dcc35b85030a16 0x30663ba87710ef6 0x2d1455081611375)))))) (q (q (q (q (q (w 0x14d40e18b429377 0x14e40f381dd05ee 0xb6c2db850d0a0a 0xc9a5a2c2b51376) (w 0x14ac1c886990b5a 0x25ac01580d68b5b 0x8cc06e8c12983f 0x145430482d51686)) (q (w 0xb8c3b682db09fe 0x14e40e9821a8c13 0x307c1d386090a0a 0x13b427783630122) (w 0x1a742c087730b46 0xb8c3b6837f0efa 0xabc5ed46098ede 0x25ec30485570b52))) (q (q (w 0x1dbc2d685df0b62 0x12cc36b8419168a 0x246433e86c316da 0x256c47986410bfa) (w 0xe1c22886750ce2 0x1dc43bd8c1906f2 0x160c3b5877d0d3a 0x16043ba884f076a)) (q (w 0x2bec0ee45ad8f0e 0x13b428a80410a76 0x140c28583a5089a 0x2d0a304c7730d6e) (w 0x22f42e181dd0602 0x14142cd84ef070e 0x16b428888c90a06 0x16b63be869d109e)))) (q (q (q (w 0xbfc5ed857b0b51 0xb4c2df8b6b095a 0x774086846700fa 0xdd4020897d1772) (w 0xe94226835706b2 0x7a43b986b70746 0x15ee1c1850b0a06 0x15ea4bdc48d08c9)) (q (w 0x1ddc3be869d0b02 0x1de43c18c0b0b5a 0xff400f81a88af7 0xed457c401f8802) (w 0xd8c28b8b8e8b5b 0x18e1da806295f3 0x19fa57dcb1916a5 0x12cc4e0c67d1382))) (q (q (w 0x16c41c886989633 0x215e42b850a968b 0x1acc57d4b53870e 0x247c3518b7895f7) (w 0x2de61da855915f6 0x14a435186471789 0x14ac2ac8b7915f6 0xde45f24529876a)) (q (w 0x2bee1f68b7c8c8f 0x25f25bcc37f17a1 0x2d4c22681dd091e 0xe0c281850b03d2) (w 0x119403d845e96fb 0x12ca22fc3831112 0x21cc2594bc58d9e 0x2f465be877690e7))))) (q (q (q (q (w 0x2984605c3590949 0x1b5c2888a190ace 0x155c2ac82930f0e 0x1e143be85910b32) (w 0x2702609c5890ed6 0x139446487870ab2 0x1e1433f88691826 0x2de43bc8b7d0966)) (q (w 0x15ec427877d0986 0x1b0c5a24b7d8f06 0x304e29587710ef6 0x105460cc36b14c1) (w 0x1ddc5db8451075e 0xe3c2818383070e 0x1df42d886990a1a 0x156429587710ef6))) (q (q (w 0x1b452446998f0a 0x5840ab815301aa 0x1be4591871b016a 0x162414289f30ace) (w 0x3e45e5871a81ab 0x25f4045807f0206 0xdac1b7836316a6 0x88411484150eda)) (q (w 0x2642a18545075e 0x3542c98adf09aa 0x1dfc2c4876b0ee6 0x21443be84c316f2) (w 0x156460986a31216 0x1a64364886917a2 0x1e1c2ac8c1311e6 0x22e3be84c30f0a)))) (q (q (q (w 0x27cc2b382fd1425 0x135411485930eda 0x16243b58ab30a8e 0x19c443486a70efe) (w 0x77206ac77708a2 0x170c45e83e717f2 0xebc06a8557161e 0xe1c5db8c19082a)) (q (w 0xef4282850306f2 0x108c20b808b0a22 0x2bb45bc84270dae 0x1e0c2bd878516fa) (w 0x22e3be84c30ef2 0x164206ac2fd05a1 0x14bc29885b11366 0x3740a243bd8ab2))) (q (q (w 0x1a6651d87768acf 0x17f448f88f300c6 0x1cec3b886850cf6 0x22c4c387750f06) (w 0x1e0429187790af6 0x1e061da8c088ef7 0x22c4c3877b0965 0x2f923bdc7790af6)) (q (w 0x16c43bb850d0706 0x1e0c33e892f0a52 0x14a446487868a53 0x19fc434859109ca) (w 0x191c22845298966 0x247c34c88f3076a 0x1e0c342867b0bfa 0x15643c384b30a22))))))))) (q (q (q (q (q (q (q (q (w 0x1e0c3c2877b0a52 0x15ec04589870eea 0xa9c19c408b8ef2 0x193435685648a53) (w 0x15ee1ca8a5a8acb 0xca2323c4930b89 0xf842b2469993e6 0xdd41d1425184a2)) (q (w 0x15961c383a487c3 0x9462db82510b61 0x1dee1e4810d08cd 0xd8a1e1c3570785) (w 0x25f62888bb31506 0x26ce1ab835d0891 0x85c29c81f30675 0x296e0ae833a9477))) (q (q (w 0x2a43b6823b0ed5 0xb6211dc147115a 0x2a540a4423f847e 0xcc413180da8293) (w 0xa1414986d71376 0x13941bb8b430b32 0x14e429a8219042e 0x12c0378ace9377)) (q (w 0x1c6c16a8a490eda 0x16dc2aa823b05b6 0x143428a84fb09fe 0x8ee1c187770086) (w 0x8ec4dd86990edd 0x27041d780dd0aae 0x1ddc2518451155a 0xe9c1d183790706)))) (q (q (q (w 0xdc41ac83570ed6 0x1dd43c28787109e 0x1a142fe86410b0e 0x19f4497867b11e6) (w 0x261c259867f10d2 0x1de4045857f0b0a 0x34c12f8bda8477 0x198c5c940d381b2)) (q (w 0x1c6c36b80d302c2 0x100c04c80a90142 0x8ec1b2837506e6 0x1dac259867b123e) (w 0x15fc4c3884f06e2 0x22c2c385850eea 0x26ec4f940d38ef2 0x19fc2fe88690b32))) (q (q (w 0x139425987770d0a 0x2e7c1d185350706 0x161c3b5851106e2 0x1e142c289870eea) (w 0x22c0698aed0afe 0x23cc031408b8ef2 0x18e259867b123e 0x35a069c64d0d59)) (q (w 0x11a422f40d9811e 0x11bc3bb823b8116 0x198e04587790f0e 0x140c282838703b9) (w 0x14445ef8ad90d33 0x1de43bb8b271456 0x1aa24c3c08b0cc6 0xd745e449bb95de))))) (q (q (q (q (w 0x261e11d89869383 0x23224f9c2e1064d 0x171c5f4837109e2 0x11c437c84690a22) (w 0x198c4c387771456 0x22e11d87790116 0x100211dc36d074d 0xed41fe4663876a)) (q (w 0x1dac26d8ae88ef3 0xed43c185870efe 0x17dc4ad886908a2 0x1e140a389710bea) (w 0x261e3ba871b013e 0x2b1a541c5591219 0x298a559c09f076a 0x14fc5598775180a))) (q (q (w 0x105c3b9877d0116 0x27c5bd8146959f 0x10c43c2877515b3 0x2b3c3c183710882) (w 0x117c36b808b0eee 0x57c0b4876f0e36 0x22c25b84bb02d6 0x2b7e05d8152959f)) (q (w 0x2ba62ac83b50ebd 0x2bac5a183090261 0x2bb60798a4700d6 0x18e42aa83af1811) (w 0x64411083290afa 0x2bb410d89e70ede 0x14ec28a84fb0096 0x2ba43c1884f0a6a)))) (q (q (q (w 0x2b7c3b580a10526 0x11a44c38a4901e6 0xddc20b87870eee 0x1dd455286d70f0a) (w 0x12241c38a6714c6 0xdcc1d18379074e 0x2b3c24d8483097a 0x1dcc3be808b17c6)) (q (w 0x11444ae84048afb 0x13fc45782d693cf 0x1e0c4278535070e 0x2a8c3b689e7076a) (w 0xdd41b68775013e 0xe9c1bc836506d6 0x22c2418773074a 0xf4420a4ae98dae))) (q (q (w 0xdac4b480070046 0x1144600840495db 0x17d42fb895b1232 0x1dd404f83b5028e) (w 0x22c5f1853f15da 0x8b2587c71b0eee 0x187454d832505de 0x161c001876b1512)) (q (w 0x114422a83b701d6 0x25a41bc80191546 0x1e0c39d87710746 0x214431c85f512b6) (w 0x1c6c36b809f028e 0x142c34e87848007 0xdb44b888630842 0x27c00183650742)))))) (q (q (q (q (q (w 0x2c3c3c185850eea 0x1dbc38d86d715d2 0x49c096815f02d2 0x1ddc2be84b502d6) (w 0x11a424d84890906 0x1e1c3be808b159e 0x22c2198b088007 0xe6c35b857d8efa)) (q (w 0x12ec2558357072a 0x1dcc0458be3097a 0x144c2be461d8006 0x22c2188a63109e) (w 0x2c522bec7730efa 0x2d6c604876f0c72 0x105c2be8775076a 0x1e1c3bb84770116))) (q (q (w 0x15f630e80030df2 0xe54547853f17c9 0x15f425b80030956 0xb0a2bec08b17c6) (w 0x2c9c5d0461d91ee 0x1df40458a63109e 0x2a3239dc53f0ee6 0x2a26241897186e6)) (q (w 0x2a2429f8bbb0115 0x1cee2be873b0116 0x1214241836b1519 0x2cd43b74a898116) (w 0xe0c304850d159f 0x14fc2768b270a6a 0x190459846098f0e 0x218c366816502c6)))) (q (q (q (w 0x2c9c286850b0b62 0x11341d183a5173e 0x1e142ac853f0706 0x120c4278a890c12) (w 0x12f425b8469090a 0xc045857d0e76 0x28413a457d8f0e 0x2f0c3b5890b09ba)) (q (w 0x2b7414c85870c72 0x1dfc4c381650ede 0x1dd436b83a306f2 0x10c422183730f0a) (w 0x12dc25d84170882 0x2f8c3bb84ab08ee 0xd5c00186f90f0e 0x22c2be878306e2))) (q (q (w 0x1e0c4b883708c13 0x182239dc6090afa 0x22c39d84b71512 0x1c6c2108b4c8eff) (w 0x1dd40b681650dae 0xd945cf850d159e 0x1e141c187870746 0xc3bf884f0afe)) (q (w 0x15f43c1860906e2 0x1cec25b8469097a 0x12145dc40038116 0x2be2242ca670866) (w 0x10cc1fc457d9206 0x1dcc3be8be30882 0x240c4e046098116 0xc3b9877d0906))))) (q (q (q (q (w 0x213c5d986090116 0x2d6c4ce44838006 0x16e428e83b50b52 0x160429a853b0eea) (w 0x12f43bb878309da 0x127437c890308d2 0x1dcc3be8483096e 0x16e642780030116)) (q (w 0x2d2c0b28aed0ee9 0xe9c28281e50436 0x13c41ba8539164e 0x1e0c3bb88c90a22) (w 0x120c25b8903097a 0x1dcc3be800317c6 0x16e43c2884f0116 0x44c03d8bc08907))) (q (q (w 0xb4416985c303b6 0x164c55c82210aae 0x23ac434863904e6 0x23fc05485f710a2) (w 0x1dac37c87770e36 0x16e61ab897c89e3 0x13c40548aa30ed9 0x13c63b587770e36)) (q (w 0x1b5c3b784211799 0x2bf4278816302ca 0x127423484bd0b0e 0x16143ba84e5096e) (w 0xde427687850b72 0x1df446483750746 0x120c42783710ee6 0x117a1b8c0030116)))) (q (q (q (w 0x22c0018371090e 0x22e2b985c48007 0x12f425d84411205 0xd8c1cd853486e3) (w 0x120e05089a688bf 0x12a278c47d1749 0x38c22943998732 0x153e2a785088b73)) (q (w 0x1e72304c3ad0f29 0x11bc5f546d7875a 0x1cee0ec85068df3 0xb523b6c4711739) (w 0x11f457b477383aa 0xbd423e894a8efb 0x1826304879c8eff 0xb623c3c2990f41))) (q (q (w 0xbb42db498783ae 0x2a2657189de934f 0x1e4255cc1db05b1 0x2ac05e86d9083e) (w 0x2b7602883a4959f 0x2b8e2138299174d 0x174a574c85d0289 0x2fda2e9c0e501d2)) (q (w 0x27bc4ef4295852a 0xb6c1934aed85c6 0x39c07585d095ef 0x126c24b836295f3) (w 0xb62584c4b715fb 0x2c5616a8b0f84ae 0x1e64009800f0e7d 0x2cd62ac85429663))))))) (q (q (q (q (q (q (w 0x11bc5a5ca8d0f25 0x2ecc36b4b4d86e6 0xb5236bcb4d0f46 0x1e2459886fb05fe) (w 0x7f410980dd01c2 0x14d40a288ad03de 0x12cc34285fd0a76 0x15c1c1871d0f26)) (q (w 0x105c1d383a311c2 0x1e7436b837306ee 0x1e6c293876b0a46 0x1c7456c878a8daf) (w 0x149c3b588e1042a 0x1e6a470c53b0f36 0x238456cc79d0a46 0x1e8436c8791074e))) (q (q (w 0x1e5453384430862 0xd5c1bb83730dae 0x80a36bc7990f1e 0x11bc58c48e1842a) (w 0x11c45584b198ab2 0x2d6e0048b30969b 0x16945938b911431 0x2dee464851112fa)) (q (w 0x16b25bec5a10a69 0x10b43ca879108de 0x1e8c5be851314ce 0x105c3cc878f16f6) (w 0x105c58c442d8f3e 0x2c663c086c28b5b 0x2acc38e4b7b8b62 0x2dec23b86fb02be)))) (q (q (q (w 0x298c25d86d90f22 0x15642d68795154a 0x14441b187a307da 0x1e643c7850d0a26) (w 0x29843cf86d7082e 0x1b5c3cc842d0f42 0x16b606e82c2885b 0x80a216c42d1695)) (q (w 0x84c29d8b4b837e 0x13fc2aa82371662 0x15fc530851509f6 0xd8c39f83ef07ca) (w 0xe9c1bf838700ae 0x1b5c3cc878f0746 0x1e6c293876b085a 0xfbe18385c6846f))) (q (q (w 0x18a11bc23715b1 0x75c16a442d88de 0x2dee02883a89663 0x82a5bec3e50799) (w 0x2b725c9ca35036a 0x149c3cd4ba7870e 0x2eee5d3876b176f 0x1e8436c8b2f0f15)) (q (w 0x12ec21d843d02d6 0x3c460a4b2f87da 0x1e54237845308a2 0x1e5c3c683d5165e) (w 0x2d5437d8641076a 0x256c49786670bba 0xd9420b87790cc2 0x1a745304b2f846e))))) (q (q (q (q (w 0x148c3ce8b790a26 0x257a5e0c7990f36 0x2f024afc779076a 0x13fc1054bc18dae) (w 0x2f2620582369787 0x75c3d18b2f0f11 0x1e743b5820b12fa 0x148c2938027005a)) (q (w 0x1e4c11b879b12d6 0x1b5c5e0836315f6 0x1e443cf878f0f32 0x11bc2594b2f9792) (w 0x169c2cc87a09793 0x16dc16d8337050a 0x14ec29c84e50a1a 0x82a2d3c417042a))) (q (q (w 0xb444578027005a 0xc9c3c482db03ae 0x1e3c2d3878b13be 0x1a14320846f046e) (w 0x19fc434867d125e 0x1e8c5dd84171792 0x1dac291879d12fa 0x1e4c597879b0a4e)) (q (w 0x1e6436b836315f6 0x2f0a013cbc10f1e 0x29844b583a1005a 0x8dc5338a630d6e) (w 0x149c3b585230f3a 0x1e6436b8bc10f36 0x9c3ca42378f1e 0x1ec2304027846e)))) (q (q (q (w 0x27c4b7423788ca 0x1b5e21f8a668b4f 0xe9a4b7c15f02a9 0x25741fe4b2f80b2) (w 0x8d4168495d88ae 0x2f060168b2e9777 0x2f0e08381030e7d 0x2d6a069c0d3049d)) (q (w 0xac419e424f8f32 0xc24155833896b7 0x2f3618483389797 0x109c20f8a1f0f41) (w 0x1adc2c084f897a3 0x104c0634bdb86ea 0x6fc0da44138056 0xb5403c82d097bf))) (q (q (w 0x4d40f8804a97c7 0xac412741338266 0x270c31941f18556 0x1ccc1d6872a9387) (w 0x2fa602d83a497cb 0x6025f5c25b0485 0x14e25fbc0750046 0x27bc1934bf9841e)) (q (w 0x301614686e69803 0x7ac604c2570639 0x244648883289827 0x60260ac0c10ead) (w 0xa344884c1980ea 0x5fc0be820a9223 0xd241a58a729843 0x309602c89989847)))))) (q (q (q (q (q (w 0x6d2613c21502e5 0xe6c2904c29837a 0x142c5c185029857 0x30b605e81529707) (w 0x142a617c4930e09 0x17bc0914c318706 0x30d61608c338c66 0x151a4c9c9930a8d)) (q (w 0x14342834c378452 0x9c261dc3791873 0x96c2e14c3d8452 0x2ff610b8bfc987f) (w 0x2f72620c229057d 0x7cc2904bdd8b7a 0x31161d686829887 0x311e05f80bb11bd))) (q (q (w 0x119261cc1c91871 0x2c1658283cf07ce 0x3126002800d018d 0x207a625c3e7079d) (w 0x277415f4c4d834a 0xe9a628c229189f 0x109c2eb4c5386ea 0x2c43a945d78ab2)) (q (w 0x147c2e34c558156 0x315e1ba896a8a3f 0x25aa62cc2570489 0x13b429a4c5b86e6) (w 0x14141cb850a98bb 0x3136626879498bf 0x2342630c09d10cd 0x2a42004c638152)))) (q (q (q (w 0x319e07b815298cb 0x1edc39980df0e1d 0x31ae28a850498d3 0x31b63e783ad0f8d) (w 0x12aa637c881103d 0x31c625b84bd024e 0xb52639ca270e55 0x310e62f85051886)) (q (w 0x20cc00780090cf1 0x844106800898eb 0x84410686c698ef 0x3c004874298f3) (w 0x14c0ab4c7b8f66 0x5f41014c7d8162 0x66c007800902fe 0x80c01f8b6e98ff))) (q (q (w 0xed45584b6f840e 0x31ee0098c7a9903 0x31fa641cbe316dd 0x320c16a4c7f8026) (w 0x116c1f383d09907 0x24007865c87a3 0x321639780130e5e 0x321e2e183f30af1)) (q (w 0x4c3a34c898b8e 0x322e3e58009001e 0x2c061da85591601 0x1f0a439c8730b29) (w 0x1f42334c8d883a 0x14140f982d0991f 0x32460e9869f04f6 0x80a649c25d05a1))))) (q (q (q (q (w 0x2f4a64ac1c1037a 0x2f4e1828519190e 0xf32643c30517a9 0x290c2bc4c9787ce) (w 0x290e5f785c08af3 0x2fe25f7c1d10415 0x14642824c998a3a 0xb5264ec1d11937)) (q (w 0x12a64fc1cf1466 0x954649439f873e 0x15de2bc85769927 0x15e623784710e29) (w 0x328640b84270dc9 0x328e3d784710df9 0x30a2652c5110a6d 0x30a6103820300a6))) (q (q (w 0x30b2653c0f31859 0x14c0ac4c2d8206 0x32ae2378ab09953 0x15e4383847d1031) (w 0x32b61d688448af3 0xb52657c5591029 0x32c608381550082 0x2fde0aa8bf705a5)) (q (w 0x198a659c56b0b85 0x32c45fb487190e2 0x32d6497863497ef 0x324a65bc2f70671) (w 0xe740254cb983ae 0x142a1cec131026a 0xa44484cbb83ae 0x12aa65fc157197b)))) (q (q (q (w 0x2622660c35706b2 0x330425d49898af2 0x3316159833c9987 0xce2663c1d717c5) (w 0x325a65cc2f71972 0x116e2aa858508b6 0x332601180290411 0x332e109820f1909)) (q (w 0x1cc4666c5270e35 0x33460e88c6a999f 0x8f41188013164e 0x334e17e8336847b) (w 0x2e362888b8d1431 0x33562b983010b85 0x13bc5ec4cd78a22 0x33661598cd297b3))) (q (q (w 0x333266dc4ef0a75 0x33363988cdb1996 0x334a66ec2130a75 0x33346424cdf8432) (w 0x332c0ee4ccd99ae 0x14142818ca50092 0x644397869d0a22 0x170a66bcccd09de)) (q (w 0x16a412e8ce18a22 0x17b40914ce38ae6 0x3382673c63b19cb 0x19d42ee82c105b6) (w 0x1bd41da80e30b72 0x11a4245849f0e52 0x286439a872f0e4a 0x1c7439387350452)))))))) (q (q (q (q (q (q (q (w 0x13b42c185810afe 0x335c642857319c6 0x299a66bcccd0e3e 0x1d2e39787250e96) (w 0x1c82671c5a51431 0x146c2e1830b0eda 0xfb439486f506c6 0x1cac671848b093e)) (q (w 0x13b42d28c850e96 0x1c7c397872509de 0x232466b8417199a 0x1d2e66084b68a37) (w 0x4e23b6c46f0e51 0x10843af4ccd85b6 0x335e23485c68ebf 0x1b6a671c3b513cd))) (q (q (w 0x5a674c7bb0842 0x1b9a675c6d50842 0x2092676c41d0842 0x33be67686f1083e) (w 0x33c63fd84270dc5 0xcf2679c4270da5 0x48a67ac2110546 0x33c44034cf781ba)) (q (w 0x107c4114cf999de 0xc3c19b4cfb8dde 0x1041014cfd841a 0x162464687d28083) (w 0x1041044c8d8b06 0x171c01d839e8083 0x12f21cfc1350276 0x85c6424cff954a)))) (q (q (q (w 0x26ec2a44d018432 0x188a4ddc3b50cc6 0x80416c4d03856a 0x341605d823902b2) (w 0xb4a095c04d0255 0x308c0be4d078466 0xb540ea8c1882fb 0x184c32c4d0985a6)) (q (w 0x342e0eb8aa88cb3 0x2fa2686c4890975 0xec0254be9889a 0x1a7201dc1350276) (w 0x133434f469d899a 0x130e26684c28d3f 0xf425eec3f317b9 0xf41cc43d180f6))) (q (q (w 0xe660618c46807b 0x2f2a0f8c2a503e1 0xb40da4bcb82ce 0x33b66768cf0988f) (w 0x2b3a2bdc34b0af5 0x4c3634acf8176 0x2f6e1a48bda8d8f 0x2f4a648c1971921)) (q (w 0xd7435c4bd3832a 0x2e561a28b948d73 0x195a678c58114c1 0xd5c3b246578686) (w 0x13a626384e88ecb 0x1b1a242c43b0909 0x1ecc63d46c78336 0x31ee17a89a28f67))))) (q (q (q (q (w 0xe72687c47713e9 0x34184808d01e6 0x11c40718c80811b 0x2d1e0028b46873b) (w 0xcda640c3830749 0xb45ef4d11931a 0x27dc27f82069a27 0xa7c19b4d1580b2)) (q (w 0xa8c14f8c7e9a2f 0xa8c14f8b429a33 0x133c26885369a37 0x347e0c881b29a3b) (w 0x3162690c1f317f1 0x1c01182830b0e 0x348e0798ade98b3 0xa0a692c0490749))) (q (q (w 0x301c22b4d278132 0x34a61d6881e980f 0x34ae22a88fb13e9 0xbb4696c55909e1) (w 0x34c605981529a5f 0x170a566c15d1599 0x5745e64d33865a 0x34de02a823a9a6b)) (q (w 0x34e605d80bf1841 0x14432e4d3b82ae 0x15c4d74d3d80ae 0x350617689f49a7f) (w 0x34ee0fe81d91a75 0x350e2828c5f0a41 0x19aa6a2c0131841 0x83463b800f0026)))) (q (q (q (w 0x2fc1414d478422 0xa7c6a34d498362 0x5a6a5c82b0f9a 0x20d4004800f0026) (w 0x202c33187fa9a9b 0x15644044d4f9046 0x11742814d51900a 0xe0c2264d538a22)) (q (w 0x355e16382829aab 0xae26acc3e501ad 0x147429c4d5b932e 0x357e03981129abb) (w 0x25626b0c1d10405 0x23ec2da4d6385b6 0x49c0b848fb9716 0xbe417b8c7e9acb))) (q (q (w 0x14e427f83a29acf 0x1cc1694a37946e 0x1cc0d982829ad3 0x14445a74d6b800e) (w 0x28fe10c8a3e9adb 0x171a6b7c5110a71 0xed42a14d718a3a 0x14742bb8bfa9ae7)) (q (w 0x35de24d8a629aeb 0x34625abc47716ad 0x156441c4d19899a 0x31d241cc8351066) (w 0x4c00b88fd0ab2 0x20e641c8009001e 0x2400780130305 0x8bc3634d79899a)))))) (q (q (q (q (q (w 0x211c2ac88429af7 0x1c4c23b88169afb 0x1c4423b88149aff 0x15c50883a89b03) (w 0x360e2ac87a09423 0x36161598211066d 0x2f8c16a80470225 0xf861f084f69b0f)) (q (w 0x13de60783490745 0x164a607c1fd0749 0x323c1694d8989ce 0x75c6414c8f821a) (w 0xd2c1aa8bbe9b17 0x15c4f14bbf869e 0x3636593850493c7 0xbe40e9889717a5))) (q (q (w 0x363e210866297a7 0x35a6c8c45d1b0d 0x359419c4d93816e 0x36560b883389acb) (w 0x80a6cbc1b10415 0x1cc16c4d999996 0x367611c82d09b37 0x367e6a181ef0a09)) (q (w 0x27d26d0c2190a75 0x1cc246cc4b311b2 0x36626d1c7330a46 0x1cc4293871b03ae) (w 0x368c10c853b037e 0x1c6e17c82f7190a 0xe0c54683490d6d 0xac40b6833c9b33)))) (q (q (q (w 0x2f7425a85a89b4b 0x108405089da97bb 0x8a413949db8526 0x4242f984669b4f) (w 0xc9c47689f48213 0x2ec05f86d48be7 0x3c00986d491db 0x1b5637480090dd2)) (q (w 0x3741d789930589 0x5fa4c9c46508c2 0x1c1a6d4c0130012 0x5144568dab81be) (w 0x36be0bf8a0a9b5b 0x66c009800f0012 0x338426985731af2 0x199619b82170cca))) (q (q (w 0xc3c0cd8d791b5d 0x134429a4daf8616 0xc2c0048db1899e 0x3a6d9c665061e) (w 0xc3c1858daf1b62 0x4a6d7cdb30cca 0xc2c1878daf1b62 0x86466d46658cca)) (q (w 0x36aa332c6651b5f 0x34cc29b4dab81da 0x19942d1859f0a22 0x1996293866a8b3f) (w 0x31fa699c2fd0b85 0x7241014db39a3a 0x1d6c3c84db5833a 0x2743714db78dc6))))) (q (q (q (q (w 0x243ab4db98152 0x1bd26ddc00f0026 0x1bf26dec0e301da 0x27c3d54dbf81c2) (w 0x1e426e0c6db0e3e 0x370e6dc86d9013e 0x37160d2809d0dd5 0x19aa40ec81d1b75)) (q (w 0x3c0098dbb8012 0xc2c19c4dc79056 0x31d60098c749b93 0x6963d081a5107d) (w 0x161c3d580a90f11 0x127425b4dcb8b0a 0x373e05482749b9b 0x326a6e8c0df17e5))) (q (q (w 0x214c51e4c9b83a6 0x375614683249ba7 0x2be05780b902fd 0x30da05cc527103d) (w 0x191c3824c37876a 0x12f2323c8090ff2 0x11dc47d4dd7888a 0xdcc56848fb85ea)) (q (w 0x58c46a4dd9965e 0x187630e84549bb7 0x37763c88dc316c9 0x5520d6c1ad0411) (w 0x277c3e14ddf82ca 0xe8c1b984bd02d6 0x378e42888ac9bc3 0x57c3fc86390e4e)))) (q (q (q (w 0xdcc25e84891bc2 0x1a7c6e14de18746 0x1c9c28580df027e 0x8540b2816d10c6) (w 0x19042fe89df0f86 0x1c1417685b70d9a 0x2e7c286844d1bc2 0xdcc25e84b708d2)) (q (w 0xe8c1b183750a76 0x4fe3ff87d9074a 0x1fea431c5fd1159 0x11e43264de1875a) (w 0x29c61778a709bcb 0x379e0aa80f511bd 0x277a5fbcbf702a5 0x11e43274de98c72))) (q (q (w 0xe24285464f88f6 0x379623d8de49bd7 0x1fe26f6cde11005 0x3e446f446188c2) (w 0x37c61bc8a5c9bdf 0x37ce07b815f17ed 0xb1249fc0f3127d 0x26842d94df58392)) (q (w 0x182e30581749343 0x8da6fbc051040d 0x6c41044df98706 0x1a8c1dc4dfb80ae) (w 0x18e4211846f08f6 0xee61928a831346 0xf242aa850108cd 0x37fe0768aec9bfb))))))) (q (q (q (q (q (q (w 0x1fe41c180570749 0x38063e181c91bfe 0x27b2701c0e90b91 0xe0c23249ed85c6) (w 0x1fe424480dd1c0b 0xb8c4f682c301da 0x148c4d64e078392 0x174c05381469c13)) (q (w 0x193c428862d0586 0x24ac19289a30c72 0x1e443a687fd0fae 0x1a5a705c7c305c6) (w 0x111c38246018c02 0x111e1718e0713da 0x37f234bc4ff0749 0x18b446f82c301ba))) (q (q (w 0x37fc31c8e010ff2 0x7243e182e3064a 0x15fc393892b03b2 0x24ac22387c293db) (w 0x7242ab8e0b0ff6 0x111e393857f13da 0x1e442238c511009 0x111e0e487c305c6)) (q (w 0x27b6109820f0c09 0x2ab2223c4470f55 0xde41c187f901da 0x29845cf83a698a3) (w 0x1adc1ac813e9bfb 0x148c400413f8fb2 0x38061bf85069bff 0x14545fc4e078a26)))) (q (q (q (w 0x38361ba8a8c9c17 0x16dc234846f08c1 0x142c28385510a1a 0x18ec479892f18a2) (w 0x118617183250c72 0x89c23a84731729 0x23cc1608a5d08ae 0x3b41bc853f0c5a)) (q (w 0x4fc1c187f91bd2 0x200c70384610ff6 0x26b417187fd0a46 0x1e442bf892b0a7e) (w 0x37a25cac7270f86 0x1fe407682c10c5a 0xb8c593850b0706 0x1f0c3c888050452))) (q (q (w 0x2e563938b9518a3 0x2f9a477c8ef0b65 0x2a0c4d18e0f882e 0x384640285ab1aa2) (w 0x111e3d584471729 0x2e561718de31391 0x18cc709c5db1159 0x385e0768e158582)) (q (w 0x11bc2db850d1bf9 0x3744b78a869bfb 0x82c51a8c469c33 0x386416181c91c37) (w 0x1fe46fe87fb165e 0x148c40180590ffe 0x18b44978c811002 0xb8c19286390c76))))) (q (q (q (q (w 0x24aa70cc57f00b2 0x1f0c70c8e1d8afe 0x387e06e89569c33 0x18b46d382c10132) (w 0x26de4db82291216 0x56c46e4e2185c6 0x27da711c0dd150e 0x18cc3398aad06f2)) (q (w 0x388e3fc8e230582 0x1fea712c0591901 0x10dc7128af31c46 0x162c710828d0dc6) (w 0x2c9c291880316f2 0xb8c3ec87ff1002 0x38643c888050452 0x11446f4e198f86))) (q (q (w 0x2ac07981509c43 0x386670c87aa82a3 0x33247104447888e 0xc6a710c073040e) (w 0x370c4ac833d02ce 0x9d40c8818f192a 0x724470819d036a 0x17dc31788eb0586)) (q (w 0x16ac02b88ad0bea 0x1812470c0ed042a 0x1fec0b68da514ea 0x1b0c4308dfd1b86) (w 0xb0c319862d0bb6 0x238410381c903a2 0x1eac3c887ff01da 0x30e42db48e1842a)))) (q (q (q (w 0x17d4317892f0586 0x119c23480dd028a 0x14446f83c9046e 0x1fe41c18a11074a) (w 0x148c401821511c2 0x14fc3d5857f135a 0x14e465a85f491c3 0x37f60ec850a996b)) (q (w 0x238639388e1088d 0x388e2378a9110c1 0xf24713c0fb08cd 0x28441d2805111be) (w 0x33e471187f90706 0x5ac0b387fb1b86 0x148c40182150676 0x1c1429f857f135a))) (q (q (w 0x1eac47082db05da 0x1812470c727088e 0xac43024e23861a 0x2f2c19d833d061a) (w 0x12245de4e2982ce 0xea715c0df0e0a 0x2f365e68a7d04be 0x512716c16d19fd)) (q (w 0x37c3fd847d196a 0xcf416d870502da 0x1b8c10a89591c52 0x273429182931006) (w 0x111c3d58791135a 0x2384142853f0e4e 0x32d62fe814491c3 0xcec53a8cc51c45)))))) (q (q (q (q (q (w 0xecc32b4e2f82d6 0x2ab422980370716 0x17d4317895b058a 0x8a43fe846f115a) (w 0x3852718c0ed0f22 0x1eac07687910452 0x18145e58ddc9c2b 0xce4108820d050a)) (q (w 0xbb4382816b0676 0x38c43fd8e1505b6 0x200a70ac7ab01da 0x38ce10a8e319bfe) (w 0x23ac15f8db513a1 0x22e42fa85f70c5e 0x1e444e8c6e31b86 0xe4402f80829b6b))) (q (q (w 0x4840a1855d0abe 0x17bc2ed85b50b6e 0xb0465a86330d9a 0x38a438280df08fa) (w 0x27443fe87d70196 0x2a6202fc7910452 0x38cc02f87fb1c56 0x1fe43d587910452)) (q (w 0x1fea02fc8051c2a 0xa146db408393a6 0x201411483371c52 0x3772090c7ab0f22) (w 0x38ac0b58bcb163a 0x84410680830c0a 0xb6c17687050242 0x1eac70a87f900be)))) (q (q (q (w 0x834302405f900a 0x4867148bcb0422 0x388a02fc05f0e4d 0x238402f455d8612) (w 0x270c161405f888e 0x3b471587f88abf 0x238671984468bdf 0x311c29c84ff14e5)) (q (w 0x64402c82070412 0x274602f8dff1006 0x25624e9c1d10c09 0x274c0c781bd0636) (w 0x57402c82070412 0x30a258ecdff1006 0x16410449d393a6 0x2c7419e89d3037a))) (q (q (w 0x17c22385ab13a2 0x345429c405f91c2 0x111e0b28de11006 0x1f0c2bf892b08c1) (w 0x1c140b484618ff6 0x122423048e181be 0x3b43fc82bf0392 0x18b416080df0e0a)) (q (w 0x27463e182e30c72 0x72447084bb08c1 0x18e431682c1057e 0x1f0c171832713a2) (w 0xa3413944618442 0x242c23086e31b86 0x8843c883270c72 0x1eac02f87c305c6))))) (q (q (q (q (w 0x11840e48c5088c3 0xc9c31c862d057e 0x1f0c171805f0442 0x12a2230c7270f56) (w 0x29c2e444a981be 0x1d403c895691c3 0x118670c846093a3 0xbb406f847d1869)) (q (w 0x12bc0418db493a7 0x2c764e987050242 0x20c19b82851535 0x12bc3c88b1d05b6) (w 0x274c38281211b86 0x1eac02f82210e4e 0x1b040a14b1d88c2 0x95430245ef8bde))) (q (q (w 0xcec19c8211041a 0x30a416d85ee9853 0x1eac090816b1b86 0x1c9c230805f0442) (w 0x2a622f7cb1d0ff6 0x1c14176872701be 0x17c11087ab0bde 0x27464e882408bdf)) (q (w 0x2a6612b825512b1 0x11840b28083088d 0x95c4e844478bde 0x118402f84471852) (w 0x3824401405f8bde 0x118629f8213088f 0x17be18983150c09 0x111a4e8c3270f85)))) (q (q (q (w 0x84c4d44b1d9ade 0x3382614c8090bde 0x17bc10786050ade 0x7b40984c5188c2) (w 0x14fc628844683db 0x2c7629f8b1c888f 0x111e02f8809088e 0x2ba2628cbdf0a75)) (q (w 0x37c3e18d1585c2 0x48a6dac7270e0a 0x36de31d85ed01be 0x111e3d584471b69) (w 0x36d612e826301a1 0x14e270ac0df1a29 0x945ef45bb8b76 0x30a661487fa97bf))) (q (q (w 0x155c2b589bd100d 0xc82614cc290b8a 0xb8406f832190aa 0x17c58e88089c33) (w 0x148c6528802963b 0x12ea711c1bf1002 0x16e2714c49d02d2 0x33942fa4e2b88e2)) (q (w 0x84c5c686049c67 0x37fc71ac803041e 0xf6e1ed85689c6f 0x18122b4ce371011) (w 0x24ac3238d5d0ae6 0x37fc61e85ef1006 0x724101819d1c46 0x18b459c82bf01da)))))))))) (q (q (q (q (w 0x201411488091216 0x1eac4e4811d0f22 0x38c22f7c7c300be 0x171c02f88090a22) (w 0x17bc16d805f1012 0x111c393805f0ad2 0x311c27f83a88ad3 0x20241048e23040e)) (q (w 0x147430245ef80be 0x8a425487268c8f 0x1f0c1708791100a 0x1eac22385690e0a) (w 0x15a612b8a308953 0x1eac11484471009 0x385c3fc44478f22 0x14ea4e4c7270926))) (q (q (w 0x36dc4e84a3189da 0x11a439389c90e0a 0x27460768b3a9393 0x114c25983b30851) (w 0x17d4428895b0cf6 0x194c2bf8805115a 0x24ac147828b030e 0x32c3c8874d0ffa)) (q (w 0x274419487c301da 0x124c24e87f90ff6 0xb7c17082dd0e0a 0x11a439387c31392) (w 0x1fe44e883288767 0x3742329c28d0926 0x1c1417080df0d82 0x12a41d986e30ca6)))) (q (q (q (w 0x20243c887ab088e 0xece39387c300be 0x15bc0f784610c09 0x1fea223c5c50b8e) (w 0x21a453288091852 0x26dc40244618c7a 0x54463e8de68953 0xecc0a8c15b00b2)) (q (w 0xa3423083288ca7 0x3746fa44618dc6 0x67402c89570416 0x8a46d38c3d0132) (w 0x242c3168461100a 0x1b8c14683290c72 0x6744c88c3c88c3 0x2c7440280590412))) (q (q (w 0x194c23086e3051a 0x1e4402f87c30766 0x38840aa44618f56 0x4ea329c05902ae) (w 0x286410f43f187e2 0x7ac18b819104ca 0x2646230805f1012 0x255c23180ab07d1)) (q (w 0xb0406e8a870b8a 0x1e4422388050452 0x27cc31c862d05c2 0x20244c887050f86) (w 0x11843d583b300be 0x7d3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1425454),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1116972981198831736),(15,12619041175976855396434),(19,14564114486),(29,66498447197157976790245524),(30,13624508557),(32,96768768655499),(47,7896044233145682206806),(49,2332729673507802052770283804704802),(65,8265105221456888193110),(69,1139547609687883957),(70,58337349292467648046801043),(75,121508115734677),(87,7932973744041330139274),(92,15033172015),(105,62476231120297846563905720427876024386),(106,1139516821147631786),(108,7969822201690302128278),(132,986403777853776011),(136,878304192523108507),(138,981886983952629915),(139,14765744323),(144,7896075754493575372886),(148,1013416031312666777),(149,842269899086880907),(151,981847947531182163),(153,66498447071048940483936394),(159,596755108909031924323190489147),(164,190767348006934),(168,7895994680904189681750),(186,10847144907794660253702),(190,6457112614357087371398),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(195,14905419600110310195234),(196,873791246241448070),(197,873793445264703622),(198,873797843311214726),(205,107214464712872),(210,1116992771199459367),(212,179227241013254),(214,792729753027199111),(217,95668787273862),(218,100066833784966),(227,7416487435123968778406),(229,1342097980676988938),(230,1342104577746755594),(238,837765199746654346),(246,56826044448500371395133588),(248,869296444452053046),(277,11289920813158069854226),(278,11289920815357093109778),(283,120960977551507),(285,13490045063),(286,72846193171336169176498323),(287,1094477525197996179),(288,837769598330101906),(289,1089971177462849682),(290,1089973376486105234),(295,819754099772031030),(296,63140865398124028221031242144504447042),(330,1441220608355999797),(400,2398346976348290105366),(424,1805998431794724930),(436,23757373539),(440,9335174022963675021472),(445,181424519471114),(460,824246153117778006),(462,34760196392146838867107869),(463,76472675504789026187223188),(473,64684615736876563308986454),(476,1393961290849892344165628883266785428359315512),(477,12470512451469814947858),(478,4612231017211802386520),(479,1933451),(481,14362976450),(485,1089990970954121427),(486,981902380739747986),(487,1089988771796639890),(488,133055739748507),(489,1089990970954113170),(493,13724936103172250427444),(496,131957033353384),(500,4462660009175483986076123152982102),(503,1139540462862295197),(504,66498926925102680015872140),(508,1026938377013362882),(518,14698602650),(521,896316391606640786),(534,2535585957496681918855927258693666),(535,8412692696941886718105),(539,9187505488733100589209),(540,720663361620754478),(543,16175136973),(547,626471110239475273939752968278),(550,1654919),(557,73753441132047226266411154),(559,72846340947973834312057026),(560,544758301901304197518923636822),(577,2332704912893443004169322554933273),(578,616567287988934789903635005634),(581,9335079443522806939842),(582,8412710713539151020189),(583,986406529451647123),(584,1135039062661112010),(591,9335079443521531822237),(592,1558357077675171922),(595,3547447),(596,40213487741475958337156413652774354999),(608,96218408804491),(609,1859799),(628,2454431560583041301546289728946210),(629,1621357445551800360),(632,4612208489316382900253),(634,136355549880488),(635,14564376778),(636,136355079848104),(647,1639371844329504812),(653,9335174030106943537182),(655,1139531665762648237),(656,1135039063399170220),(660,1121502422705299616),(679,9039999100583060857002),(686,7896075762190894997590),(687,2213875024314985824278),(690,1163403),(691,19194404895),(692,139102986346675),(696,626472924218563573681246240962),(699,9150688575525389566132),(700,1135026963334570077),(701,1026942225639629000),(702,626472622208469602207538938050),(719,139104932995265),(723,396364600662286361),(726,1414215499172503594),(732,12765561280206010277917),(733,1139545412073922736),(740,14351864145614343323654),(741,14698143883),(742,14315123789751604543522),(743,2312442300355490579888528234397714),(744,14942159955973048975366),(745,123615100291544634567647238),(746,15089887040847405711394),(747,309521584070576447955929595929),(748,3481903),(749,3514655),(750,3547451),(751,37782916774058281973399612),(756,3449113),(757,3547417),(758,3416349),(759,586848263015628180283934752854),(760,3547421),(761,4612231017210392879164),(765,23018872888),(766,3547423),(767,14499591230488700059682),(768,277331515718200797126260490274),(769,1769969634775760962),(770,963869287847886934),(771,3187043),(772,131956429209654),(773,14352026281799475060742),(774,3350823),(775,247603725590029681966163705866),(777,3350827),(778,3383599),(779,8264857497636577525856),(780,3186995),(781,3219763),(782,27808651491857247890653210),(783,11326598117525976858630),(784,15101296729),(785,1013416031648415897),(786,20871110678),(788,11585118278274758623261),(789,3350841),(790,3383611),(791,3416379),(794,1711498158918041660),(795,80273610948675),(800,3547457),(801,3187015),(802,247613398103490317664657686534),(803,76473450488739594815995990),(804,1787984033285242946),(805,3318087),(806,1824012830304206914),(807,15053106169082507141186),(808,3318099),(809,7895999193300111450198),(811,450406147326304266),(812,2711851),(813,1139516821147566234),(814,711649014735487006),(815,788217906391629963),(817,12618090910408166268950),(818,80273610948655),(821,80273610948710),(822,2842945),(823,23287029786),(825,3514715),(828,1089951383434608754),(832,7969714103204348854407),(833,1080944184179867760),(835,702641815480746012),(836,136355079839911),(843,15906201742),(844,1062973769357050028),(846,2040035),(847,1859767),(848,2482463),(849,3383667),(850,3416435),(851,3449203),(856,136355885326525),(859,117661301801154),(860,123708817064096),(863,29058670652),(864,1292566082363998234),(866,207262304403512),(867,1026919683100868776),(871,23689682970),(874,810742502202212376),(875,75264524646614667106132162),(891,10551947485560669724697),(892,4612122917624928018491),(897,123708816752797),(908,1441187618846343197),(909,869298644481982494),(925,129755929501835),(926,123709756686541),(927,819735405792378934),(929,837749804301860922),(931,864771402066083904),(932,132505983885488),(933,9298172442927036965020),(935,1747451636638908482),(937,981864992377716826),(939,1008886590141939808),(941,252231819058208793),(943,4464634531228745654297),(945,157236001497113),(946,120410886217922),(948,1135006073687965820),(950,8043492053604476100638),(953,846779546028163211),(956,12618090910408166268998),(957,1094495119531794579),(958,4612122915974116999197),(959,563003285641371677),(960,15237528569424879747159),(963,9150404751430072582169),(985,837768498281513018),(1038,1008905284121591904),(1052,76171477310752275358351477),(1063,1966254),(1064,3383583),(1065,2629919),(1066,176473696845846),(1067,15168258187),(1068,1117015863091576921),(1069,11437373169657520209951),(1070,19260776508),(1071,9150666047626010296409),(1072,1288079525166702614),(1073,238050374803487),(1074,29058670648),(1075,35737886253078),(1076,3449209),(1077,3088705),(1078,544999333566095416),(1079,8264979067335235330075),(1080,34760196396652087829258262),(1081,4464634536726975152184),(1082,13872496542763753201752),(1083,981886980193509403),(1084,2892063),(1085,23689682966),(1086,3088695),(1087,2892091),(1088,16106963041),(1089,131951999328286),(1090,544999332492353592),(1091,4464580488581832212536),(1092,14765744338),(1093,1933507),(1094,1654855),(1095,13557260427),(1096,102816082608270),(1097,136355549806712),(1098,128106058031264),(1099,1094478076094898346),(1100,8855419025868775497821),(1101,1080983767806124125),(1102,720663362090983566),(1103,10551947485560669921311),(1104,8855139778499468304443),(1105,1163335),(1106,770202401591640094),(1107,131956429242426),(1108,87971601784967),(1109,131954281029696),(1110,157236270161951),(1111,8965991420966902775942),(1112,968374535870169230),(1113,11437526296992653131814),(1114,1896081970556502072),(1115,1441220604597854264),(1116,157233854013465),(1117,136904298954967),(1118,139104596893867),(1119,2629947),(1120,4611978784842518511658),(1121,1013416029701980302),(1122,1013422627845570719),(1123,8154325639884241059904),(1124,16980517096),(1125,123709823656089),(1126,1571811251171459138),(1127,139104396001482),(1128,35738154688534),(1129,7121285487298574753916),(1130,123708548317337),(1131,9298010295745849467036),(1132,37783396492990289057349692),(1133,968361891486441614),(1134,96218006151322),(1135,963850593868234838),(1136,963137299869344482792256454666),(1137,3121439),(1138,3514721),(1139,2892097),(1140,1085473625417785504),(1141,3449143),(1142,6752224486891466080280),(1143,563013732344012860),(1144,707150362641645626),(1145,3383643),(1146,3579082731499056414794),(1147,2842939),(1148,2580767),(1149,37783211917454912755327005),(1150,1134987379708313724),(1151,10551947485560401289245),(1152,9335079445720152146073),(1153,9335079445721964413122),(1154,130305081319584),(1155,1139531664957218976),(1156,1008893737302753326),(1157,3383607),(1158,4464634531777360658488),(1159,2629943),(1160,292764214899187734),(1161,2810167),(1162,1292563883072208918),(1163,16980418780),(1164,3449175),(1165,2810143),(1166,3579060201952221806617),(1167,3383639),(1168,3088727),(1169,1292563883072307222),(1170,1089990963436904531),(1171,869298093920985248),(1172,1139516820342284448),(1173,9150548936445525671993),(1174,9150593984536427307062),(1175,3416445),(1176,9150593972441799458873),(1177,64684652643872754857623598),(1178,87971601793163),(1179,102815075917963),(1180,74961296747737513472761911),(1181,96768768688287),(1182,3247018808625449877526),(1183,720663362091032723),(1184,16980418748),(1185,842261101920067731),(1186,869297544769192109),(1187,1139516821147631770),(1188,846779546229497995),(1189,436899747295928380),(1190,864778549428609088),(1191,102816149790886),(1192,788217356300238987),(1193,842269348257251467),(1194,129755929600175),(1195,96217939001494),(1196,1085473625686343855),(1197,3416411),(1198,27506309415048039130251290),(1199,34760011924706101771681818),(1200,2066283061724846440470),(1201,9298028305192797995054),(1202,1085473625686253728),(1203,1139543209829310624),(1204,108863329386630),(1205,117661167575174),(1206,8412728724089369837728),(1207,1013397337870123150),(1208,14698619081),(1209,1966275),(1210,1134992872366907451),(1211,837755299443515453),(1212,8929061886975671803965),(1213,68916852301775236653883546),(1214,9335137994166119268546),(1215,869295345141883022),(1216,837756402579324955),(1217,869297544702107818),(1218,132505715417264),(1219,102816284008602),(1220,1135030266030686301),(1221,13557538989),(1222,1116994424628682904),(1223,27649384504),(1224,4462660009175594684557712833241174),(1225,544759813427198308464242081834),(1226,16174678125),(1227,132503567728809),(1228,14429569159),(1229,968361341596418201),(1230,864792845160399020),(1231,195),(1232,4612208495362153349176),(1233,4612208486566060326968),(1234,68916852360296740290715791),(1235,14020088505352482938909),(1236,131955757424726),(1237,131949046661206),(1238,7651246166),(1239,10134601863),(1240,102816753819802),(1241,1117015867454570701),(1242,37783396497499936804012088),(1244,1013412731167121555),(1245,34760233285634986286137366),(1246,13872496542762679066649),(1247,9298275992726473170974),(1248,9335169527061703000269),(1249,173175161962518),(1250,16710942806),(1251,8053899350),(1253,16711041110),(1254,8053997654),(1255,7651115062),(1256,176477723648031),(1257,4612122900030191558685),(1258,132506721984687),(1259,11208343687),(1260,13651153631026661179442),(1261,4464580488031405129753),(1262,21139824700),(1263,175930249584699),(1264,4612231017210325770269),(1265,11745443975),(1266,9298167940976341516444),(1267,27808651550416138681237526),(1268,819751350858604686),(1269,1116976274834137143),(1270,8892294512816187367510),(1271,1445688469694529562),(1272,76171218835662161023672476),(1273,175926223003677),(1274,14020088512500852293692),(1275,13557424287),(1276,16242204871),(1277,3121467),(1278,87971601760391),(1279,14020088509751603503133),(1280,15167873163),(1281,14698463374),(1282,15167774859),(1283,175929981149239),(1284,1589837195895308344),(1285,139104396001450),(1286,1666466560019808306),(1287,96216797241383),(1288,111062486999175),(1289,76473265962754263198695580),(1290,102816149790862),(1291,139102985822269),(1292,139104597450972),(1293,131951596675096),(1294,7084261359569871495198),(1295,16710811702),(1296,1116999922856960055),(1297,13651108582383788974135),(1298,9335169526511074648264),(1299,391843957598208031),(1300,14430060745),(1301,131956429144110),(1302,4464359791307088150553),(1303,68916704763853643288092819),(1304,136905372541104),(1305,103915594293390),(1306,96218677321870),(1307,596751783256097221841343791238),(1308,11585073225236054728730),(1309,132504104575136),(1310,1288077325875011610),(1311,1085473625686335657),(1312,133057014022241),(1313,139104597278893),(1314,14698438810),(1315,1013416029702013078),(1316,87420973473838),(1317,1693481561116835896),(1318,1139544860908855483),(1319,9150449786876590481433),(1320,8707854100274663620672),(1321,91819892490375),(1322,1094495120404332698),(1323,8412728729038447247554),(1324,7084252354570109820987),(1325,869298093987979421),(1326,12765561280205473407007),(1327,1080969475833340072),(1328,1117025214578589896),(1329,8412728726839155589314),(1330,123709823377565),(1331,9187505493132019597506),(1332,1715919842378825750),(1333,13872496542762007986201),(1334,113643639274792352479641625),(1335,8412728728488423030978),(1336,123617277192009961460531234),(1337,111063963394207),(1338,106115020226720),(1339,1080970025589129376),(1340,74960522106096258303393944),(1341,123709823656095),(1342,9150598488137598763160),(1343,8301904115868982468750),(1344,869297544030929050),(1345,37783396492985339442855992),(1346,990912329109119178),(1347,8043744272225300602907),(1348,4612172457769041363003),(1349,1163339),(1350,1794246),(1351,130307229155533),(1352,157786428899416),(1353,1288077324264357913),(1354,2842911),(1355,21139546138),(1356,1085473625216540847),(1357,252231819058208790),(1358,1441220604597829661),(1359,1085497268139204777),(1360,869298094524833945),(1361,3394610777814538117142),(1362,8412728726838417309849),(1363,226507516026905),(1364,134702725243050),(1365,1288061931101593622),(1366,12765709902292852490266),(1367,1269899),(1368,3579082731499056414746),(1369,4243161012903637934105),(1370,139103389311181),(1371,16980394189),(1372,102816283836555),(1373,15167996043),(1374,1544765462205054998),(1375,157236001693727),(1376,11437445235497895346198),(1377,307044495029306091031446962228),(1378,23018594326),(1379,396364601467592726),(1380,3247018808627060531226),(1381,97318457368710),(1382,1139516820946149533),(1383,5866744739803985289270),(1384,123709555220639),(1385,209463475404888),(1386,4612208495364301095000),(1387,4612208495364301086808),(1388,16107618358),(1389,869297544769020057),(1390,13557424267),(1391,824246703410593939),(1392,87421510402187),(1393,4464548965583463874585),(1394,10588976081698453446681),(1395,9335079445720152416409),(1396,35738154688538),(1397,132504104542368),(1398,562985691508981786),(1399,3514711),(1400,3579082729849721864214),(1401,123709554942105),(1402,15167995979),(1403,21476384833),(1404,122407096840658888262115334),(1405,14698619093),(1406,8412728729037172129949),(1407,117661167534155),(1408,37783396492986990186684445),(1409,132506990493869),(1410,599229175598864247485581377675),(1411,544755279439118144216222564490),(1412,8412728726288393060509),(1413,1139544312227045589),(1414,869297544366366874),(1415,851283146058317978),(1416,15101239456),(1417,869297544366383261),(1418,102816485294234),(1419,851278747542053002),(1420,14056936948707468443735),(1421,1418702609883824188),(1423,27917541402),(1424,414381199000330266),(1425,157236269932573),(1426,175926222970905),(1427,1982691),(1428,1715922041670549530),(1429,37782916774058281436413978),(1430,4612172457219889520669),(1431,13288988831),(1432,103366643802266),(1433,23287308348),(1434,13651153631026661310546),(1435,4612172457768705581082),(1437,21542199322),(1438,292766964886265882),(1439,544992735422586936),(1440,8892393559566422908984),(1441,810743601982406702),(1442,940872213068901049325681541186),(1443,981886983818403975),(1444,10551947485558790660121),(1445,1049435481946013865),(1446,3579078226249758515226),(1447,1139540462862344379),(1448,391848905467682847),(1449,1851531),(1450,940939013525403965817992208413),(1451,2535600816705940878192147867844633),(1452,1121523865061097589),(1453,869291496448458905),(1454,14020610960294868123708),(1455,120960977551387),(1456,4464503924089631793177),(1457,15168258157),(1458,34758794281953104282992662),(1459,1139544860908806301),(1460,1589839395187032124),(1461,1135039062661095628),(1462,12618009843415447429145),(1463,7158129430352400441490),(1464,7626953570371634206016490371997718),(1465,544983389170819097),(1466,33853944789823832900255788),(1467,13651113095330674655303),(1468,16175087821),(1469,111063963394187),(1470,981904030141407378),(1471,87971601694855),(1472,157234122448925),(1473,1017924578943811722),(1474,1085473625619144864),(1475,224307217752070),(1476,227052842377241),(1477,12765709898993713274909),(1478,139104395952309),(1479,9335169527061367455956),(1480,129757540491469),(1481,819751350858530950),(1482,562999985562935327),(1483,1139540462862213293),(1484,1139543212715376813),(1485,9335169527061367455961),(1486,3579082729848245280797),(1487,132506990485703),(1488,132506319544525),(1489,139104395796679),(1490,4612208489316651565116),(1491,1433739),(1492,986391685037965469),(1493,1585335794821431325),(1494,1117025214578589865),(1495,73146911988722182323912850),(1496,8929066404872709161106),(1497,139104395927753),(1498,846779545692643467),(1499,12214255663),(1500,8929215044004330766538),(1501,1094478076094881962),(1502,123709823656093),(1503,138554572824763),(1504,96218475913351),(1505,6899902026121131114550),(1506,436899747295649818),(1507,1139543211977023648),(1508,1585335794821455960),(1509,106115020071065),(1510,337597496985612415992382253595610322280600),(1511,1139544862318362829),(1512,819708464468508697),(1513,9335169500120043937965),(1514,8929070911221921120426),(1515,139103322202328),(1516,136905372410025),(1517,128106662256808),(1518,616567288136508743590943850657),(1519,128105319817359),(1520,864788446912536744),(1521,103366643761299),(1522,131956429013022),(1523,15101263965),(1524,111062352642186),(1525,1103514961828012178),(1526,960671696029296940649682370594),(1527,96218878623886),(1528,23689961528),(1529,1288059732078313497),(1530,120410079993883),(1531,7158183480144327598234),(1532,132506990272685),(1533,1139544862318100653),(1534,1085473625619234989),(1535,1679558),(1536,292766965087682586),(1537,1540279456911474763),(1538,8264825944946160115767),(1539,1558354328828919834),(1540,9298023808193931870364),(1541,8265136760399987286172),(1542,9298249016216001405142),(1543,111062554108075),(1544,120411087618242),(1545,9298023808193931911324),(1546,67707778714526292569571424),(1547,921139219441970303187357958226),(1548,873796744135131270),(1549,139104597016749),(1550,14698463371),(1551,65289890366482862352572564),(1552,7158124910807975280774),(1553,13087662239),(1554,118209245339783),(1555,72846045570359781772984472),(1557,1135039063399309484),(1558,968376734960574611),(1559,9335047917225567240220),(1560,15168397482),(1561,1418684464183353370),(1562,3394471157979148427290),(1563,111829918476942290041921591),(1564,13556883499),(1565,11409399883),(1566,11437499272096421175334),(1567,1139540460714762419),(1568,11585073225236054728746),(1569,9298240001317547622554),(1570,1080944184179867745),(1571,109413622153383),(1572,963870386017198219),(1573,1089992620221554834),(1574,1008906378531954727),(1575,292766965087748138),(1576,1085467577566945414),(1577,15638012046),(1578,8043496572600890507354),(1579,128107467563142),(1580,57128607994349596349423751),(1581,119311374540934),(1582,136905372827849),(1583,15168282794),(1584,292764765795901465),(1585,391848905736118303),(1586,12617969311018801094687),(1587,842261101920100502),(1588,8855274911783164182555),(1589,132506319167658),(1590,131956429291584),(1591,16107962470),(1592,76170628652458287556034715),(1593,67705675501939922743779378),(1594,8929251051358054056050),(1595,8412584591307564245127),(1596,564559297937638673671957897362),(1597,4612208486566060294173),(1598,788217906391621767),(1599,8412526042313250930856),(1600,1794190),(1601,7158183480145401471146),(1602,810742502202261534),(1603,76473487157030168680571050),(1604,9335169527061367193780),(1605,864790096045736000),(1606,864791740279365696),(1607,986399381686542483),(1608,102816753836205),(1609,102816753819818),(1610,101716571013289),(1611,995415378779332754),(1612,139104395583661),(1613,139103389049005),(1614,139103388950701),(1615,842269349196808334),(1616,9150566928848098377817),(1617,8264979100320718872634),(1618,139104396050608),(1619,968361891486474387),(1620,788217356300238983),(1621,4612122917624928157722),(1622,136355548954721),(1623,8929205985121787617370),(1624,846779545021571211),(1625,1139547611231781052),(1626,29058392090),(1627,869297544769216672),(1628,869297544567840928),(1629,124258371461295),(1630,842269347720315015),(1631,6899870501473763836039),(1632,1135028616763613340),(1633,9298172442926029996188),(1634,1121502421899878560),(1635,103366643802259),(1636,96768768532615),(1637,8892141388779454971934),(1638,8117274542246028476477),(1639,11678236702),(1640,132506319184045),(1641,1139516821147680944),(1642,1139547610761617589),(1643,139104060145757),(1644,9335174003719671251113),(1645,136905372336297),(1646,132506721837225),(1647,9335137974922652352681),(1648,139104597450940),(1649,34760011924705551143452694),(1650,1878051626175143962),(1651,1445706061947576346),(1652,9150422813659485626426),(1653,74959009283906837427200087),(1654,1008923974476701785),(1655,1117015863091470423),(1656,1085497267870949576),(1657,5829855740962542395422),(1658,869295345141883040),(1659,1279107512498880541),(1660,1117015867252736089),(1661,8929233021562488823895),(1662,1139516820946280621),(1663,8412728719690920362137),(1664,8892199937224012447774),(1665,1121520015226929305),(1666,56524034363536646295732371),(1667,846779546430816403),(1668,58639839069350577686372486),(1669,134702725243055),(1670,123709756276893),(1671,114852565094406981922816029),(1672,74960522106096258035064984),(1673,128106460790951),(1674,292766413452714010),(1675,869298094457921712),(1676,68613661539609205741576364),(1677,7121276478999942758446),(1678,16175112368),(1679,99517480624262),(1680,132503836156077),(1681,824246703410618515),(1682,11476779147),(1683,828762948696850455),(1684,15033311334),(1685,309521584070553929408976486426),(1686,37783396492990288788684829),(1687,37783396492990288788676637),(1688,824246703410593945),(1689,1139544861982597307),(1690,869295895300268189),(1691,13490184327),(1692,58639654547857848767987850),(1693,58639654556873845458075807),(1694,788216806007496734),(1695,11745288327),(1696,114852565094406981989916701),(1697,1135039062660710570),(1698,4624869764775942602002249773301894),(1699,8412584591307564245094),(1700,6789226075725204021383),(1701,6826119563322866843712),(1702,1116991675178483832),(1703,846824135148410040490903928854),(1704,9298249001915302977622),(1705,9335137993066876199067),(1706,1794183),(1707,57128644887837744104259734),(1708,7859263336086982803604),(1709,74962292980016535538368664),(1710,139104395591853),(1711,8043492070650799120522),(1712,96768768712870),(1713,1085473625417834557),(1714,554663937872674061764216971416),(1715,68915893012529460567990440),(1716,846779546229465235),(1717,55617340012340322191499411),(1718,1139543211641413819),(1719,16980517040),(1720,1139543211641372845),(1721,13651113095330339184727),(1722,76473708765689468830515373),(1723,68917073748281861346967709),(1724,124806650757288),(1725,8412557571359201657000),(1726,9298249016208954138736),(1727,9150566931049000927325),(1728,8929206002164486258781),(1729,9150404784419448447030),(1730,1121502422705234089),(1731,65893947393870761792094364),(1732,13872496542763753201720),(1733,873801694353686703),(1734,16242278570),(1735,103367622207080622914215958),(1736,547230857286301562250231775387),(1737,7969822202789545279623),(1738,67706967188409581290356888),(1739,824254950485901447),(1740,14698594504),(1741,842270998262898835),(1742,846779546565165203),(1743,1135039062660751530),(1744,132506721984681),(1745,16107421726),(1746,1013416030842986649),(1747,11437499272096421175318),(1748,68915929865476964667949194),(1749,981870484633411611),(1750,1288149350664855583),(1751,136905372475561),(1752,1974501),(1753,8892141388229699272872),(1754,851279846114009238),(1756,963853886832238615),(1757,68915413320611903080317030),(1758,711654509138894875),(1759,6862891406993494630427),(1760,7896044219949998620695),(1761,963870386016215063),(1762,5608057922228349820951),(1763,98967590600806),(1764,1139516820946329760),(1765,1094476967924981783),(1766,139103322177693),(1767,11437373169657520111647),(1768,10551803352778528759833),(1769,1445703312832978970),(1770,1441187618913443865),(1771,136904298463385),(1772,1013420430030397599),(1773,123708548309145),(1774,4340886311299181632979644197363738),(1775,1013416029702013070),(1776,123159664533590),(1777,227055258525727),(1778,14942425704640249831490),(1780,226507784462395),(1781,124259512172683),(1782,131956429471830),(1783,64684431138816591129526358),(1784,12766061180315008196639),(1785,8301908634863651774621),(1787,96768768688267),(1788,14765744275),(1789,100617126535303),(1790,124258371362955),(1791,14362222678),(1792,15839371434),(1793,963137300016918435382201303046),(1794,14765744282),(1795,16174915754),(1796,7651336278),(1797,16174669997),(1798,15638159561),(1799,15100256345),(1800,4908900261783526244102865926193208),(1801,235851351547935),(1802,35738087579677),(1804,2398342472748662759446),(1805,896316393150300302),(1806,8966081495708430155833),(1807,96217938968603),(1810,14698274975),(1811,986403780672331923),(1812,139103321694361),(1813,12765583798204147130397),(1814,8412728719690920632473),(1815,75263934269720270365499478),(1816,16107880534),(1817,1292583674616979482),(1818,76472675621885366284189782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577747,get4 s2577747 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577747 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20244c884470951 0x1e4414683b300be 0x1c1417083e90dc6 0xfa63e187ab08c2) (w 0x28cc4018b8d062d 0x17c4048dff00b2 0x171a223c3b308c2 0x17c40480590bde)) (q (w 0xfa622383e90766 0x2982223c56b0b89 0x11863ff8b2f173e 0x33e44d484ed1191) (w 0xca431f88e50966 0x1ffc3ec849f08d2 0xa340a8849d0ff6 0xfa43c881510dc6))) (q (q (w 0x17c40487c30766 0x2024288846082a3 0x3102230c3b300be 0x118410589cb0392) (w 0x84c02c8b2f188e 0x18e431683b30f22 0x54438282e1064e 0x1fec4d487c30f56)) (q (w 0x2a1c67389f288c3 0x17c4048461090e 0x1c1417083e908d2 0x11863e187ab02a2) (w 0xeb4254cd6f1005 0x118402f88090ff6 0xb0c0e4893a8bdf 0x2a1c19286390c5a)))) (q (q (q (w 0x202449585ef090e 0xb841f483b300be 0x1f0c3d581510e0a 0x28e44e543b388c2) (w 0xb8419386390c5a 0x17bc2438a870e0a 0x1e443d581510766 0xfa43e1805f1012)) (q (w 0x18e43168a3882a3 0x4840b58bcc8767 0xce40b68ddc8243 0xc2c2b78261100a) (w 0x1b8a1f4c30b0b8a 0xa14149833902da 0x1c1406f83e888c3 0x1c9c04184610242))) (q (q (w 0x83410886050616 0x3822090c791100e 0xaac31143e99bba 0x121c54383e90bdf) (w 0x20c2308121093a 0x85440187910e4e 0x844302830b100e 0x37644814121841a)) (q (w 0x48404181650976 0x20243d587d90ffe 0x1712041c15100be 0x714652412184c2) (w 0xc2c090833687d3 0x16ee2dd8a188243 0x17c40480831bda 0x37b41f486468c47))))) (q (q (q (q (w 0x17c40481210b8e 0x20c3118151066e 0x191e0b08b5a8c47 0x200c27386210b31) (w 0x17dc43488010b76 0x1c143d580df17e6 0x369437182930622 0x2024185830f0c0a)) (q (w 0x544311808300be 0x16ee3938791100e 0x200440185571b11 0x17dc1f488690b8a) (w 0x20240908bf30572 0x201c230833700be 0x37c0b686e30f22 0x16ec19d816b0e0a))) (q (q (w 0x1c9c31181510106 0x5443118a7b0f56 0x16fc29c8dec8243 0x484041805f1012) (w 0x374461787f88b77 0x12cc34285fd10c2 0x1e443718dc319f2 0x26a2311c7fb08d2)) (q (w 0xaac15886051aba 0x1eac2dd83370c46 0x20c0a8805f1012 0x20022ddc7fb0242) (w 0x139454f880309ce 0x12cc33f88690b32 0x191c3718cf90526 0xc2c18785bf0c0a)))) (q (q (q (w 0x188e40387fb08d2 0x16642728ca51bd9 0x33e4259867f10d2 0x188c19d81611272) (w 0x1e443fd85bb0e4e 0x201c0a8805f1012 0x16ee09084690106 0x1e443938e3317e5)) (q (w 0x194a311c6e308d2 0x18146d2862302ca 0x54416d830b061e 0x121c54387050106) (w 0x20242dd849d0f56 0xeea323c12100be 0x61c08f86510102 0x9d440082270342))) (q (q (w 0x256c47585b904e6 0xba42fa85f70bda 0x2fcc6e18ddd05ca 0x5b439386230dc6) (w 0x191c19d846102ca 0x121c38287f9150e 0x48423485bb093a 0x1eac3a687fd0106)) (q (w 0x54402f88090f22 0xc2c0454081900e 0x20e108820d0c0a 0x22e3fd859f1351) (w 0x17c40481510102 0x28e42bf8804823f 0xb6c04087910f56 0x38bc38280df1386)))))) (q (q (q (q (q (w 0x1c9c08f8da51b86 0x20c185830f0c0a 0x1eac02f88090102 0x3774402412182a2) (w 0xcdc2238d03050a 0x1c1439380df0242 0x204041811f1c5e 0x5443d5805f1012)) (q (w 0x331418786048243 0x4840b28a750676 0x17c4048083023e 0x16a2041c08102a2) (w 0x16f430282b309e6 0x240c220830b061e 0x16a2090c7ff0fb2 0x167c2b982ad07c2))) (q (q (w 0x1ffc3ec89030882 0x37744e5422786f2 0x89c3028cfd050a 0x36146818dc31546) (w 0x121c3fc8a870242 0x1eac393811f093a 0x2040a8805f1012 0x181208fc08308d2)) (q (w 0xcec19c820d055a 0x22c09081651b0a 0x5440408083023e 0x2e0a02fc05f1012) (w 0x2002040c38310ae 0x22e3ba80838a4e 0xe6c1b1405f80be 0x48629c8985023f)))) (q (q (q (w 0x380a0a8c62504e9 0x28c470422781ca 0x26f443e8da68777 0xab419c43e18526) (w 0x13ce53384bc88c3 0x16f625d85bb8936 0x188e06e8099148d 0x1522312c5270ee9)) (q (w 0x1abc1b4854507b6 0xf6e2e685d50c0e 0x482323cdc30e4d 0x1ec22d412187da) (w 0x161c02f445b8aaa 0x1a2c26a83688ca3 0x18f44348de50b26 0xee619289a30772))) (q (q (w 0x2012329c2e31345 0x1eac3fd82e30772 0x19446a887d70ffa 0x17ca1dcc8071012) (w 0x237a357c2e308de 0x2bec04880ff1b26 0xe0c5dc8465046e 0x17cc234847d0e0a)) (q (w 0x1fec02f86af0ff2 0x201440387ab05c6 0xa1414c86e30ca2 0xee640488070772) (w 0x10a630186690851 0x17ce0f281ef0a0d 0x1f0c02f85830771 0x18146908d748773))))) (q (q (q (q (w 0x2d02301c2a10552 0x201c142860319f2 0xa0a301c05f0b0e 0x187404c82db187e) (w 0x18145c684691546 0x144402f821303f6 0x35bc3d580ed0392 0xde41c187f90c06)) (q (w 0x32642888a0b0a06 0x180e393805f0d3e 0xfa2328c25d0b85 0x98432843e98426) (w 0x14445fc86050ca3 0x180e30188028cd3 0x462334c3e90cd1 0x56411e812708ba))) (q (q (w 0x7ec0fe8b8d0506 0x1ffc69d821313da 0x17c0ec83990fb2 0x282c2818d6f047b) (w 0x19a402f869f0a22 0x200c1dc87c30c06 0x180e2c1805e8773 0xee63ba8de10772)) (q (w 0xee2334c1c31191 0x5a467f43b98106 0xf0c70882990dc6 0x17c3ec87ff0b0e) (w 0x1f0c3d582e30772 0x2a1c23b8d2a8d5f 0x4fc1bc83830ff2 0x161c1e18705100a)))) (q (q (q (w 0xee402f87d90d5e 0x20243e187ab05c6 0x4fc2918802827f 0x1c1209fc8071002) (w 0x19044ef46af93c2 0x23ba3c8c6cd0e9b 0x160c09f48578a1a 0x378c3fc413f80be)) (q (w 0x1c1471486e290fb 0xc9c19482e10532 0x200429184a88dc7 0x21f431c86e28953) (w 0x1f0c403813f0772 0x194411e46e38f56 0x144450589ed0a06 0x1a7c29184a91006))) (q (q (w 0x1b8c393805f1002 0x38d4254423d827e 0x8f424388010a46 0x180c045813f0772) (w 0x8f624e8a64827f 0xee638885590e29 0x1bea254c28f0649 0x187c1164603851e)) (q (w 0x189c2ed8abe8c3f 0x21f614786e39b9e 0x2386426846f102d 0x1acc19285af0b29) (w 0x151e1da854691df 0x195a49cc1d51769 0x16bc2594035806a 0x26a602b820a9323))))))) (q (q (q (q (q (q (w 0xb4c16c81e70639 0x270e4288abe936f 0x2cec19449c98c72 0xd041a284049397) (w 0x5e4032861e93e7 0x187e145832880cb 0x35a53dc5270005 0x248c51e4a87882e)) (q (w 0x149c40849238152 0x2ce60288a34963b 0x210259dc46f0b69 0x327c0014b5b8a4e) (w 0xb5460482d8976b 0xa145134bcd83ae 0x30a620e84b29813 0x21c2617c5fd1645))) (q (q (w 0x1e1c36c4c3f88de 0x293c36e478793d6 0x2843694a4f93d6 0x31aa620c3fb1b86) (w 0x3c6d44c6b83a6 0x145c7004cc58336 0x23fc2388a908a2f 0x4c007811299ff)) (q (w 0x1a863508abe9a07 0x2112690c41d19fd 0xd943bc4d2b8a22 0x361648d8abe9a77) (w 0x35c263ac83318e9 0x1db439c4d89860a 0x1c3c07088128edb 0x331468182d89b27)))) (q (q (q (w 0x9dc0fb82c49b53 0x374614788669b6f 0x35c26eccc5d093d 0x131c2c84d71862a) (w 0x274450344c78996 0x3776170885c93a3 0x37863fc80a90f25 0x37ba6f1c5110b8d)) (q (w 0x1b1c6d44de581fa 0x379e538864e9b53 0x46a6f6c25b0d8d 0x1e226f7c005000e) (w 0xe2c01a4df581da 0x3f407c8756806b 0x380620e880081fb 0x1662701c0ad0cb9))) (q (q (w 0x1cc2708c28f083a 0xbfc6424e178a4e 0xbfc3024e218606 0x180e30187129c47) (w 0x38be127828f1a99 0x3c00480130d0d 0x2400986829c6b 0x7ac6ae4e37801e)) (q (w 0x3bc07885d09c73 0x38ee29387cc81df 0x149c3b74e3d8ede 0x38fe0f28cc48edf) (w 0xc3c6ba4e418386 0x30be61786749c87 0x3916187830b1af1 0x22b439c4e478432))))) (q (q (q (q (w 0x37c3604e498f7a 0x157a360c2ed028e 0x3b42af4e4b81be 0x18bc4758db69c9b) (w 0xcda6dbc5f50bee 0x17d44564e4f842e 0x3c00487529ca3 0x20bc71b4e538026)) (q (w 0x395610b8d5c9c6f 0x394a72bccc505a1 0x3c6dd4e53901e 0x396621387ba9b77) (w 0x35272dc1270b8d 0x25046bd8e5d998a 0x1bcc213884c9cbf 0x396672c86da9cc3))) (q (q (w 0x1c4a731c09f1555 0x107c4044e6588fa 0x39944264e678de6 0x39a615188e89ccb) (w 0x16d2735c41f0dd5 0x354640488071aa2 0x4c409b83f50129 0x4c61c18b82812b)) (q (w 0x4de0fa869f0101 0x39b618683091ca5 0x39be09b846f1639 0x39bc4258ab31031) (w 0x161c04f887b0966 0x390a09bc41f026e 0x144434c487b832a 0x39be43d8b271c87)))) (q (q (q (w 0x39c6331891b10c1 0x39ce42781f51cdd 0x7d42c18587026e 0xbdc5d48d94826f) (w 0x14546bd8cc5053e 0xe0c281850b09a2 0x4dc06584af0d3e 0x365634f8c0c9753)) (q (w 0x2ea62c383fb1752 0x1d643f2842d1079 0x149c216c8111082 0x204c61f88429ceb) (w 0x2ea473a4e77908e 0x2e325d4c41f0b0e 0xb4c662829f1aca 0x167c43d8d7b05a2))) (q (q (w 0x213c43dc2fd1282 0x7d409b8ba90b0e 0x2a325d4c0cb095e 0xbec0b84d6586ca) (w 0xa8c10c833d066e 0xfec06584af1b2a 0x2ea420f85871cea 0x8644274d95826e)) (q (w 0xa8c09b8d9519a6 0x2a8a09bc1f51752 0x392440c4ba986f2 0x1ef407688189b2b) (w 0x39e60fa884e9c93 0x4de09b85890105 0x39ee2c48583100d 0x393a73ec527107d)))))) (q (q (q (q (q (w 0xa8c66f4e4f861e 0xc3c60d487b90f6 0x226455888129837 0x96c1224cdf98d2) (w 0x14642bb8c1a84b7 0x328c3d6430f861e 0x2f162348bc48aef 0x38da09bc1371c2d)) (q (w 0x87273fcbcb061a 0xeb471b4e8183de 0x3a1629386ea9d07 0x4c3324e87826e) (w 0x1a642688009001e 0x2a8419e830d0432 0x3a260fa81671796 0x20f43868d2f107d))) (q (q (w 0x3a2e29387b51082 0x3a2c2938e01107d 0x161c34f884f1d12 0x160c0fa8e870b12) (w 0x274e4e9870c9c03 0x380409b82a51d09 0x7d42cf8e6e9c03 0x2aac43087069d13)) (q (w 0x7d4744884e9d17 0x39ca700c5871c02 0x160c73e4e7383ea 0x3a360bf850a9d13) (w 0xe0c4978b6313fd 0x1074259842d0cfa 0x1c34400847d0ab2 0x3a242938841107a)))) (q (q (q (w 0x380474382a515b6 0x2d8e2c48587164e 0x13c2385c70b1c69 0x3a1e2ac8e35883a) (w 0x279623289e508cd 0x3a261c1850b0596 0xd741c084911771 0x2d3c093865a8703)) (q (w 0x21ec10e8e8103ca 0xce40b88cd30b0e 0x86450d487b85fa 0x4dc25781f510f6) (w 0x21ee7008b6319a6 0x1145c68d530225 0x3541698cc51ad6 0xbf44a08bfd1af6))) (q (q (w 0x7d42c38b27109e 0x38045b1887b15b6 0x142c1c18d869437 0x76c5f44d5385fa) (w 0x160c6448d5309fe 0x286c0c88587164e 0xbf40fa887b15b6 0x2f4a43dce0116c6)) (q (w 0xa8c14f86d5054e 0x21ec1528b631c02 0x2d543fc4137826e 0x1eac40287051012) (w 0x23cc34285dd1cea 0x12cc33e892f0cf6 0x12bc67c84af1312 0x3c004866490f7))))) (q (q (q (q (w 0xc3410c869909a2 0x348c69a8339067a 0x1a6659381f502ba 0x21ec098c5cb0261) (w 0x1a6443dcb2703ea 0x161c09b85890b06 0x1bb420f88028d33 0x24d607a89349437)) (q (w 0x1a660fa8699109d 0x2d8e36d841f0f55 0x2fa6368841f0e09 0x91414180251595) (w 0x55c6918bcb067a 0x235a6a9c1610166 0x354c19c833d1b6a 0x1a6405981610b0e))) (q (q (w 0x2b7a34cc13703ea 0x57443d48d7820a 0xa941538587026e 0x25926a9c5890d32) (w 0x20ac6dd4965861a 0x4dc69189650a4e 0x1a646a982a3053e 0x354c43d81369aa7)) (q (w 0x1a6415282a70b0e 0x34f234cc5891cf2 0x2cc476487b80b2 0x31061348c4091db) (w 0xc3a69ec82b1a8d 0xd543b2430f832a 0xf0e1aa83c28ecb 0x35a262cc02518b1)))) (q (q (q (w 0x6540464d4780ea 0x354e0ca8d74811b 0x2dd2682c1031a09 0x13243004b758992) (w 0x25ee522897a8c03 0x34a6b4cd9105a9 0x58446d40d3898e 0x29fe0b28a7e9ad7)) (q (w 0x482046c15d0119 0x2e841c041219a3a 0x5c69688fc8703 0x76c696c6790d0e) (w 0x9fc16c82d305b6 0x161c2c18cf902ba 0x2fc0a58161095e 0x35d634c81370176))) (q (q (w 0xb4a6c8c3310a71 0x3a2402a8c8f0302 0x2c9c50283810706 0x5640ae84af0b0e) (w 0x4dc0858a451aea 0x10c5824dbb8d32 0x149c4158cc48087 0xb4c16a8219045e)) (q (w 0x3542700cbfd066e 0x24bc70082db1cea 0x36ec4c484b30cfa 0x161c2c18cf902ba) (w 0x4dc0b084af0d32 0xb4426886c69b77 0x6ca4c1c9830a0a 0x260c166828313ae)))))))) (q (q (q (q (q (q (q (w 0x35d459383370432 0x5340fa858717fa 0x380634c81371b76 0xa0c68e81af0011) (w 0xb2419882f71a5a 0x33e40ae8e0105b6 0x58425785870b06 0x40c0838bfd1aea)) (q (w 0xb2634c81371b76 0x347413d8c911cad 0xa8c14f8333065e 0xb262c486990592) (w 0x20e43858e350c09 0xbdc10c87691a9a 0xce419e82db05f6 0x2eac3854c91970a))) (q (q (w 0xe40bf82ce9aeb 0x54c04a802304f2 0x3dc17d8d2302aa 0x165435d88e51aea) (w 0x1da46a6883919f2 0xa8c14f81f10336 0x160c1348c91050a 0x2e1425781370b0e)) (q (w 0x2562c486990592 0x9e605f80bb02fd 0x29aa04ac0951cf1 0x1bb442288031afa) (w 0x9e40c082d88593 0x54c56f80230086 0x10e0858a4502aa 0x9fc0ac80551889)))) (q (q (q (w 0x8e46bd81db0432 0x250432d82d303ca 0x9e609b809505fa 0x9fe40885231025) (w 0x12cc33d88f308aa 0xb3428583791136 0x33e410e81bb0506 0x87659380dd095e)) (q (w 0x170c1ca85750949 0x14446b68cc50a06 0x2c9c10e8a0b0432 0x9e40a5810b17a6) (w 0xbf44a084af03ea 0x334c09b816102ba 0x331209bc583012a 0x9ec168414b83d2))) (q (q (w 0xa9c644814b043b 0x250409b82a3053e 0x397209bc09505fa 0xa7c5e982798d8e) (w 0x4dc19c85290546 0x4de04a82fd1282 0x1eca13dc0e31699 0x181463a870b073a)) (q (w 0xd5c53042a79ca6 0x171c2e183f3094a 0x39cc04a42cf8332 0x372204ac583026e) (w 0x161c04a4137853e 0x148c40f40958b12 0x2540b280b8873b 0x164426b85428a53))))) (q (q (q (q (w 0x257c33888690d4e 0x2e226bc3b508a6 0x2acc4094575812a 0x1c345ab86ea8ce3) (w 0x1a664c088111082 0x2acc2d38d651021 0x226e29387310dd6 0x226c4afc5271079)) (q (w 0x226c2108e849137 0x5b473e889b8106 0x160c2c385290aea 0x112e588844a8a53) (w 0x2d5e6618b4d897a 0x1eaa5e9c0bf13f9 0x2d544094c4599d2 0x359607187149923))) (q (q (w 0x35b63d684770df9 0x3dc22984770e15 0x363c04c8a4701ba 0xed4359891f11e6) (w 0x3534729860514d6 0x31d43b486d51072 0x114a6bac285053e 0x247c4798d8f0c46)) (q (w 0x11dc1da89f50d86 0x1b546a68e530c0a 0xbdc3858c750ed2 0x35d419c82db05f6) (w 0x4a47348b850086 0x12ec23487808087 0x18142108a6b0d66 0x1b5441c8d4d1ca6)))) (q (q (q (w 0xa1414f821718ea 0x4a473483390676 0x188e29485751cf2 0xd6c69b800f0cd5) (w 0xc6c6918527169a 0xcf40f581291cd2 0x347c141470b8a52 0x3164461478184ae)) (q (w 0x34d45ab48c3817e 0x10c31181290e16 0x1c2e2ba85291cf2 0xcb425e89850895) (w 0x14a42ba8e790252 0x632196c70b0c46 0x2d341e783530212 0x7ac686831b1622))) (q (q (w 0x4a419c833d1186 0x35e4098410991ae 0xddc5a6413183ea 0xcec0f984bd0a7a) (w 0x42414f8131042e 0x39a40948043065a 0x10e29485751cf2 0x42624b83f10971)) (q (w 0x1bcc3de86f71031 0x10c44d41298e72 0x2a92021c527107e 0x66c25e83c31056) (w 0xcf40f58e6905ee 0x16d2098c2a50672 0x25b4234836514d2 0xb6c5ad85590976)))))) (q (q (q (q (q (w 0x10f420b80990332 0x98c46a8db501b6 0x7ac40f81310636 0xce40418095067a) (w 0x10c15285290a4e 0x36e293883d1cf2 0x12242da8b191ca5 0x12f420b84bb08d2)) (q (w 0x157463a87691072 0x20fa098c2db1796 0x7ac40f813101b6 0x10c1528339067a) (w 0x25473c8e690a4e 0x39ba021c5830a52 0x39a44b381f51cbe 0xbf47374095826e))) (q (q (w 0x10c0fa8e79012a 0x10e2c385830a52 0x204204ac1f31a85 0xa06dc70d01c6) (w 0x107469641318422 0x2b43ab88df002e 0x4c60218130865b 0x1ca43958c3f0e71)) (q (w 0x353c1d68e7687e3 0x1cd2225c5f71232 0xfc6225814707e2 0x15142a384d51021) (w 0x208a225c5590b22 0x1a9c6ca844b1482 0x18cc31885db10d2 0x37041418221057e)))) (q (q (q (w 0xb6c71883f10132 0x148c41f43f199f2 0xfc4294c8450897 0xc6c0b3815d181a) (w 0x6ac10181c903ae 0xcdc0c781911456 0x253a1f8cb270546 0xc6c001853d8356)) (q (w 0x64402183f102d6 0xa8c0988337031e 0xfc611c81808263 0x10b22a3c1d71305) (w 0x35043db455d8a46 0x157442188470e1e 0x2624259867d125e 0x1bb404f8e768aeb))) (q (q (w 0x15d40ae855d0e66 0x20822aece3119f2 0x188e2ae839d873a 0x1a9e3d5841d0f5d) (w 0x38c22bac5751c61 0x1c222bac575083a 0x202c3d786f79602 0x15d441387fb1046)) (q (w 0x30343118aa10aeb 0x8342a38893164e 0x320a311cb27066e 0x1572385c1d7177e) (w 0xe742aecb27181a 0x188c199870b054a 0x14a40218a2b0262 0x200c21086ec8667))))) (q (q (q (q (w 0x200421086ea8c47 0x151c106870a8ed3 0x1eb2449c0031073 0x1acc48f8663181a) (w 0x3704210855910ea 0x1ef43dc87b70f6a 0x2c9c3dd86db0f56 0x200460686988f57)) (q (w 0x2c9c291883d0e62 0x24bc6068c908d33 0x2a4c2fa862f12b6 0x1bb463487330e1e) (w 0x1a6442188471006 0x35043794875964e 0x1eaa44dc6d10dde 0x224c3d5c52910ea))) (q (q (w 0x5ac0988043164e 0xcce199816502da 0x21d617c81d71a85 0x15d65938c0d0ae9) (w 0xc24186855d1039 0x21d4294857502ce 0x4c40218a2b164e 0x398c387455d8666)) (q (w 0x2d0a449c6ed0e66 0x1eac17b82f910ea 0x5b40b287ab964e 0x4c4199855d02d6) (w 0x256400141318086 0x347428a8c7e8667 0x256410a829f0a72 0x10c0988a3f0006)))) (q (q (q (w 0x80c0a78d568abb 0x34746b381ab12fe 0xc0b88331065e 0x157417d81310086) (w 0xa0c664832c91af 0x6ac1018041058e 0xb6c0018d1d1ace 0x235c17d8331065e)) (q (w 0xb1e2ae81310086 0xc196c4ff13ed 0x10c001893b0086 0x16cc23e83b891af) (w 0x235c0b8496d8b6e 0x4c42ae83310a72 0x80c62c8a3691af 0xc3463f81ab12fe))) (q (q (w 0xcc468e88d70612 0xcbc02182c70006 0x1d5a46bc1310aba 0x316405689839a5a) (w 0xb6c10480410506 0x1a5e34b8206946f 0x1fc27c83590795 0x142c1c181150a76)) (q (w 0x1444c18b27015a 0x28dc0d886970402 0x7cc18d826305b6 0x392c34341158a72) (w 0x264056865d0e86 0x10414181c918b2 0x197616d82030412 0x105c32e828101ad))))))) (q (q (q (q (q (q (w 0xc6c54c8263022a 0x59c4f8853903e6 0xb1c00188d702c2 0x10c2ae832f0662) (w 0x73c10e41158262 0x28fc4ac8d1718fe 0x359a140c2151a3a 0x85468e82810a7a)) (q (w 0xe8c62b853a8503 0x82427f8c59058f 0x26143a5465d8406 0x14ec34484f9151a) (w 0x16cc23b83b88e97 0x235e2d98caf0b6e 0x15644c1c2370cf1 0x26162db85b308d2))) (q (q (w 0x27c429c874b0cb9 0x854140855d065e 0x4c408a816b0006 0x2c9c2a341158086) (w 0x2c9c43a820d0422 0x4c443a833a8263 0x10c08a8a2b164e 0x352c2918e368263)) (q (w 0x834108831f053e 0xcbe2ba85288503 0x38dc2aec5231a79 0xce432ec3090aeb) (w 0x834108832f0502 0x2f2c2ae8e7e8e97 0x148c4158c7e8abb 0xc3451bc2a31c6e)))) (q (q (q (w 0x1d2c53a833b067a 0x10c5158131065e 0x10c0014131822a 0x21d41088838865f) (w 0x15d23a5cb27065e 0x346443a45758422 0xcec19e82f91a36 0x1d2e08a80430e96)) (q (w 0x16453f85651841 0xa0419c88c312e6 0x4c43a580430006 0xce410887ab022a) (w 0x45402180030502 0x84414083390cba 0x4540218003041a 0x148c5d386828503))) (q (q (w 0x19ac00883f88cbb 0x12f421e84430cba 0x6646da80ad016e 0xa9419c820d0636) (w 0xc10881310aba 0xa9419c80430e96 0x1cca140c1150502 0x200c37680590ce2)) (q (w 0x148c5198c0d1086 0x108444d455d964e 0xb2232ecd5119d2 0x197436488690a46) (w 0x157420b84b908d2 0x16434c42c985b6 0xc6c164883b1466 0x4c451b830d0a52))))) (q (q (q (q (w 0x29d4021874b0006 0xcf415282850676 0x36ca098c1150502 0x39a4001821514ea) (w 0x10c08a81311476 0x1c3473187308087 0x45640087b50dd6 0x4c640188930f6d)) (q (w 0xa06413841d1011 0x10a164c41d103d 0xc3449340438b0e 0x1976741881c8abb) (w 0x12f2021c5890085 0x303c283467182d6 0x1ed429187b68d33 0x1d2e29188408d93))) (q (q (w 0x148c6e347ab908e 0x20e606f82c0903b 0x1bf243ac4771a81 0xcba449c7ad1646) (w 0x84429e432f8b12 0x2c9c17e830f0a8e 0x14f62c38043065e 0x204a2a3c49d0975)) (q (w 0x200c421889909ae 0x204226bc523108a 0x2004492870d04f6 0xc2c133855709ae) (w 0x1b41ce86c9054e 0x25fc06e811900f2 0x1647128d3902b2 0x58467c897316a6)))) (q (q (q (w 0x2b3467e853d02ca 0x99e021884f164e 0x99c09b85750679 0x99e427804319fa) (w 0x99a153c1c9057d 0xc3c32e42678b0e 0x594151829f0086 0x38da185c58704ce)) (q (w 0xc2c494830f903a 0x10c133829f0546 0x148c6374267909e 0xa8e2348888853f) (w 0x12cc409830b875e 0x246433d8d8f0802 0x27c3b185f710a2 0x210c41087330dda))) (q (q (w 0x99c14f88451006 0x148c69444d799f2 0x204c1da8cde8aeb 0x1a0c2df82368cbb) (w 0x32040fe8057066e 0x19741c1850b0a06 0x15d440188431042 0x213c593826716a6)) (q (w 0x14f426b8167054a 0x107441042a58086 0x20fa26bc8451006 0x135c29188010592) (w 0x121c44442a5854a 0x100440882c9875e 0x2464375809f1b1e 0x20f439881150bee)))))) (q (q (q (q (q (w 0x5b40b58523107e 0xb2440941159bfe 0x27c48c8d8f0802 0x4c439986ed0bee) (w 0x45442288031086 0x99c29e816d02d6 0x1da208ac2a50086 0x2112098c44b0a46)) (q (w 0x5b408a81310c46 0x1a9c3dd4115854a 0x99e1d78b728263 0xcf208ac5870229) (w 0x33d418742a58422 0x10c08a81371252 0x36ac3944115909e 0x162408a41379b7a))) (q (q (w 0xb2610a8d6e822b 0x10e0218115065e 0x10208ac1cf1989 0x136c45a40418356) (w 0x14f60bf8d42865f 0x15d63e685230f9d 0x8e405d8d050505 0x19760f98be28c47)) (q (w 0x1a0c3b1c5230cd5 0x7545008c42903b 0x350c32e86829137 0xeb444d81d70a0a) (w 0x19762c38b27109e 0x11a42378df91021 0x210441e8763077a 0xef64278523174e)))) (q (q (q (w 0x1d8e2378ad31675 0x226e1c18491046d 0x1a0c44d87631025 0x211c6be82e3174e) (w 0x2c9c3648575077a 0xef6021865d109e 0x107445ac589027d 0x197402183bd1187)) (q (w 0x308c61043bd8b0e 0xb4c11c817e8cbb 0x2cc701492785aa 0xebc2348af09253) (w 0x1c3a4bfc46708ca 0x3cc44c4a2b973a 0x7646f54a37820a 0x75c11c82d8947f))) (q (q (w 0xde4451895c94d3 0x14c459f48a3874a 0x2a66183892692bb 0x1a0c578c0bb12ad) (w 0x2c061d6884f174e 0x2dbc51a85f3043d 0x34023803f008a 0x28ac3db4b198022)) (q (w 0x40c0798a371186 0x2c043e78b190d06 0x28ae1d6884f0086 0xeb43418a69109d) (w 0xed42c38842946f 0x246460184569603 0x22b42fa85f712b6 0x162407688031602))))) (q (q (q (q (w 0x1edc51587331026 0x31a43674b19875a 0x119423484930966 0x2e9c51b8b190706) (w 0x213c1d68a2b0e66 0x162426b43bd877a 0xeb425783bd146f 0x200a59fcaaf077b)) (q (w 0x2ac45808b438b12 0x3e408688131132 0x12bc51b8b1901ba 0xeb41de8b3f0d06) (w 0x2c045e288889603 0x2cfc341807b146e 0xeb45158733095e 0xef665683bd01ba))) (q (q (w 0x252a458c04d1161 0x149c3bb4a2b88d2 0x5e40bd85488eef 0x161c5938b5282f3) (w 0x1e064d8878082f7 0x18c54c84710e19 0x20f400a841d085a 0x1d643f2866b1002)) (q (w 0x5ec00185890a4e 0x142c1a58180885b 0x28de53481d705b2 0x161c0bd8b27085a) (w 0x10b43bb8810885b 0x1dde0568282885b 0x5ec5938a370859 0x28941b1442d8b0e)))) (q (q (q (w 0x2c0629387b4944b 0x10258cc6f91081 0x107473a40418426 0x282c0f38d52967f) (w 0xb8c3b14b6f9c86 0x2efe4208b9d8ab2 0x2c9c5b78b3f1169 0xef4021842d0006)) (q (w 0x2e7447e48b58b0e 0x2e763a387430cf2 0x21a43bc84db0b21 0x12cc33d867f123e) (w 0x1ee43de855908de 0x150a5e2c41d0f6a 0x19ec07686a3137e 0x301a601c4b31562))) (q (q (w 0x3b445685f512b6 0xd942708c030eda 0x11bc6ca4c03876a 0x247c2fe867b0966) (w 0x2bc460187790cce 0x22d45e2841d173a 0x10b4021813f02f6 0x301c5df87cc980f)) (q (w 0x10c09f8bc5083a 0x218c39a4bbf885a 0x11bc2598af10d0a 0x2e745e28bbf1096) (w 0x5ec45a813f083a 0x14e25dfc043085a 0x2e343d98c078426 0x1ee41da88f508d2))))))))) (q (q (q (q (q (q (q (q (w 0x2c9c288850306f2 0x245c6038012981b 0x1cd2607c511171a 0xed457888f314ba) (w 0x11a425988f50cf6 0xd2c0bf8c0d181e 0x1444505850306f2 0x4fc20e8bbf1932)) (q (w 0x22d40bd842d0086 0x212a0bdcb27077a 0x5ea45ac7d10df2 0x1d4a0bdc5870b12) (w 0x2efe58e8003174e 0x303610981ab0405 0xc6409c8b790095 0xf2a621c00d0462))) (q (q (w 0x21c621807f1ab2 0x2b45d284691312 0x2a0c14282990dca 0x12bc40c855905c6) (w 0x107440a87ad0f8a 0xb6c644407f827e 0x2b61108231057e 0xa6437282a10eed)) (q (w 0x4c29c81fb0652 0x19042ee80ad180e 0x11a40e484b30d0a 0x1fc60785111416) (w 0x2c740018bbf1c16 0x1f141de813f083a 0x5ec3d6880f0086 0x161c2c48b27085a)))) (q (q (q (w 0x282c0f38e428027 0x1240068b0480ff 0x5ee3b989268093 0x28dc118c3891609) (w 0x16243b7838994d2 0x10c3e68b270026 0x249c02482d48797 0x341184049948a)) (q (w 0x6fc56585368463 0x1dc27f82830366 0xa14234846308ca 0xb642ac8a83174a) (w 0xc332895f0472 0x12416d823116b6 0x2c9c1de83890006 0x1262c483cb0026))) (q (q (w 0xc2c4841d0105 0x75c6f540498092 0x4c5938049146e 0x14441c185028093) (w 0x2c9c00983bd0367 0xb6c51540498092 0x1245938080837f 0x11a456a42318026)) (q (w 0xe0c28184650a1a 0x32343ea83898ab2 0x26121e5cb270fa2 0x1194286846915a6) (w 0xb8c1c18ba70a06 0xf2c59383890f72 0x7f41e382c68713 0xe94233850b11fa))))) (q (q (q (q (w 0x2c9c1c48383174e 0xef400980490462 0x10c02488c30086 0x8c62868b9e8093) (w 0xef459381b30091 0xe8a009c5870026 0x2e743a94049973e 0x1f5423e86fe8367)) (q (w 0xe261da8caa858f 0x1d4c33c88fd11be 0x20f403188008797 0x149c3ac87e51022) (w 0x11544b68818885b 0x2f8c1bc850d05b6 0xc0eb850b0a0a 0x19f4479892f085a))) (q (q (w 0x3e42bc84b30cf6 0x2c9c50080dd0796 0x1f0c35788048797 0xa0420e87f91bca) (w 0x12bc02185890796 0xbd474343cb8026 0x19e447e874711be 0x40408686870b12)) (q (w 0x4c0218a010796 0x2abc00943cb964e 0x118e59f813e885b 0x15e455883b51169) (w 0x1f441c487d48d0f 0xff443186668713 0x212c39c83b51806 0x3cc1c486f91082)))) (q (q (q (w 0x4fc06e8bc50d0e 0x7ec34b85388713 0x215c28242018402 0x243414282830402) (w 0x20643d6855905c6 0xc1c487c5102a 0x1e41de8b2708c6 0xf2c21681b300e6)) (q (w 0x230c2c480130086 0x3a320d9c3cb0086 0x11a41c18389822e 0x1d1c1718559174a) (w 0x2c9c3a1867911fa 0xb1c17688d8885b 0x1e943e887d50dfe 0x118e17a84f0858f))) (q (q (w 0x1bf44ba82a31749 0x1dfc1dc42a388c6 0x21fc16142a38546 0x142c23481c90966) (w 0x1ef44ba83831112 0x1ec07d82c70546 0x2c9c50080dd085a 0x10c1e581b31186)) (q (w 0xd2c0bf41b38026 0x14445058a010a06 0xb2c1678c888547 0x3e459385111416) (w 0xef42578b270546 0xa0a163c1b30026 0x43415142cf850a 0x6cc5938013058e)))))) (q (q (q (q (q (w 0x194414142a3877a 0x14e422a81fb1ca6 0x12cc33d8c0711e6 0x1cc607841d08d2) (w 0x16240bf813f00f2 0x140c5fc83790696 0x14445058b6f1402 0x2c9c00980dd0086)) (q (w 0x7ee15183bd0366 0x2e342e380fb062d 0x2fe41a5845d02fe 0x282c5b78a010a06) (w 0x6cc15181fb0a22 0x4c1de8043164e 0x149c3c240138b0e 0x35320d9c013107e))) (q (q (w 0x11bc4268c99171a 0x106020887108d2 0x33e402085871091 0x254440380990166) (w 0x12bc00b81b31162 0x1060098817077a 0x104059caf10365 0x161c5938a3e8083)) (q (w 0x10400980170366 0x2e9c00b40418166 0x349a059c0130366 0x35340568aa30ca2) (w 0x11a40e4820106f2 0x303c5058503180e 0x382c4ef884d1a56 0x1eec709863f0c66)))) (q (q (q (w 0x10439b852b146e 0x2cc00680430fa6 0x205c59383bd0366 0x55a020c5870026) (w 0xdf453340ad82be 0x6ce0b585468167 0xb620fdc0590cb9 0x43c582420183aa)) (q (w 0xe5c5dc42a3801a 0xe0c27b42c786ba 0xe5e0eb821a86fb 0x1592059c34b0165) (w 0x37451c43b9809e 0x298c203873c8797 0x10b61148a2c880f 0x298a151c3850545))) (q (q (w 0x298a231c34b06fe 0xe8c53083490a26 0x13c625b843108c6 0x3312323cc410c8d) (w 0x361c285465d842e 0x1a5e53184bc8d0f 0x15f453183c50e79 0x14f2215c42b122e)) (q (w 0x1545bf453d8316 0xbd42ac89a28d5f 0x14f60c1853c8e7b 0x14d40e181e5072d) (w 0x12e21cbc5390a0a 0x41c341475382ca 0x7545c9476f8206 0x1dde2bf8bd48ee7))))) (q (q (q (q (w 0x1e1641787eb06c5 0x2062407ca4f0f15 0x3b422948579aca 0x21fe4308a9510c7) (w 0x22d607182ed0c39 0x21566ea809d10a9 0x128e1ab83590945 0x3212461c63b13bd)) (q (w 0x14ec29c84ef0a2a 0x25461cd8a60922f 0x9d24b6c28f116d 0x12f24c2c2910342) (w 0x5ac2de4a2b82da 0xa9615882a4949f 0x1872534c7870651 0x50a565c0e305c2))) (q (q (w 0xd5c6054915922a 0x2b562888a6095a7 0x2fca450c8a10f9d 0x73c3634b0581c2) (w 0x2c7616a82d3046a 0x12f259fc4350979 0x59c15c4b7f9aee 0x29de53b8a78973b)) (q (w 0x2b5232ec2190cb9 0x27ec3144ad59282 0x27ec4fa487590ea 0x8c1054ba58582) (w 0x2efe11c827d0302 0x11525e2c0231b2d 0x191c38e4c03952a 0x36c405946479b86)))) (q (q (q (w 0xa059c43309ee 0x11dc45a4c07842a 0x2c0e28a8b02916b 0x1012605c5fd028d) (w 0x38c30e4ac5958a 0x246e48d84048c3b 0x20043988a270f35 0x1c3417687b4981f)) (q (w 0x310e0888a449883 0x6d262cca57096d 0x36ac2af4c69804a 0x322647b85b898df) (w 0x31fa36bc6d70b51 0x3142159c2b3055a 0x80c1038025804a 0x80c5ef8206991b))) (q (q (w 0x50c4308dbe97bf 0x32ae23b8ba89923 0x334c17e82ad17a9 0xab44a08114995b) (w 0x334c17e8cd9195a 0x32b60eb8686822b 0x32be4568853116d 0x191266cc2f511a1)) (q (w 0x19e2033c3d900ce 0x19e21ecc15301e6 0x31d2322c0b10156 0x2ae266fc2b10556) (w 0x17f445c4ab9820e 0x33f62ca86bd19eb 0x54a1f7c51107dd 0x57c6334d0582c2))))))) (q (q (q (q (q (q (w 0x34360d8889098cf 0x60268bc6630f89 0x366a68cc9a900a2 0x4c3e94d1b8472) (w 0x15644908a6a9a3b 0x28d400749219b1e 0x114268fc1d5193e 0x1d1a693c66112b6)) (q (w 0x115a694c0c1017a 0x9742e24d2b876a 0x34d66c284049a5b 0x115a69ec2130005) (w 0x7f45f04d41952a 0x352e1c18c810a16 0x3e00780091a89 0xade15b82af1989))) (q (q (w 0x2f526a2cc5d07f1 0x8a45134d519926 0x120646684809aaf 0x23362778bd90b51) (w 0x1e2a5ecc2af0b51 0xb0a6acc6dd0142 0x203a6b2c1e303c2 0x12644e047878f0e)) (q (w 0x3b46a088ac901f 0x359e1da84529383 0x31bc3dc8ce30f59 0x2d1c4ab851b0c8e) (w 0xd9462b802b183e 0x4fc03f81fd074e 0xfd40e48cc519aa 0xb6c71c83631416)))) (q (q (q (w 0xde41ca8469093e 0x14cc35b85c10b86 0x13b4277859b0b46 0x1a742c1857f1b62) (w 0x1fe46485811ade 0x1d942888c5d0ae1 0x1fe6d8858100fe 0x1fc28dc5111115)) (q (w 0x3a2c64887ac80ff 0x166e0e184f48ae3 0x72a2d1c2931495 0xdc1c6837b0cb2) (w 0xb04431845703be 0x1aa42ee8673058a 0x77e07685490d56 0x5121bdc3050a3d))) (q (q (w 0x161c70e451f8bb6 0x1fe41be84b68b83 0x11a423e84770ff6 0x18ec2f681231012) (w 0xbfc18083230e0a 0x261c16880dd05b6 0x27b410a87c303ae 0xdf61c184668647)) (q (w 0x196646f8de51a0d 0x1fe646a8afd0975 0x2b6a46fc85d0285 0xc0c7114adb8562) (w 0xbdc17c86048607 0x81c634820285f3 0x24060b1890098d3 0x3542121c07d0485))))) (q (q (q (q (w 0x31be0f281ef1966 0x1152683c2490b9d 0x64452f4d5188e2 0xc0455485c294bf) (w 0x36160eb8a0a9aeb 0x361e02f8dff1006 0x196618189390cb1 0x32323fcc1690ff1)) (q (w 0x75c02f4939842a 0x36562c6858a9b1f 0x1dfc38289e30cb1 0x1b5c2d487fb082e) (w 0x14146498aa90a66 0x84c4f687ff0fb2 0x1966403880303ae 0x37fc4018cdb18d1))) (q (q (w 0x17c3e1865903ae 0x201c6c388091bfe 0xbe419b46599b2a 0x1ffc0e78cdb0566) (w 0x201c32c8939042a 0x37fc401805f1b2a 0x139443642f9964e 0x14d4403892b0cb3)) (q (w 0x196632c85348e0b 0x1f0c30285730e09 0x200c28885c30aae 0x17c30283011bfe) (w 0x202614988728ae7 0xcda045c2f90115 0xbf417cc219132e 0x37fc401805f0c0a)))) (q (q (q (w 0x37fc72a880290db 0x15bc2888d329273 0x37fc401893910da 0x6b2436c05f0116) (w 0x144432c493980ae 0x155c2b588071256 0x1f0c0458dff1006 0x16fc5d6492b90da)) (q (w 0x338450c858d0ffe 0x14fc4e68dff1006 0x1816302892b0116 0x21b430281910ae5) (w 0x32cc2ab87048ae7 0x15cc182851d17f6 0x17c0458dff1006 0x26b22b9c86d0f86))) (q (q (w 0x1816045853f0a4e 0xaec49981d717bd 0x1c1602f86050006 0xc8e19185c10115) (w 0x200c2b98c691826 0xc0eb87051bfe 0x15ce02f83030c0a 0x75c2b982131695)) (q (w 0x200c02f86050006 0x28245d545739bfe 0x1f646c78c828b83 0x2004312857300be) (w 0x8d40eb82d08c4b 0x1894302800313da 0x37fc401808b0ae6 0x8d4191457380be)))))) (q (q (q (q (q (w 0x854045805f13da 0x1dd202fcdff1006 0x200a02fc05f0c0a 0x17c2b98dff0a76) (w 0x269c61c82c280bf 0x13ec35b408b85da 0x1a74266834f14c2 0xa460c43238986)) (q (w 0x38fa2b9c891130e 0x181619d83390382 0xe9a312c023135d 0xdac6b7870583fa) (w 0x1f660ea89e88eeb 0x2f0c4ab80590ae6 0x34fc4ab47ff8f1e 0x1e8c19685c690db))) (q (q (w 0x1e2c36c8bd10df2 0x574092815b0f2a 0x1e4c08c815f024e 0x55c4368007000a) (w 0x22443c489a91a7e 0x2f0402c8c8100b2 0x21b602c8b92865b 0x38c6a8492b865a)) (q (w 0x1e8c62b88c89267 0x19ec1d68bc90f3a 0x2b3c02f8403123e 0xd9439f8099017a) (w 0xb6c50949978f26 0x11c445a861d0f46 0x27a63ca87930df6 0x27a4079899712ad)))) (q (q (q (w 0x7243ff87890f2a 0xe9c19681d90e7e 0x13fc1bf83791902 0x265e4958059074a) (w 0x2f9a44ec15f1139 0x1bec170861d004e 0x265c53f878b113a 0x32041d2879306f2)) (q (w 0x24ac0e481d90e7e 0x16419687ff0f12 0x6b610981ac865b 0x2e3a090c1210975) (w 0xeac3a7461d8a22 0xe9c1b9857a913b 0x364c22a492b874a 0x265e23484871026))) (q (q (w 0x10aa4f4c5f512b6 0xb6c2af442b8862 0x14642a78c1a93db 0x153e5938aba8a33) (w 0x6c45f188970d06 0xc1471b4a1383ae 0x284e0d58a130602 0x1a7c4c382cb1a85)) (q (w 0x284c0d5882f1af6 0x7cc34f85049427 0x5ea0f3ca1303ce 0x5ee0f381b10fd6) (w 0x5ec03c8abb0d05 0x79c44b8b270362 0x79c0e782d1039e 0x1a0c0eb8d9c8d3f))))) (q (q (q (q (w 0x20bc34f8d7b1292 0x6c40bd81e70356 0x7542c3854e82f7 0x32540f58e3683cf) (w 0xa0a2a7c25d0406 0x15c448421d843a 0x79c11c868302f6 0xa0c2a7821c83cf)) (q (w 0x5ee0eb817b03ce 0x2fc341876f0401 0x1a0a0f3c17b0176 0x5ec1058bc5007e) (w 0xbdc46f87ce8403 0x20bc3f58a33001e 0xfc06e873305b6 0x8040d581b10d06))) (q (q (w 0x346c04c81e705b2 0x234439941e782f6 0x2efc63c804d0f9e 0x8bc13e820b0406) (w 0x20bc3f582db03ce 0x79e0bd8d1b0132 0x9f4105803f177d 0x1fac0f382d105aa)) (q (w 0x349a0bdc1d702f6 0x1e920f3c779076a 0x1e7a100c7bb051e 0x1eda10ec7351592) (w 0x2eba117c81301da 0x10a13ecab903b6 0x244c6d340438b06 0x1a7e050854f8806)))) (q (q (q (w 0x154c69984fd01a9 0x25f403f44fd8a96 0x369c48788b6912f 0x243e2898d4491bf) (w 0x282c72181e51add 0x25261c38dfc9227 0x2c9c2918a0b1085 0x19a46b74a13907a)) (q (w 0x2b344d886048cd3 0x3dc18382d502ba 0x29fe1468c609433 0x2ae63cf85831091) (w 0x75c10381bb1121 0x2b3e3348c749577 0x18125a5c69d0a09 0x1d6a12ac33904aa))) (q (q (w 0x110c2be4b8f851a 0x2a469a443d887a 0x15f610786c68887 0x1f0a28dc51b12e5) (w 0x12641bd4bad9a2e 0x210466c870c86f7 0x286c4104baf8f9a 0x1f344688730977f)) (q (w 0x2f0e3b6872a9783 0x204a5e2c1d70a09 0x11bc43f4be790e2 0x10745d54c13876a) (w 0x6f44d88cc49837 0x318605084029873 0x1cc0ab4c79883e 0x55a641c05911ba)))))))) (q (q (q (q (q (q (q (w 0x344c29d4cd99a7e 0xd5c1918b7899b7 0x345e11d83f89a27 0x1646118ba71a71) (w 0x349e47984549a37 0x196c2b481271ad1 0x21fa06ac2fd01aa 0x2ecc4814d33876a)) (q (w 0x2ece6d884bd0976 0xb0443185411675 0x17d4317895b125e 0x218e23788ad01da) (w 0x34d639a809f10cd 0x1fa66ec4ef19b9 0x654643407f8b3e 0x350e02b823a990f))) (q (q (w 0x5626a2c30518e9 0xaa41414d5180aa 0x263a0d7c0b7035e 0x52a154c851051e) (w 0x2dc494414b89a2 0x24fe0ad893e9253 0x1dda163c39b058d 0x36c453047778b06)) (q (w 0x361e4cf86b69af7 0x25421c0cab50701 0x66c007495186ae 0x5de0bb860e801f) (w 0x31ba307c59f112d 0x111421e489783d6 0x25a60028968887b 0x347a033c34500cd)))) (q (q (q (w 0x3413e4c6f820e 0x345e0058d1684fb 0x2542009c58d0025 0x10cc215435f86be) (w 0x25460268c6e8857 0x12ea637c0b11951 0x13f422d4ca982c6 0x13f617e82d3149a)) (q (w 0x1c7268fc41d10e5 0x239c6144a1d943a 0x1c8439583251b1f 0x365626f81a8864b) (w 0x365e5e581670c09 0x9e26cdc0e30e11 0x2bd213cc2fd1282 0x23c437e4af58392))) (q (q (w 0x113c234847d08ca 0x28265048bc89b3b 0x144c29c8e410a69 0x2743c94db398be) (w 0x26f43d14db58dca 0x36ee413884d0de6 0x36fe36d82990f75 0x21ca6e0c1670ab9)) (q (w 0x176c45c4dc3884e 0x37260e88c689173 0x46a449cdad1125 0x27448a411b807e) (w 0x379650e87369b5b 0x2112100c2010f11 0x37ae3ce87cf051e 0x1ef20a8c09d02a1))))) (q (q (q (q (w 0x37f64ba86fd05ea 0xe601c811b0271 0x15f208dcaa70de5 0x3464105457d8426) (w 0x37fe02b89989a33 0x312e2328c4b08cd 0x2982544c2e31511 0x2de41d3860f06ea)) (q (w 0x14443348be103fa 0x1f0450588c91ade 0x13fc1024e018f96 0xdd427c8a610386) (w 0xe2c32b41c38d12 0x1a3e321868e840b 0x29ea0f1c1e30c01 0x29861bf86019976))) (q (q (w 0x52e281814b0a15 0x8a422b88f70589 0x1145c94e03876a 0x346c597802b0e8e) (w 0x1640ab81551906 0xde41b281e6808b 0x1fe20f3c3a5074e 0xb40be4e139b62)) (q (w 0x212a0bec8910206 0x2a43984d819b02 0xfb422f4e1d8f36 0x4fc021805e87db) (w 0x1b4c14c8736827f 0x30ce619862888bf 0x3162711cccb122d 0x31ec39040b38166)))) (q (q (q (w 0x10c4f0872098b3 0x38c647b8a3898f7 0x16e61768dbd0b72 0x340243ac22910e9) (w 0x5b419e833905ee 0xa146f282930da6 0x26d271ac7370e3a 0x14ec29c84e50a1a)) (q (w 0x390610a8a7a936b 0x1cc439c8469136a 0x1c9448189bf0e6e 0x356a725c7350e5e) (w 0x356e720833d14ea 0x1cdc36982931c95 0x316437a4e418e3a 0x395e29187329c97))) (q (q (w 0x1b4c1498e4b1c82 0x1cc439c8afd08d2 0x1c9448189bf0e6e 0x390638e87350e5e) (w 0x5b42f78d010675 0x34046d28c849c97 0x5b45c28e4b05ee 0x148c3998e3518b2)) (q (w 0x1c7443a871f1c82 0x1ce452b872908d2 0x1cdc3988afd0dea 0x1cbc3928903137e) (w 0x1ca439b8c7b0e6a 0x1bd4481873914ae 0x1cd4397872515fa 0xd8c1cd8b90970b)))))) (q (q (q (q (q (w 0x1cbc3928b2707e6 0x10cc2bd84f68737 0x2e122bdcb850e5e 0x18043984b918b06) (w 0x316665680028c03 0xed463dc58100bd 0x12f22dcc71f0b72 0x15ec25e4d018866)) (q (w 0x31a42998bdc9c83 0x32b45e28e231926 0x149c00188a5119a 0x1cbc3928afd14ae) (w 0x2e445c28731164e 0x39046d1857b0736 0x2e4438e85b90576 0x1ca42348735170a))) (q (q (w 0x1bd4481873914ae 0xe6e397872515fa 0x47c6bd457b8afe 0x15ec392872f1622) (w 0x1a1c27f8600823f 0x16dc38f82db0646 0x1ce452b8469134e 0x35ec2868afd0dea)) (q (w 0x1cbc39289030af6 0x1c841988c8c8b73 0x75c54e83230d0e 0x1bd439c8a571c6a) (w 0x161c366864115fa 0x1cc42dc85270006 0x1cbc39289030af6 0xc8c57a43318736)))) (q (q (q (w 0xbb46de8b2d0586 0x1b342ee83310e3e 0x1ca46bd850d0b72 0x2bf437a873914ae) (w 0x15ec39787251206 0xc8e6d1811f823e 0xed43bc80cd0809 0x25dc291870e819b)) (q (w 0x20aa198c6c905c2 0x240c3c2839b8a46 0x12564b98499092a 0x1bac5a480e11805) (w 0x1cc4408870d1002 0x364c33789968af7 0x79a2dcc487093a 0x161c42288430842))) (q (q (w 0x2c943ce41e78b06 0x2b442ba81e70c03 0x204c39983a106e6 0x19be2438469092a) (w 0x36c4343cba31205 0x19041a4866f0e5f 0x1ba4343466f8cea 0x1cba343c3490dda)) (q (w 0x75c3db482b8692 0x79c22a886d01c6 0x1ccc1d0836d0cde 0x125438788130b72) (w 0x1274234882b109e 0x1cca0f3c379090e 0xd2441785b91202 0x79c343872f0b73))))) (q (q (q (q (w 0x1a1a0f3c3790692 0x16e641583790b72 0xc9c16d8cc70661 0x38422a86750c82) (w 0x376c57387310aea 0x148c408870d0dd6 0x121c24e84690b72 0xe1c40e884f06f2)) (q (w 0x20ac24a835b06da 0x188c3ff45b98692 0xca41988285051a 0x1b22198c84f064e) (w 0x37407189570ae6 0xcc431c88f308aa 0x1c342bd81650aea 0x207442785231022))) (q (q (w 0x79c40140cb8196 0xdcc25e85b90196 0xe1c1d0836b06da 0x11a41bc882b092a) (w 0x32e1a48487093a 0x1a1c57382a90ae9 0x21143ce8ac90842 0xed4421857f0b0e)) (q (w 0x1ccc6c98b231642 0x11a438788131006 0xdac1b28487093a 0x213c06583a500b2) (w 0x79e1a4849506b6 0x1da45738dd10ae9 0x20fc3cd8e1d1592 0x2c84492857f0b0e)))) (q (q (q (w 0x1c34400873101c2 0x1640f385231022 0x12541d2835b06d6 0x121c24e8469109e) (w 0x20ac065834906ca 0x2fec2a58a0a8197 0x86c5f081eb1aa6 0x19a46b78b2f02ca)) (q (w 0x384617845483cf 0xcc6408870d0e62 0x23443d28aa3118d 0x19b422a437388d2) (w 0x1c8424ac0e3064e 0xdcc39486f50e3e 0x170c06b82db0132 0x152c3288d750112))) (q (q (w 0x35e40b78b270306 0x7f410782151416 0xcc4293800300ae 0x25f43078bb303ce) (w 0x19a42888379070e 0xe9c6d8899f1ade 0x11a425785ab0746 0x32c2438499093a)) (q (w 0x1ccc4f48b228113 0xcc4291870f1026 0x2cbc243849d08d2 0x32c1d18379109e) (w 0xa3c32c40898112 0x65c6d8821e8197 0x36f437e41e78326 0x87e6d587ad01c2))))))) (q (q (q (q (w 0xc9a0a4c14908a5 0x2884552433192f2 0x285c61b4373804e 0x1266352862f1472) (w 0x15ee372828d0f89 0x1c322dccdf50f25 0x1b4a311c70f0a46 0x178a337c7370842)) (q (w 0x92c04281a90c86 0x1a42f480cf07ba 0x10840a38b730bee 0xa4c04e875b003a) (w 0x1a621f8a62803b 0x1812125c2611a59 0x98616982d5046a 0xfe21eec2ad196d))) (q (q (w 0x2ffa21dc43b0882 0x243a205ca630816 0x28c41b1435d86ba 0x11064738bc8887f) (w 0x17a63ca89230e55 0x11342a88e270305 0xe0c5d3850b164e 0x82c4eb8b928d0f)) (q (w 0x10ae21584b68e5f 0x1ffe57d897106c5 0x23243ea855919f9 0x166427288ab084e) (w 0x1f4c2138cf50d7a 0x20ae36e87870f16 0xa417c4c30a15 0x149c29c886d83fa)))) (q (q (w 0x2c6c16148a589fe 0x233657e8a649157 0x240e6b786690435 0x25341e4810506f9) (w 0x253602b8002921f 0x1d1a4b8c7cd0a4e 0x25c41be803f01f6 0x27a60288a7a932f)) (q (w 0x25c44cb83c90e8e 0x1d1c1e4837c932f 0x1f524f4c97113d2 0x105c3e9807f0116) (w 0x45c4b31852 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1425454),(4,1026919682631073927),(7,8412526041763293757582),(9,100614307520609),(11,1116972981198831736),(14,299612320325515454207198724121),(15,12619041175976855396434),(18,1085467577566945423),(19,14564114486),(26,54981219147803),(28,36558191914900458220800452084559372427),(29,66498447197157976790245524),(30,13624508557),(32,9150566945894354174049),(33,1581239),(34,864787346461286464),(36,132506990493897),(47,14362787926),(49,2332729673507802052770283804704802),(50,282270278373146871828672757766),(51,247616118444883903609112182790),(52,72846340947976033670979778),(63,139104932995288),(64,124259512303790),(65,14362001455),(68,16980386013),(69,34714589245198585640604293996666172026027249999898),(70,869294244556415123),(74,9298240007367478976682),(75,121508115734677),(86,1013397337870090382),(87,7932973744041330139274),(89,75264524628598618926416066),(92,15033172015),(101,8892393559568301957175),(102,103367400738063147178860569),(105,7626493056676983223126425174900802),(106,626459019985033346628990541982),(108,7969822201690302128278),(109,981870487519322139),(119,122407096840672632358789126),(126,8264983604474263158880),(132,8301994203254759858316),(136,878304192523108507),(138,626472924439766858985140256943),(139,14765744323),(141,15201252107413974097985),(143,8892344074953620176926),(144,8892344072754194415776),(148,708177872841491411419981119575),(149,842269899086880907),(151,981847947531182163),(152,9150593984536695742522),(153,66498447071048940483936394),(155,981871590654828571),(159,14362820694),(164,3394610782210705539094),(165,124258371403944),(168,252231818252902425),(186,10847144907794660253702),(187,30225064158939170161885194),(188,203417369329699),(189,1080966727188471920),(190,60150959396328725181218954),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(195,14905419600110310195234),(196,873791246241448070),(197,873793445264703622),(198,873797843311214726),(205,107214464712872),(210,1116992771199459367),(212,179227241013254),(214,1085463728806281351),(215,824256599686324359),(217,139103321989277),(218,100066833784966),(223,995399428007985217),(225,614091105863390068435219505294),(227,7416487435123968778406),(229,1342097980676988938),(230,1342104577746755594),(238,837765199746654346),(239,284755831075894770665110487071),(241,33853944681724795848818722),(243,15369502897),(246,56826044448500371395133588),(248,869296444452053046),(253,788217355763269766),(256,9150449853955188408377),(258,54981219147786),(270,599217990968601104712714469402),(271,8043618172539943247899),(275,117570471193471488694116358),(277,11289920813158069854226),(278,11289920815357093109778),(279,8855419042361449373723),(280,132504641658989),(283,120960977551507),(285,13490045063),(286,139103321710749),(287,1094477525197996179),(288,837769598330101906),(289,1089987120515678387),(290,1089973376486105234),(293,139102986379445),(295,819754099772031030),(296,63140865398124028221031242144504447042),(298,8412584595705744941216),(301,1103514962096447634),(304,73450656126184428645122202),(307,950326047667380249),(316,9334921798841533825192),(317,3579078226249758760989),(318,8929066404871970963595),(319,16107913306),(320,9298167937122211668057),(330,1441220608355999797),(335,16107962481),(337,1089991520709730443),(338,869290946692645017),(339,1414224295265525810),(340,157788039290935),(345,75264044855604722401665196),(347,9187505471138766872729),(355,1090001416650145997),(356,139104395731119),(359,824256599484973113),(380,132504104698025),(385,7896057746692873887830),(389,14697603155),(391,131953476337832),(400,2398346976348290105366),(401,1013431425616298014),(402,4543735167950094162212434165039134),(406,100067303481398),(407,15532703502249109282872),(408,11807006180548987994177),(409,1085473625686343726),(424,1805998431794724930),(430,9187564041576241537218),(431,136355616891085),(436,23757373539),(440,9335174022963675021472),(441,5030602150373612557635042657116217),(445,1139534414541709485),(446,14698561690),(448,1089995369336193229),(452,68312426362018359441178758),(459,1085497267736543419),(460,824246153117778006),(461,1876081),(462,16107962464),(463,76472675504789026187223188),(473,11843327642267988451354),(476,1302667),(477,117570471175457090184601610),(478,1117024661265236065),(479,1933451),(481,1753293),(485,11585253399457786454071),(486,981902380739747986),(487,1089988771796639890),(488,133055739748507),(489,1089990970954113170),(492,599211341913680401271933157490),(493,503638508511097501600358499547805483597858),(494,1121502422638174368),(496,299616552599018869327990562838),(500,1139543209292456105),(502,72846340947973834647601346),(503,1139543211641364637),(504,7158178974346951868550),(508,1026938377013362882),(515,8412728727938801524930),(517,1026944424662982850),(518,14698602650),(521,896316391606640786),(532,297135835857889432578000699416),(533,9335065932174169137346),(534,36574249060222102396944409),(535,8412692696941886718105),(539,9187505488733100589209),(540,720663361620754478),(541,9187505493132019679426),(542,76473487341701395385958553),(543,75264524628591471094153392),(544,1445724206372970584),(545,391858252256043039),(547,1139547611231649980),(549,16643981425),(550,1654919),(557,9003105606939358675099),(559,9150296712868308394014),(560,1121502422705283232),(561,1026944424662982859),(576,307039356430458417006519009308),(577,2332704912893443004169322554933273),(578,616567287988934789903635005634),(581,9335079443522806939842),(582,8412710713539151020189),(583,986406529451647123),(584,1135039062661112010),(586,27808651491859996736970781),(588,8458391268877788209022059355234330),(591,9335079443521531822237),(592,1558357077675171922),(593,1135030266232520905),(595,3547447),(596,1441218405574606903),(608,96218408804491),(609,1859799),(611,206716307021912),(619,9150666047630171045977),(628,2454431560583041301546289728946210),(629,1621357445551800360),(632,9150670553429560754391),(633,9187505493131147100320),(634,136355549880488),(635,14564376778),(636,136355079848104),(638,9335151513209727836338),(647,1639371844329504812),(651,16980222122),(652,76473524118078357757075626),(653,2072771),(655,28789956634),(656,1135039063399170220),(660,16644964472),(670,9298239983722609852550),(675,139103321718941),(679,284752808613717738307371589654),(686,869290946961080477),(687,2213875024314985824278),(690,1163403),(691,19194404895),(692,139102986346675),(696,10552519497145680912406),(697,58639802121807689665331338),(698,16107700288),(699,8265123232005697019962),(700,1135026963334570077),(701,8043645190834743615543),(702,8892357563211104788655),(717,136355549880497),(719,139104932995265),(721,13873000948669119651865),(723,396364600662286361),(726,1414215499172503594),(732,8043618185727237677083),(733,75264044999739702894657693),(734,9187505493130475733149),(736,37783396443450692887576605),(740,14351864145614343323654),(741,14698143883),(742,14315123789751604543522),(743,2312442300355490579888528234397714),(744,14942159955973048975366),(745,123615100291544634567647238),(746,15089887040847405711394),(747,309521584070576447955929595929),(748,3481903),(749,3514655),(750,3547451),(751,37782916774058281973399612),(756,554652149554246349471216975898),(757,3547417),(758,3416349),(759,1013416031648391321),(760,3547421),(761,13557440685),(765,23018872888),(766,3547423),(767,14499591230488700059682),(768,11806997171147756806169),(769,9150404801458388541468),(770,8412584595705812050080),(771,3187043),(772,131956429209654),(773,14352026281799475060742),(774,3350823),(775,9335174030110702010562),(777,3350827),(778,3383599),(779,8264857497636577525856),(780,3186995),(781,3219763),(782,9335169527061703000276),(783,175926222970921),(784,15101296729),(785,16107405340),(786,1237127),(788,11585118278274758623261),(789,3350841),(790,3383611),(791,3416379),(794,1711498158918041660),(795,80273610948675),(800,3547457),(801,3187015),(802,8928940288138948984946),(803,963870386419859479),(804,1787984033285242946),(805,3318087),(806,1824012830304206914),(807,15053106169082507141186),(808,139104060121269),(809,4612208486566060318776),(811,450406147326304266),(812,8892393559568301957176),(813,1139516821147566234),(814,8892357570357997478059),(815,788217906391629963),(817,12618090910408166268950),(818,80273610948655),(820,16980517033),(821,80273610948710),(822,2842945),(823,9150296712869919252510),(824,123709555220637),(825,3514715),(828,1089951383434608754),(832,7969714103204348854407),(833,1080944184179867760),(835,120408268685469),(836,136355079839911),(839,2957639),(843,8412728725738905682080),(844,129755929518255),(846,2040035),(847,284752808613717738307371589657),(848,166581850529823),(849,3383667),(850,3416435),(851,8265105217604838694970),(855,10738720903),(856,136355885326525),(859,117661301801154),(860,123708817064096),(863,29058670652),(864,4611951758295274070038),(866,207262304403512),(867,1026919683100868776),(868,16107651130),(871,23689682970),(874,810742502202212376),(875,616567892931491473280401424568),(881,391843957598109727),(891,4543646026293627706599692049244219),(892,4612122917624928018491),(897,123708816752797),(898,108863530852523),(901,9298239980426826743983),(908,1441187618846343197),(909,869298644481982494),(919,100067303571598),(925,129755929501835),(926,37783396492987538466078749),(927,819735405792378934),(929,837749804301860922),(931,864771402066083904),(932,132505983885488),(933,16912449649),(934,238052656554043),(935,1747451636638908482),(937,1013430876934512799),(939,1008886590141939808),(941,252231819058208793),(943,4464634531228745654297),(945,4612208489316584456252),(946,14698594509),(948,963853891262005337),(950,9298140884736309698590),(951,8855279415932480438384),(953,6899902034916351762566),(954,9335137987018219708587),(955,1121499673859096746),(956,12618090910408166268998),(957,1094495119531794579),(958,4612122915974116999197),(959,563003285641371677),(960,467997858884264306003884032134),(962,1080980472493310064),(963,1116998272919207993),(968,209465354231867),(981,16913399932),(985,837768498281513018),(1004,6899902034916955766923),(1020,1026944423119003801),(1023,1026941126128009410),(1028,36574286124867380446683161),(1031,9335169527061703041229),(1038,131951194357894),(1045,614076294640189571752417296415),(1047,14430060714),(1052,11584825526706189361181),(1063,1966254),(1064,3383583),(1065,2629919),(1066,2398346975798534291481),(1067,9298140883638609731611),(1068,1117015863091576921),(1069,11437373169657520209951),(1070,19260776508),(1071,9150666047626010296409),(1072,1288079525166702614),(1073,37783175050993310567456799),(1074,29058670648),(1075,35737886253078),(1076,3449209),(1077,3088705),(1078,97318255845422),(1079,8264979067335235330075),(1080,34760196396652087829258262),(1081,4464634536726975152184),(1082,37783396492986988307603485),(1083,981886980193509403),(1084,2892063),(1085,96217066496030),(1086,4464503914743111925791),(1087,3394610782212584628246),(1088,16106963041),(1089,131951999328286),(1090,544999332492353592),(1091,4464580488581832212536),(1092,14765744338),(1093,1933507),(1094,1654855),(1095,13557260427),(1096,102816082608270),(1097,1288149352678916127),(1098,128106058031264),(1099,76473745411448850015985837),(1100,8855419025868775497821),(1101,1135039062661095571),(1102,1747451637511389250),(1103,10551947485560669921311),(1104,8855301932278463569979),(1105,5239285192883954139162),(1106,1085479122103296103),(1107,131956429242426),(1108,87971601784967),(1109,37783211921946417352228890),(1110,157236270161951),(1111,8965991420966902775942),(1112,7932924206644854997131),(1113,11437526296992653131814),(1114,4612095886679368613917),(1115,1441220604597854264),(1116,235848935399449),(1117,136904298954967),(1118,139104596893867),(1119,2629947),(1120,4611978784842518511658),(1121,228706807717947),(1122,1013422627845570719),(1123,8154325639884241059904),(1124,16980517096),(1125,123709823656089),(1126,8412728717491897098397),(1127,139104396001482),(1128,35738154688534),(1129,7121285487298574753916),(1130,123708548317337),(1131,7707939644315490162489976549113916),(1132,37783396492990289057349692),(1133,968361891486441614),(1134,96218006151322),(1135,37783174906860530037088278),(1136,9298276025712023183453),(1137,3121439),(1138,3514721),(1139,2892097),(1140,1085473625417785504),(1141,3449143),(1142,824246153117777944),(1143,1020159311048953521966351392824),(1144,707150362641645626),(1145,3383643),(1146,3579082731499056414794),(1147,2842939),(1148,2580767),(1149,37783211917454912755327005),(1150,1134987379708313724),(1151,10551947485560401289245),(1152,9335079445720152137881),(1153,1139543209762209964),(1154,130305081319584),(1155,1139531664957218976),(1156,1008893737302753326),(1157,3383607),(1158,4464634531777360658488),(1159,8966104013705023971392),(1160,292764214899187734),(1161,1139543212044009646),(1162,2066283055127776673814),(1163,9187564015185411948574),(1164,3449175),(1165,1292580927314640918),(1166,3579060201952221806617),(1167,3383639),(1168,309521584070549423609117614102),(1169,3209985700644520189978),(1170,1089990963436904531),(1171,58639839069354975732777094),(1172,824242854582894622),(1173,125359158403214),(1174,9150593984536427307062),(1175,3416445),(1176,9150593972441799458873),(1177,12765583798203610259485),(1178,87971601817739),(1179,102815075917963),(1180,96768768680071),(1181,96768768688287),(1182,3247018808625449877526),(1183,87421711753363),(1184,16980418748),(1185,842261101920067731),(1186,869297544769192109),(1187,1139516821147631770),(1188,15168037003),(1189,436899747295928380),(1190,9597673518),(1191,102816149790886),(1192,8412557569709665673355),(1193,842269348257251467),(1194,129755929600175),(1195,96217939001494),(1196,1085473625686343855),(1197,3416411),(1198,544997683224911928),(1199,16241279023),(1200,2066283061724846440470),(1201,9298028305192797995054),(1202,1085473624679514269),(1203,1139543209829310624),(1204,108863329386635),(1205,117661167575174),(1206,11806479223652350386231),(1207,1013397337870123150),(1208,105562713940032),(1209,1966275),(1210,1134992872366907451),(1211,837755299443515453),(1212,8929061886975671803965),(1213,8412701696994047139994),(1214,9335137994166119268546),(1215,66196141802114400809312278),(1216,837756402579324955),(1217,73148129640476875603099762),(1218,11437526317883373985814),(1219,102816284008602),(1220,1135030266030686301),(1221,13557538989),(1222,1116994424628682904),(1223,27649384504),(1224,12987070842172886155325),(1225,544759813427198308464242081834),(1226,16174678125),(1227,73450324080270456862335040),(1228,14429569159),(1229,968361341596418201),(1230,864792845160399020),(1231,195),(1232,4612208495362153349176),(1233,4612208486566060326968),(1234,68916852360296740290715791),(1235,14020088505352482938909),(1236,96218677297287),(1237,131949046661206),(1238,7651246166),(1239,10134601863),(1240,102816753819802),(1241,1117015867454570701),(1242,72844274448711835198390328),(1243,76169411027718040785748122),(1244,1013412731167121555),(1245,34760233285634986286137366),(1246,13872496542762679066649),(1247,9298275992726473170974),(1248,409872651033993247),(1249,227054990057503),(1250,16710942806),(1251,8053899350),(1252,176477455179807),(1253,35737886253082),(1254,8053997654),(1255,7651115062),(1256,4464521929141889982495),(1257,47152719110409457467015199),(1258,132506721984687),(1259,11208343687),(1260,13651153631026661179442),(1261,4464580488031405129753),(1262,21139824700),(1263,175930249584699),(1264,4612231017210325770269),(1265,11745443975),(1266,76170591763467142023053466),(1267,27808651550416138681237526),(1268,73450324080268807594893376),(1269,1116976274834137143),(1270,6973134995332050141206),(1271,1445688469694529562),(1272,76171218835662161023672476),(1273,188022327369750),(1274,14020088512500852293692),(1275,13557424287),(1276,16242204871),(1277,3121467),(1278,87971601760391),(1279,14020088509751603503133),(1280,15167873163),(1281,14698463374),(1282,15167774859),(1283,175929981149239),(1284,37783396443450693089165368),(1285,139104396001450),(1286,1666466560019808306),(1287,96216797241383),(1288,111062486999175),(1289,139104462651506),(1290,102816149790862),(1292,9335079428127496331421),(1293,8855401009271242760281),(1294,7084369466306188484638),(1295,16710811702),(1297,13651108582383788974135),(1298,76473708761178723988340930),(1299,391843957598208031),(1300,14430060745),(1301,123709555220633),(1302,4464359791307088150553),(1303,68916704763853643288092819),(1304,136905372541104),(1305,103915594293390),(1306,96218677321870),(1307,68311208714765065155330182),(1308,11585073225236054728730),(1309,132504104575136),(1310,1288077325875011610),(1311,124259512213643),(1312,133057014022241),(1313,139104597278893),(1314,14698438810),(1315,1013416029702013078),(1316,87420973473838),(1317,1693481561116835896),(1318,1139544860908855483),(1319,9187505493130476003485),(1320,8707854100274663620672),(1321,91819892490375),(1322,1094495120404332698),(1323,8412728729038447247554),(1324,7084252354570109820987),(1325,869298093987979421),(1326,12765561280205473407007),(1327,131954281717937),(1328,124258572787815),(1329,8412728726839155589314),(1331,9187505493132019597506),(1332,1441288232415461441),(1333,13872496542762007986201),(1334,113643639274792352479641625),(1335,8412728728488423030978),(1336,123617277192009961460531234),(1337,111063963394207),(1338,106115020226720),(1339,614090802156015483349516943512),(1340,74960522106096258303393944),(1341,1425511),(1342,9150598488137598763160),(1343,35737819144217),(1344,869297544030929050),(1345,37783396492985339442855992),(1346,990912329109119178),(1347,828746454143238233),(1348,563009333223759931),(1349,1163339),(1350,1794246),(1351,130307229155533),(1352,157786428899416),(1353,1288077324264357913),(1354,2842911),(1355,21139546138),(1356,626456299680560257235109888134),(1357,252231819058208790),(1359,1085497268139204777),(1360,869298094524833945),(1361,3394610777814538117142),(1362,8412728726838417309849),(1363,226507516026905),(1364,134702725243050),(1365,1288061931101593622),(1366,12765709902292852490266),(1367,1269899),(1368,3579082731499056414746),(1369,4243161012903637934105),(1370,139103389311181),(1371,16980394189),(1372,133048960958518),(1373,102816082632846),(1374,1544765462205054998),(1375,157236001693727),(1376,11437445235497895346198),(1377,307044495029306091031446962228),(1378,391858252255846422),(1379,396364601467592726),(1380,3247018808627060531226),(1381,27808651491859996669722653),(1382,1139516820946149533),(1383,9335142504910088929394),(1385,1008927827197239452),(1386,1139547061341454524),(1387,4612208495364301086808),(1388,16107618358),(1389,869297543762387097),(1390,13557424267),(1391,824246703410593939),(1392,87421510402187),(1393,4464548965583463874585),(1394,10588976081698453446681),(1395,9335079445720152416409),(1396,35738154688538),(1397,132504104542368),(1398,562985691508981786),(1399,3514711),(1400,824254949747802259),(1401,123709554942105),(1403,21476384833),(1404,122407096840658888262115334),(1406,8412728729037172129949),(1407,117661167534155),(1408,12482723887),(1409,16174891181),(1410,10551947467966604615705),(1411,544755279439118144216222564490),(1412,8412728726288393060509),(1413,1139544312227045589),(1414,869297544366366874),(1415,851283146058317978),(1416,15101239456),(1417,869297544366383261),(1418,102816485294234),(1419,851278747542053002),(1420,76166090208411872295133243),(1422,73450656103665879947215002),(1423,27917541402),(1425,157236269932573),(1426,175926222970905),(1427,1982691),(1428,1715922041670549530),(1429,37782916774058281436413978),(1430,4612172457219889520669),(1431,13288988831),(1432,103366643802266),(1433,23287308348),(1434,13651153631026661310546),(1435,4612172457768705581082),(1436,96218677321867),(1437,14020088509750865256508),(1438,292766964886265882),(1439,123709487841433),(1440,8892393559566422908984),(1441,131953677172822),(1442,940872213068901049325681541186),(1443,981886983818403975),(1445,16712040618),(1446,9150598488137263218840),(1447,1139540462862344379),(1448,391848905467682847),(1449,1851531),(1450,940939013525403965817992208413),(1451,623996741502664501104538255512),(1452,1121523865061097589),(1453,16912449583),(1454,14020610960294868123708),(1455,120960977551387),(1456,4464503924089631793177),(1457,7896044216647773003834),(1458,34758794281953104282992662),(1459,1139544860908806301),(1460,1589839395187032124),(1461,1135039062661095628),(1462,12618009843415447429145),(1463,76473708765689471380701358),(1464,7626953570371634206016490371997718),(1465,544983389170819097),(1466,4132561611054912127020),(1467,13651113095330674655303),(1468,16175087821),(1469,111063963394187),(1470,981904030141407378),(1471,68917073748280760425775261),(1472,157234122448925),(1473,1017924578943811722),(1475,224307217752070),(1476,227052842377241),(1477,12765709898993713274909),(1478,139104395952309),(1479,292764215704543257),(1481,819751350858530950),(1482,562999985562935327),(1483,1139540462862213293),(1484,1139543212715376813),(1485,9335169527061367455961),(1486,614076596982460083579682824349),(1487,132506990485703),(1488,132506319544525),(1490,309521584070553912365539541018),(1491,1433739),(1492,7489792475123534782486),(1493,1585335794821431325),(1494,846816881224440323224990384150),(1495,9298023790046821474326),(1496,8929066404872709161106),(1497,1139543211976966304),(1498,842268248410013742),(1499,12214255663),(1500,8929215044004330766538),(1501,1094478076094881962),(1502,123709823656093),(1503,8855446079355061403737),(1504,864777996719325206),(1505,9298167939323516395550),(1506,129757540212911),(1507,1139543211977023648),(1508,1585335794821455960),(1509,106115020071065),(1510,76169411027715291604025498),(1511,1139544862318362829),(1512,819708464468508697),(1513,100616052662407),(1514,8929070911221921120426),(1515,139103322202328),(1516,9187577554574280925337),(1517,128106662256808),(1518,616567288136508743590943850657),(1519,1049438780548047018),(1520,864788446912536744),(1521,103366643761299),(1522,131956429013022),(1523,4868318081494279149040043335278614),(1524,7895909108658951888924),(1525,1103514961828012178),(1526,960671696029296940649682370594),(1527,96218878623886),(1528,23689961528),(1529,1288059732078313497),(1530,120410079993883),(1531,7158183480144327598234),(1532,132506990272685),(1533,1139544862318100653),(1534,1085473625619234989),(1536,292766965087682586),(1538,8264825944946160115767),(1539,132504104607790),(1540,833213763510747167),(1541,29058392086),(1542,1085468127255675049),(1543,7896026205548133679154),(1544,120411087618242),(1545,309519770017737215012013072406),(1546,67707778714526292569571424),(1547,921139219441970303187357958226),(1548,873796744135131270),(1549,12987070844371909402653),(1550,14698463371),(1551,65289890366482862352572564),(1552,7158124910807975280774),(1553,13087662239),(1554,118209245339783),(1555,72846045570359781772984472),(1556,1585333595798208599),(1557,1135039063399309484),(1558,968376734960574611),(1560,15168397482),(1561,309512818472773875027528622106),(1562,3394471157979148427290),(1564,68915671633577930871070874),(1565,11409399883),(1566,11437499272096421175334),(1567,37783175050993312446734358),(1568,837755300987322429),(1569,986395533261389980),(1570,9150548933144977547322),(1571,109413622153383),(1572,963870386017198219),(1573,8929210537655118545042),(1574,1008906378531954727),(1575,292766965087748138),(1576,1085467577566945414),(1577,15638012046),(1578,8043496572600890507354),(1579,128107467563142),(1580,68312352435422230622732334),(1581,119311374540934),(1582,136905372827849),(1583,15168282794),(1584,12617969311017995788313),(1585,391848905736118303),(1586,12617969311018801094687),(1587,1013412731167154326),(1588,819751900950118568),(1589,132506319282349),(1590,131956429291584),(1591,788217356300263559),(1592,76170628652458287556034715),(1593,67705675501939922743779378),(1594,1089970077414260850),(1595,8412584591307564245127),(1596,12618009843414642122777),(1597,16711598166),(1598,788217906391621767),(1599,8412526042313250930856),(1600,1794190),(1601,96218006151315),(1602,810742502202261534),(1603,9335142475223409205418),(1604,11621863147636018077725),(1605,864790096045736000),(1606,1085467577567010986),(1607,986399381686542483),(1608,10552375365460568563734),(1609,102816753819818),(1610,101716571013289),(1611,995415378779332754),(1612,139104395583661),(1613,139103389049005),(1614,139103388950701),(1615,842269349196808334),(1616,9150566928848098377817),(1617,8264979100320718872634),(1618,139104396050608),(1619,968361891486474387),(1620,123709823377561),(1621,61357597441320861768589334),(1622,68312352435422231763599516),(1623,4612095881731566403615),(1624,846779545021571211),(1625,1139547611231781052),(1626,29058392090),(1628,869297544567840928),(1629,124258371461295),(1630,842269347720315015),(1631,6899870501473763836039),(1632,1135028616763613340),(1633,9298172442926029996188),(1634,1026919682631098536),(1636,96768768532615),(1637,8892141388779454971934),(1638,8117274542246028476477),(1639,11678236702),(1640,132506319184045),(1641,1139516821147680944),(1642,1139547610761617589),(1643,139104060145757),(1644,788217906391531655),(1645,1085476923818508455),(1646,136905372328105),(1647,8929093428119875035250),(1648,139104597450940),(1649,34760011924705551143452694),(1650,1878051626175143962),(1651,1445706061947576346),(1652,9150422813659485626426),(1653,74959009283906837427200087),(1654,1008923974476701785),(1655,1117015863091470423),(1656,1085497267870949576),(1657,5829855740962542395422),(1659,1279107512498880541),(1660,1117015867252736089),(1661,8929233021562488823895),(1663,29319808829440772280672285),(1664,136904298913952),(1665,564566551012904980684949651611),(1666,869282149592932502),(1667,2312442301262406305528384630046738),(1668,58639839069350577686372486),(1669,134702725243055),(1670,842273747377438855),(1671,114852565094406981922816029),(1672,74960522106096258035064984),(1673,1974477),(1674,292766413452714010),(1675,1026938377012887687),(1676,7158142941151282643090),(1677,100617059295383),(1678,9150449852302700060736),(1679,4464634536726975143992),(1680,36573585121568230725640221),(1681,824246703410618515),(1682,11476779147),(1683,1860037229746405402),(1684,7932964730244871307328),(1685,12765664862997775466522),(1687,37783396492990288788676637),(1688,824246703410593945),(1689,34760011924705550136500246),(1690,73145841771270547926614041),(1691,13490184327),(1692,58639654547857848767987850),(1693,12618469225971206258775),(1694,132503030800430),(1695,11745288327),(1696,1292583126337929242),(1697,13490315399),(1698,76473487166040116714340466),(1699,103366643605651),(1700,6789226075725204021383),(1701,1017933925195325608),(1702,1116991675178483832),(1703,846824135148410040490903928854),(1704,87421510402183),(1705,9335169527061702738093),(1706,1794183),(1707,4243142982560129671199),(1708,7084369463005371957271),(1709,74962293016045331214958695),(1710,139104395591853),(1711,8043492070650799120522),(1712,96768768712870),(1713,1085473625417834557),(1714,1414190210337841178),(1715,12765664863547799822362),(1716,66800641758581733673123996),(1717,968380033428299918),(1718,8043618171438351753274),(1719,16980517040),(1720,1139543211641249949),(1721,13651113095330339184727),(1722,1139540460647653546),(1723,68917073748281861346967709),(1724,124806650757288),(1725,136355617013960),(1726,9298249016208954138736),(1727,9150566931049000927325),(1728,9298249004116675018845),(1729,9150404784419448447030),(1730,1139543212044017839),(1731,14362951880),(1732,1139543211641364653),(1733,873801694353686703),(1734,16242278570),(1735,1445722007349723223),(1736,1085497265521926305),(1737,8855419025868774957083),(1738,1468231207648288774),(1739,8412584595705207955609),(1740,14698594504),(1741,8264843959346414444571),(1742,542278794823679445675146977338),(1743,1135039062660751530),(1744,132506721984681),(1745,16107421726),(1746,1013416030842986649),(1747,11437499272096421175318),(1748,564566551271195428713596698780),(1750,2066283055127776673817),(1751,136905372475561),(1753,1085492869690138804),(1754,8043600154838469697559),(1755,86742604520875811462660118),(1756,963853886832238615),(1757,931007081019835655304376189044),(1759,9150422813657874776121),(1760,869290946961055897),(1761,4464634536726974890009),(1762,5608057922228349820951),(1763,98967590600806),(1764,819751900950143144),(1765,1094476967924981783),(1766,139103322177693),(1767,11437373169657520111647),(1768,544971292730974230),(1769,1445703312832978970),(1770,1441187618913443865),(1771,136904298463385),(1772,626472924403067048164303847581),(1773,123708548309145),(1774,157784281145373),(1775,1013416029702013070),(1776,8043744286519219970071),(1777,139104395952316),(1778,9150449851754554531870),(1779,2535548817784198396374167327146018),(1780,226507784462395),(1781,9150666030035837517881),(1782,1103507265045233832),(1783,981886983952621703),(1784,12766061180315008196639),(1785,8301908634863651774621),(1787,96768768688267),(1788,14765744275),(1789,100617126535303),(1790,1135009371148263485),(1791,14429839495),(1792,1139543212044058688),(1793,284753715308100463677694885914),(1794,14765744282),(1795,16174915754),(1796,7651336278),(1797,16174669997),(1798,15638159561),(1799,15100256345),(1800,113643491624268673533354039),(1801,1085491218274820249),(1802,35738087579677),(1803,10603585566),(1804,2398342472748662759446),(1805,896316393150300302),(1806,819742000445841431),(1807,96217938968603),(1808,6973711525362110013470),(1810,14698274975),(1812,139103321694361),(1813,12765583798204147130397),(1814,8412728719690920632473),(1815,74960116241692341310070841),(1816,12802558334100885135386),(1817,1292583674616979482),(1819,1080962878159519856),(1820,139104395698349),(1821,12885426223),(1822,12886327360),(1823,1026919682966642856),(1825,9335137993064527020204),(1826,1139535513248047272),(1827,9335137993614752719025),(1828,9298140900131283918875),(1830,3357577669831192469526),(1831,1139543209829400749),(1832,228704525967391),(1833,981883686357368922),(1834,139104395731117),(1835,131951999377438),(1836,9150422813660022513722),(1837,9335115454173991379099),(1840,9298275989428407902297),(1841,10551929455767118389273),(1842,9298275991627162722397),(1843,9298122867041077305433),(1845,684603224963620951),(1846,8043649714780571410522),(1848,34759975017706603835285526),(1852,1966127),(1853,12281905238),(1854,16643981359),(1856,1080994214576505000),(1858,10200932376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577747 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a3452b8231134d 0x15d404587c7118e 0x2144317892f0cf6 0x22242348b810bea) (w 0xf2408687a50706 0x27a406e803f0e8e 0x1f043e589970dfe 0x243c390844f12e2)) (q (w 0x16143e1403f8f9a 0xbdc5dd403f807e 0x8c607684568117 0x2702463c379076a) (w 0x2fc6a8490f876a 0x3740768721132f 0x2ab452849e98086 0x1f5470087ce942f))) (q (q (w 0x23cc33d8bc9075a 0x1b743e3841f142e 0x56c092815f024e 0x2fc5e989570232) (w 0x26a427f850106f2 0xe0c3e289e90362 0x285e02187470f4a 0x6bc14182a11c7d)) (q (w 0xb1436e8221016e 0x1f2c2fe85dd1526 0x1f420d7c1c90086 0x19d422b83b50b0e) (w 0x27a450b8721035e 0x1e941bc83830f8a 0x6c44d480570412 0x1d1a0d7c0430e8e)))) (q (q (q (w 0x6be0d78043089a 0x6bc150c0431c79 0x1f2e02b8d0c835f 0x1f0c0d787470542) (w 0xbd438641af8086 0xddc25e42a19082 0x13fc649474789f2 0xe8c63583970012)) (q (w 0x160c27c439786da 0x161c5938043072e 0x13d21cbc1c5099e 0xe5e0e283970b06) (w 0x13d42cd8939109d 0x35cc3fe44f58b06 0x132c262880d1062 0x166e20e83fc8997))) (q (q (w 0x278437587f90e19 0x249442087c396e6 0x1cc4408883d107e 0xe9c02a80830a4e) (w 0x133c00580431206 0x355427a8c6b0b06 0x2c9c0028007035e 0x1ff63e580030b0e)) (q (w 0x11bc38683ef1081 0x1074031846908e2 0x1d6441e883f103e 0x149c1f7c8110fca) (w 0x161c6aa84f50b06 0x20c3fe87cb0006 0x21023fec7cb0006 0x20fc386893993c2))))) (q (q (q (q (w 0x282c2938811107a 0x6bc4cb80f7059a 0x2c9c6aa8005000e 0x265e3e580030b0e) (w 0x2dcc3868e130dd5 0x24941f7884113c2 0x1cc4408883d107e 0x2c5c56a49a98a4e)) (q (w 0x20a4f4c0051416 0xa0c4cb89e91352 0x1ff41b6802d0056 0x13d42c187cb0006) (w 0x1400381af0016 0xe5c2c38b271aaa 0xdb63e5884e8107 0x161c29383ef1001))) (q (q (w 0x21043e18730872f 0x200441e883f124a 0x161c29383971022 0x6ec3348283132e) (w 0x7bc4ce821b0b06 0x189429d81e70a6a 0x6bc00580430006 0x20c6aa8005000e)) (q (w 0x1bb2041c7cb06da 0x6ee399822f1526 0x79e45b885310c1 0x86e3988b951021) (w 0x9121b6ca03168d 0x1cea122c2830b0e 0x1cc1be4397870e 0x1443b943ef80ee)))) (q (q (q (w 0xd9422144f5800a 0x247c32088ee8e77 0x25428247738cce 0x30405e8016812b) (w 0x1f2e47388b68f87 0x34244a881d5161d 0x214e05a8d048ffb 0x2c0c29c869903b9)) (q (w 0x776703837f0a26 0x348a473ce6b103d 0x58c69848ef82be 0x25462c18016924b) (w 0x55c0ac815d168d 0x57465349978182 0x26a62138a08933b 0x1e5437389db1049))) (q (q (w 0x2546cf870a93d3 0x13433c470b83ae 0x257c3c14a0980a6 0x118623086048f07) (w 0x1bba10ec01d0439 0x1a3c275495f8ff2 0x9d44d481a31b2a 0x284149802f18f2)) (q (w 0x19ec48f8685094e 0x265a017c46f1852 0x295c25d468f80aa 0x35544c148d591aa) (w 0x28a452b49838706 0x48425e49978706 0x35bc5cb89028243 0x38e46a94a178a22)))))) (q (q (q (q (q (w 0x19141ec49039206 0x282465f867887b3 0x28863c18b310206 0x210c528c5231079) (w 0x2f5406a8cb894cb 0x2a7602181d71976 0x31f41ec80f50cbd 0x261a1ecc78302b6)) (q (w 0x1fbc33c8c190206 0x14c65e465f8f06 0x82232fc7830cbe 0x143fe4ad1984e) (w 0x41c3c188330fde 0x23443e8465f8cbe 0x2cc45d882db0086 0x1e0c0ea800d0132))) (q (q (w 0x11c4fc8b7a83ab 0x1cd43c181d51402 0xc9c3e841d58cbe 0xa401188908cbf) (w 0x306403989868ffb 0x1fbc0ea87fd0cf2 0xa4c13a41d58f06 0x7660ec8b928ffb)) (q (w 0x72416188f91701 0x37c1768783040e 0x1cd438887b91096 0x20546c08df091a3) (w 0x18e464083a511e6 0x210c10a87d1064e 0xbb43c1883d0a46 0x234442587110e6a)))) (q (q (q (w 0x260c6c048d18f72 0x184c34d498388d2 0x48a0e5c1cb0a1e 0x17d42f680511306) (w 0x1e0c5c082ed01be 0x234439a884b0e22 0x38946c0450f8f72 0x339c19346138f06)) (q (w 0x320440a469b85da 0x184c34d88d181c6 0x16442587b90e22 0xe9a309c7830a1e) (w 0x85434dc20919b6 0x16430987d10086 0x184e421850f0f06 0x2cb232fc2150cbd))) (q (q (w 0xde464088150a5e 0x1c443c18059074a 0x143c3dc86131096 0x184e2108c608a1f) (w 0x1bbc0b4894b1045 0x8aa4a5c2990b1e 0x23040728227014e 0x35940f08619028e)) (q (w 0x56c5ba874f0e6a 0x2b8c377852f0722 0x214441887ed0ec2 0x39645b86390c5a) (w 0x3b440a84891c09 0x1cd40a287b901ba 0x2144072882302be 0x158c4a588b70c72))))) (q (q (q (q (w 0x143c42587b90ac2 0x212c2da85b71572 0x534574873481cb 0x6440c783171576) (w 0x49416d80dd0f06 0xc046a2422b8fa2 0x20546c08b2a862f 0x2f14286884b0706)) (q (w 0x1e0c5938cbb06f2 0xc5c09282db01ba 0x49472d422b8456 0x252e57687d08ac3) (w 0x208c4de84271321 0xcec42486ef02d6 0x25643cf82b319be 0xbb43e887110086))) (q (q (w 0x19ec16182db05c6 0x17dc428862f10d2 0x26463c188330bea 0x143a4fcc1450e69) (w 0x1644fc4ae382d6 0x24ac25e49f98f06 0x20cc25d89f915eb 0x176c2d582bb15c6)) (q (w 0x1cd257dc2c30c66 0x1644028523043a 0x12f457a8697082e 0x97c42487030076) (w 0x210c63a86ef055a 0x83410a821119be 0xbb419d83390e22 0x1e7c5718afb05b6)))) (q (q (q (w 0x1e0c3f788330086 0xee4a585ab0576 0x1e0c10ec2151481 0x372212fc03b1046) (w 0x10c3c182ad831e 0x1cd46d686ee95f7 0x256452d8d97050a 0x10c3cf87831066)) (q (w 0x1cd45f986ee94b7 0x6f419e815d02ce 0x67452d830918ea 0x26444fc8209040e) (w 0x16ac15d850f15f6 0x97c021879f0f06 0x252c01d88231482 0x197e32f878284bf))) (q (q (w 0xb0c31686391ade 0x284a4a5c25f1096 0x2e3424f8b9f0e0a 0x83c63a87ef1066) (w 0x1c1628887830426 0x35bc10a87d112f2 0x212c15d87831296 0xa64424425f84be)) (q (w 0x264612f8a649297 0x8763c1821d0fa1 0x7240eb803b0f71 0x59c152403b8f06) (w 0xa2c14b8ab893f3 0x296e0d88012852f 0xe0c1b780570751 0x1904198821c9573))))))) (q (q (q (q (q (q (w 0xe0c40a89330cea 0xaec3c189f706f2 0x19b4556421d823a 0x284c425433193be) (w 0x85453243318662 0xe0c40a83310fa2 0x7243c189f706f2 0x3dc59843319322)) (q (w 0x2a1c3bf4a1385fe 0x288412c884b02e6 0x254c25782d119c2 0x324c68587d103aa) (w 0x1e0c509871103ae 0x8ac50481568eff 0x1dfc18b8bcd0206 0x84c1078c751426))) (q (q (w 0x29940ea8783042a 0x212c3828a40862f 0x1c440ae87d10df2 0xdf446e88d1102a) (w 0xcc406e878300b2 0x201467d83170f72 0x12bc03b80ab017a 0xcc406e878312ae)) (q (w 0x1c423bfc3170f72 0xc5c3dc83d9043a 0x130469f8678843b 0x5743e88911033a) (w 0x346c468879f0e22 0x55404c821d0dde 0x3743bf8a0902b2 0x1e0c18b87b90662)))) (q (q (q (w 0x346c488879e82ab 0x8240ce86ef0132 0x8763c1815500b2 0x1ee40e480dd1321) (w 0xc5e3c1893b03ae 0x23740ae821d0fa1 0x5543c1831712ae 0x1c444688990843b)) (q (w 0x7240eb87b9043a 0x5543c180591276 0x1e0c0ea8956843b 0x19e44eb820883ab) (w 0x4ac0ea81031412 0x2642095c1550f06 0x4ac3dc893b0392 0x4ae06e878302aa))) (q (q (w 0x1644ab8d250c89 0x55410e812b1276 0x3b44c8412b8f06 0x81c64081c9102a) (w 0x55609587350f06 0x964a780251429 0x162a0eac8a51919 0x25ec2068359087e)) (q (w 0x37c0768711102a 0x75428581c91322 0x20cc01287b902aa 0x2c9c09587350f06) (w 0x20f429188431a26 0x4c42441558fde 0x55410ec5831bf6 0x8743c141558f06))))) (q (q (q (q (w 0x81c0ea850a843b 0x943dc825f0392 0x55406e8783043a 0x20f42918843164e) (w 0x212c14b8de682ab 0x1fb43b08469171a 0x83c1098c751062 0x197c10a87d10652)) (q (w 0xca20eac1550f06 0x1e0c10a87d1052e 0x163c2d8420782aa 0x87641887ed04a2) (w 0x14442e18d0b12f1 0x78c10e884b0e0a 0xeac0ea84b3040e 0x19ec32f832905b6))) (q (q (w 0x17d4428892f0c72 0x4ac39a8761028a 0x91c10a87d10a56 0x1e0c107821318ea) (w 0x17ca0eaca4102aa 0x1ee407688150706 0x1cd43c181eb1662 0x75406e81550256)) (q (w 0x32040fe868683c7 0x38540768711102a 0x1f440ea812b0e6a 0x1e0c5288843042a) (w 0x2c3c598412b82aa 0x31d409587b903ae 0x1e0c52888430426 0x78c0ea80dd02aa)))) (q (q (q (w 0x7f4468825e8257 0x5563dc87830392 0x78401b838f0395 0x18e44798a8908aa) (w 0xa3443341cb93be 0x23240fe8c5283ab 0x2cc20f1cd6f1416 0x1a5c62b4207824e)) (q (w 0x13fc0eb83a315c6 0x14e402b8bdf0a26 0x8546b7869b0a76 0x9a43c187ef1066) (w 0x148c421812b1046 0x103440a421d907a 0x1cd429d80ed18ae 0xe944fb844d03fa))) (q (q (w 0x210c3c184ff0746 0xec06e883d0a46 0xee425812b1046 0x2e7c0e185a11611) (w 0x7f40aa83a70e22 0xec29c85350d32 0x208c3c187ef1066 0x20f429188430256)) (q (w 0x14cc5ef403b8f72 0x29fc4af898282ab 0x20cc02c80510e6a 0x208c3c18a890fde) (w 0xec6c6850d0256 0x1ee410e87d11096 0x9a43c1803b0e5e 0x18e42348d268077)))))) (q (q (q (q (q (w 0x21242c58a0709e2 0x324c58a86d701ba 0x20541098c751a16 0x5541bc8383004a) (w 0x75c5e28cbb18d6 0x1e0c3f788330076 0x148c4218269164e 0x1f440958823107a)) (q (w 0x2e34567403b843a 0x210c01d8089193a 0x4ac41187830a46 0x35ea01dcb27107a) (w 0x2c9c28881e30b06 0x2a9455386ee8387 0x4ac41187ef1066 0xec3cf80430fa2))) (q (q (w 0x1e7c0e1878283c7 0x148c421421d8076 0x87641e821d04a3 0x299c12fc4330785) (w 0x4ac41187ef1066 0xbd416388d6852f 0x10d40b4850d0e22 0x2a9c1ab86ef1af6)) (q (w 0x10c3e886c303c6 0x874425803b0f3e 0x4ac41184bb14ca 0x143a0f1c2971092) (w 0x1640af895702fa 0x26404f8735165e 0x21a42cc84db0806 0x1bbc14c83290c7a)))) (q (q (q (w 0x20141e18ba7154a 0x21240f1891f09e2 0x20cc25d8a65052e 0x4ac41187830fde) (w 0x1e7c02187d1107a 0x78e20b821d0076 0x201402c82991a69 0x2a945318af50dde)) (q (w 0x10c3e8883306be 0x208c25a803b0f3e 0x1fbc0f187830256 0x97c27942979092) (w 0x12d43f78833052e 0x944095882303c6 0x81c3dc41e3907a 0xb6c17a82e30e22))) (q (q (w 0x1e7c02187d10f06 0x12dc10e884b0076 0x4ac41181e3097a 0x1bbc21f894a840f) (w 0x1fbc41987f9092e 0x197c3a487d10652 0xec3cf8043040e 0x4ac41181e3096e)) (q (w 0x2f341158d8a84bf 0x14e428a825f0a1e 0x1e7c02187ef0cbe 0x12f43c1821d0076) (w 0x81c095882303c6 0x14345e280e48457 0x8ac31d892f0b6e 0x12dc25e8469040e))))) (q (q (q (q (w 0x2c9c09588230f06 0xec3cf80430fa2 0x9440f1821d1096 0x38c37f403b907a) (w 0x1ba4370840a81cb 0xb8c23b84948257 0x1b343208a6883c7 0x143410a85b10dba)) (q (w 0xec5e280250ab2 0x12dc2c284c308d2 0x4ac2c485270006 0x9637986f10dd6) (w 0x5ac36e87870ca5 0x11a437288750da2 0x1ba425b84bd132e 0x1b64378812b0dc2))) (q (q (w 0x1b6c37985850076 0x161401d4025804a 0x1bcc0128559040f 0x962c085890de2) (w 0x9410ec089096d 0x148c37540258256 0x12e2012c0250dda 0x148c376412b893a)) (q (w 0x11ac236874e8457 0x3dc1838bf684a3 0xa5e2bf803a84bf 0x13f2163c2fd1b15) (w 0x6f416682790ade 0x6f617e89411872 0x17dc26f88690b2d 0x1c940a08ac9122a)))) (q (q (q (w 0x13f40a687e70aae 0xa140de82cd0412 0x4467587f30676 0x28400a857f0016) (w 0xcdc2d588d30dc2 0xb1c3c7805f05fa 0x1b1a166c0dd0086 0xc5e1688c950116)) (q (w 0x251c110875b10f5 0xc5c0de82cd0412 0x25042d588d30dc2 0x5417e8337050a) (w 0x6f616380430f1e 0x37411089230e49 0x263458e82d102c2 0x1e3c142818f039e))) (q (q (w 0xb1c2bf81bd0086 0x10c02f83370676 0x22a0dec2fd1282 0x844106827903ae) (w 0xd2c65d41bd837a 0x5f41d342c7869e 0x2cc45008a9d029a 0x32e40de8b2705fa)) (q (w 0x162a108c21104f2 0x6f41088043022a 0x4540e78c86822b 0x321a08ac043037a) (w 0x34420dec04303a6 0x10c45e81e50ad6 0x225c53c41cf85fa 0xbf402183390676)))))))) (q (q (q (q (q (q (q (w 0x3a0468841e5832a 0xbf40218b4f088e 0x35a428c4211831e 0xb440f28211024e) (w 0x45417e81cf1502 0x4471641e5837a 0x12742438be30226 0x5b413089070c0a)) (q (w 0x6f40ca82fd1282 0x26345fe421186f6 0x10c10881e50b3e 0x8462a685c283cb) (w 0xcec30281ef05a2 0xbf44a081e502ca 0x22ba0f2c1bd032a 0x112425283550d02))) (q (q (w 0xb442e18ad30ada 0xad40f780970216 0xcec65882610c0a 0x58450c89070672) (w 0x6f40ca82fd1282 0x248c39b409783ca 0x9862f48d1f0f42 0x36244418cb50d79)) (q (w 0x98420e84690b2a 0x74c16842618bd2 0xbf402f82610442 0xad4142809703ca) (w 0x31cc3ca41d38086 0x8845a784691a3e 0x37432d894703d2 0x25c0f2805f03a6)))) (q (q (q (w 0x220a0e9c043050a 0x30a434285fd028a 0x88454080dd0bd2 0x2fec27e88bd08d2) (w 0x17c0e98557149a 0x10c0f281bd05fa 0x373a0e9c285012e 0x51c2fb88eb034a)) (q (w 0x74c3d087370152 0xc02f8285056a 0x25e04b81150086 0x74e66981ef0421) (w 0x6f417e8097128a 0x73c0e982d0812f 0x73e17e81bd012e 0x63c0ca857f0571))) (q (q (w 0x10c0de8097039e 0x4542cf884e812f 0x73e0218a76837b 0x13f208ac115109d) (w 0x12ca0e9c56f046a 0x2843ce41e59132 0xbe413c41e98dda 0xbf4021858b03a6)) (q (w 0x25e0de8115012e 0x4560858c8f1895 0x6f637380a11a9d 0x20840f4889917cd) (w 0x1e42a68bea83a7 0x7be04e802480f3 0x134c6f642118c8e 0x9e654b82c484c3))))) (q (q (q (q (w 0x63c7278b9d12cd 0x63e2cf8043032a 0xd041a284430e45 0x1264234887e832b) (w 0xb9411282c08573 0xb3610c8da4844b 0x17a0f7c1ef1b71 0xb9620b84330cc6)) (q (w 0xbe661881fd1901 0x375a18bc54b0075 0x2bdc5f1433182da 0x148c42282150fa6) (w 0x80c0a288510c72 0xde46bf845486f7 0x205c5058cbb109a 0x2c9c2c38c5087b3))) (q (q (w 0x5142fa895b07b2 0xf620ffc73703fe 0x1f4c59383270cda 0x7fc5c980430b0e) (w 0x7fc291884483ff 0xdec0038be305b6 0x43407c80dd0e6e 0x38cc51e41ff8206)) (q (w 0x7fe0ff883e86f7 0xf6655789e3002d 0x102e02c81470e6d 0x111e10182130a51) (w 0x1bc406b8a61085d 0x20d4054809d100e 0x102a037c06f0fe6 0x1bc13b86270bb6)))) (q (q (q (w 0x1fcc16c82211832 0x67402c8737192a 0x7fc11f8b27107e 0x2ce451a8057002e) (w 0x1be22381ab0f42 0x8e46a681eb18d1 0x7fc5f182d9162a 0x15c0c541ff80de)) (q (w 0x35340f58a331bee 0x1bc3f98b1505aa 0x7fc1ec406f83fe 0x7fe0eb806f80de) (w 0xa11cc23f0075 0x3374001423f930e 0x102e20b840087b3 0xb0607682e30581))) (q (q (w 0x218a223c20f1ac1 0x33cc39b444985c6 0xf161e2803a889b 0xea24ac5870075) (w 0x15bc01d4235846a 0x12962aa803a8933 0xea25ac8af0075 0x154c01d44b98aa2)) (q (w 0xf3e29f83ce8983 0xea1e9c53f07a5 0x14fc2c543c98792 0x137e52a803a89a7) (w 0xea27ec53f164d 0x14fc5dc450f9616 0x14663bd803a8a2b 0x1212299c53f1735)))))) (q (q (q (q (q (w 0x14fc1e844858a7e 0x116e22d803a87a3 0x35f22a5c53f1aa5 0x32cc01d454d8a7e) (w 0x154e29f8bdc8aa3 0x2f522aacdcb0075 0x14fc46b456b8a7e 0xe0629f83808adb)) (q (w 0xa8a2b7c53f16dd 0x14fc40742a38a7e 0x161629f861c8aff 0x2ec213ec53f04f9) (w 0x14fc21e45878a7e 0x162e29f8c4a887b 0xea045c08b0075 0x14fc481403b807e))) (q (q (w 0x132e29f84ca807f 0x90a12dc53f04b5 0x14fc0e142438a7e 0x45629f81148387) (w 0x1eda0dec53f0379 0xe6c1b1453f9142 0x52e0a5837f0f0a 0x41c612810303f5)) (q (w 0x163e61281fa8737 0x163c2cbc0bd12ad 0xa3c39e458f8736 0x254c02687d88be7) (w 0xe6e1cd858f1162 0x7622c7cc890c51 0x369a0ecc005009a 0x205a302c6391216)))) (q (q (q (w 0x16ca30ec80b083a 0x358a314c2bf13f6 0x12dc5df4645850a 0x5b40f74653882e) (w 0x2a4c1da8ae48cbf 0x10541e882068cdb 0x145654285148cf3 0x342340c3791265)) (q (w 0x2dfc5de43f587ea 0x149c3b5468782d6 0x1e2236bc79b1662 0x4b438e86d7195e) (w 0x31c43c984bd02be 0x126c24484970f46 0x1e1c3c58027093a 0x1b8601384b68daf))) (q (q (w 0x9c37086710dad 0x1b5e2868a888ce3 0x19c45988c5d0f12 0x49c09685270ed6) (w 0x1e8c25b846915fa 0x5ac0b4878b1b9a 0x1e6c013878f0f32 0x19c601384bd15b2)) (q (w 0x1eec3d782011a3d 0x1ba65cf8a8c8dc3 0x1bbe0cb848b0a3a 0x147437783531af5) (w 0xd4e14b851d1732 0x65c28d8c5d0915 0x169403f46ef8a3a 0x171c52181eb0a6e))))) (q (q (q (q (w 0x152a2d2c6ef0a3a 0xd4e1a985a51c72 0x65c6b8851b1bb1 0x32c3e641978a3a) (w 0x83c0018e7d0a4e 0x170c2ab81971ade 0x32e0c7851d062a 0x1ebc3538cff0e3d)) (q (w 0x9a402f86fd0f5a 0x65e1d98718831f 0x1ed218acbf90005 0x334400143b39936) (w 0x13f41d985270a37 0x147429383148767 0x152e4ee8a38862b 0x36c38687cd05c2))) (q (q (w 0xd4c72a80cb062a 0x3943e243158766 0xece6cd880a81cb 0x164a2d2c0e3102d) (w 0x1c4a362c28f0d8a 0x15446bd45a58b4a 0x171c1a9831515a6 0x32c28e8d5d03d6)) (q (w 0x32e28e8b990112 0x8a407182e11869 0x33847238e4283d7 0xa1455e4315994a) (w 0x2efc56682290cc6 0x25c39987b71026 0x147605e8c1486a7 0x3fe07d80ff0e7d)))) (q (q (q (w 0x48a2a8c5590ebd 0x9ec38746ef85da 0x38c4715427b8f6e 0x1c3c3ce853f0e0b) (w 0xa342fd47118f6e 0x239425981bc8e5f 0xed45b641bd95de 0x1cf647088248e6b)) (q (w 0x362a39fc3b50aa1 0x29643ea42c7858e 0x14d40a547499bfa 0x133c1b0835b099a) (w 0x6640c987e309a2 0x64e1bc8d868297 0xa0cccd8f0951 0x242c61e435b978a))) (q (q (w 0xa3c20e895c86c3 0x4442448116899b 0x371c2938a488223 0x13c0c5818d0312) (w 0x13e03b834d0046 0x62603b887b199d 0xa8e24a82a307a5 0x133e49481890ac9)) (q (w 0x133c062c6250189 0x6241d344cf80ee 0x35020c4c4cf081e 0xe1c33544cf81da) (w 0x133c43044d18a4e 0x104403b80c4899f 0x60c0bf8c30818b 0xd3406280b70acb))))))) (q (q (q (q (q (q (w 0xf4c24a40c580ee 0x104403b80c507a7 0x2f023afc387018b 0xea401c82db0a4e) (w 0xe65bd80030086 0x149c3e689771781 0x1d7c01c8b7b0006 0x325c1e683eb0546)) (q (w 0x104406280430132 0xe60628c1d00ee 0x4fc1b283af1589 0x1dc0c480990546) (w 0xf4a062c039081e 0x30c403b8039081e 0xac062817f0306 0xe603b834d0072))) (q (q (w 0xe403b86250191 0x316140884c8073 0x3263a48dfd0f49 0x2df201cc4110071) (w 0x376c25e84bb14ae 0x1dc1a680c702c6 0x53c1d341898296 0xe4204840f097a)) (q (w 0x53c3128188829f 0xf3c24a414f8072 0x1dc25b83e70313 0xa0601c814f0186) (w 0x1dc14083e50311 0x53e01c814f0186 0x1dc09f82a30731 0xf4a0c4c0390186)))) (q (q (q (w 0xa644a842818b96 0xd942fd83fe8547 0xe662688002869b 0xe405f83cd83f6) (w 0xd341d143cf80ee 0x107c1d78099079e 0x30c0d782a30312 0x1dc01c80bf11da)) (q (w 0x1dc01c80c30502 0x30c1c387568187 0x53c01c80bf00ee 0x2fc0618617074a) (w 0x30e0a7803900ee 0xe62063c625018d 0x1dc060840f165e 0x30c03b80c70072))) (q (q (w 0x1dc1c383cc8187 0xe9401c80c30162 0x23a201cc039009e 0x370463f404f8562) (w 0x52c6d940c38296 0x53e0a58362818f 0x122a0c4c14b085d 0x52c4d242818296)) (q (w 0xd360a58a2e8547 0x299a1b1c14b07f1 0x52c55243998296 0x260a58008879b) (w 0x25f21e7c14b19e1 0x52c24643d38296 0xfae0a5843687cb 0x127a1fcc14b0909))))) (q (q (q (q (w 0x52c36343ff8296 0x103e0a58ae68813 0x31fa208c14b18ed 0x52c2dd442f8296) (w 0x12160a58e2c886f 0x36a2245c14b0b79 0x52c681448d8296 0x16ee0a58cc4893f)) (q (w 0x28922dec14b12f5 0x52c20345cb8296 0x13c60a584f0880f 0x295a231c14b08c5) (w 0x52c6bb45fb8296 0x19760a5865c8c2f 0x2bf234bc14b0d2d 0x52c15b46c78296))) (q (q (w 0x3e0a5800e856f 0x1fe2159c14b0565 0x52c49547498296 0x1d860a589008ebf) (w 0x183a3b5c14b1c7d 0x52c6cb460f8296 0xdc60a583708ef7 0x10f23bfc14b1a2d)) (q (w 0x52c059443d8296 0x10fe0a5843e8167 0x10ea1f6c14b07d9 0x52c034443b8296) (w 0xdce0a5837280d3 0xd722bec14b0af9 0x52c57a435d8296 0x1e160a588cc8f07)))) (q (q (q (w 0x9523ccc14b11a9 0x52c3ff42558296 0x11860a584608f3f 0x1a1a279c14b09e5) (w 0x52c52746878296 0x52e0a58a6e8f73 0x12a23e8c0a10ff9 0x2a470c47d99392)) (q (w 0x4dc1768ce48fc7 0x324c2d447ed88ee 0xd1c59a47ef9552 0x16434d47f9868a) (w 0x1b7a3ffc2150ffb 0x150c3a485af1baa 0x190435287010fbe 0x199c330847708de))) (q (q (w 0xd0405489f313ce 0xd141a3833f0686 0x28e417087008b5f 0x255c0ab80dd02b6) (w 0x28439186df00b2 0x2bbc4f980990152 0x152435586a90bba 0x20161a283470452)) (q (w 0x30a15ec2bd10b5 0x30e10a89f91796 0x201e1a283471445 0x8c61a283430461) (w 0xe0c4448a2907c9 0x189431b43c5878a 0xf9602c8c8302ae 0x14ec10a83290f7d)))))) (q (q (q (q (q (w 0x1904359859909ca 0x10741fe8667123e 0x2a9a407c3450682 0x1b7c3df8613123e) (w 0x203c3ef816302ca 0x76414b87f107ca 0x1f5c0ca82690682 0x3741514195840e)) (q (w 0x27416287d70dbe 0x142c39181c90152 0x32046aa863713ee 0x1c8a151ca3f0706) (w 0x1f6c11884571c3e 0x19cc6d380990546 0x1aac35484a70bba 0xd141a18229100e))) (q (q (w 0x2242118c19509fa 0xa8e02c8b2f188e 0x18e43f886a30ff1 0x16bc3eb83290b02) (w 0xf94151872287cb 0x1efc1098d850fea 0x2f140aa853b042a 0x1e9c0eb819509fa)) (q (w 0x1f6a1f2c2690462 0x1e9c65d83e50706 0x6560ca84fd0462 0x654118c5270ee1) (w 0x149c3f241958fca 0x75c1348c8c87cb 0x1c8c2d788f08c6f 0x15ac18e8009130e)))) (q (q (q (w 0x98414b82a30fae 0x9a42d485810fde 0xcfc1f587bf0576 0x9863fa81d71c0e) (w 0xa8e0eb81551695 0x1b7c151860f04c1 0x1efc147828d0fe2 0x18dc10782150426)) (q (w 0xf943b881d71c0e 0x6541428269067e 0xa5c40287d684c3 0xa8e13087a70b02) (w 0x13fc27685811b0d 0x85429c853b18d2 0xa8c3df45af99ba 0x1f6a151c2690b5e))) (q (q (w 0x27c445a84f91c1a 0x1fd40b381c90e02 0x35bc29d833d17be 0x1fc414787bf042a) (w 0xa1413483430546 0x98613087a7032a 0xa343f885af0f7d 0x9a413086df0526)) (q (w 0x6563f28231032a 0x8c61a283410b35 0x6543f485230fc9 0x98614c86de832b) (w 0xa8e0ca84950f19 0x1e321a1cd550025 0x20e227cc1950b12 0x8c43f8459b85c2))))) (q (q (q (q (w 0x1e342c485830fae 0x203a118c7df032a 0x1f5c3f88a5b059e 0x152411085890b06) (w 0xd1c11886610d4a 0x1fa415187df068a 0x1f9429387710a46 0x982118c1950f1a)) (q (w 0x1fc4009880f016e 0x1efc2c485830fae 0x1f7c0ca878d0086 0x149c3b885230fd2) (w 0x1dc2118c2310fca 0x70c3c6426187ca 0x1fa413082a3032a 0x1c02130c7e50a46))) (q (q (w 0x11a43a485b505ea 0x105c21084b70dbe 0x1a8c57786c307fa 0x1fd42ac87f90d52) (w 0xd0427c87d704c2 0x10c3df8345067e 0x1fc411881950f1a 0x6543c685830546)) (q (w 0x8c60bd87b6832b 0x98606080bd11f9 0xa8e4488abb0369 0x2aec64f8b15001d) (w 0x1544cc42cf83ae 0xd061c184de867f 0x2b0a1a2c0c11aa1 0xd1e0ca846d08d6)))) (q (q (q (w 0x350c2fd425384a6 0x21144b687b687cb 0xff642387cf0f3a 0x1cc227cc8e71001) (w 0x16be40f884113a6 0x3740218d150f9d 0x4343db81050e66 0x9e231bc0fb0e1e)) (q (w 0xe0c13cc50b0392 0x8a4082873301ba 0x18dc3ce810d0f6e 0xdec40146a989fa) (w 0x121c423820705da 0x4343db873301ba 0x11a431b879d0e1e 0x3ec354807b1112))) (q (q (w 0x81c26b437b820a 0x214433d84b3052e 0x11a41bd8b811042 0x1ccc03d86a91112) (w 0x1c3c08687b7020a 0x217c439407b81f6 0x30a21bdc8451042 0x1ec1be448790f2)) (q (w 0x1a5427546378792 0xdae1b5834c8d2b 0xebc0548a87158d 0x1ccc1e3880300e2) (w 0x1aa603b807b12ae 0x194e4018653158d 0xebc3298c090d51 0x1ec4ab87330152))))))))) (q (q (q (q (q (q (q (q (w 0x194e1e3880300ee 0x194c22c888d0885 0x1ccc1e38803075e 0x116603d807712ae) (w 0x12442498e150e1d 0x1f3c27e8df90706 0x1ccc31b80430462 0x8c603b807b12ae)) (q (w 0x1162248c07b130d 0x1e7431b87b70452 0x213c03e84910462 0x116639d8a8c8463) (w 0x1ee03d823106f9 0x8c6146809d11bd 0x166a248c5811089 0x38da2cdcaab11f2))) (q (q (w 0x1c62158c2b10556 0x2ac4ab46058c0a 0x320c4274637909e 0x2084354c1630ca7) (w 0x1b7e0038583077a 0x2082380c1c90a0d 0x1ec23488991952 0x163a391c63701e6)) (q (w 0x164427473b876a 0x7ac10347719ad6 0x1c3c03d87b71026 0x1dc43e788030f3a) (w 0x3cc39180070ede 0x7ae36f88030c6e 0x211414b83b50e21 0x204c3e7853f0332)))) (q (q (q (w 0x1ec003876f01ba 0x208407981eb0f3a 0x18dc36f87230d52 0x7ac0b0865283d7) (w 0x38c4f7871883d7 0xa8c0e487b70a7e 0x211414c84951726 0x59414b870f0f9e)) (q (w 0x1ec409800702be 0x320c02c81eb0dda 0x23cc54589328c6f 0xa5c42f84b30cf6) (w 0x208402c82a30f6e 0x208440988990e1e 0x24342348ccc8d53 0xa5c2ab884506f6))) (q (q (w 0xe94280803d094a 0x1d405e828d1436 0x255c3e7807700d6 0x74435480f302ba) (w 0x208424a879d1726 0x1c64180590c6e 0x213c0f586ed00f6 0x1e740f4835280ef)) (q (w 0x1f3a0e8c8030086 0x1e740ae86630e5e 0x255c57888dd0132 0x7ac376807b1026) (w 0xa6460b435381e6 0x198432086a50652 0x1ab41b4801f0cce 0x227432686070c86))))) (q (q (q (q (w 0x211c0e887cf032a 0x18c236846b08de 0x1d741a980030a4e 0xed4376813d105a) (w 0x1dc4018a1b095e 0x65403d881303d6 0x211c24e8132803f 0x200c2c6855114fa)) (q (w 0x122c42241338dda 0x540a9806b0266 0x57c56f879d001a 0xed400f882101e6) (w 0x1dc401807b1026 0x5cc56f401f83d6 0x9ec0e981030086 0x200c1da8821177e))) (q (q (w 0x1ae0f5807b1026 0x213a099c17b109d 0x18120bdc0bb12ae 0x102c25f41d1851a) (w 0x120c313846915de 0x1d4a0e9c3b51b4e 0x19cc172845308d2 0xb6c51c863315de)) (q (w 0xa141498339108a 0x7443e7816503a6 0x7461da879d01c6 0x213c4ab80590ae5) (w 0x5ec0f481d10f6e 0x7ac376800d002a 0x1c3c03d88131006 0x5ee03b801f00d6)))) (q (q (q (w 0x74613480a103a1 0x115c1bc89f7109d 0x1f3c29f86bf0cea 0x1edc0e8879d0086) (w 0x1ac0bd80dd0ede 0x200c1da801f0e1e 0x1bb403d8813000e 0x162400fc07703d6)) (q (w 0xa34071819680d7 0x57c3e7870f0a7e 0x18020bdc7b702ca 0x65e0f586ed00d6) (w 0x374079853f1471 0x18e4316884f12ae 0x7c05e87cf032e 0x1ac3ce80770576))) (q (q (w 0x18cc47281e4817b 0x7242c082c510be 0x38c41080591726 0x267442788130e1e) (w 0xaec114817b017a 0x1bb403d8813000e 0x1e7400f807703d6 0xe6c427406b80d6)) (q (w 0x1ac329401f803e 0xf3200fc01f0f6e 0xa8c427406b8e06 0x2f63c184ba80ef) (w 0x184c3e884e30039 0x10dc30b88451006 0x23ac48c84bb023a 0x1bb40f781470bee)))))) (q (q (q (q (q (w 0x1ccc00a84bd00d6 0x12543ce401d803e 0x754376401d803a 0x1ae0f7816b0f9e) (w 0x740b484950f3a 0x1eda00ec01f0e66 0x1cca071c813113e 0x1ec409801f172a)) (q (w 0x4cc02187cf0f6e 0x1c07c8a9882f7 0x12020cbc00d002a 0x24641c684010836) (w 0x27c2fb887f099e 0x204c41683b50376 0x65437687b70e66 0x12bc00f807b1686))) (q (q (w 0x211c0cb801d023a 0x5ec4238e2902f6 0xbec6f58594813f 0x3e42a381350a9a) (w 0x247c2fe86b301c6 0x126c1da8c650cce 0x11141e68803108a 0x204c00a8417086a)) (q (w 0x1e7400f873300f6 0x5a4043801d013e 0x3e6167800281c7 0x38e0b480e30979) (w 0x5425e86170975 0x154421b8844826b 0x1e7400a849d108e 0xed407186ed013e)))) (q (q (q (w 0x204c00e81351006 0x105c559417b80f6 0x4d4401817b097e 0x1bb400e807b1026) (w 0x7600f873301c6 0x27c3ce80e300d5 0x7600f8733003a 0x1ae3db822f16c9)) (q (w 0x204c6b38e0f0cc5 0x17dc48c85f512b6 0x1ec00e8d930286 0x5da04fc01f0e66) (w 0xa4416282e9006e 0x1ac11482251472 0x18bc387882d0f6e 0x38e6c981430bea))) (q (q (w 0x211407184fd1975 0x115c23483791176 0x17d44ad88130292 0x1ec00e8d930286) (w 0x27c401801f0e66 0xd340b740e383ea 0x29841d082fd0d2e 0x1c03b8cbb195a)) (q (w 0x7400f807b002a 0x1bb203bc83b04d2 0x1ac1498deb081e 0x9a400a84fd00ee) (w 0x200c03d801f0e66 0x163407183af013e 0x1de04f88030922 0x38e1bc850d12a9))))) (q (q (q (q (w 0x38c2d8854d0921 0x11dc5aa84550f6e 0x1c3c4098077108e 0x17d4497895b0c5e) (w 0x1ec00e8d930286 0x27c401801f0e66 0x10d425b4077909e 0x2a440181ef0112)) (q (w 0x27e00f873300ee 0x1eda071c8750921 0x204c42380e30e16 0x27c27e80a91006) (w 0x1ec00e870f109e 0x1de00f873300ee 0x10c3e7853f15d1 0x746c980770f3a))) (q (q (w 0x4cc00f873300f6 0x125403bc0770f3a 0x18e430f85ce813f 0xc84428824905e2) (w 0x2a447f87e312c2 0x20b43ae879d1bd6 0x204c02e809f0f9e 0x1ec3998d930e1e)) (q (w 0x7400f80771356 0x28ac071c077052e 0x2b241b286b88267 0x1e740998417079a) (w 0x26ac071804302da 0x1ccc00e8d93002a 0x38e03b807b003e 0x184c099c4e30fa1)))) (q (q (q (w 0x20ec14b8845026b 0x246447582071006 0x10c3ce8b050bee 0x18020bdc6ed1026) (w 0x214431c87cf092a 0x204c04f879d160a 0x1c3c071817b0dda 0x7403b807b0e66)) (q (w 0xc441cf401d803e 0x12cc5e48469108e 0x1c3c51e88510cf6 0x1c3c0b3808719fe) (w 0x208414b84d719fe 0x1e7403d8813003a 0x7c3998803092a 0xcd403981ec80ef))) (q (q (w 0x21c03b830d01a2 0x135c67f870f02ce 0x204c00e8821052e 0x200c24a879d00f6) (w 0xd1a039c01f0e66 0x16542598bc9049a 0x17dc42888690cf6 0x21e51e892300ef)) (q (w 0x21144168073050a 0x74410829709ae 0x12543ce807b1026 0x1ce00f87331006) (w 0x1e744168deb010d 0xa4c043409f908a 0x135c04f80730dda 0x20b44018297108a))))))) (q (q (q (q (q (q (w 0x7c399807b1026 0x12543ce801d1042 0x50c03b896080e7 0x1ce103807280ef) (w 0x1922043c1950ba1 0x6541a8409f832a 0x38e0ca864c81a3 0x17220a1c1950e9d)) (q (w 0x65457c417b832a 0x18e0ca8062832f 0x34a0ddc1950ba5 0x65427440d3832a) (w 0x74e0ca8b7483a3 0xeea0eac1950c9d 0x65411341e5832a 0x7b60ca8b4483d7))) (q (q (w 0x3ba032c19500c9 0x65421440ef832a 0x89e0ca889c844b 0x942124c1951bcd) (w 0x1443414195832a 0x946181813e80a3 0x10ea10fc13d043d 0x160c634427b8b02)) (q (w 0x84609e82108547 0xb3a174c5ab0ad9 0xfec0de417d82fa 0xb3e5d3884e837b) (w 0x1c4a178c4fd16a5 0xe1456e43039c2a 0x2a448d8a3c861b 0x37941928736866b)))) (q (q (q (w 0xd4625c8b52864b 0xbc61c282f109bd 0x342c5835108cd 0xe14447838505e2) (w 0x346fc8388801b 0x8de11b800d0306 0x7720a1c17b0285 0x2dc20eec513077e)) (q (w 0x39240a242f1851e 0x9140e0800e86a3 0x10c52f41c18412 0x22445f781c10412) (w 0x82600381b100ae 0xe9411d84ff1af5 0x15c10485830416 0xddc29a42098362))) (q (q (w 0x12dc28a84ff1af6 0x15c4d7820886a7 0x3d463e86828413 0x4fc376899b02b6) (w 0x1ccc02e80a50136 0xb742e681e502f6 0x1d7441687b70a7e 0x274035405d863e)) (q (w 0x152c3db409b851a 0x401840a5845e 0x17fc2f0852702ee 0xb141ed875d105a) (w 0x5142fa862f0d4a 0x1d74416828b051e 0xb7404d822f0452 0x1edc05282e305be))))) (q (q (q (q (w 0xbac6b285b68003 0xbec12a82d48063 0x2ac207ac0f71626 0x8b4075846d0a82) (w 0x179430c817b01a2 0x1841f180850bc6 0x18612680cf0036 0x9d40308b890bcd)) (q (w 0x22e435d8627137a 0x186213809d0eb6 0x3554042c383046d 0x22a464181fa81a3) (w 0x15642d8422f926a 0x9564cf817e849b 0xdee16188f71acd 0x310a088c1111489))) (q (q (w 0x1a0a08bc1170926 0x743f5830d07ca 0xe1626c8544861b 0xe264598a0f0589) (w 0x12a21cdc28f0f45 0x9c21cfca39117e 0xcdc1018285033a 0x28e416282db0392)) (q (w 0x80e11486270c66 0x202436d43bb8a3e 0x1ef21dfc7bb1cb2 0xf6e234846f171a) (w 0x1e921cdc39b1395 0xdf21f1c7c501da 0x1d1a1f2c3c701f6 0x10c421983ed0432)))) (q (q (q (w 0x102e25e84bb0242 0x269a163c2fb058d 0x320c001441b83a6 0x16401c8156884f) (w 0x10a60b088a88073 0x12c41d383650a9d 0x65426e860a8863 0x30a42cc801b0372)) (q (w 0x129c33d86b30fa2 0xa4c3098667123e 0x10ce25382728037 0x9da21ac3650c25) (w 0x83c00144378452 0xcd427081de8877 0x1116071868a866b 0x1c8222bc663102d))) (q (q (w 0x2a0a233c7c71056 0x1f2c5e4448185c6 0x1c7c08e80608907 0x1e243a087b1031e) (w 0x14c426d84ea8923 0x11b407180d30d26 0x10042598bc90762 0x247443489190cf6)) (q (w 0x218407685f710a2 0x1e5c3c987890e3a 0x1e6a071c2930536 0x3b42fb891d065e) (w 0x1e4c3c4871d10c2 0x21a4263429b81c6 0x218407685f700ee 0x136c27189da865f)))))) (q (q (q (q (q (w 0x1cc40fa801b0763 0x1244197872d199e 0x6e02f829b01c6 0x2f24263825314d5) (w 0x19ec35980cf0966 0x31e4333891f0bd6 0x57407a40cf8142 0x198c536881881c7)) (q (w 0x1de207ac6670d7a 0xed42ac806316ee 0x19ec351891f08de 0xbc420042539792) (w 0xa6e43488eb1232 0x1ef2178c2c90005 0xab2248c7ad187e 0x12443d7420f841e))) (q (q (w 0x10c10682ac8937 0x12c665d8002841b 0x152a25fc86f1015 0xa6c22b44c781ba) (w 0x24645d6829b9232 0x10de054843688af 0x94c3b182e30e89 0x135a26cc41d0ab2)) (q (w 0x17d2225c41d0896 0x2a473842b98572 0x13a6651814889bf 0x13a228ac0430c11) (w 0x63c3dd44e9843e 0x83c364418f8f12 0x2a41478076841f 0x121e243889e80ef)))) (q (q (q (w 0x319413a802100cd 0x11ec074890b0806 0x66419086390ee6 0x19e14782e312da) (w 0x3a624c831319c1 0x19a13acb691851 0x37744564067883a 0xc86171839e8627)) (q (w 0x1b9465082991505 0x34ec1d14499902e 0x27042fb83791232 0x324228fc3b5115a) (w 0x21440988ce90e92 0x2a431c863d0536 0x1e943dd8789140e 0xa3c2f4429b827e))) (q (q (w 0x147c496841d0452 0x2f2228fc0ed027a 0x1b6a298c7af0262 0x2fc4298453f954e) (w 0x209c03b87a28a63 0x1de4268837018a 0x16422a0c0a903cd 0x14d427289df10d6)) (q (w 0x1e442d945478ab2 0x156417185470a1a 0x15363ec813e8a8f 0x1842028c05700a1) (w 0xa040684087810e 0x154623480d08a9f 0x4fa2b6c55903d9 0x355c3d14573957e))))) (q (q (q (q (w 0x4fa2cac41d0902 0x92c14145c9840e 0x16141ac8d7a8b9f 0xed41ed88f48b0b) (w 0x6b409f8131001e 0x3344009858900ae 0xe0c3d683790ade 0x1ebc3dd84fd119e)) (q (w 0x87c2bb84548ba3 0x194406c45d38f5a 0x7f436d800f015e 0x4746b780610426) (w 0x281c31c88f30ba6 0x17443c482010536 0x1ec43a087bb0f5e 0xe5c6688a0b0f5a))) (q (q (w 0x222c1e983790ade 0x233c1c18b790a22 0x6fc5c640d989fa 0x6b411d800f15aa) (w 0x202c30e801300ae 0x162409f890f102e 0xe0c1bc856f19a2 0x2b2a0d6c4fd119e)) (q (w 0x14442c241bf88e2 0xa6c3ba83fe8537 0x13f4288888b1416 0xa6c28f813e8537) (w 0x1e843c981bf0df6 0x282c0e4856f0f2a 0x13f4467838306f2 0x11a42c241ad835a)))) (q (q (q (w 0xb14319867314ba 0xde450581c901da 0x8a427e88cf0a22 0x69c0f58bec8537) (w 0xb1415f82470342 0x242c316800f1166 0x35bc31c821303fa 0x203440b8811140e)) (q (w 0x6b4114829b0ea2 0x233c0e4838301b2 0x13f42b78a0b19a2 0x6b614789ca81b3) (w 0x4a0f5c0370589 0x36445343979332 0x7042b485ce87ff 0x39c4558809908d2))) (q (q (w 0x15c09f841d076a 0x4c52d8589000e 0x274413f451f81da 0x242c31683888ad3) (w 0x147c2b48ad88713 0x13f413f884f193a 0x3641ff8529073a 0x1ec0288c8087ff)) (q (w 0xf1c1b5828080a3 0x4fc55c881d046e 0x148c4ae84cd10b2 0xd0c56c828f00a2) (w 0x2ad4294884f022e 0xe741c1800d09fa 0x1ee06c813d07fe 0x205a06cc42303d9)))))))) (q (q (q (q (q (q (w 0x1eec42682e310c6 0xb0c5fa85b68503 0x18e431d862d125e 0x142c28681c913be) (w 0xa041b5c3830a06 0x13f43dd884d05c6 0x4fc09882528503 0x24bc0f643ff8e82)) (q (w 0x21cc21183290c76 0x11bc1ff85890402 0x7b62ac87b10a56 0x341f28ab90e85) (w 0x1dcc18584008847 0x4fc09880a90dc2 0x1bf22b4c2010f12 0x2ae42118d9d0be6))) (q (q (w 0xe0c1a187890ad2 0x149c00181ed0f5a 0xa043de87b50ab2 0xed4451442380f6) (w 0x15c09f80c50ad3 0x392440c80130b12 0x392429380030736 0xe6e03d82811082)) (q (w 0xa0c0478257160d 0x296c6898447048a 0x11a429380b70006 0x204424c82850e0e) (w 0x13642408d2f11b2 0x37bc2c4813f083a 0xb8c0098005000e 0x18e426e8360816f)))) (q (q (q (w 0x1e4c147896d0d8a 0x112417185591022 0xa0409e839b016e 0xe7a05bc42300f6) (w 0xf941be80c901ba 0x4fc55c8255078e 0x916006828f0b2a 0x16f413a8a29027d)) (q (w 0x37423289e508d2 0x16cc36685dd0586 0x9143d18d8305c6 0x142c28683430392) (w 0x2e8404083830a06 0x13f41408423016e 0x231c28540b780f6 0x91631c81c911e6))) (q (q (w 0x4fc12bc9df15da 0x1e5427e82818b12 0x209c40584bf0642 0x1ec05b87af104a) (w 0x1ebc41382e306d6 0x2de03d84fd016e 0x20721b0c44904fd 0xdae44d8d55001a)) (q (w 0x13f436487ab06c2 0x2dc1ce80b700f6 0x2de1e9821c80f7 0x213403d87f30afe) (w 0x1d2437543618a52 0x222c05b439b8e1a 0x108e03d85110afe 0x4a424483531861))))) (q (q (q (q (w 0x1d2427e8589027e 0x7bc6d341298fee 0xd4c09487a286a7 0x1ef409e88511216) (w 0xa6408d87f70e92 0x46e3fb87490de6 0x1c52094c3cd01ad 0x108c08d87bd1c2a)) (q (w 0x4aa08dc07b06c2 0x1f9c386843d02d2 0x5a62c4813e8257 0x1e72211c79f17ad) (w 0x1d2410486ed0136 0x1b2400e88a1103a 0x2adc211884f1292 0x2b6200ec97309fa))) (q (q (w 0x19b4216813f0b12 0x1baa04dc6c901da 0xb8400e85230256 0x914600401d8d92) (w 0x2b642c4813f064e 0x3b404d801d073e 0x13f455b842304fe 0x46c3d586c912e6)) (q (w 0x39ea00ec36100f6 0x1c4c6f488511cc6 0x95c73d409b8de2 0x1224042411b81da) (w 0x21408d8816810b 0x8c43d082090136 0x7427e80030de2 0x20fc293807b0f76)))) (q (q (q (w 0x26c3a483028137 0x26e03d87f30f76 0x29ac23484f1027d 0x18f449788690b62) (w 0x196428683290c76 0x46e2ac8dbf0db6 0x14ec34481c717b5 0x2a3428581fd0bf6)) (q (w 0x4ae1c18c8101a2 0xa1409589e10f59 0x1ea43a486fd09fa 0x196428689a0838f) (w 0x46c3a480c9038e 0x1ea43da85270006 0x26c2ac807b0b56 0x18842a3411b803a))) (q (q (w 0x24bc2da8469038f 0xb8c2ac89df0c76 0x26c03d801d0236 0x46e4cf87488137) (w 0x226c13f80ed0501 0x2b641048ba7103a 0x14a42d584fd051e 0x37c23f41fd909e)) (q (w 0x27c6b2867701da 0x21a42c9852d03a6 0x18f426483930c5a 0x268c4d083df0c72) (w 0xb8c0fe8481116e 0x26c29485590d92 0x7603d84af003a 0x1e2c28f821d0f8d)))))) (q (q (q (q (q (w 0xe0c1e987c50536 0x233c55b856f1c16 0x1f4c3d287c109fa 0x742ba801d0faa) (w 0x26e23c81d080f7 0x1e2c1b28443027d 0x16f468e83a31452 0xe0c37f83af12e2)) (q (w 0xf8c06f837d1902 0x27e00e87a501ba 0x5da0feccb50d55 0x2ab42c980370522) (w 0x18bc4ad8869058a 0x13540a285f50bee 0xb9c17581fd0a8a 0x16243c58229174a))) (q (q (w 0x1f2423784d9027e 0x1f3429385590f4a 0x18b436185b082ef 0x8a44c982c508d2) (w 0x72428683430f16 0x1f141c1850b0a06 0x1e9427e809f02ee 0x743e9807b0ab2)) (q (w 0x355404286fe813f 0x5de3d283e301be 0x1a942a183b502d1 0x1ec58f87d30ab2) (w 0x7404f87c702ee 0xc41c781d282d3 0x11a421285b114ba 0x105c3a484b70dba)))) (q (q (q (w 0x21a45aa85910dfe 0x17dc317895b125e 0x5142ac87c10bea 0x1ec3d2816909aa) (w 0x5dc3e685230fa6 0x5a600e809f0f8e 0x21d436e811b0dfd 0x1e940b4878b085a)) (q (w 0x1f1c0bb807b0fa6 0x22aa0b4c01d013e 0x11a406481fd8392 0xe0c06880850a16) (w 0x5dc0b487c51aaa 0x16ac2ac809f0f8e 0x743d287d300f6 0x684459401d89fa))) (q (q (w 0x27e1cd881e80f7 0x1e220b4c0a90b91 0x8ec6bd4177835a 0xdd46bd423b8026) (w 0xa122c5111192 0x154461442579bfe 0xa463b284228503 0xa14dc7490a7d)) (q (w 0x341c13942e79bf6 0x1ec2e642eb930a 0xbac05381e500ca 0x1eca032c0eb01ce) (w 0x1ee0748d6f0426 0x87c1c186991add 0x326424a817700f6 0x1b243dd801d0a22))))) (q (q (w 0x1ee3da85270006 0xcac14a82f300c9 0x15ca032c63f0c4e 0x1eb403285db040e) (w 0x12543c487410f62 0x1d0a032c7bb0f6a 0xdf464083c900ae 0xc06e8065001a)) (w 0x32c7b50a4e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4868318102952823195203302366568479),(1,1425454),(4,98967590600839),(6,1794187),(7,810744151738220686),(9,100614307520609),(11,1116972981198831736),(13,20463453995171895019789112561243893638136024211478),(14,1116998273187340319),(15,131952066846832),(18,123709487775768),(19,14564114486),(23,20771641883030752353646863253835735065),(24,114859537981668596111482906),(26,54981219147803),(28,116010222092447),(29,986393881107906624),(30,13624508557),(31,9335169526508658475123),(32,9150566945894354174049),(33,1581239),(34,864787346461286464),(36,132506990493897),(39,1085473624411078809),(40,131956093608048),(46,2676342622983798153822389905472581467275083782),(47,14362787926),(48,164713282907300581937537245383196120678425),(49,284757040223120367769810034722),(50,5030498133183366439973013655117851),(51,170161290062386625613588299056110062788630),(52,8892375602351176343746),(53,4868318102952823195198354429829142),(55,1116995523670524024),(57,1080944732324888602),(59,2810231492345568855069737275295586036127883290),(60,134702389682331),(61,76473708540479242636836895),(63,139104932995288),(64,124259512303790),(65,117660295028871),(66,123709756252294),(67,1346594981489491974),(68,16980386013),(69,869297544567799922),(70,869294244556415123),(74,1135039062660849834),(75,139102583791803),(77,20771641865699894035115444214281109538),(79,873754409245573144),(82,4868318102952823195203302567895071),(86,1013397337870090382),(87,7932973744041330139274),(89,9187564039927309598914),(91,1139543211977048258),(92,15033172015),(94,15100805262),(97,1085473624813707417),(98,9298276029016866521177),(99,132506319429812),(100,1135012671697158205),(101,139104395567159),(102,103367400738063147178860569),(103,20106885871129542798877226544669319193),(104,1802459),(105,930968390707639553604299948108),(106,626459019985033346628990541982),(108,7707625170971742298594453777776729),(109,981870487519322139),(113,106115422740637),(114,8043645193032022056987),(116,1139543209023873138),(119,14942272559708702466054),(122,71783423479384008735369059903935291414),(124,102814673125422),(126,8264983604474263158880),(127,8080493645739030790198),(132,8301994203254759858316),(136,1013430325769355422),(138,66196584740194986375766131),(139,1139531115335729310),(141,15100780697),(143,8892344074953620176926),(144,1085491218274975904),(148,68009604498704457622798484),(149,614091105605122149400161222831),(151,981847947531182163),(152,9150593984536695742522),(153,93696215596118193891368985),(154,103374595103368679958962201),(155,981871590654828571),(159,14362820694),(161,30226244885662377158197254),(164,3394610782210705539094),(165,1013430876867494082),(167,116561924391106),(168,252231818252902425),(170,8892398124745010569386),(180,837732206544936983),(186,10847144907794660253702),(188,203417369329699),(189,1751918947952836614),(190,7342646410684658729098),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(195,14905419600110310195234),(196,977399330331181209),(197,873793445264703622),(198,873797843311214726),(199,5030592244737567328732507689680954),(201,14362935371),(202,1747451637511463003),(203,14942272545964605792262),(204,36573585126071831024336951),(205,107214464712872),(210,1116992771199459367),(212,179227241013254),(214,544971292730974234),(215,963870935370252352),(217,139103321989277),(218,100066833784966),(221,15089702383366206349318),(222,8701708382996231959396763923308599),(223,29319808766378283138105373),(224,3772981326741708165829318463864974),(225,1139543209158238323),(227,596755109130037024306250653755),(229,2535578526833910179499284430675994),(230,1342104577746755594),(231,74962256122560483270328472),(232,299613227610234533879222730786),(233,504463087286976556),(234,1837537374155579485),(236,100067303481483),(238,16174915770),(239,284755831075894770665110487071),(241,4612095886679771406365),(242,14351814606019314769930),(243,37782289463144991978414102),(244,8855256894083166822423),(245,11584893080700599877643),(246,2765620474041787619402231331612409162858242106),(247,1013393482733314071),(248,869296444452053046),(253,788217355763269766),(254,51686190997011962943463450),(255,136351992635512),(256,9150449853955188408377),(257,1059735010793124028277760385050),(258,54981219147786),(259,1761394),(260,12282355847),(262,12953444525),(263,837769597994508346),(264,8301854571868054609943),(269,8043492053604811415611),(270,16980386008),(271,981886983817388059),(274,36271464338121268625244184),(275,213311967469652),(277,131951596724248),(278,11289920815357093109778),(279,788217906391654553),(280,37783174906860529969782809),(282,102816485367922),(283,120960977551494),(284,842266599142613106),(285,74962293209700663739490401),(286,139103321710749),(287,102816283836462),(288,837769598330101906),(289,950359589014364275),(290,139104865886407),(292,309515236545922655257369051170),(293,139102986379445),(294,14020088512500852424796),(295,819754099772031030),(296,963874235381686358),(297,309521584070576447408053084194),(298,94018043199622),(299,14429511726),(301,1103484175300837491),(303,9334926302439818911901),(304,9298127374490807648380),(307,950326047667380249),(314,37783396461465091665748028),(316,8338838080880394887194),(317,136904298930370),(318,6899902026121064046707),(319,16107913306),(320,1585387473478623319),(328,1139534415481454786),(331,2039922),(333,1020130601606681125857736007738),(335,16107962481),(336,1134992874849968189),(337,1121493075983941800),(338,869290946692645017),(339,1414224295265525810),(340,157788039290935),(342,100067370721453),(344,8855306451825036828784),(345,9187347845152077373612),(347,1121498023584948377),(348,390686196393306489824688778582806392684566),(350,767549120744280908782603853851),(352,94905288935630121780789279),(355,869297544232296605),(356,139104395731119),(358,1085491218207809689),(359,1966219),(370,846826250805483333048840445974),(371,100617126207534),(372,940900322070005173692329197628),(376,139104395730990),(380,124259512230063),(385,9150287688076867624991),(389,14697603155),(390,8855450586807476281456),(391,131953476337832),(393,409863304178294813),(394,626471413245774496235523522732),(395,16443531378),(400,37783396492972694656442394),(401,1013431425616298014),(402,5030592236878368783466428287647774),(406,100067303481398),(407,20106885871129542798751118058454245398),(408,136904298733721),(409,1085473625686343726),(410,156547004439992124269309886307612993249306),(415,14429708423),(416,120410952908914),(418,118208171556999),(419,307044495029306098179413598260),(422,7933045819780329840787),(424,10552672637127211581471),(425,767590832042617238132737105951),(429,129757540212782),(430,1121528812729376962),(431,136355616891085),(433,117661972889794),(436,23757373539),(437,138554573078747),(438,7305748408491983356039),(440,1139547610023477408),(441,614086269569707707120303153209),(445,284754017687187867269845041178),(446,14698561690),(448,1017933926671949939),(450,111829918476949987696984103),(452,8377068488243220769338017951662106),(459,968374534729048161),(460,1121520016837673154),(462,16107962464),(463,36574249087246450819522586),(472,4464575984432851640345),(473,8265123215508995792923),(476,1302667),(477,477898054357098201989523955738),(478,1117024661265236065),(479,614074480144493365903556558903),(481,1753293),(482,986406528914530418),(484,120410684416114),(485,11585253399457786454071),(486,1013429226861772953),(487,132506990600392),(488,121510196109427),(489,1139543211440177346),(492,136905372278830),(493,72844643635781692839125050),(494,1121502422638174368),(496,299616552599018869327990562838),(497,8043645209524696244251),(498,120410952933523),(500,1139543209292456105),(501,1121515617918664857),(502,8892375600152152965314),(503,14698078355),(504,7158178974346951868550),(506,8154420248466060157078),(508,75263934292251464387018867),(510,792357796619945127609552519280),(511,41210611658978166511178838177156390970),(515,1013430327245988034),(516,98968060395688),(517,8892344071654682927264),(518,14698602650),(519,1139534413803561113),(520,869293696008708231),(521,896316391606640786),(525,7707625168250773634632013819772957),(531,87971601735726),(532,106113543643271),(533,9335065932174169137346),(534,36574249060222102396944409),(535,810744701695393960),(536,2880386919247455449561810877210646),(537,1950089428668399638),(538,12618469229269472436249),(539,93695994163116321102151711),(540,720663361620754478),(541,132503030833198),(543,9187564032779477336240),(544,1445724206372970584),(545,391858252256043039),(546,195170025504844),(549,74962256262186360202010711),(550,9150296712870456139806),(555,69955653855569445169670854628402978838),(556,986336152653324319),(557,9003029042994028437618),(559,9150296712868308394014),(560,1121502422705201312),(561,123709622509771),(563,614085966415816501892018495552),(577,37782510941183410327478328),(578,1013422079365095577),(579,299610809352798466244438581279),(581,1121520015293808797),(582,65893357062023359596052636),(583,986406529451647123),(584,5111707018196643172749321368453142),(586,1499250),(589,5111721883151140672952913604591638),(591,65893098771575330949005467),(592,1558357077675171922),(593,1135030266232520905),(594,1099002567986659442),(595,3547447),(596,1441218405574606903),(600,124258371461166),(602,7158178972145177116786),(604,15235440754),(607,8265123232001669980187),(608,15235178610),(609,1859799),(611,5719008612545263525943),(613,1666451723256750181),(614,4464621025927757307959),(615,3357676757270472679446),(616,111610229211183),(617,136353804632179),(619,9150666047630171045977),(623,34759975017706603835482143),(628,4543799549295909006867944270192662),(629,1621357445551800360),(632,1117025213840326871),(633,1121520015965175968),(634,102816552444043),(635,14564376778),(636,1008923974476546137),(638,1859699),(647,1139540463198052466),(650,131956429299766),(651,16980222122),(652,986399381619105906),(653,132506319167534),(654,8265109706363072757856),(656,1135039063399170220),(660,16644964472),(664,5030592243527608216680139489493048),(665,9335169523761758806131),(670,9298239983722609852550),(672,309512516093767536779098251295),(675,72842392862798617900490811),(677,4243043903918284660762),(678,64684394083149373866696735),(679,139102919393474),(681,616564265563687257995042103411),(682,837732206746263575),(686,869290946961080477),(687,2213875024314985824278),(688,1139540458902626459),(690,986394980821057670),(691,19194404895),(692,5239393280924345622554),(693,6936818044912748806259),(694,940872213253382007459265871956),(695,76473708761177622731669619),(696,10552519497145680912406),(698,16107700288),(699,8265123232005697019962),(700,1135026963334570077),(701,8043645190834743615543),(702,1085466478256726191),(707,6899902032168378056819),(709,8080637785666051260531),(711,37782326473739374294351901),(715,968370137823658131),(717,2398342469450127876118),(719,139104932995265),(721,13873000948669119651865),(722,9150566931048664883227),(723,396364600662286361),(726,1414215499172503594),(727,76170591488721169762705458),(732,8043618185727237677083),(733,98967590625448),(736,37783396443450692887576605),(741,9335169526510000865474),(742,14315123789751604543522),(745,856722215074999740898906423327),(746,15089887040847405711394),(747,309521584070576447955929595929),(748,3481903),(749,3514655),(750,3547451),(751,37782916774058281973399612),(758,3416349),(759,1013416031648391321),(760,3547421),(765,1013431426891710658),(766,3547423),(769,9150404801458388541468),(770,34759015656393339046174742),(772,131956429209654),(774,3350823),(775,1139547611097301186),(777,12618117929805699014681),(778,3383599),(781,3219763),(782,9150593986729276547159),(783,175926222970921),(785,16107405340),(786,1237127),(788,37783211994004011390222378),(789,3350841),(790,3383611),(791,3416379),(794,1711498158918041660),(800,3547457),(802,1085473624812920889),(803,963870386419859479),(805,3318087),(811,450406147326304266),(813,1139516821147566234),(814,1085473625149415595),(815,8301904116411758010391),(818,80273610948655),(820,16980517033),(821,80273610948710),(822,36574249204354882658844697),(823,9150296712869919252510),(824,123707273224246),(825,3514715),(828,8154433776309922652310),(832,12766061183063787266077),(833,1080944184179867760),(835,1013428126679048349),(839,8043748796172604792967),(842,1837530227665584168),(843,1013428127350145184),(844,129755929518255),(845,1085467577567010958),(846,2040035),(847,284752808613717738307371589657),(848,166581850529823),(849,3383667),(850,3416435),(851,8265105217604838694970),(855,10738720903),(856,136355885326525),(859,117661301801154),(864,4611951758295274070038),(867,1013431425616593053),(868,16107651130),(871,23689682970),(874,810742502202212376),(875,1067421837338091579),(881,391843957598109727),(884,132506990633161),(887,10478313634401941168154),(891,4543646026293627706599692049244219),(892,4612122917624928018491),(896,15839346731),(898,2332717292293651395036583345496090),(901,1135039062660833455),(908,1441187618846343197),(909,869298644481982494),(922,103367400765086945107173401),(925,309519769833269774274917711901),(926,9298276029017134923869),(927,37783396492986990186651673),(932,123708078530713),(933,16912449649),(934,238052656554043),(939,1008886590141939808),(943,14832836750),(944,1139534413803282585),(946,14698594509),(948,963853891262005337),(949,98967926169768),(950,9298140884736309698590),(955,1121499673859096746),(957,869298093652418713),(958,4612122915974116999197),(959,117661972414599),(960,467997858884264306003884032134),(962,1013419880341561501),(963,1116998272919207993),(972,1013430325702033561),(975,120411087536322),(981,16913399932),(985,837768498281513018),(988,1121520015294079133),(993,9150553421901131235448),(1000,11437526309087280939033),(1004,4464503914743447609375),(1014,1032507885051049904115563323421),(1022,1085467577567010975),(1023,1085473625283616927),(1028,36574286124867380446683161),(1038,131951194357894),(1047,14430060714),(1063,1966254),(1064,3383583),(1065,968380033428308121),(1066,2398346975798534291481),(1067,9298140883638609731611),(1068,1117015863091576921),(1070,19260776508),(1073,37783175050993310567456799),(1074,29058670648),(1075,35737886253078),(1076,3449209),(1078,97318255845422),(1080,34760196396652087829258262),(1081,4464634536726975152184),(1082,37783396492986988307603485),(1083,981886980193509403),(1084,2892063),(1085,96217066496030),(1086,4464503914743111925791),(1087,3394610782212584628246),(1088,16106963041),(1089,131951999328286),(1090,544999332492353592),(1091,4464580488581832212536),(1092,14765744338),(1093,1933507),(1097,1288149352678916127),(1098,128106058031264),(1103,10551947485560669921311),(1104,8855301932278463569979),(1107,131956429242426),(1108,87971601784967),(1109,37783211921946417352228890),(1113,11437526296992653131814),(1114,4612095886679368613917),(1115,1441220604597854264),(1120,4611978784842518511658),(1121,228706807717947),(1122,1013422627845570719),(1124,16980517096),(1125,123709823656089),(1127,139104396001482),(1132,37783396492990289057349692),(1133,968361891486441614),(1134,96218006151322),(1135,37783174906860530037088278),(1137,3121439),(1138,3514721),(1139,1008889886260535383),(1141,3449143),(1143,1013410532143898771),(1144,707150362641645626),(1145,3383643),(1146,3579082731499056414794),(1148,2580767),(1149,37783211917454912755327005),(1154,130305081319584),(1156,1008893737302753326),(1157,3383607),(1160,292764214899187734),(1161,1139543212044009646),(1163,9187564015185411948574),(1164,3449175),(1167,3383639),(1168,309521584070549423609117614102),(1170,1013410532143874201),(1171,58639839069354975732777094),(1174,9150593984536427307062),(1175,3416445),(1176,9150593972441799458873),(1177,12765583798203610259485),(1178,87971601817739),(1179,102815075917963),(1180,76166791265757514066042909),(1181,96768768688287),(1182,3247018808625449877526),(1183,87421711753363),(1185,842261101920067731),(1187,1139516821147631770),(1188,15168037003),(1190,9597673518),(1195,96217939001494),(1196,1085473625686343855),(1197,3416411),(1198,544997683224911928),(1200,2066283061724846440470),(1201,9298028305192797995054),(1202,1085473624679514269),(1204,108863329386635),(1205,117661167575174),(1206,11806479223652350386231),(1207,1013397337870123150),(1209,1966275),(1210,1134992872366907451),(1211,837755299443515453),(1215,66196141802114400809312278),(1216,837756402579324955),(1220,1135030266030686301),(1221,13557538989),(1223,27649384504),(1226,16174678125),(1230,968380033428332691),(1231,195),(1232,4612208495362153349176),(1233,4612208486566060326968),(1236,37783396443450693088903193),(1237,131949046661206),(1238,7651246166),(1239,10134601863),(1240,102816753819802),(1241,1117015867454570701),(1242,72844274448711835198390328),(1243,76169411027718040785748122),(1244,1013412731167121555),(1245,34760233285634986286137366),(1246,13872496542762679066649),(1247,9298275992726473170974),(1249,227054990057503),(1250,16710942806),(1251,8053899350),(1253,35737886253082),(1254,8053997654),(1255,7651115062),(1256,4464521929141889982495),(1258,132506721984687),(1259,11208343687),(1260,13651153631026661179442),(1263,175930249584699),(1264,4612231017210325770269),(1266,76170591763467142023053466),(1268,614085966046746482738434072614),(1269,1116976274834137143),(1270,6973134995332050141206),(1272,76171218835662161023672476),(1274,14020088512500852293692),(1275,13557424287),(1278,87971601760391),(1279,14020088509751603503133),(1281,14698463374),(1282,15167774859),(1283,175929981149239),(1285,139104396001450),(1286,1666466560019808306),(1288,111062486999175),(1291,1139543211641405614),(1294,7084369466306188484638),(1295,16710811702),(1299,391843957598208031),(1302,4464359791307088150553),(1304,136905372541104),(1306,96218677321870),(1307,68311208714765065155330182),(1308,11585073225236054728730),(1309,132504104575136),(1310,1288077325875011610),(1314,14698438810),(1315,1013416029702013078),(1317,1693481561116835896),(1321,91819892490375),(1327,131954281717937),(1336,123617277192009961460531234),(1337,111063963394207),(1338,106115020226720),(1341,1425511),(1343,35737819144217),(1348,563009333223759931),(1350,1794246),(1351,130307229155533),(1352,157786428899416),(1354,2842911),(1357,252231819058208790),(1359,1085497268139204777),(1360,869298094524833945),(1361,3394610777814538117142),(1363,226507516026905),(1364,134702725243050),(1366,12765709902292852490266),(1371,16980394189),(1372,120410953080967),(1375,157236001693727),(1376,11437445235497895346198),(1379,396364601467592726),(1380,3247018808627060531226),(1384,596754805238559823592804253838),(1385,1008927827197239452),(1387,4612208495364301086808),(1388,16107618358),(1389,869297543762387097),(1392,87421510402187),(1396,35738154688538),(1397,132504104542368),(1398,562985691508981786),(1399,3514711),(1401,123709554942105),(1407,117661167534155),(1408,12482723887),(1414,869297544366366874),(1416,15101239456),(1418,102816485294234),(1420,76166090208411872295133243),(1423,27917541402),(1425,157236269932573),(1426,175926222970905),(1428,1715922041670549530),(1430,4612172457219889520669),(1431,13288988831),(1432,103366643802266),(1433,23287308348),(1435,4612172457768705581082),(1437,14020088509750865256508),(1438,292766964886265882),(1439,123709487841433),(1440,8892393559566422908984),(1443,981886983818403975),(1445,16712040618),(1446,9150598488137263218840),(1448,391848905467682847),(1449,1851531),(1450,940939013525403965817992208413),(1451,623996741502664501104538255512),(1452,1121523865061097589),(1453,16912449583),(1454,14020610960294868123708),(1455,120960977551387),(1456,4464503924089631793177),(1457,7896044216647773003834),(1459,1139544860908806301),(1461,1135039062661095628),(1462,12618009843415447429145),(1468,16175087821),(1473,1017924578943811722),(1475,224307217752070),(1477,12765709898993713274909),(1479,292764215704543257),(1481,819751350858530950),(1482,562999985562935327),(1487,132506990485703),(1488,132506319544525),(1490,309521584070553912365539541018),(1491,1433739),(1492,7489792475123534782486),(1493,1585335794821431325),(1495,9298023790046821474326),(1497,1139543211976966304),(1498,842268248410013742),(1499,12214255663),(1503,8855446079355061403737),(1504,864777996719325206),(1505,9298167939323516395550),(1507,1139543211977023648),(1508,1585335794821455960),(1509,106115020071065),(1511,1139544862318362829),(1512,819708464468508697),(1515,139103322202328),(1516,9187577554574280925337),(1517,128106662256808),(1519,1049438780548047018),(1520,864788446912536744),(1521,103366643761299),(1522,131956429013022),(1524,7895909108658951888924),(1527,96218878623886),(1531,7158183480144327598234),(1538,8264825944946160115767),(1539,132504104607790),(1541,29058392086),(1542,1085468127255675049),(1543,7896026205548133679154),(1544,120411087618242),(1545,309519770017737215012013072406),(1549,12987070844371909402653),(1551,65289890366482862352572564),(1552,7158124910807975280774),(1553,13087662239),(1554,118209245339783),(1556,1585333595798208599),(1557,1135039063399309484),(1558,968376734960574611),(1560,15168397482),(1561,309512818472773875027528622106),(1565,11409399883),(1566,11437499272096421175334),(1568,837755300987322429),(1570,9150548933144977547322),(1571,109413622153383),(1572,963870386017198219),(1574,1008906378531954727),(1575,292766965087748138),(1578,8043496572600890507354),(1579,128107467563142),(1580,68312352435422230622732334),(1581,119311374540934),(1582,136905372827849),(1583,15168282794),(1585,391848905736118303),(1587,1013412731167154326),(1588,819751900950118568),(1589,132506319282349),(1590,131956429291584),(1591,788217356300263559),(1592,76170628652458287556034715),(1596,12618009843414642122777),(1597,16711598166),(1600,1794190),(1601,96218006151315),(1602,810742502202261534),(1605,864790096045736000),(1607,986399381686542483),(1609,102816753819818),(1610,101716571013289),(1612,139104395583661),(1614,139103388950701),(1621,61357597441320861768589334),(1628,869297544567840928),(1632,1135028616763613340),(1633,9298172442926029996188),(1636,96768768532615),(1637,8892141388779454971934),(1639,11678236702),(1642,1139547610761617589),(1643,139104060145757),(1644,788217906391531655),(1646,136905372328105),(1648,139104597450940),(1649,34760011924705551143452694),(1650,1878051626175143962),(1654,1008923974476701785),(1655,1117015863091470423),(1659,1279107512498880541),(1660,1117015867252736089),(1663,29319808829440772280672285),(1664,136904298913952),(1666,869282149592932502),(1669,134702725243055),(1671,114852565094406981922816029),(1674,292766413452714010),(1676,7158142941151282643090),(1677,100617059295383),(1678,9150449852302700060736),(1680,36573585121568230725640221),(1684,7932964730244871307328),(1685,12765664862997775466522),(1689,34760011924705550136500246),(1691,13490184327),(1692,58639654547857848767987850),(1694,132503030800430),(1695,11745288327),(1699,103366643605651),(1700,6789226075725204021383),(1701,1017933925195325608),(1702,1116991675178483832),(1704,87421510402183),(1706,1794183),(1708,7084369463005371957271),(1709,74962293016045331214958695),(1711,8043492070650799120522),(1715,12765664863547799822362),(1716,66800641758581733673123996),(1718,8043618171438351753274),(1719,16980517040),(1722,1139540460647653546),(1724,124806650757288),(1725,136355617013960),(1727,9150566931049000927325),(1729,9150404784419448447030),(1730,1139543212044017839),(1731,14362951880),(1733,873801694353686703),(1736,1085497265521926305),(1738,1468231207648288774),(1740,14698594504),(1742,542278794823679445675146977338),(1744,132506721984681),(1745,16107421726),(1747,11437499272096421175318),(1751,136905372475561),(1754,8043600154838469697559),(1755,86742604520875811462660118),(1757,931007081019835655304376189044),(1761,4464634536726974890009),(1762,5608057922228349820951),(1763,98967590600806),(1768,544971292730974230),(1769,1445703312832978970),(1775,1013416029702013070),(1776,8043744286519219970071),(1777,139104395952316),(1778,9150449851754554531870),(1781,9150666030035837517881),(1785,8301908634863651774621),(1788,14765744275),(1790,1135009371148263485),(1793,284753715308100463677694885914),(1795,16174915754),(1796,7651336278),(1797,16174669997),(1800,113643491624268673533354039),(1803,10603585566),(1805,896316393150300302),(1806,819742000445841431),(1808,6973711525362110013470),(1810,14698274975),(1815,74960116241692341310070841),(1821,12885426223),(1826,1139535513248047272),(1828,9298140900131283918875),(1830,3357577669831192469526),(1832,228704525967391),(1833,981883686357368922),(1835,131951999377438),(1836,9150422813660022513722),(1840,9298275989428407902297),(1842,9298275991627162722397),(1843,9298122867041077305433),(1846,8043649714780571410522),(1852,1966127),(1854,16643981359),(1858,10200932376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577747 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6a0bbc0c91679 0x4fc2988a3d10a2 0x1e243d48177040e 0x1eec24a820100ca) (w 0x5de00e807b0f7a 0x4fc51e88790501 0x3242a64295840e 0x1ebc6aa8085040e)) (q (w 0x1940bb87ad052a 0x1ef424a87890402 0x19600e87bb00f6 0x1ee07486691a99) (w 0xc0a024c0490a9d 0x149c0018e0b00f6 0x1ee41f884d0a52 0x19ec16d8cd71851))) (q (q (w 0x35e20bbc85110ba 0x19a471742018cd2 0x1e4c189860301d2 0x84c7294295851e) (w 0x3b410f80e91ade 0xa6e00e82068427 0x281a175c41d1681 0xa5417587951ba6)) (q (w 0x19424a85110426 0xa6c09f8c99003a 0x26b40bb889e8427 0x14443cd8811103e) (w 0x125410980030a4e 0x172a0bbc01d00ca 0x143c10e88c906ee 0x5dc109c5111116)))) (q (q (q (w 0x148c4bb4177803a 0x274456c421d9142 0x9fc032801d00f6 0x19403d849502ee) (w 0xaa41a84177803a 0x5dc03d84950f46 0x1220bbc01d00ca 0x45c024c3830a22)) (q (w 0x2b6214ac13d02ee 0xe7402884cd092a 0x213c103813f0522 0x1ec09e8117052a) (w 0x45e00e817700ca 0xd0438a80dd1a29 0x28f214ac7f7078a 0x1e8c14784a9057a))) (q (q (w 0x19042fe84a7092a 0x1e8a154c2810d0a 0x21424a80c90fb2 0x4fc15488271aaa) (w 0x1ec0bb8117052a 0x393203dc065003a 0x12543d080a90396 0x149c076829b027e)) (q (w 0x7441f88170e7a 0x19403d82e30b56 0x149c10d41178a56 0x4c02b839682ef) (w 0xa3c37c87928397 0x37840334295883a 0x120c3a8880d0f26 0x1502033c41d052a))))) (q (q (q (q (w 0x19c40587951262 0x1ec00e8117092a 0x19e14d813f00ca 0x1c4c6bf8ce51ca1) (w 0x3b442a86f10236 0x45e17188170f42 0x1bec660819303c5 0xdcc147811b096e)) (q (w 0x1bea14ac5ab0f0e 0x191c054811b0fda 0xa5445b81e70c76 0x1f643c941e7827a) (w 0x45c103813f03ce 0xb8c00e849503ba 0x19e033806500f6 0x1940338b9504fd))) (q (q (w 0x15c00b406780f6 0x341be8c810792 0x50406e897e822f 0x11a436b853483cf) (w 0xe8c068820718ae 0x1ec03283831aaa 0x1532033c01d00ce 0x14a424a8ad9040e)) (q (w 0x19403d82e300ce 0xd1c2c84065803a 0x19ec14484db1852 0x21441978ac910d2) (w 0x227c20e80a90bee 0x12543c5829b027e 0x1f4c3d287c9003a 0x1941f187c50f9a)))) (q (q (q (w 0x19c10987c680cf 0x19e032801d0faa 0x1e2c1038487027d 0x1f143d2846f092a) (w 0x12ac08d86dc80f7 0xd941ac84b70c26 0xa261d18d8709ee 0xf3456481330db9)) (q (w 0x115423484b7082e 0x23ac48c828906f2 0x227c2fa85f712b6 0x81c24a813f0f16) (w 0x16ac03d87c703ba 0x1f4c3d287c100ce 0x1941f187c50f9a 0x19e0328575003a))) (q (q (w 0x19400e803b1901 0x30ec2db401d80ce 0x5b43cc403b88aa 0x19e43c81e680cb) (w 0x1ee563830b0965 0xe0c140841d00cd 0x33bc061870880cf 0x15c44c48a9083cf)) (q (w 0xeb40394289895e 0x20642ac83e080e7 0x51a14ac8170dca 0x30c10f429b9b6e) (w 0x369c25380f48553 0x1d2437284210526 0x8a440c86c10e0e 0x87a07ac7dd0152)))))) (q (q (q (q (q (w 0x103c372842d0366 0x1f7440b880b01ea 0xe341ef8444857b 0x133c43f84c506d2) (w 0xaf41da84df03be 0x3d2181c2290152 0x304c3d140f59766 0x163a185c7950f26)) (q (w 0xa940cd431388ee 0x66e2ae87491796 0x87c07687dd0f71 0xd0670d83a8865f) (w 0x19ac1f28459027d 0x32041be8057075e 0x1e6c4c08877001a 0xd0e06e813d0086))) (q (q (w 0xd0c291805104fd 0x8a413c405181da 0x19a13cc38309fa 0x14a4103813f0152) (w 0x10c56c8279052e 0x142c340870e8687 0xb1416d81c91542 0x8a4317895b1472)) (q (w 0xac427e827f163e 0x1604294842d0dda 0xa7c106804315b2 0x7ac32b429f873a) (w 0x21fc31784c5071a 0x17d420c81df099e 0x2a451e84df076a 0x7d4114829f027e)))) (q (q (q (w 0xd0c13f804315b2 0x22020efc051073a 0x11bc43480d309b6 0x2b242fb846d08d6) (w 0x4fc2258a3d090e 0x77c14b8529040e 0xe7456c834304fe 0x146427804300a2)) (q (w 0x4fc20682a91b69 0x34e06e80430152 0x134c23283e7087d 0x77e206838306fa) (w 0x8540218ba1148a 0x7ae27e80dd00a2 0xacc4ac8cdd1cd9 0x87c06182c9052a))) (q (q (w 0x3b4069820d042a 0x45a069c05103d6 0xec42d3411780ce 0x205c30e80c30dca) (w 0x4fc08b821f10ee 0x34c0b48297040e 0x34e02880dd01da 0x1440f5c2150775)) (q (w 0x13fc5ef429581a6 0x1c4c1d5841a853f 0x3ec42684190062 0x5c024807b08d2) (w 0x19c50887f3046e 0x14ac1c18ba7022e 0x81c09f8297042a 0x14ec14f83a280f7))))) (q (q (q (q (w 0x45e49e83650a72 0x1c4a14fc13f19f2 0x30a4062861d0fda 0xa7c06185790512) (w 0x18bc497807b027a 0x214433d80a90bea 0xa5c103813f147a 0x14410a80d3052a)) (q (w 0x1ee02882c90086 0x25fa069c0dd0819 0x34c09f86470706 0x1b645e880dd027a) (w 0x16e406f86fb0186 0xa2603d80510086 0x11a46c182ed1155 0x8dc0e486fb0f46))) (q (q (w 0x2ae461880ff119e 0x1604021840d0706 0xa561fd8a1e81ff 0xa7e46c864510e5) (w 0x27c417681fd18d1 0x1b6406181f10df6 0x11bc6c1829f17a2 0xa543d082150f46)) (q (w 0x3fc3c982c90086 0xa2403d820d00a2 0x35a07fc04309fa 0x2564061831b04c6) (w 0x167c26942a983e2 0xaa432342b18086 0xaa609e80430132 0xacc0e489ed12b1)))) (q (q (q (w 0xaa418584d31862 0x9c07f813f0562 0x834028821509fa 0x3fe144804300f6) (w 0x35bc02180270551 0x24b408b820d042a 0x3fc14b8207139e 0x10c10a807b0512)) (q (w 0x20443b407b80a2 0x3fe27e80030a4e 0x2f2c02789651b8d 0x149c37585af02ce) (w 0xc04e8229027a 0x1ec02884fd1226 0xc11480ff0536 0x3fe103804f80f6))) (q (q (w 0x45e0338297107d 0x1c3442083111bc5 0x121c234847108de 0x45c4088297107e) (w 0x5a429380ff027e 0x1ec0018051009e 0x10c03d8003176e 0x1f8410a81de809f)) (q (w 0x29ec27e8ba10086 0x13c40f80dd097e 0x7ac3ca407b80a2 0x1ec028804f0086) (w 0x1ee027881f14f6 0x209409f826706f9 0x30c14b82070dce 0x37c25f870914f6))))))) (q (q (q (q (q (q (w 0x13c40f805101ba 0x1bbc38440df80f6 0xf24234837d01f6 0x28444138757046e) (w 0x2e9c3f083830092 0x1b9c0998ac881ff 0x209408e80c303ce 0x1e5451e85f711d6)) (q (w 0xb2441341178086 0x202c08b87090fda 0x28f42fa85ed01fe 0x85414b8207027e) (w 0x207c0218795027a 0x1ec02880df009e 0x13e027881f14f6 0x13c36440518aaa))) (q (q (w 0x6c06186da80f7 0x4c403387ad031e 0xa5c10387bb027e 0x1ec02885270006) (w 0x1ebc02187b5027a 0x34c4494051809e 0x15644ff40d3828a 0x140c3dd87bd0a1a)) (q (w 0x37e1c18581119e 0x233c112856d0f79 0x12cc1bc838b07ae 0x87c2bb85d308a6) (w 0x24bc33d80df0f5a 0x34c2fa885112b6 0x14427e87af0f62 0x1bf4054813f0a56)))) (q (q (q (w 0x1e2404e86db0186 0x149c001807b0086 0x1eea061c04f0f6a 0xb6c2ac89590566) (w 0x3674069c5b70b62 0x233c508850d0f7a 0x37e10a83830a06 0x34a07fc2c900f5)) (q (w 0x1ef423785390a1a 0x24bc06f87ad01fe 0x14427e87af0bea 0xc107807b042a) (w 0x10c02787b50a4e 0x4fa027c0c3028e 0x2a40f7865f167e 0x10c3c48051809e))) (q (q (w 0x2f5c5478b6a80f7 0x134a061c3830a06 0x44406183f9080e 0x13c09e80430706) (w 0x14456c40c389fa 0xb6c2f740d38086 0x17d4317830f1472 0xa940cd8571043e)) (q (w 0x14a207fc04f02da 0x1f743434117945a 0x47602780ed043e 0x9408e8581022d) (w 0x34c07f8229009e 0x96364820d0186 0xaf407681170455 0x8a402784af0606))))) (q (q (q (q (w 0xdc1ef8656822f 0x21fc16284cb071a 0xed431786a5099e 0x50413f85f509be) (w 0x9409f8117065e 0x1b24027822901fe 0x34c061820d03ea 0x96427804315b2)) (q (w 0x157c2918c411081 0xdf444480dd061a 0x191c25c81c902d6 0x12145b58507097a) (w 0xa443b285210f3e 0x4f402183830222 0x94103820d0d92 0xfd41b14037809e))) (q (q (w 0x7c420788cb1986 0x191c3c7867102da 0x4f4021809900a2 0x1c02028c20d009e) (w 0xb6c551855f06f2 0x232c2f784691856 0x25cc13f830f081e 0x5b4152819b043e)) (q (w 0xdc028820d0d92 0x146012804f040e 0x30e29181350dd9 0x36540ba860d0ca9) (w 0x184c2cc80210372 0x1bac3b487d10526 0x21a447589190186 0x9fc294889f0bee)))) (q (q (q (w 0xdc0288ad9027e 0x10c0fa8207052e 0x8642780250d92 0x16a012c4fb0949) (w 0x3442fd837513aa 0x346aa8c81151a 0x13c09e8111006f 0x9343dd40518042)) (q (w 0x33041e785810a1a 0x17d449780890f7a 0x52c34384690ae2 0x34e03d804f133e) (w 0x2ecc3dd873f1c91 0x267c10f816b0f72 0x1eb40218789009e 0x246417284b681ff))) (q (q (w 0x5242fb87bb08d2 0xed407f81410cda 0x121436d80d3027e 0x13c4cf804316f2) (w 0x1eb403d84fd0042 0x7f45ef40d380a2 0xa54176853b1b06 0x22400187a3042a)) (q (w 0x1e6c37d84690a4e 0x7bc08e86870296 0x10c028813d0c8e 0x844cf848501a6) (w 0x3d409f40ff809e 0xcbc08e881702d6 0x10c076821f0b72 0xcca07ac04f133e)))))) (q (q (q (q (q (w 0x9dc16d828503ee 0x8a451c8353058a 0x1bec5aa87a28223 0x10c343814b0112) (w 0x11a46b34117933e 0x45c013813f096e 0x24bc47581110f26 0x17d42fb862f12b6)) (q (w 0x267c24280ff0282 0x34c07a8043009e 0x13f45bc802100a2 0x1ee46ad40d38042) (w 0x3d64cf804302d6 0x14ec3dd8c450b45 0xc10a8207052e 0x15c42fb88690a4e))) (q (q (w 0x1e2403d86db01ea 0x1ee02780430f6a 0x204427b84691751 0x5ac07a84bd0976) (w 0x315c1d140ff83de 0x14e45ef805709fe 0x10c10a853b0d36 0x13dc6558b5a80af)) (q (w 0x4464cf84b707a6 0x22466081931545 0x2044386811108d2 0x3fc02b80030a4e) (w 0x121403d81ef040e 0x13c4cf80d303ba 0x81a027c02100a2 0x15c53d405181a6)))) (q (q (q (w 0x10c027879b00a2 0x304425e40218042 0x1463e886e4809f 0x29cc20980b103f5) (w 0x15e00184391906 0x1ee08283ef02a5 0x27f402a84131405 0x20403d81831152)) (q (w 0x10c1c1805703ea 0x308202bc00d089e 0x320c0ec8157135e 0x7ea069c04300b2) (w 0x391207fcc8303b2 0xc5c6708315112a 0x2f92088c0d31226 0x846d141178042))) (q (q (w 0x29d4575842e823b 0x474667820d042a 0x10ba098c0570042 0x85419e8a7507d2) (w 0x13f42cf856f0267 0x32c0998cce826b 0x1b4a08bc021022e 0xb6c39b82a50bae)) (q (w 0xcec14282b3190a 0x83410a833d14ea 0x1ce439885270006 0x2a7a099c0211106) (w 0xb6c0e282750a1a 0xcec09f8737190a 0x81c14b833d14ea 0x4cc667820d042a))))) (q (q (q (q (w 0x45c39c8bc31106 0x45e010872b0262 0x34e08b80d3109d 0x34c06581350221) (w 0x336407f40cb822e 0x34e021884f00b2 0x3fc10a8cc902ad 0x19aa088c04300b2)) (q (w 0x30ca099c935133a 0x1ed43868c4101b6 0x4ca09ac81108de 0x24fc33541338d1e) (w 0x4fc03184f91152 0x8a409a89350266 0x207c23787b50eb2 0xbc37541339022))) (q (q (w 0xbe49a866b127e 0x36c16181c90075 0x4f640887b51882 0x24bc09e86af005d) (w 0x19ec33e85dd11e6 0x26b441f8c290d0a 0x20442378133052e 0xc2938841103e)) (q (w 0x32c069852b0222 0x29ea017c1170262 0x1454010871d0222 0xbe01780430f36) (w 0xba065c0430659 0x27dc040402f933e 0x4461c1869d01a7 0x1b92069c38301a5)))) (q (q (q (w 0x2fa420f8e670e76 0x27dc00141178af2 0x4ce1b485488263 0x25fc1b2814d1405) (w 0x5a61c180a118f2 0x34fc640811902b1 0x1641d6801f0d06 0x368c0ae82cf109e)) (q (w 0x5661ce802f0042 0xbc20bac2c91225 0x5640c7c7310a4e 0x3445e141938042) (w 0x26fc226829f08d2 0x245a0cdc7390e6e 0x66c15989590612 0x8540c9802f02ce))) (q (q (w 0x149c001820d02b2 0x27920cdc0210e62 0x1ca406e83831742 0xbb41148875174a) (w 0x2d720dcc7390dea 0x72415f862d0d86 0x1cdc15a89f118d2 0x5c423e82ed0372)) (q (w 0x8a427e819b0dea 0x64c39c871f005e 0x149c0ac8003042a 0x5c602180210e62) (w 0x32044bf80fb10f5 0x1ca207dc13f0706 0x1b4c32380fb0036 0x149c001804302ce)))))))) (q (q (q (q (q (q (q (w 0x4fc20e80210e62 0xbb44ca82748037 0x1cdc00d86f508fa 0x5c41038297027e) (w 0x1cc42938003042a 0x1ce438f8159005e 0x338200dc0210326 0x5d427e83171b22)) (q (w 0xbc0ac80fb8a22 0x11a4068898882e3 0x149c3ff800281a3 0x564021885902eb) (w 0xefa0c9c02f02c2 0x1bf43dd847d0ab2 0x41412a419b8f7a 0x10340408c311572))) (q (q (w 0x137461e41b9801a 0x210442682930b32 0x21a434284a70de6 0x3742cb41c58cfe) (w 0x76449d820304aa 0x4d42938003042a 0x8a402188e5038a 0x13f40dc868f0336)) (q (w 0x66c2bc84b28337 0x64c26984fd0372 0x5740b881590086 0x64e017801b02c2) (w 0x19ec26d891f18f1 0x1ed41498c1b0b82 0x1ef436d86fd0f76 0xc4b187fc8337)))) (q (q (q (w 0x14ac02188410a4e 0x27941768cf68373 0x17c40b483830da2 0x12cc33d891f0d0a) (w 0x5a40ba813c82d3 0x19f42ee88f3125e 0x10c25986850cf6 0x6e40ee815d0336)) (q (w 0x81c09f816119f2 0x56400d81710326 0x6c0ae80d1005e 0x1b92068c171005e) (w 0x45a0b4c6d116aa 0x8a42c0813f01a6 0x5d602c8ad0822f 0x45c0b0858116c5))) (q (q (w 0xbc00d815d02c2 0x45e27e80d102e2 0x37a0c9c58101a1 0x19f4001892f041a) (w 0x2845d585270922 0x1ef436d86fd0f6a 0x1cd440c40df89fa 0x2b0463c419b8de6)) (q (w 0x66c09a81690142 0x18cc365891f11e6 0x12cc0de867b0c4e 0x37c11480d30af2) (w 0x56408b8193027e 0xbc00d815d02c2 0x34414b84fd02e2 0x21d4069880a8037))))) (q (q (q (q (w 0x209c38487af09fa 0x136c577861281a3 0x4fc3e889e90c4e 0x5d40ce80d1040e) (w 0x1b9c41285270006 0xb41b640d1903e 0xacc4f881b514a6 0x242410a820d02ea)) (q (w 0x10c06885270006 0x57407d881f02c2 0x164a016c0210e56 0x8a42ac8c3d070a) (w 0x56400d802c81a3 0x2d1c46e401b805e 0x6cc02b802d81fe 0x4740b28043109e))) (q (q (w 0x59402b402f8036 0x42206fc01b023a 0x1044025814f0612 0xb469b89fd1992) (w 0x3fc10681d9118a 0x47442781650086 0x148206fc0df0036 0xd5412a8509120a)) (q (w 0x2c00880150696 0x4740b280df069e 0x63a008c02f0036 0x2f1c6bd40158042) (w 0x44288801502ca 0x3d425540158036 0x2c4425d83c3079a 0x292a017c40b097a)))) (q (q (q (w 0x339429d866f0d6a 0x333c1038215027e 0xa4c43a847705da 0x5ac36986f5026e) (w 0xdc394802f02da 0x1cc438f80110036 0x8400a87370e72 0x371c046866a806f)) (q (w 0x86401784ab00aa 0x2c4425d83c30ebe 0x12f40908a3b0772 0xdc0b280570816) (w 0x267c00a80110036 0xa8c27f86b6802b 0x33742c085391462 0x1cc42938003042a))) (q (q (w 0xd74279402f8042 0xbc0b28d01006f 0x6c0088015133e 0x560d580028023) (w 0xa017c1d70005 0x14c00140578362 0x16e0fa805a80a7 0xa046c20b0005)) (q (w 0x164001404d809a 0x37e51a800280b3 0x2e0a07acb930005 0x309400140fb83ea) (w 0x45e59780028213 0xa08ecc210005 0x32e400141219846 0x5666658002826b)))))) (q (q (q (q (q (w 0xa0aecbef0005 0x21ec0014169992a 0x5d64ab800282e3 0xa0c7cd390005) (w 0x332400141939a92 0x6c634c80028357 0x2020d9c1f50add 0x3034001408183ea)) (q (w 0x6e65d38002836b 0xa0dec1f50f01 0x7d45f041d7946e 0x79e5ef800283bf) (w 0xa007c00f0005 0xcb400141eb9662 0x7c664e800283df 0xa0fbcd850005))) (q (q (w 0x362c00141fd9292 0x82e0fa89688407 0xa107cc6f0005 0x389400142159a36) (w 0x8ae68c8002844b 0xa022c0450005 0x5f400142378afa 0x9360fa8a1682fb)) (q (w 0xfa12acd0b0005 0x13d4001403f83ea 0x9d6385800284cf 0xa0e7c1f5039d) (w 0x55400141c38386 0x7d60ff800282ab 0xa037c06f0005 0xbe400141ff8d36)))) (q (q (q (w 0x7660ec80028513 0xa0fdc1fb0005 0x7040014291855a 0x17602e80028383) (w 0xa104c2090005 0xe4001420d841a 0x8be11780028073 0xa14ac2c70005)) (q (w 0x4ac00140cb8196 0x3fe07f80028257 0xa14dc3410005 0xe2400141cb8396) (w 0xe0168002853f 0x8438e8bb703dd 0x2eda00dc01b0086 0x12f2016c0cb0086))) (q (q (w 0x1c740b28043004e 0x6c00880430042 0x6e47282808023 0x86008801d1b45) (w 0x68416f80ef030d 0xafc1628247034e 0x242c3168159187a 0x1ca450386391ade)) (q (w 0x1c9439687170092 0x14140e482290e42 0x1cdc38f84fd0366 0x4400e8de50e62) (w 0x32e010851104d2 0x3a607481591add 0x4dc23882e119c9 0x18ec29380e90dea))))) (q (q (q (q (w 0x1c7c0248729140e 0x44390872b0e4a 0x1cc439b80210196 0x18a2065c011003a) (w 0x142c28181c90a1a 0x2f0c4d140e98706 0x26fc074873905c6 0x1ce4171822909fa)) (q (w 0x379406587210e3e 0x3be008801d04d2 0x2394103828100bd 0x379439b88b70c7e) (w 0x4400e87210e3e 0x61e008801d0e56 0xb8c19282070e4d 0x1ce40c38bc30e42))) (q (q (w 0x3bc008801d0e3e 0x34a065c2690196 0x4463640ef89fa 0x247c061805e830f) (w 0x18e41a2820f1216 0x9a41cf832b01ba 0x68402e42a3851e 0xa7c4598da701e2)) (q (w 0xa8c16f898f1216 0x148c00f881d0032 0x39e402c8229051e 0x37410e839e80bb) (w 0x2d446d817502b6 0x13344ae805f10b2 0x76402c805d1076 0x1b2473c839d04fe)))) (q (q (q (w 0xa3c06582690022 0x17606580ef030e 0x14a2077c15b045d 0x4942e341a180ba) (w 0x24cc22a86ff08d2 0x37416286330ce6 0x1143e2822902ea 0x443d287c71a52)) (q (w 0x8be4cf80490a22 0x39643b583db0965 0x23946b780ef1a7a 0x1243d68a070c7e) (w 0x3740ba42a5933e 0x5cc22a80b50553 0x1eb415285770006 0x267c02480110f5e))) (q (q (w 0x8bc503863911e6 0x233c1bc8a0b0392 0x13f40d984d303b2 0x2d613480cb0342) (w 0xa7c152c0990551 0x242c05a82291b4e 0x1641478a070c72 0x282c0e484d3045e)) (q (w 0x9a40ec88cf06f2 0x32c0d084fd0366 0x6fc2b08712816b 0x1f0c40b815702ea) (w 0x8bc05a87bb104a 0x267c288804900b2 0x724467837903b2 0x13f40d984d31416))))))) (q (q (q (q (q (q (w 0x2d613480cb0342 0x13340d0c20700bd 0x3bc06141b384d2 0x1acc10e84a7123e) (w 0x4470888870d7a 0x2d1c10741bf851e 0x136c06786ed01de 0x135c6408813037e)) (q (w 0x20ec40e810900be 0x2d41ce81b3003e 0x7640c3828f114e 0x39e4065805904d2) (w 0x91408b41b38a52 0x8be06581b3037f 0x8bc154c0111c75 0x17c17580b8855b))) (q (q (w 0x144405a8269040e 0x6cc156828f045e 0x9fa05ac22f1cfa 0x211c241863f0036) (w 0xa3c266841d07fa 0x81c02f88a7030e 0x9a405a801100ba 0x370a02ec529073a)) (q (w 0x1bfc0ad86dd0f0e 0x11bc134855910ea 0x3940648ce4830f 0x1f4436e80ef0dfe) (w 0x8943d2859909ba 0x48a0d9c0110a4e 0x3bc37f80e50192 0x129c43481b30f0e)))) (q (q (q (w 0x1a1433e867f0be2 0x81c02f841d1852 0x8943e2846f030e 0x32c1348527008a) (w 0x2d43ea87c70f9a 0x742072c0110f4a 0x39842ad85990756 0xb7435980ef1b76)) (q (w 0xe7c14f80c905be 0x44130817501ba 0x1d9c02c828f04d2 0xe7a091c7bd0452) (w 0x1c544ba8605054a 0x10c46144187851e 0x3bc37981c50142 0x48c02f80c5030e))) (q (q (w 0x1ef402c828f04d2 0x6c4c441239082 0x25d438c81990c7e 0x33a00dc28f0e2a) (w 0x1bcc11288190762 0x17c062801b01de 0x1ef44208123040e 0x764072828f016a)) (q (w 0x1eb200dc2690196 0x16400881ed1902 0x26a426d80ce818b 0x3bc11286db0f5a) (w 0x17c353877d0dfa 0x1743da80c5040e 0x9a406580e5051e 0x2cec40840c58036))))) (q (q (q (q (w 0x8a42ac80d101d2 0x137402840cf89fa 0x120c4c4881101de 0x10740cc8e110502) (w 0x2394067820700be 0x242c351892f10d2 0x18e431d863d0c7e 0x6c062896d05c6)) (q (w 0xa3c05a80cb04d2 0x120c408401b81ca 0x33c4d6841d0502 0x24bc43488e50a4e) (w 0x18f431f890b0d46 0x25b417186390c76 0x2d400d8b5b1602 0x16b200dc0e5051e))) (q (q (w 0x147407a81750392 0xecc67240518212 0x1ebc07787091312 0x1f4426e8886818b) (w 0x3143738ced019f 0x2424028805f1902 0x242c316852703b2 0x25b417186390c76)) (q (w 0x6c3d7881f104e 0x32c13480e5051e 0x131c0ba401b816a 0x1f0c42682e3139a) (w 0x2d43dd805f03b2 0x6c3e982690196 0x169401840518022 0x33bc1c880ef03a6)))) (q (q (q (w 0x1cf45e485b70832 0x239402c8c81102e 0x18ec31f862d125e 0xb8c412832b0c72) (w 0x33944614031909a 0x1c4c7328c810b4a 0xb8c412805901de 0x14401889eb109a)) (q (w 0x1eec02e852b0196 0x4400d87d3016a 0x6e00d883f0a4e 0x84c0448533096d) (w 0xc63988e570a22 0x16dc660850d0dd1 0xf3425b84690646 0x14639c87250236))) (q (q (w 0x144369866f019d 0x3440ee820700be 0x242c351892f10d2 0x18e431d863d0e66) (w 0x1ce4171896d0a46 0x1cc438f801b0062 0x4400e8de50e42 0x6fc364403184d2)) (q (w 0x247c06140518062 0xa8c31c89ab1216 0x8f438788a10e32 0x764291801f103a) (w 0x1d842ba828f04d2 0x674046405d933e 0xb0c4d681c90fa2 0x18b464080db073e)))))) (q (q (q (q (q (w 0x25dc25486391216 0x16402e86eb047a 0x267c00885750ec2 0xc400d8051037e) (w 0x2241268e7880a3 0x14600d801100a2 0x380c09d83f70949 0xf428083190482)) (q (w 0x125c52f81c906f2 0x17c046815d0752 0xa4015877f0356 0xe413f80dd0182) (w 0x25bc056842701fe 0x1b24008815f044a 0xa673c805904d2 0x1c3406d847719c9))) (q (q (w 0x344103402b9082 0x148c061884700be 0x9fc00181630056 0x247c35188691902) (w 0x18e431d863d1216 0x1640148dfd0952 0x39e43648575051e 0x35ea001c2690022)) (q (w 0x1bfc596850d173e 0x45c0af87c506f2 0x1141128059074a 0xae00887a50faa) (w 0x35b430989f50341 0x58c0af86db1bfa 0x18ec48f892f017a 0x32041b283290c72)))) (q (q (q (w 0x9a43de8059022e 0x16405e4039851e 0x17a022c15f007b 0x1bcc1038117086a) (w 0x1b9202ec269030e 0x184c0e486d1116a 0x81c623805f011a 0x2d61b2805904d2)) (q (w 0x2d419080d101b5 0x45c0ff83791a7a 0x9a402c83a51902 0x1a8c48f890b051e) (w 0x12a431e88690c72 0x247c01e816300ba 0x1146fe84a90c72 0x144001802b0072))) (q (q (w 0x2d02015c01b0062 0x12ec20b84690c6a 0x12aa01cc15f097a 0x12ec588835f0f3e) (w 0x20406d4045897a 0x1f343da84fd0642 0xdf202ec0110a4e 0x20464084b9029a)) (q (w 0x204423b813c816b 0x1c34022805d016a 0x18b4479892f0072 0xb8c4b686390c76) (w 0x1f343f38841051e 0xc01585270f6a 0xc400d801100a2 0x1cdc0df85290007))))) (q (q (q (q (w 0xae008801d0006 0xc640b81e30e25 0x4c4640815f06f2 0x21343e98059007a) (w 0x1cdc3dd801b0056 0x149c0018011003a 0x15d2001c003107e 0x124c5af401b8022)) (q (w 0x502015c38304f2 0x21dc408812f0572 0x17c054870d0056 0xe613480030b02) (w 0x1c3c015800100d5 0x2a42cd80390a46 0x160402f86c90452 0xc14b82690006))) (q (q (w 0x152a015c01b1b46 0x874088803981b6 0xc015829701de 0x148c00885750d92) (w 0x2bbc0978b6c807b 0x369c1b286271406 0x239c14680a10d3e 0xa5c291803d0dd6)) (q (w 0x9a4001858100be 0x442ba86c9073a 0x2d1a01ec02b00b2 0x146077820f0222) (w 0x138450189bb04fd 0x7a4146869f06ca 0x207402886ed177e 0x16401e801f1076)))) (q (q (q (w 0x4436485750452 0x160402f829703b2 0x39e413480030056 0x2adc1cc84b68057) (w 0x267c01580030112 0xae001829709fa 0xc2c68a27138d 0x30c201ecda30452)) (q (w 0xb8c46080a50392 0xac01e8523108e 0x15d4453822909fa 0x152a01ecda30022) (w 0x15d4171852310ee 0xdac000874b0022 0x442ba8da3007a 0xf645384fd0056))) (q (q (w 0x2104237852f1511 0xf2c0ba40518a46 0x237c31c80990c5a 0x83a02ec2e3116e) (w 0xa3437680ef0232 0x211c00f881d00ba 0x15d4069827f00a2 0x229c01e81d9073a)) (q (w 0x13f401582690022 0xb04420403d9cf2 0x17d4000862f0a46 0x8a4015814112c2) (w 0x31ea000c27f01da 0x368c00080518152 0x13f4015826906d6 0x6364801b0006))))))))) (q (q (q (q (q (q (q (q (w 0x1c3a035c5230071 0xed403588470626 0x17c014827f0192 0xac00880d30b02) (w 0x6c001803d09fa 0x1b24114800104d2 0x6e0af848a8003 0x60018001052d)) (q (w 0x2192014cab70c1d 0x267c014402b851a 0xdfc0d885388053 0x1604001403d8a26) (w 0x2f6c436853a80d7 0x30c41ec8a8d1902 0x22600180010706 0x338c1b3817b044d))) (q (q (w 0x1ec43a08d8706f2 0x99409c40a58f6a 0x13b42518bd90096 0xf643d980a5011e) (w 0x52406e80eb01ce 0x105c5b1841909d2 0x1eb424d846f076a 0x1ef43d7851b0112)) (q (w 0x401e84fd0052 0x1ed429381b90006 0x1ac134805f0152 0xd646cc404b8e3e) (w 0x224144843e8113 0x1ac001803d09fa 0xcd2047c001133e 0x210440c8e49076a)))) (q (q (q (w 0x1f12052c2290e72 0xe9a05ac7c71826 0x14345a5853910da 0x23ac21b40bd8b6e) (w 0xafc0dd8631034e 0x30605482290abe 0x14142d9815516b1 0x175406081c903c2)) (q (w 0x1b3460f80bd03aa 0x1b943a6809107d6 0x203440588110e0e 0x267c01e84fd0ea2) (w 0xb8c11486c106b2 0xa1c14582850462 0x9a402f80a911be 0x227c47c82c08123))) (q (q (w 0x8a405480b50122 0x2f2048c26900be 0xafc60f862d0d86 0x177a05ec1c9056e) (w 0x142c28283790a1a 0x19cc10284508183 0xafc1bd863301e2 0xb8c1da80c10392)) (q (w 0x1c84395876d0e52 0xa41ea80910e5a 0x9a402f822909fa 0x1c8405480b48123) (w 0x18e44e18bc2816b 0x143405a89df1512 0x294048814f18ba 0xa4008899f011e))))) (q (q (q (q (w 0x401e804b09fa 0x9a4035805f0006 0x23e21d829080d7 0x105c1f5864710e1) (w 0x86c420409180be 0x1ac29380810f9a 0x13f401480110096 0x45a025c0030002)) (q (w 0x7ea035cb4712d6 0x1ac0ba820f0156 0x28424d406b81de 0x9a402f86db16c6) (w 0x13fc06040b58f5e 0x1ac0648c5d074a 0xed423780b501de 0x443d787bd0f5a))) (q (q (w 0x12c11281d900b2 0x17c00084fd0052 0x1ae13480030b02 0x199c14680a10865) (w 0x1c1205ac19b0de6 0x3bc064871510ae 0x209c40c83b5016a 0x2d611480110faa)) (q (w 0x1b427f8c5d0179 0x2d1c08c813101ea 0xfac62a898902ea 0xb8c02e857b01de) (w 0x48402c80110f8a 0x8a4047803d03b2 0x160402f806b016a 0xa4025822504d2)))) (q (q (q (w 0x2f6001800109fa 0x1b746ac841f10e1 0x313a061c6ff01de 0x30c17180c10392) (w 0x30e1da831308de 0x1c2402e80ef1809 0xed418980c30f8e 0x1ac11480b5017a)) (q (w 0x9a4008858100be 0x13f4014804b044a 0x2d2a02ec0010006 0x19d428685dd054e) (w 0x3ec1bc84510bbe 0x16344e383b9025e 0x1f34171881109fa 0x8a423787b50022))) (q (q (w 0x1ed440f88411022 0x12c02e85270102 0xc00084fd0052 0x28c2025c003052e) (w 0x267c1ec80b31a96 0x138c333840480bb 0x1d2436d89110056 0x2a41da8149043e)) (q (w 0x1ed43d2871f0f5a 0x160402f84690022 0x2a4699402b84d2 0x15c2035c7210f8a) (w 0x47c31980a90bb6 0x2ce09b8cc11472 0x2cc36386d718b9 0xac03580a505c6)))))) (q (q (q (q (q (w 0x183c134858100be 0xf41cc84b708d2 0x12c27e805d133e 0xae00880030002) (w 0x1ae3128b471aa1 0x3304035858112d5 0x174015801b022e 0x12dc307801109fa)) (q (w 0xc4cf803d0732 0xc14b80010096 0x149c0bb87cc8057 0xa40088b0116b6) (w 0x13f404080030002 0xe43e6406b8056 0x6c0648b010a4e 0x13f4014808100d6))) (q (q (w 0x12c015899f0022 0xc14b80030002 0xe11287208003 0x162a014c0470261) (w 0x4140ba402b8706 0x4400e89be8073 0xd5c1f68bce808f 0x1ae53886948097)) (q (w 0x15c0c9824b0381 0x3cc2e281fb04b6 0x1640ab8125024e 0x2d1c68e408182ea) (w 0x4400e87c70006 0x2d1c1de839c8007 0x7c40408225014b 0x8540ba84fd03fa)))) (q (q (q (w 0x206010800103de 0x702059c00115b1 0x15c173815d14be 0x16400880f303f6) (w 0x8540ba80a502ea 0xdac6d181b90166 0x13f4008801d0102 0x29600086088103)) (q (w 0x7400084950e39 0x7ba05ac0810022 0x20400080b5092a 0x472040c0a50b06) (w 0x164006818f0072 0x160c01040398242 0x2ccc69540218166 0x162409f83a506f2))) (q (q (w 0x1b242ba827f043a 0x2b410480390022 0x5d406e808100b2 0x125401080b3042a) (w 0x218c3c940218166 0x183c3d182e31902 0x8438e801d007a 0x443c587890f1e)) (q (w 0x10fa01cc0010f2a 0x1604618886d0112 0xb8c01c88630f26 0x7401e860f0f46) (w 0x1e243c780210e3a 0x13f43ca80110f16 0x1c7400e82970002 0x2bfa01cc0010022))))) (q (q (q (q (w 0x1e4c66081e30b02 0x1e8c3c4878b00ba 0xe6437d84b70c1e 0x1c7400e803d0f1e) (w 0xe433880210022 0x1c7400e869d0002 0x40f780010022 0x2534288823a8073)) (q (w 0x1ca201ec7370026 0xf439c82531902 0x4c09f894d083a 0x1cdc01c80210396) (w 0xf6008801d0e2e 0x117c09587491981 0x11a408f89a3050a 0x1ce402382e3038e))) (q (q (w 0x1c9401e872b0386 0x7439b87210e3e 0x13f401c80210022 0xf42c18038807b) (w 0x8601081bf007b 0x1ebc3d683ff0f79 0x1bdc40540478f76 0x213202ec825104e)) (q (w 0xc02e80130062 0x7ec1d280f306f2 0x8540ba802900b2 0xf41128047027e) (w 0x2062001c0390042 0x72467c8aed0ad2 0x2d1c0d7808d01de 0x11c001800700ae)))) (q (q (q (w 0x89406e8059027e 0x8540ba80290042 0xe42c48039007a 0x25ac1ac8c708007) (w 0x45c1bf858918b6 0x8940018209074a 0x16401c821502ea 0xe42c18021007a)) (q (w 0x39e4001c039092a 0x7470b80028043 0x45db401d8022 0xaa400140018006) (w 0x268c14c86ea8053 0x71c20b846915e6 0x210417185590a8e 0x4c40f8495007e))) (q (q (w 0x4429387b5107e 0x7400080210006 0x2c0400140118052 0x1e146aa8b468053) (w 0x2042005cd370016 0xe9c6aa82451632 0x149c41f881f083a 0x4fc02a80030052)) (q (w 0x1c002833f035e 0x405f8d510016 0xe010801d0022 0x2002c35d0c1d) (w 0x1d5a000c0030b06 0xaec00040038026 0x41038096800f 0x46503883e8017))))))) (q (q (q (q (q (q (w 0x1464258894d0305 0xbc13383830536 0x2d44401401d8002 0x1e7410387331bd6) (w 0x125400e4021863e 0x41c184b109fa 0x2bc0c480d6803b 0xc611980008053)) (q (w 0x201cc2350001 0xc04000403d85ee 0x15e17f8000808f 0x202ec1db0001) (w 0x12d4000402f805e 0x22608780008103 0x2046c10d0001 0x42c00040a58202))) (q (q (w 0x2be0838000815b 0x2059c0f70001 0xbec00040b58206 0x2fe1688000817b) (w 0x2061c2d50001 0xb4c00040c585ae 0x32e18380008193 0x732067c2d90001)) (q (w 0x1c11640d1800e 0x36e17e800081a7 0x2072c3050001 0x250c00040e98596) (w 0x3be00388f081db 0x2078c9b10001 0x2aa400040f39372 0x3ee28c800081ef)))) (q (q (q (w 0x207fc2390001 0x196c000410197c6 0x41609a80008207 0x2083cbf70001) (w 0x33540004109976a 0x43661680008217 0x2087cc930001 0x323c00041119a8e)) (q (w 0x46e38d80008233 0x207ec0fd0001 0x35a4000411d9c42 0x4860de8000823f) (w 0x2091c1d70001 0x37cc0004125924e 0x4c64db80008257 0x2071c0e30001))) (q (q (w 0x15ac0004135891a 0x4e662c8000826f 0x209dc1eb0001 0x35d4000413d847e) (w 0x50656d8000827f 0x20a4cb0d0001 0x7dc000414d86b6 0x576101800082af)) (q (w 0x20bac27d0001 0x161c00041778eee 0x6266358000830f 0x206ac0d50001) (w 0x2d9c000417d82fa 0x22e0458000831f 0x20c9c2550001 0x99c0004199928e))))) (q (q (q (q (w 0x67613a80008337 0x2041c0830001 0x7d40004097812e 0x6ae1ee8000834f) (w 0x20d7cb150001 0x1bc0004115822a 0x6c612f800080df 0x20d9c9370001)) (q (w 0xfc400041b998ce 0x6f624780008377 0x18207cc0f90001 0xa540004007800e) (w 0x3e06f800e8003 0x25344eb40618212 0x6b412740df8456 0x34f460381591916))) (q (q (w 0xe00180168213 0x1e1c5c7895d0dd9 0x105c013846717ca 0x1d42698415069a) (w 0x40c11083a10486 0x4f428581af030e 0xbc62f81a701f2 0x1d627e819d09fa)) (q (w 0x1820acc0210f9d 0x6bc0678181129a 0x66c017806181fe 0x354082407580ea) (w 0x15d206ac0db026e 0x3546d18ad9035a 0x1bc06e819d0a16 0x35603a802f09fa)))) (q (q (q (w 0x3c4a680730a79 0x374045800b041a 0x845a88e0880e7 0x368c56c8575051e) (w 0xbc06a807300de 0x861ce80750336 0x220c56c8c630ae9 0x1ce01780c305b6)) (q (w 0x9fc55f8a951a55 0x3746d1805f15b2 0xbc285837900e6 0x160404b805f09fa) (w 0x1ce00e8021052e 0xa5c03984fd0339 0x802010c39d0042 0xbc5058511027e))) (q (q (w 0x1d6603853a80e7 0x16c42c9847b0135 0xbcc177892f10d2 0xca44d0863b0c7a) (w 0x20643e28559051e 0x26e3c987511022 0x37420a83a101f1 0xde42288455075e)) (q (w 0xe84121834c81ab 0x3e409e81af030e 0x2743798567005e 0x18e402f8851028e) (w 0x1f54147832916a2 0x35207fc02f1c0e 0x17f447981470132 0x107436686c300be)))))) (q (q (q (q (q (w 0x11bc56b85b1082e 0x3fc3d140d58ab2 0x55403a809b01aa 0x13f4282850b0a1a) (w 0xbc037808f00e6 0x3560f3853a8137 0x68207fc02f180e 0x1f14147810596a2)) (q (w 0x1f5209fc79301fe 0x214433d8bc900ee 0x81c02f841d157e 0x374047807301fe) (w 0x26c09f819b00c2 0x74010802f00de 0x17c3678c2880ef 0x1dc3d1846f040e))) (q (q (w 0x26c03080dd027e 0x8404780730336 0x1de017806f003a 0x1b346f288650e41) (w 0x14340aa85b100ea 0xbc27e8505137e 0x26e04780730e72 0x3fe603811b02b9)) (q (w 0x30a41bc882f00bd 0x18fc47988e5155a 0x379439083290c72 0x26c03080dd01fe) (w 0x1dc394876d0e72 0x1cc0cd802f00de 0x1de00e8021011e 0x3dc2d982db02ed)))) (q (q (q (w 0x15ec1f585a90aae 0x20643e28b51050a 0x24bc0178b4b0a1a 0x5ea04dcabf0bea) (w 0x11bc0ca884106ce 0x101422880e701d6 0x26c1da8d2b02f2 0x256c35289190996)) (q (w 0x2a455f85f50bee 0x1a7428583790b02 0x64c5ec409b805e 0x107c0bb86d901ef) (w 0x11bc06088f505b6 0x1e4c01387a3076a 0xde42c0805f052e 0x9e017869d0a16))) (q (q (w 0x107c0bb80f70da5 0x24406088f505b6 0x1ca43b68739076a 0xde403a80270136) (w 0x2d2c285805f02aa 0x1dc14b869d0b02 0x23c039802f1c0e 0x742013c01d0042)) (q (w 0x16c42c9847508e6 0xbcc177892f10d2 0xca44d0863b0c7a 0x55403a89310f8e) (w 0x13f428285590a1a 0x1cc4138755103e 0xbc037880b011e 0x26242868b3680eb))))) (q (q (q (q (w 0x79c000853705b6 0x60178c0702ba 0x449881050f8d 0x66c03a806101ba) (w 0x1cc4138795005e 0xd9c0a14001811e 0x39c075847508e6 0x24646958451080a)) (q (w 0xed42fa85f712b6 0x17c1bc80a9157e 0xa5c34e85810a16 0x1d5440588270002) (w 0x1e54395881f1036 0x23c039802f004e 0x1ba000c01d0042 0x8601782090026))) (q (q (w 0x162406083b50ff5 0xe740ab88271312 0x6ec07e80bf05b6 0x410481fd0246) (w 0x7440584fd005e 0x424a80010042 0x45a000c0010b06 0x764010c05902fa)) (q (w 0x14c02681ba804f 0x3e2026c0f9027a 0x82029c00100b2 0x60008053015e) (w 0x16fc25b846309a5 0x67411b80d48043 0x142c0a681af0042 0x13f4017813d0276)))) (q (q (q (w 0x16601e85ee80a7 0x182029c0530001 0x3e406784c1140a 0x134a029c053005e) (w 0x12da030c0010856 0x6740aa84d300d2 0x142c0a6845d00c2 0x5c2030c4fd0002)) (q (w 0x182007c00f028a 0x4e2030c053005e 0x118c01084b7093a 0x534285819d09a6) (w 0x357c20a402189fa 0x3d41e881270742 0x1a5c12b806909e2 0x534010815509a6))) (q (q (w 0x13f4000850b18be 0x18401780530336 0x1862b380528043 0x1a656c8a070ae9) (w 0x1b743c384210b31 0xc9c3e684e70252 0x44c6af816900da 0x11c06580e5093e)) (q (w 0x740cd805305b6 0xbc28b800b00de 0x84000820700be 0x214431c85f710d2) (w 0x1e424e818e80eb 0x1de08080bf0226 0x4a4273866f110d 0x1b43988a1d0e42)))))))) (q (q (q (q (q (w 0x3c6af856702d2 0x32c0728075093e 0x17c03b82db008e 0x2c103851702b2) (w 0x8402980dd0002 0xbc037801d0336 0x2f423b86228017 0x9fc3d580690076)) (q (w 0x24bc31c82db005e 0x1842fa885112b6 0x1bc00e805301ba 0x14f2007c00b005e) (w 0x3c08080bf01be 0x368c0cd800b005e 0x357c094816e8017 0x2fc02b8263008a))) (q (q (w 0x301c0848039021e 0x23c0398e0701aa 0xbc00e806f0016 0x8402980dd0002) (w 0x16fc25b400b8336 0x1da010c13b001f 0xe1c1cc8021001e 0x142c62f814d033a)) (q (w 0x13f4000800b005e 0x1674025400f803a 0x2c03f83990b42 0x8da010c00f0002) (w 0xbc09e80d5035e 0x47c12e81348073 0x12dc24b83f30b52 0x9ec01c8c7102aa)))) (q (q (q (w 0xbc2858c5f029a 0x13f4000800b07b2 0x84007808f003a 0x2e013800b052e) (w 0x4d400a81690505 0x2fc06580471abe 0x43c06b400f805e 0x357c089813500da)) (q (w 0x1b5200ac749079a 0x3bc08e82510cda 0x112010c0dd00ae 0x162400a802102de) (w 0x7cc007819d036a 0x1bc0dd8123017e 0x160c0a68c5f03fa 0x10c00e849509fa))) (q (q (w 0xbc00580010412 0x234044866a8003 0x2bc10481fa801f 0x1340054015816a) (w 0x400580150002 0x2e20480be8003 0x200ace3b0001 0xa1c138401d9cf2)) (q (w 0x19746b740218446 0x19a42dd40278206 0x7427e81891416 0xe62938000805f) (w 0xb340a089891369 0x343a01dc2191082 0x524064870d05b6 0x2a6c2fa8221125e))))) (q (q (w 0x204401d8dc5028e 0x2cea022c8410ab2 0x5b42fa881f125e 0xcf40a386eb05b6) (w 0xa141368293066e 0x21042ac8811008a 0x54437540458432 0x238c59d403b8076)) (q (w 0x5b4386881f1646 0xcf437582db017a 0xec1428293066e 0x20442ac8219008a) (w 0x103441f88411b8e 0x13f40c480010a4e 0x134c0178001176e 0xee0008e17003a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1589294),(1,9150593967491581558918),(2,1139547611097383106),(3,20106601917395090494755535584776912921),(4,98967590600839),(5,846775697536270504),(6,1794187),(7,120406926213222),(8,1441288227046039607),(9,100614307520609),(10,13020692544),(11,1116972981198831736),(13,1121520015293800605),(14,1966274),(15,131952066846832),(16,11437499275394888933414),(18,9003078576544293470322),(19,1139543209829367962),(20,532375879267679321243788673162),(21,986405976474271859),(22,12953313334),(23,139101241507955),(24,12148170899),(26,54981219147803),(27,9187564039926974005408),(28,1589351),(29,614076899509062892415658180723),(30,12953559221),(31,9335169526508657991727),(32,9150566945894354174049),(33,1581239),(36,139104395944130),(39,1013430327044489376),(40,1121496366464622615),(44,123708011618457),(45,711647365468045359),(46,1400971),(47,14362787926),(49,284757040223120367769810034722),(50,1013430325702303897),(51,8080218893171848110102),(53,2535578530763325079245737358065698),(61,120407261962387),(64,873796743262683250),(65,14362796167),(66,123709756252294),(67,1346594981489491974),(69,106115020177522),(74,1135039062660849834),(75,16980295873),(79,873754409245573144),(82,14698127515),(86,14698143899),(87,10671579275),(89,10671595675),(90,10671579283),(91,1139543211977048258),(92,15033172015),(94,12953559197),(95,12617924778),(97,12617859226),(98,103366039781530),(99,132506319429812),(100,12617924762),(102,103367400738063147178860569),(103,11946770586),(104,163830185680906),(105,1378164161628233746),(108,7707625170971742298594453777776729),(109,16980123837),(113,12953313437),(116,12684976283),(118,87971601784979),(120,12416622746),(121,123705729687699),(125,120410080436338),(131,873801692541608090),(133,139104932954293),(134,118208238706835),(136,12617703571),(138,8080637785668333068403),(140,120410080772243),(144,57128497300358411217584175),(146,7158183477944901517446),(149,1013416581404024989),(151,981847947531182163),(152,9298023803246062305434),(153,13652184952041921724466),(154,8043591158639566766236),(155,846776797584769139),(160,106114214764697),(165,1013430876867494082),(167,116561924391106),(186,819742553691742323),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(195,819748601005752435),(196,16175087789),(197,873793445264703622),(198,873797843311214726),(203,14942272545964605792262),(204,139101174382746),(210,1116992771199459367),(212,179227241013254),(213,136902151151776),(215,12148097178),(216,1139517369091350685),(217,10738720907),(220,123705729720470),(221,873798945037435014),(222,120410953302163),(231,74962256122560482330738735),(239,864788446711185455),(242,14351814606019314769930),(259,1761394),(261,108862255489071),(264,8301854571868054609943),(292,309515236545922655257369051170),(294,1139543211641405487),(317,136904298930370),(331,2039922),(336,1134992874849968189),(358,1085491218207809689),(372,940900322070005173692329197628),(408,136904298733721),(415,14429708423),(418,118208171556999),(430,1121528812729376962),(436,23757373539),(440,1139547610023477408),(446,14698561690),(448,1017933926671949939),(476,1302667),(489,1139543211440177346),(501,1121515617918664857),(503,14698078355),(517,8892344071654682927264),(518,14698602650),(532,106113543643271),(543,9187564032779477336240),(544,1445724206372970584),(545,391858252256043039),(555,69955653855569445169670854628402978838),(557,9003029042994028437618),(560,1121502422705201312),(586,1499250),(592,1558357077675171922),(595,3547447),(596,1441218405574606903),(609,1859799),(616,111610229211183),(617,136353804632179),(629,1621357445551800360),(636,1008923974476546137),(638,1859699),(681,616564265563687257995042103411),(690,986394980821057670),(736,37783396443450692887576605),(742,14315123789751604543522),(748,3481903),(775,1139547611097301186),(777,12618117929805699014681),(778,3383599),(781,3219763),(783,175926222970921),(786,1237127),(789,3350841),(803,963870386419859479),(805,3318087),(818,80273610948655),(821,80273610948710),(824,123707273224246),(828,8154433776309922652310),(835,1013428126679048349),(846,2040035),(848,166581850529823),(849,3383667),(850,3416435),(856,136355885326525),(859,117661301801154),(881,391843957598109727),(927,37783396492986990186651673),(932,123708078530713),(944,1139534413803282585),(948,963853891262005337),(957,869298093652418713),(963,1116998272919207993),(975,120411087536322),(988,1121520015294079133),(1000,11437526309087280939033),(1028,36574286124867380446683161),(1064,3383583),(1065,968380033428308121),(1068,1117015863091576921),(1075,35737886253078),(1076,3449209),(1081,4464634536726975152184),(1086,4464503914743111925791),(1090,544999332492353592),(1108,87971601784967),(1127,139104396001482),(1139,1008889886260535383),(1141,3449143),(1143,1013410532143898771),(1145,3383643),(1149,37783211917454912755327005),(1157,3383607),(1164,3449175),(1167,3383639),(1168,309521584070549423609117614102),(1170,1013410532143874201),(1175,3416445),(1180,76166791265757514066042909),(1183,87421711753363),(1197,3416411),(1202,1085473624679514269),(1220,1135030266030686301),(1221,13557538989),(1233,4612208486566060326968),(1241,1117015867454570701),(1246,13872496542762679066649),(1250,16710942806),(1251,8053899350),(1253,35737886253082),(1260,13651153631026661179442),(1264,4612231017210325770269),(1266,76170591763467142023053466),(1283,175929981149239),(1285,139104396001450),(1286,1666466560019808306),(1302,4464359791307088150553),(1309,132504104575136),(1310,1288077325875011610),(1315,1013416029702013078),(1336,123617277192009961460531234),(1343,35737819144217),(1350,1794246),(1360,869298094524833945),(1363,226507516026905),(1375,157236001693727),(1385,1008927827197239452),(1392,87421510402187),(1396,35738154688538),(1425,157236269932573),(1426,175926222970905),(1428,1715922041670549530),(1433,23287308348),(1440,8892393559566422908984),(1446,9150598488137263218840),(1449,1851531),(1451,623996741502664501104538255512),(1456,4464503924089631793177),(1462,12618009843415447429145),(1468,16175087821),(1475,224307217752070),(1477,12765709898993713274909),(1479,292764215704543257),(1487,132506990485703),(1495,9298023790046821474326),(1499,12214255663),(1504,864777996719325206),(1508,1585335794821455960),(1509,106115020071065),(1515,139103322202328),(1541,29058392086),(1543,7896026205548133679154),(1551,65289890366482862352572564),(1560,15168397482),(1572,963870386017198219),(1574,1008906378531954727),(1579,128107467563142),(1600,1794190),(1632,1135028616763613340),(1633,9298172442926029996188),(1660,1117015867252736089),(1663,29319808829440772280672285),(1666,869282149592932502),(1680,36573585121568230725640221),(1704,87421510402183),(1706,1794183),(1708,7084369463005371957271),(1715,12765664863547799822362),(1719,16980517040),(1725,136355617013960),(1744,132506721984681),(1751,136905372475561),(1763,98967590600806),(1768,544971292730974230),(1775,1013416029702013070),(1788,14765744275),(1803,10603585566),(1806,819742000445841431),(1852,1966127),(1854,16643981359),(1858,10200932376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577747 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2042022c06b0b25 0xda41be868b032e 0x1a8c4ec8545075e 0x219c4e5863904de) (w 0x149c3ac81a30652 0x12a2023c28f0ab2 0xa3c31c86b3008a 0x173417989a2808b)) (q (w 0x27404f81e508de 0x51c591802101d6 0x17c2068811028a 0x2144147804710fa) (w 0x21042ac80451216 0x429387591052 0x371c0db80218a56 0x4293883f0f9a))) (q (q (w 0x7427e8189005e 0x2edc0008e170076 0x28342d4403b8002 0x1bac34683eb06d2) (w 0x1f345e08b8f14e2 0x1d6413982851b42 0x1a9427781b71052 0x51c2fb88eb0bea)) (q (w 0x219c6d087cc808b 0x13bc028804504d6 0x7e40e480c4808b 0x8846d08bc105b6) (w 0x17e447585d904ee 0x11402881470bee 0xe44208dc709de 0x31c0c4802f0002)))) (q (q (q (w 0x385c27e801d0076 0xbe0008bb70002 0xa651680290dd5 0x207c3758293000d) (w 0x38438686871542 0x134c20688110052 0x884061805d107e 0xa641487590192)) (q (w 0x18ac14e81a90199 0x4cc345868d0c96 0x67c0158811025e 0x1a94475891904ee) (w 0x2afc05485f50bee 0x16342c089c7181e 0x2de429387310052 0xc412c81810032))) (q (q (w 0x324078805d0442 0x418f803d0186 0x74017824709fa 0x29c45c384428033) (w 0x2a45468bc1025e 0x24c2c089c7183e 0x6440ef843f06b2 0x1f3439888290eb2)) (q (w 0x2de41f582af0b1a 0x29fc37584fd0002 0x1f3439881a3033e 0x7e2014c0011082) (w 0xae00089c50d42 0xbc0158029035d 0xa600c801d0e62 0xbc01481c9035d))))) (q (q (q (q (w 0xa4288810a8053 0x7e2014c01d005e 0xca431c8615008e 0x21c068402b851e) (w 0x61405180a70066 0x840a389cb0056 0x4194863910a2 0xa3c3988759003a)) (q (w 0x643e68029107e 0x77c6b740219082 0x13f400080211416 0x6400e802f0322) (w 0x1e6a00cc0010a4e 0x6600c80218072 0x207a014cd55001d 0x359c386846f0f72))) (q (q (w 0xa4408812f1716 0x28f426985f512b6 0x2f22015c0dd07f6 0x17d4497846f01b2) (w 0x35ea017c8510cf6 0x11a466085b10a1a 0xbc40f814b02d6 0x20a429585f5125e)) (q (w 0x51440885811082 0x11bc42c8872805f 0xce440f82850556 0xa4408802f0816) (w 0x17c4e385810ab2 0x1cc44208b790056 0xf400c80dd09fa 0xae0008bb70072)))) (q (q (q (w 0x37419d8029005d 0x1cc46d7883f0432 0xba423b8b288053 0x1c3428683791022) (w 0x2f4282850b1862 0x156401482db01d2 0x21046d784d3107e 0x62400c80dd1b8e)) (q (w 0x149c27e802b018e 0xa60008e790002 0x359a015c095026d 0x29404f88110492) (w 0x187c5748baf05ea 0x20a43ac80dd164a 0x17d44ad87cd1082 0x17c70e88510c72))) (q (q (w 0xa400c80dd028a 0xbc2c08010805f 0x1f340a288510c72 0x149c00c80dd0052) (w 0x385c00040118002 0x45db80110053 0x44431284d08023 0x53c2698b9f0cf2)) (q (w 0xe541f9860f07a6 0x233c07485c70b86 0x13f40008a0b0a22 0x640008e79005f) (w 0x355400b40118022 0x42006c00d00ce 0x162400840178b06 0x46409081308033)))))) (q (q (q (q (q (w 0x1e7c1f7808517ae 0x10c0008383001e 0x23ec5b0809e801f 0x4bc05b88410ab2) (w 0x19ac40f800f1022 0x20045bc80130376 0x13f441f87cd16a6 0x429380170086)) (q (w 0x4400c8083003a 0x5fc0c3400f8052 0x35a008c00f02ea 0xc741ae89b301e2) (w 0x4b40b98049095a 0xf0403881531316 0xe0c6fc8119078e 0x3542009c37d07de))) (q (q (w 0xee400140178c4a 0x6600785830176 0x21cc386815b10b1 0xa3c2ac846f13c2) (w 0x1f3440f883f1082 0x43401f88110f36 0x3c00885810026 0xce0008527003a)) (q (w 0x134a01ac03508a1 0xd46b3403b800a 0xa84193863911e6 0x18c20c88e7127e) (w 0x207c01d884108de 0x20a43ac87cd025e 0x3c00880131022 0x17c0008527003a)))) (q (q (q (w 0x10440f40338066 0x160c57080030026 0x149c00e800f0032 0x3c00b80330002) (w 0x2d4057866a8007 0xcfc0074013801e 0x359c1508b328033 0x6404188010076)) (q (w 0x1f3440f870d08e2 0x2cc05680dd1022 0x429380030026 0x39e2001c01d001e) (w 0x4e0cc8031004e 0x202200cc3830379 0x20fc42c86eb0ab2 0x149c016881f1082))) (q (q (w 0x160400980191312 0x10c000801101c6 0x3c1a2800310a6 0x60c268850a8027) (w 0x2d4057800102fe 0x4c19f8027801e 0x13f41c04013801e 0xb604b838313ca)) (q (w 0x18a018c0ab1a09 0x20443ac881f11ce 0xb44c480310a4e 0x17c04b80010022) (w 0xc07180430026 0xb60078017001e 0x2b840d981611891 0x9c01640318086))))) (q (q (q (q (w 0x20443ac8062804f 0x207c021805f09f2 0x10a404b89890a4e 0xb405680b3004e) (w 0xc00780010026 0x6ec0bf80ce8007 0x1c3401f89388027 0x39e441f87cd1022)) (q (w 0x400c85810a4e 0x3c462b85528033 0x54c09884d3151a 0x37e41f7807d022a) (w 0xc007837d0706 0x1401f40278022 0x23cc250402d8002 0x11dc66086390d6e))) (q (q (w 0x210425b828d0652 0x2044386812f0dd6 0x17c13d879b0f9a 0x1f4a019c02d0006) (w 0x1f546ac87c51242 0x134a01ac7870dba 0x7c01680270066 0x400c85270a4a)) (q (w 0x115a00cc011001e 0xc9c31e84bd082e 0xb6c04c805f006a 0x6c0428671021a) (w 0x57c09581b10372 0x3c00180110032 0x6e01f8e788033 0x23bc05d81210262)))) (q (q (q (w 0xee40dd81250026 0x3c00080190b06 0x5c00740138006 0x2c400840138026) (w 0x24940b180f302a6 0x4e009800f0006 0x59400080371cf1 0x330c5a6800f0006)) (q (w 0x41c08680db00f6 0x594021801101c6 0x3c5238ddf0046 0x3cc00840178006) (w 0x291c6ef8023002e 0x4c001800f0086 0x63418e80be8023 0x2bc0c0818b02fe))) (q (q (w 0x3c00880b50166 0x16040028e788027 0x16000801b0002 0x36c0178371039d) (w 0x4002804302ca 0x16001800f0022 0x16042c185270065 0x4405980ad0002)) (q (w 0x118200bc01d001e 0x1a74015401981d2 0x59400c81ab0086 0x6600780110006) (w 0x59400c840b006d 0x140078003002e 0xdbc04184d2802f 0x3c0098055074e))))))) (q (q (q (q (q (w 0x1e72009c017000a 0x204c37688470e7e 0x130c02f8525108a 0x40e780e9012a) (w 0x2b40028165002e 0x4c00780110086 0x102c5a640198006 0x140b28cc3002e)) (q (w 0x2cc05680030026 0x1600c800f0022 0x140b188a90cc9 0xc00880af016a) (w 0x1254001c001001e 0x3e0018206800b 0x1592008c003052d 0xe0c64080fb00aa))) (q (q (w 0x39f400040138006 0xe8c2ab8024802f 0x8841b283af110a 0x247c13986130802) (w 0x10845a08aa71216 0x3c02f801d0142 0x443c38015002e 0x47428003092a)) (q (w 0xc24a8001176e 0x6940338c4c802f 0xe0c07d800c8033 0xa4c371400d8006) (w 0x6400686e7104a 0x10c323805f0002 0x1a00cc011002e 0x207c408829319fe)))) (q (q (q (w 0x1bac4148759107e 0x17c67c80190a4e 0x10c0088001001e 0x22c0044007802e) (w 0x16c10c821709fe 0x82c1d3853b0a6a 0x16641b284e50746 0x433386bd0806)) (q (w 0x10c001820700be 0x1da41498e791816 0x4400086eb107e 0xc00382070422) (w 0x385c01c80170086 0x10c0008bb70002 0xc40094007802e 0x5c0b2804e8013))) (q (q (w 0x2b4004401996ae 0x1a42004c007002e 0x158c27580d30c36 0x17041db8273033e) (w 0x2db414987d1137a 0x129c48f88690142 0x20fc38688411022 0x1a1433d867f0dd6)) (q (w 0x262425985270a4a 0x17c67c80b90012 0x4008800f012e 0xc00380e30086) (w 0x38c00c4009802e 0x3c00b8165012e 0x8400380090022 0x20fa003c0170086))))) (q (q (q (q (w 0x2a400640099ba2 0x5e01c881e801b 0x2a400085270011 0x3c02f8015176e) (w 0x1401480110002 0x1c0ad81b0800b 0x465698d7a8013 0x1444008824d0001)) (q (w 0xc14b80090092 0x281a004c005003a 0x2104408841d0882 0x149c3cd883f103e) (w 0x3c02f83b90026 0xc0008297002a 0x1d84004c009000a 0xc72007c007000a))) (q (q (w 0x63406780bf0166 0x6cc040817f0316 0x3cc001800f1152 0x1c002800902c6) (w 0x82002c003092a 0x32004c0050086 0xc103805f052e 0x385c00280090086)) (q (w 0x1c32006c0170002 0xe441f88111a42 0x81c02f80170012 0xc0028043052e) (w 0x5040054009801a 0x59c4b28bcb0ef6 0x2e0028007017a 0x2c00080091c2d)))) (q (q (q (w 0x6cc3324009803a 0x240b0842901da 0x600280070002 0x140008065000d) (w 0xb3451d81348013 0x402c816d0e92 0x740048007000a 0x33c358845a8013)) (q (w 0x2040bf8183017e 0xcc425d84290366 0x40b6800901e6 0x60018007000a) (w 0xd2c00040038692 0x400183a28003 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h55 h59 h61 h95 h103 h115 h117 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577747 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4118 u115 115),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1167,(R (R Z2193 u47 47) u59 59),Z3489⟩,⟨Z472,(R u123 Z1387 123),Z2355,Z3762⟩,⟨Z654,Z1533,(R u117 Z2745 117),Z3947⟩,⟨(R u82 (R u65 Z864 65) 82),(R u117 Z1886 117),(R u127 (R u123 Z3050 123) 127),Z4030⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4137,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1235,Z2233,Z3572⟩,⟨Z522,Z1423,Z2375,Z3830⟩,⟨(R Z694 u16 16),(R (R (R Z1627 u16 16) u24 24) u31 31),Z2805,Z3966⟩,⟨Z926,(R u103 Z1997 103),(R u123 Z3105 123),Z4048⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4157 u115 115),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1282,Z2266,Z3619⟩,⟨Z556,(R (R Z1470 u31 31) u61 61),(R Z2511 u53 53),Z3868⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u34 (R u1 Z1663 1) 34),Z2922,Z3985⟩,⟨(R u82 Z1007 82),Z2097,(R (R Z3224 u125 125) u128 128),Z4066⟩⟩,⟨⟨(R u1 Z414 1),(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3718⟩,⟨Z622,Z1503,(R u55 Z2606 55),Z3927⟩,⟨Z809,(R u98 Z1742 98),Z2977,Z4011⟩,⟨(R u18 Z1083 18),(R u34 Z2131 34),Z3352,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4123,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1180 u95 95) u119 119),Z2200,Z3496⟩,⟨Z488,Z1398,Z2359,Z3767⟩,⟨Z659,Z1538,(R (R u117 Z2751 117) u125 125),Z3952⟩,⟨(R u82 Z901 82),(R u117 Z1898 117),(R u127 (R u123 Z3063 123) 127),Z4034⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4141 u115 115),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1248,(R Z2247 u36 36),Z3579⟩,⟨Z531,Z1428,Z2379,Z3840⟩,⟨Z703,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R u55 (R (R Z2829 u39 39) u53 53) 55),Z3971⟩,⟨Z940,(R (R (R u103 Z2010 103) u111 111) u119 119),(R Z3123 u128 128),Z4052⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4165,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1293 18),Z2270,Z3635⟩,⟨Z564,Z1479,(R u34 (R u18 Z2560 18) 34),Z3876⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R u98 (R u65 Z1689 65) 98),(R (R Z2938 u59 59) u61 61),Z3991⟩,⟨Z1023,Z2109,Z3317,Z4071⟩⟩,⟨⟨(R u1 Z426 1),Z1341,Z2329,Z3726⟩,⟨Z632,Z1508,Z2656,Z3933⟩,⟨Z816,(R (R Z1769 u36 36) u39 39),Z2991,Z4016⟩,⟨(R u82 Z1109 82),(R u98 Z2151 98),Z3434,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4127 u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1213,(R u123 Z2212 123),Z3524⟩,⟨Z498,Z1403,Z2364,Z3794⟩,⟨Z665,Z1542,(R u117 Z2781 117),Z3958⟩,⟨(R u82 Z907 82),(R u40 (R u34 Z1917 34) 40),(R (R Z3092 u59 59) u64 64),Z4039⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),Z4147,(R (R u4 (R Z165 u2 2) 4) u36 36),(R (R u4 (R Z165 u2 2) 4) u36 36)⟩,Z1264,Z2254,Z3593⟩,⟨Z543,Z1437,(R u40 Z2446 40),Z3854⟩,⟨Z718,Z1646,(R u55 (R u40 Z2865 40) 55),(R Z3975 u115 115)⟩,⟨Z960,Z2065,(R (R Z3198 u61 61) u64 64),Z4057⟩⟩,⟨⟨(R u103 Z342 103),(R u18 Z1306 18),(R (R Z2297 u47 47) u61 61),Z3642⟩,⟨(R Z612 u68 68),(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3918⟩,⟨(R Z771 u95 95),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u123 Z2952 123),Z3997⟩,⟨(R u117 Z1053 117),Z2115,Z3325,Z4076⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z1363 u31 31) u59 59),Z2333,Z3737⟩,⟨Z638,Z1514,Z2692,Z3938⟩,⟨(R Z825 u72 72),(R Z1796 u115 115),Z3003,Z4020⟩,⟨(R u82 Z1119 82),(R u98 Z2158 98),Z3458,Z4099⟩⟩⟩,⟨⟨⟨⟨Z88,Z4132,Z88,Z88⟩,Z1226,Z2224,Z3553⟩,⟨Z512,Z1413,Z2369,Z3816⟩,⟨Z669,Z1548,(R u117 Z2788 117),Z3962⟩,⟨(R u82 Z914 82),(R u98 Z1938 98),(R (R Z3096 u59 59) u64 64),Z4043⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4152,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1273,Z2258,Z3614⟩,⟨Z547,Z1444,(R (R Z2484 u111 111) u128 128),Z3861⟩,⟨Z722,(R (R Z1655 u95 95) u128 128),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3980⟩,⟨(R u18 (R u4 Z986 4) 18),Z2086,Z3220,Z4062⟩⟩,⟨⟨(R u103 Z346 103),(R u82 Z1322 82),Z2307,Z3670⟩,⟨(R Z616 u68 68),(R (R Z1499 u95 95) u125 125),Z2598,Z3923⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1736 98),Z2966,(R Z4005 u115 115)⟩,⟨(R u117 Z1065 117),(R u34 Z2122 34),Z3335,Z4082⟩⟩,⟨⟨(R u65 Z449 65),Z1370,Z2341,Z3756⟩,⟨Z650,Z1528,(R Z2697 u115 115),Z3943⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,Z3015,Z4025⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),Z2166,Z3464,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4120,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3491⟩,⟨(R Z483 u2 2),(R Z1388 u95 95),Z2356,Z3763⟩,⟨Z656,Z1534,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3948⟩,⟨(R u82 (R u65 Z866 65) 82),(R u117 (R u103 Z1892 103) 117),(R u127 (R u123 Z3051 123) 127),Z4031⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4138,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1239,Z2235,Z3574⟩,⟨Z524,Z1425,Z2376,Z3833⟩,⟨(R (R Z695 u6 6) u16 16),(R (R (R Z1628 u24 24) u31 31) u64 64),(R u63 (R u55 Z2811 55) 63),Z3967⟩,⟨Z934,(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),(R u123 Z3106 123),Z4049⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4162,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1285,Z2267,Z3620⟩,⟨Z557,(R (R Z1471 u31 31) u61 61),(R Z2538 u115 115),Z3873⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),(R (R Z2933 u59 59) u61 61),Z3986⟩,⟨(R u82 Z1009 82),Z2100,(R (R Z3225 u125 125) u128 128),Z4068⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1331 82),(R (R Z2325 u111 111) u125 125),Z3719⟩,⟨Z628,Z1504,(R u55 Z2613 55),Z3929⟩,⟨Z810,(R u98 (R Z1745 u66 66) 98),Z2978,Z4012⟩,⟨(R u18 Z1094 18),(R u34 Z2137 34),Z3412,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4124,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1181 u95 95) u119 119),(R u123 Z2204 123),Z3498⟩,⟨Z489,Z1399,Z2361,Z3773⟩,⟨Z660,Z1539,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3954⟩,⟨(R u82 Z902 82),(R u40 (R u34 Z1906 34) 40),(R u123 (R Z3068 u115 115) 123),Z4035⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4142 u115 115),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1259,Z2250,Z3587⟩,⟨Z539,Z1432,Z2380,Z3841⟩,⟨Z704,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2859,Z3972⟩,⟨Z948,(R u40 (R u8 Z2026 8) 40),Z3177,Z4054⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4166,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,(R u18 Z1296 18),Z2273,Z3637⟩,⟨Z565,Z1481,(R u34 (R u18 Z2561 18) 34),Z3878⟩,⟨Z751,(R u98 (R u65 Z1692 65) 98),(R u123 Z2940 123),Z3992⟩,⟨(R Z1046 u53 53),Z2111,Z3318,Z4072⟩⟩,⟨⟨(R u65 Z434 65),Z1343,Z2330,Z3730⟩,⟨Z633,Z1509,(R Z2670 u36 36),(R Z3934 u115 115)⟩,⟨Z819,(R u103 Z1777 103),Z2992,Z4017⟩,⟨(R u82 Z1113 82),(R u98 Z2152 98),Z3439,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4129,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1215,(R u123 Z2216 123),Z3525⟩,⟨Z501,Z1404,Z2365,Z3799⟩,⟨Z666,Z1545,(R u117 Z2782 117),Z3959⟩,⟨(R u82 Z909 82),(R u34 Z1922 34),(R (R Z3093 u59 59) u64 64),Z4040⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4148,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1267,Z2255,Z3595⟩,⟨Z544,Z1438,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3858⟩,⟨Z719,Z1649,Z2898,Z3977⟩,⟨(R Z966 u115 115),Z2070,(R (R Z3199 u61 61) u64 64),Z4058⟩⟩,⟨⟨Z343,(R u18 Z1308 18),(R (R Z2299 u47 47) u61 61),Z3649⟩,⟨(R Z613 u68 68),(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3919⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1730 98),(R u123 Z2953 123),Z3998⟩,⟨(R u117 Z1058 117),Z2116,Z3327,Z4077⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1364 u31 31) u59 59),Z2335,Z3739⟩,⟨Z645,Z1515,Z2693,Z3939⟩,⟨(R Z829 u72 72),(R u98 Z1827 98),Z3004,Z4021⟩,⟨(R u82 Z1120 82),(R u98 Z2160 98),Z3460,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4133,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R Z1229 u72 72),Z2227,Z3555⟩,⟨Z515,Z1414,Z2370,Z3817⟩,⟨Z670,Z1551,Z2793,Z3963⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1948 98),(R u123 Z3099 123),(R Z4044 u115 115)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4154 u115 115),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1274,Z2261,Z3615⟩,⟨Z550,Z1447,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3863⟩,⟨Z723,(R (R Z1656 u95 95) u128 128),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3981⟩,⟨(R u82 Z997 82),Z2088,Z3221,Z4063⟩⟩,⟨⟨(R Z347 u72 72),(R u82 Z1323 82),Z2309,Z3697⟩,⟨(R Z617 u68 68),Z1500,(R u55 Z2600 55),Z3924⟩,⟨Z804,(R u98 Z1737 98),Z2968,(R Z4006 u115 115)⟩,⟨(R u117 Z1069 117),(R u34 Z2125 34),Z3337,Z4083⟩⟩,⟨⟨(R u65 Z450 65),(R u123 Z1371 123),Z2343,Z3758⟩,⟨Z651,Z1529,(R u117 Z2732 117),Z3944⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1875 u39 39) u53 53),Z3016,Z4026⟩,⟨Z1156,Z2170,Z3465,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4121,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1178 u119 119),(R (R Z2196 u47 47) u59 59),Z3493⟩,⟨(R Z484 u2 2),Z1394,Z2357,Z3764⟩,⟨Z657,Z1535,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3950⟩,⟨(R u18 Z890 18),(R u103 Z1893 103),(R u127 (R u123 Z3056 123) 127),Z4032⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4139,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1242,Z2239,Z3575⟩,⟨Z528,Z1426,Z2377,Z3835⟩,⟨Z700,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u63 (R u55 Z2815 55) 63),Z3968⟩,⟨Z935,(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),Z3111,Z4050⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4163,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1286,Z2268,Z3632⟩,⟨Z560,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3874⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R (R Z2934 u59 59) u61 61),Z3987⟩,⟨(R u82 Z1011 82),Z2102,(R (R Z3226 u125 125) u128 128),Z4069⟩⟩,⟨⟨(R u1 Z423 1),(R u82 Z1332 82),(R (R Z2326 u111 111) u125 125),Z3722⟩,⟨Z630,Z1506,Z2647,Z3930⟩,⟨Z813,Z1746,Z2989,Z4014⟩,⟨(R u82 Z1103 82),(R u98 Z2145 98),Z3417,(R Z4091 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4125,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1210,(R u123 Z2210 123),Z3506⟩,⟨Z491,Z1400,Z2362,Z3774⟩,⟨Z663,Z1540,Z2753,(R Z3955 u115 115)⟩,⟨(R u82 Z903 82),(R u34 Z1910 34),Z3071,Z4036⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4145,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1260,Z2252,Z3589⟩,⟨Z541,Z1433,Z2381,Z3848⟩,⟨Z713,Z1643,(R u55 Z2860 55),Z3973⟩,⟨Z949,(R u40 (R u8 Z2031 8) 40),Z3195,Z4055⟩⟩,⟨⟨⟨Z340,Z4167,Z340,Z340⟩,(R u18 Z1297 18),Z2274,Z3639⟩,⟨Z575,Z1490,(R u98 (R u82 Z2577 82) 98),Z3879⟩,⟨Z752,(R u98 (R u65 Z1694 65) 98),(R u123 Z2942 123),Z3995⟩,⟨(R Z1048 u53 53),Z2112,Z3323,(R Z4073 u115 115)⟩⟩,⟨⟨(R u65 Z437 65),Z1349,Z2331,Z3733⟩,⟨Z634,Z1510,Z2690,Z3936⟩,⟨Z822,(R u103 Z1779 103),Z2997,Z4018⟩,⟨(R u82 Z1114 82),(R u98 Z2154 98),Z3452,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4130,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1217,(R Z2218 u111 111),Z3536⟩,⟨(R Z509 u66 66),Z1407,Z2367,Z3800⟩,⟨Z667,Z1546,(R u117 Z2783 117),Z3960⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),(R (R Z3094 u59 59) u64 64),Z4041⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4150,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1268,Z2256,Z3596⟩,⟨Z545,Z1439,Z2474,Z3859⟩,⟨Z720,(R Z1653 u95 95),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3978⟩,⟨(R Z967 u115 115),Z2076,(R (R Z3200 u61 61) u64 64),(R Z4059 u115 115)⟩⟩,⟨⟨(R u103 Z344 103),(R u82 Z1316 82),(R (R Z2300 u47 47) u61 61),Z3651⟩,⟨Z614,(R (R Z1497 u95 95) u125 125),(R u55 Z2595 55),Z3921⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1731 98),(R Z2963 u125 125),Z3999⟩,⟨Z1063,Z2117,Z3328,Z4078⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1366 u31 31) u59 59),Z2337,Z3741⟩,⟨Z646,Z1516,(R Z2695 u115 115),Z3940⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),Z3010,Z4023⟩,⟨Z1129,(R u98 Z2161 98),Z3462,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4134,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R Z1231 u72 72),Z2229,Z3559⟩,⟨Z518,Z1420,Z2371,Z3820⟩,⟨Z671,Z1552,Z2794,Z3964⟩,⟨Z917,(R u98 Z1949 98),(R u123 Z3100 123),Z4046⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4155 u115 115),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1277,Z2262,Z3616⟩,⟨Z551,Z1453,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3864⟩,⟨Z724,(R (R Z1657 u95 95) u128 128),(R (R Z2911 u104 104) u128 128),Z3982⟩,⟨(R u82 Z998 82),Z2091,Z3222,Z4064⟩⟩,⟨⟨Z406,(R u82 Z1325 82),Z2311,Z3704⟩,⟨Z618,Z1501,(R u55 Z2601 55),Z3925⟩,⟨Z806,(R u98 Z1739 98),Z2971,Z4009⟩,⟨Z1070,(R u34 Z2126 34),Z3339,Z4084⟩⟩,⟨⟨(R u65 Z452 65),Z1381,Z2345,Z3759⟩,⟨Z652,Z1530,(R u117 Z2733 117),Z3945⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z1880 103),Z3017,Z4027⟩,⟨Z1158,(R (R Z2191 u47 47) u59 59),Z3467,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4122,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1179 u95 95) u119 119),(R u123 Z2199 123),Z3495⟩,⟨Z486,Z1395,Z2358,Z3765⟩,⟨Z658,Z1536,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3951⟩,⟨(R u18 (R Z900 u2 2) 18),(R u117 (R u103 Z1894 103) 117),(R u127 (R u123 Z3057 123) 127),Z4033⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4140,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1247,Z2242,Z3578⟩,⟨Z529,Z1427,Z2378,Z3837⟩,⟨Z701,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R u63 (R u55 Z2824 55) 63),Z3970⟩,⟨Z937,(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),Z3117,Z4051⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4164,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1288,Z2269,Z3633⟩,⟨Z562,Z1478,(R u34 (R u18 Z2557 18) 34),Z3875⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),(R (R Z2935 u59 59) u61 61),Z3988⟩,⟨(R Z1021 u68 68),Z2103,(R (R Z3227 u125 125) u128 128),Z4070⟩⟩,⟨⟨(R u1 Z424 1),Z1337,(R (R Z2328 u111 111) u125 125),Z3724⟩,⟨Z631,Z1507,Z2652,Z3931⟩,⟨Z815,Z1766,Z2990,Z4015⟩,⟨(R u82 Z1107 82),(R u98 Z2148 98),Z3432,(R Z4092 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4126,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1212,Z2211,Z3521⟩,⟨Z497,Z1401,Z2363,Z3793⟩,⟨Z664,Z1541,(R Z2776 u53 53),Z3957⟩,⟨(R u82 Z906 82),(R u34 Z1911 34),Z3087,Z4037⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z4146,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,Z1262,Z2253,Z3591⟩,⟨Z542,Z1436,Z2435,Z3849⟩,⟨Z716,Z1644,(R u55 (R u40 Z2862 40) 55),Z3974⟩,⟨Z951,Z2064,Z3196,Z4056⟩⟩,⟨⟨(R u103 Z341 103),(R u18 Z1303 18),Z2276,Z3641⟩,⟨(R Z588 u16 16),(R Z1494 u95 95),(R u98 (R u82 Z2583 82) 98),Z3881⟩,⟨Z755,(R u98 (R u65 Z1695 65) 98),Z2947,Z3996⟩,⟨Z1051,Z2114,Z3324,Z4075⟩⟩,⟨⟨(R u65 Z440 65),Z1355,Z2332,Z3735⟩,⟨Z637,Z1513,Z2691,Z3937⟩,⟨(R Z824 u72 72),(R u103 Z1790 103),Z2998,Z4019⟩,⟨(R u82 Z1115 82),(R u98 Z2157 98),Z3456,Z4098⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4131,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1223,Z2223,Z3540⟩,⟨(R Z510 u66 66),Z1412,Z2368,Z3813⟩,⟨Z668,Z1547,(R u117 Z2787 117),Z3961⟩,⟨(R u82 Z912 82),(R u98 Z1937 98),(R Z3095 u59 59),Z4042⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4151,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1271,Z2257,Z3613⟩,⟨Z546,Z1440,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3860⟩,⟨Z721,(R (R Z1654 u95 95) u128 128),(R (R Z2907 u119 119) u128 128),Z3979⟩,⟨Z970,Z2077,(R (R Z3201 u61 61) u64 64),Z4061⟩⟩,⟨⟨(R u103 Z345 103),(R u82 Z1319 82),(R (R Z2302 u47 47) u61 61),Z3661⟩,⟨(R Z615 u68 68),(R Z1498 u125 125),Z2597,Z3922⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1735 98),Z2965,Z4000⟩,⟨(R u117 Z1064 117),(R u34 Z2119 34),Z3333,Z4081⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1367 u31 31) u59 59),Z2339,Z3745⟩,⟨Z647,Z1527,(R Z2696 u115 115),Z3942⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),Z3013,Z4024⟩,⟨(R u55 Z1142 55),(R u98 Z2163 98),Z3463,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4135 u115 115),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1234 u72 72),Z2230,Z3560⟩,⟨Z519,Z1421,Z2374,Z3823⟩,⟨(R (R Z693 u6 6) u16 16),Z1606,Z2799,Z3965⟩,⟨Z922,(R u98 Z1950 98),(R u123 Z3101 123),Z4047⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4156 u115 115),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1280,Z2265,Z3618⟩,⟨Z555,(R (R Z1469 u31 31) u61 61),(R (R Z2487 u104 104) u128 128),Z3866⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),Z1659,Z2912,Z3984⟩,⟨(R u82 Z1000 82),Z2096,Z3223,Z4065⟩⟩,⟨⟨(R u1 Z408 1),(R u82 Z1328 82),Z2320,Z3716⟩,⟨Z621,Z1502,Z2604,Z3926⟩,⟨Z807,(R u98 Z1740 98),Z2972,Z4010⟩,⟨(R u18 Z1081 18),(R u34 Z2128 34),Z3341,Z4085⟩⟩,⟨⟨Z455,(R u123 Z1383 123),Z2351,Z3760⟩,⟨Z653,Z1532,(R u117 Z2736 117),Z3946⟩,⟨(R u82 (R u65 Z862 65) 82),(R u117 (R u103 Z1881 103) 117),(R u127 (R u123 Z3045 123) 127),(R Z4028 u115 115)⟩,⟨Z1161,(R Z2192 u47 47),Z3488,Z4117⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
