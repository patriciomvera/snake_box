import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3162467) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8560118009301034123400) (lf 14564270217) (lf 1941733)) (node (node (lf 96216999387275) (lf 100066027552796) (lf 96216999387275) (lf 96216999387275)) (lf 92487031301390908245950482) (lf 114912858284177) (lf 1892559)) (node (node (lf 14564139157) (lf 128655075131446) (lf 14564139157) (lf 14564139157)) (lf 12416639157) (lf 12617996332616565440534) (lf 136905573990584)) (node (node (lf 35736342732817) (lf 16241279077) (lf 35736342732817) (lf 35736342732817)) (lf 9298023808194401697964) (lf 105180088500219139439820828) (lf 3211559))) (node (node (node (lf 10134610055) (lf 3342701) (lf 10134610055) (lf 10134610055)) (lf 4094009387) (lf 120410416439435) (lf 13282128667113555558440)) (node (node (lf 1204243) (lf 12482723875) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 63227757764691) (lf 1666395641519816786)) (node (node (lf 3959644171) (lf 113262583201856) (lf 3959644171) (lf 3959644171)) (lf 33539064487979) (lf 123709622509781) (lf 139104597410012)) (node (node (lf 417827) (lf 138555109113976) (lf 417827) (lf 417827)) (lf 106115490054304) (lf 139103322218653) (lf 3391803))) (node (node (node (lf 1812062219) (lf 3449251) (lf 1812062219) (lf 1812062219)) (lf 11879702699) (lf 15906480331) (lf 1630362445917470762)) (node (node (lf 7748434236364146507923) (lf 1966115) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443220149) (lf 120410953375891) (lf 68727329415253)) (node (node (lf 981886983751221386) (lf 15369617486) (lf 981886983751221386) (lf 981886983751221386)) (lf 1548349) (lf 9150593986187843240136) (lf 3195139)) (node (lf 1368103) (lf 125358554317000) (lf 778327) (lf 3211591))) (node (node (node (lf 9887797121270329483274) (lf 11678122000) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 106114751766673) (lf 12322848423588720590862) (lf 139104127639757)) (node (node (lf 14429642899) (lf 15436464230) (lf 14429642899) (lf 14429642899)) (lf 828762948696850582) (lf 14564368595) (lf 9298262528114529304756)) (node (node (lf 8117414157133615890572) (lf 133055537627226) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557187757) (lf 120410617757850) (lf 3244315)) (node (lf 3825541159) (lf 1035941177416278150) (lf 123709823844512) (lf 3424599)))) (node (node (node (node (lf 1204363) (lf 3457383) (lf 1204363) (lf 1204363)) (lf 10994520700901422022666) (lf 50033081294923) (lf 1612345848116297798)) (node (node (lf 927837190347636870) (lf 119857237147676) (lf 927837190347636870) (lf 927837190347636870)) (lf 133602945179827) (lf 123709085556881) (lf 16175177961)) (node (node (lf 972878685320429716) (lf 105565599039546) (lf 972878685320429716) (lf 972878685320429716)) (lf 136902151184567) (lf 118761685926038) (lf 70926889558125)) (node (node (lf 10805813393) (lf 16913309820) (lf 10805813393) (lf 10805813393)) (lf 35738222010417) (lf 123709890977997) (lf 3309867))) (node (node (node (lf 13355901063) (lf 3391859) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 1053962173398212746) (lf 136904835915945)) (node (node (lf 3422773267) (lf 13825064995) (lf 3422773267) (lf 3422773267)) (lf 4094107701) (lf 63227757748243) (lf 134706483716307)) (node (node (lf 85232590957988797898440714) (lf 12885729344) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1414163272303001626) (lf 136904298930391) (lf 1139544861982818492)) (node (lf 1466531) (lf 581699) (lf 8265136760400524181660) (lf 3178813))) (node (node (node (lf 5033385995) (lf 3391869) (lf 5033385995) (lf 5033385995)) (lf 792729753094504590) (lf 14027432077) (lf 15906726059)) (node (node (lf 12147990677) (lf 16912449571) (lf 12147990677) (lf 12147990677)) (lf 31339772796967) (lf 981902380739747986) (lf 112434676543674628493180980)) (node (node (lf 103914654638235) (lf 136353267253326) (lf 103914654638235) (lf 103914654638235)) (lf 68723839311931) (lf 50033349713947) (lf 3293443)) (node (lf 10847144904496058220550) (lf 56630687899719) (lf 53332555800609) (lf 3244363))) (node (node (node (lf 95118293082253) (lf 113259361976336) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607913) (lf 936862535504150670) (lf 132507057627309)) (node (node (lf 118209782145171) (lf 16644423800) (lf 118209782145171) (lf 118209782145171)) (lf 101167352037526) (lf 14832836821) (lf 66528306077785)) (node (node (lf 1812127759) (lf 15369764960) (lf 1812127759) (lf 1812127759)) (lf 139100906021045) (lf 68725987057755) (lf 3359007)) (node (lf 7046832169) (lf 7047028807) (lf 1859683) (lf 3391835)))) (node (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (lf 129205167038635) (lf 58829174300683) (lf 15638257891)) (node (node (lf 114908697043081) (lf 128653330300956) (lf 114908697043081) (lf 114908697043081)) (lf 102816619585683) (lf 132505178546321) (lf 16174948529)) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (lf 12953526453) (lf 1777753) (lf 14020102025498824900700)) (node (node (lf 123705863938193) (lf 136354877866086) (lf 123705863938193) (lf 123705863938193)) (lf 11806492703664571285536) (lf 121510733455517) (lf 3277107))) (node (node (node (lf 13490004103) (lf 3539315) (lf 13490004103) (lf 13490004103)) (lf 15906218155) (lf 7315497035) (lf 136904835670185)) (node (node (lf 10403094675) (lf 14631067738) (lf 10403094675) (lf 10403094675)) (lf 12416622771) (lf 102158438020455122562727954) (lf 134156727894194)) (node (node (lf 120407060603019) (lf 16107700288) (lf 120407060603019) (lf 120407060603019)) (lf 103916399648923) (lf 16711885015) (lf 8658067577)) (node (lf 1417379) (lf 630857) (lf 9298167940976408625308) (lf 3522881))) (node (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (lf 1369121227708629008) (lf 8707854109071898132620) (lf 1062978719843958954)) (node (node (lf 3691175955) (lf 12886327360) (lf 3691175955) (lf 3691175955)) (lf 1396146674501828646) (lf 5973385299) (lf 136905641320629)) (node (node (lf 121508719730843) (lf 128657222615126) (lf 121508719730843) (lf 121508719730843)) (lf 68723570860061) (lf 12765570287405265141786) (lf 3482023)) (node (lf 100617059360903) (lf 98530627489893313900199942) (lf 106389051217826615441096736) (lf 3457359))) (node (node (node (lf 918828891648401546) (lf 15369109520) (lf 918828891648401546) (lf 918828891648401546)) (lf 1466419) (lf 53331750412361) (lf 8855504637150434525356)) (node (node (lf 12416376981) (lf 12214362166) (lf 12416376981) (lf 12416376981)) (lf 35737953558569) (lf 14832803989) (lf 13872528070710125068344)) (node (node (lf 1288081172219478030) (lf 136354475212896) (lf 1288081172219478030) (lf 1288081172219478030)) (lf 106115557138589) (lf 68725718605901) (lf 3490079)) (node (lf 11342766217) (lf 14027399367) (lf 1053968771944571042) (lf 3539291)))) (node (node (node (node (lf 4764852231) (lf 3506539) (lf 4764852231) (lf 4764852231)) (lf 8633859947400709554314) (lf 120410416455883) (lf 1044962122311188646)) (node (node (lf 7674638247921714299016) (lf 1425443) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 6863008549520194945170) (lf 8855446076609906966672) (lf 1085497268139327664)) (node (node (lf 6107144219) (lf 128655343566906) (lf 6107144219) (lf 6107144219)) (lf 136902151184553) (lf 66526963769431) (lf 139104664527069)) (node (node (lf 15101075617) (lf 138554169589866) (lf 15101075617) (lf 15101075617)) (lf 106115557105825) (lf 139103322218709) (lf 3424567))) (node (node (node (lf 13490266249) (lf 3342709) (lf 13490266249) (lf 13490266249)) (lf 12684992653) (lf 7315628109) (lf 59930565173323)) (node (node (lf 14161207443) (lf 15435874339) (lf 14161207443) (lf 14161207443)) (lf 12685090997) (lf 133605361361107) (lf 2007157)) (node (node (lf 837755303000948874) (lf 1966147) (lf 837755303000948874) (lf 837755303000948874)) (lf 103366643826858) (lf 136904298930377) (lf 8658034753)) (node (lf 1482925) (lf 1876169) (lf 6376087639) (lf 3227973))) (node (node (node (lf 11476885643) (lf 3506559) (lf 11476885643) (lf 11476885643)) (lf 97318524493969) (lf 44535523106831) (lf 59930564993069)) (node (node (lf 5838659591) (lf 14631157850) (lf 5838659591) (lf 5838659591)) (lf 101717107957927) (lf 7852466261) (lf 139104933028053)) (node (node (lf 6936696433977169445004) (lf 15369715802) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723839311917) (lf 990912328639266970) (lf 3244301)) (node (lf 8486285992611741450374) (lf 118210990497927) (lf 123709890961617) (lf 3162451))) (node (node (node (lf 5301739535) (lf 136349106503696) (lf 5301739535) (lf 5301739535)) (lf 32439284424723) (lf 12396576851988690042896) (lf 1974447)) (node (node (lf 12416376969) (lf 123157516910646) (lf 12416376969) (lf 12416376969)) (lf 66524816023593) (lf 48934106587159) (lf 136905641107641)) (node (node (lf 6509830173) (lf 15704342629) (lf 6509830173) (lf 6509830173)) (lf 139101174472861) (lf 53332555767837) (lf 3227941)) (node (lf 15637815465) (lf 14564335817) (lf 893029) (lf 3375457))))) (node (node (node (node (node (lf 1138823) (lf 3309923) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 15638012041) (lf 2007269)) (node (node (lf 113809185431691) (lf 102265050841116) (lf 113809185431691) (lf 113809185431691)) (lf 92487031319405306755432466) (lf 132506252353743) (lf 1892527)) (node (node (lf 14564139169) (lf 16107618358) (lf 14564139169) (lf 14564139169)) (lf 136901614297269) (lf 119311441748119) (lf 136904768684216)) (node (node (lf 53328528777233) (lf 16643981413) (lf 53328528777233) (lf 53328528777233)) (lf 9298010295745849426076) (lf 105181121517887267174711324) (lf 3260711))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (lf 7315234859) (lf 129207314768011) (lf 13282196222757233557544)) (node (node (lf 1812127763) (lf 12483584058) (lf 1812127763) (lf 1812127763)) (lf 3825639475) (lf 63228026200147) (lf 1666395641519816754)) (node (node (lf 6107127819) (lf 117660629778496) (lf 6107127819) (lf 6107127819)) (lf 33539064487963) (lf 136903762043093) (lf 139104597409980)) (node (lf 811043) (lf 106115489988768) (lf 139103053717661) (lf 3440955))) (node (node (node (lf 2885804043) (lf 3187075) (lf 2885804043) (lf 2885804043)) (lf 11879702695) (lf 13758980237) (lf 1630362445917274154)) (node (node (lf 1243039680132456466) (lf 1966243) (lf 1243039680132456466) (lf 1243039680132456466)) (lf 16443154581) (lf 133605092909203) (lf 68727329415221)) (node (node (lf 1286173) (lf 126457662455886) (lf 1286173) (lf 1286173)) (lf 35738222026805) (lf 1794139) (lf 3227907)) (node (lf 56628540153895) (lf 1630279) (lf 778319) (lf 3342663))) (node (node (node (lf 86321394720907) (lf 100065222246416) (lf 86321394720907) (lf 86321394720907)) (lf 132504104607917) (lf 12322848423038629232654) (lf 139104127639725)) (node (node (lf 12282159239) (lf 15704899690) (lf 12282159239) (lf 12282159239)) (lf 101167352135846) (lf 14832804051) (lf 9298276040562678857908)) (node (node (lf 2214813719) (lf 136354072559706) (lf 2214813719) (lf 2214813719)) (lf 106115557187741) (lf 1810525) (lf 3375389)) (node (lf 2751782921) (lf 1646665) (lf 123709823778976) (lf 3473751)))) (node (node (node (node (lf 1335435) (lf 3506535) (lf 1335435) (lf 1335435)) (lf 10994736873683535806474) (lf 58829174317131) (lf 1612345848116297766)) (node (node (lf 26939175854093) (lf 123155772080156) (lf 26939175854093) (lf 26939175854093)) (lf 102816485367955) (lf 132505178579089) (lf 16175177937)) (node (node (lf 972878684649324680) (lf 113262180548666) (lf 972878684649324680) (lf 972878684649324680)) (lf 12416639145) (lf 972895731106496662) (lf 70926889492573)) (node (node (lf 12953329821) (lf 128658296356966) (lf 12953329821) (lf 12953329821)) (lf 35738222010401) (lf 139103322218715) (lf 3178801))) (node (node (node (lf 13356032135) (lf 3424627) (lf 13356032135) (lf 13356032135)) (lf 7315234829) (lf 1679437) (lf 136905372803273)) (node (node (lf 5570256915) (lf 13825761358) (lf 5570256915) (lf 5570256915)) (lf 3825639445) (lf 63228026183699) (lf 134706483585203)) (node (node (lf 102814874558611) (lf 15369502784) (lf 102814874558611) (lf 102814874558611)) (lf 1414163272302936090) (lf 15101272279) (lf 1139544861982818492)) (node (lf 1859747) (lf 614467) (lf 9298167940976811344028) (lf 3350935))) (node (node (node (lf 5033517067) (lf 3416479) (lf 5033517067) (lf 5033517067)) (lf 1450033) (lf 15906611405) (lf 130307900334283)) (node (node (lf 14295474325) (lf 16912769148) (lf 14295474325) (lf 14295474325)) (lf 31339772796951) (lf 1089988771796639890) (lf 112434676557187076642734132)) (node (node (lf 121506840682651) (lf 138552290541646) (lf 121506840682651) (lf 121506840682651)) (lf 33539064504349) (lf 12765570287955625001034) (lf 3326211)) (node (lf 100617059377319) (lf 56630687948871) (lf 53332555735073) (lf 3359055))) (node (node (node (lf 112710479126669) (lf 119856431841296) (lf 112710479126669) (lf 112710479126669)) (lf 132503030800529) (lf 1712209) (lf 139104127393965)) (node (node (lf 118209782145159) (lf 16912859260) (lf 118209782145159) (lf 118209782145159)) (lf 100617260679318) (lf 16443449557) (lf 66528305946681)) (node (node (lf 1288081172622163990) (lf 126458870415456) (lf 1288081172622163990) (lf 1288081172622163990)) (lf 103916399599773) (lf 53332555816989) (lf 3408159)) (node (lf 7046897705) (lf 5973352521) (lf 63229100089443) (lf 3440987)))) (node (node (node (node (lf 1006706695) (lf 3342697) (lf 1006706695) (lf 1006706695)) (lf 102816082649227) (lf 58829979607051) (lf 128108608643271)) (node (node (lf 114910844559497) (lf 16107405340) (lf 114910844559497) (lf 114910844559497)) (lf 133603213631667) (lf 132506252353681) (lf 132507057856721)) (node (node (lf 1946378259) (lf 12483076154) (lf 1946378259) (lf 1946378259)) (lf 136902151184565) (lf 53332287348821) (lf 14020102025498824900668)) (node (node (lf 123708011454621) (lf 138553901154406) (lf 123708011454621) (lf 123708011454621)) (lf 11806492703664302850080) (lf 139103053766861) (lf 3309875))) (node (node (node (lf 11342585993) (lf 3178869) (lf 11342585993) (lf 11342585993)) (lf 12685025453) (lf 6241787981) (lf 8855486620552901755048)) (node (node (lf 12013707411) (lf 15033172003) (lf 12013707411) (lf 12013707411)) (lf 12685058227) (lf 120410953392339) (lf 134156727763122)) (node (node (lf 120409073885339) (lf 133053792796736) (lf 120409073885339) (lf 120409073885339)) (lf 103916399583387) (lf 136904298930389) (lf 8658067553)) (node (lf 1417385) (lf 11953940565911115726914) (lf 6510338139) (lf 3547567))) (node (node (node (lf 10403045515) (lf 3408255) (lf 10403045515) (lf 10403045515)) (lf 106114751783085) (lf 1695823) (lf 1941613)) (node (node (lf 5838659603) (lf 1425475) (lf 5838659603) (lf 5838659603)) (lf 1396146674501828630) (lf 6241820755) (lf 139104664576213)) (node (node (lf 121508719763613) (lf 16107880534) (lf 121508719763613) (lf 121508719763613)) (lf 35738221977629) (lf 121510733439179) (lf 3514795)) (node (lf 127005875364007) (lf 98531217821732469624815622) (lf 106390194929471084095537184) (lf 3490127))) (node (node (node (lf 1171471) (lf 126453501706256) (lf 1171471) (lf 1171471)) (lf 32439284441139) (lf 53331750412305) (lf 1974507)) (node (node (lf 14563860629) (lf 113261912113206) (lf 14563860629) (lf 14563860629)) (lf 66524816023607) (lf 16443416725) (lf 13872528070709319761976)) (node (node (lf 1318945) (lf 138553498501216) (lf 1318945) (lf 1318945)) (lf 139101174472885) (lf 51133398229021) (lf 3522847)) (node (lf 15637749927) (lf 14564270279) (lf 1089999767986790562) (lf 3178845)))) (node (node (node (node (lf 2617434119) (lf 3178861) (lf 2617434119) (lf 2617434119)) (lf 8633913990596238000266) (lf 113813212455051) (lf 1908841)) (node (node (lf 7674638256168252850316) (lf 1425571) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8929061901273753084066) (lf 8855446076609906933904) (lf 1990771)) (node (node (lf 50031738724379) (lf 16107651130) (lf 50031738724379) (lf 50031738724379)) (lf 16711688377) (lf 66526426882121) (lf 139104664527037)) (node (node (lf 123708011454609) (lf 16242311282) (lf 123708011454609) (lf 123708011454609)) (lf 106115288670369) (lf 123709890928797) (lf 3522871))) (node (node (node (lf 900812294115631238) (lf 3252619) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906349229) (lf 7315496973) (lf 59930564976683)) (node (node (lf 12013756563) (lf 15436374118) (lf 12013756563) (lf 12013756563)) (lf 12416622741) (lf 120410819158163) (lf 68727597867123)) (node (node (lf 981870491076804746) (lf 119860592590926) (lf 981870491076804746) (lf 981870491076804746)) (lf 103366643826842) (lf 15101272265) (lf 8657838145)) (node (lf 1876141) (lf 1745101) (lf 6376087631) (lf 3260741))) (node (node (node (lf 13624369291) (lf 3539327) (lf 13624369291) (lf 13624369291)) (lf 106114751783057) (lf 43435743043599) (lf 13429720636300764741676)) (node (node (lf 5838921751) (lf 15033811040) (lf 5838921751) (lf 5838921751)) (lf 101717107957911) (lf 5973385237) (lf 139104933028021)) (node (node (lf 8117288054694580748428) (lf 126458467762266) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723839311901) (lf 120960977617050) (lf 3244303)) (node (lf 8486322021408760414342) (lf 127008023109831) (lf 123709890961569) (lf 3277139))) (node (node (node (lf 5301723147) (lf 138548129792016) (lf 5301723147) (lf 5301723147)) (lf 63225878470707) (lf 123709085573325) (lf 1925351)) (node (node (lf 14563860617) (lf 12214640694) (lf 14563860617) (lf 14563860617)) (lf 11511308765289750364200) (lf 12617996333166656897094) (lf 136904835801273)) (node (node (lf 4362346513) (lf 15705350250) (lf 4362346513) (lf 4362346513)) (lf 139100905971869) (lf 68725987057741) (lf 3260709)) (node (lf 12416524425) (lf 15638077641) (lf 958565) (lf 3490145))))) (node (node (node (node (node (lf 1204359) (lf 3342691) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 8560262142083443769480) (lf 1892455)) (node (node (lf 96216999387271) (lf 105563585773596) (lf 96216999387271) (lf 96216999387271)) (lf 102816619602099) (lf 123709085573265) (lf 1695919)) (node (node (lf 828750302433935496) (lf 136351656640566) (lf 828750302433935496) (lf 828750302433935496)) (lf 106115288719529) (lf 118761685926086) (lf 1121530463204868280)) (node (node (lf 53330676293661) (lf 16644874360) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808193998979228) (lf 105181121531399715324264476) (lf 3309863))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (lf 3288702989) (lf 1053962173398221003) (lf 136905372803303)) (node (node (lf 3422740499) (lf 12885426211) (lf 3422740499) (lf 3422740499)) (lf 4094074931) (lf 63228026216531) (lf 1666395641519685682)) (node (node (lf 6107389979) (lf 119859653066816) (lf 6107389979) (lf 6107389979)) (lf 32439015923739) (lf 14564384981) (lf 139104597278908)) (node (lf 1368227) (lf 106115221553312) (lf 139103053652125) (lf 3506491))) (node (node (node (lf 5033287691) (lf 3219847) (lf 5033287691) (lf 5033287691)) (lf 11745452199) (lf 14832771277) (lf 1630361895557480490)) (node (node (lf 10537312403) (lf 16643981347) (lf 10537312403) (lf 10537312403)) (lf 9002857885867424759956) (lf 133605361344659) (lf 68727597867093)) (node (node (lf 85837127663781805736280084) (lf 128656685744206) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026797) (lf 51133398278219) (lf 3260675)) (node (lf 56628540137479) (lf 47834058006599) (lf 1843297) (lf 3424585))) (node (node (node (lf 95118293049483) (lf 102264245534736) (lf 95118293049483) (lf 95118293049483)) (lf 132503030833297) (lf 14027448523) (lf 139104396091597)) (node (node (lf 14429642887) (lf 1966254) (lf 14429642887) (lf 14429642887)) (lf 101167352135830) (lf 16443416787) (lf 2039929)) (node (node (lf 2214813711) (lf 138553095848026) (lf 2214813711) (lf 2214813711)) (lf 139101174472891) (lf 53332555817045) (lf 3391773)) (node (lf 7046766631) (lf 5436416071) (lf 123709555343520) (lf 3490135)))) (node (node (node (node (lf 1335443) (lf 3211625) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 58829979639883) (lf 1612345848116068390)) (node (node (lf 44533509398543) (lf 15369207836) (lf 44533509398543) (lf 44533509398543)) (lf 133603213615283) (lf 132506252353737) (lf 16175145169)) (node (node (lf 972878685320429704) (lf 117660227125306) (lf 972878685320429704) (lf 972878685320429704)) (lf 136901614297257) (lf 118761685827734) (lf 68727329366109)) (node (node (lf 15100813469) (lf 16108011622) (lf 15100813469) (lf 15100813469)) (lf 11806492703664571351088) (lf 123709890977949) (lf 3211569))) (node (node (node (lf 9731907719) (lf 3473779) (lf 9731907719) (lf 9731907719)) (lf 11879686315) (lf 5436448843) (lf 136905372803241)) (node (node (lf 5570453523) (lf 14362632278) (lf 5570453523) (lf 5570453523)) (lf 7852204085) (lf 102157552558725185994768402) (lf 133605898215603)) (node (node (lf 120407060603027) (lf 126456722931776) (lf 120407060603027) (lf 120407060603027)) (lf 1414162721943142426) (lf 136903762043081) (lf 1056863)) (node (lf 10773348927599370633250) (lf 680003) (lf 9298167940976811278492) (lf 3375425))) (node (node (node (lf 10403029131) (lf 3539325) (lf 10403029131) (lf 10403029131)) (lf 35737416605713) (lf 14832738445) (lf 130307900137643)) (node (node (lf 954862087519248530) (lf 12215238710) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772698647) (lf 1089990970819895442) (lf 139104933028083)) (node (node (lf 86322065875085) (lf 119861129461846) (lf 86322065875085) (lf 86322065875085)) (lf 33539064438813) (lf 12765570287955625000986) (lf 3350935)) (node (lf 100616656707719) (lf 47834057990151) (lf 53332287299617) (lf 3408207))) (node (node (node (lf 112711552868493) (lf 123154966773776) (lf 112711552868493) (lf 112711552868493)) (lf 132504104607889) (lf 53331750412365) (lf 9298240007368016167116)) (node (node (lf 963870385950048390) (lf 102266795671606) (lf 963870385950048390) (lf 963870385950048390)) (lf 1515577) (lf 14564368533) (lf 13872528070710125199448)) (node (node (lf 1288081172622163982) (lf 128657893703776) (lf 1288081172622163982) (lf 1288081172622163982)) (lf 139100906021037) (lf 68725718605909) (lf 3440927)) (node (lf 11879653543) (lf 7047094345) (lf 106994141352965631956762658) (lf 3473755)))) (node (node (node (node (lf 1543626759) (lf 3391851) (lf 1543626759) (lf 1543626759)) (lf 129205167055019) (lf 99740291179273090748661770) (lf 15504007367)) (node (node (lf 6493974569610265067656) (lf 136349911810076) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133602945163411) (lf 8855446076609906966728) (lf 132507057856689)) (node (node (lf 1946378251) (lf 15369453626) (lf 1946378251) (lf 1946378251)) (lf 16711622837) (lf 66526426882133) (lf 14020102025498824769596)) (node (node (lf 12953329809) (lf 16108044394) (lf 12953329809) (lf 12953329809)) (lf 106115557171377) (lf 121510733389981) (lf 3326259))) (node (node (node (lf 13490069641) (lf 3277173) (lf 13490069641) (lf 13490069641)) (lf 11879686285) (lf 7315529805) (lf 9150634525732254580904)) (node (node (lf 10403111059) (lf 15033720928) (lf 10403111059) (lf 10403111059)) (lf 12148170901) (lf 133605092925651) (lf 1099011914909499570)) (node (node (lf 120409073868947) (lf 136352327729216) (lf 120409073868947) (lf 120409073868947)) (lf 102816351084699) (lf 15101272277) (lf 8658067521)) (node (lf 1482921) (lf 1679561) (lf 6510338127) (lf 3178821))) (node (node (node (lf 11476787339) (lf 3441023) (lf 11476787339) (lf 11476787339)) (lf 97318524526737) (lf 44535523139655) (lf 68726792478797)) (node (node (lf 47832446984211) (lf 13825851470) (lf 47832446984211) (lf 47832446984211)) (lf 1396146674501730326) (lf 7852433491) (lf 139104664576181)) (node (node (lf 121506572181645) (lf 123159932829786) (lf 121506572181645) (lf 121506572181645)) (lf 68723839311925) (lf 121510733439131) (lf 3547567)) (node (lf 127005875298439) (lf 118211393167559) (lf 106390194929471084095471648) (lf 3539279))) (node (node (node (lf 1140973579) (lf 128652524994576) (lf 1140973579) (lf 1140973579)) (lf 63225610018867) (lf 53331750395921) (lf 1974503)) (node (node (lf 12416458903) (lf 117659958689846) (lf 12416458903) (lf 12416458903)) (lf 66524279136297) (lf 9003002018649834406036) (lf 136905641238745)) (node (node (lf 2214830097) (lf 15435874405) (lf 2214830097) (lf 2214830097)) (lf 106115557073053) (lf 68725718605853) (lf 3178789)) (node (lf 12416589993) (lf 15638012103) (lf 827491) (lf 3244381)))) (node (node (node (node (lf 4765048839) (lf 3244397) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 129207314784459) (lf 66527500755017)) (node (node (lf 7674638256168252850312) (lf 12214255651) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8929043885775664726162) (lf 1728595) (lf 64329148555347)) (node (node (lf 3959644179) (lf 136351925076026) (lf 3959644179) (lf 3959644179)) (lf 16711622825) (lf 66526963769429) (lf 139104664395965)) (node (node (lf 319523) (lf 16644964472) (lf 319523) (lf 319523)) (lf 869298094524989600) (lf 139103322218701) (lf 3211577))) (node (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (lf 15906218125) (lf 14027432139) (lf 58830516477995)) (node (node (lf 14161240211) (lf 15704342563) (lf 14161240211) (lf 14161240211)) (lf 16443187381) (lf 133604958691475) (lf 66528306159701)) (node (node (lf 981886983818403986) (lf 123159127523406) (lf 981886983818403986) (lf 981886983818403986)) (lf 103366643761306) (lf 16711950553) (lf 3162371)) (node (lf 1876149) (lf 1876173) (lf 778331) (lf 3293509))) (node (node (node (lf 13624500363) (lf 85771570872336) (lf 13624500363) (lf 13624500363)) (lf 132504104607919) (lf 12322848423588720623686) (lf 13429788191944442740780)) (node (node (lf 10256777044238822162438) (lf 1425509) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 101717107859607) (lf 7852499029) (lf 9298276040563618513076)) (node (node (lf 8117414157133615939732) (lf 128657491050586) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 95509714830349899516968988) (lf 120960977551514) (lf 3227925)) (node (lf 1384489) (lf 118211393151111) (lf 123709890896033) (lf 3342675))) (node (node (node (lf 5301723143) (lf 10940022812) (lf 5301723143) (lf 5301723143)) (lf 63225610002451) (lf 114912858316945) (lf 1925327)) (node (node (lf 14564139159) (lf 15369420854) (lf 14564139159) (lf 14564139159)) (lf 11511308769138242388008) (lf 12617996333166656897046) (lf 136905574121688)) (node (node (lf 6509830161) (lf 1966181) (lf 6509830161) (lf 6509830161)) (lf 139100905906333) (lf 53332555702301) (lf 3309861)) (node (lf 15637881001) (lf 14027399305) (lf 1876195) (lf 3514795))))) (node (node (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (lf 58827831861259) (lf 1663051) (lf 57731273482311)) (node (node (lf 927820697673220230) (lf 113260167282716) (lf 927820697673220230) (lf 927820697673220230)) (lf 100617462112403) (lf 132506252353741) (lf 1080992568866095278)) (node (node (lf 972865490509791368) (lf 138550679928886) (lf 972865490509791368) (lf 972865490509791368)) (lf 12953526455) (lf 972895731106496662) (lf 2072701)) (node (node (lf 53330676293649) (lf 16912449637) (lf 53330676293649) (lf 53330676293649)) (lf 1581121) (lf 123709890978005) (lf 3162411))) (node (node (node (lf 11208417415) (lf 3359091) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 1053955576194228362) (lf 136904835915977)) (node (node (lf 5570224147) (lf 12886237248) (lf 5570224147) (lf 5570224147)) (lf 7852171315) (lf 50033618214931) (lf 1666395090623021106)) (node (node (lf 50031738707987) (lf 123158187999296) (lf 50031738707987) (lf 50031738707987)) (lf 1414163272303001642) (lf 123709622509769) (lf 139104060407996)) (node (lf 1400995) (lf 869298094524989600) (lf 9298167940976811344076) (lf 3522875))) (node (node (node (lf 2885902347) (lf 3375485) (lf 2885902347) (lf 2885902347)) (lf 11745419407) (lf 15906513101) (lf 15906726091)) (node (node (lf 14295408787) (lf 16644333688) (lf 14295408787) (lf 14295408787)) (lf 1499191) (lf 1089990970954121427) (lf 112434528969722038816768052)) (node (node (lf 85837127663781805736280076) (lf 16107814990) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738222026781) (lf 51133398278171) (lf 3285391)) (node (lf 10846928731713944436742) (lf 56630151028807) (lf 53332555800657) (lf 3162443))) (node (node (node (lf 112710479093899) (lf 105562780467216) (lf 112710479093899) (lf 112710479093899)) (lf 106114751733905) (lf 14027448519) (lf 139104396091565)) (node (node (lf 14429905047) (lf 16241770610) (lf 14429905047) (lf 14429905047)) (lf 828762948696850582) (lf 14295916693) (lf 70926621122665)) (node (node (lf 2214780943) (lf 15033213024) (lf 2214780943) (lf 2214780943)) (lf 103916399665309) (lf 53332555817037) (lf 3490077)) (node (lf 3825606697) (lf 5973286983) (lf 1013430876934635680) (lf 3359067)))) (node (node (node (node (lf 89070240874630) (lf 3228009) (lf 89070240874630) (lf 89070240874630)) (lf 102815948431499) (lf 50033081278475) (lf 1612345298024710182)) (node (node (lf 79724190736521) (lf 126454307012636) (lf 79724190736521) (lf 79724190736521)) (lf 133602810945683) (lf 123709085524113) (lf 16175145137)) (node (node (lf 972878685320413320) (lf 119859250413626) (lf 972878685320413320) (lf 972878685320413320)) (lf 16711622839) (lf 118211594469526) (lf 68727329366077)) (node (node (lf 106113677893777) (lf 133056342933606) (lf 106113677893777) (lf 106113677893777)) (lf 11806492703664571351072) (lf 139103053766869) (lf 3162419))) (node (node (node (lf 11342520455) (lf 3506547) (lf 11342520455) (lf 11342520455)) (lf 12684992683) (lf 6241755211) (lf 132506789159081)) (node (node (lf 10134659219) (lf 14630469667) (lf 10134659219) (lf 10134659219)) (lf 7852236853) (lf 102158438002440724053245970) (lf 134156727894226)) (node (node (lf 102814874558603) (lf 128655746220096) (lf 102814874558603) (lf 102814874558603)) (lf 103916399648939) (lf 14564384969) (lf 25636634718)) (node (lf 1384611) (lf 811075) (lf 9298154428528259072156) (lf 3506497))) (node (node (node (lf 11476770955) (lf 3359103) (lf 11476770955) (lf 11476770955)) (lf 35737416572945) (lf 15906480269) (lf 15772442795)) (node (node (lf 1237015) (lf 12483674170) (lf 1237015) (lf 1237015)) (lf 30239992635415) (lf 1744981) (lf 136905641320661)) (node (node (lf 103914386186389) (lf 14362124374) (lf 103914386186389) (lf 103914386186389)) (lf 68723570860077) (lf 12765570287955624935450) (lf 3449251)) (node (lf 127005875314855) (lf 56630151012359) (lf 106390194929471084095537232) (lf 3440975))) (node (node (node (lf 112711552966797) (lf 9664503824) (lf 112711552966797) (lf 112711552966797)) (lf 8855234388183685070992) (lf 44535523155985) (lf 9298240007368016167084)) (node (node (lf 10134659209) (lf 105565330604086) (lf 10134659209) (lf 10134659209)) (lf 35737953558581) (lf 16443482325) (lf 13872528070710125199416)) (node (node (lf 1288081172622131214) (lf 16107962464) (lf 1288081172622131214) (lf 1288081172622131214)) (lf 139100906021021) (lf 51133398294557) (lf 3473695)) (node (lf 12416524455) (lf 99135754527527676485877768) (lf 106994141370980030466244642) (lf 3490139)))) (node (node (node (node (lf 2617368583) (lf 3457387) (lf 2617368583) (lf 2617368583)) (lf 129205167022219) (lf 99740291233316286277107722) (lf 15504007335)) (node (node (lf 7674566190327676371080) (lf 138548935098396) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 133603213598867) (lf 8855378520966094717072) (lf 132506789224625)) (node (node (lf 3959660571) (lf 126456320278586) (lf 3959660571) (lf 3959660571)) (lf 12953526441) (lf 53332287348809) (lf 14020102025498287898684)) (node (node (lf 15100813457) (lf 136355146301546) (lf 15100813457) (lf 15100813457)) (lf 106115557171361) (lf 139103053766813) (lf 3408183))) (node (node (node (lf 110512261177481) (lf 3309941) (lf 110512261177481) (lf 110512261177481)) (lf 15906250925) (lf 5436448781) (lf 1925227)) (node (node (lf 12013723795) (lf 1876131) (lf 12013723795) (lf 12013723795)) (lf 16443154611) (lf 118211795902611) (lf 133605831098546)) (node (node (lf 120409073868939) (lf 138551351017536) (lf 120409073868939) (lf 120409073868939)) (lf 846779546229620890) (lf 16711885013) (lf 8658034785)) (node (lf 1876137) (lf 1745097) (lf 794719) (lf 3195205))) (node (node (node (lf 13624270987) (lf 3473791) (lf 13624270987) (lf 13624270987)) (lf 106114751783081) (lf 44535523139599) (lf 68726792478765)) (node (node (lf 3691175943) (lf 14362722390) (lf 3691175943) (lf 3691175943)) (lf 1396146124410372118) (lf 6241853525) (lf 134706483601589)) (node (node (lf 121508719730837) (lf 14630559834) (lf 121508719730837) (lf 121508719730837)) (lf 35738221912093) (lf 120960977617098) (lf 3383707)) (node (lf 6715398561535624495238) (lf 127008023060679) (lf 106390194929471083827036192) (lf 3244369))) (node (node (node (lf 1140973575) (lf 16107307024) (lf 1140973575) (lf 1140973575)) (lf 63225878454323) (lf 53331750363153) (lf 1974479)) (node (node (lf 14563942551) (lf 119858981978166) (lf 14563942551) (lf 14563942551)) (lf 66524816023605) (lf 1761367) (lf 136905641238713)) (node (node (lf 4362346525) (lf 15436914790) (lf 4362346525) (lf 4362346525)) (lf 139101174472877) (lf 68725987057749) (lf 3195173)) (node (lf 11879653513) (lf 13490512009) (lf 860261) (lf 3318163)))) (node (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (lf 3288703019) (lf 120410282221707) (lf 66527500754985)) (node (node (lf 7674638256168252833928) (lf 12215148598) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8929061900174174208146) (lf 50033618231379) (lf 64329148424243)) (node (node (lf 6107127827) (lf 138550948364346) (lf 6107127827) (lf 6107127827)) (lf 1531963) (lf 66526963769417) (lf 139104127525053)) (node (node (lf 352291) (lf 16913399932) (lf 352291) (lf 352291)) (lf 106115490054320) (lf 123709890863261) (lf 3359035))) (node (node (node (lf 1006739467) (lf 3424633) (lf 1006739467) (lf 1006739467)) (lf 97318524510375) (lf 14832738507) (lf 1630362445917470794)) (node (node (lf 14161436819) (lf 15704809578) (lf 14161436819) (lf 14161436819)) (lf 12685058197) (lf 133605361377491) (lf 66528306159669)) (node (node (lf 981886983818403978) (lf 13825253454) (lf 981886983818403978) (lf 981886983818403978)) (lf 102816283967642) (lf 16711885001) (lf 3187075)) (node (lf 1026919682631073954) (lf 1876181) (lf 6376054863) (lf 3342661))) (node (node (node (lf 7453250302387237781643) (lf 10939924496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030849681) (lf 12322848423588720623630) (lf 139104396091627)) (node (node (lf 12282159251) (lf 1876142) (lf 12282159251) (lf 12282159251)) (lf 100617327796375) (lf 7852433429) (lf 9150688575524852891828)) (node (node (lf 8117414157133615939724) (lf 16107913306) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187765) (lf 990912328639266970) (lf 3211543)) (node (lf 3288670247) (lf 127008023044231) (lf 123709823844560) (lf 3408215))) (node (node (node (lf 9961593089371192508422) (lf 11678220316) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 63225878437907) (lf 123709085573321) (lf 1925295)) (node (node (lf 12416360585) (lf 126456051843126) (lf 12416360585) (lf 12416360585)) (lf 106115288719541) (lf 12617996333166656798742) (lf 136905574121656)) (node (node (lf 6510092321) (lf 1966309) (lf 6510092321) (lf 6510092321)) (lf 7084401006900703232156) (lf 68725987057693) (lf 3326245)) (node (lf 15637749897) (lf 15638143177) (lf 1908965) (lf 3539297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14224d1c4bf0a09 0xf024d2c2e50d56 0x21443b449a787f2 0x1eb24d4c7ad0ed3) (w 0x1d543d849ab90a2 0x26b6088833a8f63 0x244241fc841107d 0x14bc1e049af824a)) (q (w 0x26ce2db85d69363 0x49448b49b582fe 0x1da43fc49b792b6 0x1d5c427872e9373) (w 0x26ee428884e8eaf 0x175c4dec72f0ff2 0x1e7e428879e937f 0x6b43de87f70ef9))) (q (q (w 0x20224e1c3b31383 0x202630787518ea2 0x20f24e2c1ef05c9 0xbb417249bb9376) (w 0x272621e89a6938f 0x11f623e84810781 0x224a240c7550ee5 0x1cba4e5c95f0ad6)) (q (w 0x1d5442d49cd90b2 0x224a3b9c7730e5e 0x33c17249cf868e 0x274e072850c93a3) (w 0x5fc4eac12502d9 0x5fc0bd886c93af 0x6a414b800e93b3 0x1dd4421878e93b7)))) (q (q (q (w 0x1b8a3c7c1ad0502 0xfe428649dd857a 0xd044d649df87e2 0x27861588298935b) (w 0x1d724f1c79f0f59 0x27223acc7591076 0x156c2f085e309c2 0x20ec3dc475d8aba)) (q (w 0x16062c083b30fea 0x1aca4f2c5310e05 0xc440df49e78d9a 0x27ae1b7833a93d3) (w 0x412456c8ad001d 0x1ff43fd49ed8616 0x1f424f7c7af0ff7 0x27ce42b89f1904a))) (q (q (w 0x261418d853d0e09 0x1792382c5ff0c06 0x1ff43e949f5891a 0x1d3e3a787988fa7) (w 0x1f9a3ccc9b90ba9 0x27de3fc87e790a2 0x1dac3d0c84b0f41 0x242439d891093f3)) (q (w 0x27f639a897293f7 0x27fe4aa873b1249 0x211a458c8b1001d 0x232c0074a018fce) (w 0x229e453800e9407 0x3a45ac8b5001d 0x8cc1c148a39146 0xf02502c3a1074a))))) (q (q (q (q (w 0x16742cc8a0788fe 0x281a504c5e10bca 0x21543974a078b12 0x167423d85e290ab) (w 0x282429d85350782 0x16742cc83c09413 0x1c9c11b83a29417 0xc5c4f44a0d86ee)) (q (w 0x164c20c855c93d3 0x26c629289b08833 0x1804301837f0e45 0x4f2507c1bb037a) (w 0xf0209ec13f0012 0x22dc007413f88f6 0x9c419448b78782 0x180430187209423))) (q (q (w 0x1f8642087e09427 0x285e27f8a158eda 0x3a50cc74f0ed9 0x94c1d1489f913e) (w 0xbaa50ec3771437 0x164c1e04a1f83a6 0x23d428c89049443 0x212c42448f591f2)) (q (w 0x289618d810e9447 0x1c023a9c7530ee1 0x21143bb47718a62 0x6fa3cec1ad0f3a) (w 0x1d1c3c84a2784a6 0xeca3a3c77b0506 0x6a419c4a298f6a 0x180c3914a2b834e)))) (q (q (q (w 0x28ac4f48a2d8c02 0x262446581be93d3 0x26261bb83a29197 0x1d360d6874d0efd) (w 0xaae1d982ab1381 0x1c023bfc0b90ab5 0x95c51349c18d9a 0xe7c1168338944f)) (q (w 0x180c3584a2b86c2 0x6940d482ea945f 0x28ce12e839e9463 0x1f2a51ac6cd0d61) (w 0x1fa23e5c7f910a2 0x28e63ef8a379096 0x282c1e084870bbd 0x1c0438186d90c56))) (q (q (w 0x28f636686fc9477 0x118451fc9f10edd 0x1ccc39889709483 0x249c39b89349487) (w 0x1cec39c8970948b 0x7e40df4a45948a 0x8cc38087030582 0x292613183a2948f)) (q (w 0x292e0d281a905c5 0x1b9429e8705148e 0xc1c0cc83a1074a 0x13c40ab80cc8e0b) (w 0x170446b4157857e 0x90c15982e2857f 0x55a513ca4b144e 0x170c46a4157815e)))))) (q (q (q (q (q (w 0x263c252895a948f 0xd241a38896931f 0xe444d5884e9497 0x26ae1ad884f8e5e) (w 0x293643f835b11d5 0xbee4c1879d05f5 0x3a527c89b001d 0x22ac0074a319462)) (q (w 0x29462f5896c9157 0x1aba15ac2b50199 0x762529c5fd0c06 0x1ff442c41d9834a) (w 0x29563b9816e90b3 0x295e4b787371339 0x29661af82850671 0x296e2ff86030dfd))) (q (q (w 0x297646b851911d1 0x252415c8411055 0x209a027c04f00aa 0x10fc213405590a2) (w 0x1e5a413c55b0ac2 0x7f420247979096 0xe0e15c838290a3 0xcea52fc83d0de5)) (q (w 0xca2530c2b10572 0x1cf24f1c38f13c6 0x43ba8a639086 0x1af43784a65835a) (w 0x20a6425882894cf 0x2534c4010075 0x1a9239ec73f0e7a 0xbcc468473f8d76)))) (q (q (q (w 0x1d543d34a6b919a 0x1e9e1a489208eab 0x1c423cfc79f108d 0x170c49e4a6d8afe) (w 0x1ae43904a6f8b6e 0x1ae41a0872494e3 0x29d632f872094e7 0x155c2c7c58f1441)) (q (w 0x4d426085609443 0x29e62db88da94ef 0x29c6350865314e1 0x205a53dc5550679) (w 0xb0436f4817904a 0xca253ec7270e42 0x212c40a4a7f84f6 0x2a06182839e902b))) (q (q (w 0x1c9a541c755064d 0x210c3ec4a8589de 0x1822543c7b50fb3 0x210c3e34a898c36) (w 0x281e2c38a068f8f 0xf02545c4830bbd 0x143c28483d50a42 0x14241f983e0951b)) (q (w 0x12fc2b04a8f8a1e 0x201e42088069523 0xf024e2c9c503b1 0x16242ab4a938b12) (w 0x2a5e1a88884952b 0x2a66013802b0a1d 0xf0254dc4e90781 0x177a200c4eb0802))))) (q (q (q (q (w 0x149c1e04a9d88ca 0xf742874a9f8a42 0x10f41f883c09543 0xf02551c5df0a1a) (w 0x1e5c3f44aa58a72 0x2a9e13882ea8f2f 0x1b82554c43f0ab5 0x2aae37e8703057a)) (q (w 0x18fa556c5871525 0x1ae437e4a7194e2 0x7f43194aaf8c36 0x4fa558c6fd0e02) (w 0xae41d1413f88fe 0x298c3da4ab3874a 0x17c23dac3b30002 0x2992531c6830cfe))) (q (q (w 0x1b8a139c27304f2 0x56213cc71d0582 0x1782032c06506ea 0x3a55ac50909c6) (w 0x12341e041af835e 0x1bf43018aaa956f 0x2aee14982ea9573 0x2af62f284450bc1)) (q (w 0x182c176861b0dfd 0x16fc46b4abf85aa 0xa4c19f4ac191aa 0x2b161b0833c9587) (w 0x2b1e1d282330741 0x1782564c24b0d31 0x1c9a565c5e307f2 0x13ac3904acd8682)))) (q (q (q (w 0x121c34583c1159f 0x2b4e270855695a3 0x235256ac7550651 0x2b664728ad78cee) (w 0x2b6e46b85b911b1 0x17c256ec6310df9 0xdc1e045f18bfa 0x1cec49b4037836e)) (q (w 0xeec2d64adf8e66 0x12fc28445ab8b56 0x2b864d889d28b5b 0x156c571c4ef0d5d) (w 0x162c3924ae58972 0x1bf40fe870095cf 0x143c1f9850883fb 0x2bae39288ea95d3))) (q (q (w 0x270a3a3c7470359 0xbe426f843b0456 0x51c38a871705ee 0x1d8c423838f028a) (w 0x26e42e9422b8f5a 0x137e55485608877 0xb92554c2930d6d 0x212c3b54287850e)) (q (w 0xca44fc816c95db 0x66c24485e295df 0x1cbc4dd86f095e3 0x174a579c6bb1377) (w 0x28dc4294af5937a 0x2be6397854b15ef 0x2bee2d987330ad2 0x9ec2a6879705a5))))))) (q (q (q (q (q (q (w 0x103c3da4797894a 0x4641154afd8812 0x8ae39c817706b6 0x142257fc9f90655) (w 0x16c2134b018a52 0xe3a581c55b0aae 0x1b7a582c73506b6 0x125a583c2b70d56)) (q (w 0xedc2ef85e10322 0xc943534b098776 0x4940b54b0b8c8a 0x2c3e0c583a0961b) (w 0x2c34576caed0fd1 0x1ed2588c1250a9e 0xf02589c4a7093e 0x2a9258ac53b0a6a))) (q (q (w 0x121c55b4aa58a66 0x103408c854e956f 0x174c1c586f0962f 0xadc16083389633) (w 0x2c764dc85d69637 0x2c7e03c847302da 0x143a590c11702d5 0x15a42a743db87b6)) (q (w 0x1aec58c87149647 0x1ff44174b198a32 0x1ac2592c7ef0d42 0xcec4674b278526) (w 0x2cae50c82d29653 0x5aa58ecb1d02d5 0x17a50bc0db142e 0x11c42eb4b2d80c6)))) (q (q (q (w 0x2cc60f681d8965f 0x216639788590fc9 0x214c3974b3389fe 0x142e1f0850a966b) (w 0x21fa59bc57f15e9 0x15ac4758b3986de 0x15a45758b3b8ad2 0x2cf6067810895d7)) (q (w 0x2cfe0e6830b05d1 0x2baa5a0c56915e9 0xd8c5874aeb8ac6 0x212442588529687) (w 0x1efc1d948498e5e 0x2d1623585de8f7f 0x1f925a3c6930df9 0x36c59947e58ffa))) (q (q (w 0x2d260cb84969667 0x11725a5c1970bc9 0x1d5442d4b4d88d6 0x2d46397832d169f) (w 0x2d4e3ff87b11609 0x216c3cdc7b30f35 0x21fa3d9c72f05a6 0xa42844b5586a2)) (q (w 0xbb41d24b578a0a 0x2d6e0cc83a096b3 0xd041a88339119d 0x2d7e134839e96bb) (w 0x2d865ab83e10a09 0x177a5b1c5291561 0x9c0ec4b658a52 0x2ac25b3c2e305ca))))) (q (q (q (q (w 0x19cc4724b6989ca 0x2db606d816a96d7 0x2dbe22584470bbd 0x2dc625a85290782) (w 0x2da61e08aa516d1 0x1b243de87f7106d 0xc141714b738766 0x2dde05c82e496eb)) (q (w 0xeca5bcc30f1199 0x189437e47b98f72 0x2df60cc8a6a96f7 0x1c825bfc30905d1) (w 0x3840074b818d9a 0xb404b489b9136 0x2a5620e8a949707 0x1c0c0f9c1f30c65))) (q (q (w 0x2e1e35c8714970b 0x153a5c4c07910c1 0x1ef41d94b8b824a 0x2e362f486ae8f7b) (w 0x1abc35b82b70dc5 0x183c0f28622971f 0x14a45b04b918c12 0x2e5607085089727)) (q (w 0x1f2c2ea4b978a22 0x233a3e5c07908be 0x2ce609281191672 0x2342543ca870765) (w 0x9b44304b998722 0x2e6e0bf817d11a2 0x15823f7c7fd0fdd 0x2d3c3974b9d826e)))) (q (q (q (w 0x2e7e06d82d2969f 0x2d8227ac0cb09e9 0x2d4c2e94ba18a42 0x2d3e5a7832896a7) (w 0x1c825d1c0e714d5 0x236c3698ba58b32 0x2e9e398873711d6 0x15a45d4c72111d5)) (q (w 0x9c41934bab8ac6 0x1cbc57b854c975b 0x2ebe1b1833a95ef 0x11725d8ca0b0e41) (w 0x4642a64bb38796 0x1cbc429884b0fd2 0x214e03c8a548fd3 0x1fa24f9c9f30e5d))) (q (q (w 0x1fa62cf887f0ac6 0x11825dac07902d9 0x209428687d10786 0x1cbc52a8857019e) (w 0xcac46747d180f2 0x1e4520816c904b 0x2ede42c84fa9483 0xad25dcc3090e01)) (q (w 0x6ac2f840b38166 0xa7e0d4829e856b 0x1b7a0ebc1a503ad 0x180c37045f18c06) (w 0x17ce0d585f28dbf 0x86a14ec1a90539 0x69c10c421b834e 0x76e0d281da8433)))))) (q (q (q (q (q (w 0xa6a36ec6030db9 0x6a414c429b8352 0x1b8630189dc8533 0x19c2371c6030dc5) (w 0x17fc31946718c02 0x19b6300866c8c67 0x18d2337c6010cdd 0x6a44f046358bfe)) (q (w 0x1006301840093bb 0x2c1a4f0c1ab14c5 0x13bc13c4a638c06 0x82e0cf820a84f3) (w 0x1b22310c5f70c41 0x1cec4da46c98bf6 0xf4e1d483d2936b 0x105220bc3ab082d))) (q (q (w 0x17dc31144158756 0x1b2e2fd86ca8c47 0xa0a363c5fb0d8d 0x68414042838342) (w 0x71e0ce81c68503 0x196a32ec5f90cb9 0xeb4258465b8bf2 0x12b61d684ac8963)) (q (w 0x822257c3ad095d 0x6740e44209833e 0xf461d483d08393 0x17ba2f6c1a30bd9) (w 0x16f458645ef8346 0x2c360718b3e960f 0x275a591c5b31645 0x6843c749d78b6e)))) (q (q (q (w 0xbee46282fa8f1f 0x2bf2584c59b1611 0x17645684afd8756 0x2c7e2e18b1e95a3) (w 0x2c4a59fc5b31681 0x16dc58e4b13875a 0x29062e18a40963b 0x26aa51dca5b1475)) (q (w 0x1d2400049ab8e6a 0x1d2e3a580008e93 0x23a0c7410001 0x1d1400047438e86) (w 0x1d163ba81ac8003 0x6b23bac7770359 0x1dec0d647778ef2 0x6b63be81ac8ef3))) (q (q (w 0xeca3bdc7b70765 0x1f141f743b38f76 0x1df642d872e87df 0x1d92397c8570e5d) (w 0x21041f747659096 0x1d9e3fe876687df 0x1e1a3dbc8431001 0x21143a047879086)) (q (w 0x1dd642287748e83 0x203a3bdc8450ef5 0x20ec3a147bb9076 0x1dde41d87768e87) (w 0x1e0a3dcc83b0f71 0x208c00047839046 0x1de641187788003 0x1d221d9c8230765))))) (q (q (q (q (w 0x1fdc3de47498fee 0x1e563d587948f7b 0x3a3a5c7ab0e95 0x6ac00741a5834a) (w 0x69e0d3800e8357 0x3a0d4c1a9001d 0x22ec00741b18362 0x1f16461800e8f57)) (q (w 0x3a3fbc87d001d 0x22fc00747fd918e 0x3e42f800e9003 0x6fa003c007037d) (w 0x340df400b8016 0x6fe1d785ec801b 0x6fa1d7c3af0bdd 0x17d41d741bf8bea))) (q (q (w 0x17b62fe85f2875f 0x298a2f7c5fd13c1 0x180c13c45f389ca 0x203e1b289e884f3) (w 0x289a411c5c116d9 0x16f4588483b872a 0x210e2468ad09083 0x2cfa422c17d163d)) (q (w 0x1704599484b8e66 0x1e5e2dc879690af 0x1544280816908c5 0x1cbc51b87e113e2) (w 0x2eca42dcb3510aa 0x21f646a885f881a 0x2394397867713e2 0x236446b8adb1177)))) (q (q (q (w 0x1cc4470846b11c6 0x14142338b60917f 0x177c47588e9117e 0x13ac36986cf09de) (w 0x22fe5b582b50d5e 0x238a461c67711c9 0x12d446b8b6b1176 0x22ee47088df0782)) (q (w 0x231e5d3868b11c9 0x23a45b4868d0df9 0x177c23588bb118e 0x12d427084e515b6) (w 0x237c1e088bf09c6 0x120c43e48bb91b2 0xb6c4ee487d88d6 0x2c0c2758a9c917f))) (q (q (w 0x12e42c386af0aae 0xad446f83c11176 0xad435748bb96d6 0x1ac24f0cb6b118f) (w 0x1c0d449e9817e 0x27a42644a278016 0x2392531c6af13d3 0x2b462f18a9d890e)) (q (w 0x2af2588c5bd11b1 0x1fa42ef4b1f8a56 0x1fa624e85bd153a 0x101c206846911a9) (w 0x4940b6855100e6 0x2cfe1a3838e9667 0x2fc264852b0fd1 0xeec5b582b50d62)))))))) (q (q (q (q (q (q (q (w 0x1fa64f088d91176 0x167c2a6811b10fd 0xf0c59949e18ac6 0x14440b988d709f6) (w 0x2d0651b8b349667 0x2b5a57cc40d15f1 0x19945d84b6d8b76 0x237c39888eb11ca)) (q (w 0x2ece0cc88d0974f 0x2ec45ddc8eb0e6a 0x237c05f84c916e2 0x2e9c4748abd0776) (w 0x2dac15a86af0d62 0x27a25b8c8bb0fd2 0x2e9c4748b710a52 0xeec15a87e90d5e))) (q (q (w 0x177a3f4cb6b1176 0x2e3c2ce89e9953a 0x22ec15a83bb11be 0x11ec3434b7196d6) (w 0xe645cc4ba7890e 0x1bb430d86990496 0x1df43ab87b1107a 0xd0433b88d50b76)) (q (w 0x5cc47286650e4e 0x2e3c2ce8a9d0bc6 0x22ec1dd82b511be 0x144447486b916d6) (w 0x2dc646c87e916e2 0x2e6630e861f1385 0x2ec642385bd0ead 0x1bdc1cf4bbd91b2)))) (q (q (q (w 0x1c541ad8bb2977f 0x158c2cf887f177a 0x2dc436688eb0d72 0x2f0645d8abd0fd2) (w 0x16ec46b89f310bd 0x11ac23d88d516c2 0x23644708bc10bbe 0x14f45b588bb11c6)) (q (w 0x2d5438a4b7196e2 0x8625aac5630b3e 0xce40dc8bc180b2 0x282c13c86e30676) (w 0x2f1602c813a9787 0x8bc10c4bc78676 0x2f45e4c33f0676 0x1d5c3d64bcb8012))) (q (q (w 0x2f0e46f8bc2979b 0x2f0c4678bb116a9 0xeec46f8a0b11d6 0x1aac35c8b6b11b2) (w 0x2e9e5d385de9763 0x1fa45b88b6b1762 0x26b42a64bb19176 0x2cd44238a370e2a)) (q (w 0x23ac24e88d90eae 0x2f3e46c85bd0ac6 0x211c3f385bd13c1 0x23645e788cf16aa) (w 0x1b345d388eb093a 0x1ae45b588bb1762 0x27863f48b710d56 0x1aac1dd8b6b1785))))) (q (q (q (q (w 0xbb41728b7c974f 0x140c3ab883d0de2 0x2f2c46a84c90b76 0x239428888d90cee) (w 0x1aac1dd8ba70bc6 0x27844748a9d16e2 0x22ec5b587e90d72 0x23ac5de8b54974f)) (q (w 0xb925aac8df1416 0x2ccc1768b7d0a06 0x28dc3a987e50de2 0x1d5c59a89cd107a) (w 0x2db44748511093a 0x233c5aa85e311ca 0x236445d8a9d174e 0x1aac35c8b6b11c6))) (q (q (w 0x14f44f087e916e2 0x1e457749e193c2 0xd9446a88cf024a 0x5cc13886770682) (w 0x178c35b872710c2 0x16743328af1090e 0x1ce447588d111ca 0x22ec15a88e90e62)) (q (w 0x2af2577c72d16d6 0x9a45134b338332 0x1be42ed8699158e 0x237c2258b330dea) (w 0x6642f14b55890e 0x1adc14b8b5516db 0x121c3688b6b056a 0x176c5024b559176)))) (q (q (q (w 0x23442cf8b330df2 0x2d545b688eb0e6a 0x1cd447288d1090e 0x2bbc36886cd11d6) (w 0x2bb40b64aef9176 0x103403c855116ab 0xd9446a88cf024a 0x1c9c0b988610cee)) (q (w 0x199424385e315e2 0x23ac46888e50b3a 0x1cb447487310e72 0x1e4e3a487928e5b) (w 0x132456382690019 0x14a437c85db0d32 0x237c2258b330dea 0x121c5b684870776))) (q (q (w 0x23ac39a88e511a2 0x127439686d10d9a 0x238c3f489e115de 0x1cb646c88bb16d6) (w 0x1c9c19881490271 0x1adc05d88df171e 0x10f42f185df0a7a 0x137c2ab841f0882)) (q (w 0x5262c483bb056a 0x13ec47283cb15ad 0x27343f289e90a22 0x12fc46b849d0b12) (w 0x22ec396814911c2 0x52425f82bf16d6 0x5263968b6b1176 0x2344472848716d9)))))) (q (q (q (q (q (w 0x1cb42c488e90e72 0x177a0a4c1491176 0x16240a48a9d0a7a 0x208a0a4c8bb0e5a) (w 0x138c571472d8232 0x1ac427286b68fd3 0x278651f816c9177 0x1e408c89e988c6)) (q (w 0x66c0c9886110fe 0x1fbc58b4ad782e6 0x19d44724ae3939a 0x2cce11d867095df) (w 0x2dc65d28b6d8e4a 0x5bc06c80d30e95 0xf341e287b4974b 0x2ec61ba83a2974f))) (q (q (w 0x11ac2498b8908bd 0x2f0e2ba8b16977b 0x13225e5c5e90c7d 0x27cc22f4bcf8172) (w 0x2f460c885e293e7 0xe4a5e9c59f0912 0x1d2c3ee4bd5979a 0x340038a4e97af)) (q (w 0xc441318bd98016 0x237c1d083a3062e 0x2f7624e86b297b7 0x117a5efc77302d5) (w 0x5cc59c807913c2 0x2f860f8803a93c3 0x1c9a4e3c271138d 0x10f42ab4be386ca)))) (q (q (q (w 0x2f962c48b65097e 0x143a5f3c4c30a1d 0x2bbc0a44be987be 0x2fae51187148293) (w 0x1f3e350882b0f9d 0x19cc47185eb10fa 0x239c5b088d7094a 0x23542dd88e10292)) (q (w 0x12ac57e4bed8906 0x16ec2a6854f17df 0x138c2748bec97e3 0x23ac0a488e70d76) (w 0x236447488e50b32 0x2fb646f83c10b0e 0x235c339887d11c5 0x23542dd88e116c2))) (q (q (w 0x1ec41c74bf38906 0x2806500854c97eb 0xf0427481990bc9 0x238a5fbcbed11be) (w 0x1a842f58bf98ce6 0x2a345d1838e97f7 0x2fec25288d716c2 0x213442387b100aa)) (q (w 0x2fdc4688a4d0e2a 0x52447386bb09c6 0x166c2f2817311c2 0x161c46c859911d6) (w 0x13a447488e50ac6 0x2bbc5f688df0782 0x152c3f7880a80ab 0x202e20683cb0c12))))) (q (q (q (q (w 0x19dc47188d50bd6 0x2e4a546c4a50ce6 0x2a3446b8bed8cee 0x52447386fd0c36) (w 0x161c46c84e30ac6 0x13a44728b7b11c2 0x15446f83c109de 0xc4c18c8bd8951b)) (q (w 0x2f341c74bf791be 0x2a345f68ada97f7 0x13a402a88e516f6 0xf042c384ef09c6) (w 0x280438a405591be 0x2a364f884629403 0x57234fc69f0e29 0x464392887f09e6))) (q (q (w 0x13ea56dc1111672 0x36422d8afd0a36 0x1d4c5ef816d01a6 0x28dc2a889cd0fca) (w 0xdbc3924bed966a 0xbb45d1810897fb 0x300602a85e097ff 0x2742601c0cf0a19)) (q (w 0xf1457e49d184e2 0x1ae43504c05879a 0x302641486a0980f 0x21f42f586bb0f9d) (w 0x210c47188e111d6 0x237c2f186730cea 0x52447388d7094a 0x237c1e08c010a42)))) (q (q (q (w 0x1f3e47288e900aa 0x63443f811917d9 0x21f60b9889911ba 0xf2c605c67511c1) (w 0x21f2607c4fb181b 0x21f654588d5094a 0x1a8441689f11779 0x139439088eb0d76)) (q (w 0x2d8420685eb093a 0x19d434588e311c2 0x23540a488e70ce6 0x5b2416c5df1516) (w 0x21fc03c81190ee6 0x304e33a8b609823 0x30460b981931821 0x133c43e882d11ad))) (q (q (w 0x239c02a88df0782 0x205c3f1482d8292 0xf2c2f584fb0c7e 0x20b23f1c4a5081a) (w 0xf0447287cf0a6a 0x23823e7c8e911be 0x2d4527482d8cf6 0x16c43ec50916ae)) (q (w 0x12cc60ac5570ab6 0x23340718106982f 0x233c527827b005a 0x2c0a60cc1330262) (w 0x1dcc5da4c1b8ce6 0x2ef23b9c11102e6 0x101c46a89cd0fa6 0x2a2c46a87730aba))))))) (q (q (q (q (q (q (w 0x177c24988610bc2 0x1f3c46c88e500aa 0x239433b8c1a8ee7 0x1f3c46c877309c2) (w 0x1dce02a88df0782 0x155c2328c171581 0xafa3e7c5df1622 0x1f3e58887cf0966)) (q (w 0x1dcc3e78521057d 0xafe02a88df0782 0x218443f81171769 0x1dce0b9819b0326) (w 0x1f3e13183610745 0xf0415f85331801 0x12946044bbd91be 0x2e4c5f988d70f9a))) (q (q (w 0x1bf42f586b909ca 0x125c33a868d11c2 0x14cc0a488e70bbe 0x23923e6c8df0782) (w 0x2da42ab4bf39516 0x2d22232c68108ca 0x1542ef8bbd0ce6 0xafc46f83c10a66)) (q (w 0x1fbc5e1887e8d03 0x1543e689cd0322 0x1f3646a8bbd057e 0x1c843928b471665) (w 0x177c3e688eb0db2 0xf0415f853300aa 0x236434088e311be 0xafc299805517e6)))) (q (q (q (w 0x1c823e6c8df0782 0x1a344724b4996da 0x14cc37e80550bbe 0x139446f83c1057e) (w 0x1543e686811606 0x2de2340c8df0782 0x11942ef4b699046 0x11961e085331516)) (q (w 0x1a02545c6d90e41 0x237c02a87cd08ca 0x101c2ab4681857e 0x2db608888228f9b) (w 0x1c025dec49d0a11 0xd244274bf38d72 0x16ec60b88d89803 0xf0429988d51582))) (q (q (w 0x2c4446f846511be 0x15602a82bf0d02 0xafe08c85750a99 0x119635c86bb1751) (w 0x2cd44718a37162d 0x21fc47286818ce6 0x235402a85630b3e 0x2a7402a4ac191b2)) (q (w 0x28dc2b7854c953b 0x15be08c8b3517da 0x177a588c2c10be1 0x152a54ecac1153a) (w 0x9c45ae4ac1964a 0x191435187150406 0x1f9c40b882b108e 0x103458b87ed0fd6))))) (q (q (q (q (w 0x19cc47088e30bd6 0x167c43f88e50cea 0x239c35d88d50ac6 0x15446c8ad111d2) (w 0x111c53e47e78292 0x1f9c475859d0bc6 0x1541dd814911be 0x2b46012850e8fcf)) (q (w 0x2c463908b110e4d 0x2c04d81f7012d 0x1b541be842900ae 0x1ac390872708a2) (w 0x217c235847310c2 0x15ac43f867511c2 0x236446a88df0ac6 0x1a62214c66511c6))) (q (q (w 0x2bd42358b259736 0x1f4c33284290b9e 0x13ea214c9cd0ff6 0x12743de81bf0792) (w 0x1d1435781ad0f6e 0x234410285e905ee 0x233c1bc86430c7e 0x2bac392887f0ca6)) (q (w 0x158c2b3856b1756 0x239c44c88d311ba 0xad4302862096bb 0x12743bd86af101a) (w 0x173c2a583ed08da 0xf0426786d316ba 0x1bb430d81eb0852 0x20fc51b88150ff6)))) (q (q (q (w 0x2cd44e689bb0fc2 0x237c471840d10aa 0x236446a88d311ba 0x235c474867311ce) (w 0x13ec0938ba68853 0x1abc138849d0652 0xf0410385e91176 0x233c1a086430c7e)) (q (w 0x2bac39286530cca 0x158c2b384dd1756 0x226446988dd11be 0x1972575c40d0d72) (w 0x19145aec63f0446 0x1ee42f4881d1753 0x127c238846d0d5e 0x2bac2a585cf093a))) (q (q (w 0x1f8451b88150ff6 0x215459a89cd0eaa 0x234c46e840d0efa 0x10a45fc86b911d6) (w 0x23ac46c88d511ae 0x2694535442991ce 0x2eac39383791746 0x21fc2b182ed0cca)) (q (w 0x194c5e549a58ad6 0x1b4c25a8bab0d5e 0x2bae46f89a50782 0x1a641368ba30a11) (w 0x17a436986ae9797 0x194c332863f0782 0x11ac23988611796 0x2bac2a585cf093a)))))) (q (q (q (q (q (w 0x20543fd86ed0c36 0x27344dd883f146e 0x103446f8855166a 0x2f6646f8bd895d7) (w 0x239a5f6ca87095d 0x2bae4748bf915d6 0xf0425a8675118d 0x158c5d58a750cca)) (q (w 0x10342a548c791be 0x28dc5b088e3093a 0x19d453acb350ce6 0x1ae446a88c7183b) (w 0x2354472842915d6 0x231e47388eb11b2 0x2bae2b18b3b0e4d 0x154402380a30e95))) (q (q (w 0x159c3df840d0c86 0x13f42a583c5079a 0x1f8451b881509f6 0x133c2068855166a) (w 0x199432f83c111c6 0x234c46e88df0ca6 0x2cf427e40a39132 0x21544dd87e105da)) (q (w 0x2eac588846509e6 0x1294051869b0ac6 0x28e46d88d511d2 0x13ec2a584550b9d) (w 0x27343f08a370ff6 0x28c59dc855166a 0x236c46b84a511ca 0x641e940a391aa)))) (q (q (q (w 0x26ec1bc8bfe87a7 0x2c44232872709e6 0x1f43da44659756 0x18fc2f58c0a967b) (w 0x119260fc40d0ca6 0x21fc2b188e90d36 0x307c47144658ad6 0x20542328c218cbe)) (q (w 0x235446d88e5166a 0x7ac31040a38146 0x17ac34e89bb0dda 0x20745d48855107e) (w 0x128c3bd87b9101a 0x2cd440a840d15f2 0x11c42368bf908cb 0x23744e687fb0b9e))) (q (q (w 0x23a4472862191a6 0x23ac46a88db0146 0x10342f5863e8147 0x1a76329865f11c6) (w 0x236446d80a3118d 0x20361c788d08147 0x13cc1a0837917fe 0x23a45d58b110e4e)) (q (w 0x231e2b5887f0ac6 0x117c22e85eb07a5 0x197c471840d0c7e 0x1f4c463865311ca) (w 0x2cd44e687b1102a 0x1dec3e0869b0efa 0x23742b385c90b8e 0x146428f8a5d11a6))))) (q (q (q (q (w 0xf025d4c8e90a3a 0x1c9c5ffc5a30b4a 0x21fc46883791847 0x309646f817902fe) (w 0x2c5c56d85a310fd 0x235460e88e495b7 0xe9418b8bd8983b 0x308c43f4c2786e6)) (q (w 0x153c46f81191672 0x23545d48c1c9673 0x17525d4ca5d11b2 0x1fec2a7845f02ca) (w 0x2cd44e68a370fa6 0x103459c4c1d881a 0x153a59cc67b11c6 0x18fc40c87ef15b6))) (q (q (w 0x1b4c25a86af0bd2 0x199447183c1081a 0x17a646f865316d6 0x2cd451b8b3914e9) (w 0x236447288d50bd2 0x23ac5d488e714ba 0x1b4c25a84f48bd3 0xd044d2838e89eb)) (q (w 0x1994393837911a2 0x2f342b5887f0ac6 0x21fc47284f50782 0x17a42b185c90ad6) (w 0x28c52e8ba911ce 0x236447488db11be 0x1d3441040a391d6 0x2cd440a8c1e8bd3)))) (q (q (q (w 0x2b3a40cc65f11c6 0x188446d49a589d2 0x18fa310c51111d2 0x103459a8815171a) (w 0x238c1e086d309c2 0x237c3298b6b0cca 0x2b6e6128af4959f 0x2b6a59cc26517b1)) (q (w 0x18844738acf0a22 0x239447588d511b6 0x2c42310c8d90146 0x1a6c40c8acf934a) (w 0x10a446f89b09033 0x10a647585110cca 0x6b417282051759 0x2e8c376861d0f7a))) (q (q (w 0x20fc1768a6b05ee 0x1df442a89bb0eaa 0x23440ee88e111c6 0xde45ec86750ce6) (w 0x1b542a0834106fa 0x269439388cf0d72 0x239c2148aeb1756 0x15942b5887f1032)) (q (w 0x239431085630ace 0x234c46e80a30a22 0x235447488db1132 0x1542051c8eb11b2) (w 0x1f041e944299616 0x171c3bd845f08ba 0x11b423243d38a3e 0x1412232c5cf08e2))))))))) (q (q (q (q (q (q (q (q (w 0x2e42664621893a 0x23423e0c50d0a0a 0x196a40cc17f17b6 0x8a638887150452) (w 0x196a535cb6b11c5 0x1f43a5465b903a 0x14141e1812308c6 0x153c3e9889911a6)) (q (w 0x12744e687ef081a 0x11b43df8af90956 0x147c28e8a6b183a 0x234c46e851114ba) (w 0x195c0d64adb91d2 0x1c4438a82a903d6 0x1aec57987bd0dda 0x238c57c84650946))) (q (q (w 0x173c238846d0ce6 0x1fec41f8a2315b6 0x23744e68855166a 0x2394474889911a6) (w 0x238c20683d288cb 0x234c46e865f0d3a 0x15a447585650ace 0x1e44eb469d8a32)) (q (w 0x62c467886111a2 0x23ac4638aeb0312 0x14442b5887f0ad2 0x205434e85c914ba) (w 0x2cd43a987d30f62 0x23a434d89cd0efa 0x23aa34ec8e508ca 0x13945b048c79842)))) (q (q (q (w 0x29f439083b7134a 0x114c46f88c70cea 0x303a463c8eb0d36 0x205446388d7094a) (w 0x158c4e68b350fca 0x1a7447284650ad2 0x47c3ed84ae88cb 0x28dc236854f0766)) (q (w 0x103457c8b35183a 0x147c5fc88d311ba 0x23a4232851d0a32 0xe4c468469d91ca) (w 0x274a463c24b04da 0x59423149d387be 0x1bb433a88e10c0e 0x11c42368bed09aa))) (q (q (w 0x153c31f85cf0156 0x28dc40a87d30ff6 0x2cd44e68af5107e 0x238c2068af910aa) (w 0x234c46e86530ce6 0x5fc4684a7d89ee 0x186c34c826d15b7 0x2fb443084d50dda)) (q (w 0x11ac238846d08e6 0x1fec2a785cf0156 0x273457a883f146e 0x103457c8855166a) (w 0x13dc53e8b6b11c6 0x119447488d311ba 0x118a53ec8e50d3a 0x2c2e1e684ff002a))))) (q (q (q (q (w 0x118c32283cb037d 0x1cf40208047171b 0x1ef451488031616 0x153c2e7847108da) (w 0x28dc40a87d30ff6 0x215459a89cd0fc2 0x127c33988e3081a 0x29f446b8b3b094e)) (q (w 0x119444c88d311ba 0x2f7a34ec8e50d3a 0x154253ec547014e 0x10c3a58a7d023e) (w 0xf4c22e845f079e 0x28dc40a87d30c86 0x238c2068b35139a 0x226432988e50cbe))) (q (q (w 0x172428c856911d6 0x237428f87bf0b8e 0x29f62b2856711a6 0xcac19381270501) (w 0xbdc17981ad043e 0x1ec43aa838f0722 0x23445ec81dd0efa 0xdf41bc837b119e)) (q (w 0x29f43938aeb0682 0x15ac43f85631132 0x11942e4856911d6 0x147c1d987910f7a) (w 0x159c46988dd11d2 0x1b22093c69d0aca 0x1aba0eec6f3055a 0x1bb253ec6d3096a)))) (q (q (q (w 0xde440641dd83ba 0x1ae43648725055e 0x1df43d888eb1376 0x62401a810c8d93) (w 0x20361768ba30a5e 0x63c1368379074d 0x218436482ed101a 0x181c22e84730b96)) (q (w 0xf8c1d9883503ba 0x103431f8a7d0782 0x197c33288e3056a 0x234c46e88df0ca6) (w 0x15942b3856311ce 0x15a4475856b10fe 0x2cd440a8855107e 0x1b2647089cd0fa6))) (q (q (w 0x61c051880d10c1 0x23442e288e902e6 0xe442358ac88147 0x1bb430d80a30bae) (w 0xde435c88d11376 0x1b243938bab0682 0x27343d8883f0ff6 0x2394577877d10aa)) (q (w 0x158c2a188e908a6 0x15a4475856b10fe 0x28e09384650d3a 0x238a0c3cc0b11c9) (w 0x1196329865f0c86 0x1c9c57583411049 0x11c4589804308ca 0x151c585845d08c6)))))) (q (q (q (q (q (w 0x20543e984fb0a8a 0x2cd44e687550fc2 0x61c1e5877d10aa 0x237405188d711ca) (w 0x23ac2b385631132 0x28e093869d0ad2 0x1ac2093c0e70a19 0x199458144658daa)) (q (w 0x190e229865f0a8f 0x78c00982cd038d 0xfbc230860d0de6 0x1e0c1d984710c3a) (w 0x20fc40388d311ba 0xd6458788d08027 0xd0415487bd035a 0x1c4c17681eb0c3a))) (q (q (w 0x12c435d8af30dda 0x15ec43f80130fb6 0x194c32188eb0afe 0x236444c88d311ba) (w 0x2cd4511883f0ac6 0x134c24e89cd0fa6 0x1f8427d84ff014e 0x11720f1c3cb10aa)) (q (w 0x306a154c433085e 0x183a166cb110776 0x17ac1798b0b038e 0x155c47188d1080e) (w 0x1a64430867304da 0x1274474846b08e6 0x235c1e58a5d09f6 0x11400a874a87df)))) (q (q (q (w 0xfbc321c46108ba 0x297427f84fb014e 0x234c44c88d70796 0x18743bd87bf0f02) (w 0x2bcc37681eb0c36 0x1a6c16688eb0d76 0xaa400987db0962 0x127426980a703c6)) (q (w 0x20fc3e984fb09fe 0x21544e687e1100e 0x114c46988dd0796 0x158c05188d911d2) (w 0x6b2009ca5d11ae 0xe4c150835705f2 0x9ac4688bd90722 0x226446e824b04da))) (q (q (w 0x13fc05384b083c7 0x309c5ed42a189f6 0x60c468886104da 0x1f721f7c173030a) (w 0x13fc05384b10c86 0x1104213469d89f6 0x1c842728b108d93 0x4c60542cd859a)) (q (w 0x1dee54382a08027 0x21840f1c26503c5 0x1e0e0c783a28f03 0x160e3dc87f50b05) (w 0x23923fac49d0d5d 0x2b425640138026 0x21f2406c6a30d42 0x156c211841d1362))))) (q (q (q (q (w 0x293a412c8df0aae 0x155c2ae84c10262 0x2b261b8800a94fb 0xe425d1c0e50a1d) (w 0x6b41ac8713044e 0x9b41d24ba985ee 0x2ea4468818f175b 0x237423985cb10c2)) (q (w 0xbb42bf887f1132 0x117402284169753 0x181c2f58bcd88c2 0x1f243ec8ba9101a) (w 0x18743dc87bd1452 0x2bcc35d86ed0c3e 0x1df43d888d311ba 0x288c42a883f1056))) (q (q (w 0x15ec4e687d3166a 0x110c04b46078aee 0x7c0c489b11753 0x5ac03980cf0a1e) (w 0x237c23585cb02da 0x2e8a5fcc57f10fe 0x21845fc845d0786 0x4b4527887d108a)) (q (w 0x156c203811100b6 0x21fc2b184bf0aae 0x181c470487d8afe 0x239c27b88e90cea) (w 0x12044e687d310fa 0x28c46c80130efa 0x115c0b6460791ca 0x160c08883ef0bae)))) (q (q (q (w 0x1af4203840b0aba 0x23842f586a10c7e 0x12cc1e083e30cea 0x19944718b03093a) (w 0xb34329865f0cce 0x114c46988dd11be 0x1204009856311d2 0x205442a882b0efa)) (q (w 0x23ac4e687fb166a 0x1a6c05188d90c0e 0x78c34c46bd91ca 0x186c3398b030cca) (w 0x160c3de883703ba 0x23642b188d311ba 0x62404b41dd91d6 0x33c221850f003e))) (q (q (w 0x5b40b58b0300e6 0x21fc0968a4f0ce6 0x239443081dd0af2 0x11c423684730b96) (w 0x444474845308d6 0x158c2ad855700b6 0x77646c88e7097e 0x143c0f1c0e51135)) (q (w 0x16c0ee845d0786 0x12fc2ab855b080e 0x1f4c30386bd11ce 0x27343d88481107e) (w 0x4c2b1877d10aa 0x2fa20eec0a311b2 0x274c53e45cb81d6 0x237447083d3080e))))))) (q (q (q (q (q (q (w 0x144428e84f711a6 0x130452743d38ac6 0x107446f882515c2 0x39453e46078846) (w 0x2f341e1850d0c0e 0x171c1e985eb11c6 0x234c46e87b90f92 0x158c288851f0a3a)) (q (w 0x15fc43f857b11b2 0x273441587d3101a 0x1aec51487d910aa 0x13dc46988dd0af6) (w 0x5aa1e9c51d0a3e 0xf0c2864607819e 0x1ba430386090d7b 0x12742ae86a10222))) (q (q (w 0x199431f8b03080e 0x23a460b8b110ca6 0x238c2f5869b0a22 0x201c3be848111b2) (w 0x2cd440a88551056 0x23ac0c38b6b11ca 0x4c2b1845307a6 0x23a40ee85c90146)) (q (w 0x181e25f8c1487a7 0x144430383d311cd 0x23642b1801303ba 0x1eec40e40138146) (w 0x234413683a683bb 0x2c6417683d38682 0x1eee57986bb0e2a 0x1994581849d181d)))) (q (q (q (w 0x1eec47582cd0cbe 0x5cc2e7847310c2 0x1f8441f8a230ff6 0x215459a89cd15ea) (w 0x28c46c88e908a6 0x1a6c00988e511ae 0x9944c488d0903b 0x165c43f83ef030a)) (q (w 0x11cc43087bb11d6 0x288c3fd81730b9e 0x2cd44e68af5107e 0x2364474881d10aa) (w 0x4c47288d70146 0xbb41c583d28f77 0x2cd451189bb0e2a 0x1b143bd43d382e6))) (q (q (w 0x23740c383cb07a6 0x235c05188e911a6 0x1f8457a87bb11ca 0x2184236847110aa) (w 0x27343fd85cf08e6 0x1f3423146c58026 0x13ec27f849d02ce 0x1f8457a81870796)) (q (w 0x61e4e687d310aa 0x614468837717b5 0x61c2cb887f07de 0x2bd40b986c511d6) (w 0x28c46c88d711ca 0x19cc15a41878026 0x1abc3ddc6750d8b 0x1aec47384bf0f9b))))) (q (q (q (q (w 0xf4e57a83d30d72 0x21fa2a3c5470599 0x12742a3859702f2 0x19cc47185eb0d42) (w 0x19d447088551056 0x53c60c481d8d36 0x1a9c203887f0aba 0x130431f83ef1362)) (q (w 0x194c3338665093a 0x237c16685470e4a 0xb36471869b02e6 0x199c46883770e45) (w 0x165c43f83ef030a 0x19cc47185eb059a 0x19d4470881d0d72 0x2cd440a88551056))) (q (q (w 0x14bc3328c24859b 0xfbe25f86071606 0x163c38c852f1795 0x19cc15a86af07de) (w 0x26ec33a86ed0c36 0x12fc42a883f11be 0x151e1eb850487df 0x12fc1f786b90f99)) (q (w 0xf4c47582cd11ce 0x173c235847310c2 0x23944e68af50ff6 0x61c00988e908a6) (w 0x8a20c3c0a311b2 0x2062114c7bd103e 0x8a423685d502e6 0x147c46988dd0c6e)))) (q (q (q (w 0x1aec38a83410a3a 0x1954543880c8453 0x1c4411488e30bd6 0x27344158a230ff6) (w 0x19d44708855166a 0x234c46e88e70d76 0x8a628e85190a3e 0x19d415a87e9171d)) (q (w 0x8a425f860716d6 0x144400988df0e0e 0x61c05188d914ba 0x2b45eb401391d2) (w 0x71435086a3101a 0x1824307803d0dd2 0x39c1e18a4f119a 0x2e5c284850516ae))) (q (q (w 0x1464288889911a6 0x196431f40ad8a3a 0x1cf43df87450816 0x9f40e1803d0e96) (w 0x39c07288cd149e 0x182c1e183cf0a1a 0x1a9c37486bf0c12 0x2b424e84c10d42)) (q (w 0x144444c88d311ba 0x17ac46c851d0a3e 0x20ac40a867511c2 0x238c42a8b35100e) (w 0x61c52e88e70ce6 0x1e02056c0a311d2 0x1f43d886990e92 0x1df438c811300f2)))))) (q (q (q (q (q (w 0x5e43578bdf14aa 0x21fc339803d056a 0xfc41fa8a4f07ae 0x2d5c2c78597019e) (w 0x181c5cb85090a0a 0x4c47580ad097e 0x144444c88d311be 0x61c05188d914ba)) (q (w 0x4c4548401391d2 0x4e00988e48147 0xcea056c3650679 0xb0437141878266) (w 0xb3603d87b48453 0xcfc19e82b30539 0xfbe1ec850c87a7 0x5aa32cc3310e4d))) (q (q (w 0x9c416947818f32 0x1f36097833c8f33 0x132a40cc7ad0725 0x2a5440ec55d017a) (w 0x207e1dd8589083a 0x177a412c8490e29 0x237c55b887d8a76 0x226e1db801311b6)) (q (w 0x1a624c4cab70bc5 0xe2412587130ca6 0x186c43f88d11356 0x1bb44dd818d0332) (w 0x26242ef81730a22 0xeec47486bb11be 0x215441f8055090e 0x2be21c4cb351446)))) (q (q (q (w 0x158c2c488d9094a 0x15433988e30712 0x239c46b801311b6 0x21f6246887c8713) (w 0xe8428882ed1375 0x293446881990bca 0x158c2c687150682 0x23a447386bb1136)) (q (w 0xe2400988db091a 0x26ae59a8a2311d6 0x129457c85631135 0x19cc47189ab11b2) (w 0x239c46b88eb0712 0x226e06c8afc8713 0x1f844d5c3cb09f5 0x19d424e885511c2))) (q (q (w 0x177c28886731606 0x52424683b508a6 0x297624e84fa93a7 0x238415a83cb171e) (w 0x235c46f85110cea 0x1bac38a4a87876e 0x6644688a4d160a 0xf2c5c7849d09f6)) (q (w 0x5cc33a88e1056a 0x1f845118a870bca 0x1df442a8b350f62 0x158c2c6887f0ce6) (w 0x23ac47488df13a6 0x52424683b711ae 0x274e00988db0712 0x4c46d887d0291))))) (q (q (q (q (w 0x2a1c0c685e490fb 0x21543f0887d0b5e 0xedc1da89d30ce6 0x236c1c48149091a) (w 0x15d411543898026 0xe261c488e48457 0xe840868157021d 0x262429085e082af)) (q (w 0x1234243805490fb 0x2a1e47289d38bbe 0x4c46d83890a56 0x163452688249633) (w 0x4c46d8b190ac6 0x23ac47386bb11a2 0xfc43e04ba391d2 0x149c4fa4bcb876e))) (q (q (w 0xf5c3e047e78fce 0x6342d74bcd876e 0x176c54e83b5076e 0x236c1c484530fce) (w 0x2e8c58c88e50026 0x5242938a869633 0x4c46d83891632 0x149c4fa88e49747)) (q (w 0xe2458c8bdb8292 0x1b125f4c01311b6 0x12fc5c7850507ae 0x52429383b711be) (w 0x4c46d83891632 0x303e0678bbc97f3 0x19cc4718a5515f2 0x16bc0c8886100f2)))) (q (q (q (w 0xedc1da8bf911b2 0xe2458c81490a4e 0x2e8c5f481730ac6 0x2c66472801311b6) (w 0x15454e858913a5 0x2e8e24e86a4953b 0xb9408882710ab6 0x33c1768b7d176a)) (q (w 0x2954579882b0ea6 0x239c35d8855139a 0x1e40b988e911d6 0x236c46f838910fa) (w 0x304446c4b7d8026 0x21f4578886116fa 0x2a74288805511be 0x4c46d83891632))) (q (q (w 0x176c3f3487d88a6 0x15454e887d0b12 0x4c46d838908a6 0x14241388ba28fcf) (w 0xd0446781110676 0x33c38a8773176a 0x29544158a230ea6 0x1e442a8b35139a)) (q (w 0x158c0b9819b10c2 0x1f9c29389d313ea 0x4c46d8b190712 0x23a447588e70d76) (w 0xe245ed877391ca 0xafa3f3c01311b6 0x2ed424e876b146e 0x23641f881190a0a)))))))) (q (q (q (q (q (q (q (w 0x52429386070bbe 0xf5c5b582b490fb 0x16bc25f8b8f0a0a 0x66c43f886110fa) (w 0x149c3f381730326 0x1dcc0a483b5076e 0x237c47583891632 0x23921c4c01311b6)) (q (w 0xeec1c48b110cca 0x1dce00988db00aa 0x1f9e0098a8711b5 0x2f443ec4270ab9) (w 0x2a7658184cb0012 0x4c46d853b0fcd 0x158c57147738ee6 0x162c46c85a110fe))) (q (q (w 0xe2400988db0ee6 0x158c340477394d6 0x162c46c85a110fe 0x236c3b981491596) (w 0x1a0647283890026 0x3323f3c29305c5 0x2be086810f015e 0x29ce4dd8a73071d)) (q (w 0x1dcc0a4853b13a5 0x2c66472801311b6 0x153a5bec7d110c1 0x127c2538bdf1136) (w 0x2cd451b856f0232 0xf8c474889911ba 0x168443f856302e6 0x1a0458c858b11b2)))) (q (q (q (w 0x4c46d87730292 0x303c2a6456f8712 0x2cd451b811917be 0x21fc2ed856302e6) (w 0x2c642c588d90b42 0xe2400988db0d02 0xf02009c56f11ae 0x17521c4c5950b22)) (q (w 0xc6c0ab456f937a 0x1dce184839e8d03 0x2fca386c70d0c7d 0x1c8244dc71505da) (w 0x101c53849bd8cca 0x29c62ad855d093a 0xbac17482b1053d 0xbb446386989633))) (q (q (w 0x18ac37e87030e32 0x11cc28888e510c2 0x158c2ea8af508d6 0x1ec44e687fb0026) (w 0x12742ab48c78efa 0x12a406985009747 0x11c423682cc97b7 0x13ec22e84630942)) (q (w 0xb361e58b0b17b6 0x2fa629685230781 0x2fce2bb85130b9d 0x14fe29f85370781) (w 0x23445fcc31b0749 0x144c03d8b3c9823 0xf2c5ed82cd08c6 0x2aaa166c46d08e2))))) (q (q (q (q (w 0x11144d34b3d89de 0x18ac55549a789d2 0x20742ab4c15876e 0x306615c8bd8903b) (w 0x231a60ec31b0e05 0x163c2cb887f02f2 0x307e1a4838e918f 0x1304610c12d0ab5)) (q (w 0x293e53e841f149e 0x306a53ec3490721 0x2aac37e83bb09ca 0x1ec39e4c2391be) (w 0x309652a8bdf0152 0x5e40018a4f10fd 0x1b045148c2503c6 0x33c35086a70856))) (q (q (w 0x305c286849d0782 0xf3c1e388d70a0a 0x186c30483c30796 0x237446f8c151846) (w 0x4c229889911a6 0x20ac40385eb11d6 0x236c57788e110aa 0x20320f1c8e311ce)) (q (w 0x2e441e584550e1a 0x1ef451488110fb2 0x2bd4238846d0aee 0x1d5c3fc85eb0bae) (w 0x205442a882b100e 0x2e6c6084455966a 0x144422a817302fe 0x2bbc47088e503c6)))) (q (q (q (w 0x1b9446988dd11d6 0x236c46c88e70026 0x11720f1cb6b11c6 0xf2c3f287d3059a) (w 0x157c0888b68859b 0x1a8424e82cd080e 0x186c38186fd0d72 0x234c46e83cb0c12)) (q (w 0x182222ac7531132 0x12741e186a1155e 0x2f7c06785090a1a 0x115446b8a710222) (w 0x20ac40389cd0026 0x17ac59a881510aa 0xde418d83a688ab 0x5fc5cd887f11a2))) (q (q (w 0x238422a817302f2 0x75a1d3c0130cea 0x186401381ef05ba 0xe9c47244558a1a) (w 0x2dac47188db11ce 0x1c9a0f1c8d903c6 0xc0c37f43a786f2 0x1d243c2455f8db6)) (q (w 0x10440f2801b038e 0x183c5ed885709fe 0x23741e582cd0c12 0x1f942f5889911a6) (w 0x71e29888d68037 0x273442a88070036 0x78c2888aef11c2 0x238c46d88e70026)))))) (q (q (q (q (q (w 0x20445c841e396d6 0x102c28b85130f7a 0x23741e582cd0036 0x6e2f5889911a6) (w 0xf3c28680cf1849 0x11c43048a290786 0x1754360861b0856 0x1a843538aab0782)) (q (w 0x21fc24e84e302f2 0x235c60a838916c2 0x1fe4403882b0036 0x23943ab89cd10aa) (w 0x237c57788e10bd6 0x114c44c88d311ba 0x238c47380130dca 0x71a0f2c8eb0ac6))) (q (q (w 0x273442a88070036 0x1b940f28aef11c2 0x231c47188e70026 0x236446f8b6b03c6) (w 0xda4392401b91b6 0x101c40e41e38db6 0xcf405d829c83cb 0xfec55542cd8672)) (q (w 0xedc0f245d7876e 0x207c1e5805508ba 0x2a1c00d41e591ae 0x15460a88e48e1b) (w 0x6c46c870d0b12 0x822386c8df0026 0x186c55c47878f0e 0x12245be47d98c12)))) (q (q (q (w 0x11ac2f08173103e 0x2364386858b0bbe 0x794416480d8036 0x177c23589cd0fa6) (w 0x6c46c870d0b16 0x15424788610fa2 0x11ac2f08173101a 0x2364386858b0bbe)) (q (w 0x1f4440e41e58036 0xeec244843d10c2 0x177c23585e102e6 0x6c46c870d0b16) (w 0x215441586a08fa3 0x2384408c5eb101b 0x1bf438186b908aa 0xfec1f8849d153a))) (q (q (w 0x1f4402a8b03076e 0x177c0f288e30bda 0x239c229870d0b16 0x14f446c801b0026) (w 0x1c0200dc01b0026 0xb0436f41e58606 0x198c1be87268e1b 0x207e019810c8fa3)) (q (w 0x152416c6db17b1 0x1ed202ac3b70776 0xf3c1e380470caa 0x17ac30486450c7e) (w 0x2c8c472862511c2 0x12ac3f78807102a 0x273442a8b350946 0x226446988dd15f2))))) (q (q (q (q (w 0x238c20688e70026 0x231e30d801b0ad2 0x2aac1db8c1311c9 0x2be424e84a511ae) (w 0x239c009845311be 0x231c00d856911c6 0x231e5b588db11d6 0x4c527c62511c9)) (q (w 0x81c255874a94e3 0x2bac3df88cf0852 0x234c46e85670aca 0x18fc32986451132) (w 0x10a43108af88853 0xf2c1e783c711ae 0x23842f586090786 0x201c415881514e2))) (q (q (w 0x273442a8b350fde 0x2dac471840d11ce 0x186c46388db0036 0x1a8c13d8b788853) (w 0x233c37e87030d72 0x17ac31f865315d6 0x20ac40a8aef11c2 0x10344738855166a)) (q (w 0x236c00d8b6b11c6 0x12ae2148013118e 0x9c4192833f119d 0x80c37e86b90d46) (w 0x20542a786450222 0x215459a87ef1056 0x2bbc47085eb139a 0x239c00984290956)))) (q (q (q (w 0x6c5b588e3081a 0x237c5278aaa864b 0x10a619280550026 0xf0c1e587c111ad) (w 0x215440387d90957 0x150c21488e10bd6 0x6c5b588e311ce 0x10a619280550026)) (q (w 0xe3c1a083231651 0x17840b9819911a2 0x1a942b1811104e2 0x1ae42528af90aa2) (w 0x1eb438182ed0dfa 0x215441587ef0eae 0xc9453888e7139a 0x2dac471801b081a))) (q (q (w 0x2d345b246218026 0x2f3422a8a0b0786 0x27343e9862111ae 0x10342f6854311be) (w 0x10a400d8b6b11c6 0x4c1928a710e06 0x2e440ee865c88ab 0x19141f684350446)) (q (w 0x205422e86090c7e 0x215459a87d3100e 0x23842f584ab139a 0x154214870708aa) (w 0x2dac471840d064a 0x150c00986e511ba 0x2fba0eec8e70036 0x12944d543258946))))))) (q (q (w 0x27343f281c70853 0x6c2888aef11c2 0x6e0ee801311ce 0x7920e3c8590851) (w 0x84419c41dd8da2 0x131435b41e58526 0x2eac33286868423 0x12ae11d872488ab)) (q (w 0x1886009830f0e05 0x1f6622584410aad 0x2fa242cc5931701 0x2d82463c4bf0fb2) (w 0x141422983f5149e 0x1357 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1116988373690204239),(13,1089966775925981263),(27,954875282531164297),(39,6494024117452704669832),(42,123709353738368),(50,58337054090517623562469515),(81,8966104026352293486731),(86,1139516821147566234),(87,65289816507438526505386120),(89,116560246309013),(147,118761685827767),(158,119859250954395),(159,1026944424327389391),(164,133605763907758),(171,8154433764214355263624),(195,986391685037965469),(210,91819019944070),(211,94018043199622),(212,98416089710726),(213,124804368777350),(214,14905419600110310195234),(215,92918531571846),(216,95117554827398),(223,194621209362531),(227,316947410474823938545774420047),(228,1324114368224616454),(235,819750800968704134),(236,1035923583082487942),(237,1035927981128999046),(238,1121529912375042229),(241,1139547609687875765),(242,8966176069101918019757),(249,8855486620552901755047),(254,136905573990569),(260,1342104577746755594),(261,1342130966025822218),(264,1094498968963268755),(268,1053937981860438154),(269,1053944578930204810),(276,1135043461982617789),(277,68457777383735339923533166142359355421),(313,16616688732438838669006218255830958086),(316,136355885326525),(320,11289920813158069854226),(321,11289920815357093109778),(323,828762948898046099),(332,837769598330101906),(333,1089973376620331187),(334,1089971177462849682),(335,1089973376486105234),(336,6937420966373282454330931436748870),(340,12322848430735546228806),(341,16617053857906804222971012032785301525),(346,15705358563),(351,12765709900643585114141),(358,8929070911221921120426),(381,74957828291419568188260392),(402,2332724719933924086383570313297926),(449,9298010295746184970396),(452,1026942225773822109),(467,1139540462862344349),(471,194621209395299),(473,14794739153262386675778),(488,12027664488512367419398),(489,8929066404872709161106),(493,1040449725517127830),(503,972895730502123655),(512,134704738697353),(522,12175328513094859710474),(523,12175328519691929477130),(524,1139531116141191322),(532,846785747288966696202599587919),(541,86745150360733360006561824),(554,42041784854066714709334043196983582811),(562,1139544311555596466),(574,1026937277300465809),(576,3547423),(597,1139544862049927341),(598,12470404365078758055954),(599,12470512451469814947858),(600,12470512453668838203410),(623,120410617782426),(634,76473524199155797849710749),(645,569517707998579937309006938246),(671,136904500256972),(675,1040450275608510665),(687,1139547610493149365),(695,4722803383716721328160),(704,2028478672963555933725056765018140),(705,2515266406971510306941989988876316),(711,1139536064883155144),(725,1135030266232520860),(726,1094495120471548054),(741,1040449725516931207),(747,76171514204266814009647305),(756,13466573562360965169186),(758,16242262243),(759,1859759),(760,1117027414004367540),(761,136355885244595),(771,8966108532151884112046),(784,70125667355342732570378319),(785,1621361843598065704),(793,1080992019110232232),(794,1117020816129196200),(801,67963555842068352477073370509482319890),(812,9335115471767922434203),(813,1783485382936592428),(814,1639378441399271468),(822,1135039063399416012),(823,1135039063399415980),(824,1080994218401956012),(832,9187473962985214705800),(846,31243321877580584061201579937868077580969868541986),(847,940873120095320660024565923891),(862,118761685434439),(866,16175120611),(867,13724918087124272185396),(868,1067481768373346442),(869,13724936103172250435636),(878,1135043461982863540),(879,1135041812513849524),(880,1135043461982617785),(881,1135043461982617780),(898,136904298733751),(902,1135041812513849533),(918,10551947485560401297437),(919,28455207006),(926,14351864145614343323654),(927,13651153631026661179442),(928,14499438098204019736582),(929,14647012050793696149510),(930,14315123789751604543522),(931,2312442300355490579888528234397714),(932,14942159955973048975366),(933,15089733908562725388294),(934,15089887040847405711394),(935,3449143),(936,3481959),(937,3514655),(938,3547451),(939,27717009502),(940,2269453),(942,8412728728488691105946),(946,3416349),(947,3514653),(948,3383583),(952,136905573982392),(953,1121502422705299632),(954,14499591230488700059682),(955,14647165183078376472610),(956,14794739135668052885538),(957,3813582614325309221811945441273082303073534018),(958,28992077918),(959,990912324880752787),(960,316941969976585266137389023254),(961,869298093987963025),(963,1751932143837470730),(967,282280554095039643588122443794),(969,11326598117525976858630),(970,3350835),(971,2332704912893443004169322554933270),(972,1396214294534086678),(973,3547447),(974,11548112178695171801122),(975,3121467),(976,3416379),(979,7600923318221502128187),(981,1035908187906162790),(984,3547457),(985,4722789852024635015190),(986,2028448957264014187361744988487686),(987,3187043),(988,14647165200672710262850),(989,1974499),(990,14942313105852063088706),(991,15052993570294320398402),(992,8929206035155875692742),(994,131951194357894),(995,3187019),(997,2596388618048186500223332623056913),(998,846779545692643467),(999,1085473625619144864),(1000,1139539913106366621),(1001,3514703),(1004,130306826453197),(1008,3449175),(1009,2332744531810993868252225357930575),(1010,3514711),(1011,1094477526137757862),(1012,133605831188693),(1015,3514715),(1018,134156727894099),(1019,702641815480746012),(1021,3514721),(1022,1116972981198831736),(1024,1053922586415644778),(1027,3449191),(1028,1914086473058533414),(1029,17780534069267299817583672046115242063),(1030,4722888963654916227154),(1031,1139516821147689132),(1032,38689906390266022139248722),(1034,3416427),(1035,3481963),(1036,15200693613226860347424),(1038,8929215044004330766538),(1039,7969822195093433663633),(1041,1288077325875019802),(1042,4722929496601049923644),(1043,8634062630277010899082),(1044,3416435),(1045,3449203),(1046,9335174032306101125288),(1053,8412584596255769239727),(1055,3449209),(1056,3394610777814538125334),(1057,9335137994166656245969),(1058,4722803380417313587217),(1060,25569525854),(1061,563003285842886688),(1063,4722789856972772868128),(1064,65289669010057027776749704),(1065,4722789864667475001361),(1066,28186771550),(1067,576509136654090295),(1068,9335174031210750632141),(1069,316941063171517573827779969094),(1071,826976288808761382545797021775),(1086,70730278001249820706291850),(1101,940909693458729988909940834361),(1103,819735405792378934),(1105,837749804301860922),(1107,864771402066083904),(1109,927821796849270862),(1110,963850593868234838),(1112,981864992377716826),(1114,1008886590141939808),(1115,7822338331537795268742),(1117,133605831123122),(1119,837771247530205330),(1121,1695918),(1123,75264598456108959678537943),(1125,1135006073687965820),(1146,9150593984536427307062),(1220,8892357587952868163744),(1223,8929260079443331440723),(1233,1094495120471548102),(1234,139104060383445),(1235,125359158403281),(1236,2629919),(1237,75264229426644745882812495),(1238,102816283074587),(1239,1008908577555570715),(1240,125358889951436),(1241,12987084341976047943712),(1242,1585320401054597185),(1243,1035947773545725979),(1244,2892063),(1245,4722911482202540408888),(1246,1139544862318362829),(1247,4722803383716452892704),(1248,1139547611231617208),(1249,2028448957264014187371642338213922),(1250,69519986937908557633470598),(1251,100615380738099),(1252,1026940026280878283),(1253,1080983767806124125),(1254,28723642462),(1255,1080949676838461499),(1256,101167351095319),(1257,8892344074404938236032),(1258,10551960998558575099918),(1259,10551974509357860085774),(1260,123154966519841),(1261,1094477525801844870),(1262,837771247731761298),(1263,118211527385238),(1264,42040669172964851050242606210289844241),(1265,316932297315501120111107112986),(1266,136904768676024),(1267,1139547611231568050),(1268,28412671679812289194835982),(1269,1139513522008596634),(1270,6752269527285719269512),(1271,2892097),(1272,3481935),(1273,4722789865220385357838),(1274,1085491219751575712),(1275,2892123),(1276,2580767),(1277,1008911882130563130),(1278,1135030260057505857),(1279,1008926176184377434),(1280,2596457949339552330425275408416794),(1281,1134987379708313724),(1282,76169447916704787734986908),(1283,8412728729038447321295),(1284,1139536065151492256),(1285,1139536065151606984),(1286,1139531664957218976),(1287,1139536612692541596),(1288,1414228693312036890),(1289,16980418780),(1290,2810143),(1291,28413003779752412666134554),(1292,2547999),(1293,869298093920985248),(1294,1139516820342284448),(1295,1040432131183337622),(1296,9335079442422691348680),(1297,3416445),(1298,9187451432340479443080),(1299,8412526043962317013138),(1300,14315123807345938333762),(1301,869297544769192109),(1302,16980418748),(1303,133606032556210),(1304,824241204979908742),(1305,1085473625686343855),(1306,1139547611231699122),(1307,3416411),(1308,2842967),(1309,9335174030110500782264),(1310,1139547611231748312),(1311,2744607),(1312,2951834874649145196561),(1313,136354475286653),(1314,136354475802753),(1315,13825851487),(1316,1085473625686253728),(1317,1134992872366907451),(1318,1135002774078496829),(1320,8634085096041432768608),(1321,16309330130),(1322,576512431497592846),(1323,136355549806721),(1324,869297544702107818),(1325,16711983288),(1326,12618523257621661278278),(1327,15200693644016407478328),(1328,102816753819802),(1329,9003105606939157643476),(1330,2028404384168011861222355525255174),(1331,113643749955256794804297784),(1332,977373487780929670),(1333,1425514),(1334,114852675792886373586575389),(1335,15034073183),(1336,8597223165528675958863),(1337,53174251825758666165099982740552876064),(1338,2687552892094024466290702930637758878444118095),(1339,986406529451647123),(1340,15033811039),(1341,8154447284909110681770),(1342,96718788498638895130738720),(1343,11585073225236054728730),(1344,869298094457880745),(1345,1950091627960090666),(1346,1139545411738575036),(1348,1612416766616289350),(1349,1139547610761887957),(1350,15680155844453767626766),(1351,8486470663288824971398),(1352,1094495120404332698),(1353,8412728729038447345864),(1354,1058469622188753101),(1355,7084252354570109820987),(1356,118211594215559),(1357,1026942225639637192),(1358,599233709292125307270466224332),(1359,1026944424662982860),(1360,968389382498336903),(1361,564568668109027016408521334934),(1362,1121521666642092236),(1363,100616455241779),(1364,1094498968359362743),(1366,1026944424931451080),(1368,75264635363109006095352008),(1369,106115020226720),(1370,8302007728900605739158),(1371,1085492869623087313),(1373,1094477526070509718),(1374,123709555318944),(1375,7261870236196289693586831184281622),(1376,287236849347507371761057022026),(1377,1094477526070542490),(1378,869297544030929050),(1379,106115221528736),(1380,68915893012521213693763723),(1381,123709823721632),(1382,139104060407869),(1383,9335169527061367455961),(1384,968389378673074311),(1385,990912329109119178),(1386,1950091627960090650),(1387,4564020058271003430390744230740038),(1388,1425486),(1389,105564794003489),(1390,1121530462131003561),(1391,138551351058529),(1392,1026938926232289415),(1393,38689574254288856049901597),(1394,1094498968963555482),(1395,1139544861244612796),(1396,118211594494102),(1398,2842911),(1399,1892526),(1400,1013430876196315281),(1401,38690238458685344117882936),(1402,4722803383716721393696),(1403,4722789871818260496410),(1404,38689574254288856049926223),(1405,563003285842837578),(1406,2028466290842674116885172300431366),(1407,1292566082363932698),(1408,1121520016703504534),(1409,8634067138824709456076),(1410,11806479192865420607517),(1411,1288079525166710806),(1412,8855450584058294812829),(1413,846851935645522180025751257095),(1414,12282306695),(1415,106115490054301),(1416,9335169527061367455956),(1417,2028466291749516060052333485178886),(1418,125359426838732),(1419,104576031423286146071388189),(1420,8929061901822569136274),(1421,134702725243050),(1422,38689205292379183065022486),(1423,123709488210080),(1424,10551960980964577091606),(1425,12765709902292852490266),(1426,72846488539933673121390625),(1427,1099011914909311159),(1429,1292563883072307222),(1430,61057026490673648194666635),(1431,871548476862227118711013711904),(1432,1035925232752582790),(1433,1080994218401956029),(1434,27918336094),(1435,38690238350587407785787421),(1436,8892141388779387945105),(1437,2596388618048186549767877199282255),(1438,623997044472097264001439473880),(1439,96718788228419618752167965),(1440,23287824478),(1441,106115422945437),(1442,123709823844433),(1443,9187577559523492823249),(1444,9335151511563212128460),(1445,123709555343505),(1447,4722789854223926706202),(1448,4722789853673566847002),(1449,21270183473947891197985885554584322077),(1450,1562800749891764238),(1451,118761685926023),(1452,106114684551225),(1453,123708011675832),(1454,901329760961706433388141428779),(1455,1085473625686343849),(1456,8486475169637500305608),(1457,616567892894588977933727752392),(1458,1121520017039089872),(1459,8486331036855090659496),(1461,1925294),(1462,1288114711418036256),(1463,130307229155533),(1464,626471413208890032881827225804),(1465,2515308503280075497729613917339700),(1466,869295345343209638),(1467,950360688727310483),(1469,1121530463808970968),(1471,1121502422369616022),(1472,1139547611231781084),(1473,7674566190327676371079),(1474,616566683599825468032359530663),(1475,14020628948305098539068),(1476,95667175940111),(1477,12765570287955624935483),(1478,492787692414939467913191467758467781312526),(1479,76171477315282266889027794),(1481,75264118786712700272099528),(1482,118761685926035),(1483,118211594051673),(1484,20106703344301110340738612848971055138),(1486,986403780672577675),(1487,1396163716999209010),(1488,69521536631065378811396296),(1489,120960977551443),(1490,8296213658008971232580548394336266),(1491,16617114724944771795730637837180223498),(1492,62871706699349633019265160),(1494,1085473625417711761),(1495,869297544366366874),(1496,869291496716894365),(1497,123706736386112),(1498,10551960991959693344785),(1499,4722789869618968805446),(1500,1121530462130938039),(1501,1135030812833751169),(1502,118761685434451),(1503,9187582058722120663216),(1504,1053937981860438171),(1505,104576695564620694282690589),(1506,981878737481195666),(1507,65893393987040003142942866),(1508,8633918497494601515146),(1509,8929206035155875668169),(1510,8929264583050610270409),(1511,981902380739747991),(1512,1013430876397346961),(1513,123708816728209),(1514,4722789856972504432672),(1515,12507189738243388162054),(1516,98967724851368),(1517,12618090912057366462483),(1518,134156727500883),(1519,576512431497625622),(1520,900811744359817350),(1521,1139540462862344379),(1522,9187573047126564462797),(1523,1094492920239800467),(1524,1121521666105204940),(1525,15385161086953331589180),(1526,2312442308819152052944432278290450),(1528,470969905499487010437540806338517494087686),(1529,871548477895258300936702566480),(1530,15975456864322930016288),(1531,1121502422503899308),(1532,136902151110816),(1533,4722789856972772933664),(1534,1139544860908806301),(1535,1139536064882999453),(1536,38690238337060664039047200),(1537,118761685827607),(1538,2028466291749552967052931537059858),(1539,1666466560019808338),(1540,1878064824006230098),(1541,16174661734),(1542,1085463173547024455),(1543,118761684885527),(1546,76171514204273961640591561),(1548,851282046076944552),(1549,8892321555856643178700),(1550,136904768684225),(1551,96718788498638895130804256),(1552,990912328638898323)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a527c2930675 0x200c5c64a878a62 0x2c4c3de80470082 0x2c2c591847108da) (w 0x1f943f788150b9e 0x273459a87f90fa6 0x2dac471840d0eae 0x2a1c46b8b3b093e)) (q (w 0x226446988dd0ad2 0x144446d801b0d36 0xf2c52e86ae808f 0x1894401c8e1056a) (w 0x2dac4e687e511ca 0x6c28880130dea 0x1a7252eca8711ae 0x194c592469d97e6))) (q (q (w 0x211c46d8af50e22 0x1dea555c46b0eae 0x11c42368aab0aee 0x127435786b90d3a) (w 0x18141e582b509f6 0x1f4c3f288e51816 0x2dac3ab89cd0ff2 0x11c54388d714ba)) (q (w 0x226446988dd11d6 0x144446d801b0d36 0x127422a8af8808f 0x2fa457782b50d5e) (w 0x1b3446d845311be 0x238c00d80470026 0x2bbc401445596d6 0x27343f2845511ae)))) (q (q (q (w 0x11c00986cd0a22 0x216222acb6b0036 0x2eda302cbe9118e 0xad41e586af093a) (w 0x181446b8aef11c2 0x1b345b5845511b2 0x6c46f8511008e 0x1fd457c40478026)) (q (w 0x233222ac8e3056a 0x29d2302c2db0f66 0x4c22988e50c56 0x235c46d8569008e) (w 0x2fb23fac8eb15de 0x173c22e84d107ce 0x21840fa8b389007 0x216623584730d32))) (q (q (w 0x195459180ab1006 0x19cc471840d15f2 0x1b44388865311ca 0x1fd437e87030d72) (w 0x1fe442387d30fde 0x234c46e8757139a 0x11c009801b0d36 0x1fd646d88eb0ad2)) (q (w 0x11b402080170f69 0x118c24f84a708e2 0x103457c885f1646 0x27343f787d30ad2) (w 0x183453588038796 0x215447088070796 0x234c46e861b14e2 0xb4242fc8db1132))))) (q (q (q (q (w 0xad440186b704e2 0xbb4466867511c2 0x127447287030c42 0x1d3c5b588e315f2) (w 0x226446988dd10aa 0x15a402380130036 0x23ac3fa885f11b6 0x1fd625f89aa8c43)) (q (w 0xad435b82710c09 0xbb45b588e50cea 0x142406787f50e06 0x23640238013097e) (w 0xe3a302c01b0c42 0x1d3432183550b9a 0x234446681c301aa 0x8743df831b061e))) (q (q (w 0x2f6428b85130856 0xac427d85010782 0x1ac4176849d0972 0x237446f87010d5e) (w 0x236c009889911a6 0x188446c88eb008e 0x29322e6c3cb0036 0xe7c04d88d10312)) (q (w 0x1cc430868f00da 0x1174231846b08e6 0xf045ec86390682 0x1b4437b87110e2a) (w 0x18342e686b90d9e 0x238415a83cb0c12 0x2394312862d0c56 0x237c30d8b6b11c6)))) (q (q (q (w 0x23ac46d801b0026 0x1f4c3ab88470f5a 0x215440389cd0fca 0x2b6a036c60511ae) (w 0x194c42c85d50636 0x1c0c35c86d10e22 0x211c03688e50dfa 0x4c00d87570ff2)) (q (w 0x1b6475804711b6 0x101c228848b1711 0x21fc037845d08c2 0x19a446d88eb0afe) (w 0x1b3c1e086d117b2 0x186c1e5860d0b9a 0x21544038673056a 0x235c316862511c2))) (q (q (w 0x1f9403685630c0e 0x1d5c3d689cd0fa6 0x6c023862111b2 0x237c00988e50c56) (w 0x11c42e3877a8b9b 0x189447083cb0b9a 0x1a6c46988dd11ca 0x15ec2bb89cd0fca)) (q (w 0x181c46b88db11d6 0x2364009806d0ac6 0x1736023801b0c42 0x22644698c0d0d39) (w 0x35414146058d36 0x1d340ef82d105aa 0xe4c1c7834906aa 0xc6c5ec88d1043a)))))) (q (q (q (q (q (w 0x17243df8795063a 0xc3c46686050a2e 0x1a6c44c88d311ba 0x1d3c3ab87f90f5a) (w 0xbb437e86d110aa 0x235c2e688e50e06 0x15dc2bd85630c0e 0x27343e987e511d6)) (q (w 0x4c02388d900da 0x35600d88db0c42 0xecc3ed8c0d0541 0x239406a84710b8e) (w 0x15dc2bd860711ae 0x273403687e50ac6 0x236c34d88d311ba 0x11c31088d911d6))) (q (q (w 0x1a404a406d8036 0x1c8c1b785a881ab 0x1c8a150c6cd1702 0x189422a43b38cce) (w 0x11c36686fd11ca 0x1156009806d0036 0x163c1e086651701 0x115446c45cd8972)) (q (w 0x19cc15a86af0b9a 0x237c47286250c56 0x11c03686cd0dfa 0x306222ac0130036) (w 0x158c5c087250476 0x1b340fe870108aa 0x4c00d804700da 0x1b61b0839e808f)))) (q (q (q (w 0x1a6222ac18d008d 0x1c4446886530736 0x1d5c3d68847160a 0x27d40b9845510fe) (w 0x1bf438186b905da 0x237c4728ab70c56 0x6c0a4853900aa 0x1564758013008e)) (q (w 0x23940a4853913a5 0x11c00d80550ac6 0x18ac47240558026 0x14e402a86cd0dfa) (w 0x4c00d80470292 0x6e0fc86328027 0x1e32009c01315b1 0x2ac2023c2510eea))) (q (q (w 0x105202ac3b70db2 0xf0220aca290f8e 0x198c39144558db2 0x18161fd86fc8b9b) (w 0x181e2c78a8b0781 0x18361e086611621 0x18861db83d50f81 0x302321c5f30e51)) (q (w 0x1aec38a40c7818e 0x1a7624e850e8cd3 0x1dd61bb837317b1 0x182a3bdc3b70b51) (w 0x5ba30fc61f0386 0xc241d0478d81b6 0x1ef441b86c68f2b 0x1f1e21f8a9a8d8f))))) (q (q (q (q (w 0x4944e687ef0a9d 0x200e5de854c8feb 0x20de15784d90d8d 0x216626180e90a11) (w 0x1c4242fc6cf0d5d 0x2f62388c717106e 0xeec2a0483784d2 0x36c58348c7876a)) (q (w 0x15061ff85409357 0xcfa4e9c2b30531 0x9c43534a4d852e 0x29ae103864494bb) (w 0x2c42538c4c51841 0x2cca53ac3bb0cca 0x2a1e3928721088e 0x13f2545c3bb0ce1))) (q (q (w 0x129427d4aab894a 0x2ae64ed833a955f 0x1c02306ca0b0c19 0x112c3914ad98db6) (w 0x18b437a83c10eea 0x1bd627488df07fe 0x1c9c392866508a9 0x237c315862d0eea)) (q (w 0x1c8c27783c088ab 0x18b422a8775088a 0x2b6e46f83fb0d26 0x1c8a575c71b073d) (w 0x1a243478775177e 0x1b6c37f46898c5a 0x98c1348bf717b2 0x2fdc57586fe8d1f)))) (q (q (q (w 0x1bf2575c68f0cce 0x1742577c721134e 0x46c2b5854f13ee 0xd940b9887f119e) (w 0x1be439383a506f2 0x234446f8511134e 0x23ac39b88e90e76 0x235a2e8c46b0e66)) (q (w 0x2b041e084a51796 0x1dd43938563088a 0x17ac2e887030632 0x1ae436686d911ce) (w 0x1a3c575869915de 0x2384471840d0d12 0x239447586750ce6 0x1cdc39988d111d2))) (q (q (w 0x236446f88db0e76 0x28dc5f845d191aa 0x29043b583cf078e 0x21fc2ba8119176a) (w 0x226446e81730326 0xf3e009873511a2 0x17942f185391415 0x1c243858ac08eeb)) (q (w 0x239c25287e30bd6 0x14e4294814911ae 0x103439888e90a22 0x1c2e5aa8bc28e13) (w 0x218443f80790232 0x17940b9819b0326 0x19cc47088e30e12 0x1cd447288d10cea))))))) (q (q (q (q (q (q (w 0x30243ef47098026 0x1c8421485eb0d72 0x19cc33288e111c6 0x239c25288e50cea) (w 0x14a42ed814911ae 0x237c3ba8539154a 0x10a6288870911d6 0x149c54f814914e9)) (q (w 0x178c56b83cb11ae 0x239439c88d111be 0x2b022edc01311d2 0x17ac252880b0dce) (w 0x98c41b46e7881a 0x298c36a87190d32 0xffc46b86e711ce 0x158c2cc8a0b0a4e))) (q (q (w 0x238c15a840d0bb6 0x239433a867311c2 0x10a4474873911a2 0x174438488eb11be) (w 0x10a646c88d50026 0x129446b80f50a11 0x239c2f58ac1093a 0x1bf420686b90d9a)) (q (w 0x28ec31588e111c6 0x179447286750ce6 0x177c46f8a0b0ac6 0x174438488eb0852) (w 0x176e46c88d50026 0x1e408c8b55162d 0x66c339886111c6 0x23a439c88d111ca)))) (q (q (q (w 0x158c2d0887f0bb6 0x10a42f285df02e6 0x235446c870911d6 0x1782214c0130ba2) (w 0x1bf447384ef079e 0x133c29988610292 0x124c246868d11c2 0x23944748675156e)) (q (w 0x11ac00988df0e62 0x176e3aa832a879f 0x23ac46f884311c9 0x27842f0468d879e) (w 0x16644308727081a 0x2adc249868b11c6 0x23ac34688e50ce6 0x1744214846b079e))) (q (q (w 0x236400988df11aa 0x2bac34c43cf9186 0x115622a84298d1e 0x234422a86f50851) (w 0x239439b88e90e76 0x2c0a22ac73311d6 0x199432f83c109c2 0x20c413d8ad48ba3)) (q (w 0xa7c17286a1119a 0x127426085030bd6 0x238447188cf0222 0x1be440e855d0aae) (w 0xd041b983650d72 0x10f433a867311ce 0x26945c087270e42 0xfe44d385d10c0e))))) (q (q (q (q (w 0x23a447288eb08aa 0x1cec39b873311a2 0x11561e7801311be 0x197e398853d11d1) (w 0x1a2e22a853d11b5 0x237c0a485d1159d 0x1ce45d945d18b16 0x162c2f1868b11d2)) (q (w 0x115446d865f11d6 0x2072345c3cf0026 0x2a942948533087a 0x14cc2e888e48a67) (w 0x162c34583f90292 0x115446d865f11d6 0x230c1e7801311be 0x23ac344842888ab))) (q (q (w 0x1ccc46888e911ca 0x2eea214c73b0e6e 0x236c2ef85e50b16 0x11541e780130852) (w 0x14ce0cc85e08853 0x23944688ab70b0e 0x23ac399873511b6 0x11541e7801311be)) (q (w 0x2b6c60e45d18852 0x174422a873b11a2 0x236c00988e50852 0x1b645a386068cbf) (w 0x239455b8487091a 0xf3c46f85d10cbe 0x14ca214c42908aa 0xf3c39888eb0b16)))) (q (q (q (w 0x236c39c88d108aa 0x4c21488e90e6e 0xf3e11b87228027 0x1c041d084ef0e19) (w 0x1bfc27586de8853 0x123608d854c88ab 0x174601380b90349 0xaaa303c2130679)) (q (w 0x79c112843709b6 0x1432112c147028a 0x15fc5a942ab8a56 0x136e10a833e886f) (w 0x197e08e81210e95 0x1a2617b8355071d 0xd541c782ad0e29 0x167c2cd83c086ab))) (q (q (w 0xcfa346c5df0d17 0x227a347c33d0566 0x1b9e47e800d0016 0x1b9a37ac1330679) (w 0x138435746e7800e 0x1384264470989d6 0x1f8e2748a928fbf 0x20c62ae80bd0aad)) (q (w 0x152a41bc4e1179d 0xce2421c5d313ee 0x23f4373487f851a 0x226624285e28dcf) (w 0x99c44fc3170749 0x233e18883a09187 0x9845d848d586e2 0x237614b833a91b3)))))) (q (q (q (q (q (w 0x582470c3710741 0x1ac2471c15f0162 0xce2474c28d0da2 0x1c2475c33d0176) (w 0x26960ad815d0472 0x278618883170dcd 0x27de08c85bd02d9 0x1bf251dc68514f1)) (q (w 0xadc14e4a75967a 0x28ee51d8a6e94f3 0x29be1e084e90ab5 0x8cc549c2b30709) (w 0x2b5e16f833e95ab 0xa6256dc0b70351 0x2bae35b86af056e 0x2a3a577c6570e25))) (q (q (w 0x12fc35b4b0b8982 0x1abc15b86b6964b 0xa6435b4b29897e 0xf4a599c4bf1652) (w 0xfcc5374b398426 0x29be287850909be 0x16a259dc1d305d1 0x2cf639287230896)) (q (w 0x1a925a3ca5b1309 0x9ec1684b4d9052 0xffc1fa850c96a7 0x2da638e870c96ab) (w 0x19c25b5c6cd0d5d 0x2de61cf8723046e 0x4fa5bec4e30995 0x2a9a5c4c5e50b36)))) (q (q (q (w 0x13bc3804aa78382 0x2e462f586a2971b 0xa625cdc6cd164d 0x10fc1598651065e) (w 0x2eae33087210e46 0x1c8c2a9832f0ca1 0x1c7c53d45538e42 0x1c94198855c8e3f)) (q (w 0x154c32386490e3e 0xffc53186ff13ba 0x2fc5d583c117d2 0x1c2436686b10d5e) (w 0x298c29582a08c8f 0x6f430082990aa6 0x2fc5d587090c8e 0x154e36686b10d5e))) (q (q (w 0x289c331836d0e45 0x1bf44ee82b10bfe 0x2fc2a9870103fa 0x154e36686b10d5e) (w 0x1182323ca470025 0x36c27e46498796 0x249c0be88668cc7 0x242c08b88868e3f)) (q (w 0x2eae08b889294f7 0x15fc2e94bb19236 0x26341e584629767 0x2a0c3be4bb7928e) (w 0x1d243c44a838692 0x94c00342098412 0x94c5134bbb84ae 0x8bc10d4bbf84ae))))) (q (q (q (q (w 0x2c00388a28437 0x1a0c0ed48a3922a 0x344514bcf8492 0x2fbe10981a69147) (w 0x138c2664bf1867a 0x344534bf38aaa 0x2fde49580070016 0x302635888bb0dc1)) (q (w 0x248a605c4c10a0d 0xce2606c92d0796 0xdb41664c118572 0x305e27184c89827) (w 0x41a542ca850be1 0x12ac39040318062 0x30461588c108957 0x30660fa81ef0491))) (q (q (w 0x251a36eca850db9 0x17bc3584a8588e6 0x30863428a8e983b 0x308e28486f90d5d) (w 0x1172610c6831841 0x11240b04c25881a 0x2a3a613c59f0bc6 0x30645e74c298986)) (q (w 0xf0c54687ec9857 0x74417547ed8a96 0x30b656d833e951b 0xcf2617c29d0675) (w 0x29846174c31841e 0x178455e85ae985f 0x30d636687229867 0x23fa61bc3cb11e5)))) (q (q (q (w 0xd7c1d04c398bd6 0x103c2048b129877 0x30fe2258670987b 0x31063928723042a) (w 0x178a5eec6b917b9 0xedc2d74c438892 0xc641d24c45876a 0x1c8c61f8724988f)) (q (w 0x122424783c0987f 0x1c041ff81f29893 0xedc5c24c4b8dfe 0x2e1662586df09d6) (w 0x126a626c1310ab9 0x41a24cc499076a 0xdbc37a449b806a 0x31461b2839e989f))) (q (q (w 0x27ce2dd840d13e5 0x18d2629c05b0271 0x1c8a31ac6990cea 0x314262ac6db06d2) (w 0x2adc2ef4c578632 0x316e505872498b3 0xf0262ec40d0a9d 0x4cc2ad4c5f8922)) (q (w 0x1f0400283e098c3 0x1cdc4d04c63899a 0x249a521ca4312e6 0xb8a4fecadf13fa) (w 0x20243974adf8612 0x20ec1d048098bd6 0x319e184870298cb 0x31a612b83050749)))))))) (q (q (q (q (q (q (q (w 0x31ae1db83bb092d 0xe7a636c2b705c5 0xfd45b04c6f8486 0xb046374c718a0a) (w 0x94c1bb839e98df 0xb8c05b829e98e7 0xff42f24c7585d2 0x113c0384c778076)) (q (w 0x5740b08727009a 0xed458a89f480e3 0x31ee18d8b5a98f3 0x31f628283f50e05) (w 0x31fe18d83630741 0x4fa640c58d0eb9 0x1792641c5e30a42 0x3240874c85953e))) (q (q (w 0x322629f8c87862a 0x20da3f1c5270fc5 0x13bc5b448378a06 0x2fce05e8bf296d3) (w 0x27820f9c5ff03e5 0x276438f49e1860e 0x23560c588d48e3f 0x31fa4ecc1951185)) (q (w 0x1cd453e4c7f8316 0x2e2e2de8b8a94fb 0x19a2513c00d144d 0x170433146698e62) (w 0x2aae2dc8aaa8cc7 0x2c5a546c0eb1519 0x149427a4b178b76 0xafe2de82be89eb)))) (q (q (q (w 0x2f0a5dac5c31769 0xfe45e54bc38b76 0x27562de89d49797 0x2f6a60ac3b91829) (w 0x1cc43444bdb8b82 0x1e362e0878c8d13 0x2e3a63ec52d18f9 0xeb45f64b8f94a6)) (q (w 0x1561df805497db 0x10521dfc5fb0d8d 0x16ec0e343ab8756 0x8260cf8208838f) (w 0x322220aca5b1895 0x1cc457946c7837a 0xd5639a835495e7 0x2e925ccc5f71731))) (q (q (w 0x16fc4054ba58b82 0x216e2e1885a9017 0x2aba27ac5a309e9 0x14b43104aaf8b72) (w 0x18860048b388a5b 0x300257cc5bb15f1 0x1cd45414b398e6a 0x30061a3884e9507)) (q (w 0x1fa625c2310ce1 0x225a644c7430eb6 0x228a645c97302f2 0x1b8c35848a3922a) (w 0x845684c8d9176 0x323e0e88b1895a3 0x4e600180050271 0x156a10dc21b0491))))) (q (q (q (q (w 0x17ac3054c918ac6 0xbfc1b9839e9927 0x325e17f839e992b 0x7621d7c805075d) (w 0x14320ecc29f000a 0x84174480587c2 0x326e0e984149933 0x125c2ef4c9d85d2)) (q (w 0x327e1db83bb09c6 0xb92650c0c902c1 0x1ff2651c6ff056e 0x2614003800b001a) (w 0x329e2068644994b 0xcea654c0b50675 0xd7c0dc8a591782 0x2a061348a809783))) (q (q (w 0x3022655c0e705c9 0x12943504c098526 0x199c36e83b2995b 0x92416c83388767) (w 0x343e2466780a6 0x6aa657c0070016 0x17f4003800b001a 0x32be4bf8cae8bfb)) (q (w 0x692658c285144d 0x94c0364cb3801a 0x1b7e27286de80db 0x32d64cf86bb1335) (w 0x296411fc23f073d 0x95c1cf4cb786be 0x1a0c15a4cb98632 0x32f625f86ae9977)))) (q (q (q (w 0x1d2a65fc4bf16ad 0x1572089c1150226 0x108c5ce41158266 0xcf41b58cb09983) (w 0xa4c19c4cc3867e 0x1b7636e8722998b 0x331e2f98bf30e49 0x142428783f31535)) (q (w 0x1b7454585f087e7 0x2a2e15e85f1987e 0x326254dc67f187d 0xfe438140238046) (w 0x2d419f4c9987f6 0x332e14883389993 0x33362f882370db9 0x3242667c4070ac1))) (q (q (w 0x21243344c91893a 0x2f7438a48498e62 0x1fbc4238bdd8a9a 0x319a668c9cd0eae) (w 0x7dc0ab445588aa 0x55e0cc83a50bc2 0xc5c633c1990749 0x335618c86fe99a7)) (q (w 0x17f266bc27b05a5 0x335637f8cd50626 0x3366181830d0bf9 0x118a66dc3690675) (w 0x2a4266ec9cd0fa6 0x200266fc05900ba 0x25ec006800b000e 0x338610688ea9003)))))) (q (q (q (q (q (w 0x338e0068007034d 0x3400580071155 0x45c44448ab9282 0x28ee51d801299cb) (w 0xe7c39186950dfd 0x98c5af8a33105a 0x19e45ec4695873e 0x20b634a837306ee)) (q (w 0x2adc519c6791475 0x1bfc38d86d90d32 0x9a434a862d036e 0x1b3437f4695905a) (w 0x20b633c80128e37 0x28ee49e840d12a9 0x1c825afc12519c9 0x2ada2ecc6fd0bb2))) (q (q (w 0x1a642ec86030db2 0x2ade50585e08bb3 0x17642ff862b0df6 0xe5634a8395072e) (w 0x17fc37b862b18b5 0xe6c34885e48bb3 0xe8c2ee86988d23 0x1c8c37c87270d22)) (q (w 0xe5634a83950bb2 0x1bf436c871918b1 0xe543008665154a 0x282c1cb85e68bb3) (w 0x1bdc315869318b6 0x18043328aa50bb2 0x21021cac695072a 0xd9419c4397881a)))) (q (q (q (w 0xe561ca8a328bb3 0x22d22eec7370add 0x1806005800d000e 0x3a332c737137d) (w 0x25a430046918016 0x3400387aa8c03 0xe82349c9770016 0x12fc537469586e6)) (q (w 0xfd41ff89a28d33 0xfc41fc89a28def 0x6a42108c708df3 0x268c3598613016e) (w 0x1f1c27787e9197e 0x1a6454886f70782 0x1bde25f855b09be 0xb5237dc5c313d1))) (q (q (w 0xa34232471981b6 0x78415681ac8e47 0x1ac2d347ab8bf6 0x1bf2420c15d02b2) (w 0x262a4b4c6030bfe 0x118422f83cb081a 0x268e39c899c92ef 0xe8a4f4c2f317a9)) (q (w 0x83c6624a3384b6 0xa4c3594a6f86c2 0x17bc327821897ab 0x15ec2bb87be8c9f) (w 0x2cbe28f8b2e97b3 0x316614a8b770d6d 0x12ba62dc8170c81 0x48439e4ce589a2))))) (q (q (q (q (w 0x33a629e870099cf 0x295232dc7770cb5 0x176c3be4777819e 0x33ae33c89528bb7) (w 0x2fee2db817f17f5 0x1792676cb990c15 0x166c6244cef890a 0x2c54678c5e50bc2)) (q (w 0x22ec2644cf397a6 0x18ec2a74cf58d6e 0x1ae4500463b8e2e 0x28dc5ee4a01893a) (w 0x7041244bdd9446 0x1b44189870099ef 0x33ee06b873c99f3 0x1e0a23dc47b1629))) (q (q (w 0x2fb42a6478384b6 0x33f611a815897db 0x123267fc4471629 0x13543654d018ad6) (w 0xacc15b87248d97 0x341662485e69a07 0x17842f185351891 0x342636687249a0f)) (q (w 0x188a5adc31116b5 0x188e305860f07d2 0x1d14673c11d19cd 0x33ee0688cfa9a17) (w 0x33c686c2ed05a5 0x344655285e49a1f 0x178c2f2859f1549 0x235e67588d69a27)))) (q (q (q (w 0x1b2e35186cb0d4d 0x1c92675c0bf0531 0x124c2f14d158da6 0x2f462498bd09a2f) (w 0x2b3a44cc19b1131 0x162c2f185e119fe 0x346618d8ce899ff 0x346e2b4812517b9)) (q (w 0x346a5fdc73b17f5 0x2e2a508c1251422 0x122c62f4d1b881a 0x105415b8b8498bf) (w 0x347e2f586a69a3b 0x6a690c0df1159 0x6e4e0871b07fe 0x1c6c68483ff17fd))) (q (q (w 0xffc3804d239382 0x34962af86db0c66 0x1972693c28908c9 0x10c432e45e98bd2) (w 0x2cd440a86448cbb 0xae41714d298bd6 0xa541084d2b8566 0x34b60e58c748423)) (q (w 0x341a697caa50bc1 0xbcc4404d07832e 0xa0e3c982829a63 0x1f323c9c0790f19) (w 0x8bc1c247cd8426 0x4a2699c33b067e 0xa0a094c7430ec2 0xe4a141c1a10152))))))) (q (q (q (q (q (q (w 0x34d61788761849e 0x2cae06d8b2b1045 0x1d1269bc5690e29 0x1f40944d3985de) (w 0x1ae45f54d3b80f6 0x18c43814beb966a 0x100e201803a9a7b 0x209269fca8510ed)) (q (w 0x2c67148258ad2 0x1b6c18a870099c7 0x350e3668a629a83 0x10ee396856b0875) (w 0x13e63f784f90a99 0x3516006800b0275 0x2bd44e684f917bd 0x17432686c889f3))) (q (q (w 0x19360d282e280bb 0x2c605884f30199 0x13ce449835b133d 0x1b26449811912bd) (w 0x351e5138ce3067d 0x15f62be85790f7d 0x1c0a6a4c48113ed 0x49427c4d4b85da)) (q (w 0x35360928bde89f3 0x221a6a7c271169d 0x31d26a8c93b0236 0x17dc3764d53839e) (w 0xd140d645f78bf6 0x35563de82f705f2 0x355e4a680db11ed 0x27da6acc11f0f69)))) (q (q (q (w 0x10b42a74d5b8ea6 0x159c59a856f146e 0x357e034815e9abb 0x358600180050275) (w 0x358e0058cb119b5 0x1a46003800d0d21 0x56a6b2c12511d9 0xdf46af4d6780d6)) (q (w 0x1644065815a9abf 0x35a606481048b23 0x207a326c1a90c99 0x1d7c06e481f8616) (w 0xc041448caa81bb 0x35ae03180968ebf 0x25a6b6c27b169d 0xc942a64d6f889a))) (q (q (w 0x1b4438043258a9e 0xf2c3074d71862a 0x35d6146833a9ae7 0x1d22544ca890e05) (w 0x34c444a4d778086 0x23cc17989489a63 0x1c00687f69af3 0x11c44df47f78016)) (q (w 0x6144434d7b8a2e 0x9ec25286a69afb 0x1cec0c28c009aff 0x25f449c89c29803) (w 0x8e40ad49c39182 0x1e7417e43818702 0x1e7636886fe85fb 0x22126c0c4a10f69))))) (q (q (q (q (w 0x15ac58b4d8382f2 0x48c20985509b0b 0x361e1168ce28827 0x36140bc8d490fe1) (w 0x26541ca89969a93 0x3467a4d859332 0xdcc2fe4d89944e 0x5f442e4d8b86ee)) (q (w 0xdcc61f4d8d82f2 0x6541d14d8f8372 0x364e399899e9b23 0x9ba467c373119d) (w 0x2eb26cac1b50372 0x5e45904bad832a 0x36660ba888a9b2f 0x366e432811710b9))) (q (q (w 0x22c221dc1790875 0x22c6006800b000e 0x22c26cec3cb1319 0x338c2ec48b192b2) (w 0x36865168cb11b3f 0x224a6d1c8710d21 0x32ba6d2c99f0afe 0x11526d3c26104da)) (q (w 0x6d40f681f90fce 0x2d1c5134455860a 0x63c130839c9b53 0xdd41b888b09b57) (w 0x36be5138a349b5b 0xba4287802b151d 0x36ce3848b8e9b63 0x36aa02fc43f00bd)))) (q (q (q (w 0x4944b2443f86ea 0x63c46c4dab923e 0x3a407581aa91b3 0x36de1ba8ac89b6b) (w 0x36e64cf8af31335 0x2f026a9c1b51aa5 0x36e44ce4bc1850a 0x52c2aa8d609b73)) (q (w 0x2c0038cb29b77 0x297e3ab8a5e9967 0x1aba1e7c3cf187d 0x36f636689c1106e) (w 0x5722e6c3770b99 0x36ec0d34dbf831e 0x8c405e8be30746 0x3314554833b045a))) (q (q (w 0x29be1b2829314de 0x363443888d50d21 0x8dc137469182fa 0x62c6db839c846f) (w 0x220c08c890e84df 0xa1e06f828697c7 0x142408484e70165 0x31d2059c0e71956)) (q (w 0x31d2273ca5b170a 0x2e420eccb6703b2 0x2d9e4cd8995196a 0x36ee5908b071111) (w 0x1fda6e0cda515e9 0x14644a947f7911a 0x62c1ce4dc19b82 0xdd45244dc386c6)))))) (q (q (q (q (q (w 0x2c616180b09493 0x1eaa161c5ff0ded 0x99c6d345ff833a 0x16fe2df86488def) (w 0x3402324c5bb1849 0x16dc6cb47ab8b66 0x104e2de8412984b 0x32a22dec3031945)) (q (w 0xc5c0ab4ca3816e 0x16d62da8b2e82af 0x2dc2536c73314d9 0xee42eb4b2f8b32) (w 0xece0dc83b28baf 0x196a5b8c4e1193d 0x624679465b8bf2 0x17062e08a16993f))) (q (q (w 0x17a221dc5b30875 0x16dc3c045e98bf2 0x16e62dc89768b6f 0x2092139c1a104e5) (w 0x1ccc21b47818e66 0x209652d8b84886f 0x34724bbc5bb19b9 0x16cc5084a1794b6)) (q (w 0x2e161dc8c789423 0x34da2dac7370b69 0x16ec62e4c798e66 0x2cbe3698b2e98bb) (w 0x32da2ebc3f90bad 0x1ce44f44ca985fe 0x16ce2d9878093d3 0xc9221bc185086d)))) (q (q (q (w 0x1ccc50843258b76 0x26745b3898c8b77 0x138c1dd887c8f03 0x367a265c8270996) (w 0x365464b487d944e 0xbfc34a4a1186e6 0x155c14a8c528d2b 0x12325b3c6b70ab6)) (q (w 0x27c42df4c9795da 0x337617f8c3a996f 0xce4475812f0351 0x12746304cf3958a) (w 0x178c4e4881c9a03 0x1bd61b186f49393 0x179268ec3710c01 0x16246248d37962a))) (q (q (w 0x26226cbcd070b0e 0x2b7a6cfc5e10a6a 0x1c005800d034a 0x1b941af84551b52) (w 0x1156119830914b6 0x2aac52dc3cb12b5 0x162c2f14da789fe 0x371e34188e49b8b)) (q (w 0x25ba6e4c67f11c9 0x212c4af4dc19b82 0x1f126e5c96f133e 0x14644884dcd81c6) (w 0x19fc009490d921a 0x37060b98dc09b9f 0x21b66c68d9910d9 0x20ea6ccc257195d))))) (q (q (q (q (w 0x62c6e0483b837a 0x286a6e0c99d0332 0x20ec1d04a1b86ea 0x94c6578307074a) (w 0x370418383a504ae 0xf0241dc82d0026 0x72c6574dc192fe 0x36661298d989ba3)) (q (w 0x3742601c3c31805 0xba414288e500da 0x20ec1838cab01ce 0x2cd441487809ba3) (w 0xf426eac2711ba7 0x197c30583e90f86 0x17ac404885300ee 0x26544c688771236))) (q (q (w 0x2154403899b1272 0x7040d08bdf14aa 0xb9417180cf1ba6 0x96c27b81731baa) (w 0x31946e8883b11ca 0xf464728d99037a 0xb8c26981c119d9 0x17ac1388277101a)) (q (w 0x212438986550cae 0x32d44ca87811236 0x26344cd88c11272 0x21544238829100e) (w 0x26741a08757166a 0xf446e8839f133e 0x1d7c6cc43d1860e 0x1a1469f43e98026)))) (q (q (q (w 0x15fc472856f032a 0x6640b9899f12de 0xfa41d2818b1126 0x373c18383d11076) (w 0x2ec45da887687a3 0x34b21f4c1730336 0x371c1e8475f836a 0x1f0e1828d5287a3)) (q (w 0x155a41dc6830025 0x45c1944853897e 0x2ad2676c35118cb 0x12262448c49153e) (w 0x2ca2a3c5470781 0x2ef2059c3070a56 0xbfc4704ab58a22 0x1d7e182875e91c3))) (q (q (w 0x8621e8c82d07a1 0x19cc5e0421994de 0xd9454083b31b42 0xcec02c82188767) (w 0x19cc1498cc5056a 0xf441b288e50766 0x29641098dcc8433 0xe6c65482e1016a)) (q (w 0x94c6588ccd19b6 0xd94516821904ae 0xc1c628439b87a2 0x33321cdc3d10736) (w 0xd941cd83a319ba 0xe6e1e882190cfe 0x9141068b751b41 0xa4c66282b508ca))))))))) (q (q (q (q (q (q (q (q (w 0x86433c839b0cfe 0x30fa10cc3d106ca 0xe6e1cf824318da 0x26744a9851912dd) (w 0x26fc0ca8d3e8767 0x2472232c17312de 0xecc232490d921a 0x119600986850332)) (q (w 0x32ba52cc2570749 0x1a54537ca1d18d2 0x4c1e884651503 0xdcc17f839a88cb) (w 0x299c35f8b988737 0x31cc1768a5f1376 0xe6c65746bf843a 0x26fc41e84330d7e))) (q (q (w 0x266c4b7875715ea 0x230449c899d131a 0x4c33f82190ebe 0x2d9a1cdc17307a2) (w 0x34fc0c789cb097e 0x25bc57a89bf0ac6 0x8640b9839b0d0a 0x4c232867f056a)) (q (w 0xe6e1e880131502 0xf0c3538aa70c1d 0x183e284850d093a 0x20246578d271335) (w 0xba41e181c10396 0x39c183850d18e6 0x144415a898d132a 0x4c232867f0736)))) (q (q (q (w 0x1a144a3439b87a2 0x1afe0c983e908cb 0x1afc34a8a1d195d 0x64c1f446bf8ebe) (w 0x1a144a38a6f14cf 0x27343a986bf1a4e 0x4c33f82b50736 0x866416821907a2)) (q (w 0x8621cdc58b0aad 0xf4610c86751b8e 0x183a35fc20d19c5 0x91458d4a6f8bd6) (w 0x30746048c8d0fce 0x2aea540c2930bde 0x4a4e2c293138a 0x34044064a819502))) (q (q (w 0x17ac2b1889312be 0x265457a8b371096 0x266c33f817f131a 0x24c4009899f196a) (w 0x39c5184aa787a2 0x265424e88109463 0xecc33f80e70a12 0x4c4c68cb51336)) (q (w 0x2a042e28aa70a22 0x39c27f88d69023 0x5fc4274a81819e 0x1bb43898b99044e) (w 0x211c17b857b0aee 0x1d5c6dc8849107a 0x32d44c689391182 0x24c44cf83491336))))) (q (q (q (q (w 0x2a9e408891b07a2 0x2d9e17580bf1631 0x20245bac67f1329 0x2d9c0e0898d1336) (w 0x39c284850d0786 0x2a9c288851911ae 0x26a553c8110026 0x34fc0c4808100c6)) (q (w 0x92c53887c50d0a 0x158c235889312be 0x199459b884b1672 0x246c009817f15ea) (w 0x20441e88931133e 0x18e43044a71954e 0x211c40386e90e2e 0x2bec3ab88550b66))) (q (q (w 0x15a4009867f132a 0x263448d895f0692 0x12fc1e18931133e 0x39c284850d093a) (w 0x29c4288851911ae 0x18e61e88811154e 0x1ba619e836d1ac5 0x35140e58c190fcd)) (q (w 0xda41b6813700a6 0xa4c1098cc5067e 0x1ba41078d629023 0x37c0d38c2c841f) (w 0xcec14881a68dd3 0x39c6904a71867a 0x242c6a6893a954f 0x3140c4810496cf)))) (q (q (q (w 0x146428488d6977b 0x2bd424e8bc18a22 0x302644989cb0f56 0x360a616c18902b1) (w 0x5fc4904ca982fe 0x33762cb855a99b7 0x229a680c17f1259 0x29a408248a782fe)) (q (w 0xf2c2324a698212 0x17141d98af49a43 0xba403987769a4f 0x213c176824b0492) (w 0x83c1a081cb17f6 0x2a02107c213067a 0x27343f2866508b2 0x1ddc07383b28eef))) (q (q (w 0x165c2ae8421128e 0x5bc5838bb112be 0x1d4c2e280cf02d6 0x30223bbc91b139a) (w 0x257c48d89cd0fde 0x35ec23b807e9503 0x1d2c3a187bf0eb6 0xe4a03fc01501a6)) (q (w 0x23423b884f1aaa 0x32ba046c7570f5a 0x357c04d80c904b2 0x21dc031818902b6) (w 0x158c2b2846b011a 0x24e44608af50cca 0x18223adc07312fa 0xd0c1058b990c7a)))))) (q (q (q (q (q (w 0xf0c5a7832d068a 0x1d2c2868551014a 0x1ef43df849d0f12 0x147428f83b31782) (w 0x2a043ad832d8a22 0x4944eb8d5d002a 0x23042e2895f1a9a 0x1d4c01e897d1272)) (q (w 0x1df43aa89cd0fde 0x83c48d8855100e 0x1d6e1e8893112fe 0x28a400a80a50e79) (w 0x30942bc816d169e 0x23044498bb1068e 0x27343a9897d1272 0xd404b45799236))) (q (q (w 0x133c1e081891503 0x16d42bc81430b06 0x14420f89471a7e 0x10cc2ae80570842) (w 0x2bd4332856308d6 0xf44bf897d1272 0x15e62a187570ff2 0x266c30785eb16e9)) (q (w 0x15e428883b30d32 0x201c10787770eb6 0x171459a88551052 0x25fc1e889310e0e) (w 0x1ba4170420f931a 0x2fec65782ed0396 0xa441a0836906da 0x24c4009863914e2)))) (q (q (q (w 0x2ef2170c7c507a2 0x2fec65782ed0066 0x357c0ae834106f6 0x23443b80c50312) (w 0x35344eb8565019e 0x24e4460895f1396 0x158c4e6875312fa 0xdee57a86650866)) (q (w 0x13044a98d2109f5 0x158c1bd855b093a 0xdee4e687e515ea 0x5457e80450755) (w 0x4944eb8d5d0aa2 0x13042f5895f1a9a 0x266c5e0860f093a 0x147c1d98859154e))) (q (q (w 0xdec28885190a3a 0x1d4c3f78829100e 0x17144e68b3510aa 0x25f446083d11262) (w 0xb8448d87c50142 0x26340098639041e 0x33c2888a6e841f 0x2bd44ca8829100e)) (q (w 0x19fc59a885517be 0x20444e5899b1a4e 0x4c31c812f026e 0x83c088898d12fe) (w 0x2c1a08ca085c3 0xcc1258255109e 0x21dc0c480970136 0x158c2b2846b011a))))) (q (q (q (q (w 0x24e44608af50cca 0x54196897f12fa 0x1d5440380cf13ae 0x2f7c6ae87530fde) (w 0x17144e6877d10aa 0x24e446083d11262 0x4f448d803d12fa 0x14c026811112be)) (q (w 0x29410f8a64811b 0x2d3c2ed82f705f2 0x224c1a38c0117f6 0x5b400a808d0262) (w 0x246c4e68bdf0ea6 0x24c4009803d05c2 0x25f449c88c107a2 0x2361078111131a))) (q (q (w 0x26e28885090765 0x4ac09a89cb15e9 0x1fc03d846485c3 0x25f449c88c112a6) (w 0x5b44af8d5d17be 0x159461089cd0ea6 0x4444af8af50cca 0x171405a80bd0136)) (q (w 0x4c107808d0f8a 0x6b400a8d7680ff 0xbe410f816d065b 0x2fec2ed875305ee) (w 0xd1c4e68bdf1802 0x246c03f812d1126 0x2d405e809b05c2 0x171404687c50142)))) (q (q (q (w 0x24e446083d11262 0x5fc107811112fa 0x1fe4ce83d11262 0x13341db84e11009) (w 0x6840d186a6811b 0x83e2528d1e8137 0x2a3a170cd4d1211 0xbe43b0408d811a)) (q (w 0x1d5c3d68a7285f3 0xeae3038a7086f7 0x24822bcc0bf16ed 0xdc2024607981a) (w 0x28c445640378c5e 0x183e15c837e880b 0x18be05d80bd0d6d 0x248431cc5eb194d))) (q (q (w 0x1d6e416807e8dd3 0x16ea3b0c4a91b01 0x1a622ddc7a10692 0x271c194477781d2) (w 0x1ebe3d787a5071e 0x251a408c68511c9 0x291a2e1c8110b86 0x170c33c85c30cee)) (q (w 0x2166109833e8b87 0xad2456c6cf16c5 0x130c35b49c78cfa 0x107c2ab49d7852a) (w 0x291e16e87029463 0x1572537c0e91615 0x2f9a538c41f026e 0x17b62f681ab1b6a))))))) (q (q (q (q (q (q (w 0x2b3a518ca311605 0x29ce2948a9f088e 0x281a408c6771021 0x3112241c48312fe) (w 0x281e0c680f51382 0x2c0a553c6790291 0x141a567c3bb0972 0x14ac2f04b0b87b2)) (q (w 0x2f061f8850496ef 0x3325f3c43d084d 0x2fee083810d0576 0x2592600c731133d) (w 0x30264cc894b18ba 0x9601280210a19 0x2172398c7311339 0x21aa42ec17b02ee))) (q (q (w 0x170c6a68a5500f2 0x15325b3c5c316ce 0x2be2606c5c3024a 0x2bb46064ca1893a) (w 0x2d046064d1f960e 0x349e34886009a43 0x24ba66dccdb1279 0x354e4b68d2d82fe)) (q (w 0x22226aac17f1249 0x346c4af488982ee 0x170c6a78cd09a37 0x353e2e1882c99a3) (w 0x357e1da83b70b4d 0x358e092834919a1 0x317259cc5c31671 0x4946684aed95da)))) (q (q (q (w 0x35ee6aa89549aef 0x1fa45c7849d1a41 0x170c2b18675056a 0x1405b850a9b03) (w 0x1acc5dc870113ba 0x24ba285c4e309de 0x28dc6688c5d0692 0x20ea6c1c5c3166a)) (q (w 0x294c2a34d998b86 0x33446c187a68a8f 0xd4408d8cd08f4f 0x346e68d899499a3) (w 0x1cc459a8a37128e 0x360e6a785630b86 0xa626d0c48f0bc9 0x373c6c142998986))) (q (q (w 0x70c16a4d838b86 0x170c6e74db585ea 0x1e9e09287a69b9b 0x2e1a6e8c67b0ac6) (w 0x31144428ab10692 0x344a5c3c9690ac6 0x33c1f882e102e6 0x303424e85090a0a)) (q (w 0x2e1c3458d770692 0x28dc2b18cd112d2 0x170c18f8b351446 0x158c24e8c0c85c3) (w 0x28dc1708d5f16c2 0x360c6a78dd1166a 0x2dc45f42e18b86 0x2e4c5008ab0970f))))) (q (q (q (q (w 0x25a42b18c45024a 0xc3c6554a018b86 0x2ac64b48ab09957 0xb846bbc7351261) (w 0x184437e42e19a9e 0x31142858c328c23 0x1d5e2e187568a17 0x374637e86130d5d)) (q (w 0x1abc35883130531 0x224a5dccbb90e02 0x3262500ca0106a2 0x64c34585e50636) (w 0xb844b48a011ba7 0x28066a78d991b06 0x2d8424e85c31a41 0x158c6cc8a011abe))) (q (q (w 0x299c24e8c969403 0x311428588931726 0x353c4a3831f0ac6 0x25bc6cc8dd30b86) (w 0xb844b48a010e66 0x1412170cd831a9e 0x138c277850b9ba2 0x2e0e0128b829403)) (q (w 0x267c6a782e112bd 0x30044d042e19a9e 0x276446a88ca9343 0x15be2e1856e9803) (w 0xb82600c8d91801 0x27f43d34c978a56 0x25546aa8af48f4f 0x170c4fe85110f4e)))) (q (q (q (w 0x35566b189268f4f 0x355459a85bb1261 0x158c2e189fd0ce6 0x16ec339895e8b77) (w 0x325c17085630f4e 0x1e9e12b8c468b77 0x251a4fecd4f12dd 0x325c4fe87331b02)) (q (w 0x27f43998d809aab 0x28dc68d4d63992e 0x358c2e18733166a 0x158c64b89fd1aaa) (w 0x18d4019809e9aab 0x5f4435826d1ac7 0x62c6aa8af512be 0x357c2d585110ac6))) (q (q (w 0x169c226844b088a 0x325c4fe873309d2 0x16ee2e185bb05c2 0x16ea6aacd4f12bd) (w 0x16ee6e682e10a62 0x267a52cc31714b1 0x32845c74d818ce6 0x1fd26c1c999056a)) (q (w 0x252c4b28999081a 0x158c5218d810b86 0xb842988c970b76 0x2be4246889085c3) (w 0x170c59a8a370b86 0x200a3fac95f0b77 0x2d9c59a80cf146e 0x170c18f893b1aa2)))))) (q (q (q (q (q (w 0x14240678dba9007 0x27343a985bb093a 0x2d7c5da4a438b86 0x2734521875310d6) (w 0x2d2a401c8030b86 0x5ec4344b4b891e 0x141424e87f51242 0x200c0b985e507e2)) (q (w 0x282c2b18d4f1696 0xb8418f85a1141e 0x200e4d189308feb 0x200a4d1c3d915c1) (w 0x221a3fac7f51a9e 0x2d9e49e893b0f56 0x28dc4b68b171115 0x170c5218b351952))) (q (q (w 0x5dc4454a43948a 0x251a64bcca9124e 0x158c6a7895f1486 0x28ec5c54a438fea) (w 0x2dc35b4a3b92da 0xad4654c50915d6 0x1274284854701ce 0xc7c59a8a37181a)) (q (w 0x168c2d285630b86 0x290c3fa8a4505c2 0x28ea3facd4f12be 0x41a51dc5c31682) (w 0x1fd2521c0c501c2 0x1dea3fac5c31b9e 0xbdc3a2477b876a 0xfbe07583ee9aa3)))) (q (q (q (w 0xca41388cbb1469 0x4c62e87f10eaa 0x249c445811b068e 0x170c4b68955127a) (w 0x2d5450387749977 0x1bf44b48a0b07f6 0x2d7c2db4a078d9a 0x27c69f8d1f13fe)) (q (w 0x143406780f901ea 0xc3c4ee8a350c26 0x113415c837f0466 0x138c2d48b3d088a) (w 0x1894285849d0986 0x1b3437e89c11976 0xb843fa8a070ac6 0x20b4558450b863e))) (q (q (w 0x281c3bd86cd0a16 0x325c2e182e10fea 0x142e17087f5140e 0x31c435884c3117d) (w 0x2ffc3138b55056a 0x25a44e0831f0a16 0xb843fa86cd0dfa 0x16a639d89308a17)) (q (w 0x3702285cdcd0a15 0x30722dbc59d0b32 0x4c3418b610532 0xc7c2db8a5707a2) (w 0xb842858d4f1b1e 0x307400946258b86 0x307414c86ae8e77 0xc7c0098683056a))))) (q (q (q (q (w 0xad214cc5c31b1e 0xed435787f58a8e 0xc1c5bc48bf876e 0x1fc43aa83290682) (w 0xed42b18125181a 0x1cee2e1873a860f 0x257c39d8271060d 0x189414c88bf093a)) (q (w 0xa6628582e11a9e 0xc1e2e18b4116cd 0x18962e1883b16c1 0xc1c4af8a570b75) (w 0x282c52b8625093a 0xa6430182e10ac6 0x1fd465443079a9e 0x277c1f485e48b77))) (q (q (w 0xfa618f8397019e 0x2c3fb8175001d 0x5cc50e8ae102ae 0x179462483f10026) (w 0x1fc424083e902e6 0x251c4ca895f181a 0xc7c2dd849d0986 0x2ca312c5c3076a)) (q (w 0x1fc424083e902e6 0x26544af840d1716 0xc1c3bd8625128e 0x180c28585631a9e) (w 0xb8414c86d50da6 0x170c52b8d208167 0x16ec24e8d4f12be 0x1684369831f0ac6)))) (q (q (q (w 0xa6417080b30b4a 0xf444168a568533 0x142c05985a10532 0x3682059c5c305c2) (w 0x373c05942998336 0x27643fb40b38b86 0x1412183c8cf143a 0x189c30983c109c6)) (q (w 0x173461a82b50896 0x2ee418985fd1b16 0x27044b486fd03fa 0xc7c28580b30d9a) (w 0x149c50540b385c2 0x142e6be892087d3 0x25045298ca112f5 0xfa650783e88b77))) (q (q (w 0x2bd449881851125 0x273c49845cd8b86 0x158c2e6896e8c07 0xfa46a788030a22) (w 0xfa6059831f05c2 0x26c22e6c5631475 0x16946a780b312fe 0x16da1f4c2e107d2)) (q (w 0x295c2e645278a4e 0xb840598d4f0a4e 0x149e33985268b6f 0x16dc293867312dd) (w 0x224a293c2e10166 0x295c57a85b782f2 0x158c6a785c30b8a 0x149e29380b30a22)))))))) (q (q (q (q (q (q (q (w 0x16941bc8a2d1361 0xb841f480b30a4e 0x18a466a42e19aaa 0xb82293c2b507d3) (w 0x4a059c0b30a62 0x2b8c44242e18b86 0x17362e18921125e 0x184e2d58c45154d)) (q (w 0x31142d586830291 0x221c57c88908c4b 0x1cee2718ba08da7 0x24da3fac67f0291) (w 0x1b4a416c89702ee 0x170c59a8a37057e 0x1cc639889a08da7 0x12743698d831295))) (q (q (w 0x189415a873b171e 0x31142b186130e62 0x184c4af46d38b56 0x31143fa46d38da6) (w 0x2f3a369c6d30b56 0x6cc1248633148e 0x143419c83850466 0x4ec1f0805300b2)) (q (w 0x14a448d8d331ac2 0x2ac435586d10292 0x18945c984c30a52 0x16ac3698c450166) (w 0x280445641498c26 0x1c2a1c2c52912d2 0x1e42e189950d92 0x267c4a3889310ee)))) (q (q (q (w 0x5cc0a4819b12be 0x311430983851866 0x1fd42d586d30a52 0x289a0a4cc450b56) (w 0x1f2a1c2c28d041a 0x1f3455c45ab88e6 0x16ae2e185aa8c27 0xe1619e83850675)) (q (w 0x18962e18aed02d9 0x1424286849d0fd9 0x3ac55d46d38b86 0x4ac0d341d583aa) (w 0x1c2e6628a4f00b2 0xce239dc52b0bc9 0x184c4ed812b034e 0x73c17146138f9a))) (q (q (w 0x16aa0e7c29319b2 0x2be44ca45ab82fa 0x1cc42b189470f97 0xad43f48b8f093a) (w 0x370a3f6cd4f1b32 0x1fb44af47f5862e 0x268c30947ed9a9e 0x2fac37e483b92d2)) (q (w 0xd040a98d1307f6 0x1a2c2cf85631076 0x20ee2e1852912d2 0x142463e82711a1d) (w 0x215424e874f0d6e 0x20ec4cc890715f2 0x25a434582b50ac6 0x251c00985c30a52))))) (q (q (q (q (w 0x36643f680b31236 0x20ee2e181491a9e 0x2b0a456cd77133d 0x1c2c343815117de) (w 0x54615a83ef13ae 0x1a2c0a888ad1075 0x1fb448d852912d2 0x5246a78d990166)) (q (w 0x1a1c5dd861282a3 0x5441b181930746 0x246c474852912d2 0x1fb405981491a9e) (w 0x1f2a0a8cd99056a 0x357c2988b61093a 0x1fb40a88947115a 0xfbe2b18d4f1b32))) (q (q (w 0x2eec1c2814b0745 0x23941b186131972 0x5442d383bd07de 0x524059891b11d2) (w 0x366415a87e91a9e 0x4c33f8d550fda 0x13a45b041498b86 0x13bc5ea414b89c6)) (q (w 0x364c4b7415189c6 0xfbe33c891a877b 0x1f2e05985a785c2 0x16ea3f6cd4f128d) (w 0x25644c2892b0e72 0x1e6c06787988b77 0x12743be83f30d6e 0x26542e1856315f2)))) (q (q (q (w 0x265a3ccc2b505e6 0x20ee2e1889515c6 0x200c41d87990b99 0x27a22ddc5630b76) (w 0x16ec4af45cd8b86 0x36643f68d4f0b3a 0x2b8c48045bb8292 0x158c2dd88f71102)) (q (w 0x170c6a788030fda 0x28dc0688bec8b77 0x2f7c6ae83eb0a3a 0x170c2ee8af5166a) (w 0x24ec4a488870232 0x224a2eec93d127e 0x170c59a8a37162e 0x17723ccca45132a))) (q (q (w 0x13dc49e88f30a16 0x1e644af450b948a 0x1a6c2dd8d4f0a16 0x142e2e18dcf0ac6) (w 0x16944d186130025 0x1f2c1b78a2d17fe 0x142e2e181490a16 0x23e22ddc17f12e1)) (q (w 0x35840d345dd82fe 0x1aac2ec833b0426 0xe8a0d3c3650986 0xa5c5df8c510206) (w 0x2cf40d38b610d6e 0x1a0c2f7814b0e46 0x142c1b28a2d1416 0x170c00981490f96)))))) (q (q (q (q (q (w 0xfec35486188207 0xe8c2f281d7079e 0x151c0cc89a302ae 0xedc1eb86830cea) (w 0xd9451683b5153e 0xd945e385d8834f 0x28746a2838483af 0x353c343819902ae)) (q (w 0x2a7c0d382b50e46 0x28b408183b50ef6 0x52428587cb06ca 0x69e2e18af68207) (w 0x40e2e18dcf0205 0xe8c407822d19e5 0xd940c58b431346 0x28b408185a517fe))) (q (q (w 0x5243e5850b06ca 0x8b62948a068207 0x2ac21e7c1f50035 0x1b3433c86830a62) (w 0x524081822d0ef6 0x36ba285c5c30026 0x4bc0ac45478bfa 0x268c07880f50352)) (q (w 0x8f451a829716aa 0x18ac6918c3f056a 0x28b45f486fd0c4e 0x4a11ec6cd06de) (w 0x169411e85530bde 0x170c1b78a2d17fe 0x16942d185a10542 0x5243e581030a16)))) (q (q (q (w 0x293c5e28cc48207 0x1eec4eb8b2704f2 0x293c02c8cc4847b 0x142e34186468543) (w 0x2a3413c82a10809 0x142c15a8687164e 0x1f2c11e829309ee 0x1854547423d8206)) (q (w 0x130c06f89d70bda 0x40c11e80050012 0x28b44d183c0847b 0x8f42d2836f0e16) (w 0x40c0a487cb02a2 0x54433f864682a3 0x7961b681e482a3 0x1ec44e082ed071d))) (q (q (w 0x152c42187f10a22 0x1abc59e849d0682 0x6146cc82b50296 0x1b342b188830ef6) (w 0x243c48c840d1212 0x8b44fd89111216 0x170c059814902a2 0xad416d8a34830b)) (q (w 0x270437e862716aa 0x6142d28bff17d2 0x5240a886cd0206 0x170c6e780b3122a) (w 0xdb40e785fc8167 0x7540d582a106d2 0x1b345ea84c31736 0x73e41b82e4830b))))) (q (q (q (q (w 0xad40f28cd91382 0x2e6c1498bd5030a 0x19fc15a41858d9a 0x32743418dbd03ab) (w 0x2cc18483950026 0x40c0a886cd030a 0x2172009c5c30292 0x2ce0b985e50926)) (q (w 0x4c5b0814b18c5 0xca43cf86688207 0xbb413889e28293 0x5460e98b3b05d6) (w 0x5ba0b5c5c302d5 0x170c27d416f8b86 0x7962e185d2830b 0x5c20b6c5c302d9))) (q (q (w 0x170c2a741718b86 0x8f62e1854c845b 0x1752150c5c30a95 0x170c2e744058b86) (w 0x13fe2e184fe89f7 0x13f2280c5c30a01 0x170c2a844fd8b86 0x117e2e1845e8a17)) (q (w 0x1172230c5c308c1 0x170c231445d8b86 0x152e2e18a5488c7 0x2bca2a6c5c315e9) (w 0x170c590454f8b86 0x154e2e187b28aa3 0x1df22d2c5c31375 0x170c42a45cf8b86)))) (q (q (q (w 0x17562e18b348ba7 0x1cba2f6c5c31399 0x170c56046158b86 0x18ae2e18b508c33) (w 0xaa2323c5c317bd 0x170c5db42a98b86 0x1abe2e189be8d0f 0x1232385c5c31505)) (q (w 0x170c404448d8b86 0x1cbe2e1880c8e47 0x2d3a3bdc5c31091 0x170c332477d8b86) (w 0x18ee2e1863a8ccb 0x2f723ccc5c3109d 0x170c694479f8b86 0x13e62e184f88f67))) (q (q (w 0x357221bc5c3086d 0x170c2ed47cb8b86 0x1fc62e18d6c8bb7 0x369a404c5c31b71) (w 0x170c5d9480d8b86 0x20ee2e18a5e906f 0xf42421c5c3166d 0x170c3ad43d18b86)) (q (w 0x8662e182188eb7 0x353203fc5c300fd 0x170c1bd48498b86 0x170e6ad85ec86f7) (w 0x239a081caad0205 0x1f9427f484f8cf2 0x73e0e786b490ab 0x1ad653186d11b11))))))) (q (q (q (q (q (q (w 0x140245fca371785 0x44452048cf8796 0x10342dc895091cf 0x24566a28d468b73) (w 0xc6618c8313195d 0x31441b283130599 0xc4c51686be9283 0x31441b28c571282)) (q (w 0x250603c816e8d7f 0x307a4a8cc0308c1 0x1c024bdc9d51352 0x10124c2c30318da) (w 0x9224d0c46d0ace 0x26ee109813715ae 0x5b24dfcb550c65 0x2ac3da49cd822e))) (q (q (w 0x269c08749cf89a6 0x269c04f49d782b6 0x4440b849e3820e 0x27ee24085ce93d3) (w 0x213c4cd49ff82e2 0xa6629d8298909f 0x179a500ca230ba9 0xa446644a07962a)) (q (w 0x74414881a4941f 0x1ada0d2c2e905ca 0x19fc4134a3b8bde 0x6fe0df8ca6948b) (w 0x2a4c56a81b3179d 0x294e25281a6948f 0x142a52ac46b08b9 0x8e404f4a5f894a)))) (q (q (q (w 0x81c58942398466 0x1e8451b832b0a16 0x1dac1e683c50ae6 0x1e45da86fb0c4a) (w 0x202a2b9c40d0232 0x353c45646258bd6 0x1f54240816c8df7 0x16a62d4896e8fab)) (q (w 0x257a405ca1919ad 0x298e4a988ad894a 0x2a0e18e831519c5 0xcf2549cc110599) (w 0x9ec48d4aa786da 0x285650a84fc9573 0x3172560c25f05c1 0x353c2d44ad78fde))) (q (q (w 0x353c29e880295c3 0x20444a34ae195c2 0x2bb66e6899495c7 0x2632579c0f51381) (w 0x2bcc2864af58cf6 0xf2c57a4af38f82 0x10344ca8af312a6 0x1dbc1e189f108be)) (q (w 0x1b2403c89f71482 0x63443b8c6b1126 0x200c40886fb1a0e 0x5cc2ef846b12fe) (w 0x257c2d48ae10bc2 0x2bce1b68cae9483 0x200c37d81e30e4a 0x2b8407a85e083c7))))) (q (q (q (q (w 0xae45734af58b52 0x239c2ae4af78db6 0x2bd42868aa30786 0x21dc2f0817308d6) (w 0x2b842ef897f1892 0x2a72473ca410b52 0x239c40e843d1b9a 0x2bdc65784ab0d9a)) (q (w 0x1bec52088031022 0x239e2d48ae10bbe 0x1e840738a7f1205 0x2ed401d876b0216) (w 0x444058891b0272 0x20741a0837d06da 0x2dbc21e87270aba 0x266c36d8497195e))) (q (q (w 0x239c4e087011932 0x17840b988031022 0x312443b86fb1482 0x16a457085df12fe) (w 0x42c07281ae8273 0x20741bf80b114e2 0x10f4393855d1062 0x32640ff849716de)) (q (w 0x20440c6831d0e06 0x6d42d485e10bbe 0x2b840fe86cd0366 0x25fc62488030df6) (w 0x29042d48ae10bbe 0x78c30740b18272 0x2b9c255870103fa 0x1bec0588b090db2)))) (q (q (q (w 0x16a44018ae11022 0x33408340b19482 0x4e66e682b48217 0x200c51e8d430c4e) (w 0x25fc2cc858b1416 0x1bec2d480b115c2 0x78e2f58aec835f 0x158c30d862515d9)) (q (w 0x16a4058858b12be 0xdfe4c6899b0df6 0x265420685eb0c31 0xdfc37e86b91b9a) (w 0x158c4018ae1131a 0x266c531895312be 0x16a4058858b035e 0xfca0d7cd990df6))) (q (q (w 0x1c0c2ce849d01ea 0x2b842cc87c107ea 0x20440098bcb0eea 0x200c4bf81af1416) (w 0x1bec2d480b10b16 0x20ac0f186a086ff 0x1b241bf823d0fd6 0x266c2d0895f0ac6)) (q (w 0x1bf435c8bcd131a 0x204400987c107ea 0x16a450585990b16 0x2b8440181af12fe) (w 0x2c66a786fb0162 0x6be5bd8c710df9 0x131a0f1c9f5156d 0x28fc5da437f98c6)))))) (q (q (q (q (w 0x1f5422f44ab88be 0x16a66a78ae2898f 0x1d5c40c40b18162 0x1866252823c8c1f) (w 0x1402312c58f0e49 0xf2430446d9894a 0x1dd66bc89208df7 0x18ca3eac57519a1)) (q (w 0x15d43cf45398a72 0x1fae3f285008f3f 0x117a401c177110d 0x2d342ea45b98b72) (w 0x142c2098d589033 0xf1451b85710ada 0x216c2ea8af9079a 0x17d43974831881a))) (q (q (w 0x68c32248e78bf6 0xea441849f5833e 0x27d4252885b11ce 0xea620685d5102a) (w 0x1402418c19311c1 0x239e285817108b6 0x173a4facc9b05c1 0x167c6b34a3f97ea)) (q (w 0x298e1b1833c9483 0x2a765c2868b1b3d 0x27b601780e313d9 0x792551c7570f59) (w 0xc5c5a14ab78ad2 0x1ac245809e95c3 0x33627880cc8917 0x42e1db83f90215)))) (w 0x18521fcc3130f39 0x2fc14e44f1902e 0x2b8e29d8b4a8f3b 0x573cd071416))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1094496220117393614),(13,76473745663680668939780273),(17,101167351849095),(18,118761685377159),(24,7969898751338625532039),(27,4888595568657767060404891605606545),(35,30225064172449968842620944),(39,6494024117452704669832),(42,9335174029561080512725),(46,130305953980587),(47,66800715464475091397607563),(50,58337054090517623562469515),(54,869297544769167533),(56,626464157735231702525732356240),(63,74962256289190918019350625),(70,599232500292500697545736077446),(77,203417369329699),(81,8966104026352293486731),(86,1139516821147566234),(87,65289816507438526505386120),(88,1572993),(89,8892344072201887555617),(99,7859258829188887658643),(102,995394484165582994),(106,53199119357155448965939336),(110,14462634693044599930886),(129,569521335145023207765188395208),(133,517519691585273118271655264392),(137,15089733908563463725062),(138,990912328102273181),(147,118761685827767),(148,1825580289944514897476308764278790),(156,1884387),(158,119859250954395),(159,1026944424327389391),(164,309521584070553912365539541018),(165,8486497687635838484680),(168,38385170492571267276562905856058064922),(171,123709555220649),(181,157232310468630),(182,157232310468622),(183,157232310435854),(184,157231907782670),(194,1540279456911474758),(195,986391685037965469),(210,6899911046515867697290),(211,576511335945879578),(212,98416089710726),(213,124804368777350),(214,14905419600110310195234),(215,75264635367604908268863694),(216,95117554827398),(223,896375582583990803756034416682),(227,38689869442725882091987023),(228,1324114368224616454),(231,604188189753717388217981264050),(234,15436898479),(235,76472601740338977031028882),(236,599232499111769452597506064552),(237,1035927981128999046),(238,1121529912375042229),(241,9335137994166656237728),(242,12987084341976316444704),(249,1080992019110232231),(254,136905573990569),(260,19949416044135956002979846),(261,1342130966025822218),(263,111829881547431942942285874),(264,1094498968963309715),(268,1117019164378587264),(269,579413066993516285054074077322),(274,212523165492200682788326650029407069528578917757329434),(276,1135043461982617789),(277,68457777383735339923533166142359355421),(278,1558296054712582170),(283,8855504605810728960144),(284,7674696810111240904840),(286,1558296054712647706),(287,7121289990348647784615),(311,68915892990005414580166795),(313,2028404386284037923462673126735878),(316,136355885326525),(320,11289920813158069854226),(321,282270278373146871828672757766),(323,101167352160403),(332,123708548587665),(333,1089973376620331187),(334,1089971177462849682),(335,1089973376486105234),(336,1558296054712647754),(340,1504253408134668358),(341,123709488152726),(346,15705358563),(351,1558314196654506013),(353,1094502817254269082),(358,8929070911221921120426),(368,174),(380,96718788480624495413166097),(381,74957828291419568188260392),(382,297135834935421606908995633186),(387,76471679322055653377318940),(396,1121528261564113068),(402,57491443542417847953778846112267059206),(406,16616688715104353277841031299877453839),(426,114859759342597481028821024),(445,626464155521392690510996897824),(447,599232500292505204447992463560),(448,41875144472763757057525538908229812372),(449,9298010295746184970396),(450,73450656103665879947215002),(452,1026942225773822109),(458,139104932995265),(459,32342160285471893740584982),(461,1139534415481422026),(467,1139540462862344349),(468,38690238431659348105814095),(469,6936818045462168944774),(471,224308023345251),(473,1117024664017354841),(478,138554573062273),(479,297140974714950986839901093940),(487,76473745663680668939722921),(488,136352395354240),(489,8929066404872709161106),(493,1040449725517127830),(500,75264635322574957832405161),(503,12483682362),(505,8412710711340798935190),(508,1121529913448865973),(512,134704738697353),(513,1049431081818857606),(514,12987084341976316379168),(521,1558304301049856011),(522,9187577558973266985127),(523,12175328519691929477130),(524,1139531116141191322),(532,623997044361322215168565248160),(539,4612122915974116999197),(541,38689205305894383684870173),(543,869295894763380881),(554,76171513983568989845381297),(558,1504246261309063238),(559,1504246261309063182),(560,1504246261309030414),(561,1504245711217672206),(562,16107561038),(573,1026944424662933711),(574,1026937277300465809),(576,3547423),(577,1013431426891784399),(580,68917073721255861844885649),(581,72845344589573134576918664),(582,12765561280206010277917),(588,1080987069898670224),(589,7969898751338625532049),(597,24181431311140195959709710),(598,12470404365078758055954),(599,12470512451469814947858),(600,12470512453668838203410),(611,2951834876848168452110),(613,599233709255209296722970951818),(621,1058448728716075162),(623,120410617782426),(627,5111783787408652625982233968566452),(632,2973824),(633,1135039057962213437),(634,1139544310817661085),(636,38689205310399632579715104),(637,12987084341976316444752),(638,1540279456911474710),(639,1540279456911376406),(640,1540278906820018198),(645,1558295504352788506),(659,75264635336085756714516649),(662,9187568539678377894089),(665,123709823844545),(668,75264487757631218826027176),(671,136904500256972),(672,9150634522432981614804),(675,76473745663674068514472104),(677,70370891841550),(678,576514084792107040),(679,563016481593032760),(680,1288061931168702486),(681,576491542320398358),(687,1139547610493149365),(695,576514084792041504),(697,145657470238023673188372106724925820346385),(700,116010826260627),(702,123314123386407213708361757),(704,2028478672963555933725056765018140),(705,2515266406971510306941989988876316),(711,1139536064883155144),(712,8080633258976881098892),(722,576527280542253112),(723,1523770),(724,78),(725,4722803382616337235985),(726,1094495120471548054),(729,563013731606028348),(730,12987052816778052313120),(731,131951865110561),(732,827014676889547573699134742542),(733,1117015860943790113),(734,1121523862846480534),(735,12322888959833724805134),(736,3247018808627060539418),(737,576510782230208526),(741,1040449725516931207),(742,544971292731113504),(743,3539072),(744,116009685147786),(745,3440768),(746,3408000),(747,1135044011537080521),(748,1139516821147631786),(749,576493741612023834),(750,1008906376451637281),(756,37480722140563735033741346),(758,3506304),(759,1859759),(760,626472622208523650349258932396),(761,136355885244595),(763,1693423836756484184),(766,124806650757288),(767,1819518574713471015),(768,1008905284121591904),(769,1080969474154668091),(770,1121530462131069129),(771,8486466157489234174016),(774,626472622208501129055070486728),(775,576496490189815840),(776,1121530463137849560),(777,8965964399368870273158),(778,3473536),(780,12765664863547799822362),(783,13208413748962376736809),(784,8929066404873044705419),(785,108816532174561988472799270),(786,9335151504965135564988),(789,576493191252230170),(791,133605830647955),(793,1080992019110232232),(794,74962293209714411527602344),(796,109412029908202684592807978),(797,63145347830456800377835441619514777626),(801,76473708738656327737770163),(803,70370891874326),(804,12322906976431257542726),(806,828762946549137542),(807,124806113878154),(812,9335115471767922434203),(813,32947139636544433371283490),(814,1639378441399263276),(815,15089733922307694616582),(817,1540279456911474743),(818,544988887132012576),(819,3813556050980778230162225634697355),(820,14020088512500852293692),(822,1135039063399416012),(823,1135039063399415980),(824,1080994218401956012),(832,9187473962985214705800),(835,100954161410918086504693774),(836,11806479223652350337056),(837,1026944424931295389),(838,8412728726288929980573),(839,102816485294234),(840,7121217923956435853345),(841,1035926881885814886),(842,1139516820879220896),(844,8966144560948835467414),(846,118210788769875),(847,940873120095320660024565923891),(855,576514084523606048),(858,5050921699085469258634026959601832),(862,118761685434439),(863,626472924439766858985140256943),(866,16175120611),(867,9187397382547881304200),(868,131956026343451),(869,921139219441970303187357696050),(873,534855082268526168386226962446),(876,12618090910408099020822),(878,9335169527061367193780),(879,1135041812513841332),(880,1135043461982617785),(881,1135043461982617780),(883,819754099772031030),(884,7342742365850772844723108072390698),(890,986394433816969373),(891,106114953126033),(892,1094495120404390089),(893,13208337187768711700553),(898,136904298733751),(900,133605831155925),(901,562985691509047338),(902,1135041812513849533),(904,4237315833064303522959802078134545244209348674),(908,1396163716999208998),(909,1139547611231748280),(911,123158188392481),(913,4722884455657577693222),(918,10551947485560401297437),(919,576524531696156754),(920,138555110064257),(925,123709488234656),(926,14351864145614343323654),(927,13651153631026661179442),(928,14499438098204019736582),(929,14647012050793696149510),(930,14315123789751604543522),(931,2312442300355490579888528234397714),(932,14942159955973048975366),(933,15089733908562725388294),(934,15089887040847405711394),(935,3449143),(936,3481959),(937,3514655),(938,3547451),(939,3383424),(940,2269453),(941,9150620989088540393569),(942,8412728728488691105946),(943,8929093428670369226921),(944,19109680895795185690677187267669344262),(946,3416349),(947,3514653),(948,3383583),(952,136905573982392),(953,1121502422705299632),(954,9150512907648506642489),(955,73450656243292862095245459),(956,14794739135668052885538),(957,563016481593065532),(958,576493741612089370),(959,990912324880752787),(960,916151800548492188690220367922),(961,869298093920854161),(963,1751932143837470730),(966,1288077325875019790),(967,282280554095039643588122443794),(969,10551929466763845304337),(970,1121502422705299616),(971,2332704912893443004169322554933270),(972,576496490458251296),(973,3547447),(974,1089987120515678387),(975,8458366497383761163933457907425306),(976,3416379),(979,1121502421832769696),(981,12765583798204147130397),(983,8681324441756734285428465414176794),(984,3547457),(985,4722884455657577725994),(986,2028448957264014187361744988487686),(987,3187043),(988,14647165200672710262850),(989,1974499),(990,14942313105852063088706),(991,15052993570294320398402),(992,8929206035155875692742),(993,8929264569304701395113),(994,131951194357894),(995,1026942225639629000),(997,4722803382066446860314),(998,846779546028187787),(999,1085473625619144864),(1000,1139539913106366621),(1001,3514703),(1002,8965694149300729634845),(1004,130306826453197),(1007,981904030141407378),(1008,3449175),(1009,8412728729038447386839),(1010,3514711),(1011,1094477526137757862),(1012,133605831188693),(1013,1932092074401251350),(1014,1687630),(1015,3514715),(1016,4722884429816101527578),(1018,869297544232247453),(1019,810742502202245148),(1021,3514721),(1022,1116972981198831736),(1024,1053941280395296874),(1025,927827290380312609),(1026,69521204589668203077222534),(1027,3449191),(1028,9298276038914215706680),(1029,10588949044705781800982),(1030,846820508149126327687409426454),(1031,1139516821147689132),(1032,207),(1034,3416427),(1035,3481963),(1036,576524531696025650),(1038,8929215044004330766538),(1039,7969817691493806293137),(1041,1288077325875019802),(1042,623997044361407791257462669479),(1043,8634062630277010899082),(1044,3416435),(1045,3449203),(1046,1135012669683630113),(1048,1013416031312847005),(1051,106390195055573522660458525),(1053,576527279736946744),(1055,3449209),(1056,41875225666782005104206695762565955729),(1057,4722929486155286315037),(1058,4722803380417313587217),(1060,576510784042172438),(1061,563003285842886688),(1063,1982578),(1064,65289669010057027776749704),(1065,1094495670428688586),(1066,1932092624492609558),(1067,576509136654090295),(1068,842270998598467723),(1069,38688983926947801589170246),(1070,85771571175457),(1071,1121529913046376658),(1078,123155772473377),(1086,76472970675220451356410024),(1087,1094478076094881962),(1092,981870486714064929),(1100,1013430876330533009),(1101,940909693458729988909940834361),(1103,106114684625056),(1105,837768498281513018),(1107,7084207325725359611937),(1109,927840490828922958),(1110,1080983765054578771),(1112,981883686357368922),(1114,1008886590141939808),(1115,7822338331537795268742),(1117,133605831123122),(1119,15385147566257166999581),(1121,106114214789265),(1123,1117015867454570701),(1125,1135006073687965820),(1127,12618036865013211848726),(1130,12953493661),(1131,1753174),(1132,106114483200145),(1134,1094478076094660755),(1136,869295345544462493),(1137,8117414157133615882380),(1139,7018560560291902968519433935601686),(1140,1121529913046163637),(1141,103366643761299),(1146,9150593984536427307062),(1158,9150593984536695742522),(1162,68916815340722098231640220),(1184,1288072926284922897),(1192,100953275899579284265820174),(1204,16711983320),(1211,4722776353871411855374),(1213,316950432346520495366154223630),(1218,1121515066753458342),(1220,8892357587952868163744),(1223,8929260079443331440723),(1232,106390194929469433955590176),(1233,1026938926232313991),(1234,544755278406032920444406988938),(1235,125359158403281),(1236,2629919),(1237,10551947485560669921312),(1238,102816283074587),(1239,1008908577555570715),(1240,125358889951436),(1241,12987084341976047943712),(1242,1585320401054597185),(1243,1035947773545725979),(1244,2892063),(1245,542274261241364605049249054859),(1246,1139544862318362829),(1247,8855486620552029077654),(1248,1139547611231617208),(1249,72538648572195291275821096),(1250,73450729886136376067539078),(1251,15436898511),(1252,4908907692751813283123541860581536),(1253,1080983767806124125),(1254,1288061931168702478),(1255,16617236416925606785221221818539524102),(1256,101167351095319),(1257,851282596369686674),(1258,1288079525166710798),(1259,4624906904185493513141224045904008),(1260,12953395345),(1261,1094477525801844870),(1262,837771247731761298),(1263,118211527385238),(1264,106115288629302),(1265,4624936612328584691510067147669640),(1266,136904768676024),(1267,1139547611231568050),(1268,157240564826126),(1269,1139513522008596634),(1270,824251651279978631),(1271,2892097),(1272,3481935),(1273,4722848418062922276878),(1274,9187577558970179969191),(1275,1288079523354746894),(1276,2580767),(1277,2351232),(1278,1835104),(1279,70370489188366),(1280,3121280),(1281,1134987379708313724),(1282,76169447916704787734986908),(1283,8412728728487953268896),(1284,1139536065151492256),(1285,1139536065151606984),(1286,1139531664957218976),(1287,842273747041968275),(1288,76473413397076021429518480),(1289,16980418780),(1290,1292581477406097430),(1291,623997044361407791257462661287),(1292,2547999),(1293,869290946961080477),(1294,1139516820342284448),(1295,1040432131183337622),(1296,9335079442422691348680),(1297,3416445),(1298,9187451432340479443080),(1299,1026919683100868776),(1300,14315123807345938333762),(1301,869297544769192109),(1302,16980418748),(1303,133606032556210),(1304,8634067138824709456011),(1305,869298093920878737),(1306,1139547611231699122),(1307,3416411),(1308,2842967),(1309,133604757094575),(1310,1139547611231748312),(1311,576496490458316832),(1312,68009641239055374371422353),(1313,7969961801733878472840),(1314,8080619773467974385802),(1315,41874576557865098696580131602163679366),(1316,1085473624679514269),(1317,1134992872366907451),(1318,1094477525197996179),(1319,1094478076094898330),(1320,8634085096041432768608),(1321,4722884447410435317786),(1322,1504317179809054790),(1323,136355549806721),(1324,106114617516192),(1325,8486484108109022879815),(1326,1666430276136091730),(1327,12765664862997775466522),(1328,102816753819802),(1329,869297543829495962),(1330,2028404384168011861222355525255174),(1331,86447051553017398090276943),(1332,55616786528940122130481286),(1333,13355924648406880313355),(1334,14020088509751603503133),(1335,69521315270132644193656966),(1336,990912328303599755),(1337,626470808303217832652583919825),(1338,76171514204269013838307544),(1339,986406529451647123),(1340,1103514961828012178),(1341,927843788289327131),(1342,11806479192865622065184),(1343,11585073225236054728730),(1344,7674750846158937112716),(1345,1121521663957369003),(1346,1080977166776803345),(1347,9335151511563212128465),(1348,108208048306936699987705926),(1349,5132063722038993922395282962063532),(1350,968374537145409671),(1351,8486470663288824971398),(1352,1094495120404332698),(1353,8929070911222122463402),(1354,1058469622188753101),(1355,7084252354570109820987),(1356,118211594215559),(1357,9335151511560124752044),(1358,1085492869622661277),(1359,1026944424662982860),(1360,968389382498336903),(1361,2629760),(1362,1121521666642092236),(1363,1139513521673158810),(1364,1094498968359362743),(1365,12618090910408166268950),(1366,1026944424931451080),(1367,12618090910408166268998),(1368,9187577558973267247304),(1369,106115020226720),(1370,118207567044691),(1371,106390195055573522862243872),(1372,1080966172868272179),(1373,1094477526070509718),(1374,123709555318944),(1375,7261870236196289693586831184281622),(1376,16174686353),(1377,1094477526070542490),(1378,869297544030929050),(1379,106115221528736),(1380,68915893012521213693763723),(1381,123709823721632),(1382,139104060407869),(1383,8966171583096624423118),(1384,118211594018951),(1385,990912329109119178),(1386,9298023808193931911324),(1387,15827788350986566361114),(1388,1139547609419415733),(1389,98416425255046),(1390,1121530462131003561),(1391,1121502422369714342),(1392,106115422822557),(1393,15101141137),(1394,1094498968963555482),(1395,139103523578001),(1396,118211594494102),(1397,8966135548799832473746),(1398,1966186),(1399,114852675792886373519163437),(1400,1013430876196315281),(1401,9335133469124001693864),(1404,4722848418613416312911),(1405,563003285842837578),(1406,2028466290842674116885172300431366),(1407,1292566082363932698),(1408,1121520016703504534),(1409,8634067138824709456076),(1410,11806479192865420607517),(1411,1288079525166710806),(1412,8855450584058294812829),(1413,7969961829224621981831),(1414,12282306695),(1415,106115490054301),(1416,9335169527061367455956),(1417,2028466291749516060052333485178886),(1418,125359426838732),(1420,8929061901822569136274),(1421,134702725243050),(1422,38689205292379183065022486),(1423,123709488210080),(1425,12765709902292852490266),(1426,1094498968963571890),(1428,1094498968963571893),(1429,3209985700644520198170),(1430,61057026490673648194666635),(1431,76473524289237686672859340),(1432,1035925232752582790),(1433,73450582456316567458594962),(1436,562985691509030944),(1438,76473561110659443088392348),(1439,96718788228419618752167965),(1441,106115422945437),(1442,123709823844433),(1443,15369437304),(1444,9335151511563212128460),(1449,11437499272096421175334),(1451,118761685926023),(1452,106114684551225),(1453,123708011675829),(1454,901329760961706433388141428779),(1455,119857236893723),(1456,8486475169637500305608),(1457,616567892894588977933727752392),(1458,1121520017039089872),(1460,134706416558269),(1461,1139547611231699154),(1462,1288114711418036256),(1464,8855450582408893153424),(1465,2515308503280075497729613917339700),(1466,16107561066),(1467,123709823836320),(1470,1089992620221554834),(1471,1121502422369616022),(1472,1139547611231781084),(1473,65289927295978363696545927),(1474,132506252288160),(1475,102266997989527),(1476,68917073748281311054004381),(1477,1558296054712582203),(1478,1121517817747382456),(1479,9298276039463033012434),(1480,13651113095330943262770),(1481,75264118786712700272099528),(1482,118761685926035),(1483,118211594051673),(1484,2454431560583041301546289728946210),(1486,986403780672577675),(1487,1396163716999209010),(1489,120960977551443),(1490,1012721393541574235948188811274),(1491,16617114724944771795730637837180223498),(1492,62871706699349633019265160),(1493,131951864799259),(1494,132504104665233),(1495,869297544366366874),(1496,131953878859803),(1498,1288072926284955665),(1501,8412584591307564245127),(1502,6789108966739850436744),(1503,68915892971992665942253714),(1504,972895731106586825),(1505,12765709907790410670109),(1508,8633918497494601515146),(1509,1089990971021205705),(1511,55012618834602977764950150),(1512,1085491220019650705),(1513,123708816728209),(1515,12507189738243388162054),(1516,123315045737123898500644930),(1517,1540294300318351379),(1520,900811744359817350),(1521,981886983817609243),(1522,9187573047126564462797),(1523,1053957225595887754),(1524,1121521666105204940),(1527,842269349062525062),(1528,6936818041062713081990),(1529,133055739748507),(1531,864790096045736000),(1532,136902151110816),(1533,65289816399338940637790344),(1534,1139544860908806301),(1535,1139536064882999453),(1536,1135013219506724988),(1538,2028466291749552967052931537059858),(1539,1666466560019808338),(1540,856730678146176996341057290266),(1541,8080646800015084404883),(1543,118761684885527),(1545,76473487157030168680571050),(1546,9298280542513911234761),(1547,995415378779332754),(1548,833262149740863630),(1549,8892321555856643178700),(1550,134156727500975),(1551,96718788498638895130804256),(1552,968389380350853254),(1553,75264598406562216347639958),(1554,1288082823701569558),(1555,8301958174457740894356),(1556,73450730012249808406995078),(1557,55919534564749182701256838),(1558,6936682921528617214092),(1559,73146948904731627220058258),(1560,846779545893945483),(1561,76170628652458287555674268),(1562,1139547611231781052),(1563,7600878270131204579382),(1564,8486321992267675230262),(1565,869297544769216672),(1566,2028466291749516073564784185065478),(1567,9335151511563211866284),(1568,626471413208682846405227020459),(1569,1013430876196044941),(1571,1121502421899878560),(1572,1026944424327389329),(1573,1080994218401956011),(1574,990912328102027403),(1575,1139531114798727325),(1576,1139516821147680944),(1577,914332989407846546),(1578,1139547610761617589),(1580,1094498966614499475),(1581,1914089222441812010),(1582,12765628834750780792858),(1583,1085492868750647441),(1584,990912328639144093),(1586,1414163272303001629),(1587,123708011643056),(1588,869295345141883040),(1589,1080981022584717456),(1591,9039773892012980691111),(1592,8597218685024632193230),(1593,1139516820946280621),(1594,8929061902373466046630),(1595,68010047103455441596784774),(1596,14020088509750865256508),(1597,136904298733756),(1598,1121514518809747640),(1599,136902151200925),(1600,8412728727934975844506),(1601,68917073743778261719703712),(1602,8412728725739174199456),(1603,9187451425743409750152),(1604,193138594659002634868287946758),(1605,1135030261869674529),(1606,9298276039463032750258),(1607,73146875099735434166681735),(1608,120406858768467),(1609,13208386729564038815782),(1610,1139516820879220912),(1611,123158188490785),(1612,136903225057464),(1613,75264635363083714307678375),(1615,125359426347153),(1617,103366643605651),(1618,1116991675178483832),(1619,13355924648408021327914),(1621,136903627563186),(1622,13651113095330339184727),(1623,131953476337832),(1624,8412557571359201657000),(1625,1026919682631073959),(1626,1135040163111444597),(1627,15680196381248863199246),(1628,1121502422705234089),(1630,1099011914909573335),(1631,1094495120471548039),(1632,1058466323049701515),(1633,68915671624569631903293594),(1634,1094478076094898346),(1635,76473708765672976156090523),(1637,846779546565165203),(1638,626472622208523650349258932401),(1639,120410617364555),(1641,123708011577513),(1643,11437499272096421175318),(1645,1008919579114192929),(1646,1139531116342124698),(1647,1094495120404078731),(1648,846779546028318867),(1649,1026919682631098536),(1650,12470512453119216607250),(1651,14351864159359312551942),(1652,136905574064312),(1653,950361788171845811),(1654,1414199006430904349),(1655,1013428677307007121),(1656,8412728726285708402833),(1658,8966135553199758000274),(1659,792729753094307879),(1660,1121529912375124149),(1661,14351864157160289263626),(1662,56826044448500371395133588),(1663,76473708765682324488282272),(1664,1035933474257379361),(1665,139102986346675),(1666,68917073743777711762178193),(1667,125359426863249),(1668,1139547611231649980),(1669,2028404386283927211470834052063238),(1670,1396217593001820182),(1672,9187505493131415617696),(1673,9187505493131415257245),(1674,1139544311153205436),(1675,1085491220019675281),(1676,136905574064321),(1677,104580938887782969943646267),(1678,67706967192906584519057504),(1679,3394610782212584636438),(1681,76473745663674069051441309),(1682,626472924366146514227314466984),(1683,67706967152374187872616481),(1685,103916131229862),(1686,1053947873035296801),(1687,9187505493132220924064),(1688,9150404801458388541468),(1689,76169411027718040785748122),(1690,96718788228417418722279441),(1691,1026944424058912928),(1692,960671696029278924051612762146),(1693,1825612478804273427330400673480719),(1694,1121515067961442473),(1695,1080977169931051089),(1696,139104932790453),(1697,76473745663672971553325268),(1700,3948040130970779885582),(1701,136904768684089),(1703,241),(1704,960678044181140015910979174434),(1705,1053965470992777249),(1707,981902378725490711),(1712,119857237680263),(1713,5030634340138847922045897413894284),(1714,837769592356388891),(1716,6789217058629136597128),(1717,62870046285209169762017416),(1719,66800826302568819349110920),(1720,136905506881717),(1721,13208332681419566997542),(1722,1094478076094881946),(1725,1008926176184057889),(1727,111829881506892948957519927),(1730,1053948423999258730),(1731,1026919682966642856),(1734,85771571437601),(1735,9335151511563211907253),(1736,106115489988753),(1737,138554572284001),(1738,1080963428250927248),(1739,1026944424796749969),(1740,231),(1741,837755302261776400),(1742,1080990360245231687),(1743,1085492869623152800),(1745,810742502202146832),(1746,1135039057962475613),(1748,6789212565475876470904),(1749,1135026965348057115),(1750,8043649714780571410522),(1752,69521167673662056447795350),(1753,9298276039463033053394),(1754,11437526317883373985814),(1755,8412584596254762442891),(1759,66498041368780108440174737),(1762,1139534415481405600),(1763,1966311),(1764,1966315),(1765,9298240000220115697696),(1766,235)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28ca57ac2a50e8d 0x2b2c1e04af7832a 0x22640cd8af1159e 0x2b3e35c8b909133) (w 0x2bc60dc86db187d 0x188a54ec18d1539 0x1f4c2f642c98592 0x5bc06b81128c47)) (q (w 0x2f42644b1782da 0x15ba264c4e30aaa 0x10342854b218ad2 0x23dc4798901094a) (w 0x28065008716964f 0x29c26880450f69 0x1fbc3e5848d1716 0x17b43a9816d002a))) (q (q (w 0x15341f581170c8e 0x814532448d8ade 0x5b41958043002a 0x1e842f687530c8e) (w 0x145c3df4a658baa 0x1e42554b358a26 0xe840fa8d868957 0x15fc2b74b378746)) (q (w 0x21542f64b3b8e66 0x28025a0c3cb10ab 0x93c6a84a018692 0x9361c8838f049a) (w 0x11d623a84771451 0x282a23bc40d15d9 0x17944bf85e30a76 0x14f43984b4b88d6)))) (q (q (q (w 0x25bc23585e51696 0x2b1e56380b09697 0x25bc5a581990161 0x155c629855a9697) (w 0x2d3e6ca839e969b 0x2d465b285290205 0x251c69f840d0955 0x2cfa255c877132a)) (q (w 0x30844a94b3f82ee 0x20ac353849d094a 0x2c44ca85d30bd6 0x4dc639867f12be) (w 0x9c416c8cb11336 0x23ac19c8cc50f8a 0x74c4c681cb12fe 0x2d5612281d10756))) (q (q (w 0x2d54579c36915e5 0xae41724b558396 0x72c4bf8cb1195e 0xbb45518b0496cf) (w 0x267c198817705ca 0xd8449880b116aa 0x2a8e5b3836b1126 0xb941388a170f01)) (q (w 0x20ac3d8838f05da 0x2dbe1a085d30b9e 0x2dbc5bcc1771125 0x24c45518ac30cfe) (w 0xd84117836b0162 0x2a8e5aa81d316ce 0x2d9e55181d10755 0x69c1e1869d12a5))))) (q (q (q (q (w 0x1cc234ec72314a6 0x26542ba869d142e 0x4bc4af867f1126 0x2ec16c87c5026e) (w 0x4444cf898d0382 0x74c4cd81d116ce 0xb665aa8aa3198a 0x1a7605883090e61)) (q (w 0x285e095812f0f89 0x83419c820d05b1 0x16419c42d99546 0x2d5418081a496ab) (w 0x25fc16c8cb1195e 0x6965b38aa30396 0xba211fc23f1995 0x20443b42d9834a))) (q (q (w 0xe3c125817b0492 0x2a8e49880b1071a 0x1eb4551830907a1 0x2a8e1a082ed0eae) (w 0x2d5605883650d39 0xb6410981a51546 0x254c3f78a5e96cf 0x257c04685ed081a)) (q (w 0x251c4ca8111026e 0x1a14341867f0756 0x240018abb1336 0x2b21d5cb67034a) (w 0x2c434e8bbf0cce 0x2d9c17582850756 0x84c00481a512fe 0x331c1cd43ab85b2)))) (q (q (q (w 0x8c456284271ac2 0x1a1465781930cd6 0xc141d186dd0cfe 0x295c3988c5106ca) (w 0xeac3e28abb07a2 0x6941428291177e 0x8c60d28b7f12fe 0xc162e9882b0f01)) (q (w 0x2c34658439b999a 0xeac14887c512fe 0x21dc0bd816c8ccf 0x4441248073010a) (w 0x8341b6833d0736 0x1d4c41587810cce 0x1a0c33f85ed0ba6 0xa1413881a51576))) (q (q (w 0x2c41d582910f8a 0xb6418782311262 0xc041858cae8463 0x69411882ea85b3) (w 0x3064029833e834b 0x2a8c3e242318426 0xce45078b5501c6 0xb7416d82d9041a)) (q (w 0xeae17182dd834a 0x2c449881770c8d 0xd7c5158cae8ccf 0x74450b88930cce) (w 0xcfc08883ab0396 0xeae0d282dd019e 0x86610c83650e61 0x209c12580731375)))))) (q (q (q (q (q (w 0x5dc36487990a96 0x12741b788930cce 0x174c41586a70f02 0x1a141a081a5019e) (w 0x19fc4ca898d0bd6 0x86449880b11336 0xa4c19882710d06 0x2efc33342198756)) (q (w 0x1f3402988930492 0xcf4088833912fe 0x2eec058839a8757 0xeac56d80210492) (w 0xa1416f86830cfe 0x86419c8cc504e2 0x694067897f141e 0x174415a8aa88433))) (q (q (w 0x84c10a87e703a6 0x199e1d4895e8737 0x132c4cf873112a6 0xcbc19a85f101d6) (w 0x251c148828515b6 0x266c342824505c6 0x83410989950736 0xb740d28219042a)) (q (w 0x201c2888a888433 0xf2c2f585d31682 0x1f9c2e886b6848b 0x2634122899b0526) (w 0x1a1434185ef128e 0x86416e81a5019e 0x3ac3e24245932a 0x9144a940e981d2)))) (q (q (q (w 0x19fc05881a501d2 0x8fc1608cae848b 0x1f1417181cb1936 0x86403681a515b6) (w 0xcbc124423f85ba 0xa146588bbf1972 0x14013802105c6 0x6944bf806d047e)) (q (w 0x86122821905ba 0x1752013c2c11935 0x2f0c4af423f8162 0x267c36f88931462) (w 0x1fbc11f80ad06c6 0x17ac351882f1052 0x84c4c6867f132a 0xa14138899b0042))) (q (q (w 0x1ae44a382e30662 0x91616e87e716d2 0x2c4498817b0a95 0xa4407b8c468523) (w 0x924039808110ee 0x91438086ff03f2 0x69406786850d06 0xb7410c80210426)) (q (w 0x5dc039854a83f3 0x224c05889310492 0x32c4661806d0466 0x33c4bf833103f2) (w 0xb8c0108213034a 0x241d541f985ba 0x69406781f90426 0xb7417182850042))))) (q (q (q (q (w 0x1daa122c24703f3 0xdb40b5899f117e 0xb044498caf02ee 0x2654088812f12be) (w 0x251c19f89bb1936 0xb7406786850cfe 0xb7c01082130432 0x24c40fc81cb034a)) (q (w 0x9c6574245848a 0x86416e82450466 0x84c19c81f90396 0x7e40d282df0042) (w 0x326c58d8cae804f 0x7e40e5802700da 0xb7410c80210426 0x9e44489248043))) (q (q (w 0x2422036c4f10c89 0x246a0d2c91d05e6 0xb820fcc95f024a 0x9ec315421989b6) (w 0x1e5422a83a4848b 0x27e467642478612 0xa461ff8632850b 0x5b216ec3430359)) (q (w 0xbbc17883451a16 0x183c3cc848101ae 0xe1c05885cf0a96 0xca41a1874485bf) (w 0x34e21cdc16919f6 0xe6c323855319ce 0x2c42e7875504e6 0x1ec03e8273870e)))) (q (q (q (w 0xe4c16f834505e2 0x2c43ab87ad0722 0xc841c742df870e 0x2c40ef81e705a2) (w 0x10f45d442d1870e 0xe6e2cb81148727 0x12521d5c1890935 0x63456544559612)) (q (w 0x136e1da89a28937 0x13c62d0818d0bc5 0xac61d082b1166d 0x18322e8c12b02b1) (w 0x239229ac5350a76 0x29444b5460d8042 0x153464884fc8c8b 0x34ba335c5d30fc2))) (q (q (w 0x1a763458bd30322 0x257236cc3cb0db1 0x12944b086dd9722 0x203449d46a58d4a) (w 0xb846a780208dbf 0x24c427983908fcf 0x222669f896e905f 0x31d245fc9fb13a9)) (q (w 0x13e21e7c1ed079e 0x298467149618ad2 0x73c0ee49a383de 0x73e18182890da2) (w 0x7760cd825b0749 0x91e3ca8365048d 0x1542368caa50e05 0x4440ad4285850a))))))) (q (q (q (q (q (q (w 0x27e60e582e09377 0x1dca4fdc25b05c1 0xa12515c37704c2 0x2b7c1748271019e) (w 0x1b6c6c74a318612 0x2b7c1ff81f294a3 0x7ce1448cf907f2 0x298617f8d2b0741)) (q (w 0x274632389d10ef9 0xdc4470818f169d 0x12740c242ff85fe 0xac0148aba91c3) (w 0x283c1178ca28053 0x268c2fe8a2e8057 0x7bc1498ac3045e 0x193c55441ef8572))) (q (q (w 0x2450780b90056 0xbac0f78a4e8057 0x271205cc29305ca 0x2e431785ef0c2e) (w 0xa4c002802b05d6 0x2e62f782e08057 0x248c499820f1249 0x304a0f7c92f125a)) (q (w 0x312c33886178372 0x248e28c81e48c9f 0x2722470c3cb11c1 0x17846e284eb14e6) (w 0x26601680989267 0xe724d1ccdd192d 0x61a4e2c267062e 0x5d4433418786de)))) (q (q (q (w 0x271242ec85d110a 0xeec5974867832a 0x20de3998836938b 0x29ba143c301050d) (w 0x1cd460f49c9800a 0xc6618c80b0941f 0x2902517c733156d 0x1cdc3ad4a418322)) (q (w 0xbe639c82f8949f 0x52a537c96914e9 0x2c43ad414b876e 0x25ee39a897a8eb7) (w 0x14d2085c3fd0215 0x193c33645358a7a 0x19b639988428c9f 0x273a01bc3b7006d))) (q (q (w 0xeb43b04843875a 0x11561db8454875b 0x15ca3b0c0b1105d 0x1ce41bd457382ea) (w 0xc1639b830486f7 0x1ce61c380b10721 0x293a417c3190e61 0xee426d49cf8dca)) (q (w 0x136e39a8a008773 0xda181c3031a49 0xeec22a40378922 0xc16372830488ab) (w 0x32fa248c52b197d 0xc440034a018a62 0x29641704a4f862e 0x29d612b82e094e7))))) (q (q (q (q (w 0xda61b683690bf9 0x30d21b6c13710b1 0xda41e087250896 0xda636686290c4e) (w 0x2bba42cc0db119d 0x64c2f0434f869e 0x29562038a54919f 0x2a266a78a5707a1)) (q (w 0x2a22551cd4f0e61 0x138460d4a898332 0x37145098989090e 0x118452d894c890f) (w 0x19e443b44e18b72 0x368a2dcc07910c2 0x28b443e486180f2 0x31a4170487d86ca))) (q (q (w 0xb824c4ca89129b 0x1a544c48caf143a 0x2a246a783d10e62 0xf4418483ce87a3) (w 0x1c6c3e143cf836a 0x18a61e883090c52 0x2d1c6d48cb305c5 0xb8e1e883090dca)) (q (w 0xb8c1e7c629079d 0x33a234ac3a50d2a 0x32541848c750d9a 0x1a0c181471b87a2) (w 0xf4418486948e63 0x298416089f48d2b 0x2b1c34a8a050583 0x1e42d447c38f2a)))) (q (q (q (w 0x26240ca88769313 0x270407b82e89313 0x31cc171875f0396 0xb844fac3d10612) (w 0x36146a4895e940b 0xc0c1ff867b0c4a 0x1b6c2af8ad906e6 0x16a44b78a05036a)) (q (w 0xf4418486e5168e 0xf4438289890e0e 0x1f9c53343ff8c1a 0x1f9c5d8455f8b52) (w 0x14f41e846258286 0x262612982e08e0b 0x2634305863d16e9 0x2d2c2d4845f03a6))) (q (q (w 0x186c17081c11b26 0x28c419587050e06 0x1894306891b06a2 0x1dbc3d0880713e2) (w 0x1e42af876b0eda 0xef44cf819b10ee 0xc242d4817307fe 0x91c3e1419b87a2)) (q (w 0xf4418481430336 0xef441888928337 0x2b1c0f6869505c6 0xf441848247074a) (w 0x326c50842478336 0xffe1e883090db6 0xe7c0f6898905c5 0x64c1de83ff06f2)))))) (q (q (q (q (q (w 0xc241238893031e 0x30d20f6c19b07a2 0x28ac63a839f046e 0x6e40d9837718e6) (w 0x6e61e887e70612 0xba463a80f71381 0x1f9c0dc86950612 0xbfc44940f787a2)) (q (w 0x7b41de819b01ee 0xf440da873081ef 0x1a5407b89f5046f 0x7b43f383bd0372) (w 0x224c0c9894c81ef 0xb8a0dcc0f70336 0x64c41881b9158e 0xc240cd80f71126))) (q (q (w 0xb0417140f787a2 0x1e5418483a50466 0x27420cdc94d07a2 0x246c4cf8bb106a2) (w 0x3dc1e883091126 0x1f9c0cd819302e6 0x1c6c4fc82e28337 0x1dcc64a8c5106ee)) (q (w 0x6e61e8819b0612 0xc0c1718c7303b1 0xf44184801b079e 0x6e0cd81b90fce) (w 0x6e6639823705c5 0xc243f383cf05c2 0xb8a0ecc19b07a2 0x325462883770c52)))) (q (q (q (w 0x66c00d81d90ee6 0x281200dc3d10612 0xc241d28c9518a2 0xc240dc419b87a2) (w 0xb840cd83cf07a2 0xa4437f419b8fce 0x139c3af82b7130a 0x2394341819b0612)) (q (w 0x6e61e887e715be 0x37245dd821b0ee5 0xc243728b470046 0x1a0c0dc81f30fce) (w 0x2dc32683d111ca 0xf441848adf05d2 0xf441848c588047 0xad401181d10f8a))) (q (q (w 0x10520dcc8e50d06 0x1a0c0dc882518de 0xc240cd802311ca 0x8e472867f07a2) (w 0x152c06789bf0b79 0xf4418484e7036a 0x25ba0cdc19b01ee 0x39c547401b8036)) (q (w 0xc2d48453097e 0x373425541b98046 0x6c229895f03f2 0x32dc30a41d98b52) (w 0x66a0f6c98d12a6 0x1e40ec81ed0372 0x6c2d484531a7e 0x6e3f3887701ee))))) (q (q (q (q (w 0xc2412d81950749 0x6e472801b07a2 0x3de00182431661 0x2b7c5308bbf11c9) (w 0x6c0b983a501ee 0xf4418486e5168e 0x19e46e380230012 0x10f4212401b85c2)) (q (w 0x20a4352898e8047 0x36ac60440f79032 0x4f402681608337 0xe040ae404d8282) (w 0x6e60c58a1a827b 0x242a0ecc36f0c25 0x5020f6c93b024a 0x11cc2b741f380a6))) (q (q (w 0x8ec513421b82fa 0x8de51a8d091702 0x23b2121c5bb1269 0xbcc4ce41a5834a) (w 0x1232123c9031262 0x4942ed42918ad6 0xb0627586e2856f 0xb8e684823b1701)) (q (w 0x258c17fc2f3141d 0xe060708bbc8613 0x3021e7c9b11485 0xd6c48f43d181c2) (w 0x5721ffca4b1106 0xf2c0c2404d809a 0x15745be8560882b 0x123646a886c884b)))) (q (q (q (w 0x23fa273cd9d128d 0xe4057455f81b6 0x28e21180a28073 0x1c7a057c5310a11) (w 0x1ada2d4c17314b2 0x156c56d80b50356 0x12fc5ab84230a12 0x2ec4f341ab90a6)) (q (w 0x30dc2af4423817a 0x157e27e81850cc6 0x7944d9847117b1 0xd5411387448b77) (w 0xe441c781e70e2e 0x8961f582248b7b 0x16021f5c1331901 0x123c34e45818872))) (q (q (w 0x3142e846139a26 0x189601680d48ba3 0x1214624849308a9 0x11565e98c85153e) (w 0xadc4238a370c75 0xade09287570baa 0x2b9a314c30f19d1 0xdcc5ad463d92fe)) (q (w 0x368c0ba87f68c9b 0x217450e8a590c9a 0x282a31ec5a10c7a 0x6dc18b8b150072) (w 0x16742cc85a1036a 0x18f631e82e08073 0x18ce1fd86970c65 0x41a331c8111215)))))))) (q (q (q (q (q (q (q (w 0x22aa15dc10d0576 0x24ac505469590c2 0x16844468a0a8d2f 0x1a965af8be28d3b) (w 0x7f2313c6271415 0x2ed443146db8d9a 0x17b406d875311e6 0x5ec43146e38c8e)) (q (w 0x5ec435470591de 0x359447b471b924a 0x1d7e36d85468e63 0x257c4ca820f1319) (w 0x2e123b7c9531336 0x8940f247738332 0x1fe41c8838f080a 0x1dac3b487650f5a))) (q (q (w 0x145c2be4391868e 0x4a3b2c405136a 0x1461447959522 0x206634d8c148f87) (w 0xcec19e828d166d 0x20c61898c3a904b 0x218621684350c7d 0x7ae0f581e10c15)) (q (w 0x1b6c4b482b90a8d 0x142236dcd091382 0x3452435c4b50a4a 0x17ac48b48ab8b46) (w 0x30e448048e59232 0x25a628c86ae929b 0x44446b8b2b1205 0xbb413889dd067a)))) (q (q (q (w 0x263e3e98462930b 0x2ab24cdc4bf15a1 0xb8c36d49bf95c6 0x1b6e1af8d7485c7) (w 0x100a43fc35f10fd 0x5ec43b41ff83fe 0x24ac54e44039262 0x5ec4388a9c9383)) (q (w 0x27d620189c19382 0x142a4fcc85d0e3e 0x253a502c4a5024a 0x17d44ab8981195a) (w 0x3dc2ea494f8bf6 0x26060028c8e81ef 0x3612508c3011ad1 0x1cde05887370e66))) (q (q (w 0x223649581771119 0x1794683844d1629 0x153437585b2889b 0x36cc5ab45b3947e) (w 0x8f651c823c8dd7 0x11ee2f1847b0bc1 0xb2c47d88f114c9 0x93c151819f014a)) (q (w 0x28fc2ed877d0c8e 0x93e39a83491672 0xedc29184b516c1 0x1cd65e08b608a47) (w 0x2dac35884c313a5 0x32478cd090d9a 0x228a495c37106ea 0x329c45e4a139436))))) (q (q (q (q (w 0x2c8245ec19f0346 0x1dc67347338e66 0x115203bc16f02d6 0x4cc5d744558322) (w 0x2e145568d9e9457 0x191c053850a9463 0x28e62f687ef023e 0x2cec51f87670449)) (q (w 0x8962bf85ed0cda 0xb922bfc19908f5 0x1f9c30b466d861e 0x34c4734767841a) (w 0x80c12447e7894e 0x292e0c58a5891cf 0x1a0c17481d1139d 0x7440e989ce94b7))) (q (q (w 0x28fc191855283a3 0x74e1c380b10c8e 0x34da24dc5a10935 0xd443bd4a618332) (w 0x188e311864894cf 0x189e17186271479 0x1782324c6f91559 0x226c5074a3d8b42)) (q (w 0x32f4009489b8692 0x4a544c6850bde 0x25444a046498c92 0x159c514495180f2) (w 0x11b427d4aa98aca 0x2c944274ab78ace 0x2a2e5458c3e9577 0x2b1e431807911e5)))) (q (q (q (w 0x2b6e43c80791291 0x203e1b2880f073d 0x83467089850671 0xe7c00d8679101e) (w 0x203e1b283a302e6 0x21f443f86d51881 0x203c12e825704a6 0xd9454d480f86ca)) (q (w 0x90458d498584ba 0x261612b887d130a 0x2a4c10a86791515 0x6c4c2839f0d7e) (w 0x185a35fc80f06ca 0x6c40786bf041a 0x121c0f146bf85c2 0x2c20f1c58b0cee))) (q (q (w 0x6c48144298852 0x1cde39b896c890f 0x17f2407c58b0ab5 0x1b345b582b507d2) (w 0xddc4e9829b017e 0x6c52b83bd06ca 0x213a14dc2b30162 0xddc65743e98d6e)) (q (w 0xef40588c470746 0x1b3429385468d6f 0xdcc6574527946a 0x213a2a3c0b106ee) (w 0x19e452b498593ce 0x28ec42749e785c2 0x2c40cc83a29477 0x19346574a5793ce)))))) (q (q (q (q (q (w 0x9744f3825304ae 0x295e05882e114ae 0x94c65c8af1195d 0x2c452b839505c2) (w 0x295c18d839e9527 0x2b6252bc0b11526 0x19fc52b4a9397d2 0x95c2a34a5785c2)) (q (w 0x2c452b82e104ba 0xb8433c85469537 0x2c454d8cd314ae 0x235a4f3c9e70a8f) (w 0x1a8c35c88230ee2 0x17ac13d87a31056 0x1d4c39b8683131a 0x149c4278a7f0f4a))) (q (q (w 0xd046e6829b036e 0xc6417086b702e6 0x151c4f38395195e 0x2c452b837306ee) (w 0xe5444981171536 0x2c452b837913ce 0xa6e6a78902836f 0xfbc058801b036e)) (q (w 0x2c41708a5706ca 0x2c218ccaa3036f 0x2c40cc831917f2 0xe560db8d4f077a) (w 0xc641fc853919f1 0x6dc1298caf077a 0x2c41ca82571a9e 0xc621f7cd9905c2)))) (q (q (q (w 0x6dc6a783bd0a7a 0x20bc381831887f3 0xb84058839504a6 0x149e1fc81b71a9e) (w 0x6dc1de8c7b0631 0x179a29ccd4f0162 0x18cc29c83990852 0x36641f783f90a4e)) (q (w 0xe5412b8253105e 0x2c41708d4f077a 0x213a058c319036e 0x1f0c42741b7949a) (w 0x180c5bc87988633 0xe56058891b1262 0x217444681731b2d 0x24921decc970733))) (q (q (w 0x2b9c49b83bd0faa 0x221464b885d111a 0x211c34f43bd8162 0x2c43ab877d034e) (w 0x28c4492857507df 0x24dc1a8811702e6 0x325c42e888d15ce 0xef44278931110a)) (q (w 0xfe64018920877b 0x358a214cb791261 0x14f458a844b1582 0x2e1468380b3089a) (w 0x10a4249888d02e6 0x2342059c85d192e 0x2c542258d6304be 0x341c2f2844d0a7a))))) (q (q (q (q (w 0x10a40b98493170a 0x2cc64b885d111a 0x30c3ac80608167 0x127c113803f0116) (w 0x51c0a2871706aa 0xd6c2ba82bf0f32 0x1d5c42387630f5a 0x1d4c4fb85d5146e)) (q (w 0x46432380d30bda 0x96c5fc403f8162 0x21cc0bd892c80c3 0x30e1de89088117) (w 0x267a0a2c0b10bd9 0x51e05889950cce 0x1be0378069092d 0x2c425286bb0e5d))) (q (q (w 0xafe08f87e684bf 0x2cb21decc0508bd 0x198454944298102 0x6f45288c550d7e) (w 0x12fc42743138626 0xa7e34d829e8897 0x213a144c289109d 0xa3c427428d851a)) (q (w 0x113636b884e851f 0x213a25fc6d5109d 0x1acc42745278d62 0x151e4ed884e8a73) (w 0x213a2f6c6ad109d 0x2c41c646338d52 0xa7634d829c871b 0x26ca266c69b0999)))) (q (q (q (w 0x2c40f246678162 0x1a7e366884e83cb 0x1bca354c0b10de1 0x2c437646ad8162) (w 0x1ace05886ee8d63 0x213a25ac4b5109d 0x12f442744b98972 0x1316262884e897b)) (q (w 0x213a261c4c3109d 0x2c438946ab8d56 0x101605884048d6f 0x1c5227dc0b109f5) (w 0xa4c42746cd8162 0x1b3e367884e8527 0x213a14bc297109d 0x2c41c74295852a))) (q (q (w 0x152e058854a871f 0x153236aca91109d 0x2b94427454d8162 0x1bb65c7884e8daf) (w 0x154a377c0b11089 0x2e0442745538162 0x1bce0588b1c8de3 0x213a389c0b110ad)) (q (w 0x2f944274715938a 0x1cde34d8b108e2f 0x216a3acc69b0f81 0x2c43ab47638162) (w 0x169605885a48eaf 0x173a27ac4f5109d 0x2c42e945cf8162 0x175605885d48ba7))))))) (q (q (q (q (q (q (w 0x2be230ac0b10c29 0x2c431547718162 0x1e8e3f4884e8c57 0x191a3d2c8bb109d) (w 0x2c438846478162 0x1f0634d881c8e23 0x2f2a2ebc69b0bad 0x2c40e347c38d36)) (q (w 0x1c26384884e838f 0x213a296c69b0a59 0x2ca442747d59666 0x1fa634d8b188fcf) (w 0x213a357c0b10d5d 0x1a6c310480391d2 0x1c3634d870c8c43 0x213a40ec69b14dd))) (q (q (w 0x1a6c5f9482f9846 0x215e05889f2908b 0x213a391c0b10e45 0x1a6c617485b91ba) (w 0x1cbe058872e910b 0x213a446ca35109d 0x323442748bb983a 0x237665f884e91a3)) (q (w 0x32d22b7c0b10add 0x1a6c2f848e98d36 0x26ce575884e8be3 0x1df24e2ccdf109d) (w 0xb0c427477d8162 0x1be637c884e8587 0x25da34cc699109d 0x1a6c67f49778162)))) (q (q (q (w 0x18ee058863a93b7 0x213a3ccc0b10f31 0x348c42749e79a12 0x27de67a884e93e7) (w 0x13e23d9c0b10f65 0x2c421d44f98162 0x17de05885f68877 0x176a3e5c0b10f95)) (q (w 0x2c469a45db8162 0x1fc605887f09463 0x1e02404c69b1011 0x2c441d47818d36) (w 0x1fe058807e9077 0x1eba108c211109d 0x2c442447af8162 0x23634d808c9093))) (q (q (w 0x213a3bbc777109d 0x2c40a8462f8c5e 0x4e009884e82a3 0x213a429c853109d) (w 0x2c42d54385870a 0x69e05881a68b57 0x294a4d0c0b11341 0x2b0c4274a358162)) (q (w 0x132e34d84ca949b 0x183a166c69b0599 0x1a6c1bf460f8162 0x29466a1884e86ff) (w 0x213a35ac6b5109d 0x1a6c53c4a5396d6 0x29be0588b3e94af 0x91244cc899109d))))) (q (q (q (q (w 0x2c453242458162 0x936058824c94cb 0xea253cc0b11681 0x2c42e143a98162) (w 0x1b6058806c8b87 0x248a148c0b10521 0x2c433549238162 0x193e34d864e8cd7)) (q (w 0x21524ffc0b113fd 0x2c44b048558162 0x7be34d81ee92c3 0x213a4e8c0b113a1) (w 0x2c43cf436986d2 0x1a6c1e9479f909e 0x24ce34d893287a7 0x213a29ac69b0a69))) (q (q (w 0xac4274a019402 0xd3e058834e8057 0x213a0e7c1cf109d 0x1a6c30b40298052) (w 0x217e42f884e8c2f 0x1092182c69b0609 0x1a6c3b744258d36 0x108e211884e8edf)) (q (w 0x213a371c0b10dc5 0x1d7c42741d983b2 0x6ae0d5884e8ebf 0x213a3cac795109d) (w 0x20944274237846e 0x28fe0588a3e904b 0x22fa15bc0b1056d 0x2c42dd48bf8162)))) (q (q (q (w 0x1d9605887648b77 0xe42051c0a3109d 0x2c42de43918162 0x23c6478884e8b7b) (w 0x213a455c8ab109d 0x21fc42746db8db6 0x86e058821a90ff 0x3da2d9c0b10b65)) (q (w 0x253a07bc69b0162 0x1a6c4c0494f8d36 0x1246248884e9303 0x213a171c2e3109d) (w 0x21ac42745ad8b5a 0x1e7634d879c90d7 0x892375c6eb109d 0x148c42742258162))) (q (q (w 0x266e4cd884e8a47 0x1d9a51cc0b11471 0x2c44b447678d36 0x188e058862292d3) (w 0x226a313c627109d 0x2a24427489b8162 0x1926324884e9513 0x2a2a058c0b1156d)) (q (w 0x35c4427469b8d36 0x26fe4df8d06909f 0x1332545c6031235 0x1ba44924a9196e2) (w 0x216c5f846e9925a 0x1b343ab884690b7 0x2b5c0a24a938d72 0x112c4134a9b8aea)))))) (q (q (q (q (q (w 0xd4431d832a9547 0x2a08dc11b0aea 0x209a195c25904aa 0x17ac62d463b8982) (w 0x5040af4ab78c2a 0x6d4181414191c6 0x2b0613d85528607 0x231a448c1791121)) (q (w 0x2b4c3e0459d8b3a 0x2b0e3ab87f88f83 0x1ada569cae710c5 0x160635d86690b02) (w 0x2aac56bc7e10ba5 0x1484339849495b3 0x10f458183c10356 0x148642986f90896))) (q (q (w 0x1e0e1bc87831199 0x5e40ba8ad311f1 0x5f447c4ad391fa 0x2b7e56988810b42) (w 0xde41d088d913c1 0x2b7c43185dd11de 0x5cc56988810b42 0x17743c188ee93c3)) (q (w 0x22022eec8fd15ce 0x309a2eec5dd15a6 0x17841d08b150202 0x1c140be837911f2) (w 0x218c4f0817311fa 0x296446647058bba 0x23bc3268a0d0dce 0x22040c1818111f2)))) (q (q (q (w 0x27842ee88630e0a 0x1d5c3d6418182e6 0x290458a4183871a 0x32c0aa8d048bbb) (w 0x1ac0488a068dcf 0x3642048c0350d16 0x1b9c083470584c2 0x14e2373c06b162a)) (q (w 0x644678478384e2 0x64c64188ce919b 0x167c23f8c8491fb 0x11fe0c988fd0d16) (w 0x173a47ec41d10a5 0x2e242f049e18902 0x28362c68012940f 0xdbc27884470e4d))) (q (q (w 0x2b4e1b18824888f 0x6cc11c80350c69 0xb2436542338466 0x1de43a688351026) (w 0x1c7a11cc2ef05e2 0x1a404f42c9891a 0xc5c005426584ca 0x28cc17046358622)) (q (w 0x22d40be800e8ef3 0x5cc3b9863c801f 0x21c231ec86d10ba 0x18f434e8a0b02ea) (w 0xd04516463d90da 0x21f445181190fe2 0x2b9c0de81bb12b2 0x6040b9858b0072))))) (q (q (q (q (w 0x1a740bb86970036 0x2aaa01cc63d15c6 0x18020c0c4a5047a 0x28cc50e8a5906e6) (w 0x6ee0b9817911b6 0x5cc0dd830705c1 0xe631e8039192e 0x5ba0ddc80f1345)) (q (w 0x2dc34c41bd942a 0x8f63ea8abb0c5e 0x16243ec865909bd 0x112c2948a9f0dda) (w 0x1e0a183c7091576 0x137439743738d72 0xfb437d44a18942 0xbe01781048b13))) (q (q (w 0x24da317c2f3071d 0x248a31ec3ff152e 0x318232cc62f13de 0x3ac4c046978b1a) (w 0x25fc33c88de8d3b 0x1dce1b183a28df7 0x27a23c1c6fb15cd 0x22d23eac073019e)) (q (w 0x11f42344813914e 0x16c0ad48358106 0x1bec41a487180a2 0x1fae3f58144906b) (w 0xffe31e83ff1211 0x325a31ec6fb15a5 0xf02438c17310e2 0x20d420d80511502)))) (q (q (q (w 0x14637d847d0106 0x974525863504dd 0x20e37d818b1492 0x11141338ac90099) (w 0x19c21f8097012a 0x1bec097813100a6 0xde41ba866e84bb 0x25ba137c04d08a2)) (q (w 0x19fc137856309f6 0x12640a287fb05c2 0x16c03385111112 0x62c12e812f0262) (w 0x97637d89b10a56 0xdc41ba8a730015 0x26c4033818b02b2 0x3f407d825d0df6))) (q (q (w 0x6c00180ed01e6 0x7dc1d240ed9022 0x3ee12482e081e7 0x3ce07c818b01e5) (w 0x4a12ec6fb1b6d 0x974587426f899a 0x18d2079c0f901e6 0x62c079810f00ca)) (q (w 0xe72032c6fb01da 0x57a079c18b1312 0x2a02fc06700be 0x62c1ce80f314ea) (w 0x1bec03280c901e2 0x9740c58a7280cb 0x7dc07d406580ca 0x53c31a810f03e2))))))))) (q (q (q (q (q (q (q (q (w 0x14c0c5837504ba 0xe72033c6fb00b2 0x3ce0c5831714ea 0x2f3c1298635161d) (w 0xb8437d80030036 0x14c02c806701e6 0x1152032c0ed00ca 0x18b44f240678df6)) (q (w 0x19404182e081db 0x20e37d83c080cb 0x282a079c6fb1411 0x1bec4d840f98df6) (w 0x7c637d875c829f 0x4fa0fbc6fb0b1d 0x1bec54f413f8df6 0xf0637d8b6284bb))) (q (q (w 0x2c5220dc6fb1549 0x1bec00644518df6 0x2e37d800a801b 0x2fa2003c6fb000d) (w 0x1bec4d344558df6 0xe2637d83888933 0x1a3227dc6fb0a7d 0x1bec5ff453f8df6)) (q (w 0x18b637d8a268b1f 0x2efa337c6fb1441 0x1bec5dd468d8df6 0x20d637d8c488ebb) (w 0xfca3e3c6fb0f8d 0x1bec34c43f38df6 0x229e37d89da8d33 0x341a45ac6fb13e5)))) (q (q (q (w 0x1bec68948db8df6 0x256637d8c9e91bf 0x12224bfc6fb19c5 0x1bec3bb44898df6) (w 0xe1637d83848eef 0x1a2a4c0c6fb1559 0x1bec541468b8df6 0x269e37d8c5e9347)) (q (w 0x24524d8c6fb13c5 0x1bec4eb49158df6 0x40e37d810293af 0x2a7235ac6fb0d69) (w 0x1bec64249db8df6 0x226637d889893c7 0x2d424f4c6fb166d 0x1bec23e49ef8df6))) (q (q (w 0x27ce37d8cb288fb 0x32021b4c6fb06d1 0x1bec4994a098df6 0x14d637d85349267) (w 0x1d7a505c6fb149d 0x1bec11b475f8df6 0x209637d8824846f 0x1b421f5c6fb07d5)) (q (w 0x1bec30946d18df6 0x24ae37d892a8c27 0x15fa23dc6fb08f5 0x1bec158457f8df6) (w 0x189e37d86268563 0x78a4dfc6fb137d 0x1bec68841e38df6 0x192637d8648942b))))) (q (q (q (q (w 0xcaa510c6fb14c1 0x1bec290432b8df6 0x177637d85dc8a43 0x1b9a048c6fb0121) (w 0x1bec46646e78df6 0x11fe37d847e919b 0xf3a503c6fb140d 0x1bec31a43cf8df6)) (q (w 0x8f637d823c8c6b 0x1f8a183c6fb060d 0x45c3f846fb8df6 0x19e44b747e39222) (w 0x2ac5eb84b0944f 0xf2c53c87eb09a2 0x152c323804100fa 0xda61b482b48157))) (q (q (w 0x36c53789a90aa1 0xef423044b182ee 0x24e433c88d2877b 0xb8c4de845489a3) (w 0xd1c63248d38d3e 0x178c4ed84969273 0x2b2c3c180f3088e 0x48c0b644478b42)) (q (w 0x4c46949bd80f6 0x13ac2d1872891a7 0x5ac4d4838e89d7 0x26a6010891a8e53) (w 0x1012516c58d0bcd 0x20d42f34a4b88da 0x31e25b80c6949f 0xb8225bcaff02d5)))) (q (q (q (w 0x1c2452847a78f4e 0x159c2b28b728e13 0x2a5412e456789a2 0x257a0d5c44b0356) (w 0x246a530c54d0ad6 0x24c4481899d05fe 0x22d44cf4a81933e 0x35c0e28abe916b)) (q (w 0xedc2a187589507 0xe3400d8930952b 0x270c0e181df1206 0xe3632b86550e1e) (w 0x339c05481130251 0x102c0b88a290f7e 0x2adc31f804b08b6 0x23044be86c1071a))) (q (q (w 0x1344153801d0bd6 0x152c22c856e803b 0x162c2cb896f0072 0x744cf8b490ac6) (w 0x204439786a7128e 0x1414286849d019e 0x324c3048a9512be 0xf8c30d83f505da)) (q (w 0x2ac437e8701076a 0x20544c689950bd6 0x174c40385d51052 0x762e784810f62) (w 0x187430483e70d61 0x44e02e87368097 0xe3615085c708b9 0x142c02082a90f69)))))) (q (q (q (q (q (w 0x145457e89770542 0x182626884a50a36 0x6740d18d731171 0x1860ca80608c3b) (w 0x11c44de8cfb1551 0x514357854d0ea6 0xf9c311465589a2 0xf9e26885c71552)) (q (w 0x5aa2e3c4d1174d 0x32ba358c2d31432 0xe8c57088d51312 0x422360c3630316) (w 0x14ac0c68a4303f6 0x4dc3e24701818a 0x1e0c43b470f826a 0x5e40ba873792de))) (q (q (w 0x2a2c51f47b59126 0x2e410849779262 0x79c19689cc9433 0xe543a98277043e) (w 0x191c3be85db12ee 0x246c4be88c1028a 0x24c45bc8a8b1126 0x6c50c832d89a2)) (q (w 0x4b409a81110142 0xbd4057899c872b 0x1cf43a281c316a6 0x208c06b804312a6) (w 0x267c3da8647139a 0x1d3c1a683510696 0x174c3be82450ea6 0x2304050827b028a)))) (q (q (q (w 0x2f405a811112fa 0x4b444981351236 0x13441ca8903131a 0x2aec4e38318815f) (w 0x191a0e1c0bb016a 0xc664a982f581b6 0xe5448181110386 0x26fc43b40af815e)) (q (w 0x5e40ba896f0697 0x4b4057834d9126 0x2f22057c2e10d06 0x16344b740218042) (w 0x2bc0708698872b 0x134403b84748f6b 0x7d411a8cae80ef 0x27404b86c7021e))) (q (q (w 0x1dc43b8189006a 0x1cc5d88389018a 0x191c3a9846b0a26 0x5142b7854d0a96) (w 0x246c2b1897d1182 0x137c4b780db09f6 0x254c26280af0ab6 0x1b3203bc9030f6a)) (q (w 0x9c451185390d72 0x36c2a882850ed6 0x224c11ac99f06a2 0x158c03b858d101e) (w 0x246c26280af0ab6 0x1de48187b512a6 0x21dc49880351449 0x13ec062817d02fe))))) (q (q (q (q (w 0xd341c4858d12de 0x156c26f807702e6 0x32ba03bc4c5015e 0x43c188831711b2) (w 0xd4601a80c5031e 0x1bdc65780691361 0x63c188831701fa 0x11d637b83a481fb)) (q (w 0x11d41b889fb0739 0x31401a835101fa 0x5f433540fd831e 0x156c1c480fd10ee) (w 0x254c06d84c5015e 0x3f63da83b312de 0xd342a889b91245 0x158c4b780fd1126))) (q (q (w 0x246c26280af0ab6 0x1ed44a980db133a 0x224c1a6823481fb 0x246c2b1858d101e) (w 0xd2466e899e831f 0x24c40bf86591516 0x158c0c7896f01fa 0x246c26280af0ab6)) (q (w 0x3f64ce87b512a6 0x24c429c83491525 0x267c262801b052a 0x240c03b80fc831f) (w 0x3f60c7891a80ef 0x162c4b783b30a99 0x156c2b180fd130a 0x1dc14a80af0eee)))) (q (q (q (w 0x5fc1ca40fd898a 0x6c49880fd0166 0x1314057855b00ee 0x3f62a3821880ef) (w 0x240578077000a 0xad43418bc8831f 0x142a3818f07d2 0x2405784c500ee)) (q (w 0x215422c86ae80ef 0x224c1a68284831f 0x240578a44846b 0x2022142c2e1017e) (w 0x7143a44351848e 0x36c5cf82d70bfe 0x2044142439589a2 0x8660578219050b))) (q (q (w 0xb3e39182cf0a01 0x1a9c167868509cd 0x29dc2b08953093a 0x1b43f28829080e) (w 0x26342f581450baa 0x845e489030d06 0x1dc0048219132a 0x2bc142833f0406)) (q (w 0x8665d8832c8043 0x62c5878a591255 0xcb607083f2859f 0x1c3222cc5eb1329) (w 0x3040ae88a70976 0x864062818d0b1a 0x1dc05780a10cda 0x37c00d82850042))))))) (q (q (q (q (q (q (w 0x4f415c85788977 0x1634060815d114e 0x28410c80c5031a 0xa140108077015e) (w 0x1b9a15cc0df0036 0x18a415c40918122 0x310c4d242b98976 0x6342c6815b0122)) (q (w 0x24c2048c009018a 0x1e840f889390332 0x15444cf876b0b16 0x7c6449834d046a) (w 0x7c42c6877f0121 0x36c010891b015e 0x246c15c890304f6 0x2464a980770042))) (q (q (w 0x11b41e582a90add 0x1d2c3c28b350392 0x48403e818f0e92 0x5143e986470a96) (w 0xb3c17041c989a2 0x7240bf893103e3 0x309416b889303c2 0x154c3a9874f05da)) (q (w 0x230405081450ba6 0x2444b7894712fa 0x8448d827b1022 0x8d64a980db00ee) (w 0xae618b8311195d 0xb8450f866d00fd 0x8d448180df059f 0xa14002809112de)))) (q (q (q (w 0x86406280c08123 0x284004801b01d2 0x2442608285015e 0x2bda060c02100ee) (w 0x1df443b82e10682 0xd345d88219176a 0x240c13d83d1018a 0x2840a287530182)) (q (w 0x246c4088947015e 0x130414280770042 0x14ec34540778122 0x11742a284148123) (w 0x139c0a287d30fca 0xef2057c947131a 0x6fa060c1450fa6 0x171c51482070f6e))) (q (q (w 0x19ec060899508de 0x29e41e284e7093e 0x230455584ff09fa 0x5143f2894712fa) (w 0x13444af8615102e 0x30623580c0837f 0x384261852b0a11 0x7ec63b423592a6)) (q (w 0x7e20fdc1070212 0x152c4ff84030c7a 0x2d4503894700f2 0x36c062800503f6) (w 0x7ee03b823510ee 0x56c0df8a171235 0x178c4a3844900f2 0x1444228859f08f6))))) (q (q (q (q (w 0x284002887703f6 0x8d406d80c500ee 0x24423d41bf92b2 0x21dc03c88be8123) (w 0x2460488a0683f7 0x21dc4bd8079128e 0x257c01589591236 0x240c00d893100ee)) (q (w 0x2f82142c99f037e 0x41417389590a76 0x31414a80050212 0xeac04142e781be) (w 0x2f425e8a410bba 0xef606284030a72 0xa142d0837d0e49 0x37c14a801b077a))) (q (q (w 0x240c17382d905da 0x1bc0a04285837e 0x3cc2d0849b06fa 0x1dc004844709e2) (w 0xb0427785e080df 0x1bc14283010dc2 0x6fc48182e705b2 0x6fc48182e7061e)) (q (w 0xd041a488b480df 0xa160678646837f 0x1192037c18d00dd 0x7e40338877176a) (w 0x3a43d7875300ee 0x7e400d89310012 0x2aba074c91b00ee 0x19b41e4899d0a36)))) (q (q (q (w 0x4f439e80bb1452 0x158c2b68571008a 0x364062818d050e 0x2c1c4ea861914be) (w 0x1ebc3a987e50fde 0x1c1c4be88c10142 0x7e41708151131a 0xd2403b806f12be)) (q (w 0x134400d89311236 0x2460c680908177 0xb8407480bb12a5 0x6c498891b0692) (w 0x183403b81f9050a 0x1e442b89948177 0x11ac43b89470a6a 0x13c43c180f30bc2))) (q (q (w 0x2ec4cf85a1031a 0x2ee037807712be 0x6c05d89590805 0x254c06d8ad88177) (w 0x1dc4af85110a56 0x3a603780bb1206 0x3ce03b8dcd028d 0x6340748a07128d)) (q (w 0x634037844701e6 0x100c17681f081e7 0x25642b18d1f0f2e 0x36c4af806f094a) (w 0x7e448d80bb1206 0x6342f0807701e6 0xff44f1406f81d2 0x290c380803b076a)))))) (q (q (q (q (q (w 0x3a4037895301c2 0x1be002818d12b2 0x246c0fc827b0d61 0x1bc36486468177) (w 0x6044a940e980ee 0x2bb2079c5110a56 0x33bc0a3c9471536 0x1e0c4cf857501e6)) (q (w 0x3a40b9817510ee 0x1bc364889312be 0x12242f240e980ee 0x254c06781970a56) (w 0x170a074c0e901b6 0x3a443b817500f2 0x1bc449895f128e 0x862074c81100ee))) (q (q (w 0x240c30680a10036 0x251a074c06f01d2 0x19fc34289950ae6 0xac48d8a8b05c2) (w 0x224c4af897d1182 0xae074807700de 0xd5c3d68a310e8d 0x1ac43948769054a)) (q (w 0x91c06d872d0962 0xb8c01580f39206 0x257c4be88c10142 0x1dc03786c91126) (w 0x24c42f0817301d2 0x5cc17a890282a3 0xadc4ca41818bc2 0xb840c089a90cfe)))) (q (q (q (w 0x5444cf84f30aea 0x178443b81991262 0x224c4af823511b6 0x3a403b806f0d92) (w 0x131c61e81bc82a3 0x11ac03c83c5079a 0x178c4a380db0b82 0x6c0cc857f1206)) (q (w 0x21dc4af897d1182 0x2304079418191b6 0xac498817512fa 0x21dc0ba81810057) (w 0x14ac29e895311b6 0x257c05081510a22 0x1dc03786c91126 0xfc4cf40f381d2))) (q (q (w 0x14f4228842b0b3a 0x54627b889312be 0x2843c1802b10ed 0x1dc364889312be) (w 0xae03780e9046a 0xfc3ab83b10455 0x23044ce802b133e 0x224c03b895f12fa)) (q (w 0x3a40598931046a 0x16ba015c4d100de 0x28fc21582ed171a 0x257c4cf84f3007e) (w 0x294201fc1511126 0xfc2cc86270272 0x2cc0a884f70056 0x3a407982351262))))) (q (q (q (q (w 0x125a015c07700de 0x32643678835027e 0xc6c68c85e5157a 0x212201fc1990a7a) (w 0x1afc43b891b02ea 0x224c4af8c33106a 0x5d432341518bca 0x36c364889310ee)) (q (w 0x8d4015801b1206 0x60603b806f01d2 0x257c0c08485028d 0x267c2f286c91126) (w 0x240c06d81510b32 0x13dc01581990036 0x3cc03780e9046a 0x116c4a3414780ee))) (q (q (w 0x1fbc1e18469045a 0x27fc0a2871300e6 0x144429d84990f8e 0x6c48180db028e) (w 0x1b244af82350056 0x158c074807700de 0x2d74653402b81e6 0xa54167406f881a)) (q (w 0x1406f802b12de 0x224c18d81f081bf 0xc640bf81791262 0x37c481802b12de) (w 0x6d40c5847481d3 0x267c1bc807081e7 0x1fe40f28a2f0ac6 0x21dc0be88230ed2)))) (q (q (q (w 0x1002038c43b1126 0x2d45de8109118e 0xb1425f844d1082 0x3cc4958caf051e) (w 0x224c0c580c500e2 0x25bc07483b30876 0x240c03b895f0056 0x33f2038c95301be)) (q (w 0xdd4534839d016a 0x1403881b3087e 0x10ec449818b018a 0xac4b780e90766) (w 0x37c481807712be 0xa9c2b3407192a6 0x1fe435481e5145e 0x1db43b483e5107e))) (q (q (w 0x208c2e086f31656 0x1c1443b414781b6 0xae4495814702fa 0x25f403882ed062e) (w 0xecc21d8893133a 0x257c015896f01d2 0x254c06f890300ee 0x91c0bf814680e3)) (q (w 0x2674481897d1262 0x254c07483b300e2 0xac4b7807712be 0xfb42b3407181be) (w 0x1ab40f28a2f054e 0x1da441f87f90d52 0x5ac37986b10eda 0xabc194891a81d3)))))))) (q (q (q (q (q (q (q (w 0x14e42b382710a8e 0x1ab433386b907da 0x1e8441f87f90d52 0x143b5876d0ed2) (w 0x1c4261897d0012 0xac4b78569133a 0x11e20a3c07712be 0x33ec3eb89bd00ea)) (q (w 0x13442b28aa90f72 0x5441f6883a82a3 0x257c4be88c10cce 0x51c0b68ac30856) (w 0x130c0678509029e 0xac4b7899d01d2 0x240c4be807712be 0x25ba074c07101be))) (q (q (w 0x53a0a3c02b0a9a 0x62c2848141089e 0xde43938b4301c2 0x3a44cf82ed048e) (w 0x51c2b189cb0ad2 0x25bc03b895f0012 0x37c03884c30056 0x238c408801281bf)) (q (w 0x5f443b806b00ee 0x130c0708509029e 0x25bc0bc889300e2 0x3a606f81730056) (w 0xdd449582b901e5 0x24c443b889301d2 0x37c0bf817d02f2 0x130c5cb802b12de)))) (q (q (q (w 0x14c45ca40df80e2 0x1c603884c301be 0x1d0a06fc4c307a1 0x134400040e989a2) (w 0x3ce26887488003 0x2e920a3c4d10e95 0x13442c1415189a2 0x65e26887bc8303)) (q (w 0x1efa0d9c4d11451 0x134439e41b589a2 0x7c62688740837b 0xefa115c4d10e21) (w 0x134432f423589a2 0x8262688208850f 0x2f62147c4d11731 0x134467d429589a2))) (q (q (w 0xa9e2688ce6854b 0x4a215bc4d10af9 0x1344141412989a2 0xb062688d3a8507) (w 0x9ca162c4d114c9 0x134458b427389a2 0xb6626882de859f 0xa4216fc4d11669)) (q (w 0x1344644429189a2 0xbd626885ba85cf 0xe42180c4d10ec9 0x1344112431989a2) (w 0xe462688aa8844b 0x2aa1d8c4d10b01 0x37341b440ab89a2 0x1bfc298853714a2))))) (q (q (q (q (w 0x1ffc3d8838f05da 0x272c0fe893103ca 0xd041b78af306ca 0x184402a41fd8d3e) (w 0x171459e84e90f46 0xda60fe89e70d3e 0x4a1dec5ef14a1 0x168c17083bd0d0a)) (q (w 0x267c0fe89e706d2 0x272a0fec84b0a86 0x1274150856317fa 0xda62a1869f14a6) (w 0x5fc3648c7f1261 0x1fbc1b4899f1646 0x265415a840d028a 0x150c0fe8683128e))) (q (q (w 0x2fbc17043698cfe 0x1c45d786c8877b 0x1f142a380b500ee 0x1c3c4e2833e816b) (w 0x2d6c37b83a2877f 0x5e41a0887712de 0x191c3cf817302ea 0x1b240eb899f0baa)) (q (w 0x224c06783bf12be 0x75e05a800900ca 0x21dc4b786f718cd 0x154c0ba817905da) (w 0xa3444986c90c8e 0x75c004806504e2 0x33c00d8903016a 0x53c0ab8cae877f)))) (q (q (q (w 0x2b14210814b0b62 0x2e742ad84df015a 0x194225870f138a 0x2d41df828d052e) (w 0x1a62056cd9903ae 0x119c32440b58e1e 0x66429585e50bc2 0x272c0d3414b8556)) (q (w 0x15320ebc95f0d92 0x272c0eb8179156a 0x52c4b786c11126 0x2b605680b50297) (w 0x35ba0ebc85b05c1 0x6541c98853088a 0x53c4b786ef10ee 0x2374288899b0922))) (q (q (w 0x143c00f8aa1128e 0xd3414280ad0896 0x2b400280030276 0x52a09dc6c10222) (w 0x1a620a5c0ad01ca 0x4ec0a5819581ca 0x3ac17540ad815a 0x1f9c65740eb8526)) (q (w 0xad4170825504b2 0x21dc221841d0132 0x1bbc2c985210cde 0x10dc4a383df133e) (w 0x53c1238aa10a1e 0x224c1dc8a0101ca 0x24c40ca81110266 0x14444cd896f015a)))))) (q (q (q (q (q (w 0x112c54c80eb11ba 0x2a244f282788133 0x216c347832b1856 0x251c2d5887705c2) (w 0x15c2108563149a 0x156c16189c5080e 0x26438787c50ac2 0x26603b844b12de)) (q (w 0x29341b68a4710b5 0x1f144e2805705c2 0x156c40786fb11ba 0x26434b80770ac2) (w 0x191a075c0ad0896 0x5dc075813b8222 0x1a5c44980ad1262 0x3ae067844b0132))) (q (q (w 0x1bec1ef81ab0569 0x2d42d6850f060e 0x266225809901d6 0x177a05ac359051d) (w 0x4c6cc83e113be 0x2044295850d0132 0x11ac4a8887681d7 0x188a0a5cb6511b6)) (q (w 0x4c6e68995168a 0x257c07583dd128e 0x14ac28683c30132 0x6560bf893081d7) (w 0x76417041ab92de 0x1dc457d89cb133e 0xf8433d8995081a 0x251c4b7809912be)))) (q (q (q (w 0x3ac286849d1022 0x272c3b842598a12 0xb841a089950f9a 0x240c3d8862f1b9a) (w 0x24c44ce807f0b9e 0x1bf203fc94712be 0x85c32986510c66 0x101c20489950456)) (q (w 0x175457d87711446 0x15a4372849d12fa 0x1fc0fe82e3133e 0x9641f183d707ea) (w 0x6ac4b7895f0f8a 0x20440098947015a 0x1434284849d0986 0xe3203fc09901d6))) (q (q (w 0x25bc4af81fd08ee 0x1f4c4a380ad0356 0x85e04c81450fde 0x10341c6837b1b95) (w 0x26741238dcd132a 0x5143e987ef042e 0x251c009807f0052 0x14241e1849d1022)) (q (w 0x2644af89310a1a 0x2b407581ab12de 0x1fe22b816c8053 0x26f40de811f1472) (w 0x153423887530722 0x25f40088665028a 0x14440fe899d1182 0x25bc04c895f0052))))) (q (q (q (q (w 0x251c05680eb0356 0x224c0ec899e83fb 0x1444530884b05c2 0x25bc04c895f0052) (w 0x7f405680eb0356 0xdcc2a940299022 0x33c28885030b4a 0x6ac527840281d7)) (q (w 0x204400980ad02e6 0x26b451f41d98132 0x28ec25a81d902d6 0x5142a9875304e2) (w 0x24c44ce824701d6 0x240c01480cf015a 0x15a41a085bc81d7 0x1f44b7885b037a))) (q (q (w 0x152c0a58111023e 0x24c4460897d02d6 0x251c067895f015a 0x204400982e3133e) (w 0x288c0a287d30ea6 0x2642e787b10baa 0x38407287c5007a 0x184c20140298052)) (q (w 0x2b40b981ab0166 0x25ba014c0eb0052 0xa4288852906d2 0x204404c895f01d6) (w 0x192014c60d05c2 0x9bc60b40658012 0x2b60bc82908133 0x2172075c49d0fd5)))) (q (q (q (w 0x265a0a5c71f1382 0x2404497891905fe 0x144c0c041d99332 0x15bc4da82a90a2e) (w 0x1d5c3fc861513e2 0x85e225855a83fb 0x322a115c1bd0365 0x1424501852b025a)) (q (w 0x112c34c805315a2 0x280c016839284b3 0xe24096887b10a6 0x14ac4b98c8b02fa) (w 0x1a642d68ae9029e 0x9660b9844b04b2 0x9844658a0b1ad1 0xb4035809504ce))) (q (q (w 0x5f40bf887b126e 0x2c7c0b989731916 0x5cc50183b90106 0x230c495426190d6) (w 0x1bb2133c0c502c2 0x4c1ed867d056a 0x21ec49b806b04ce 0x25cc645817d02fe)) (q (w 0x1424041852b0a62 0x984133c4c315d2 0x98612c886b02e6 0x99e435817304cd) (w 0x21ec042c08505c1 0x94295897302fa 0x96413082671406 0x9860b98b1e84b3))))))) (q (q (q (q (q (w 0x21ec0bf8c01126d 0x984645897302fa 0x99e6008c8a84c3 0x5cc13384891441) (w 0x23344b9426784c2 0x99c49b882d02fe 0x141a133c261029e 0xff41f88a43099a)) (q (w 0x28842c6868b0b36 0x225c49b8973119e 0x21ec0ba817b02fa 0x964130814f04ce) (w 0x88c104425982e6 0x8262068ca70c7e 0x98615a85ed0b95 0x99e64987510c29))) (q (q (w 0xb8210ac21505c1 0x10cc42142138426 0x2f6c160426f87ca 0x29aa146c6d90796) (w 0xa943a2428f8822 0x23044be891b0686 0x5fc4ac896e8523 0xa4e4988b790806)) (q (w 0x434062802d0f89 0x191a084c1890212 0x30b20c4c77d0596 0x8e2155c32b0192) (w 0x17ac1a287511056 0x1e6430a85d30c1e 0x25f44ca85cd1672 0xb4413942c19182)))) (q (q (q (w 0x22fc3d6879b040e 0x9ce3ab85cf048a 0x23044be898d0582 0x9cc16c42c3932a) (w 0x23044be8811128e 0xd1451f4273932a 0x2ec06b895f04e6 0x246a139c91b03f2)) (q (w 0x21da165c1f90fe2 0x14c401e80750212 0x5ac46b80cf054a 0x2784460816d1046) (w 0xbc41238745007b 0xb1c460897d05da 0x2a2c1a2834303f2 0x42648d82cb070e))) (q (q (w 0x23043a281f90079 0x22fa01eca8b12fa 0x163c296894700f6 0x2cac15287d111ae) (w 0x230413d80bb04e6 0x2ee4af81f91236 0x277429c88110131 0x1c445589e70d3e)) (q (w 0xc5418e8caf0176 0xd040fc82c7007a 0x2a2c4be88c10e8a 0x246c4988349133e) (w 0x1c60b98ab2807b 0x1a4405dc269113d 0x21da134c1731492 0x5fc484427382fa))))) (q (q (q (q (w 0xc1e0bf893685d7 0xc56034837d02c1 0x297218ec5631469 0x144c57e43698a92) (w 0x129415f87630a2e 0x1f943a983cb038e 0x1e621b9c1450fde 0x512112c35b044a)) (q (w 0x240a1adc3cb131e 0x147c115437d9572 0x101421680450946 0x5b45c587ab03ca) (w 0x15ac3a987ef0ff6 0xe362b1837a83cb 0x11b422f842f0add 0xc921c8c1450fa6))) (q (q (w 0x2422192c16d00fa 0x3721c9c925024a 0x2754583807d03e2 0x14740d940dd937a) (w 0x1d4c4de82a50caa 0x94c38f41f1828a 0x27a4166425584aa 0x39401682ba859b)) (q (w 0xf1613d8148877f 0xb821e6c7bb11a1 0x12740d343d79176 0xe7421f8d1c87b7) (w 0x1a2c3e18a0c87bb 0x16342f2847f07bf 0x21da1f1c52b0bc2 0x5cc1f1889302ea)))) (q (w 0xd045ad82cc87db 0x21ec533877b10ca 0x6c0b9817510f2 0x2e1433a8102859b) (w 0x14ac2f083ed0cee 0x3ed82e6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,8264798949741574537249),(9,995415378846400626),(13,1581239),(14,616567892894606993431144882291),(16,131956093706387),(17,1053962173599563979),(18,118761685377159),(19,981890282352754721),(20,131955825270898),(21,16107970707),(23,6789163015433138372743),(24,7969898751338625532039),(27,72845750544066088493457553),(28,1139532212229529633),(30,2776769484514664250361113221111643952482943008),(31,1121528263711662194),(35,30225064172449968842620944),(37,113652235457531251960594505),(38,544759510679549847462585991314),(39,6494024117452704669832),(40,7822351841238105333899),(42,9335174029561080512725),(46,130305953980587),(47,507612241893141447603477659787),(48,136902151102609),(50,106113409409163),(51,123709487816849),(54,58830449360938),(55,901329760961706433389148102732),(56,106115020226593),(59,16107921555),(63,10551902445167423258650),(65,14228750536),(66,9731956871),(69,1035933477075992609),(70,569518312461471699435135221875),(72,15101190301),(76,8154442781860782784658),(77,203417369329699),(81,8670956121169920614514),(85,282281462117727569246540791830),(86,3689785713937504026653),(87,594280739692087816296491311184),(88,12986944727089064566861),(89,12886179873),(90,20771641865699893555423531057457561634),(92,227),(93,132504104542368),(96,4239271222677328702707396220436494),(97,864793393506025505),(99,7933059316282607976595),(102,995394484165582994),(106,53199119357155448965939336),(110,5800994477726347653479185984520210),(111,7932901677101107798130),(116,1787947744971800582),(117,116004315774998),(118,1121528812796313769),(121,1823976541990764550),(123,70730646931578211273465906),(124,139103322218696),(125,96768433111182),(126,8670811972445465002098),(129,69521536658088626178605256),(132,594277112176858274356655480864),(133,63173790476717909945270418),(137,626472621396740794924316057715),(138,990912328102273181),(141,940939013525403961419945697309),(147,118761685827767),(148,222846737750257574251306500102),(156,1884387),(157,10402136086),(158,5111711971772808855189187672096916),(159,123709286916303),(160,544759510679549847462585925770),(162,428),(163,1841990940500246534),(164,309521584070553912365539541018),(165,132504037228577),(167,14564384972),(168,123623216985037856403734538),(171,123709555220649),(181,157232310468630),(182,157232310468622),(183,157232310435854),(184,157231907782670),(192,307039356319764441765379637276),(193,35738154893360),(194,1540279456911474758),(195,1139531114798792861),(196,2213875032562933694490),(199,29319698144468330805903375),(202,131954281029665),(203,1824012830304206920),(205,856730678146176996345218302044),(210,9150449853955188408377),(211,50583642456090),(212,98416089710726),(213,131956429291553),(214,14905419600110310195234),(215,75264635367604908268863694),(216,95117554827398),(217,1747451636638908488),(218,1837523629186318408),(219,842266599142613106),(220,106114617548957),(221,9335038905077034336289),(222,1751918947952836614),(223,616566681902405201593383755835),(225,8486488680432690946162),(227,4243215057748501389391),(228,136129065422589525367342973100914511101970),(231,9187496482082192269426),(232,824254950284402785),(233,2398342472750273396758),(234,15436898479),(235,846779544618713202),(236,6490995069910369124448569723273248),(237,1035927981128999046),(238,1013416031379906705),(241,1139543211977171104),(242,39187862002565851698234421603996783074103015915526),(245,1612345298024603689),(246,981897980947316763),(247,7505070978810781986962331767668786),(248,164713282907300588285135744695686408699927),(249,981886983751221391),(251,139103053766856),(252,131956026589211),(253,8855085723760007274528),(254,168796671310349376384616913939611663990812),(255,128102769434758),(260,7342497225312352008643820904333318),(261,1342130966025822218),(263,111829881547431942942285874),(264,1017933924591100018),(265,12550758539),(266,15772115115),(267,990912328974418034),(268,8855301948774091218962),(269,53332488609809),(274,309515236545796537423426199578),(276,1135043461982617789),(277,247613398103517339262421909510),(278,1558296054712582170),(280,6899915547366716153995),(281,614091105973980453186603057297),(282,36272091640008665385730100),(283,76473745587108476802629746),(284,33801217365467661710456948560858443338369357676578),(286,8338914727845095194738),(287,3408064),(289,1117015865776078881),(290,517946396431958042),(291,1117024661869609017),(294,7870367244415686452791706793541649),(295,450647957179637375412354629649),(298,1008903635055517729),(300,9298127369542132793377),(302,123709622509772),(303,4612231017210795745367),(304,70730536237639808068935794),(306,72845455256526777952116872),(307,517972787999858726),(308,8892199924577413636129),(311,2028471242300673572443619741220870),(313,131951059804193),(316,136355885326525),(320,11289920813158069854226),(321,34456525915544701768908806),(322,10133700634),(323,1842004685469474822),(324,100617462112370),(326,465525387689586840804952077866808587239439),(327,13355924648407215857675),(328,4868238838218310382446490882859018),(329,16107700257),(330,15053106169082507141192),(331,102816350888050),(332,123708548587665),(333,1490998),(334,819754100241612915),(335,837768498751094899),(336,1558296054712647754),(338,1751930493898776586),(339,1751932692922064902),(340,1504253408134668358),(341,465518956195888506315018961035),(344,869298094189404320),(346,15705358563),(347,15052993577442286829597),(348,131954348859564),(349,972877036052988040),(351,104584702257691367991533587),(352,4868357695575204095682181102698528),(353,2676407966336750356631573570905037057086930950),(354,17780452833154253255857309269333590034),(356,123157450194977),(357,8855419042361650937911),(358,5111781306388904940567974688071709),(359,123623216840922668328001550),(360,6491138615640113003696900110884896),(364,247611886540355916106073128992),(366,1000285777286429109445917474850),(367,15052993577442018517068),(368,174),(369,1139547609688113266),(371,23575307942155871548686342),(373,864793389546553377),(378,1010265462141132823407404638240),(380,11806461178465904492561),(381,74957828291419568188260392),(382,297135834935421606908995633186),(383,96718677800160054364004384),(384,8276094658304262991257188937498653),(385,9335174029561080242357),(386,623994323983120657238178144306),(387,1135012667535925281),(388,6490985157319089344654892337651744),(393,9335174029558597247157),(394,76472675437228434505498769),(396,47688082829932397421023843468236267546),(398,995358745675096090),(402,470998318052152864412217456978727369179162),(405,810745251450986635),(406,995413729243398291),(421,131956496621584),(422,131956093452321),(423,14020088509751536082989),(424,76171477301751673844031576),(426,114859759342597481028821024),(429,463918595677175822),(436,111832242766699426004688923),(438,986391134678147211),(441,2332732150294759455681992286552070),(445,76472675203001665288863776),(446,1080966177365057587),(447,569518312498392242719450267763),(448,7932928700348072337544),(449,9298010295746184970396),(450,6936818041063652671602),(452,121510733349021),(454,76469022621574281231269920),(455,1441187618913452064),(456,436892599731879950),(457,981890284365807643),(458,51509958133631061579194132508990128138),(459,32342160285471893740584982),(460,1013430325567782945),(461,1139531115805499549),(467,1139540462862344349),(468,4612203991214515216463),(469,7969898749689358090385),(470,2332724718724998253256490438705158),(471,224308023345251),(472,517249969361716922252418954640481151582236),(473,1117024664017354841),(476,14430052487),(478,102815814008966),(479,7969961813278951874695),(480,75264635363109005894017224),(482,309521584070553912365539581978),(486,9298276038360434098290),(487,7933018773990558294152),(488,7933045805483725848723),(489,6899902032168378056819),(491,16376021106),(493,116004651491354),(494,4543737651690220044629892014415968),(495,68010231796106400993231005),(497,1013428126611669149),(499,960673812940915499691307376719),(500,124258908258418),(501,1013430325232271517),(502,1013428126611537953),(503,37783175028475312430604314),(505,995413729243398294),(508,927847086824210465),(511,1135012671697158205),(514,1585320401323032608),(521,1558304301049856011),(522,12618036865563303231567),(523,12175328519691929477130),(524,1139531116141191322),(525,136904298930380),(529,1139547605325471858),(530,8080637785666051260531),(532,61057211016662830317445259),(549,120410953375858),(554,136903762043084),(556,1080992561147732067),(558,1504246261309063238),(560,1504246261309030414),(561,1504245711217672206),(562,16107561038),(574,116562259992721),(576,3547423),(577,1013431426891784399),(579,16107708470),(581,72845344589573134576918664),(582,1008912431550955553),(592,517967839459205205),(597,594281948618137117805397671962),(598,12470404365078758055954),(599,12470512451469814947858),(602,118211795902578),(603,2213875024315052933142),(604,120410819158130),(610,120410684416114),(612,121510397894811),(613,579422134970316159343226077299),(614,981901281160478835),(621,563009333223759931),(623,120410617782426),(624,827014676889565655717609332750),(627,1080990368231252039),(629,9335115470120399896733),(632,139103322112157),(633,1135039057962213437),(634,1139528917520195698),(636,3579082731498989117472),(638,1540279456911474710),(639,1540279456911376406),(640,1540278906820018198),(645,1558295504352788506),(657,9187514494833447780466),(659,134155586650226),(665,123709823844545),(668,134154512908402),(671,1013428677374443677),(672,9150634522432981614804),(675,842271545871089778),(677,2147663886),(678,53332488683552),(679,563016481593032760),(681,30790016974870),(687,103371644007166285533864018),(695,53332488618016),(708,13208332681419567013961),(712,8080633258976881098892),(722,66528238829624),(723,1523770),(724,1008902535140999201),(726,986407080079573106),(729,309521583406471142754828648480),(730,12987052816778052313120),(731,131951865110561),(732,9664323599),(735,12322888959833724805134),(743,432),(744,6936818032816577208460),(745,420),(746,416),(747,1135044009322422387),(748,1139516821147631786),(749,32989308600346),(756,37480722140563735033741346),(760,626472622134709627167352127603),(761,136355885244595),(763,206716307021912),(766,124806650757288),(768,1008905284121591904),(769,1080969474154668091),(770,1121530462131069129),(771,8486466157489234174016),(772,31608697296444705490859237808514012121835503763462),(774,16107659447),(775,35737886392352),(777,1121520013012082833),(778,424),(779,9334894774494520754291),(782,1612415116274950179),(783,13208413748962376736809),(784,6899902034917157068915),(785,481935193277063238),(786,53199119357155448965939335),(789,32438948806682),(790,98968060395688),(791,11806461178467179749408),(794,106115288629387),(796,109412029908202684592807978),(797,70730241089747271422206090),(798,7121285473553672781938),(801,76473708738656327737770163),(802,8634112177563386011744),(803,2147696662),(804,8302030246898474532978),(806,139103321989301),(807,72544293987523164351414387),(810,2028481148239097785172451578347543),(813,32947139636544433371283490),(814,1639378441399263276),(817,12482887738),(819,1585320401054597152),(820,14020088512500852293692),(821,66194370657973198062354454),(823,1139531116342493384),(824,1080994218401956012),(832,9187473962985214705800),(835,100954161410918086504693774),(836,11806479223652350337056),(837,123709890822301),(838,7121253958802984001682),(839,102816485294234),(841,1035926881885814886),(842,7600869300870537412623),(844,986406526230118514),(845,626472622134709627167687671923),(846,7932937721842857205875),(847,139104933027954),(850,119859250954267),(853,134704335839346),(855,53332220182560),(857,1693419988130267192),(858,616562451916671906465533198450),(859,1711436585663037500),(862,118761685434439),(863,139102583791803),(866,16175120611),(868,131956026343451),(869,921139219441970303187357696050),(870,1711436585662906428),(871,136905641074802),(872,1121523865665241272),(873,534855082268526168386226962446),(874,986406529451376754),(875,1017933926604423282),(876,103367400792108542871592982),(877,869297544567668850),(878,916146359274931756155043266610),(879,6937153602761000305435512970862614),(881,7600878292671192629274),(884,7342801794834034060705374474338346),(885,76171477238713925323776114),(886,9298276030116244635762),(888,1139547610761887858),(890,986394433816969373),(892,986406529921523826),(893,1013431426891849943),(900,76473745587107379774406770),(901,562985691509047338),(905,48384350666807),(906,9335133493865563725938),(907,9187491979034468393074),(908,1396163716999208998),(909,981890281547448353),(911,123158188392481),(913,517972787932479526),(916,2398346976348357214230),(919,63779392733266),(920,981886985562406939),(921,563003285842821152),(922,8486475169637500330190),(923,139104327827472),(924,1441187618913386528),(925,123709488234656),(927,13651153631026661179442),(930,14315123789751604543522),(934,15089887040847405711394),(935,3449143),(936,3481959),(937,3514655),(938,3547451),(939,413),(940,8043753311868605218931),(941,9150620994039631102049),(942,869293696008708231),(943,9335174016363585175666),(944,96723363809152957745070112),(947,1139513521807401075),(948,3383583),(951,916148173254470455447329333298),(952,481935743771099215),(953,869297544232173725),(954,9150512907648506642489),(956,106115489857681),(957,563016481593065532),(958,32989308665882),(960,916151800548483178192161366066),(961,16980385937),(963,1751932143837470730),(966,1288077325875019790),(967,282280554095039643588122443794),(969,10551929466763845304337),(970,8154429267762761384050),(972,35738154827808),(973,3547447),(974,950359589014364275),(976,3416379),(977,124259646742642),(978,124259109585010),(979,136902151053472),(983,1059731987518848873676346228762),(984,3547457),(985,517972787932512298),(992,8117553800061971415155),(993,981902930294153331),(994,131951194357894),(997,436899196801646618),(999,1085473625619144864),(1001,3514703),(1002,157240565883023),(1004,130306826453197),(1007,981904030141407378),(1008,3449175),(1009,67706708605181391469469725),(1010,3514711),(1012,6863013045421294633075),(1013,47834259308566),(1014,1687630),(1015,3514715),(1016,517946946456313882),(1018,869297544232247453),(1019,810742502202245148),(1021,3514721),(1022,1116972981198831736),(1024,1053941280395296874),(1025,1121520564580032626),(1026,69521204589668203077222534),(1027,3449191),(1029,10588949044705781800982),(1030,846820508149126327687409426454),(1031,1139534415481421978),(1032,207),(1033,8265006116423945207841),(1034,3416427),(1035,3481963),(1036,9298280541962477576307),(1038,9298280537015010918515),(1039,7969817691493806293137),(1041,1288077325875019802),(1042,7121289991996908454002),(1043,8634062630277010899082),(1044,3416435),(1045,3449203),(1047,75263971167721363864731762),(1048,1121502422638174368),(1050,123709286916241),(1051,12987070831177165439005),(1058,121510196109427),(1060,50031738748950),(1061,563003285842886688),(1063,136903694655602),(1064,65289669010057027776749704),(1065,990912328974811250),(1068,12618036865013211848759),(1070,105563586428961),(1071,1121520566325100658),(1072,1630361895557537869),(1075,106115489931409),(1077,118211795402866),(1078,123155772473377),(1080,67707963380147953391984673),(1086,9334921798841533825192),(1087,869297544567799922),(1090,56826413437437135541125235),(1092,1080987069696835665),(1094,1139547610090455154),(1096,1053928081825996833),(1100,70730462473201303516487794),(1101,7708108006276379231926934898696224),(1105,837768498281513018),(1110,1080983765054578771),(1112,981883686357368922),(1115,7822338331537795268742),(1118,1630431714076123171),(1119,50031738748942),(1121,106114214789265),(1125,1135006073687965820),(1128,9298276030114096889970),(1129,76473745654661374050680946),(1130,12953493661),(1131,1753174),(1132,106114483200145),(1134,986407080079450226),(1135,1121520016233332893),(1136,12618523262569463603279),(1137,8117414157133615882380),(1138,8634112156672665083962),(1139,792729752825872427),(1140,1135039055613829235),(1141,103366643761299),(1144,626472923849592661209804882034),(1146,9150593984536427307062),(1150,8670960626972464095346),(1158,9150593984536695742522),(1162,8043622688235273388188),(1169,12987052816778924843040),(1173,869298643206906003),(1177,76473598008652290116026483),(1180,1414166021082071069),(1184,1288072926284922897),(1190,8634112154473641828406),(1191,1666451723256750181),(1192,827030392408698227366784401425),(1196,15100780689),(1200,4612122917624860860448),(1204,544988887064903712),(1215,98967590625448),(1216,123709890977992),(1220,12953460909),(1232,12986944727088460570656),(1233,136901614207147),(1235,132505379938449),(1236,131953677688890),(1237,10551947485560669921312),(1239,1008908577555570715),(1240,547222696003834850093854457992),(1241,8338874179505261527154),(1243,1035947773545725979),(1245,8117288054694178029595),(1246,1288079526508888075),(1247,15101288593),(1249,72538648572195291275821096),(1252,8486488680436113793171),(1255,1035928528602734689),(1256,6789226010846232313882),(1257,851282596369686674),(1259,517514552912656481250752692360),(1260,12953395345),(1261,16175079581),(1263,118211527385238),(1266,136904768676024),(1267,1139547609687883890),(1268,869298094256513184),(1269,1139513522008596634),(1270,824251651279978631),(1271,75264118786712700137881800),(1272,3481935),(1273,98967590600871),(1274,1013415479811899425),(1275,8338910223695174844530),(1276,12886081569),(1277,12953460881),(1278,1835104),(1279,1745010702),(1282,12765664862997775466555),(1283,1013428677307007133),(1284,1013430323420307610),(1285,106115288629383),(1287,11806479192865622130720),(1288,6752323570481717493896),(1289,477901076856384955207629643834),(1290,1121520016233693344),(1293,869290946961080477),(1294,1139516820342284448),(1297,3416445),(1299,15033819232),(1301,986394433817034909),(1302,8302021240248908120221),(1303,12987070831177367224352),(1305,869298093920878737),(1306,517964540790104090),(1307,3416411),(1308,50032745381907),(1310,1139534415279685789),(1311,35738154893344),(1315,41874576557865098696580131602163679366),(1317,12986944727638216384544),(1320,76473745587107379573063794),(1321,1139547610090717298),(1322,1504317188130594886),(1323,1103481976277581939),(1324,106114617516192),(1325,6789226074074258546785),(1327,12765664862997775466522),(1329,869297543829495962),(1332,55616786528940122130481286),(1334,14020088509751603503133),(1335,1441187618846343197),(1336,990912328303599755),(1337,12953395360),(1338,12953460905),(1339,986406529451647123),(1340,463919145969901590),(1341,927843788289327131),(1342,11806479192865622065184),(1343,11585073225236054728730),(1344,792357796619945127609552519200),(1345,886458769066929894236673728519),(1346,1080977166776803345),(1347,9335151511563212128465),(1349,1080969476168712253),(1350,968374537145409671),(1351,8486470663288824971398),(1352,594279228978066643760893263987),(1357,4612167953620597448730),(1361,70730241089747271422132338),(1363,1139513521673158810),(1367,12618090910408166268998),(1368,9187577558973267247304),(1371,517973337956999210),(1373,1017933926738837618),(1374,123709555318944),(1376,517946396499173398),(1378,869297544030929050),(1379,927841588460568591),(1381,123709823721632),(1382,139104060407869),(1383,13651694059682874056754),(1386,9298023808193931911324),(1387,343),(1388,517963990832963606),(1389,1117005966950203407),(1390,1121530462131003561),(1393,15101141137),(1396,118211594494102),(1398,1966186),(1400,9335174029561348718773),(1402,2312442301262406305528384630046738),(1405,563003285842837578),(1406,2028466290842674116885172300431366),(1408,1121520016703504534),(1409,8634067138824709456076),(1410,11806479192865420607517),(1413,7969961829224621981831),(1417,2028466291749516060052333485178886),(1427,7018293144695921571928420030791706),(1436,562985691509030944),(1437,563003285104230429),(1444,9335151511563212128460),(1446,8117553796211801292946),(1449,11437499272096421175334),(1451,118761685926023),(1452,106114684551225),(1455,119857236893723),(1456,8486475169637500305608),(1458,1121520017039089872),(1462,1288114711418036256),(1467,123709823836320),(1473,65289927295978363696545927),(1475,102266997989527),(1481,75264118786712700272099528),(1487,1396163716999209010),(1489,120960977551443),(1493,131951864799259),(1494,132504104665233),(1495,869297544366366874),(1496,131953878859803),(1498,1288072926284955665),(1511,55012618834602977764950150),(1512,1085491220019650705),(1513,123708816728209),(1517,1540294300318351379),(1523,1053957225595887754),(1531,864790096045736000),(1532,136902151110816),(1533,65289816399338940637790344),(1539,1666466560019808338),(1541,8080646800015084404883),(1543,118761684885527),(1547,995415378779332754),(1557,55919534564749182701256838),(1560,846779545893945483),(1566,2028466291749516073564784185065478),(1567,9335151511563211866284),(1574,990912328102027403),(1575,1139531114798727325),(1576,1139516821147680944),(1578,1139547610761617589),(1582,12765628834750780792858),(1587,123708011643056),(1589,1080981022584717456),(1592,8597218685024632193230),(1596,14020088509750865256508),(1598,1121514518809747640),(1603,9187451425743409750152),(1611,123158188490785),(1612,136903225057464),(1618,1116991675178483832),(1621,136903627563186),(1623,131953476337832),(1628,1121502422705234089),(1632,1058466323049701515),(1639,120410617364555),(1641,123708011577513),(1643,11437499272096421175318),(1645,1008919579114192929),(1646,1139531116342124698),(1650,12470512453119216607250),(1653,950361788171845811),(1655,1013428677307007121),(1659,792729753094307879),(1664,1035933474257379361),(1665,139102986346675),(1670,1396217593001820182),(1675,1085491220019675281),(1677,104580938887782969943646267),(1683,67706967152374187872616481),(1686,1053947873035296801),(1688,9150404801458388541468),(1689,76169411027718040785748122),(1694,1121515067961442473),(1696,139104932790453),(1701,136904768684089),(1703,241),(1705,1053965470992777249),(1707,981902378725490711),(1712,119857237680263),(1717,62870046285209169762017416),(1725,1008926176184057889),(1727,111829881506892948957519927),(1734,85771571437601),(1736,106115489988753),(1740,231),(1741,837755302261776400),(1746,1135039057962475613),(1749,1135026965348057115),(1750,8043649714780571410522),(1752,69521167673662056447795350),(1754,11437526317883373985814),(1759,66498041368780108440174737),(1762,1139534415481405600),(1766,235)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17846778d990205 0xfb4081c2990a56 0x204170429982e6 0x10060b988c287db) (w 0x282c03589df116d 0x35404a809d0c6a 0x13406580ff01e2 0xc5400640d5873a)) (q (w 0xf540444315818a 0x57c03580630106 0x3c401281f30a1a 0x13406a80cb0202) (w 0x28cc1ce8311062a 0x1a4465431586f2 0x100e1ce815f0622 0x10261b883751195))) (q (q (w 0x7cc02980e104b1 0x1a447180d48843 0x100c18888cb0842 0x100418a8409073a) (w 0x14c06a431582e6 0x1a40af814111c6 0xe7418888b100a7 0xdd402940d59b5a)) (q (w 0x15a41ee83110c02 0x5cc14c831501aa 0x92029c5630802 0x1a40d881610202) (w 0x27c4d387c481ab 0x5060b080cb01fe 0x41c067880b0fa9 0x1ac047814d029e)))) (q (q (q (w 0x282c451823d0282 0xbb400d80d50bfa 0x4c4096839d0622 0x25fc4f980fa811f) (w 0x18940d840d58622 0x4b4098808f01aa 0x158c200801b0536 0x23e0b9839d00a6)) (q (w 0x27404486790f89 0x20c28683f107aa 0x3fc06280f11416 0x1a403180cb0202) (w 0x23c0af8dbf00d6 0x2262b18173073a 0xbb418d854f1949 0x180411e85c9074a))) (q (q (w 0xdc41ba84090bfa 0x5cc029808906f2 0x14e20082990036 0x335a044c06105c1) (w 0x21340b1879b16b2 0x22465286690292 0x17f4451823d04f6 0xde41b883750812)) (q (w 0x5cc00d829b0682 0x5cc3bc80530802 0xf6c1e283e8811f 0xe942fe831b194a) (w 0x274c20488a3024a 0xdc41ba892b1b5a 0x23c6c8834106f2 0x6c14d817300a6))))) (q (q (q (q (w 0x27ec0b987730802 0x1fdc0bc860080a7 0x3560b98778811f 0x14c078c401011d) (w 0x1f8c44540ff8532 0x353c02985b68203 0xa6c07f83610202 0xd0402982990036)) (q (w 0xa644fe40ff81aa 0x23a080c0530b6e 0x23e0b987cf0176 0x269c4358b870799) (w 0x5cc5d68bf90466 0x404047826d01fe 0xa6406a83770476 0xa6402980f100a6))) (q (q (w 0x16dc4b7405380e2 0x23e2988d4080e3 0x1234029c9fb00a5 0xbc00340bb8532) (w 0x29a2017c0e51416 0x3a06ac1730b52 0x14c43680e100ca 0xc5c69340658532)) (q (w 0x35207fc86d06ea 0x356032829900a6 0xc629780e50061 0x40629783f70a19) (w 0xec18b80d505c1 0xee03280530202 0xec08280ff0745 0xa6402980bb00ca)))) (q (q (q (w 0x9a430040d582e6 0xb8207fc86d04c6 0x354300810184aa 0x19401d8105062e) (w 0x9cc14c80bb02e6 0x41418b80d501fe 0x14c0b980650076 0xb8201dc0bb0532)) (q (w 0xec05d80658eba 0xec01783750746 0x14c0b9886d0176 0x2c007402f8532) (w 0x7c0ff400f800e 0xe7200fc10d0a1a 0x5cc00783750202 0x21b401780c50176))) (q (q (w 0x29ca01dc29900a6 0x23f201dc03b02e6 0x6e417040d58712 0x31401d8317001e) (w 0x14c05d886d005e 0x112404a402f8532 0x21404b403b813a 0xf64428405380d6)) (q (w 0x1ac0348083000e 0x2760b98b82810b 0x5cc04e85e50e3d 0x554018409d805e) (w 0x212018c5e70d16 0xefc08681070196 0x394018871f005a 0xc60178173013a)))))) (q (q (q (q (q (w 0x5cc01885e5192d 0x34044b54031805e 0x2761758910810b 0x325c38f802d00a5) (w 0xbc0b9852b029e 0x1a2c2f040318062 0x5cc38f885d0a56 0xb401883fd005e)) (q (w 0x1a2c04c8b0a80a7 0x32c09f85e10b1a 0x3940838031000a 0x2ee02981730a56) (w 0x41c05d80cd0bc1 0x5cc072852b0576 0x1a05dc053000a 0xefc08681f50202))) (q (q (w 0x941dc80830076 0x14c07281070196 0x5cc017871f192e 0x19ec6a940258176) (w 0x14e4d382928077 0x2ec38f80250a4a 0x1562012c02f0062 0x204a018c4c1025a)) (q (w 0x325c0128031189a 0x10a41704031805e 0xc9c1a082aa8177 0xb842148203009e) (w 0x5cc13d85cf0eaa 0x944098063013a 0xbc38f8035192e 0x277c1f68096809f)))) (q (q (q (w 0x5cc027829b01ce 0x1c7c1c4803500c6 0x4c401888110f2a 0xbc64b80251026) (w 0xe240a783aa809f 0x165402780e1018a 0xbc38f8c970062 0x4b40dd82588063)) (q (w 0x325c00480e10982 0xc1c4b9404f805e 0x3fe19582e0819b 0x32c0418035012a) (w 0x21c402b841f0192 0x334409859700c6 0x325c0128173009e 0x13e018802f0e3e))) (q (q (w 0x20c01a8053012d 0x18c02b841f0b22 0xbc38f8c9702e6 0xe2401a83ce80a7) (w 0xacc09e41018b2a 0x13041e8810102ba 0x5cc0298813018a 0xbc38f8c97004a)) (q (w 0x4b440940538e0e 0xc402780530262 0xc6012802f192e 0xc42c6817316ed) (w 0x13c0178398809f 0x2ba404140318062 0x281c1ef85e0809f 0x19c059405384ba))))) (q (q (q (q (w 0xe2c5604101805e 0x27d442e41058fe2 0x188a083c02f0202 0x336c0188d7b08d6) (w 0xec01781070786 0x941f0802f020e 0x2f4266413d87e2 0x269c0178292817b)) (q (w 0x41c01785250e3e 0x50625a8504827f 0x33c27189bb0209 0x5040b9850d0a0a) (w 0x92c07d41418196 0xd040f980590306 0x252026c04d02b6 0x32407780ff07da))) (q (q (w 0x325c0318173009a 0xbcc16a81c10e3e 0x1e6c14d80cf0486 0x24c643404d8b9e) (w 0xec0ed40938656 0x1642858249081a 0xcc077815b0222 0x5cc0408093012a)) (q (w 0x1c7c64b806319b6 0x5143f7804d05c2 0x9440981271af6 0x141404c849d0a1a) (w 0x4f40178107027e 0x204c03181410062 0x27438f8c97004a 0x4f409f81270536)))) (q (q (q (w 0x1432018c02f020e 0x4f409f803101c2 0xc44d389308063 0xc601781070e3e) (w 0xedc1dd8d4f0929 0xc640881070062 0xc601881730e75 0xc401dc02f0355)) (q (w 0x3fc04f40319a9e 0x13603180c901de 0xcc04f81f50219 0x1be402b8d6a80b3) (w 0xcb41c48813006a 0x112c10b86d509be 0x325c01281730266 0xd6018802f0e3e))) (q (q (w 0x151c09580c501bd 0x325c01880251026 0x4bc05d4081805e 0x325c018871f0102) (w 0xd9c0ac4093805e 0x84c04040998192 0x32c4eb409f8062 0x25401181f508fa)) (q (w 0x20a011c033012e 0x4c065805107aa 0xdac0af815900be 0x24c02b80230016) (w 0x18c6e68099013e 0x5cc01a8081025e 0xbc38f8c970062 0x204c0978c308047))))))) (q (q (q (q (q (q (w 0x5cc034836b0ba2 0x1c7c64b8031004a 0x9ac2454035805e 0x5cc0a780518356) (w 0x1c7c01a800b0066 0x14202fc02f192e 0x1c7c01a800b0066 0x1460178173192e)) (q (w 0xb82034c0e7103d 0xcc0b9810f0462 0x13402c40818e3e 0x204065808307e2) (w 0x17c0288069053a 0x8c00480350016 0x325c09780990e3e 0x13601781730062))) (q (q (w 0x20c02680370075 0xa7402880810196 0x8c38f805f00d2 0x4bc04c800b0012) (w 0x5cc018802f192e 0x7d44d84009806a 0x56c00680330702 0x4ac07080c50132)) (q (w 0x940b980091026 0xbc38f8c970062 0xa2c0634009806a 0xeac0198083001a) (w 0xf3c09580e1018a 0x18c0358813029e 0x325c38f80350012 0xc4012802f02e6)))) (q (q (q (w 0x14a011c1010013 0x14ac2f28abd07d6 0xc4004802310ba 0xb82004c02f02e6) (w 0xbb44f240238c42 0x11c426c8234804b 0x31e41f785b306aa 0xd242b487331096)) (q (w 0x1eb42ea8a230f96 0x1984378402f8eae 0xdc44ec88008063 0x2652019cd2d06ea) (w 0xcc0b9839d04da 0x236440040359a5a 0xcc43380350622 0x5f443a40339a5a))) (q (q (w 0x69a019c8910066 0x105a01ac647181e 0x265201bc0e90f92 0x26840f8403b9a9e) (w 0x1363ab87f91092 0xb7c27f83e50ccd 0xa1a028c57b052a 0x64391405380fa)) (q (w 0x9ec16b4017802e 0x1fbc06787ae80b3 0x18e50d82e080bf 0xb82034c20d05c1) (w 0xbb451f406b870a 0x22bc055895a8103 0x24e1c6854c8107 0x162204ac18f0a95))))) (q (q (q (q (w 0x25e61e8147075e 0x1abc49f88a904dd 0x10400c80950a9a 0x1f9427e86470a96) (w 0x12e442f4099828a 0x24f404c84fe813f 0x2660a28a790fca 0x2644a1809512d5)) (q (w 0x6600c82e68133 0xd6a05dcad90dbd 0xeb403d816d0092 0x27c41548471082a) (w 0x1abc06c84810fc2 0x173c2e986150a9a 0x2552062c3cb14f2 0x36c02c40c7935e))) (q (q (w 0x23fc3c9887280b3 0x227406288f28193 0x32e06d88fb01b6 0x174c403861d0189) (w 0x1ae413880f681bf 0x32e065809881d3 0x1754414837d0edd 0x257c0fd89a881df)) (q (w 0x241c4d5891e81ef 0x36c36c40fb92ca 0x58c18e85e681ff 0x5cc55787eb0a22) (w 0x40625281450fca 0x2c9a007c00d001d 0x2ac4a441079046 0x1464086c8c51322)))) (q (q (q (w 0x17dc4c1410f8132 0x15bc22b822c824f 0x195415283e6825f 0x260c4828997027b) (w 0x4fe0a28753137a 0x206c2fa806f12f1 0x103451c81bc8283 0x26f447d89010366)) (q (w 0x5020a4c1450ea6 0x16d40a4804d054a 0x2684097813f0aca 0x191c4de88bd0ff6) (w 0x5143a9816d00fa 0x9e4ed8026827f 0x93417c834505b9 0x28ba0a0c1bd01e6))) (q (q (w 0xfe20a4c911121a 0x19520a6ccdb13b6 0x1c6a026c04d0a3e 0x1e0c434415592b2) (w 0x56e4ac887882b3 0x576236857b0809 0x12043e9851112a1 0x57e2e781450d5e)) (q (w 0x1fe4143815d05bd 0x2543ab864700fa 0x345c0a540958a96 0x248c4ce416182e6) (w 0x60e16f82f482fb 0xbd20afc47302bd 0x5742da81b50a3a 0xd1c0c48a6e831f)))))) (q (q (q (q (q (w 0x6c63ab87ad022e 0x136c36684350469 0x1d5c42383490ade 0x8d41a7874c8367) (w 0x144c0d9857b00a2 0xbc4177866b0a2e 0x1fe442387e50222 0x1d5c0a2864703a6)) (q (w 0x35c0b7405181b6 0x191c088866a82df 0x152c02986468367 0x35c068814680a7) (w 0x2a1c6e241bb80a6 0x76e2c581e31266 0x28243e0813117cd 0x4c62c685e30bc2))) (q (q (w 0x78e170869d139d 0x5143f78125027d 0x65c15b8a4a827f 0x65e1a981ad0e9a) (w 0x1d120f8ccf705c1 0x7ce09282a712ae 0x101c3f5816906b5 0x165c66e855d093a)) (q (w 0xf2c08881171116 0xecc06f88d683eb 0x251c4be898d03c6 0x37e6a78d99133a) (w 0x187c14783450521 0x240c2f581d3147e 0x251c4c68995048e 0x8fc40a85d3100e)))) (q (q (q (w 0x37c48d899d1b32 0x37e4088d4f1b9a 0x25ba0e9c24b11cd 0x1d1206fcd4f01be) (w 0x195c32041e3854e 0x197403641fb840a 0x20e436583210c82 0xd0c1a2874d1042)) (q (w 0x19020ffc5d31056 0x99a102c205044e 0x183c0ff81e903be 0x26720efc5eb147e) (w 0x2bc51a420d9a9e 0x235c0fc895f0122 0x178423585110a56 0x16840c684f103b6))) (q (q (w 0x24e413f8218815f 0x2bc2e787551126 0x353c06f85a71b9a 0x2be6a7899f1b32) (w 0x196a06fc52b11ad 0x28fc17b81e71182 0x1adc113877b0872 0x1aec1a48757108e)) (q (w 0x270a0edcb39133a 0x17ac397804b09a6 0x10e411381db131a 0x201c0f382f70d6e) (w 0x28fc3bd883d108e 0x1aec3ab85d31672 0x353c4ce891b0692 0xb12025c0af1b32))))) (q (q (q (q (w 0x191c3be80a504ee 0x76e6a78930815f 0x353c0fc404b8096 0x8c640881ec844f) (w 0x8f2119c8111291 0x337444542358d8a 0x3374449423b901e 0x296c12342498896)) (q (w 0x13742d282ed05c2 0x12740c283e50302 0x158c21980cf0ab6 0x25a449181270cd6) (w 0x150c12488d70a32 0x1d5c41e87f9022e 0x169c10681450fca 0x353c02582270222))) (q (q (w 0x7d4408893c8303 0x634504418592d6 0x235c6cc8bab030a 0x45c11d804b0896) (w 0x89c2d381810222 0x5a405541819a9e 0x6044cf418586b6 0x11045a441819a9e)) (q (w 0xbb40718a5a83eb 0x1e0c43940e385c2 0x1d40a0423b92d6 0x183c0e9862a80eb) (w 0x74454682ed04e2 0x3da0a0c9cf14b6 0x27420e8c96f0f06 0x5040e841d385da)))) (q (q (q (w 0x5143a9816d00e6 0xb846a78647019e 0x8346a789471b32 0xdea0a0c1810b4e) (w 0x5f452d856305da 0x5f63ab87f90a32 0x5620e8c1d105c1 0x56649f88a900ea)) (q (w 0xb840be896f03a2 0x33c06c80d302da 0x51432387ad0ea6 0x353c0a088d70eae) (w 0x5060c085a7041a 0x25f44af804d1205 0x13632389471182 0x5143a98bb50e6d))) (q (q (w 0x208c14d41d1928e 0x235c41189028493 0x50402681d0849b 0x6042d3820d1a9e) (w 0x51c3ee404d9022 0x353c4cf4141895e 0x1df2026c04d03a3 0x2aec3ec8271159a)) (q (w 0x7dc6e682b5084e 0x112c574866f00b6 0x204432380cf0d32 0x21bc20581b480b7) (w 0x11ac41a845d10ea 0x144428d85150bbe 0x8ec0a383cb082a 0x5b430e8bb500f6)))))))) (q (q (q (q (q (q (q (w 0x5f60be82e08477 0x2c0c5a68bd310ed 0x545da823b093a 0x1c542c580d302da) (w 0x26740be896f02b2 0x1eb46e682b50422 0x201c3f287d30eae 0x5b400a80cf0ba6)) (q (w 0x235c06981450ea6 0x20443238d4f00b6 0x12c6cc85a703a2 0x246a02dc04d0302) (w 0x23b406d88d7046a 0xad20acc04b1b32 0x8f4429804f083a 0x235c2cb84f50896))) (q (q (w 0x24140d880db112a 0x134c115417d819e 0x1dd42af807b0b6a 0x24c21986771246) (w 0x23e447a89691246 0x227403a88630f06 0x235c41180d311f6 0x543f287f9046a)) (q (w 0x5f40a2875302da 0x191c3ab87ad02b2 0x12c026805b0302 0x13ac02740759b32) (w 0xd045a6841d0c96 0x18bc15a81f70cde 0x1a642d68ae90386 0x934225829b047a)))) (q (q (q (w 0x1340ac817d00ea 0x33c3ab87ad0096 0x16c32381450ea6 0x53a027c1811b32) (w 0x16b457482b501aa 0x225c46b844b047a 0x247c48381b101b6 0x16c32380cf009e)) (q (w 0x1340c0804b1b32 0x63c0088146809b 0x74c51f404f939e 0x48c0e2828280b7) (w 0x6944118719173e 0x366448b890f11da 0x15b40a040758096 0x103462e8a390a16))) (q (q (w 0x5b400a87ef00f6 0x198c32381450ea6 0x22844878919044e 0x13dc0258dcd009a) (w 0x5064ed81f881ab 0x296c170414f8d4a 0xbb4073814f018e 0xd240928963147e)) (q (w 0x13406a834900b6 0x5664ed891a829f 0x564441417d8d4a 0x5240be86631536) (w 0x1d5c3fc890f1232 0x13c0a080c68293 0x47409086a50ff2 0x4943ab8957115e))))) (q (q (q (q (w 0x16c09289630462 0x36640a781490692 0xd2027cdcd009a 0x5062b4884b0a22) (w 0x52639881250611 0x5417380dd11ed 0x6240d080a50086 0x191c3be85db02da)) (q (w 0xd245078149049e 0x5143a984f701aa 0x1c1c3ab87ad03b2 0x10e0278dcd009a) (w 0x1d648e868900e9 0x235c03a81490491 0x1eb43a9874f0086 0x13c3ab81450ba6))) (q (q (w 0x4e43754043809a 0x10b40248036809f 0x1a6201bc5bf08c6 0xda024c11101ce) (w 0x43c1e5816901b2 0x23140a287d31292 0x18dc33e89711322 0xb7a01bc11d0a86)) (q (w 0x57420a816902a2 0x1d5c3fc8949021e 0x260c0a287e50ea6 0x20444b88991118a) (w 0xad436b86ed093a 0x4840888543006e 0xde383804911ae 0x157420381850465)))) (q (q (q (w 0x264444a80370b1a 0x235c0888543118a 0x25aa01bc1170092 0x201c30e80ab021e) (w 0x38c4e740758ba6 0x296c4b340d5927a 0x1c2c10f82e1035a 0x407987910502)) (q (w 0x187403a80cf01b2 0x201c59c81e7058e 0x28fc17b82ed0ba6 0xd2451f80d50692) (w 0x47409085431022 0x1d6024803711ae 0x3562fd85f90d6d 0x18742a180ab1319))) (q (q (w 0x18b2071c5d3100e 0x72c1448745043a 0x36417482e5054e 0xb8433c80e3019e) (w 0x201c59c81e70c3a 0x28fc17b82ed0ba6 0xd243ab884701aa 0x221c4ed894681c7)) (q (w 0xdc03a80e31022 0x366408b804911ae 0x1342d380430096 0x79c10f82fa806f) (w 0x1eb41948a7d0546 0x12dc3b587690f42 0x1261a4816b0e52 0x124067804f151d)))))) (q (q (q (q (q (w 0x112c163870708a6 0x3543c740498466 0xbdc052804f843e 0x1df42ed81e7108e) (w 0x2ce43ab8a3f0c8e 0x1261a482c70092 0x211c06982a3009d 0x191c3be85db03ce)) (q (w 0x235c59c8757147e 0x169c1a480370092 0x1340258d99058e 0x36d457a40378086) (w 0x154c3a783590152 0x1ff2024c5d3147e 0x28c34c80e501c2 0x62415a8d310222))) (q (q (w 0xa6c11e81b105fe 0x1d5c3d68349147e 0x252433b8246809f 0x264448280db0156) (w 0x13c46b8543118a 0xdc2d38349147e 0x12c0218d99009a 0x10c17f829a8087)) (q (w 0xdc2d387570f5a 0xc640b64037809a 0xde01b81da8087 0xafc36c80d90c11) (w 0x1f4c3a981c70796 0x12e0a287ef0fca 0x6f400b80d902e1 0x128413f85850fe6)))) (q (q (q (w 0x1914107841304be 0x12c66d867d12da 0x1fbc4158a5f085e 0x5142e98a350ea6) (w 0x24446cc808502ee 0x5fc4b388b30486 0xdc00488d7094a 0xdc0bf8d7b018e)) (q (w 0x264436c8962802f 0x243c1a483b0809b 0x146c28a89b70db2 0x144451e8dab009a) (w 0x58c35281ed101a 0x5fc0bb88d702e6 0x5143f28757108e 0x242e9882b129e))) (q (q (w 0x135c0b380c0809b 0x1b6415f81c70202 0x258c4a483cb146a 0x1d4c46b88c51322) (w 0x253c0a287ef0fca 0x13e00485d31056 0x5dc0458959111d 0x1d66cc8037002e)) (q (w 0x1d4025802712bd 0x253c40388d70c3a 0x13c00485d31056 0x366401b8017009a) (w 0x5c0a68946802f 0x2c4a00bc811006e 0x1f403d8a790a36 0x235c285835b02ce))))) (q (q (q (q (w 0x103415480278012 0x2446b83cb18ba 0xdc0bf89fc809b 0x36644ac808a809f) (w 0x1d602780370166 0x13c059817b02b5 0x1524280408b806e 0x59411883cb06b6)) (q (w 0x1f9403a88d702c6 0x28e01b8009028a 0x59c06c80970b7d 0x18740268a79081e) (w 0x201c0a287ef0fa6 0x2446b84a70ba6 0x13433b814c809b 0x14440d3822d024e))) (q (q (w 0x124c5e885e50ac6 0x20f405981730296 0x25e0a287ef0eae 0x1d404580a30526) (w 0x366401b8017009e 0x13c01b80b302aa 0x16340b08292802f 0x5c01b804f0732)) (q (w 0x28b452a8556802f 0x13fc2808511093a 0x1444470404f8b1a 0x11ac2038a2d0aae) (w 0x13c0b385bf06b6 0x2446b81730796 0x16340a287e50fa6 0x10540268026809f)))) (q (q (q (w 0x235c28c804b0162 0x1f943ab87f90012 0x802013c1450fde 0x73440f84ed0a82) (w 0x2fdc4f6826b0616 0x24c401682651422 0xa6c2df875b08d6 0x1c4c3e980cf02ce)) (q (w 0x24b40b9814514f2 0x24d449385190e3e 0x24303892111ae 0x5c6cc80c3005b) (w 0x24c2026c811006e 0x24941c9804b012e 0x24d449488a511ae 0x5c490804d125a))) (q (q (w 0x12e6cc80370012 0x2484025804f1259 0xdc00b80c31b32 0x244061404b809a) (w 0xdc00b804b009a 0xde255895e802f 0x206a025c07d02dd 0x18fc03782230f0e)) (q (w 0x1b440a89a1137a 0x103411f87f90ea6 0x239448c8757028a 0x7fc057404d9216) (w 0x201c40a81df03d6 0x25142e9823f0bd6 0x1b944a1893f1152 0x127457d404f802e))))))) (q (q (q (q (q (q (w 0x152c46b845716c2 0x5143f287330db2 0x2bf2037c84b0a22 0xdfc1f084cf0022) (w 0x465b0850d0da6 0x4446b80d906e5 0x47c03780cf02d2 0x11c428883251032)) (q (w 0x1ccc42587530fde 0x247c4858569028a 0x4648988a1122e 0x22f404680a101b9) (w 0x21243a98815019e 0xb1c27b8145047e 0xb8434e89471236 0x1be6a78d991b9a))) (q (q (w 0xb7c4c683c9155d 0x540698147036a 0x22fc3e58565008a 0x49427c8a051092) (w 0x20ac4a7809b1236 0x5142e987e50fde 0x366403788d7094a 0x1166a7895f1a9e)) (q (w 0xc6018845505c5 0xba2037c961133d 0x294c18681cb0a06 0xe5a03ac2e3046e) (w 0x4944ca8d1b00be 0x1d44cf83490ad2 0x4c48d82b5039e 0xb8a02fc94705c2)))) (q (q (q (w 0x158c03780758e12 0x246c02f88d709f2 0x5c6cc8dcd056a 0x353c4af80451a9e) (w 0x44487404593fa 0xd14168803c8023 0xb2c16c82450686 0x23044be89030212)) (q (w 0x174c3a787570f5a 0x251c0928673002e 0x19cc48d895f0ce6 0x355c041403d808a) (w 0x1be0a0894a80bf 0x1bc092802f133d 0x4940098031005f 0x1be06d89028063))) (q (q (w 0x246c01888d71092 0x5c01e867312be 0x1c1c0084031808a 0x4600b890f009a) (w 0x82c2fa83e70ca9 0xd1441c87890d96 0x6ec15280f30686 0x9ec1228a7f01a2)) (q (w 0xa6c4de88bd025e 0x5446b8141009e 0x49442488bf020e 0x5143f787530dca) (w 0x173c3aa85d31056 0x4400b823f102a 0x127429881ae807b 0x235c2548394809b))))) (q (q (q (q (w 0x1b7435386b9009a 0x9ec2f5828f040a 0x24ec47b895d05b2 0xf44ad88af12ae) (w 0x174c415874f0022 0x4600b823f102a 0xa6c53f83450585 0x5409285cf0eaa)) (q (w 0x246c4af88bf1092 0xc40228d990022 0x212c6728afa8023 0xf627b88d3123e) (w 0xf2c06d82df09fd 0x51c3ed803d11ae 0x26844de804b0002 0x1fe43a987e51472))) (q (q (w 0x24643ab8145081a 0x228448b890b11da 0x26f409e403d9226 0x252c4c388c90336) (w 0x1d4c3f78999120e 0x23c40a288490282 0xf409282b50026 0x1d4c03a80fa809b)) (q (w 0x258427c81450ac6 0xf4026804f91ae 0x874458403d856a 0x14c442780ed03e6) (w 0xbb40c482f105de 0x234c4b28349141e 0x12c3ab87ad115e 0x13649d81450ea6)))) (q (q (q (w 0x23dc026805f11ad 0xf601e890f1276 0xad400988f1005d 0x13c01e891b024a) (w 0x257c01e891b056a 0x5c0188011007a 0x464fe80451b32 0x165c5d880431125)) (q (w 0xbe4be88c10ac6 0x57406c82870305 0x23044be899f012a 0xf616f80c48063) (w 0x2724181829f1955 0x5c0088d991a9e 0x144435e87228087 0x270a022c54d132a))) (q (q (w 0x1a841e381e9055a 0x2ce4507857703f6 0x267c2f5872304ce 0x20ac3ab87ad132a) (w 0x12740e080450ba6 0x33c54787e90cfe 0x1a744e483910a96 0x944153878a808b)) (q (w 0x283c0fd805b03ce 0x267c2f583491672 0x1d5c3d688c1132a 0x1f433f815f009b) (w 0x8fc40a8043008a 0x36646a7891b131a 0xf2021c2e10022 0x5b406c828712fa)))))) (q (q (q (q (q (w 0x5143a983910a96 0x50c23681fc808b 0x2f6c4be8219007a 0x13e0a287e50796) (w 0xd240ae80d50079 0x1f403d8147009e 0x1fe41e58bdb008a 0x5143f28757108e)) (q (w 0x201c30e898d007b 0x246c02188d70ba6 0x366400885431a9e 0xc8c04082e48087) (w 0x2a3c24e86a704e2 0x1d4c2a5816d019e 0x1162e9882b028a 0x294a021c0430fd9))) (q (q (w 0x2e1c63e404f83aa 0xe2433f82b51576 0x156c34c84df0b62 0x17e225804f0a46) (w 0xd2402f811100b5 0x112c027891b133e 0x4402186791b32 0xbc2ae404f802e)) (q (w 0x1a1c0888031080e 0x1d4c3ab87f902da 0x6fa017c1450fa6 0x5a402d8a8b061e) (w 0x201c30e898d0156 0xbc02fc0170ba6 0x150c02788d71236 0x4402186791b32)))) (q (q (q (w 0xbe4fe87ed05c2 0x17ac0ef82050471 0xeb423683008087 0x1fac03d828d028e) (w 0x208c025851717b6 0x32c1e580db0f1a 0x228448b890b11da 0x1d4c3ab87f91226)) (q (w 0x1b2a027c1450fca 0xbbc41c81c90bea 0x2e7c029811d03c2 0x9ec06d882300b2) (w 0x20ac3a781450ea6 0x35404a40538ba6 0x211c06d80530692 0x127460340538eae))) (q (q (w 0x1ee5b08ab100eb 0x2d4c305861b0049 0x1d3c0ce81a31172 0x2652012c5d3100e) (w 0x764c6801d159e 0x2654021c0430581 0xb8433f898d12fa 0x20ac40387070dca)) (q (w 0x5c11f88150ba6 0x2d243ec87208103 0x1a8c35386b9093a 0x169c01280808117) (w 0x36640178d4f1206 0x227401e4025802e 0x251a01ec8ff11e6 0xf402c819d00a6))))) (q (q (q (q (w 0x1d3c01288d7009e 0x5c3728d990ba6 0x353c01780110a86 0xbbc10f81e2804b) (w 0x283c38587f105e2 0x25f44cf82d90692 0x12c3ab87ad1182 0xf613d81450ea6)) (q (w 0x944a389031236 0x2822012c02f1a9e 0x46c443404f8326 0x14640d94053928a) (w 0x28dc3d080528103 0xb2400740539446 0xe9412b825b04a6 0x165c01c400f82e6))) (q (q (w 0x178c56584968073 0x296446a8a12811b 0x2560b981751106 0xe9a019c03312d9) (w 0x7c4f240978b2e 0x7e18d80610a62 0x1a9c35184d50959 0x1f6c541800080c3)) (q (w 0xe5435c84d5095a 0x17ac0fd86a70d46 0x2634460899f0f02 0x20ac403874f04f6) (w 0x36642ea88150ba6 0x26e08e8121024a 0x8f446b803108c9 0xec15a801b0136)))) (q (q (q (w 0x1d5c3fc82e1144e 0xc60fc8d99090e 0x1f6c03085eb1319 0x9140cf82070002) (w 0x6c2a1823d04f6 0x26e46b85d31056 0x26c4cf814112bd 0x191c46b80d101ae)) (q (w 0xec15a80311046 0x5143a982e1144e 0x19c2018cd99090e 0x25c2ae84410372) (w 0x7e40888bb10b2e 0x62c52c8692812f 0x2b444788d50372 0x2864ba88b912b6))) (q (q (w 0x1b2c1ae81e500c1 0xabc3d488330fb6 0x1a8c15280010bf6 0x17ac110819f040e) (w 0x20ac3f8827b048a 0x5143a988230ba6 0x632380d701a2 0x23c44af813f128d)) (q (w 0x28400086850026 0x235c06880d70136 0x1c1c04b88230c8e 0x17543a988150062) (w 0x6c1c38487028a 0x289c01d8d99056a 0x101c3d9400185c2 0x18618d800e8063))))))))) (q (q (q (q (q (q (q (q (w 0x5cc0388a1b0571 0x19fc1708001001e 0x246c170867905c2 0x302c5fd40019a9e) (w 0x31ac24b83fd07e2 0x14ac1f185e5157a 0x36c0cc88d7137e 0x42a007c0cf0002)) (q (w 0x19342d080f9001a 0x25604a8864812f 0xa6c027800f0275 0x26e408801b0002) (w 0x29ec03c89bf1b35 0x204400086470a96 0x3c481409b8136 0x3e408801b0136))) (q (q (w 0x14444d9849d0abd 0x13c09885e1025a 0xad40a287e50b1a 0x400d8dcd1b32) (w 0x2446b81731022 0x2e8c2af404f801e 0x178c0468511087a 0xd32046c01b0bc2)) (q (w 0x3e6a7800f009e 0xb82027c0db01bd 0x23546574095812a 0x64c1708a1b14b2) (w 0x40c46b409b8002 0x1a94000864701b6 0x6c14d800f0136 0x16bc50e80968143)))) (q (q (q (w 0x179455e8a5918d6 0x33c02782e10a66 0x1a9440880010c8e 0x240c050800f0136) (w 0x664000404f8036 0x8bc67b404f809e 0x96c176838305aa 0x5cc17081dd1466)) (q (w 0x27fc03985cf0f36 0x2435288d701b6 0x1e0c000801b0536 0x4027800f0136) (w 0x193450e8694812f 0x14c4a540a194b2 0xb8405085b91276 0x17544ff8097012a))) (q (q (w 0x2446b829b01b6 0x26c352804f02e6 0x400d8dcd1022 0x294a000cd4f001e) (w 0x235a007c88d19d6 0x333c036401b847a 0x174c41586a7093a 0x14e12082e0809f)) (q (w 0xb8204ac68d05c1 0x30ac1704097979e 0x28654682e08137 0xb82051ccb905c1) (w 0xdb417040a9948e 0x2be3b382e0815b 0xb82058c0f705c1 0x184170401f803e))))) (q (q (q (q (w 0x30634e82e080c3 0x1a8a061c00911ad 0x184a062c5fb0bea 0x20d442e40c78322) (w 0x2ae06d80aa8197 0x174c403861d1326 0x276000809c81a7 0x25ba06bc001002d)) (q (w 0x20444988001004a 0x48408240258002 0x6740f0839505fa 0x1e6c06d8059173e) (w 0x9ec06280c30b9e 0x7ec36185d31056 0x1a8c2ea88150d76 0x20ac2f586a70952))) (q (q (w 0x166061827b0ba6 0x16406680390115 0x17ac13d8d7f1af6 0x30c6a98085013a) (w 0x174c4158001004a 0x10c4c640259b9a 0x175440a88071182 0x174c415827b018a)) (q (w 0x10e22c898c8073 0x174c415858b0116 0x246c13d80251b9a 0x24c401e894680b3) (w 0x204402c891b0002 0x35c3728038807b 0x246c4988707132a 0x7201cc0011b9a)))) (q (q (q (w 0xe40778a810a52 0x401e891b04f6 0x20ac3ab87ad058e 0xa4c0128dcd0ba6) (w 0x2bc200ecd990002 0xb1c446800f0566 0x35c05c801d1b9a 0x1d5c3d68a80801f)) (q (w 0x96000800f058e 0x235a01cc0011261 0x252c2a1823d01a6 0xb1c00088110022) (w 0xad401c800f003a 0x14400d40119b9a 0x624460899503f2 0x441a48a0f01aa))) (q (q (w 0x1b9448d801d058e 0x1eb415a803901ae 0x36646e68757108e 0x4600081ab12de) (w 0x163444d80fb11ad 0x237c2f085630c92 0x224c29e8091031a 0x246c00e82c70362)) (q (w 0x1eb401280390022 0x173c2408757108e 0x4149400f801e 0x3e6a7800f0023) (w 0x6e3ef8c1705c5 0xa6a00ec6571385 0xbc4984025801e 0x9601280011022)))))) (q (q (q (q (q (w 0x20bc6e682610141 0xbe2258db1151e 0x175c39a80751691 0x14a403d83b50bbe) (w 0xffa01cc5d31056 0x31c5af805b0f06 0x13201ec0250002 0xe403e80790b16)) (q (w 0x449880c1008a 0x205c4c689471236 0x373402188110c2a 0x9406b800f1206) (w 0x21dc06789408073 0x8640e080c70fd2 0x235c2738bdb0e46 0x46e689950072))) (q (q (w 0x26344a380250056 0x173c240800f1206 0x35c40881450fca 0x16c06386028073) (w 0x251c01c81f90162 0x448189311236 0x35c4088025001e 0x31c416d86d08073)) (q (w 0xbc22587171576 0x92017c0b90a52 0x6345164045937e 0x2ed42358bb10a7a) (w 0x27c4240887708c2 0x17c30a85cf008a 0x5c01788d709ce 0x240c498891b128e)))) (q (q (q (w 0x9400780010a86 0x240a00bc0391022 0x5c01e400f801e 0x1c545284025801e) (w 0x251c01280b0805f 0x406b89311236 0x600780171022 0x14a4225873516c9)) (q (w 0x446cc8000801f 0x1f9405d40019a9e 0xc7c0004011828a 0x1a6c0298c50802f) (w 0x96000836500d2 0x23ac01cca57187d 0xd9401286170bb2 0x340c2f840258002))) (q (q (w 0x41b781870b2e 0x10c41a985e8807b 0x2adc317835700da 0x224c4ca80430c3e) (w 0x240c460898d133a 0x18543a887570f5a 0x17cc327872a808b 0x61c2cb8cdd0832)) (q (w 0x136000813306de 0x80c01e80451261 0x174321403d8e0e 0xe6c0c3859719ba) (w 0x146000813306de 0x1a46e680250079 0x134028403d8002 0x3734012803d192e))))) (q (q (q (q (w 0xd5c28e8196807b 0x18bc30f85b50126 0x267444982470086 0x23044be8947131a) (w 0x1fe43d6896f1206 0x24c430a87510eae 0x20440008c4f192e 0xf66e68025007a)) (q (w 0x20ac51582710f01 0xb3a026c0010ba6 0x63c59d806d08ae 0x25f44a3899f0086) (w 0x1d5c3fc89031182 0x5e4028c5cf0902 0x27f40268893133a 0x13640882030076))) (q (q (w 0x127402188e90e5d 0x1444498133104e 0xa4c0008995133a 0x84c408804d12de) (w 0x2026c0010406 0x147400e40598dea 0x20dc30f827514da 0x1e04474815d0b6a)) (q (w 0x251c4c6899f0086 0x1d5c42387f91206 0x174c41586150ea2 0x224c0bc899d003b) (w 0xec4fe881100b2 0x16e6e6803d009a 0x18bc1e9813309e5 0x84498899d0526)))) (q (q (q (w 0xf4026805b1206 0x46e687570f5a 0x26342f5804e807b 0x40998a2b04e2) (w 0xd94051887c809b 0xea02dc0010626 0x2222026c203009a 0x267c4498b3b0112)) (q (w 0x184034805b009a 0x204401e8dcd13fa 0x1e74413404d8002 0x4347833f0046) (w 0x2ed4044887680b7 0x13402d8111128e 0x173c24080611022 0x1092026c03d1b9a))) (q (q (w 0x4010898d0062 0xc62f589928043 0x202ec28b0001 0x854000405f86be) (w 0x1e62a3800080eb 0x203ec1370001 0x4cc000408b826a 0x24e19a80008123)) (q (w 0x204ec3310001 0x4ac00040a186c6 0x2c619c80008147 0x205dc33d0001) (w 0xdbc00040c18676 0x31e19f8000818b 0x2066c3370001 0x84c000406980d2))))))) (q (q (q (q (q (q (w 0x3561b0800081a7 0x206bc2970001 0xccc00040d9865e 0x37e562800081bb) (w 0x2070c1b70001 0x200c00040e391d6 0x8e011800081cb 0x2073c8850001)) (q (w 0x313c00040ed98aa 0x3ce660800081df 0x207bc0170251 0x1ac00040f994e2) (w 0x3ee699800080d7 0x2080c7f50001 0x24540004103822a 0x4265318000820b))) (q (q (w 0x2085c60d0001 0xf4c00040ad815a 0x45630b8000821f 0x208bc8250001) (w 0x1b6c000411b87d6 0x48643f8000823b 0x2092cbaf0001 0x1afc00040fd81fa)) (q (w 0x2be05780008253 0x2095c8310001 0xef4000412d8d1e 0x4ce31e8000825f) (w 0x209ac1d70001 0x29dc00041378ee6 0x4ee55380008273 0x822014c0290001)))) (q (q (q (w 0x27ac000413d802e 0x5e00b80488003 0x7dc38e845515b9 0x1262ae80c10b26) (w 0x33c2c9884507e5 0x44406e86470e4e 0x3b409c829d0092 0x235c5b680208093)) (q (w 0x101c076897f0092 0x10c55b806d0ca6 0x173c2408903131a 0x1a401e8dcd0406) (w 0x3dc03f402195da 0x13c2b1827d0ade 0x150c0a180910206 0x101c2e784810096))) (q (q (w 0x11a024c06d0822 0x2c141aa821b05e2 0x1244498da50ec2 0x267c0218ab70cae) (w 0x25f44988947131a 0x211c3d689031182 0x2bb4010896f0eae 0x2044101804d1b9a)) (q (w 0x1a9a010c04d0526 0x34405280a7129a 0x14c41dc807a808f 0x10c3e2882311ae) (w 0x20ac2e784811206 0x22c03e81110ba6 0x3bc64b881100b6 0x267c11288928093))))) (q (q (q (q (w 0x23044be893112de 0x204402d81110122 0xf402680210092 0x8602682931b9a) (w 0x4bc03c84c507d1 0x208c06d8016807b 0x26344ce899f048e 0x240c460897d1262)) (q (w 0x2a8a00bc5cf0902 0x432024cabb0126 0x240c06d896f0102 0x1faa026c8d70a86) (w 0x209c24e807b89ce 0x120406d88230222 0x12446b89030b9e 0x373440882b501a6))) (q (q (w 0x132409d40498042 0x157c28882e30ebe 0x39452987e5093a 0xa446b804d028a) (w 0x20440108dcd056a 0x7d42ae404d8092 0x2742aa89e680ff 0x22e03981f08103)) (q (w 0x262052c0210051 0x8344fe851901b6 0xb5a053c8d71206 0x120406d878d0116) (w 0x346481808b8f36 0x24c2076c271012a 0x3441a0824b0e72 0x31c070827101da)))) (q (q (q (w 0x22437140ed8176 0x894440408991ae 0x227447d890711de 0x44404880891046) (w 0x1d5c3d688d701da 0x24f2044c5cf0902 0x23e44b588b30156 0x39446b85430112)) (q (w 0x204402680a5014e 0x846e682b50092 0x146408088948093 0x12744bf855f14ea) (w 0x34c0348827023a 0x1de46c6404d93fa 0x5cc02680dd0122 0x5e456b89fd0186))) (q (q (w 0x1244088dcd13fa 0x36c07540218042 0x336c04883cb104e 0x34c01080b3010a) (w 0x1246e6829b0186 0x16403840219022 0xb41798552809b 0x24406380db04e2)) (q (w 0x8402682430166 0x12414d80c31022 0x8403082928043 0x2522010c10b0092) (w 0x23d428c899110b2 0x82016c8d70abe 0x1742f840219a9e 0x112024c069025e)))))) (q (q (q (q (q (w 0x1c1c4ca86e9018a 0x302022c615102e 0x9410180450092 0x12601088111b9a) (w 0x1a402480050071 0x9410180450182 0x11601088111b9a 0x336c04286391af5)) (q (w 0x205c10180450066 0x20446e680250c2a 0x91c1c740338042 0xd040628c971262) (w 0x1ec401280330176 0x240a019cdcd0b9e 0xc5c4bf40458c5e 0x218405a40498622))) (q (q (w 0x1ccc13a86b30a3a 0x1e041a88043133e 0x257c48188e9048e 0x1d5c41e88c1131a) (w 0x174c4158615102e 0x173c3d88995008a 0x174c4158780809b 0x164138812480b3)) (q (w 0x26746e680511126 0x12946ab801080a3 0x24061802d0a32 0xec4ce805100b3) (w 0x37344b781450fca 0x2674026893080a3 0x144498817f009b 0x3734101896f1022)))) (q (q (q (w 0xc12028c0210066 0x224c05080cd04e2 0x1641068dcd003a 0x5143f2803b13fa) (w 0x166408820d1b9a 0x1ec402283410175 0x5fc498820d0b9e 0x1444b780591262)) (q (w 0x4a2019c0210066 0x2c4c01640458052 0x268402585b511ae 0x240c4a38029137a) (w 0x84460897d12be 0x1fe42e784810066 0x20440a287e50eae 0x18bc498402d933a))) (q (q (w 0x173c3d880519206 0x8a41eb40598682 0xa446b405d81b2 0x474539897e80e3) (w 0xb40b9829300d2 0x3c46c640338066 0xa4c096810901be 0xb64b78033005a)) (q (w 0x240c014882311ad 0x257c31c89468067 0x1d4042c995131a 0x22630a88170406) (w 0xda052c8110042 0x2840c583a313f6 0x944ce801d1126 0x20446e681110076))))) (q (q (q (q (w 0x2c200ec021005a 0x45402c80e30072 0x746e680a5133a 0x846e6801d009a) (w 0x173c2408032803b 0x760168111003a 0x26344af8027128d 0x267428c81271182)) (q (w 0x30c0888757107a 0xb40108811003a 0x1bc2a5401d92de 0x41b4806c804b) (w 0x20ac4a288870bd6 0x2ec4a182030ba6 0x240a013c887018a 0x10c4ca813d0096))) (q (q (w 0x47c0918119004e 0x173c2408dcd12be 0x221a016c615102e 0x14242b5879d0002) (w 0x33c298808f006a 0x62e7848102d6 0x26f4021813d1329 0x11c00a895f0002)) (q (w 0x3734016816b02da 0x185440b85cf0902 0x240a000c5d31056 0x464013898d01fe) (w 0x446b810712be 0x51424087e50fde 0x64088dcd0b9e 0x294c06b80290035)))) (q (q (q (w 0x373415a8001111a 0x2f2000c021003a 0x14c400ac50900aa 0x5ac08380cf11ae) (w 0x1fbc2e784810222 0x9e4088dcd028a 0x27400d801313cd 0x9c4468a530846)) (q (w 0x20446e682b50002 0x4f2000c01d0042 0x10c4a389950096 0x37340a0811f0246) (w 0x185440b85cf0902 0x140422b80188037 0x1e3408f81230542 0x235c08384a501b6))) (q (q (w 0x2a14042819f0036 0x267c4af87330ad2 0x12043f287ef102e 0x173c0a286151206) (w 0x20c49d40199b9a 0x15a458987708037 0x267c4ca804b1342 0x6c460897d128e)) (q (w 0x1e3404c80410a2e 0xa446b882301b6 0x173c3ab84810ff2 0x204400c8dcd1206) (w 0x652000c0210002 0x25bc00e800100c2 0x353c08540019a9e 0x18ec09740018002)))))))) (q (q (q (q (q (w 0x373402d401980ea 0x4bc6a780768037 0x157200dc8110036 0xc200ec58b0226) (w 0x304138804f0e7e 0x26544ce80510682 0x174c41587570f5a 0x17c66980068043)) (q (w 0x1c073839e800f 0x746a7802100a6 0x209c265849d0966 0x43c101807500d2) (w 0x8c408801b000a 0x12e42ad40078002 0x3cc07e401b8b0e 0x1bec5ab86ed056a))) (q (q (w 0x6c2258217101e 0x34c01e401d8002 0x17cc6a78b488043 0x9e2c5880f01f2) (w 0x37c04a8cd30015 0x31c07081a9025a 0x1c6e682b50042 0x63408d400b8002)) (q (w 0x6a4013800b0152 0xad401080c701c2 0x400381351b9a 0x2c03980248017) (w 0x1c00e88d71a9e 0x14443f2855e8017 0x109c21e85df028a 0x209c24e858b0aba)))) (q (q (q (w 0x15745f385de8043 0x5e00b88d6804f 0x174029806b19a6 0x400d80211a9e) (w 0x2c001801d11ae 0x8600388111b9a 0x162c6a7807f0e41 0x194669862c805b)) (q (w 0xc6063812d01be 0xb40188d4f002d 0x209c01080c70be6 0x746e6800b0006) (w 0x1e00080071022 0x1c4088d4f0111 0x7604d8c668017 0x29d4087812d0019))) (q (q (w 0x3200ec01d1312 0x43c096808713b2 0x3600e80df0046 0x20440068005021d) (w 0x2c015810e801b 0xac2005cd4f0002 0x11446880d90332 0xad40058001023a)) (q (w 0xac097401d80ea 0x9601288d68043 0x2b6c5cf82f31261 0x173c3cd8025158e) (w 0x27dc138878311ae 0x8400288110052 0x1c03a82b5003a 0x172002c00b0002))))) (q (q (q (w 0x2c01440078f4a 0x1400e800b002e 0x235c3c6829a800b 0x1200bc1450ea6) (w 0x22c03840059a9e 0x31c138829b0b9e 0x7404a8930803b 0x4b4070829b0c5e)) (q (w 0x2ec1a087570f5a 0x2c002820d018e 0x2ed41a540059a9e 0x2e4a381450ea6) (w 0x1408880011a9e 0x3584402401d9022 0x86295806715c6 0x235c4a38bb510ee))) (q (q (w 0x5143f78753020e 0x353c0888647019e 0x403a8811003a 0x17c34a4025800a) (w 0x2b6c317893102ae 0x35449840318682 0x2b6c1a080310c5e 0x38c54885088063)) (q (w 0x33c29580210062 0xa6c323816d11ae 0x140888001020e 0x1d4c3ab87ad004a) (w 0x20446e681450fde 0x1b8a00ecd4f003a 0x922010c8d7137e 0x9646b81450ea6)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1884384),(2,1117019163640152096),(3,76171477238699629525426290),(4,1761313),(5,8855450585707091066906),(6,8301904127964348629107),(7,616563661100772963575582539890),(8,69521278336062065973321750),(9,995415378846400626),(10,42041886280970013881882146140840968307),(11,117659958247438),(12,66196621651688184240750726),(13,1013430326977052786),(14,1117019163639832608),(15,1121514517668561046),(16,68010157991110758029852698),(17,100065894031475),(18,117659958247450),(19,579423948580465091055545696394),(20,16107888754),(21,16107970707),(22,9335151508264073257114),(23,5132066196407620007677026367094898),(25,10552618574135641243674),(31,1121528263711662194),(36,106115288629419),(41,1450155),(42,9335174029561080512725),(45,70730241049201681710137459),(46,9298276022418119417970),(49,106114483224733),(52,1417387),(53,103365368561778),(60,98415552807026),(61,8855473096550416793622),(62,14698111115),(64,76473745555578331541495922),(69,130872713992857323024302112),(70,465546159453228713850646876366565966741591),(72,14698127515),(73,12013887643),(74,869293696142942354),(75,6715407569834457809030),(78,12685041819),(79,1121520566727778418),(80,12953559197),(81,10537361555),(84,5111642646223766930732129627259014),(86,14698299531),(87,16979959923),(88,12617924778),(89,12886179873),(92,227),(93,12617859226),(96,12617924762),(97,704545),(98,16980091037),(99,11946770586),(100,708171222421128775677394935840),(101,8301989711202152054817),(104,1072128616285723765642145185824),(105,1400971),(106,12953559213),(110,12684976283),(111,106114483306650),(114,136904365744242),(116,74055340563570306096980055),(125,9298023803246062305434),(130,981883686357368988),(132,106114281873562),(133,1966263),(135,819748601005752435),(139,869298092914196594),(141,123709756276893),(142,106115020046450),(144,106115020177522),(148,16980295873),(149,136902151151776),(152,579423948543549079409344618611),(153,869282699550081138),(154,103364428873842),(155,106114684551325),(162,428),(184,157231907782670),(247,7505070978810781986962331767668786),(287,3408064),(316,136355885326525),(322,10133700634),(329,16107700257),(333,1490998),(346,15705358563),(358,5111781306388904940567974688071709),(447,569518312498392242719450267763),(468,4612203991214515216463),(476,14430052487),(480,75264635363109005894017224),(500,124258908258418),(525,136904298930380),(549,120410953375858),(577,1013431426891784399),(612,121510397894811),(623,120410617782426),(624,827014676889565655717609332750),(659,134155586650226),(668,134154512908402),(671,1013428677374443677),(681,30790016974870),(687,103371644007166285533864018),(743,432),(770,1121530462131069129),(790,98968060395688),(803,2147696662),(804,8302030246898474532978),(832,9187473962985214705800),(844,986406526230118514),(847,139104933027954),(853,134704335839346),(858,616562451916671906465533198450),(868,131956026343451),(871,136905641074802),(876,103367400792108542871592982),(881,7600878292671192629274),(886,9298276030116244635762),(907,9187491979034468393074),(922,8486475169637500330190),(937,3514655),(940,8043753311868605218931),(956,106115489857681),(972,35738154827808),(973,3547447),(977,124259646742642),(979,136902151053472),(993,981902930294153331),(1001,3514703),(1010,3514711),(1032,207),(1038,9298280537015010918515),(1043,8634062630277010899082),(1044,3416435),(1050,123709286916241),(1068,12618036865013211848759),(1094,1139547610090455154),(1100,70730462473201303516487794),(1110,1080983765054578771),(1131,1753174),(1134,986407080079450226),(1196,15100780689),(1215,98967590625448),(1216,123709890977992),(1220,12953460909),(1233,136901614207147),(1247,15101288593),(1263,118211527385238),(1268,869298094256513184),(1271,75264118786712700137881800),(1275,8338910223695174844530),(1276,12886081569),(1290,1121520016233693344),(1306,517964540790104090),(1321,1139547610090717298),(1337,12953395360),(1338,12953460905),(1368,9187577558973267247304),(1374,123709555318944),(1386,9298023808193931911324),(1387,343),(1408,1121520016703504534),(1458,1121520017039089872),(1481,75264118786712700272099528),(1567,9335151511563211866284),(1598,1121514518809747640),(1612,136903225057464),(1670,1396217593001820182),(1694,1121515067961442473),(1701,136904768684089),(1703,241),(1712,119857237680263),(1740,231),(1766,235)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456446 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1d4c00e8d4f0065 0x160028111028a 0x1a402980490749 0x28d200ec17300b6) (w 0x251c4af84e102ca 0x158c23580c30012 0x4428885e10bca 0x46a780db003a)) (q (w 0x1414d80c302e6 0x373440881450fa6 0x4c406585e48023 0x264a00ec00902e6) (w 0x353c14940318752 0x4600280110067 0x26fc16685630119 0x5143f280911126))) (q (q (w 0x4a40b98d4f0186 0x204400080050012 0x22b403d40118022 0x30c6a780db0022) (w 0xcc40880050536 0x4a402e4011800a 0xce0b981170012 0xcc0638a730c59)) (q (w 0x45c06a811d0036 0x1c063401b82e6 0xe94176855304e2 0x6c0828a7501b6) (w 0x45c094813301aa 0x240b98001023a 0x27e2003c2b50186 0x1c00dc0b312b2)))) (q (q (q (w 0x3734002829b0002 0x27429c40078022 0x22643bc84c904f2 0x161c26486ec8067) (w 0x30c0a287e5011a 0x4a46a78811056a 0x246e680110066 0x1c002800102e6)) (q (w 0xe8415e85268067 0x5cc04980dd13d2 0x4dc04a80b0806b 0x25a01bc0a30142) (w 0x358453981051312 0x1cc01a8121006e 0x5143a980db02e2 0xa6c06181730066))) (q (q (w 0x446e682b5000a 0x1400d80070222 0x1e9c4bf40058002 0x664003c0690256) (w 0x400680050002 0x112c63e8b92801b 0x346a7803e8023 0x7a006c001000a)) (q (w 0x191c01280cf0332 0x1400681110002 0x22340408a52801b 0x7e29488dc8037) (w 0x32200cc3b90031 0x251c00c88d710b2 0x26fc01389811206 0x5143f287530a7a))))) (q (q (q (q (w 0x16c0118827093a 0x235a00cc0011b9a 0x8e28885290abe 0x353c00288110031) (w 0x2044088800a8033 0x2e6a780010032 0x663e1837f0e69 0x27bc1fa89a30e05)) (q (w 0x14a402a87590032 0x3a461f4033815e 0x31436440358182 0xcc46b8025006a) (w 0x20440058dcd000a 0xa6a019c001015e 0x7bc3cc824b0116 0x2fc1a08b0111ae))) (q (q (w 0x31c05d8271016e 0x40028033021e 0x373411f88290b9e 0xf02019c00b001a) (w 0x1f0c39a801909ca 0xfd43ac40198a52 0x27bc5b283b7103a 0x262a00cc5290032)) (q (w 0x257c4a386d90062 0x5143f2829b01b6 0x2044019801911ae 0x2c6e68001000a) (w 0x14a414280148063 0x1400080250222 0x5601881110016 0x5440880190049)))) (q (q (q (w 0x1400080310222 0xb2005cd4f0016 0x2e46e6869f0036 0x192407a8a14802b) (w 0x3c38b86990022 0x125c35586048023 0x1574013843d015a 0x37344088d4f0ab6)) (q (w 0x15c05481348033 0x1584413800301a6 0x3ec1fd86fd0d56 0x20d400c858d1302) (w 0x27c0728dcd1022 0x25fa001c0150172 0x6603489a31a7a 0x2b5413880d10b9d))) (q (q (w 0x260407d80190176 0x3400185df0b1a 0x235c00a80e51a9e 0x2c40880b90022) (w 0x8a001c001000a 0x106c26f849d15ae 0x400288110006 0x235c41a86e28007)) (q (w 0x82006c00f0bbe 0x15541f48079003e 0x204404f8111001a 0x2c001807d0172) (w 0x82006c001000a 0xc088800d0a52 0xe00280011022 0x20d424786cf1561)))))) (q (q (q (q (w 0x3e01589f6801b 0x942f0818d0d91 0x2c6a780030052 0x343464c40118002) (w 0x1114007849704e2 0x362e7879b001a 0x9c43188d4b05a5 0x14fc0a9800f00d6)) (q (w 0x4400685e50d92 0x173c0b4879b0536 0x353c0148017004a 0x2c00180b91022) (w 0xf82006c001000a 0x14344ef818d1ac2 0x4c06785e116ca 0x3408880250c8e))) (q (q (w 0x2c40880030a7a 0x72001c001000a 0x161c6e683fd0d02 0x17942f084831302) (w 0x412005c53d02e6 0x1e9c00380df0212 0x28d44af40078256 0x30c14980070222)) (q (w 0x353c0b985e10ac6 0x400280030016 0x1e00080050a7a 0x5cc08d803f0165) (w 0x1e9c03186b48017 0x2af43d185af0526 0x2401781730bc2 0x46e680b90016)))) (q (w 0xc6a780070a7a 0x353c0858001000a 0x1b32 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h23 h31 h56 h59 h61 h76 h79 h95 h97 h119 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3765,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1021,(R u98 Z1840 98),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z329,Z3944,Z329,Z329⟩,Z1259,Z2044,(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨(R u76 Z607 76),Z4045,(R u76 Z607 76),(R u76 Z607 76)⟩,(R u76 Z1423 76),(R Z2196 u59 59),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z791,Z4147,Z791,Z791⟩,Z1548,Z2351,Z3500⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3817,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1081 18),Z1893,(R Z2670 u56 56)⟩,⟨⟨Z406,Z3985,Z406,Z406⟩,Z1288,Z2067,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u15 Z632 15),Z4067,(R u15 Z632 15),(R u15 Z632 15)⟩,Z1452,Z2250,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4167,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R (R Z1655 u95 95) u128 128),Z2371,Z3591⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3861,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u119 Z1159 119),(R u98 Z1937 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z455,(R Z4009 u56 56),Z455,Z455⟩,(R u82 Z1332 82),Z2103,Z2971⟩,⟨⟨(R Z670 u79 79),Z4107,(R Z670 u79 79),(R Z670 u79 79)⟩,Z1500,Z2270,Z3319⟩,⟨Z917,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u15 Z2401 15) 63),Z3644⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z3900 u23 23),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1222,(R Z1983 u55 55),Z2787⟩,⟨⟨(R u76 Z542 76),(R Z4028 u23 23),(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z1388 u95 95),(R u98 Z2145 98),Z3016⟩,⟨⟨Z723,Z4130,Z723,Z723⟩,Z1528,(R (R Z2328 u111 111) u125 125),Z3445⟩,⟨(R u18 Z972 18),(R Z1795 u97 97),(R (R Z2484 u111 111) u128 128),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3789,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1044 u23 23),Z1854,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨(R Z352 u79 79),Z3951,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1265,Z2052,(R u119 Z2886 119)⟩,⟨⟨(R u76 Z614 76),Z4050,(R u76 Z614 76),(R u76 Z614 76)⟩,Z1427,(R (R Z2219 u111 111) u123 123),Z3188⟩,⟨⟨(R u76 Z814 76),Z4152,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1617,Z2357,Z3524⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3835,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1094 18),(R Z1904 u97 97),Z2682⟩,⟨⟨(R u1 Z423 1),Z3993,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1299 18),Z2080,Z2946⟩,⟨⟨Z643,Z4071,Z643,Z643⟩,(R (R Z1470 u31 31) u61 61),Z2255,(R Z3228 u125 125)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1663 1) 34),Z2377,Z3598⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3874,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1176 u95 95),(R u98 Z1944 98),(R u119 Z2730 119)⟩,⟨⟨(R u76 Z497 76),Z4015,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1343,(R Z2112 u97 97),Z2990⟩,⟨⟨Z700,Z4112,Z700,Z700⟩,Z1504,Z2294,Z3325⟩,⟨(R Z940 u23 23),Z1754,Z2448,Z3665⟩⟩,⟨⟨⟨Z287,Z3906,Z287,Z287⟩,Z1226,(R Z2006 u111 111),Z2795⟩,⟨⟨Z554,(R Z4032 u23 23),Z554,Z554⟩,(R (R Z1392 u95 95) u123 123),(R u98 Z2154 98),Z3085⟩,⟨⟨(R u15 Z735 15),Z4134,(R u15 Z735 15),(R u15 Z735 15)⟩,Z1533,Z2332,Z3460⟩,⟨(R u18 Z983 18),(R u34 Z1802 34),Z2488,Z3735⟩⟩⟩,⟨⟨⟨⟨Z88,Z3799,Z88,Z88⟩,Z1058,Z1868,(R u119 Z2621 119)⟩,⟨⟨Z392,Z3956,Z392,Z392⟩,Z1273,Z2056,(R u119 Z2895 119)⟩,⟨⟨Z618,Z4056,Z618,Z618⟩,(R u76 Z1432 76),Z2223,(R Z3198 u61 61)⟩,⟨⟨Z818,Z4156,Z818,Z818⟩,(R Z1630 u31 31),Z2362,Z3559⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3841,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u82 Z1109 82),(R u34 Z1911 34),Z2693⟩,⟨⟨(R u65 Z437 65),Z3998,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1316 82),Z2089,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z653,(R Z4075 u56 56),Z653,Z653⟩,Z1479,(R u76 Z2259 76),(R u63 Z3265 63)⟩,⟨(R u82 Z902 82),(R u34 Z1719 34),Z2381,Z3619⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3881,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1205 u23 23) u56 56),Z1955,(R Z2751 u125 125)⟩,⟨⟨(R u15 Z524 15),(R Z4019 u23 23),(R u15 Z524 15),(R u15 Z524 15)⟩,(R (R Z1363 u31 31) u59 59),(R u34 Z2119 34),Z2995⟩,⟨⟨Z707,Z4119,Z707,Z707⟩,Z1510,(R Z2302 u61 61),Z3335⟩,⟨Z960,Z1768,Z2457,Z3684⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3911,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1235,Z2016,Z2802⟩,⟨⟨(R u76 Z594 76),Z4036,(R u76 Z594 76),(R u76 Z594 76)⟩,Z1399,(R u98 Z2161 98),(R Z3094 u59 59)⟩,⟨⟨(R (R u15 Z750 15) u31 31),Z4139,(R (R u15 Z750 15) u31 31),(R (R u15 Z750 15) u31 31)⟩,Z1538,Z2337,Z3465⟩,⟨(R u82 Z999 82),(R u98 Z1826 98),(R Z2537 u97 97),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3808,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1072,Z1880,(R Z2644 u123 123)⟩,⟨⟨Z402,(R Z3981 u23 23),Z402,Z402⟩,Z1282,Z2061,(R Z2911 u128 128)⟩,⟨⟨(R u15 Z622 15),Z4060,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1438,Z2229,Z3220⟩,⟨⟨(R u76 Z822 76),Z4161,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1646,Z2367,Z3575⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3849,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u82 Z1119 82),(R u34 Z1922 34),Z2706⟩,⟨⟨(R u65 Z447 65),Z4005,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1325 82),Z2096,Z2965⟩,⟨⟨(R Z665 u79 79),(R Z4095 u56 56),(R Z665 u79 79),(R Z665 u79 79)⟩,(R (R Z1495 u95 95) u125 125),Z2266,(R u63 Z3271 63)⟩,⟨(R u82 Z910 82),(R u98 Z1737 98),(R u63 Z2394 63),Z3635⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3885,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1214,Z1965,Z2763⟩,⟨⟨(R u15 Z530 15),(R Z4024 u23 23),(R u15 Z530 15),(R u15 Z530 15)⟩,Z1369,(R u34 Z2131 34),Z3003⟩,⟨⟨Z718,Z4126,Z718,Z718⟩,Z1515,(R Z2324 u111 111),Z3375⟩,⟨Z966,Z1781,Z2472,Z3697⟩⟩,⟨⟨⟨(R u15 Z309 15),Z3916,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1247,(R Z2034 u56 56),(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨(R u76 Z599 76),Z4041,(R u76 Z599 76),(R u76 Z599 76)⟩,Z1412,Z2174,Z3113⟩,⟨⟨(R u15 Z781 15),Z4143,(R u15 Z781 15),(R u15 Z781 15)⟩,Z1542,Z2342,Z3491⟩,⟨(R u82 Z1009 82),(R u98 Z1836 98),(R u34 (R u18 Z2560 18) 34),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,(R u98 Z1841 98),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z330,Z3945,Z330,Z330⟩,Z1260,Z2045,(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨(R u76 Z610 76),(R Z4046 u56 56),(R u76 Z610 76),(R u76 Z610 76)⟩,Z1424,Z2200,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z792,Z4149,Z792,Z792⟩,Z1551,Z2354,Z3503⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1083 18),Z1898,(R Z2673 u56 56)⟩,⟨⟨(R u1 Z417 1),Z3986,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1290 18),Z2070,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u15 Z633 15),Z4068,(R u15 Z633 15),(R u15 Z633 15)⟩,Z1453,Z2252,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1656 u95 95) u128 128),Z2374,Z3593⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3866,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u119 Z1162 119),(R u98 Z1938 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R (R Z483 u2 2) u12 12),(R Z4010 u56 56),(R (R Z483 u2 2) u12 12),(R (R Z483 u2 2) u12 12)⟩,(R u82 Z1334 82),Z2106,Z2972⟩,⟨⟨Z671,Z4108,Z671,Z671⟩,Z1501,Z2276,Z3321⟩,⟨Z926,Z1746,(R u63 (R u15 Z2402 15) 63),Z3651⟩⟩,⟨⟨⟨Z275,Z3901,Z275,Z275⟩,Z1223,(R Z1984 u55 55),Z2788⟩,⟨⟨(R u76 Z546 76),(R Z4029 u23 23),(R u76 Z546 76),(R u76 Z546 76)⟩,(R (R Z1389 u95 95) u123 123),(R u98 Z2148 98),Z3017⟩,⟨⟨(R u15 Z725 15),Z4131,(R u15 Z725 15),(R u15 Z725 15)⟩,Z1529,Z2329,Z3451⟩,⟨(R u18 Z973 18),Z1799,(R (R Z2485 u111 111) u128 128),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3791,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1046 u23 23),Z1855,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z356,Z3952,Z356,Z356⟩,Z1267,Z2053,(R u119 Z2888 119)⟩,⟨⟨(R u76 Z615 76),Z4053,(R u76 Z615 76),(R u76 Z615 76)⟩,(R u76 Z1428 76),(R Z2220 u123 123),Z3191⟩,⟨⟨(R u76 Z815 76),Z4153,(R u76 Z815 76),(R u76 Z815 76)⟩,Z1618,Z2358,Z3545⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3837,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1095 18),Z1905,Z2690⟩,⟨⟨(R u1 Z424 1),Z3994,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1302 18),Z2083,Z2948⟩,⟨⟨Z650,Z4072,Z650,Z650⟩,(R (R Z1471 u31 31) u61 61),(R u76 Z2256 76),(R Z3229 u128 128)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1666 1) 34),Z2378,Z3613⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3875,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1182,(R u98 Z1948 98),Z2732⟩,⟨⟨(R u76 Z498 76),Z4016,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1344,(R Z2114 u97 97),Z2991⟩,⟨⟨Z701,Z4113,Z701,Z701⟩,Z1506,(R Z2297 u61 61),Z3327⟩,⟨Z948,Z1763,Z2450,Z3680⟩⟩,⟨⟨⟨Z288,Z3908,Z288,Z288⟩,Z1227,Z2011,Z2799⟩,⟨⟨Z558,(R Z4033 u23 23),Z558,Z558⟩,(R (R Z1393 u95 95) u123 123),(R u98 Z2157 98),Z3087⟩,⟨⟨(R (R u15 Z747 15) u31 31),Z4135,(R (R u15 Z747 15) u31 31),(R (R u15 Z747 15) u31 31)⟩,Z1534,Z2333,Z3462⟩,⟨(R u18 Z985 18),(R u34 Z1810 34),Z2499,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3800,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1063,Z1872,Z2623⟩,⟨⟨Z398,(R Z3957 u56 56),Z398,Z398⟩,Z1274,Z2057,Z2897⟩,⟨⟨(R u15 Z619 15),Z4057,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1433,Z2224,(R Z3199 u61 61)⟩,⟨⟨Z819,Z4157,Z819,Z819⟩,(R Z1631 u31 31),Z2363,Z3560⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3842,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u82 Z1113 82),(R u34 Z1916 34),Z2696⟩,⟨⟨(R u65 Z440 65),Z3999,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1319 82),Z2091,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z654,Z4076,Z654,Z654⟩,Z1481,Z2261,(R u63 Z3267 63)⟩,⟨(R u82 Z906 82),(R u34 (R Z1729 u2 2) 34),(R u63 Z2385 63),Z3620⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3882,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1210,Z1958,Z2753⟩,⟨⟨(R u15 Z525 15),(R Z4020 u23 23),(R u15 Z525 15),(R u15 Z525 15)⟩,(R (R Z1364 u31 31) u59 59),(R u34 Z2122 34),Z2997⟩,⟨⟨Z713,(R Z4120 u56 56),Z713,Z713⟩,Z1512,Z2307,Z3337⟩,⟨Z961,Z1770,Z2458,Z3686⟩⟩,⟨⟨⟨Z300,Z3912,Z300,Z300⟩,Z1236,Z2020,(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨(R u76 Z595 76),Z4038,(R u76 Z595 76),(R u76 Z595 76)⟩,Z1401,(R u98 Z2163 98),(R Z3096 u59 59)⟩,⟨⟨Z777,Z4140,Z777,Z777⟩,Z1539,Z2338,Z3467⟩,⟨(R u82 Z1000 82),(R u98 Z1827 98),(R Z2539 u97 97),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3810,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1074,Z1882,Z2647⟩,⟨⟨Z403,(R Z3982 u23 23),Z403,Z403⟩,Z1283,Z2062,Z2912⟩,⟨⟨Z628,(R Z4061 u56 56),Z628,Z628⟩,(R u76 Z1439 76),Z2231,Z3221⟩,⟨⟨Z823,(R Z4162 u56 56),Z823,Z823⟩,Z1649,Z2368,Z3579⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3854,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1120 82),(R u34 Z1924 34),Z2710⟩,⟨⟨(R u65 Z449 65),Z4006,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1328 82),Z2097,Z2966⟩,⟨⟨(R Z666 u79 79),Z4104,(R Z666 u79 79),(R Z666 u79 79)⟩,(R (R Z1496 u95 95) u125 125),(R u76 Z2267 76),(R u63 Z3274 63)⟩,⟨(R u82 Z912 82),(R u98 Z1739 98),(R u63 Z2396 63),Z3637⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3886,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1216,Z1971,(R Z2776 u56 56)⟩,⟨⟨(R u15 Z531 15),(R Z4025 u23 23),(R u15 Z531 15),(R u15 Z531 15)⟩,Z1370,(R u34 Z2132 34),Z3004⟩,⟨⟨Z719,Z4127,Z719,Z719⟩,Z1516,(R (R Z2325 u111 111) u125 125),Z3385⟩,⟨Z967,Z1789,Z2474,Z3703⟩⟩,⟨⟨⟨(R u15 Z315 15),Z3917,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1248,Z2039,(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨(R u76 Z600 76),Z4042,(R u76 Z600 76),(R u76 Z600 76)⟩,(R Z1418 u12 12),(R Z2191 u59 59),Z3117⟩,⟨⟨(R u15 Z785 15),Z4144,(R u15 Z785 15),(R u15 Z785 15)⟩,Z1545,Z2343,Z3493⟩,⟨(R u82 Z1010 82),(R u98 Z1837 98),(R u34 (R u18 Z2561 18) 34),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,Z1850,Z2594⟩,⟨⟨Z332,Z3946,Z332,Z332⟩,Z1262,Z2046,(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨(R u76 Z612 76),Z4048,(R u76 Z612 76),(R u76 Z612 76)⟩,Z1425,(R (R Z2217 u111 111) u123 123),(R Z3123 u128 128)⟩,⟨⟨Z793,Z4150,Z793,Z793⟩,Z1552,Z2355,Z3505⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1088 18),(R Z1899 u97 97),Z2678⟩,⟨⟨(R u1 Z420 1),Z3987,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1293 18),Z2076,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u15 Z634 15),Z4069,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1464,(R u76 Z2253 76),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1657 u95 95) u128 128),Z2375,Z3595⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3868,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u119 Z1168 119),(R u98 Z1942 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u76 Z486 76),Z4013,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1337,Z2109,Z2977⟩,⟨⟨Z694,Z4109,Z694,Z694⟩,Z1502,Z2281,Z3323⟩,⟨Z937,Z1751,Z2435,Z3654⟩⟩,⟨⟨⟨Z281,Z3902,Z281,Z281⟩,Z1224,(R u119 Z1987 119),Z2793⟩,⟨⟨(R u76 Z547 76),(R (R Z4030 u23 23) u56 56),(R u76 Z547 76),(R u76 Z547 76)⟩,(R (R Z1390 u95 95) u123 123),(R u98 Z2151 98),Z3071⟩,⟨⟨(R u15 Z726 15),Z4132,(R u15 Z726 15),(R u15 Z726 15)⟩,Z1530,Z2330,Z3452⟩,⟨(R u18 Z974 18),(R u34 Z1800 34),(R (R Z2486 u111 111) u128 128),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3794,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1051,Z1866,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z363,Z3954,Z363,Z363⟩,Z1268,Z2054,(R u119 Z2891 119)⟩,⟨⟨(R u76 Z616 76),Z4054,(R u76 Z616 76),(R u76 Z616 76)⟩,Z1429,(R (R Z2221 u111 111) u123 123),Z3194⟩,⟨⟨(R u76 Z816 76),(R Z4154 u56 56),(R u76 Z816 76),(R u76 Z816 76)⟩,(R Z1628 u31 31),Z2359,Z3546⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3839,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u82 Z1103 82),(R u34 Z1906 34),Z2691⟩,⟨⟨(R u1 Z426 1),Z3996,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1303 18),Z2086,Z2958⟩,⟨⟨Z651,Z4073,Z651,Z651⟩,(R (R Z1473 u31 31) u61 61),Z2257,(R u63 Z3235 63)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1668 1) 34),Z2379,Z3614⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3879,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1196,(R u98 Z1949 98),Z2736⟩,⟨⟨(R Z510 u66 66),(R Z4017 u23 23),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1349,(R Z2115 u97 97),Z2992⟩,⟨⟨Z702,Z4114,Z702,Z702⟩,Z1508,(R Z2299 u61 61),Z3328⟩,⟨Z951,Z1764,Z2453,Z3682⟩⟩,⟨⟨⟨Z289,Z3909,Z289,Z289⟩,Z1228,Z2013,Z2800⟩,⟨⟨(R Z564 u79 79),Z4034,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1394,(R u98 Z2158 98),(R Z3092 u59 59)⟩,⟨⟨(R (R u15 Z748 15) u31 31),Z4136,(R (R u15 Z748 15) u31 31),(R (R u15 Z748 15) u31 31)⟩,Z1535,Z2335,Z3463⟩,⟨(R u82 Z997 82),(R u34 Z1811 34),Z2512,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3803,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1064,Z1875,(R u119 Z2632 119)⟩,⟨⟨Z400,Z3959,Z400,Z400⟩,Z1277,Z2058,Z2898⟩,⟨⟨(R u15 Z620 15),Z4058,(R u15 Z620 15),(R u15 Z620 15)⟩,(R u76 Z1436 76),Z2226,(R Z3200 u61 61)⟩,⟨⟨(R u76 Z820 76),(R Z4158 u56 56),(R u76 Z820 76),(R u76 Z820 76)⟩,Z1643,Z2364,Z3561⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3847,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u82 Z1114 82),(R u34 Z1917 34),Z2697⟩,⟨⟨(R u65 Z443 65),Z4000,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1322 82),Z2093,(R Z2962 u123 123)⟩,⟨⟨Z663,Z4077,Z663,Z663⟩,Z1490,(R u76 Z2262 76),(R u63 Z3268 63)⟩,⟨(R u82 Z907 82),(R u98 Z1735 98),(R u63 Z2390 63),Z3632⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3883,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1211,Z1959,Z2761⟩,⟨⟨Z528,(R Z4022 u23 23),Z528,Z528⟩,(R (R Z1366 u31 31) u59 59),(R u34 Z2125 34),Z2998⟩,⟨⟨Z715,Z4124,Z715,Z715⟩,Z1513,Z2309,Z3339⟩,⟨Z963,Z1777,Z2459,Z3688⟩⟩,⟨⟨⟨(R u15 Z302 15),Z3913,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1239,Z2026,(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨(R u76 Z597 76),Z4039,(R u76 Z597 76),(R u76 Z597 76)⟩,Z1403,Z2166,Z3111⟩,⟨⟨(R u15 Z779 15),Z4141,(R u15 Z779 15),(R u15 Z779 15)⟩,Z1540,Z2339,Z3488⟩,⟨(R u82 Z1007 82),(R u98 Z1828 98),(R u34 (R u18 Z2551 18) 34),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3813,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,Z1886,Z2655⟩,⟨⟨Z404,Z3983,Z404,Z404⟩,Z1285,Z2064,Z2920⟩,⟨⟨(R u15 Z630 15),Z4063,(R u15 Z630 15),(R u15 Z630 15)⟩,(R u76 Z1440 76),Z2235,Z3222⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R Z4163 u56 56),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R Z1653 u95 95),Z2369,Z3582⟩⟩,⟨⟨⟨Z194,Z3858,Z194,Z194⟩,(R u82 Z1121 82),(R u98 Z1932 98),Z2719⟩,⟨⟨(R u65 Z450 65),Z4007,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1329 82),Z2100,Z2968⟩,⟨⟨(R Z667 u79 79),Z4105,(R Z667 u79 79),(R Z667 u79 79)⟩,(R (R Z1497 u95 95) u125 125),(R u76 Z2268 76),Z3317⟩,⟨(R u82 Z914 82),(R u98 Z1740 98),(R u63 (R u15 Z2398 15) 63),Z3639⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3896,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1217,(R Z1979 u55 55),(R Z2779 u56 56)⟩,⟨⟨(R Z536 u12 12),(R Z4026 u23 23),(R Z536 u12 12),(R Z536 u12 12)⟩,Z1375,(R u34 Z2134 34),Z3013⟩,⟨⟨Z720,Z4128,Z720,Z720⟩,Z1526,(R (R Z2326 u111 111) u125 125),Z3415⟩,⟨Z970,Z1790,Z2476,Z3706⟩⟩,⟨⟨⟨(R u15 Z318 15),Z3942,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1251,Z2041,(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨(R u76 Z601 76),Z4043,(R u76 Z601 76),(R u76 Z601 76)⟩,(R Z1420 u12 12),(R Z2193 u59 59),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u15 Z786 15),(R Z4145 u56 56),(R u15 Z786 15),(R u15 Z786 15)⟩,Z1546,Z2344,Z3495⟩,⟨(R u82 Z1011 82),(R u98 Z1838 98),(R u98 (R u82 Z2577 82) 98),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1043,Z1852,Z2597⟩,⟨⟨(R Z348 u79 79),Z3949,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1264,Z2051,(R u119 Z2855 119)⟩,⟨⟨(R u76 Z613 76),Z4049,(R u76 Z613 76),(R u76 Z613 76)⟩,(R u76 Z1426 76),(R Z2218 u111 111),Z3177⟩,⟨⟨Z797,Z4151,Z797,Z797⟩,Z1606,Z2356,Z3517⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3833,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1089 18),(R Z1901 u97 97),Z2681⟩,⟨⟨(R u1 Z421 1),Z3988,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1297 18),Z2077,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z637,Z4070,Z637,Z637⟩,(R (R Z1469 u31 31) u61 61),Z2254,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1658 u128 128),Z2376,Z3596⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3873,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u119 Z1174 119),(R u98 Z1943 98),(R u119 Z2729 119)⟩,⟨⟨(R u76 Z489 76),Z4014,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1341,(R Z2111 u97 97),Z2989⟩,⟨⟨Z695,(R Z4110 u56 56),Z695,Z695⟩,Z1503,Z2283,Z3324⟩,⟨(R Z938 u23 23),Z1752,Z2446,Z3661⟩⟩,⟨⟨⟨Z282,Z3903,Z282,Z282⟩,Z1225,(R u119 Z1990 119),Z2794⟩,⟨⟨(R u76 Z548 76),(R Z4031 u23 23),(R u76 Z548 76),(R u76 Z548 76)⟩,(R Z1391 u123 123),(R u98 Z2152 98),Z3082⟩,⟨⟨(R u15 Z729 15),Z4133,(R u15 Z729 15),(R u15 Z729 15)⟩,Z1532,Z2331,Z3456⟩,⟨(R u18 Z981 18),(R u34 Z1801 34),(R Z2487 u128 128),Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3795,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1057,Z1867,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z380,Z3955,Z380,Z380⟩,Z1271,Z2055,(R u119 Z2892 119)⟩,⟨⟨(R u76 Z617 76),Z4055,(R u76 Z617 76),(R u76 Z617 76)⟩,(R u76 Z1430 76),(R (R Z2222 u111 111) u123 123),Z3195⟩,⟨⟨Z817,Z4155,Z817,Z817⟩,(R Z1629 u31 31),Z2361,Z3553⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3840,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u82 Z1107 82),(R u34 Z1910 34),Z2692⟩,⟨⟨(R u65 Z434 65),Z3997,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1306 18),Z2088,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z652,Z4074,Z652,Z652⟩,Z1478,(R u76 Z2258 76),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u82 Z901 82),(R u34 (R u1 Z1669 1) 34),Z2380,Z3618⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3880,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1199,(R u98 Z1950 98),(R u119 Z2739 119)⟩,⟨⟨Z512,(R Z4018 u23 23),Z512,Z512⟩,Z1355,Z2117,Z2994⟩,⟨⟨Z703,Z4116,Z703,Z703⟩,Z1509,(R Z2300 u61 61),Z3333⟩,⟨Z952,Z1765,Z2456,Z3683⟩⟩,⟨⟨⟨Z293,Z3910,Z293,Z293⟩,Z1231,Z2015,Z2801⟩,⟨⟨(R u76 Z593 76),Z4035,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1395,(R u98 Z2160 98),(R Z3093 u59 59)⟩,⟨⟨(R (R u15 Z749 15) u31 31),(R Z4137 u56 56),(R (R u15 Z749 15) u31 31),(R (R u15 Z749 15) u31 31)⟩,Z1536,Z2336,Z3464⟩,⟨(R u82 Z998 82),Z1824,Z2513,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3806,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1069,Z1877,(R u119 Z2633 119)⟩,⟨⟨Z401,Z3960,Z401,Z401⟩,Z1280,Z2060,Z2904⟩,⟨⟨(R u15 Z621 15),Z4059,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u76 Z1437 76),Z2228,(R Z3201 u61 61)⟩,⟨⟨(R u76 Z821 76),Z4160,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1644,Z2365,Z3574⟩⟩,⟨⟨⟨Z186,Z3848,Z186,Z186⟩,(R u82 Z1115 82),(R u34 Z1918 34),Z2700⟩,⟨⟨(R u65 Z446 65),Z4004,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1323 82),Z2094,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z664,Z4078,Z664,Z664⟩,(R Z1494 u95 95),(R u76 Z2265 76),(R u63 Z3270 63)⟩,⟨(R u82 Z909 82),(R u98 Z1736 98),(R u63 (R u15 Z2392 15) 63),Z3633⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3884,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1213,Z1962,Z2762⟩,⟨⟨(R u15 Z529 15),(R Z4023 u23 23),(R u15 Z529 15),(R u15 Z529 15)⟩,(R (R Z1367 u31 31) u59 59),(R u34 Z2128 34),Z3001⟩,⟨⟨Z716,Z4125,Z716,Z716⟩,Z1514,(R (R Z2323 u111 111) u125 125),Z3341⟩,⟨Z964,Z1780,Z2460,Z3691⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z3914 u56 56),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1242,Z2029,(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨(R u76 Z598 76),Z4040,(R u76 Z598 76),(R u76 Z598 76)⟩,Z1407,Z2170,Z3112⟩,⟨⟨(R u15 Z780 15),Z4142,(R u15 Z780 15),(R u15 Z780 15)⟩,Z1541,Z2341,Z3489⟩,⟨(R u82 Z1008 82),(R u98 Z1829 98),(R u34 (R u18 Z2557 18) 34),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1077 18),Z1887,Z2656⟩,⟨⟨Z405,Z3984,Z405,Z405⟩,Z1286,Z2065,Z2922⟩,⟨⟨(R u15 Z631 15),Z4064,(R u15 Z631 15),(R u15 Z631 15)⟩,Z1447,Z2240,Z3223⟩,⟨⟨(R u18 (R u1 Z836 1) 18),(R Z4164 u56 56),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R (R Z1654 u95 95) u128 128),Z2370,Z3589⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3860,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1156,(R u98 Z1936 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u65 Z452 65),Z4008,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1331 82),Z2102,Z2969⟩,⟨⟨(R Z668 u79 79),Z4106,(R Z668 u79 79),(R Z668 u79 79)⟩,(R (R Z1499 u95 95) u125 125),(R u76 Z2269 76),Z3318⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1742 98),(R u63 Z2399 63),Z3641⟩⟩,⟨⟨⟨Z244,Z3899,Z244,Z244⟩,Z1218,(R Z1982 u55 55),Z2781⟩,⟨⟨(R u76 Z541 76),(R Z4027 u23 23),(R u76 Z541 76),(R u76 Z541 76)⟩,Z1381,(R u34 Z2137 34),Z3015⟩,⟨⟨Z721,(R Z4129 u56 56),Z721,Z721⟩,Z1527,(R Z2327 u125 125),Z3424⟩,⟨(R u18 Z971 18),Z1792,(R (R Z2482 u111 111) u128 128),Z3718⟩⟩,⟨⟨⟨(R Z323 u23 23),(R Z3943 u23 23),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1254,Z2042,(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨(R u76 Z605 76),Z4044,(R u76 Z605 76),(R u76 Z605 76)⟩,Z1421,(R Z2195 u59 59),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u15 Z787 15),(R Z4146 u56 56),(R u15 Z787 15),(R u15 Z787 15)⟩,Z1547,Z2345,Z3496⟩,⟨(R u82 Z1012 82),(R u98 Z1839 98),(R u98 (R u82 Z2583 82) 98),Z3764⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
