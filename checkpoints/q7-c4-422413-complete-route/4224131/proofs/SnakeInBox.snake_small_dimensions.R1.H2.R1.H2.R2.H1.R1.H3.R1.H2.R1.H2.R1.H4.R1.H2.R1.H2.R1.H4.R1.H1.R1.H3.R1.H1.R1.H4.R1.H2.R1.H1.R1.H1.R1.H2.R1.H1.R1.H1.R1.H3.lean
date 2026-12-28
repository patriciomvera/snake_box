import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2559808 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 458800) (lf 141838208024582) (lf 141838208024582)) (node (lf 954862087519248530) (lf 48384350765078) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1035923583082487942) (lf 15906726093) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 133603213598867) (lf 1753174) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 13356032135) (lf 14564335817) (lf 13356032135) (lf 13356032135)) (node (lf 118209782145159) (lf 119311441666201) (lf 118209782145159) (lf 118209782145159)) (node (lf 58827026554891) (lf 134706416484532) (lf 58827026554891) (lf 58827026554891)) (lf 30790016974886)) (node (node (lf 112710479126669) (lf 13758980237) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550627467) (lf 753744) (lf 12550627467) (lf 12550627467)) (node (lf 1433647) (lf 3309861) (lf 1433647) (lf 1433647)) (lf 3825655849)) (node (node (lf 7674638256168252833928) (lf 14295916691) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12081004712) (lf 127008761233574) (lf 12081004712) (lf 12081004712)) (node (lf 97318524526737) (lf 3342701) (lf 97318524526737) (lf 97318524526737)) (lf 103366643826842))) (node (node (node (lf 9799024774) (lf 1745101) (lf 9799024774) (lf 9799024774)) (node (lf 5838675991) (lf 118761685926038) (lf 5838675991) (lf 5838675991)) (node (lf 3825606697) (lf 63779392733234) (lf 3825606697) (lf 3825606697)) (lf 4094074931)) (node (node (lf 1812062219) (lf 7181279307) (lf 1812062219) (lf 1812062219)) (node (lf 7969822186296669536392) (lf 14094516378) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 102816082649227) (lf 1941725) (lf 102816082649227) (lf 102816082649227)) (lf 101717107957911)) (node (node (lf 122891) (lf 5369282574) (lf 122891) (lf 122891)) (node (lf 8117288054694580748428) (lf 133606435250403) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 26391433494542) (lf 3309863) (lf 26391433494542) (lf 26391433494542)) (lf 466969)) (node (node (lf 3422740499) (lf 16309182611) (lf 3422740499) (lf 3422740499)) (node (lf 56628003266567) (lf 15638003880) (lf 56628003266567) (lf 56628003266567)) (node (lf 32439284441139) (lf 1179664) (lf 32439284441139) (lf 32439284441139)) (lf 4094124085))) (node (node (node (lf 2617368583) (lf 127008023060679) (lf 2617368583) (lf 2617368583)) (node (lf 5838659591) (lf 5973401685) (lf 5838659591) (lf 5838659591)) (node (lf 12416524455) (lf 133605898215603) (lf 12416524455) (lf 12416524455)) (lf 12416622771)) (node (node (lf 13624254603) (lf 15772246155) (lf 13624254603) (lf 13624254603)) (node (lf 3959660571) (lf 1567303803253391388) (lf 3959660571) (lf 3959660571)) (node (lf 1053937981860438154) (lf 3187075) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 101167352135830)) (node (node (lf 385039) (lf 663625) (lf 385039) (lf 385039)) (node (lf 180238) (lf 1892455) (lf 180238) (lf 180238)) (node (lf 96768768655502) (lf 3178821) (lf 96768768655502) (lf 96768768655502)) (lf 1531963)) (node (node (lf 10403111059) (lf 14564368595) (lf 10403111059) (lf 10403111059)) (node (lf 96218610196615) (lf 130307900334283) (lf 96218610196615) (lf 96218610196615)) (node (lf 63225878470707) (lf 117657945423896) (lf 63225878470707) (lf 63225878470707)) (lf 33539064438813))) (node (node (node (lf 11208351879) (lf 5436416071) (lf 11208351879) (lf 11208351879)) (node (lf 100615582834823) (lf 729173) (lf 100615582834823) (lf 100615582834823)) (node (lf 15637815465) (lf 7852679253) (lf 15637815465) (lf 15637815465)) (lf 12685090997)) (node (node (lf 11476885643) (lf 6241787981) (lf 11476885643) (lf 11476885643)) (node (lf 102814874558603) (lf 14832738461) (lf 102814874558603) (lf 102814874558603)) (node (lf 11879686315) (lf 3350935) (lf 11879686315) (lf 11879686315)) (lf 1515577)) (node (node (lf 6493974569610265067656) (lf 63227757764691) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 160532187676712) (lf 127008828350631) (lf 160532187676712) (lf 160532187676712)) (node (lf 3288719401) (lf 3318163) (lf 3288719401) (lf 3288719401)) (lf 32989308665882)) (node (node (lf 14161240211) (lf 16443449557) (lf 14161240211) (lf 14161240211)) (node (lf 100617059360903) (lf 129758144512170) (lf 100617059360903) (lf 100617059360903)) (node (lf 133603213615283) (lf 1277980) (lf 133603213615283) (lf 133603213615283)) (lf 12685107373)))) (node (node (node (node (lf 1138823) (lf 178126521466952) (lf 1138823) (lf 1138823)) (node (lf 1237015) (lf 48384350666774) (lf 1237015) (lf 1237015)) (node (lf 1384489) (lf 15906726061) (lf 1384489) (lf 1384489)) (node (lf 837769598330101906) (lf 1884262) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 84122371432583) (lf 15638143177) (lf 84122371432583) (lf 84122371432583)) (node (lf 396347555212083220) (lf 14765670602) (lf 396347555212083220) (lf 396347555212083220)) (node (lf 102816082665643) (lf 7785480248) (lf 102816082665643) (lf 102816082665643)) (lf 30790016974870)) (node (node (lf 918828892453707914) (lf 5436399631) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 837755303000948874) (lf 720976) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 26941189349391) (lf 3326245) (lf 26941189349391) (lf 26941189349391)) (lf 3825639449)) (node (node (lf 1204243) (lf 16309215443) (lf 1204243) (lf 1204243)) (node (lf 1368103) (lf 1908841) (lf 1368103) (lf 1368103)) (node (lf 97318524493969) (lf 3252619) (lf 97318524493969) (lf 97318524493969)) (lf 103366643761306))) (node (node (node (lf 1105927) (lf 14228750536) (lf 1105927) (lf 1105927)) (node (lf 3691175955) (lf 118761685827734) (lf 3691175955) (lf 3691175955)) (node (lf 3288670217) (lf 63228495937586) (lf 3288670217) (lf 3288670217)) (lf 4094107701)) (node (node (lf 2885804043) (lf 7181262859) (lf 2885804043) (lf 2885804043)) (node (lf 7969822190145161560200) (lf 1810525) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 129205167055019) (lf 1810621) (lf 129205167055019) (lf 129205167055019)) (lf 101717107859607)) (node (node (lf 3154239499) (lf 4966629390) (lf 3154239499) (lf 3154239499)) (node (lf 1812127759) (lf 15705358563) (lf 1812127759) (lf 1812127759)) (node (lf 25841342136334) (lf 3211569) (lf 25841342136334) (lf 25841342136334)) (lf 101717107974297)) (node (node (lf 3422773267) (lf 1089988771796639890) (lf 3422773267) (lf 3422773267)) (node (lf 10847144907794660253702) (lf 1925227) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 63225610018867) (lf 85772107743256) (lf 63225610018867) (lf 63225610018867)) (lf 4094124077))) (node (node (node (lf 2617434119) (lf 118210990497927) (lf 2617434119) (lf 2617434119)) (node (lf 5838921751) (lf 5973401673) (lf 5838921751) (lf 5838921751)) (node (lf 11342766217) (lf 134156727894226) (lf 11342766217) (lf 11342766217)) (lf 12685058227)) (node (node (lf 10403045515) (lf 128656552321162) (lf 10403045515) (lf 10403045515)) (node (lf 3959644179) (lf 1810645) (lf 3959644179) (lf 3959644179)) (node (lf 3288703019) (lf 3195139) (lf 3288703019) (lf 3288703019)) (lf 828762948696850582)) (node (node (lf 96216999387271) (lf 663569) (lf 96216999387271) (lf 96216999387271)) (node (lf 88521223381137) (lf 56631493189671) (lf 88521223381137) (lf 88521223381137)) (node (lf 96218677297294) (lf 3227973) (lf 96218677297294) (lf 96218677297294)) (lf 33539064487963)) (node (node (lf 12013723795) (lf 14832804051) (lf 12013723795) (lf 12013723795)) (node (lf 127005338443943) (lf 130307900137643) (lf 127005338443943) (lf 127005338443943)) (node (lf 11289920815357093109778) (lf 128653061865496) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 4094074909))) (node (node (node (lf 13355835527) (lf 14027399367) (lf 13355835527) (lf 13355835527)) (node (lf 118207768879239) (lf 729161) (lf 118207768879239) (lf 118207768879239)) (node (lf 15637881001) (lf 7852679221) (lf 15637881001) (lf 15637881001)) (lf 1499191)) (node (node (lf 13624369291) (lf 14027432139) (lf 13624369291) (lf 13624369291)) (node (lf 10537361547) (lf 1810589) (lf 10537361547) (lf 10537361547)) (node (lf 12684992683) (lf 3211543) (lf 12684992683) (lf 12684992683)) (lf 3825655861)) (node (node (lf 7674566190327676371080) (lf 63227757748243) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1417385) (lf 127558852821190) (lf 1417385) (lf 1417385)) (node (lf 3288719377) (lf 3342691) (lf 3288719377) (lf 3288719377)) (lf 32989308600346)) (node (node (lf 14161436819) (lf 14832803989) (lf 14161436819) (lf 14161436819)) (node (lf 127005875364007) (lf 129758144315562) (lf 127005875364007) (lf 127005875364007)) (node (lf 102816619585683) (lf 1425454) (lf 102816619585683) (lf 102816619585683)) (lf 12685107357)))) (node (node (node (node (lf 1204359) (lf 1679561) (lf 1204359) (lf 1204359)) (node (lf 1677910035) (lf 47834259308566) (lf 1677910035) (lf 1677910035)) (node (lf 3288670247) (lf 1990771) (lf 3288670247) (lf 3288670247)) (node (lf 1089971177462849682) (lf 1917034) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 110511187435657) (lf 14564270217) (lf 110511187435657) (lf 110511187435657)) (node (lf 396347555212083208) (lf 14765670554) (lf 396347555212083208) (lf 396347555212083208)) (node (lf 102815948431499) (lf 7785349176) (lf 102815948431499) (lf 102815948431499)) (lf 30790016876566)) (node (node (lf 1171471) (lf 5369315398) (lf 1171471) (lf 1171471)) (node (lf 1286173) (lf 63229100089443) (lf 1286173) (lf 1286173)) (node (lf 26941189316623) (lf 3162407) (lf 26941189316623) (lf 26941189316623)) (lf 466997)) (node (node (lf 1812111379) (lf 14430134419) (lf 1812111379) (lf 1812111379)) (node (lf 56628540153895) (lf 7047274537) (lf 56628540153895) (lf 56628540153895)) (node (lf 97318323159184) (lf 3187075) (lf 97318323159184) (lf 97318323159184)) (lf 102816283967642))) (node (node (node (lf 1006706695) (lf 1630279) (lf 1006706695) (lf 1006706695)) (node (lf 5838659603) (lf 118211594469526) (lf 5838659603) (lf 5838659603)) (node (lf 7046832169) (lf 134706483716275) (lf 7046832169) (lf 7046832169)) (lf 4094074901)) (node (node (lf 2885902347) (lf 15772262603) (lf 2885902347) (lf 2885902347)) (node (lf 1269787) (lf 6241820701) (lf 1269787) (lf 1269787)) (node (lf 129204361715851) (lf 134156258083004) (lf 129204361715851) (lf 129204361715851)) (lf 100617327796375)) (node (node (lf 122887) (lf 1712209) (lf 122887) (lf 122887)) (node (lf 213014) (lf 16242229475) (lf 213014) (lf 213014)) (node (lf 96768768688294) (lf 3309875) (lf 96768768688294) (lf 96768768688294)) (lf 101717107875993)) (node (node (lf 10403094675) (lf 1744981) (lf 10403094675) (lf 10403094675)) (node (lf 10847144912192706764806) (lf 59380809351210) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 63225878454323) (lf 100065759117336) (lf 63225878454323) (lf 63225878454323)) (lf 4094124061))) (node (node (node (lf 9597689991) (lf 127008023044231) (lf 9597689991) (lf 9597689991)) (node (lf 84023517546404981246148614) (lf 729175) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 15637749927) (lf 134156727894194) (lf 15637749927) (lf 15637749927)) (lf 12148170901)) (node (node (lf 11476787339) (lf 6241755211) (lf 11476787339) (lf 11476787339)) (node (lf 3959644171) (lf 14832803997) (lf 3959644171) (lf 3959644171)) (node (lf 4094009387) (lf 3293443) (lf 4094009387) (lf 4094009387)) (lf 101167352037526)) (node (node (lf 79174434898054) (lf 14027423944) (lf 79174434898054) (lf 79174434898054)) (node (lf 10805805208) (lf 57181517660198) (lf 10805805208) (lf 10805805208)) (node (lf 1450033) (lf 3342661) (lf 1450033) (lf 1450033)) (lf 33539064422427)) (node (node (lf 14161207443) (lf 16443416787) (lf 14161207443) (lf 14161207443)) (node (lf 100616656707719) (lf 129207851638955) (lf 100616656707719) (lf 100616656707719)) (node (lf 102816619602099) (lf 1245208) (lf 102816619602099) (lf 102816619602099)) (lf 4094009373))) (node (node (node (lf 11208417415) (lf 14564270279) (lf 11208417415) (lf 11208417415)) (node (lf 118209782161559) (lf 729113) (lf 118209782161559) (lf 118209782161559)) (node (lf 1400875) (lf 16443662549) (lf 1400875) (lf 1400875)) (lf 31339772796951)) (node (node (lf 13624500363) (lf 14832738507) (lf 13624500363) (lf 13624500363)) (node (lf 12550643867) (lf 14832803997) (lf 12550643867) (lf 12550643867)) (node (lf 12685025453) (lf 3178789) (lf 12685025453) (lf 12685025453)) (lf 3825655849)) (node (node (lf 7674638247921714299016) (lf 14430150867) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1482921) (lf 127558852821158) (lf 1482921) (lf 1482921)) (node (lf 3288702993) (lf 3211625) (lf 3288702993) (lf 3288702993)) (lf 32438948806682)) (node (node (lf 7748434236364146507923) (lf 1761367) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 127005338427527) (lf 129207784521898) (lf 127005338427527) (lf 127005338427527)) (node (lf 133603213631667) (lf 1490998) (lf 133603213631667) (lf 133603213631667)) (lf 491576)))) (node (node (node (node (lf 1204363) (lf 1745097) (lf 1204363) (lf 1204363)) (node (lf 3691192343) (lf 118761685926086) (lf 3691192343) (lf 3691192343)) (node (lf 3825541159) (lf 63779392733266) (lf 3825541159) (lf 3825541159)) (node (lf 1089973376486105234) (lf 1982578) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 1138699) (lf 1663051) (lf 1138699) (lf 1138699)) (node (lf 6789122479188201341064) (lf 14765605018) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 129205167038635) (lf 6980042808) (lf 129205167038635) (lf 129205167038635)) (lf 30239925518358)) (node (node (lf 139279) (lf 5369315342) (lf 139279) (lf 139279)) (node (lf 121506572230805) (lf 194620672491619) (lf 121506572230805) (lf 121506572230805)) (node (lf 26391433527310) (lf 3211559) (lf 26391433527310) (lf 26391433527310)) (lf 466985)) (node (node (lf 1812127763) (lf 133605092909203) (lf 1812127763) (lf 1812127763)) (node (lf 56628540203047) (lf 1621353597059530792) (lf 56628540203047) (lf 56628540203047)) (node (lf 1466419) (lf 3219847) (lf 1466419) (lf 1466419)) (lf 1548349))) (node (node (node (lf 1543626759) (lf 6912925767) (lf 1543626759) (lf 1543626759)) (node (lf 3691175943) (lf 1777753) (lf 3691175943) (lf 3691175943)) (node (lf 11879653543) (lf 134706483585203) (lf 11879653543) (lf 11879653543)) (lf 7852236853)) (node (node (lf 5033385995) (lf 13758980235) (lf 5033385995) (lf 5033385995)) (node (lf 1946378251) (lf 6241755165) (lf 1946378251) (lf 1946378251)) (node (lf 129205167022219) (lf 3162371) (lf 129205167022219) (lf 129205167022219)) (lf 101167352135846)) (node (node (lf 3154239495) (lf 663629) (lf 3154239495) (lf 3154239495)) (node (lf 213006) (lf 16242262243) (lf 213006) (lf 213006)) (node (lf 96768768688270) (lf 3350935) (lf 96768768688270) (lf 96768768688270)) (lf 101717040857256)) (node (node (lf 12013707411) (lf 7852499029) (lf 12013707411) (lf 12013707411)) (node (lf 100617059377319) (lf 58830449360938) (lf 100617059377319) (lf 100617059377319)) (node (lf 32439284424723) (lf 102264782405656) (lf 32439284424723) (lf 32439284424723)) (lf 33539064504349))) (node (node (node (lf 10134610055) (lf 126457260597382) (lf 10134610055) (lf 10134610055)) (node (lf 100615582834835) (lf 5973401625) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416589993) (lf 133605831098546) (lf 12416589993) (lf 12416589993)) (lf 16443154611)) (node (node (lf 13624270987) (lf 7315497035) (lf 13624270987) (lf 13624270987)) (node (lf 10537361555) (lf 1810637) (lf 10537361555) (lf 10537361555)) (node (lf 4094042157) (lf 3326211) (lf 4094042157) (lf 4094042157)) (lf 100617260679318)) (node (node (lf 95667109314694) (lf 1728595) (lf 95667109314694) (lf 95667109314694)) (node (lf 10805805200) (lf 56631426072614) (lf 10805805200) (lf 10805805200)) (node (lf 3288719405) (lf 3244381) (lf 3288719405) (lf 3288719405)) (lf 32439015923739)) (node (node (lf 12013756563) (lf 14832836821) (lf 12013756563) (lf 12013756563)) (node (lf 127005875314855) (lf 129758144512202) (lf 127005875314855) (lf 127005875314855)) (node (lf 133602945179827) (lf 133051108442136) (lf 133602945179827) (lf 133602945179827)) (lf 12685107381))) (node (node (node (lf 13355901063) (lf 15638012103) (lf 13355901063) (lf 13355901063)) (node (lf 118209782145171) (lf 119311441764505) (lf 118209782145171) (lf 118209782145171)) (node (lf 58827831894059) (lf 16443662517) (lf 58827831894059) (lf 58827831894059)) (lf 31339772698647)) (node (node (lf 95118293082253) (lf 15906480331) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550627475) (lf 753752) (lf 12550627475) (lf 12550627475)) (node (lf 15906250925) (lf 3195173) (lf 15906250925) (lf 15906250925)) (lf 466999)) (node (node (lf 7674638256168252850316) (lf 133605092925651) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1482925) (lf 127558852591782) (lf 1482925) (lf 1482925)) (node (lf 11215841098488869093392) (lf 3342697) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 103366643826858)) (node (node (lf 86321931657363) (lf 48384350765126) (lf 86321931657363) (lf 86321931657363)) (node (lf 127005875298439) (lf 200118431744044) (lf 127005875298439) (lf 127005875298439)) (node (lf 133602945163411) (lf 1523770) (lf 133602945163411) (lf 133602945163411)) (lf 491568)))))
set_option maxRecDepth 65536 in
private def p2559808 : Prog := (q (q (q (q (q (q (q (q (w 0xb6a1c4c29d06e9 0xa84105438b8592 0xe3608a82e88543 0x5fc18b82d9036d) (w 0xb66095815282ff 0xa2a1c7c1ed06f1 0x3dc1be43918136 0x3f416f43938706)) (q (w 0xe5e0c08008872b 0xb721ccc1bf0341 0xa7c150439b81f6 0xa861318286853f) (w 0x82a1cec0fb036d 0xd44101439f856e 0x36419c83428743 0xd0e07d81528673))) (q (q (w 0x1b413d80c70101 0x2060ca808080db 0x6c2063c2b90191 0x782064c09702f6) (w 0xcba0cac1910332 0x419e827b86ca 0xc6419243a381b2 0xe9e08f814a874b)) (q (w 0xcbe198832f0001 0xa8c198c2b3073d 0xea605f82a4873f 0xeae09d813d029d) (w 0x9aa1d6c17103b1 0x58c0a843af84ea 0x56e0ad83688763 0xa321d9c2630551)))) (q (q (q (w 0x82a010c01d0042 0x37c0b243b584ee 0x8fe11f8232876f 0x6da1dcc03b0465) (w 0x44408043bb82ce 0x6dc1dfc1b1077b 0x413d83508783 0x5bc1d1427b8406)) (q (w 0x5f40db416982d2 0xd460be81e482df 0xa9a1e1c2630511 0xe421e2c2b7045a) (w 0x8741444391853e 0x8f415243c7851a 0xee4151423d8552 0xc3c19043b9854a))) (q (q (w 0x75c185430f832e 0x11c06741d785de 0xf2605880cc8643 0xbf217bc30105ed) (w 0x94416142fd8462 0x3d40e681b48603 0xd561aa820281eb 0x7e143801f0511)) (q (w 0x6c2143c0930199 0x3dc16e43cb80ea 0x80e1a98202879b 0xd4e16d838d05c1) (w 0xaa21c6c047048d 0x24c0d143cf8182 0x1be037808087a3 0x2040c09901e9))))) (q (q (q (q (w 0xcdc00040f5866a 0x61998000866b 0x362199c33d01b1 0xd0406c4337867e) (w 0xcf61b2834481b3 0xcda000c3670001 0xd8c101433786ce 0x3d61ac80f48407)) (q (w 0xc3a19ac34f0669 0x7b40fe427584ea 0x1403a83c0861f 0x78409d813080eb) (w 0x3d41a6413183ca 0x2440468334867f 0x854146434181a2 0xd3600c8008868b))) (q (q (w 0xd3e19b835d05cd 0xa3203ac07b00e9 0xce41b043598036 0xc7412f831286bb) (w 0xc5618f831484bf 0x91611c82350489 0x80e10183570561 0x6da158c0a10689)) (q (w 0x8c4153431d81fe 0x87c16e431f8182 0x2f40f0421f85c2 0xd5e10a828a868b) (w 0x7940f181930309 0xd8e109828a86c3 0x2e609780b903c5 0xa9a1b2c227054d)))) (q (q (q (w 0xad410543678466 0x6440c342b58572 0xa1215cc1b7036a 0xd5a046c25b011a) (w 0x2dc15243d38142 0xbde11682f687ab 0x77c0f180770309 0xf660bd81b687af)) (q (w 0x1821edc0870199 0x5f40f0406181aa 0xfe01f805887bb 0x1660af83370695) (w 0x2be06780af0681 0xcb20afc2b5054d 0x39416a427584ea 0x24c06842b585ca))) (q (q (w 0x6060c081e485ab 0xd4a172c26907a9 0xce216dc2db0446 0x4641744337838a) (w 0x4a40f143398446 0xd2e09581e48683 0xcd21a9c1c903f9 0xcca1eac0b3016a)) (q (w 0x7f21efc15702b2 0x3620e1c1e90386 0x7921f0c15702b2 0x78a0c9c1e30326) (w 0x9c418943e3817a 0x14c0a8427184f2 0x9c6164827087cb 0x5321f3c0f305b9)))))) (q (q (q (q (q (w 0x1dc0ef43e981e6 0xcc415243eb83c6 0x82c13b82a487db 0xfbe039800884ef) (w 0xa34144821d042d 0xfc61318316842f 0x98c1898197062d 0x4d609a83a2832f)) (q (w 0x98c0cb8183062d 0xc4e09483608307 0x6d213bc23d04ed 0x88c16f43f381f6) (w 0xfde108820a87eb 0xb821fcc1710341 0x9da00cc0190036 0x9de14682890422))) (q (q (w 0xf3c1358273054d 0xeee07183ba879f 0x342124c20f0491 0x2c41bc43fb80a2) (w 0x83c12543fd86fe 0x534019834c87ff 0x78c1f5834d829e 0x100e05f834c8803)) (q (w 0x532202c19903bd 0xf5a203c1170222 0xc0c17c43d783f2 0x48c1d581e285f3) (w 0x10160c884048757 0x85a1b5c29d06d5 0x8f4119440984ce 0x3e40db42338552)))) (q (q (q (w 0x103601b83b28817 0x542078c0f107c9 0xa9a00ec017003a 0xf8a1f2c2310176) (w 0xec06143e383f6 0x30e11182e88077 0x8741c5440f8236 0xb1416b438b8446)) (q (w 0xa5414e83708823 0xd601a814c86e3 0x6d40d78073030d 0xd601a81508827) (w 0x45608c811502a1 0x102a20ac2ab0549 0x1c189440b8142 0x105e0f681fe8627))) (q (q (w 0xae21acc01706b1 0x87c174441981f2 0xc44154421f85ba 0x5d4070441b859e) (w 0x7e131801e883b 0x54a20fc0bd054d 0x1c40f2442180a6 0xa3410e83b48847)) (q (w 0x85416f43b58512 0x109e04f81b0884b 0x1072214c2570829 0x10ae0d881b501ee) (w 0xeca216c1f703c1 0xfaa01cc039007a 0xed415243b38246 0xa8211ec263047a))))) (q (q (q (q (w 0x92a10dc21b0442 0x10be10783b580a2 0xc52218c0930349 0x49c17c431582f2) (w 0x10ce0df820085f3 0x3aa14dc29b0601 0x45410f43018026 0x6c1f742dd85ba)) (q (w 0x45401a83f3035e 0xb8410f81190236 0xcba1cdc39b01f6 0x23c1974435816a) (w 0x10d60598434886f 0x22c21b44398666 0x10ee04b8008886f 0xf3221ec2ab057d))) (q (q (w 0xd7417f411b8236 0x5ce19f817285ff 0x38c0a2815106f5 0x5ca0a2c155008a) (w 0x6ec199406b80d6 0xcfe095842082e7 0xdb21aec25306d1 0xfea1b6c1bf0392)) (q (w 0xbcc11f43cd8112 0xab41aa423f807a 0x3dc20942af855e 0xabc19b81fc81ef) (w 0xbce16182bf04a2 0xcde070841d0859 0x3d204ac33b0129 0x96413d433b8056)))) (q (q (q (w 0x8a412880e904b3 0x234208827f0456 0x83c14a842f0492 0x3a609c80e0811b) (w 0x47e1bf811f0709 0xdba09cc20f0705 0xf241b54229853a 0x37407b422b8452)) (q (w 0x9cc104836681ef 0x22104c23304d6 0x3ec10f424982f6 0x9ae13182a2843f) (w 0xb5a139c2950701 0x95c106830b0776 0x109a13dc2890516 0x48c07042d782f6))) (q (q (w 0x53c1a6840c86cf 0x44c080436b8072 0x5f41df816e8203 0x3241de83d88227) (w 0xa0c1c040c9812e 0xcda1b7c083013a 0xcda1ddc1e303f2 0x782092c3bb024a)) (q (w 0x10f415343378492 0x79c0fe403d807a 0xdd40e4803d03c6 0x20c1fd43bb8712) (w 0x14404643bd86f6 0xe041e78231070a 0xbca046c387000e 0x79c1bc81ff02ae))))))) (q (q (q (q (q (q (w 0x40c01e81e307c6 0xe1201ec12506f6 0x1bc20881fb0172 0xa2c054825d041a) (w 0xf41e0828f0512 0x2340da80e30202 0x7341de8113070e 0xe0c1bd81250776)) (q (w 0xd4c0648374807b 0xf4004833703ce 0x1be05f8008807b 0xf601e808d8182) (w 0x29e03f80d3014d 0xa3c14a82890701 0x52c169824a8153 0xe1408f82ef00a2))) (q (q (w 0x76a05cc2270462 0x33c0f684170286 0xaec1fe80c986f2 0xdfc1bd80b9054e) (w 0x406107827e8173 0x2e61c1803d0171 0xdfc1bd80bb0191 0xf601e80b9015a)) (q (w 0x89c132842f0701 0xafc15582a7054a 0x10ec13280a88173 0x2e4054c38904e6) (w 0x14406740b98012 0xf405c80ad0193 0xd201ec38306f6 0x27411540b982aa)))) (q (q (q (w 0xb140eb41138106 0x95c131837306ee 0xa9c15282270462 0x44c11482bb019a) (w 0xbf204ec083013a 0x7241924113825a 0x4b615d82a4823f 0x79c07780b903fd)) (q (w 0x2e609481e3024a 0xdbc137811f06e9 0xb0c11c82430406 0x9ca08fc29b057e) (w 0x34408f829d013a 0x2761bf80830792 0xe840078069065d 0xf2415680cf03b2))) (q (q (w 0xdfc1bc83fd03da 0x34c012805a823f 0x82c19281c906ea 0x314101826d04de) (w 0x8bc1ae829b023e 0x8e415380370062 0xafc16182ab049a 0x44c1c24031804e)) (q (w 0xb341c3827b058a 0xc41478273047a 0xc61c180b9013a 0x95c13281010701) (w 0x2a415f82ab054a 0xe0c01e80310012 0xe8a01ec0c10063 0x7140e380690266))))) (q (q (q (q (w 0x105c0fe81d903b6 0x3c05d837903da 0xf41bf80cd019e 0x9e01880ad004e) (w 0x3e06c800f0675 0x7140e38133019e 0x33420b81fd03b6 0xdfc05b837903da)) (q (w 0x9c0048063017e 0x8f2013c031015a 0xd0419b4031813e 0x16e03d83ca807b) (w 0x1e603b8079062d 0xd9a04ec25b04b1 0x2a60a88153022e 0x36c0d9842b030d))) (q (q (w 0x2e6174840f01ba 0xa8a05dc17b0261 0x3da062c3b9045e 0xfdc15040d98236) (w 0x6c00b828a81b7 0x44e073814a81ef 0xcca08dc2130721 0x2841b1411f838a)) (q (w 0x44e0288112830f 0xe520d9c2530719 0x3f417041c7842a 0x4a400441d7842a) (w 0x5540f3840083db 0x39c1be421383fa 0x44c1be40e78706 0x84c10041138706)))) (q (q (q (w 0x102c04f80088427 0x5c0a94229836e 0x5e0bd81ad0012 0x33a023c04701a1) (w 0x41c09a422b8162 0x51c033802d0026 0x62c06880cf0292 0x1403a8216826b)) (q (w 0x80409a81fe80eb 0x28c03280cc826b 0x5ec2114065810a 0x62e0b8837e810b) (w 0x8be15182270495 0x612125c12b0425 0x4341a7418580f6 0xa441498354821b))) (q (q (w 0x94e1078282849b 0x3409b818d0745 0x80403280a30216 0xa92006c0d1014a) (w 0x2201dc2a30076 0xf41f580658182 0x4a403740a381f2 0x1be07c803d0146)) (q (w 0x28e0fb81f901c1 0x6d4037c0ef00de 0x101c09e80e0814b 0x1bc077c199029a) (w 0xf2085c0a50252 0xf608580030182 0x6e40a681550401 0xbfa085c0a500de)))))) (q (q (q (q (q (w 0xbbc184818f046e 0x57416281fd05da 0x6408182010706 0x48c1c282cf083a) (w 0xda4085811d0256 0x59c1c380a900a6 0xf40bd800902ea 0x1bc0b780a50372)) (q (w 0x72c0e680e0807b 0x1bc01e81b6814b 0xa400681fc807b 0x342006c0d1019a) (w 0x6ac04180a9008a 0x4a4202406f807a 0xe0414b800c8153 0x20c03780a90452))) (q (q (w 0xf40d481ab0372 0x77a037c0a506ea 0x6a4037812301de 0x6bc037c03d0356) (w 0x2a407c80648153 0x19601e808503ca 0x6b40a6815503fd 0x19601e81e700ca)) (q (w 0x6b40a98033002d 0xf403281df03c6 0xa5c0e4800c802f 0x284006c3750702) (w 0x20c0d783ef0132 0x5c01e806f0252 0x25c16b800c8067 0x20c01980f90012)))) (q (q (q (w 0x5c01e806f0252 0x27c0508008801b 0xce0b881dc802f 0x6f40f58439019d) (w 0x8040ff808f0376 0x7a4199403d81a2 0x196065843703b2 0x3340d1843502e5)) (q (w 0x124026816900ca 0x80401e81eb037a 0xaec20f403d83fe 0x53c08782d880cb) (w 0xc0c196406f8256 0x5d40d8408583f2 0x10a414040a98396 0x65407040ef857e))) (q (q (w 0xf741a8813b0222 0x40e0be81b1036e 0xafa06fc0df07ad 0x9741f6410b852a) (w 0x8c06a4111840e 0xd12011c05f00ba 0x81408d405d83f6 0x2ee00380ba80bf)) (q (w 0x1d206ac00706d5 0x88c05c4075813e 0x46e028837a8173 0x7cc014801100d5) (w 0xb54143843107a2 0x514218401183fa 0xf9c08c83e88053 0x14003805480d7))))) (q (q (q (q (w 0x48e0df837c80ab 0x102209dc15b0269 0xa541614145800a 0x56e1318358829b) (w 0x576138838b0415 0xeda0b3c0050831 0x3f416e40dd81ba 0xa416a40198032)) (q (w 0x5fc14640298402 0x105415f416984ce 0x5ce04c816682df 0x9a0bac1910739) (w 0xb7a07cc0f901f6 0xcfa08cc119021e 0x74c0d1417f81fa 0xe1a0c6c0cd03fa))) (q (q (w 0xc5c1c3419187e2 0x66603d8232832b 0xe1a0c0c181070d 0xe3c0ff4145828a) (w 0x98c1c341a986fe 0x5de0bb83868357 0xe1a0bcc179070d 0xe5c1c341ad8592)) (q (w 0x6f618282ce835f 0xe1a0e4c30d070d 0x9a41c341cb8622 0x5f60be8386839b) (w 0xe1a0e9c305075d 0xb941c341dd84be 0x60e0c1838683ef 0xae20cbc197070d)))) (q (q (q (w 0xc141894205860a 0x7e00f8386840f 0xe1a01cc039070d 0x86c1c342238786) (w 0x8a611e83868437 0x2e211ec315070d 0x3541c340b9860a 0xc6018838681ab)) (q (w 0xe1a06cc30501b1 0x9ac1c3407980f2 0x36e06d838684b3 0xe1a104c3050411) (w 0xc141b041038206 0x37e18280de84b7 0xe1a0b4c169070d 0xc140b3415d82ba))) (q (q (w 0x5ce182817282cf 0xe1a0c2c3050309 0xe3c1bf415b82b6 0x31e06980c684bf) (w 0x98e0b1816101c1 0x952133c2c505d9 0x86e12c821b0476 0x68211dc1bf0645)) (q (w 0xfd212ac1a30602 0x1cc114421d843a 0x1ce0c1819100f2 0x7f203cc0830199) (w 0x2840b34183837e 0xbe403580e082cf 0x6460d6812b047a 0x8f613c82bd0659)))))))) (q (q (q (q (q (q (q (w 0x1d4132809f04ed 0x57c116820a80eb 0xac407f821d04ba 0x64c070415f87a6) (w 0x1be095806f0756 0xcba12cc12303f9 0x10da025c04f0096 0x12c0a580c9005a)) (q (w 0x10cc034818907be 0x39c09181a50342 0x78a025c25906fa 0xaac085404f83f2) (w 0x2a404280e080d3 0x14040809903a6 0x79409380a48103 0x2412480bf00b6))) (q (q (w 0x7f202dc31f0102 0x50c115408184be 0xde41bf81a903b6 0x2dc05f80ad04be) (w 0x6e4187408586f6 0xdfc03b80710362 0x26605b8379017e 0x4cc084800f0455)) (q (w 0x76c04081a902da 0xde41bf80cd03b2 0x7041fc400f84be 0xac197833301ca) (w 0x7bc066822b011e 0x5c40ec803303e2 0x2fc1bf80ad00c6 0xdf41c180b706f2)))) (q (q (q (w 0x1c40a2402b8132 0xcc14383808067 0xac04c837d015a 0x2040ce81d88057) (w 0x20612f837f019a 0x2b4042839d06fa 0xac05f807700e2 0x34098402b816e)) (q (w 0x60c096825e80e3 0x1de1be81cd0056 0xa941558273057d 0x73403b802b0062) (w 0x65417a81e48063 0xaa40188005035e 0x8cc003802b039a 0xc60e6802b000e))) (q (q (w 0x1de14182430585 0xdd404480d106e2 0x4b41bc40858702 0xac03482a48113) (w 0x85a04cc38100f6 0xfbc015809904ee 0x1ee03d8005000e 0x1c204cc05105a9)) (q (w 0x3a038c00702f6 0x1ec0f0400f87fa 0x47408940a98056 0xac13b807503ca) (w 0x1a41d440758282 0xfec04180750702 0xdec1a5823280d3 0x1a6015800700d2))))) (q (q (q (q (w 0xf341be805b06e9 0xd2c1bd83810132 0x99405480310656 0x2a202dc02b00d2) (w 0x3cc1d840758146 0x11c1bd804506d2 0x1d4049809901a2 0xdf404982850272)) (q (w 0xe0412b805b00e2 0x1ec015806904ca 0x16e1628384808f 0x93c10782450581) (w 0xcd41a4824d01d6 0x2d4026807701ea 0x41c1fd80cd01a2 0x5c403181a3034e))) (q (q (w 0x24c018804706fe 0xfc052404d8702 0x34c01280a702aa 0x15c028813b026a) (w 0x25c003800506f6 0x961ce8026800f 0x14409d8041018d 0x9841bd80070416)) (q (w 0x3c03f807d004a 0x214026837d012e 0x11c0158063000a 0x3a003c07b0062) (w 0x9940158063025a 0x1e0238031000e 0x234114400f8012 0xa3c0d5816e804b)))) (q (q (q (w 0x2840db4031803e 0x65c070403f82fa 0xb2c1bd816102c6 0x90411680510046) (w 0x86c1cf8369045e 0x83410a8321056e 0x17c04d829f051a 0x2b405e83db06ea)) (q (w 0xdf400f815b0062 0x860d58021007e 0xdec0c9826301a9 0x89c0d9836907f6) (w 0x2415480830072 0x6ac010808d004a 0x27c0b44021800e 0x7fc0ea81468047))) (q (q (w 0x432018c0cf004b 0x804128818f026e 0x534192832703fa 0x7a421b83328073) (w 0x62c1be403f86fe 0x11e0ba83f28083 0x93c12382350581 0x15e0008094809b)) (q (w 0x7a40f5810500b1 0x1660c184330732 0x5440a9811701d1 0x1a61e3820a80c7) (w 0xb6016802f05dd 0xdea038c0c10249 0x1dc06840758756 0x6600c837a80ef)))))) (q (q (q (q (q (w 0xdea03dc21306f5 0x6441bd406f80de 0x1fe125837a80fb 0x124067802f07fd) (w 0x9141288101013a 0x94c15f82c30122 0x36410f402f841e 0x9cc01783828093)) (q (w 0x23603183f2805f 0x23204ac14f06f5 0x20c02280fb008e 0x3b2023c0cd019e) (w 0xd1c17383190476 0xcd4000835f06aa 0xe72000c1590026 0x11c1bd40138106))) (q (q (w 0xbd41a1408d8192 0x2660d6839a812f 0x1441bd80970091 0xc41bd4097808a) (w 0x25c0af808502e6 0xaec1f282a70012 0x1c1bf80ad07fa 0x3ec03c8204812f)) (q (w 0x1c04b80c906f6 0xf8418d830680f3 0xd6c0b982c706f6 0x57c1ea80f5010a) (w 0xf9412b80090016 0x2cc1fe812d0576 0xbac16880ad016a 0x740044085800e)))) (q (q (q (w 0xdec07d8205006a 0x1e40aa80850192 0xc2a00ec37f000e 0x2c1ea835b058e) (w 0xaec1f282570012 0xbac05683fd025a 0x3c41b44035800e 0xd5c16f80c30642)) (q (w 0xf9400480fd042a 0xe3c1c080830576 0xeb414381a306f6 0xf40aa80350192) (w 0x1c020837d0246 0x761bf801d05a2 0x55c01c8435023d 0x324018809102b2))) (q (q (w 0xd614a805100ee 0xe0201ec1dd01b5 0x57401e8035806a 0xdec0d682d105ee) (w 0xf61bf801d0132 0xe041be81230051 0xf40d680730053 0x6fc0c6401d803a)) (q (w 0xe1400083a6807b 0xc402680b50166 0x14404683fb0536 0x1241bd837f05a2) (w 0x952000c01d037a 0xccc19e84350192 0x7ac0f4808f020a 0x10cc0c1818d07f2))))) (q (q (q (q (w 0xdfc1be81230082 0x36a000c2d10002 0xadc19882b3043a 0x8c1588009018a) (w 0x72c00940238356 0xaac05682a501de 0xe0414a82bf008e 0x4e07d839b0046)) (q (w 0x8e028822b06f1 0xaec0fb80c50011 0xac401180318356 0x4c1bd80350356) (w 0xdfc000801d05a2 0x8e049803c8027 0x2b410a80310101 0x6340418229051a))) (q (q (w 0xc61be81bf0356 0xc41c0802306f9 0x74009800106fe 0x9421a83de8003) (w 0x59c0134013819e 0x8e0178380803b 0x2d405981c300ad 0xfec02880c90026)) (q (w 0x9c005801d06f6 0xfa00ec27d0336 0x7ac0728321016a 0x60c0c683f900b2) (w 0x12c1be81230082 0x41c18023003a 0x6ac044401d86fe 0xbe07c81b4804b)))) (q (q (q (w 0x714009837b0246 0x80c13783250372 0xa9412b827f0432 0x8e404180cb0122) (w 0x53408580ef0556 0x2c40128381052a 0x4e00e80ad06fe 0x9601780f900c5)) (q (w 0x3e40128177036d 0xbe143837c804b 0x20c02280250235 0x4c00e80cd019e) (w 0xbc411e8068804b 0xe7c0f3803b045a 0xcc0c182cb0662 0x1cc1148223078e))) (q (q (w 0xe02018c1ab06fa 0x74018802f805e 0x401280cd0106 0x14c1bd40018026) (w 0x7607f84248027 0x8441da833106c9 0x9741fb4025841a 0xc614f82890516)) (q (w 0xdea019c12b06f5 0x54c1bd403581fa 0xf6094837a8077 0xdea01fc16306f5) (w 0xfa41bd4041840e 0x11e1a6837a808b 0xdea024c11506f5 0x100c1bd404b8766))))))) (q (q (q (q (q (q (w 0x15e0eb837a80a7 0x2ea02cc1c706f5 0x341bd40638282 0x1a6035837a801b) (w 0xdea035c17f06f5 0x16c1c1407383da 0x1de0e8800080b7 0x34000812300fd)) (q (w 0x7cc17f40798002 0x60c0fa82ef046e 0xe1402d82b504ce 0x1fe1be838306f2) (w 0xaec096823f04e9 0x2f40fd806500ba 0x1e403f805d8002 0x48c03d4065823a))) (q (q (w 0x8ca032c00100ca 0x64c0f28041030a 0x5e400040418002 0x1ee093800080f3) (w 0x203fc12f0001 0x6bc00040338066 0x21606080008103 0x2044c0bd0001)) (q (w 0x784000408d83be 0xf601e80008123 0x204bc17b0001 0xc7c000409983f2) (w 0x2760c080008137 0x203ac0750001 0x12c000409f87c6 0x14e02980008097)))) (q (q (q (w 0x2031c0630001 0x1dc008400d801a 0x1de08180008023 0x2051c25b0001) (w 0x1ac00040a581be 0x29e0c9800080d7 0x2039c0730001 0x924000407d80fa)) (q (w 0x1be03780008153 0x2027c04f0001 0x1c400040218042 0x19401080288003) (w 0x2640254065801a 0x43c070404b81c2 0x29c03a80950076 0x1cc02b820880e3))) (q (q (w 0x1d60de803d00ca 0x24604881e704b1 0xcc0cc803300e9 0x8ca03ac091007a) (w 0x1d404080190396 0x24401e803300ca 0x11401f8054807b 0x29c03780650096)) (q (w 0x10201fc03d0146 0x13a01fc03f007a 0xdc20d4041807a 0x1a408c801b0012) (w 0x1f402080e1008a 0x1c40488079013a 0xde032803d007e 0xac0398057005d))))) (q (q (q (q (w 0xdc0de80ad00ca 0x124061402f8066 0x7e00f815b00b2 0xe041be81bf0021) (w 0xac1bc8073003e 0xbc03280370112 0x21401580088023 0x4640b2401f806e)) (q (w 0x1ac01b8053014a 0x4401a803b0036 0x22017c01f00ca 0x19401580850032) (w 0x2601781bd006e 0x2ac1b68371064d 0xcb415d806d01ae 0x4fc07b808d0392))) (q (q (w 0x73c1718339027a 0x37408c82df01c2 0xec009801b002a 0x1401a8019008e) (w 0x240088037003e 0x44c002c00d00ca 0x1c0514009823a 0x6ec0d040078012)) (q (w 0x324002400982d6 0x12003c007015a 0x241f0400d80a2 0x52c0a4812101ea) (w 0x14068808f0116 0x4601280048013 0xa2c171828f064d 0x38c0cf801105be)))) (q (q (q (w 0x33c05680830012 0xe1406880930702 0x261be8007001a 0x36118807f05f5) (w 0x2b41ba83c50061 0x21c04980c90702 0x2400280d10106 0xdf40028051000e)) (q (w 0x26c194800c800f 0xf4c05c801c8013 0x25c05480ff0142 0x4e02e809e801b) (w 0x3400b831d001d 0xaba004c0090702 0x144057810b0536 0x4c1bc80050012))) (q (q (w 0x17c0304009800e 0x10c0c38221044a 0x4c08883c50416 0x1ec02740038006) (w 0x9c0aa80ad0006 0x14409a80c90276 0xe0048005000e 0xe00180090045)) (q (w 0x6f400882db0515 0x32405680d10106 0xe4c0004009800a 0xe40dc8209036a) (w 0xb44004838104e6 0x18c06880830336 0x600280c9015a 0xe840e282990749)))))) (q (q (w 0xb4005832f0666 0xa6c000805b004e 0x3240ab815900ce 0xe1409a804d01a2) (w 0xc002800700a2 0x1da001c0210003 0xfec0678083015a 0x140288001000a)) (w 0x400180288003 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2559808 : (runProg 5 (evenMask 217) (s2559808,get4 s2559808 0) p2559808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h32 h55 h56 h59 h61 h79 h95 h96 h97 h103 h109 h112 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u39 := (R (R (R Z4110 u56 56) u103 103) u120 120)
  have u48 := (R (R (R Z4137 u56 56) u112 112) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u60 := (R (R (R Z4163 u56 56) u120 120) u124 124)
  have u16 := (R u48 (R u32 (R u15 Z787 15) 32) 48)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have good : Claims4 f s2559808 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z510 u66 66),(R (R (R Z2193 u47 47) u59 59) u171 171),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R Z966 u81 81),(R u126 Z2787 126),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1280,(R (R Z4120 u56 56) u120 120),Z1280,Z1280⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1836 98),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z558,Z2258,Z558,Z558⟩,⟨Z1039,(R (R Z3015 u114 114) u124 124),Z1039,Z1039⟩,(R (R (R Z1363 u31 31) u59 59) u155 155)⟩,⟨⟨Z288,(R u98 Z1938 98),Z288,Z288⟩,⟨(R u109 Z664 109),(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1129,Z3495,Z1129,Z1129⟩,(R u60 Z1403 60)⟩,⟨⟨Z405,(R u109 Z2097 109),Z405,Z405⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2646 u119 119) u123 123),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1211,Z3817,Z1211,Z1211⟩,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1739 98),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u15 Z519 15),(R (R Z2219 u111 111) u123 123),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u18 Z981 18),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u18 Z981 18),(R u18 Z981 18)⟩,(R u18 Z1293 18)⟩,⟨⟨(R u1 Z205 1),(R u39 Z1855 39),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z615,(R (R (R u109 Z2328 109) u111 111) u125 125),Z615,Z615⟩,⟨Z1063,(R u128 (R u126 Z3217 126) 128),Z1063,Z1063⟩,Z1370⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨Z719,Z2525,Z719,Z719⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z3505,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩,(R u60 (R u32 Z1413 32) 60)⟩,⟨⟨(R u1 Z420 1),(R u109 Z2109 109),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z936,(R (R (R Z2699 u114 114) u120 120) u124 124),Z936,Z936⟩,⟨Z1236,(R (R Z3914 u56 56) u120 120),Z1236,Z1236⟩,(R u32 Z1501 32)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1780,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u15 Z530 15),(R u48 Z2224 48),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u82 Z998 82),Z2958,(R u82 Z998 82),(R u82 Z998 82)⟩,(R u82 Z1316 82)⟩,⟨⟨(R u65 Z227 65),(R u109 Z1898 109),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u15 Z621 15),(R (R Z2354 u45 45) u62 62),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1072 u81 81),Z3318,(R Z1072 u81 81),(R Z1072 u81 81)⟩,(R (R Z1390 u95 95) u123 123)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u48 (R u39 Z2016 39) 48),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z2594,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3632,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,Z1447⟩,⟨⟨(R u65 Z443 65),(R u98 Z2145 98),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z949,Z2732,Z949,Z949⟩,⟨Z1248,Z3929,Z1248,Z1248⟩,Z1508⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u34 Z1800 34),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z546,(R u60 (R u48 Z2235 48) 60),Z546,Z546⟩,⟨(R u82 Z1009 82),(R u60 Z2968 60),(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R u82 Z1325 82)⟩,⟨⟨(R u65 Z237 65),(R u34 Z1916 34),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z652,(R u109 Z2364 109),Z652,Z652⟩,⟨(R u82 Z1103 82),Z3328,(R u82 Z1103 82),(R u82 Z1103 82)⟩,Z1394⟩,⟨⟨Z400,Z2067,Z400,Z400⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2636,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u32 Z1187 32),Z3756,(R u32 Z1187 32),(R u32 Z1187 32)⟩,(R (R (R Z1470 u31 31) u61 61) u157 157)⟩,⟨⟨(R u65 Z450 65),(R u98 Z2157 98),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z960,(R (R Z2748 u119 119) u125 125),Z960,Z960⟩,⟨Z1268,(R (R Z3957 u56 56) u120 120),Z1268,Z1268⟩,(R u126 Z1535 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z512,(R (R (R Z2195 u47 47) u59 59) u171 171),Z512,Z512⟩,⟨Z970,(R u126 Z2788 126),Z970,Z970⟩,⟨(R Z1282 u81 81),(R (R Z4154 u56 56) u120 120),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨Z172,(R u98 Z1839 98),Z172,Z172⟩,⟨(R (R Z588 u16 16) u140 140),(R (R (R u109 Z2323 109) u111 111) u125 125),(R (R Z588 u16 16) u140 140),(R (R Z588 u16 16) u140 140)⟩,⟨Z1051,(R (R (R u60 (R Z3093 u59 59) 60) u64 64) u188 188),Z1051,Z1051⟩,(R (R (R Z1364 u31 31) u59 59) u155 155)⟩,⟨⟨(R Z298 u66 66),(R u39 Z1965 39),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z665 u79 79),(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),(R Z665 u79 79),(R Z665 u79 79)⟩,⟨Z1132,Z3496,Z1132,Z1132⟩,(R u32 Z1406 32)⟩,⟨⟨Z406,(R u109 Z2102 109),Z406,Z406⟩,⟨Z917,Z2647,Z917,Z917⟩,⟨Z1214,Z3854,Z1214,Z1214⟩,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨⟨Z88,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z88,Z88⟩,⟨(R u15 Z524 15),(R (R Z2221 u111 111) u123 123),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u18 Z982 18),(R (R (R Z2938 u59 59) u61 61) u185 185),(R u18 Z982 18),(R u18 Z982 18)⟩,(R u18 Z1299 18)⟩,⟨⟨(R u1 Z206 1),(R u39 Z1868 39),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z617,Z2329,Z617,Z617⟩,⟨Z1064,(R u128 (R u126 Z3219 126) 128),Z1064,Z1064⟩,Z1375⟩,⟨⟨(R u39 Z316 39),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u15 Z735 15),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z3546,(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩,Z1423⟩,⟨⟨(R u1 Z423 1),(R Z2114 u97 97),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z940 u17 17),Z2700,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1239,Z3918,Z1239,Z1239⟩,(R u32 Z1502 32)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1781,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u15 Z531 15),(R u48 Z2228 48),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u82 Z999 82),(R (R Z2959 u123 123) u125 125),(R u82 Z999 82),(R u82 Z999 82)⟩,(R u82 Z1319 82)⟩,⟨⟨(R u65 Z231 65),(R (R Z1901 u97 97) u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u15 Z630 15),(R u126 (R u109 Z2361 109) 126),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u18 Z1077 18),Z3319,(R u18 Z1077 18),(R u18 Z1077 18)⟩,(R Z1391 u123 123)⟩,⟨⟨Z332,(R u48 (R u39 Z2020 39) 48),Z332,Z332⟩,⟨Z814,Z2610,Z814,Z814⟩,⟨(R (R Z1181 u95 95) u119 119),Z3635,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,Z1453⟩,⟨⟨(R u65 Z446 65),(R u98 Z2148 98),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z950,Z2736,Z950,Z950⟩,⟨(R Z1260 u17 17),Z3935,(R Z1260 u17 17),(R Z1260 u17 17)⟩,(R u32 Z1512 32)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1826 98),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z547,(R u60 (R u48 Z2240 48) 60),Z547,Z547⟩,⟨(R u82 Z1011 82),(R u60 Z2969 60),(R u82 Z1011 82),(R u82 Z1011 82)⟩,Z1341⟩,⟨⟨(R u65 Z238 65),(R u98 Z1932 98),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u109 Z653 109),(R u126 (R u109 Z2365 109) 126),(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R u82 Z1107 82),Z3424,(R u82 Z1107 82),(R u82 Z1107 82)⟩,(R u32 Z1395 32)⟩,⟨⟨Z401,Z2080,Z401,Z401⟩,⟨(R u82 Z906 82),(R (R Z2641 u119 119) u123 123),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u32 Z1190 32),Z3774,(R u32 Z1190 32),(R u32 Z1190 32)⟩,(R (R (R Z1471 u31 31) u61 61) u157 157)⟩,⟨⟨(R u65 Z452 65),(R u98 Z2161 98),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z961,(R (R Z2750 u119 119) u125 125),Z961,Z961⟩,⟨Z1273,(R (R Z4030 u56 56) u120 120),Z1273,Z1273⟩,(R u126 Z1536 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1735 98),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z513 15),(R (R (R Z2196 u47 47) u59 59) u171 171),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u18 Z971 18),Z2912,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R Z1285 u81 81),(R (R Z4158 u56 56) u120 120),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨Z185,(R u98 Z1840 98),Z185,Z185⟩,⟨(R (R Z590 u16 16) u140 140),(R (R (R u109 Z2325 109) u111 111) u125 125),(R (R Z590 u16 16) u140 140),(R (R Z590 u16 16) u140 140)⟩,⟨Z1057,(R (R (R u60 (R Z3094 u59 59) 60) u64 64) u188 188),Z1057,Z1057⟩,(R (R (R Z1366 u31 31) u59 59) u155 155)⟩,⟨⟨Z300,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z300,Z300⟩,⟨Z671,Z2499,Z671,Z671⟩,⟨Z1135,Z3498,Z1135,Z1135⟩,(R u60 (R u32 Z1407 32) 60)⟩,⟨⟨(R u1 Z411 1),(R u109 Z2103 109),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z926,(R u60 Z2656 60),Z926,Z926⟩,⟨(R (R Z1234 u96 96) u120 120),Z3866,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1746,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u15 Z525 15),(R (R Z2222 u111 111) u123 123),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u18 Z983 18),Z2947,(R u18 Z983 18),(R u18 Z983 18)⟩,(R u18 Z1305 18)⟩,⟨⟨(R u1 Z211 1),(R u109 Z1886 109),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z618,(R u48 Z2342 48),Z618,Z618⟩,⟨Z1065,(R u126 (R Z3228 u125 125) 126),Z1065,Z1065⟩,Z1381⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z2011,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3560,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,Z1428⟩,⟨⟨(R u65 Z437 65),Z2117,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z941 u17 17),(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1242,Z3923,Z1242,Z1242⟩,(R u32 Z1503 32)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1792,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z536,(R u60 (R u48 Z2229 48) 60),Z536,Z536⟩,⟨(R u82 Z1000 82),(R (R Z2960 u123 123) u125 125),(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R u82 Z1322 82)⟩,⟨⟨(R u65 Z232 65),(R u34 Z1910 34),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u15 Z632 15),(R u109 Z2362 109),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u18 Z1081 18),Z3325,(R u18 Z1081 18),(R u18 Z1081 18)⟩,(R (R Z1392 u95 95) u123 123)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R (R Z2058 u103 103) u112 112) u120 120),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R (R (R Z2616 u55 55) u59 59) u179 179),(R (R (R Z826 u79 79) u96 96) u112 112),(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨Z1182,Z3641,Z1182,Z1182⟩,Z1455⟩,⟨⟨(R u65 Z447 65),(R u98 Z2151 98),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z951,Z2745,Z951,Z951⟩,⟨Z1262,(R (R Z3936 u56 56) u120 120),Z1262,Z1262⟩,(R u32 Z1514 32)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1827 98),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z548,(R u60 (R u48 Z2242 48) 60),Z548,Z548⟩,⟨Z1023,(R u126 Z2997 126),Z1023,Z1023⟩,Z1344⟩,⟨⟨(R u65 Z239 65),(R u98 Z1936 98),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u109 Z654 109),(R u126 Z2374 126),(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R u82 Z1113 82),Z3488,(R u82 Z1113 82),(R u82 Z1113 82)⟩,(R u32 Z1399 32)⟩,⟨⟨Z402,(R u109 Z2091 109),Z402,Z402⟩,⟨(R u82 Z907 82),(R (R Z2642 u119 119) u123 123),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u32 Z1196 32),Z3794,(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R (R (R Z1473 u31 31) u61 61) u157 157)⟩,⟨⟨Z455,Z2170,Z455,Z455⟩,⟨Z962,(R (R Z2752 u119 119) u125 125),Z962,Z962⟩,⟨Z1274,(R (R Z4046 u56 56) u120 120),Z1274,Z1274⟩,(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1736 98),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z518 15),(R (R Z2217 u111 111) u123 123),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u18 Z972 18),(R (R (R Z2933 u59 59) u61 61) u185 185),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z1286 u81 81),(R (R Z4162 u56 56) u120 120),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨Z194,Z1852,Z194,Z194⟩,⟨Z612,(R (R (R u109 Z2326 109) u111 111) u125 125),Z612,Z612⟩,⟨Z1058,(R (R (R u60 (R Z3096 u59 59) 60) u64 64) u188 188),Z1058,Z1058⟩,(R (R (R Z1367 u31 31) u59 59) u155 155)⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨Z704,(R (R (R Z2511 u17 17) u33 33) u50 50),Z704,Z704⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z3500,(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩,(R u60 (R u32 Z1412 32) 60)⟩,⟨⟨(R u1 Z417 1),Z2106,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z935,(R (R Z2670 u50 50) u56 56),Z935,Z935⟩,⟨Z1235,Z3868,Z1235,Z1235⟩,Z1500⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u39 Z1763 39),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u15 Z529 15),Z2223,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u82 Z997 82),Z2948,(R u82 Z997 82),(R u82 Z997 82)⟩,(R u18 Z1306 18)⟩,⟨⟨(R u1 Z212 1),(R u109 Z1887 109),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u15 Z620 15),(R u48 Z2344 48),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1069,Z3317,Z1069,Z1069⟩,(R (R Z1389 u95 95) u123 123)⟩,⟨⟨(R u39 Z319 39),(R u48 (R u39 Z2013 39) 48),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1179 u95 95) u119 119),Z3613,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,(R (R Z1442 u96 96) u124 124)⟩,⟨⟨(R u65 Z440 65),(R u34 Z2134 34),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z948,(R (R (R Z2726 u55 55) u61 61) u181 181),Z948,Z948⟩,⟨Z1247,Z3924,Z1247,Z1247⟩,Z1506⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1795 u97 97) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z541,(R u60 Z2233 60),Z541,Z541⟩,⟨(R u82 Z1007 82),(R (R Z2964 u123 123) u125 125),(R u82 Z1007 82),(R u82 Z1007 82)⟩,(R u82 Z1323 82)⟩,⟨⟨(R u65 Z233 65),(R u34 Z1911 34),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u109 Z651 109),(R u126 (R u109 Z2363 109) 126),(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R u18 Z1087 18),Z3327,(R u18 Z1087 18),(R u18 Z1087 18)⟩,(R (R Z1393 u95 95) u123 123)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z2064,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R (R (R Z2620 u55 55) u59 59) u179 179),(R (R (R Z827 u79 79) u96 96) u112 112),(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R u32 Z1184 32),Z3745,(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z1464⟩,⟨⟨(R u65 Z449 65),(R u98 Z2154 98),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z952,(R (R Z2747 u119 119) u125 125),Z952,Z952⟩,⟨Z1265,Z3937,Z1265,Z1265⟩,(R u126 Z1533 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1828 98),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z554,Z2253,Z554,Z554⟩,⟨Z1038,(R u126 Z2998 126),Z1038,Z1038⟩,Z1349⟩,⟨⟨Z287,(R u98 Z1937 98),Z287,Z287⟩,⟨(R u109 Z663 109),(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u82 Z1115 82),Z3489,(R u82 Z1115 82),(R u82 Z1115 82)⟩,(R u60 (R u32 Z1401 32) 60)⟩,⟨⟨Z403,Z2093,Z403,Z403⟩,⟨(R u82 Z910 82),(R (R Z2645 u119 119) u123 123),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1205 u56 56),Z3800,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R (R Z1495 u95 95) u125 125)⟩,⟨⟨Z486,(R (R (R Z2191 u47 47) u59 59) u171 171),Z486,Z486⟩,⟨Z963,(R (R (R Z2779 u50 50) u56 56) u62 62),Z963,Z963⟩,⟨Z1277,(R (R Z4061 u56 56) u120 120),Z1277,Z1277⟩,(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2559808 ok2559808)
