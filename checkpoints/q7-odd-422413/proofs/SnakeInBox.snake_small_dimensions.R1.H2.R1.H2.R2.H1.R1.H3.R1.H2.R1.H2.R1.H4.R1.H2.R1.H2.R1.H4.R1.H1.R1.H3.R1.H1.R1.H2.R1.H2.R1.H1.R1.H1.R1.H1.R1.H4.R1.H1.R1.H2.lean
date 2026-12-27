import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2076580 : Store4 := (node (node (node (node (node (lf 548871) (lf 31339772796967) (lf 128108608413863) (lf 10200793112)) (node (lf 10182981059645553156114) (lf 35738222026781) (lf 1666395641519685682) (lf 548899)) (node (lf 157232243359766) (lf 1035937878814244998) (lf 3178761) (lf 12885606464)) (node (lf 129204361732267) (lf 48934106603545) (lf 3342667) (lf 133056342933606))) (node (node (lf 581639) (lf 66524279136309) (lf 9150634525732254580904) (lf 133051108442136)) (node (lf 83573018345606) (lf 106115557073053) (lf 112434676557187076642734132) (lf 16643981347)) (node (lf 1466531) (lf 893005) (lf 3178789) (lf 827459)) (node (lf 11879686315) (lf 1558296054712647706) (lf 3318163) (lf 11879686315))) (node (node (lf 5033517067) (lf 106115288719513) (lf 129758144512170) (lf 15369207836)) (node (lf 972878684850667668) (lf 106115557105825) (lf 1693419987324829752) (lf 133052584837166)) (node (lf 100617059377319) (lf 50033618214931) (lf 3326259) (lf 1876054)) (node (lf 96768768688270) (lf 139103053717661) (lf 3244397) (lf 96768768688270))) (node (node (lf 1812111379) (lf 33539064422427) (lf 9298226494919463764140) (lf 786462)) (node (lf 85772310036618) (lf 1459221260487196738) (lf 139104127525053) (lf 138550679928886)) (node (lf 7046897705) (lf 14832804051) (lf 3375425) (lf 15435874400)) (node (lf 92487031319405306755432466) (lf 860261) (lf 3375481) (lf 92487031319405306755432466)))) (node (node (node (lf 1138823) (lf 1396146674501828630) (lf 127008761233574) (lf 100065759117336)) (node (lf 116558702747794) (lf 68723570860061) (lf 134156727894226) (lf 1335382)) (node (lf 19193389078) (lf 1663051) (lf 3293461) (lf 15369502784)) (node (lf 102816082649227) (lf 66526963769429) (lf 3359063) (lf 136355146301546))) (node (node (lf 10134610055) (lf 31339772715033) (lf 7315742763) (lf 10469269532)) (node (lf 1253401) (lf 1135012671898730668) (lf 139104933028053) (lf 100067235512366)) (node (lf 1417379) (lf 15906611405) (lf 3309861) (lf 15436636262)) (node (lf 12685025453) (lf 53332555817045) (lf 3490145) (lf 12685025453))) (node (node (lf 10403045515) (lf 136901614297241) (lf 68726792233005) (lf 136349911810076)) (node (lf 17044376608779) (lf 106115221553312) (lf 136905574121688) (lf 105565330604086)) (node (lf 127005875314855) (lf 133604958691475) (lf 3506487) (lf 16643981398)) (node (lf 11879702701) (lf 138553297895580) (lf 3211631) (lf 11879702701))) (node (node (lf 5570224147) (lf 1414162721943142426) (lf 201217742258222) (lf 15704342558)) (node (lf 1279072875734867994) (lf 1745097) (lf 139104060407996) (lf 12482953274)) (node (lf 15637749927) (lf 16443449557) (lf 3522881) (lf 16912449632)) (node (lf 133603213598867) (lf 1908965) (lf 3506553) (lf 133603213598867)))) (node (node (node (lf 1204363) (lf 101717107957911) (lf 15638257865) (lf 13087473688)) (node (lf 47832447000599) (lf 68723839311901) (lf 2007157) (lf 1335392)) (node (lf 12886220956) (lf 15772262603) (lf 3391773) (lf 136352327729216)) (node (lf 6862972516324592599178) (lf 136903761928345) (lf 3490135) (lf 138555109113976))) (node (node (lf 13355901063) (lf 66524816023605) (lf 7181459499) (lf 102265050841116)) (node (lf 119307280507029) (lf 175926223011896) (lf 1135041812513980628) (lf 13087653934)) (node (lf 125355869667490) (lf 1663119) (lf 3309867) (lf 16241942642)) (node (lf 1433647) (lf 68725718605853) (lf 3195235) (lf 1433647))) (node (node (lf 13624500363) (lf 136901614182553) (lf 15906726061) (lf 11677319198)) (node (lf 32437673615379) (lf 680003) (lf 2072701) (lf 12214550582)) (node (lf 127005338427527) (lf 6241820755) (lf 3359035) (lf 1876058)) (node (lf 12953460909) (lf 1859683) (lf 3391859) (lf 12953460909))) (node (node (lf 10403094675) (lf 846779546229620890) (lf 15839592624) (lf 11677319203)) (node (lf 121506840682645) (lf 1876181) (lf 3293443) (lf 15369453626)) (node (lf 1044936280432255142) (lf 16443416725) (lf 3227973) (lf 15705350250)) (node (lf 3825639475) (lf 7047274567) (lf 3375485) (lf 3825639475)))) (node (node (node (lf 1597587) (lf 101167352037526) (lf 16712016073) (lf 10201374744)) (node (lf 47830836371463) (lf 139101174472891) (lf 68727597867093) (lf 15436374118)) (node (lf 417827) (lf 630859) (lf 3440927) (lf 737347)) (node (lf 1417261) (lf 51133398278171) (lf 3440987) (lf 1417261))) (node (node (lf 335897) (lf 66524279021593) (lf 130307900334251) (lf 10469687324)) (node (lf 119307817394325) (lf 21475369016) (lf 1693419988130267224) (lf 11677769774)) (node (lf 56628540203047) (lf 1728595) (lf 3522863) (lf 16913031292)) (node (lf 97318524510351) (lf 53332555702301) (lf 3211625) (lf 97318524510351))) (node (node (lf 11745222795) (lf 1116998273120665752) (lf 16980484301) (lf 548894)) (node (lf 50031738740763) (lf 1728707) (lf 1711436585662906428) (lf 126456051843126)) (node (lf 8486285992611741450374) (lf 7852499029) (lf 3506491) (lf 16643981402)) (node (lf 32439284424723) (lf 8634112179769926238370) (lf 3178869) (lf 32439284424723))) (node (node (lf 14161207443) (lf 102816283967642) (lf 1990771) (lf 12482723875)) (node (lf 8117414157133615939732) (lf 1468229558381068294) (lf 3482023) (lf 136351925076026)) (node (lf 58827831894059) (lf 1540279456911376406) (lf 3162439) (lf 16644874360)) (node (lf 7852204085) (lf 6912794663) (lf 3506557) (lf 7852204085))))) (node (node (node (node (lf 155659) (lf 31339772796951) (lf 127558852821190) (lf 10200834072)) (node (lf 86321931657363) (lf 68723839311931) (lf 1666395090623021106) (lf 1335363)) (node (lf 157232243359766) (lf 14564270279) (lf 3293449) (lf 12885639232)) (node (lf 102815948431499) (lf 66526963769431) (lf 3162451) (lf 136354877866086))) (node (node (lf 2617434119) (lf 35737953558569) (lf 1925227) (lf 136349643374616)) (node (lf 100065759912082) (lf 139101174472877) (lf 139104933028083) (lf 16644333688)) (node (lf 1859747) (lf 14832738507) (lf 3195173) (lf 1597541)) (node (lf 12684992683) (lf 1558296054712582170) (lf 3375457) (lf 12684992683))) (node (node (lf 10403029131) (lf 136902151184567) (lf 129758144315562) (lf 126454307012636)) (node (lf 972878685320454294) (lf 106115490054320) (lf 136905641238745) (lf 136351119769646)) (node (lf 96218610196615) (lf 102157552558725185994768402) (lf 3359031) (lf 15435874390)) (node (lf 96768768655502) (lf 139103053652125) (lf 3309933) (lf 96768768655502))) (node (node (lf 3422724115) (lf 1414163272303001642) (lf 876647) (lf 827422)) (node (lf 102264984453258) (lf 1679555) (lf 139104597410012) (lf 105565599039546)) (node (lf 860201) (lf 16443416787) (lf 3408193) (lf 15704342624)) (node (lf 102816619585683) (lf 893029) (lf 3408249) (lf 102816619585683)))) (node (node (node (lf 1204359) (lf 1396146674501730326) (lf 1908841) (lf 102264782405656)) (node (lf 1237015) (lf 68723839311925) (lf 134156727894194) (lf 737315)) (node (lf 157232243359766) (lf 50032947060747) (lf 3375385) (lf 126456722931776)) (node (lf 129205167055019) (lf 53332287332377) (lf 3408215) (lf 138554169589866))) (node (node (lf 11208351879) (lf 66524279136297) (lf 59930565173323) (lf 10940022812)) (node (lf 48932092846103) (lf 1135011022429847708) (lf 9298276040563618513108) (lf 102266258800686)) (node (lf 1417385) (lf 15906480269) (lf 3326245) (lf 15704342595)) (node (lf 11879686285) (lf 53332555817037) (lf 3514795) (lf 11879686285))) (node (node (lf 11476787339) (lf 106115288604825) (lf 13429720636300764741676) (lf 138548935098396)) (node (lf 32437673631771) (lf 1597507) (lf 136905574121656) (lf 12214362166)) (node (lf 127004935774343) (lf 116562394103954) (lf 3522871) (lf 16912449622)) (node (lf 106114751783081) (lf 138553297830044) (lf 3285391) (lf 106114751783081))) (node (node (lf 5570256915) (lf 103916399648939) (lf 15906709681) (lf 16241279006)) (node (lf 88521223397525) (lf 1876169) (lf 3162371) (lf 12482986042)) (node (lf 12416589993) (lf 14564368533) (lf 3547567) (lf 15435874405)) (node (lf 837769598262853778) (lf 1941733) (lf 3539321) (lf 837769598262853778)))) (node (node (node (lf 1335435) (lf 100617327796375) (lf 15638257833) (lf 10201251864)) (node (lf 30238650327059) (lf 95509714816837451367415836) (lf 68727597867123) (lf 1335397)) (node (lf 12886220952) (lf 15772246155) (lf 3490077) (lf 138551351017536)) (node (lf 8633859947400709554314) (lf 136354006204616) (lf 3539287) (lf 8633859947400709554314))) (node (node (lf 13356032135) (lf 35737953443865) (lf 7181262891) (lf 105563585773596)) (node (lf 101715631349911) (lf 175926223011896) (lf 1135043461982748884) (lf 11677646894)) (node (lf 1368103) (lf 1630351) (lf 3326251) (lf 16643981379)) (node (lf 3154468903) (lf 68725987057749) (lf 3342691) (lf 3154468903))) (node (node (lf 112710479093899) (lf 864792845495894168) (lf 139104127639757) (lf 12214255646)) (node (lf 50029859659795) (lf 811075) (lf 68727329235005) (lf 12214599734)) (node (lf 127005875298439) (lf 7852433491) (lf 3391803) (lf 15435874394)) (node (lf 12953460905) (lf 63229100089443) (lf 3424627) (lf 12953460905))) (node (node (lf 12013707411) (lf 103366643826858) (lf 1933488) (lf 11678277678)) (node (lf 121508719763613) (lf 1026937276964864194) (lf 3326211) (lf 126456320278586)) (node (lf 1400875) (lf 48934106587159) (lf 3260741) (lf 16241279077)) (node (lf 3557187605) (lf 7047274535) (lf 3391869) (lf 3557187605)))) (node (node (node (lf 873787397950750854) (lf 100617260679318) (lf 16712016041) (lf 15369175064)) (node (lf 47832447049751) (lf 103916399599773) (lf 68727597867061) (lf 15704342563)) (node (lf 811043) (lf 6241755211) (lf 3473695) (lf 1597530)) (node (lf 4094009387) (lf 51133398212635) (lf 3490139) (lf 4094009387))) (node (node (lf 145138219417606) (lf 94300641405253634983526424) (lf 130307900137643) (lf 10469720092)) (node (lf 119309428007061) (lf 175926223011896) (lf 1693419988130267192) (lf 15369355310)) (node (lf 88858040197222780681601030) (lf 50033618231379) (lf 3162419) (lf 737366)) (node (lf 97318524477583) (lf 68725987057693) (lf 3309929) (lf 97318524477583))) (node (node (lf 11745222791) (lf 1531963) (lf 16980484269) (lf 1597470)) (node (lf 50031738707979) (lf 1859779) (lf 1711436585126035516) (lf 128655075131446)) (node (lf 8486322021408760414342) (lf 6241820693) (lf 3522875) (lf 16912449626)) (node (lf 63225878470707) (lf 8929260084949279064226) (lf 3309941) (lf 63225878470707))) (node (node (lf 12013756563) (lf 1548349) (lf 64329148424243) (lf 12483584058)) (node (lf 8117414157133615939724) (lf 15503794375) (lf 3514795) (lf 138550948364346)) (node (lf 90068884478223274941366282) (lf 1540278906820018198) (lf 3211591) (lf 16912449637)) (node (lf 7852236853) (lf 13208337187768711561254) (lf 3539325) (lf 7852236853))))) (node (node (node (node (lf 548875) (lf 31339772698647) (lf 127558852821158) (lf 10939990040)) (node (lf 117108525703317) (lf 68723570860085) (lf 134706483716307) (lf 1597603)) (node (lf 157232243359766) (lf 15638012103) (lf 3178773) (lf 12885688384)) (node (lf 129205167038635) (lf 53332287348761) (lf 3277139) (lf 138553901154406))) (node (node (lf 4764917767) (lf 35737953558553) (lf 7315742819) (lf 138548666662936)) (node (lf 100065759912070) (lf 139101174472861) (lf 136905641320661) (lf 16912449571)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 3227941) (lf 1876163)) (node (lf 11611234445) (lf 1558295504352788506) (lf 3408225) (lf 11611234445))) (node (node (lf 11476770955) (lf 101717107875993) (lf 129207784521898) (lf 128653330300956)) (node (lf 972878685320454292) (lf 106115490054304) (lf 136905641238713) (lf 138550143057966)) (node (lf 127005338443943) (lf 102158438002440724053245970) (lf 3408183) (lf 15704342614)) (node (lf 96218677297294) (lf 138553297895628) (lf 3342701) (lf 96218677297294))) (node (node (lf 1812127763) (lf 1414163272303001626) (lf 876591) (lf 1875998)) (node (lf 1286173) (lf 1745091) (lf 139104597409980) (lf 12482797626)) (node (lf 11879653543) (lf 14295916693) (lf 3440961) (lf 16241279072)) (node (lf 133603213631667) (lf 958565) (lf 3424633) (lf 133603213631667)))) (node (node (node (lf 1335431) (lf 1396146124410372118) (lf 1621353597059760168) (lf 105563317338136)) (node (lf 30238650343447) (lf 35738221912093) (lf 134156727763122) (lf 1335386)) (node (lf 106113677893785) (lf 58829979607051) (lf 3424537) (lf 128655746220096)) (node (lf 129204361715851) (lf 66526963769369) (lf 3424599) (lf 136355683172466))) (node (node (lf 13355835527) (lf 66524279136281) (lf 59930564976683) (lf 95667980976156)) (node (lf 10330573028832560988180) (lf 1135012671898615964) (lf 1135043461982863588) (lf 105564793733166)) (node (lf 1876137) (lf 1062970472097464460) (lf 3162407) (lf 15705071722)) (node (lf 15906250925) (lf 68725987057755) (lf 3539297) (lf 15906250925))) (node (node (lf 11476885643) (lf 136902151184553) (lf 16980484331) (lf 286750)) (node (lf 50029859676187) (lf 581699) (lf 136905573990584) (lf 13087719478)) (node (lf 100617059360903) (lf 133055068520594) (lf 3211577) (lf 786522)) (node (lf 11879702697) (lf 6510321753) (lf 3482023) (lf 11879702697))) (node (node (lf 5570453523) (lf 103916399648923) (lf 1933544) (lf 16643981342)) (node (lf 103914654638235) (lf 1745101) (lf 3187075) (lf 12483035194)) (node (lf 15637815465) (lf 16443482325) (lf 3178821) (lf 15436914790)) (node (lf 1089971177395601554) (lf 2007269) (lf 3187075) (lf 1089971177395601554)))) (node (node (node (lf 1597579) (lf 101167352135846) (lf 136904835915977) (lf 10201284632)) (node (lf 47830836371475) (lf 106115557187757) (lf 68727329415253) (lf 1876131)) (node (lf 319523) (lf 1053954476615417994) (lf 3359007) (lf 704579)) (node (lf 8633913990596238000266) (lf 119311240331416) (lf 3359067) (lf 8633913990596238000266))) (node (node (lf 891803995751956615) (lf 66524816023593) (lf 13355929156955920744490) (lf 10469531676)) (node (lf 119307817394327) (lf 175926223011896) (lf 2039929) (lf 11677679662)) (node (lf 30239724216359) (lf 13557612686) (lf 3440943) (lf 16644595832)) (node (lf 166029410254886) (lf 53332555767837) (lf 3457383) (lf 166029410254886))) (node (node (lf 112711552966797) (lf 1116998273120780456) (lf 139104127639725) (lf 12482723870)) (node (lf 32437673615371) (lf 1630403) (lf 1711436585663037532) (lf 12214640694)) (node (lf 6715398561535624495238) (lf 5704933397) (lf 3440955) (lf 15704342618)) (node (lf 864788446912544936) (lf 106993846205060452603936802) (lf 3506547) (lf 864788446912544936))) (node (node (lf 10403111059) (lf 103366643826842) (lf 1900720) (lf 12214255651)) (node (lf 6936696433977169445004) (lf 1630279) (lf 3350935) (lf 128655343566906)) (node (lf 32438747504683) (lf 1540279456911474758) (lf 3293509) (lf 16242221170)) (node (lf 7852171315) (lf 57731273252903) (lf 3416479) (lf 7852171315)))) (node (node (node (lf 1105927) (lf 1515577) (lf 15638012073) (lf 126454038577176)) (node (lf 100615582834835) (lf 139100906021037) (lf 112434528969722038816768052) (lf 15704809578)) (node (lf 1368227) (lf 7315497035) (lf 3490079) (lf 786499)) (node (lf 7315234859) (lf 1558296054712647754) (lf 3539291) (lf 7315234859))) (node (node (lf 1138699) (lf 94300641436780481642561560) (lf 129207851638955) (lf 10469769244)) (node (lf 119309428072601) (lf 106115557171377) (lf 1693419988130136120) (lf 126455514972206)) (node (lf 88859811084653856798556166) (lf 63228026200147) (lf 3277107) (lf 786518)) (node (lf 96218744414351) (lf 105181121517887267174711324) (lf 3342697) (lf 96218744414351))) (node (node (lf 95667109314694) (lf 33539064487979) (lf 15906480301) (lf 704542)) (node (lf 102814874558611) (lf 630851) (lf 139104664527069) (lf 133053121708086)) (node (lf 1384489) (lf 7852433429) (lf 3277117) (lf 827488)) (node (lf 92484965266054652776169490) (lf 8929278099347788546210) (lf 3342709) (lf 92484965266054652776169490))) (node (node (lf 14161240211) (lf 35738222026805) (lf 1666395641519816786) (lf 12885426211)) (node (lf 8117414155484147122316) (lf 13490512007) (lf 3547567) (lf 12885450816)) (node (lf 102816082665643) (lf 1777753) (lf 3342663) (lf 16913309820)) (node (lf 7852171285) (lf 128108608643271) (lf 3383707) (lf 7852171285))))) (node (node (node (node (lf 9518817198302440800262) (lf 1396146674501828646) (lf 127558852591782) (lf 95667712540696)) (node (lf 116558434312338) (lf 68723570860077) (lf 134706483716275) (lf 704547)) (node (lf 19193389082) (lf 15638143177) (lf 3277077) (lf 12885729344)) (node (lf 129204227498123) (lf 66526426882073) (lf 3342675) (lf 133056611369066))) (node (node (lf 4765048839) (lf 66524816023607) (lf 7315742795) (lf 10469228572)) (node (lf 100065692762246) (lf 139100905906333) (lf 139104664576213) (lf 16912769148)) (node (lf 1384611) (lf 13758980237) (lf 3260709) (lf 15435874371)) (node (lf 15906218155) (lf 1810525) (lf 3440993) (lf 15906218155))) (node (node (lf 13624254603) (lf 136901614297257) (lf 1941613) (lf 133051376877596)) (node (lf 1269787) (lf 106115489988768) (lf 136904835801273) (lf 102266795671606)) (node (lf 100616656707719) (lf 102158438020455122562727954) (lf 3424567) (lf 16241279062)) (node (lf 106114751783085) (lf 121510263619740) (lf 3162479) (lf 106114751783085))) (node (node (lf 3422740499) (lf 1414163272302936090) (lf 843823) (lf 15435874334)) (node (lf 51131384569883) (lf 1679561) (lf 139104597278908) (lf 13087752250)) (node (lf 12416524455) (lf 14832836821) (lf 3506497) (lf 16643981408)) (node (lf 133602945163411) (lf 1876195) (lf 3449251) (lf 133602945163411)))) (node (node (node (lf 1597575) (lf 101717107957927) (lf 16712016103) (lf 10201096216)) (node (lf 47830836387863) (lf 68723839311917) (lf 133605831098546) (lf 786467)) (node (lf 10805805208) (lf 12175328511995280900106) (lf 3522841) (lf 133053792796736)) (node (lf 129205167022219) (lf 136903762026649) (lf 3473751) (lf 138554706460786))) (node (node (lf 11208417415) (lf 35737953542169) (lf 7181459531) (lf 100066027552796)) (node (lf 88520954929301) (lf 1581121) (lf 1117027414004498644) (lf 11677491246)) (node (lf 1876141) (lf 1663175) (lf 3309863) (lf 16241279043)) (node (lf 15906349229) (lf 53332555816989) (lf 3162467) (lf 15906349229))) (node (node (lf 13624369291) (lf 136902151184537) (lf 15906726093) (lf 1335326)) (node (lf 50031738724379) (lf 614467) (lf 136904768684216) (lf 12214517814)) (node (lf 127005875364007) (lf 5973385299) (lf 3277113) (lf 827482)) (node (lf 12953460911) (lf 193520556802136) (lf 3359091) (lf 12953460911))) (node (node (lf 10134659219) (lf 102816351084699) (lf 15839592624) (lf 16912449566)) (node (lf 121506840682651) (lf 1876173) (lf 3260675) (lf 12483076154)) (node (lf 15637881001) (lf 14832803989) (lf 3195205) (lf 15704342629)) (node (lf 1089973376418857106) (lf 1892455) (lf 3219847) (lf 1089973376418857106)))) (node (node (node (lf 1335443) (lf 101167352135830) (lf 136904835915945) (lf 10201333784)) (node (lf 30238650327047) (lf 106115557187741) (lf 68727329415221) (lf 15435874339)) (node (lf 352291) (lf 1679437) (lf 3408159) (lf 1597526)) (node (lf 8633913991695749628042) (lf 51133398278219) (lf 3391835) (lf 8633913991695749628042))) (node (node (lf 204807) (lf 66524816023577) (lf 130307900334283) (lf 13087506460)) (node (lf 101715631349909) (lf 21475369020) (lf 66528305946681) (lf 11677728814)) (node (lf 30239724199943) (lf 794701) (lf 3457327) (lf 16912449603)) (node (lf 97318524510375) (lf 68725987057741) (lf 3178857) (lf 97318524510375))) (node (node (lf 112161729912970) (lf 1116994424628641944) (lf 130307900154029) (lf 12885426206)) (node (lf 50029859659787) (lf 1663171) (lf 1711436585663037500) (lf 15369420854)) (node (lf 8486322024707362447522) (lf 7852466261) (lf 3473723) (lf 16241279066)) (node (lf 1466419) (lf 133606435250403) (lf 3539315) (lf 1466419))) (node (node (lf 12013723795) (lf 103366643761306) (lf 15839592624) (lf 12215148598)) (node (lf 8117288054694580748428) (lf 56630687883271) (lf 3449251) (lf 133053390143546)) (node (lf 32438747488267) (lf 1540279456911474710) (lf 3342661) (lf 16643981413)) (node (lf 4094107701) (lf 6913024071) (lf 3441021) (lf 4094107701)))) (node (node (node (lf 319495) (lf 35737953558581) (lf 136904835670185) (lf 128653061865496)) (node (lf 100615582834823) (lf 139100906021021) (lf 112434676543674628493180980) (lf 16241680498)) (node (lf 1400995) (lf 761933) (lf 3522847) (lf 1597536)) (node (lf 7315365933) (lf 12765561280206010400794) (lf 3244381) (lf 7315365933))) (node (node (lf 5033385995) (lf 106115288719529) (lf 129758144512202) (lf 10469810204)) (node (lf 828750302635278484) (lf 106115557171361) (lf 13872496542763149099064) (lf 128654538260526)) (node (lf 88859811120682653817520134) (lf 63228026216531) (lf 3309875) (lf 827478)) (node (lf 96768768688294) (lf 105181121531399715324264476) (lf 3457387) (lf 96768768688294))) (node (node (lf 1204243) (lf 33539064487963) (lf 139104127393965) (lf 737310)) (node (lf 102814874558603) (lf 696387) (lf 139104664527037) (lf 136351656640566)) (node (lf 3825541159) (lf 14564368595) (lf 3350935) (lf 1876064)) (node (lf 92487031301390908245950482) (lf 827491) (lf 3252619) (lf 92487031301390908245950482))) (node (node (lf 14161436819) (lf 35738222026797) (lf 1666395641519816754) (lf 12886237248)) (node (lf 8117414157133615890572) (lf 15503777927) (lf 3383707) (lf 13087801408)) (node (lf 96218878664843) (lf 53332287348821) (lf 3162443) (lf 128658296356966)) (node (lf 1499191) (lf 128108608643239) (lf 85772107743256) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15843c9c5fd0a29 0x14d23cbc1050f2b 0x17f42b045358bce 0x1e6e3ca82b68f33) (w 0x1be43cec0d90209 0x1723cfc7590cda 0x13f42b447a18096 0x159a3d1c2b90ad3)) (q (w 0x1e9628e82b909f6 0x17923d3c0c704e9 0x1eae2b287a98bce 0x1ebe15c87ad8976) (w 0x100a3d8c0d90dd9 0x1e4c2f047b387ae 0x179c2d347b58212 0x168a3dcc5e50f6f))) (q (q (w 0x1ef608487bb8f26 0x168a3dfc5fd0bc1 0x17f42a847c18bfa 0x1f0e2f385648aa3) (w 0x85a2dac4f90b69 0x6a3e2c21b02ce 0x1efc2a147c783ce 0xb5c16d843e8f7f)) (q (w 0x1f2e10e82168f93 0x7123e6c4fd0a3d 0x79410b47cf8316 0x27c0a682188fa3) (w 0x1f560f282728fa7 0x19523ebc09b0f39 0x85a3ecc6510316 0x22c10b47db813a)))) (q (q (q (w 0x1f7e06c81068fbb 0x1f8609081e90035 0x148429dc5ed0a75 0x81a3f1c12503be) (w 0x100421047e5844e 0xa0c15947e7860a 0x126c14284d68fd3 0x1e9e13d87a68fd7)) (q (w 0x13923f6c08d0211 0x15823f7c1a3034e 0xad413187f18aa2 0x1fd628c81088fe7) (w 0x10123fbc44d08d9 0x1c2c20787f9829e 0x10fa3fdc6ad0d92 0x1e5408447fd889a))) (q (q (w 0x17d42d24795856e 0xa7c13a47ff8be6 0x1c5c344801a9003 0x201627f85f09007) (w 0x159c403c5ab0b51 0x202e0e982c89013 0x158a406c4f70a8d 0xadc407c5f30bea)) (q (w 0x204e2fe85949023 0x13ec2ac48158b46 0x154e2fa8552902f 0x205c2cd48198a2e) (w 0x1bb414f8768902f 0x1c6c346801a9037 0x1bac06e80df0d1b 0x207e40985f0903b))))) (q (q (q (q (w 0x208635387390035 0x19fe37f867f0035 0x1a46348871f0035 0x19ee373867b0035) (w 0xb1416481a90555 0xb8427a85769047 0x92c09848258a56 0x13e627c8536904f)) (q (w 0xbcc29bc6950035 0x20a62fe85428d2b 0x992415c7ab0979 0x13ec2a4482d83ae) (w 0x20c628e820b105f 0x20ce1f583ed09c5 0x146441ac5e70b19 0x162241cc379106f))) (q (q (w 0x20f62f0883b8bfa 0x83241fc80d0a31 0x29a420c51d105e 0x19dc00d484380ea) (w 0x13f429c46778d9a 0x21160e382c68a73 0x1c0436782270e91 0x21260a7821a908f)) (q (w 0x1b4c36783830dbd 0x213641d85a29097 0x1472427c5f50be5 0x1e642c444fb89f6) (w 0x1c14113876690a3 0x17bc29148538da6 0x4c242ac1250a9a 0x1d0434486b30396)))) (q (q (q (w 0x1a9c41348578352 0x216614a82990efa 0x1a9c36281c70261 0x20e4081485b8efa) (w 0x216c0e586c490bb 0x1d04344813090b7 0x217e2b682e08d13 0x218608f812104e5)) (q (w 0x218e1f583ed09c9 0x4c2413c861104e 0x209c353c77d0d4e 0x119c20648618496) (w 0x49427a852a90cb 0x62402c81c489eb 0x219e02481c48a57 0x9cc03d820f0036))) (q (q (w 0xde2434c17d04ee 0x128c266486b8b12 0xb0c0d0827290db 0xfb4245486f852a) (w 0x21ce14c827490e3 0x21d613a804d04e5 0x1a4243bc809056d 0x6fa43cc6b70312)) (q (w 0x62c221487b8316 0x21fe0e782c290fb 0x122a440c5530a89 0xf5c22048838946) (w 0x221e2fa8596910b 0xf5c24748898b16 0x223641f81009117 0x1322447c40f0f09)))))) (q (q (q (q (q (w 0x103c3a148918946 0x51420984069127 0x151c2f387f4912b 0x14d629a85468feb) (w 0xa8c2a3c1d1058d 0x226616a8300912f 0x1acc44dc8390211 0x53c203489d8ca2)) (q (w 0x22860a781c4913f 0x1e04451c33f0ea5 0xa0c140864a914b 0x1bcc1408642914f) (w 0x191c14086f69153 0x1954295801a9157 0xb6c204452b8cb6 0x69c0df48ad85aa))) (q (q (w 0x422457c1c908e6 0x219c13b48b18f4a 0x1ac400d48678312 0x3343a648b38ce6) (w 0xfb424448b58c7a 0x6240e048b787ce 0x4740ac48b980b2 0xfa41f684ca82b3)) (q (w 0x2740f182169177 0x22fe1838474917b 0x230635983830d85 0x1adc461c4650ec5) (w 0x1da41d8874c918b 0x6bc22148c78c7a 0x5e413348c98346 0x233609582569197)))) (q (q (q (w 0x13fc467c5610571 0x174e2f385d291a3 0x17f42e748d38aaa 0x235e0b7847491ab) (w 0xad246cc16b03a9 0x1512407c4d9101e 0x20142e748db8bea 0x20162a885e08b9f)) (q (w 0x179426c84f70bed 0x17de1f5846089ef 0x13aa29ac535040d 0x1c29088dd8bda) (w 0x102c25d48df824a 0x238e1c684bc91c3 0x9d2472c4930cd9 0x17d42e848e784f6))) (q (q (w 0x23a6223846c8ba3 0xada080c4fb0201 0x89c38648eb8ac2 0x239433748ed8f12) (w 0x13b4275800691cb 0x13fc2a1820889d7 0x13fe0e7847489db 0x23be10587bf0981)) (q (w 0x652478c7f1056d 0xa0c15b48f38342 0x23de40884d891eb 0x23ce0e288f30385) (w 0xad2468c8d10a85 0x23e613a856104f6 0x23cc08e811f0389 0x894113862291e7))))) (q (q (q (q (w 0x1fc63f8826691f7 0xb0a0abc11d02ad 0x23f609581d30556 0x23fe35482270d59) (w 0x1ada480c2250d8d 0x13f42ad490390fe 0x156e22384da89fb 0x238a482c49309b1)) (q (w 0xf9c1ed48e3845a 0x15442f843db8246 0x1340278444920f 0x242e11382b89213) (w 0x702486c44d0881 0x9ec273490f8316 0x113427149118922 0x245611386569227))) (q (q (w 0x245e37f82270e69 0x139a446c88d0411 0x98a48cc3a70922 0x17342df48819102) (w 0x68c0d481c08b7f 0x246e0b281c08b9b 0xb0a48ec1db04c9 0x1044236491f847e)) (q (w 0x1f0e3e182b49243 0x160a491c36d09d1 0x24962b685838bda 0x15fa493c4910979) (w 0x102c260457f8bda 0x24ae14c84e69253 0x1c42496c1330415 0xbec201492f845a)))) (q (q (q (w 0x24ce1b382f29263 0x11b4239816d0841 0x24de18182f2926b 0x96246dc8db0b2d) (w 0x12c426449398256 0x24f61c384bc9277 0x5b4267493f8926 0x1844302801a9283)) (q (w 0x1c46e856c8c0b 0x49c00d456d85c2 0xb140b58256824f 0x79413c48dd858e) (w 0x251614a82769287 0x138a412c8250249 0x13f4132494786d2 0x1cec06786389293))) (q (q (w 0xf661f383d89297 0xf2a43bc877079d 0x86a1e4c3c905da 0x59c09843cb83ca) (w 0x9e410b821b030a 0xdb4244494d83ca 0x13240b784cc929f 0x254e27386c492a3)) (q (w 0x4144aac7bb079d 0x2566047810492af 0x145a4adc1e5091d 0x2064083495d8bea) (w 0x99a4afc28304ca 0x1fd410449619032 0x258e14882b48feb 0x1182415c82b0569))))))) (q (q (q (q (q (q (w 0x124425c44618652 0x259620184890816 0x11d24b3c1d308dd 0x4341624969881e) (w 0x25764ae859692d7 0x25b606c83a30f3a 0x25be1a0833b0ad9 0x4124b8c2370571)) (q (w 0xe1441c49738196 0xe8a41cc959011e 0x246c0e24975875a 0x205640a83ce9237) (w 0x157c2c049778742 0x25e6003830f09e6 0x122a4bdc1e50d55 0x1144098497d83ca))) (q (q (w 0x2606189844492ff 0x63c0f5498387ae 0x19cc1eb8983091e 0x20bc2c849858022) (w 0x1aaa4c3c209105f 0x75c104498984ea 0x20fe41f82089317 0x25fa4c6c44d0d89)) (q (w 0x1edc1e7498f92a2 0x1f344ac458d8b1a 0x15241fc820c8f6f 0x26c2d489918b56) (w 0xf3c1d6898c9327 0xdf444e8993131b 0x129424681d7131e 0x1ad435e86bb0ce6)))) (q (q (q (w 0x1acc328809b0d6e 0x265e41b8108932b 0xcdc4b7899986ee 0x227644e82f785ee) (w 0xf435c86710d5e 0x26c35b86b50d7a 0x265446086b30ca2 0x26164c286a90d6e)) (q (w 0x21724cac3010669 0x63c4a1499b8136 0x267e2098404933b 0x61c09889a18292) (w 0x1aec33983d71306 0x15de2bb82e09307 0x181c04782f71071 0x12944c7837d071e))) (q (q (w 0x1ae433986710d5e 0x1ad435e803d0d76 0x9a217bc6b70ca2 0x136c0ef828702f6) (w 0x16ac2ac85f90fd6 0x1b141d683cf0b52 0x1684298853f089a 0x26404a800709e2)) (q (w 0x111c21186710d5e 0x19c4357889d01b2 0x1adc35e803d0d72 0x1b0c46086b50ca2) (w 0x194435b80d905ee 0x1acc0ff84790d6a 0x26144c1899d0d56 0x14c60b2815885ef))))) (q (q (q (q (w 0xc0417b80490669 0xc4c4c289830d62 0x20e44c8851c85ef 0x75c32880d912b2) (w 0x181c04886b70d7a 0xf5c246898f071e 0x1aec35984a50912 0x1f8435586b50ce6)) (q (w 0x1ac417b84a5091a 0x123c21c82788603 0x168c4c645a98fc2 0x14563ce85150bfa) (w 0x194435b809b1182 0x1aac3f5c6b30d6a 0xf3a2d4c6b10b52 0x22762f985f50b4a))) (q (q (w 0x23044c1c3ad09aa 0x1b1422386b50d6e 0x1ec2468491094e 0x1ac417b801b0b52) (w 0x642180c3010ce6 0x123c22287e1034e 0x85429884748b53 0x12f425c821d0816)) (q (w 0x13542f985f50bc6 0x1b0c46086b5075a 0x129425386c50d6e 0x1aa40f3848d0922) (w 0x111c2d483d70602 0x19cc35882f70036 0x135440f89748603 0x194435b83ad01b2)))) (q (q (q (w 0x1f8436286ab0d6a 0x12242478491094e 0xbdc1808309086e 0x1aaa17bc4470d62) (w 0x18b2180c6510a2a 0xebc3628515853e 0x17f44354531875a 0x254a2d4c5a31326)) (q (w 0xf3c2f9c3ad0a62 0xc040f286a90b52 0x75c35a8651011e 0xd9c35b86070d7a) (w 0x1acc4c7837d071e 0x1aec33984a5091a 0x254e10e882a90d7 0xa5c0a386ad042a))) (q (q (w 0x9ec46480e10262 0x123413982790922 0x19cc4ad81e50872 0x261600580090d76) (w 0x124425389830d89 0x51c12282189307 0x23c303897f131b 0x1aec33983010116)) (q (w 0xc0635a89850ca2 0xf3a2f9c3a70be5 0x25aa2d4c09b0b52 0x17cc2d44985852e) (w 0x1aac4c1848d03ae 0x230418086a90fd6 0x1acc35a86510d6e 0xc0636186bd088e)))))) (q (q (q (q (q (w 0xf3a2f9c0c70209 0xa944b547eb874e 0xbdc43583009323 0x1adc46089828603) (w 0x10dc24484a50d6a 0x267a180c4470602 0x25fa435c1310296 0xc041eb886b0256)) (q (w 0xbde35d867305ee 0x150a180c79d0d55 0x150e10483cf0f82 0x23fc2a147c1811a) (w 0x1474084486b8d52 0x16ac2c8451d8b56 0x25fe0c787e08b23 0x260e2d6856912c5))) (q (q (w 0x13322a5c56b0a95 0x3644a449938492 0x269614482649347 0xb0a3e1c7c30bc9) (w 0x1eec08349a783a6 0x26ae1be83ce9353 0x85410b802f02b1 0xbdc22782f2935b)) (q (w 0x1aaa17bc6bb0d62 0x26c08249af84ee 0x25364a686a89363 0x127c2ba85a10bb5) (w 0x5ac10c49b385c2 0x26de41a8376936b 0xd8c1af8673131d 0x1aec358844f05e6)))) (q (q (q (w 0x26c4a6498f85ee 0x17f42c483770116 0x31c06c85a30d56 0x263c4608977079e) (w 0x19cc32886b7075a 0x113436286b50672 0xbde17b86bb0d66 0x105c2028167099d)) (q (w 0x25360a484048b13 0x15c4170498f882e 0x26e62d183ce8ae3 0x102240ac8150739) (w 0x103c26449bb85fe 0x26fe25184e2937b 0xb824e0c0d90745 0x12cc24445758aea))) (q (q (w 0x271610c86a89387 0x4c24e3c2b70d59 0x11b4239841b0342 0x1ac417983110886) (w 0x272633986bb05ee 0x26be06380d9135d 0x1aaa4e5c2490fa1 0x145606c80cd0a2a)) (q (w 0x1aec17b89c91269 0x27360d084729393 0x166a492c92505c1 0x147c180459b8b56) (w 0x16b4354856b03ca 0x181c04783cf0b52 0x147e0eb837d071e 0x25d24e7c9cd0885))))) (q (q (q (q (w 0x15842fe8595135e 0x7440d486ad0572 0x273c184843d08e6 0x2544266821d0262) (w 0x19cc1d686510a3e 0x122435e82f70d76 0x1acc4e484a5091a 0x1e642ca451f8d6e)) (q (w 0x1ab406783a3056a 0x232415186ab0612 0x18b4098821d053a 0xf0413d8951099a) (w 0x26fc27283a706ce 0x1aec339851f0d8a 0x147e4e484a505ee 0x1ad22cac09b0411))) (q (q (w 0x260c1e7451f8a3e 0xeb42d383ce8bfb 0x147c35d89348f33 0x744098451f85ee) (w 0x26be13d82c29307 0x9d24e4c0c70741 0x102c23749d1852e 0x9ac0d1819093a7)) (q (w 0x275e18882f293ab 0x23fa4ecc40b0971 0x259425e82ff0f8e 0x23043cc85e70bca) (w 0x124424786b10ce6 0x260a2f2c6c30912 0x100c23985e50826 0x129436286b5065e)))) (q (q (q (w 0x14435d8673094e 0xf5c21f8489110a 0x275c35b851f05ee 0xf5c21f86bb0d62) (w 0x11b228fc51f05ee 0x145c08345e5881e 0xe842cbc5970bea 0x1e6606681068ce7)) (q (w 0x1f1e10b802f0429 0x2221edc2db07b5 0x48c1ec407380e6 0x7be09081ee87b3) (w 0x12aa0aac11d02a9 0xb641a544ab87da 0x12be1f684ae8697 0xf72258c3ed0961))) (q (q (w 0x4840f643dd8246 0x64608f819083db 0x64a0cac11f0329 0xb641a64193823e) (w 0x56e08e815a869b 0x12b23f3c3e90fcd 0x4840f544ad87da 0x12ce1f684b283d7)) (q (w 0xc520cbc11f032d 0xfa4210431585ae 0x23fe09089d48843 0x103208bc11702f5) (w 0xf9424f417b87c2 0xc3e167830e881b 0x127224fc3e50941 0x4640f0449d87ca)))))))) (q (q (q (q (q (q (q (w 0x77e08c81de83c3 0x4ea0eec11903b9 0xf8c225413b822a 0xd1e16883468897) (w 0xd121a1c2d10685 0x45409f434585a2 0x4f608a813c827f 0xf5217cc2cd05f1)) (q (w 0xf84432411b8236 0x128604f898c87ab 0x1f8a42cc85910c1 0xb3c4bc41198232) (w 0x14ae327852a8fc7 0x21a2430c2d112dd 0x13c400348658252 0x13ce279800689e3))) (q (q (w 0x492003c4ef000d 0x148c09244ef8a42 0x148e29281248a43 0x492292c5270249) (w 0x15bc17041258a52 0xb862b982e08a4f 0x11a2294c5c908d1 0x17d428844698b8e)) (q (w 0x14362f3850c8a23 0x143a289c5ab0a25 0x17b42d7450f8ad6 0x15be2f685788ad7) (w 0x11a2296c5ed0a59 0x17bc2d844698bda 0x14862f785208ae7 0x148a293c5ef0a4d)))) (q (q (q (w 0x177c2b845238bbe 0x1e2e580068ae3 0xb82292c5cb0a49 0x168428142e18b96) (w 0x14262d085088a07 0x15d2278c5a109e1 0x157c29945758b42 0x15062af85408a67)) (q (w 0x6a279c55f09e5 0x48c00d411d823a 0x47e08f801a8247 0x6a090c1210035) (w 0x1a0c00d41298252 0x15e6349801a8abf 0x6a2d0c64f0035 0x1a7c00d45ab8d32))) (q (q (w 0x16c6315801a8b5f 0x6a2e3c6a30035 0x34098401b8d3a 0x4e0098130801b) (w 0x4c200bc0170261 0xb4c08d41318d0a 0x1c9429b411b87be 0xf6616d83d887bf)) (q (w 0x1f9a1eec3e707b9 0xb6c091453782d2 0x157e165855e8247 0x4c22bcc7230af1) (w 0x196c2d041318e4a 0x16ae39485aa8b43 0x16c22d7c7310b5d 0x1cd42e345b18c6e))))) (q (q (q (q (w 0x6e396801a8b8f 0x9922e4c299104d 0x33c4d245cb8aa6 0x179e3e6879c8bbf) (w 0x4822f6c07f0915 0xd2a2f7c013001a 0x25622f6c4890bda 0xa0415a45f581b2)) (q (w 0x18de23186bc8c57 0x1fd2327c32908e5 0x1340c94683811a 0x12f441e83768d0b) (w 0x1a6604781088d27 0x13022e5c5cb0a2d 0x3344d8469d8f52 0x1a8e31686510d3f))) (q (q (w 0x123a391c361129d 0x1fd23f3c48b06c6 0x6b42fb48278136 0x13ca434c46d08ea) (w 0x253e0848099012a 0x136a4b2c28f09e9 0x1e41a5496f9022 0x260e0d688d892f3)) (q (w 0x41a4c6c4f30b65 0x27562b089a58f26 0x102c15c87ab0981 0x15843f447ab88da) (w 0x5c00688b293b7 0xce424649dd8026 0x1f2e0eb87ca93bf 0x103c236844712dd)))) (q (q (q (w 0x466119811892df 0x26de28c8387136d 0x26ba4f0c29909d1 0x26c45849af843a) (w 0x279622384d493c7 0x23c1d0888906ed 0x1a4a4f3c33f070e 0x87416246938122)) (q (w 0x1aec12689dc93d3 0x27b64ae83a093d7 0xe7423e842b09a9 0x11ec1d0442b909e) (w 0x11ca4f7c4d90bbe 0x214415c49f188a2 0x27ce14f84e690a3 0xdda4dbc08f136d))) (q (q (w 0xac08e49f58122 0x27e60eb87dc93ef 0x12f2349c22d0d25 0x124423e44f789ee) (w 0x27f62ba85ba93f7 0x27fe1c3808f1331 0x12f2500c08f06ed 0x15a42f082b51222)) (q (w 0x170a501c5931076 0x46a502c44b0aea 0xfdc23e498d931a 0x12f2504c375140f) (w 0x25c2505c20908f6 0x283e3c98a0d8ac2 0xb1a508c0cb020d 0x11b2509c1d1052a)))))) (q (q (q (q (q (w 0x15f417c49839306 0x1144237457d89e6 0x285e24884cc942b 0x27be1d880cf13dd) (w 0x286606683b10741 0x10fa50dc4af09c5 0xf5c49a4a1d8646 0x277635d89dc943f)) (q (w 0xa9c4ee841308d9 0x18b41d3845909d2 0x6a44ee4a21875e 0x139423684730826) (w 0x24941a24a2388b2 0xe9c29884e8924b 0x28960b0817a8a63 0x289e1e083c305e5))) (q (q (w 0x33428a862d09d2 0xe72514c6bb0d62 0xce421f8a2b8612 0x251a516c51f07ae) (w 0x201c1e7494786ce 0x28c64a38a1a945f 0x135426c819f0895 0x17062e0844a9467)) (q (w 0x12e426a840b11d1 0x28d619c83a091d3 0x49251bc11b08fd 0xae43564a39851e) (w 0x28f61eb843e9477 0x12e426081f90819 0x9ec15289c6881b 0x28fe0a48218938f)))) (q (q (q (w 0xdd41bc8069068d 0xd1e147882480d3 0x289625c8a250979 0x2892101c20303b9) (w 0x29062f085270b72 0xef62b8859f0779 0xdd2521c28f056d 0x227426c4a458b1a)) (q (w 0xad440483ce948f 0x15d42e18a329493 0x28ce04581088b87 0xc1620483050809) (w 0x422525c7bd079d 0xa0443b4a4d8136 0x29461dd83ce949f 0x4ea529c21d1251))) (q (q (w 0x7b413c413b8a5a 0x295e18387f694ab 0x794354822d0411 0x37c13b4a5983ae) (w 0x100a52ec18f14b7 0x27942364a5f85ea 0x298613d84d893cb 0xa54531c18504ed)) (q (w 0xb9c208886894cb 0x213c3d488e894cf 0x29a608d847c91d3 0x85250dc4591435) (w 0x8743e84a6b83ca 0x31403780888fa3 0x11343d5406f8186 0x29b624884ca8113))))) (q (q (q (q (w 0xb0a537c44d0bc9 0xcc0aa4a718486 0x29d622c84e294e7 0x29ce2028a730805) (w 0x133253bc1ef0435 0x87415c4a7986fa 0x29f6227843e94f7 0x100a53fc41905e5)) (q (w 0xe3c1794a81882a 0xdb449d4a838722 0x133a542c40f137a 0xa742744a87849e) (w 0x1ec0f64a8988aa 0x11d2545c27304ee 0x11444ee8a8d82d6 0x78c10d4a8f88da))) (q (q (w 0x115415384e89523 0x27ee08d89fa9527 0x133a54ac247099d 0x113420d846f02d6) (w 0x2a661ed843e952f 0x21da54dc2a713b9 0x2a4c3164a9d8506 0x29ca54fc3a7075e)) (q (w 0xa0c4b74aa18b12 0x139c54d862c9547 0x139a552c3a7075e 0x11744ee4aa7835e) (w 0xf3c3d185ac9553 0x2ab60f282749557 0x27961d685f113c9 0x133a557c28b0569)))) (q (q (q (w 0x116c2724ab1951e 0x2ad614a82c29567 0x1af24f7c28913dd 0x2ade35f8463081e) (w 0x9401f80650af9 0xddc1ba839d0742 0x2ae60d381908afb 0xc3a55dc7930fd9)) (q (w 0x5622bfc85f0afe 0xbca55ec41b081e 0x93c51d4abf8952 0x12442668a3b843a) (w 0x26f42b989fa9583 0x170a4fdc3ef0a52 0xcdc35786b91582 0xe144fa4ac18846))) (q (q (w 0x133c1248aa093eb 0x41c064894e9587 0x1a8e4b586a28193 0xddc1ba802505f1) (w 0x15f619f857c958b 0x169a4ecc9d913c9 0xf3c474c5a511d2 0x135419085c293cb)) (q (w 0x295c4a383928b87 0x17844ec4ac7889a 0x20ec46a8a0893b3 0x282619f849313b2) (w 0x14a446a857314d1 0xcfc2498a0913b2 0xc241f78a988a53 0x28261888a7c8ae7))))))) (q (q (q (q (q (q (w 0xf3a534c10f0591 0x1ee41e749a99352 0x29f6293857a8f73 0x41a564c29904e5) (w 0xc2454c4acb818e 0x15f42b9839c9533 0x15ce409883b067e 0xbca17bc2f71459)) (q (w 0x90c1624a2d8692 0x15d42ed849c959b 0x2b46127896a959f 0x1232499c3231265) (w 0x101a569c79d12f6 0xd5c5674ad58816 0x7ee26d84d503f6 0xbd410e892d080d))) (q (q (w 0x24425283790996 0x24b63598607072a 0x21a2530c49114c1 0x1f7a56bc2f30832) (w 0x5ac5544ad992aa 0x133c236847510d2 0x251c1794aa9881e 0xe4a56dc44d14ae)) (q (w 0x259a56ec2e705da 0x25ec3544adf8826 0xf5c208893092f7 0x2b864ae810a9263) (w 0x168c41d88130af9 0x14f40ee457d879e 0x26c24b80070906 0x111c26a802507ee)))) (q (q (q (w 0x15cc427837506ee 0x168c2d2883b11aa 0x15f406980d701b2 0x1e19f8977079e) (w 0x35c0eec3190fc5 0x41c1ce8099012a 0x125e3c988130212 0x125c2b085f11581)) (q (w 0xdf41bf83850c0e 0x108c3578671000e 0x1b1436086b3067e 0x14f635b86510d6a) (w 0x20ec35e8a5f06e9 0xf3c2d18463156e 0x2b0a3f1c6bf067e 0x181c31b8a5f881e))) (q (q (w 0x1f8c1be8ac1870a 0x1ac429e86bf07ba 0x1acc35a86c10d6e 0xe74217847c8a7b) (w 0x2764294881311aa 0x14f436188c10926 0x1b0419f86c50d6e 0xbda294c6b30d6a)) (q (w 0x2a3c26542f79262 0x11b422384d50922 0x1694427851f0832 0x1aa44e586068a7b) (w 0x22c04d808f0d56 0xce44bb837701b2 0xf3c2d1883b0a7a 0x2824179453d8d8a))))) (q (q (q (q (w 0x133425284850fc7 0xce424b85611476 0x181c55884190a3e 0x108c29e837d070a) (w 0x125e33886bb0d62 0x23c2528ad30d51 0x1acc3038395125a 0x28ec53684d48a7b)) (q (w 0x24b6362846d088e 0x24b41ca835f0a79 0x152c3e6856914ce 0x213c2d1883b0b5a) (w 0x1af455b83cf0b4a 0x14a424b86bf08c6 0x1adc35986510d6a 0x1afc23186bd1552))) (q (q (w 0x194435a8529092e 0x1af229ec6b70d66 0xdf435f84631552 0x194435984970a7a) (w 0x125e35b85290d6a 0x1aa40f287df0d55 0x124424681d70b52 0x16b43e6833911d2)) (q (w 0x168c40982f70d7a 0x1f44260453d879e 0x26c1f886ab0d52 0xddc1ba80d90116) (w 0xbdc35e853d12ee 0x1ea42d188131076 0x1a8a17bc3cf0b4e 0x824435821d052e)))) (q (q (q (w 0x18b40f286a90136 0x75c06c80cd0d56 0x9d4530848c8a7b 0x181c0478a588b53) (w 0x36435585a90a7a 0x1f3419c8107018e 0x169442785ad0a96 0x79447345a9879e)) (q (w 0x109c35586a909b6 0xe7406380d90136 0x1afc2d4897706ee 0x20ec409884f05ee) (w 0x23041e785a30b4a 0x1acc35b84970d86 0x14a435a86c50ca2 0xf3c2b985a285ef))) (q (q (w 0xe744fd8a98892f 0x108c360881311aa 0x282455f84cc8a53 0x103c20c83db1476) (w 0x1ac429485610fee 0x181c460844d0d76 0x113424b837d070a 0x1b0419f86710d5e)) (q (w 0x75c24145298d66 0x1aac1ce8275085e 0x145406c881311aa 0xf3c4bb85a3018e) (w 0x15ce2ba85da885f 0x10bc1be8ac11181 0xcfc29486bf07ba 0x194435986b10d82)))))) (q (q (q (q (q (w 0xd2c28f442f8d6a 0x85c52b894703ce 0x181c0458249099a 0x26c44ac81050d52) (w 0x1acc25184e50a2a 0xf1a294c44d0d6a 0x124448984e51536 0x1fdc205841d0972)) (q (w 0x16a622682e705d2 0xe7c1848a1f087d 0x16a428f8a290672 0x204c3d485290d86) (w 0x16b42d185a70f9a 0x1ad432886bb079e 0xbdc35b842f089a 0x1e4c2b08a3a873f))) (q (q (w 0x128c2948607099a 0xe7c1be88c1070a 0xbdc21786510d66 0x1e744bd439f8d6e) (w 0x14a60eb808f0f82 0x23c29489df06ed 0x288c10e8a830c0e 0x20ec35e84c90996)) (q (w 0x168c2318ab70f9a 0x1aec35883cf0b5a 0x1322294c4a30d7e 0x128c294837d156e) (w 0x23c52c83008a53 0x79413486aa8603 0x26c41d186a90866 0x75c18086070a7a)))) (q (q (q (w 0x145406c89888603 0x874493453d818e 0x22c19c8217091a 0x26c408283a10d52) (w 0x204c3d483010a7a 0x169c3e6854b09fa 0x23041e785ad0b46 0xe7c35f85290d86)) (q (w 0x194435986b7085e 0x26ea17bc2f70d6a 0xbfc203430182a6 0x1ad2217c153073f) (w 0xbdc35b86c5075a 0x14f60b284068a53 0x10fc22083130321 0x113454f85310b53))) (q (q (w 0xbdc1e686b68a63 0x176e2c885d4879b 0x271a303c4910901 0x124423e85d70ad2) (w 0x113448983d109d2 0xebc31683a70a62 0x1acc19f86b705ee 0x19c629486b50d82)) (q (w 0x11b40b281ad13b9 0x286a351c40508ea 0x116c4ee46ab85da 0xe9c2098a9b09d2) (w 0x1a8c35ec3af0c5a 0x1ad435b82f70a52 0x18dc358867107ba 0x133a338c6710d7e))))) (q (q (q (q (w 0x2a02351c41704a2 0xa0415b47c185f6 0x21ae0b281548fa3 0x2a6c28f841d0fed) (w 0x113448984e9090a 0xebc31683a70a62 0xbdc29486710d6a 0x26fc49a44858d6e)) (q (w 0x271228fc2f308b2 0x5ac08289b10116 0x139c552851502ca 0xbec29e4515874e) (w 0x145425382f313ba 0x1ac4236847508b6 0x194435986bd0d76 0x128c52086c28a2b))) (q (q (w 0x15844e384e70922 0xfbc51085150f26 0x19c41d386af0d72 0x18b41d483ab0a52) (w 0x18dc35b82f7075e 0xf3435a84850d7e 0xf3619f837685ef 0x20aa242c33f06e9)) (q (w 0x1f8413a45158926 0x23c19f89988a53 0xe74444837a8a63 0x18b640b82668a7b) (w 0x18de179832908d9 0x11b2338c24d099d 0x1ae622c84e30986 0x132c35ec3690961)))) (q (q (q (w 0x1b0e1dd8a468d7f 0xe82193c32700ad 0x1e408e4817819e 0xa7c317482b805e) (w 0x23061d683af0dc2 0x293a474c3ad1539 0xeb443b4927875e 0x17f61dd85fc925b)) (q (w 0x1b7a498c48d0db9 0x62c13c4935846e 0x26261eb844492f7 0x24c24e2c28909b5) (w 0x2922498c4910926 0x41a4e3c38d046e 0x35427949cb8f36 0x8c455740d181a2))) (q (q (w 0x7e60fc84d893b3 0x23d24fdc28b056a 0xada3f8c2830fe2 0x35c2784a1b84f6) (w 0x8bc15a4a1f81a6 0x4c33b422f84fa 0x1b42510c6d7002e 0x5445104a23875a)) (q (w 0x73423681ad080e 0x119423186a90db2 0xc1c3fb86db117e 0x288c3708a298606) (w 0xac0dd886a9447 0x1b64203847510d7 0x1b3c24b86d09477 0x1b7451d8335086e))))))))) (q (q (q (q (q (q (q (q (w 0xdf433a86cb0f66 0xc0c18384031446 0x28a443444978db2 0x125e24b830705ce) (w 0x1f340c58acb04ed 0x9ec14185ad0d8e 0x73c3648877079e 0x1fdc37084750ca6)) (q (w 0x118c23386db0d52 0xc1c1be8a23092e 0x118c51d44978da6 0x73c0df4a238db6) (w 0x11b419283349453 0x1b6456e840f1446 0x4a51dc6db08c6 0x1440e0891b0392))) (q (q (w 0x2882520c331062a 0x288c20983ff115e 0x1224520833500b6 0x1b6423286a90dae) (w 0x2792457c6db08c6 0x25da4f2c493075a 0x116c5104a23875e 0x11cc4f28a418dc2)) (q (w 0x2794370486b90d6 0x1440e0846b1462 0x1b7c4358335062a 0x1024207841302a2) (w 0x22bc36e83dd0806 0xbcc1b3836906be 0x1b6436986d11476 0x1b6c23284630d52)))) (q (q (q (w 0x125c1be86d70d9a 0x22be0068a2090d7 0xeb432980070d9d 0xdf433a86cb0da6) (w 0x28c636886dd10d6 0x130c1ed8a1d1225 0x2b6c56384c3881e 0x28c437087f7089a)) (q (w 0x287643586d70d9a 0x1fdc22684c315b5 0xda41af84888987 0x28ee0b481be9463) (w 0x7140e4800d02b5 0x10dc21e84731236 0xbcc1b4835f0912 0x1b5c36683310622))) (q (q (w 0x1b6423386a9092e 0xeb456c86c69493 0x2b6c24686e10fc2 0x1b34176836906be) (w 0x110a527c37d0dae 0xbcc22784730372 0xcd402c805b149e 0x1aa432986d31492)) (q (w 0x1b5c36686d908ce 0x2874368886b092e 0xf5c51887e29493 0x1b3450e8a49149f) (w 0x21ae43584970dae 0x111250ec3ad0af9 0xf5c5184a4987b6 0x29660e481c094af))))) (q (q (q (q (w 0x712530c35f0695 0x2882533c91b02b6 0x246c0e08a6d8392 0x1b243f886e09503) (w 0x25a423681cf08b2 0x1b341798393081e 0x1b72547c4970dae 0x27941fe8a999462)) (q (w 0x21ac1be86e110d2 0xf4421a486985da 0xf3c36e83971462 0x16444038375090a) (w 0x99c2ab85590b7e 0x251c273844704f6 0xda41c786df10d2 0x20e43048a8f06ce))) (q (q (w 0x62436d86c701b2 0xdf45408173031a 0x125c4ca86d105ea 0x1b3c02c86cd0012) (w 0xcbc369865310d6 0x130c355439790d6 0xe9c1d686e115b6 0x1b5c36686dd0afa)) (q (w 0x1b6c1be86750d96 0x1b3436886d3149e 0x119436d84970dae 0x1aa423386d90d9e) (w 0xf0c28f4397872e 0x249c3f8862f0dc2 0x1b2436986d101b2 0x194c3638173039e)))) (q (q (q (w 0xf6c43e844308e6 0x119c3548a09089e 0xbb436b86cd0db2 0xff423644358622) (w 0x125c21a8a09089e 0x1a21ac86b06fa 0x19d436586d3075a 0x1b3c36e86d106fa)) (q (w 0x1c56d86e0800f 0x194c36686d7086a 0x130e1d683ce800f 0x87426384c10dbd) (w 0x111c26d827b0586 0x73c23a84730816 0xcc0e2451f86fa 0x62c13987e1005a))) (q (q (w 0x23d415b86c704f6 0x21ac366851f0d92 0x213c2d68569075a 0x130c2d387a90b4a) (w 0x2b6c370839706fa 0x295c36c84670d52 0x125c17986d1000e 0x1b4c21a86cd0dae)) (q (w 0xca42f28392800f 0x1b5c366836705e6 0x1b6c23186d9092e 0x15a44b84435800e) (w 0x16fe1d68a408a3f 0x75c0f482650d8d 0xf3c36e8399091a 0x20ec403848506ea)))))) (q (q (q (q (q (w 0xadc2b085670aa2 0x1b3c17a837d0da6 0x118c36c82ff0cee 0xe5c43580070db6) (w 0xbcc1af83690da2 0xe5e36686d7092e 0x11d420083330385 0x121454c4401839e)) (q (w 0x16fc1e785a31076 0xdf423a841307fa 0x1b6436782ff05ea 0x21ac00386db08c6) (w 0x139c2fb43fd8da2 0xda421a83fd0392 0x1b3436b849705e6 0x1c36d84650d52))) (q (q (w 0x11cc2098a6c87fb 0x1b4c13d83fd08da 0x100436482ff072e 0x119435484630db2) (w 0x2b7443580070db6 0xbfc0e68a20872f 0x103c23a81c910d6 0x1aa41cb84630db2)) (q (w 0x1e00386db08ca 0x13521cbc08f1135 0x51420243fd875a 0xd7e1af89788803) (w 0x10d61d2888906e9 0x22ba24bc5730819 0x92c16445738dae 0x1aa60f482748b7f)))) (q (q (q (w 0x1aae07d807101fd 0x6fa36bc16902b5 0x1ec1394869828a 0x6a4239486b84ee) (w 0x22be20784069137 0x15624a3c24b0ae5 0x76c23f41018202 0x102c09988ee92e3)) (q (w 0x11ca4bcc4030812 0x6a415649e58392 0x290603b81209443 0x2952527c1eb091d) (w 0x103c27f4a558312 0x2a060a7821894db 0x2a3e08f811d0389 0x100c204816902a9))) (q (q (w 0x111455c843e9533 0x2a7618384069537 0x1564289c51301d1 0x76c2404a9f84ca) (w 0x2aa62238442954b 0x1202557c8bb0ef1 0x76c1034ab18ba2 0x2ae60e88ab4956f)) (q (w 0x2b062b08829040d 0xb6015802d0811 0x1012554c1731551 0xe3427b4ac7881e) (w 0xda426544f78926 0x29cc550816715a7 0xbec54e4ae3880a 0x2b9622f84e8953b))))) (q (q (q (q (w 0x11b24c1c98308e9 0x128c2f64ae78832 0x1392575ca3115d3 0xfa42f78455053a) (w 0x2bac4a884c903d6 0x122c24482d900fe 0xc94222407f8946 0x26c3ca4aeb8882)) (q (w 0x2bbe04d837695db 0x1102578c2910c79 0x2bd60c28af388a2 0x16ba57bc8270cc1) (w 0x2be63ba8013001a 0x2bee0e581c70019 0x1bc4009800d0cf5 0x47c08e81be95fb))) (q (q (w 0x2bfe0988013001a 0x7040df804913ed 0x2c0619f897693ef 0x47a57ec01715f9) (w 0x21ac4fb4b038262 0x2bfe00b8afe960b 0x5f4582cb0504ed 0x196c3328aff160f)) (q (w 0x3400985a09613 0x2c2e33280170cca 0x2c36272836d095d 0x5c33f4b0f89d2) (w 0x5f40c4800d1623 0x4c5884b138e12 0x27da588c709001a 0x27c10d4b158392)))) (q (q (q (w 0x1f9c2594b17829a 0x69c2394b198916 0x1ee63dc84bc9637 0x2c7613c81a304e9) (w 0x102258fc2ff0069 0xf5c2024b2187ae 0x5ac0b381be9647 0x11545868a88964b)) (q (w 0xbd42044a89853a 0x2c9e14e8a8a961b 0x12ba1b0c3610695 0x2a9c27144af9246) (w 0x7140c088f289c7 0x2a9e22d89e49247 0x604594c4550881 0x5f42e682769657))) (q (q (w 0x12b625784ac965b 0x12be1d683af0c95 0x2cbe37683af0c61 0x1b82598c44d08dd) (w 0x131423b4b33875a 0x2cd60c1827688ef 0x12bc31d83bb0eb5 0x2cde25184e4895f)) (q (w 0x156a2c6c58d0799 0x6e413b4b39909e 0x2cf60c584449677 0x2bfa4efc49113bd) (w 0x231a59fc295164a 0x1f8458c48c7895e 0x2d0600880190016 0x2d0e354807d0919))))))) (q (q (q (q (q (q (w 0xb45a2c1510385 0xace56082b2805b 0x2b06014802f0385 0x86410a8b479482) (w 0x7340e48b0a9693 0x199c23386509697 0x199a5a6c153029a 0x119423182f7029e)) (q (w 0x2d460c08af2969f 0x2d4e0d381ad037d 0x2d560e1804b0329 0x5ac0b3812b164a) (w 0x7c4033820296af 0x7c614c82c280cf 0x2a32101c40f08dd 0x118c3344b598836))) (q (q (w 0x2d7620d847496b7 0x2d7e20d8a8d0995 0x196c33288bf05e5 0x2d2c2328650917f) (w 0x113422c8669117e 0x106c5af84a908da 0x2d860e68474917f 0x133a5b1c1d303e1)) (q (w 0x106c45f8a8d951a 0x144407448bf9616 0x144622684e481d3 0x199a28fc51f0b59) (w 0xeb432f4b65881e 0x1eca5b4c3cf16cf 0x2a6a181c3070606 0x5240a281eb0022)))) (q (q (q (w 0x123c4bf8b0b16d7 0x1f8a5b6c3d70cb6 0xf5c332865b14ae 0x162458547e385f6) (w 0x28b23f1c7e307ae 0x61c51e85a10622 0x199432d87e3034e 0x16823f1c2fb05fe)) (q (w 0x2bac18982f30692 0x199432d87e3088a 0x1f8e17d82ff07ae 0x2c2c516c4170809) (w 0xc4451e845716da 0x122425282f315d6 0xf5c332865b0fc6 0x17b23f1c2fb05fe))) (q (q (w 0xc4451e84530966 0x2912575c3d705da 0x19bc33083ad0706 0x16841898a3d089a) (w 0x197419c83490cbe 0x104c5b584048693 0x11140d3897f1616 0x29161eb865b147a)) (q (w 0x102c2ef88050971 0x69407e8a730c4e 0x75c0c888ff0256 0x104c23848058caa) (w 0x20145a88b4b1616 0x59423a44718876 0x2c2c2098405100b 0x19841c1847115e6))))) (q (q (q (q (w 0x1f840f3807b0626 0x19bc52283130b42 0x12441b884a70cbe 0x1c8c3f383490912) (w 0x1f8c3368aeb05e6 0x196c17f82fb0cba 0xbee17a83d70cca 0x2c2a1a4c3870d25)) (q (w 0xf5c2048169034e 0x13a2238c2fb0f66 0x27345854693874e 0xf5c204816908e2) (w 0x2c2a238c2fb0f66 0x1ecc204816915e6 0xbee1eb847105f6 0x19b2238c04f01c5))) (q (q (w 0x1f8e1be8383099e 0x85247fc2431569 0xcfc29e49cd8486 0x18141c385c68a7b) (w 0x2bae0d78472948b 0x2aba5b5c243099d 0x185a5b6c75f0706 0x1d9a5b7c383070e)) (q (w 0x2dc65b78623070a 0x2dce39e838d0c25 0x2dd60e5823f0591 0x2dde5b88b730e91) (w 0x187a2e7c5cf09ad 0x1d925bcc763070a 0xb0a5bdc621070a 0x6fa5bec1c70546)))) (q (q (q (w 0x71c585404b8096 0x85403b81ee96ff 0xa845854b818432 0x12e02581c29707) (w 0x2e160e981d11615 0x19aa5c3c24d1615 0x2e2e3338b8985f6 0xcfc1e685db0905)) (q (w 0x5b40b481c28bb7 0xdf42678b76971b 0x2e4642583ce971f 0xbc41f483950991) (w 0x2902175c2eb07da 0x2e4e13a82770312 0xb12299c5330b01 0x15ca2c0c24f052e))) (q (q (w 0x15a5cac1d303a2 0x10e07c80ff0086 0x3e617382ed0729 0x20aa1eec2db07b9) (w 0x11c193482b85b2 0xc9e1f58460808f 0x2dca230c241128d 0xb5c499494796de)) (q (w 0x160608685809267 0x270a2f7c0170bdd 0xb4449248b7916e 0x270e1f28ace924b) (w 0x2922bfc2cf0afd 0x17ba051c0a30016 0x7a45a140a58262 0x29560088a548bdf)))))) (q (q (q (q (q (w 0x29da378c6f115f9 0x23341614acf829a 0x6bc57f89dc95fb 0x2d0e23a847307d2) (w 0x6fc02581a70329 0x2dce17385f696df 0x2e5e00a80190cfd 0x24a25ccc23f13b9)) (q (w 0x2c0ac4b9b8f52 0xfac237415983de 0x2dbc2394b9d87d2 0x2dce5b98420973f) (w 0x79c588817f0251 0x1344fb4ba1972e 0x102c17a889e9747 0x2e9639185ec913f))) (q (q (w 0x28f402881a10321 0x1642d04ba7910a 0x5c5474ba980b6 0x4c457d80131757) (w 0x171a57dc1c70396 0x2eb60068013002e 0xf3439e4baf8ef2 0x1d2a5d8c7650e9a)) (q (w 0x2ed63a38bb38926 0x11ca5dbc8d704ad 0x1d40704bb988b6 0x286440f84d89777) (w 0x2ef6077810e903f 0x2bfa5a1c1b11685 0x74447f4bbf852a 0x2f0603a827491ff)))) (q (q (q (w 0x2782342c68504e9 0x74c48f49e1889a 0x2f0e2268472923f 0x13a25e2c1e51631) (w 0x5241ec4bc788b6 0x2f260f28a6b1632 0x2aca5e5c41d08e9 0x1df25e6c45b095a)) (q (w 0x2f3e3bc87750926 0x171c410849315f1 0x2f3c0068013002e 0x4c00b812297a3) (w 0x4725e9c3e7001a 0x71c55a4bd5802e 0x1496292855c97af 0xb0a2aec4930dbd))) (q (q (w 0x2f6e1268bd98396 0x21ac13b804f01c1 0x2f7604783cc809f 0x11025efc18b1609) (w 0x1f4c2d04be187b6 0xa6c0524be3917a 0x8625f2c27904ee 0xbc10b4be78062)) (q (w 0x85a5f4c1e514d6 0x2fae0178147014a 0xa540c287d51511 0x2fbe1c383cc97db) (w 0x8625f8c10f0589 0xcd25f9c02b0052 0x79425842fd85fa 0x2fde0a681c497eb))))) (q (q (q (q (w 0x12a5fccb4b037d 0x1d413c4bfb8352 0x2ffe0f1821717fb 0x2fcc10a8b8d0149) (w 0x2dcc23a4c01829a 0x300e0a7821496e7 0x292602c83b0799 0x301e10b82190292)) (q (w 0x1362604c26b0585 0x24124efc3a113be 0x2daa3ffc3cf0ffe 0x104c0b84c0b8d7e) (w 0x62c5fc41718292 0x119c23186510cd2 0x11d40b484130cce 0x2fe614a8b0b03a6))) (q (q (w 0x303633582fb0cd1 0x132c607c6bd099d 0x304e12684171823 0x8b41c3809111dd) (w 0x30560ed820891df 0x2f4a2e7c5cf08fd 0x91c5e94c17964a 0x2a8457189369833)) (q (w 0x5c3024937881e 0x186c006861b0026 0x4c006801a8c37 0x862550c771002e) (w 0x21aa571c2450282 0x3408f4c1b82fa 0x59c0988c1d802e 0x1cb260fc21b042e)))) (q (q (q (w 0x11943bf4c2188ca 0x32c31d4c2388ce 0x309e08387df184b 0x132a614c4651541) (w 0x30ae16184e508d6 0x30a2616c40f14e5 0x344ee811f121a 0x2f4c09880170026)) (q (w 0x269c43f8c2b07da 0x27724d3c2c303a2 0x243455084651452 0x3408e8bd3023e) (w 0x12d455780170026 0x269e4d382a30262 0x30ae1f483eb08d9 0x269c617c1d316b9))) (q (q (w 0x30c625184ca934f 0x27aa612c0d91849 0x47408f8a2908ca 0x5c0068aa10262) (w 0xfac226845b0026 0x16aa4f5c9a7049a 0xa642724a2988ce 0x30d6233876c9867)) (q (w 0x269c1268a29001a 0x30dc61a8012986f 0x5a61bc9a7049a 0x269c1268c37186a) (w 0x2f4c12181b1185a 0x2bfa61ac9a7049a 0x27740e78c37973a 0x269c1268c351873)))))))) (q (q (q (q (q (q (q (w 0x30ee0ad804a986b 0x30f630986830d9d 0x30fe04d808d0c25 0x7444d3847709c9) (w 0x11de4f58c350546 0x4c00b800d0d21 0x33c06c862693d7 0x31060668630986b)) (q (w 0x182c32a808f0dd1 0x182404786ce9887 0x1d7c4f54c3f987e 0x5c00685aa93d7) (w 0x2be2622c76d0026 0x640714c47802e 0xadc3824c49802a 0x313604d820a9897))) (q (q (w 0x1f52594c1851651 0x89415a4c4f830a 0x314e4908a2698a3 0x22d4082895d1431) (w 0x31563a6896b0c7a 0x203413381b30415 0x315e28b85190aa6 0x2a0a62cc4670ec1)) (q (w 0x2a9262dc5e5089e 0x119c4814aa5867e 0x317643f88c49207 0x1362255c7f70955) (w 0x213c13284810732 0x177262fc5530ba2 0x7d40ef849d0a82 0xf3c2488a788a83)))) (q (q (q (w 0xfa42644c6189b2 0x83c0df44c987da 0xb9445b4c6384e6 0x207a45bc2db05b2) (w 0x123240fc2910762 0x18b41d14c6583ca 0x319e0a78b528c5b 0x1f7a0a1c1430385)) (q (w 0x1f343ef4c698f26 0x31b61d9857498d7 0x15da4b2c28b12c9 0x31b2637c3b70766) (w 0xc8426a4c6d876e 0x54c04f82188643 0x31ce23c8b8098e3 0x13d24ddc1511375))) (q (q (w 0x200a110c22b0442 0xa743444c7581ba 0x1d1c5da897098ef 0x4f6296813c92e3) (w 0x29ca296c0590381 0x4cc0da4c7982ca 0x11fc469826298f7 0x1d0c1eb899e91a7)) (q (w 0x1fc24cfc1330272 0x1cea63ec73b01b2 0x15441338c7f81b2 0x320e20784ca9903) (w 0x1c0463ec17318f9 0xf5c0a28a2c990b 0x148e29185c0945b 0x11d22e0cc850cb9))))) (q (q (q (q (w 0x17043744c859126 0x321e23187428b83 0x32260e681c90d11 0xc2439d80d912e9) (w 0x32361d6873a9917 0x110c2238c8f89b6 0x158c409884f1916 0x1cf414182b50ac2)) (q (w 0x1c04423865d1923 0x325618884429927 0x129453f4c97889e 0x325c54184cd099e) (w 0x324410e82250c26 0x2792648c7170e82 0x324432e4c9988a2 0x1c043678c930e8a))) (q (q (w 0x3442d94c918e8a 0x9944b880230236 0x154446a87e5182a 0x134434387151052) (w 0x276c3a381db0506 0x1b3c3808749108e 0x154463f82648047 0x76c380828311d6)) (q (w 0x324432e86cf0e8e 0xa0c2148c8093b7 0x158c4278283191e 0x1cf43808283056a) (w 0x1c0414182b50ac2 0x11740e686888853 0x129456b85e508ea 0x8744238c831126)))) (q (q (q (w 0x1d0423187430852 0x197421184d10e2e 0x12541a1442993b6 0x34423f84830b0e) (w 0x24c04b843101b2 0x235460a826304ca 0xad42b088290aa2 0x25ba1a1c1db0506)) (q (w 0xd0c423873d191a 0x1c0414186870e2a 0x10a464386cf0e8e 0x197437485c113b6) (w 0x10a663488ea8687 0x13ec3ef44318506 0x125606c82650ab2 0x161e24787e70695))) (q (q (w 0xe8a2e0c1330419 0x145a216c4db085a 0x24924edc4731672 0xcdc1d084d906ae) (w 0x1cfc39e83ad079e 0x213c2d1826503b2 0x145c3c98553110e 0x1cec06c84790fbe)) (q (w 0x63422241d98cba 0x1b3c0ec86e886af 0xeb44aa879c83b3 0x213c50281fa95af) (w 0x145c4a3838b066e 0x184c61f879d15ae 0x73c1d682c7021a 0x1c543a184630e7a)))))) (q (q (q (q (q (w 0xd3c492438b8e7e 0x25d41d083cf0632 0x1e4c02f88870b46 0x16c3ef88030a2e) (w 0xeb406c873f00b2 0x25ac1278b18924b 0x16743e6879d187e 0x134424783390742)) (q (w 0xffc23a4b3981b2 0x2ce40e781c318d3 0x11e439e83ad124a 0x197423c873b0716) (w 0x9ec14482870c72 0x7661a186e903b2 0xe2e427888713bd 0x1a22492c2a10d11))) (q (q (w 0xb2415089df8496 0x15fa59cc10d058e 0x1042198319067a 0x221c13489750742) (w 0xeb43ef85170aa6 0x36436781db0e7e 0x1d1c39d86e90e7a 0x10ce0e78b38867b)) (q (w 0x7660ec833d0cb9 0x2a7a080c10104cd 0xcf614480cb0776 0x1fd224ac4950e75) (w 0x9ec0e782c3043a 0x10cc61f86cf092a 0x75c32e833d0c72 0x7661a186e903b2)))) (q (q (q (w 0x1cf21a1c5cb0209 0x104c59841d983b2 0x172e63f89a48867 0x2dbc23181450e85) (w 0x2696239844d0e8a 0x2a7e0e183330811 0x32245dc89a50d11 0x7660ec874b134b)) (q (w 0x11d2270c4e108e5 0xac36b4b398dae 0xac63cb82b098ff 0xbca640c2810196) (w 0x205a5e5c4591796 0x3a428b4817875e 0x127e1a9849e81d3 0x133a2e5c5cb11d5))) (q (q (w 0x94422c841b1506 0x324661f87f4991f 0x324e15c80d913a9 0x1a2264dc4a309cd) (w 0xa8c3444c9d84a2 0x144e0658512993f 0x322c1eb8c7d0889 0x204c3a287430046)) (q (w 0xad42b0846508ce 0x8e3808283108e 0x2a8a63ec3d71859 0x32862338743191a) (w 0x328e248837d1379 0x1acc39e8ca10045 0x1ba432e874b0e02 0x282449b402383b2))))) (q (q (q (q (w 0x156249bc3d70f66 0x220410345138a26 0x32861eb8b189103 0x22040eb81db0e8e) (w 0x1d0c23287450d9e 0x2b5c39d488188ce 0x2b5e0868b77187e 0xf42798c6f09b5)) (q (w 0x28f454d8093088e 0x20342f88c8b0412 0x15642aa85510b36 0xf5c65081d704c6) (w 0x1b3c343873f0e2a 0x11943a2874b0dd2 0x76435984670e86 0x23863d488e089e7))) (q (q (w 0x98c1e88555080a 0x1d1c5da81db11a6 0x1cf437486cf09e6 0x76435984670e86) (w 0x220409981370e92 0x76435986e90d9e 0x1674635873a89e7 0x236c10345559916)) (q (w 0x32844c481d71916 0x317c39d48818e96 0x2ed40ed8ab70a8a 0x1d243a588810e8e) (w 0x1b3c27981730366 0x11943a2873d0dd2 0x76435984670e86 0x155c27c81b489e7)))) (q (q (q (w 0x32840eb855784c6 0x1d0c23287450dd2 0x155a440c6b308ce 0x1b3c440874703b6) (w 0x155e0ec86b30dd2 0x814131851d0ab1 0x13cc37485570402 0x1cea102c6cf0cba)) (q (w 0x75c645859d1346 0x98e3a58ca11312 0x112c2f883b709b1 0x25c40ed85cf11aa) (w 0x46c1318747176a 0x5d411085b30b8a 0x1cfc279820502e6 0x197437486cf0d0e))) (q (q (w 0x11943a2874b0e7a 0x76435984670e86 0x2b5c3a541758e92 0x14d40da42058e7a) (w 0x3fc0d28af28443 0x1c8c64880850d12 0x4cc4cf830505e6 0x1b3c38b87410442)) (q (w 0x1d0c1eb8a090cba 0x75c232874508ce 0x1d0c23287451942 0x18e4102827b08ce) (w 0x19743a581750512 0x1ba40ec86b30046 0x17841ea84ba84c7 0x16f408d897111aa))))))) (q (q (q (q (q (q (w 0x1a1c39f84f50b66 0xa14143846708ca 0x882225cbb50e96 0x1d1c0ed844b026a) (w 0x1acc36786e904c6 0x4d60ba874903b2 0xf5c5d3846b14e5 0x9ec4f481348443)) (q (w 0x5d41448639040a 0x1ba4011865d0e96 0x1d2c2aa8988826b 0x24c04b898c840b) (w 0x13ec2e8810b12e2 0x1a1c38a85490a8a 0x25c11588de8217 0x42c1068ab70126))) (q (q (w 0x98412e82050e8e 0x4d40b981b302ee 0x1c540ba8287050a 0x1b3c37486870e7e) (w 0x1d1439e865d0e96 0x1acc233874308ca 0x1252085c74903b2 0x1d0c49b874703b6)) (q (w 0x1d0438b84650e8a 0x1acc23388930d9e 0x16cc2488a36826b 0x145c27a8c830ba2) (w 0x30f43f68229043a 0xa1c1428ad10c26 0x1cf419e863904f6 0x1d0c49b874703b6)))) (q (q (q (w 0x1b3c3a087170e8a 0x4d439f86870e96 0x1194233810b1126 0x8c0ec86b30dd2) (w 0x7444f840238cba 0x4d623387428217 0x7640bac4670d65 0x11345d3847282ef)) (q (w 0x1acc2328745040b 0xaca114c02303b2 0x1ba4114874703b6 0x8a43a1422b8d9e) (w 0x98e0d987f284c3 0x8ac130874703b6 0x76435986cf0dd2 0x5dc38088470e86))) (q (q (w 0xa1653787428457 0x46c23f849f0905 0x13bc27a856b0bba 0x1d1208dc223043e) (w 0x1acc142c465050a 0x1fa225c02303b2 0x112c115407f87ae 0x119c130422b82ee)) (q (w 0x12aa130c1d90d66 0x13941e08a270822 0x11943a2844d09d2 0x984225c7170e82) (w 0x76435984670e86 0xa0431c827b0046 0x8ae38086e90456 0xa12130c4650e89))))) (q (q (q (q (w 0x1acc115849588ce 0x112a115c02303b2 0x144c48e449f854a 0x13a41d3865d1296) (w 0x2b7c24f8639193e 0x8a43a28747089a 0x1acc36786e908ca 0x1d0c115802303b2)) (q (w 0x11dc0ec86b308ce 0x2c3a115c22b0046 0x11941148745089a 0x9ec01181d90d66) (w 0x129c27342298456 0x5dc11487428457 0x1acc0bb82848453 0x8e011822903b2))) (q (q (w 0x19720bbc2630565 0x3641c541d9987e 0x3644168229875a 0xa16123868884c7) (w 0x110a159c1810885 0x29fa24fc1a1035a 0x12ae239847508ba 0x1ba43a582830b95)) (q (w 0x22c3ca44f38cba 0x8540258b468a27 0x101228ec14f1502 0x13cc38045358266) (w 0x15563da84c089e7 0x15443ce89f904c9 0x36415b85610f26 0x155e0258b488aa3)))) (q (q (q (w 0x2694279456b8282 0x16f604e88028b67 0x289a2d9c5b30d65 0x21b46188c9b060e) (w 0x1a240d48bcc8b8b 0x11340b58ba70b97 0x173e0d881351786 0x1fda391c16f1299)) (q (w 0x13cc34487b582da 0x2acc24389ac8fe7 0x4ac0d081a9121a 0x16cc27981b10fe6) (w 0x13cc2e78bc30046 0x68c5e645cf8b66 0x243421f80510322 0x16cc0d885cf07b6))) (q (q (w 0x3020c8c4f3089a 0x104c3fb45cf8116 0x6c410285cb0fe7 0x13cc2d981911786) (w 0x172e3f584e88323 0x6462d9819104c1 0x6423f5c45b0bc9 0x6462d984f3092a)) (q (w 0x92420a8391099d 0x13ce0a08b80882b 0x2b622d9c4950d65 0x89c15a482d875a) (w 0x234e113862e9103 0x15ca46dc27b10ed 0x1b6c23186d9028a 0x236c13a81d70fca)))))) (q (q (q (q (q (w 0x5f40c581c30266 0xf3c2d6854b0382 0x195c52686c8828b 0x252e2d687cd0fcb) (w 0x19b20a2c3cf028a 0x1f340a286df149a 0x29320a2c3cf0b5a 0x89c626854909f6)) (q (w 0x253638186d10cbe 0x16444d8839915dd 0x89c626854909f6 0xeb438986e10cde) (w 0xeb43ac4591929a 0x16444b8c791129b 0x5160e18133028a 0x178415a84d30979))) (q (q (w 0x263656080c08b23 0x306c092815d0ae5 0x13c443b827b051e 0x42402f80d70132) (w 0x1b443298677020e 0x1f3436a86750d96 0xf3c2d6856913b2 0x15a402d88b91216)) (q (w 0x1f343f283cf0b5a 0x23e202fc3cf0b5a 0x2934413879303ae 0x1b4432f84f1844e) (w 0x17e02f83ad0e06 0x1c4c37084f10cdd 0x25341e7405f80be 0x19b452687930b46)))) (q (q (q (w 0x2552278c7910dbe 0x23e652687e5875a 0x2ea4410881d0cee 0x17c06f80dd00b6) (w 0x15ca02fc25b09e2 0x9dc0c284750826 0x119c13d86db0db2 0x1b241d6887708ca)) (q (w 0x29345b4494d8da2 0x15842b38793100e 0x195c47c8702933f 0x26a24d1c99f1216) (w 0x194c4a683ad018e 0x278a4a6c9a30da2 0x1b8433789a5844e 0x13c44a689a98e26))) (q (q (w 0x87c1118346929b 0x26c4588795066e 0x1c443c8866d068f 0x212c39987770d42) (w 0x12024f4c38306fe 0x267c15c4a37867e 0x1f34526499f844e 0xeb44a583ce94ff)) (q (w 0x237a4a5c99f0e06 0x8d406b80d30132 0x1f3415c81070212 0x16b4147828b0ad2) (w 0x237e1d683cf10ee 0x1b2c36486530da2 0x26a44d186d50cea 0x27a64f4899f89e2))))) (q (q (q (q (w 0x2f94568c17d0149 0x864571814d07be 0x424063808b042e 0x30021efc8bd020e) (w 0x11cc23a814d16a6 0xf3c1d687510d1a 0x22e41ef87930b46 0x5cc63d4ad7917a)) (q (w 0x31c04582770432 0xadc083810904f6 0x2b662b485390f9a 0x1e54012846705f1) (w 0x12e424984d300d2 0x149c20585850af6 0x1d3c38c847505c2 0xf3c1db83b3075a))) (q (q (w 0x2b642c985ad0bd6 0x2f8a034cad705ee 0x15f45c545859172 0x2d1e23284670cd2) (w 0x197c1d6858505ee 0x6a2c2c64d0cb2 0x16125a4c5ab08c6 0x794387406980d2)) (q (w 0x22c23382170afa 0x19f456b810905ee 0xf3c2d687cd0dfa 0x1a432b8703075a) (w 0x2b5c56c82f680d3 0x1d641d683cf0b5a 0x1a603487110cda 0x1616007814d0aad)))) (q (q (q (w 0x37c025814117c9 0x1df42c288210312 0x2b141fb848295af 0xcfc1e6848500ce) (w 0x217c24b856f0a76 0x102c3ad84c10752 0x17ac1e7831f08ea 0x2b642c985ad0bae)) (q (w 0x1e443378ad705ee 0x1a439b877b0e26 0x2f92033c8bd04b6 0x2c5c10a881d036e) (w 0x1d440e481cd014a 0x1a612d83cf075a 0x2f8a52dc18914b5 0x2b8a1efca5b07be))) (q (q (w 0xadc58886571466 0x1f341ef827b0352 0x1a603485ad0ad2 0x2f9413d851315c5) (w 0xf7e0c480df14b6 0x2084389877d0cde 0x1a645e87d300d2 0x6840d68be11845)) (q (w 0x128410c81d502a6 0x2b5e17b8be9013e 0xadc4ec82351471 0x253c3c985610572) (w 0x31b456b868d007a 0x1c64345875918de 0x28e61d688bd0e9e 0x2d4e0ea81a117c9)))))))))) (q (q (w 0x2b642d68a39079d 0x15f45c44b6985ee 0x197c1d68b469717 0x2da45a3c6590c9a) (w 0x2da6033806905ee 0x8643c7808b0799 0x37c5a9816514d6 0x164c3ad8ad71042)) (w 0x2da43be866f15b2 0x19c03482f7117a 0x15af 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14564114486),(6,125355869667463),(9,125355869667467),(11,125355869667475),(13,1053922586415644778),(17,12483739734),(22,1040455770549117063),(33,66498447197157976790245524),(35,13624508557),(37,96768768655499),(39,914334090999971996),(47,2810231487028109246886493475033946754938241111),(51,2810231487028109251840369289253287100567715927),(52,343036531121471022284237867867602598764632),(55,7969948304129337295001),(57,116560246309013),(63,9335174031210683621558),(68,9335110913735824777272),(81,12215058583),(82,125356339462312),(100,123623216985055448724135965),(104,123615100291544634567647238),(116,1292583674616979482),(124,14564303000),(128,2213875024314985824278),(133,15772164269),(139,10994736874783114616842),(140,18943527341844850648433164718503567378),(141,33798608172834084806772845579824859166915435003938),(142,873790146729820294),(143,873792345753075846),(144,873796743799586950),(145,124804368777350),(146,14905419600110310195234),(147,873791246241448070),(148,873793445264703622),(152,13087637672),(154,15435743279),(157,14351810109017361276934),(158,14352026281799475060742),(159,10847144912192706764806),(161,792729753027199111),(162,2810231487028109246886493475020435406300315735),(170,819750800968704134),(171,1035927981531660455),(172,73148498426726920123383975),(173,1035927981128999046),(184,1040432681274704041),(186,11677786198),(187,19647258443769737267003439),(189,197919140266024),(200,12886425686),(201,1053937981860438154),(202,1053944578930204810),(203,1053944579064422538),(236,100065759379479),(238,3911047532291383443462),(239,11289920813158069854226),(240,11289920815357093109778),(245,102266796662930),(246,133053122240658),(247,133053390676114),(248,1139516821147680944),(252,14020088496554242416693),(253,63140865398124028221031242144504447042),(257,136905037242544),(258,9335147005214604083374),(272,601709892007830704716929941672),(276,8458366497383650357368226083987487),(277,1139544311153205436),(279,1441187618846318617),(304,15704178735),(305,8458542304514273450104985848602655),(322,1121498024323154006),(344,2398346976348290105366),(345,1062978718233125037),(368,1805998431794724930),(373,16711983256),(379,1425454),(380,179227241013254),(381,133606435250206),(382,111064164450439),(384,127008761110663),(385,1094503917571219657),(386,127008761258150),(391,1486246156249423882),(394,128656552321162),(400,1711436585662906445),(403,1135037413930541228),(414,4612122900030191558685),(417,2213875028713032335382),(418,12470512451469814947858),(419,20771215915286340538455049253419237407),(420,4464634531228745654297),(421,14228807826),(422,16242073746),(427,1058470170803429515),(431,14564352151),(432,14832787602),(453,1032515441575152628765896966170),(459,396364600662286361),(463,127558852329607),(478,307039356319764441765379588124),(484,16913244316),(485,1094477526070509718),(486,12618090910408166268950),(490,197919139815464),(492,15705358563),(493,16242229475),(494,16242262243),(495,4624852434522086903827132116901919),(510,14020088509751603503195),(512,1044962122311000233),(518,931043344219167655751412547668),(522,1121523314298642585),(528,1117020816129196200),(532,409863304245633055),(533,69293514628534381390676508779802746962),(534,7708172341677700124820318760296474),(535,127558852468871),(536,562999985562935327),(537,1139539913844588713),(538,27506309415048039130251290),(549,626472622208483092661764014127),(560,869296444452053046),(564,213862125977646),(568,111612913737874),(571,16980582593),(578,12618090910408166268998),(586,139104931725359),(587,62476231120297846563905720427876024386),(590,13724918087124272185396),(591,129206173704365),(592,100616656593031),(597,9187505485983650283693),(598,1117027414004564156),(599,138548934877277),(600,138554908754132),(601,138555110105300),(609,1585335794821455960),(612,16711983320),(624,139103053521072),(625,139104597278893),(629,14351864145614343323654),(630,1860017436120989718),(631,14315123789751604543522),(632,76171477040503307333468247),(633,8929061902373466005673),(634,15089887040847405711394),(635,309521584070576447955929595929),(636,3481903),(637,3514655),(638,3547451),(639,15570837679),(641,3318025),(644,3318037),(646,3449113),(647,3547417),(648,139104597401788),(649,83017490464799),(650,37783396492985339442855992),(654,8523269561548874842287),(655,194071923007513),(656,14499591230488700059682),(657,269902968788123804504984715298),(658,11695686131284848214050),(659,1769969634775760962),(660,73449401725068866288173190),(661,6457108103609828458526),(662,96768768688267),(664,4243161012903637934105),(665,2711851),(666,127558852821031),(667,136355079839911),(668,3547439),(669,3186995),(670,34760011924705551143452694),(672,36272091640008663909163026),(673,29319845722911877269700630),(675,106115489964192),(677,3547447),(680,55617339620467223978008607),(681,3416379),(682,4464580488581227995158),(683,7158165463547868733606),(685,1711498158918041660),(686,9150404784419448447030),(687,80273610948675),(692,3547457),(693,7158165463547868733609),(694,247613398103490317664657686534),(695,3187015),(696,1787984033285242946),(697,100067102228534),(698,1824012830304206914),(699,1837523629186318402),(700,80273610948709),(702,2332729673507802052770283804704802),(703,3911160149773751246858),(704,1121502422637977753),(705,3187027),(706,828762948562706567),(707,133605830836370),(708,1121523315976634537),(710,34760196396652087829258262),(712,1020159311048953521966351392824),(714,11437373169657520209951),(715,23287029786),(717,3514715),(720,80273610948638),(724,8707921672960638042284),(725,1035908187906162790),(727,1089951383434608754),(728,702641815480746012),(729,139104932446294),(730,3481959),(734,6752197464743073595478),(735,869291496448458905),(736,1396207697397170198),(737,940872213068874027727917318210),(738,626472924476817976968210743453),(739,1116972981198831736),(740,9334921798841869369497),(741,12987647368352238411864),(742,103915594293390),(743,972878684850651159),(744,3416435),(745,3449203),(749,34760233285634986286137366),(751,11585118278274758623261),(754,16712040679),(755,1950108670390165526),(758,134156727894228),(759,1099011912359174291),(761,157240564899862),(762,10551947485560669724697),(763,1135037413930401964),(766,4612122915974116999197),(770,684627416971264024),(771,1666466560019677234),(781,94569275523096),(789,1441187618846343197),(790,27808651491857247890653210),(795,8560316192426536009922),(807,14832738480),(824,1121523865061171369),(825,414381199000330266),(827,819735405792378934),(829,837749804301860922),(831,864771402066083904),(833,252231819058208793),(834,70729097265498520043225259),(836,11544100950),(838,80273610948698),(840,80273610948704),(841,139104060145757),(842,64080595611984007657504902),(844,157236001497113),(846,1896081970556502072),(847,10551947485560401289245),(849,1121523315305160857),(851,138550009200764),(852,1094478076094660755),(853,8117414157133615882380),(860,1139547609688121549),(862,138554908754137),(863,9298280542513307263160),(865,4612208489316382900253),(875,1049465169229701254),(888,102266125484090),(913,1040455771153162409),(969,3383583),(970,35738154688534),(971,176473696845846),(972,157236269932573),(973,19260776508),(974,1288079525166702614),(975,1288165845353037846),(976,95668988403846),(977,29058670648),(978,19260776504),(979,102816283074587),(980,3449209),(981,1062916038419030072),(982,1445722008624889912),(983,544999333566095416),(984,837722313356206107),(985,1094503917638443206),(986,139103992946857),(987,1950106469487820825),(988,4464634536726975152184),(989,2892063),(990,23689682966),(991,3088695),(992,136904701657289),(993,207262304403512),(994,100617260703894),(995,101167352135815),(996,15839617219),(997,100615380738099),(998,3547423),(999,1058448728514674830),(1000,175926223003677),(1001,828762948495417479),(1002,1094478076094898346),(1003,10551947485560669921311),(1004,1058439924568932382),(1005,828762948696744083),(1006,101167352135703),(1007,157236270161951),(1008,8965991420966902775942),(1009,8560117965864955469854),(1010,1292601819042373720),(1011,133605831123122),(1012,1441220604597854264),(1013,139104932913325),(1014,157233854013465),(1015,139104596893867),(1016,562985691508981786),(1017,139103993389225),(1018,252231819058208790),(1019,16980467944),(1020,1044962122311065775),(1021,75263971064079190686351406),(1022,139103993348298),(1023,37783396492990289057349692),(1024,1139513522008596634),(1025,80273610948694),(1026,15570641063),(1027,3514721),(1028,2892097),(1029,106115221495968),(1030,3449143),(1031,4612208486566060326968),(1032,25569009724),(1033,3383643),(1034,3579082731499056414794),(1035,12765583798204147130397),(1036,2580767),(1037,851266649558089786),(1038,707150362641645626),(1039,37783211917454912755327005),(1040,1134987379708313724),(1041,9298028310144627245212),(1042,247613398103490327562007412770),(1043,391843957598208031),(1044,3383607),(1045,116009685147786),(1046,4612122917624927969311),(1047,2810167),(1048,1292563883072208918),(1049,16980418780),(1050,3449175),(1051,2810143),(1052,3579060201952221806617),(1053,3383639),(1054,3088727),(1055,1292563883072307222),(1056,1292563332980850710),(1057,100065961238662),(1058,869298093920985248),(1059,1116998272918667321),(1060,1040432131183337622),(1061,136351656386614),(1062,2892119),(1063,3416445),(1064,23018872888),(1065,1116998272918749241),(1066,11548112178695171801122),(1067,869298643810304046),(1068,7121285487298574753916),(1069,1135013220848730158),(1070,3247018808625449877526),(1071,1747451636638908482),(1072,247615514129579597171806781446),(1073,16980418748),(1074,480377561656164984347566645382),(1075,846779546028261515),(1076,1040428282691272873),(1077,103366643761299),(1078,1139547611231617208),(1079,869297544769192109),(1080,133606032556210),(1081,1139516821147631770),(1082,103366643826827),(1083,436899747295928380),(1084,6899852479376994861102),(1085,1058448728581857446),(1086,1062978718233223343),(1087,106115490054319),(1088,1441218405574606903),(1089,1139547611231699122),(1090,1094504467595583658),(1091,3416411),(1092,2842967),(1093,1094503917571162290),(1094,2066283061724846440470),(1095,1135044010932404326),(1096,1139547611231748312),(1097,136904834859094),(1098,127006881996969),(1099,139101174341792),(1100,126457260597382),(1101,15839240365),(1102,209463475404888),(1103,1040432130981437511),(1104,1040432130981970062),(1105,1035891143059628115),(1106,1089997560506671187),(1107,1134992872366907451),(1108,8486340029205837258813),(1109,8929061886975671803965),(1110,15503745190),(1111,136904701427878),(1112,35737886253078),(1113,783706608773414958),(1114,85768349671451),(1115,138555110088899),(1116,102816149790859),(1117,16711983288),(1118,842274297670213779),(1119,139104932429854),(1120,57128644878783260614418486),(1121,15704260655),(1122,15704899680),(1123,16912711773),(1124,129206173802669),(1125,11585037196439035699226),(1126,1116994424628682904),(1127,27649384504),(1128,20871389240),(1129,6715317470896962609180),(1130,3383667),(1131,12416581801),(1132,864792845160399020),(1133,851233662061707329),(1134,9150454358654328242328),(1135,170161290062386626823362795004968837595167),(1136,1896143544348737592),(1137,13872496542762679066649),(1138,1135043453391888414),(1139,102816283836477),(1140,4612122917624928018491),(1141,27649384508),(1142,9150639008432972570679),(1143,4464580488031405129753),(1144,21139824700),(1145,8633913992245169733770),(1146,175930249584699),(1147,563013731270271036),(1148,37782510941183411803840543),(1149,1116976274834137143),(1150,9298028310144627318940),(1151,1121502422638190765),(1152,6863008486290155315225),(1153,869298094524391520),(1154,14020088512500852293692),(1155,3121467),(1156,129207784136843),(1157,175929981149239),(1158,139103993348266),(1159,1058448728581857422),(1160,139102985822269),(1161,139104597401820),(1162,864757652734271518),(1163,1116999922856960055),(1164,139100838338653),(1165,96218677321870),(1166,11585073225236054728730),(1167,106115490046121),(1168,15839584457),(1169,6862977020473640075402),(1170,869298643206905942),(1171,3579078226248617910301),(1172,1693481561116835896),(1173,1139544860908855483),(1174,4612122917624928018492),(1175,9150449786876590481433),(1176,63475320946320323218677814),(1177,1026942225639629000),(1178,9150404751430072582169),(1179,5050921701201310862443003059290286),(1180,1116998273120706712),(1181,76171514204269013838266580),(1182,13872496542762007986201),(1183,113643639274792352479641625),(1184,1121515066820534441),(1185,1094477526070542490),(1186,869297544030929050),(1187,10201538649),(1188,1950091627960090650),(1189,475423985822609498503232806967),(1190,41875712380232054693795600489245237295),(1191,123623216985055448724135946),(1192,136905573990569),(1193,6825840306605026451516),(1194,157786428899416),(1195,3579082729845963309078),(1196,1288077324264357913),(1197,1094498968359362743),(1198,2842911),(1199,4611978784842115702810),(1200,1292566082363932698),(1201,1441220604597829661),(1202,123617277192009961460531234),(1203,129757942915241),(1204,16711999664),(1205,869298094524833945),(1206,3394610777814538117142),(1207,9187518948946930573372),(1208,1135043453593067613),(1209,1288061931101593622),(1210,12765709902292852490266),(1211,3579082731499056414746),(1212,571996609764109550677930729494),(1213,1058448728716075162),(1214,1099011914909311159),(1215,73450914385104509913620614),(1216,129207784259723),(1217,127556235239598),(1218,869297544769020057),(1219,1544765462205054998),(1220,1094503917571096746),(1221,1396214294534086678),(1222,65288783453738852502634631),(1223,1121523315976364201),(1224,1139516820946133145),(1225,1121530462130856089),(1226,8486412110995305644166),(1227,23018594326),(1228,396364601467592726),(1229,3247018808627060531226),(1230,8966176068551893532811),(1231,76171477085573388467634263),(1232,127008761110697),(1233,58033051572509514905870391),(1234,544983388030165023),(1235,139104932602040),(1236,9298023804341949767767),(1237,193528609906780),(1238,8486331036855090659496),(1239,106114683740217),(1240,1288077325875011610),(1241,307044495029306091031446962228),(1242,824256049930616982),(1243,10588976081698453446681),(1244,226505905635416),(1245,127008761045127),(1246,136905574113496),(1247,1139547611231781084),(1248,12765561280205473407007),(1249,36272091640008665385680948),(1250,14020088505352482938909),(1251,4464548965583463874585),(1252,1558330689396105298),(1253,35738154688538),(1254,1121502422369714342),(1255,129758144315565),(1256,869297544366366874),(1257,15839133801),(1258,21542199322),(1259,8670996651920387014850),(1260,1441220608355999797),(1261,1292629858467938364),(1262,95669055717422),(1263,869296444452053078),(1264,1139539913106530491),(1265,391848905467682847),(1266,15839125677),(1267,299616249518986732073845473305),(1268,9298276011422532771927),(1269,11544100960),(1270,1292583676697788442),(1271,940939013525403965817992208413),(1272,15772025005),(1273,1139544860908806301),(1274,12618009843415447429145),(1275,7158129430352400441490),(1276,101167351095319),(1277,14020966716625669070901),(1278,1625854446699905090),(1279,544983389170819097),(1280,12617969311018800898073),(1281,103674724075314193145274424),(1282,32947139744648418761916460),(1283,13651113095330674655303),(1284,15772434637),(1285,7626953570371634206016490371997718),(1286,226507516026905),(1287,157788039290905),(1288,157234122448925),(1289,106115422855328),(1290,129208186962093),(1291,136903694680181),(1292,12765709898993713274909),(1293,21476384833),(1294,2535585957496681918855927258693666),(1295,122407096840658888262115334),(1296,1135012671898656924),(1297,3579078226249758515226),(1298,13873572905823675138136),(1299,9335079443521531822237),(1300,1035908187906162735),(1301,1558357077675171922),(1302,9187573052624927580329),(1303,235851754471512),(1304,133605831155925),(1305,19194372127),(1306,1558361475721682970),(1307,13651113095329869389874),(1308,185593172006746854071197424908850684678898266571022367),(1309,1049435481946013865),(1310,1094504467595583690),(1311,1040432681274646678),(1312,873796744135131270),(1313,175930249584685),(1314,74959009283906837427200087),(1315,4612208489316651565116),(1316,1090000317876617386),(1317,436899747295649814),(1318,157236001693727),(1319,8966135548799832473746),(1320,1585335794821431325),(1321,1693481565412073560),(1322,8929066404873044705419),(1323,1094503917571219669),(1324,96218878656654),(1325,846779546028187787),(1326,1058449279075721355),(1327,9187519004480590168217),(1328,14564352146),(1329,1058449279075852442),(1330,1058452027854921882),(1331,8486322025257252274310),(1332,869295894964699288),(1333,1094477526137757862),(1334,136904701386927),(1335,139104932946151),(1336,1121502422705299632),(1337,8560329705972183711912),(1338,139104597278925),(1339,8929061901822569136274),(1340,136905573728345),(1341,21476352065),(1342,1472732059369308226),(1343,238050106335263),(1344,1040432681274695830),(1345,9187505488733100589209),(1346,76171514204268464082493656),(1347,1121523865061171353),(1348,9335169527061300076717),(1349,1089974476467519658),(1350,136904768684201),(1351,7158124910807975280774),(1352,842273746773524627),(1353,1139539913106366621),(1354,1121523865061089449),(1355,1139547610694746281),(1356,8523413684433464967302),(1357,8670987639222433071242),(1358,127008157278374),(1359,1040455770549117094),(1360,128654404550762),(1361,9187518948946930573371),(1362,111829918476942290041921591),(1363,16979976365),(1364,129206173147179),(1365,436899747295928376),(1366,1094478076094898330),(1367,15369437304),(1368,1878064824006098994),(1369,139104597016749),(1370,869297544769175725),(1371,11437499272096421175334),(1372,106115422945453),(1373,227052842377241),(1374,1121524411998199942),(1375,76473745672681269380055234),(1376,96768768532615),(1377,75264192600716640590872729),(1378,12619041175976855396434),(1379,136904701657254),(1380,1139516821147631786),(1381,19194404895),(1382,1121502422705299616),(1383,73146875099735434166681735),(1384,8412557569159909957800),(1385,1121523865128444088),(1386,127006881923177),(1387,2810231487028109251840368588258967114165706817),(1388,130873119884330116646821919),(1389,9335110972568355045570),(1390,16644776141),(1391,129757875806377),(1392,190767348006934),(1393,824254950418882710),(1394,1139531665762648237),(1395,16712040649),(1396,1139547611231699156),(1397,12685017261),(1398,391848905736118303),(1399,12617969311018801094687),(1400,702630267789516861),(1401,129207784284330),(1402,129207784399021),(1403,432393396741922866),(1404,1089965679099134066),(1405,1026926829792256142),(1406,74960522106096258035064984),(1407,1026917483809177768),(1408,34760196396652087829258266),(1409,6346450169261141868678),(1410,7158183480145401471146),(1411,7158183480145401471149),(1412,6936818041613878362142),(1413,11544100894),(1414,127008760971335),(1415,1139547061408858300),(1416,105564660367424),(1417,7084391993653530525760),(1418,7158124925653261443218),(1419,824256600088977543),(1420,1135043461848514738),(1421,11812577451),(1422,102816283992218),(1423,1040422783455182983),(1424,1094503917571063974),(1425,1094503917638443174),(1426,101716571013289),(1427,9335142475223409205418),(1428,1139539913509134509),(1429,1139539913509036205),(1430,842269349196808334),(1431,837755298839748666),(1432,139103993397424),(1433,9297978721614351261750),(1434,846779545893945483),(1435,1139547611231781052),(1436,1035927981665869958),(1437,6936818042163634061455),(1438,1058470170803527855),(1439,564558995558641345920847175850),(1440,9298276039463032807571),(1441,103915661418664),(1442,1040428282691043463),(1443,4612122915975593320478),(1444,1053968766440915078),(1445,11879702558),(1446,100616522227742),(1447,100616521998366),(1448,129207784300717),(1449,564558693253354423924590616730),(1450,70729023428980979902275750),(1451,1053944579802652841),(1452,16711622825),(1453,15704317982),(1454,16711549097),(1455,16712106153),(1456,15570690217),(1457,1139516821147680937),(1458,136904834859038),(1459,68725987057694),(1461,1121523865061171383),(1462,125906430140503),(1463,8744810635517526139046),(1464,136349643120727),(1465,623996741945458425264772317352),(1466,869295345141883040),(1467,16644243545),(1468,1053925882802675799),(1469,1089954680358510679),(1470,1139516820946280621),(1471,869292046606991390),(1472,1089973376754573478),(1473,869298643206905886),(1474,12953460766),(1475,1121502422503882782),(1476,129208119345182),(1477,319903808433106412850145530353164325503006),(1478,128104850071694),(1479,127555698098265),(1480,12987624820661180661814),(1481,58639839069350577686372486),(1482,106115087343670),(1483,107215269707840),(1484,7121276478999942758446),(1485,1896143544348508216),(1486,1876144),(1487,1053944579198673062),(1488,4929100957977402469016370397888576),(1489,7158129430351393734795),(1490,134156727894237),(1491,73450951463264431780536494),(1492,96217066496030),(1493,564559297273519852171732009094),(1494,1117018063457550456),(1495,136350985945208),(1496,1540364119910842390),(1497,1134973634403524694),(1498,1135040155125456982),(1499,1116994424628707480),(1500,16979984557),(1501,85772310077578),(1502,121506840666264),(1503,68915893012529460567990440),(1504,846779546229465235),(1505,16980467888),(1506,9298276039463032807607),(1507,139102986404013),(1508,623996742166819330510323900585),(1509,76473302874253509921210537),(1510,1139547061408465069),(1511,1135043461781430389),(1512,9298276038909652959349),(1513,15235121320),(1514,68915929829445968357048454),(1515,869297544769167533),(1516,869298094524981417),(1517,1121502422705234089),(1518,103367400738063698075312153),(1519,8670843516337842946223),(1522,8412557564211637756058),(1523,896317493198766215),(1524,1094477526137757831),(1525,8412544060559849742471),(1526,76473708734137883092770989),(1527,103367622207080622914215958),(1528,869298094524825752),(1529,101167351849095),(1530,9298262511619103187123),(1531,824254950485901447),(1532,106115557187614),(1533,851276548451647627),(1534,842270998262898835),(1535,842274297670353043),(1537,1040432681274720431),(1538,15237528568874922598422),(1539,8523422683936205406358),(1540,7121285486749288890539),(1541,76171514204269011489194167),(1542,127001244287006),(1543,9298280544163245916344),(1544,1135044011537268920),(1545,9298280542513239957673),(1546,11437499272096421175318),(1547,1022418831984132266),(1548,1121521114201645228),(1549,846779546028318867),(1550,8412589090508742393994),(1551,68915524028100143802925194),(1552,15705071663),(1553,15705358383),(1554,85765866643483),(1555,157240632238111),(1556,128654404550703),(1557,229),(1558,9187519004478308466856),(1559,16711688361),(1560,1139547611231748280),(1561,1139544861982597307),(1562,85768014356507),(1563,96768768704680),(1564,106114416181294),(1565,69519950035413760782459014),(1567,100065758928919),(1568,6862891406993494630427),(1569,102264782405655),(1570,126455381295206),(1571,1089996465693327474),(1572,13087752347),(1573,175934746132540),(1574,11437373169657520111647),(1575,8966176069101918019757),(1576,1441187618913443865),(1577,76473265994284959289327773),(1578,3914970574575776663767414210813974),(1579,710595718614070529746301829142),(1580,15435825199),(1581,75264303281182182427082905),(1582,1053948428294750304),(1584,940940824516322376055488479292),(1585,56826413437437686773571754),(1586,1099011913835569335),(1587,1067480117562171565),(1588,127008828162215),(1591,15053106169082507141186),(1592,1040432681274515591),(1593,837770698042949747),(1594,6899789433930282745942),(1595,1139514622124294230),(1596,70126220951324129169359015),(1597,166037463359530),(1598,75264598447103407207858344),(1599,1049465169229701263),(1600,2398342472748662759446),(1601,136905574113464),(1602,136901009653846),(1603,15435915350),(1604,11879702614),(1606,68725987057750),(1607,76473745636652471689748633),(1609,409863304178499615),(1610,129758144340138),(1611,15772262570),(1612,15772016813),(1613,1139547611231649980),(1614,1121498023584800854),(1617,136904700764249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076580,get4 s2076580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3c08481e50fb9 0x119c2d6857d0f9a 0x19f438183ad079e 0x2b5c38986570dfa) (w 0x19e033806905ee 0x624034c0df17c9 0x16142ab85c70282 0xfc2bf4ad78e6a)) (q (w 0xcfc1ce83a108ca 0xcdc239844703f6 0x1ccc1bf8759075a 0x17ec2ce83830eee) (w 0x2b5c17b8ad9007f 0x2b5e1c1866d16da 0x22f43e983df0b8d 0x2d4c19f89c887bf))) (q (q (w 0x27265f484a10f1a 0x158415c89fb0475 0x253c5a9879302ba 0x27242e3803d01be) (w 0xcdc29385770a9a 0x7fc05487591472 0x1a843bb8733117a 0xbdc56c85fb0b3a)) (q (w 0x2b5c11dc71107be 0x1c443c8866d07bf 0x19c1c1837f16da 0x153608889e9117a) (w 0xad44a7c4d3079d 0x1ea42b085a3097a 0x26c24e4c5190f26 0x3134063854909f6)))) (q (q (q (w 0x1ddc399834693d3 0x95251cc6a1068f 0x28e4336425582d6 0x267c1c1837f1096) (w 0x51409989e895af 0x2534362805f0386 0x1b84337838304aa 0x17e10e8ad70f22)) (q (w 0x17c3888383133d 0x2c0a02fc54d0222 0x6fc0e1817d00b6 0x1dd20a2c8b91522) (w 0x4c45e98a8f1682 0xa6c0de8c1f0a2a 0x53413a827904f6 0x87445c8145041e))) (q (q (w 0x8744e48acb028b 0xf2c0e48af884ab 0x207413c46c59522 0x1b14107814d036e) (w 0x12f41e78493075a 0x15942b387a9100e 0x1b1610e825b0572 0x51412a80ed1611)) (q (w 0x102c4c141458d8a 0xae42b287a90982 0x516088821d028a 0x2bfc0be829b18c5) (w 0x4c08e821a84ab 0x2940988017001a 0x1df40e482548d8b 0x102c5a9847484ab))))) (q (q (q (q (w 0x1ea408384c1018e 0xae42b085650f26 0x1df433786c504aa 0x44410e8383028a) (w 0x95602d81c4828b 0xa6c0be8865029a 0x27260d280fc9307 0x41c06389e997ca)) (q (w 0xa6c15c85610f26 0x5143bc866d175e 0x27a256bc111043a 0x1f9438149e98536) (w 0xe0c4f480c7020e 0x195c38987111622 0x2cc0888ad70e12 0x153402f8245016e))) (q (q (w 0xf3c07382b480bf 0x13ec40385611362 0xab2073c5491052 0x153613a82790346) (w 0x9da56bc33918c9 0x1e225a0c1af034e 0x1e4c5264b6988c6 0x9ec15a8be18ac2)) (q (w 0x2bdc0eb866104ea 0x2f8e02d81c295ef 0x31c3d2c7a51361 0x1984369885315ee) (w 0x63c6114af78e0a 0x85434888790292 0x27ac12284a1117a 0x300613c82750536)))) (q (q (q (w 0x307e240833f0e99 0x26401d4c3d91aa 0xa3c09285030212 0x1d74054823511d6) (w 0x30f42b089d90d1e 0x75c0f287650926 0x30f42b082b91802 0x7943b2849303ae)) (q (w 0x174460f45039802 0x1d9424985030a2e 0x1d9c60081d703ca 0x175a4ecc7050cc2) (w 0x124c19f848115b2 0x1f4c0eb87650d6e 0x307e04f821717d2 0x307c10e89d50571))) (q (q (w 0x37c06e86910e9a 0x198457b89d9018e 0x17c3b487670e0a 0x63c462405f8222) (w 0x27661c5876493ab 0x213c463874d120a 0x85c04581050a2e 0x21da60fc0c70ed2)) (q (w 0x23da62fc4cd06fa 0x1b4247bcc5f0922 0x317e47b83ad149a 0x168c28b884f18c1) (w 0xb441bd4c618f26 0x1e6c62f4c6b859a 0x31b613a827b18bf 0x121c645cc2d1845)))))) (q (q (q (q (q (w 0x2d1602d8b449923 0x133a62fcc5f00bd 0x1d3c2904c9f8836 0x9c1fc82f90af6) (w 0x45464f837d06f2 0x14644068835041a 0x75c0ae809b149a 0x26e2290c8bb014a)) (q (w 0x293464f879306fa 0x29429083ad0af7 0xa2c147805f1176 0x133464881ec8a43) (w 0xbdc07e80b90106 0x4ac0be8185034a 0x9dc02f8c6d0a42 0x327a290cc5f04f6))) (q (q (w 0x119436d49b9800e 0x32460be818505ee 0x9dc29089b9014a 0x22ec6368c5f04f6) (w 0xcdc2bb452180be 0x31bc1e74c5f86fe 0x327c27a837d18db 0x1d3c345800d02ba)) (q (w 0x57645d825b103a 0x327c57c8bd30b0d 0xf3c1d0837d067e 0x374063815d075a) (w 0xbdc1018c2282bb 0x5f40d381a1030a 0x1e6c147828b02ba 0x168c28b888704e6)))) (q (q (q (w 0x146441a8c6b0f26 0x57604d80c71362 0xdfc63783210aed 0x31b41bf849d0643) (w 0x2be63a784f50bba 0x270c26a83e31049 0x25d41e7831906fe 0xadc1478af9075a)) (q (w 0x11e408a815f043e 0x75c0f6820d0412 0x221c06e84b502ba 0x15844068517109e) (w 0x20d463587930b46 0x26c06389b10a32 0x2be611182b882bb 0x2be427a832118d9))) (q (q (w 0x2812190c74f0d16 0xdfc1f18c6f884e 0x25d41e784d50632 0x290e5218321075a) (w 0x31ba0aec0ed02b9 0x25d41d084d50676 0x145c19b8887109e 0x3182650c3ad020a)) (q (w 0xeb40828ca1051e 0x133424885cf1943 0x1b5436586d1000e 0x148406380eb02ba) (w 0x119c17b415d80be 0x2c2c3338b150a43 0x173e32d841b081e 0x2d1c17b8b4b08e9))))) (q (q (q (q (w 0x19a22e7c5cf0fc6 0x329617b8b1588ca 0x50a653c17d030a 0x2d1c17b805b1696) (w 0x329c5858c9f06fa 0x3742d085cf1953 0x119417b45cf81be 0x25fc52d8ca49957)) (q (w 0x196c13b8ca90b42 0x106c3f18876994b 0x329413d829b1616 0x329632f83ad03da) (w 0x12c4654c41b0995 0x329c02b8b0b05da 0x302656c27701fa 0x32b413d887706fa))) (q (q (w 0x44041807703d2 0x329632f83ad194a 0x327c1be892d0cbd 0x9d4653827b1616) (w 0x17c2e78ca504f2 0x20fc4d8415d82ba 0xdcc1e745cf8136 0x201c082892d8742)) (q (w 0x15842b387931026 0x173c36883ad0572 0x290a652c0c703ae 0x31ac4fd833f1386) (w 0x20d42b085a30742 0x1e4c19b8887109e 0x26c4d885170a32 0x15ca4fdc3ad06fe)))) (q (q (q (w 0x9cc3d28a439922 0x1e9607680c7194a 0x15cc2b0809b09d9 0x13b613d829b056a) (w 0x11405282ef00ad 0x13b413b80fd034a 0x2f842b944ed83ae 0x9d413d829b056a)) (q (w 0x8223d2c7a509da 0x20a44098807125a 0x75c15c85610ace 0x197c1d68ca704e6) (w 0x9da496c29b018e 0x2c2c14d892d1392 0x94405b87a50ca6 0x57602f815d043a))) (q (q (w 0xbe2149c5250525 0xea41fc852594fa 0x2a0c1e78379062e 0x327c05247a586fa) (w 0x7400787a51393 0x87c15b82930332 0x96c0eb85cf041a 0x1a943be877b0e6e)) (q (w 0x146441a880d0136 0x1e4c2b08af90b46 0x29f637080c71362 0x61417b84650f15) (w 0x14fc0f04c9182fa 0xea41a0821f0aea 0x2bbc18b8c4d041a 0x2a0c3d283cd079e))))))) (q (q (q (q (q (q (w 0x32440068c9f06fa 0x1df43bd873704b6 0x203400e800f0136 0x1e4c2d18519106a) (w 0x31c53e82731362 0x1e4c2b08a7b0dc2 0x3b44d888210eb6 0x39406380df01ba)) (q (w 0x2bb218bc6e10cde 0x29f613b853f84f6 0x8341bc80270f49 0x1e4c40688350b46) (w 0x29341be809b0a32 0x3f4022805705c6 0x32440528c9f0172 0x19bc3be877b0e6e))) (q (q (w 0x19bc53e826b03ae 0x29f613d87948f4b 0x1d6c3d2853f04e9 0x57418b86e10cde) (w 0xa6c13a47a580be 0x94405b84ed0d4e 0x19bc18b87a5043a 0x1d4a05bc05f02ba)) (q (w 0x86417b815308ce 0x22f4346809f0fa6 0x1dcc4e18ca082bb 0xcec19f8373066e) (w 0x25d41d083cf059e 0x318444385a30516 0xeb425a85170f26 0x31c124815d062f)))) (q (q (q (w 0x32820aecacb03ca 0x20742af85790922 0x22c05a809f099a 0x31c06f815d042e) (w 0x57612488bd04b6 0xbdc0c281531845 0x1f4c006821917ca 0x246a276c09f0942)) (q (w 0x27a405247a580b2 0x2d405c821902d2 0x92445d84cd0996 0x12844f4800c8173) (w 0x9dc02280fc903b 0x270e1d684d8808b 0x2940b485130431 0x144e022827b0536))) (q (q (w 0x214267881d0242 0x2e45fa86bd05ca 0x92445e88bb03ca 0x5a40098b029943) (w 0xa6c05a809f099e 0x9e413a8217042a 0x22f445d815d1942 0x57605b805f0492)) (q (w 0x168404f8b4d0431 0x2c2a581c8bd01be 0x1684022829b0836 0x1af404284cf103a) (w 0x22ec0f280b917ea 0x133a5a6c249117a 0x2d45858ca182d2 0x9d410b82150536))))) (q (q (q (q (w 0x9240ae8b03169a 0x1e120aec05f016e 0xbdc0a98b0388ce 0x208404f87d30432) (w 0x2d3612488bd01be 0x133c40e85131041 0x2e45fa86bd010a 0x92445e88bb03ca)) (q (w 0x328435345138cde 0x85c10a829b016a 0x5745a6851304ea 0x2de02f80b70492) (w 0x133406084a500e5 0x115e22b844282bb 0x2862289c88f099d 0x1e4c409810506e6))) (q (q (w 0x1b442fe89630ac2 0x31845264ca18c5e 0x32b613b8ca584f6 0x6140be8cab0c89) (w 0x22ec2bd80a4995f 0x15362a68cad195e 0x231c2a6829111ed 0x17e41b98a2e8a9b)) (q (w 0x133424884d9103e 0x1b440668105000e 0x18bc1dd829118c2 0x23de0eb88268bf3) (w 0x133c248837d0d85 0x25bc33346c38996 0x2dc0884a2f88ce 0x32b61dd8626816f)))) (q (q (q (w 0x32be0d781a90405 0x181a658c9551499 0xdf42cc84cd0ba6 0x33419f89770742) (w 0x21f423389dc8c0f 0x1c34385816d093e 0x109c2f2847308da 0xc6419f81fb088e)) (q (w 0xe8c1d083cf0612 0xeb4443884f0b46 0x41438185170f26 0x1bf438384b5018e) (w 0x32d60e681429967 0x32e65898cb780b6 0x119400681850e19 0x1c2465c82f70af6))) (q (q (w 0x32ac3864cb98d92 0x2e5c4bf8a5b1977 0x32cc13b8cb90cfe 0x32940f486c90136) (w 0x1dc060497f8d92 0x133425881ed010a 0x25fc387858d06fa 0x195c04d87130e06)) (q (w 0x874413497f8d92 0x75c4bf86c9172f 0xeb4381497f8cae 0x25fe389897f194b) (w 0x3294128857b0d91 0x25fc13a829b1622 0x195c364809b1966 0x2dc02f81110e26)))))) (q (q (q (q (q (w 0x31c4f68aca92ff 0x136413d80449967 0x235440e85f10cfe 0x12445fa8481010a) (w 0x1c3c19f8cb30172 0x1c4c38481d703ca 0x2c42022c249117a 0x19fc0b480df13d2)) (q (w 0x2d4057809f099e 0x22f43848217042a 0xeb402240af8492 0x195c38180af0e26) (w 0x2dc4bf805f0222 0xc3429184d4808b 0xcfc275849d0616 0xe841d183410676))) (q (q (w 0xbfc59040af89de 0x1adc46284670ec2 0x2dc51b8764816f 0x4cc05784d304aa) (w 0x2594147820d0bba 0x221c2e8884f101a 0x88c10f879b003a 0x1a443a685170a32)) (q (w 0x37413781050b9e 0x1a3c3ae80c701be 0x75c330809b0e3a 0x2be40685c0803b) (w 0x26c5268519016e 0x9ec52e88c4816f 0x246c4f5430b8f2a 0x296c0c480590536)))) (q (q (q (w 0x32d44f5430b8616 0x1a4405b805b165a 0x75c04d81e90616 0x12042488c828617) (w 0x87423385d10ec2 0x26c52687f50a2e 0x127629f886a861b 0xcac269c5e50ec1)) (q (w 0x3f43b1805708c6 0x1274135817d0316 0x295436981ed0106 0x1d9419f830d05ee) (w 0x1b4c330874d0616 0x1b4c25a801d03ae 0x4cc17f88ae803b 0xc2e23381b50ec2))) (q (q (w 0x1d842078151073d 0xbdc0c5876308c6 0x146c0b984f90616 0x3b4082869104e6) (w 0x3b606380df01ba 0x118c3b0840f16c1 0x29f413a430b8ec6 0x26c00e866101da)) (q (w 0x1c1402f86610222 0x7602286d30ed2 0x1d92076c1d70b81 0xe2c50c839f867e) (w 0x22d434f8517110e 0x18f43b488c70e9a 0x12446418760893b 0x1d9419f848108ce))))) (q (q (q (q (w 0x12062eb81d703ca 0x85c06f809f0d21 0x1d322e0c8bd1802 0x155a2eecad90902) (w 0x2e40a086bd1282 0x1a4443c80df17ca 0x7942ee82f70fa6 0x1d7c38286610b82)) (q (w 0x92445e80450e3e 0x76088801d00be 0x168c1e7837d02b9 0x11612781050f26) (w 0x7b4022809b1729 0x3841618009014e 0x93c063807b04da 0x31845268006808b))) (q (q (w 0x9dc052827b193e 0x17e12788bb128a 0x29405cc57b1371 0x9ac16181a102bb) (w 0x11402f824f1176 0xf5c0e98c2c808b 0x119c3c5878512d2 0x1d6c303878f08ca)) (q (w 0x75c46380450c96 0x1462022c2f7049e 0x3840828867015e 0x75c063807b04da) (w 0x9dc16081c080bf 0x9ac57d82c2815f 0x2cec16140af815e 0x2bc5268c6104f6)))) (q (q (q (w 0x2be45d809b00be 0x43405780071391 0x2be1278bd71176 0x22ec42d8b5d0149) (w 0x2f5c0d888c7015e 0x116127810d008a 0x2be64184870809 0xb0a2bdc26b037d)) (q (w 0x114303cbf9170a 0xe0c6584045849e 0x255434f481d8eb2 0x2db45d649418706) (w 0x1e4c2d183cf0706 0xfc0e881d312ff 0x1e4c2d183cf0f9a 0x168c1e783830f22))) (q (q (w 0x26e64638a4d0f26 0x27261e787bb0f31 0x27a6425862f0da2 0x26e4526821d107d) (w 0x75c17b89e90136 0x4cc2bd483f918e 0x20340e5820d0586 0x26c0eb851912fe)) (q (w 0xe0c1e7497f97ae 0x231c4bf8a4c9373 0x201c4dc8bae92ff 0x82413b854902fa) (w 0x25fc10e824b057e 0x231c0eb809b00be 0x231c41f89e9021a 0x2c2202fc045021a)))))))) (q (q (q (q (q (q (q (w 0x25fe43f81cf0496 0xe0c4bf8b470ca1 0x17c3378bf90cda 0xdf45434045808a) (w 0x168c3a983cf081e 0x17e526879308ce 0x2c00c805d1329 0x38420784190612)) (q (w 0x9cc063804d12ea 0x93c630827b04ea 0xdf45438517110e 0x25fe3c985a3079e) (w 0x119c1be8a87111e 0x29343c985a3079e 0x1e6202fc2f700be 0x1b84368897f92fe))) (q (q (w 0x17e463805f0c5e 0x9cc16181b915f5 0x12d45578c6104f6 0x29f65268a55849e) (w 0x21fc23a841b177d 0x12d45578a7d10b6 0x1e6242dc1b1049e 0x18bc37086d114aa)) (q (w 0x17c463810d10b6 0x30202fc10d008a 0x3841be807500e2 0x21fc17b485b968e) (w 0x9d4139804d10b6 0x93c02f866f17f2 0x1e3202fc045021a 0x286419c833f1116)))) (q (q (q (w 0x1e243c187910c92 0xf3c23284670706 0x145c3c988870b46 0x231c4f4881d149a) (w 0x67c637485b85ee 0xcfc3c681fb0716 0x33450c833712ea 0xe0c1bf87770c92)) (q (w 0x20d42d18c6b079e 0x14643c98887109e 0x20745268a558a2e 0xc742914a7d8136) (w 0x7dc0b0819f084e 0x12f425c84d509b2 0x1ea419c89751262 0x169c4bb8813109e))) (q (q (w 0xf3c06685a30b4a 0x212c31786df0da2 0x231c53e86d50cea 0x1b844a0875a82c3) (w 0x231c0b087910c96 0x73c529847482c3 0x1ea45a382f710fe 0x32b41c183cf0b4e)) (q (w 0x5843378bf90cda 0x116086804500be 0x23fc02fc41b0149 0xf3c1be8161950e) (w 0xf6c1358980863b 0x90445d831c8a47 0x90445d8160863b 0x2ad40d0894482c3))))) (q (q (q (q (w 0x132c0b480a51263 0x58405a86bd0432 0xc742d687cd1596 0x58612088bb03ca) (w 0x5a400981310239 0x21bc05a809f150e 0x22ec45e8217042a 0x231c0b0831d8482)) (q (w 0x58600e8045021a 0x33419f85971431 0xe0c324878d0eb2 0x156c4b34597879e) (w 0x5940b482c304f6 0x31c10c8931014a 0x213c08481070116 0x165c2d685a50f9a))) (q (q (w 0x334580455b83ca 0x204c19f8a189263 0x168c3a886410eea 0x79446385970ab6) (w 0x231c498875a8ab7 0x1e441c1878f0c96 0x4122adc1e50ab6 0x19243ac80cd14aa)) (q (w 0x2f245e945978706 0x22dc2c3811d133a 0x165c5254931842a 0x231c2cbc2170116) (w 0x3344ab49418ab6 0x1e443ad838312af 0x22c46389410c96 0x4340b0855b042e)))) (q (q (q (w 0x181c00e80450482 0x11600e80450482 0x5045ed81cb0af5 0x5865eb88bb014a) (w 0x15ee0e58c09037d 0x2f5c55a849f1189 0x63c4c487608c0f 0x2dc46281390d22)) (q (w 0x103c05740b78d6e 0x27ac2bd80b6815f 0x4cc3b2860703d2 0xe8c106833f0612) (w 0x1464443880d1432 0x1d3445a869f0a2e 0x26c31e8769118e 0x2e5c0eb86610da6))) (q (q (w 0x2de369866103ae 0xf5c202841713d5 0xce444587608af7 0x9ec62e8c551206) (w 0x181e04d8769093a 0x127419f827b18a9 0x1d943b4809b0e9a 0x2dc33086d30c0e)) (q (w 0x127600e810d008a 0x5f4303c1851189 0x9cc4a0c9eb1207 0x2dc24e824b057e) (w 0x2de00e8045021a 0x1d343cc87cd0901 0x145a0b0c1610d6e 0x1d343cc833f1562)))))) (q (q (q (q (q (w 0x9040b087670926 0x7943b2876903ae 0x5a400941618cc2 0x275413c42bf950e) (w 0x27ac0a0827b183e 0x85c04f869110ea 0x90410a886f117a 0x27c34882bf0ece)) (q (w 0x85c10a886f016a 0x2dc12088bd02c2 0x1143af863d0cc2 0x320a00ec01d021a) (w 0xf746458c23090e 0x5f40c282f71916 0x22ec0ae40458256 0x32c40034045808a))) (q (q (w 0xe9c02240b786fa 0x44407980ef04ee 0x28e43884045803a 0x25341c1837f1096) (w 0x5760d0817d05ee 0xe0c5b681cd1759 0x6243f0898d133e 0x3c41d382f7016e)) (q (w 0x3cc077827702ba 0x11445b8111003a 0xf5c209853481e3 0x2eb43c18789041a) (w 0x119c232880d0ef2 0x29344138519044e 0x1140ae81d701e2 0x7407980ef04ee)))) (q (q (q (w 0x252a078c09b0222 0x11407887110706 0x576425899e81e3 0x15b2078c04501e2) (w 0x16343814161866e 0xafe388870f0706 0x1a84278896518bd 0x89c11187330eee)) (q (w 0x26c15f8795104e 0x3c40ae801d074e 0x150a078c04503ae 0x1e4404d8383044e) (w 0x1d620aec7130dc2 0x12061e782bf8706 0x75c02280f102b9 0x80a022c01d074e))) (q (q (w 0xc9c23186671696 0x3c617b87d90cd2 0x199c20787e3168d 0x329c078815d88ce) (w 0x3bc13b866f04b6 0x74078c11101e6 0x89c5554327808a 0xc9c24ec66d0706)) (q (w 0xe9c02286570ca6 0x3bc13a4045803a 0x13c6088832781e6 0x290a022c01d008a) (w 0x3cc077827711ee 0x94410e801d0222 0xc9c1e44535808a 0x14d600e85350a87))))) (q (q (q (q (w 0x209c364884b1555 0x75c10e801d074e 0x127229ac0450a6a 0x9dc6538b0b04a2) (w 0x195c1d380f301de 0x150c29a86530222 0x2fd2022c01d008a 0x2b64386449d86da)) (q (w 0xbdc1e785ad08ca 0x5a4052817d030a 0x132c1be80b50432 0x12d41248aaf099a) (w 0x9dc022849d074e 0x14d600e80ef01e6 0xf7a2a1c38300cd 0xf7e1c1837f16da))) (q (q (w 0x1c423ecc0670089 0x1143ec838307be 0x150e2a1879087bf 0x1e221efc04507be) (w 0x260c0c282f708ca 0x9dc0a28735175e 0x2cc00e80ef01e6 0x78c29a83df048a)) (q (w 0x61465d40b3808a 0x9dc0598b111626 0x91400e80ef01e6 0x1140f1853507be) (w 0x2ce00e84f10222 0x74022824901e1 0x1f6431340f18166 0x241425e8291043a)))) (q (q (q (w 0x16942d3884f0f52 0x19b44728383079e 0xe9c0f2866b01e2 0x2cc32b866f008a) (w 0x11600e84f1003a 0x114059c10d0791 0xd9c2584045803a 0x1d842bd8a851906)) (q (w 0x8340998139118a 0x1adc5268519101a 0x3c604d81d70ebe 0x3c40c5830b13d5) (w 0x3cc07782771206 0x3c600e80450cc2 0x3c413b82511281 0x11408880f301de))) (q (q (w 0x53443c40f1803a 0x177410c827705ee 0x44405a80f301de 0x78c24e8249099a) (w 0x1c1433080f10da6 0x2bda078c01d008a 0x29743b14145808a 0x11fc27684250d22)) (q (w 0x17c428b84d50ba2 0x19843af8c3d0a06 0xc2e3b384930e0a 0x9144f589830c0d) (w 0x3cc07782770616 0x1d941e4871f074e 0x3c40a281e503c6 0x74022876903ae))))))) (q (q (q (q (q (q (w 0x74059801d09e2 0xd9c1838394803b 0x1632022c4cd0996 0x24d430440b3875a) (w 0x24bc30640f191f6 0x24430040f391f6 0xda45fa4145987e 0xc2e2078c83099e)) (q (w 0xf260a089b50385 0x1c3a1efc40f126d 0x3072212c7030166 0x7b224ec1310026) (w 0xa7c06e80ef1936 0x140e1ee8c8a89e3 0x4ac3f781850946 0x94405c453585ee))) (q (q (w 0x44205cc535014a 0x15a29ac01d09e2 0x20c0c980fd08a6 0x13a40f681a70022) (w 0x107c3f140fd9936 0x6845dc457b84a2 0x196c513857b014a 0x9dc07e83a70172)) (q (w 0x444278829f10c6 0xe9c07e44f1803a 0xa7c13b88630172 0x6457481ec8173) (w 0xe3c07e8a2705b6 0x61428141ed8722 0x32521c8c2f70256 0xb6c1ec8a8308a6)))) (q (q (q (w 0x128c61885ed082e 0x442281c8bb071e 0x2e629a801d0172 0x21b420f83910149) (w 0x15a415c821d099e 0xe9c51383cf0b5a 0x7b414f827701fa 0x196c332829f04ee)) (q (w 0x7429a80b90222 0xe9c64d40b989e2 0x168c1e683cf0e1e 0x293428c8793106a) (w 0x255207ec09b053e 0x18cc0f6c69f075e 0x195c364870301fa 0x2e600e84f10172))) (q (q (w 0x17143b2833f0619 0x7414f8827043a 0x1b4c38f875f03ae 0x2e4330874d0222) (w 0x3c42140b985ee 0x133c20f82f30182 0x1e8419a40fd84a2 0x3f4541800f05aa)) (q (w 0x64c24e84530876 0x139c07581a70952 0x9cc43a886309d2 0x3ae14f832704ea) (w 0x3f600b801301c1 0xc3621f82d713ad 0x7405c80eb0221 0x13745a984728173))))) (q (q (q (q (w 0xa7c0958bc701de 0x133c26688bb00be 0xb5c02e833480bf 0x289c00782d5002a) (w 0xa7c22d8ae709d2 0x92402f405d9176 0x3ae2338b6480bf 0x20121c8c5dd0e09)) (q (w 0x86402e80a502d2 0x92445d805f016a 0x13a202ec0b9003a 0x5a4098405f88b2) (w 0x13a408f84cf034e 0xc9c1398875016a 0x17410b82150f8e 0x92445e801d053e))) (q (q (w 0x13c221405d8172 0x442027c18508aa 0x17c179405d80ba 0x31e4057405f944e) (w 0x320c26786bd090e 0x2be3a18c851126 0x124446a847f0e8d 0x26f42b083d1090e)) (q (w 0x87405e82b914be 0x75c2338743015e 0xc2c09a40b985ee 0x125417b80b90492) (w 0x2e602e870105ee 0x146c20384f918f5 0x5cc08f810705fe 0x9cc43a80c701ba)))) (q (q (q (w 0x1d0c4b7827b04ea 0x197438b84671126 0x1cf4088873b075a 0x17417b874b0e02) (w 0x17602e85b30172 0x1c0c05cc227104d 0x10ee32f87590da2 0x13a205cc0b90f05)) (q (w 0x1e24226845398a6 0x2e44588227122e 0x2e604d846708ca 0xc1226ec29f10c6) (w 0x290c33b830d0296 0x2c3c13b86a907ae 0x297427480ef0782 0x119436c86db089a))) (q (q (w 0x137414f886308ce 0x14920a5c1d705ee 0x4dc09c833b066e 0x20d4106837706f2) (w 0x26c5268519101a 0x1bf438886c90706 0x75c17b814b0e0e 0x12f448c83ce8297)) (q (w 0x15942b387a9100e 0xe0c182c2271216 0x195c329830d8cda 0x10ec00e829f0296) (w 0x4920a5c05d03ae 0xadc11a8231051a 0xe0c0f6443b8572 0x52e0a5811089e3)))))) (q (q (q (q (q (w 0x1496232844d0ea9 0x14d62b48a7b15b1 0x1e222bdc52505ed 0x181e23285dd889a) (w 0x15bc29382d11589 0x28941f085b70b72 0xea427384910972 0x17ac1e783a70756)) (q (w 0x119c29a85930b5a 0x15ec30385b78706 0x15ee14f8b0f05ee 0x1ade232844d0e19) (w 0x1e86232844d0cd1 0xa7c58786b70af6 0xc4c221457b85ee 0x7942bd81108fb3))) (q (q (w 0x52e00e805d0296 0x21d40d3844d0325 0xc9c14f84e904e6 0xcbc0058a988af7) (w 0x20161eb8a3d0b0e 0xde426082f515a9 0x1d4c3d185930bd6 0x39c62681330272)) (q (w 0x18ec04d8383044e 0x197c3ac86d10e06 0x742bd811081cf 0x91436241398296) (w 0x15ee0c787d88297 0x1f6645e87c70d19 0x1e82421c29d009d 0x52c10b45b78b6e)))) (q (q (q (w 0x21e61d789568297 0x13a424883a70f71 0x214c4f148f789ca 0x246638288fb8da6) (w 0x2c3c497c44d1189 0x9144f5493583ca 0x9cc2e084e9034e 0x96c40d8935064e)) (q (w 0x198448c811109a2 0x4e602e801d0272 0xf3c06b838902c1 0x24c3c98807020e) (w 0x22c42b08567012e 0x1b3c42381619216 0x1c04343873f0e2a 0x17063a583ad0e92))) (q (q (w 0x12445da83d712f9 0x13541478a049037 0x1d0c3a2881b09b2 0x1cfc38a846708ca) (w 0xf3c1c483370e96 0xeb429a85ad0bf6 0x1c042e0881b8e96 0x35c2b645c18e92)) (q (w 0x25c0498793020e 0x22c42b083ab0752 0x1cfc38a890b02c2 0x1974380873d0d0e) (w 0x1cec3a486cf108e 0xc9a049c05d0272 0x113422584e903ca 0x119c23287430e8a))))) (q (q (q (q (w 0x19742e08111053e 0x17409c873d0e76 0x293202ec09305ee 0x1a141394093906e) (w 0x4e63ba8c46812f 0xc9e5e9849d0881 0x2f1a2e0c29d14c5 0x47410a4685853a)) (q (w 0x25060068013126f 0xbbc17883c71065 0xbc65b4878285df 0x19ba4a5c29118c1) (w 0x124070494d96ce 0x586113816092ab 0x3f413c4957875a 0xed42bb40fd893a))) (q (q (w 0x2940a543b58772 0x25961418aec8773 0x259e37586d10eb6 0x1bcc37a840f1645) (w 0x1e144c4878a9303 0xe8c0b982830612 0x154c443826904ca 0x260406c87df0a2e)) (q (w 0x75c0f5800b02aa 0x4ac17b846508ce 0x1bcc63e86f49303 0x127c2f28c229307) (w 0x129416d84ab035a 0xc2419c848d091e 0x145c44383a30742 0x26044c180d90fbe)))) (q (q (q (w 0xbdc23284670256 0xce45e9848e9303 0x1f7c28b88870742 0x119c4c180a501b2) (w 0x327a4c1c2f708ca 0x26044c1425184a2 0x260605b82510992 0x1e2c1ef82d50f65)) (q (w 0xeb43be888f0f0a 0x119423389671302 0x27ec416498185ee 0x1bdc36e878f01b2) (w 0x874267498d92ce 0x1bcc04d840f1162 0x27b43ef499d8d8e 0x119c05b899d01b2))) (q (q (w 0x174413f811a933f 0x76c28b88b10f2a 0x1a9437087df0136 0x267c1d6877b0df6) (w 0x12d44c0898d067e 0xbdc232846712ce 0x1b4c4b286ec8237 0x17408d89658ed2)) (q (w 0x14942f287529303 0x20d41e6498d88ce 0x1fc28c837d0dee 0x1bd404d8a4d133a) (w 0x2f0a4cec6c70de6 0xc244c18c23093e 0xe8c2648251137a 0x260e25182f7016e))))))))) (q (q (q (q (q (q (q (q (w 0x308c3968a831379 0x20cc4df891308b2 0x11942518983074e 0x29bc3c3498385ee) (w 0x6cc13449b58f02 0x26c0ed81b3841a 0x944549857293ab 0xe9c4ea80070db6)) (q (w 0x260c4da833f133e 0x14642a98887101a 0x267406c87df0a2e 0xbdc2338465131a) (w 0x24bc26949838322 0xbdc4c184d388ce 0x1740c889810222 0x25341418a2e9303))) (q (q (w 0x1794333499d8cde 0x26744cfc4670f42 0x26043308655133b 0x1d4a4c0c05d05ee) (w 0x119c375875b1546 0xa444b749d785ee 0x27b637d86310de6 0x275c4f688a70851)) (q (w 0x28e646382f708ce 0x2754322807f1155 0x154c40682811152 0x1f5c28b85190f36) (w 0x1fe06c846508ce 0x1be437d83831345 0x242c3c84a4b8d8e 0x1e4c2b0879b0506)))) (q (q (q (w 0x294e04d89670f3a 0x19b43378383168d 0x1b84425882c94ab 0x292c52a896714a6) (w 0x259433049678322 0x22c24b2c19112ce 0x269437c4967844e 0x292e3638655134b)) (q (w 0x2e24b3c9670eb1 0x1e243c6880503ae 0x119c3bc86070f06 0x9ec4ea890b08ca) (w 0x145c2a980d90f36 0x1e4c2b08519101a 0x2e604d89670fae 0xe0c11387a10f55))) (q (q (w 0x209205cc0b90cda 0x8d41d5879b8752 0xae41e7827d04fe 0x1e4c2b085a3056e) (w 0x194c36f884b0fbe 0x1b5433a86cb0da2 0x246433040b98172 0x4444b28a4b0172)) (q (w 0x1740c8898105ee 0x1be42788630900b 0x26061ef870e9233 0x11944ea870b0e1a) (w 0x14642a9880d08ce 0x195c06c87d70a2e 0x1b2437f87090e06 0x2f0c5d3870e9497))))) (q (q (q (q (w 0x1adc4ea870b0e1a 0x154c406846708ca 0x1f5c38985170a32 0x1c0c4d1865701b2) (w 0x1c441c186e305ee 0x1b8c36482f71496 0x17440287050322 0x6d40b98af2900b)) (q (w 0x52424386f10a72 0x85c25885ad0266 0x2d41c783cf0432 0x103c64184cf06fa) (w 0x119c23286f30dea 0x1bac37d83ad0492 0x1bcc53786f49347 0x268c4eac46708ca))) (q (q (w 0x268e02e880505ee 0x1d4a4f6c46713d9 0x10a4525c467081e 0x294e233888f0506) (w 0x1ecc50482d51505 0x119c3a9875514c7 0x298c3c54a7d88ca 0x29f406c895f0f0a)) (q (w 0x85c25881d7090e 0x133c26580b5071e 0x119c12488bb14a6 0x1e024afc2f708ca) (w 0x6d412e8a37081e 0x145c28d85d109f2 0x2e043ef85510266 0x13344368a4b0922)))) (q (q (q (w 0x9762338249099e 0x13a4541844d0e59 0x168c1e783a70d72 0x1f7c2a8879304f6) (w 0x257c12e837d131a 0x92445d82f708ca 0xe3c16d85ec84bb 0x22ec43684a30b8a)) (q (w 0x17412e81908b8b 0x275a12ec9a3100a 0x1ae646388a70aa2 0x199a4afcae7144d) (w 0xa9c5e349d7981a 0x268c12e899c944f 0xa0c2a8425d85ee 0x134c3a682490ed2))) (q (q (w 0x974376880505ee 0x97612e866100ba 0x19e446fc38311bd 0x2e024d1c6ef0dca) (w 0x2a4c3788149048a 0x1bdc2be83a7165e 0x268c37d8a53840a 0x119c23286f30dea)) (q (w 0x1bac372867905ee 0x5b40ea49a38706 0x6444d186f894c7 0x268e12e880500ba) (w 0xae41e782350f35 0x1e4c2b085a3066e 0x1e443ad83830fbe 0x9fc39b877b0d4a)))))) (q (q (q (q (q (w 0x31b23cdc28304fa 0x1c643ad80d10706 0x41c3ac874f0d16 0x159c3c988070fbe) (w 0x1e5415b80990ac2 0x5245c040d18f36 0x2c3c15383270f37 0xc9c1538bcc94fb)) (q (w 0x1d541028a7d048a 0x119c3a885250ea6 0x81453e4a8588ca 0x1de430387830f12) (w 0x2092303c46508ce 0x1134395869b0ede 0xe9c1d583a909d2 0x181c1c18235079e))) (q (q (w 0x1e4c2b085a30572 0x9ec13e827f0fbe 0x9f617b84650aa2 0x2a1413e821d1925) (w 0x344402811104fb 0xbdc0c8825d1346 0xe9c2be460780ba 0xe0c22688ab09d2)) (q (w 0x18a43248645040a 0x9ec14088a90c6a 0x1e4c10e88ce8d37 0x1d7c08887df14fa) (w 0x814497874d0dda 0xbdc46284670ec2 0x1d34218876900ba 0x201402e86070dda)))) (q (q (q (w 0x2f0c322460784ba 0xf941f084b8904b 0x9ec4a98a7c87cb 0x244c27486270922) (w 0x19ac2be83a7075e 0x1e84333866905f6 0x193432f846708ca 0x19b41c186650cb2)) (q (w 0x64417b8a550973 0x181c12e880500ba 0x11ba12ec6070cc2 0x2af4267460782ca) (w 0x85c10a87c7016a 0x5cc64b48a98492 0x75c26782691506 0x119c38588a9081e))) (q (q (w 0x22a612486ff0e12 0x1c32455c32f0811 0x154c06c84651152 0xbdc38187df0a2e) (w 0x17412e86e3100a 0x1fdc2098326900b 0xe9c385870d1526 0x1adc1e7846708ca)) (q (w 0x20b43c987130b46 0x1c1438481110fbe 0xe0c37182f70e06 0x1740c888050e22) (w 0x97432b825d0e0a 0x320c248832080bb 0x87442785610b46 0x145c3c9828f0516))))) (q (q (q (q (w 0x29343ad87951162 0x1c64368898d0136 0x44617b84670ea6 0x113c3ec80151505) (w 0x133c3fb85e50616 0x1d4c3aa81110492 0x119c39d87511496 0x239a088c2f708ca)) (q (w 0x158410682b703ae 0x97628c8793101a 0xf3c05b89fb0a25 0x41c3c985a3096a) (w 0xbd43d9878e8517 0x133c1be899b079a 0xeb43c2888f0f16 0x146441a809b0516))) (q (q (w 0xeb44d5428f820e 0xa3c449874b099e 0xa3e08387930b46 0x1a14274844d1541) (w 0xe841be83a704a2 0x26c4da833f079a 0x119c14784950b8a 0x20d428b888708ca)) (q (w 0x158415c821d0a32 0xa3e17b81070f26 0x1c190c40f099d 0xae410e828f0db2) (w 0x1e4c2b082f708ce 0xadc088827b020e 0xa3e08387930ac2 0x31ac27585010075)))) (q (q (q (w 0x97441a8115026e 0x31c04d8a4d0a32 0xee57c80d301ae 0x87401d8495015d) (w 0x9d417b84670572 0x327201dc0c704f6 0x12543a280af030a 0xec2b08793149a)) (q (w 0x2a413d827504ee 0x31c17b846508ce 0x1d2c1d6896e8077 0x1e5404d84950e86) (w 0xee17b84670076 0x290c5e9829b04ed 0x1c20782511586 0xec17b84670db2))) (q (q (w 0xee088828f018e 0x2fa42c388750245 0xc2c13a40d383ca 0x9242338b4d0f0a) (w 0x1e4c2b082b704f6 0xe8209bc2f7020e 0x1dfc452844d0d26 0x7543968c8e84bb)) (q (w 0x11d42f287f70d0a 0x133c1be83cf074e 0xc5c09b825d081e 0x167445d846508ce) (w 0xadc13d85350b5a 0x92408387930ac2 0x224c608413785ee 0x9ec0698137092a))))))) (q (q (q (q (q (q (w 0x41c3c98561056e 0x92445e811108ce 0x29742d5413785ee 0xc2c276825d8efe) (w 0xbdc232846704ea 0xa3e12488bb117a 0x1dfc2d581e50a45 0x13b40458c07042e)) (q (w 0x22f413d829b0f2a 0x16bc52e87868617 0xc5c51b8494862f 0x13b412e8c830922) (w 0x34c13a828f03ae 0x175c09b80c70616 0x92445e88bb0a6a 0x119c23281110076))) (q (q (w 0x26c368403b85ee 0x1b444b381378e76 0xe0c4fd884a84bb 0x1e42147c3ad079e) (w 0x1eec147430b9352 0xdfc1a3428f820e 0xf3c08a83831096 0x1e4c27c85a3036a)) (q (w 0x1b7a08ac3ad0a36 0x1b5433a86cb11be 0x9dc0b98115149a 0x45612e828f018e) (w 0x1b6c1e7844d0d25 0x66c0da428f9096 0x1ddc35082930402 0xa3c4858af909ba)))) (q (q (q (w 0x168c15c82b703ee 0x146c3c984f90ac2 0xc2c23280e504b6 0x4fc0da4201822a) (w 0x14e40b9852f046a 0x16b413b8a1f11ee 0xa3c0638099089a 0x1b2c42586df0db6)) (q (w 0x293408381090cea 0x119c08a830b0402 0x13a208ac25d08ca 0xeb43a5813f889a) (w 0x1d243a28161074e 0x1c5439f86870d9e 0x45612e8465022a 0xc2c04d83ad1721))) (q (q (w 0x1d244ab874a836b 0x1c5439f86870d9e 0xadc2b38807036a 0x45413d829f0f2a) (w 0x22c1dc411584ba 0x9143d588b108a2 0x1d541c18067043a 0xbdc23287590ea2)) (q (w 0x127c1b98a2a80cf 0x8ec10e88d91162 0xdfc01f87790f12 0x16741d683cf0706) (w 0xfe17b85350b5a 0x1a9c205845108d9 0x87412283830982 0xfc2a187910f16))))) (q (q (q (q (w 0x14d42f5846500ce 0x1494349403f85ee 0x114c3c140678902 0xa7c43187350bba) (w 0xe0c2db85ca836b 0xfc14f8067036a 0x14d42d6846508ce 0x268400b403f85ee)) (q (w 0x7941eb8c4f0b0e 0x1d1440d829f0896 0x1d0439d87430e92 0x4542328467007e) (w 0x153201dc2f70076 0x223c2fc828b018e 0xfe25780b7099e 0x18bc37080cd1941))) (q (q (w 0xfc10e88b10136 0x12a4037403f88ce 0x4fc322406f899a 0x1c05b81ed074e) (w 0x1e4c3cc40b786fa 0xae404d85610c5e 0x14fc05b41159162 0x45410e806f000e)) (q (w 0x1742328111007e 0x1d2a01fc03b05ee 0x158415b82910b66 0x1cec31c87990f26) (w 0x27a201fc03b007e 0x317a05bc62f075e 0x192414681ed09ea 0x1e5439987770d42)))) (q (q (q (w 0x26c1138223043e 0xebc0b0413f822a 0x1cfc34387490c72 0x97405b813f0e2a) (w 0x281201fc03b007e 0xf8c0cf82910c6a 0x223c24884d509b2 0xdfc19b84cf099a)) (q (w 0x58625783cf06fa 0xebc3218a6f0c89 0x584037837d079e 0x92417b846708ca) (w 0x17ec2d6811102c3 0x1d2a088c2f70a6a 0xf3c4a5837d00de 0x1cec31c83af0f32))) (q (q (w 0x14d42d682490222 0x9ec033411185ee 0x3243c98561056e 0x18ec24088c7076a) (w 0xbdc3a7868b0e32 0x1fdc0b6832680cf 0x192c421844d104a 0x1904324864511be)) (q (w 0x119431a863f0c52 0x1e241eb895a8193 0xcfc1c1878d0f06 0xebc1d083cf0672) (w 0x119c23280c9019a 0xbdc29a85ad0b3a 0xbdc29a85ad00ce 0x15842ba843a8193)))))) (q (q (q (q (q (w 0xf3c3c98389066e 0x1d2431c83af0f32 0x1c5439f86870e76 0x14d42d681110192) (w 0x17401d803f05ee 0xb6c16a84028077 0x2fa40918586807f 0x313c61140c983ca)) (q (w 0x3410d829b02a6 0xf9c0918245013e 0x37c06e85870192 0x22f449840c983ca) (w 0x2c645e982450942 0x79406482750536 0x6d606f8c748223 0x30c05f836b00e5))) (q (q (w 0x3f605280fc80e7 0xa6c13b81a501e9 0x87e14d8b348403 0x88e13a8a5d0fc1) (w 0x1ce04f80730f8d 0x8ee004800b01c5 0x97600b801301c5 0x46e01d811b0321)) (q (w 0x2f4c0098c2d0b55 0x2082145c00d002e 0xa36346867b0862 0xa3e1f38c2d0ed9) (w 0x46e08d803b1305 0x2a0c1798419099d 0xc2e15480fa8527 0x2a0c14980850189)))) (q (q (q (w 0x1aac23840859176 0x1244ca40c5865a 0x8640628a410646 0x179455e81a9135a) (w 0x15422e846d0956 0x4ac04282e705da 0x8ec62482491176 0x216124808480ab)) (q (w 0x263c10a84871701 0x320c4b481d502ca 0xa4e03d87da818b 0x21417380c51329) (w 0x11c411d8c4900aa 0x92414980e30092 0x15608d803b00ba 0x17940d08c971845))) (q (q (w 0x214176845d0956 0x31612488bb05ee 0x3c00a80190519 0x11cc531846c851b) (w 0xca4195830a862f 0xa340628085062e 0x107c05289ac810b 0x31612488bb082a)) (q (w 0xec02e80550109 0x84c06140558236 0x12a41798415135a 0x92445d8a83099a) (w 0xa9c1e18ae4810b 0xb5c54d8c208187 0x2e02146c2db002a 0xa9c06185c5010a))))) (q (q (q (q (w 0x2afa042c2490256 0x2a0c26784cd018a 0x2e02061c2491176 0x316267886d02d2) (w 0x140c5c081491329 0x8ec45d825d018a 0x38c024804d08e2 0x472024c2490526)) (q (w 0x3145c08013001a 0x2502062c8bb10da 0x5a461840e3814a 0x2c410b821903de) (w 0x1284093805301ee 0x92445d80c501c6 0x27405f40538786 0xb9c02480530106))) (q (q (w 0x92414680850186 0xec02e805505ee 0x48449b40498236 0x1bc03f800680a7) (w 0x87408a400793aa 0xbdc02e898d000e 0xec0248a390322 0x1ae425789ec800f)) (q (w 0x18ea02ac24905ee 0x15842d181610fa2 0x309c28b8793109e 0x1c02a82f713aa) (w 0xec0c8805d0092 0x1264b282f6800f 0x64405c89a50d8d 0x2da024c2f70092)))) (q (q (q (w 0x64417b80e7027e 0x237c37c40498092 0x1b9437786fb0dd6 0x294a02ac0d10cf2) (w 0x1be437986f50706 0x1be33c86e50dd6 0x19a03fc27d05ed 0x15842d182b70d36)) (q (w 0x1bc03f8c270f26 0xbdc233846500aa 0xec0c880070092 0xee2098474800f) (w 0x2cda024c29d189d 0x320a02ac455054e 0x22c410e8067981e 0x1d841ef84d3081e))) (q (q (w 0x1d7c17b8467118a 0x1b4c04d87670e3e 0x19a037c0070e7a 0x134c3b08067881e) (w 0xbdc003824908ce 0x1bc12488bd01a6 0x1be003876704f6 0x1c39e86d315da)) (q (w 0xe443ee879480ff 0x924037873d05ee 0x1be03f80070ece 0x1fe25a800711f5) (w 0x9cc4d0818513d5 0x28dc23e81d707a2 0x4443b2833f0926 0x175c3a684b50ed2)))))))) (q (q (q (q (q (w 0x1cf423387610a6a 0x30040648b0e8107 0x12d4041892f126a 0x28fa041c2f7118a) (w 0x1e544f5808b048a 0x1d84041827b0536 0x1a42041c2f708ce 0x22f4039892f0af6)) (q (w 0xae4148821d0ed2 0x1e643c985611896 0x17446280830c7a 0x1cf4037807f0e9a) (w 0x374348406f800e 0x10c43a6407381be 0x139410284ac80ff 0x119c462892f0ec2))) (q (q (w 0x85c04e85868107 0x20c26982f6810b 0x1bb417b807f0ed2 0x1d3203fc00700de) (w 0x1bb403f827b0852 0x802003c00700de 0x189c1458371125a 0x9444de893b043a)) (q (w 0x28bc1be87e30522 0x25343378665168e 0x19a417d840f0ca6 0x1944233866708ca) (w 0x197452a800700ba 0x1c32a80070ca2 0x19744cf830c80bb 0x2e92037c0070ca2)))) (q (q (q (w 0x1fe27284e70872 0x174003806f0ca5 0x9240ae865c80df 0x295432e40838cde) (w 0x1682041c0830163 0x52c05bc09f013a 0x1f5462781e5031e 0x2e43d08b0e8173)) (q (w 0x20c4318b15133e 0x1bc32a80070ca2 0xeb43c2406f800e 0x89c1c184c08107) (w 0x5400c85aa8173 0x30e14d8b0a817f 0x1922062c1a915d5 0xe0c43b40c991a6))) (q (q (w 0x189c45f83af0cda 0x1c068c65f0cba 0x39e14e829f04f6 0x4c00680170b61) (w 0x1c07386548223 0x28ba02ec05d00de 0x19bc13d829b195a 0x5945fa821481cf)) (q (w 0x94423a84cb071e 0x1bc06182490836 0x39c156800700ba 0x2c4003865100de) (w 0x34202ec0070ca2 0x17414e829f04f6 0x1c32a806f000e 0x6444ce8a5480bb))))) (q (q (w 0xc14329406f84b6 0x19b412d81910706 0x1c328806f133e 0x2674328406f80ba) (w 0x772068c05d000e 0xe74012806501b6 0x204c24283cd0742 0x241419f85f11076)) (q (w 0x19a41d682fb0cd6 0x119c232865f0cce 0xa0c012c3830c9a 0x1944068866d0cde) (w 0x17412d8191000e 0xcb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,864786796234940447),(6,125355869667463),(9,125355869667467),(11,125355869667475),(13,1053922586415644778),(14,1135009921240342615),(17,12483739734),(18,309521583406448607713858805790),(22,1040455770549117063),(29,15503589545),(31,15571148995),(33,66498447197157976790245524),(34,1121530462466408600),(35,13624508557),(36,9335147005211651268781),(37,96768768655499),(39,9335110950576108970140),(41,7158165463545855164550),(42,9335174031210683146397),(46,7084333434758779904058),(47,76472970760795992041685149),(50,9298023799945849217089),(51,1135044011537260728),(52,8412557564211637756043),(55,58035376137024715138801729),(57,842259452384034912),(63,9335151513212546416811),(65,9298194897145512566875),(66,8966135534505979953305),(68,9335110913735824777272),(73,188572083085343),(75,8633923006042299809964),(81,12215058583),(82,125356339462312),(87,623997042221324241890548957270),(88,1135043452049154078),(89,37783175050993312446734358),(91,824242854582894622),(92,113643491624268673533354039),(95,126456924520550),(97,851283145185796126),(98,1548461),(100,9150404801458388541468),(105,8965964399369474465938),(113,68915929883497410558492818),(116,1292583674616979482),(117,136904834408478),(118,1396214301983170582),(120,1116992773347090489),(121,1116998270905163831),(124,14564303000),(126,1026923530921771164),(128,2213875024314985824278),(133,15772164269),(136,1026915284316028956),(139,10994736874783114616842),(140,18943527341844850648433164718503567378),(142,873790146729820294),(143,873792345753075846),(144,873796743799586950),(145,124804368777350),(146,14905419600110310195234),(147,873791246241448070),(148,873793445264703622),(152,13087637672),(154,15435743279),(155,100061598179351),(156,133052451061874),(157,14351810109017361276934),(158,14352026281799475060742),(161,792729753027199111),(162,819738700904062999),(170,819750800968704134),(171,1035927981531660455),(172,73148498426726920123383975),(173,1035927981128999046),(184,1040432681274704041),(186,11677786198),(187,19647258443769737267003439),(189,197919140266024),(200,12886425686),(201,1053937981860438154),(202,1053944578930204810),(203,1053944579064422538),(217,777520038599202472565867233302),(218,842259452384034902),(236,100065759379479),(239,11289920813158069854226),(240,11289920815357093109778),(245,102266796662930),(246,29319808829440772280672285),(247,133053390676114),(248,1139516821147680944),(252,14020088496554242416693),(253,63140865398124028221031242144504447042),(257,136905037242544),(258,9335147005214604083374),(271,842268248611438731),(272,601709892007830704716929941672),(273,601709890642780653209114591366),(276,8458366497383650357368226083987487),(277,1139544311153205436),(279,1441187618846318617),(285,12483518599),(296,136903694557337),(298,96218677297287),(304,15704178735),(305,8458542304514273450104985848602655),(322,1121498024323154006),(325,75264044806059078918144102),(327,9187509973089260994662),(344,2398346976348290105366),(345,1062978718233125037),(351,1116946039942357079),(368,1805998431794724930),(373,16711983256),(375,16980418716),(376,136355147202680),(379,1425454),(380,179227241013254),(381,133606435250206),(382,111064164450439),(384,127008761110663),(385,1094503917571219657),(391,1486246156249423882),(394,128656552321162),(398,75262753556496865591304345),(400,136904701575352),(403,1062978719977930920),(414,4612122900030191558685),(417,2213875028713032335382),(418,12470512451469814947858),(420,4464634531228745654297),(421,14228807826),(422,16242073746),(427,1058470170803429515),(431,14564352151),(432,14832787602),(453,1032515441575152628765896966170),(459,396364600662286361),(463,1089923892489412691),(476,8412539550912639869078),(478,307039356319764441765379588124),(484,824254950418858126),(485,1094477526070509718),(486,12618090910408166268950),(490,197919139815464),(492,15705358563),(493,16242229475),(494,16242262243),(495,616567590478671137136885285038),(498,206716307021912),(510,14020088509751603503195),(512,1044962122311000233),(518,931043344219167655751412547668),(528,1117020816129196200),(530,599221012065588471227155480598),(533,69293514628534381390676508779802746962),(534,7708172341677700124820318760296474),(535,127558852468871),(536,562999985562935327),(537,1139539913844588713),(538,27506309415048039130251290),(555,1058458625931321514),(560,869296444452053046),(564,213862125977646),(571,16980582593),(576,12987624773931600920663),(578,12618090910408166268998),(586,139104931725359),(587,62476231120297846563905720427876024386),(590,125355869692072),(591,129206173704365),(592,100616656593031),(597,9187505485983650283693),(599,138548934877277),(600,138554908754132),(601,138555110105300),(604,5132063704205160723183235833913374),(609,1585335794821455960),(612,16711983320),(624,139103053521072),(625,139104597278893),(629,14351864145614343323654),(631,14315123789751604543522),(632,36573585121568230725640221),(633,8929061902373466005673),(634,15089887040847405711394),(635,309521584070576447955929595929),(637,3514655),(638,3547451),(639,15570837679),(644,3318037),(646,3449113),(647,3547417),(648,139104597401788),(650,37783396492985339442855992),(654,8523269561548874842287),(655,194071923007513),(656,1425511),(658,139104126451759),(659,1769969634775760962),(660,73449401725068866288173190),(661,6457108103609828458526),(662,96768768688267),(664,4243161012903637934105),(665,2711851),(667,136355079839911),(669,3186995),(670,34760011924705551143452694),(672,36272091640008663909163026),(675,106115489964192),(677,3547447),(680,55617339620467223978008607),(681,3416379),(682,4464580488581227995158),(683,7158165463547868733606),(685,343045835839143402259946763188744267423775),(686,9150404784419448447030),(687,80273610948675),(692,3547457),(693,7158165463547868733609),(694,247613398103490317664657686534),(695,3187015),(696,1787984033285242946),(697,100067102228534),(698,1824012830304206914),(699,1837523629186318402),(700,80273610948709),(701,129758144192651),(702,2332729673507802052770283804704802),(703,3911160149773751246858),(704,1121502422637977753),(705,3187027),(706,828762948562706567),(707,133605830836370),(708,1121523315976634537),(710,34760196396652087829258262),(712,1020159311048953521966351392824),(714,11437373169657520209951),(715,41209800285839321300745211057571291167),(717,3514715),(720,80273610948638),(724,8707921672960638042284),(725,1035908187906162790),(730,3481959),(734,6752197464743073595478),(735,869291496448458905),(736,1139539910891774106),(737,940872213068874027727917318210),(739,1116972981198831736),(740,9334921798841869369497),(742,103915594293390),(743,3209985700644520189978),(744,3416435),(745,3449203),(749,34760233285634986286137366),(750,1139547061072363626),(751,11585118278274758623261),(754,16712040679),(755,1950108670390165526),(758,134156727894228),(759,1099011912359174291),(761,157240564899862),(762,10551947485560669724697),(763,1135037413930401964),(766,4612122915974116999197),(770,684627416971264024),(771,129757942718631),(781,94569275523096),(789,1441187618846343197),(790,27808651491857247890653210),(795,8560316192426536009922),(807,14832738480),(824,1121523865061171369),(825,414381199000330266),(827,819735405792378934),(829,837749804301860922),(831,864771402066083904),(833,252231819058208793),(834,139102986395821),(836,11544100950),(838,80273610948698),(840,80273610948704),(842,64080595611984007657504902),(844,157236001497113),(846,1896081970556502072),(847,10551947485560401289245),(849,1121523315305160857),(851,138550009200764),(852,1094478076094660755),(859,1139541010738053167),(862,138554908754137),(863,9298280542513307263160),(865,75264192388991924780367901),(866,1026921331898515606),(875,1049465169229701254),(888,102266125484090),(913,1040455771153162409),(969,3383583),(970,35738154688534),(971,176473696845846),(972,157236269932573),(973,8929264565456276480169),(974,1288079525166702614),(975,1288165845353037846),(976,139104126099486),(977,29058670648),(978,96218677321867),(979,102816283074587),(980,3449209),(981,1062916038419030072),(982,1445722008624889912),(983,544999333566095416),(984,837722313356206107),(985,1094503917638443206),(986,139103992946857),(987,1950106469487820825),(988,4464634536726975152184),(989,2892063),(990,23689682966),(991,3088695),(992,136904701657289),(993,207262304403512),(994,100617260703894),(995,101167352135815),(996,15839617219),(997,100615380738099),(998,3547423),(999,1058448728514674830),(1000,175926223003677),(1001,828762948495417479),(1002,1094478076094898346),(1003,10551947485560669921311),(1007,157236270161951),(1008,8965991420966902775942),(1009,8560117965864955469854),(1010,1292601819042373720),(1011,133605831123122),(1012,1441220604597854264),(1013,139104932913325),(1014,157233854013465),(1015,139104596893867),(1016,562985691508981786),(1017,139103993389225),(1018,252231819058208790),(1019,16980467944),(1020,1044962122311065775),(1021,75263971064079190686351406),(1022,139103993348298),(1023,37783396492990289057349692),(1024,1139513522008596634),(1025,80273610948694),(1027,3514721),(1028,2892097),(1029,106115221495968),(1030,3449143),(1031,4612208486566060326968),(1032,25569009724),(1033,3383643),(1034,3579082731499056414794),(1035,12765583798204147130397),(1036,2580767),(1038,74956979898837958065053727),(1039,37783211917454912755327005),(1040,1134987379708313724),(1041,9298028310144627245212),(1043,391843957598208031),(1044,3383607),(1045,116009685147786),(1046,4612122917624927969311),(1047,2810167),(1048,1292563883072208918),(1049,16980418780),(1050,3449175),(1051,2810143),(1052,3579060201952221806617),(1053,3383639),(1054,3088727),(1055,41875712382706423504402403547260051487),(1056,1292563332980850710),(1057,1139539910891774108),(1058,869298093920985248),(1059,1116998272918667321),(1060,1040432131183337622),(1061,136351656386614),(1062,2892119),(1063,3416445),(1064,23018872888),(1065,1116998272918749241),(1066,11548112178695171801122),(1067,869298643810304046),(1068,7121285487298574753916),(1069,5111781293392399112519028918902815),(1070,3247018808625449877526),(1071,1747451636638908482),(1072,247615514129579597171806781446),(1073,16980418748),(1074,480377561656164984347566645382),(1075,846779546028261515),(1076,1040428282691272873),(1077,103366643761299),(1078,1139547611231617208),(1079,869297544769192109),(1080,133606032556210),(1081,1139516821147631770),(1082,103366643826827),(1083,436899747295928380),(1084,3579078226246335963158),(1085,1058448728581857446),(1086,1062978718233223343),(1087,106115490054319),(1088,1441218405574606903),(1089,1139547611231699122),(1090,1094504467595583658),(1091,3416411),(1092,2842967),(1093,1094503917571162290),(1094,2066283061724846440470),(1095,1135044010932404326),(1096,1139547611231748312),(1097,136904834859094),(1098,127006881996969),(1099,139101174341792),(1100,126457260597382),(1101,15839240365),(1102,209463475404888),(1103,1040432130981437511),(1104,1040432130981970062),(1105,1035891143059628115),(1107,1134992872366907451),(1109,127008761274534),(1110,15503745190),(1111,136904701427878),(1112,35737886253078),(1113,783706608773414958),(1114,85768349671451),(1115,138555110088899),(1116,102816149790859),(1117,16711983288),(1118,842274297670213779),(1119,139104932429854),(1120,57128644878783260614418486),(1121,15704260655),(1122,15704899680),(1123,16912711773),(1124,129206173802669),(1125,11585037196439035699226),(1126,1116994424628682904),(1127,27649384504),(1128,20871389240),(1130,3383667),(1131,12416581801),(1132,864792845160399020),(1133,851233662061707329),(1134,9150454358654328242328),(1136,1896143544348737592),(1137,13872496542762679066649),(1138,1135043453391888414),(1140,4612122917624928018491),(1141,27649384508),(1142,9150639008432972570679),(1143,4464580488031405129753),(1144,21139824700),(1145,8633913992245169733770),(1146,175930249584699),(1147,76473265800571343117942840),(1148,37782510941183411803840543),(1150,9298028310144627318940),(1151,1121502422638190765),(1152,6863008486290155315225),(1153,102815948431456),(1154,14020088512500852293692),(1155,3121467),(1156,129207784136843),(1157,175929981149239),(1158,139103993348266),(1159,1058448728581857422),(1160,139102985822269),(1161,139104597401820),(1162,864757652734271518),(1163,1116999922856960055),(1164,5030498142551914469797416998985759),(1165,96218677321870),(1166,11585073225236054728730),(1167,106115490046121),(1168,15839584457),(1169,6862977020473640075402),(1170,869298643206905942),(1171,3579078226248617910301),(1172,1693481561116835896),(1173,1139544860908855483),(1177,1026942225639629000),(1180,1116998273120706712),(1182,13872496542762007986201),(1183,113643639274792352479641625),(1185,1094477526070542490),(1186,869297544030929050),(1187,10201538649),(1188,1950091627960090650),(1190,138544975421470),(1191,12987070842172886155325),(1192,136905573990569),(1194,85772310036623),(1196,1288077324264357913),(1197,1094498968359362743),(1198,2842911),(1199,76473745632148873874522269),(1200,1292566082363932698),(1201,1441220604597829661),(1204,16711999664),(1205,869298094524833945),(1206,3394610777814538117142),(1208,1135043453593067613),(1209,1288061931101593622),(1210,12765709902292852490266),(1211,3579082731499056414746),(1212,571996609764109550677930729494),(1213,1058448728716075162),(1214,1099011914909311159),(1215,22746771507434624178971743028409196716665705062429),(1216,41376988307059578766445835016628748352),(1218,869297544769020057),(1219,1544765462205054998),(1220,1094503917571096746),(1221,1396214294534086678),(1224,1139516820946133145),(1225,1121530462130856089),(1227,23018594326),(1228,396364601467592726),(1229,3247018808627060531226),(1231,139104931405854),(1232,127008761110697),(1235,139104932602040),(1238,8486331036855090659496),(1239,106114683740217),(1240,1288077325875011610),(1241,307044495029306091031446962228),(1243,10588976081698453446681),(1244,1585333595798208599),(1245,127008761045127),(1246,136905574113496),(1247,1139547611231781084),(1248,12765561280205473407007),(1249,14020088509750865256508),(1250,14020088505352482938909),(1251,4464548965583463874585),(1252,3579082731499055996957),(1253,35738154688538),(1254,1121502422369714342),(1255,129758144315565),(1256,869297544366366874),(1257,15839133801),(1259,62679277158430),(1260,8458205549159870315165983231672346),(1261,1292629858467938364),(1262,95669055717422),(1263,869296444452053078),(1264,1139539913106530491),(1265,391848905467682847),(1266,15839125677),(1267,299616249518986732073845473305),(1268,74960116133564713466773535),(1269,11544100960),(1271,940939013525403965817992208413),(1272,15772025005),(1273,1139544860908806301),(1274,12618009843415447429145),(1275,7158129430352400441490),(1276,101167351095319),(1278,1625854446699905090),(1279,544983389170819097),(1280,12617969311018800898073),(1281,103674724075314193145274424),(1282,32947139744648418761916460),(1283,13651113095330674655303),(1284,15772434637),(1285,7626953570371634206016490371997718),(1286,226507516026905),(1287,157788039290905),(1288,157234122448925),(1289,106115422855328),(1290,129208186962093),(1291,136903694680181),(1292,12765709898993713274909),(1293,21476384833),(1294,2535585957496681918855927258693666),(1296,1135012671898656924),(1297,3579078226249758515226),(1298,13873572905823675138136),(1299,139102986281117),(1300,1035908187906162735),(1302,9187573052624927580329),(1304,133605831155925),(1305,19194372127),(1306,1558361475721682970),(1307,13651113095329869389874),(1309,1049435481946013865),(1310,1094504467595583690),(1311,1040432681274646678),(1312,873796744135131270),(1314,74959009283906837427200087),(1315,4612208489316651565116),(1316,1090000317876617386),(1318,157236001693727),(1319,8966135548799832473746),(1320,1585335794821431325),(1322,9298275959189354700830),(1323,1094503917571219669),(1324,96218878656654),(1325,846779546028187787),(1326,1058449279075721355),(1327,9187519004480590168217),(1328,14564352146),(1330,1058452027854921882),(1331,8486322025257252274310),(1332,869295894964699288),(1333,1094477526137757862),(1334,136904701386927),(1335,139104932946151),(1336,1121502422705299632),(1337,8560329705972183711912),(1338,139104597278925),(1339,8929061901822569136274),(1340,136905573728345),(1341,21476352065),(1342,344406966300786560232157387869305116745885),(1343,238050106335263),(1344,1040432681274695830),(1345,9187505488733100589209),(1347,1121523865061171353),(1348,9335169527061300076717),(1349,1089974476467519658),(1350,136904768684201),(1351,7158124910807975280774),(1352,842273746773524627),(1353,1139539913106366621),(1354,1121523865061089449),(1355,1139547610694746281),(1356,8523413684433464967302),(1357,8670987639222433071242),(1358,127008157278374),(1359,1040455770549117094),(1360,128654404550762),(1361,9187518948946930573371),(1362,111829918476942290041921591),(1363,16979976365),(1364,129206173147179),(1365,436899747295928376),(1366,1094478076094898330),(1367,15369437304),(1369,139104597016749),(1371,11437499272096421175334),(1372,106115422945453),(1373,227052842377241),(1376,96768768532615),(1379,136904701657254),(1380,1139516821147631786),(1382,1121502422705299616),(1383,73146875099735434166681735),(1384,8412557569159909957800),(1385,1121523865128444088),(1387,1099011912292032595),(1389,9335110972568355045570),(1390,16644776141),(1391,129757875806377),(1392,190767348006934),(1393,824254950418882710),(1395,16712040649),(1397,12685017261),(1399,12617969311018801094687),(1400,702630267789516861),(1401,129207784284330),(1402,129207784399021),(1405,1026926829792256142),(1406,74960522106096258035064984),(1407,1026917483809177768),(1409,138553901154351),(1410,7158183480145401471146),(1411,7158183480145401471149),(1412,6936818041613878362142),(1413,11544100894),(1414,127008760971335),(1416,105564660367424),(1417,7084391993653530525760),(1419,824256600088977543),(1420,1135043461848514738),(1421,11812577451),(1422,102816283992218),(1423,1040422783455182983),(1424,1094503917571063974),(1425,1094503917638443174),(1426,101716571013289),(1427,9335142475223409205418),(1428,1139539913509134509),(1429,1139539913509036205),(1431,837755298839748666),(1432,139103993397424),(1433,9297978721614351261750),(1435,1139547611231781052),(1436,1035927981665869958),(1438,1058470170803527855),(1439,564558995558641345920847175850),(1440,130304678666394),(1441,103915661418664),(1442,127005405601927),(1443,4612122915975593320478),(1444,1053968766440915078),(1445,11879702558),(1447,100616521998366),(1448,129207784300717),(1450,70729023428980979902275750),(1451,1053944579802652841),(1452,16711622825),(1453,15704317982),(1454,16711549097),(1455,16712106153),(1456,15570690217),(1457,1139516821147680937),(1461,1121523865061171383),(1463,8744810635517526139046),(1464,136349643120727),(1465,623996741945458425264772317352),(1466,869295345141883040),(1467,16644243545),(1468,1053925882802675799),(1469,1089954680358510679),(1470,1139516820946280621),(1471,869292046606991390),(1472,1089973376754573478),(1473,869298643206905886),(1474,12953460766),(1475,1121502422503882782),(1476,129208119345182),(1477,319903808433106412850145530353164325503006),(1478,128104850071694),(1479,127555698098265),(1481,58639839069350577686372486),(1482,106115087343670),(1484,7121276478999942758446),(1485,1896143544348508216),(1486,1876144),(1487,1053944579198673062),(1488,4929100957977402469016370397888576),(1489,7158129430351393734795),(1490,134156727894237),(1492,96217066496030),(1493,564559297273519852171732009094),(1494,1117018063457550456),(1495,136350985945208),(1496,1540364119910842390),(1497,1134973634403524694),(1498,1135040155125456982),(1499,1116994424628707480),(1500,16979984557),(1501,85772310077578),(1502,121506840666264),(1503,68915893012529460567990440),(1504,846779546229465235),(1505,16980467888),(1506,9298276039463032807607),(1509,76473302874253509921210537),(1510,1139547061408465069),(1511,1135043461781430389),(1512,9298276038909652959349),(1513,15235121320),(1514,68915929829445968357048454),(1515,869297544769167533),(1516,869298094524981417),(1518,103367400738063698075312153),(1519,8670843516337842946223),(1520,176477455179807),(1521,96768768655495),(1523,896317493198766215),(1524,1094477526137757831),(1525,8412544060559849742471),(1526,76473708734137883092770989),(1527,103367622207080622914215958),(1528,869298094524825752),(1529,101167351849095),(1531,824254950485901447),(1532,106115557187614),(1533,851276548451647627),(1534,842270998262898835),(1535,842274297670353043),(1537,1040432681274720431),(1538,15237528568874922598422),(1539,8523422683936205406358),(1541,76171514204269011489194167),(1542,127001244287006),(1544,1135044011537268920),(1545,9298280542513239957673),(1546,11437499272096421175318),(1547,1022418831984132266),(1548,1121521114201645228),(1549,846779546028318867),(1553,15705358383),(1554,85765866643483),(1555,157240632238111),(1556,128654404550703),(1557,229),(1558,9187519004478308466856),(1559,16711688361),(1560,1139547611231748280),(1561,1139544861982597307),(1562,85768014356507),(1563,96768768704680),(1564,106114416181294),(1565,69519950035413760782459014),(1567,100065758928919),(1568,6862891406993494630427),(1569,102264782405655),(1570,126455381295206),(1575,8966176069101918019757),(1576,1441187618913443865),(1577,76473265994284959289327773),(1578,3914970574575776663767414210813974),(1579,710595718614070529746301829142),(1580,15435825199),(1581,75264303281182182427082905),(1584,86749614864629408065093692),(1585,56826413437437686773571754),(1586,1099011913835569335),(1587,1067480117562171565),(1588,127008828162215),(1589,188022327369750),(1590,123323420671525002857349186),(1592,1040432681274515591),(1593,837770698042949747),(1595,1139514622124294230),(1599,1049465169229701263),(1600,2398342472748662759446),(1601,136905574113464),(1603,15435915350),(1604,11879702614),(1606,68725987057750),(1608,1135009922045796476),(1612,15772016813),(1613,1139547611231649980),(1617,136904700764249),(1618,864759854442192960),(1620,136905573728425),(1621,1425515),(1623,136904701354157),(1625,698108525884882975),(1627,11745435783),(1629,128655746777152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c328899f0971 0x1bc02e825b0322 0xeb43aa406f80ca 0x76c0bb40d18f16) (w 0x12e432940db844e 0x19b417d866b01b6 0x11944cf86670cd2 0x1bc13d825b08ce)) (q (w 0x19402e825b0322 0x2ee202ec0070ca2 0x68c2d440658352 0xb5c54d406f8882) (w 0x110206dc2db002a 0x17433040e7835e 0x215411e4007800e 0x1ab4233870a80bb))) (q (q (w 0x1c65d4115800e 0x1024076848e8237 0x4fe526870081db 0x2a0a0a5c1331619) (w 0x1bfc3848a5f1412 0x4fe09f865682bb 0x20d423e8ca306ed 0x4fc28b85190ba2)) (q (w 0x1c0c19f815d07a2 0x195c36487010136 0x260400381150236 0x45408d86ff0e12) (w 0x24c1e6415d800e 0x195c364809b0e06 0x1c040ae87110706 0x1b220b0c0070e0a)))) (q (q (q (w 0xbd4076413f827e 0x20d41bb83790672 0xf5c09f8519101a 0x1c441c181610e1e) (w 0x46c380809b02ba 0x1c32b86c90e0a 0xebc31940ed822a 0x103c62d84ce827f)) (q (w 0x1c2408d815d8492 0x45407680070dfe 0x5de0f3812082c3 0x19fc0d088bd0b51) (w 0x110421f83131786 0x77663886ad0d6e 0x174c1e689f90905 0x18ca100c33f106a))) (q (q (w 0x1c24371881714fa 0x1c0c3878701067e 0x22f42bd867e84bb 0x8042cc86b704ba) (w 0x1ab463881dd07a2 0x1c3c38887010706 0x226c5e641dd8e06 0x7741228b1108aa)) (q (w 0x77450e871283bb 0xfbc37e867d0e1e 0x46c38083830e06 0x58438880ed022a) (w 0x8120eec0070e0a 0x8061eb808503ca 0x9145888b290409 0x2c42100c3d70402))))) (q (q (q (q (w 0xc4c4c481871342 0x31c404281e70cfe 0x114451e418787ae 0x83c204832f04bb) (w 0x61c1228b191622 0x46c0ee83d70402 0x1c076811502c2 0x3b60d0849c800f)) (q (w 0x4563758c270cbd 0x1e2208dc2a31799 0x2f4a0b0c78b08ee 0x59420241878546) (w 0x8061518bae83bb 0x74c0e880a5012d 0x9f60528586812f 0xa3637d87df0cdd))) (q (q (w 0x38e098801701c5 0x5c0098a730b55 0xa4e1f5846b001a 0xb9e14b810d058d) (w 0xc24985830689 0xd3c2bf85c310be 0x168c4ba83a1079e 0x145c3c98887109e)) (q (w 0xe3cc80cd066e 0x8543e3809d0239 0xa8c61442fb842e 0xbdc42d8a54860b) (w 0x1c08682aa8617 0xc3600382c915d6 0x27a218bc2a11851 0xc2c52a81d7104e)))) (q (q (q (w 0x8741278317118e 0xbdc1828023061a 0x3640804305800e 0x19843a6809b02f2) (w 0xc143b186d30dda 0xc1617b827b0046 0xc140d48c2905ed 0x2e745dc8bac860b)) (q (w 0x1b6c0f686448617 0xe0c23287550cd2 0x11dc163810d0616 0xc360e88c288617) (w 0x1b6c0b084f10c89 0xc2a0b0c7550cd2 0xc1401182f7061a 0xc5e17b88c3000e))) (q (q (w 0xc36086830d058d 0x76c2a982630f0d 0xa244b9833d0a2e 0x1bd43c586450136) (w 0x11943aa86690db6 0x27aa186c023061a 0x402195c10d0a8e 0x364195863d0512)) (q (w 0x1d343b481790136 0x1d8c36986ed0cc2 0x1c17b8317061a 0x1ba080c3050046) (w 0x7441934179830e 0x5e427283ed1786 0x22ac2d54179889a 0x3400b844502aa)))))) (q (q (q (q (q (w 0x1bc1f5849d0026 0x1f8a0aac2a117a6 0x2d1c333824f081e 0xaaa182c66f14aa) (w 0x5e417b846702aa 0x55600381010216 0x2f4c23382930b51 0xbdc08682c703a2)) (q (w 0xa4e0aa80070202 0x6ca145c8bb0515 0x145c28c8553101a 0x207448c80d90fae) (w 0x216c4f481d70136 0xb0c0e883050516 0xa4c23388c70046 0xbdc080817902aa))) (q (q (w 0xa2401241b3800e 0x1954313866f0cda 0x4440f6868c804b 0xfac009800d002e) (w 0x2f4c5d785a90706 0x94085824f08c2 0x8c17b81b3049e 0xa4c003810102f2)) (q (w 0x3154110839e804b 0x1b4c04d874d0586 0x87462b879c8367 0xa2423387610366) (w 0x1da445a863d0136 0x1b4c37686610e9a 0x5e40aa8293004a 0x404011800705ee)))) (q (q (q (w 0x261450985c8804b 0x25c1854101821a 0x1c14c886305ee 0xbdc2328745004a) (w 0x11340278326812f 0x13e080829910c6 0x119402780970ec5 0x13e012800705ee)) (q (w 0x30a204bc2951851 0x1c17b810d1426 0x741304101804a 0x13c04b824f058a) (w 0x25e00382f7004a 0x1b6c32284f10f11 0x11943a286690eaa 0x25e17b8101012e))) (q (q (w 0x216a080ca1301f9 0x1c17b8a55107e 0x2f3c24e4155809e 0x17ac1398b19097a) (w 0x293441387cd03ae 0x2f4c3448baf0706 0x2e545c28a13043a 0x4342c0898505ce)) (q (w 0x2bc4bf4179852e 0x18e432e874b0e76 0x93c1478101003a 0xbdc2338179118e) (w 0x2be0038025009e 0x1cfc39d80030e91 0x18e432e874b0e2a 0x5e446380af02aa))))) (q (q (q (q (w 0x108c0278025000e 0x284c4f54003812e 0x13c001873d003a 0x189a001c007004a) (w 0x2f0a012c65f075e 0x13440b0804f83a6 0xbdc232824b1322 0x8a04bc0070006)) (q (w 0xc125809716c6 0x9ec4654097800e 0x7c416187630dda 0x145c2a981d3009e) (w 0x264436988b51362 0x25c39e86610496 0x13e003800305ee 0xaac00e803b0e85))) (q (q (w 0x74c16482c3021a 0xbdc233824b0256 0xe02780070006 0xb0c086801d0555) (w 0x25e0e9804f8592 0x38a057c2a301c5 0x2bc161815583a2 0xc120899105de)) (q (w 0x2f0c6114161800e 0x9040e982f702e2 0x58600381610006 0x25aa0b8c7bb184d) (w 0x7408041799706 0x2c407586c2803b 0x199400e86550512 0x189c0b0866f0cba)))) (q (q (q (w 0x1c001824102f2 0xfac0378c2881d7 0x25ac15080e317a6 0x3182037c241130a) (w 0x1d2c37487df0512 0x36c0ae41798c72 0x170a06dc6430c8a 0x103c44784910ed6)) (q (w 0xcec1be8a87099a 0xe8c1d083cf059e 0x1e4c443884f0b46 0x36c06687990a2e) (w 0x22ec0bc846708ca 0x318461340db8482 0x1bac31d875b0512 0xc7206dc24101b6))) (q (q (w 0x36c08088ff014a 0x36e03782411176 0x18c432483831059 0xa2413141018c96) (w 0xe0c3c687910df2 0x168c1d083cf067e 0x145c3c98553110e 0x40608080cd0f32)) (q (w 0x8a44278bb50b85 0x20b40eb85170712 0x1d2419e82890fbe 0x1d2c38a873f0dd2) (w 0x40623281010c72 0x1bac39d81710901 0x165c3be41018202 0x904463801d0ab6))))))) (q (q (q (q (q (q (w 0x34c13d838a82bb 0x11942e140d383ca 0xf3c1a780d3176a 0x221c42785a30742) (w 0x33408385170f26 0x1cfc38a874b0c72 0x574069c73b0e92 0x90406d8101117a)) (q (w 0xc03788c701d6 0x202a037c161000e 0xb1206dc241021a 0x2dac10c827b016a) (w 0x13c0b681650d86 0x197433780b10c4e 0x40205ac12b0482 0x13c0b282150ab6))) (q (q (w 0x2d4463812b0482 0x22f4069404f985e 0x2d4617804f0202 0x90403780db118e) (w 0x13e0b080070006 0xd0a037c1d10585 0x86410a808b03ae 0xa8406c89eb02ca)) (q (w 0x25ac16486ed04f6 0x2d6120810d130a 0x177c4f781d713b1 0xa242a98887109e) (w 0x34c28b87de81a7 0x34c00e86ec81a7 0x22d4463873d0ebe 0x1d343b480b50c7a)))) (q (q (q (w 0xbdc02780030cc2 0x25a00ec00702c2 0x1cf4120801d0256 0x58417b804f0006) (w 0x2ddc5c54003800e 0x197c33386690cba 0x193432c8025133e 0x2e02003c46508ce)) (q (w 0x8140a4843302d6 0x13a4549829f1622 0x1adc385870d18a6 0x21e4319846708ca) (w 0x1c2437f808f070a 0x1c0c32b860d0e02 0x9f200ec1b10006 0x1a32012c01717a6))) (q (q (w 0x13e00b8013001a 0x52420b8c311701 0x1d6443c8648812f 0x34e51f80ae816b) (w 0x190c322844d15bd 0x149456f875281b7 0x23c3a140eb88ce 0x21e404580d30c3a)) (q (w 0xc05780db01d6 0xbbc23284670362 0x12744868aa0815f 0xa8c057823f030e) (w 0x2f32057c2ef08ca 0x444069cbed040a 0x23da06dc6430c8a 0x2ddc05a88790a4a))))) (q (q (q (q (w 0x187a05ac1b10006 0x3ae30d861d01a6 0x1a243a180d30e89 0x36c05a80eb011e) (w 0x2bc5f8821d047e 0xbbc232846716ee 0x1e0d88003000e 0x1c057c243134d)) (q (w 0x74443180e2800f 0x2d615282c303a6 0x2ebc550844d11ed 0x36e0e88bb881a7) (w 0xc5bb82a501a6 0x6c405a821d047e 0x74057800708ca 0x760e98a68800f))) (q (q (w 0x2b22027c751009d 0x1f7c05840af893a 0xf3c1d6874a816b 0x1ba405a87930b46) (w 0x34408586a6816b 0x168c1e78465075a 0x310c08440d38f26 0x2c406980eb8fbe)) (q (w 0x1e42080c1b10006 0x402085c625071a 0x90c0d8800316ee 0x31b424d84f48203) (w 0x1ea42d184bd0072 0x66408485190f26 0x13c3ac873b011e 0x1a2c30a87190e9e)))) (q (q (q (w 0x6c400180b10eb6 0x4060808243043a 0xf3c2d687cd0229 0x23c4b94111918e) (w 0xc5bb8110822b 0x2ddc08041118362 0x40612181b10006 0x125c01c85b907a9)) (q (w 0x1e44047852717de 0xeb431287370ef6 0x168c1e7831f0752 0x14643c987a9106a) (w 0xc05a80b101d6 0x6c40018b770362 0x3ae45d8154816b 0x1a6439d4155816a))) (q (q (w 0x1f340aec65f0c2a 0x6c400185ad02c3 0xde401b82f882e3 0x217c41a856f08ce) (w 0x42418f83b30a32 0x1cec1c2808f079e 0x1d6c30a87190e9e 0xc0aa81710cbe)) (q (w 0x247c08082c30362 0xb0c0e8804e806f 0xf3c0758b768203 0xb0c0e886a7075a) (w 0x18941c2874a81d7 0xc075810082ab 0x2e6c23a40eb8362 0x42428c81d10203)))))) (q (q (q (q (q (w 0x13c3ac873b011e 0x6c40018b770c2a 0x9dc06985f282e3 0x1d2c353808f1922) (w 0xf3c0b883ad0c4a 0x87412180b116ee 0xdc0d8800301d6 0x2e1434c861a81d7)) (q (w 0x6c400181d10d12 0x24f20b8c7cd0586 0x2ebc3448bc517a2 0x5e610e861b17a6) (w 0x11943a2808f0c3d 0x41c08480c714ca 0x5c412180b102f2 0x16b42d387cd0f52))) (q (q (w 0xdc0d8800301d6 0x6a45344037923e 0xc45d80e30542 0x442075c0370362) (w 0x1e72088c04f0542 0x186c378808f01a6 0x34e5bb82a1124a 0x44406980c50555)) (q (w 0xc07580d38162 0x1dd2075c0370362 0x25f41dd838d0ffe 0x2f4c1f68641155e) (w 0xa5407186a70c36 0x6c400180eb052e 0x34a075c03704f6 0x13da069c1b10006)))) (q (q (q (w 0x2ebc5e28139118e 0xa54353861b17a6 0x87412180d3052e 0x9ec0d8800301d6) (w 0x1ecc5c040d3806e 0x1d4c3aa81490826 0xe5c17a846708ca 0xc5bb86150e76)) (q (w 0x30bc05880b50362 0x34c11f8037052e 0x5b45358c0a806f 0x72058c23f02ca) (w 0x6c40018037047e 0x8fc405401d81a6 0x2d61c2861c806f 0x1b8c389882d0e05))) (q (q (w 0xe1438040d38cae 0x6c4001860d01a6 0x1c4a069c007003a 0x31c4ac40eb994a) (w 0x7943e6829b04ea 0x21e421285ad0c66 0x1c0c1c2808f079e 0x195c58880eb0e02)) (q (w 0x6c4001860d0e26 0x34e0698007003a 0x3d407d836f010d 0x3ee1eb89a081d7) (w 0x1194233870d0e16 0x1c4c1c2808f084a 0x7432b80d30c1a 0x1c040d88003000e))))) (q (q (q (q (w 0x292003c007003a 0x294441401d955e 0x446157800681a7 0x1e720b8c44d0b51) (w 0x61e1e68179906e 0xf6a0d9c0290795 0xa5c08742058f36 0x8a6146875a8443)) (q (w 0x1be43c8833d0c91 0xa2e233878284fb 0x1ba146c18f0889 0x345ea406f8546) (w 0xb0a147c0130262 0xa4e10a89ad02ca 0x1872162c1d30075 0x5645c042e788ce))) (q (q (w 0x1e7431d4159935a 0x374302430592e6 0x5240b684048617 0xb5c1898052861b) (w 0xc5e5bc874480a7 0xc7630583850dd1 0xcae2ff83850c71 0x87a0a2c1ff0289)) (q (w 0x11dc08d421f81be 0xcb603b8bc08237 0x25a19ec3e31409 0x4bc2554097848e) (w 0xd161f284968687 0xb3439784850e29 0xd3e0d3849c868f 0x288a057c0a5015d)))) (q (q (q (w 0x6840c9436b819e 0xdbe23287548327 0xdce44385d10855 0x1d6a1c4c2d90911) (w 0x19bc31286fb0bea 0xe4614a8bae871f 0x4c00b811d1399 0x2c4098801d001a)) (q (w 0x6a412188bb096a 0x2c66358714803b 0xe7e32180cf0ea5 0x4821d9c14110f5) (w 0xe0c37643b583c6 0x22b428e43bb8dd2 0x118c3c243c3829e 0x2d3c33443e38f16))) (q (q (w 0x1e1c2318780882b 0x107e64387448833 0x30e2212cb7308e5 0xe0c3a54037806e) (w 0xa8442244298ed2 0x1bd423186f28857 0x190c23186448877 0x1d4c23187548897)) (q (w 0xa840e382c2889f 0x114e11f879a8543 0x99222ac3b10715 0xbda22ec2890196) (w 0x2d540df44619846 0x11c61dd86f888d7 0x197a23ec1cb0591 0x1272240cc35184a)))))))) (q (q (q (q (q (q (q (w 0x504025448782fa 0x12ae1f8869c892f 0x22744e144ad8a32 0xa7400944b9875a) (w 0xebc2c644d384ee 0x134c0c1801289bb 0x9d40f1811e89a7 0x78c13c44ed84ee)) (q (w 0x4fc38144f18316 0x13de14f84ec827f 0x1ad227ccaf30559 0x118c386450188ce) (w 0x14043a945038e16 0x144e507879c8a03 0x6fa24bc1cd092d 0xf8a28dc1cd0282))) (q (q (w 0x2d6c333451d8ffe 0x10e08980428a47 0x149603d807d091d 0x149e2a9828304c5) (w 0x156415a87cb04c9 0x16c479452f8ace 0x5ac2434535829a 0x1e6a243c1c3038a)) (q (w 0x5140ec45398e46 0x7660c48a66828b 0xb6c16c8019149d 0x3ce07986c88a7f) (w 0x25742a1c0d90741 0xa2431645478f3a 0x2343cb454d819e 0x158c47a455b98a2)))) (q (q (q (w 0x127c32745278a4e 0x106c54a43238646 0x160e11387e88af7 0x1244266821d0fd1) (w 0x154c131459789b2 0x11f6125847c84c7 0x4122d4c0f10571 0x25242d645af9062)) (q (w 0x16ce61a82648b63 0x9d2294ca5b0a51 0x27da2dbc27715a2 0x16e606f80dd023e) (w 0x2ab402680dd023d 0x37409145c58faa 0x37408f82728b97 0x296c29485df8fc2))) (q (q (w 0x172e06f85ca8a53 0x4a06fc0df0bbd 0x43412b421f843e 0x34e5e980d28bbf) (w 0x136556804d0fa9 0x17ce13289071209 0x1b140a08b250431 0x18a60148bf68bf3)) (q (w 0x1e3a316cbfb10cd 0x11445b7463f88ee 0x106c33846418266 0x11dc20d824d0d7e) (w 0xe2616d83888c9f 0x51661f81450ca5 0x2f9a2a6c3b10a99 0x11444e740338066))))) (q (q (q (q (w 0x19964cb837a8ca3 0x56a338c83706f5 0x93457f46878056 0x7040158b38849b) (w 0x31fc0e04693837e 0x1e746204699837e 0x1eec3f6469b820a 0x1aae11984f48d3b)) (q (w 0x13ca35bc43d0669 0x4405046b982d6 0x1ac2b646bf8012 0x1842b6406b86a2) (w 0x12a44de406186b6 0x17940d6896886b7 0x1ea420580b88953 0x15b612581388173))) (q (q (w 0x2562361c0111745 0x2b4c179473f941e 0x105c20287c102ce 0x18fe31f878c8eff) (w 0x1f3a3cdc3ad0739 0xf3438147cb829a 0x95402c81208fb3 0x1f760f18bfc8fb7)) (q (w 0x85c0a681e30239 0x20f449e47e38432 0xe723ffcbef0926 0x2b5a1cec58b110e) (w 0x53c20448058922 0x1e00387049017 0x41206fc0df0445 0x52c1bd42238ce2)))) (q (q (q (w 0x52e4068835041a 0x94240dc4630ec1 0x1fcc1ed481d9506 0x11b40b68472904b) (w 0x20fe4ae83a49063 0x2116009800d1755 0x2156422818114b1 0xfa42dc1db104d)) (q (w 0x674133487b881e 0x3c4079419d833e 0x67e3e4872c81e7 0x22442c48a9707b9) (w 0x20fc3ef472d8836 0x1f0434a488381b2 0x5c009800d08b2 0xfb425485e517a6))) (q (q (w 0xd6c207803f0e5a 0x345a4403f937a 0x2d641adc0170026 0x1fdc23684cf08b6) (w 0x11341ad44599856 0x116420d8c2b08b6 0x12744868b4886b7 0x2f4c00b8013001a)) (q (w 0x116622c841b1856 0x24342f2c1c908c1 0x11cc0d08b3707b6 0xfc1ad845900ca) (w 0x1bb4315863c807f 0x1a6c375435b8e0a 0x22d42ad4305860a 0x116638286d30c2e)))))) (q (q (q (q (q (w 0x13a234dc1c9160d 0x116c48683230346 0x223e21c8a8a8e5b 0x1272448c2470ad5) (w 0xe1c500489b8302 0x22960eb85ce913b 0xc6c1878533022d 0x150c1d2819b0082)) (q (w 0x13f42cd826904ca 0x36424185d70baa 0xad43d389588083 0x39a08bc5690f9a) (w 0x8fc5ec40e78302 0x2c1459f82c88337 0x1cea187c18b039e 0x1a221d2c65d0f32))) (q (q (w 0x6fc43483ff142a 0x2efa299c18b1912 0x92c4c245bf8b7e 0x1e9e14d86888bab) (w 0x2c12454cc8912d1 0x22ae0be8295038e 0x133a45ec2950d11 0x1a1c0df44cf84a6)) (q (w 0x2a0c43646878382 0x232e23c8a489187 0x6840d68b371515 0x237e0a8825491a7) (w 0x239e3448c890075 0x2c9c47348f782fa 0x2432473c02311ee 0x239c20f48f78316)))) (q (q (q (w 0x11d2473c02311ee 0x22a43a445378a6e 0x1c0442387ae9153 0x21a423a88bd0816) (w 0x8c38b8c89160a 0x1eb44b148fb896a 0x1eb625a8701108e 0x8c0be803b0d11)) (q (w 0x22a45da88fb1912 0x62c20f48a991ce 0x23ec0e7869291f7 0x23ec01146938046) (w 0x1cf41fe873a920b 0x158c22383fd909e 0x107c15c818b0882 0x12d43498701108e))) (q (q (w 0x22a4473874b0046 0x23ec5ae86868d27 0x22a40118c89120f 0x8a349c6930e92) (w 0x1d2c2498749120e 0x239c45486931912 0x14cc1ed46938e8e 0x14ce011869307ba)) (q (w 0xf6c59387f30d11 0x1eba349c3dd0046 0x1d2442387af8816 0x1ebc23647f388da) (w 0x209641283dc8f5f 0x8c34981850d12 0xc087469387ba 0x10e456f86889153))))) (q (q (q (q (w 0xf741ed8a8b030a 0x1f341d248e78046 0x1d245da84d70bf6 0x2b7c6098639088e) (w 0x239c13d88bd052e 0x1a4c3a583db0046 0x136c646873c874b 0x1c043a584471022)) (q (w 0x236403344d784f6 0x1d241018caf0bf7 0x89c5da87ae9023 0x1c041ed84d71022) (w 0x2ed444787ae89af 0x135c38083dd044e 0x1b3c2998693074a 0x2a2c01148118046))) (q (q (w 0x10e446c8202911f 0x135c1ee888f030a 0x8c3678533074a 0x1a4c408874900ce) (w 0x23842b2406787b6 0x17240b78256874b 0x46c23b847503e2 0x14cc0e98a7283e3)) (q (w 0x158a26bc47500ce 0x2ed442382b907fa 0x1726380874b0e92 0x1724616877f0b11) (w 0x1d1450487f709ae 0x111c23384650e86 0x1acc3a0871708da 0x1392033c0670a66)))) (q (q (q (w 0x1ebc2488bb518ee 0x1626226826089af 0x111c2e486938d66 0x8c380884709ae) (w 0x103c3a484130a66 0xff42f144d780ce 0x102c3a58bb50976 0x11cc223840f0e92)) (q (w 0x104c45e82c3043a 0x8c0f8802300ce 0x104c0e8868883e3 0x19e03384d703e2) (w 0x14cc03381750e85 0x7c623286b280cf 0xa640e988d70585 0xd821fec0230d12))) (q (q (w 0x135e495848d0bde 0x50a1fec0db07f9 0x624401814380b6 0x17bc3448c89160a) (w 0x1d045e545338e2e 0x11cc38b8c89094e 0x19c29986891912 0x9ac3f345338046)) (q (w 0x107434c83d905e6 0x1d0438b84750076 0x29d40118c8900ce 0x107664484e11226) (w 0x211c23783a50569 0x124425184df0e92 0x9ec3448c89083a 0xff438080670a66))))))) (q (q (q (q (q (q (w 0x211c34987ae874b 0x19c24884a30e92 0x10761d283fd0e02 0x1386359858909c9) (w 0x184a299cb5f0e91 0xe9c39e8003138e 0x244c130458984f6 0x1c0427086b30b12)) (q (w 0x1a2420e853307fa 0x12443f94261874a 0xa7422d8ab3166e 0x1c04011806704c2) (w 0x104c09a426187fa 0x122c13584f8826b 0x1d14233874307ae 0x19c09a87a708ca))) (q (q (w 0x22f21d2c02304c2 0x4d601183a5026a 0x104c1d2c8fb0d31 0x4d417b8857117a) (w 0x104c20f43fd8046 0x109c1d1441d8846 0x197406684e189b6 0x204c427873b118e)) (q (w 0x18e43a585610ac6 0x98420e87a7056e 0xff4380802304f6 0x9845108686883b) (w 0x10743a2818b07fa 0x8c3d3813505ee 0xf5c07382ac89f3 0x98403387a709f2)))) (q (q (q (w 0xff4011813505ee 0x28ea073c41d0e8a 0x1d140c580e7039a 0x8c09a82f7083a) (w 0x1e9c3d6863881cf 0x224c2098749117a 0x9843a580230e86 0x39e07384910816)) (q (w 0x32241d2413588ce 0xfbc011813505ee 0x1a6c00140e781ce 0x8c073871713be) (w 0x4d607382c304ae 0x1d0c3a283d715e9 0x19c344846708ca 0x2d1429443a58046))) (q (q (w 0x1e4c2b089630c72 0x31c212865d020e 0x1a6c58285b70316 0x1c0442383a505ee) (w 0x19c3a08717026a 0x39c01182610e96 0x1c5c4828b04826b 0x4d420980e70046)) (q (w 0x4d4209874302ea 0x4d42338892826b 0xbdc34d868882eb 0x1c5c09a841b02ea) (w 0xe92011c0e70046 0xbda073c02302da 0x8e01180e71912 0x39e3a28c8903e1))))) (q (q (q (q (w 0x19c3a183d714e5 0x4d60738c890046 0x1d0c09a83d703b9 0x119c073802300ce) (w 0xb0a033cc890d66 0x11d2073c21d052e 0x2bfa011c0670046 0x12dc55240678536)) (q (w 0x152c04d8aef182a 0x16642e988350b3a 0x2aa41334135867e 0xdd20bac289138a) (w 0x4dc32f41dd90c2 0x1b8a0f8c48506f2 0x1912130c6f9044e 0x206c3b143a5819a))) (q (q (w 0x2b3400e82c887fb 0xa54631401d8486 0x10765eb81c702fa 0xfa25bc82f1829) (w 0xc4c1ab44f995b6 0x7440e9813886af 0x14ce3da8bc283a7 0x62c0e081650f9d)) (q (w 0x16f604f85bc8b13 0x13a2e4c07b12a9 0x20ec4fa45d3848a 0x17be20d8c108bc7) (w 0x292349c1e50422 0x18b405246b38392 0x1a4c10982111176 0x118c226819e8c5b)))) (q (q (q (w 0x1ac22d5c5ab1692 0xfbc5a48467167a 0x2fa349c2d70246 0x4841098693115a) (w 0x73407640bf83c6 0x2fc2c286290243 0xcd2349c2111176 0x13e43c246b1862a)) (q (w 0x22ec00784671412 0x308c0f283db0422 0x2bd400646cf817e 0x1344608841b0e83) (w 0x84445d8c230d9e 0xbdc0f280bf07b6 0x1f9408246938d26 0x236a367c65d0e96))) (q (q (w 0x22bc349477f895e 0x2fe05f80310426 0x1c3c349c7d90e01 0x1c2c3ca86668f4f) (w 0x18b631680be8f5b 0x1c123dac94d0cc1 0xc05047d995e2 0x2fc00488670fcb)) (q (w 0x1f923f9c1e30426 0x9ac13684d30f4a 0x2fc45d80090fe6 0x1f92136c1e30422) (w 0x2fc004826d0c5a 0x22ec422426d83c6 0x125c0e28a59041e 0x134e00a818900b2)))))) (q (q (q (q (q (w 0x60c1ed8af31845 0xbdc0f280a50952 0x17be12385ee8307 0x134c00182eb0306) (w 0x17bc052418383ca 0x92417544d383ca 0x14c43a642eb9176 0x19843b286170e7a)) (q (w 0x23c3ff874c8bdf 0x1d943b486170e7a 0xc08887670cc2 0x23fc55c821d05ee) (w 0x46a316c41d03ca 0x292316c62d03ca 0x18b414c8863123e 0x27ac08889dc8fcb))) (q (q (w 0x18b4161891f039e 0x22d44f3873c8fe7 0x1d943b3874d118e 0x79408886170cc2) (w 0xc17b82970fca 0x73c28d8b429023 0x1fce3f9826b1022 0xf4c3b8818b0881)) (q (w 0x12f42f088d508fe 0x4441c6876d1732 0x186c1f483eb080a 0x2f4c4f58baf17a2) (w 0x90411f80a50272 0x75c3f9821d041e 0x83e3f2862d03ca 0x12d41218aaf09a5)))) (q (q (q (w 0x83e31687e5041e 0x38a1e9c14101c5 0x110612184b5155e 0x11040a482210525) (w 0x21bc1e98003003a 0x83c4e684b5155e 0x444459401d8486 0xa6443a832d0d22)) (q (w 0x85c3e383d3003a 0x90c4e68aaf10de 0x316200ec20f096a 0x38c0a482f70222) (w 0x83c10a886f07a6 0x13c40db84248443 0x6de096807517fe 0x62413c81cf0d85))) (q (q (w 0x85c10a81b7023a 0x30cc43787250f8e 0x1aec60183ed07d6 0x83c110875f0222) (w 0x73c5ce401d803a 0x1d7c0888b99036f 0x9ca110c01d025e 0x107457f849d057a)) (q (w 0x4445cc4293847e 0x23121e9c23f13d6 0xa5413981850222 0x83c110829307a6) (w 0x88414982f7003a 0x38a00ec20f003a 0x12443dc420f96fa 0x9045bb820f043a))))) (q (q (q (q (w 0x139427483a7041e 0x155a107c8630336 0x8860e58141047e 0x6fc2ab87c90329) (w 0x72c0a0823f0096 0x2bfc15e80e28527 0xa9414982ef057b 0x83e00e820f0546)) (q (w 0x8fc27983890aad 0x137c15e81cb0282 0x2bfa15ec3eb0546 0xaf41f5819b039e) (w 0x83c22d820f003a 0x19b42fa8758841f 0xbbe1e785ad0f9a 0xe9c311801d0df2))) (q (q (w 0x13a45bb820f0e92 0x2df412082a308b6 0xe26082866c8547 0xa8c107819b175d) (w 0x80415e829287a7 0x83c00e82a307a6 0x2dd42158bae8403 0x1d245bb82ee841f)) (q (w 0xeb4107810d0c46 0x1e4400e86f90eb2 0xcec2bf420f8402 0x25b42a38463066e) (w 0xf43a4808b0f06 0x90417d82171806 0x1ddc13e810f03ae 0x1d6410783ad0e6a)))) (q (q (q (w 0x7437c82010f22 0x11ec2a042a38cda 0xdac523806d06a6 0x208a177c289075a) (w 0xbee00e8b770482 0xbec52882ef0b61 0x33c3c8828903fe 0xa8c00e86f90c92)) (q (w 0x83e1008759041e 0xde17b842b006d 0xf3c2d687b70d11 0x186c585838d01b2) (w 0x13cc45b85568547 0x8fe0e58141047e 0xa8c12081b701c5 0x8fc37886a7075a))) (q (q (w 0x7417b8201041e 0x83c1c186e8836f 0x142404042a3803a 0x126424d8341024a) (w 0x24f444e8039015a 0x43410e860b1886 0x66407280370542 0x16b428786790dde)) (q (w 0x1ba42d387a91076 0x1bec1d683cf0b46 0x310c081403785ee 0x1640bb4125819a) (w 0xb0c13d85cd0716 0x1bdc09282410fa6 0x18c40668a19067e 0x169437381c7006e))))))))) (q (q (q (q (q (q (q (q (w 0x204c37485ad0f9a 0xeb415183cf0b46 0x80410781b70df6 0x7432a801d05ee) (w 0x71c58d81c0806f 0x19446338522824b 0x107a0bbc33108e6 0xe0c328847318ce)) (q (w 0x168c4e083cf0612 0x1f7c28b8793110e 0x4940e3820f02ee 0x5de6338472824b) (w 0x146410e810b0201 0x231c11482a1021a 0x80400e8125075a 0x492107c1c7041e))) (q (q (w 0xdc107842b095e 0xde17b8201036e 0x113a092c1c702ed 0xdc09281b79932) (w 0x31453841258362 0x11ca092c125038e 0x11441fe420f838e 0x496092820f18ce)) (q (w 0x49438f822113d5 0xcfc1d68546841f 0x9061c18a508453 0x13a151c1250881) (w 0x2dd40d882a3006e 0x13a177c20f024a 0x741008037047e 0xde10781250362)))) (q (q (q (w 0x86400c810d0141 0x88415e82ab0b0a 0x66c0e581410526 0xbbc01b82430546) (w 0x16ca01bc01d024a 0x19843a681151032 0x1bb430b873d0c7a 0x316407d8452822b)) (q (w 0xbdc4f584650ec6 0x231200ec01d006e 0xdc00e81d113e2 0x7601b82f70222) (w 0x22c15a87970cd9 0x29ac1e5821d1832 0x3ee0b3849c806f 0xe14088c09106f1))) (q (q (w 0x66e1368218824b 0xcb2015c02b0365 0x21c20d9c7dd0346 0x250c0d180fb17a6) (w 0x256a0b3c16703ca 0x80608f812305b2 0x1832107c7d5065a 0x158415a8711127a)) (q (w 0x88628c87930f52 0x85c10d81671559 0x201444e416783ca 0x90e20d8b60847f) (w 0x852136c1cd0075 0x51c123819b8336 0x1e4c11388ce8527 0x136026820e8547))))) (q (q (q (q (w 0x91c110823f0e21 0xad4588860d0e02 0x14643c988350ac2 0xd3a107c21d020a) (w 0x128c244423f87d6 0xbbe00785aa857b 0x2112096c12d1039 0x6a446942fb8262)) (q (w 0xd3e43d83de865b 0xbba035c2d100d5 0x280c1bb42ef802a 0xf4e53f85ea86a7) (w 0x1ee21efc29909ad 0xa745e943eb8706 0x110648a8652883b 0xad4229c8091371))) (q (q (w 0x139a15ac6570cc2 0x218c057447f883a 0x2bac43f40af8532 0x126e5758b068933) (w 0x1b8201dc1650075 0x1da43c8862511c6 0x10ae086842a89a7 0x101620986070809)) (q (w 0x21a226bc29f0a51 0x1fb2200c40102da 0x44c07f44f189f6 0x14260c0868681ff) (w 0x14a600e825901c5 0x1b1a220c4410cd9 0x21c07f426184c2 0x3fe1b484b2810f)))) (q (q (q (w 0x150664d81af137d 0x29aa2abc2830ab5 0xece0a083b302d6 0x28d22abc5570e09) (w 0xa4437d455b818e 0x18922bfc8a70c62 0x7343594585941a 0x16c63ed81c48b57)) (q (w 0x16c22d9c1bb18d1 0x53c04e8a41031a 0x11122faca811806 0x1c4a21fc43f047e) (w 0x181e1d383ad1226 0x18b636c809b0ccd 0x8a31bc3670c6d 0x1a520c8c191003a))) (q (q (w 0x2f4c00b81310fce 0x4e00980a5001a 0x1a561bb88370609 0x1ace30082370cd9) (w 0xd222b5c1cd0ad5 0x89c3d74349867e 0x9dc2e482728d77 0x33461a86308b93)) (q (w 0xe82361cc250dd6 0x128c4a843a195c2 0x30544d7891c8dd3 0x146440685170aa6) (w 0x24744888aa48e4b 0x1c0a3b6c5d10aa6 0x66a3b8c615044a 0x5bc20347978292)))))) (q (q (q (q (q (w 0x18023d7c14914d6 0x14123dbc66d070e 0x7cc04082f90ade 0x1b428680ad06aa) (w 0xe1c08489ff0a32 0x8b404686830042 0x1b657183b88043 0x7ce37484c901a5)) (q (w 0xbe60f380751091 0x1982115c3c10455 0xa1aac6d30b9e 0x1f844bd43b98d0e) (w 0x7ce2a081f28783 0x132625188c30089 0x4d619f81350a85 0xc0e52b830305e5))) (q (q (w 0x8560cd81ef0429 0x15be381833f1105 0x482374c01d000d 0x16c090c1c30e12) (w 0x7433f814d04aa 0x1f6c37482f68fb7 0x1f2e02d87ca8fb7 0x53402d848717d1)) (q (w 0x19a44ac861e8fbb 0x20cc05247df8e8a 0x1fce1c183748fcb 0x1de45e783ad07d5) (w 0x1d463a8875f0efa 0xc042f28be308c1 0x86c1e580a507ba 0x11822f2c2eb0526)))) (q (q (q (w 0x17962f2814d02a6 0xa6c13981931635 0x342438b1d1776 0xa401780bf0336) (w 0xbac14980090bca 0x1ebc49c8528817f 0xc041f483dd17d2 0xc00e82ff085e)) (q (w 0x64e05f82f71846 0x121e3e38c2b0b55 0x113c20f8c050ac1 0x84415c85870832) (w 0x2c0458487043a 0x1f8a108cb7707b2 0x7410883c904b2 0x5340e1800f0012))) (q (q (w 0x1a2443187508423 0xf2c036826b043a 0x27c58b87d30942 0x8460be814d0422) (w 0xc041f487dd07b9 0x53412a8211085e 0x1f6c05f819300b6 0x29205fc0090016)) (q (w 0xfa410c821b02de 0xbfc35b83008327 0x1cfc3104211817e 0x1b3c2ed878d0cd6) (w 0x1d6439f86148437 0x31c10d865f0e76 0x6a43e3827703ae 0x11cc0ea8a891272))))) (q (q (q (q (w 0xc5bb801d0826 0x86449c819283ab 0x10dc0ea421b803a 0x22c0148211066a) (w 0x1f6c5bb85ef0436 0x1f2c00180090016 0x54c17f8b21085e 0x103c18083d1017e)) (q (w 0xf6c3a041d5885e 0xa6c07042118526 0x7940068c4f163a 0x2414982eb0422) (w 0x1ed415a42118016 0xa7c01b820f0cba 0xde10e801d04f6 0x382107c43908dd))) (q (q (w 0x250c3ea80c7006e 0x51c3e2808b041e 0x7942c3800904b2 0x84449c88d90016) (w 0x7545f4801d0006 0x2c3ed80bf0f96 0x14c430e40378012 0x1d4c3a187810cce)) (q (w 0xbf2107cb7708ce 0x161c2108473086e 0xdc49c816f11b2 0x83c0158be903ca) (w 0xbdc00181d50422 0x2c00e80bf0f96 0x188c5ee866c8057 0xde3a4878d0eb2)))) (q (q (q (w 0xac49182eb0019 0x2fe02d814d0012 0x231c2bf88770229 0x70c0e680be822b) (w 0xc05fc05b029a 0x83e207842e83ab 0x2b3a108c4670de6 0x29e408a421b8016)) (q (w 0x6ac17980eb094a 0x11442398ae70226 0x740078c230622 0x2c3ed8c2b041e) (w 0x75405f82f70012 0x1f1c0eb802b0476 0x116c59b40eb818a 0x30ac00680c501d6))) (q (q (w 0x6ae218875281d7 0x2c0a380eb03dd 0x2fcc19a87c70056 0x2c10a41ef8066) (w 0xf140438114842b 0x30c425283250552 0x2d7c418804706fa 0x3ac095857b0836)) (q (w 0x75c19a81ef042a 0x743e3803317e6 0x2400587db0056 0x6ac333403383aa) (w 0x8442338b03008f 0x2400587db041e 0x21e05f82f70056 0xfc22d84c708d9))))))) (q (q (q (q (q (q (w 0x30ac123800d010e 0x2429a40338066 0x1f403c8166810f 0x2fe0f2895b0b0e) (w 0x3ae004805903b1 0x11d400486d70095 0x2d7434381a3032a 0x189a08ac87f039e)) (q (w 0x15a42c841ab9362 0x86a0eac5931076 0x20243f441d9813e 0xa3c5e98ac683df) (w 0x84620d8a8c841f 0x228205ac0b50ec1 0xb045df42158312 0xaa657d890e8437))) (q (q (w 0xad60d18caf0d31 0x2962160c5bf058d 0x4340be82950b92 0x276a175cb9d0582) (w 0x112a17ec4d1118e 0x9ec5fc82fd0f32 0x30dc162816f10fe 0x2e74160810d05d6)) (q (w 0x7412b82c188ea 0x11d414b887f02de 0x932160c2c1021e 0x86c343887f02fa) (w 0x741608b5d081e 0x2bfa160c475173a 0x2e741648a1302de 0xb0623a82c105d7)))) (q (q (q (w 0x65421281690095 0x2bfa025c6990346 0x12c1628b9d0932 0x21fc00e82c108ea) (w 0x2461d404b89a2 0x103c15a8687032a 0x21fc23a804b16ba 0x1a62025c2c1003a)) (q (w 0x74207824d1636 0x1f52025c04b173a 0x1642e34195853e 0x1a0c073810e856b) (w 0xc31040e78152 0x7436e81d301ce 0x1882073c66b03ae 0xb2410e856d0d06))) (q (q (w 0x7436e81d31426 0x39e33581d701ce 0x130c164cb7b0e8d 0x274407789e10f1e) (w 0x11943c987870b46 0x22a433587650fda 0x1d5c310801d0dba 0x39e36080e70006)) (q (w 0x39c14b81d3058d 0x234164887881cf 0x1d5c310801d0dba 0x39c323866b0eca) (w 0x8431f40e78006 0x2dec41c882d03da 0x1b7400186210e8e 0x1d9423380d9003a))))) (q (q (q (q (w 0x19ac07386f70eae 0x1fdc35e40e78d82 0x1e342078c830642 0x39c387821d046e) (w 0x119c3c084650f0e 0x1fdc2fd40ef8d82 0xbf64b4840f0952 0x13041ac89fd07a9)) (q (w 0xf3c17e878d097a 0x15942b387a9100e 0xcdc16480ef0572 0x1c3c31087730e5e) (w 0x1e04232878701ce 0x188401c86c108ce 0xb0201cc0030eca 0xa43e740e7839e))) (q (q (w 0x8b410540ef805e 0x5f413681388583 0x206450842c98072 0xe1c08842fd88ba) (w 0xc063f8870e8223 0x1d94471838d129d 0x9342b6878d0c42 0x1c3c00e887f0dba)) (q (w 0x168c133827b0506 0x14643c985530f52 0xc9601c87750a2e 0x16ba19bc1070cd5) (w 0x95c04682030c82 0xa84215821d0c42 0xcdc33583250256 0x7436e803904b6)))) (q (q (q (w 0x13ec19b420383a6 0x191c14482670ab2 0x60420c42038406 0x7401c812b0d0e) (w 0xd64192833686b3 0x74e180820303a6 0x2e7c22d81690271 0xe45e1847308ea)) (q (w 0x7340e481388407 0x96c10183018072 0x11aa0e9c1d30f1e 0x85a101c12b02d2) (w 0x19c37b43258492 0x1dd406680d90c8e 0x3643ab40678072 0x6840d482770dee))) (q (q (w 0x2c1c37b4337818e 0xcdc3ab80d900ce 0xcde01c87310256 0x9dc164c2c90831) (w 0xd6601c873117be 0xb2601c818b0591 0xcc41ed8b3d0831 0x19c16481c110d2)) (q (w 0x1bdc063803906b2 0x4e2033c75701b2 0xcdc01c8139839a 0x2d4409c406780ce) (w 0x4e61ed84190072 0xb260e083310889 0x74e0c581d30ded 0x106409c82c902e6)))))) (q (q (q (q (q (w 0x4e6033803907b6 0x5cc03381d30071 0x6fc2d982c883a7 0x4e401c81d30382) (w 0xea41d5834483a7 0x102c1c189b90986 0x1cbc4b484750f1a 0x14643c987a90b46)) (q (w 0x2a7c0a786dd1362 0x1d5c3a381d307ba 0x4e403380390eca 0x11f201cc66b0602) (w 0x6a460b4067821a 0x53c0df8c0304e6 0x78c37f85b08273 0x74e00e818b029e))) (q (q (w 0x1d431489090cfd 0x74c424897b0272 0xe20e9c01d0316 0x6b418488850ade) (w 0x1e9a180c657093e 0x2c420bcc70302f2 0x6fc59287010602 0x740e986e3029e)) (q (w 0xe1438243019806 0xd6600e8701066f 0x1b8c1ac888b02f1 0x195c03c808b03a6) (w 0x63433f809d0c1a 0x63600e88490602 0x306438883870aa9 0x195c30687010816)))) (q (q (q (w 0x27c49184070812 0x63400480310052 0x2124601808b043a 0x6360e9814f003a) (w 0x1b8c32b808f02f1 0xcdc00e81d30e02 0x16aa0bcc01d0e02 0x74356818d0e12)) (q (w 0x6fc122889a83a7 0x5e430681d30786 0x74356814f0e12 0xb40b78ba082f3) (w 0x53c00e83c3037e 0x2c440d68884805b 0xf5c016816d01da 0x53c00e87091646))) (q (q (w 0x743568179031a 0x53c0dc8b9e805b 0x5e600e86ad005a 0xf741f781ff0ff5) (w 0x21720c6c01d005a 0x195c38280d90706 0x6e638887010e06 0x4453b808b031a)) (q (w 0x53c371817911e6 0xb41ee880b05ea 0x2b02008c01d0d5a 0x2940c98b93061a) (w 0x440be826b04de 0x1fe40a787090dfe 0x74356802d07ba 0x5e600e8b128023))))) (q (q (q (q (w 0x5e4371808b0371 0x444248c030e46 0xb41ee880b05ea 0x460c6801d0d5a) (w 0x53c0df81c91621 0x4401683dd0802 0x83a008c01d0d5a 0x5e6123802d8952)) (q (w 0xe1c260889f06f1 0x1ea441a81790e22 0x87430681090a32 0x300c380808b013a) (w 0x195c33f81e71092 0x1ab4384805b00b2 0xf0a008c011003a 0x22820bccc030b56))) (q (q (w 0x1ab40a780110242 0x33c3194011803a 0x63610184748243 0x66a0c9c2830b2d) (w 0x133c5b841b9829e 0x2c8401c41d386fa 0xea41d5885e8407 0x98e131803884d7)) (q (w 0x22ac126801d176d 0x93614c82c310c6 0x3ee14c886301f5 0x134445588590499) (w 0x12fa126c2990586 0x16bc28c83f50f52 0x124432d81031336 0x9bc20483df0e52)))) (q (q (q (w 0x1cd416a821d01f6 0xaf40078015148a 0x24400c82db05b2 0xb0c26888590c22) (w 0x93436680230532 0x29200ac0c7003a 0x2ea2137c273164a 0x70c43981d70d06)) (q (w 0x184413780fb002a 0x87443184d110b2 0x1b3400c82990586 0x196a00ac24d003a) (w 0x9cc06381d70b9e 0x874095817d0b6e 0x93400a801d0d9a 0x218c00e80230586))) (q (q (w 0x71c05740158532 0x2cf200ac0150396 0x2ba07dc2db05ae 0x235c057424d8396) (w 0x93612682990586 0x54126817d164d 0x128c57e4015803a 0xa6400e87ef0342)) (q (w 0xb1c19688dc849b 0xa137c299003a 0x2ef464d42bd802a 0x1bc4a2812b04ae) (w 0x46c15e824d04de 0x1b62126c01d0532 0x7400a82f708ce 0xa6400e88dc84af)))))))) (q (q (q (q (q (q (q (w 0xb9c17b426f88ee 0x1e0c01083968533 0x43c07284670cce 0x11dc5bb826f05ee) (w 0xb9c00a801d0046 0x8612b801505ee 0x8412682c5015d 0x18541c387588043)) (q (w 0x2be1bc837b067e 0x93630b80911761 0x8600a80030041 0x292111c0d90445) (w 0x123c01c425787da 0x1bc2ef889684df 0x1be23b801d0256 0x1fd215ec7250209))) (q (q (w 0xe9c3b642c783b6 0xbae175847485cf 0x21aa180c23f08e5 0x15840e787111436) (w 0x41e0df81070f26 0x21ac3bc80c50bf1 0xdf40608b76818b 0x1b7c0ad81ed164a)) (q (w 0x2c1f78107018a 0x26c2062c7490ece 0x1e0c42486df01d2 0x1ec03a80c7018a) (w 0x9ec3a4866d00e2 0x19243b383af10d6 0x1c4203ac75901ba 0x9cc13d8391056e)))) (q (q (q (w 0x20342b0820d03ae 0x19b203dc5190f26 0x1e5433640c58212 0x3a61c8871104f6) (w 0x1de423188550f11 0x41e45087830e6a 0x171c03a81e304e1 0x3a4083805900b6)) (q (w 0x3a607482768213 0x1b7c099807b0711 0x1ee07480c70212 0x1ec12a82b50389) (w 0x6fa03dc0e900ea 0x26c3a440e9839a 0x3120adc6df0213 0x424106854909f6))) (q (q (w 0x4cc336827903ae 0x246c02d85c700ea 0x3a40a086df0f4a 0x1d2404d807a818b) (w 0x78c36f866d01d3 0x1d6062807504f2 0x1734296805b0251 0x1cd413b8baf0352)) (q (w 0x56a084c075018a 0x6a403d808b0d8a 0x1d44fb80c50ef2 0x314074407b8e6a) (w 0x3a408386de81d3 0x1ec13985b10376 0x1d408489f7018a 0x62c03ac66d0e6a))))) (q (q (q (q (w 0x1e0c44a849c80f7 0x1d40be877908c6 0x1ee03d87890666 0x1c4430682510059) (w 0x7b41be8383070a 0x119400887030d92 0x18cc32b870d0a06 0x31638287010e12)) (q (w 0x3a631981ed0e05 0x215458883310ca1 0x1834001837d04a2 0x3a41c183850e22) (w 0x1c0438486ff0d92 0xcc422140e98e0a 0x38c42a818108a2 0x1c44306824904a2))) (q (q (w 0x1bfc1be8383070a 0x4fc4e487010e12 0x3a400382f70e06 0x31432b87050c66) (w 0x221c42784e0818b 0x1324001825281d3 0x13940d6845f160e 0xb6c5e9841d08fe)) (q (w 0xbaa083c47707ce 0x201449e4109839e 0x45c2c985eb113a 0x8a09fc03903ca) (w 0x9920adc191017e 0x15aa0ddc0d90506 0x221401c4271848a 0xad6245803884f3)))) (q (q (q (w 0xe215bc4890071 0xf5c01c42eb891a 0xcb623c84b0861b 0xf7219bc7e10071) (w 0x128c01c435988f2 0xe1e253803886f7 0xe21a6c4790699 0x129401c41e583ca)) (q (w 0x7a60f480388713 0xf6a0f3c1e70071 0xf2c01c439188f2 0xf163d98038872f) (w 0xe21e4c7e70071 0x28c401c43cb8bda 0xf5623c8a7687a3 0x2a221ebc6a90071))) (q (q (w 0x2f1401c43db88f2 0xf7e58c803887bb 0xe21f3c4791799 0x25f401c43e997d2) (w 0x10063ea803887eb 0xe220cca6b0071 0x22dc01c4421966e 0x10de23c8c12884b)) (q (w 0xe221ccc650071 0x313c01c445d9862 0x11ae64d803888bf 0xe223fc86d0071) (w 0xe2c01c44878b0e 0xd3e1a780388717 0x2a2a244ca2d0071 0x21401c448b88f2)))))) (q (q (q (q (q (w 0x1fe03f8038810b 0x56212ec25d0071 0x11e408d415988f2 0xd1e23c83468237) (w 0x13ca102c4790409 0x11e429c448d88f2 0x12662928038891f 0xe224fc5c50071)) (q (w 0x12401c405580aa 0x128e29f80388093 0xe2252c4790c9d 0x11e435c44a79286) (w 0x9601280388963 0xe206fc0df0071 0x2ab401c44bf9646 0x133e23c8824898f))) (q (q (w 0x3042270cba50071 0x115401c44f388f2 0x806100803888ab 0xe20b3c1670071) (w 0x11e4593404d809a 0x14962a0803889f7 0xe226bc4d70071 0x4c01c40d381a6)) (q (w 0xece1d980388027 0xe2293c5270071 0x65401c422b8456 0x13262648038832b) (w 0xda181c3030071 0x11e40ec403788f2 0x7ce0f9803883b3 0xe21e0c3c10071)))) (q (q (q (w 0x2fc01c42f985f2 0x93623c824c817f 0xe2083c1070071 0x42c3b4403982b6) (w 0xa2421682668217 0x1d320adc0cf0762 0x21342424267857e 0xafe1d783831372)) (q (w 0xec64ac833f136d 0x10b62b9817d09f5 0x22c223cc0210dc1 0x1aec3864529843a) (w 0xbdc48684650f12 0x11cc0e881c901da 0xdec20283ed0922 0x9bc1f68405014a))) (q (q (w 0xfb600c82ee814b 0x257a202c06507cd 0x4bc51384a907da 0xa9c1f343ed88b6) (w 0x2a9c23043e787da 0x17e490805e88c3 0x139416d82d90149 0x17c22d82a707ce)) (q (w 0xf9c115812f08c2 0x1c2a02fc45b054e 0xa2c13c84670d76 0x72407682f704f2) (w 0x4bc095805f1786 0xf9c272849107da 0x17e037845b054e 0x1bb41dd81ed0ca9))))) (q (q (q (q (w 0x7fc01186310dd6 0xcfc1c1836a80df 0x8ae4f282f6814b 0x14b2145c1c91955) (w 0x5f434343bb82fe 0x67c27c43e78256 0x116c09784230e5a 0x308c34d82f6825f)) (q (w 0x1bcc3948b29053a 0x2d441f3843a833f 0x67c23382f70392 0x8aa0cfc39103fe) (w 0x2472115c45b08ce 0x190c385828111e2 0x36c02f822b073e 0x484381419f833e))) (q (q (w 0x33e06787588243 0x1012115c7c30975 0x8aa0cfc19f0fd6 0x33c324422b844e) (w 0x19421040cf8456 0x88423287de873f 0x72417b800301e6 0x1084011832301b6)) (q (w 0x13941b683c7033e 0x116c5dc81a909d2 0x482110c1ff00be 0x11b42058221019e) (w 0x17c0cf842101b6 0x33e22d8bb90352 0x1be40d489d30455 0x48622d868509d2)))) (q (q (q (w 0x1bd4115828b13a5 0x8ac3c442218df2 0x1a6c236840b1956 0x13941b683c705c6) (w 0x17c22d8221053a 0x1442110c0cf0242 0xc8c1e3838700ca 0x67c02f81210442)) (q (w 0xc8c65d4121819e 0x1a6c272836d078e 0x1bfc371829d09d2 0x36c02f845b0242) (w 0x67c22d839f019e 0x12440328ab2819f 0x32ac4764065819e 0x11cc0e4832301b6))) (q (q (w 0x13a4272836d078e 0x19413d842100be 0x1e22067c19f08b6 0x8c4628cab07d6) (w 0x72406783a703fe 0xdb41e3832308e6 0x13a427284210922 0x17c0cf806504f6)) (q (w 0x112426d405f88b6 0x33e23e8b0a80cb 0x15f2090cb8d05f5 0x285c552419f8706) (w 0x1e00380108443 0x83a008c3a706a5 0x27d2115c1cd0392 0x1d9a145c22510a2))))))) (q (q (q (q (w 0x3ec5ef42e392e2 0x15a42f881928647 0xe1e22988808327 0x168405b80330f6d) (w 0x1ed414189c6873f 0x1acc32a83530cde 0xe7c019802b0cda 0x22c35f80a10c02)) (q (w 0x197400e86570672 0xe7e03c83610cc2 0x130c33784e30049 0xddc41d85a3092e) (w 0x198432e866d0706 0xc05b89931856 0xd2c1a68363073e 0x22c32f8a6106c2))) (q (q (w 0x130205bc0790672 0x20fa1cfc377107a 0xbda1e3c79d01b2 0x244c58143ed9452) (w 0x119c61186f3008e 0x3dc34a440585ee 0x15c0c8811316ee 0xa411d84051246)) (q (w 0x22c05080330056 0x20ac05b801d0672 0xd9417683610fb6 0x15e03c834b06c6) (w 0x27c0918a41090d 0x1e416c834d00ae 0xbb410186b080af 0x48c014834b069a)))) (w 0x20ac03c80570812 0x84c1ec848680af 0xc02c8334813f 0x7bc0570d7e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1425561),(3,127006479409216),(6,125355869667463),(8,5131749239324152004140533276934166),(9,8412634141898245996658),(10,139101174456495),(11,125355869667475),(13,1053922586415644778),(14,1581239),(16,16980123835),(17,1491030),(18,125355869667442),(21,12550856839),(22,136904701673640),(25,16711606407),(27,12618689922695858905176),(28,15167537238),(29,15503532199),(31,16980582616),(32,2332739577330310856679650824142879),(33,544755279586764162646475473044),(34,1121530462466408600),(35,1035896640617586747),(36,9335110950026084720754),(37,616564870321618862551986053211),(38,6936818045460558168178),(39,11544100954),(41,8670884046535197343878),(42,9335174026808475754610),(43,950368385308483722),(46,2434136759790973803798492227059736),(47,16979959863),(48,2028471240184499819158772492877830),(50,14020088496555383291949),(51,869290946692620441),(52,8412557564211637756043),(53,247616118444883903609112182790),(54,8412539552562175746198),(55,837755300718526519),(57,842259452384034912),(58,1116995523670524024),(61,1116995523670302840),(63,9335151508811345649778),(65,9298194897145512566875),(66,8338757084265414074482),(67,1053944579668435079),(68,9335110913735824777272),(73,188572083085343),(75,9335174024610325127337),(79,70730646773980264278409330),(81,12215058583),(82,36574249231378683204689949),(87,103372307846721725492936726),(88,22951780374),(89,37783175050993312446734358),(90,1035911484024758359),(91,116010758889502),(92,127248039242166956353658935),(95,124257364795506),(97,851283145185796126),(98,12886179904),(100,9150404801458388541468),(103,7121231436955415420958),(104,1135035756072149085),(105,9335174022960118038642),(109,16980123821),(111,71031550085839608140054642),(113,1026921882392559784),(115,8633945524040234934363),(116,126035128862779262621941786),(117,1035930730847658123),(118,125356205236392),(119,1058448728514551943),(120,1116992773347090489),(121,1116998272919207993),(123,950370585338634391),(124,14564303000),(125,129205704024239),(126,1026923530921771164),(127,138555110105305),(128,1896112208267116600),(131,626472924513706957667308994674),(132,106115422871712),(133,1135043455740772441),(136,12618117929805699014681),(138,616564870210938403607891329199),(139,1072112597870639041122626953241),(140,18943527341844850648433164718503567378),(141,139101174341747),(142,873790146729820294),(143,873792345753075846),(144,1049464069248352398),(145,124804368777350),(146,12618009843414642122777),(147,873791246241448070),(148,873793445264703622),(150,1121508470421790873),(151,1139547610694828205),(152,13087637672),(154,299616249518986732075724759071),(155,100061598179351),(156,69823841746828046554751146),(157,14351810109017361276934),(158,14352026281799475060742),(159,3793263718511453111298992850067481),(161,96768768680071),(162,12215058455),(165,1042415336882693115867868577814),(170,1134990677303369817),(171,1035927981531660455),(172,69520097645399545927237747),(173,940939013525403961419945697309),(174,19194380378),(176,29059383386),(179,842273745968218226),(184,9335110971466762797228),(186,7708093146764150929878369727389722),(187,1040432131049119917),(188,1040456870597681327),(189,197919140266024),(193,9298280512273448853643),(195,34759975017706603835285526),(198,1053944579198673065),(200,1523798),(201,1072180602568011019820156330043),(202,9334894775044075135090),(203,1053944579064422538),(205,1121499123901980838),(206,1414190210337841178),(207,2454456319082075241665387148361762),(213,10552240219536180346906),(217,842273747243294867),(218,842259452384034902),(219,126455582662746),(220,9187518983037966016687),(221,94905288935630121780789279),(233,70124781907120297960218711),(234,103670001262959567227592760),(236,6863013050369298194547),(238,56826525286097205461726659307928371206),(239,11289920813158069854226),(240,11289920815357093109778),(242,102816619585650),(243,100617327632498),(244,102816350888050),(245,102266796662930),(246,29319808829440772280672285),(247,1589839392301080632),(248,12618392664777339625542),(249,1139547609688113266),(252,14020088496554242416693),(253,63140865398124028221031242144504447042),(256,56524034345510701504708722),(257,1058472919313989746),(258,8375659580162179407987),(263,1121523316110491816),(264,16711876777),(266,8523238035801190285451),(269,68915893012529460500824225),(271,1026923530653245579),(272,7505108112779465355210474054443063),(273,27506272499035295497576470),(276,309519770017737215012013072406),(277,1121523316110532783),(279,1441187618846318617),(287,15906201768),(288,12987070844371909402653),(289,16711540905),(294,103368765905215941753102391),(296,136903694557337),(298,96218677297287),(299,134702188298408),(302,1058472919582482546),(304,9150449853955188408377),(305,1032479775902164654429017956383),(307,136345482371159),(309,14315123814493904920642),(310,15503581353),(311,124258908258418),(312,873798944769253529),(316,1062978720179241074),(318,623996740063539188497021026335),(322,1121498024323154006),(325,3579060208551573512217),(326,1058470170803527819),(327,125355869667495),(329,1121499123834757255),(332,126455515381784),(336,869295894897729693),(337,157788039290935),(340,8670996641473952604302),(344,2398346976348290105366),(345,1062978718233125037),(346,134155586650226),(347,134155586912370),(350,477898052143236709364611104790),(351,36574249231378683204780061),(352,11437526291493953937430),(354,15503728809),(355,4243016880121228550166),(356,1058470169058599082),(368,1805998431794724930),(369,138555109081181),(371,8458391237142673787398800298926106),(373,134154512908402),(375,139103657549970),(376,136355147202680),(379,1425454),(380,8523220017003292156018),(381,1026916933852004494),(382,562982392370028573),(384,11812561064),(385,71032915325061543570718834),(386,1288131758478581782),(389,56523075042764573104979992),(390,129208120270962),(391,71032804491461518702272672),(394,128656552321162),(395,128653061865561),(398,837753100084912186),(400,136904701575352),(401,1058449279075877039),(402,1121496924475826326),(403,1062978719977930920),(405,702645111263797276),(406,138554908508275),(411,7158178972145177116786),(414,4021867635813772705836),(417,1121512868468359341),(418,7626493056676983223126425174900802),(419,1540294300586934339),(420,36574286205931623916429337),(421,14228807826),(422,14161166451),(423,75264303281182180078108786),(425,5131994359914411246737367526473750),(426,6715047236227018670106),(427,129207784300683),(428,15705333875),(429,11806781000567619321912),(431,14564352151),(437,3579078226249758760989),(439,15704211503),(441,1032479775976032704315389599826),(445,139104933027954),(451,36573585126071831024336951),(452,136905641074802),(453,1032495794575179479632694444058),(455,10552672619532743835735),(456,15436898419),(459,842273746773524594),(462,1544785255830536266),(463,36573843362474465589395478),(464,3394610782210705539094),(466,8633778846318163386395),(472,36574249204354882658844697),(473,8670811988390866919538),(474,7158178974346951868550),(476,8486322025807008301209),(477,96768768712843),(478,307039356319764441765379588124),(480,581890458266250536891381235826),(481,1040432681274704047),(482,1058473471284658290),(483,3357676757270472679446),(484,124259109585010),(485,134155586928754),(486,12618090910408166268950),(488,124259378307186),(489,207263780757535),(490,6863013045421294633075),(491,846779544618819698),(492,15705358563),(493,9335169523209788039283),(494,9298276030114566692978),(495,1135043460707270770),(497,138554170458236),(498,206716307021912),(499,8486344547104082747565),(500,842274297670066290),(501,4464634536726975143992),(502,1035923581605855366),(506,1099002566443196530),(510,15705358432),(512,846779546565165170),(518,931043344219167655751412547668),(522,128655142739998),(524,842274297670320242),(526,1139535512979595432),(527,15705358422),(528,1139547610761625714),(530,138555109695602),(532,138546787590233),(533,869290946961055897),(534,76471457992660213396561974),(535,127558852468871),(536,562999985562935327),(537,1139539913844588713),(538,27506309415048039130251290),(539,9298280536463375671411),(540,1098993770350174322),(541,128658297012282),(543,129207784521896),(544,1116998272918429726),(549,128658296766492),(551,15705358426),(554,1032495794575179479080858001434),(555,1058458625931321514),(556,58035154658990141859135519),(558,1139547610493157490),(559,8670816494190054449266),(564,213862125977646),(565,1139547609687883890),(568,136351924822074),(571,16980582593),(572,869297544634531894),(575,1139547609419415666),(576,10469466139),(578,12618090910408166268998),(579,124256760512626),(580,9187537021625127215218),(581,846779546498056307),(582,6863017558368448749683),(583,8523413677836462268531),(586,139104931725359),(587,100617059377291),(588,124255217016946),(589,873801143859667117),(590,125355869692072),(591,58639839069354975934070898),(592,100616656593031),(593,107214867447922),(594,136902151053427),(595,842273747041992818),(596,16711999661),(597,15532703502249109282872),(598,10588976090494949449784),(599,138548934877277),(600,6863013051470286495859),(601,138555110105300),(603,12654984380961251581974),(604,4612208489316584456252),(607,1058473471284396146),(609,1585335794821455960),(611,846779546565034098),(612,626472923923384135057493393522),(615,139103456010355),(617,113648325319781065383968884),(619,76471716269595242729095282),(622,34760196392146838866862102),(624,134155587002482),(625,139104597278893),(629,14351864145614343323654),(630,58639839069354975732777094),(631,14315123789751604543522),(632,235848935399449),(633,1135044010865786995),(634,15089887040847405711394),(635,626456299680560257235109888134),(636,9335174026812167127234),(637,9334894774494520754291),(638,3547451),(639,15570837679),(640,15436464218),(641,128658297061440),(644,71032878224385271357874344),(646,3449113),(647,3547417),(649,36573363643530361125937174),(650,37783396492985339442855992),(653,100617059385513),(654,5111746645576305762677665007599676),(655,194071923007513),(656,1425511),(657,15705358366),(658,1139547609687761010),(659,37783138157505163483897887),(660,101709187899414),(661,6457108103609828458526),(663,129361814882671981649944602),(664,4243161012903637934105),(665,16980467881),(667,136352797950119),(669,3186995),(670,34760011924705551143452694),(673,12765561280206010277919),(675,3394610782212584628246),(677,3547447),(678,4612095886679368613917),(680,55617339620467223978008607),(681,3416379),(683,475406757559489587491872391193),(685,1558361479949549659),(686,9150404784419448447030),(687,80273610948675),(692,3547457),(693,873799495061987497),(696,1787984033285242946),(697,100067102228534),(698,1824012830304206914),(699,1837523629186318402),(700,80273610948709),(701,136903694672041),(702,2332729673507802052770283804704802),(704,1121502422637977753),(705,11806479223652350386231),(706,15201252107413974097985),(708,1058448728514699406),(710,34760196396652087829258262),(714,11437373169657520209951),(717,3514715),(720,80273610948638),(724,1441288232415461441),(727,2066283055127776673814),(730,3481959),(731,8412562077157583814810),(732,58639802126322834567553158),(734,824242854582894678),(736,1139539910891774106),(737,940872213068874027727917318210),(739,1116972981198831736),(740,846779545692635279),(741,1022419930287661190),(742,103915594293390),(743,3209985700644520189978),(744,3416435),(745,833266547921461338),(746,869297543762387097),(750,1139547061072363626),(753,15237447501882203758617),(755,1950108670390165526),(761,309521584070553912365539541018),(762,581901641088376937585229111430),(763,1135037413930401964),(766,4612122915974116999197),(770,684627416971264024),(771,73753145830951484157288512),(781,94569275523096),(788,824254950485975175),(789,1441187618846343197),(790,1035927976699158551),(795,8560316192426871554242),(818,391858252255846422),(824,1292580927314640918),(825,414381199000330266),(827,819735405792378934),(829,837749804301860922),(833,252231819058208793),(835,8486322025807343861928),(836,11544100950),(838,80273610948698),(840,80273610948704),(841,12618437700773613142038),(845,873801694353678509),(846,194067493543961),(847,10551947485560401289245),(849,1121523315305160857),(851,138550009200764),(853,1012665177679264893948108488729),(863,10201784459),(865,102265050619931),(866,1026921331898515606),(884,12281446447),(888,102266125484090),(952,864774697379110967),(959,9298010279247604285505),(969,3383583),(971,9187518983037966016681),(973,12765709902292852555850),(974,1288079525166702614),(975,1288165845353037846),(976,139104126099486),(977,29058670648),(978,96218677321867),(980,3449209),(981,1062916038419030072),(982,1035933474257076246),(984,837722313356206107),(986,16912195614),(988,4464634536726975152184),(989,2892063),(990,23689682966),(991,3088695),(992,136904701657289),(996,15839617219),(998,3547423),(999,1058448728514674830),(1000,175926223003677),(1003,10551947485560669921311),(1004,864776898751496253),(1007,1288158146489827354),(1010,1139531664017686696),(1012,1441220604597854264),(1015,139104596893867),(1017,12618117935304398225478),(1019,16980467944),(1020,1044962122311065775),(1022,139103993348298),(1023,309521584070549423609117614102),(1024,1139513522008596634),(1025,80273610948694),(1027,3514721),(1029,1040455772025577647),(1030,3449143),(1031,4612208486566060326968),(1033,3383643),(1034,3579082731499056414794),(1035,12765583798204147130397),(1039,37783211917454912755327005),(1040,1134987379708313724),(1043,391843957598208031),(1044,3383607),(1048,1933481),(1050,3449175),(1052,3579060201952221806617),(1053,3383639),(1056,1292563332980850710),(1057,1139539910891774108),(1060,1040432131183337622),(1061,136351656386614),(1063,3416445),(1065,1116998272918749241),(1066,8670996642022903054478),(1069,4243142982560129671199),(1070,3247018808625449877526),(1074,480377561656164984347566645382),(1084,3579078226246335963158),(1086,1062978718233223343),(1087,106115490054319),(1088,1441218405574606903),(1089,409872651033993247),(1092,2842967),(1094,2066283061724846440470),(1096,9187352347652193116329),(1098,127006881996969),(1100,126457260597382),(1104,1040432130981970062),(1105,1035891143059628115),(1106,6604326222345617530906),(1109,873804443132747949),(1110,15503745190),(1112,35737886253078),(1116,102816149790859),(1119,139104932429854),(1120,57128644878783260614418486),(1122,15704899680),(1123,16912711773),(1124,129206173802669),(1125,1058472369826644083),(1126,1116994424628682904),(1128,20871389240),(1130,3383667),(1131,12416581801),(1135,127005338452103),(1137,13872496542762679066649),(1138,1135043453391888414),(1140,4612122917624928018491),(1141,27649384508),(1143,4464580488031405129753),(1146,175930249584699),(1147,1139539913509134511),(1148,37782510941183411803840543),(1150,9298028310144627318940),(1152,6863008486290155315225),(1153,102815948431456),(1157,175929981149239),(1158,139103993348266),(1163,1116999922856960055),(1166,11585073225236054728730),(1171,3579078226248617910301),(1172,1693481561116835896),(1177,1026942225639629000),(1182,13872496542762007986201),(1183,113643639274792352479641625),(1186,869297544030929050),(1187,10201538649),(1190,138544975421470),(1192,136905573990569),(1196,1288077324264357913),(1200,1292566082363932698),(1204,16711999664),(1206,3394610777814538117142),(1208,1135043453593067613),(1210,12765709902292852490266),(1211,3579082731499056414746),(1212,571996609764109550677930729494),(1213,1058448728716075162),(1219,1544765462205054998),(1221,1396214294534086678),(1224,1139516820946133145),(1225,1121530462130856089),(1227,23018594326),(1228,396364601467592726),(1229,3247018808627060531226),(1232,127008761110697),(1240,1288077325875011610),(1241,307044495029306091031446962228),(1244,1585333595798208599),(1245,127008761045127),(1251,4464548965583463874585),(1253,35738154688538),(1259,62679277158430),(1265,391848905467682847),(1266,15839125677),(1269,11544100960),(1272,15772025005),(1273,1139544860908806301),(1274,12618009843415447429145),(1281,103674724075314193145274424),(1283,13651113095330674655303),(1284,15772434637),(1285,7626953570371634206016490371997718),(1286,226507516026905),(1287,157788039290905),(1298,13873572905823675138136),(1299,139102986281117),(1305,19194372127),(1307,13651113095329869389874),(1315,4612208489316651565116),(1318,157236001693727),(1326,1058449279075721355),(1332,869295894964699288),(1334,136904701386927),(1335,139104932946151),(1341,21476352065),(1344,1040432681274695830),(1345,9187505488733100589209),(1351,7158124910807975280774),(1352,842273746773524627),(1353,1139539913106366621),(1354,1121523865061089449),(1356,8523413684433464967302),(1357,8670987639222433071242),(1358,127008157278374),(1359,1040455770549117094),(1360,128654404550762),(1361,9187518948946930573371),(1363,16979976365),(1365,436899747295928376),(1369,139104597016749),(1371,11437499272096421175334),(1372,106115422945453),(1373,227052842377241),(1390,16644776141),(1393,824254950418882710),(1395,16712040649),(1399,12617969311018801094687),(1402,129207784399021),(1407,1026917483809177768),(1409,138553901154351),(1412,6936818041613878362142),(1413,11544100894),(1422,102816283992218),(1423,1040422783455182983),(1429,1139539913509036205),(1431,837755298839748666),(1432,139103993397424),(1433,9297978721614351261750),(1438,1058470170803527855),(1440,130304678666394),(1442,127005405601927),(1444,1053968766440915078),(1445,11879702558),(1448,129207784300717),(1451,1053944579802652841),(1455,16712106153),(1467,16644243545),(1468,1053925882802675799),(1471,869292046606991390),(1475,1121502422503882782),(1476,129208119345182),(1479,127555698098265),(1487,1053944579198673062),(1495,136350985945208),(1497,1134973634403524694),(1500,16979984557),(1501,85772310077578),(1503,68915893012529460567990440),(1505,16980467888),(1513,15235121320),(1515,869297544769167533),(1520,176477455179807),(1525,8412544060559849742471),(1532,106115557187614),(1535,842274297670353043),(1537,1040432681274720431),(1539,8523422683936205406358),(1542,127001244287006),(1546,11437499272096421175318),(1547,1022418831984132266),(1548,1121521114201645228),(1549,846779546028318867),(1553,15705358383),(1557,229),(1559,16711688361),(1563,96768768704680),(1567,100065758928919),(1569,102264782405655),(1570,126455381295206),(1576,1441187618913443865),(1589,188022327369750),(1593,837770698042949747),(1600,2398342472748662759446),(1601,136905574113464),(1612,15772016813),(1620,136905573728425),(1621,1425515),(1625,698108525884882975),(1627,11745435783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144450809f0389 0xc02c80f70626 0x1e41a680570d7e 0x15e23387ac80a3) (w 0x64417a83390cc9 0xccc10a8002813f 0xd2c1748899013e 0xc405080b70116)) (q (w 0x19ea04fc05100f2 0x1a341b183f50446 0xce4045834b069a 0x200c09182f5016e) (w 0x1e40288031013e 0x27e214879080a3 0x3bc21e81eb0791 0xcd418a800304aa))) (q (q (w 0xc401780090146 0xd3402880a70052 0x2603c834b05da 0x1b4438187711161) (w 0x1b441e386c68053 0x30ac2158afe805f 0x14661582f28063 0x3200bcc2b002d)) (q (w 0x30ac541400d9856 0x29e615893280f3 0x2efa05bcc2b17d5 0x30ac60340ef9856) (w 0x44e615834e81ef 0xc9a0f5cc2b0d89 0x30ac07e42139856 0x856615849c81fb)))) (q (q (q (w 0x16da071cc2b01c5 0x30ac10f42239856 0x8ee6158854843f 0x92174cc2b05f5) (w 0x30ac18740259856 0x3b661580ec85e7 0x1a217dcc2b09f1 0x30ac14740699856)) (q (w 0x1b6615806c851f 0x18da069cc2b01a5 0x30ac009430f9856 0xc5661584c88027) (w 0x83a181cc2b0605 0x30ac10d420f9856 0xaa661582a88437 0xb20bccc2b02f1))) (q (q (w 0x30ac090402d9856 0x8ae615822a8243 0x1d82160c0910581 0x73c3b1846312d2) (w 0x75c0ed83de864f 0x18f40df82fd07fe 0x68c3b484750dda 0x1b4c06d8bd70542)) (q (w 0xc9c0e78661003a 0x27aa150c3fd10fe 0xa8615083fd058a 0x17c1508b5713d5) (w 0x5600a801d0da6 0x543b480e70e99 0x73c46b89ea85fb 0x145c3eb434b8542))))) (q (q (q (q (w 0x1d3446380e90046 0x10ac31e82890196 0xbf4376834b119a 0x1b4c3b180150ed2) (w 0xa8400e83270cc2 0x32e24882ea802b 0x9d413d8be11101 0x3a6468859503ae)) (q (w 0x1b4a13ac09b1901 0x3064099808f0b5e 0x1cf43e08a9d0c2e 0xc3c03c80d9043a) (w 0x1984641840f1566 0x11ac2108329007e 0x1bb43a6837b0e3e 0xc7c03080ac8543))) (q (q (w 0x32ac23389d680c3 0x10ac06742fd85ee 0x2e1c43f40cf821a 0x19545fc865b1156) (w 0xc3e0618b08821b 0x24e04d809318d5 0x31444ac825f0b29 0x24c38a4327844a)) (q (w 0x73c03380308127 0xc3450483028063 0xca6077832280cf 0x196201dc03b097d) (w 0xb3c3cd40938126 0xae437e434b85a2 0x13042058475039e 0x164c41d85690bc2)))) (q (q (q (w 0xb44166838306ea 0xd3e41d8a0c869b 0x1caa1b0c4670d5d 0xb343f9436388c6) (w 0xbe42af436585a2 0xfd6655872a85f3 0x2f4a159c4510565 0x101615984450a36)) (q (w 0x101410a81cd1121 0x24c36582cb0566 0x1b2c2bd802c842b 0x289c01244218126) (w 0xeb41d787370c6a 0xd9221ec719074e 0x1c74224c34b1112 0x8741a644538e6e))) (q (q (w 0x1b2c38e83f502f2 0x108439987150126 0x24340768bc2869b 0x114c230c30d1342) (w 0x10843998715069a 0xd3638c80930d96 0x19e1a682cb00cd 0xd341e884b30795)) (q (w 0x2ec17c80f48797 0x6940d1817f017a 0x15345e982590c6a 0xb3c372808716ae) (w 0x1b2c0b98719003a 0xd7c21c40bb8126 0x53c0bc80bb072e 0x1b2c1e580ff1956)))))) (q (q (q (q (q (w 0x1cac39b834d0126 0x305c1ee40bb80ce 0x204c1a5871c817b 0x2f437287e90ac2) (w 0x5e40df821d0392 0x1b2c00e86fd029e 0x32ac39b87190126 0x2ee033872b0176)) (q (w 0x83c12184650d5d 0x2ec033872b0952 0x34c0b5845c80cf 0x2ee20789690952) (w 0x116c23a816b0049 0x32aa069c06708da 0x118439580d302f2 0x34e04986cb00ce))) (q (q (w 0xda41b384e30025 0x1044209839315ba 0xd3403380bb01a6 0x176411a813a8027) (w 0x17841fd840d0982 0xd942c7883b0b6a 0x416982cd0706 0x1b2c00e86fd05be)) (q (w 0xb3c1ce40678126 0x264c30740bb85a2 0x24c365837d070a 0x10f405d81dc81a7) (w 0x1ccc1bd80d30836 0xb74166840b00ce 0x1400086810e42 0x134400987270e32)))) (q (q (q (w 0x2ee1b1872680cf 0x2cc422681cd0425 0x4c0338aa70176 0x19e38e81b10e2a) (w 0x111c1888ae700a1 0x17c41c484d5042a 0xeb422488130e66 0x1c64165871d0696)) (q (w 0x34c0ee40bb8922 0x11242cc8733106a 0x1cac05d871d0696 0xb34033873708c6) (w 0x4340872105ba 0x1c9c38a8719000a 0x4c39383610026 0xb4416788828003))) (q (q (w 0x4e53d8216800b 0x1ccc30782490641 0xdd41b2837d070a 0x1b2c16882cd0e2a) (w 0x95c19240678126 0x1ccc30780d30af6 0xd1c1b2808f06fa 0x2d4438c87150162)) (q (w 0x41c886590e3a 0x119c35784630e56 0x2c604986cb0e4e 0x1b2c00e80130df9) (w 0x174424181d70126 0x2c42c9858b0ad2 0x4e00082d105a6 0xeb437288f70e6d))))) (q (q (q (q (w 0x1c6438a83c70a7a 0x1cac35780130116 0xb3c166846308ce 0x1c9c38e865905a2) (w 0x1962009c0010722 0x163728719000a 0x13b2058ca6f0025 0xa7c06380bb94ba)) (q (w 0xafc1c18635086a 0xb3c16680b10e66 0x1c6438e82d10596 0x1c5404986cb0056) (w 0x19a002c001000a 0x1439b834b1112 0xfd4009871d0e32 0x28cc54040058362))) (q (q (w 0x4c04986cb0cb2 0x1b2c00e86fd14f6 0x1f3400286af0126 0x75c24185d70ad2) (w 0x600082d105a6 0x2124601808b0a51 0x7437e86590002 0x1435780930d96)) (q (w 0x8ac4b440018026 0xf240f3811c800b 0x1264070401385ca 0xd141bd871080cf) (w 0xcec1d586070e26 0xddc1e784c307e2 0x1c041c2885d0d26 0x1e4c3d488350b46)))) (q (q (q (w 0x3643ce85030a32 0x24e000870b0e06 0x2c620b824709e5 0x15a069c2930019) (w 0xbdc18683970116 0x3405e83dd028e 0x9ec00e83e901a6 0x172c24340578802)) (q (w 0xf6205ec1e501ba 0x15c1ee816f085e 0x2f41f480d3001a 0x3620081950536) (w 0x63c0c280b7023d 0xb240c08c3680af 0x142205bc489061a 0x258418240bd8256))) (q (q (w 0x27c2069c25b0902 0x106c01d40dd8352 0x90c35a850106de 0x3d612180028077) (w 0x47604582190289 0x235a09dc37b16bd 0x111c573414782d6 0x12441c484d5072a)) (q (w 0x130c2d2884f1952 0x3d40a3837d075a 0x90c17b403b8076 0x5fe3b0816f88ce) (w 0x17dc1c48ae70729 0x63e20b83030996 0x4ac01d871f02fe 0x3d409d814701f2))))))) (q (q (q (q (q (q (w 0x3e4095818e8077 0x4ec0a3803b0e72 0x5bc3c240f581ea 0xee09d803b01ea) (w 0x23a415c89010c15 0x3d626185ad0ad2 0x26ca01dc03b0421 0x3e600083ab0752)) (q (w 0x162209dc30d07bd 0x2cf457a80250662 0x5be0fe80f8828f 0x42c26983cf015a) (w 0x12d4054877b0ed2 0x1e2c08987848217 0x5fe0d88cab08ce 0xf6418380a708ad))) (q (q (w 0x117423f87ef062a 0x29e1bd852509c2 0x113c0c7c1c90179 0x6040d68278832b) (w 0xa6c01240b7816e 0x109c3ef41a3893e 0x16b43e680c712ea 0x1e8a0d2c5a31026)) (q (w 0x1bd46558179043a 0x131c2ad843883bb 0x9ec141849103ba 0x204c2d684db09aa) (w 0x7f62d2884f0b46 0x2624880090871 0x131c0b3827b09b2 0x7f42d2884f034a)))) (q (q (q (w 0x6961d6801d000e 0x1c0d288f503b9 0x6962d68569003a 0x2ddc016c03b0059) (w 0x6961d681a5079e 0xc5c01c84630169 0x326417b403987b2 0x2d43a141dd88ce)) (q (w 0x9401c81dd016b 0x8ea01ccb770076 0x7f615981dd8662 0x66a107c12b0dfe) (w 0x5a61238a9502d2 0x84614d81850915 0x12f210ac7bb1371 0x7d407c42198f7e))) (q (q (w 0x168c25e83cf0986 0x3e628c87930f52 0x2232115c9b10b9e 0xef207cc10501f2) (w 0x42b841058002 0xa4e00082e084f3 0x15da159c0010ae9 0x427542c98002)) (q (w 0x7ee00081fa8597 0xd12166c0010af9 0x419e42cf8002 0xb4e00085c285a3) (w 0x67a135c00104d5 0x4030419f8002 0x3600684a68003 0x64201ac1570069))))) (q (q (q (q (w 0x6d40c8406184b6 0x1e00e800682af 0x4520dac24d0e79 0x19c44d84115803a) (w 0x8b4000424d8136 0xb761138a0a8003 0x676143819d09b5 0x35c1d5847b12ed)) (q (w 0x14ec165829303c2 0xd7404085050a0e 0x7d4056801f00c6 0x18c55d850a80c7) (w 0x17a42a488e30416 0xe34046868309e2 0x2365e9843e80c7 0x102206bc4a3023d))) (q (q (w 0x36438d41e185aa 0x8342a2855304d2 0x78409985a10136 0x76c08f812302e6) (w 0x7fc33d867701ae 0x65e54d819681af 0x65a06bc0d70321 0x48c06b86cd1016)) (q (w 0x35e08f82d705aa 0xb540cbc80b1955 0x35c0c2801b0246 0x524098401b823e) (w 0xb54091801b0812 0xb5419a401b823e 0x2a6420481bd05ae 0x6c08f82d50246)))) (q (q (q (w 0x95a06bc3ed0037 0x9bc15b84250486 0x47c17782d90246 0x35c00d8b490302) (w 0xeb419f86728247 0x1a3440180d90263 0x20840c5867b0d22 0x168400d82ef1692)) (q (w 0x6e09180d7023e 0x35e1d384e90f69 0x31ca08fc1a9035a 0xa7c585816b02ca) (w 0xebc31387b501ae 0x35e08f86610cbe 0x47e0d081a904ed 0x6fc10e8133040d))) (q (q (w 0x9a413d81730586 0x76c2a48559123a 0x25c12387968247 0xeb42f940978162) (w 0x182c31280d903b6 0x2c613d8297054a 0x3b20a4c2970645 0x5960e181c502d6)) (q (w 0x1e2a0b5c02b010d 0x1d143aa802111f2 0x606334801d0db6 0x139c3c484911449) (w 0xacc15285bb08d6 0xd441d380d10756 0x20d42d18377079e 0x1f5c28c87930f52)))))) (q (q (q (q (q (w 0x21e432281810dea 0x1b6c3a2809b0ede 0x6b63aa8669003a 0xe0c3c4824f0641) (w 0x1d141f781ad06fa 0x145c42782d2835b 0x160424886450d3e 0xe0c3c4824f099a)) (q (w 0x1e2c068837d06fe 0x1d143b780210302 0x1d54334801d0db6 0x1e2412781148303) (w 0xc432281ed0706 0x6b40c08c2305ee 0x19a400e86db0e8a 0x264432241158eaa))) (q (q (w 0x173c06883af043a 0x1bd40ed80d90a8e 0x1d5408a833f0302 0x7436d87450136) (w 0x19414941158cd2 0x8f402e854f050e 0x1740fb81f880bb 0x26e41e7815f06fe)) (q (w 0x20342d18c15041a 0x145c28c8793109e 0x262c175405d83b6 0xfac2d684910a96) (w 0xfcc09e4065879e 0x130400f816304d6 0x168c2f082c11372 0x4442c9883b0a96)))) (q (q (q (w 0xfc5bb4111845a 0x185c0aa813d86fa 0x41c11f840082bf 0x41e270841d09ca) (w 0x151c2cd808b0a5d 0x58e06c85430506 0x2c720c0c1830769 0x18544a8861b1966)) (q (w 0x184401981810c02 0x87c1858b1c8307 0x207c2ff857b0c36 0xc740c081830922) (w 0x74019860d02c6 0x13443088b7706fa 0xcfc0af8617075a 0x60e30086150c26))) (q (q (w 0x8444558cab16f1 0x13344a8861b04a6 0x184c3088b7706fa 0x47c5a08472835b) (w 0x151c18e80c70c36 0xeb4309833f0742 0x60c0a2815f0c2e 0x203a0dec6010c2a)) (q (w 0x10c5c7827b043a 0x18340958b770836 0xdb41b882ed0922 0x3342ff81ad065a) (w 0x151c18e84d10742 0xcfc0af83ad028a 0x185c30086150c26 0x6f461781bd0306))))) (q (q (q (q (w 0x2a8c306404396ee 0x18541d6801d0072 0x2ddc021815f0c2e 0x67421382d08307) (w 0xc642a9884f03f6 0x3643eb896d0a2e 0xdfc30c8601028a 0x60c30483ad0c26)) (q (w 0x57c30a8617128e 0xc340d241838086 0xbda01cc0bf0072 0x2d41a184670392) (w 0x13341c48b77081e 0x18440cec1d304a6 0xc7401c80250c26 0x18540af86170306))) (q (q (w 0x10c5bb803b06fa 0x2d608980b4835b 0xbdc6558467062e 0x184401281ad1156) (w 0xc7401c8b770076 0x57c30a80430306 0x21940dc40398c2e 0x10e38b81910046)) (q (w 0x6442e081571085 0x55c10f84f68227 0x57e38b81910046 0x1494083c37b020d) (w 0x8c0c881690d12 0xaec05581028307 0xa4422a85630a2e 0x197401981a30656)))) (q (q (q (w 0x31c00e87010e2e 0x7940b48689163a 0x60c0aa81910046 0xe1439d837d16ee) (w 0xa841ec40ab8072 0x41e08381f28307 0x154153818309c1 0x107a02ac1f306f6)) (q (w 0xa7408982f70086 0x8c0198191092a 0xcac14889ca8087 0x60458e80c702ae) (w 0xcc32e804302aa 0x740b486890e02 0xe1401181910e2e 0x44e01c8b7706fa))) (q (q (w 0x8cc3f4862b077d 0x9e411784f50b3e 0x1e4c18d85610592 0x23c1e3879d0a8e) (w 0x1e4c13f88ea82ab 0x1a3c382879d02aa 0x556330808f0eba 0x145c10e85d10441)) (q (w 0x36439e879d06aa 0x7436981db0cc2 0xe045bb837d02aa 0x1984047874d067e) (w 0x60e089873d0072 0x31c03988c70741 0x27ac09e8181163a 0x2ddc1be81690066)))))))) (q (q (q (q (q (q (q (w 0x23c3a6833f0e3e 0x1bb439e80390cc2 0x116209ec1130306 0x122c13d829b052a) (w 0x1cf20b4c6611206 0xe4330822513c6 0x6b6089813d0da6 0x27ac0d68c2f0e09)) (q (w 0x60c3768b7702d2 0xd6a089c13d0226 0x15623f8055043a 0x1da43f481190375) (w 0x554117834100aa 0x1d740ff801d0e0a 0x154c01d80250332 0x1e743c985610a2e))) (q (q (w 0x1bb43a6873d011e 0x155c3b441198cc2 0x1e4c2b080d900aa 0x1d3439e808f0f3a) (w 0x2dc05e40558dda 0x2d205bc015038e 0x2dc17b88c508ce 0x198408c86d300aa)) (q (w 0x2ac39e8381004a 0x2ddc01d837d0072 0xe2c28b40558226 0x31c46387d912b2) (w 0x740f284a7001a 0x2d63b4874d0e7a 0x2d439e871f0339 0x1541be81071206)))) (q (q (q (w 0x9401c80ab0cc2 0x2de0898b770076 0x9cc063821d1149 0x2dc14a89451572) (w 0x9448180b50da6 0x2ac330873d0072 0x44c01d8055020e 0x10201cc37d16ee)) (q (w 0x412020c24d07ee 0xf343ac4055863e 0x2ec4d0841e8157 0x1c5c14f815f099e) (w 0x1ee205ac19102ae 0x2de3a58bb3075a 0x2d431c83af1555 0x64439d80b70056))) (q (q (w 0x1cf400e8701046e 0x124451b40b58e92 0x192440089f303ae 0x1e7c06383a705c6) (w 0x25642e8858d09ba 0x164c2c5808f0f9a 0x1d9c3ac80370cda 0x163205bc039016a)) (q (w 0x65a008c33f0022 0xde41ac875505ea 0x28343d5883b089a 0x41600382370022) (w 0x195c049c0930dc5 0x44044844e820f 0x740828107046e 0x1ffc41d8584820b))))) (q (q (q (q (w 0x44e11b8039079a 0x1d6c08cc2830a29 0xe411b81130dd6 0x195c0038092827b) (w 0x7401c8105027a 0x35c2198b0a8127 0x105420440d7889a 0xdd417a80d706b2)) (q (w 0x67c1d38a03144e 0x7432b864d07de 0x197c19f836b0c4e 0x35c044852281af) (w 0x19ba06bc01d0cae 0x195c11b80d70232 0x24c047801d1886 0x24e01c80b5016e))) (q (q (w 0x1e8c17a8593015d 0xd643aa8cab1016 0x1482057c0390112 0xe44227875311ee) (w 0xe411b8011015e 0xbdc1c888f6815f 0x2bc37480070a06 0x2dc01c80b5003a)) (q (w 0x5842f540af8126 0x8dc089875b127e 0x1c0c059871281af 0x2d400e80af01ae) (w 0x14aa057c0b70072 0x19a420a8cab1522 0x1ee2082c02b04b6 0x41404488e50f6a)))) (q (q (q (w 0x22c0478657046e 0xe405a801d015e 0x1982049c093016e 0x2d4049874d0a62) (w 0x3cc34140938072 0x1be4400802103ae 0xb8c4d8879d018e 0x7b42c687cd0c92)) (q (w 0xdc33680910b26 0x8c01c87590dbe 0xd3c0f840378126 0xd64227897905ea) (w 0x8c00886d10112 0x8c01c80f101ae 0x11e436340af828a 0xec42c680d9075a))) (q (q (w 0x8b407986530da2 0x18a05ac1450046 0x3641f0802f0cf2 0x13741d8839f0736) (w 0x1baa017c33f0b1a 0xbe01786d110b6 0x197c32a84b70799 0x18a017c02f0ca6)) (q (w 0x19f4364870709ba 0x18a05bc6570e06 0x1b8406bc6a50ef6 0x24fa089c4dd0ffe) (w 0x44c368875b07a6 0x197c47283488227 0x2dc01081130ca6 0x2bc05a802f04b6)))))) (q (q (q (q (q (w 0x24c0118039028a 0x265c0da402f806e 0xbc33086d3028a 0x127a017c0930072) (w 0x7bc2614037853e 0x9fc35580ac8127 0x77c28382650102 0xc7c29d82930592)) (q (w 0xf3c135833b0682 0x15842d18377045e 0x1e4c2a9850d106a 0x1e7c06c85170a32) (w 0x1a843bb81ff0df2 0x23c43c801d0e22 0x291a040c66d0eb2 0x25c40b3827b0012))) (q (q (w 0xdc2e5849f0f22 0x192404080bf0056 0x1d24336808f10f2 0x41a004c7590e6a) (w 0x740038657011e 0x144c17e40818322 0x5e45ab8258815f 0x23c05740b5803a)) (q (w 0x2d465582fd0dea 0x32aa05bc4610322 0x2dc2308755016a 0x44e11b8088816f) (w 0x148c21d808f0a25 0x113a08cc1910226 0xe405b81190226 0x46628f84c2816f)))) (q (q (q (w 0xe408c8a0f071d 0x2404080b70322 0x57205bc039005e 0x2404080b7141e) (w 0x10e2040c02f0072 0x1ee44bb84910672 0x271a05bc3af019a 0x127c3a5827b075a)) (q (w 0x8dc05b8639006e 0x74380873b0cba 0x4fa05bc0bf05b6 0x9ec02640cd846e) (w 0x44c1d78105138e 0x33401580370c4e 0x9ec24f8626809b 0x1ed433789c70bfa))) (q (q (w 0x8dc066865f009a 0xac05b80bf05b6 0x340c58502809b 0x1ba4062800705ee) (w 0x2400e8081009a 0x2d2004c039005e 0x24a41e2400d83ca 0x217428c82f50f52)) (q (w 0x13604780d90f3a 0x8dc39e80818cc2 0x1d3400e87050ece 0x1e74256885c816f) (w 0x1d84330808f01b2 0x2d4462413d8e7a 0xe4376813d016e 0x1c143b38237005e))))) (q (q (q (q (w 0x2de004874d003a 0xbc05b80cd0cc1 0x2438287670e7a 0xc344bc4009803a) (w 0x13c42b385a8816f 0x24066c6df0cda 0x5560728062827f 0x19e4377806f0caa)) (q (w 0x144c337415d8d8e 0x57e0ae80930226 0x49428680270001 0x15944e380d50416) (w 0xa0c4d888291076 0x1d6c5078a0d0fd2 0x197c36886eb0226 0x5140af868b0e9e))) (q (q (w 0x3c401c8023027e 0x2254012415f8012 0x6c402f811105ea 0x194c331866f0a46) (w 0x5740498513015e 0x3c401c8023027e 0x240a2802f02be 0x143400089c680bf)) (q (w 0x4942b2802704be 0x354193820b0412 0x28344d888291076 0x197c36886eb141e) (w 0x51402f868b0e9e 0x2407880230072 0xce42f1405f827e 0x1961e780650b46)))) (q (q (q (w 0xb8c15285dd09d1 0x19242d183cf074e 0x108c3ce88790f26 0x1be4048866d0eb2) (w 0x2be01186df0e22 0xb3c2dd83f102f5 0x130c19d83ab0566 0x20d42d18377079e)) (q (w 0x14643c988390f52 0x1b1c329879d01b2 0x8b411c86d50da2 0x20e425586d8827f) (w 0x1e7406c804d0a32 0x4fc36886c70ca6 0x3e43d483e4809b 0x57e3ce80d90a32))) (q (q (w 0x5861f883f911dd 0xbf433381b10222 0x5740af86631712 0x446011804d027e) (w 0x82c1e7801f0001 0x354287854b0b46 0x4944cd85931076 0x2dc0b087528003)) (q (w 0x197c375800105ea 0x134088868b0e9e 0x8c01c8145027e 0xf940b7893c803f) (w 0x178405683cf0986 0x164c41d850f0b46 0x2ba026c091024a 0x240178039003e))))))) (q (q (q (q (q (q (w 0x116c147401f80be 0x22542398b9f05c6 0x266c2d182f5079e 0x3643c181cf0f26) (w 0x19b42318cab0f3a 0x1b7c38886f90f12 0x402056c0230eb2 0x1e746558519039e)) (q (w 0x1b1c36486530db6 0x289c5e940af8da2 0x1ed43138979112a 0xebc17a82fd0a46) (w 0x2bc0ae804d02be 0x4061d38023027e 0x25e427f83ff173d 0x465582f5039e))) (q (q (w 0x1c0c3758755089e 0x404345874f0cbe 0x2b409f80af00ca 0x8c0178039028a) (w 0x600f805f0012 0x1b4408981190dc1 0x201c261810a803f 0x15942b387a90a1a)) (q (w 0x1dac34b806280bf 0xbdc17e846710f2 0xae4089805e80c7 0x238c19c80ca815b) (w 0x45c2c985eb13ea 0x2b432f882703ae 0xe40a280cd003e 0x3c40008023005e)))) (q (q (q (w 0x54458f401f8012 0x16a2056c4d700b6 0x18bc36c80ad00be 0x1b6c43c84631956) (w 0xe436686d10ca6 0x28c0a2802f01e2 0x24000801f019a 0x283c05681aa80bf)) (q (w 0x26c43d082f6815f 0xe6450787ab015e 0xb6c1d783a706a6 0x8c02682f512f2) (w 0x32e06b866e815f 0x148c06bca0f1361 0x32c1a980af0732 0xe9c12d83ad075e))) (q (q (w 0x35a057c02300ca 0x197c06bc0e9018e 0x28c066805f015e 0x8c0178039028a) (w 0x7c00480f10002 0x4ec1468336803f 0xc3405b82ff065e 0x2be23c86c880bf)) (q (w 0xbd40eb89870249 0x24418680b707be 0x23e433640cd845a 0x1b7c38880210f22) (w 0x1ef432940e98046 0xe405784c3028a 0x40600f80010012 0x1c1c06281550cad))))) (q (q (q (q (w 0x29a2085c22d0cfa 0x941e081cb0b96 0xaa4455805b182e 0x3ac0a3818b0216) (w 0x96c01c806301f6 0x2dc11680230122 0x244116804d05ea 0xbc01c80e90202)) (q (w 0x7c00080090046 0x2bc0738caa809b 0x1e42031c6c90db6 0x1e240108cab01ce) (w 0x8406540af8e22 0x1941d683af0216 0x18c04880af045a 0x8c0178039009a))) (q (q (w 0x7c000825b0012 0x73c0a4810e809b 0x119c17b82f300c7 0xbc01c80cd0ea6) (w 0x1b443ac871b0046 0x16e2057c0210012 0x73c10d8223168a 0x32ac16288c70212)) (q (w 0x2bc3aa844f00ca 0x1c0c11680910042 0x13438d87590da2 0xbc01c8001003e) (w 0x4f2000c0090046 0x8c3a686ed0102 0x198200fc6d3045a 0x231400a87050a26)))) (q (q (q (w 0x2443a686ed003e 0x198200fc0230da6 0x136369802313c6 0x119c17b80630211) (w 0x1c14010805f0ec2 0x1d9c369871f009a 0x35c330404d8072 0x13446280150e0a)) (q (w 0x1b4c1168091003e 0xbc01c80010ece 0x88a000c0090046 0xac05d40098536) (w 0x1e74063860b053e 0x3c42c987cd0206 0x188c3088011079a 0xe443c85ff0c26))) (q (q (w 0x102c3fb401f8002 0xf3c19d83ab059e 0x1ea441a85a306ee 0x13443ce85190f26) (w 0xde0158036805f 0x1fc10484910431 0x31c400827703ae 0xdc30480f301f2)) (q (w 0x7c017860b053e 0x184c31186110c32 0x185443c85ff0c1a 0x130a00fc0010072) (w 0x7c312804d8f7a 0x7e00086150072 0x1f94102848d02e1 0x25dc2ff83a71526)))))) (q (q (q (q (q (w 0xe430580d906d6 0x17e0008613067e 0x3dc02980571195 0x17c1ed802b03c6) (w 0x184410e811d042e 0x51400086010116 0x183431180390112 0x9fc2a840538002)) (q (w 0x182c301861909de 0x53414c405783ca 0xb2c01e860502a6 0x47410b81e700ae) (w 0x180c10e82350462 0x2540a2808b0c46 0x430986010132 0xe40298089007b))) (q (q (w 0x14e000860d0c46 0x124c1668a070909 0x235441d83ad067e 0x172a02bc4c30b46) (w 0x17fc0b380bf0056 0xf404985fd0c16 0x514029862500ae 0xe430b801f0116)) (q (w 0x183431186130c06 0x7e00086150c02 0x203441a82dd06ed 0x293428c803d8f52) (w 0x4d4173851680a7 0x5143eb80d9005e 0x184c01c86150c02 0x185c00e86090c46)))) (q (q (q (w 0x400f80210c16 0x18040a2804c805f 0xbc31286170c2a 0x401c801f003a) (w 0x300c51387e4803f 0x118c655861d0ad6 0x87407885ff074e 0xe400888790b1a)) (q (w 0x187c30986230c22 0x185430b8601003e 0x964540402f8002 0x118c655861d04da) (w 0x187c017808b028a 0xbe000801f0c1a 0xeb426183730b49 0xe430a833f009b))) (q (q (w 0x124c00f861f0c26 0x189430b80010c46 0x2d2017c001005e 0x7c0008611006e) (w 0x57c056860a806f 0xdc30480f30146 0x184401c88790bfe 0x185430b802f0c46)) (q (w 0x118c30e8cab0c02 0xde000801f0c3e 0x22c0a2800d1091 0x118c655861d006e) (w 0xbc000801f0c3e 0x18740d285a8801b 0x130c2d684630ad2 0x7c30f80390c2a))))) (q (q (q (q (w 0x34312802f0c1a 0x3600086170002 0x17fc10e80b110fd 0x185c29b81ed12f2) (w 0x18740e78a9f0c2a 0x184c01c84631956 0xd64304861f0c46 0x40a28601003e)) (q (w 0x57a017c00d003a 0xa9430582c3043a 0x73c01786230042 0x7b42ff81451956) (w 0x184c30080390c2e 0x182400f861f0c2a 0xbe000800d003a 0x39c2d685e70c15))) (q (q (w 0x51401786250986 0x32ac30a86170c02 0x400f861f0072 0xac2000c00d003a) (w 0x17f431c400d84f6 0x2c7410b8157043a 0xe4019873d0302 0x1c5c0c880230002)) (q (w 0x364006401f8e96 0x1d343b086ed0542 0x8743d185ad079e 0xdec29283a7008a) (w 0x80a006c0010072 0xc4c19780510026 0x9743e082d70622 0x2009c033061a)))) (q (q (q (w 0x684314402f8952 0xf0c60180770142 0x2841ea40379502 0x1bea022c28f002e) (w 0xf8a028c6eb0166 0xcc022405f8452 0x5c427940458002 0x25c17b841b1846)) (q (w 0x1141238205091a 0x61c21d40458002 0xe440ac8b2b089e 0x6440478039005e) (w 0x103c279402f8256 0x18e0008045005e 0x113c21d805f07f9 0x18c1c8815916a2))) (q (q (w 0x4ac0c8808f005e 0x22c4003402f808a 0x17e10e8191011e 0xe4421d812f00a1) (w 0x18e5a8844e80a3 0x1482028c0510dd9 0x1440c3875300c6 0xe4017805f0722)) (q (w 0x1140c8808f0002 0x79c26282ea805f 0x266409484070672 0x22b40b280590666) (w 0xcc01c8037029e 0x6943c540378002 0xdc65588c50eaa 0xfbc0038013001a))))))))) (q (q (q (q (q (q (q (q (w 0x401d80250322 0x4e64c843a800f 0xe9c2928c9907c5 0x401c84c3079e) (w 0x11664c83fc806f 0x23c3ce87bb006d 0x940098045036e 0x23c00380010076)) (q (w 0x10c458140378322 0x119c3a986f3001a 0x1c01b82f70dd2 0xec0128191011e) (w 0xb1a003c02f0002 0x1c0c36886eb044a 0x1c12006c08f0a62 0xb4000402f820e))) (q (q (w 0x1bac07a86fa806f 0x130c1f1405f8dda 0x168c0e480bd07fa 0xe40ca879d0f26) (w 0x119c023817e80cb 0x29c02f806505ee 0x128c0478037005e 0x3401d8253004a)) (q (w 0x401c8191000e 0x5c05081ea800f 0x40198097001b 0xbe0d980a0802f) (w 0x7e0008043003d 0x5e00084a9002d 0x62c1ab8bff1005 0xa143a1846705ee)))) (q (q (q (w 0x38a01bc033083e 0x32021c19b0282 0x40198043048e 0x11e041858c801b) (w 0x1ca43b0875305f6 0xbdc61184671412 0xe401b808f001a 0x3600b83910002)) (q (w 0x18a00fc01f0e01 0x308a01bc3910a62 0x7c01b82f715ea 0x5c1c8800d005e) (w 0x1c00080390066 0xe42988028801b 0x360068c3f0046 0x2cf4198858905d1))) (q (q (w 0x4006802c802f 0x83c3bf8044803f 0x940d1845f0092 0x2fc01982db07b2) (w 0xa6000803b0072 0x940be81c90d0d 0x3401d80070052 0xd2014c01f0002)) (q (w 0x37c198832f0146 0x3740c2844308be 0x21e4321802508a2 0x1ca43b08753011e) (w 0xbdc61184670e86 0x1c01c801f0052 0x1e000800d0076 0x404b84a91615))))) (q (q (q (q (w 0x341458652801b 0x195c32f8661067e 0x1952006c0070cba 0xc242b48b3d11ea) (w 0x1ed426188150b5a 0xbdc5a888bf0cde 0x199c19f852308ce 0x197c330865d0cae)) (q (w 0x401c800d0722 0xec012400d800e 0xa6254801f8002 0x7a017c001001a) (w 0xbc29182fd1932 0x2003c007001a 0x25342c6400d88ee 0xe4298801f8cc2))) (q (q (w 0x3400e81450046 0x12a4027402f800e 0x40068437005e 0x360008029000e) (w 0xbe3b080470ea5 0x1440318187003d 0x73c3438c3702fa 0x30bc017846705ee)) (q (w 0x8c000803908ee 0x7e00e81450722 0x1a017c1c70179 0x11ba00fc00d003e) (w 0x2f40d383e30096 0x11dc00e81950d0e 0x1a74261403583a2 0x5fc3b086d90ea6)))) (q (q (q (w 0xd417b82fd08ce 0x9400e803908ee 0x401d8007001a 0x740174007803e) (w 0x25c0a28998801b 0x180430980010072 0x12a430d401f800e 0xcfc0038001003e)) (q (w 0x7e00386130c2a 0xc2406c8b3d0c15 0x1892017c81512ee 0xbc50483ad05f6) (w 0x119c23182f70c3e 0x180430b86110002 0xe43098615067e 0x1c00f861d0722))) (q (q (w 0xa60008029003f 0x118c17b81fd0c3d 0xec308861b08ce 0xa430e8001003e) (w 0x15944854001800e 0x7e3d8874c800f 0xa600085bd00d9 0x463982450de1)) (q (w 0x1f3c1988404805f 0x53c64c802f0316 0x228201ac0010006 0x2a7c0b6833301da) (w 0xde1ac87f91016 0x4001814f006a 0x26c00886fa8073 0x19e413086c700ae)))))) (q (q (q (q (q (w 0x1bac23886f90dc6 0x26c02940118046 0x146441a8692808b 0x11604d8a4d008a) (w 0x19d416688c10915 0x1d41c180450da2 0x400180110316 0x11601c802307de)) (q (w 0xe0c03a817d175d 0x11e01180010006 0x1b82024c55d0099 0x1b6c19f8049085a) (w 0x9b402380230da2 0x400180450022 0xf405540458072 0xf641a8693106a))) (q (q (w 0x26c01e85191499 0x8c1368047008a 0xe400880010006 0x9140ee808c8073) (w 0x22b400085f51932 0x7241744045829e 0x202c2478a9f0666 0x7640a7804506b2)) (q (w 0x4001800104b6 0x1ddc13583a0808f 0xe0c04d833f01b2 0x12e030884b04ce) (w 0xf43ac80070e05 0x1e030809b030e 0x1b84513826d0ae5 0xb3402b862f074e)))) (q (q (q (w 0x1b7c33a833f06d6 0x11a402580070da2 0x400181b10846 0xe4023806107de) (w 0x1f5c0a58518807b 0x99c04d81db067e 0x1b82025c0611096 0xcfc0e480491772)) (q (w 0x18436886db0ae6 0x25e429b8a9e8093 0x1c0c02782270392 0x12404d81870eb2) (w 0xf41ac826d0096 0x11c03080010006 0x76402240398072 0x4001803504b6))) (q (q (w 0x4001814f006e 0x1cf44f186d2806b 0xe4382803510a6 0x232419885cc806b) (w 0xc0028034806f 0xe941d040358002 0x13ec24580d10536 0x8c19f8aa102fa)) (q (w 0x400280028073 0x2a4c1368b0a800b 0xe9c3da83af0c4e 0xfbc0008003059a) (w 0x19741c1865f0c9a 0x14aa01ec0350cc2 0x40a78105013a 0x2e42d340458caa))))) (q (q (q (q (w 0xebc17a89b90806 0x1a6c5854047857e 0x194c02386270186 0x197432d8655008a) (w 0xd6413689bb0cbe 0x13043df8ab6808b 0x100c22086530816 0x2a7c29b8133082a)) (q (w 0xf41ac80451696 0x4001866d0706 0xd432e86610cae 0xa40114035800a) (w 0x1bc40a0802e8053 0x8ec04e8ae2805f 0x111201ec001151e 0x11600c82d70036))) (q (q (w 0x11e0008271186d 0x4373812d0de1 0x3e00780448093 0x1cd402384b1175d) (w 0x12e2268212808b 0x1ff43e483310079 0x19f201ec357089a 0x124c02b84b90506)) (q (w 0x12c4023404d8706 0x38a028c7390d4e 0x42e98053891a 0x114124805280bf) (w 0x17c0178001009a 0x12c44f5402f8052 0x144017871f008e 0x2d441ab81d9007a)))) (q (q (q (w 0x400180350722 0x2d44299804a805f 0x400180350722 0x460088654807b) (w 0x27c336809b0451 0x25da022c84b0706 0x11e06c80071666 0x193433680570cdd)) (q (w 0x11e19f8045008e 0x197c13380070da1 0x2d440148011008e 0xc01a839106ae) (w 0x1e01e802f0002 0x1b84008c1db0081 0x10606c833f0f0a 0x167440981930d91))) (q (q (w 0xeb411485430136 0x400181b10082 0x2c2c19f8423006a 0xd5c5a8802904a2) (w 0x400180350722 0x2d4400b802e8083 0x400180350722 0x1e4020804e805f)) (q (w 0xf40038049025a 0x2d445048357001e 0x400180350722 0xcfc0084007805e) (w 0x7c3b086ed0da6 0x6c4003874d0cc2 0xd5c5a880290846 0x400180350722))))))) (q (q (q (q (q (q (w 0xc5a88017005e 0x1e01a83910002 0x3e00082450919 0x58a008c3ad02c5) (w 0x7e22783e301a2 0xd462284631541 0x4001800f000e 0x445538784801f)) (q (w 0x1c2c3a988a30de6 0xd400080030cce 0x7a008c00f0322 0x140c291833f154e) (w 0x44231801300c6 0xe440008003001e 0xff40c88007006a 0x1d2007c007006a))) (q (q (w 0x10a008c5c70312 0x2741c180110492 0x112a008c00100da 0x13740c487a500d2) (w 0x274008844f1692 0x107c0b5806d0116 0x1c6a008c0010006 0x306c58488210262)) (q (w 0x6bc22d80c70d36 0x72445c84731682 0x5ac20f80110256 0x3c1fe80010006) (w 0x632007c007006a 0x118c36d4011839a 0x4e291862d0136 0xe0c1f1803f05e1)))) (q (q (q (w 0x4c0c3822906fa 0x8c21d844f0a46 0xff40078007006a 0xf9a00fc007006a) (w 0x118c62240298392 0xe0c17882510072 0x4001802906fa 0x4c29183fd003e)) (q (w 0x8c01a8007089e 0x4c19f8999001e 0x3c011844f0a46 0x1bea003c007006a) (w 0x3e3ad86e10fae 0x212c5e184af12ed 0x74011833f0da6 0x2cbc1d0401f800e))) (q (q (w 0xcfc00f809b057a 0x1b0c003801d0046 0x4dc15e86ea803f 0xca4361801f0da2) (w 0xc453681cf04da 0x7e003801d0002 0xcfc4bb804508e1 0x1744d8402f8046)) (q (w 0x1b4409b86eb0eb6 0x231c017868b0e9e 0x1b0c61b84a90236 0x7401182af0152) (w 0x73c0008031002a 0x7e00f826d000e 0x30dc017c17d0915 0x73c136801f01de))))) (q (q (q (q (w 0xba00fc007003a 0xbe003801d052a 0x7e000801f0005 0xaac61b824b10fd) (w 0xc400f800d1786 0x40018007039e 0x7418083b8801b 0xd60008003039e)) (q (w 0x1c00f800d0022 0x1472006c0010006 0x9ec090807b0706 0x5c43f801508ea) (w 0x231c61b84a50496 0x740118031039e 0xbc00380210722 0x7c00680010006))) (q (q (w 0x48c3518b7e801b 0xdf41c1859b0cda 0xcfc240836b102e 0x194c06786550c4e) (w 0x7401186610cbe 0x4001800d000e 0x189c052866c802f 0x1294330865f0caa)) (q (w 0x1c00e8023006a 0x1c0678017001a 0x5e0008003001a 0x19bc336838300ad) (w 0x1984326865f021a 0xc006801d0046 0x5c010825b0002 0x212c4934007800e)))) (q (q (q (w 0xe0c0af400d8c5e 0x1f4404d80c90c92 0x344d887930ac2 0x363618191000e) (w 0x18ec3ac822704e9 0x9d431e40178da2 0x5c00686d310a6 0x7240bb400d8322)) (q (w 0x40bc8245004a 0x5e0008003000e 0x7e363806f0df1 0x5c062800d801a) (w 0x6a016c007005a 0x128424b851b013a 0x4a200dc00115c6 0x10941dd83df03ce))) (q (q (w 0x2a9c0e483d9010e 0x1c00d80251932 0xbe00080030037 0xeec04281e71691) (w 0xe664c81c907b2 0x940008003000e 0xbc12480330076 0x3401ec001000e)) (q (w 0x10ea006c0c5005a 0xa04069403f831e 0x2f40b980130896 0x72400080030772) (w 0x3401d8025007e 0x4001802d007a 0x3600380c50322 0x2009c017005d)))))) (q (q (q (q (q (w 0x94016c0070072 0x4c12480330076 0x1c0008003002e 0xbe14182628027) (w 0xe600385270f21 0x16943e6802f001d 0x3e0c880070b5a 0x1dec04d822701f1)) (q (w 0x1f5a017c4c30dc2 0x1b2438883ad042a 0x98c28b403d8e26 0x212c04f87d70506) (w 0xbc01c403f800e 0x644003800f007e 0x3e0c8803d01b2 0x1c1368aa70049))) (q (q (w 0x82c013806a805f 0x354414837915de 0xac42b081d5076e 0x89c1418583070e) (w 0x2bbc1cc89b8804f 0x8ac3d185930b5a 0x1bbc37c826108e2 0x1c37686c70dc6)) (q (w 0x2f0c00840398322 0x1c5538025039a 0x4001800f0023 0x1f5a007c0130072) (w 0x1c1436987670546 0x4c0c88039001e 0x26e41a88054801f 0x1e8c2c985ad15de)))) (q (q (q (w 0x1d641338227004e 0x1d3436881370dd6 0x3c381868b0e9e 0x4c00680e50322) (w 0x2792007c005001b 0xc0e483b9047e 0x3c01280278002 0x1c009800d0076)) (q (w 0x24c017866e801b 0x400180170882 0xe0c32a865f0cae 0x3433081910cda) (w 0x24c008866e801f 0xc007801b0882 0x195432f86570002 0x19840c8866d0706))) (q (q (w 0x4e002800f801a 0x2c2c12480330059 0x1c01d80010006 0x340098b0b004e) (w 0x36003800f0076 0x192c3c8842903d9 0x75c22a400f8dc2 0x192413e85170512)) (q (w 0x1c42583830fae 0x18ba009c191001e 0x204c42789b102b6 0x168c2d287cd09fa) (w 0x3c00984c30b5a 0x1eec120400f8322 0x18ec3ac875b1362 0x408a800f0da2))))) (q (q (q (q (w 0x54361801d0322 0x30dc06d8c99003e 0xc01881cf04da 0x3e006801d0002) (w 0xd4008824b11f9 0x3c00080030062 0x36c337400f801a 0x3034136815b1616)) (q (w 0x189c32a865f000e 0x19ba008c001019e 0x442918bc302ea 0x213c0e783a30612) (w 0x168c2d284fd1026 0xe0c1d783cf0b5a 0x33c33686270902 0x3c330865f0caa))) (q (q (w 0x340c880010006 0x92008c005001f 0x4e00380010856 0x1c01d80110069) (w 0x802006c00f001a 0x59409c809d00b2 0x7940158419072e 0x1c000814f017e)) (q (w 0xa742e481c0801f 0x9b407e817d0392 0x3f40e4849a8023 0xc1368011084a) (w 0x46003800d0002 0xe0c06389170455 0xc3c2bc868d0cee 0x1d4111869b1836)))) (q (q (q (w 0x5f414d81c911be 0x8c136821f004a 0xc0068007001e 0x4600280110002) (w 0x2fc200803707b1 0x38200ac17d000e 0x1a1c08f81a91836 0x940be801501d6)) (q (w 0xecc1ec4017800e 0xbaa00dc007017e 0x21f4156807d09be 0x172409383c1066e) (w 0x62c2c4805b0662 0x4ac00382db07b2 0x7e00b801b01d6 0xad441884df07bd))) (q (q (w 0x50c5a481e907ae 0x51c00d80eb039a 0x3ac00f8067000e 0xc00380170036) (w 0x8e008800d0002 0x3400080170005 0x1c011803b002f 0x5401440238022)) (q (w 0xc0068011004a 0xf02013c0070002 0xf642c4805b0b96 0x32dc5a4402985b6) (w 0x6c0758029028e 0x340088023004e 0xae0008003000e 0x640f484d707bd)))))))) (q (q (q (q (w 0x3ac014802b0016 0x1c013803b0036 0xc00680110046 0x24012400b8002) (w 0x144294009800e 0x3400787050572 0x158400580010006 0x1cf431e869f0f26)) (q (w 0x3c36986610e9a 0x2c0008003001a 0x1cc0be88de800b 0x4001800913d6) (w 0x9b4002800b001a 0xff2002c0010006 0xc00f800f828e 0x14003800d0002))) (q (q (w 0x21044d840118016 0x1b4c09981d70136 0xa6c00a825504e6 0x27ac063807302fa) (w 0x3439e86610012 0x3a004c0010006 0x2400d80eb0052 0xc00380050022)) (q (w 0x16005800d0002 0x2f5c455824f0849 0x2601080070002 0xc004826d0049) (w 0x3400280070002 0x42ea80128013 0xbac07f80c08017 0x25ec5dd807d00e2)))) (q (q (w 0x49c19b83df07b2 0x92c0e584250286 0x2407580170076 0x2c010801d000e) (w 0x4001800d000a 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h55 h59 h61 h90 h95 h103 h120 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2076580 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1343,Z2630,(R Z3919 u79 79)⟩,⟨(R Z484 u2 2),Z1503,(R (R Z2935 u59 59) u61 61),Z3989⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R Z1796 u107 107),Z3351,(R Z4068 u107 107)⟩,⟨Z1053,Z2227,Z3670,Z4155⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),Z1398,Z2697,Z3937⟩,⟨(R (R Z560 u79 79) u107 107),Z1540,Z2991,Z4013⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 (R u34 Z1917 34) 40),Z3488,Z4087⟩,⟨(R u82 Z1103 82),(R (R Z2299 u47 47) u61 61),Z3756,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1426,(R (R Z2748 u119 119) u125 125),Z3954⟩,⟨(R Z615 u68 68),Z1646,(R (R Z3096 u59 59) u64 64),Z4031⟩,⟨Z948,Z2077,Z3561,(R Z4117 u107 107)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2374,Z3813,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z411 1),Z1455,Z2804,(R (R Z3972 u79 79) u112 112)⟩,⟨(R (R Z666 u79 79) u109 109),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3223,Z4049⟩,⟨(R u18 Z985 18),(R u98 Z2148 98),Z3614,(R Z4135 u112 112)⟩,⟨Z1260,(R u34 (R u18 Z2557 18) 34),Z3858,Z1260⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z1364 u31 31) u59 59),(R (R Z2646 u119 119) u123 123),Z3923⟩,⟨(R (R Z510 u66 66) u90 90),Z1510,(R (R Z2959 u123 123) u125 125),(R Z3996 u107 107)⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),Z1852,Z3418,Z4072⟩,⟨Z1063,Z2235,Z3716,Z4160⟩⟩,⟨⟨(R u65 Z125 65),Z1402,(R u55 Z2704 55),Z3941⟩,⟨Z565,(R Z1548 u90 90),Z3003,Z4017⟩,⟨(R u82 Z902 82),(R u98 Z1948 98),Z3495,Z4092⟩,⟨(R u82 Z1113 82),Z2330,Z3762,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1430,Z2773,Z3959⟩,⟨Z620,(R (R Z1657 u95 95) u128 128),(R (R Z3118 u123 123) u128 128),Z4035⟩,⟨Z952,Z2100,Z3578,(R Z4122 u107 107)⟩,⟨(R u120 Z1212 120),(R (R Z2378 u109 109) u112 112),Z3820,(R u120 Z1212 120)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1473 u31 31) u61 61),(R (R u55 (R Z2829 u39 39) 55) u56 56),(R Z3976 u79 79)⟩,⟨(R (R Z695 u6 6) u16 16),(R u98 Z1736 98),(R (R Z3227 u125 125) u128 128),(R Z4054 u107 107)⟩,⟨(R u82 Z1000 82),(R u98 Z2157 98),Z3619,(R Z4140 u112 112)⟩,⟨Z1280,(R u98 (R u82 Z2583 82) 98),Z3863,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1370,(R u120 Z2679 120),Z3927⟩,⟨Z522,Z1516,Z2965,(R Z4000 u112 112)⟩,⟨(R (R (R Z827 u72 72) u79 79) u112 112),(R u103 Z1881 103),Z3452,Z4077⟩,⟨Z1070,Z2269,Z3722,Z4167⟩⟩,⟨⟨(R u65 Z129 65),Z1407,(R u55 Z2713 55),Z3945⟩,⟨Z595,(R (R (R Z1627 u16 16) u24 24) u31 31),(R Z3016 u90 90),Z4021⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u111 (R u103 Z1999 103) 111),Z3524,Z4098⟩,⟨Z1129,Z2339,Z3767,Z1129⟩⟩,⟨⟨(R u65 Z239 65),Z1440,(R u120 Z2783 120),(R Z3963 u79 79)⟩,⟨Z630,(R u34 (R u1 Z1668 1) 34),Z3177,(R Z4040 u109 109)⟩,⟨Z962,(R u34 Z2122 34),Z3589,(R Z4126 u109 109)⟩,⟨(R u120 Z1223 120),Z2488,Z3835,(R u120 Z1223 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z1494 u95 95),(R u120 (R (R Z2908 u104 104) u119 119) 120),Z3981⟩,⟨Z710,(R u98 Z1742 98),Z3325,Z4058⟩,⟨(R Z1021 u68 68),(R u98 Z2163 98),Z3635,Z4144⟩,⟨(R u18 Z1290 18),(R u55 Z2600 55),Z3873,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1392 u95 95) u123 123),(R u120 Z2690 120),Z3932⟩,⟨Z530,Z1530,Z2977,Z4006⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u34 Z1906 34) 40),Z3463,(R Z4083 u109 109)⟩,⟨Z1076,Z2283,Z3737,Z1076⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),Z1414,Z2733,(R Z3950 u107 107)⟩,⟨Z604,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R Z3092 u59 59) u64 64),Z4026⟩,⟨Z935,Z2064,Z3543,Z4102⟩,⟨Z1158,Z2344,Z3794,Z1158⟩⟩,⟨⟨(R u103 Z342 103),(R Z1446 u90 90),(R u120 Z2793 120),(R Z3967 u79 79)⟩,⟨Z634,(R u98 (R u65 Z1694 65) 98),(R (R Z3200 u61 61) u64 64),Z4044⟩,⟨Z966,(R u34 Z2134 34),Z3595,(R Z4131 u109 109)⟩,⟨Z1247,Z2537,Z3842,Z1247⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1499 u95 95) u125 125),Z2912,Z3985⟩,⟨Z720,(R (R Z1769 u36 36) u39 39),Z3335,Z4063⟩,⟨Z1038,(R (R Z2195 u47 47) u59 59),Z3642,Z4150⟩,⟨(R u18 Z1303 18),(R u55 Z2613 55),Z3878,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1344,(R (R Z2641 u119 119) u123 123),Z3920⟩,⟨Z486,Z1504,(R (R Z2938 u59 59) u61 61),Z3991⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u98 Z1827 98),Z3357,(R Z4069 u109 109)⟩,⟨Z1057,Z2229,Z3697,Z4156⟩⟩,⟨⟨(R u1 Z102 1),Z1399,Z2700,Z3938⟩,⟨(R (R Z561 u79 79) u107 107),Z1541,Z2992,Z4014⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),Z3489,Z4089⟩,⟨(R u82 Z1107 82),(R (R Z2300 u47 47) u61 61),Z3758,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1427,(R (R Z2750 u119 119) u125 125),Z3955⟩,⟨(R Z616 u68 68),(R (R Z1654 u95 95) u128 128),Z3111,Z4032⟩,⟨Z949,Z2086,Z3572,(R Z4118 u107 107)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2375,Z3816,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1469 u31 31) u61 61),(R u63 (R u55 Z2817 55) 63),(R Z3973 u79 79)⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1731 98),(R (R Z3224 u125 125) u128 128),Z4050⟩,⟨(R u18 (R u4 Z986 4) 18),(R u98 Z2151 98),Z3615,(R Z4136 u112 112)⟩,⟨Z1273,(R u34 (R u18 Z2560 18) 34),Z3859,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1366 u31 31) u59 59),Z2647,Z3924⟩,⟨Z512,Z1513,(R (R Z2960 u123 123) u125 125),(R Z3997 u109 109)⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),Z1861,Z3432,Z4073⟩,⟨Z1064,Z2236,Z3718,Z4161⟩⟩,⟨⟨(R u65 Z126 65),Z1403,Z2706,Z3942⟩,⟨Z575,(R Z1551 u90 90),Z3012,Z4018⟩,⟨(R u82 Z906 82),(R u98 Z1950 98),Z3496,Z4093⟩,⟨(R u82 Z1114 82),Z2331,Z3763,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1437,(R Z2776 u56 56),Z3960⟩,⟨Z621,Z1659,(R (R Z3119 u123 123) u128 128),Z4036⟩,⟨Z953,(R (R Z2112 u107 107) u109 109),Z3579,(R Z4123 u107 107)⟩,⟨Z1213,(R (R Z2379 u109 109) u112 112),Z3823,Z1213⟩⟩,⟨⟨(R u1 Z424 1),Z1478,(R u120 Z2898 120),(R Z3978 u79 79)⟩,⟨Z698,(R u98 Z1737 98),Z3317,(R Z4055 u109 109)⟩,⟨(R u82 Z1007 82),(R u98 Z2158 98),Z3620,Z4141⟩,⟨(R Z1282 u90 90),(R u98 (R u82 Z2586 82) 98),Z3864,(R Z1282 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1381,(R u120 Z2680 120),(R Z3929 u107 107)⟩,⟨Z524,Z1525,Z2966,Z4003⟩,⟨(R (R (R Z828 u72 72) u79 79) u112 112),(R u103 Z1894 103),Z3456,Z4078⟩,⟨Z1072,(R (R Z2270 u107 107) u112 112),Z3724,Z1072⟩⟩,⟨⟨(R u65 Z130 65),Z1411,(R u55 Z2716 55),Z3946⟩,⟨Z597,(R (R (R Z1628 u24 24) u31 31) u64 64),(R Z3017 u90 90),(R Z4023 u107 107)⟩,⟨Z917,(R u111 (R u103 Z2002 103) 111),Z3525,Z4099⟩,⟨(R u55 Z1142 55),Z2341,Z3774,(R u55 Z1142 55)⟩⟩,⟨⟨Z282,(R Z1441 u90 90),Z2787,(R Z3964 u79 79)⟩,⟨Z631,(R u34 (R u1 Z1669 1) 34),Z3196,(R Z4041 u112 112)⟩,⟨Z963,(R u34 Z2125 34),Z3591,(R Z4127 u109 109)⟩,⟨(R u120 Z1226 120),Z2499,Z3837,(R u120 Z1226 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1495 u95 95) u125 125),(R (R u120 (R (R Z2909 u104 104) u119 119) 120) u128 128),Z3982⟩,⟨Z713,(R u98 (R Z1745 u66 66) 98),Z3327,Z4059⟩,⟨Z1023,Z2174,Z3637,Z4147⟩,⟨(R u18 Z1296 18),(R u55 Z2601 55),Z3874,(R u18 Z1296 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1393 u95 95) u123 123),(R u120 Z2691 120),Z3933⟩,⟨Z531,Z1534,Z2978,Z4007⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),Z3464,(R Z4084 u109 109)⟩,⟨(R u18 Z1081 18),Z2285,Z3739,(R u18 Z1081 18)⟩⟩,⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),Z1418,Z2736,(R Z3951 u109 109)⟩,⟨Z607,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z3093 u59 59) u64 64),Z4027⟩,⟨Z938,Z2065,Z3553,(R (R Z4114 u107 107) u109 109)⟩,⟨Z1161,Z2345,Z3799,Z1161⟩⟩,⟨⟨(R u103 Z345 103),Z1447,(R u120 Z2794 120),(R Z3968 u79 79)⟩,⟨Z638,(R u98 (R u65 Z1695 65) 98),(R (R Z3201 u61 61) u64 64),Z4045⟩,⟨Z967,(R u34 Z2135 34),Z3596,(R Z4132 u109 109)⟩,⟨Z1248,Z2538,Z3848,Z1248⟩⟩,⟨⟨(R u65 Z449 65),Z1500,Z2922,Z3986⟩,⟨Z721,(R u103 Z1778 103),Z3337,Z4064⟩,⟨Z1046,(R (R Z2196 u47 47) u59 59),Z3644,Z4151⟩,⟨(R u18 Z1306 18),(R Z2618 u59 59),Z3879,(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1349,(R (R Z2642 u119 119) u123 123),Z3921⟩,⟨Z498,Z1507,Z2946,Z3992⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1828 98),Z3412,(R Z4070 u112 112)⟩,⟨Z1058,Z2230,Z3703,Z4157⟩⟩,⟨⟨(R u1 Z103 1),Z1400,(R u55 Z2701 55),Z3939⟩,⟨(R (R Z563 u79 79) u107 107),Z1542,Z2994,Z4015⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),Z3491,Z4090⟩,⟨(R u82 Z1108 82),(R (R Z2302 u47 47) u61 61),Z3759,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1428,(R (R Z2752 u119 119) u125 125),Z3956⟩,⟨(R Z617 u68 68),(R (R Z1655 u95 95) u128 128),Z3112,Z4033⟩,⟨Z950,Z2088,Z3574,(R Z4119 u107 107)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2376 u109 109) u112 112),Z3817,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1470 u31 31) u61 61),(R u63 (R u55 Z2821 55) 63),(R Z3974 u79 79)⟩,⟨Z671,(R u98 Z1732 98),(R (R Z3225 u125 125) u128 128),Z4051⟩,⟨(R u82 Z997 82),(R u98 Z2152 98),Z3616,(R Z4138 u112 112)⟩,⟨Z1274,(R u34 (R u18 Z2561 18) 34),Z3860,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1367 u31 31) u59 59),(R (R Z2670 u36 36) u56 56),Z3925⟩,⟨Z518,Z1514,(R (R Z2961 u123 123) u125 125),(R Z3998 u109 109)⟩,⟨Z815,Z1872,Z3434,Z4074⟩,⟨Z1065,Z2242,Z3719,Z4165⟩⟩,⟨⟨(R u65 Z127 65),Z1404,Z2710,Z3943⟩,⟨(R Z588 u16 16),(R Z1552 u90 90),(R Z3013 u90 90),Z4019⟩,⟨(R u82 Z909 82),(R Z1955 u104 104),Z3498,Z4094⟩,⟨(R u82 Z1115 82),Z2332,Z3764,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1438,(R u120 Z2781 120),(R Z3961 u79 79)⟩,⟨Z622,(R u34 (R u1 Z1663 1) 34),(R (R Z3120 u123 123) u128 128),Z4037⟩,⟨Z960,(R (R Z2116 u107 107) u109 109),Z3582,(R (R Z4124 u109 109) u112 112)⟩,⟨(R u120 Z1215 120),(R u40 Z2446 40),Z3830,(R u120 Z1215 120)⟩⟩,⟨⟨(R u1 Z426 1),Z1479,(R (R u120 (R (R Z2906 u104 104) u119 119) 120) u128 128),(R Z3979 u79 79)⟩,⟨Z700,(R u98 Z1739 98),Z3318,(R Z4056 u112 112)⟩,⟨(R u82 Z1009 82),(R u98 Z2160 98),Z3632,Z4142⟩,⟨(R Z1285 u90 90),(R u98 (R u82 Z2587 82) 98),Z3866,(R Z1285 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1389 u95 95) u123 123),Z2681,(R Z3930 u109 109)⟩,⟨Z525,Z1528,Z2971,Z4004⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1903 u109 109),Z3460,(R Z4081 u107 107)⟩,⟨Z1074,(R (R Z2271 u107 107) u112 112),Z3733,Z1074⟩⟩,⟨⟨(R Z139 u68 68),Z1412,(R Z2725 u61 61),Z3947⟩,⟨Z598,(R (R (R Z1629 u16 16) u31 31) u64 64),Z3071,(R Z4024 u109 109)⟩,⟨Z922,(R (R (R u103 Z2007 103) u104 104) u119 119),Z3539,Z4100⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),Z2342,Z3789,(R (R (R Z1150 u7 7) u24 24) u31 31)⟩⟩,⟨⟨Z293,(R Z1442 u90 90),Z2788,(R Z3965 u79 79)⟩,⟨Z632,(R u98 (R u65 Z1689 65) 98),(R (R Z3198 u61 61) u64 64),Z4042⟩,⟨Z964,(R u34 Z2126 34),Z3593,(R Z4128 u109 109)⟩,⟨(R Z1229 u72 72),Z2511,Z3840,(R Z1229 u72 72)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1496 u95 95) u125 125),(R (R u120 (R (R Z2910 u104 104) u119 119) 120) u128 128),Z3983⟩,⟨Z718,Z1746,Z3328,Z4060⟩,⟨Z1025,(R (R Z2191 u47 47) u59 59),Z3639,Z4148⟩,⟨(R u18 Z1297 18),Z2604,Z3875,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨Z88,Z1394,(R u120 Z2692 120),Z3934⟩,⟨Z541,Z1535,Z2989,Z4008⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),Z3465,(R Z4085 u112 112)⟩,⟨(R u18 Z1083 18),(R (R Z2297 u47 47) u61 61),Z3741,(R u18 Z1083 18)⟩⟩,⟨⟨Z194,Z1420,Z2745,(R Z3952 u112 112)⟩,⟨Z610,Z1643,(R (R Z3094 u59 59) u64 64),Z4028⟩,⟨Z940,Z2070,Z3559,(R (R Z4115 u107 107) u112 112)⟩,⟨Z1167,Z2354,Z3800,Z1167⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1452,(R u120 Z2795 120),(R (R Z3970 u79 79) u107 107)⟩,⟨Z650,(R u34 Z1715 34),Z3220,Z4047⟩,⟨Z970,(R u34 Z2137 34),Z3602,(R Z4133 u112 112)⟩,⟨Z1256,Z2539,Z3849,Z1256⟩⟩,⟨⟨(R u65 Z450 65),Z1501,(R (R Z2933 u59 59) u61 61),Z3987⟩,⟨Z722,(R u103 Z1779 103),Z3339,Z4065⟩,⟨Z1051,Z2223,Z3651,Z4152⟩,⟨(R u18 Z1308 18),Z2623,Z3881,(R u18 Z1308 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1363 u31 31) u59 59),(R (R Z2645 u119 119) u123 123),Z3922⟩,⟨(R (R Z509 u66 66) u90 90),Z1509,Z2947,(R Z3995 u107 107)⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u98 Z1839 98),Z3417,Z4071⟩,⟨Z1059,Z2233,Z3706,Z4159⟩⟩,⟨⟨(R u1 Z104 1),Z1401,(R u55 Z2703 55),(R Z3940 u79 79)⟩,⟨(R (R Z564 u79 79) u107 107),Z1546,Z2997,Z4016⟩,⟨(R u82 Z901 82),(R u98 Z1938 98),Z3493,Z4091⟩,⟨(R u82 Z1109 82),Z2329,Z3760,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1429,Z2753,Z3958⟩,⟨Z618,(R (R Z1656 u95 95) u128 128),Z3117,Z4034⟩,⟨Z951,Z2089,Z3575,(R Z4121 u107 107)⟩,⟨Z1210,(R (R Z2377 u109 109) u112 112),Z3818,Z1210⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1471 u31 31) u61 61),(R u63 (R u55 Z2824 55) 63),(R Z3975 u79 79)⟩,⟨Z681,(R u98 Z1735 98),(R (R Z3226 u125 125) u128 128),Z4052⟩,⟨(R u82 Z998 82),(R u98 Z2154 98),Z3618,(R Z4139 u112 112)⟩,⟨Z1277,(R u98 (R u82 Z2577 82) 98),Z3861,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1369,(R u120 Z2678 120),Z3926⟩,⟨Z519,Z1515,(R (R Z2964 u123 123) u125 125),(R Z3999 u112 112)⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),(R Z1875 u39 39),Z3439,Z4076⟩,⟨Z1069,Z2265,Z3721,Z4166⟩⟩,⟨⟨(R u65 Z128 65),Z1406,(R u55 Z2712 55),Z3944⟩,⟨Z592,Z1606,(R Z3015 u90 90),Z4020⟩,⟨(R u82 Z912 82),(R u111 (R u103 Z1995 103) 111),Z3505,Z4097⟩,⟨(R u82 Z1120 82),Z2333,Z3765,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1439,(R u120 Z2782 120),(R Z3962 u79 79)⟩,⟨Z628,(R u34 (R u1 Z1666 1) 34),(R (R Z3122 u123 123) u128 128),(R Z4039 u107 107)⟩,⟨Z961,(R u34 Z2119 34),Z3585,(R Z4125 u109 109)⟩,⟨(R u120 Z1217 120),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3833,(R u120 Z1217 120)⟩⟩,⟨⟨(R u65 Z434 65),Z1490,(R (R u120 (R Z2907 u119 119) 120) u128 128),(R Z3980 u79 79)⟩,⟨Z701,(R u98 Z1740 98),Z3323,Z4057⟩,⟨(R u82 Z1011 82),(R u98 Z2161 98),Z3633,Z4143⟩,⟨(R Z1286 u90 90),Z2594,Z3868,(R Z1286 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1390 u95 95) u123 123),Z2682,(R Z3931 u112 112)⟩,⟨Z529,Z1529,Z2972,Z4005⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,Z3462,(R Z4082 u107 107)⟩,⟨Z1075,Z2281,Z3735,Z1075⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),Z1413,Z2732,Z3948⟩,⟨Z603,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z3087,(R Z4025 u112 112)⟩,⟨Z934,(R u40 (R u8 Z2026 8) 40),Z3540,Z4101⟩,⟨Z1156,Z2343,Z3793,Z1156⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R Z1444 u90 90),Z2789,(R Z3966 u79 79)⟩,⟨Z633,(R u98 (R u65 Z1692 65) 98),(R (R Z3199 u61 61) u64 64),Z4043⟩,⟨Z965,(R u34 Z2131 34),Z3594,(R Z4130 u109 109)⟩,⟨Z1235,Z2525,Z3841,Z1235⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1497 u95 95) u125 125),(R (R u120 (R Z2911 u104 104) 120) u128 128),Z3984⟩,⟨Z719,Z1766,Z3333,Z4062⟩,⟨Z1037,(R (R Z2193 u47 47) u59 59),Z3641,Z4149⟩,⟨(R u18 Z1299 18),(R u55 Z2606 55),Z3876,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z1395,Z2693,Z3935⟩,⟨Z546,Z1536,Z2990,Z4012⟩,⟨(R u82 (R u65 Z862 65) 82),(R u40 (R u34 Z1916 34) 40),Z3467,(R Z4086 u112 112)⟩,⟨(R u18 Z1094 18),(R Z2298 u47 47),Z3745,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1425,(R (R Z2747 u119 119) u125 125),Z3953⟩,⟨(R Z612 u68 68),Z1644,(R Z3095 u59 59),Z4029⟩,⟨Z941,Z2076,Z3560,(R Z4116 u107 107)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2355,Z3806,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z406,Z1453,Z2799,(R (R Z3971 u79 79) u109 109)⟩,⟨Z652,(R u34 Z1716 34),Z3221,Z4048⟩,⟨(R u18 Z972 18),(R u98 Z2145 98),Z3613,(R Z4134 u112 112)⟩,⟨Z1259,(R u34 (R u18 Z2551 18) 34),Z3854,Z1259⟩⟩,⟨⟨(R u65 Z452 65),Z1502,(R (R Z2934 u59 59) u61 61),Z3988⟩,⟨Z723,(R u103 Z1791 103),Z3341,Z4066⟩,⟨Z1052,Z2224,Z3661,Z4153⟩,⟨Z1341,Z2624,Z3918,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
