import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1071952929991475342) (lf 123709890928797) (lf 113259898847256)) (node (lf 113810124955787) (lf 102816351084699) (lf 1071986469458690218) (lf 16241770610)) (node (lf 7969822190145161560200) (lf 13758980235) (lf 2097390) (lf 7969822190145161560200)) (node (lf 123705863905425) (lf 16443416787) (lf 3359063) (lf 123705863905425))) (node (node (lf 13355835527) (lf 4094074901) (lf 1153045214430691488) (lf 117658213859356)) (node (lf 1543675923) (lf 499769) (lf 202317388120144) (lf 123157785346106)) (node (lf 837756402579759242) (lf 15906513101) (lf 3522841) (lf 837756402579759242)) (node (lf 1876137) (lf 118761685827734) (lf 3342691) (lf 1876137))) (node (node (lf 5033385995) (lf 1396146124410372118) (lf 1892455) (lf 123155906297886)) (node (lf 30238650327059) (lf 118211393167559) (lf 134706483601589) (lf 123159127523406)) (node (lf 1302559) (lf 1712209) (lf 3277107) (lf 1302559)) (node (lf 127005338427527) (lf 136904298930391) (lf 3424633) (lf 127005338427527))) (node (node (lf 774704907479523466) (lf 136901614297269) (lf 7047274569) (lf 15704342563)) (node (lf 963857191877664902) (lf 14027399367) (lf 1153058410180837560) (lf 1015909)) (node (lf 2214846489) (lf 1008921229322158224) (lf 3178821) (lf 2214846489)) (node (lf 129204361715851) (lf 14832722075) (lf 12483428410) (lf 129204361715851)))) (node (node (node (lf 10872766598) (lf 1466419) (lf 53332555800657) (lf 126454038577176)) (node (lf 113811198697607) (lf 102816283967642) (lf 1941613) (lf 12214362166)) (node (lf 32437673631771) (lf 15772246155) (lf 3187075) (lf 32437673631771)) (node (lf 417827) (lf 16443482325) (lf 3539287) (lf 417827))) (node (node (lf 7305658333200028598407) (lf 12148170901) (lf 106994141370980030466244642) (lf 126454307012636)) (node (lf 3422773267) (lf 680003) (lf 134706483585203) (lf 128655343566906)) (node (lf 88521223397525) (lf 15906480269) (lf 3440927) (lf 88521223397525)) (node (lf 1026919682631073954) (lf 66526426882133) (lf 3506535) (lf 1026919682631073954))) (node (node (lf 11476787339) (lf 100617327796375) (lf 1612345848116068390) (lf 136350046027806)) (node (lf 47832447049751) (lf 118210990497927) (lf 1693419988130267224) (lf 13825441870)) (node (lf 1288047087694561294) (lf 6510223439) (lf 3424567) (lf 1288047087694561294)) (node (lf 8486322021408760414342) (lf 136903762043033) (lf 3187075) (lf 8486322021408760414342))) (node (node (lf 43432789794823) (lf 136901614280857) (lf 136904835670185) (lf 1015843)) (node (lf 84628054252200188107210772) (lf 14564335817) (lf 1024107) (lf 133056611369066)) (node (lf 53328528777241) (lf 12470512450370236071954) (lf 3342661) (lf 53328528777241)) (node (lf 8633859947400709554314) (lf 14765605018) (lf 15033565280) (lf 8633859947400709554314)))) (node (node (node (lf 2617368583) (lf 133602945179827) (lf 1585320401323032608) (lf 10201563160)) (node (lf 114908697059465) (lf 8389107771) (lf 16040943847) (lf 15369420854)) (node (lf 10671595675) (lf 7315497035) (lf 3326211) (lf 10671595675)) (node (lf 1466531) (lf 1540279456911474710) (lf 3440993) (lf 1466531))) (node (node (lf 92919001325703) (lf 16443187381) (lf 1089999767986790562) (lf 10469998620)) (node (lf 117108525703317) (lf 1679561) (lf 134156727763122) (lf 13825065027)) (node (lf 103914654638221) (lf 1504246261309063182) (lf 3195173) (lf 103914654638221)) (node (lf 1324114368157466630) (lf 53332287348761) (lf 3375473) (lf 1324114368157466630))) (node (node (lf 13624500363) (lf 100617260679318) (lf 131407143526567) (lf 12215148598)) (node (lf 100615582834823) (lf 127007486173319) (lf 141303956283625) (lf 136353804124246)) (node (lf 87971601793174) (lf 114912858316945) (lf 3350935) (lf 87971601793174)) (node (lf 15637749897) (lf 136904298930377) (lf 3416479) (lf 15637749897))) (node (node (lf 113809185431691) (lf 1116994424494424216) (lf 7315742795) (lf 1425475)) (node (lf 101715094462601) (lf 14564270217) (lf 876603) (lf 16644014200)) (node (lf 88521357631633) (lf 16309215443) (lf 3342667) (lf 88521357631633)) (node (lf 15906218155) (lf 53332555767837) (lf 16644178040) (lf 15906218155)))) (node (node (node (lf 11208302727) (lf 1089971177462849698) (lf 141302345474209) (lf 100066027552796)) (node (lf 936828446616682632) (lf 103916399665309) (lf 16040911023) (lf 12214829110)) (node (lf 102815008776331) (lf 14832738507) (lf 3514795) (lf 102815008776331)) (node (lf 1417379) (lf 119311441649815) (lf 3539297) (lf 1417379))) (node (node (lf 900812294115631238) (lf 31339772698647) (lf 1876195) (lf 102265185058846)) (node (lf 17044108140563) (lf 125358554317000) (lf 68727597867061) (lf 15704342595)) (node (lf 8117288054694580748428) (lf 936862535504150670) (lf 3326245) (lf 8117288054694580748428)) (node (lf 127005875314855) (lf 123709622509781) (lf 3506545) (lf 127005875314855))) (node (node (lf 95118293082253) (lf 8120639543) (lf 1071984270166769830) (lf 13825761358)) (node (lf 118208171532423) (lf 1035941177416278150) (lf 141303956185305) (lf 136354475212896)) (node (lf 1318945) (lf 123709085556881) (lf 3473729) (lf 1318945)) (node (lf 129204361732267) (lf 8265118743802991411352) (lf 10604380190) (lf 129204361732267))) (node (node (lf 96217938927759) (lf 3959840795) (lf 131407411962059) (lf 1425509)) (node (lf 7969714099905612644488) (lf 12175328511995280900106) (lf 8389369917) (lf 7969714099905612644488)) (node (lf 123705863954577) (lf 6241853525) (lf 3490127) (lf 123705863954577)) (node (lf 96218744414351) (lf 15101305037) (lf 10939990040) (lf 96218744414351))))) (node (node (node (node (lf 1138823) (lf 130853629149326) (lf 123709890863261) (lf 117657945423896)) (node (lf 113811198697611) (lf 103366643826858) (lf 1071986469458493610) (lf 16644423800)) (node (lf 1269787) (lf 15772278987) (lf 17249018081) (lf 1269787)) (node (lf 725166411895472272) (lf 14295916693) (lf 3424599) (lf 725166411895472272))) (node (node (lf 11208417415) (lf 93091568025198314593337364) (lf 1153045214430625952) (lf 123155772080156)) (node (lf 1812111379) (lf 175925887434784) (lf 1990771) (lf 12483076154)) (node (lf 1286173) (lf 14027432077) (lf 3244315) (lf 1286173)) (node (lf 1482925) (lf 118211594469526) (lf 3359079) (lf 1482925))) (node (node (lf 10403029131) (lf 101717107957927) (lf 57731273252903) (lf 15369224222)) (node (lf 47830836371475) (lf 127007486189767) (lf 1103514964915290292) (lf 15369617486)) (node (lf 17044242358287) (lf 5436465229) (lf 3309875) (lf 17044242358287)) (node (lf 127005875298439) (lf 123709622509721) (lf 3449251) (lf 127005875298439))) (node (node (lf 918828892453707914) (lf 101717107875993) (lf 13282196222757368004680) (lf 15704809578)) (node (lf 963870386419859607) (lf 14564270279) (lf 1121530463204868280) (lf 1876092)) (node (lf 53328528793625) (lf 1008921229187940496) (lf 3227973) (lf 53328528793625)) (node (lf 129205167022219) (lf 14161633435) (lf 1179715) (lf 129205167022219)))) (node (node (node (lf 1105927) (lf 30240126951443) (lf 53332555800609) (lf 128653061865496)) (node (lf 113811198828687) (lf 1548349) (lf 8389501005) (lf 113261912113206)) (node (lf 10404224881745549475850) (lf 1053955576194228362) (lf 3227907) (lf 10404224881745549475850)) (node (lf 811043) (lf 14832803989) (lf 3318163) (lf 811043))) (node (node (lf 84122371432583) (lf 16443154611) (lf 133606435250403) (lf 128653330300956)) (node (lf 5570453523) (lf 811075) (lf 133605898215603) (lf 133053390143546)) (node (lf 86322065875085) (lf 8707854109071898132620) (lf 3473695) (lf 86322065875085)) (node (lf 1368103) (lf 48934106603545) (lf 3539303) (lf 1368103))) (node (node (lf 13624270987) (lf 101167352135846) (lf 1612345298024710182) (lf 10604216350)) (node (lf 87421443301511) (lf 127007083520135) (lf 1693419988130267192) (lf 123159664394326)) (node (lf 1288046537603203086) (lf 6510223437) (lf 3473719) (lf 1288046537603203086)) (node (lf 12416524455) (lf 136904298930389) (lf 3219847) (lf 12416524455))) (node (node (lf 1215988393071165446) (lf 136901614182553) (lf 1049465172316979368) (lf 1335420)) (node (lf 84628054252200188107210760) (lf 15638077641) (lf 1024059) (lf 136355146301546)) (node (lf 6509830173) (lf 14430150867) (lf 3162443) (lf 6509830173)) (node (lf 8633913990596238000266) (lf 14094516378) (lf 1179749) (lf 8633913990596238000266)))) (node (node (node (lf 4764852231) (lf 133603213615283) (lf 1585320401054597152) (lf 86871887822876)) (node (lf 114908697043081) (lf 4094074909) (lf 16040943823) (lf 126456051843126)) (node (lf 102814874558603) (lf 6241787981) (lf 3350935) (lf 102814874558603)) (node (lf 1859747) (lf 1540279456911376406) (lf 3473761) (lf 1859747))) (node (node (lf 110511187370119) (lf 12685058197) (lf 827491) (lf 10940039198)) (node (lf 116560313385109) (lf 1745097) (lf 133605831098546) (lf 14362001475)) (node (lf 121508719763613) (lf 1504246261309030414) (lf 3227941) (lf 121508719763613)) (node (lf 100617059377319) (lf 66526426882121) (lf 3441009) (lf 100617059377319))) (node (node (lf 7453250302387237781643) (lf 1515577) (lf 127008828350631) (lf 12482723875)) (node (lf 118207768879239) (lf 127008023044231) (lf 141303956283609) (lf 14362312790)) (node (lf 87971601793166) (lf 123709085573321) (lf 3375425) (lf 87971601793166)) (node (lf 1044936279962468488) (lf 123709622395033) (lf 3383707) (lf 1044936279962468488))) (node (node (lf 87420906365063) (lf 1531963) (lf 131407546245347) (lf 13825851470)) (node (lf 119309428007063) (lf 15638012041) (lf 8389566557) (lf 119309428007063)) (node (lf 123705863954589) (lf 133055269994707) (lf 3359055) (lf 123705863954589)) (node (lf 12684992653) (lf 68725987057741) (lf 1179772) (lf 12684992653)))) (node (node (node (lf 13355786375) (lf 1482805) (lf 141302345441489) (lf 102265050841116)) (node (lf 936836693155233932) (lf 103916399599773) (lf 16040714415) (lf 12482797626)) (node (lf 10671579275) (lf 15906480331) (lf 3547567) (lf 10671579275)) (node (lf 1482915) (lf 118211661586583) (lf 3162467) (lf 1482915))) (node (node (lf 900812294652502150) (lf 1396146674501828646) (lf 1908965) (lf 10603749406)) (node (lf 30238650343447) (lf 1630279) (lf 112434676543674628493180980) (lf 16643981379)) (node (lf 8117414157133615939732) (lf 1071971074416656526) (lf 3211559) (lf 8117414157133615939732)) (node (lf 127004935774343) (lf 136903762043093) (lf 3277173) (lf 127004935774343))) (node (node (lf 112710479126669) (lf 66524279136281) (lf 1071983720075411622) (lf 14362632278)) (node (lf 118209782210711) (lf 1035945575462789254) (lf 141303956185273) (lf 15033401440)) (node (lf 18144022470681) (lf 123709085524113) (lf 3506497) (lf 18144022470681)) (node (lf 129205167038635) (lf 9150562459341049888920) (lf 1335440) (lf 129205167038635))) (node (node (lf 113810124972175) (lf 103916399648939) (lf 131407411962027) (lf 1876142)) (node (lf 7969822190145161576596) (lf 13893214411) (lf 68727329366109) (lf 7969822190145161576596)) (node (lf 88521223381137) (lf 7852466261) (lf 3539279) (lf 88521223381137)) (node (lf 131403384971431) (lf 15101304989) (lf 11678187544) (lf 131403384971431))))) (node (node (node (node (lf 1335431) (lf 130853629116558) (lf 1008927826794610844) (lf 123155503644696)) (node (lf 96217938911367) (lf 103366643826842) (lf 1062978719843958954) (lf 1425532)) (node (lf 17044376608787) (lf 13893197963) (lf 17249009888) (lf 17044376608787)) (node (lf 1008894837821505680) (lf 14832836821) (lf 3473751) (lf 1008894837821505680))) (node (node (lf 13355901063) (lf 12416622771) (lf 1153045214162190496) (lf 10469810204)) (node (lf 3422724115) (lf 581699) (lf 134706483716307) (lf 15369453626)) (node (lf 33537051025429) (lf 15906611405) (lf 3522845) (lf 33537051025429)) (node (lf 1876141) (lf 1777753) (lf 3424615) (lf 1876141))) (node (node (lf 11476770955) (lf 101717107957911) (lf 1612345848116297798) (lf 126454441230366)) (node (lf 30238650327047) (lf 113812943986823) (lf 1117027413064843444) (lf 128656685744206)) (node (lf 1288047087694594070) (lf 53331750412361) (lf 3424565) (lf 1288047087694594070)) (node (lf 6715398561535624495238) (lf 136903762043081) (lf 3506553) (lf 6715398561535624495238))) (node (node (lf 1171471) (lf 136901614297257) (lf 136904835915977) (lf 16241680498)) (node (lf 963870386017198214) (lf 15638012103) (lf 1153058409375531192) (lf 128658296356966)) (node (lf 6509830175) (lf 1728595) (lf 3260741) (lf 6509830175)) (node (lf 6862972516324592599178) (lf 14765670602) (lf 13825605710) (lf 6862972516324592599178)))) (node (node (node (lf 1006706695) (lf 92487031319405306755432466) (lf 1585320401323098192) (lf 133051108442136)) (node (lf 79724190736521) (lf 4094124085) (lf 130307900154029) (lf 117659958689846)) (node (lf 87421711769739) (lf 1679437) (lf 3285391) (lf 87421711769739)) (node (lf 1368227) (lf 1761367) (lf 3375457) (lf 1368227))) (node (node (lf 92918464454791) (lf 12685090997) (lf 1053968771944571042) (lf 133051376877596)) (node (lf 46732801187861) (lf 696397) (lf 134156727894226) (lf 136351925076026)) (node (lf 121506572230805) (lf 1695823) (lf 3522847) (lf 121506572230805)) (node (lf 56628540137479) (lf 53332287348809) (lf 3309929) (lf 56628540137479))) (node (node (lf 11476885643) (lf 101167352135830) (lf 128108608643271) (lf 1425443)) (node (lf 100615985504407) (lf 127008023109831) (lf 1693419988130136120) (lf 15369683030)) (node (lf 88521357615247) (lf 6510223433) (lf 3506487) (lf 88521357615247)) (node (lf 15637749927) (lf 123709622493337) (lf 3375485) (lf 15637749927))) (node (node (lf 87420906365067) (lf 833265998702641304) (lf 1117020815994978472) (lf 12215238710)) (node (lf 101715094462613) (lf 14027399305) (lf 942187) (lf 15704490090)) (node (lf 6509830169) (lf 133605092925651) (lf 3244363) (lf 6509830169)) (node (lf 12684992683) (lf 1810525) (lf 1876112) (lf 12684992683)))) (node (node (node (lf 9597689991) (lf 133603213631667) (lf 141302345474265) (lf 10940022812)) (node (lf 720655664502898824) (lf 8389107765) (lf 16040943791) (lf 128655075131446)) (node (lf 10537361547) (lf 7315628109) (lf 3449251) (lf 10537361547)) (node (lf 160535408967714) (lf 1540278906820018198) (lf 3490145) (lf 160535408967714))) (node (node (lf 92919001391241) (lf 16443220149) (lf 860261) (lf 11678236702)) (node (lf 116560313417877) (lf 1876169) (lf 2007157) (lf 15033172035)) (node (lf 121506572181645) (lf 1504245711217672206) (lf 3260709) (lf 121506572181645)) (node (lf 96218610196615) (lf 66526426882073) (lf 3457393) (lf 96218610196615))) (node (node (lf 86321394720907) (lf 3825655861) (lf 1071984270166999238) (lf 12483584058)) (node (lf 118209782161559) (lf 1035945575865450695) (lf 141303956283577) (lf 126458870415456)) (node (lf 87971601760398) (lf 114912858284177) (lf 3408193) (lf 87971601760398)) (node (lf 102816082665643) (lf 136904298930329) (lf 10201727000) (lf 102816082665643))) (node (node (lf 96216999387271) (lf 4094124083) (lf 131407546245323) (lf 14362722390)) (node (lf 119307280490633) (lf 8560262142083443769480) (lf 8389566525) (lf 119307280490633)) (node (lf 88521357598865) (lf 5973385299) (lf 3440975) (lf 88521357598865)) (node (lf 15906349229) (lf 68725987057693) (lf 85772107743256) (lf 15906349229)))) (node (node (node (lf 10134610055) (lf 3825639445) (lf 1153045214430691536) (lf 10469531676)) (node (lf 936836693155233928) (lf 103916332548268) (lf 7315726417) (lf 113262180548666)) (node (lf 12550660251) (lf 13758980237) (lf 3293455) (lf 12550660251)) (node (lf 1417385) (lf 118761685926086) (lf 3228003) (lf 1417385))) (node (node (lf 1812062219) (lf 1396146674501828630) (lf 1941733) (lf 113260301500446)) (node (lf 47830836387863) (lf 56630151028807) (lf 136905641320661) (lf 1015875)) (node (lf 8117414157133615939724) (lf 1071971074416623758) (lf 3227943) (lf 8117414157133615939724)) (node (lf 100617059360903) (lf 119311441764505) (lf 3252619) (lf 100617059360903))) (node (node (lf 112711552868493) (lf 8120639513) (lf 1908841) (lf 15033720928)) (node (lf 118209782145159) (lf 1646665) (lf 1153058410180968664) (lf 15704342629)) (node (lf 2214846493) (lf 941365585509941392) (lf 3522881) (lf 2214846493)) (node (lf 102816082649227) (lf 14832787659) (lf 1425552) (lf 102816082649227))) (node (node (lf 113811198713999) (lf 103916399648923) (lf 129207851638955) (lf 15436464230)) (node (lf 7969822186296669536392) (lf 129206509478091) (lf 14020088509751603462204) (lf 7969822186296669536392)) (node (lf 123705863938201) (lf 14564368595) (lf 3277139) (lf 123705863938201)) (node (lf 96218677297294) (lf 14832803997) (lf 100065759117336) (lf 96218677297294))))) (node (node (node (node (lf 1335435) (lf 1071952929991475342) (lf 1843297) (lf 15369175064)) (node (lf 113810124955783) (lf 103366643761306) (lf 1071985919098699946) (lf 102266795671606)) (node (lf 17044376608779) (lf 129206509461643) (lf 3162371) (lf 17044376608779)) (node (lf 319523) (lf 16443449557) (lf 3490135) (lf 319523))) (node (node (lf 13356032135) (lf 12685058227) (lf 1859683) (lf 15369207836)) (node (lf 5570224147) (lf 614467) (lf 134706483716275) (lf 126456320278586)) (node (lf 85837127663781805736280084) (lf 14832738445) (lf 3359007) (lf 85837127663781805736280084)) (node (lf 1876149) (lf 53332287348821) (lf 3457383) (lf 1876149))) (node (node (lf 10403045515) (lf 101717107859607) (lf 1612345848116297766) (lf 128653464518686)) (node (lf 47830836371463) (lf 127008023060679) (lf 2039929) (lf 136353267253326)) (node (lf 1288047087694594062) (lf 5436465225) (lf 3359031) (lf 1288047087694594062)) (node (lf 8486285992611741450374) (lf 119311441666201) (lf 3539321) (lf 8486285992611741450374))) (node (node (lf 43432789794827) (lf 136901614297241) (lf 136904835915945) (lf 16644333688)) (node (lf 963870386419851398) (lf 13490512009) (lf 1024115) (lf 15436054630)) (node (lf 2214830105) (lf 47834460741651) (lf 3293509) (lf 2214830105)) (node (lf 8633913991695816810658) (lf 14765670554) (lf 14362476630) (lf 8633913991695816810658)))) (node (node (node (lf 1543626759) (lf 102816619602099) (lf 1585320401323098144) (lf 136349643374616)) (node (lf 114908697059469) (lf 4094124061) (lf 130307430383788) (lf 123157516910646)) (node (lf 102815008792731) (lf 6241755211) (lf 3293443) (lf 102815008792731)) (node (lf 1400995) (lf 1540279456911474758) (lf 3408225) (lf 1400995))) (node (node (lf 110510650499207) (lf 12416622741) (lf 1089997568963535010) (lf 136349911810076)) (node (lf 99516339658901) (lf 11953940565911115726914) (lf 134156727894194) (lf 12483264570)) (node (lf 121506840682645) (lf 1504246261309063238) (lf 3178789) (lf 121506840682645)) (node (lf 1324087979878400006) (lf 66526963769431) (lf 3285391) (lf 1324087979878400006))) (node (node (lf 13624369291) (lf 101167352037526) (lf 128108608643239) (lf 1425571)) (node (lf 118208171548823) (lf 118211393151111) (lf 1693419987324829752) (lf 128657222615126)) (node (lf 720663361889681550) (lf 123709085573325) (lf 3522871) (lf 720663361889681550)) (node (lf 15637881001) (lf 136903762026649) (lf 3391869) (lf 15637881001))) (node (node (lf 96216999387275) (lf 1116994424628740264) (lf 1925227) (lf 12483674170)) (node (lf 101715631349911) (lf 15638143177) (lf 942139) (lf 16241361010)) (node (lf 88521357631641) (lf 16309199059) (lf 3293515) (lf 88521357631641)) (node (lf 11611234445) (lf 68725987057749) (lf 15704653930) (lf 11611234445)))) (node (node (node (lf 10134560903) (lf 837769598330101922) (lf 141302345474257) (lf 11678220316)) (node (lf 7674566190327676371080) (lf 8389107741) (lf 16040911055) (lf 136351656640566)) (node (lf 12550643867) (lf 14027432139) (lf 3482023) (lf 12550643867)) (node (lf 1384611) (lf 119311441748167) (lf 3514795) (lf 1384611))) (node (node (lf 110511187435657) (lf 1499191) (lf 958565) (lf 100066161770526)) (node (lf 1237015) (lf 1745101) (lf 68727597867093) (lf 15435874371)) (node (lf 121508719730837) (lf 1071971074416656582) (lf 3309861) (lf 121508719730837)) (node (lf 127005338443943) (lf 66526963769369) (lf 3482023) (lf 127005338443943))) (node (node (lf 112711552835723) (lf 3825655833) (lf 1071984270166999206) (lf 1335363)) (node (lf 100615985488007) (lf 963883583378350214) (lf 136905641238713) (lf 128657893703776)) (node (lf 87421510402190) (lf 123709085573265) (lf 3440961) (lf 87421510402190)) (node (lf 96218878664843) (lf 136903761928345) (lf 10470162460) (lf 96218878664843))) (node (node (lf 113809185431687) (lf 4094124059) (lf 130307900334283) (lf 15033811040)) (node (lf 6789122479188201341064) (lf 1663051) (lf 8389501021) (lf 6789122479188201341064)) (node (lf 123705863954585) (lf 7852433491) (lf 3457359) (lf 123705863954585)) (node (lf 15906218125) (lf 15101305045) (lf 86871619387416) (lf 15906218125)))) (node (node (node (lf 11208351879) (lf 7852204085) (lf 1013430876934635680) (lf 113260167282716)) (node (lf 936836693155217544) (lf 103915929829532) (lf 860241) (lf 117660227125306)) (node (lf 12550627467) (lf 14832771277) (lf 3424537) (lf 12550627467)) (node (lf 1482921) (lf 118761685926038) (lf 3309923) (lf 1482921))) (node (node (lf 5033287691) (lf 1396146674501730326) (lf 2007269) (lf 117658348077086)) (node (lf 47832447000599) (lf 56630687948871) (lf 136905641320629) (lf 117661569302606)) (node (lf 8117414157133615890572) (lf 1071970524325265550) (lf 3309863) (lf 8117414157133615890572)) (node (lf 127005875364007) (lf 123709622509769) (lf 3375481) (lf 127005875364007))) (node (node (lf 112711552966797) (lf 101717107974297) (lf 8121032807) (lf 15435874339)) (node (lf 819742003801809030) (lf 7047159881) (lf 1153058410180968632) (lf 15705350250)) (node (lf 53328528793629) (lf 1008921229322190992) (lf 3547567) (lf 53328528793629)) (node (lf 129205167055019) (lf 14832787611) (lf 12214992950) (lf 129205167055019))) (node (node (lf 96217938911371) (lf 103916399583387) (lf 1071986469458690250) (lf 15704899690)) (node (lf 7969822190145161576584) (lf 15772262603) (lf 2105583) (lf 7969822190145161576584)) (node (lf 123705863938193) (lf 14832804051) (lf 3342675) (lf 123705863938193)) (node (lf 130853629149350) (lf 14832738461) (lf 102264782405656) (lf 130853629149350))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcba379c3710739 0xba415c46f58692 0xcfc170833a8def 0x168a37dc4ff0df3) (w 0x174c29346fd8ba6 0x51437fc5530a4f 0x1b5422f86d88e03 0x1c162e985528e07)) (q (w 0x1c1e03e83510675 0x17022aec51b0ab9 0x1c2e2ab87098b86 0x16ce2e085c30b65) (w 0xae2386c42b08a9 0x1dc2ee470f878e 0x170c2c847118112 0x1c5620987138b82))) (q (q (w 0x132238bc1650825 0x149c2c6471988be 0x1c762e985be8e37 0x1c6422286fd0b7d) (w 0x145c2d3471f88be 0x1c8e18183e48e43 0xf92392c1cd08d9 0xc5c37b472786e2)) (q (w 0x16c2395c33d0e53 0xd5415c472d8ba6 0x146c296472f86a2 0x1cc60ef82068a37) (w 0x18e2399c2150505 0xe8239ac63503be 0x1cac19f473781a6 0x11640e7824a8e57)))) (q (q (q (w 0x17a239cc4ff0372 0x644004473b82ca 0x1cfe0bc81548e7b 0x8ea3a0c0db02ad) (w 0x8c4262423b84b2 0xb8417483a08e87 0x128439685a28e8b 0x1d1e11282168e5b)) (q (w 0x1d2630f83030c55 0x1084211837d0e51 0x115a3a5c3e907ce 0x33c0a8474d837e) (w 0x196e32d80088e9f 0x1fc004475180fe 0x16523a9c66d0ca2 0x1d5e2ad87558b2e))) (q (q (w 0x15e23acc5b70aed 0x14542a4475b8b2e 0x152638d84108a2b 0x45c32a81150011) (w 0x1d7e33580088ebb 0x2232ec65d0011 0x144c2b446558caa 0xae23b0c539055e)) (q (w 0x1c3a3b1c3f906a6 0xd3c15c470f877a 0x1d9e08d80088ecb 0x13323b4c5d30a8d) (w 0x1da42a9470b8e16 0x146628c854c8ed7 0x14a42a6c5c30b05 0x16023b7c3930edb))))) (q (q (q (q (w 0x1dce2df87718ba6 0x145429447758726 0x194632880088eef 0x80a3bcc54d0ae9) (w 0x6fc128477b83ae 0x1a341d786968efb 0x1dc42c6477f8d1e 0x173e2e885ce8f03)) (q (w 0x1b622e8c7050b01 0x1502382c68f04b2 0x143629a820d0a1a 0x6a23c1c561055d) (w 0x14e2335c6e30cd6 0x54a289c1950a26 0x10fc257453980fe 0xa0a3c3c4390f0b))) (q (q (w 0x55a3c4c285009a 0x77c0ff478b823a 0x46403f81568f1b 0x1e460ef84828f1f) (w 0x14023c9c08b02ad 0x10ac24047958936 0x1e662e985728f2f 0x1e76199879b8b1a)) (q (w 0x16123cfc7590a55 0x4dc05a47a18e42 0x15d209bc2330716 0xc141f247a38b86) (w 0x1e9e0df82068f4b 0x1ea6148828f0c61 0x1eae30b82970d09 0x2d23d6c64f0011)))) (q (q (q (w 0x221c5c38b025a 0x10fc25646598cb2 0x77410147af8872 0x71a3d9c0830f63) (w 0x145c2da41c7831a 0x19d41d786828a2f 0x7b40fa84828b6b 0x1ede168833c8f6b)) (q (w 0x1ee602280490129 0x9ba3ddc16f02a1 0xbd2137c19d0346 0x16fc26747bd839e) (w 0x89411682848f7f 0x1f0e0ea82028f83 0x14bc3e2c5c90a0d 0x132a3e3c1950002))) (q (q (w 0x6ac22547c988ba 0x142428380008f97 0xcec17082da8a0f 0xdfc2024509867e) (w 0x1f3e14582a28f9b 0x1f4612b82590c1d 0xf9a3e9c2590cd9 0x96436347d5823a)) (q (w 0x64c21c842e8faf 0x1340278486885f 0x1f6e181833e8fb3 0x1f76024804b090d) (w 0x8123efc45f099d 0x1dac11e47e1804e 0x7b4101476b8546 0x1f961b783e48fc7)))))) (q (q (q (q (q (w 0x1f9e045807b0bb9 0x15aa3f4c4b50999 0xfdc3b1456b8b92 0x1f3e3e782848ec7) (w 0x55a3f5c7710b61 0xdc41f547ed8046 0x1fc62e185a48fdf 0xb3624b82cd067d)) (q (w 0xe8a3f9c3f90571 0xae23fac023004e 0x1d141cf87f7870a 0x1c742b94745863e) (w 0xee41df82b88e3b 0x1fee16783a28ff3 0xae23fec1730845 0x67413847ff87a2))) (q (q (w 0x200e043833e9003 0x74a402c3f70fe5 0x674136480788ba 0x13840e7846a9013) (w 0xc241f5480b89ba 0xd4e1a98764901b 0x1d9624d808b067d 0x22407c1cb038d)) (q (w 0x145411e45f98bf2 0x43e285609023 0x125421647c5855e 0x8d426248138932) (w 0x65e0cb8008902b 0x12ba40bc2eb0571 0x8541284819884e 0x207622e84de9037)))) (q (q (q (w 0x108240fc2150511 0x17ea410c42305d2 0x54a411c66d04ae 0x10b2412c06d02f2) (w 0xb8c16b442d8872 0x20a62cb85b8904f 0x1cda415c371073d 0xe2425647378e1e)) (q (w 0x20be1b783e7105b 0x20c62498303066d 0x19f415f867306a6 0x20ce15d867b0856) (w 0x40c41ac3fb07cd 0x14a415181450f56 0xec420748378aae 0x13740e784e09073))) (q (q (w 0x143628681949077 0xe423cbc4910f2d 0x177241ec1450eda 0x103a41fc4ff0406) (w 0x40c1f681450e36 0x21061b887ef07ca 0x210e1f5831907cd 0x12ca422c0bd0289)) (q (w 0xb8422c4847842a 0x13c185484985d6 0x522425c3e707ca 0xa8a426c23d0eee) (w 0x1c2c151484f852e 0x214608e82848e17 0x104a429c79b0819 0x215e1c988558f02))))) (q (q (q (q (w 0xae242cc1af0895 0x1ffa42dc3d3079a 0x8d414143cb8796 0x1c6c20947ff8456) (w 0xedc38a84ce90bb 0xec43b7471588be 0xea42fc845017a 0xee04f809b002a)) (q (w 0xcea430c49b0405 0x552431c04f008e 0x20a42ca486582ea 0x219e29b81949053) (w 0x1282434c215095d 0x54a435c461069a 0xdec3b0486d821e 0x1934338840f032a))) (q (q (w 0xd341a5858d0cf2 0x1fbc1d386748ec3 0x159c1818117055e 0x162c33f86810cde) (w 0x13a427384eb0f56 0x1d840ca84fd0a6e 0x19e432686710d0a 0x103c1a6834b0b9a)) (q (w 0xd2e1a486730b1a 0xa5427e821f0545 0x54a10fc5cd0aa6 0x87c1a5434d8222) (w 0x87e2c686850822 0xd2e27383710d01 0xcba2e6c4bd08d9 0x161a3b0c4130f36)))) (q (q (q (w 0x21be11e85198a32 0x8f2438c1810bb9 0x21ce0a287778eee 0x51243ac45f0889) (w 0x1dbc0a2487790ba 0x14a43cc0c90edf 0x78c40f405380aa 0x21f6275868490f7)) (q (w 0x17ea43fc15f0c2d 0x13ac337488182c6 0x221604c85dc9107 0xaba443c3490821) (w 0xd2420645698ad2 0x45c43f81449113 0x9c22b487f8206 0x6742e684551117))) (q (q (w 0xadc21584ad091e 0x67c23584e2911b 0x252447c2170e8e 0x1cb422240f181e2) (w 0x224603885dc8e5b 0x224e05f816d10ad 0x225622f83490e59 0x225244bc5970b0d)) (q (w 0x5e41ae4899857e 0x226e27f8421083a 0x1074210818106b9 0x47c441489d89fe) (w 0x51244fc64f0012 0x227c34248a18e36 0xc1c004489f87d6 0x22961ce82d91147))))))) (q (q (q (q (q (q (w 0x117c38c85b30941 0x157442745b38cfa 0x157c2a748a78b32 0x22a602581528a9f) (w 0x193c44f83090011 0xe74012839e913f 0x22b615f86729157 0x22be19d8021066d)) (q (w 0x1fec167801d067d 0xf3c44985fa9163 0xcfc15d872c9167 0x22bc1a0836300ee) (w 0x229c207436388be 0x138c0b58253116b 0x19ec247819d08d6 0x19ca45bc6850c2e))) (q (q (w 0x122433b83631132 0x19dc33e88b70d06 0x2266064863486c7 0x19b4447823d023a) (w 0x174c12982670a8e 0x5ac235821f09c6 0x19ec327848f033a 0x17ec10486170912)) (q (w 0x11cc1b185b50762 0x12b42588675084e 0xe141c486771156 0xf941f683fd07ee) (w 0x87e44f82b707d6 0x1a0c2da83490b65 0xd8e24484b5097a 0x170c064815d106d)))) (q (q (q (w 0x45c2e086350c2e 0x1f4c10b84cb023a 0x220a239c64f0cda 0x19dc22f8473042a) (w 0x1a0c342867506c6 0x13041c384bd1156 0x12cc4178673096a 0x87c23b8303095a)) (q (w 0x103210fc89f0cfa 0x2621b1c4a11052 0xa040f24473805a 0x115c12481c488ef) (w 0x716248842b0b9a 0xe7c0e2819d091d 0x19ec248888d056e 0x12b425983870c9e))) (q (q (w 0xb5a0e2c21f0856 0x173424384551146 0x1244215819d03e2 0x223415b81c5091e) (w 0x12b4327867b0922 0xe720e2c21f0856 0x177210fc8ab05b2 0x130603281590136)) (q (w 0x151e19b88af05b5 0x16ce28183c11015 0x170628183c10839 0x71a2e6c5030a01) (w 0x20be125824d0046 0x1cb223bc04d08ed 0xc6c1f2483788ba 0x71415c888d864a))))) (q (q (q (q (w 0x1fac1c741c58cf6 0x1fae1a482bf0942 0x15d420984c10665 0x160c2e985c30b1a) (w 0x13061a4838f0b02 0x167c2728429106d 0x159c0d4858b04d6 0x202c2fd82af097e)) (q (w 0xe941d683b1074e 0x19cc1a482bf0982 0x193433884ff0926 0x128c33d86790c9e) (w 0x7141b2848908de 0x3240a248378cfa 0x16a42968859111f 0x16542cc85970abe))) (q (q (w 0x2c1fa815f0822 0x45c00486350c2e 0x13ac337811f023a 0x162c2cf853f0852) (w 0xeb41d382af0ace 0x19cc1a482bf0982 0x193433888370a8e 0x11bc25186790c9e)) (q (w 0xdc433a867d06ca 0xca42468321061a 0xc9418d83e90206 0x7141b782b90d0a) (w 0x151a260c6770cf6 0x1fac339852d8926 0x130434185b508be 0x19d415c831b0642)))) (q (q (q (w 0x19ec33b837106de 0x19f40e283650912 0xc94190841c8983 0x140c1b683c10572) (w 0x19bc08e86348a7f 0xfa408184eb108a 0x17ec2c185c30a52 0x5641d283d5071e)) (q (w 0xc843428423083a 0x19d42818365064a 0xe04405447588ea 0x20de28182b90796) (w 0x19d424988ad08e9 0x14fc28188370a02 0x19f433d81c50982 0x14fe1a5868488eb))) (q (q (w 0x107429f887107b5 0xadc0e284ff0846 0x17ea1edc321064a 0x17242b0453f8302) (w 0x10a42b0c2af0b36 0x1c642228347096e 0x16c42df85a90942 0x16042c385d30b2e)) (q (w 0x161e15f845f071e 0xed420f88710bf5 0x151c3398587074a 0x1a141ed834b0cea) (w 0xc3418d83250642 0x128c33c864d0ce2 0x7141b2848908de 0x19f423a86830982)))))) (q (q (q (q (q (w 0xf6e1b782b88697 0xd2e0e2867b0696 0x11d62c8854d0721 0x12fc15c848d0351) (w 0x11dc1f444c18702 0xc6c192848d090e 0x1244215836f0572 0x158e2b182ae88ef)) (q (w 0x13422b81bb0011 0x130424383e908ce 0xae4257831b064a 0x19ec327836f08ee) (w 0xd2c248842b038a 0x115c01382d68377 0x116a2c3c4550983 0xa122cdc4550e4a))) (q (q (w 0x11b444545c9846a 0x1314026819f0012 0xc94257848707d2 0xdbc15c84770636) (w 0x19ec32781bb0b36 0xd2c248842b038a 0x71644086348377 0x124c45888630011)) (q (w 0x2dc420434b8c9e 0xb643b383a30c6a 0xb6610f83a50c9e 0x2dc05d881b0cd9) (w 0x19bc08e86351082 0xe9416c84eb0fea 0xf242fd8169043e 0x185c342834b043e)))) (q (q (q (w 0xbfc1f283ff063e 0xb6633d82b91086 0xd2e10f84930a01 0xb6433b85030782) (w 0x21fc0af854885b3 0x19bc08e86350192 0x14b4339834909d6 0xfb41ff831f0c2e)) (q (w 0xae442182ff07ca 0x11de33686750cf6 0x1c9617f83f907c9 0xae423b87678cee) (w 0x11de34282d90cf6 0x932420c1cd08d5 0x217c2fd826701a2 0x474004863502be))) (q (q (w 0x13ac337811f042a 0x210c08186750c9e 0x19cc15f867b0572 0xffc18f86170a5a) (w 0x19ec15c82ff07ca 0x11dc33e82d90cea 0x11de0bf85dc85b3 0x107442cc3590bb9)) (q (w 0x222e1c783a51103 0x19ec15c82d90ecd 0x1e0420642d98d0a 0x13400447678726) (w 0xbf445884831086 0xae40dd864f0926 0x159c157489f8cf6 0x11142c582bd0acf))))) (q (q (q (q (w 0x12b40ca84270a6e 0x1c6425a84b70972 0x16542cb85c50b52 0xaf61a4845f081a) (w 0xaf41f682ff07c9 0x227c339821f074a 0x19e432686710cee 0x19ec15c830d0cfa)) (q (w 0x17ea25cc2d90d06 0x109c256453784ba 0x8ac2624595896a 0x12e22e2c4ad0966) (w 0x12e633d82b90e4a 0x19dc33985b50579 0xfb418f83f90a5a 0x19c425c82ff07ca))) (q (q (w 0xc3433e86790c9a 0xb64341867b0572 0x9740b382a285b3 0xb6616c86848973) (w 0x104a3cdc79b0821 0x15cc37a479d8f3a 0xe141f2489f8ba6 0x228e27f84791016)) (q (w 0xfaa456c11f07d5 0x22940048483009a 0x220a452c3bb1156 0x22c624183eb0502) (w 0x1042459c3a51165 0xf9c0a883ed02b2 0x2dc0648635023a 0x22cc2718253047a)))) (q (q (q (w 0x117433782150cda 0x152c2d4844509d6 0x174c2db85970b1a 0x1bd42b985770af2) (w 0xc0c33982bf0692 0x12b421388b105ee 0x12f425886850412 0x140c33b88a50cea)) (q (w 0x19ec32788a30a02 0x12f4256867d0376 0x214c37a457785b2 0x2f40b1885690a7) (w 0x2296064823c9147 0x13ac33782150cda 0x124c23f48b38412 0x1bd438e8718916f))) (q (q (w 0x19d42da82bf0e3b 0xbdc1818673043e 0x19f42bb868307ca 0xb641c48387096a) (w 0x2f43ba84c89173 0x18d415f845f076a 0x227444d86730bf6 0x1eac38547758926)) (q (w 0x185a44dc3b504ba 0x1dd4280489d909e 0x22e433b834b0cea 0x19f42bb8683056e) (w 0xb641c48387096a 0x1dd624583628697 0xe14256847907c9 0x22e61a582d90a02)))))))) (q (q (q (q (q (q (q (w 0xfdc33b85b51111 0x174c2c683e507da 0x117c15f84450b46 0x11e4339821f0cea) (w 0x1a0c16c867d0926 0xd2c25684270aee 0x19f21a5c5011172 0xd243ba45a390ea)) (q (w 0x18d215ec45f057a 0x4742a587d31166 0x169c33785b7042a 0x19cc15f85a309d6) (w 0xfdc34283e70e46 0x12b421384b10cfa 0x225427d871e8a97 0x22c215ec2bf057a))) (q (q (w 0x19c415e86730606 0x19f40dd86790c9a 0x12b421384b109fe 0x19d42a586770b6a) (w 0x15dc16c86830696 0x21c420f42bd8d0a 0x211c44144fb8682 0x132c2d187d3084e)) (q (w 0x174c2cb85bf0b52 0x117c19785730af2 0x5fc44d45738cfa 0x107c2ee85fb02b2) (w 0x1a142b9834109f6 0x1c7227dc67d057e 0xafc27d86770b6a 0xf9439182f70ce6)))) (q (q (q (w 0xb6415e84b50712 0x19d433e85770d06 0x13ee3d185a4857b 0xafc2b9c5a30dea) (w 0x109c33b82f70ce6 0x12b42a583e50e46 0x19d415e8387070a 0x15dc34182d90cfa)) (q (w 0x152e391821e857b 0x21da2bcc3b907ee 0x2dc06c863502c6 0x15cc00482bb0746) (w 0x17ec17b83090206 0xe1438783e507ce 0x19cc10f8349074a 0x1a0c15b867b0c9e))) (q (q (w 0xaf42bc86770aee 0x15de256842705b2 0x15dc18188b10d09 0x12c41a584ff0376) (w 0xe1c1c4854a8697 0xaf616c82bd0696 0x19cc15f834910a5 0xf9c17b830307da)) (q (w 0xafc37a42d987d6 0x67423685868697 0xa0400481e51156 0x222a5c05107ce) (w 0x12f42cd854b05a2 0x12cc25683870712 0x152e33d864f00a2 0x19ec2a582ff0571))))) (q (q (q (q (w 0x1e5c215849108fe 0xdbc15ec1bb057a 0x15de33d87f30a97 0x169c2db85851115) (w 0xdc433a82bf0b46 0xd942a582b90aee 0x109c24986730cfa 0x152e33d84ff057a)) (q (w 0x185c05e815b0289 0x19bc08e81170c6a 0xfa4081857789d6 0x160c2e1852907f2) (w 0x19d42fd82bf071e 0x16cc41b83a507aa 0x1a142a586831016 0xd9433d84a508f2))) (q (q (w 0x19cc27f867d057a 0x21f4337454b8926 0xfe444045798502 0x1a142bb85fa8b2f) (w 0x14a438c868307aa 0x160c2e985c30b7e 0x165c1d2838f0b02 0x40c2bc84af096a)) (q (w 0xbfc1fc848507d2 0xdbc33a82b9057e 0xd940dd867b06e2 0x19cc27f867d057a) (w 0x10b22a5c54b0926 0x10fc261442d8326 0x10c60c984308987 0x79210cc1910431)))) (q (q (q (w 0x63c0f341e5831e 0x7ae0c781ea83cf 0x7220f4c18f03d1 0x64410b41c9831a) (w 0x15de21f8742842f 0x11aa262c43f0989 0x10ec236446b8876 0x123e21e848e88db)) (q (w 0x204a0c8c1910e8d 0xe2440a45798326 0x10de21b84ba8b03 0x118a17cc2a705f1) (w 0x6241064435886a 0x6be0c381ae841b 0x6c21b4c2a906d1 0x62c21441b1830e))) (q (q (w 0x118e24d87b28853 0x2225dc49b0e0d 0xec444945838cce 0x143e28780008b2f) (w 0x2288c5110001 0x14bc0ca40018a16 0x14be29881948a17 0x652298c5330329)) (q (w 0x151411141958a6a 0xabe2b282ae8447 0x88a28fc5c30a3d 0x157c29042238b86) (w 0x14962af85248a43 0x1672297c5cb0a5d 0x16f429e45338b7a 0x62de80008a6b)))))) (q (q (q (q (q (w 0x158a298c5bd0a61 0x16bc0ca453d8b7a 0xabe2d782ae832b 0x15ba28ec58b0a39) (w 0x162c28745458b16 0x157e2c585668a1f 0x22288c5510a21 0x66c004418d831a)) (q (w 0x64e0c980088337 0x220c7c18f0011 0x195c00441998332 0x158e31980088aa3) (w 0x222b2c6650011 0x198c00445678c2a 0x262ed80088adf 0x6a2002c0050351))) (q (q (w 0xaac2144007800e 0x10e421841a98866 0x10c621c85788853 0x217a219c43f0b01) (w 0x1e84222457982c6 0x19ec1ed82bc8b03 0xecc1d4855e8b17 0xece2cf81a88753)) (q (w 0x107c2fd818100c1 0x21641d283b50656 0x225c08b81db071e 0x168c27585a90cde) (w 0x13428085030d06 0x109c24183f907d2 0x20cc34282ff08fe 0xdc417f867508fe)))) (q (q (q (w 0xaf41b281bb0a96 0x1402030c58b056e 0xbfc1ed454b8922 0x10ac23f82bd0cf6) (w 0x1841edc4910376 0x1676122819080c3 0x169633f84e90d09 0x1439e406180c2)) (q (w 0xa3c15145a7800e 0x16be0f6829e851f 0xa2414281ed03d1 0x150e28785428b67) (w 0x16de2a782570479 0x20b22dec2fb0a8d 0xe0425945c386fe 0x1e7c0a34381895e))) (q (q (w 0x14422e9c3350b97 0x31e0a480c70186 0x16822edc78903d1 0x5fc21145a18a22) (w 0x18ce20183590c2b 0x1eb2327c04903d1 0x206232bc007000a 0x45c33746638412)) (q (w 0x213c15186170522 0xdc418b83e48ccb 0x20f2333c3f90b82 0xaec1974707817a) (w 0x1d0e37f82a28e3f 0x123a38fc71f0739 0x1dd6243874783e2 0x2fc1c8479788fe))))) (q (q (q (q (w 0x1e8e24484a08f43 0x16b23d9c01f0319 0x1cc0aa45ad8abe 0x204e08e83e89017) (w 0x13c40ac8ab0f59 0x1a1240cc3e507ce 0xf92416c68109ce 0x1e5a419c36505ee)) (q (w 0x841d147978606 0x195e33d8656906f 0x1712386c4910e19 0x10ac23f48538856) (w 0xcba42fc49110b3 0x1442189c313061e 0xccc197803f001e 0xe4c053836890e3))) (q (q (w 0x21c42bf4881871e 0xe3c1c980a706d2 0xaf416e82ae814f 0xe3c44083650afa) (w 0xabe34086710cf2 0x15f638682cb0f59 0xe8a440c0730f59 0xfc17c488381a6)) (q (w 0x712445c333065e 0x7163d680d901a6 0x101240cc3711031 0x103a449c7ef022a) (w 0xaf244ac2a30eae 0x226e33d88530566 0xb1c38682ef0739 0xacc44948b1857a)))) (q (q (q (w 0xdc415e83090562 0x22ce08a87ee9127 0x22e608f830907d1 0xcc2438c8710ae1) (w 0x55c1f4806505ee 0x2dc0648635023a 0x47443f86349177 0x22ec1c8836507ce)) (q (w 0x163428d87990ee2 0xac424748bb8b32 0x216424381bb03e2 0x132245ec4910856) (w 0x32427983910ee6 0x55c45d8635081a 0x70c00f80230cda 0xb2c386845b08ba))) (q (q (w 0xc241f1858b0f5a 0xd9433788bd05fe 0x1a0c342889b09d6 0x124421585b50cea) (w 0x116a264c82d0692 0x1fb245dc1c30596 0x162c165845b003e 0x124421582ff07c6)) (q (w 0x226c1ee88bc8fdb 0x116c17284569137 0x20b444d84c8917f 0x11d623a840e8993) (w 0x1d82264c4c90b49 0x165438e45a58692 0x19f41f282f70ae6 0x20b4264867d057e))))))) (q (q (q (q (q (q (w 0x165634186750b6a 0x1c6238ec2f70695 0x1c24053838f06ee 0x16342c887990ee2) (w 0xdde15f8349081a 0x101421981170509 0x85415882b30962 0x13ac33f866f057a)) (q (w 0xdda44dc68509d2 0x19c42ca88c187da 0x128c2da86830c9a 0x19d4264867d105a) (w 0x230e11a84c48b2b 0xa14144847d095e 0xfa2462c21507d2 0x1514445471d8e3a))) (q (q (w 0x6a418988c78b3e 0x19c42d1834906ee 0x1c843ac84a30c9a 0xafc1b2838f0b0a) (w 0x1d6438e43778cfa 0x19c3e2471d8b0a 0x51c18983f1068a 0x57c061840f0826)) (q (w 0x185c31a800b10fe 0x47c08b811d0f5a 0x13c4337871d0206 0x1934338867906ee) (w 0x16143ac85890a36 0xd941c7854d0b22 0x20b4341867d057e 0x19d426485b50b2a)))) (q (q (q (w 0x128c264867d1182 0x1a0c3268671105a 0xe8a061c5b50cea 0x21dc15d8313816e) (w 0x185c31a815f0ec2 0x40c08b811d05ee 0xe820afc3e707ca 0x89c10c434585a6)) (q (w 0x18d21bbc289050e 0x1eb41a480d910ee 0xb8c1d180b7038a 0xe94278867f057a) (w 0xd240af44c98206 0x19bc1b88819074a 0xf9c1f2804f0992 0x30c41683711032))) (q (q (w 0x13262a4814482bf 0x7142fd825b0e29 0xaec1ce83a3078e 0x45c3f782f70ae6) (w 0x19f42e28405084e 0x22c444982b10566 0x13a4336867f057a 0x1a0c33d86851136)) (q (w 0x20b41a48371080e 0x30c0af887d0cde 0x78c08982868187 0x7161ad85dc82bf) (w 0xd941c743c7883a 0x15ce0e2841e8a93 0x12e630b87ab0971 0x19f229fc5dd0a7e))))) (q (q (q (q (w 0x71403045958e1a 0x1c560ed848e8b6b 0x214a23bc4770a7d 0x14fe33d88bd07ba) (w 0x17ec2e3855d0971 0x171e1d283d3099e 0x71421283d30a6e 0xfec29f867d08be)) (q (w 0x18415986831042 0xbbc175841e8a6f 0xf9c3b885488e3b 0x171c26781170b7e) (w 0xe941e985fb04ba 0xafc22f85730a93 0x22e438e857d0cfa 0x13ac33786750d06))) (q (q (w 0x1a04274867f00c2 0x30c33b868509ce 0x4dc3c487ac8ae7 0x3fc080821501a2) (w 0x22022e3c2530fa6 0x18d404e811d104a 0xdc2e3884f02ba 0x1a1425c85dd0bf6)) (q (w 0x185c20b841500c2 0x1c5423f441587f6 0x109c2e283dd090e 0x10542a986fd0b46) (w 0x15cc29f867d057e 0x1a0c33d853709fe 0x19bc274867f0cea 0x18415982b109d6)))) (q (q (q (w 0x19dc34284e70d02 0xbbc20e44b98186 0x14de030857d0b6a 0xafc22f8549078d) (w 0x18433a85370cfa 0x22e434184e70d02 0x13ac33780c30cee 0x14de34284e90cfe)) (q (w 0x1f4c3f68899047d 0x6ac46287ad0cda 0x214c21588bf07c6 0xacc341867b117a) (w 0x12822a4c4ff1172 0xea42b9c3430916 0x17142cf8365071e 0x117c2d184270352))) (q (q (w 0x14dc2a4867d057e 0x19d433886790cf6 0x13ac33784e90cfe 0x139c34080610566) (w 0x1bf43b887690d0a 0x11dc2ac85170aa6 0x1a0c06186770972 0xabc25b87188a6f)) (q (w 0x6a42cf85730752 0x19f415f845f0b46 0x1c2428b85370a7e 0x155c2ac87710dfa) (w 0x19c433c84770aa6 0x13a433f86750d06 0x139c34080610566 0x12e406186770d0a)))))) (q (q (q (q (q (w 0x1841df8818896f 0x30c33b84b7105a 0x19bc2ae84148973 0x109c2d184eb0b56) (w 0x1bcc2e282bb058e 0x1a14341867b06e2 0x109403083bf0566 0x12e403083bf0b6a)) (q (w 0x30c33b84b7105a 0x12e608f8814882b 0x109c15d82c70b45 0x19ec1b885c5073a) (w 0x154c37e82b30d06 0x1841df841508ee 0x19dc25b8683105a 0x85412540c38186))) (q (q (w 0xffc1fe82b8882b 0x121c192874688ef 0x15ac3c144b788fe 0xc3c29fc88b0a6f) (w 0xd2c1d682bf0a93 0x10d21bcc3790692 0x1b43d644358b5a 0x15ae0a88153003a)) (q (w 0x15f61e283bb0571 0x121c246804d03c9 0xe9c20645a388fe 0xb8c2c345ad87de) (w 0xf3c15c45b588aa 0x15c417c45c787ae 0xe1418f86f68cf7 0xbdc1ee871e8d07)))) (q (q (q (w 0xa4614882a28def 0xb7e25082df0869 0x10ba21ac2190505 0x14442b847158922) (w 0x16d41cb82bc8e33 0x1c34215849105c6 0xaf4172839c8e3b 0x11941ed471f86e2)) (q (w 0x1e0e18f82b887b7 0x19fa3e9c2150509 0xf1415e87ed89d2 0x21f641680c306e2) (w 0x167c2a283491115 0x1d6439084450352 0x19f415f838f0b0a 0xd9418682ff10be))) (q (q (w 0x11bc15e81bb0b16 0x117417787ed0946 0x19d441683a50cee 0x47416c41bb90fa) (w 0xf5c2fd88a30c6a 0x14da15ec3a5057a 0xc3c27b888b10d6 0x16441a5840d0b5a)) (q (w 0x16142a687590a2e 0x19bc15e8365071e 0x19c433c834909d6 0xafc23783a50cee) (w 0x30c0dd871d0cfa 0x21f433a832d105a 0x12fc10984b08377 0xb662d680a6857b))))) (q (q (q (q (w 0x6ee34281bb0fd9 0x185c31a81110ad5 0x5642ee816b02ca 0xaec15f8594861f) (w 0x15b41d6853c8a6f 0x11bc29b888b055e 0x11be25186710cf2 0x14dc2378409055d)) (q (w 0xd9c438446f8946 0x1dc4157888b071e 0xd8c2c6848b0f32 0x1934338840d0ece) (w 0x1aa1b1c3490cfe 0x104428e801102ca 0x1bf43aa859f0892 0x1cb42d885b90352))) (q (q (w 0xfc29f848b0ae6 0x19c433c834b0666 0xd8c1d383ad0692 0x15840d4406b857e) (w 0x1fc42d884450ae6 0xe9c03585750f32 0x19f415f8363075a 0x128c338867907b6)) (q (w 0x1c7c33a845d0d0a 0xde416c406b8cfe 0x16e43cc87710eaa 0x13dc15f84a10b62) (w 0xf6c1a4806b0cfa 0x19e422e871f0cea 0x19fc251864d0ce2 0x2052035c68509d2)))) (q (q (q (w 0xb6640c83711126 0xab41b3871905f1 0x29c1c7803f001e 0x1e643b886f50666) (w 0xd2420687670b1a 0x76c3da8286801f 0x9a413586570cca 0x138c18784ff04a6)) (q (w 0x252053c68509ba 0xdc0bd82ad80b2 0x9ac2ee86570f56 0xfac25284b685f3) (w 0xc3c150866507d2 0x13f417c84e509fe 0x173c05384b5097e 0x1a142cc858f0aba))) (q (q (w 0x185c4368634814f 0xa860ac816b02ca 0xa842c580a70821 0xbdc032830d0916) (w 0x19e437a83330a7e 0x17ec1d383ad0692 0x128c29b800f0762 0xb6433a86710c9a)) (q (w 0x13a433f84eb0cde 0x6ec33b806b0d0a 0x15aa007c0c3105a 0x185c2ee8635022e) (w 0x10440ac816b02ca 0xd2400787590b26 0x19dc34284eb0cde 0x21ac45e867c801f))))))))) (q (q (q (q (q (q (q (q (w 0x145c37a853f05ee 0x19fc33886790eb2 0x105433640a78692 0x6ac289825304aa) (w 0xb7c0d4844b0546 0x157c3f885b10b3e 0x102c2ba87990ad2 0x1614157846f075a)) (q (w 0x19e41a480a70ab2 0x128c263864d0ce2 0x13dc27c84eb0cde 0x19d429b83f307de) (w 0x19fc00783ed1032 0x6ec035868509d2 0x3e41680c30cee 0x195a035c553109d))) (q (q (w 0x121425781db044a 0xcbc22282f7084e 0x1e8a053c7990dfa 0x154c2ac80a70a2e) (w 0x140c2708253109e 0x3c416806107a2 0x1212053c1590186 0xcbc22282f7084e)) (q (w 0x20ba0ddc7990dfa 0x60441142a1842a 0x1a142a985dd109e 0x2212157c61702b2) (w 0x6ec19981f700ca 0x76c15082af0f32 0x29c25f84d70cae 0x11a4179845d0d0a)))) (q (q (q (w 0x1c7c33a82bf084a 0xfec30b84650cfa 0xf441758503083a 0x3c061882d00c2) (w 0x441d587c4814f 0xe4c224803d020a 0x1dc437e88450292 0x208a0ddc0bd0a4e)) (q (w 0x154c42782530542 0x60431a85fb0376 0x29c1a185dd02f2 0x5641fd82bf0c2e) (w 0x1c7c212841d0cea 0x13a4275867f0cde 0x119423482eb0cfa 0x1934338867908ba))) (q (q (w 0x1841e882dd0a06 0x1a14061800f105a 0x1bdc25c87ee814f 0x56442785530f32) (w 0xfec1708617084a 0x140c1b888190de6 0x76e129806107a2 0x1444056820b0445)) (q (w 0x112c0088531035e 0x15c429985350352 0x122c445853f0ada 0x15542ab85cf09fa) (w 0xfec30b87ab109e 0x19e4212841d02b2 0xb74251864d0ce2 0x19f412984dd096a))))) (q (q (q (q (w 0xccc01f86fd0a96 0x19d429b8799065e 0x1394275866f03b6 0x3c281806107a2) (w 0x1a14274867f0186 0x1840e2882d014e 0x227201fc82d001e 0x109420e815907f6)) (q (w 0x154c0e282530a06 0xf4405384e5007e 0x30c416850300c2 0x168201fc00f0d0a) (w 0x440d4803d020a 0x11242228149028a 0x1bcc1cf82bb016e 0x6ea056c4a306e2))) (q (q (w 0x127405686750a6e 0x149c37e85cf09fa 0x1eac42785530aaa 0x60430b86350bf6) (w 0x17740ac83fb02f2 0xd041a18425083a 0x19fc2a5867d007e 0x139425a825309d2)) (q (w 0x19c433c80a709ba 0xf4416e85030c9a 0x30c007882d00c2 0x140c1e3403f8d0a) (w 0x1841e8803f07da 0x3e061800f105a 0xfe19b82e30a8d 0x792030c37d0e45)))) (q (q (q (w 0x1c43d640a783e2 0xec43d040ad80ee 0x6be17584dc8187 0x1820ddc0490675) (w 0xbbc2cd4061870a 0x76e389840e838b 0x12b2105c0c90291 0xc643fb422386e2)) (q (w 0x1eb4183833a8543 0x12b2157c493015a 0xb1415742d9897a 0x124c0568355067a) (w 0xcec1a8858a855f 0xc0c24980ad055e 0x3c339882d0bba 0xcda007c6850fda))) (q (q (w 0xbf429640ad85fa 0x20a420942af8562 0xb4419f42df8942 0x7160e2845485f3) (w 0xcf217ec34110ed 0xb041ce430f858a 0x2ec42642c186e2 0x137c1c384c2866f)) (q (w 0xd56215859a86a3 0x10b21b1c0230319 0xd9e0ef82050382 0xde627483030d29) (w 0x19b21d5c2050cd9 0x13a434c43c780f2 0xfce273869887b7 0x13fc33687530405)))))) (q (q (q (q (q (w 0x11be0f084828817 0x122e275811d0d0d 0x22d224ec3c30741 0x1e42ef44b987ea) (w 0x97434b44d78cda 0x13f60ef828889ef 0xeaa28ec42b090d 0xeae01184d709fe)) (q (w 0x1caa245c48b0d31 0x1fec16783a106fa 0x14c608686508a5b 0x135c24583ab02ad) (w 0x122e27586868757 0x1944205866d03ba 0x22521d5c6990756 0xae2205c3b704ba))) (q (q (w 0xa2226bc4030802 0x12b229ac287044e 0x8121c3c38706fa 0x10ac1c3453780ea) (w 0x1516041833e8a7b 0x54a2aac3850fe5 0x1efa087c10f02e6 0x8c10245598ee2)) (q (w 0x158604588608abf 0x1dd22b5c3570845 0xae22b8c8590856 0x124429e85b505de) (w 0x12fc257458b8856 0x6dc0ff458f8426 0x165600f81fe8b27 0xd0c19783110941)))) (q (q (q (w 0x1bf42d885a90eb6 0xb3c03b833c8b37 0x16861b183a08b3f 0x1e0a2d6c227053d) (w 0xb841f583e906fe 0x12b411582168b63 0xdc425945b58966 0x12b411584b28b73)) (q (w 0x85c259422b86e2 0x7f22e7c3710456 0x7741bb45dd837a 0x19360f082028c6b) (w 0x81232bc1bf049d 0x63410346658936 0x3640aa466f831e 0x19e608d865c8ce7))) (q (q (w 0x11fa33ec4970f6d 0xcea053c487014e 0x54a2d8c33f0b62 0xb1c15c467f8236) (w 0x1c4e18184868def 0x138441d822d04d9 0x1c760fa848e8e33 0x1c7e00f802108b5)) (q (w 0xfa2396c2c70741 0xdce456837306fe 0x1cf21bfc00301c9 0x1d4e127824b01ae) (w 0xc6e240831b090d 0x3a3bac3490bc9 0xd2416f478383be 0x1e8624a800e85bf))))) (q (q (q (q (w 0xfa23d1c0c90721 0x14023d5c2ff07f2 0xfd420747ad8f42 0x1ede0e0820487eb) (w 0xcc23dfc0c91099 0x1c7414347c58692 0x195238ec31b0902 0x1fb63528007000a)) (q (w 0x5523f9c11d0511 0x72240ac0cb010a 0x206610181fd0932 0x140c7818d03fd) (w 0x11c3d94823800e 0xa1c3d9c20303fe 0x158a416c1d51053 0x20be3218005000e))) (q (q (w 0x15de25783810aed 0xb5a0edc1db0999 0x10ac22d44cd917e 0x21662158456909b) (w 0x7fa435c22d0505 0x5d4405486d8396 0x7543f182869017 0x1fc03c800890e3)) (q (w 0x894435487d810a 0x21fe0e581fc90d7 0xc2a440c431095d 0x55a442c3eb1086) (w 0x225606c8893810a 0x22660ee811d031e 0x1a2a44dc1bd04a1 0xc8c031489d857e)))) (q (q (q (w 0x1cc2458c095013a 0x77c2434731892a 0x1d9e1d88766916b 0x22f61cf88ab01bd) (w 0x20bc460c1b50a6d 0x20be0ea81dd031e 0x7fc03a806f0319 0x7f2417c82f0406)) (q (w 0xd6c15c48c580ea 0x742af48c986b2 0x232e08a83e88abf 0xac41b048cd8612) (w 0x190c402435f86be 0xe3c3bc832e86c3 0x233e02781208ef3 0x1c32468c11707cd))) (q (q (w 0x115a469c2ef05c6 0x12442b848d588ce 0x235e15b848e8ae3 0xcea46cc3030675) (w 0x192a46dc35700fa 0x181246ec63909d6 0x1b6246fc3af076a 0x183e46f860f0762)) (q (w 0x1b4436583b70c05 0xb9410f460f8c1e 0xec430546d1873a 0x1240ff48df8dae) (w 0x238e24a850091c3 0x812470c8e10409 0xb9427248e5839a 0x1fc3d848e7873a))))))) (q (q (q (q (q (q (w 0xa1c0ee873c91d3 0x126428048eb850a 0x23be1f683e691db 0x4f239dc73b0bb1) (w 0xfec3a5431d863a 0x2be057810091e3 0x19422aac3bf0aa9 0x10ec42048f38196)) (q (w 0x1e4624a87909083 0x23ca46dc49b11b5 0x124c05648f3819a 0x164e24c8592815b) (w 0x226a405c0cb1015 0xf14473489b81ba 0x17163d785c491cf 0x16f23d7c3b11145))) (q (q (w 0x10c41b345bd8562 0x1e5e249879686cf 0xd52205c16d0815 0x131425743558922) (w 0x7441b43818702 0x1e9e24c87a6906f 0x1302451c30311b5 0x16c2260c70d0856)) (q (w 0xafc37348db8606 0x14428448f58d92 0x23e602687b291ef 0x23ee22b88bf08d9) (w 0x79247ec4ab085d 0x23fe240847f00a2 0x632228c451095d 0x240e3a98901837a)))) (q (q (q (w 0x137a482c0d70cdd 0x1e439f4907846a 0x120418d848e8e7f 0x1336266845a9213) (w 0x242e00183070a11 0x243621484ab07d5 0x64a2bbc2150aed 0x243e21c8005000e)) (q (w 0x632488c20f0b4d 0x1f8419f4913800e 0x117c26547e18112 0xbe604482f8922b) (w 0x245e0ef84951051 0x144248cc3711155 0xfa2288c107020a 0xc24456491b822e))) (q (q (w 0x247e03a8206923b 0x1c5624187150909 0x85420a80230499 0x248e11884ae9243) (w 0xe7c1d182e30fed 0x7c00e824e924b 0xbac17484e4924f 0x85410784c29253)) (q (w 0xa2402387e28987 0x125424347e38506 0x1cc424a87dc9257 0x24be24a87b2925b) (w 0x24c60de89270409 0x23ba499c2f707d5 0xafc31e493586ca 0x151e1818546926f))))) (q (q (q (q (w 0x24e61308265121d 0x1fba2e4c5c910d1 0x17e249dc04d00a2 0x142b7493d81b2) (w 0x63a49fc6df000e 0x1432c4941800a 0x180a4a1c6c3000e 0x1a7a4a2c0c90176)) (q (w 0x251e2ff8639017a 0x25142fe80bd0d19 0x25160b185e88d1b 0xdc4421892507cd) (w 0xb9417786f29293 0xb8417486f29297 0x1cf418286d0929b 0x246437984b1089a))) (q (q (w 0xae415083890b86 0xf9c42187ef1296 0x32411f444d86e2 0x22ee27f88ba8da3) (w 0x1b6a4a7c207001d 0x23f4144495189d6 0x47c27f81e3090e 0x13a436d48fd915a)) (q (w 0x110447e89538dae 0x80a4aac9510d42 0x14433b895789fe 0x13f24aac9550096) (w 0x12d433149598f66 0x1fc4265823b088e 0x21a211dc7090a2a 0x255a223c57709aa)))) (q (q (q (w 0x1cc22cac4ff0b2a 0x198e1b888370fea 0x1a8433b81df0b29 0x1b6c27486d712a2) (w 0xa8a2cac9550cba 0x123a33bc25702c2 0x85425849518652 0x10c423d81e892ab)) (q (w 0x256e15f833292af 0x2362400c1a31001 0x6d410248d98926 0x1c6038833a92bb) (w 0x257e0a9810d0cb5 0x120448481f51051 0x258e27486d292c3 0x93a4b2c4eb0d3d))) (q (q (w 0x43a4b3c1c301a2 0x239447d496980f2 0x7743f1496b88ae 0x92c010873c8fc7) (w 0x23ec0e788e511c2 0x13fc3a681bf08b6 0x25b627586d28e9b 0x80c00f806f0cb5)) (q (w 0x25b434f81df03fe 0x1b3c2f3867509fe 0x25be03c815292db 0x19324b2c9650da5) (w 0x25ce27f89718fba 0x1ec24b6c96312d9 0x25d627f87b180de 0x1dee27f806f0ef5)))))) (q (q (q (q (q (w 0x23f24bbc71f0999 0xd0445748fd8612 0x25ee044820492f3 0x1382498c4ff1261) (w 0x6dc46a497d87aa 0x25fe24a842b11ab 0x23224c0c04d0241 0x260e21284210802)) (q (w 0x18844c2c63310b6 0x5940ae86cb0bce 0x180c4b686cd02b2 0x1d5444346cd82c2) (w 0xd3c2de49878ab6 0x26260d581fc8b7b 0x216a062c0c50a0d 0x12d43e4434f869e))) (q (q (w 0x149c13c81448f93 0x14a413a88109317 0x12541004275828a 0x8060e082009023) (w 0x20543a8881512bd 0xf34464475182de 0x3124afc4210846 0xf2c21240c18182)) (q (w 0x109420183ca818b 0x1a3431f44038846 0x1f7402685b0931b 0x157c39e47dd890e) (w 0x6fc32b824b11c2 0x133c1bd84368caf 0x8b4125437b8996 0xfec30a4437844e)))) (q (q (q (w 0x18561e584208997 0x1bc24afc18112bd 0xa8a4c7c6eb09d2 0x96430c499184b2) (w 0x150e2a1820c9327 0x16be14285af0511 0x600085230215 0x3a085c4e70c59)) (q (w 0xaa41ca452383aa 0x8140074995854a 0x266603281ab132f 0x6260c480a90a85) (w 0x1eda2a1c203001d 0x1ddc44747b78112 0x20c43047778192 0x26763d9800e9337))) (q (q (w 0x1ba24cfc861001d 0x18aa374c4e909ce 0x13b437649a18856 0x268e438800e89db) (w 0x77c14385ad0511 0x247e0ef891e934b 0xa224d3c46909c9 0x119c22c49a98f06)) (q (w 0x13b627686ee9357 0x13de3e884f70bf9 0xe3434680bf0bed 0x26be0d98204935b) (w 0xa0a4a0c0071281 0x9642ef45db8bb6 0xc2424149b18be2 0x26d60c6824a9367))))) (q (q (q (q (w 0x1c2a4dbc6ff109d 0x1962279c4f909e6 0x2c409c49b9823e 0x1cf44da43fd87fa) (w 0x1ed42478482936b 0x26ee26184e08f6b 0x112a4dec16b0bad 0x264c31749bf857e)) (q (w 0x1f5e3eb868a9327 0x159a4e0c0b10201 0x4e2003c007000a 0x24fa4e1c29d03e6) (w 0x1ab24e2c7ed09e2 0x1baa4e3c6a7122a 0x18e24e4c6ad09e2 0x3e24e5c64709e2))) (q (q (w 0x13ac35449cd8046 0x13c427486ae8d53 0x1a1c2788694939f 0x191c274864a93a3) (w 0x1fb4275866a93a7 0x13bc27586ee93ab 0x1abc27386aa8ddf 0x39c07e46ab8dde)) (q (w 0x5940b685f68ddf 0xede1db86ac93af 0x276628e81f110bd 0x1b4a1dbc3b70bfd) (w 0x17524edc6110762 0x1aa20b1c5d902c6 0x7440d46a9939e 0x13b637484ec93bb)))) (q (q (q (w 0xfa41f584ab096d 0x273c35486ec8dd3 0x27861c385c493bf 0x1ab44f1c4eb0de1) (w 0x279e21d845493cb 0xe660128399104d 0x1a4f4c18f090d 0x237c36740078c4e)) (q (w 0x17fc1d8869e91bf 0x19fe036867e93d7 0x24f20fbc1f712a1 0x10ec226493d819e) (w 0x1476248851c889b 0x276211bc2371359 0x140c4be49518922 0x130624884c092fb))) (q (q (w 0x151a485c4931215 0x83c2e445478926 0x195e24c86568b93 0x2612201c5030805) (w 0x10ac256498582f6 0x1f6e24987da935b 0x12e248fc495123d 0x35c0c744b982d6)) (q (w 0x24de49b864493b3 0x27b635382bf0d39 0x17cc4f7c4e90bdd 0x27ce27785e093e3) (w 0x182a4cac9950d65 0x1a824fac6cf076a 0x242a34fc69f075e 0x125424049f78106)))))))) (q (q (q (q (q (q (q (w 0x27e647189de8903 0x87a4fdc1d90405 0x27f61b887250ff2 0x215a3f6c9af0fd9) (w 0x1a7c35649ff8692 0x1a8427886d68d3f 0x280e037864c9403 0x262484c18f1211)) (q (w 0x7f2098c09d0262 0x17fa502c2890492 0x7ec3ff4a0782da 0x22042bb8381082a) (w 0x3c0fdc2150862 0x27e400747ff8a02 0x14143d684ec93f3 0x101c28287ff080e))) (q (q (w 0x282628289f88fff 0x21923ffc7ff080e 0x47c144486580f2 0x283610a8a0b83ba) (w 0xfa41b283ed08e9 0x124c053447587d6 0x12544b84a0f8606 0x284624d833e92e3)) (q (w 0x284e0b581650c25 0x1d0250ac1650ac5 0x1254501474180fe 0x285e24a82029407) (w 0x2186026804710c1 0xa220ddc0510375 0x140250cc1df0e7a 0x13ac4f64a1b91fa)))) (q (q (q (w 0x11c28449ed91ea 0x13ac3644a1d809e 0x28860b685d4943f 0x1992511c16b0acd) (w 0x2482332c1bd0112 0x22c33745778aee 0x20c4484a258936 0x193603f864c9123)) (q (w 0xd4a1b9c11f06e5 0xf922f6c3570bda 0xe0c07c4a278602 0x94406682709453) (w 0x65c0c6873d136a 0x47c1f440cd8336 0x218c1f44a2b8602 0x279c0e24a2d860a))) (q (q (w 0x279e513884a838b 0x26321b9c30506e5 0x59c2eb498d846e 0x24260cc8908944f) (w 0x23ea517c37f02ad 0xa3a518c18d032e 0x64c484428f8aba 0x1bca519c3091213)) (q (w 0xb841ce46f78dee 0x28d618b830a873b 0x120a412c1191049 0x10f423f41f783ee) (w 0x46c4064a378872 0x3fc11780b4901b 0x289c2ea4a3981f2 0x8400e83a0944f))))) (q (q (q (q (w 0x28f60ae85d69477 0x190251fc17f0bc1 0x58e0b18605128a 0x18124a2c1650dad) (w 0x5842fa4a4182c2 0x29160b885e09487 0x291e33b80bb0e01 0x290a510ca210bd1)) (q (w 0x6042124a4382ba 0xb2439b418186b6 0x188c0ae86408e6f 0x7fc0074a499426) (w 0x85c0c880ae9497 0x17dc0b38612815f 0x57431845f79486 0x84c0ea85a69487))) (q (q (w 0x14da526c287050a 0x37440d45378382 0x126429b4a4f8386 0x12640db89aa94a3) (w 0x235624c88d49357 0x20a2529c1dd031d 0x1e42414c2a30516 0x8ea18cc3250632)) (q (w 0x5e4212423b84b2 0x59431b479186b6 0x29043204a558d1e 0x10c4007464193ae) (w 0x1f4c02687329483 0x28f651e85d894af 0x18da44dc89b031d 0xe3a346c68d131a)))) (q (q (q (w 0x1db41ca45818b02 0x8400a82f48edb 0x263600f81c885eb 0xd3252cc865001d) (w 0x12640074a5b82e2 0x297e32b800e94bb 0x28160ee811f1409 0x51a3cfc79f0f89)) (q (w 0x12640ff4a618212 0xc0704a63837e 0x3a4051814481c3 0x3d404f40a38172) (w 0x1e4426b4a658272 0xd243ce47918842 0x299e1ee84b68f3b 0xba617482e31061))) (q (q (w 0x812534c3490825 0xe42218c8470862 0x24041274a6b8ee2 0xa7c09983e89203) (w 0xf8419c4a6d8fa6 0x16b40ce88188673 0x206612f824c87c3 0x23da0a5c76d0295)) (q (w 0x79c0f580030106 0x9ac134894083cf 0x23de249842c83d7 0x108a537c1510d19) (w 0x3a538c1791192 0x172c1984a738e62 0x291e0b08a468b97 0x1b4253ac1b3001d)))))) (q (q (q (q (q (w 0x57430f4a779332 0x29e6145829b0546 0x27253dc30307d5 0x209432d4a7d8056) (w 0x180c365863f1016 0x25940b3816b02ba 0x25944b486748cb7 0x18fa412c65b0c42)) (q (w 0x3a366c8250d9a 0x16c04f48258abe 0x29fe464809e92d3 0x180c31f8751001d) (w 0x1b34365816d02ca 0x179e2f3865b0c42 0x1634267849f0825 0x127e29485270e12))) (q (q (w 0x2540e9805b102d 0x133e46984c083a7 0x28ba301c22d120d 0x63a31fc1e90c9e) (w 0x23b4007465b85a2 0x80c4c681fe8d9b 0x6061e981808407 0x25b447189630d9d)) (q (w 0x125441446758cea 0x77c50b475183be 0xa6c14c8822902f 0x20a640284209047) (w 0x241e1d383ad0ad1 0x1f7e34b87df0d25 0xd0e1a383430ad1 0x1cc427e80230e79)))) (q (q (q (w 0x12c421987d4868f 0x19ce04286728ad3 0x1f1a147c28f0b31 0x28c074800d0442) (w 0xa82110c14901d6 0xb8e19d833d05c6 0x1f1e1f288cf07cd 0xa22110c2210545)) (q (w 0x21fe0ee887f008e 0xa8a467c3650e0d 0xd8c20a47018e02 0x13924c6c1dd12c7) (w 0x574315435186a2 0x28be12c86ac942f 0x10ce142843307cd 0xe4c1ca837506d1))) (q (q (w 0xaec3b6814486d3 0xf94508810306ca 0x840cb4a8187d2 0x2a0e41888d9145a) (w 0x1f72542c0670181 0xcc07e47dd8606 0xc0c24988ae950f 0x2a2e0be88209513)) (q (w 0x208239bc2b10e6d 0x4744b7482182e6 0x3ec17887f6951b 0x9c4cb40fb81ee) (w 0x3243b6820a85e3 0xfa43e683ea8fef 0x10bc49684ec8f9b 0x130a496c2150492))))) (q (q (q (q (w 0xe64271871511ae 0x23544d584670852 0x91410a819d125a 0x20e041804b03ba) (w 0x11ac15982ef1375 0x83e107821506a2 0x91410784ff11c1 0x91404186570492)) (q (w 0x83e24a88b48107 0x17521a8c4ff0409 0x139c30643998762 0x1852306c6110987) (w 0x140c26b863302fe 0x18ce10a84ec8c2b 0x249c319824914e5 0x20c122c2450e7a))) (q (q (w 0x18ce0078245140a 0x9240ee8083040d 0x17a2041c4ff048a 0x20c00742458eea) (w 0x195e24d800e8107 0x522240c1df0901 0x2984325471b8e36 0x1b9a3bac6af0c62)) (q (w 0x3a45ac6a709d6 0x1f044a048d7837e 0x2634007492d8396 0x28163be800e9377) (w 0xec4530c0bf0725 0x1445368152951f 0x27dc0f087a694db 0x126c04580db120a)))) (q (q (q (w 0x2a460018a1c920b 0x126c02687a71439 0x2a4e319824e943b 0x2a5601380251035) (w 0x116442484db08d9 0x111a424c4ff0e72 0x21243ed8921085a 0x854011801d067a)) (q (w 0x212654a892109fe 0x94454bc1bd001d 0x2772424c849042a 0xd9441e49dd803e) (w 0x8c43e089550206 0x136c3638271076a 0x111c216873908b2 0x206c05b84ff042a))) (q (q (w 0x29cc30081610d7e 0x34406e80d70c7a 0x27744908a951036 0x13f239cc849152e) (w 0x854223842d1372 0x281439c880f0e72 0xa22424c215048e 0x26ec539c215133a)) (q (w 0x854424824d09fe 0x1e263c486589093 0x3a4ddc3b50e15 0x7b44a1865910fe) (w 0x10543c4822d14e6 0x1ce427f82151092 0x135449c88688f13 0x1414087829e9093))))))) (q (q (q (q (q (q (w 0x111c21682cd01c2 0x10544248a57086e 0x11b422b82da81c3 0x38413180d5121e) (w 0x14419f86fb1092 0x13fc0f681e30092 0x38652b8437082a 0x3841448047129d)) (q (w 0x3a070c21509fe 0x211a166c4ff11f2 0xcfc284842d0736 0x172421f891285b7) (w 0xb6c0dc8453095e 0x7b40248051067e 0x384166881f10f6 0x38652b84ff042a))) (q (q (w 0x7b4496890f0f09 0x8b40e58215103e 0x243c3f1880e8373 0x11c19f844708a6) (w 0x72c11681b9009e 0x295c0708251049a 0x942070c4ff042a 0xb360708215031a)) (q (w 0x258a16dc18f0e65 0x3841668193088e 0x1f4a070c7390f12 0x85412682510372) (w 0x6f424d89b88373 0x85412881b9001e 0x2482166c0e10a02 0x154c53c89b904a6)))) (q (q (q (w 0x18f40ae81450a4e 0xa6c2d781030c3e 0x2dc32b81a3042a 0x68c14d85af023a) (w 0x11440e3443f842a 0x67c11a84371102 0x207c0248a6c838f 0x11460ee800e888f)) (q (w 0x47440f8447031d 0x10fc10a80d7038e 0x71e0708501059a 0x3a223c6570cb1) (w 0x3842808447141a 0x5844dd86c6888f 0x180435f84b504ca 0x126c44089430c7a))) (q (q (w 0x374129822d001e 0x71c223892101a2 0x140410a828b087e 0x7ea0e3c2cd01c2) (w 0x8c44a081fb84ca 0x75424d88810d86 0x1ccc0708501042a 0x71c52b82db1242)) (q (w 0x9c44ab892281c3 0x38400741c79002 0x99c2e38a8681c3 0xb36332800e84e3) (w 0x12821a8c07506a1 0x144c22e8907062a 0xe94129825509ca 0x10fe1d7840e862b))))) (q (q (q (q (w 0x92a223c3af0825 0x35c0ab44539526 0x3a250c11d010a 0x142606880031202) (w 0x23241ab836b1095 0x1dc39783388b93 0x1e5400742c5858a 0x18f6416800e8673)) (q (w 0x98412f81c70a01 0x13b43998a57033e 0x19964c6824c8cb3 0x35c32381610e0d) (w 0x293c3be896d13ea 0x2554216819306ca 0x1964375860b10d2 0x1994130825f0462))) (q (q (w 0x295c39985db0206 0x8c60d184ed0fa6 0x10dc43488d70859 0x8c62768231046a) (w 0x8d636789f50721 0x47c2b789dd0bb9 0x97e00784ed04fe 0x1dc44aa83650469)) (q (w 0xa8c3858553096a 0x1bac305816113ea 0x99413186471136 0x263449f89d904a6) (w 0x207c05b81d503ba 0xa2c007825f0372 0x10c212fc23109da 0x191c4ee8161119e)))) (q (q (q (w 0x276416d86cf13ea 0x206c44d86eb0c16 0x24fc0d9826504c6 0x295c11881d50cca) (w 0x97c3e981030e66 0xd8a118c00f09da 0x13b420a824d08a2 0x97c08f881e84bf)) (q (w 0x13b420a824d06c6 0x159c0ae870084bf 0x4743ae811f0ac6 0x98e081828b04e6) (w 0x18440ad87431089 0x13a44e986310da6 0xa2c12f82530462 0x37406880d7022e))) (q (q (w 0x1ccc40f810304c6 0x2dc12f825309da 0x19ac0fd895c82b7 0x148c4ee800303d2) (w 0x8140f441fb89da 0x67c0d18261038e 0x91c11884e903f6 0x2774001815b04be)) (q (w 0x56c52980d109da 0x29ac2a9415b801e 0x47c54b818c8347 0x13b40ad881b0372) (w 0x194c34d800082b7 0x9dc01e800d024a 0x52405180eb01d2 0x157428d85210546)))))) (q (q (q (q (q (w 0x58441e83910b12 0x13c42f7400d817a 0x56c4ef40a38bc2 0x2a3433f85b281d7) (w 0x57432585f3023a 0x740cb412582b2 0x56e1a681510092 0x16cc0cb85370859)) (q (w 0x13fc28180510702 0xfec4c281b99236 0x58436d86110be6 0x19ac0ad89d302ca) (w 0x45c14c829b0512 0x13b437181250c62 0x1d2a092c9df02b2 0x25141fd85ef0372))) (q (q (w 0xa2449f815b13a6 0x13b408b82990536 0x13a436f89df02b2 0x19fc2b7415b824a) (w 0x274c30585ef1016 0x56c315815d02ce 0x4960ac812509d2 0x56e2b784e90ebd)) (q (w 0x251427481650db5 0x71e24888588373 0x1eda0f4c49b0a89 0x1e944f341fb892e) (w 0x5d60ba8a8c8463 0x2872123c4930fb9 0x5c43c8425f808e 0x9fe15982c484c7)))) (q (q (q (w 0xc52162c4950e39 0x131c3ff42db8812 0xd8e15a8736862b 0x9c212fc00304bd) (w 0xad413f427181a2 0xb160ef82c484ff 0x10264ef81250509 0x45c52184e9142d)) (q (w 0x49442889d30812 0xb4c216412593be 0x2dc1b885b90746 0x13b444781450cea) (w 0xf2448c4409824a 0x3c52885ee882b 0x10de0448a808863 0xe5415f86c5001e))) (q (q (w 0x12cc1b283e307be 0x324218842d0dca 0x96437584150cea 0x149c2a685530546) (w 0x291c30584090a52 0x1bb43158695052e 0x40c09280eb09da 0x277c08f815b022e)) (q (w 0x23d421b86848863 0xd941f183df072a 0x494276842d0966 0x56c20485290a9a) (w 0x32408189df023e 0x3ac21884e90d32 0x3c52885f287c7 0x277c08f815b07c6))))) (q (q (q (w 0x19d41f1c43109d2 0x277c08f815b082a 0x294074443789da 0x150448c820d074a) (w 0xa4c1f181950cea 0x95c33b80bb047a 0x13b425184370c22 0x45c3188273024a)) (q (w 0x145428f86e10cd2 0x102429385530a52 0x3ac21884e90d32 0x40c4ef811f02b6) (w 0x12c41d287e8814b 0x6c2074c3711232 0xdec05583950886 0x15042dd853b041a))) (q (q (w 0x1b443bb81950a5e 0xa4c07486750192 0x29437882590546 0x1c2428a854d0aa6) (w 0x1b8420485290a4e 0x13a431886990cd2 0x13b425180eb0862 0x45c0818273024a)) (w 0x277c08f815b0016 0x2ae1ed8694814b 0x277c27684330961 0x1d3))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425615864559321056148537350),(2,1026919682631073927),(3,810742502202245148),(4,9664807046),(6,56218297630895480821243929),(7,174),(29,62871522074282909435568268),(31,71939572746743123132670154),(41,61057026490673648194666635),(48,129207180632271),(53,1855551769711738909),(56,8781587041621250285707),(65,9482747953010544369815),(81,15704998032),(82,128654807097375),(83,71939757254709658328088714),(85,15704965174),(86,1058460275534569670),(87,534846318737317434148089176200),(96,117570471175457090184601610),(97,12618009843415447429145),(98,77380439960829398596812960),(99,8296213655892576140887563882840074),(102,1116993323573264518),(112,133603213631566),(116,1117021364542652570),(117,15704973490),(120,55918722804413952234209420),(125,564567458592767445992035500180),(133,133051376967708),(135,1013412731167154318),(146,15704932385),(152,7674696801314141225096),(155,14832607381),(165,26297162157915291007500302),(173,15704604806),(175,1058449279075721355),(177,1008893188151312417),(186,842269348257276049),(192,1153045213155106961),(196,282270278373146871828672757766),(198,11208310918),(199,11476746374),(200,102266998014131),(201,15234842758),(203,11342528646),(204,11610964102),(205,12147835014),(209,1445703864736694294),(212,194621209395299),(215,9445854496201421496521),(220,128657893105695),(221,1071971074416402571),(226,9150657044280013168838),(227,1094503917638443174),(228,1035927981128999046),(233,310372747413263399130126649823824410951816),(237,36574286124867380446691360),(242,837765199746654346),(243,589330189346754624697291604139),(244,932356186829086859),(245,9187505471138766872729),(251,1071985917487825037),(253,127007485976711),(256,8781690606818346254471),(257,8781686107067345354920),(261,10551929453568162258958),(263,1058470170803527855),(267,102266796671155),(268,133053122248883),(271,8486475169637500305608),(272,29233222134314316329596796922178171858345584148490),(273,134156727894231),(277,133605831139509),(280,128657626120331),(282,846821716927538641056337379350),(283,711652309847171095),(285,127248408177052279909048358),(290,123159127916625),(291,1058471271925932171),(303,7896138809287613046923),(305,77379665184062552822489233),(311,136351858475181),(312,616563055863014316976903454855),(314,151046518514938761147261861910),(319,8154393236213809160327),(327,1589803107813163037),(328,1441220604195176480),(336,1026942225639629000),(342,6383294111765278867592),(343,8671005660219488985293),(350,1121529911972421813),(352,1094493471136932041),(354,1058470169796796570),(358,13893034119),(364,1121529913046376658),(365,4103685607047611548983508799520806158436065314),(367,3984965147614729855008),(369,71939498977782876071387278),(372,129207180583113),(376,130855239532679),(378,8560262142083443318919),(380,8781690624412680052871),(382,63169953139549035506647062),(391,8781587041621183152263),(393,118211594469399),(394,12281913441),(396,1058467422225785007),(397,1071985919098724522),(398,66498484158208914712928410),(411,16926990841650492131713038),(412,2097359),(417,15052993570294656000066),(418,1040450275608019079),(419,71031291772857638706069642),(421,12322888965331752706122),(422,87971601817742),(423,8412728726838752960665),(424,1157521322642907271),(425,1026944424327389391),(426,74962366992199753001402566),(431,123159329751184),(432,1013431425616298014),(433,118210990121095),(435,8375664078813198925959),(436,103375628089502813068115986),(441,1089988771460898955),(443,1089973926376063130),(444,932356735510749238),(447,963870386017198219),(448,1117026313418735794),(451,133605831155925),(453,121508115734677),(460,684626314707804247),(462,972895731106586825),(468,122408203798455938494070850),(469,141299459285046),(473,222109000089699),(475,9150422813660022513722),(483,819742553087795254),(485,1121521666642092236),(496,467996347579388811331085910150),(505,12214755382),(506,12987070831177165439005),(510,7859033637662647066764),(513,9187505493131415257245),(517,544988887400284185),(522,1121529912307687559),(532,16242262243),(534,15705358563),(535,16242229475),(538,8929070911221921120426),(543,12987052816778924843040),(547,12987052816778589241376),(550,133606300901530),(552,12550758539),(553,1121499123901980838),(561,113812004266123),(565,128108541313192),(566,136355079848104),(567,8781713157803979694219),(569,7674606722724322705543),(570,61056435924611024069853206),(571,125359158263965),(576,1062978719843836079),(581,102266796220470),(583,15906472108),(590,1013428126947156118),(591,10588976087196414443552),(592,842273747377578119),(603,1071985919098855626),(604,563003285641297949),(605,932357836364963985),(608,73450914556265487358607560),(609,133051108532248),(610,136355885252788),(612,29319845686869884500394006),(613,1153045213624901777),(614,71939609680763667063554182),(615,73450914556265487559999694),(619,1026944424931295389),(630,1982698),(633,4612231005115496464416),(635,136351656902713),(637,2941263),(638,1058448728716075162),(643,14351864145614343323654),(644,101167351931015),(645,213311967100962),(646,34458075469069042502090770),(647,14942159955973048975366),(648,123615100178952994481725446),(649,224856839192610),(650,3449143),(651,3481969),(652,2810167),(653,3547423),(654,1094503917571096746),(656,3547417),(657,12550774955),(658,3547421),(659,3383583),(662,71939498950755776856178823),(664,6715331001493094449206),(665,3252579),(666,102816485294234),(668,788217906391629963),(670,1094503917571219669),(671,55497419007051623021921723318199173186),(673,15973302414),(675,8671005660219488985288),(676,454634856505789179925252620882860688588866),(677,17181794535),(678,3449175),(679,3547447),(680,9262121027),(682,1026944424931434711),(684,1544801199621603384),(686,3547457),(687,130853628993671),(688,113811198918815),(689,86870680715294),(690,133050169081970),(691,85771169087516),(692,74962366879586669821313183),(693,9445746396615620690065),(695,128652122570858),(696,1094503917571113162),(697,1657393389329047629),(699,9150679559526753427591),(700,3579060201952221806617),(702,1121521666105204940),(704,31435871780660690543067206),(705,136348703965304),(707,71939646596776410226475208),(709,601709892008019875145216278732),(711,1121529913046163637),(713,127005338452137),(714,141302277398624),(715,3579060207452397428761),(717,1616849446132883526),(718,102266997989527),(719,8781618567368733237383),(720,972895730300936330),(721,589330491430595040619483480219),(722,3579064710502537543712),(723,1026919683100868776),(726,103915862720668),(727,842272098311438490),(728,8781677113613797769358),(729,8633918497494601515146),(730,1094498968359354550),(731,1950088878576836630),(732,133605831139506),(734,8781686130709462900941),(736,1121520017039089872),(737,133605831188693),(738,1117026313418997970),(739,1121521666105114777),(740,579424855459301745814595534993),(741,24181431311140196295327758),(742,16712057057),(743,1094498968694898870),(744,2810177),(745,23879015370781403396653070),(755,14362001441),(758,123709286916303),(763,86871888822305),(764,83572145831960),(769,1153058409375310005),(774,16241590296),(775,1117015867252736089),(778,9187505493130878361745),(793,1121499123834839191),(794,8929066404873044705419),(798,130854501703853),(799,4746613740603850056077746822660248),(800,123155906756641),(806,1071985915675795595),(807,1053937981860438159),(808,100064820248630),(810,102263843504186),(811,1958095),(813,1040445326732124298),(814,123154564431968),(817,8966176083945324929159),(819,1121529912979284173),(821,98967590600828),(823,1071952928112197766),(825,968370137890807943),(826,1753174),(828,1008893738108371040),(829,1837526927184322570),(830,1040445877024571527),(831,87971601719435),(833,125359158403281),(838,963870386419859479),(847,9150593984536695742522),(852,15704998013),(853,1982650),(870,2097383),(872,11437373169657520111647),(884,8966189605740329984154),(887,4381530368342877983098899113508998),(889,133605160050886),(890,1504255607157899334),(891,73450766964290252902662348),(892,1071970524325290126),(894,3383655),(895,2629919),(896,2213861508018545573910),(897,1117019166458323040),(898,1117015865104793657),(900,3449209),(902,1094503917638443206),(903,1026940026482163865),(904,13892706439),(905,1071985919098740906),(906,1090000867967975594),(907,1585320401054597151),(908,77380440032882043557167256),(909,1589788262728384526),(911,1071983720074961031),(912,3481959),(913,129207381934287),(914,129207717478605),(915,133605428486346),(916,1026940026280878283),(917,71939498959765728715653262),(918,1040450275608436886),(919,1026937277300465809),(920,1058448728514674830),(922,1058439931279917086),(925,123155906691105),(926,12013617286),(927,1013406134097330321),(928,7932924206644854997131),(930,8412710711340798976150),(931,15906472107),(932,914316493377355804),(934,9482743473603058524335),(935,968361891486449817),(936,11806974655902626807840),(937,828762947891486858),(938,3514721),(939,2892097),(940,3481935),(941,3514703),(942,86322065752122),(943,9262121084),(944,29319698112943136233275424),(945,1026944424931369167),(946,932356186829086879),(947,29319845718421472788291606),(948,3383607),(949,2213861520664204410902),(950,1292580927314640918),(951,26599578080260235488083990),(952,3383639),(953,3088727),(954,86445059002895917297958926),(955,26296202859679909463449626),(956,26599578134329822517215302),(957,1157521323112669323),(959,9150593984536427307062),(960,2892119),(961,15772115115),(963,16309330098),(965,102815008735374),(966,1071985916481233062),(967,842269348257251467),(969,932341340804694166),(971,129207784562892),(972,3383631),(973,1508759207657734176),(974,3579064710502268796942),(975,1292586424671485966),(976,1958123),(977,12617969311018801094687),(979,1040432130981970062),(980,10469482555),(981,129207717437594),(982,2097387),(983,3579060207452397232153),(984,1071959527396614283),(985,130853629149339),(986,8781708637161922207914),(988,770203506942501000),(989,716158662750707862),(990,65289669010057027776749704),(991,26296202859679909463449614),(992,102816753819802),(993,1071959527396843662),(994,1504255607157899278),(995,990907379225968796),(996,1693488165703065656),(997,1612380482732572742),(998,1008918480274292890),(999,11806758478171301412896),(1000,136349642858551),(1002,120960373448863),(1003,1117005969499996217),(1004,1071985919098314891),(1005,129206509420686),(1007,113648177664763678119362614),(1008,1071970524325077127),(1010,133605428469962),(1011,13892837519),(1013,267426484357418296469126529103),(1014,589315680502772166238040866874),(1015,133605092835482),(1016,3449191),(1017,102816283967647),(1018,118211594215559),(1019,26297162157928485549760526),(1020,1026944424662982860),(1021,968389382498336903),(1022,9445746396615687790749),(1023,16644497505),(1025,8781582535272575524999),(1026,125359426871496),(1027,828755251309903977),(1028,833265998702682264),(1029,87421443252359),(1030,129206710427787),(1032,1058442131109363854),(1033,120959836577951),(1034,788217906391621767),(1035,129205167054990),(1036,824258249557745814),(1038,1153058410180575337),(1039,1094477526070542490),(1040,9445746396615218028701),(1041,71939498833651193106202781),(1042,15973146759),(1043,977398780709625990),(1044,9445759910163886178464),(1045,133605160050838),(1047,71937986160098154065829918),(1048,129206576603334),(1049,14764630091),(1050,123709152272538),(1051,118211594018951),(1052,12986944727638752886809),(1053,1153058410180837545),(1055,141298653855886),(1056,128108541313191),(1057,14094540954),(1058,10551929440923711389721),(1061,1053963273178300620),(1062,8966189605742276296870),(1063,1441220603993653277),(1064,103366643826847),(1065,74962366992199753001500882),(1066,1544788004408262688),(1067,29319698144468883111936022),(1069,1026944424662892697),(1070,1292586425275514912),(1071,1094504467595583690),(1072,113811198795915),(1073,1071971074416271499),(1074,788217356233130129),(1075,222108060123170),(1077,102816753819818),(1078,1071958427885191337),(1079,1544765462205054998),(1080,8781492448434943377550),(1081,16926990841650492131721238),(1082,1612355193965133894),(1083,29319698112917294823981078),(1084,26599578080272879938953242),(1086,11745353871),(1088,1099011915781652655),(1089,968389381894381703),(1090,1053957775351300234),(1091,1585320401323024416),(1092,1585320401323098191),(1093,100957481266335730660638790),(1094,15906521293),(1095,10551929453568162258970),(1096,13892706443),(1097,788217356300238983),(1098,968370137823658119),(1099,3514711),(1100,968376735967305887),(1102,7600878270131204579382),(1103,1860039977720168518),(1104,1589788262728417302),(1105,1058469621383159953),(1106,11437373169657520209951),(1107,1589839391696879645),(1108,914318695958003851),(1109,118761685926023),(1110,115462278439051),(1111,1071971074416656519),(1112,51989713904173907562283144),(1113,1094492920508293259),(1114,15436562534),(1115,1062978719843999946),(1116,129207381745803),(1117,9482666909658936434823),(1118,7969961829223346978968),(1119,1071983720075436198),(1120,1071952929924194439),(1121,136355885252797),(1122,788223404419457159),(1123,107304489393265123504259142),(1124,1026944424327389329),(1125,120959836332171),(1126,129207381500043),(1128,120960373448861),(1129,1094503917571219657),(1130,1121523315976298665),(1131,15503646887),(1132,129206576603278),(1133,8781708650356396998798),(1134,12483543070),(1135,8634085150470546735193),(1136,130853629116555),(1137,17181794479),(1138,1071984816164249742),(1139,9445854480258100175032),(1140,1071959527396728971),(1141,846779546028163206),(1142,17181761711),(1143,14094123101),(1144,9445759910160127729818),(1145,716156463526002742),(1146,1035941172315086919),(1147,131407076417743),(1148,130853629026443),(1149,9150657044280012767398),(1150,1157554312287051915),(1151,71939794188743396533059756),(1152,828762948495392906),(1153,828762948495466634),(1154,8670902060383414247575),(1156,130857655419014),(1157,8671005660219421343883),(1158,1053967120931905690),(1160,8412557571359201657000),(1162,1693419988130259000),(1163,129205234262191),(1164,133605160050823),(1165,120959836577949),(1166,129206710657163),(1167,8670811983992216232071),(1168,1094477526137757831),(1170,8412710711340798935190),(1171,101167351849095),(1172,1153058407831904440),(1173,1058470170803429546),(1175,129204361707675),(1176,1157526271586328711),(1177,14094123083),(1178,10335526995),(1179,8486430102296889712670),(1181,133605092581515),(1182,968361341193633816),(1183,1053941280395296874),(1184,1026919682631098536),(1187,7896044219949998620695),(1188,1094500068206264470),(1189,133606300901577),(1190,133605092892873),(1191,130853293572238),(1192,1094503917571096749),(1193,15705309280),(1196,8781708627814462644394),(1197,12322888959833724805134),(1198,1071952929924169863),(1199,9445759910164154228881),(1200,8781708649255543365802),(1202,14362820694),(1203,1040432681274515591),(1204,7674768860558251925640),(1205,74962182506741865060286606),(1206,17248731222),(1207,788217906391629969),(1208,129207784300683),(1209,1157554312018518155),(1210,1157527920316653707),(1211,71939609680763667063554191),(1212,1071970524324749393),(1213,1071970522513064071),(1214,1121530462734844057),(1215,9187573052624927580329),(1216,837763549539565723),(1217,77379665184062552889598097),(1218,9445759910159926370449),(1219,1445708812874539040),(1220,96218677100583),(1221,15237276345301798739990),(1223,16644915320),(1224,1441218405239021600),(1225,1116992773615460380),(1226,188030850195478),(1227,15973269646),(1228,15972229135),(1229,113811198918795),(1230,15973302427),(1231,13892927630),(1232,8966158076141804273692),(1233,1071959527262470286),(1234,8670811983992618975386),(1235,9445854480807251869865),(1236,129205167079578),(1237,1121523314097250473),(1238,1099011915513651410),(1239,1071957328373555342),(1240,136351656837177),(1241,1071986469458231435),(1242,101167351808134),(1243,1292601816290426909),(1246,85771571437601),(1247,13208332681419566997542),(1248,65289853400915678606860424),(1249,544750745893543643508466991252),(1250,1053944579467083944),(1251,113648177664765879021682744),(1252,136355146842232),(1253,128655343992862),(1254,65288156192370657376403591),(1255,1523819),(1256,128655344189494),(1257,15704768542),(1258,102266662387880),(1259,86871619936289),(1260,824252750724522122),(1261,963853891463290969),(1262,1094477526070321287),(1263,1917114),(1264,1117026313419038930),(1265,16643981371),(1266,16644522104),(1268,8781708649256549695622),(1269,7896044216647773003834),(1270,1035941176475836487),(1271,15704653949),(1272,1917072),(1273,12483428467),(1275,8671005660219421614219),(1276,2097338),(1277,1071985915675910286),(1278,601709891971126391395910795464),(1279,29319698144468333356122134),(1280,128657894359136),(1281,129204361502859),(1282,127005875388566),(1283,837753100084658209),(1284,16644833466),(1285,102816284008587),(1287,8670987641971212140682),(1288,932356186829086862),(1289,86871888371745),(1290,711644616420237345),(1292,8670811983991410868358),(1293,1071985919367012491),(1295,13825065019),(1296,123155504037921),(1297,702637417165496353),(1298,932341340804563078),(1299,85772108693537),(1300,65289853522512868277403784),(1301,120960037904523),(1302,1071977671553573003),(1303,1116994966062047287),(1304,9150657044280012521606),(1305,130857655951494),(1306,1053957225595887754),(1307,130857656164554),(1308,65289816399338940839149704),(1309,118761685377159),(1310,86871888756769),(1311,1013412181545558074),(1312,1958115),(1314,837758052048543802),(1315,270246216292581401),(1316,123155906789409),(1317,15973302438),(1318,73450656103665879947215002),(1320,127005338247303),(1321,102816082649222),(1322,1008906382692761633),(1324,87421443293329),(1325,87421711687822),(1326,1958119),(1327,15503655095),(1328,12617969311017995788313),(1329,127005875364010),(1330,4462667441650463633521819805425804),(1331,1071985919098855635),(1332,1585320401054588960),(1335,64684246684886104099962903),(1336,77379665184064755402530961),(1338,12282306727),(1339,93700532062156804384350223),(1341,129206710821018),(1342,7674566194725924225159),(1343,68917073707718123921178760),(1344,4462642681036842531225753176236054),(1345,8781708645958418030761),(1346,963141229284181177200663519247),(1347,65289410679054060817121415),(1348,129206576603271),(1349,9445746396615218012313),(1351,12618009843414642122777),(1352,8781686124661678760075)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x624091821b0b5d 0x2a401e80130002 0x154c293888f0416 0xa1414582a30ed6) (w 0x1af4064827304b2 0x4e06483950cd2 0x16242ae82590f9d 0x1bc407483650026)) (q (w 0x13b425189df014a 0x4e09280eb0156 0x1b24074c2f70de9 0x126424d847511ea) (w 0x62412089990d0a 0x9cc27684a304aa 0x82c01e86bd0192 0x2ac0528125111e))) (q (q (w 0x23c20cac9df01d6 0x25f425f85af02fa 0x277c0ca86db0a06 0x13b400986e3014a) (w 0x95c308419584a6 0xe442c28759032a 0x3ac05584e90192 0x74c09841958a9e)) (q (w 0x19ac2f981d102f6 0x220427284bf0b5e 0x6ac4cc868509fe 0x276c12a81890482) (w 0x3241c682730946 0xf403286e30d7a 0xa140f6888f0416 0x6c61d282530512)))) (q (q (q (w 0x20141f483170839 0x12fc33584690572 0x1b6c28184e509c2 0x153c0ca83a50362) (w 0x13a400986e3024a 0x7b4276836f06ca 0x2ac0528289050a 0x65612989df01d6)) (q (w 0x23d417d8a810d09 0x11a423382b908ee 0x257433741b18dc6 0x139427f868503ba) (w 0x7b433585af0362 0x265a0d8c289050a 0x10b422781d389fe 0x12fc2c784e109c6))) (q (q (w 0x1e8c1ca83a50362 0x32412981950b12 0x82c03284e90026 0x13b41b78365024a) (w 0x277c07580ab014a 0xa1414581250546 0x82a0cac9df014a 0x2a42938001007a)) (q (w 0x324151876b0aa6 0x3fc2af80e68003 0x1a142f9817b006a 0x13fc25f866b0b5e) (w 0x276c0f584e509c6 0x4c371838d0282 0xa140f683a509da 0x277c07580a50512))))) (q (q (q (q (w 0x291c0918000806b 0x94c0f586110b5e 0x1b6c281860309ca 0x1af41398125006a) (w 0xe9400986690dc6 0xa2414281ed0516 0x277c07580ab014a 0x16cc528815a8003)) (q (w 0x294144845113be 0x6c62f9803593be 0x652106c2c31355 0x23920cac55d0a36) (w 0x23d4000849b0112 0x6542c483950f46 0x3c0ee815b0016 0x12cc2c783650cd6))) (q (q (w 0x1bb406481b1085a 0xa140f684ed0026 0x3ac05580a50512 0x149c447400193be) (w 0x1dac2a981890027 0x1bac3158259109e 0x128c10d858f0532 0x1ae4064827309da)) (q (w 0x17ba0cac28b09d2 0xd600084e9006a 0x163415182db0821 0x16143b8855d0a2e) (w 0xafc1ca88570b12 0x23241c086c50dae 0x4c427f849b0682 0x67c2d7802d12ba)))) (q (q (q (w 0x1b7c07580ab024a 0xa2c35c86dd0cc2 0x1d41b78365050a 0x77427684b302b6) (w 0x26da098c9df0512 0x41c375888f04b2 0xa640ca858f0c56 0x56c0058131127e)) (q (w 0x17bc01a842d0dca 0x13a4064812509da 0x77414281ed0002 0x3ac05580a50512) (w 0x2572000c00f13be 0x1b5a005c49b0112 0x1fe437587d103b6 0x1bdc1d2870f0afa))) (q (q (w 0x210c1f383ed0712 0x1e1c0558125014a 0x12c425a85b9085a 0x3ac000867506e2) (w 0x76c36d403589da 0x15f43fc86f10fa2 0xe2437b83a50e1e 0x29442183e707da)) (q (w 0x10b43c380ab024a 0xdc425884b50b72 0x13b407580010cea 0x16ca000c03509d2) (w 0xa2427688991276 0x277c00089d3023a 0x95c0d182a2806b 0x224a052c611017e)))))) (q (q (q (q (q (w 0x7740ad81318196 0x3c0cac9df023a 0x44e9811d0512 0x8344a041a393be) (w 0x22141c4842d0572 0x12cc2588843057a 0x77427687870faa 0x7b407581a30c7e)) (q (w 0x474144803510a2 0x6c64ef800113a6 0x12e2106c9db0149 0x182c31588df04ae) (w 0xa644a9820d09d2 0x23b44d58503000a 0x940f6828b085a 0x277c08e808502ae))) (q (q (w 0x5c44f7421b93a6 0x254c0a985af041a 0x2143c3821b0b1e 0xd940ee84ed02b6) (w 0x2ac14586750362 0x3ac0d1863f024a 0xd4144885103da 0x277c00089d3023a)) (q (w 0x83408785ae841b 0x56c042821b0b1e 0x18fc0ee81b106ca 0x49427687870346) (w 0xa2442881ed0156 0x277c00089d3023a 0x43e07580350cea 0x184405283b50de1)))) (q (q (q (w 0xa8c2e88234814b 0x13a430586eb017e 0x13b2052c7d1014a 0x274c4ef88510ad2) (w 0x2920d1c10f0002 0x4942d980a5832a 0xa2c08e82890156 0x277c00089d310a2)) (q (w 0x43c07580350cea 0x54a0cac1a306ca 0x774024863f02ee 0x21440f680eb032a) (w 0x44e9811d0512 0x11d2024c03513be 0x193c0288157016e 0x21440f681250b66))) (q (q (w 0x44e9811d0512 0x43c4c783af13be 0x1244a980350cea 0x43c0d18365014a) (w 0xa2414580350cea 0x44e9811d10a2 0x49407589df0156 0xd608887ba8003)) (q (w 0x1a6a024c815001d 0x32052c6b909e2 0x4a405a400d876a 0x43e3cf814881d7) (w 0x10fa092c1fb001d 0x440c441958eae 0x1b444528293007a 0x153c151820b111e))))) (q (q (q (q (w 0x3a008c55d0a36 0x1144144418991d2 0x4a609480fc8347 0x1a820d8c25b03b5) (w 0x159a0f6c6db09d6 0x11120fdc75f07ea 0x1d82106c6fd13da 0x281c350421b8762)) (q (w 0x4ee4e1813a846b 0xa4e2ff825d0d59 0xaf603287c3001d 0x3a0ecc1d9001d) (w 0x73c47d42c38b26 0xbee274860a85b7 0x80c007437b8c22 0x3c0ea82068407))) (q (q (w 0x28bc34341d580ca 0xf8e436800e87b7 0x3a204c85d028d 0xa5c357443191c2) (w 0xe3a14bc7a90c36 0x9643b54433857e 0xd4c3b187e4886f 0x57a21fc8310606)) (q (w 0x124c18381e30f6a 0x90428c839482bf 0x1a4c06486448887 0x11a605f8766889f) (w 0x160223ac48b0d31 0x1822245c8b513da 0x10cc1c88693017e 0x131e1b88924896b)))) (q (q (q (w 0x12b228cc9bd0bd1 0x3fc537451f94ce 0x5c4346452f816e 0x4bc20880fd048a) (w 0x2dc126852f02b2 0xd941ef84ab072a 0x13ac4f5412f87da 0x103c122817b0c22)) (q (w 0x25940ac84111072 0x184427585fe82e3 0x14de0b688388a5f 0x2be29b80af0a5d) (w 0x4b40688a330dd1 0x14ba096c10101fe 0x5c4057812d0a6e 0x163444b812f0962))) (q (q (w 0x109c222820d0b52 0x140c2ca84050a3e 0xac41f684e109fe 0xbcc177845d0566) (w 0xbac41889ed116a 0x252c4b282e513be 0x1d4a057c4650d56 0x13ac351412d901a)) (q (w 0x13443d6412f8dc2 0x22d2057c9df015e 0x277c213842b088a 0x8360b6852e82e3) (w 0x27b44b283c50de5 0x277c35582bb0e1a 0xbce18488b285df 0x2422222ca1f0d39))))))) (q (q (q (q (q (q (w 0x138601a80cb0cfe 0x8340b288dd0be6 0x1e642c6841102b2 0x13fc4ef83490666) (w 0x13842f0451f83da 0x56411a816511ba 0xccc3cc858d0822 0x277c28f84eb0692)) (q (w 0x237211ac1ed09fe 0x13860ac8165069a 0x12dc21389990895 0x1e6437e86f505ee) (w 0xfb427088870b1a 0x28ca28fc06513be 0x22d438685710596 0x7b420282350a3e))) (q (q (w 0x1aac27284ff0a06 0xacc15889df07da 0xb2e22280af05de 0x7b44b2834908d1) (w 0xf5c1e883c50a5e 0x2bc17783ed0596 0x19419a42cb888a 0x4441f5815705ee)) (q (w 0x2dc05e836511ba 0x1e643b88393071e 0x222429789650b1a 0x2f61d283d7078a) (w 0x15c445d83091369 0x8d428f88b50856 0x101405e84e509fe 0x277c1f686ab03da)))) (q (q (q (w 0x2bc17782b30562 0x2f61658475088a 0x8d61e5850309c9 0x1cec54382370991) (w 0x9fc00e834108ea 0x237448488af124e 0x40c1c58111022a 0x12944b284bf14f6)) (q (w 0x1e5c16086f909c6 0x2f4181849305d2 0x2bc11a81ed080a 0x1aac15882b3056a) (w 0x120a057c9df07da 0x85c247812d1302 0x11ac420819f033a 0xdbc1c484e30962))) (q (q (w 0x11dc21582b90f9a 0x124c18184b70872 0x22bc0dd818e817b 0x2f4192831f0906) (w 0x242205ec4930606 0xfc45787ef10c6 0x10e421580bd0d06 0x1aac1818493096e)) (q (w 0xe3a01fc0af13be 0x277a05ec40d0f02 0x874285412d8f42 0x1a409380a10a0e) (w 0x1dd4084814500ce 0x19a435e812f11ba 0x2422050c4eb0c62 0x240c23a41279016))))) (q (q (q (q (w 0x49e093852f04ae 0x149450182a30142 0x16642f9855d0a36 0x5ac14b800f110e) (w 0x1b8c23b8631025a 0x2bc4ef83ed09d6 0x28601f844503da 0x3c2f08a03024d)) (q (w 0x277c3d689df09fe 0x157430d86af109e 0x522093c8870b32 0x414060850f00d2) (w 0x2a140a34107820e 0x219c28581070992 0x24c4484410784aa 0x1784501810708ea))) (q (q (w 0x13fc14b82a3001e 0x146c09388dd13f2 0x277c44385990aba 0x11140f68349025e) (w 0x5ac30d869b0ca6 0x28435284770c36 0x2bc1f681ed007e 0x1b241a08546807f)) (q (w 0x156c3aa88870822 0x24940b582970546 0xe244d684b10b3a 0xfb4355840506de) (w 0x7b423b863113be 0x1b8c402803f04a6 0x120c49d89088143 0x217c2498547115e)))) (q (q (q (w 0x94c1478886820f 0xc7c083844502d6 0xfc05082ff064a 0x11dc402863103da) (w 0x1b8c4ef83ed0d56 0x3b401a40a189d6 0x4444b7800e820f 0x5640b288dd0be6)) (q (w 0x51c46e412783da 0x14ba0ddc06500f2 0x143c23a80b904ce 0x132403380690182) (w 0x296c46e4067828e 0x142c2f981bb00ce 0x3c13b828d10ce 0x19a435e812f0546))) (q (q (w 0x15741a4825309d6 0x49c44385990a36 0xfb420281ed09d6 0x28405782b30562) (w 0x1bcc4b24067888a 0x1eb2034c2bb13da 0x19e4ef80670a06 0x13ac007807d0be5)) (q (w 0x19c18184930df2 0x2422033c9df0142 0x277c2498081010e 0x25941e280688143) (w 0x16343cc895b0666 0x2842228349110e 0x2be22086ab00ca 0x227a05cca450699)))))) (q (q (q (q (q (w 0x15c42c682ef05ee 0x111445a888708ca 0x11dc05c80a1015e 0x277c1f686ab07fe) (w 0x2be0f680670d4a 0x1abc22288a7110d 0x1042050c0a10173 0xfb446c8341114e)) (q (w 0x7b403386af13be 0x28405c803f04a6 0x19c1f680af0c36 0x28601f825303da) (w 0x32c32a806d0559 0x275401b810701f2 0xf5c13582690bc2 0x5ac30d8477041a))) (q (q (w 0x19c35280a102b2 0x20e2050c03f03da 0x2be4b289470e36 0x11143ae8933021d) (w 0x1aac1b882c11156 0xdc449280b7078a 0x5941f686ab015e 0xffc0f680a111ba)) (q (w 0x14bc03386a508ee 0xbcc4558654815f 0x277c35583c506e2 0x2e603386a508ee) (w 0x1484422803d0441 0x20e42cc855d0a36 0x2e44b2894713d6 0x194c097852f015e)))) (q (q (q (w 0x23740b282530d36 0xfb401f80a103da 0x2a4286403d80ce 0x153c151823d052a) (w 0xd0446c40a98aba 0x2be44384110d3a 0x166428d80a90289 0x2e44b280c9015e)) (q (w 0x277c35584a300ca 0x94c3578653025e 0x2840f688dd02ca 0x99c23a806707da) (w 0x131a054c03f007a 0x82c0a48965016e 0x1a7403e85e08173 0x163444380af001e))) (q (q (w 0x11d405480b90a4e 0x1aac1ff803d04ce 0x59435289df07da 0x7b401f80a111ba) (w 0x1ac357403d80ce 0x28446e816504a6 0xf430d81ed007e 0xbfc3f7406b80ce)) (q (w 0x40c10580b912ca 0x99c4a3407d828e 0x2dc03e894908ea 0x1aac0a381490206) (w 0x23740b286a513be 0x19c0f6803f0142 0x2ba035c06b0a4e 0x186c0358065114e))))) (q (q (q (q (w 0x28446e8165007a 0xfb40f6803f04a6 0xf603386af13be 0xf401fc50313f1) (w 0x6840d289d4807b 0x5940f64067834e 0xaec3ed89ec80d7 0x1942c68771071e)) (q (w 0x1f64ef84090826 0xcac02f80570241 0x504035807d0682 0x1234355895103da) (w 0xfa408183e506ca 0x15e4ef82ff007a 0xabc195805d0489 0x17624682ff0682))) (q (q (w 0xaec4f684931005 0x564024405f93be 0xe3c3b8858d0826 0x46c0cc805d00be) (w 0xfa41b2805711ba 0x25941d2803d07ca 0x25441ea81ed0792 0x19c2e382ff0d56)) (q (w 0x13ac2f0404993be 0xd2403e40578be6 0x46c22288dd1426 0xd944b288cd13ee) (w 0xf41f4810307ca 0x277c355897f05fe 0x201c245405d93aa 0x222c2b685330352)))) (q (q (q (w 0x27b421985850eb2 0x6d445a89cf088a 0x201c0b8405f8062 0xaec1c785850e42) (w 0x2241908a1108fe 0xc34251805f1506 0xbfc1f2836504d6 0x1aac4bf8495007a)) (q (w 0x17e01881b513be 0xd0454183490889 0x125402e819700be 0x277c4ea81ed12ca) (w 0x2074245405d807a 0x13fc2498427094a 0x217c1b28483090a 0x3a02fc6ab13be))) (q (q (w 0xf241d2804900ba 0x12603385c707aa 0xd7c405871711b9 0x111421987710b1a) (w 0x1f8445a834103da 0xf41f283650326 0x78423f86ab10be 0xc8400784950906)) (q (w 0x18c202ec9df05fe 0x14fc1f883ef09c2 0x14cc0d4848b08c2 0x222c15380650ada) (w 0xd2c53480bd12b6 0x1dc43ac858d0692 0x22d44f684330b0a 0xc3409789cf0946)))))))) (q (q (q (q (q (q (q (w 0xbfc1f283650d56 0x1ae222803d13be 0x130403ec4d90f59 0xf540f683d700d6) (w 0xe941e489650d56 0x1ae4ef80670b8e 0x124c4578a2d0335 0xbfc024805d00d6)) (q (w 0xf241ea85c712ca 0xe9403389df007a 0x1761068a688093 0x1ae1a588330865) (w 0x1dc403584cf1169 0x1114534858d0f32 0xe944ef803d0d56 0x7b410684d9071a))) (q (q (w 0xf62050c0490a06 0x140c05082e900c2 0x1eb41c6804913be 0xbfc2be404993be) (w 0x1aac02489650e4e 0x12603389df007a 0xc2439e81930965 0x28639383711156)) (q (w 0x8c00e847d129d 0x277c23c83090326 0xcc07580fe8153 0x2a3c2978a870067) (w 0x11d41a585750a9a 0x140c26a824d03da 0xbdc05089650a02 0x11e401e83e7088a)))) (q (q (q (w 0x1a445a83090326 0x12fc02483030856 0x1aac25884bd0572 0x2a403389df05fe) (w 0x14bc106821a8153 0x7b41338349015f 0x137427185030322 0xf402480a112ca)) (q (w 0xc0c22282f70d56 0x1bd40f640b993be 0xc0c22282f70a06 0x1d6c28080bd93be) (w 0x2e422e81710b52 0x11e403480a9094e 0xc0c02486ab0856 0xd240f640a993be))) (q (q (w 0xf41978341083a 0xc0c22282f70092 0xbdc05740c193be 0x7b44ef8303088a) (w 0x3441338032815f 0xd24057403384e2 0x2844b280af83da 0x1114355803d0092)) (q (w 0x2372068c9df0606 0x90c4228029029a 0xb8449481590b3a 0x34420e842105da) (w 0x2594060857b0a36 0xf44ef80490142 0x30629781030d56 0x25944f6846505dd))))) (q (q (q (q (w 0xf44ef80490142 0x140c05740d18d56 0xcc06880c1015f 0x16d415c84bf0e7a) (w 0x2a416c84ad0966 0x124050896500ce 0x111418482ff0d56 0xf41f389df0606)) (q (w 0x2a646480568067 0x2844b280af13f1 0x344222803d0092 0x1aac019836f0572) (w 0x277c181806705fe 0x3064058056815f 0x12a4224845d0171 0x93c12688b50356))) (q (q (w 0x32423a826712ce 0xe5405b80c111ba 0x24242ba854d0fe2 0x2844b284ff017a) (w 0xd94184803d0092 0xcc1b782b901a2 0xc0c03382ff0d56 0x277c3d680af13be)) (q (w 0x12240f2805e8067 0x22d43f5819d039e 0x283c248844508d6 0x12405089650b46) (w 0xd9422e8033007a 0x1aac1b782b913be 0x174222405f80ce 0x5c402b805f0976)))) (q (q (q (w 0x1dc408d87210b1a 0xe3c15c88dd0b0a 0x40c1b2836f0af2 0xcc03383e907ca) (w 0x2844b281ed0762 0x1aac01e89df0092 0x231a02ec45d0a5e 0x16140d483110eb2)) (q (w 0xe3c24587eb0ef2 0x11141a483e506ca 0xb9417588b51062 0x128c22e805d08ca) (w 0x7b41d88033139e 0x277c02480a112ca 0x17629786ab007a 0x186c02fc4eb0c61))) (q (q (w 0x2e65348444815f 0xd0405c82f511b1 0x2bc0b4841303f6 0x1dc4088811b0b1a) (w 0xd942bc838f11ba 0xcc1f483e50206 0x12405089650762 0x2e6355803d13be)) (q (w 0x2bc1c7816910a9 0xfa41f2811106ca 0x2f61d887af11ba 0x28b4457818f0a39) (w 0xd2422284930a8e 0x17405c80bd0682 0x124050896503da 0xcc355803d13be)))))) (q (q (q (q (q (w 0xdbc054405d8a5e 0x174281841d07ca 0x1aac01e804900ce 0x7040c7405d8066) (w 0x15c43ec85a308b6 0x2a6248842b0a3a 0x21c0b1840911b9 0x24241a0872f00ca)) (q (w 0x124c5488831067e 0x40c1b780a900d2 0xcc03383e907ca 0xfc0f683b10576) (w 0x124050896500ba 0x14bc355803d13be 0x1763978056807f 0xdbc05480691062))) (q (q (w 0x19c15d83e907ca 0x1aac01e89df0092 0x17445740698066 0x124c54880671212) (w 0xdbc4ef80490142 0xcc01e83e907ca 0x66c4ea405d8d56 0x2a4123865a8173)) (q (w 0x1aac02e842b0a3a 0xcc1f4806713be 0x8a4257405d807a 0x9407e89d5097e) (w 0x63c0f588d50036 0x147405487d9014e 0x1aac248842b12a2 0xfc024806713be)))) (q (q (q (w 0x2a601e803307d2 0xac43a387a108fd 0x277c02480a105aa 0x174355803d0066) (w 0x12fc27140bd8152 0x12435589d508d6 0x32c04280288183 0x19404c805681a3)) (q (w 0x2dc09480fe81d7 0x237409080eb0296 0x3040da803101a2 0x7ac15883210652) (w 0x11fc05381f10e8e 0x259403380bd025a 0x1aac4ef80490142 0xfa40818069007e))) (q (q (w 0xf401983e506ca 0x13ec19940318152 0x23941a4817100ca 0x25f427181ed08ba) (w 0x1aac0ce826b03ca 0x11ec034803f0092 0xa9c37a40bd93be 0x166c1d3875b0a7e)) (q (w 0x5c424582dd0b52 0x7b422e846b0692 0x4bc4e7897d09c6 0x277c02480a112ca) (w 0x11141b28069007e 0x129421380a900ba 0x1aac01e803307ca 0x1a40ec81ea80d3))))) (q (q (q (q (w 0x19c01884a5017a 0xf9401f86ab13be 0x174222803d0066 0x176497800e8063) (w 0xf401983e913be 0x2f6495800e80cf 0x2e2018c03100cd 0xc601881970332)) (q (w 0x277a033c4ff090d 0xfa4018804d017a 0x3a05cc033007a 0x1a413381c91022) (w 0x2a401f89df0172 0xc4023804d0006 0x1a6019803d07d2 0x7340e8824b0ddd))) (q (q (w 0x9ac25284ab09c6 0x1a40cf80b5017a 0xc466811b009a 0xfa41f2836f0062) (w 0xf44ef80490142 0xc601f80330d56 0xe3c3d1889d089d 0x165436a40338722)) (q (w 0xe3c0198936807b 0x29a43c084328067 0x12647189d2807f 0x12602484ff105d) (w 0x122026c11711e1 0x1852034c5f70532 0x274a054c40306b6 0x1a603480b9922e)))) (q (q (q (w 0x190c4af818106c1 0x274c39a8958817b 0x89c05e84ff04e6 0x2e40348a490092) (w 0x60440284228093 0x126024800e80d3 0x189a05cc481001d 0x3e205ec64302ba)) (q (w 0x51a060c0ff045e 0x32421b40d1857a 0x3f612e85f481d7 0x41e27682130001) (w 0x22fa093c49311b5 0x10ac16388d30b42 0x5ac30241298922 0x59c311412d8bea))) (q (q (w 0xae2097c12d02da 0x1ff2030c06105d2 0x1244426414b89ae 0x58e1b88836829b) (w 0x7a20b4c1811009 0x13640e24171860e 0x234c15c419188aa 0xac4e641978a7a)) (q (w 0x1cc065814e833f 0x2cc119813c80e7 0x25ec007413d80aa 0x6d619680e08353) (w 0x7d4192815f0b59 0x47c38a82870512 0x57e18188b903c6 0x1e0c0ddc193090d))))))) (q (q (q (q (q (q (w 0x13b4249830302be 0x63a0afc2cd036a 0x124c38941b5859a 0x64c32a84f10ade) (w 0x57c16681b5038b 0x7263d3800e836b 0x3a0e6c15f0d55 0xc1439383e904be)) (q (w 0x7660af89de839f 0xcec48583df0e89 0x91c2158891024e 0xc140e781d90926) (w 0x27120e6c1cd036a 0x6840d2843d116e 0xc140e681a70872 0x11ba0e6c1b502be))) (q (q (w 0x7120f2c493060e 0x27dc00741c5831e 0x124c51b82470856 0x13240f641e98606) (w 0x40c43183410ec6 0x1fbc17988dd0bee 0xfb40f480db01aa 0x73405b815f039e)) (q (w 0x6d41818493146e 0x57e0ec815f0d56 0x6d61ab807714f9 0x20a20e6c4ff0a85) (w 0x13a431541818302 0xa2c31e8296839f 0x175a0ecc4ff0546 0x6cc48089110ef6)))) (q (q (q (w 0x114c3138633001e 0x159c08f81a30367 0x114c0d9824d0046 0x1bc00741a3815e) (w 0x1e603c800e8367 0x42e31883710215 0xd242eb859f0c3d 0x9c0e941e98682)) (q (w 0x7d6274874883e3 0x29240b6880b0259 0x3c0e0835083f7 0x1522106c5670bae) (w 0x1634197841109d2 0xe542c287710eb2 0x184c1d683a70192 0x18940fd880b007e))) (q (q (w 0xd942b386310c3a 0xd2415f85970bea 0x140c31181a30c32 0xfe2eb810b0c42) (w 0x1dc085c1f5067d 0x18a401f861f0bae 0x159c31884ff041a 0x83601081f0807f)) (q (w 0x146201fc567007e 0x21c30941fb83f6 0x18a44ad820b0c3e 0x7c41b84590c42) (w 0x74a043c4ff00ca 0x95c05f823f0356 0xf3c1dd85f50c42 0x101210bc1a30c32))))) (q (q (q (q (w 0x1ac10dc00f0632 0x19d4331800e80d7 0x18ac4d6862900d6 0x187c27384e90c5a) (w 0x1dc404382170e56 0x163428d854f0f32 0x136426984130b32 0x18c427f8627074a)) (q (w 0x68c02f861b0c32 0x140c311856703f6 0x86c1f2406b807e 0x140c311834b05ee) (w 0x21e31884e90c56 0x18a438684d11359 0x13a4316862b010e 0x184a043c63109ce))) (q (q (w 0x23bc3ea8103111e 0x21040e9421787da 0xacc25e84e3135a 0x13a431584e70c5a) (w 0x104210dc631007e 0x1e6428d858d042e 0x86c04382178af6 0x17c30d81a30c32)) (q (w 0x1884281862303f6 0xfc2b3806b1156 0x140c10b8622810f 0x21c085861e842f) (w 0x18b2043c63109fe 0x139c274871f1342 0x1c4430f895b0c52 0x188410b808700ca)))) (q (q (q (w 0x18c427f806b1156 0x17c30d81a30c32 0x140c311856703f6 0xfe2b3820d007e) (w 0x187c03b81f10679 0xfc1a083490bae 0x140c31184ff0ace 0x78c28e88fc807f)) (q (w 0x18c427380af0c5a 0xdc4477405f8c56 0x18c4274805e80d7 0x144025854280bf) (w 0x17c01f807789fe 0x10c078403f807e 0x4b4036815302aa 0x564524816d0a32))) (q (q (w 0x10e01f85030c46 0x3c30d89750bad 0xfc12986310522 0xd0403885d6810f) (w 0x1d5444384110c3e 0x13fc02180870ab6 0x1f0a021c5030c46 0x159a038c4ff10fa)) (q (w 0x1c0e58205010a 0x1f02078c03f09fe 0x1c4078810b823a 0x2038c043007e) (w 0xfc435822503be 0x9b446085d68347 0x7620f1c03f09fe 0xb34003861f130e)))))) (q (q (q (q (q (w 0x94c281862304ca 0x25e430f41f1807e 0x156c3aa88870822 0x78c135800703b2) (w 0x94c31184ff03e2 0x140c52481a3007e 0x3c021856700e2 0x19fc2b34043815e)) (q (w 0x564524851903f6 0x2ba038c5030c46 0x78e02183ed1026 0x7642a9852701a1) (w 0x189c1308265000a 0x40c01f825309fe 0x484309856700e2 0x10c1f683e903c6))) (q (q (w 0x154c009862081a3 0x13e431682a30e4e 0x184c068861909ce 0xfc129863103c6) (w 0x10c1f683e90206 0x18c2009c05f00e2 0x1a021c01303ea 0x68c3e182050396)) (q (w 0x10c2e58065001e 0x184c17b803f09fe 0xd240fa40438026 0x18c428186230086) (w 0x1ec2eb40438026 0xbdc03287c50c3e 0x20c11e861880f7 0x82403d8157016e)))) (q (q (q (w 0x1da43cc811d0b5e 0x94c28186230aa6 0x3a03dc013007e 0x1ec0ec808701e2) (w 0x42c021803f04a6 0x21c2021c03f0086 0x1f0427f80f1010a 0xfc03880430206)) (q (w 0x202203dc567001e 0x55c14f808301de 0x144025828702a6 0x1f042d7801300f6) (w 0xfc03880430206 0xa1c4d1829e80f7 0x4c27f80510096 0x1c402181030f82))) (q (q (w 0x7543e24083807e 0xb342a9861f0f32 0x90c003856703b2 0x140c31184ff04ca) (w 0x16bc00982f704a6 0x1c402181030f82 0x1042003c083007e 0x159c10c81e900d6)) (q (w 0x1da43aa88a512da 0x188c27f85530ab6 0x16bc10482530a06 0x1c402181030f82) (w 0x20c03d8613007e 0x73a003c0070c32 0x3c009c28b122e 0x18c403880070546))))) (q (q (q (q (w 0x1e057803f04a6 0x3a01fc07700bd 0x2784455404388c6 0x3f4284899280bf) (w 0x159c003862f04a6 0x70430b406b807e 0x159c27f871f03a6 0x7bc4584071807e)) (q (w 0x5640e685d7012a 0x186203bc03f0546 0x155c11d80af0aee 0x6ac00f801900ee) (w 0x117c035803f0ace 0x1c31780710c52 0x1c603a861680d7 0x159c03581d30bae))) (q (q (w 0x7044b5406b807e 0x4c318407b8e3e 0x115a009c06b052e 0x4c007406b85b6) (w 0x6400a81d28027 0x153c53b820a802b 0x159a00cc4ff0a36 0x141200ac03f002a)) (q (w 0x1fe2041c007080e 0x25b41b886f30e4a 0xaec21f861f057e 0x4c21586290c4e) (w 0xfc0388566810f 0x245427a807680e3 0x264a03bc0070c5e 0x175a068c2531242)))) (q (q (q (w 0x159c068807700e2 0x16ac37e855d0b7e 0x10ac314808710ea 0x188c05784e90c56) (w 0xfc003862f0106 0x18c400a8013084e 0x4e2c487a2800f 0x18c200ac02303a5)) (q (w 0x1e003862d09ce 0x55c1288281040d 0xfe27f8085037a 0x1c6211834f0841) (w 0x81203bc39d043d 0x25ba041c193010a 0x1d42f8408782f2 0x77c24a896081a3))) (q (q (w 0x3f60bd8a6481e3 0xbdc1f6879b0661 0x14e2085c3eb07ce 0x74398410d821a) (w 0xed453041218046 0x15940df8a1a82f3 0x13f400f82270432 0x205c0ef87b303fe)) (q (w 0x13b424a86ab122e 0x22419f417b8d02 0x68e24a8303059e 0x1082062c5030189) (w 0xe5c39241cb87f6 0x180430387f9015a 0x181c300835306f6 0x27f430640ad8772))))))))) (q (q (q (q (q (q (q (q (w 0x2b41968607077e 0xd541cb8852815b 0xefc1e086070986 0xbec30880ad0772) (w 0x253440240ad8c22 0x12543d98a18839b 0x182c00781df123a 0x2b448c837109d2)) (q (w 0x2b630686110a5e 0x17ea0a6c14d02f5 0x275c096811112de 0x4b630281591442) (w 0x5ea0e7c5b902f5 0xf0410f41d38966 0x76608d853883ab 0x263a0f1c7b10be1))) (q (q (w 0x7f20f1c1e3092a 0x205c4c740d181a2 0x78c39e80d1003e 0xf540c040d18512) (w 0x28f42fb80bd0a06 0x29220f4c1591492 0x2f451e85f70302 0x2324034418182b2)) (q (w 0xf3451e80bd02b2 0x1a62fb8a490302 0x1a6034815d000d 0x1a451e804911b9) (w 0x1b2427486c48093 0x23d427486e480d3 0x3a05ec069057e 0x5842ea41818382)))) (q (q (q (w 0x21d435341c18bb2 0x14e037805283df 0x5ea0f8c37102f5 0x84c0bd41f58422) (w 0x836257817a83f7 0x5ea108c4ad02f5 0x128c21442138856 0x866253817a842f)) (q (w 0x5ea10dc4ab02f5 0xdbc0bd421d86da 0x886254817a843f 0x5ea10ac21502f5) (w 0x128c21742258fde 0x8a62e2817a844f 0x5ea117c66702f5 0x1c340bd423390a6))) (q (q (w 0x8de2e1817a846b 0x5ea11dc6f302f5 0xe1c0bd424386aa 0x91e2e7817a848b) (w 0x5ea115c22b02f5 0x128c31a424b8b1e 0x93e2c5817a849b 0x5ea128c88102f5)) (q (w 0x13040bd42578702 0x97e48c817a84bb 0x5ea111c22302f5 0x24ec0bd42678b6a) (w 0x9b6226817a84d3 0x10d2138c94902f5 0x128c35542738946 0xa364fe817a84ff))))) (q (q (q (q (w 0x5ea148c4a306e5 0x29340bd42958e4e 0xa8e40f817a8533 0x5ea0e3c1c702f5) (w 0x128c1bb40e181c2 0xabe25184ec855b 0x5ea159c41502f5 0xb640bd42bd93ba)) (q (w 0x286050817a8583 0x5ea094c12902f5 0x20ac0bd4197832e 0x17e02f817a858f) (w 0x5ea0b1c16302f5 0x5a44af417b839a 0x73624a89fa82d3 0x2212165c11d1129))) (q (q (w 0x286415782cd83e2 0xb6608e82cb144a 0x7c43ea813307c1 0x93429c807f0596) (w 0x77414382890e82 0x19320eec11d05b2 0x5dc27b424d892a 0x5cc08888f08597)) (q (w 0xb661e3809482e7 0x5a216dc1610c6d 0xeac0b385fd0d22 0x1a3c2ef815d0c6e) (w 0x19b20b5c61902d6 0x56404e42dd90ca 0x19440398a5485c3 0x5ac02a81590256)))) (q (q (q (w 0x3dc4798a5485cb 0x5ac02a815905ca 0x216c4e088c881ef 0x564348832301ee) (w 0x106c4e040f782d6 0x252172c9851192 0x3de0ac82e101ee 0x3dc170c3c714a9)) (q (w 0x1a440ac816b05ca 0xba600e865085cb 0x5ac1728055013d 0x1d433642e582b2) (w 0x3de07b82e50ca2 0xadc0ac869114fd 0xb6616c8a54856f 0xb6215bc159056e))) (q (q (w 0x56434882b710b6 0x216c16e8a54856f 0x5ac34882b700b6 0x1942079c0f701e6) (w 0x23cc07c812b00e6 0x5ac02a80f302b2 0x4ae464841e80e7 0x107a09ac0b1026a)) (q (w 0x5ac46482b787f6 0x194216cc1590d22 0x100420f808f002a 0x261409a80f905b2) (w 0x1a4402a807314aa 0x56079816b02b2 0xa7408982e90129 0x9bc09c813f045a)))))) (q (q (q (q (q (w 0x56434880a90802 0x1b404a407382d6 0x5640398a5511e6 0x1ce07b80ed002a) (w 0x23cc047ca7f14a9 0x5403981590d22 0x1cc037866c80e7 0x1ce00a8159012a)) (q (w 0x3b60ac80150129 0x1a4407683c7011d 0x1cc07c80b1002a 0x560b580f302b2) (w 0x107c07e80470ca1 0x24404682e109ae 0xdc0b581590d22 0x19b2023c0150056))) (q (q (w 0xac27f865111f2 0x1a440b58985002a 0x2c407a812a80e7 0x107a046c03709ae) (w 0x135c02d809310b6 0x1cc09c408f806e 0x1a4426b808d011e 0x5401b816b02b2)) (q (w 0x2954298815280e7 0x54015816b02b2 0x562ef8073008e 0x11e34883ab0295) (w 0x17f40b081730c6d 0x5ac20d8691002a 0xeac410804680e7 0x5ac03981610c6e)))) (q (q (q (w 0x5ac1fd80150bfa 0x17f41d582da808f 0x98c2ef4073802a 0xb6c039816b0d22) (w 0x11e00a85fd008e 0x17f4023816d0d1d 0x5fc4c14015802a 0xdf434188d0808f)) (q (w 0x11d434880471192 0x11c1fd8422808f 0x3c2023c5df02fe 0x1dcc3ef40738426) (w 0xf4c12784f7096a 0x232415c841f074a 0x7c410f868b0cea 0x234417f837906ca))) (q (q (w 0x5fc1fd80ab1236 0x11c28186990bbe 0x11e34883f308ea 0x3a046c1d71335) (w 0xf04114408f821a 0xfd2048c24503e2 0x40c31b86991142 0x23441f387d50c32)) (q (w 0x7c41d180b7002a 0x8ec048868f074a 0x24740554093848e 0x210c2be825f0ca2) (w 0x3b6348824703e2 0xe8c00d80990bbd 0x5140a380b700ca 0x4742938637002a))))) (q (q (q (q (w 0x97c1d2840f0b1a 0x1014328831f064e 0x3b40818117023e 0x91c0f880150452) (w 0x1a3c11b83ed080e 0x47c328825f0122 0x3b411440f3848e 0x3b607981f1046e)) (q (w 0x1a2c079c5a50d1d 0x97c16783a50122 0xbdc08f82bb0ca2 0x3b414a83e70126) (w 0x2460f88015048e 0x24e14a82ff0155 0x84c42582fd0cf9 0x19b2076c3e70206))) (q (q (w 0x2dc076842d0242 0xe940b18091002a 0x1a3c0f887d50c6e 0x97c34880930ff2) (w 0x212c398866c81db 0x58c04980ed0ff6 0x3ca049c1f10fea 0xb4c345842d051a)) (q (w 0xe8c3fd82bb0592 0x2440f88691002a 0x97c1d2829505ee 0x3ce534868a81db) (w 0x97c1d282950606 0x16343e380470d1e 0x36431b81450a4e 0x3b405b80150126)))) (q (q (q (w 0x3d60f883e70206 0x3d4216867d01e5 0x1a3c2c688770682 0x1f1c0a280470a4e) (w 0x3b405b80d90c6e 0x58c12f83a50126 0xf9c0818091002a 0xf9c027865103e2)) (q (w 0x10b2027c1f1052a 0xb4c2ef866d123e 0x18dc3fa84c90626 0x11d408f811d0326) (w 0x7c415082250206 0x1a3c1a483ed0122 0x1a2c348804f0aaa 0x48c2024093802a))) (q (q (w 0x24c1588555070a 0x19b2076c691009e 0x13a434a891d068e 0x45c34c810b00ca) (w 0x1a3c1a480ed0c32 0x249400a868b0aaa 0x1a440f8804f0562 0x64a00ac4750126)) (q (w 0x58c00a8091060a 0x89443181928127 0x24417181630126 0x5402786910d06) (w 0x13c24b88f6809f 0x11d200ac091002a 0x5412f8651123a 0x161a00ac0ab03e2))))))) (q (q (q (q (q (q (w 0x13e21c82b50876 0x17a2048c0850401 0x126410240938732 0x3ce40b82ae81db) (w 0x77c15740f58116 0xaba07bc49903fe 0x1ecc4d240fd922e 0x13c07e8823055e)) (q (w 0x126407b81b703f2 0x13e00780f301ea 0x1b7a079c11b0ca9 0x10e44ea84e90172) (w 0x6940d0866b087a 0x77400740b9834e 0x13d40ca899081eb 0x3f61fd88d081ef))) (q (q (w 0x72a085c0b70e7d 0x285432e411382fe 0xcb414880e08247 0x4d6337800e8257) (w 0x39c09fc0230351 0x7cc04c414b82be 0x52e32b814a8133 0x6ea0b1c171001d)) (q (w 0xc0c00e8163031e 0x52c1cd84930fb6 0x58c15781f082c7 0x2894007414b8296) (w 0x2340df81e682c7 0x22c24d8561040a 0x22c33789050256 0x52c06d80d70936)))) (q (q (q (w 0x3640b1408d801e 0x2044cf40db8296 0x36c028814b01b6 0x20409f80e48103) (w 0x58a040c657011a 0x52c04080cb060a 0x20432b85b08103 0x2360a587e70172)) (q (w 0x52c0408765001d 0x20401281c48103 0x52c046811d0236 0x2360b7810c8103) (w 0xae2022c04503ed 0x2e439440cb8172 0x39605c870e81b7 0x1caa086c0b90ff1))) (q (q (w 0x2e41e5412b8172 0x52e05c885a827f 0x120b1c0b90465 0x2e42be40058172) (w 0x5be05c868282d7 0x171a0b8c0b908ed 0x2e412141738172 0x65605c852c82ff)) (q (w 0x169a0d0c0b90b61 0x2e412741a58172 0x6a605c88c8834f 0x9c20dbc0b91249) (w 0x2e44c241bb8172 0x75e05c8940838b 0x20120f3c0b90531 0x2e426b41f38172))))) (q (q (q (q (w 0x7ae05c81ea83ef 0x208a0ffc0b914e1 0x2e407d42018172 0x8b605c85c881f7) (w 0x132119c0b911e1 0x2e4054404d8172 0x49e05c81268153 0x1c20cbc0b9032d)) (q (w 0x2e403040718172 0x5a605c816880c3 0x5ea062c0b90189 0x2e42aa417b8172) (w 0x1acc06489948173 0x19408181268487 0xaa415287f7028a 0x2a435a424f8192))) (q (q (w 0x18ec0f481650bc6 0x13ac35e40a982b2 0x28ec0ca41e98d36 0x118c2a8849b0242) (w 0x1542090c67103d2 0x294338846304be 0xb3c09541218242 0x118c12285510112)) (q (w 0x19c424d842d014a 0x68c2a840898242 0x1840f8888d03ca 0x18633881210112) (w 0x22635c84e90d79 0x22e338808b024e 0x22e045811d03d1 0x1af412784e90d71)))) (q (q (q (w 0x21d435d863b0152 0x16242c2851b0e42 0x1acc045863b0486 0x1adc15582a500c2) (w 0xabc181820e80c3 0x13bc34d408b8ce2 0x18603082270116 0x90c4ca810b0c75)) (q (w 0x1243a8408b8ce2 0x16ac0f880fd0aba 0x173435d825910ea 0x77415582a5092a) (w 0x29635b80890ce2 0x29411380f1055d 0x8e43a840a58ce2 0x1cc403280a9021e))) (q (q (w 0x15ec2ae863b0ce2 0x6ac15282a70dea 0x21d422586bb0112 0x1ad437a85750fe2) (w 0xa9c15281dd014a 0x1ac435b86710556 0x178a052c1e900c2 0x225c37a86b50116)) (q (w 0x1ac415382a50eb6 0x1542045c0a500c2 0x90c31d824d010a 0x19419a85750a9a) (w 0x1ac433882a70e62 0x6ac05281e900c2 0xaac04585a90896 0x18604486b7054a)))))) (q (q (q (q (q (w 0x7a2045c4e70d79 0x22c044867100e6 0x1cc123406180c2 0x1f641f440a58426) (w 0x1ecc15140a98612 0x1af4275869b03be 0x1843448089092a 0x3b2030c08b0ce2)) (q (w 0xc1c12e4089837e 0x23ec2368027031a 0x84c248848f033a 0x22e0fc800e804f) (w 0x3a076c4051095 0x19409a40f1902e 0x43e4d5800e8217 0x7c405087250219))) (q (q (w 0x71c3e4820c8143 0x8240d580010426 0x1454384823d047e 0x32c0cb872c8243) (w 0x8d403e817e8257 0xc1a282d30252 0x4ac10e839e80fb 0x9a40c74129832e)) (q (w 0x124403e81290636 0x26fc32f41298426 0x532095c1870316 0x8e03e802305a6) (w 0x82a03ec3d303ed 0x1c20bfc9910dfe 0x10042f6407180fa 0x5f403884250842)))) (q (q (q (w 0x1f603083a880e3 0x1442063c061018d 0x1841a1418780c2 0x4603080108317) (w 0xfa030c4ff0321 0x13fc484403f81ae 0x1ee24c807a8323 0x224418286570341)) (q (w 0x654430800e832b 0x3243b6888e832b 0x64c0ca89e8832f 0x7c41f341a1832a) (w 0x1e3403a80568347 0x6f410281bd092a 0x6fe00781bd892a 0x25cc21387cb040d))) (q (q (w 0x103a0eec49503c2 0x1dc43aa8391126a 0x6820efc5530ab6 0x99a0f2ca890606) (w 0x5cc08041e98426 0x7844d9410184d6 0x96c05d887282e7 0xedc0d885fe83c3)) (q (w 0xac06041b18d5a 0x28a41cf40c181a6 0x1cf412b41f79472 0xc8c04a41f98326) (w 0x5640aa409d813a 0x216042800e82ab 0x5c206cc0d902aa 0x3643208a4906c6))))) (q (q (q (q (w 0xb24069849c82ab 0x5541fd81f30bee 0x25a4086415581b2 0x107c1e185f70382) (w 0x81606c815902aa 0x16c102802d0075 0xefc08685f70382 0x3640ac841f0786)) (q (w 0x25a4072402d82aa 0x1cec0158a4902b2 0xee06c802d0c82 0x32c00282c90f79) (w 0x2c404f805b00b2 0xec06080f901fe 0x292439d80d30056 0x3640ac802d0c82))) (q (q (w 0x70424e873a800b 0xb600b801b01b2 0x19040d483b90741 0x6c00b802d0056) (w 0x3a00bc00501b2 0xdac455401b91ca 0x3640e081a90772 0x28ec178402d800a)) (q (w 0xf0c06984ff093a 0xb41e181cb005a 0x34c1e181f702b2 0xb600b8159005a) (w 0x28ec1b1809d0195 0x5c06980f90162 0x56439d8a490c82 0x27201dc0d9005a)))) (q (q (q (w 0x39400b81590042 0xb439d86410076 0x220c320401781b2 0x7c2010c0d9005a) (w 0x246c00b802104fe 0xef406d816f1492 0x1401686410076 0x232c091400581b2)) (q (w 0x14a00bca49000a 0x48c0ac800f0f72 0x190401b8a49000a 0x45400b81710e76) (w 0x5e52480050246 0xff406580370129 0x56402a804b0602 0x48c39d8a490c82))) (q (q (w 0x4540914021800a 0x1452480170042 0x13fc484822c802f 0xf0c20f811306b2) (w 0x158c0b08009015a 0x861fd800502b2 0x14402581a9107d 0x108411883e906d6)) (q (w 0x56408a83c3083e 0x5c01083fb119a 0x4f41c18230805b 0xb40e080550272) (w 0xfec0108115119a 0x5e024801702b2 0x10941fb81a9144d 0x289a010c1590842)))))))) (q (q (q (q (q (q (w 0x841dc80b903fe 0x5640a880cf106a 0x840b380068043 0x54406780ad106a) (w 0x24f452c402182b2 0x59c00480ad005b 0x8408d81110ace 0x13bc0794021800a)) (q (w 0xde01081f1000a 0x159c0b3893d02a1 0x289a01dc159000a 0x56401d874f0cfe) (w 0xfec45483e88077 0xfec059813a80a3 0x14c067803480a7 0xdc01d80510336))) (q (q (w 0x564002802106d6 0x24016812c8043 0x84002865d02da 0x5640474009802e) (w 0x1972004c0170012 0x33c0a7806d1446 0x14004812f0a32 0x2600b802102b2)) (q (w 0x46c0888a230cf1 0x1400b80210012 0x2643e800e800b 0x3a010c73f001d) (w 0x25cc007402d83fa 0x1407a8016806b 0x5e0cd81f8800b 0xde0c9827f048d)))) (q (q (q (w 0x3a01dc1e7001d 0x4842c8405180f6 0x153c4c5823c80a7 0x3a02ac5990b1a) (w 0x87c160405980e6 0x1ce107800e80db 0x11d2047c1e30b05 0x4a44b240958192)) (q (w 0x152a04ec0b70192 0x224007409f8e9a 0x27e109809e8113 0x9dc4c840ad801e) (w 0x127c09081450aae 0x27402984468167 0x29434383db12ca 0x1a841a4800f013e))) (q (q (w 0x223a029c27f0d5a 0x155c294899104ee 0x30613f80ac814b 0x11d412c805514d1) (w 0x259404a89e3075e 0x9fc10980c1048e 0x2944b2405580a6 0x1c14123809d0242)) (q (w 0x15436c80ad0d1e 0x14e13f821300a6 0x1cf40e387d904d9 0x4a401181cf0492) (w 0x2ca011c2130922 0x91c04e8965075e 0x1b04060868b0fae 0x84c029869d0d8e))))) (q (q (q (q (w 0xbe4007405384fe 0x14c18184910342 0x12dc1ee816280a7 0x156109849107ee) (w 0x23ec013819d11fd 0xbfc0e1814d117e 0x8c24880a71212 0x2a4011c09f0426)) (q (w 0x84c029849100aa 0x87c0f4402784fe 0x26440908556813b 0x641d28012813f) (w 0xa5c51f84cb083e 0xf6c2f081a9013e 0x27a009c6ad0d0e 0x278c14b847504b2))) (q (q (w 0x9dc294888e814b 0x11c12c809f0242 0x15400989e3014a 0x25404e816306ca) (w 0x9c109824712ca 0x152a009c05304fe 0x1c0b440278a0a 0x168a003ca3d0bee)) (q (w 0x69c03d87ab05fe 0x242402b81a9083e 0x5642488023013a 0x1c1fd88cd000a) (w 0x504009815d004e 0x17b2011c27f0426 0x8c39181e5043e 0x9c00383fb04fe)))) (q (q (q (w 0x4c248814102ba 0x4e0dd8964800f 0x702011c00713bd 0x9e0ac80710ad6) (w 0x215a029c989001d 0xebc1a4879d0286 0x6f4466875e80ab 0x3c471850507f6)) (q (w 0x1abc084863113be 0x2dc064801280e3 0x1bc423a82590ed6 0x1abc13c827700e2) (w 0x2062009c27f0206 0x9d4380407183ea 0x74c118873c80f7 0xb7c23885a4812b))) (q (q (w 0x1bc022809a813b 0x64420c84170612 0x6f424a88e30142 0x19c4b8818e808b) (w 0x174c43a82f7084e 0x15c0228965057e 0x11140a385290fe2 0x277c0de88e302be)) (q (w 0x238c0ee875e80cf 0x2dc038861080df 0x16ac28d8145108a 0x27544b282bf00de) (w 0x17cc0e689af008a 0x14140de806700ca 0x111400788e3092a 0x57c37386f113be)))))) (q (q (w 0x116009827f0046 0x82412c877712c9 0x272400089d1048e 0xa3c0574067885a) (w 0xa541f683ff081e 0xf0c07286db05fe 0x259430882c7074a 0x1ec05b80c90176)) (q (w 0x1abc378869904b2 0x8c009804500ce 0x1d4007401384fe 0x3741848654808b) (w 0x7b2033c1bb044a 0x27b434e86ad00aa 0x1aa4081806712ca 0x6f82be))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1917106),(2,1761313),(3,1117021915707818015),(4,1302671),(5,113811198910599),(6,56219515116004345651650585),(7,174),(8,8782565635006407011434389515264029),(9,1116994970491027487),(10,118209714733110),(11,136348703965298),(12,130875701991581452469534751),(13,130857521455246),(16,123705729663121),(17,136354945515551),(19,77379554481075164558893089),(22,11409866894),(24,2039994),(25,846820507706706249576388157522),(26,141303016603787),(27,968376186680983686),(29,846779545558401138),(30,141302681043040),(31,9482468727634087108743),(33,13893066891),(34,9731956871),(35,123707273224246),(36,10604478497),(38,1153045212215640221),(39,8523359635189951357043),(40,136354945843335),(41,11409670183),(42,299610809168276972964153647131),(43,1523856),(44,129208119943282),(46,15771975835),(47,9150602992287317287026),(48,1157552112995606726),(51,71032324840081305461735482),(52,15705161806),(53,9150657044280012906662),(54,136904366006386),(55,337598327834170092312570378281701523841051),(56,824258247879999602),(57,129207784521915),(59,8486475169637500330190),(60,10671497359),(62,14942407690241203429452),(64,14161666199),(65,8781672592419568476298),(66,10671480967),(67,1013406134097363089),(68,15503646862),(69,11476983951),(70,788217356501590155),(71,1116995523670229112),(72,8781690606818346393735),(73,1008889889079107671),(74,8634094160972228903026),(76,7674696810110234247304),(78,32342603034356209678860320),(80,1058469622255902834),(81,15704998032),(85,15704965174),(92,123709890961623),(94,1053968770467029063),(97,12618009843415447429145),(98,1121520016233693344),(99,1012721393541430119660534218762),(101,14228750536),(102,1116993323573264518),(104,9150427329908933083256),(112,102816619053134),(114,119311441690777),(116,1504313882482171974),(117,36573216047057575564541983),(118,70730425543679412148994204),(120,15772115086),(122,14429937823),(123,309521584144363424252579733536),(125,66800678634040638034854036),(126,123709152518301),(128,75263159303789047847223432),(131,15705006261),(133,130851145826319),(135,136904701427881),(146,15503843463),(147,129206509060238),(149,1612415116274950179),(152,788217356300263559),(154,130851414294662),(155,14832607381),(159,136904298930380),(165,123709622419609),(173,15704604806),(175,1695927),(180,140752589103249),(181,136903762043084),(185,1071986469458272395),(186,842269348257276049),(188,12618117929805699014681),(189,1013431426623348850),(191,36573216047057574356574222),(192,15503515783),(195,15089589791726120427526),(196,130854434365579),(197,1837523629186359375),(198,11208310918),(199,11476746374),(200,141303015882886),(201,15234842758),(202,1695883),(203,26297162157928485549760538),(204,11610964102),(205,12147835014),(207,65288156192370657376477319),(209,120960708722802),(210,98968060395688),(212,123709286916241),(215,9445854496201421496521),(216,5030498141343689653481935330533408),(217,9731956875),(218,8301967166263362986119),(219,995413729243398294),(220,128657893105695),(221,118207835979890),(222,129204898619527),(223,15772082311),(226,1153045210202316945),(228,127005875323022),(230,129204361732238),(231,124259243802738),(233,124258908258418),(234,75264118786712700272099528),(235,98967590625448),(236,96218006151307),(237,36574286124867380446691360),(239,97021979058146242017361942),(240,36572035410388216220696601),(245,1121498023584948377),(246,15033909344),(247,108207347195519275251580986),(248,14430134386),(249,15101305032),(252,1116991672896503922),(253,102816485367922),(256,8781501462231402217629),(257,1071983167366578344),(261,10551929453568162258958),(262,134155586650226),(264,134155586912370),(265,129208120270962),(266,102816619585650),(267,15705333875),(268,134705409581170),(269,124808731189362),(271,14295916658),(272,134704335839346),(273,134155586953330),(274,118211057238130),(275,15436898419),(276,1117016966630621298),(277,124259243827314),(279,1121520016703463538),(280,128657626120331),(281,1153045210403676314),(283,124259646742642),(285,118761685827698),(291,1017931725769457778),(293,1121520564580032626),(294,129204361617547),(296,1099009712664731762),(303,118761685311602),(311,136351858475181),(313,6936818044912748806259),(319,1523827),(329,1116994972370288697),(330,120960709116018),(331,12483526717),(342,842273197286178931),(343,1917043),(345,1121514514984001650),(347,1013428677374115997),(350,842273745229897842),(353,15503540393),(354,1058470169796796570),(355,118761685434482),(357,9150598470542459920441),(358,8634044613675988369522),(391,8781587041621183152263),(394,12281913441),(398,66498484158208914712928410),(411,16926990841650492131713038),(412,2097359),(435,8375664078813198925959),(436,103375628089502813068115986),(445,15704719384),(447,963870386017198219),(469,141299459285046),(473,222109000089699),(493,1116994974383554617),(496,467996347579388811331085910150),(497,130854300237993),(517,544988887400284185),(534,15705358563),(536,15973269643),(539,4464382312055279190038),(545,26297162157928486757777430),(546,13825949774),(552,12550758539),(553,1121499123901980838),(565,128108541313192),(569,7674606722724322705543),(581,569514684613642303519270297682),(583,15906472108),(592,842273747377578119),(602,846820506821127387566534443087),(604,563003285641297949),(610,136355885252788),(612,29319845686869884500394006),(614,71939609680763667063554182),(633,4612231005115496464416),(635,136351656902713),(649,224856839192610),(650,3449143),(651,3481969),(653,3547423),(657,12550774955),(663,12483493912),(666,102816485294234),(673,15973302414),(678,3449175),(679,3547447),(684,1544801199621603384),(697,1657393389329047629),(705,136348703965304),(707,71939646596776410226475208),(717,1616849446132883526),(721,589330491430595040619483480219),(727,842272098311438490),(731,1950088878576836630),(734,8781686130709462900941),(736,1121520017039089872),(742,16712057057),(755,14362001441),(758,123709286916303),(764,83572145831960),(775,1117015867252736089),(793,1121499123834839191),(806,1071985915675795595),(810,102263843504186),(811,1958095),(814,123154564431968),(825,968370137890807943),(826,1753174),(829,1837526927184322570),(838,963870386419859479),(847,9150593984536695742522),(852,15704998013),(870,2097383),(872,11437373169657520111647),(890,1504255607157899334),(894,3383655),(896,2213861508018545573910),(897,1117019166458323040),(898,1117015865104793657),(900,3449209),(904,13892706439),(908,77380440032882043557167256),(914,129207717478605),(926,12013617286),(940,3481935),(941,3514703),(948,3383607),(951,26599578080260235488083990),(955,26296202859679909463449626),(959,9150593984536427307062),(961,15772115115),(965,102815008735374),(967,842269348257251467),(969,932341340804694166),(976,1958123),(977,12617969311018801094687),(981,129207717437594),(982,2097387),(983,3579060207452397232153),(991,26296202859679909463449614),(998,1008918480274292890),(1000,136349642858551),(1011,13892837519),(1014,589315680502772166238040866874),(1016,3449191),(1017,102816283967647),(1019,26297162157928485549760526),(1023,16644497505),(1034,788217906391621767),(1042,15973146759),(1043,977398780709625990),(1053,1153058410180837545),(1057,14094540954),(1067,29319698144468883111936022),(1079,1544765462205054998),(1083,29319698112917294823981078),(1084,26599578080272879938953242),(1090,1053957775351300234),(1095,10551929453568162258970),(1096,13892706443),(1105,1058469621383159953),(1106,11437373169657520209951),(1109,118761685926023),(1110,115462278439051),(1114,15436562534),(1118,7969961829223346978968),(1121,136355885252797),(1122,788223404419457159),(1126,129207381500043),(1130,1121523315976298665),(1131,15503646887),(1134,12483543070),(1139,9445854480258100175032),(1141,846779546028163206),(1150,1157554312287051915),(1156,130857655419014),(1158,1053967120931905690),(1165,120959836577949),(1166,129206710657163),(1187,7896044219949998620695),(1193,15705309280),(1198,1071952929924169863),(1202,14362820694),(1208,129207784300683),(1211,71939609680763667063554191),(1223,16644915320),(1224,1441218405239021600),(1227,15973269646),(1230,15973302427),(1231,13892927630),(1235,9445854480807251869865),(1236,129205167079578),(1240,136351656837177),(1251,113648177664765879021682744),(1253,128655343992862),(1256,128655344189494),(1257,15704768542),(1260,824252750724522122),(1263,1917114),(1266,16644522104),(1270,1035941176475836487),(1272,1917072),(1273,12483428467),(1279,29319698144468333356122134),(1280,128657894359136),(1281,129204361502859),(1282,127005875388566),(1284,16644833466),(1285,102816284008587),(1292,8670811983991410868358),(1301,120960037904523),(1304,9150657044280012521606),(1306,1053957225595887754),(1312,1958115),(1317,15973302438),(1320,127005338247303),(1321,102816082649222),(1326,1958119),(1327,15503655095),(1329,127005875364010),(1338,12282306727),(1349,9445746396615218012313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457769 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x7bc2b9807d0765 0x15343f885170726 0x117c35185290a56 0x5cc085407b8d4e) (w 0x52403281cd091e 0x1ab424a81bd00f6 0x25944f6869d09d2 0x40c3d5815f00ce)) (q (w 0x25c203ec00f0d52 0x26e0f78655084e 0xcd402080c70cf5 0x16a42cd851b0eb6) (w 0x6f422f809b0b56 0x27b434e86a70ca6 0x57c081806712ca 0x1bc03e8143001e))) (q (q (w 0x10627486a90d5a 0x1c02033c3150d59 0x2dc06a82970526 0x28439281b707f6) (w 0x1aa40f8806703da 0x8c13f80130082 0x13a403d814480cf 0x1be0af89ed0d3a)) (q (w 0x1fc400781bd0135 0x1fb203dc6a90a52 0x3c24a8071039a 0x251c03d814700ca) (w 0x25944f6806f016e 0x1aa40af804100ce 0x9fc00980230d5a 0x10600984eb0282)))) (q (q (q (w 0x102a01bc0d3006d 0xdc29781b109ea 0xfb434386ad0d42 0x154c37e81ee806f) (w 0xa5c11d89910576 0xc2401b83fb0172 0x8940d18427085a 0x4c01182470376)) (q (w 0x10434386ad04fe 0x3dc0ed40378206 0x1ab4350869f09e6 0x642c4406792ca) (w 0x27b429783951516 0x87c181800d0196 0xfec1f383e906ca 0x15fa006c7ab0192))) (q (q (w 0x27b40d68369030e 0x16243b481270da2 0x414008855300ca 0xa5c30d899102fe) (w 0x32403386a9001a 0x4c081803712ca 0x1a9c356865304fe 0x1041ed86870046)) (q (w 0x13d438489c6801b 0x514008c7010a52 0x10400683db0026 0xffc30d40198046) (w 0x1a8417f84b9052a 0x17fc1d283c301ca 0x6405b80bb058e 0x9fc0118247085a))))) (q (q (q (q (w 0x1041ed86870026 0x324008888e8033 0xf6c006801912ca 0x8c02080130d0e) (w 0x1eb2006c01309d6 0x4e5008011807a 0x66011800d02ca 0x122c03a84270b45)) (q (w 0xbfc02d8365012e 0xe940a587ab0e4a 0x71427f89df056e 0x744cb40378056) (w 0x6a4058819f01f2 0x279422f80370836 0x71427f81910056 0x15c4ef852f119a))) (q (q (w 0xfec00285e702b2 0x50400c88b50092 0x76011800d02c2 0x14bc02b81b50321) (w 0x740ca802713be 0x504024801907f6 0x36006816102b2 0x97c04a40198062)) (q (w 0x132443b83ed074a 0x62a00ec34903e2 0x15640bc40238a26 0x12543398908804f) (w 0x30c25a86008057 0xae0ec802a806f 0x76424a88151211 0x1060c98a30807b)))) (q (q (q (w 0x3a02dc07f001d 0x944007406786ce 0x1c6475800e80df 0x3a03ac793001d) (w 0x228c007407b92ba 0x1fe501800e80fb 0x3a04ac78f001d 0x2944007409791aa)) (q (w 0x27e1f0800e8137 0x3a052c2c5001d 0x5d400740a78402 0x2b6505800e8153) (w 0x3a057c4a1001d 0x2c00740b18262 0x20e041800e8017 0x3a059ca19001d))) (q (q (w 0x21c007403f807e 0x306531800e810f 0x3a061c0d1001d 0x23400740c794a6) (w 0x33e126800e811b 0x3a048c091001d 0x193400740d1918a 0x23e047800e81a7)) (q (w 0x3a015c02b001d 0x142f3400f807a 0x18143078026800b 0x3446e40278d96) (w 0x3e0bb800e807b 0x3560bc83b50ab1 0x35202bc07d00ad 0x1064050407d857e)))))) (q (q (q (q (q (w 0x1f433a802b0a02 0x117c2978057088a 0x1e8412c827f001e 0x3e01e8a09116a) (w 0x17c401088250b05 0x192450487a1019e 0x36018800f001a 0x1e403f809b0269)) (q (w 0x1c248863913e6 0x102003c00d09de 0x12443d6803500a2 0xc4003800d0426) (w 0x361b283ea800f 0x1eb2003c00713bd 0xc4282400f8756 0x644e5402b8f5a))) (q (q (w 0x3c4e840198056 0x1ffc00c800f800e 0x16c39e402b8062 0xd60448a05010a) (w 0x15e26684310105 0x1972009c02b0025 0x235c01a80d70862 0xac347801914ba)) (q (w 0xf2003c013000e 0x34c00b40138062 0x33200bc7a1037e 0x8404380d70236) (w 0x9fc00780170146 0x1e01880070026 0xf040f880770b81 0x1cc3888192801f)))) (q (q (q (w 0x1e0c0218303133e 0x7c5254013800e 0x1e8407880b3002f 0x267400388fd0f06) (w 0x1c3d087ad0f06 0x7e15680068033 0x1a010c1fb000d 0x47c003402b8f06)) (q (w 0xd608b80068063 0x1a01ec11d000d 0xa0400340438232 0x1de13e800680e7) (w 0x1a03cc283000d 0xa14003407d850e 0x20e144800680ff 0x1a043c215000d))) (q (q (w 0x114400340898a46 0x28613d80068137 0x1a051c29b000d 0x22b4003406780ce) (w 0x34e1258006819b 0x1a038c071000d 0x62400340d5923a 0x36647e800681af)) (q (w 0x1a06dca2b000d 0xec0034095812a 0x3762d780068077 0x1a072c91b000d) (w 0x26a400340f384e6 0x296052800681ef 0x1a053c0a7000d 0x3c400340a98152))))) (q (q (q (q (w 0x386070800681e3 0x1a056c0ad000d 0x114c00340af815e 0x416319800681f3) (w 0x1a084c2bd000d 0x1340034107820e 0x2ce0598006809b 0x1a01fc03f000d)) (q (w 0x14d400340c38186 0x4363f980068217 0x1a063c0c7000d 0x3d400340fd81fa) (w 0x13e027800681eb 0x1a02cc059000d 0x23c00341118f16 0x23e00c82ae800f))) (q (q (w 0x41c0c7800b03ad 0x2e04d80890032 0x44e0e780730599 0x2f41d7805510f1) (w 0x254c03489d3131e 0x2c08986750156 0x64216808f0136 0x19427f801a80ab)) (q (w 0x7ac3fb883b09c6 0xdec1d283650442 0x1cc3d78857110a 0x405e83490192) (w 0x2ac4a9806913a6 0x19d402a80d303ae 0x22404d800b0226 0x2e0478019085a)))) (q (q (q (w 0x6e39e8711133d 0x65400580190002 0x8ac02f81f880ab 0xafc04e405f83e2) (w 0x1a2c34a877f08be 0x27633a86970d26 0x8c2029c06500a5 0x7c402f84c5046e)) (q (w 0x40202fc22b0446 0x4cc11d81a505ce 0x3b40b580cb0146 0x210c00180df026e) (w 0x1f416681bb0346 0x2ec00e40df83e2 0xdec4a9806913a6 0x40c018873d0566))) (q (q (w 0x8ac02f806d01be 0x642168015039e 0x5602a800b011e 0x32410580530481) (w 0x82400ec54f0a36 0xe5417b800c80a7 0x14c2bd85890dea 0x3a41f2400d8192)) (q (w 0x14ac1b283ed0eb2 0x40c44781970992 0x2f41a480c9001a 0x254c03489d30002) (w 0x15400a86750156 0x274a005c0190016 0x2c00c800d8372 0xabc04380008017))))))) (q (q (q (q (q (q (w 0x2e00c800b002b 0x14e1328a7501f1 0x146c055820b13a5 0x6c04140558b12) (w 0x284461806e8037 0x21e039800080df 0x3e203bc0770001 0x22404581d704c2)) (q (w 0xf4052405380a6 0x2c045c227055e 0x2cc04280f0814b 0x209439e40bb819e) (w 0x65403a808103a6 0xf405d842d0cae 0x1a03ac00b014a 0x3d41d7860f0162))) (q (q (w 0x2dc4374081807a 0x2c408884f7006e 0x221439e8365010a 0xf405d80f50cea) (w 0x77c4c840378412 0x1c03880b70516 0x27401b8003012a 0x2ec040800100ea)) (q (w 0x2c07a8675007a 0x17a40548026800f 0x1c1436082bf0e06 0x1c34786d50db2) (w 0x2c07a867500ea 0x260048152800f 0x2c01e800702b2 0x1ffc0088014800f)))) (q (q (q (w 0xf405d4007800e 0x27a013c00b0023 0x25402d837f011a 0x439e8071018e) (w 0x9c005803d01ea 0xdec1d889fe806f 0x44405b80bd00d2 0x9c01b80850162)) (q (w 0xf407a867500ea 0x9c4a940378016 0xf40044027806e 0x9c0ac800b0013) (w 0x14c4ec8110804f 0x25439e40378136 0x2bc01b810d020a 0x1e0058007004e))) (q (q (w 0x7c005c02b055d 0x17b418780ca804f 0xfdc10f83e6806f 0x16f4388803680b7) (w 0x6c216805f018e 0x16c32b81950026 0x3540594013800e 0x2e44558229085a)) (q (w 0x1c02d81f10346 0xde06c87ac8037 0x3c401b80170165 0x80a00bc7a10056) (w 0xfa41fd829f033a 0xde08585430096 0x1340be868d086d 0xa2c00d809f008e))))) (q (q (q (q (w 0xdc27f82090186 0x1c406380830e7a 0x2aa023c007004e 0x274c03ac0bd0fee) (w 0x19d41b2804700ca 0x9c00b80130036 0x16c03888c30422 0x9c00b842d000e)) (q (w 0x2060508000808f 0x2361f48a350839 0x75a04ec0170001 0x22404e802100f6) (w 0x176203dc027008e 0x1ec032804500ea 0x11c001888506ca 0x4c00d8675002e))) (q (q (w 0x5a44d84075804e 0x153c45287d100f7 0x2ac06483950b12 0x1fc10489d3017a) (w 0x16c03a84ff00de 0xd9400d8675000e 0x5c0238003110a 0x2aa023c0270026)) (q (w 0x82414589d301d6 0x11c061808300fa 0x9c00d8675002e 0x284461820c8037) (w 0x2c02e82ae808f 0x267400d405d8036 0x21c037c02b0f42 0x1ec1bd40758036)))) (q (q (q (w 0x263c05581e10eee 0x13fc4ce407b8cea 0x1dc03c820900f6 0x10b402f80750206) (w 0x1c00d805d00de 0x4a00dc06f13a6 0xd4024405d811e 0x17600d805d00bf)) (q (w 0x26c023831d0615 0x1d6405e8334808f 0x107c1d280330b0a 0x19402283170bca) (w 0xdc2a181f90616 0xbdc023810b00fa 0x3f407284ff06ca 0x1c02d823307f6))) (q (q (w 0x124216800502b2 0x6c047801900ba 0x752002c01b00be 0x6e28181f111ce) (w 0x2dc34683c1058d 0x11e1e0825e806f 0x19d202ec1d108d5 0xce1d283c10066)) (q (w 0x5ec06280ef1179 0x8bc0f881bb0036 0x6ba007c00f0782 0xc5c056835d0442) (w 0xce41f383e9011a 0x6e2e687a10a06 0x26c025809f00e1 0x8841f588850006)))))) (q (q (q (q (q (w 0x7cc06e82eb09ba 0xce40d4801b07f6 0x1b406987a10a06 0x11ca00dc5cd1482) (w 0x26c06381d700c6 0xbc04c405f8112 0x17c03e809f053e 0x11439e402f81ba)) (q (w 0xbe06e802f0366 0x2240f589a703ad 0x22141b28442808b 0x27c01680030356) (w 0x8a001c07d0412 0xccc2f5837504aa 0xe4c1ca812b0f7e 0x15ec2c485ab00ca))) (q (q (w 0x2f4064801d0006 0x274c10480690156 0x3740178183008a 0x10941fd83f903e6) (w 0x34c3d0801b083a 0x1734520800f0cea 0x1404785030672 0x1740144003800e)) (q (w 0x90412981ab09be 0x56c1048221114a 0x1944e980010156 0xcc2c480550a9e) (w 0x38c42180db06ca 0x4fc0f982d5006e 0x19d400183d107aa 0x1e842818339001e)))) (q (q (q (w 0x1c002808f0b9a 0x10740d489f08007 0x3444f8400f8a06 0x14a428a82410356) (w 0x82405580c9111e 0x1cf4023867500e6 0x40c00783df03a6 0x173452087a100da)) (q (w 0x1404780030062 0x17343d089d3000e 0x1dba007c007000a 0xdc4e98675017a) (w 0x3c1d283c107aa 0x140c19c80030206 0x1c04785cd0f42 0x1340244003800a))) (q (q (w 0xc00381590a06 0x160458003800a 0xdec0bc80bf10dd 0x8244c780ab017a) (w 0x240bb82cb0002 0x4c07a8675000e 0xc01e8005002e 0x25404285f8800b)) (q (w 0x3e05b80bf0222 0xa009c0f70001 0x195c2e640118022 0x2200bc005000e) (w 0x26001800702ee 0xe9441d87190075 0x21408880b70722 0x221439e83650442))))) (q (q (q (q (w 0x25200dc0f50cea 0x16da00ec0f506fe 0x2ac1bd8589001e 0xabc00082090036) (w 0x3d433a8009003a 0x1c00285030006 0xc01e80170022 0x2212001c019002a)) (q (w 0x1cf409280510436 0xc015809b0016 0x1e00f80058026 0x274c055833706f5) (w 0x39c20c80fb09ee 0x8941f483f9016a 0x164104850500b6 0x9bc03280130042))) (q (q (w 0x150c02586cd0146 0x29745258181031a 0x1c002807d0006 0x3e16181a48013) (w 0x1c00980210012 0x3a004c003000a 0x1f400480490146 0x4c00280070042)) (q (w 0xac04380058006 0xc52e899c800f 0x1600380050013 0x235c52e806b14bd) (w 0x85c0158a4a800f 0x1400388d714ba 0x4240c740078006 0x26c46b8a5d132e)))) (q (q (q (w 0xc00280070182 0x3cc0cc829e800b 0x9c00580350062 0x1c018819a800f) (w 0x6045254007804e 0x2c0038a5d001f 0x86c00040078006 0x43c06382d1110a)) (q (w 0x22404d81d7012e 0xc0038059000a 0x138c11288268003 0x43c23383e30432) (w 0x12c03e80a7012e 0x150c041873d1122 0x1e8a005c00314ba 0x15407f85d90126))) (q (q (w 0x161c01c806109b6 0xd9415880ab05ae 0x19d448680cd0f9a 0xa7c0ce822501ce) (w 0x6cc025800b030a 0x1734366873d1122 0x1f40418059000a 0x2974000854300ca)) (q (w 0x400780070006 0x21a000c00314ba 0x4001800700b2 0x2c00480008017) (w 0x1452e85cd001a 0x6001800700b2 0x40018059020d 0x14c5254001800e)))))))) (q (q (q (w 0x1400088d7132e 0x142000c00314ba 0xc063808500ce 0x35c02040058002) (w 0xc52e80050122 0x2440cc40058002 0x10c0018a5d0112 0x940ab40098002)) (q (w 0x204038400b810a 0x140eb810f0016 0x4001800700b2 0x1c02c81070112) (w 0x35c39e40058006 0x297400280910106 0x401e80010006 0x1f9c10b8976800b))) (q (q (w 0x22400481c90176 0x407a8a5d009e 0x1e001800511ae 0x1b34196803f00ad) (w 0x1446b800701c2 0xc52e800101ea 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h56 h59 h61 h73 h95 h97 h109 h111 h123 h125 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1178 u88 88),Z2368,Z3928⟩,⟨Z341,Z1490,(R Z2748 u125 125),(R Z4031 u23 23)⟩,⟨Z617,(R u109 Z1887 109),(R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127),Z617⟩,⟨Z821,(R u98 Z2151 98),Z3716,Z821⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1305 18),(R Z2484 u111 111),Z3950⟩,⟨(R u1 Z408 1),(R u32 (R u24 Z1617 24) 32),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4056⟩,⟨(R Z665 u73 73),(R u98 Z1943 98),Z3439,(R Z665 u73 73)⟩,⟨(R u82 Z909 82),(R (R Z2221 u111 111) u123 123),Z3774,(R u82 Z909 82)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1367 u31 31) u59 59),Z2594,Z3972⟩,⟨Z524,Z1777,Z3001,Z4105⟩,⟨Z724,Z2011,Z3559,Z724⟩,⟨Z962,Z2255,Z3860,Z962⟩⟩,⟨⟨(R Z294 u66 66),Z1424,(R u56 Z2653 56),Z4007⟩,⟨(R Z560 u73 73),(R u98 Z1826 98),(R Z3120 u123 123),(R Z4151 u126 126)⟩,⟨(R u32 Z783 32),(R Z2062 u120 120),Z3632,(R u32 Z783 32)⟩,⟨Z1065,(R u109 Z2311 109),(R Z3902 u8 8),Z1065⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),Z1235,Z2446,Z3934⟩,⟨Z345,(R (R Z1499 u95 95) u125 125),Z2753,Z4036⟩,⟨Z621,(R u109 Z1898 109),Z3318,Z621⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2160 98),Z3724,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z139,(R u82 Z1322 82),Z2513,Z3955⟩,⟨(R u1 Z423 1),(R u34 (R u1 Z1668 1) 34),Z2948,Z4060⟩,⟨Z698,(R u98 Z1950 98),Z3463,Z698⟩,⟨(R u82 (R Z916 u66 66) 82),Z2226,Z3791,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1381,(R (R Z2619 u55 55) u59 59),Z3979⟩,⟨Z531,Z1781,(R (R Z3092 u59 59) u64 64),(R Z4113 u126 126)⟩,⟨(R (R Z749 u31 31) u47 47),(R u56 Z2019 56),Z3575,(R (R Z749 u31 31) u47 47)⟩,⟨Z967,Z2259,Z3866,Z967⟩⟩,⟨⟨Z318,Z1436,Z2693,(R Z4015 u126 126)⟩,⟨Z588,(R u98 Z1836 98),(R u63 (R u61 Z3126 61) 63),Z4159⟩,⟨Z790,(R Z2089 u45 45),Z3641,Z790⟩,⟨Z1072,(R (R (R u109 Z2326 109) u111 111) u125 125),(R Z3909 u8 8),Z1072⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1265,(R (R Z2459 u47 47) u64 64),(R Z3939 u126 126)⟩,⟨Z386,(R u32 Z1504 32),(R u127 Z2843 127),Z4043⟩,⟨(R u109 Z648 109),(R u34 Z1911 34),Z3327,(R u109 Z648 109)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2193 u47 47) u59 59),Z3760,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z175,(R u82 Z1329 82),(R Z2539 u97 97),(R Z3960 u126 126)⟩,⟨Z498,(R u98 Z1735 98),(R (R Z2961 u123 123) u125 125),Z4079⟩,⟨Z711,(R (R Z1982 u47 47) u55 55),Z3489,Z711⟩,⟨(R (R Z940 u20 20) u23 23),Z2230,Z3826,(R (R Z940 u20 20) u23 23)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1393 u95 95) u123 123),Z2633,Z3984⟩,⟨Z546,Z1791,Z3108,Z4122⟩,⟨(R (R Z773 u95 95) u111 111),Z2041,Z3613,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1012 82),Z2266,Z3875,(R u82 Z1012 82)⟩⟩,⟨⟨Z330,(R Z1446 u96 96),(R u61 Z2708 61),(R Z4020 u23 23)⟩,⟨Z599,(R u98 Z1840 98),(R u63 (R u61 Z3139 61) 63),(R Z4167 u126 126)⟩,⟨Z805,(R u109 Z2102 109),Z3670,Z805⟩,⟨(R u82 Z1109 82),Z2342,(R Z3916 u8 8),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1285 u73 73),Z2477,Z3944⟩,⟨(R Z402 u88 88),Z1532,(R u127 Z2850 127),(R Z4049 u126 126)⟩,⟨Z658,(R u98 Z1936 98),Z3337,Z658⟩,⟨(R u82 Z902 82),Z2205,Z3764,(R u82 Z902 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1349,(R u98 (R u82 Z2577 82) 98),Z3965⟩,⟨Z513,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2978,Z4093⟩,⟨Z719,(R Z2006 u111 111),Z3496,Z719⟩,⟨Z952,Z2250,Z3831,Z952⟩⟩,⟨⟨Z287,(R u32 Z1401 32),(R Z2645 u123 123),Z3994⟩,⟨Z556,(R Z1795 u97 97),Z3114,Z4139⟩,⟨Z777,Z2052,Z3617,Z777⟩,⟨Z1053,Z2271,(R Z3897 u8 8),Z1053⟩⟩,⟨⟨Z334,(R u61 Z1466 61),Z2738,(R Z4026 u23 23)⟩,⟨Z613,(R Z1877 u45 45),(R u61 Z3187 61),Z613⟩,⟨Z812,(R u34 Z2128 34),Z3686,Z812⟩,⟨Z1167,(R u109 Z2357 109),Z3921,Z1167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1179 u88 88) u95 95),Z2370,Z3929⟩,⟨Z342,(R (R Z1495 u95 95) u125 125),(R Z2750 u125 125),(R Z4032 u23 23)⟩,⟨Z618,(R u109 Z1892 109),(R u127 Z3296 127),Z618⟩,⟨(R Z824 u96 96),(R u98 Z2152 98),Z3719,(R Z824 u96 96)⟩⟩,⟨⟨(R u65 Z128 65),Z1311,(R Z2485 u111 111),Z3952⟩,⟨(R u1 Z411 1),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2912,Z4057⟩,⟨Z671,(R u98 Z1944 98),Z3445,Z671⟩,⟨(R u82 Z910 82),(R (R Z2222 u111 111) u123 123),Z3784,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1369,Z2604,Z3974⟩,⟨Z525,Z1778,(R Z3016 u126 126),Z4107⟩,⟨Z735,(R u56 Z2014 56),Z3560,Z735⟩,⟨Z963,Z2256,Z3861,Z963⟩⟩,⟨⟨(R Z298 u66 66),Z1428,(R Z2671 u20 20),Z4008⟩,⟨(R Z561 u73 73),(R u98 Z1827 98),(R Z3121 u123 123),(R Z4152 u126 126)⟩,⟨Z784,(R Z2063 u120 120),Z3635,Z784⟩,⟨Z1069,(R u109 Z2320 109),(R Z3904 u8 8),Z1069⟩⟩⟩,⟨⟨⟨Z88,Z1238,Z2448,Z3935⟩,⟨Z346,Z1500,(R u56 Z2767 56),Z4038⟩,⟨(R Z643 u45 45),(R Z1901 u97 97),Z3321,(R Z643 u45 45)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2161 98),Z3756,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z172,(R u82 Z1323 82),Z2525,Z3956⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1669 1) 34),Z2958,Z4062⟩,⟨Z702,Z1955,Z3464,Z702⟩,⟨Z917,Z2227,Z3792,Z917⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1389 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),(R Z3980 u126 126)⟩,⟨Z543,Z1782,(R (R Z3093 u59 59) u64 64),Z4115⟩,⟨(R (R Z750 u31 31) u47 47),(R u56 Z2025 56),Z3577,(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z998 82),Z2261,Z3868,(R u82 Z998 82)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z1440,(R Z2696 u120 120),(R Z4016 u126 126)⟩,⟨Z590,(R u98 Z1837 98),(R u63 (R u61 Z3128 61) 63),Z4160⟩,⟨(R u32 Z793 32),(R u109 Z2091 109),Z3661,(R u32 Z793 32)⟩,⟨Z1074,(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z3910 u8 8),Z1074⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1268,(R (R Z2460 u47 47) u64 64),Z3940⟩,⟨Z392,(R u32 Z1512 32),(R u127 Z2846 127),Z4044⟩,⟨Z652,(R u34 Z1916 34),Z3328,Z652⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2195 u47 47) u59 59),Z3761,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z176,(R u82 Z1331 82),(R u34 (R u18 Z2551 18) 34),Z3962⟩,⟨(R (R Z509 u66 66) u73 73),(R u98 Z1736 98),(R (R Z2964 u123 123) u125 125),Z4081⟩,⟨Z713,(R (R Z1983 u47 47) u55 55),Z3491,Z713⟩,⟨Z948,Z2231,Z3828,Z948⟩⟩,⟨⟨Z244,Z1394,Z2636,Z3985⟩,⟨Z547,Z1792,Z3109,(R Z4123 u126 126)⟩,⟨(R (R Z774 u95 95) u111 111),Z2042,Z3614,(R (R Z774 u95 95) u111 111)⟩,⟨(R Z1021 u88 88),Z2267,Z3881,(R Z1021 u88 88)⟩⟩,⟨⟨Z331,Z1447,Z2727,(R Z4022 u23 23)⟩,⟨Z601,(R u98 Z1841 98),(R u61 Z3183 61),Z601⟩,⟨Z807,(R (R Z2114 u73 73) u97 97),Z3680,Z807⟩,⟨(R u82 Z1119 82),Z2343,(R (R Z3917 u8 8) u126 126),(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1288,Z2478,Z3945⟩,⟨(R Z403 u88 88),Z1534,(R u127 Z2852 127),Z4051⟩,⟨(R u109 Z659 109),(R u98 Z1937 98),Z3339,(R u109 Z659 109)⟩,⟨(R u82 Z903 82),Z2211,Z3765,(R u82 Z903 82)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1363 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z3967⟩,⟨Z518,Z1746,Z2990,Z4099⟩,⟨Z720,(R Z2008 u111 111),Z3500,Z720⟩,⟨Z953,Z2252,Z3847,Z953⟩⟩,⟨⟨Z288,Z1404,(R Z2646 u123 123),Z3996⟩,⟨Z557,(R Z1796 u97 97),Z3115,(R Z4140 u126 126)⟩,⟨Z778,Z2055,Z3618,Z778⟩,⟨Z1058,Z2273,(R Z3899 u8 8),Z1058⟩⟩,⟨⟨Z335,Z1478,Z2739,(R Z4027 u23 23)⟩,⟨Z614,(R u109 Z1880 109),Z3194,Z614⟩,⟨Z814,(R u34 Z2131 34),Z3688,Z814⟩,⟨Z1168,(R u109 Z2359 109),(R Z3922 u23 23),Z1168⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1180 u88 88) u95 95),(R Z2381 u126 126),Z3931⟩,⟨Z343,(R (R Z1496 u95 95) u125 125),(R Z2751 u125 125),(R (R Z4033 u23 23) u126 126)⟩,⟨Z619,(R u109 Z1893 109),(R (R (R Z3316 u96 96) u120 120) u126 126),Z619⟩,⟨(R Z827 u96 96),(R u98 Z2154 98),Z3721,(R Z827 u96 96)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1316 82),(R Z2486 u111 111),Z3953⟩,⟨(R u1 Z414 1),(R u34 (R u1 Z1663 1) 34),Z2946,Z4058⟩,⟨Z677,(R u98 Z1948 98),Z3458,Z677⟩,⟨(R u82 Z912 82),Z2223,Z3787,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1370,(R (R Z2615 u55 55) u59 59),Z3975⟩,⟨Z529,Z1779,(R Z3017 u126 126),Z4109⟩,⟨(R (R Z747 u31 31) u47 47),Z2016,Z3566,(R (R Z747 u31 31) u47 47)⟩,⟨Z964,Z2257,Z3863,Z964⟩⟩,⟨⟨Z300,Z1429,Z2681,Z4012⟩,⟨(R Z562 u73 73),(R u98 Z1828 98),(R Z3122 u123 123),Z4153⟩,⟨(R u32 Z787 32),Z2064,Z3637,(R u32 Z787 32)⟩,⟨Z1070,(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z3906 u8 8),Z1070⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1260,(R (R Z2456 u47 47) u64 64),Z3937⟩,⟨Z380,(R u32 Z1501 32),Z2789,Z4039⟩,⟨Z646,Z1905,Z3324,Z646⟩,⟨(R u82 (R u65 Z859 65) 82),Z2170,Z3758,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z173,(R u82 Z1325 82),(R Z2537 u97 97),Z3958⟩,⟨Z478,(R u34 Z1723 34),(R (R Z2959 u123 123) u125 125),Z4063⟩,⟨Z704,Z1958,Z3467,Z704⟩,⟨Z937,Z2228,Z3799,Z937⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1390 u95 95) u123 123),Z2623,(R Z3981 u23 23)⟩,⟨Z544,Z1789,(R (R Z3094 u59 59) u64 64),Z4117⟩,⟨Z752,(R u56 Z2028 56),Z3578,Z752⟩,⟨(R u82 Z1000 82),Z2262,Z3873,(R u82 Z1000 82)⟩⟩,⟨⟨Z328,(R Z1441 u96 96),(R Z2699 u120 120),(R Z4017 u23 23)⟩,⟨Z594,(R u98 Z1838 98),(R u63 (R u61 Z3135 61) 63),(R Z4161 u126 126)⟩,⟨(R u32 Z796 32),Z2093,Z3665,(R u32 Z796 32)⟩,⟨(R u82 Z1107 82),Z2329,(R Z3911 u8 8),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1274,Z2473,Z3942⟩,⟨(R Z400 u88 88),(R u32 Z1513 32),(R u127 Z2847 127),Z4045⟩,⟨(R u109 Z653 109),(R u34 Z1922 34),Z3333,(R u109 Z653 109)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R (R Z2196 u47 47) u59 59),Z3762,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22)⟩⟩,⟨⟨Z184,(R u82 Z1332 82),(R u34 (R u18 Z2557 18) 34),(R Z3963 u23 23)⟩,⟨(R (R Z510 u66 66) u73 73),(R u98 Z1737 98),Z2965,Z4085⟩,⟨Z715,(R (R Z1984 u47 47) u55 55),Z3493,Z715⟩,⟨Z949,Z2233,Z3829,Z949⟩⟩,⟨⟨Z275,(R u32 Z1395 32),(R Z2641 u123 123),Z3986⟩,⟨Z548,(R Z1793 u97 97),Z3110,Z4135⟩,⟨(R (R Z775 u95 95) u111 111),Z2044,Z3615,(R (R Z775 u95 95) u111 111)⟩,⟨Z1051,Z2268,(R Z3895 u8 8),Z1051⟩⟩,⟨⟨Z332,(R u61 Z1454 61),Z2729,(R Z4023 u23 23)⟩,⟨Z606,Z1850,(R u61 Z3184 61),Z606⟩,⟨Z808,(R u34 Z2119 34),Z3683,Z808⟩,⟨(R u82 Z1120 82),Z2345,Z3918,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1302 18),(R Z2482 u111 111),Z3947⟩,⟨(R Z404 u88 88),(R (R Z1548 u96 96) u126 126),(R u56 Z2871 56),Z4053⟩,⟨(R u109 Z660 109),(R u98 Z1938 98),Z3388,(R u109 Z660 109)⟩,⟨(R u82 Z906 82),(R (R Z2217 u111 111) u123 123),Z3769,(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),Z3969⟩,⟨Z519,Z1752,Z2994,(R Z4101 u126 126)⟩,⟨Z721,(R Z2009 u111 111),Z3501,Z721⟩,⟨Z960,Z2253,Z3854,Z960⟩⟩,⟨⟨Z289,(R u32 Z1413 32),Z2647,Z4000⟩,⟨Z558,Z1799,(R Z3118 u123 123),Z4143⟩,⟨(R u32 Z780 32),(R Z2060 u120 120),Z3619,(R u32 Z780 32)⟩,⟨Z1063,(R u109 Z2307 109),(R (R Z3900 u8 8) u23 23),Z1063⟩⟩,⟨⟨Z336,Z1479,Z2745,(R Z4028 u23 23)⟩,⟨Z615,Z1881,(R Z3203 u64 64),Z615⟩,⟨Z816,(R u98 Z2145 98),Z3703,Z816⟩,⟨(R (R Z1176 u88 88) u95 95),(R u109 Z2362 109),Z3923,(R (R Z1176 u88 88) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z1181 u95 95),Z2435,Z3933⟩,⟨Z344,(R (R Z1497 u95 95) u125 125),(R Z2752 u125 125),Z4034⟩,⟨Z620,Z1894,Z3317,Z620⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2157 98),Z3722,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1319 82),Z2488,Z3954⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1666 1) 34),Z2947,Z4059⟩,⟨Z694,(R u98 Z1949 98),Z3460,Z694⟩,⟨(R u82 Z914 82),Z2224,Z3789,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1375,(R (R Z2616 u55 55) u59 59),Z3976⟩,⟨Z530,Z1780,Z3071,Z4112⟩,⟨(R (R Z748 u31 31) u47 47),(R u56 Z2017 56),Z3572,(R (R Z748 u31 31) u47 47)⟩,⟨Z966,Z2258,Z3864,Z966⟩⟩,⟨⟨Z315,Z1430,Z2682,Z4014⟩,⟨(R Z564 u73 73),(R u98 Z1829 98),(R u63 (R u61 Z3125 61) 63),(R Z4157 u126 126)⟩,⟨(R u32 Z789 32),Z2068,Z3639,(R u32 Z789 32)⟩,⟨Z1071,(R (R (R u109 Z2325 109) u111 111) u125 125),(R Z3907 u8 8),Z1071⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1262,(R (R Z2458 u47 47) u64 64),Z3938⟩,⟨Z383,(R u32 Z1503 32),(R (R Z2805 u120 120) u126 126),Z4041⟩,⟨Z647,(R u34 Z1910 34),Z3325,Z647⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2191 u47 47) u59 59),Z3759,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z174,(R u82 Z1328 82),(R Z2538 u97 97),Z3959⟩,⟨Z497,(R u34 (R Z1729 u2 2) 34),(R (R Z2960 u123 123) u125 125),(R Z4064 u126 126)⟩,⟨Z710,(R (R Z1979 u47 47) u55 55),Z3488,Z710⟩,⟨(R (R Z938 u20 20) u23 23),Z2229,Z3823,(R (R Z938 u20 20) u23 23)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1392 u95 95) u123 123),Z2624,(R Z3982 u23 23)⟩,⟨Z545,Z1790,(R (R Z3096 u59 59) u64 64),Z4119⟩,⟨(R Z772 u111 111),Z2039,Z3579,(R Z772 u111 111)⟩,⟨(R u82 Z1011 82),Z2265,Z3874,(R u82 Z1011 82)⟩⟩,⟨⟨Z329,(R Z1442 u96 96),Z2700,(R Z4018 u23 23)⟩,⟨Z597,(R u98 Z1839 98),(R u63 (R u61 Z3137 61) 63),(R Z4166 u126 126)⟩,⟨Z804,(R u109 Z2096 109),Z3668,Z804⟩,⟨(R u82 Z1108 82),Z2341,(R Z3913 u8 8),(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1282 u73 73),Z2475,(R Z3943 u23 23)⟩,⟨Z401,(R u32 Z1516 32),(R u127 Z2849 127),Z4048⟩,⟨(R u109 Z654 109),(R u98 Z1932 98),Z3335,(R u109 Z654 109)⟩,⟨(R u82 Z901 82),Z2198,Z3763,(R u82 Z901 82)⟩⟩,⟨⟨Z185,Z1341,(R u34 (R u18 Z2561 18) 34),Z3964⟩,⟨Z512,(R u98 Z1739 98),Z2977,Z4091⟩,⟨Z716,(R Z2005 u111 111),Z3495,Z716⟩,⟨Z950,Z2242,Z3830,Z950⟩⟩,⟨⟨Z283,(R u32 Z1400 32),(R Z2642 u123 123),Z3991⟩,⟨Z555,(R Z1794 u97 97),Z3112,Z4136⟩,⟨(R (R Z776 u95 95) u111 111),Z2046,Z3616,(R (R Z776 u95 95) u111 111)⟩,⟨Z1052,Z2269,(R Z3896 u8 8),Z1052⟩⟩,⟨⟨Z333,(R u61 Z1457 61),Z2732,(R Z4025 u23 23)⟩,⟨Z612,Z1852,(R u61 Z3185 61),Z612⟩,⟨Z810,(R u34 Z2125 34),Z3684,Z810⟩,⟨(R u82 Z1121 82),(R u109 Z2356 109),Z3919,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1303 18),(R Z2483 u111 111),Z3949⟩,⟨(R Z405 u88 88),(R (R Z1552 u96 96) u126 126),(R u56 (R u24 Z2878 24) 56),Z4054⟩,⟨(R u109 Z664 109),(R u98 Z1942 98),Z3434,(R u109 Z664 109)⟩,⟨(R u82 Z907 82),(R (R Z2219 u111 111) u123 123),Z3773,(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),Z3970⟩,⟨Z522,Z1763,Z2995,Z4103⟩,⟨Z723,(R Z2010 u111 111),Z3505,Z723⟩,⟨Z961,Z2254,Z3858,Z961⟩⟩,⟨⟨Z293,Z1423,(R u56 Z2652 56),Z4005⟩,⟨(R Z559 u73 73),(R u34 Z1813 34),(R Z3119 u123 123),Z4144⟩,⟨Z781,(R Z2061 u120 120),Z3620,Z781⟩,⟨Z1064,(R u109 Z2309 109),(R Z3901 u8 8),Z1064⟩⟩,⟨⟨Z340,Z1481,(R Z2747 u125 125),(R Z4029 u23 23)⟩,⟨Z616,(R u109 Z1886 109),(R u127 Z3250 127),Z616⟩,⟨Z818,(R u98 Z2148 98),Z3706,Z818⟩,⟨(R (R Z1177 u88 88) u95 95),(R u109 Z2364 109),Z3924,(R (R Z1177 u88 88) u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
