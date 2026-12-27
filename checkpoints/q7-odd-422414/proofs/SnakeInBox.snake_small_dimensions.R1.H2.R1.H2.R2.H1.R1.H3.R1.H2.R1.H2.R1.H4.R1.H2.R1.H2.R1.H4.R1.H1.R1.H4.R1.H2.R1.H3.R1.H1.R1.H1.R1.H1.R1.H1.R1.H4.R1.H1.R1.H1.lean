import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2076587 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 598087) (lf 3547567) (lf 141838208024582)) (node (lf 3691175943) (lf 14832804051) (lf 138548935098396) (lf 3691175943)) (node (lf 1532075) (lf 136355080093896) (lf 1532075) (lf 1532075)) (node (lf 100617260679318) (lf 2039929) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 84122371432583) (lf 14564270217) (lf 3391835) (lf 84122371432583)) (node (lf 7969822190145161576596) (lf 5973385241) (lf 1917034) (lf 7969822190145161576596)) (node (lf 1548429) (lf 16175177963) (lf 1548429) (lf 1548429)) (node (lf 136352328261814) (lf 14020102025498287898684) (lf 136352328261814) (lf 136352328261814))) (node (node (lf 9731940491) (lf 14832738507) (lf 3375473) (lf 9731940491)) (node (lf 8117414157133615939724) (lf 8389369885) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1450129) (lf 111225898279995991998988336) (lf 1450129) (lf 1450129)) (node (lf 35738222026781) (lf 8658034753) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 10403094675) (lf 12396716465226405969936) (lf 3359103) (lf 10403094675)) (node (lf 12953329817) (lf 13208364209366475784230) (lf 12953329817) (lf 12953329817)) (node (lf 133053122240658) (lf 133605898215603) (lf 133053122240658) (lf 133053122240658)) (node (lf 96718788228421268288241712) (lf 3326245) (lf 96718788228421268288241712) (lf 96718788228421268288241712)))) (node (node (node (lf 9799024774) (lf 5973352521) (lf 3342661) (lf 9799024774)) (node (lf 100615582834823) (lf 14564368533) (lf 128655075131446) (lf 100615582834823)) (node (lf 15772115115) (lf 59930564976683) (lf 15772115115) (lf 15772115115)) (node (lf 35737953558553) (lf 13872528070710125068344) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 1138699) (lf 876619) (lf 3309923) (lf 1138699)) (node (lf 3959660571) (lf 12691900403601361141784) (lf 2064508) (lf 3959660571)) (node (lf 11879669927) (lf 16175177933) (lf 11879669927) (lf 11879669927)) (node (lf 32439015923739) (lf 139104597410012) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 9731956875) (lf 15906513101) (lf 3391859) (lf 9731956875)) (node (lf 1269911) (lf 1859683) (lf 1269911) (lf 1269911)) (node (lf 16174686353) (lf 132506990739664) (lf 16174686353) (lf 16174686353)) (node (lf 68723839311901) (lf 3260675) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 12013723795) (lf 114912656949392) (lf 3473791) (lf 12013723795)) (node (lf 1368103) (lf 127558852591782) (lf 1368103) (lf 1368103)) (node (lf 1499191) (lf 133605831098546) (lf 1499191) (lf 1499191)) (node (lf 96718788228420168508112928) (lf 3408183) (lf 96718788228420168508112928) (lf 96718788228420168508112928)))) (node (node (node (lf 11208302727) (lf 14027399367) (lf 3457359) (lf 11208302727)) (node (lf 31338296188951) (lf 5973368855) (lf 1523770) (lf 31338296188951)) (node (lf 129205167022219) (lf 130307900334251) (lf 129205167022219) (lf 129205167022219)) (node (lf 35737953542169) (lf 136905574121656) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 2885902347) (lf 13691871370) (lf 3424615) (lf 2885902347)) (node (lf 10537361547) (lf 119311240331416) (lf 138554169589866) (lf 10537361547)) (node (lf 11812552870) (lf 7584211047) (lf 11812552870) (lf 11812552870)) (node (lf 11584834533905444192282) (lf 1056879) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 1171591) (lf 7449698375) (lf 3375481) (lf 1171591)) (node (lf 1318945) (lf 133606435250403) (lf 1318945) (lf 1318945)) (node (lf 63225878470707) (lf 1990771) (lf 63225878470707) (lf 63225878470707)) (node (lf 16980091067) (lf 3449251) (lf 16980091067) (lf 16980091067))) (node (node (lf 7748434236364146507923) (lf 942163) (lf 100065759117336) (lf 7748434236364146507923)) (node (lf 15503646887) (lf 66527500755017) (lf 15503646887) (lf 15503646887)) (node (lf 11437260579666835947542) (lf 139104933028083) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 106115489988768) (lf 3359035) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 11208417415) (lf 14564335817) (lf 3473751) (lf 11208417415)) (node (lf 48932092911641) (lf 188022394503190) (lf 1572928) (lf 48932092911641)) (node (lf 1941675) (lf 129207784521898) (lf 1941675) (lf 1941675)) (node (lf 136902151184567) (lf 68727329366109) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 11476885643) (lf 7315497035) (lf 3359083) (lf 11476885643)) (node (lf 1286173) (lf 190221686226970) (lf 1286173) (lf 1286173)) (node (lf 1450033) (lf 909415) (lf 1450033) (lf 1450033)) (node (lf 103366643826842) (lf 8658067577) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 7674638256168252850316) (lf 1504262753647902734) (lf 3187075) (lf 7674638256168252850316)) (node (lf 10805813401) (lf 1892455) (lf 10805813401) (lf 10805813401)) (node (lf 133602945163411) (lf 1666395641519685682) (lf 133602945163411) (lf 133602945163411)) (node (lf 4362592315) (lf 3383707) (lf 4362592315) (lf 4362592315))) (node (node (lf 1677910035) (lf 6241853525) (lf 102265050841116) (lf 1677910035)) (node (lf 7046832169) (lf 132506789404873) (lf 7046832169) (lf 7046832169)) (node (lf 100617327796375) (lf 138555110105330) (lf 100617327796375) (lf 100617327796375)) (node (lf 1745097) (lf 3522875) (lf 1745097) (lf 1745097))))) (node (node (node (node (lf 1138823) (lf 843847) (lf 3178821) (lf 1138823)) (node (lf 10268893331) (lf 16443416787) (lf 102266795671606) (lf 10268893331)) (node (lf 1400971) (lf 136355549880520) (lf 1400971) (lf 1400971)) (node (lf 1515577) (lf 66528306077785) (lf 1515577) (lf 1515577))) (node (node (lf 110511187435657) (lf 15638012041) (lf 3490139) (lf 110511187435657)) (node (lf 7969822190145161576584) (lf 8120901705) (lf 1966192) (lf 7969822190145161576584)) (node (lf 1941693) (lf 16980484331) (lf 1941693) (lf 1941693)) (node (lf 136351858475160) (lf 139104664527069) (lf 136351858475160) (lf 136351858475160))) (node (node (lf 10537246859) (lf 15906480331) (lf 3457393) (lf 10537246859)) (node (lf 1319067) (lf 139103053717661) (lf 1319067) (lf 1319067)) (node (lf 1974449) (lf 111225898279995991730552880) (lf 1974449) (lf 1974449)) (node (lf 68723839311931) (lf 8657969217) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 12013707411) (lf 132505178579089) (lf 3383707) (lf 12013707411)) (node (lf 12953329809) (lf 128108608643239) (lf 12953329809) (lf 12953329809)) (node (lf 133053390676114) (lf 134156727894226) (lf 133053390676114) (lf 133053390676114)) (node (lf 96718788228421268288241696) (lf 3309867) (lf 96718788228421268288241696) (lf 96718788228421268288241696)))) (node (node (node (lf 1543626759) (lf 7047094345) (lf 3490121) (lf 1543626759)) (node (lf 12282159251) (lf 16443482325) (lf 131953610063926) (lf 12282159251)) (node (lf 12550758539) (lf 13355938164705535475786) (lf 12550758539) (lf 12550758539)) (node (lf 66524816023607) (lf 13872528070709319761976) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 1812062219) (lf 614411) (lf 3342691) (lf 1812062219)) (node (lf 3959644179) (lf 136903762026649) (lf 128658296356966) (lf 3959644179)) (node (lf 11879669903) (lf 16980484301) (lf 11879669903) (lf 11879669903)) (node (lf 11584834534455804051498) (lf 139104597409980) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 9731956871) (lf 15906611405) (lf 3424627) (lf 9731956871)) (node (lf 1269903) (lf 63229100089443) (lf 1269903) (lf 1269903)) (node (lf 16174817457) (lf 132506990739632) (lf 16174817457) (lf 16174817457)) (node (lf 12953559227) (lf 3293443) (lf 12953559227) (lf 12953559227))) (node (node (lf 12013756563) (lf 1728595) (lf 3506559) (lf 12013756563)) (node (lf 56628540153895) (lf 127008761233574) (lf 56628540153895) (lf 56628540153895)) (node (lf 31339772796951) (lf 2007157) (lf 31339772796951) (lf 31339772796951)) (node (lf 106115557171361) (lf 3424567) (lf 106115557171361) (lf 106115557171361)))) (node (node (node (lf 10134610055) (lf 14564270279) (lf 3490127) (lf 10134610055)) (node (lf 48930482233367) (lf 5973270551) (lf 128655343566906) (lf 48930482233367)) (node (lf 1450155) (lf 129758144512202) (lf 1450155) (lf 1450155)) (node (lf 35737953443865) (lf 136905573990584) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 10403045515) (lf 1679437) (lf 3457383) (lf 10403045515)) (node (lf 12550643867) (lf 5570650139) (lf 138554572243056) (lf 12550643867)) (node (lf 11812552846) (lf 925807) (lf 11812552846) (lf 11812552846)) (node (lf 103916399583387) (lf 1056831) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 44532435656719) (lf 1504262754050588742) (lf 3424633) (lf 44532435656719)) (node (lf 35736342732825) (lf 15705358563) (lf 35736342732825) (lf 35736342732825)) (node (lf 11289668611578937106450) (lf 64329148424243) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 12953559197) (lf 3482023) (lf 12953559197) (lf 12953559197))) (node (node (lf 86321931657363) (lf 679955) (lf 105563317338136) (lf 86321931657363)) (node (lf 15503515783) (lf 66527500754985) (lf 15503515783) (lf 15503515783)) (node (lf 11437260579666835849238) (lf 136905641320661) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 106115221553312) (lf 3391803) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 13356032135) (lf 15638077641) (lf 3490135) (lf 13356032135)) (node (lf 84122774184073) (lf 188021991850006) (lf 131954281152576) (lf 84122774184073)) (node (lf 1548465) (lf 1941613) (lf 1548465) (lf 1548465)) (node (lf 136901614297241) (lf 14020102025498824900700) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 13624369291) (lf 6241787981) (lf 3391851) (lf 13624369291)) (node (lf 6936696433977169445004) (lf 190221015138330) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35737416572945) (lf 62129722499121) (lf 35737416572945) (lf 35737416572945)) (node (lf 103366643761306) (lf 8658067569) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 1204243) (lf 1712209) (lf 3375485) (lf 1204243)) (node (lf 10805813393) (lf 13208364209916567371846) (lf 10805813393) (lf 10805813393)) (node (lf 133603213598867) (lf 1666395090623021106) (lf 133603213598867) (lf 133603213598867)) (node (lf 4362592311) (lf 3424519) (lf 4362592311) (lf 4362592311))) (node (node (lf 1677910023) (lf 7852466261) (lf 1277980) (lf 1677910023)) (node (lf 1400875) (lf 136904835915977) (lf 1400875) (lf 1400875)) (node (lf 101167352135846) (lf 136355885498580) (lf 101167352135846) (lf 101167352135846)) (node (lf 1745101) (lf 3350935) (lf 1745101) (lf 1745101))))) (node (node (node (node (lf 1204359) (lf 581639) (lf 3227973) (lf 1204359)) (node (lf 10268893319) (lf 14832836821) (lf 105565330604086) (lf 10268893319)) (node (lf 1925291) (lf 1925227) (lf 1925291) (lf 1925291)) (node (lf 35737953558581) (lf 13872528070710125199448) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 109960827576454) (lf 1663051) (lf 3318163) (lf 109960827576454)) (node (lf 7969822190145161560200) (lf 5973286937) (lf 1982578) (lf 7969822190145161560200)) (node (lf 1941645) (lf 15906726093) (lf 1941645) (lf 1941645)) (node (lf 136352328261784) (lf 139104664527037) (lf 136352328261784) (lf 136352328261784))) (node (node (lf 10537279629) (lf 13758980237) (lf 3482023) (lf 10537279629)) (node (lf 1319063) (lf 139103053652125) (lf 1319063) (lf 1319063)) (node (lf 12953460881) (lf 132507057856689) (lf 12953460881) (lf 12953460881)) (node (lf 68723570860061) (lf 3162371) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 14161191059) (lf 132505178546321) (lf 3408255) (lf 14161191059)) (node (lf 106113677893785) (lf 127558852821190) (lf 106113677893785) (lf 106113677893785)) (node (lf 4094074931) (lf 134156727894194) (lf 4094074931) (lf 4094074931)) (node (lf 96718788228421268288176160) (lf 3277107) (lf 96718788228421268288176160) (lf 96718788228421268288176160)))) (node (node (node (lf 79187223900077411688054791) (lf 7047159881) (lf 3359055) (lf 79187223900077411688054791)) (node (lf 12282159239) (lf 16443416725) (lf 136351656640566) (lf 12282159239)) (node (lf 15772115115) (lf 13355938164705535279146) (lf 15772115115) (lf 15772115115)) (node (lf 66524279136297) (lf 136905641238713) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 2885804043) (lf 7181262859) (lf 3359079) (lf 2885804043)) (node (lf 3959644171) (lf 136903761928345) (lf 131956831289446) (lf 3959644171)) (node (lf 11879637135) (lf 1135039063399416012) (lf 11879637135) (lf 11879637135)) (node (lf 11584834534455804051482) (lf 139104597278908) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 1187983) (lf 14832738445) (lf 3342709) (lf 1187983)) (node (lf 1237135) (lf 194620672491619) (lf 1237135) (lf 1237135)) (node (lf 16174686353) (lf 132506990543024) (lf 16174686353) (lf 16174686353)) (node (lf 139101174472891) (lf 3326211) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 14161240211) (lf 696403) (lf 3539327) (lf 14161240211)) (node (lf 56628540137479) (lf 1908841) (lf 56628540137479) (lf 56628540137479)) (node (lf 31339772698647) (lf 68727597867123) (lf 31339772698647) (lf 31339772698647)) (node (lf 106115288670369) (lf 3506487) (lf 106115288670369) (lf 106115288670369)))) (node (node (node (lf 11208351879) (lf 15638012103) (lf 3244369) (lf 11208351879)) (node (lf 31337759301641) (lf 188022394601542) (lf 131953878499386) (lf 31337759301641)) (node (lf 1548459) (lf 129758144512170) (lf 1548459) (lf 1548459)) (node (lf 66524816023577) (lf 136904768684216) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 11476787339) (lf 5436448843) (lf 3506535) (lf 11476787339)) (node (lf 12550627475) (lf 190221686292554) (lf 12550627475) (lf 12550627475)) (node (lf 11812520078) (lf 7449960551) (lf 11812520078) (lf 11812520078)) (node (lf 102816351084699) (lf 909375) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 44533509398543) (lf 1504262754050588686) (lf 3449251) (lf 44533509398543)) (node (lf 35736342732817) (lf 16242229475) (lf 35736342732817) (lf 35736342732817)) (node (lf 102816619585683) (lf 63228563054643) (lf 102816619585683) (lf 102816619585683)) (node (lf 16980123837) (lf 3514795) (lf 16980123837) (lf 16980123837))) (node (node (lf 116558702747794) (lf 14228807826) (lf 1245208) (lf 116558702747794)) (node (lf 127005875298439) (lf 13282196222757367775272) (lf 127005875298439) (lf 127005875298439)) (node (lf 101717107957927) (lf 139104664576213) (lf 101717107957927) (lf 101717107957927)) (node (lf 178126521466952) (lf 3440955) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 7305658333200028598407) (lf 14027399305) (lf 3539287) (lf 7305658333200028598407)) (node (lf 6789122479188201341064) (lf 1777753) (lf 136352327729216) (lf 6789122479188201341064)) (node (lf 1450125) (lf 68727060930667) (lf 1450125) (lf 1450125)) (node (lf 136902151184537) (lf 14020102025498824900668) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 13624500363) (lf 7315529805) (lf 3457387) (lf 13624500363)) (node (lf 8117288054694580748428) (lf 1810525) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 62126769446929) (lf 111225898279995991999184976) (lf 62126769446929) (lf 62126769446929)) (node (lf 102816283967642) (lf 8658067521) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 3422773267) (lf 7583965261) (lf 3391869) (lf 3422773267)) (node (lf 12953329821) (lf 13208364209916567371814) (lf 12953329821) (lf 12953329821)) (node (lf 102266796662930) (lf 134706483716275) (lf 102266796662930) (lf 102266796662930)) (node (lf 4228341815) (lf 3178789) (lf 4228341815) (lf 4228341815))) (node (node (lf 3691192343) (lf 7852499029) (lf 128653330300956) (lf 3691192343)) (node (lf 58827831861259) (lf 136905372803273) (lf 58827831861259) (lf 58827831861259)) (node (lf 101167352135830) (lf 138554908754132) (lf 101167352135830) (lf 101167352135830)) (node (lf 14228750536) (lf 3375425) (lf 14228750536) (lf 14228750536))))) (node (node (node (node (lf 1204363) (lf 13423403142) (lf 3293509) (lf 1204363)) (node (lf 12282175639) (lf 16443449557) (lf 1490998) (lf 12282175639)) (node (lf 12550758539) (lf 59930565173291) (lf 12550758539) (lf 12550758539)) (node (lf 35737953558569) (lf 13872528070710125199416) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 109961364447366) (lf 630859) (lf 3514795) (lf 109961364447366)) (node (lf 1269787) (lf 8120901657) (lf 2031736) (lf 1269787)) (node (lf 1062952877965000844) (lf 16980517101) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1531963) (lf 139104664395965) (lf 1531963) (lf 1531963))) (node (node (lf 1171471) (lf 14832771277) (lf 3359091) (lf 1171471)) (node (lf 1319055) (lf 121510263619740) (lf 1319055) (lf 1319055)) (node (lf 16174817457) (lf 132506789224625) (lf 16174817457) (lf 16174817457)) (node (lf 68723839311925) (lf 3187075) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 10403111059) (lf 131955422757064) (lf 3441023) (lf 10403111059)) (node (lf 19596214312) (lf 127558852821158) (lf 19596214312) (lf 19596214312)) (node (lf 7852236853) (lf 134156727763122) (lf 7852236853) (lf 7852236853)) (node (lf 96718788228421268019740704) (lf 3359031) (lf 96718788228421268019740704) (lf 96718788228421268019740704)))) (node (node (node (lf 9597689991) (lf 99135754527527676485877768) (lf 3408207) (lf 9597689991)) (node (lf 1253401) (lf 5973368903) (lf 105565599039546) (lf 1253401)) (node (lf 15771984011) (lf 13355938164155175485482) (lf 15771984011) (lf 15771984011)) (node (lf 66524279136281) (lf 136905574121688) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 5033287691) (lf 15705145547) (lf 3408231) (lf 5033287691)) (node (lf 10537361555) (lf 136354006204616) (lf 131957099724906) (lf 10537361555)) (node (lf 11476983951) (lf 7584211051) (lf 11476983951) (lf 11476983951)) (node (lf 11584834534455803985946) (lf 139104060407996) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 1171595) (lf 15906480269) (lf 3252619) (lf 1171595)) (node (lf 87971266216078) (lf 194621209395299) (lf 87971266216078) (lf 87971266216078)) (node (lf 1466419) (lf 132506722107568) (lf 1466419) (lf 1466419)) (node (lf 12685107357) (lf 3350935) (lf 12685107357) (lf 12685107357))) (node (node (lf 14161436819) (lf 7718215763) (lf 1179664) (lf 14161436819)) (node (lf 12282290311) (lf 66528037642343) (lf 12282290311) (lf 12282290311)) (node (lf 11437260579666835947558) (lf 13724936101522781667380) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 106115490054320) (lf 3522871) (lf 106115490054320) (lf 106115490054320)))) (node (node (node (lf 13355835527) (lf 13490512009) (lf 3424599) (lf 13355835527)) (node (lf 48932092846103) (lf 188022394601494) (lf 138550948364346) (lf 48932092846103)) (node (lf 1400973) (lf 129758144315562) (lf 1400973) (lf 1400973)) (node (lf 106115288719513) (lf 2072701) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 13624270987) (lf 6241755211) (lf 3342697) (lf 13624270987)) (node (lf 12550627467) (lf 190221686292506) (lf 12550627467) (lf 12550627467)) (node (lf 11409866894) (lf 909419) (lf 11409866894) (lf 11409866894)) (node (lf 103366643826858) (lf 210015311740990) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 6493974569610265067656) (lf 1504262754050555918) (lf 3506553) (lf 6493974569610265067656)) (node (lf 35736342700049) (lf 16242262243) (lf 35736342700049) (lf 35736342700049)) (node (lf 133603213631667) (lf 1666395641519816786) (lf 133603213631667) (lf 133603213631667)) (node (lf 16980091037) (lf 3547567) (lf 16980091037) (lf 16980091037))) (node (node (lf 1237015) (lf 7852433491) (lf 136349643374616) (lf 1237015)) (node (lf 126456052375686) (lf 136905372803303) (lf 126456052375686) (lf 126456052375686)) (node (lf 101717107957911) (lf 139104933028053) (lf 101717107957911) (lf 101717107957911)) (node (lf 1679561) (lf 3506491) (lf 1679561) (lf 1679561)))) (node (node (node (lf 1122313) (lf 15638143177) (lf 3178841) (lf 1122313)) (node (lf 7969714099905612644488) (lf 8120901717) (lf 1884262) (lf 7969714099905612644488)) (node (lf 1941681) (lf 139104396091627) (lf 1941681) (lf 1941681)) (node (lf 105565532897432) (lf 14020102025498824769596) (lf 105565532897432) (lf 105565532897432))) (node (node (lf 7453250302387237781643) (lf 14027432139) (lf 3285391) (lf 7453250302387237781643)) (node (lf 8117414157133615939732) (lf 8389369933) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1581233) (lf 111225898279995991999184944) (lf 1581233) (lf 1581233)) (node (lf 1548349) (lf 8658034801) (lf 1548349) (lf 1548349))) (node (node (lf 10134659219) (lf 7583965201) (lf 3416479) (lf 10134659219)) (node (lf 10805780625) (lf 13208364209916567142438) (lf 10805780625) (lf 10805780625)) (node (lf 133053390700723) (lf 134706483585203) (lf 133053390700723) (lf 133053390700723)) (node (lf 1581121) (lf 3309861) (lf 1581121) (lf 1581121))) (node (node (lf 3691175955) (lf 14564368595) (lf 131951865233436) (lf 3691175955)) (node (lf 163831125205002) (lf 131957033582792) (lf 163831125205002) (lf 163831125205002)) (node (lf 101167352037526) (lf 138555110105300) (lf 101167352037526) (lf 101167352037526)) (node (lf 1630279) (lf 3522881) (lf 1630279) (lf 1630279))))))
set_option maxRecDepth 65536 in
private def p2076587 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129a25ac4630859 0xff225bc49f05de 0xf5c1ff44b988c6 0x114e22a845287ff) (w 0xeda25dc2d105c9 0x11421ecc3d908c2 0x118c23044bd88c6 0x130625a8450897f)) (q (w 0x10ca1f8c46307e1 0x130e170843387a6 0xedc25fc4bf08a1 0x12f625e83e6898b) (w 0x1184263c4630881 0x132e08681368993 0x133604480ef02fd 0x11b2267c46b076d))) (q (q (w 0x11fa268c3b707ae 0x76c241447f8382 0xcd425644d383b2 0x62c0b744d5865e) (w 0x13660e181e089af 0xc5a216c4c70859 0x136e09984c7806e 0x137608a81190755)) (q (w 0xd9a26fc2f70695 0x13c00444e186e2 0x13960ec81e489c7 0x104a273c4450821) (w 0xf441f54413884e 0xf561ea83f687a3 0x108a1f5c45f07e5 0xef425443d587aa)))) (q (q (q (w 0x119e23383b687e7 0x4c2268c4d107dd 0x118c1f344e981e2 0x105e22a841687cf) (w 0x754275c13f03e1 0x13be078818089db 0x129a278c45f08b9 0x13ce24384990316)) (q (w 0xf8227ac40303e9 0xe4a1e7c0e7079e 0x76c24343e186e2 0x51c0f744f78932) (w 0x13ee1b8836489f3 0x103227ec2d10629 0x117c210440d88c6 0x13fe1dc84a68843))) (q (q (w 0x129a280c3bf094d 0x10621e0c4990782 0x106614c82df0866 0x754281c14b03e1) (w 0x141e07882e88a0b 0x1202284c0f1026d 0x1182240c1c30382 0x11861db81e50972)) (q (w 0x128225cc2ef05bd 0x86c180450b8596 0x12ba286c34d0696 0x11aa287c3350662) (w 0x1404251446b884e 0x14460aa817c8a03 0x144e10c821f069d 0x12a21e9c3d30885))))) (q (q (q (q (w 0xc5a221c47b0582 0x10e228ac1150246 0x1154225443988c6 0x111e23184468897) (w 0x117c1f4446387fa 0x11641e245178892 0x146622f844888b3 0x10be224845f085d)) (q (w 0x92224c28900e9 0x88604e80a10442 0xf161e383c50001 0xf1e0b984bd0715) (w 0x12f609b81130269 0x62e0c4818b08ed 0xe7a1ebc3d707f1 0x38423a43f986da))) (q (q (w 0x129c0b484f3031e 0xd401b831888ef 0x147618f83148a37 0xea228fc13d0945) (w 0x111421e4521863e 0x46408f8132887b 0x45408d81328a47 0x149e0a881ac8a4b)) (q (w 0xeba21dc45f0875 0x3a40b945298516 0x12760c7849c8a57 0x7f2218c4550861) (w 0xc041a4452d850a 0x14c615383888a5f 0xe3a299c14f0379 0x43c09b453585fe)))) (q (q (q (w 0xc3621e830c8a6f 0x7d400084590805 0x11660ab81bc8807 0x81a29cc1cb0375) (w 0xa2c1b1453b8426 0x14fe0ab83688a7b 0xe261db84bf0711 0xad425fc42108c9)) (q (w 0x8ac2014541876e 0xc741854543844e 0xbdc1a74545865e 0x9cc13684028a8f) (w 0x3cc08180088a93 0x134626881708a97 0xeda2a6c0df019d 0x1044222846988d2))) (q (q (w 0x106a222c2590823 0xa64235c3b708d6 0xeda2a7c2030672 0x117c232455188ca) (w 0xe6c22ec3b708ba 0x102620481f48737 0x11b220dc4270835 0xedc0d8845f87ae)) (q (w 0xfbe20083ee88cb 0xeda200c1c50359 0xbbc16d44c98992 0x101620281f48aa7) (w 0x6e173801b040d 0xbdc1c7455585ca 0x15661b883a88aaf 0x108a0fac40703e9)))))) (q (q (q (q (q (w 0x117c1db4407884e 0xc4c01e82308847 0x108c0d6403d862a 0xedc25f82b6835b) (w 0x117e10182528847 0x1d21a4c2f70691 0x13c29b44bf80c6 0x13660ec84d88a6f)) (q (w 0x226bc1db09ad 0xf3400043cb8796 0x61e48000879b 0x39a006c3db0019) (w 0xf7c07343c987ba 0x83e205820e81cf 0x321dbc46d076d 0x109c107400d88aa))) (q (q (w 0xf6e2278404841f 0xf2a000c43f0001 0x10940fa43cb884a 0xf361fd83cc83eb) (w 0x7d21eec3bd09b1 0x9d20fac2a3053e 0x8a422f43df80de 0x108420743fb866a)) (q (w 0x10060548400880b 0x1542205c1c103c5 0x8a42a0440f8842 0x109e1ec83fc884b) (w 0x14f221fc4c90681 0xa0c1b4444f8502 0x2cc0dc445586ca 0x234045800888bf)))) (q (q (q (w 0x1366264833c88db 0x79a215c3cd0855 0x9ac1b3453d884e 0x564045817c8a83) (w 0x10fe18e843e8ab7 0x582202c4050569 0x15760dd81b7016a 0xada213c42703c5)) (q (w 0xd4e1cf840106a6 0x150a200c0150011 0xc7c01e455f8402 0xb3621582cc8ac3) (w 0x10ae0a581cb03e1 0xe4a2b1c3210695 0x15961cf818306d6 0xd4a2b3c1c308c1))) (q (q (w 0x10921a9c2c10152 0xb140fe4425866e 0x7ec15742c38586 0xd3410d834a8ad3) (w 0xa6400582588ad7 0x8dc129456d840a 0x2c1e642378476 0x2e12b8253005e)) (q (w 0xb9a017c3cf086d 0x6f210ac2eb042a 0x80c14a416182c2 0xf3608481ba8477) (w 0x55c0bd44378396 0x29402f80748adf 0xdac1c8405f8146 0x15ce0cc81ee8ae3))))) (q (q (q (q (w 0x23407a81630301 0xbf617e81fc81eb 0xaae15682ab03f9 0xeba156c19d03e5) (w 0x78a2bac3230a2a 0x112c1ab45778386 0x5540c0457988ce 0x15f6138823a8af7)) (q (w 0x6da235c33908d6 0xeb22bfc1570212 0x55c0dc45818246 0x16160a7816e8b07) (w 0xeaa2c3c04500ad 0xf7c1b24589864e 0x72c0f743df86c6 0xd4e0e283528b17))) (q (q (w 0xb1a2c6c3230755 0x3ac16e458f83f2 0x90429642dd85e6 0xdce1b9836285e7) (w 0x7ca296c1f70ad1 0x56c0de456981c2 0x1316262838a82b7 0xc3a0a9c3e502a5)) (q (w 0x9c414b40fd81fa 0x1646138829487cb 0xfea2c9c3d5035d 0x6ba202c229080a) (w 0x47c1d5459587ae 0x1666143837c8b2f 0x5ec0bf808b02c5 0x166e05482b682c7)))) (q (q (q (w 0x222cec10b0375 0x654246459f815e 0x168608681bc891b 0x167a2d1c0fb0265) (w 0x9fc1b1459f8162 0x12c09a427f850e 0x169e0a481328b4b 0xd1e17183470269)) (q (w 0xd2a2d4c1430265 0x3dc09b45238a46 0x4d22d6c10f0b57 0x2d400445af8292) (w 0x8c22d9c0b70b63 0x16d618c83150486 0xe2e1c584c105bd 0x13060dd806b036d))) (q (q (w 0x97412982390679 0x12d422084350826 0x97621783568473 0xbac17680e9078d) (w 0x50c286433d85ca 0xf1e11f826886af 0xda2217c0690011 0x42c0b045b782ba)) (q (w 0x16ee078817e8b73 0x13960e080d509c9 0xeb41d5824b058d 0x16fe0a883588b7b) (w 0xd62299c0fb0a65 0x5440b743598a32 0xe9e1d3837c8b83 0x5600a801705d5))))))) (q (q (q (q (q (q (w 0x5fc0bd808d085d 0xd9e1b384a48b87 0xeaa195c32b075d 0x1bc0ae832303a2) (w 0x17161b8836506c6 0x90e18a82430631 0x11ea2e3c25f0685 0x9fc1ef45c98392)) (q (w 0x172e190831484ff 0xec00480150265 0x47c09183190376 0x4242e58535062a) (w 0x9fc1b2806f02ba 0x7e41ef403b86c6 0xf2c1f1403b8076 0x13c09940ff81fe))) (q (q (w 0xcc200427f8216 0x7c2019c1330262 0x138a18cc1cb01c2 0x65c24343e380a2) (w 0x10040ee84908803 0x6ea18cc13f0632 0x13040194401816e 0x173608085358376)) (q (w 0x22607780890301 0x173e1b2845506fd 0x40c2e8c0510011 0x174e0a18131026a) (w 0x12622eac3e30979 0x4540dc45d78632 0x85410345d9837a 0x5e1758017040f)))) (q (q (q (w 0xb9a2edc2d105d5 0x14a41bd45dd85a2 0x7640aa84908a53 0xd5a2efc1810bae) (w 0xc8c18a45e1864e 0x76424845e3820a 0x177c0ba85d90bae 0x179602884bc8bbf)) (q (w 0x179e08085250375 0x76424885e987c6 0x76c24385df0bae 0x138c2f345df8bae) (w 0x21c04280830906 0x175c0ed81d90bbe 0xc6618c84f68907 0x4da1bcc52906f1))) (q (q (w 0x1242271c31901de 0x76427185298b66 0x120c06584830bae 0x3bc028813489c7) (w 0x14a427183190226 0xc662eb81d90906 0x1212241c43305bd 0x123e269848f03ba)) (q (w 0x4cc098805101ed 0x138e114825289a7 0x2722ebc3710755 0x1522224c0a30892) (w 0x7ca113c22b044e 0x14b405045df827e 0x4dc00884488a5b 0x17ae05b85e68893))))) (q (q (q (q (w 0x17b605a8083019d 0x6ea2f7c0b50bcd 0x16d2095c1f10256 0x4fc09a45f1821a) (w 0x17d602881368be7 0x13da2a0c36b0a81 0x6cc0f845f7827e 0x13dc2f485f70066)) (q (w 0x4aa0d9c5ef0067 0x13dc01981cb016a 0x3cc09a40338366 0x6409a412b802a) (w 0xb1a0d9c42f0026 0xa2c161842f848e 0x4641d784dd0bd3 0x4142e545ef822a))) (q (q (w 0xe4c10f82fe8b97 0x7ec13445f78722 0x46408f81308bf3 0xcfe177833e8bf7) (w 0x17a61d585e9075d 0x7f22fec2290571 0x97416d45ff84ca 0xeec18e84d884bb)) (q (w 0x13fe27f84a889b3 0x11a21f9c3f30931 0x121a261c2cb0986 0x6642ef41dd83ba) (w 0x180e15384748c03 0x7743008605894e 0x1262300c1d90932 0x664302460783b2)))) (q (q (q (w 0x4fc29281ee8c13 0x4fc0ea81ee8c17 0x1824063860a8c1b 0x1806303860103ba) (w 0x177a01ac0350261 0x76424c831901c2 0x43c26d45df8c02 0xd601a813489b7)) (q (w 0x1672288c08b0a21 0xe543024601816e 0x30c2f34609853a 0x182c2d980ce8c17) (w 0x183e0fd82b08c17 0xfe21d3c28b074d 0x4142d443f98772 0x171e19985c68c23))) (q (q (w 0x159a07ac00501e9 0xcbc26c41d983b2 0xcd619a84c289b3 0x762261c0070b71) (w 0xb4400d41d9877a 0x464099401b8976 0x4c22b3c34d0977 0x41409845b98232)) (q (w 0x158e17685628c27 0xd2a30ac23f0461 0x183c13446178b72 0x14942b9850c84d3) (w 0x4d407881330232 0x7ca307c60703ba 0x3c41808199018e 0x48c098834b0ad6)))))) (q (q (q (q (q (w 0x181c30781dd022a 0x186606381f08603 0xc0630786070602 0x17da307c0f10a19) (w 0x1b41b445f781e2 0x22c0ac81808c37 0x15cc08a81328303 0x7cc063860703ba)) (q (w 0x15ce0ee86070332 0x10622fbc5f702fd 0x8541814419876a 0x1864303421585ce) (w 0xc0e0988135022a 0x13c0998039019d 0xed41d9838a8c33 0x128c17782030717))) (q (q (w 0x129c0c180e90bbe 0x15cc303830303e6 0xc0c078849f0602 0x97c237461d83ba) (w 0x187430380e30c3f 0x128a310c3010946 0x9bc20443018602 0x83c252800b052a)) (q (w 0x2542ad84130836 0x10640c184350472 0x11d4101838b05be 0xecc25384b7093e) (w 0x16c0ee85df076a 0x9be1da84b88017 0x3c407485730015 0x181c07081dd0606)))) (q (q (q (w 0x2e18086210c3a 0xa541c2827709e9 0x106c22883c5041e 0x8e403c807b012a) (w 0x10641c58435096a 0x24101802904de 0xecc25b849f08ea 0x113c1ef4029876a)) (q (w 0x3a42ef8028812b 0x15cc00583010c42 0x3c4303861d01c2 0x129c0ee830301de) (w 0xbc17a400b8ae6 0xbe17b83908053 0x170c0eec0ef0011 0x81e10382ea841f))) (q (q (w 0x2e005813f0c0d 0xc3a11cc3e50949 0x43429a426f8452 0x19e03381b884ef) (w 0xbd61a68375085d 0xc0619383790b11 0xc52181c119036d 0x3c410a430f821a)) (q (w 0xe1609f858a86eb 0x6da1c5c2ef070d 0x640be43b382ae 0xeaa00cc1570ade) (w 0x8641ca437986f2 0x55c1be42198436 0xed608f83148437 0xfe61dc845d07f1))))) (q (q (q (q (w 0xe7e15b8541073d 0x133c1ec840708b6 0xe442cc83948833 0x5c60a88170885f) (w 0x15c221ac1010981 0x75427c445185da 0x13d61b88390896b 0x13e600480f70069)) (q (w 0x150607480fb0261 0x12d41a5838d0b11 0x15be19381d50296 0x138a2b8c00b0b81) (w 0x2c0d644e3866e 0x15ce13885be835b 0x4c22c5c00702b9 0x83a2dfc1b702ea))) (q (q (w 0x169a107c27f0a22 0xce412b427f809a 0x164c15c45c18406 0x170e07885fa8b27) (w 0x496092811f00b1 0x58a0e3c1c7079d 0x43c099416386a2 0x10fe197843e8bbf)) (q (w 0xeda303c11909bd 0x4f42e345958b2a 0x20c05780ce8c3b 0xda422a82748c43) (w 0xe8418482b888ab 0x13c4210839e8613 0x48c26f84d2873f 0xebc2b582c28743)))) (q (q (q (w 0x8741a742c3864e 0x2c29346238446 0x18961b883ac8a4f 0xfc61fe83f10a4d) (w 0x17121c5c3bf0715 0x1bc0ae45c585a2 0x189e18f834c80df 0xc5a314c2d1040d)) (q (w 0xbf2315c113023e 0xbf61a6834f0652 0xbf4131c2630bfd 0x5ec01a81b285fb) (w 0xd6a01ac0f10b76 0xaf429041b38596 0xbe4132834e8653 0x135428784aa84cb))) (q (q (w 0x11c074813485f3 0x4ec0f344d58272 0xc9418b413b830e 0xd7c1b0803a830f) (w 0x48c08d84de8077 0x88e1118024864b 0xac21afc3bb0945 0xe4c1c88285043e)) (q (w 0x143e0a0813286c3 0x123423845218202 0x127423944718316 0x744181418b8316) (w 0x18414680748607 0x123614684be88e7 0xf1a24ec14f0359 0xc7c18b86270ad6)))))))) (q (q (q (q (q (q (q (w 0x12fe17b8394878f 0xb160eb82c50655 0xcae19181d70bad 0xc5a10dc21b0725) (w 0x9c41ad45ff8462 0xd2a316c15106b7 0x48405e462f8246 0x3a403b8172817b)) (q (w 0xd8c03783648243 0x2ac05683ca80df 0xdac0df83aa8157 0xc060ea83008797) (w 0xeb2318c1cb0371 0xbd41d743ad86c2 0x16360ea858c85eb 0x492319c2ef0989))) (q (q (w 0x7c2092c32d0492 0x9a196c14b0c5e 0x9e02b8059043a 0x6ba10ec1d30a05) (w 0x2c0d841af8016 0x6ae00581aa8363 0x1882281c3c30c39 0x15bc180461d81b2)) (q (w 0x19e03480668603 0x4ea034c3bf067d 0x2c2c9413b83b6 0xcfe005846483b7) (w 0xd4a232c00b0b29 0xcc42a943538016 0x5c600581708aa7 0x10fa034c33100d1)))) (q (q (q (w 0x53417e443f8776 0xb0e0eb82c285fb 0x12822c9c1f90bf1 0x110c1fc4595863a) (w 0xfe625384a50952 0x7c22e0c25f0b81 0x55400445f98226 0xccc19c84ac8c43)) (q (w 0x60008152895b 0x920a9c339093d 0xcc431946238c46 0x74e0e984ea8c5f) (w 0x4c2275c13f03dd 0x177a0bac1750202 0x45c01340498092 0x71c20440278266))) (q (q (w 0x41c0e881ba838f 0x6e631081b8820f 0x6e20d9c2710365 0xcdc25541b98b3a) (w 0x1ac30d44ab8672 0x177e08081368b3b 0x97230dc10b0379 0x62c242425d8596)) (q (w 0x8be120822e8317 0x121619b8333095d 0x17f2257c00b0aed 0x7140ed440f881e) (w 0x10620edc2290152 0x11ba20cc00b093a 0x106206bc47501ae 0x5ca20cc1c50152))))) (q (q (q (q (w 0x128a24ec18d01d6 0x8a42a245778b2a 0x165619b84a08a8b 0x15aa0a4c14904c9) (w 0x7dc2c74265863e 0x17f606b84988b1f 0x6ea23fc47f0935 0x3cc2d246338202)) (q (w 0x15de2bb84a88b4b 0x78c09c81bf0a69 0xd7e1af84a88c6b 0xeca31ac63503cd) (w 0x12c231bc5830072 0x4c09b4639866e 0x4e0aa81790012 0x32c10781750379))) (q (q (w 0xa41a141758266 0x60c09c80348053 0xb5a01ac1e503c6 0x16940988207020a) (w 0x47c2a341e38282 0xc8426f41e58692 0xd2602785a8841f 0x14c231dc0f30c15)) (q (w 0x9c4211436d86da 0x14c613f85928847 0x164e135827106cd 0xf0c25181430699) (w 0x14c4251463d8932 0x137412382c70786 0xfcc1e082c706ee 0x91e31e8499048e)))) (q (q (q (w 0x1282298c1430ad5 0xb54138851d080a 0x127c1238559094a 0x96c19281d70bde) (w 0xf0c25185310bd2 0x18f424c83f30782 0x80c12e84a0848f 0xd2c24f83c705da)) (q (w 0x98c08d8325022a 0x12941b5837704e2 0xaf42ac83af0752 0xfcc1e083b1048e) (w 0x126431e83c30946 0x80c174849e848f 0xc9c251425d83fe 0x12641f982470786))) (q (q (w 0x98e13882ba848f 0x8c21d8c48d0141 0x50c29142418482 0x62e238818a8783) (w 0x41a1e3c02b0789 0x9c414d4107816e 0x1244205847a87e7 0x17a2202c2470932)) (q (w 0x8fc01e440b863e 0x43431a423f8626 0x155410882e488e3 0xd0e26483428423) (w 0x10621a0c13d0681 0x5c09b44198582 0x41428744c98592 0x148e20d829a8a3b)))))) (q (q (q (q (q (w 0x154222ec45d0739 0x91c238435986b2 0xc3423441df83be 0x72c09f8534861b) (w 0x67c1ca44718202 0xc741dd845c8a63 0x117606385f2863b 0x9de091811f04ed)) (q (w 0x4d229ac2ab07c1 0x8a418645ef8c76 0x30c319430d866e 0xfee20883fa8c6b) (w 0x5d231dc2d10b69 0x6e20bac11b022a 0x3bc2d9817501de 0x3bc08d813081df))) (q (q (w 0x177a0bac6010216 0x3bc2bd800900a2 0x16cc30d40ef82ea 0x3bc045808d0012) (w 0x4dc027801282eb 0x4e077817502f2 0x4c077810b08d9 0x13fc18085008027)) (q (w 0x3840d140ef848e 0x68e0a8833e82eb 0x6e61dd8331099d 0x4fc08081cb0b7d) (w 0x4442004301870a 0x7e410f821a8223 0x86e0ab842f05fe 0x127a17fc1430261)))) (q (q (q (w 0x80c1f9433f8a16 0x23604686208777 0x2340bc810b05fd 0x41c103821a8217) (w 0x42c001817902ee 0x14dc0ab82d7011a 0x1262046c08d02f2 0x187c251410b8b92)) (q (w 0x5e6063813282ef 0x149210dc1970ad1 0x4fc0f981ef018e 0xbfe078861283df) (w 0x183a0ccc19903dd 0xfce2f981330232 0x12dc19886030989 0x45409880f1093e))) (q (q (w 0xc04248800b027e 0x128c0cc8501094e 0x10060f781970306 0x127c00586030c5d) (w 0x1172217c4a70922 0x10040f8842f01e2 0x128c0f78183032e 0x664180813f0a02)) (q (w 0xfce09f83f2832f 0xbfe0a982ff0b29 0xb0c19382f50b11 0x3be27f80ef03aa) (w 0x60c19682ed0989 0x7bc063860305fe 0xc04248800b0436 0x65c07783f3094e))))) (q (q (q (q (w 0x12f2077c13f0332 0x3c400ac207002a 0xa1c28982b0832f 0xa620ccc02f097e) (w 0x40409941ef80fa 0xa1e1b885968437 0x1162046c08d02fd 0x19c00442b1822a)) (q (w 0xac6158858280cf 0x12ba046c08d02f5 0x40c1a4417b877a 0x19e31b806685eb) (w 0xdb217fc3310971 0x9dc18743018772 0xd61e1803484ef 0x16a2187c33707f5))) (q (q (w 0xcc60828321098e 0xc72137c33704dd 0x13c2f5431d865e 0x9e0a080268693) (w 0x7c21b6c0a908f5 0x11ea1dcc13f0a4a 0xef625484910832 0x173a1e1c4110b81)) (q (w 0x9dc2f1863b0b16 0xb442e58375020a 0xd3430a831686eb 0xc8408283310286) (w 0x146c1da81328663 0x2f605e80be876b 0xea205fc0e503a5 0x41426940e58b02)))) (q (q (q (w 0x93c12283128753 0x93e1da85b4848b 0xd7c25085770619 0x189409185588627) (w 0x72c2fc81b68247 0x95630f8254876b 0x4d2024c1410091 0x125a007c011001e)) (q (w 0x4624084790392 0x54415d83d50361 0x35423741c984e2 0x7206ac47b0932) (w 0x154a00ec08500a2 0x161a1f9c069085a 0x149a025c04b0042 0xa6a1eac59b07aa))) (q (q (w 0x25e1388591012e 0xfee10182cb0aa5 0xd02120c0370481 0x704232425f84be) (w 0x8f418543418152 0x9242a34235846a 0xf74248424989be 0x1264069847a8803)) (q (w 0x104c12c40d388ea 0xdc429a8360885b 0x11761ff81de885f 0xac2236c41b052d) (w 0x55c29f845500da 0xac6190831680db 0xbfa190c0f30429 0x127407584c50526))))))) (q (q (q (q (q (q (w 0xedc1f782ef031a 0x1794004418d877e 0xefe168819685ff 0x13da23cc00b0921) (w 0x5a009c4790026 0x4541d044818592 0x4c2388478892f 0x10ac0e586348027)) (q (w 0x12842ca840e8397 0x12440ed847a881f 0xe5c06e84430942 0x125c2fc80fb0396) (w 0x76e07782f709a6 0x5ca1cbc0f30be9 0xa9c0f74497831e 0x996132840a83df))) (q (q (w 0xa9e2b585e90699 0x842205c19b02f9 0x16ea24ec1e505ee 0x99431344af810e) (w 0x12e6077849884cb 0x104619b841109c5 0x131e0e1856502f5 0x6ae2b885410355)) (q (w 0x142e14e85310c09 0x173228dc5db0949 0x4d20e6c13f039a 0x1f411c4527818e) (w 0x7341af423988ea 0xda42524531848e 0xa1e14384a486d3 0x9ac164835506d1)))) (q (q (q (w 0xfac05481b086ab 0x1f40a8817107d2 0x189414085bc87d3 0xfa4252837109c2) (w 0xa0612380dd08f6 0xf5605481c507a9 0x12921f4c26b08d9 0x51c153446d89c2)) (q (w 0x140419382470a02 0x4fc0bc84ec854f 0x60c1404179848e 0x13b407084750c1a) (w 0x91c07782a7090e 0x3ec08c85d702be 0xa9c24880ef02f2 0xa9c2b78531048e))) (q (q (w 0x5e612381d5048e 0x13fa037c06f0949 0x51c1af428182f2 0xd7a153c179048e) (w 0xe840f8432782f2 0xa9c140824701de 0xa9c09980c7064e 0xd2c0ed84a883e3)) (q (w 0xc9c0a38119020a 0x7c41408179048e 0x10941cc857882f3 0x4c234843d0616) (w 0x12920edc1790452 0xd1401e415b82b6 0xec13a832103f6 0x3cc22a85b70bba))))) (q (q (q (q (w 0xee16880050256 0x48a095c105049d 0x17320f8c371012a 0x91e0e883ab023e) (w 0x133a13ac07d08e9 0xccc1a1428182f2 0x50c30942a782f2 0xd0e27e84a4864f)) (q (w 0x12921a2c3650949 0xb44252435f86c6 0xd8e1a8837a85a3 0xb5a1b2c35106f9) (w 0xd7425242d786a2 0x79e0bc81e686bb 0x7820f4c17903d1 0xdc425241e182f2))) (q (q (w 0xdee0bc838686e3 0x12921bec1790739 0xd440af415782ae 0x5660ac84a482bf) (w 0x134216ac35105a9 0x5e41ec438782f2 0xe260bc83888733 0x119a1cec179076d)) (q (w 0x5e42a843a182f2 0xf660bc8468876f 0x1292212c1790849 0x113c252443d8ab6) (w 0xd4e0bc8352889f 0x129207ac35101e9 0x5e423543df87be 0x11a61a884c288cf)))) (q (q (q (w 0xcf2235c17909c9 0xd441d3433d82f2 0xcd60bc8334874f 0x1292261c1790b8d) (w 0x173c25244cf89f6 0x6e00d84a489a3 0x129200cc0190949 0x175c25243b38766)) (q (w 0xde61a8837889c3 0x12921cdc1790735 0x5e40d644e589ea 0x13d62bf84a4835b) (w 0x1662222c1790889 0x5e418444fb86a2 0x11860bc84608613 0x129227ec6250949))) (q (q (w 0x115425243e187c2 0x5e41cf84a488ab 0x13fe2e284a4873f 0x4ea232c17908c9) (w 0xd442ae413b82f2 0xfe61a883f88a03 0x1292262c1790989 0xcac25245318b3a)) (q (w 0x12940bc84188657 0x108e0bc84228833 0x1292014c1790051 0x5e429e445988b2) (w 0x78e1a881e28a6b 0x153a0d1c1790345 0x5e4186453782f2 0xc3e0bc830e861b)))))) (q (q (q (q (q (w 0x129204ac0950949 0xd440b0406780ce 0x5e41de84a482c3 0xd660bc8358877b) (w 0x12921e1c1790785 0x48c252437386e6 0xdd61ba84a48247 0x109a1a0c1790681)) (q (w 0x5e412f442782f2 0x10be21784a484bf 0x103a1dfc3bf0949 0x1b4252440f82f2) (w 0x6060c084a480db 0x104229ec6290949 0x5e4263441182f2 0x8e61a8823882f3))) (q (q (w 0x129201dc03b0949 0xdc2e841f183e2 0x41409b85fb062e 0x111c1ad403781e2) (w 0x4406a81e907fa 0x1ac03180c70176 0x4741648037086a 0xc5409c81410236)) (q (w 0x4141a181370262 0x12e407880ef0bf6 0x462dd8183029e 0x17fa01bc47f0929) (w 0x2ee1628323020a 0x128208ec4b70a05 0x128c19a82df0ac6 0xf641e182030866)))) (q (q (q (w 0x1244074812d0016 0x10f40bf849f02a6 0x11c23785bb0a22 0x14402780090116) (w 0x2c3058490825b 0xf62045c08b000a 0x127c0bfc2030906 0x22c25e80e901e2)) (q (w 0x12f4078815283d3 0x35c09e8534858b 0x184428e84a308de 0xd0e04580ef0932) (w 0x187c29a80d1004d 0x3bc24c8005061e 0x109a1a8c49f0116 0x36c248847b0382))) (q (q (w 0x11bc013852101a2 0x12640028351027a 0x128a1a8c08b01de 0xd0c25083510782) (w 0x12f407881830336 0xd0e16281e905da 0x105c1ca829d0af9 0xbb41a1843d0742)) (q (w 0x3c424f82c503d2 0x1762045c08b097a 0x14248852902aa 0x128c16184a882ab) (w 0x4e409e81c3080a 0xe7429a842707fe 0x2c0c1846f0932 0xc9c25141e9834e))))) (q (q (q (q (w 0x54c199859501e2 0x66c06b815503d2 0x1264045804d025a 0xd4c1de408b81de) (w 0x10841f584910172 0x128c19983b709e2 0x9ba05cc4a90026 0x4c1fc40d78596)) (q (w 0x55629582ea825b 0x76a0f4c189084d 0x12620edc305067e 0xc240d742c388c2) (w 0x2a605482c1038a 0xe001804f0b59 0x81a0d7c54b0265 0x1012087c10f05ae))) (q (q (w 0xb061ce83ff01a6 0xb161f284170741 0xb2e0f0839907f9 0x4d4099854b09f1) (w 0xd9a025c1410096 0x5d425a42eb829e 0x5d60b4856f0a0a 0x1012184c10109a5)) (q (w 0xdb4207432789e6 0xd4623980a08687 0x123403a806506d1 0xdac1754065851a) (w 0x13430e804a80eb 0xd9403280a08097 0x7ec2a585e90106 0xe5425f82e304ce)))) (q (q (q (w 0xec420540658726 0xd442a641fb810e 0x26c02f426781be 0x19402c405f851a) (w 0x4d408b811901ee 0x7ec0a085250266 0x17c0528023010a 0x37c1c9804d04ce)) (q (w 0x17e05c847a8047 0xc4a032c5ed0011 0xd84072409b8026 0x7ac25d83aa814b) (w 0x49a05cc0a503da 0x155412682d7020a 0x3962c783a3058e 0xe3407284bb075d))) (q (q (w 0x2e41bb81ed03d6 0x3de1d284ea81cb 0x3de07b81d5075d 0x39407b83a709d5) (w 0x37406380e10172 0x17cc09f81ae8173 0xd8c141828d00e2 0x2e406280c3018e)) (q (w 0x1c607781cd02be 0xe8420b8239090d 0x4fc26e81328173 0x8e2038c0c700e2) (w 0xc0425340e58836 0x115c254847708ea 0x384077848701ca 0x121405c40f780e2))))))))) (q (q (q (q (q (q (q (q (w 0x464082847909be 0x3dc09f821b0266 0x2e606380e101de 0x46408284df0135) (w 0x181409f813301f6 0x1c406380e10172 0x2e6019847880e3 0x124a07bc2710849)) (q (w 0x12c423e848907aa 0x110c238827101ee 0x3de07780710172 0x11c407b833100bd) (w 0x13b207bc07103a6 0x5c2038c0f700e2 0x3de243849100fa 0xb5a08bc3310945))) (q (q (w 0x3c427782070022 0x18b2008c0f5010e 0xe8207ac5710a2e 0xb24199862d0896) (w 0x414198824f0946 0x109400884a1090e 0x121a0afc2710016 0x45c2ca40118022)) (q (w 0x3a424041718666 0x1dc0b7862d019e 0xe1c1e8844b014e 0x54400583a1035a) (w 0x126406c81c302e2 0x60c038815f0886 0xcc4259415f8022 0x520d7c6390666)))) (q (q (q (w 0x5bc31680e90592 0x6bc1d083d10896 0x60c008815102be 0x4624884750016) (w 0x9942a382d70421 0x136c05d415f85ee 0xccc24280370646 0x5c08282d6806f)) (q (w 0x121a00bc1350262 0x5c07480bb8ae2 0x1c401b83a107a2 0xf4405d40378016) (w 0x3d205dc00b0742 0x122c2f180f58592 0x2ee05d8333090a 0xb9c120862b05ad))) (q (q (w 0xe3405d80e9026e 0x44c08f83ab075e 0x6fc0c1819b006e 0xff40f08498806f) (w 0x15ca05dc00b0732 0x126c24581e108c6 0xeac1b580bb0666 0x1c409c811f0236)) (q (w 0x3a407a40bb8016 0x121424580170bc6 0x5440d540f58666 0xedc1e883eb090e) (w 0xdc05d80f50742 0xde0cd800b0306 0xdc0a1832502bd 0xde008849108ea))))) (q (q (q (q (w 0x6842e1811b06f1 0x3c400b40bb80e2 0x2ec03881a101eb 0x1422008c011006e) (w 0x140201bc4ef036a 0x2ee08081330236 0xde06480cb006e 0x41613884250941)) (q (w 0xf9c1fe81df0931 0x3a4082848702de 0x46c026801701aa 0x60c0e884430176) (w 0x6f40a781bb0632 0x6ec0e7803700e2 0x46c2744017806e 0xdc0dd80170177))) (q (q (w 0x185415840178202 0xc9416b81110212 0x11d201bc1e5093a 0x128a008c011002e) (w 0x8400e4017806e 0x1342a6852901e6 0x14d40c28028803b 0x5dc237813d0276)) (q (w 0x16440ff8201003a 0x105c1fe844100ee 0x121c1d08399058a 0x1c416c84f70932) (w 0xdc1c084af034e 0x8a00bc0170666 0xa9a00ec0df0096 0x11bc24c84a3027a)))) (q (q (q (w 0xbb400e81770026 0x1c400b829d072a 0x11a200bc037095e 0x3cc2e9401d816e) (w 0x18c04e4005800a 0x31c06685d902c2 0x9fc2d486230196 0x12bc00281010286)) (q (w 0x3cc26582d68047 0x14b2014c0510642 0x14542f38231018e 0x20c26081bd00c6) (w 0xde0868009016a 0x73c0df81d10259 0x2d42f3812f0982 0xb5c24282150012))) (q (q (w 0x5c0118029006e 0x19200bc4af003a 0x1302011c0d1003a 0x4bc1f180d5039e) (w 0x1c40798023009a 0x5c25782d7002a 0x3540e783cc802b 0x1c4265804d0196)) (q (w 0x13ea00bc015002e 0x13041c8839503a2 0xb8c0798009006e 0x5408685f1002e) (w 0x4423a84af003a 0x20403f82cc802b 0x106c225829b0c5a 0xfdc1fa822b04a2)))))) (q (q (q (q (q (w 0x9c40d181b10392 0xdb41a0833702a2 0x1264248848708f6 0x12bc16c80fb002f) (w 0x23c00a80710022 0x11aa011c0d9003b 0x11ec1b681c107e2 0x1264248848708de)) (q (w 0x36401181330272 0x12bc00a8071018e 0x130a011c08f0022 0xbc1c884a305da) (w 0xe641ac844106d6 0xa6237813902e2 0x135c31680e90991 0x7841fe83e7088e))) (q (q (w 0x9c401484a709e6 0x4e424c848702a2 0xdac0b883588053 0x6fc0a882710b2e) (w 0x123c01481c30952 0x4425784870932 0x1c404780150922 0xbe08780088053)) (q (w 0xba014c1130051 0xbe04180850a96 0x18640048073002d 0xb6401180290142) (w 0x5400884af00e2 0x28a01bc0fb011e 0x4d401480df0042 0x23c008805101e6)))) (q (q (q (w 0xde01780370043 0x28401c80610011 0xdc06f804d0a9a 0xbc04780110042) (w 0x2405780168043 0xba200bc0fb0072 0x134097809d0446 0xde06c861d00e6)) (q (w 0x2201cc04d0a99 0xa400e8619006e 0x14ec00b80390046 0xbc00a807105b2) (w 0x23c00884af0042 0x760a08028802f 0x5c02880f3026a 0xccc0e081ac802f))) (q (q (w 0x121c251847b02a2 0x861b684990922 0x7600b801d0265 0x88402780730011) (w 0x8e02680c7019a 0x144c157824903f9 0xbe14484910042 0xb9416b857500bd)) (q (w 0x7dc2c782170462 0x28c1118623004a 0xa41108023005e 0x13c02680c7019a) (w 0x12bc00b8397003a 0x1c40478011002a 0x5601084908023 0x5e30282f70a15))))) (q (q (q (q (w 0x16540c4845d0839 0x17f424c84870472 0xbb40c18608803b 0x110409e85030a6a) (w 0x17ba010c3330732 0x123c01980c7018a 0x741f780f68047 0x62411c82c5083a)) (q (w 0x11d4243807d0932 0x5c01084a2803b 0x8c24c846f003a 0x3d403880110bfa) (w 0x11bc0108498802f 0x1c40a184a30bfa 0x25a010c0170022 0x14d4078841704ba))) (q (q (w 0x11d400e83a105da 0x17f419982a70932 0x1c400881770946 0x50c01080170272) (w 0x50400bc013002e 0x1342908014803b 0x36c2cf80ce802b 0x3941f64021809a)) (q (w 0x18140c584910ae2 0x9630381328047 0x4d40748023090d 0x4400b801d009a) (w 0x54012852100e2 0x1c400e85a50042 0x9a00ac017009a 0x54062801d0b4a)))) (q (q (q (w 0x4600b8011009a 0x78a00ac14d0331 0x46008801701e2 0xa0200bc27106b1) (w 0xf5c054401d8a46 0xe641ce840708b6 0x1f424b40218502 0x9606e821c8047)) (q (w 0x12a42ca800b0041 0x3bc24384a102ea 0xa603e852a8043 0x1244012802108f5) (w 0x149c00580288043 0xe841e880e108ea 0x128c19780ef090e 0x124400584a10042))) (q (q (w 0xa61148254804b 0xa042098047009a 0x124400584a1065e 0x4d409080ce805f) (w 0xe841e88487005e 0x124400584a1065e 0x2cc221840e806f 0x29c0778033039a)) (q (w 0x18601784a28097 0x12e02580210772 0xa2030c02100c1 0x10ac14084a30826) (w 0x11c02680610066 0xa62ca80ef0942 0x10ac1c385330625 0x16542438033039a))))))) (q (q (q (q (q (q (w 0x4fc01b403381de 0x1dc01980210946 0x3bc0258029019e 0xce0e580208053) (w 0xde09980fb0135 0x12a409c8013087d 0x5dc25184a1006e 0x31c01480e30066)) (q (w 0x4fc01240378052 0x960148037039a 0xa601281830c19 0x5dc18e845109b1) (w 0x8400581c50946 0x60c1c284a10922 0x11ec07180290952 0x3bc243847701ba))) (q (q (w 0x5dc21f4021804a 0x2e40f98139028a 0x12a401080330946 0x128401281830052) (w 0x9ac236402181de 0xe1c20d814f052e 0x121a012c07d0502 0x11d410980250a0e)) (q (w 0xa7414282ab03fa 0xdc4272838f0306 0x13f4270824b0016 0x113c17185b8804b) (w 0x9417d828703fa 0x13f4270824b0922 0xaf41a140258b2a 0x94005812303ae)))) (q (q (q (w 0xb4c037400b834e 0xdc40d3800b0053 0xde21883a08067 0x12a2025c2d10b95) (w 0x124416184990386 0x126428f846e80c3 0x5a030c4ad00c2 0x1752032c16502ce)) (q (w 0x1c607880110302 0xb4c10f82f3030d 0x13941f084dd085e 0x2161b88123012a) (w 0x6e2047c2d10255 0x89425482530826 0x50431584e10c3e 0x54c1d4811b023e))) (q (q (w 0x4c047849f0406 0x159a050c117013b 0xdc418940a38286 0x1484269806f01f6) (w 0xb4c05181770282 0x964023801304b6 0x8a424f8203061e 0x16541ec84e70942)) (q (w 0x13423740a98026 0xb8c2518503026e 0x2be1c7855705da 0xdc42bb814309bd) (w 0x9bc18d80fb015e 0x8a42ca82c90616 0x13428740af8942 0x15dc07d825f08de))))) (q (q (q (q (w 0x7c424e809b0946 0x10ec1e980a9015e 0x2842ca83b707b2 0xe2050c0130932) (w 0x104415d8177014e 0x5cc03b82930522 0x8a4302821501d2 0xdac1a240a98026)) (q (w 0xbb40b7837b029e 0x5242d7855501d2 0x4c1e88453009a 0x14c02a81e6815f) (w 0x139c114841104b2 0x4c1ce83ff07b2 0x7fc149815480a7 0x2a4057846f00a6))) (q (q (w 0xedc21084a1094e 0x4c2ca83a107a2 0xc40d480fe8153 0xa3c1c382bb00ba) (w 0xedc21082050526 0x143c23740318026 0xc412c8053008e 0x1284114826f01f6)) (q (w 0xf6427383b70876 0x128a018c0130b2a 0x4cc13f813900d2 0xb2a02ec0fb060e) (w 0xcec1c583cf02ce 0xf6c20a8261031a 0x174186823d0812 0x964029804708de)))) (q (q (q (w 0x2a424f8203061e 0xf4c27380310592 0xf6411484530862 0xa8c2ca84a10742) (w 0xc600984a7053e 0xf4214823303e9 0x14e18282c9059e 0xf4122814100b1)) (q (w 0xf602680df047e 0x127c25380370aa5 0x16bc25140378026 0x10c4170855301d2) (w 0x54c24f82030742 0x129c029803d05a2 0xf6009804d0c0a 0x80c09c83f30945))) (q (q (w 0xc4424f813304fe 0x13425382c905a2 0x57422a40538636 0x18141a0847b0c3a) (w 0x161422a40598922 0x16d409b800701d2 0xe8402c83d101f6 0xf4029827702e2)) (q (w 0x4c2438031009a 0x15841ee84a8800f 0x90c09984a30272 0xf4c1ff80fb04be) (w 0x11bc1ec839d00b2 0xc413b8491000e 0xc6c0b88013090e 0x20400f800c807b)))))) (q (q (q (q (q (w 0x1cc2a1809f01da 0x80c273847b04b2 0x127c1d083d90682 0x4bc02d853d02a6) (w 0x31c2da800901f6 0x11c028804f019a 0x4a41a6400d8026 0xccc01d853d0946)) (q (w 0x8fc07d805902a6 0x1244006803d062a 0xa8c302829d04ee 0x121c01884a7053e) (w 0xbb4089834a801b 0x10c42a982db0946 0x7e00984a70742 0x7dc01b852f0945))) (q (q (w 0xde0a986150462 0x54c01b801f062d 0x71a00fc49f0406 0xe0c1cd837d046e) (w 0x10c427382db05ba 0xedc1d083d909e2 0x4f41f940378026 0xdc254831f0946)) (q (w 0x127c101801f0636 0xb2416881530006 0xc4003846f001a 0x129c27982a3053e) (w 0x121c24c829d0142 0x1e11b84028007 0x111415a82bb0056 0x9c4151829f0a86)))) (q (q (q (w 0xf1c20f400d8026 0x150c15482590576 0xf1403283c8803f 0x3ac26a822b0596) (w 0xb7c129825702da 0xe84218820d0412 0x20403f83d909ce 0x9c424f8203003a)) (q (w 0x1684248402b8026 0x15cc05384a1029e 0x9ec2118425002e 0x34015801f04f2) (w 0x7403e807f0102 0x80c210851909ce 0x54c24f83b707b2 0x126400182710022))) (q (q (w 0x302001c013090e 0x2c4292803f045e 0x40c021804f01b2 0x6fc053839e801b) (w 0x5e0ab84f50bb2 0xe7200fc0130501 0x4e4269402b8026 0xff407d816b03c2)) (q (w 0x4c1cc8465035a 0xde00981de8063 0x60201ec01303d1 0x4c0f0403f81e2) (w 0x13e00981728087 0xe62028c013070d 0x4c1c440538026 0x16e00983a080b3))))) (q (q (q (q (w 0xf6202ec013076d 0x4c23340658026 0x1fe009833c80d3 0x1312040c0130669) (w 0x4c01a409f8026 0x2a60098534806b 0x14da057c0130809 0x4c21340b18026)) (q (w 0x2e6009840e816f 0x5fa060c0130821 0x4c00e40c58026 0x33600982c0803b) (w 0xc9a011c0130045 0x4c03040df8026 0x16403a80508027 0x1d6199825e80c3))) (q (q (w 0x5f2047c011011d 0x19e0ab801900ce 0x1240208125024d 0x10608182f50282) (w 0x7a024c22d01f9 0x38e19c8203085a 0x396089811b0375 0xeca075c1410269)) (q (w 0x2b400340ed8232 0x1ec2a18263056a 0x127c10183bb00f2 0x11d415082a50022) (w 0x101c20d841304e2 0x5940004007803e 0x6cc05b80e3005a 0x1e403d822901ae)))) (q (q (q (w 0x80c1dd84a1012e 0x41c24f82d50be2 0x12640b484750022 0x10ec00f841b01de) (w 0x1c248805d0a32 0x128404b80368003 0x4424f81db0406 0x7c20d827108ea)) (q (w 0x1c248805307fa 0x3bc24c80010952 0x80c008849e8003 0x1f4003c271003a) (w 0x623a8001090e 0x423a8093000d 0x1e1b882468003 0xcac00ec02505a5))) (q (q (w 0x2dc1fe81bf015e 0xdc40c1809500a6 0x126414e812307c2 0xb6302800101de) (w 0x5e41e782bf0811 0xff422d81930322 0x12a40e18053016e 0xa740778499005a)) (q (w 0x181423a82a1054a 0x1634019402d8922 0x3740e9403386e2 0x12a420c847b006f) (w 0x124401680030066 0x1382016c6050002 0x2da03cc1d10606 0x2cc00c810b0306)))))))) (q (q (q (q (q (q (q (w 0x176403c84a90a52 0x407781570932 0x6601681a70c0a 0x53c31880c30769) (w 0xc1c2818300a2 0xb400c848700fa 0x10417f401988ea 0x22c1f180f10a4a)) (q (w 0x75c00e8094805b 0x7609183710656 0xf8c013800f00ad 0x1004007c1390116) (w 0xff400e84a9004f 0x34c24c804500a6 0x26406880ef0bfa 0x181400084750032))) (q (q (w 0x10640e9847a803b 0x7400180330952 0x400c80d10922 0x2cc2ec401d8c0a) (w 0x3bc0ab80d30067 0x1440a783b48083 0x7402084870006 0x26404980d10002)) (q (w 0x83a000c4750032 0x128c24f84a10286 0x18141998339066e 0x70c01e40018002) (w 0x760a783548033 0x40088069093d 0xb440258214807b 0x1ec055404181e2)))) (q (q (q (w 0x9b413e8297056e 0x12e0b381c306de 0x12c24881a500cd 0x59c1e780e7089a) (w 0x106c20380f9037e 0x27c02c80a9016e 0x65401e8001003e 0x12e0778499094e)) (q (w 0x1060a980410b29 0xf7a025c04b007a 0x6e168801b03f2 0x94c12d814d069d) (w 0x8ec251807b044e 0x12dc10180b105e2 0x106c20984a7093e 0x152202bc2ed003e))) (q (q (w 0xd7c1648049046a 0xa54060826b0416 0x8a42b6850703fe 0xdac02b801b0942) (w 0x104c20d843b05da 0x7c02e809f00b2 0x17f40008491094e 0x12e402084a7032a)) (q (w 0x6e01e804b01de 0x34c00d81570065 0x6e01e80ef0096 0x9da019c2d100fd) (w 0xfa4030404185a2 0x3a429e4049803e 0x10741f780230076 0x54c01981ff03de))))) (q (q (q (q (w 0x121c0c7807d0092 0x63c03e80490b2a 0x1040a94023890e 0x425384870092) (w 0x1f402480230b2a 0x42538487031e 0x18ca00dc01b007a 0x7fc2834023839e)) (q (w 0x6e00d84748067 0x5425f821904d1 0x65a00ac01b03ca 0x2ec012403b8592) (w 0x7c426e824705a2 0x94a020c01b06e2 0x5ec1fe840d0066 0x44c26f40338452))) (q (q (w 0x12440ab80ed036e 0xc9412d81830066 0x6c17b81e5002a 0x10e401d85448067) (w 0x12440e1803507fa 0x6c1b880a4806b 0x1514164806c8077 0x128401984a3006a)) (q (w 0x12a402e83bf0876 0x117a019c4b90082 0x12440df810b029e 0x62400c80b700a2) (w 0x126424384a900fa 0xf4019819f0076 0x65c16885948033 0xd604784848067)))) (q (q (q (w 0x64019819f002a 0xcac0664019807a 0x254123818305a6 0x6c1b88123010a) (w 0x13d40e784428067 0x1542374017802e 0x124417e80e303b2 0x1b41b9822909c6)) (q (w 0x80c19882d30942 0x127c254806509ce 0x11406d800e8077 0x12441de801303b2) (w 0x6c01984a90932 0x1b400b82d2801f 0x8ec135803b001e 0x12a402e805b082e))) (q (q (w 0x424c849f0066 0x3e00c803d0036 0x127c243807d0161 0x3c00c80138002) (w 0x6a007c01902a6 0x1042fe80d1005a 0x75c1d64019801e 0x1282016c01b06e2)) (q (w 0x7fc00e851b0a8a 0x13c14c829701d2 0x14421d83ef082e 0x62402e802b00b6) (w 0xb425484990946 0x121c13a819f002a 0x400880d30032 0x23c2ca4015801e)))))) (q (q (q (q (q (w 0x5c0134015802a 0xac1ff805d0036 0x15dc1be40178952 0x12441b582fd0386) (w 0xb4c036835f06e6 0x105c11d826b002e 0x17402d809109e2 0xcc24f84a90162)) (q (w 0x34400084b9008a 0xf406985fd002a 0x127a007c01b001e 0x3c24382750162) (w 0x540a980150002 0x13fc0ea8024801f 0x26a00ac0ef039a 0x39421b80fb0c0e))) (q (q (w 0xae424880a70a72 0xdc23d84430832 0x9cc2af80150952 0xa6414b820504da) (w 0x108420b848700fa 0x4008805d00b6 0x600780ef0036 0x4e00780ef0025)) (q (w 0x31c2d440018002 0xbdc0a5832d0c0e 0x4007801b006a 0x4aa000c4750026) (w 0x185a007c01105aa 0x20417680e90286 0x127c19f820305b6 0x12ac02d84310942)))) (q (q (q (w 0xc22009c00f0022 0xc03440158286 0x3a40cd8162802f 0x80c1fd8081094e) (w 0x6602d84310002 0x129c074819b0119 0x6410183fb0102 0x4250849f0946)) (q (w 0x4c17c805b0862 0x127a007c00f0022 0x3e0078011002e 0x454286819d09d5) (w 0x51c07784d30232 0x13b402f40118002 0x3c00080e1002f 0x400780bf0026))) (q (q (w 0xa2007c00f08e2 0x4e00783710656 0x3c078803f0ba5 0x5c40e080b68033) (w 0x1264279849108f6 0x14c401c401b8032 0xf042a583470106 0x1342d385af0146)) (q (w 0x3c000801b01aa 0x1cc02682208037 0xbd400480830c3a 0x6c06c81a1000a) (w 0xdd2002c0010032 0x5042d1401b801e 0x128c06a8341005e 0x126406f849108f6))))) (q (q (q (q (w 0x6c242802b07fe 0x2200ec00500e2 0x50430e85a5001a 0x10a012c001009a) (w 0x16418d85770796 0x129c2518075027a 0x94237849909e6 0x14c1ff8441003a)) (q (w 0xc00d84850056 0x772002c00500e2 0xd5c26885fb02b2 0x7600782f50bc2) (w 0x11ec20c85e10951 0x1400781530922 0x18c14580bc804f 0x13441bf815d00d6))) (q (q (w 0xcc4169801d00de 0x3c01380d90bc2 0x3aa00ec0050002 0x3a408e846f009a) (w 0xbbc02980c50882 0x126424f84a70946 0x16002801d095a 0x6e002801b0041)) (q (w 0xdc00d8011002d 0x16000800501c2 0x50c12482ab0141 0x3c00280010032) (w 0x23c007800a8023 0x11ba005c0050922 0x17c2bb802500ea 0x128c02984410016)))) (q (q (q (w 0x4404784850932 0xb4c194859a8017 0x53c1b884cf0b26 0x70420c81ad0952) (w 0x1264007847b06da 0x54c00f84070922 0x212008c0050016 0x5e00780010336)) (q (w 0xbd400440198026 0x40cd808b099a 0x11c071401b800a 0xc405382b3019e) (w 0x121c058823b00ee 0x12a40e1801b0006 0x400880d90032 0x7c20d84910932))) (q (q (w 0x140058153093e 0xd74095800c8023 0x102c2fb800900be 0x21c0458017099a) (w 0x3c00280010336 0xc2006c0110016 0x126423d836d0382 0x2c4243849102a6)) (q (w 0x2c24f800d0006 0xe40bb8252802f 0x70c01880a70566 0x1dc00b80130952) (w 0xc24380b10476 0x104c20d8011001a 0x54c2488203003e 0x40058499093e))))))) (q (q (q (w 0x4fc1564003800a 0x4002800301c2 0x2405a815a8007 0xd240078101072e) (w 0x3c00340058006 0x2242d88458800f 0x26007800102ae 0x32406184490b55)) (q (w 0x134c07280b50196 0x408080090342 0x2cc01140018692 0x29c04e80b88017) (w 0x5407284430946 0x40400484d3000e 0x141a4800f0002 0x11c4001800b0006))) (w 0x6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2076587 : (runProg 5 (evenMask 217) (s2076587,get4 s2076587 0) p2076587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h23 h48 h59 h61 h79 h84 h90 h95 h97 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u43 := (R (R (R Z4115 u48 48) u107 107) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u86 := (R (R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u84 84) u90 90) u114 114)
  have u22 := (R u86 Z1076 86)
  have good : Claims4 f s2076587 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u43 (R u39 Z1751 39) 43),Z3620,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u43 Z532 43),(R u98 Z2148 98),Z3960,(R u43 Z532 43)⟩,⟨(R u87 (R u86 Z1051 86) 87),(R (R Z2697 u84 84) u114 114),(R u87 (R u86 Z1051 86) 87),(R u87 (R u86 Z1051 86) 87)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3071,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z172,(R u98 Z1840 98),Z3735,Z172⟩,⟨Z614,(R u43 Z2227 43),(R (R Z4136 u48 48) u112 112),Z614⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u86 Z2783 86),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z3201 u61 61),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨(R u86 Z276 86),(R u98 Z1936 98),Z3826,(R u86 Z276 86)⟩,⟨Z721,(R u45 Z2339 45),Z721,Z721⟩,⟨(R u87 (R u86 Z1211 86) 87),Z2883,(R u87 (R u86 Z1211 86) 87),(R u87 (R u86 Z1211 86) 87)⟩,⟨Z1503,(R u63 Z3271 63),Z1503,Z1503⟩⟩,⟨⟨(R u65 Z437 65),(R Z2037 u48 48),Z3880,(R u65 Z437 65)⟩,⟨(R u79 Z809 79),(R Z2620 u59 59),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z2958,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z1628,Z3496,Z1628,Z1628⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u34 Z1810 34),Z3641,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z546,(R u98 Z2158 98),Z4045,Z546⟩,⟨(R u86 Z1058 86),Z2710,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1400,(R Z3094 u59 59),Z1400,Z1400⟩⟩,⟨⟨Z194,(R u45 (R u39 Z1866 39) 45),Z3773,Z194⟩,⟨(R u45 Z628 45),(R Z2249 u48 48),(R (R Z4140 u48 48) u112 112),(R u45 Z628 45)⟩,⟨(R u87 Z1156 87),(R u86 Z2795 86),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1464,(R (R Z3224 u125 125) u128 128),Z1464,Z1464⟩⟩,⟨⟨(R u87 Z329 87),(R u98 Z1943 98),Z3835,(R u87 Z329 87)⟩,⟨(R u111 (R u79 Z763 79) 111),Z2488,(R u111 (R u79 Z763 79) 111),(R u111 (R u79 Z763 79) 111)⟩,⟨(R u87 Z1218 87),(R (R Z2906 u119 119) u128 128),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z1516,Z3323,Z1516,Z1516⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2059 u103 103) u112 112),Z3884,(R u65 Z446 65)⟩,⟨Z917,(R (R Z2645 u119 119) u123 123),Z917,Z917⟩,⟨Z1341,(R (R Z2964 u123 123) u125 125),Z1341,Z1341⟩,⟨Z1632,Z3574,Z1632,Z1632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1826 98),Z3684,(R u65 Z117 65)⟩,⟨Z571,(R u43 Z2174 43),(R (R Z4056 u48 48) u112 112),Z571⟩,⟨Z1069,Z2733,Z1069,Z1069⟩,⟨Z1406,(R (R Z3119 u123 123) u128 128),Z1406,Z1406⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3787,(R u1 Z211 1)⟩,⟨(R u79 Z646 79),(R (R Z2271 u107 107) u112 112),Z4161,(R u79 Z646 79)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R u63 Z2811 63),(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨(R Z1473 u61 61),(R u63 Z3234 63),(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R u39 Z1970 39),Z3858,(R u87 (R u79 Z343 79) 87)⟩,⟨Z777,Z2525,Z777,Z777⟩,⟨Z1248,Z2912,Z1248,Z1248⟩,⟨(R u86 Z1535 86),Z3333,(R u86 Z1535 86),(R u86 Z1535 86)⟩⟩,⟨⟨Z455,(R u45 (R u43 Z2076 43) 45),Z3923,Z455⟩,⟨(R u87 Z961 87),Z2655,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1364 u59 59),Z2992,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R (R Z1656 u95 95) u128 128),Z3589,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1836 98),Z3721,(R u65 Z128 65)⟩,⟨Z584,(R (R (R u43 Z2195 43) u47 47) u59 59),(R (R Z4070 u48 48) u112 112),Z584⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z2752 u119 119) u125 125),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1427,Z3194,Z1427,Z1427⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1911 34),Z3801,(R u65 Z237 65)⟩,⟨Z671,(R (R (R u45 Z2300 45) u47 47) u61 61),Z671,Z671⟩,⟨Z1182,(R u63 (R u39 Z2823 39) 63),Z1182,Z1182⟩,⟨(R (R Z1496 u95 95) u125 125),(R u63 Z3265 63),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z403,(R (R u39 Z1984 39) u47 47),Z3866,Z403⟩,⟨(R u79 Z804 79),Z2594,(R u79 Z804 79),(R u79 Z804 79)⟩,⟨Z1277,(R (R Z2935 u59 59) u61 61),Z1277,Z1277⟩,⟨(R u63 Z1557 63),Z3341,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R u43 Z516 43),(R u34 Z2128 34),Z3945,(R u43 Z516 43)⟩,⟨(R u18 Z983 18),Z2679,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1381,(R (R Z3013 u90 90) u114 114),Z1381,Z1381⟩,⟨(R u98 Z1736 98),Z3596,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u43 (R u39 Z1763 39) 43),Z3632,(R u65 Z24 65)⟩,⟨(R u79 Z539 79),(R u98 Z2151 98),Z4034,(R u79 Z539 79)⟩,⟨(R u87 (R u86 Z1052 86) 87),(R (R Z2699 u84 84) u114 114),(R u87 (R u86 Z1052 86) 87),(R u87 (R u86 Z1052 86) 87)⟩,⟨Z1394,Z3085,Z1394,Z1394⟩⟩,⟨⟨Z185,(R u98 Z1841 98),Z3739,Z185⟩,⟨Z616,(R u43 Z2231 43),(R (R Z4137 u48 48) u112 112),Z616⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u86 Z2788 86),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R (R Z1444 u84 84) u90 90),Z3220,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨(R u86 Z281 86),(R u98 Z1937 98),Z3829,(R u86 Z281 86)⟩,⟨(R u111 (R u79 Z754 79) 111),Z2374,(R u111 (R u79 Z754 79) 111),(R u111 (R u79 Z754 79) 111)⟩,⟨(R u87 (R u86 Z1212 86) 87),Z2884,(R u87 (R u86 Z1212 86) 87),(R u87 (R u86 Z1212 86) 87)⟩,⟨Z1504,(R u63 Z3273 63),Z1504,Z1504⟩⟩,⟨⟨(R u65 Z440 65),Z2053,Z3881,(R u65 Z440 65)⟩,⟨(R u79 Z811 79),Z2624,(R u79 Z811 79),(R u79 Z811 79)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z2959 u123 123) u125 125),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z1629,Z3524,Z1629,Z1629⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u34 Z1811 34),Z3658,(R u1 Z99 1)⟩,⟨(R u79 Z550 79),(R u98 Z2160 98),Z4046,(R u79 Z550 79)⟩,⟨(R u87 Z1063 87),(R Z2721 u61 61),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z1401,(R Z3096 u59 59),Z1401,Z1401⟩⟩,⟨⟨(R u1 Z205 1),(R u45 (R u39 Z1867 39) 45),Z3774,(R u1 Z205 1)⟩,⟨(R u45 Z637 45),Z2265,Z4153,(R u45 Z637 45)⟩,⟨(R u87 Z1158 87),(R u86 Z2799 86),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R Z1469 u61 61),(R (R Z3225 u125 125) u128 128),(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨(R u87 Z332 87),(R u98 Z1948 98),Z3837,(R u87 Z332 87)⟩,⟨(R u111 (R u79 Z765 79) 111),Z2499,(R u111 (R u79 Z765 79) 111),(R u111 (R u79 Z765 79) 111)⟩,⟨(R u86 Z1223 86),(R (R Z2907 u119 119) u128 128),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨(R u86 Z1528 86),Z3325,(R u86 Z1528 86),(R u86 Z1528 86)⟩⟩,⟨⟨(R u65 Z449 65),Z2064,Z3885,(R u65 Z449 65)⟩,⟨Z926,(R (R Z2646 u119 119) u123 123),Z926,Z926⟩,⟨Z1344,Z2965,Z1344,Z1344⟩,⟨Z1644,Z3575,Z1644,Z1644⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1827 98),Z3686,(R u65 Z125 65)⟩,⟨Z572,(R u43 Z2179 43),Z4060,Z572⟩,⟨(R u86 (R u82 Z1103 82) 86),(R (R Z2747 u119 119) u125 125),(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1411,(R (R Z3120 u123 123) u128 128),Z1411,Z1411⟩⟩,⟨⟨(R u65 Z231 65),Z1905,Z3789,(R u65 Z231 65)⟩,⟨(R u79 Z647 79),(R u45 Z2294 45),Z4164,(R u79 Z647 79)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R u63 (R u39 Z2814 39) 63),(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨Z1481,(R u63 Z3236 63),Z1481,Z1481⟩⟩,⟨⟨Z362,(R (R u39 Z1979 39) u47 47),Z3860,Z362⟩,⟨Z789,(R (R (R Z2537 u81 81) u97 97) u114 114),Z789,Z789⟩,⟨(R Z1256 u17 17),Z2922,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u86 Z1540 86),Z3335,(R u86 Z1540 86),(R u86 Z1540 86)⟩⟩,⟨⟨Z486,(R u45 (R u43 Z2077 43) 45),Z3925,Z486⟩,⟨(R u87 Z962 87),Z2656,(R u87 Z962 87),(R u87 Z962 87)⟩,⟨(R Z1366 u59 59),Z2994,(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3591,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1837 98),Z3722,(R u65 Z130 65)⟩,⟨Z593,(R (R (R u43 Z2196 43) u47 47) u59 59),Z4075,Z593⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2753,(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1430,(R Z3198 u61 61),Z1430,Z1430⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1916 34),Z3803,(R u65 Z238 65)⟩,⟨Z718,(R (R (R u45 Z2302 45) u47 47) u61 61),Z718,Z718⟩,⟨Z1199,Z2875,Z1199,Z1199⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z3266 63),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z406,Z2011,Z3873,Z406⟩,⟨(R u79 Z805 79),(R Z2615 u59 59),(R u79 Z805 79),(R u79 Z805 79)⟩,⟨Z1280,(R (R Z2938 u59 59) u61 61),Z1280,Z1280⟩,⟨(R u63 Z1560 63),Z3343,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨(R u43 Z521 43),(R u34 Z2131 34),(R (R Z3952 u48 48) u112 112),(R u43 Z521 43)⟩,⟨Z1023,Z2681,Z1023,Z1023⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3015 u90 90) u114 114),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1739 98),Z3613,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u43 (R u39 Z1764 39) 43),Z3635,(R u65 Z25 65)⟩,⟨(R u79 Z543 79),(R u98 Z2154 98),Z4035,(R u79 Z543 79)⟩,⟨(R u87 (R u86 Z1053 86) 87),Z2700,(R u87 (R u86 Z1053 86) 87),(R u87 (R u86 Z1053 86) 87)⟩,⟨Z1395,(R Z3092 u59 59),Z1395,Z1395⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1852,Z3756,(R (R Z190 u66 66) u84 84)⟩,⟨Z617,(R u43 Z2232 43),(R (R Z4138 u48 48) u112 112),Z617⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u86 Z2789 86),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R (R Z1446 u84 84) u90 90),Z3221,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩⟩,⟨⟨(R u86 Z287 86),(R u98 Z1938 98),Z3830,(R u86 Z287 86)⟩,⟨(R u111 (R u79 Z757 79) 111),Z2375,(R u111 (R u79 Z757 79) 111),(R u111 (R u79 Z757 79) 111)⟩,⟨(R u87 Z1216 87),Z2898,(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨Z1510,Z3317,Z1510,Z1510⟩⟩,⟨⟨(R u65 Z441 65),Z2056,Z3882,(R u65 Z441 65)⟩,⟨Z815,(R (R Z2641 u119 119) u123 123),Z815,Z815⟩,⟨(R u18 Z1293 18),(R (R Z2960 u123 123) u125 125),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z1630,Z3559,Z1630,Z1630⟩⟩⟩,⟨⟨⟨Z113,(R u34 Z1813 34),Z3680,Z113⟩,⟨(R u79 Z555 79),(R u98 Z2163 98),Z4048,(R u79 Z555 79)⟩,⟨(R u87 Z1064 87),(R Z2724 u61 61),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1403,Z3112,Z1403,Z1403⟩⟩,⟨⟨(R u1 Z206 1),(R u39 Z1868 39),Z3784,(R u1 Z206 1)⟩,⟨(R u45 Z638 45),Z2269,Z4154,(R u45 Z638 45)⟩,⟨(R u87 Z1161 87),(R Z2800 u114 114),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z1470 u61 61),(R (R Z3226 u125 125) u128 128),(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R u98 Z1949 98),Z3849,(R u87 (R u79 Z334 79) 87)⟩,⟨(R u111 (R u79 Z768 79) 111),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u111 (R u79 Z768 79) 111),(R u111 (R u79 Z768 79) 111)⟩,⟨(R u86 Z1224 86),(R (R Z2909 u119 119) u128 128),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z1530,Z3327,Z1530,Z1530⟩⟩,⟨⟨(R u65 Z450 65),(R u45 (R u43 Z2065 43) 45),Z3886,(R u65 Z450 65)⟩,⟨Z937,Z2647,Z937,Z937⟩,⟨Z1349,Z2966,Z1349,Z1349⟩,⟨Z1649,Z3578,Z1649,Z1649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1828 98),Z3691,(R u65 Z126 65)⟩,⟨Z573,(R (R (R u43 Z2191 43) u47 47) u59 59),Z4061,Z573⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z2748 u119 119) u125 125),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1413,(R (R Z3122 u123 123) u128 128),Z1413,Z1413⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1906 34),Z3791,(R u65 Z232 65)⟩,⟨(R u79 Z656 79),(R (R (R u45 Z2297 45) u47 47) u61 61),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R u63 Z2817 63),(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨Z1490,(R u63 Z3245 63),Z1490,Z1490⟩⟩,⟨⟨Z363,(R (R u39 Z1982 39) u47 47),Z3861,Z363⟩,⟨Z791,(R (R (R Z2538 u81 81) u97 97) u114 114),Z791,Z791⟩,⟨Z1273,Z2932,Z1273,Z1273⟩,⟨(R u86 Z1541 86),Z3337,(R u86 Z1541 86),(R u86 Z1541 86)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R (R (R Z2112 u97 97) u107 107) u109 109),(R (R Z3931 u48 48) u112 112),(R (R Z510 u66 66) u90 90)⟩,⟨Z963,(R Z2671 u50 50),Z963,Z963⟩,⟨Z1369,Z2997,Z1369,Z1369⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3593,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨Z139,(R u98 Z1838 98),Z3724,Z139⟩,⟨Z612,Z2223,Z4077,Z612⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2755,(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,⟨Z1439,(R Z3199 u61 61),Z1439,Z1439⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1917 34),Z3806,(R u65 Z239 65)⟩,⟨Z719,Z2329,Z719,Z719⟩,⟨Z1202,Z2880,Z1202,Z1202⟩,⟨(R (R Z1499 u95 95) u125 125),(R u63 Z3268 63),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z423 1),(R u39 Z2014 39),Z3874,(R u1 Z423 1)⟩,⟨(R u79 Z806 79),(R Z2616 u59 59),(R u79 Z806 79),(R u79 Z806 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2947,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u63 Z1566 63),Z3488,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u43 Z522 43),(R u34 Z2134 34),Z3956,(R u43 Z522 43)⟩,⟨Z1043,Z2690,Z1043,Z1043⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z3016 u90 90) u114 114),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3614,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z1794 u97 97) u103 103) u107 107),Z3639,(R u65 Z28 65)⟩,⟨(R u79 Z544 79),(R u98 Z2157 98),(R (R Z4041 u48 48) u112 112),(R u79 Z544 79)⟩,⟨(R u86 Z1057 86),Z2707,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1399,(R Z3093 u59 59),Z1399,Z1399⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u45 (R u39 Z1854 39) 45),Z3763,(R (R Z191 u66 66) u84 84)⟩,⟨Z618,(R u43 Z2233 43),(R (R Z4139 u48 48) u112 112),Z618⟩,⟨(R u86 Z1126 86),(R u86 Z2794 86),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1447,Z3222,Z1447,Z1447⟩⟩,⟨⟨Z300,(R u98 Z1942 98),Z3833,Z300⟩,⟨(R u111 (R u79 Z759 79) 111),(R (R Z2377 u109 109) u112 112),(R u111 (R u79 Z759 79) 111),(R u111 (R u79 Z759 79) 111)⟩,⟨(R u87 Z1217 87),Z2904,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z1513,Z3318,Z1513,Z1513⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z2058 u103 103) u112 112),Z3883,(R u65 Z443 65)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R (R Z2642 u119 119) u123 123),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨(R u18 Z1306 18),(R (R Z2961 u123 123) u125 125),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z1631,Z3572,Z1631,Z1631⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1824,Z3682,(R u65 Z115 65)⟩,⟨Z565,(R u43 Z2172 43),Z4050,Z565⟩,⟨(R u87 Z1065 87),(R Z2726 u61 61),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z1404,(R (R Z3118 u123 123) u128 128),Z1404,Z1404⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z1899 u97 97) u103 103) u109 109),Z3786,(R u1 Z207 1)⟩,⟨(R u79 Z645 79),(R (R Z2270 u107 107) u112 112),Z4158,(R u79 Z645 79)⟩,⟨(R u87 Z1167 87),(R u63 Z2808 63),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R Z1471 u61 61),(R (R Z3227 u125 125) u128 128),(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R u98 Z1950 98),Z3854,(R u87 (R u79 Z340 79) 87)⟩,⟨(R (R u79 Z771 79) u95 95),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R u79 Z771 79) u95 95),(R (R u79 Z771 79) u95 95)⟩,⟨Z1235,(R (R Z2910 u119 119) u128 128),Z1235,Z1235⟩,⟨(R u86 Z1534 86),Z3328,(R u86 Z1534 86),(R u86 Z1534 86)⟩⟩,⟨⟨(R u65 Z452 65),(R u43 Z2067 43),(R (R Z3909 u48 48) u112 112),(R u65 Z452 65)⟩,⟨(R u87 Z960 87),Z2652,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R Z1363 u59 59),(R Z2990 u50 50),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3579,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1829 98),Z3719,(R u65 Z127 65)⟩,⟨Z575,(R (R (R u43 Z2193 43) u47 47) u59 59),Z4064,Z575⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z2750 u119 119) u125 125),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1426,Z3177,Z1426,Z1426⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1910 34),Z3800,(R u65 Z233 65)⟩,⟨(R u79 Z658 79),(R (R (R u45 Z2299 45) u47 47) u61 61),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R u63 (R u39 Z2820 39) 63),(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u63 (R (R (R Z3247 u47 47) u59 59) u61 61) 63),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z400,(R (R u39 Z1983 39) u47 47),Z3863,Z400⟩,⟨Z794,(R (R (R Z2539 u81 81) u97 97) u114 114),Z794,Z794⟩,⟨Z1274,(R (R Z2933 u59 59) u61 61),Z1274,Z1274⟩,⟨(R u86 Z1546 86),Z3339,(R u86 Z1546 86),(R u86 Z1546 86)⟩⟩,⟨⟨Z512,(R u34 Z2125 34),Z3938,Z512⟩,⟨(R (R Z967 u81 81) u84 84),Z2678,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1370,Z3003,Z1370,Z1370⟩,⟨(R u98 Z1735 98),Z3595,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨Z141,(R u98 Z1839 98),Z3725,Z141⟩,⟨Z613,(R u43 Z2226 43),(R (R Z4135 u48 48) u112 112),Z613⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2781,(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z3200 u61 61),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩⟩,⟨⟨Z244,(R u98 Z1932 98),Z3823,Z244⟩,⟨Z720,(R u45 Z2337 45),Z720,Z720⟩,⟨(R u87 (R u86 Z1210 86) 87),Z2881,(R u87 (R u86 Z1210 86) 87),(R u87 (R u86 Z1210 86) 87)⟩,⟨Z1500,(R u63 Z3269 63),Z1500,Z1500⟩⟩,⟨⟨(R u65 Z434 65),(R u39 Z2021 39),Z3875,(R u65 Z434 65)⟩,⟨(R u79 Z808 79),(R Z2619 u59 59),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z2948,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z1606,Z3495,Z1606,Z1606⟩⟩,⟨⟨(R u43 Z528 43),(R u98 Z2145 98),Z3957,(R u43 Z528 43)⟩,⟨(R (R (R Z1044 u17 17) u22 22) u23 23),(R (R Z2696 u84 84) u114 114),(R (R (R Z1044 u17 17) u22 22) u23 23),(R (R (R Z1044 u17 17) u22 22) u23 23)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3017 u90 90) u114 114),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1746,Z3619,Z1746,Z1746⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2076587 ok2076587)
