import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2563741 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3359083) (lf 141838208024582) (lf 141838208024582)) (lf 129205167055019) (lf 1053962173398221003) (lf 1630362445917274154)) (node (node (lf 1171471) (lf 85772107743256) (lf 1171471) (lf 1171471)) (lf 63225610018867) (lf 132505178546321) (lf 1666395090623021106)) (node (node (lf 118209782145159) (lf 126456320278586) (lf 118209782145159) (lf 118209782145159)) (lf 8120639513) (lf 16711868569) (lf 8658067569)) (node (lf 123705863938193) (lf 11806492702015303909424) (lf 6510338139) (lf 3359035))) (node (node (node (lf 10134610055) (lf 3539313) (lf 10134610055) (lf 10134610055)) (lf 12684992683) (lf 13758980237) (lf 13429734148749316948012)) (node (node (lf 1187857) (lf 113260167282716) (lf 1187857) (lf 1187857)) (lf 133603213631667) (lf 12470512451469814947858) (lf 13724918087124272185396)) (node (node (lf 50031738724379) (lf 123159664394326) (lf 50031738724379) (lf 50031738724379)) (lf 11584834533905444192282) (lf 12765570287955625001034) (lf 3326211)) (node (lf 56628540137479) (lf 56630151012359) (lf 63229100089443) (lf 3227973))) (node (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (lf 11142112670088899674126) (lf 12322848423038629232654) (lf 1974507)) (node (node (lf 5570224147) (lf 1835104) (lf 5570224147) (lf 5570224147)) (lf 16443154611) (lf 7852433491) (lf 1693423836756607080)) (node (node (lf 981886983751221386) (lf 131956428636256) (lf 981886983751221386) (lf 981886983751221386)) (lf 68723570860077) (lf 68725987057755) (lf 3375389)) (node (lf 3288670247) (lf 5436416071) (lf 15638257891) (lf 3293523))) (node (node (node (lf 13624369291) (lf 3506559) (lf 13624369291) (lf 13624369291)) (lf 7583703085) (lf 62128917192721) (lf 13577380161132188991568)) (node (node (lf 99516339658901) (lf 136351119769646) (lf 99516339658901) (lf 99516339658901)) (lf 101167352135830) (lf 1540282755446358038) (lf 14020102025498287898684)) (node (node (lf 8117414155484147122316) (lf 136355683172466) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1135011022429913260) (lf 139103053766861) (lf 3309867)) (node (lf 8560118009301034123400) (lf 58829979623499) (lf 136905372803303) (lf 3440993)))) (node (node (node (node (lf 9799024774) (lf 3506539) (lf 9799024774) (lf 9799024774)) (lf 1053937981860438154) (lf 1053962173398212746) (lf 130307900137643)) (node (node (lf 43433863536647) (lf 113259898847256) (lf 43433863536647) (lf 43433863536647)) (lf 63225878470707) (lf 8855378520966094717072) (lf 134156727894194)) (node (node (lf 31337759285257) (lf 136351925076026) (lf 31337759285257) (lf 31337759285257)) (lf 101717107875993) (lf 16711950537) (lf 8658034785)) (node (lf 160532187676712) (lf 11806492700915523780640) (lf 6376087631) (lf 3522875))) (node (node (node (lf 13355901063) (lf 3473779) (lf 13355901063) (lf 13355901063)) (lf 11879686285) (lf 15906611405) (lf 132507057873101)) (node (node (lf 82209907429036952849055752) (lf 126454307012636) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1089971177462849682) (lf 118211795902611) (lf 136905641320661)) (node (node (lf 10404368996933625331722) (lf 133055269191766) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 102816351084699) (lf 121510733439179) (lf 3482023)) (node (lf 100617059377319) (lf 118211393167559) (lf 133606435250403) (lf 3211591))) (node (node (node (lf 5033287691) (lf 3375485) (lf 5033287691) (lf 5033287691)) (lf 11879702695) (lf 13893198023) (lf 1925351)) (node (node (lf 10403094675) (lf 1982578) (lf 10403094675) (lf 10403094675)) (lf 9002857885867424759956) (lf 16443416787) (lf 16712114409)) (node (node (lf 88521223397517) (lf 128658296356966) (lf 88521223397517) (lf 88521223397517)) (lf 4094009373) (lf 68725987057749) (lf 3326241)) (node (lf 3825541129) (lf 14027399367) (lf 1044962122311188646) (lf 3473751))) (node (node (node (lf 9887797121270329483274) (lf 1179664) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 97318524526737) (lf 132505178595533) (lf 16175177937)) (node (node (lf 30238247673875) (lf 119858981978166) (lf 30238247673875) (lf 30238247673875)) (lf 1515577) (lf 14430134423) (lf 139104127525053)) (node (lf 2214830105) (lf 516155) (lf 123709890928797) (lf 3457327)) (node (lf 58827831877675) (lf 58829979607051) (lf 136905372803241) (lf 3539297)))) (node (node (node (node (lf 4764852231) (lf 3342701) (lf 4764852231) (lf 4764852231)) (lf 3288703019) (lf 7315497035) (lf 1941613)) (node (node (lf 96216999387271) (lf 128653061865496) (lf 96216999387271) (lf 96216999387271)) (lf 11289920813158069854226) (lf 63227757764691) (lf 2007157)) (node (node (lf 101715094462601) (lf 123159127523406) (lf 101715094462601) (lf 101715094462601)) (lf 136901614182553) (lf 1117015867253227720) (lf 1056865)) (node (lf 12081004712) (lf 1745097) (lf 12987084341976450695248) (lf 3408193))) (node (node (node (lf 92918464454791) (lf 3309941) (lf 92918464454791) (lf 92918464454791)) (lf 15906218125) (lf 1695823) (lf 139104396091597)) (node (node (lf 7674566190327676371080) (lf 136349911810076) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094074931) (lf 120410953375891) (lf 139104933028053)) (node (node (lf 120407060603019) (lf 126458467762266) (lf 120407060603019) (lf 120407060603019)) (lf 846779546229620890) (lf 120960977617098) (lf 3293453)) (node (lf 127004935774343) (lf 118211393151111) (lf 1892455) (lf 3342667))) (node (node (node (lf 9597722763) (lf 3473789) (lf 9597722763) (lf 9597722763)) (lf 792729753094504590) (lf 62127843434573) (lf 1892527)) (node (node (lf 14161207443) (lf 102266258800686) (lf 14161207443) (lf 14161207443)) (lf 11437260579666835947558) (lf 1745045) (lf 136905574121656)) (node (node (lf 121506572230797) (lf 138553901154406) (lf 121506572230797) (lf 121506572230797)) (lf 103916399665309) (lf 68725987057693) (lf 3260709)) (node (lf 11342766217) (lf 15638077641) (lf 62129454243881) (lf 3391835))) (node (node (node (lf 95118293049483) (lf 113259361976336) (lf 95118293049483) (lf 95118293049483)) (lf 132503030849681) (lf 132506252353743) (lf 1085497268139327664)) (node (node (lf 47832446984199) (lf 131953610063926) (lf 47832446984199) (lf 47832446984199)) (lf 3825655833) (lf 15101255893) (lf 139104060407996)) (node (lf 6509830173) (lf 4228341807) (lf 139103053717661) (lf 3277107)) (node (lf 58827831861259) (lf 120410416455883) (lf 1117020816129196200) (lf 3359079)))) (node (node (node (node (lf 9597689991) (lf 3441009) (lf 9597689991) (lf 9597689991)) (lf 4094042157) (lf 7315628109) (lf 68726792478797)) (node (node (lf 113811198697607) (lf 138548666662936) (lf 113811198697607) (lf 113811198697607)) (lf 133602945179827) (lf 63228026216531) (lf 68727329415253)) (node (node (lf 12416458905) (lf 133054732320846) (lf 12416458905) (lf 12416458905)) (lf 33539064487979) (lf 1794139) (lf 3227907)) (node (lf 56628540153895) (lf 56630151028807) (lf 12987084341976316379168) (lf 3522881))) (node (node (node (lf 110511187435657) (lf 3408249) (lf 110511187435657) (lf 110511187435657)) (lf 26941189349391) (lf 43435743043599) (lf 1135039063399416012)) (node (node (lf 7674638256168252833928) (lf 1523770) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7852236853) (lf 1089988771796639890) (lf 1135041812513849524)) (node (node (lf 837755303000948874) (lf 136354072559706) (lf 837755303000948874) (lf 837755303000948874)) (lf 4094124077) (lf 120410617757850) (lf 3211543)) (node (lf 1035927981531660455) (lf 963883583378350214) (lf 1612345848116297798) (lf 3490127))) (node (node (node (lf 10403045515) (lf 3383707) (lf 10403045515) (lf 10403045515)) (lf 62125695688745) (lf 53331750412305) (lf 62129722695761)) (node (node (lf 7748434236364146507923) (lf 126455514972206) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717107957927) (lf 1761367) (lf 68727329235005)) (node (node (lf 6936696433977169445004) (lf 138554169589866) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021021) (lf 139103322218715) (lf 3211559)) (node (lf 15637815465) (lf 15638012041) (lf 66528037642281) (lf 3539291))) (node (node (node (lf 112711552868493) (lf 131951059927056) (lf 112711552868493) (lf 112711552868493)) (lf 1080961229026328720) (lf 123709085556881) (lf 63228563054643)) (node (node (lf 100615582834823) (lf 113262180548666) (lf 100615582834823) (lf 100615582834823)) (lf 3825639449) (lf 16711950551) (lf 1056831)) (node (lf 6509830161) (lf 4094107697) (lf 9298167940976811344028) (lf 3424567)) (node (lf 102816082665643) (lf 129206375243915) (lf 59930564976683) (lf 3506535))))) (node (node (node (node (node (lf 1138823) (lf 3391851) (lf 1138823) (lf 1138823)) (lf 129205167022219) (lf 981897982156300426) (lf 1630361895557480490)) (node (node (lf 43431850270727) (lf 1245208) (lf 43431850270727) (lf 43431850270727)) (lf 63225878454323) (lf 132506252353681) (lf 134706483716307)) (node (node (lf 963853893275631750) (lf 128655343566906) (lf 963853893275631750) (lf 963853893275631750)) (lf 94300641405253634983526424) (lf 16711950549) (lf 8658067553)) (node (lf 123705863905425) (lf 11806492702015303909408) (lf 6510338135) (lf 3391803))) (node (node (node (lf 11208351879) (lf 3359091) (lf 11208351879) (lf 11208351879)) (lf 11611234445) (lf 14832771277) (lf 13429788191944845393964)) (node (node (lf 44532435656719) (lf 117658213859356) (lf 44532435656719) (lf 44532435656719)) (lf 133602945163411) (lf 12470512453668838203410) (lf 13724936101522781667380)) (node (node (lf 50031738707987) (lf 126458199326806) (lf 50031738707987) (lf 50031738707987)) (lf 103916399648939) (lf 12765570287955625000986) (lf 3350935)) (node (lf 10846928735012546469894) (lf 56630687883271) (lf 194620672491619) (lf 3293509))) (node (node (node (lf 2885787659) (lf 3539321) (lf 2885787659) (lf 2885787659)) (lf 11142112670088899641358) (lf 114912858300615) (lf 1974503)) (node (node (lf 3422773267) (lf 1884262) (lf 3422773267) (lf 3422773267)) (lf 12685090997) (lf 7852499029) (lf 13872528070710125199416)) (node (node (lf 1286173) (lf 133055940280416) (lf 1286173) (lf 1286173)) (lf 68723570860061) (lf 53332555816989) (lf 3522845)) (node (lf 3825541159) (lf 7047028807) (lf 15504007367) (lf 3342675))) (node (node (node (lf 13624500363) (lf 3539327) (lf 13624500363) (lf 13624500363)) (lf 3288670225) (lf 101553310987325458780586000) (lf 13577380161132188991536)) (node (node (lf 117108525703317) (lf 138550143057966) (lf 117108525703317) (lf 117108525703317)) (lf 828762948696850582) (lf 1540282755446259734) (lf 139104664527069)) (node (node (lf 8117414157133615890572) (lf 138554706460786) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1135011022429913244) (lf 121510733389981) (lf 3359023)) (node (lf 1400875) (lf 58829979639883) (lf 136904835915977) (lf 3473761)))) (node (node (node (node (lf 1105927) (lf 3539307) (lf 1105927) (lf 1105927)) (lf 1053944578930204810) (lf 1679437) (lf 15772442795)) (node (node (lf 9961593089371192508422) (lf 119856968712216) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 63225610002451) (lf 8855446076609906933904) (lf 134156727763122)) (node (node (lf 84122774184073) (lf 138550948364346) (lf 84122774184073) (lf 84122774184073)) (lf 136901614297257) (lf 15101141145) (lf 1056889)) (node (lf 1417385) (lf 696397) (lf 6376054863) (lf 3277117))) (node (node (node (lf 13356032135) (lf 3506547) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 14832738445) (lf 139104127639757)) (node (node (lf 114910844559501) (lf 128653330300956) (lf 114910844559501) (lf 114910844559501)) (lf 1089973376486105234) (lf 133605361361107) (lf 136905641320629)) (node (node (lf 102814874558611) (lf 136353804124246) (lf 102814874558611) (lf 102814874558611)) (lf 103366643826858) (lf 121510733439131) (lf 3514795)) (node (lf 96218610196615) (lf 113812943986823) (lf 15705358563) (lf 3375433))) (node (node (node (lf 2885902347) (lf 3391869) (lf 2885902347) (lf 2885902347)) (lf 11745452199) (lf 936862535504150670) (lf 1925327)) (node (node (lf 12013707411) (lf 2031736) (lf 12013707411) (lf 12013707411)) (lf 1499191) (lf 14295916693) (lf 136905641238713)) (node (node (lf 103914654638235) (lf 131956831289446) (lf 103914654638235) (lf 103914654638235)) (lf 8389107757) (lf 53332555767837) (lf 3178789)) (node (lf 7046897705) (lf 1646791) (lf 1908841) (lf 3490135))) (node (node (node (lf 86321394720907) (lf 95667175669776) (lf 86321394720907) (lf 86321394720907)) (lf 132503030849709) (lf 114912858316945) (lf 16175177905)) (node (node (lf 30238247673863) (lf 123157516910646) (lf 30238247673863) (lf 30238247673863)) (lf 3825655861) (lf 14430036119) (lf 139104597410012)) (node (lf 53328528777241) (lf 516151) (lf 139103322218701) (lf 3506479)) (node (lf 32438747488267) (lf 12175256455500821782538) (lf 136904835670185) (lf 3162467)))) (node (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (lf 4094009387) (lf 5167996941) (lf 68727060930667)) (node (node (lf 113809185431687) (lf 131951596797976) (lf 113809185431687) (lf 113809185431687)) (lf 11289920815357093109778) (lf 47834460741651) (lf 68727597867123)) (node (node (lf 10268893321) (lf 126457662455886) (lf 10268893321) (lf 10268893321)) (lf 1116994424628740264) (lf 1008923978503880856) (lf 3162371)) (node (lf 1368103) (lf 1745101) (lf 12987084341976450695200) (lf 3440961))) (node (node (node (lf 110510650499207) (lf 3342709) (lf 110510650499207) (lf 110510650499207)) (lf 8707709976289488486540) (lf 44535523139655) (lf 139104396091565)) (node (node (lf 7674638247921714299016) (lf 138548935098396) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852171315) (lf 133605092909203) (lf 139104933028021)) (node (node (lf 120409073885339) (lf 128657491050586) (lf 120409073885339) (lf 120409073885339)) (lf 102816283967642) (lf 990912328639266970) (lf 3244303)) (node (lf 100617059360903) (lf 127007486173319) (lf 57731273482311) (lf 3359055))) (node (node (node (lf 10403029131) (lf 3506557) (lf 10403029131) (lf 10403029131)) (lf 1450033) (lf 53331750412361) (lf 1695919)) (node (node (lf 12013756563) (lf 113261375242286) (lf 12013756563) (lf 12013756563)) (lf 11437260579666835947542) (lf 16443482325) (lf 2072701)) (node (node (lf 121508719730843) (lf 131957099724906) (lf 121508719730843) (lf 121508719730843)) (lf 139100906021045) (lf 68725718556701) (lf 3309861)) (node (lf 15637749927) (lf 14027399305) (lf 66527500755017) (lf 3440987))) (node (node (node (lf 112710479093899) (lf 123154966773776) (lf 112710479093899) (lf 112710479093899)) (lf 132503030833297) (lf 123709085573265) (lf 1990771)) (node (node (lf 10256632912558071889926) (lf 133053121708086) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 8120639543) (lf 16711868629) (lf 1139544861982818492)) (node (lf 2214797329) (lf 4228309039) (lf 139103053652125) (lf 3309875)) (node (lf 10994520702001000833034) (lf 113813212455051) (lf 1117024664621220008) (lf 3408231)))) (node (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (lf 7315267629) (lf 14027432139) (lf 68726792478765)) (node (node (lf 783705509597364358) (lf 1277980) (lf 783705509597364358) (lf 783705509597364358)) (lf 102816485367955) (lf 50033618214931) (lf 68727329415221)) (node (node (lf 12416393353) (lf 136353267253326) (lf 12416393353) (lf 12416393353)) (lf 11584834534455804051498) (lf 51133398278219) (lf 3260675)) (node (lf 30239724199943) (lf 56630687899719) (lf 15101305041) (lf 3547567))) (node (node (node (lf 900803498022609030) (lf 3424633) (lf 900803498022609030) (lf 900803498022609030)) (lf 26941189316623) (lf 12322848423588720623686) (lf 1135039063399415980)) (node (node (lf 1204243) (lf 1687630) (lf 1204243) (lf 1204243)) (lf 12416622771) (lf 1089990970819895442) (lf 1135043461982617780)) (node (node (lf 981870491076804746) (lf 138553095848026) (lf 981870491076804746) (lf 981870491076804746)) (lf 4094124061) (lf 1810525) (lf 3277079)) (node (lf 1035923583082487942) (lf 1035941177416278150) (lf 1612345848116297766) (lf 3211601))) (node (node (node (lf 11476787339) (lf 3408255) (lf 11476787339) (lf 11476787339)) (lf 3288719377) (lf 62127843434513) (lf 62129722695729)) (node (node (lf 29139004497941) (lf 128654538260526) (lf 29139004497941) (lf 29139004497941)) (lf 101717107957911) (lf 52232641470535) (lf 14020102025498824900700)) (node (node (lf 8117288054694580748428) (lf 133057014022256) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100905971869) (lf 123709890977949) (lf 3326247)) (node (lf 12416524425) (lf 1663051) (lf 13282160193960348811304) (lf 3318163))) (node (node (node (lf 918828891648401546) (lf 133050571571216) (lf 918828891648401546) (lf 918828891648401546)) (lf 1080961229026295952) (lf 132505178579089) (lf 1666395641519816786)) (node (node (lf 118207768879239) (lf 117660227125306) (lf 118207768879239) (lf 118207768879239)) (lf 8120639541) (lf 15101255833) (lf 778303)) (node (lf 10625756950164750401552) (lf 4094107681) (lf 9298167940976811278492) (lf 3506487)) (node (lf 102815948431499) (lf 129207314800843) (lf 58830516477995) (lf 3539303))))) (node (node (node (node (node (lf 1204359) (lf 3441003) (lf 1204359) (lf 1204359)) (lf 837765199746654346) (lf 1053955576194228362) (lf 15906726091)) (node (node (lf 43433863553039) (lf 100065759117336) (lf 43433863553039) (lf 43433863553039)) (lf 63225475784723) (lf 8855446076609906966728) (lf 134706483585203)) (node (node (lf 963870386017198226) (lf 131953878499386) (lf 963870386017198226) (lf 963870386017198226)) (lf 101717107974297) (lf 15101239449) (lf 1056893)) (node (lf 88521156264080) (lf 11806492702015303843872) (lf 6510338127) (lf 3473723))) (node (node (node (lf 13355835527) (lf 3391859) (lf 13355835527) (lf 13355835527)) (lf 15906218155) (lf 15906513101) (lf 13429788193594314162220)) (node (node (lf 44533509529617) (lf 119857237147676) (lf 44533509529617) (lf 44533509529617)) (lf 133603213598867) (lf 120410953392339) (lf 13724936103172250435636)) (node (node (lf 50031738707979) (lf 128657222615126) (lf 50031738707979) (lf 50031738707979)) (lf 103916399648923) (lf 12765570287955624935450) (lf 3416479)) (node (lf 10847144907794660253702) (lf 12027664488512367419398) (lf 194621209362531) (lf 3342661))) (node (node (node (lf 1812062219) (lf 3187075) (lf 1812062219) (lf 1812062219)) (lf 11142112669538808283150) (lf 14027448523) (lf 1974479)) (node (node (lf 5570256915) (lf 1917034) (lf 5570256915) (lf 5570256915)) (lf 16443187381) (lf 1745107) (lf 1693423836756607032)) (node (node (lf 85835946946058649289785356) (lf 136354475212896) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 4094074909) (lf 68725718605909) (lf 3178785)) (node (lf 3825606697) (lf 7047094345) (lf 15504007335) (lf 3359063))) (node (node (node (lf 7453250302387237781643) (lf 83572547584016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7583703081) (lf 101553901283135817486237712) (lf 13577380161132188794928)) (node (node (lf 954862087250813074) (lf 102266795671606) (lf 954862087250813074) (lf 954862087250813074)) (lf 101167352037526) (lf 12617996332616565440534) (lf 139104664527037)) (node (node (lf 1318945) (lf 138555109113976) (lf 1318945) (lf 1318945)) (lf 1135011022429847708) (lf 139103053766813) (lf 3408175)) (node (lf 32438747504683) (lf 50033081278475) (lf 136904835915945) (lf 3490145)))) (node (node (node (node (lf 1543626759) (lf 3178861) (lf 1543626759) (lf 1543626759)) (lf 1053944579064422538) (lf 5436448843) (lf 15772246187)) (node (node (lf 96216999387275) (lf 123155503644696) (lf 96216999387275) (lf 96216999387275)) (lf 63225878437907) (lf 1728595) (lf 1099011914909499570)) (node (node (lf 10268893333) (lf 117661569302606) (lf 10268893333) (lf 10268893333)) (lf 136901614297241) (lf 16711950489) (lf 8657969249)) (node (lf 1482921) (lf 178126521466952) (lf 1843297) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 3539315) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992653) (lf 15906480269) (lf 139104127639725)) (node (node (lf 114910844690577) (lf 131951865233436) (lf 114910844690577) (lf 114910844690577)) (lf 1482805) (lf 120410819158163) (lf 139104664576213)) (node (node (lf 120407060603027) (lf 138552827412566) (lf 120407060603027) (lf 120407060603027)) (lf 103366643826842) (lf 121510733373595) (lf 3547567)) (node (lf 100616656707719) (lf 127007083520135) (lf 16242229475) (lf 3162443))) (node (node (node (lf 5033385995) (lf 3416479) (lf 5033385995) (lf 5033385995)) (lf 11745452175) (lf 1712209) (lf 1925295)) (node (node (lf 10403111059) (lf 2064508) (lf 10403111059) (lf 10403111059)) (lf 31339772796967) (lf 1810645) (lf 16712114361)) (node (node (lf 121506840682651) (lf 133056342933606) (lf 121506840682651) (lf 121506840682651)) (lf 8389107741) (lf 68725987057741) (lf 3195173)) (node (lf 11879653543) (lf 13490512009) (lf 66528037642343) (lf 3539287))) (node (node (node (lf 95117487743115) (lf 100065222246416) (lf 95117487743115) (lf 95117487743115)) (lf 97318524493969) (lf 123709085573321) (lf 16175145169)) (node (node (lf 47832447000599) (lf 126456051843126) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136309) (lf 118211661586583) (lf 139104597409980)) (node (lf 2214830097) (lf 516143) (lf 123709890863261) (lf 3522863)) (node (lf 58827831894059) (lf 12175328513094859710474) (lf 1117024664621465800) (lf 3309923)))) (node (node (node (node (lf 4764917767) (lf 3375473) (lf 4764917767) (lf 4764917767)) (lf 3020251149) (lf 6241787981) (lf 62129722712141)) (node (node (lf 113811198713999) (lf 133051108442136) (lf 113811198713999) (lf 113811198713999)) (lf 102816619602099) (lf 63228026200147) (lf 66528306159701)) (node (node (lf 10805780629) (lf 128656685744206) (lf 10805780629) (lf 10805780629)) (lf 1116994424494424216) (lf 1117010369560772760) (lf 3187075)) (node (lf 30239724216359) (lf 14228750536) (lf 106390194929471084095471648) (lf 3473729))) (node (node (node (lf 92919001325703) (lf 3252619) (lf 92919001325703) (lf 92919001325703)) (lf 1433647) (lf 44535523139599) (lf 132507057627309)) (node (node (lf 7674638256168252850316) (lf 1425454) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094107701) (lf 133605361344659) (lf 1135043461982863540)) (node (node (lf 120409073868947) (lf 131956025983066) (lf 120409073868947) (lf 120409073868947)) (lf 1548349) (lf 120960977617050) (lf 3490065)) (node (lf 127005875364007) (lf 127008023044231) (lf 57731273482279) (lf 3440975))) (node (node (node (lf 11476770955) (lf 3539325) (lf 11476770955) (lf 11476770955)) (lf 3288719405) (lf 62127843434569) (lf 1080992568866095278)) (node (node (lf 14161240211) (lf 119858445107246) (lf 14161240211) (lf 14161240211)) (lf 11437260579666835849238) (lf 14832803989) (lf 68727329366109)) (node (node (lf 103914654638221) (lf 133056611369066) (lf 103914654638221) (lf 103914654638221)) (lf 103916399599773) (lf 123709890978005) (lf 3326245)) (node (lf 12416589993) (lf 1908937) (lf 66527500754985) (lf 3473755))) (node (node (node (lf 95118293082253) (lf 126453501706256) (lf 95118293082253) (lf 95118293082253)) (lf 132503030800529) (lf 132505178595473) (lf 64329148555347)) (node (node (lf 100615582834835) (lf 136351656640566) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136297) (lf 14430150809) (lf 1139544861982818492)) (node (lf 53328528744465) (lf 4228325425) (lf 9298167940976811344076) (lf 3326259)) (node (lf 10994736874783114616842) (lf 129207314784459) (lf 1925227) (lf 3424615)))) (node (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 14832738507) (lf 68727060930637)) (node (node (lf 927837190414786698) (lf 100066027552796) (lf 927837190414786698) (lf 927837190414786698)) (lf 133603213615283) (lf 63227757748243) (lf 68727597867093)) (node (node (lf 6789122479188201341064) (lf 138552290541646) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11584834534455804051482) (lf 51133398278171) (lf 3285391)) (node (lf 56628540203047) (lf 56630687948871) (lf 123709823778976) (lf 3178821))) (node (node (node (lf 900812294652502150) (lf 3449251) (lf 900812294652502150) (lf 900812294652502150)) (lf 25841409253391) (lf 12322848423588720623630) (lf 1080994218401956012)) (node (node (lf 1812127763) (lf 1753174) (lf 1812127763) (lf 1812127763)) (lf 12685058227) (lf 1744981) (lf 2039929)) (node (node (lf 981886983818403986) (lf 126458870415456) (lf 981886983818403986) (lf 981886983818403986)) (lf 8389107771) (lf 53332555817045) (lf 3244315)) (node (lf 1035927981128999046) (lf 1035945575462789254) (lf 1612345848116068390) (lf 3244369))) (node (node (node (lf 13624270987) (lf 3441023) (lf 13624270987) (lf 13624270987)) (lf 7583703087) (lf 62128917192781) (lf 62129722499121)) (node (node (lf 46731190542357) (lf 131953073193006) (lf 46731190542357) (lf 46731190542357)) (lf 100617327796375) (lf 47834326425623) (lf 14020102025498824900668)) (node (node (lf 8117414157133615939732) (lf 136355548954736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100905906333) (lf 139103053766869) (lf 3162411)) (node (lf 15637881001) (lf 50033081294923) (lf 13282196222757367775272) (lf 3375457))) (node (node (node (lf 918828892453707914) (lf 136349106503696) (lf 918828892453707914) (lf 918828892453707914)) (lf 1466419) (lf 132506252353737) (lf 1666395641519816754)) (node (node (lf 118209782161559) (lf 119859250413626) (lf 118209782161559) (lf 118209782161559)) (lf 3825541145) (lf 16711868617) (lf 210015311609918)) (node (lf 88521223381137) (lf 4094042145) (lf 9298154428528259072156) (lf 3522871)) (node (lf 129205167038635) (lf 120410416439435) (lf 1630362445917470794) (lf 3211625))))) (node (node (node (node (node (lf 1204363) (lf 3457387) (lf 1204363) (lf 1204363)) (lf 1053944579064430763) (lf 1053962173263995018) (lf 15906726059)) (node (node (lf 43433863536651) (lf 102264782405656) (lf 43433863536651) (lf 43433863536651)) (lf 32439284424723) (lf 8265082710607389065360) (lf 134156727894226)) (node (node (lf 1253401) (lf 133053390143546) (lf 1253401) (lf 1253401)) (lf 136901614297269) (lf 16711852185) (lf 8658034801)) (node (lf 123156108116120) (lf 11806492702015035408416) (lf 6376087639) (lf 3506491))) (node (node (node (lf 11208417415) (lf 3424627) (lf 11208417415) (lf 11208417415)) (lf 12685025453) (lf 14027432077) (lf 139104396091627)) (node (node (lf 82209907429036952849072140) (lf 123155772080156) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 837769598330101906) (lf 133605092925651) (lf 139104933028083)) (node (node (lf 10404224881745549475850) (lf 131955757547606) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 103916399583387) (lf 12765570287405265141786) (lf 3449251)) (node (lf 10847144912192706764806) (lf 12027736546106405347334) (lf 194621209395299) (lf 3162439))) (node (node (node (lf 2885804043) (lf 3219847) (lf 2885804043) (lf 2885804043)) (lf 11879702699) (lf 14027448463) (lf 1974447)) (node (node (lf 5570453523) (lf 1966192) (lf 5570453523) (lf 5570453523)) (lf 16443220149) (lf 14832804051) (lf 1693423836756508728)) (node (node (lf 85837127663781805736280084) (lf 138553498501216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8389107765) (lf 68725718605853) (lf 3244321)) (node (lf 7046832169) (lf 12101532530700077023240) (lf 127008828350631) (lf 3424599))) (node (node (node (lf 1155085) (lf 85771570872336) (lf 1155085) (lf 1155085)) (lf 7583703057) (lf 123709085573325) (lf 13577380161131920359472)) (node (node (lf 1237015) (lf 113261912113206) (lf 1237015) (lf 1237015)) (lf 100617260679318) (lf 14430134471) (lf 139104664395965)) (node (lf 18143888220177) (lf 1135011022027194524) (lf 139103322218709) (lf 3440943)) (node (lf 58827026571307) (lf 58829174300683) (lf 136905372803273) (lf 3514795)))) (node (node (node (node (lf 2617368583) (lf 3244397) (lf 2617368583) (lf 2617368583)) (lf 1417261) (lf 6241755211) (lf 1062978719843958954)) (node (node (lf 113809185431691) (lf 126454038577176) (lf 113809185431691) (lf 113809185431691)) (lf 11289668611578937106450) (lf 50033618231379) (lf 133605831098546)) (node (node (lf 10805780631) (lf 119860592590926) (lf 10805780631) (lf 10805780631)) (lf 136901614280857) (lf 16711753881) (lf 1056881)) (node (lf 1482925) (lf 1679561) (lf 53332555735073) (lf 3375425))) (node (node (node (lf 84122371432583) (lf 3277173) (lf 84122371432583) (lf 84122371432583)) (lf 15906349229) (lf 8707854109071898132620) (lf 130307900154029)) (node (node (lf 6493974569610265067656) (lf 133051376877596) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3825639475) (lf 133605361377491) (lf 139104664576181)) (node (node (lf 102814874558603) (lf 123159932829786) (lf 102814874558603) (lf 102814874558603)) (lf 103366643761306) (lf 120410684874907) (lf 3383707)) (node (lf 127005875314855) (lf 127008023109831) (lf 16242262243) (lf 3244363))) (node (node (node (lf 5033517067) (lf 3441021) (lf 5033517067) (lf 5033517067)) (lf 11745419407) (lf 53331750412365) (lf 1892559)) (node (node (lf 12013723795) (lf 100067235512366) (lf 12013723795) (lf 12013723795)) (lf 31339772796951) (lf 2007253) (lf 16712016057)) (node (node (lf 103914386186381) (lf 136354877866086) (lf 103914386186381) (lf 103914386186381)) (lf 95509714816837451367415836) (lf 53332555702301) (lf 3227941)) (node (lf 12416524455) (lf 1712329) (lf 62129454243913) (lf 3359067))) (node (node (node (lf 112709673787531) (lf 102264245534736) (lf 112709673787531) (lf 112709673787531)) (lf 132503030849705) (lf 114912858284177) (lf 132507057856689)) (node (node (lf 47832446984211) (lf 128655075131446) (lf 47832446984211) (lf 47832446984211)) (lf 3825655849) (lf 118211594469526) (lf 139104597278908)) (node (lf 53328528777233) (lf 4228341815) (lf 139103322218653) (lf 3162419)) (node (lf 58827026554891) (lf 12175328519691929477130) (lf 1080992019110232232) (lf 3342691)))) (node (node (node (node (lf 4765048839) (lf 3408241) (lf 4765048839) (lf 4765048839)) (lf 7315234859) (lf 7315529805) (lf 62129722712109)) (node (node (lf 113811198697611) (lf 136349643374616) (lf 113811198697611) (lf 113811198697611)) (lf 100617462112403) (lf 63227623530515) (lf 66528306159669)) (node (node (lf 10268876937) (lf 131955220676686) (lf 10268876937) (lf 10268876937)) (lf 1531963) (lf 1117015867118911640) (lf 3195139)) (node (lf 56628003282983) (lf 1630279) (lf 12987084341976450596896) (lf 3506497))) (node (node (node (lf 92919001391241) (lf 3375481) (lf 92919001391241) (lf 92919001391241)) (lf 26941189349415) (lf 52232104534087) (lf 139104127393965)) (node (node (lf 7674638256168252850312) (lf 1490998) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7852204085) (lf 981902380739747986) (lf 1117027414004367540)) (node (node (lf 120409073868939) (lf 133055537627226) (lf 120409073868939) (lf 120409073868939)) (lf 4094124085) (lf 120960977551514) (lf 3522833)) (node (lf 127005875298439) (lf 1035945575865450695) (lf 57731273252903) (lf 3457359))) (node (node (node (lf 13624254603) (lf 3359103) (lf 13624254603) (lf 13624254603)) (lf 3288719401) (lf 62128917192783) (lf 1974385)) (node (node (lf 14161436819) (lf 123156980039726) (lf 14161436819) (lf 14161436819)) (lf 11437260579116744491030) (lf 16443416725) (lf 68727329366077)) (node (node (lf 121508719763613) (lf 136355146301546) (lf 121508719763613) (lf 121508719763613)) (lf 139100906021037) (lf 123709890977997) (lf 3162407)) (node (lf 11879653513) (lf 1646729) (lf 66528037642313) (lf 3490139))) (node (node (node (lf 112710479126669) (lf 128652524994576) (lf 112710479126669) (lf 112710479126669)) (lf 1080961229026328744) (lf 132506252353741) (lf 64329148555315)) (node (node (lf 118207768879251) (lf 138550679928886) (lf 118207768879251) (lf 118207768879251)) (lf 66524279136281) (lf 15101255881) (lf 1056863)) (node (lf 6509830169) (lf 4228259873) (lf 8265136760400524181660) (lf 3359031)) (node (lf 10994736881380184383498) (lf 120410282221707) (lf 59930565173291) (lf 3457383)))) (node (node (node (node (lf 13355786375) (lf 3506545) (lf 13355786375) (lf 13355786375)) (lf 11879686315) (lf 15906480331) (lf 68727060930605)) (node (node (lf 927837190347636870) (lf 102265050841116) (lf 927837190347636870) (lf 927837190347636870)) (lf 102816619585683) (lf 63228026183699) (lf 68727597867061)) (node (node (lf 1269787) (lf 119861129461846) (lf 1269787) (lf 1269787)) (lf 11584834534455803985946) (lf 51133398212635) (lf 3293443)) (node (lf 56628003266567) (lf 47834057990151) (lf 1859683) (lf 3195205))) (node (node (node (lf 900812294652559497) (lf 3473785) (lf 900812294652559497) (lf 900812294652559497)) (lf 11142112670088899674150) (lf 12322848423588720590862) (lf 1135039063399170220)) (node (node (lf 3422740499) (lf 1785946) (lf 3422740499) (lf 3422740499)) (lf 12148170901) (lf 6241820755) (lf 66528306077753)) (node (node (lf 981886983818403978) (lf 128657893703776) (lf 981886983818403978) (lf 981886983818403978)) (lf 68723570860085) (lf 53332555817037) (lf 3277083)) (node (lf 1384489) (lf 1646665) (lf 1612345298024710182) (lf 3162451))) (node (node (node (lf 11476885643) (lf 3473791) (lf 11476885643) (lf 11476885643)) (lf 62125695688721) (lf 62128917192777) (lf 62129454063665)) (node (node (lf 86321931657363) (lf 133052584837166) (lf 86321931657363) (lf 86321931657363)) (lf 101167352135846) (lf 1540282755446358086) (lf 14020102025498824769596)) (node (node (lf 8117414157133615939724) (lf 138554572243056) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 851282596235411612) (lf 121510733455517) (lf 3244331)) (node (lf 15637749897) (lf 58829174317131) (lf 13282196226605859799080) (lf 3408225))) (node (node (node (lf 918828892453732493) (lf 138548129792016) (lf 918828892453732493) (lf 918828892453732493)) (lf 32439284441139) (lf 123709085524113) (lf 1666395641519685682)) (node (node (lf 118209782145171) (lf 123157785346106) (lf 118209782145171) (lf 118209782145171)) (lf 8120639529) (lf 14430052505) (lf 8658067577)) (node (lf 123705863938201) (lf 3825606689) (lf 9298167940976408625308) (lf 3211577)) (node (lf 102816082649227) (lf 129207314768011) (lf 1630362445917470762) (lf 3342697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ae133825d10d5 0x259e22b85850875 0x1fc24b4c3cf0729 0x17344a2496b90b2) (w 0x21643c7496d927a 0x1e66396879892df 0x20ea4b8c5cd1195 0x25d63c98973907a)) (q (w 0x25de41d883d1031 0xe524bcc3cf0a2d 0x21643b1497b89fe 0x233a4bfc83712fb) (w 0x1f824c0c36d06d6 0x165c3f0c83b107a 0x260e2e686c09077 0x261639788570df9))) (q (q (w 0x1f724c3c859106d 0x216442b498990b2 0x263637e87dd1317 0x25ac41b498f8b2e) (w 0x17344c185b91323 0x1e0642c87809327 0x2656463846110d1 0x6243d187db0ea5)) (q (w 0x1ca43fb4997871a 0x20da4ccc5bf0fef 0x260c37e898b9316 0x1d8e4b787629337) (w 0x14c24c3c9870eed 0xba4170499d87f6 0x268620d8968933f 0x215c4d1c8591029)))) (q (q (q (w 0x11ac2378394934b 0x26a63ee8596934f 0x1d3c4d5c835101d 0x1e824d6c1890c46) (w 0x188e1c686231356 0x8fa39ac7e70e69 0x6cc17249ab833a 0x25f440a49af81f2)) (q (w 0x26ce12e83869363 0x165a4dac8610df9 0x22fa4dbc46102ea 0x9024dcc8c10b02) (w 0x22d445c89bb83da 0xdb41b488d0937b 0x26fe152800891a3 0x1d2c3b7c8450edd))) (q (q (w 0xb424e0c1890522 0xcf41c049c385e6 0x271e16286ba938b 0x1bfc34f833f0db9) (w 0x9642ec86629393 0x273600e803c9397 0x198a3f8c9a30fe1 0x17344e7c6c712ee)) (q (w 0x274e37f89d18c26 0xf241dd84690729 0x275615d82a688d3 0x275e11082250dd9) (w 0x26824ecc7810f1d 0x14dc29a859d098a 0x277641a87a093b7 0x1f7a4efc6a70d15))))) (q (q (q (q (w 0xcb24f0c84b109a 0xc2408e49e386b2 0x279e1b4838493cb 0x1e5c4f4c7e70fc9) (w 0x1eda4f6c59513d7 0x1c4446047b7903a 0x1ee63f387b893df 0x1c9c3bc49f18ed6)) (q (w 0x212c42687908ef3 0x27d62c388be93e7 0x27de09681310011 0x27e6095812f0011) (w 0x1f744fdc8590f9d 0x27fe395878693fb 0x1f5a500c84d0f05 0x1c144a349ff93fe))) (q (q (w 0x27e44fb88fc9407 0x281e4fd8848940b 0x1bf2504c7230f49 0x119c2ce485d90ba) (w 0x142c28283950ad6 0x15ac2b383949417 0x15841f88536941b 0x25ee27a897a941f)) (q (w 0x90c508c7290ed1 0x1c09e4a138f2a 0x119c1ca413d827e 0x22ec2c588bc827f) (w 0x285e42c8776942b 0x1b1250cc98705a9 0x285c3c74a1b92ea 0x1dea50fc2d5143b)))) (q (q (q (w 0x26842984a218e56 0x1f1a511c5590b3a 0x21643e247c7907a 0x1adc21286ea8f8b) (w 0x207442f4a25872a 0x90c3b4c6fd0ed2 0x1db6396876c944f 0xb9a3dac7c70f69)) (q (w 0x15841ca4a29836a 0x28b63e287dc9457 0x2512517c84d1095 0x1d32518c8eb05e6) (w 0x1dfe0c4877f108e 0x1cae39587e50b29 0x1d44149871d0ee1 0x1dc63ce838c8e3b))) (q (q (w 0x1d52519c373116d 0x14da391c1890e46 0xdac45b475587fa 0x28de2c188c0946b) (w 0x2251cc9eb0709 0x27842cc4a3b83fe 0x28fe1fe8008947b 0xe12520c6a70d11)) (q (w 0x21643d94a439426 0x2832523c7dd148b 0x21343e84a4988fa 0x292e38588ca8fa3) (w 0x293638186ff1289 0x293e46087091195 0x22f2528c41d0b39 0x27d445e4a5389c6)))))) (q (q (q (q (q (w 0x29561fe853093eb 0x295e4a684991261 0x296619e833b1165 0x1bf41c2896f10ad) (w 0x22a252dc34d12df 0x22d252ec9010676 0x17342de4a5f86da 0x298e3f8866694c3)) (q (w 0x22f2181c77f0605 0x1684462477f946e 0x24fa532c8c9146f 0x158c0ad4a678b42) (w 0x21863f3886094d3 0x29ae07a829f05c1 0x24ba536c7291035 0x29be45389470a8e))) (q (q (w 0x20dc538c8591001 0x19844bb86c694e7 0xd0c0f6831e94eb 0x29e612d838694ef) (w 0x1bdc12d8a13070d 0x34c1544a138df6 0x198a53dc32b065e 0x20f44134a7d9362)) (q (w 0x15402d80ae94ff 0x20064d188009503 0x21644114a838cc6 0x2a161d8802c90b3) (w 0x2a1e474819d1261 0x22544c19d1425 0x2a360498a8b811e 0x2052547ca711091)))) (q (q (q (w 0x20dc3634a9190b2 0x184c2e68a749527 0xb0c1964a758dee 0x28bc41c4a958576) (w 0x2a660ea8190952f 0xccc54dc2210411 0x21143894a9d865a 0x624000874b153f)) (q (w 0x2a8e0f381ef1543 0x2092552c6931195 0x216441b4825909a 0x19f2554c67d154f) (w 0x912411c72f1046 0xbcc4ab4aab83da 0x2a9655288cc955b 0xe12557c3db0bf9))) (q (q (w 0xcf4558c2410ec6 0x2ace37d86f704b6 0x1c4e38a87130001 0x9f4397877705a5) (w 0x28bc40b4715906e 0x2ad6349867e8eef 0x1e0c55bc84d0ec9 0xbc417988968f07)) (q (w 0x27664ec831e9573 0x6e454283d3007d 0x24240f688e08373 0x2af630988c69577) (w 0xc8255fc0cd0011 0x1e22560c6fb0512 0xbdc362472d8e5a 0x2b0e0ce85be8f13))))) (q (q (q (q (w 0xe1a562c7811091 0x97c3334ac785e6 0x1b1a564c6f708c2 0x268c3d94acb8b9a) (w 0x1ca639487948f67 0x268e46085851175 0x1baa566c9b907f6 0x1ca440d4acf8d22)) (q (w 0x1bba40dc3870e53 0x1baa568c691066a 0xbcc4654ad38c4e 0x2b5e4bf86c695ab) (w 0x14c4515c55d1455 0x29f653e824095b3 0xb4a56dc4cf0d6d 0x18445674a1d943a))) (q (q (w 0xcba56fc67b15bb 0x1a443774ae18a56 0x2b9609a853495c7 0x1e14403c81d100d) (w 0x1bac16386b68f0b 0xa2418e481d8de2 0x2ba60f6860095cf 0x2bae3008785063d)) (q (w 0x17fa576c84d1005 0x12e23c2c31f0f0a 0x16843014aef8992 0x2bce30886f095e3) (w 0x209e413883d1009 0x2b2257ac72d0635 0x26c41204af794da 0x2ade55b88029363)))) (q (q (q (w 0x1bc257cc19d05a1 0x21143df4afb89a6 0x21143d647bf8f3a 0xe341f5879d0f5b) (w 0x2bfe349891c95fb 0x2c0646e825b10f1 0x2c02581c23504ba 0x1bdc5654b0190d6)) (q (w 0x2c1630986e09597 0xe52583c7c51029 0x2c2627783a909e2 0x1fd430184370b7d) (w 0x1d9c39287271006 0x16840f682450eca 0x12bc29c47258df6 0x200e30986648e4f))) (q (q (w 0xe523fac83d0fe9 0x155c1ca483d8752 0x2c3626683949617 0x112a587c423079e) (w 0xe52588c0230056 0x13dc1ca4b13899e 0xec42774b1589e2 0x2c662848394962f)) (q (w 0xb9a58dcaa70d89 0x62c18a4b1d84fa 0x1b14553867e963f 0x131c1ca4b218d26) (w 0x2c2e2aa8b0a9647 0x9e613d818b04f1 0xcca13dc6fb0f09 0x2b7c2fe478584fa))))))) (q (q (q (q (q (q (w 0x2c96403860095bf 0x6ea09fc46d027d 0x2c9e170846d839e 0x21243704b2985ce) (w 0x2a7c3ce472f8e5e 0x16aa3cec38d0002 0x2a8254fc6510c9a 0x16ea595c27f050e)) (q (w 0x298e2e6819d14c6 0x1b9c596c2c70d75 0x2cc654f8688965f 0xe52531c6f714c5) (w 0xf441ca4b3388fa 0x2cde0f6827a966b 0xb9a59cc59f0d11 0x18f43754b3b8542))) (q (q (w 0x294259ec395099e 0x29463258407088a 0xcca59fc9a10b39 0xf3c2ce4b418542) (w 0x2d1626786ea9687 0x2d1e23b8669072a 0x1914438825b11a5 0xb1c1b34b499602)) (q (w 0xf2c1dc4b4b8dce 0x2d3e51c8592969b 0x15e62bc83930af5 0x207a2bdc4610b2d) (w 0x73c0c84b518fce 0x15841fa853696a7 0x2d5e269868696ab 0x1bba5acc4ab0a6a)))) (q (q (q (w 0x1c740c44b5b8ab2 0x108c21580b28e3b 0x3fc080800896bb 0x14e420e853496bf) (w 0x34c192813896c3 0x2d96150868e96c7 0x1c2c4a084f912b9 0x262c3624b678e22)) (q (w 0x2da6349898b8dfa 0x216a4c6c98d0b25 0x1bf42908b6b8fa2 0xf741f2879c96db) (w 0x14c4030840487bb 0xd341c143e58a6a 0x1a1435b4b6f8e0a 0x286c1c14b718582))) (q (q (w 0x1cbc3e74a1b8e16 0x184c2fe472f8a42 0x7c1e6803c8f9f 0xe344ee87bc803f) (w 0x123c3ce446388c6 0x14141ca47bd8936 0x140c58c49dd8a16 0x2cce23b8b329633)) (q (w 0x2dce16082c70655 0x20ee2e6883b0d8d 0x2e405a80190079 0x2dd61d784ee8033) (w 0x164a5bbc5410a49 0x1f925bcc52313fa 0x99433147e596a2 0x2dee150868896a3))))) (q (q (q (q (w 0x2df62e7845f0cc1 0x1a2a5a8c5d916a1 0x28843e54b7f84fa 0x1a445bf4a2185a6) (w 0x2e0619a832e96ff 0x2d025c1c06b00c9 0x114c2cb4b858406 0x2e260e681ba970f)) (q (w 0x218637e88610f95 0x26325c5c85b0df9 0xc241724b8d8aa2 0x26325c8c1ad171f) (w 0x213442d4b938a82 0x1b6c425c6fd1096 0x1e963d2838c909b 0x47242dc1ad0321))) (q (q (w 0x212436e4b95805e 0x16e44c886c6972f 0x26242c84b998b9a 0x1fc42dc485790ae) (w 0x1f9c3e547f18cc2 0x262610189be8f97 0xc845cdc72d10c5 0x1e6c3be4b9d8dfa)) (q (w 0x1bf416988630efb 0x2e8607682f7173f 0x19925d1c1771319 0x9c0dd4ba588ae) (w 0x2ea616f82e1174f 0xb7c170818d174d 0x198458384de974f 0x2c1e3868457073a)))) (q (q (q (w 0x1bf25d5c2b70d45 0xc2c0c849a5934a 0x2ebe2e685b8975b 0xb825d8c1d505c9) (w 0xa643444bb381a2 0x1e841c64bb58d56 0x2ede19182a68f43 0xb825dcc6a70dd5)) (q (w 0x155c2984bbb8d9a 0x74c2f74bbd87ea 0x138c5168590977f 0x1e8e3d1838c9783) (w 0x1aea5e1c59f0d0d 0x2f16343868f0582 0x1d6e1c68a090eb5 0x1aea311c21b0c45))) (q (q (w 0x1bf2504c9c7174e 0x123c1ee485790ae 0x1efc1c643dd8936 0x1f5e3f387d68f7f) (w 0x1bf23f3c1370a71 0x1baa5cdc31d1736 0x2dac2914ba78ace 0x13342ce4b6b8dfa)) (q (w 0x2f2650686ea978f 0x225e5c39d12cd 0x11b41734bcd819e 0x2f461788386979f) (w 0x2f4e170802705bd 0x2cba4e6c1d11399 0x1c3c5b34b2f89a6 0x2f561b988b496cf)))))) (q (q (q (q (q (w 0x1e224c1c7071305 0x3e45c847898e12 0x2dde2c08b769723 0x272a4dbc70d136d) (w 0xda44e249cb8e0e 0x264e3838992938b 0x15ea4e1c36b1385 0x23444de457b8e1a)) (q (w 0x2d1e2cd8b46937b 0x2e4a5a7c711169d 0x160c5e04b938b02 0x2de62c08b789783) (w 0x20ea52dc70514b5 0x1c7c000483b8e12 0x1c8639080008e3f 0x238bc7170001))) (q (q (w 0x1c6c00047198e32 0x1c6e3a581888003 0x6223a5c74d0311 0x1d440c4474d8e9e) (w 0x6263a981888e9f 0xf1a1c6c79f0719 0x218c37e43c78f56 0x1bf642f86fc8ea3)) (q (w 0x1d0a39bc79b0e6d 0x21143f547438f36 0x1e6e42287a68ea7 0x1d723abc8450ead) (w 0x211c38b475d908a 0x1d2e423874a8e2f 0x1c621c6c8470719 0x20d43a64719906a)))) (q (q (q (w 0x1e7e41a87a08e9b 0x1d3a000c8130001 0x1f6c398474f9026 0x1e863ed87c08e63) (w 0x1e8a38fc7db0e3d 0x1e343a447a38fb6 0x1dd63c687748e93 0x2dc2390c78d0e41)) (q (w 0x1c144e2478d8992 0xdc61b88a768f4f 0x2e4a23ec47d168d 0x162c58347ab8e06) (w 0x1f6e1bc86c28f83 0xe0a3f5c01d0375 0x17544cb48138676 0x17c10448358ba6))) (q (q (w 0x140688b28908b 0x217e02f813a908f 0x2a72431ca9b0659 0x1e3a4e2c00701aa) (w 0x26943324a77930a 0x1dce38f87729537 0xb4a583c3f70a6d 0x1ed42204b478efa)) (q (w 0x2d5e2638b568f6b 0x2dc634484c90d1d 0x1bbc5c9c22f0c79 0x1c8a5d3cba717af) (w 0x281c2924bd98696 0x2f6e3e88b8a940f 0xe225e1c48d1785 0x34425b4bdd8e52))))) (q (q (q (q (w 0x2f8606b84b697bf 0x16725f1c7210fdd 0x15b423c8be58302 0x19943bb86dc97cf) (w 0x2fae53b838697d3 0x1b1a5f6c2530709 0x2fc61c38bef92ea 0x9f45f9c48d0d15)) (q (w 0x2fde2f2819097eb 0x2ce25fcc1e9132d 0x6dc0044b3984fa 0x2a6e3098a9a97f7) (w 0x13ba04dc0590135 0x218c5a04bfd96be 0x106c29848638542 0x300625984ee97ff))) (q (q (w 0xe0a601c3b509dd 0xf8c3974c058f32 0x1f5c3fc472f8c26 0xf8c1ce85b90a42) (w 0x302653b8382980f 0x1bba605c7990711 0xd643774c0d8992 0x304607684e0981f)) (q (w 0x176a609c6910cf5 0x1f2260ac74b0ffa 0x168426f85fd100e 0x305e24c83e3073a) (w 0x16844c18a730f9d 0x1840044a738d26 0x187c30e89969833 0x306e4d286608c3f)))) (q (q (q (w 0x64260ec6130cc1 0x2f5c3754c1f8586 0x1baa610c6b117af 0xf6c2984c238d62) (w 0x1ca43334c25891a 0xe742dc4c27870e 0x30ae2a385229853 0xcb2423c0d7108d)) (q (w 0x13ba616c11f04fa 0x5c45a74c2f804a 0x30ce3df84a09863 0x2db261ac3e30a41) (w 0x27a42c84b6d87c6 0x215e22b8856986f 0xe5261cc1cb0bb5 0x204261dc5710ae6))) (q (q (w 0x13345a24c3d8e46 0x9d41398190968b 0x31065a2881c987f 0x1b6a621c1770705) (w 0x184c36d4c45945e 0x18864078620988f 0x1fb2624c40b0f45 0x12862d284a10f42)) (q (w 0xe7c271800d0881 0x2eae5d586c6873f 0x312e35684a70d0d 0x1a225d5cbab0d81) (w 0x6bc17246af8d5e 0x1054207843a989b 0x314632083e4989f 0x10ec024800d0e41)))))))) (q (q (q (q (q (q (q (w 0x3042514c53887e 0x1f0a62ac4df09c6 0x138c06084a318a6 0x107c20244a389be) (w 0x1b0461c86c48f87 0xb3e167828e9873 0x13ba629c35b0321 0x1241f74c5781f6)) (q (w 0x2c262cc43f0876 0x4046014c5b8842 0x317e258800898bb 0x198433384190c45) (w 0x103c2fe46238b9a 0x1c8c3ff4c618832 0x3196098857e98c7 0x2f12633c9eb0b25))) (q (q (w 0x1a4c6234c6996ae 0x4dc1ff8536988f 0xccc1ab820898d7 0x30c619d8c3098db) (w 0xcbc637c2bd0551 0x9f41694c718666 0x31d63c7838698e7 0x80c63bc12f065d)) (q (w 0x31ee06f80d898f3 0x31f629b80d50971 0x1e9a63fcb330b39 0x279a640c26505fe) (w 0x137a641c33d14ee 0x35c4e24c85873a 0x321e30e8660938b 0x101429b4c8988a2)))) (q (q (q (w 0x12e400380d51917 0xa8416f4c8d87ca 0x32461ab8190991f 0x2b464c58ad10705) (w 0x324e2b1855f0729 0x7d63a6875f03e9 0x1d7e62c87ad0ee1 0x1b82395c72b1369)) (q (w 0x18c437549e193c2 0x12341ed8ade98b3 0xaaa56fc5350a6e 0x325617382e50576) (w 0x325e27e84f30729 0xe5264cc5490b21 0x2a6264dc50f0a0e 0x31f42984a99844e))) (q (q (w 0x327619e838298fb 0x1b4264fc33d13cd 0x1bc2650c6b3060e 0x1bba651c62d06ae) (w 0x16b2652c6b306a6 0x1c843d84ca78c92 0x1c6c3ae81f29953 0x217453f867a9957)) (q (w 0x32be14f82e6995b 0x183a658c2c70d71 0xd740c84cb387b6 0xa540c84cb586b6) (w 0xb9417081af196f 0x164c4fe85249973 0x321624c8c8493fb 0x2eec3444cbb90c2))))) (q (q (q (q (w 0x32f625a868e9777 0x19c265fca2b1771 0x330e31a8cc184e6 0x14c2662c22f0ddd) (w 0x2ee2663c429083e 0x331c64b4cc98ac2 0x108c1ca4ccb895e 0x333e150832c999b)) (q (w 0x332260ec4571839 0xfba664cc971996 0x341c584931952 0x10fc25184df0092) (w 0x1f7452287c512ce 0xe2e22b85911782 0x1bb2249c075015d 0xb0c64849678c66))) (q (q (w 0xe543188bb89783 0x1a1c5f086889953 0x332e1508ba897c3 0x33462d387530e35) (w 0x334e4ce84c518f9 0x267266ac1d90bdd 0xfc463e4cd7898a 0x1dc43d683ec99b3)) (q (w 0x1eb60788aa087db 0x267626984c91339 0x3362610cc210729 0x308c1ca4cdb8726) (w 0xb1c1964c239456 0x337e649853699bb 0x338634d82810cf9 0x138426f8015074d)))) (q (q (q (w 0xe54315881c874f 0x335e2668cd699c7 0x14c2672c6930dbd 0x1f842c944438886) (w 0x281650285348fc3 0x1ea2673c48d09dd 0xe442bb47a9871a 0x984132872299d3)) (q (w 0x17540cc85ba99d7 0x33b615789c08333 0x4d4677c1370011 0x1e8c41886a099e3) (w 0x33d620e8b0c99e7 0x1a1a67bc1371709 0xe4c2884cf98d52 0xa941994cfb871e))) (q (q (w 0x2c8e20e8b2299fb 0x20c267fc27d0d01 0x1f942cb4d018f46 0x7c43014d038cc2) (w 0x341626284ba83e3 0x2dd606a80cd16e9 0x2072683c7cb1055 0x2e4a684c3930c62)) (q (w 0x2e4e37786eb084a 0x342e2f2830b0da1 0xe1a686c3930c79 0x1e3c2cb86c70cbe) (w 0x21744c289e912e6 0x1f943334d0f936a 0x344e230857b1a23 0x137a68ac49909c1)))))) (q (q (q (q (q (w 0x1a4c50d4d178932 0x346e4df832c9a33 0xb524ffc9ff063d 0x155c63e4d1d81da) (w 0x338a68fcb1909f2 0x1dd43d24ce3941a 0x2c3c3754d21851e 0x34962848a0c9a47)) (q (w 0x1ee44044d278b3a 0x34ae396831e9a53 0x2c62696c0d70971 0x27842c94d2f88ce) (w 0x133c35c49e18aa2 0x2fa2699c6d11a63 0x167c2dd4be98df2 0x7642f94d358326))) (q (q (w 0x1a7430f4d3787aa 0x4842914d398d3e 0x1c6c3ae81f69a77 0xd342a88b4e9a7b) (w 0x350618088f49a7f 0x27b62a089ed193d 0x1b826a1c34d11ed 0x30c4e04d458686)) (q (w 0xd541a881909a8f 0xbec1a383829a93 0xe0c15b86de9a97 0x95c38d4d4d868e) (w 0x276464f4d4f84aa 0x15a41ca49d9867a 0xbe41c14d518ada 0x95c0c44d53866e)))) (q (q (q (w 0xaf41994d5584aa 0x350c44e4d57865e 0xcba44ec56d0ad6 0x150c5bc4d438266) (w 0x133c26286869ab3 0x5e412d89ec9ab7 0x357626284b693db 0x334a6afc2bd0ddd)) (q (w 0x3542984d6187f6 0x13145ef4d638a6e 0x35963e28a9297bf 0x1ed61ce87b51909) (w 0x2eaa523ca470879 0x11cc2ce4bab9a02 0x359e152832c9a03 0x5726b4cbe713b9))) (q (q (w 0x7a6b5c3590256 0x7e05880b503ae 0x2fc612e85cd17e1 0x264636389910b79) (w 0x35b60af80c902c5 0x2e40ef83d90031 0xa7435586888033 0x2f0e5e187ce87b3)) (q (w 0x35be19780d30655 0x56c0ae822d00f5 0x35ce12f82409ae3 0x35d606680590011) (w 0xbc451885011119 0x35e632988b49aef 0x29cc6bdc645118d 0x35ea6bec8cb119a))))) (q (q (q (q (w 0x17f440289731596 0x16846be8c410c22 0x231429683db0ce6 0x325c46582f7159a) (w 0x268c1f8897b1106 0x2d1a6bec77f1372 0x1e2458b884301ce 0x9f406986910012)) (q (w 0x35f4464868f0d0e 0x2b3437d85b10b56 0x232c17b852f07fa 0xfc44bd8883192e) (w 0x1e263bf89b91346 0x1e245a3c64f1185 0x193c4d147899346 0x2c7658e88b69afb))) (q (q (w 0x1bec0f68ac10642 0x192c4628653116a 0x76c01f4d7f9346 0xcd41c2403f8236) (w 0xaa46c0c32b0237 0x78c28081b9031a 0x674531823f1196 0x5bc01f82e5116e)) (q (w 0x35fc45c81331136 0x230437d86f7150a 0x192c53288c9000a 0x1dfc4dc8b17095e) (w 0x111c226864f1186 0x22d4434825f023e 0x268c32288c70ca6 0xfe396876d0f32)))) (q (q (q (w 0x20a44668a6d1005 0x9f419286810de2 0x226c0b78d810dee 0x78c0f688b90266) (w 0x1db401f8193047e 0x230437d86f70f32 0x299446288c9091a 0x26e458b84af0c96)) (q (w 0x2c3c226864f1186 0x22d4434825f0efe 0x268c32288c70ca6 0x19ec56788cc807f) (w 0x6e6410882d1006 0x14dc434825f007e 0x1134587846b084a 0x231c464848d0dee))) (q (q (w 0x231432988b50c8a 0x2c5c257864b14ca 0x193c461877f1372 0x6e201fc38f1346) (w 0x5bc44d41b98dee 0x1cdc4de80a70266 0x10bc03381b90eda 0x67458e406788c2)) (q (w 0x1db442c82430d02 0x29e37d8821102a 0x18445158067141d 0x29c4018665119a) (w 0x24c434846104be 0xfc2258b110102 0xec446086f7071e 0x191446388c9091a))))))) (q (q (q (q (q (q (w 0x29944628653116a 0x26e458b84af0c96 0x268c32788c30efe 0x97c0538ac8807f) (w 0x2c44040809310d2 0x232c4bc85cd0896 0x299401f8c9712f6 0x192c46388c3116a)) (q (w 0x2304322864f0ca6 0x2324252848d0762 0x26e44d18b17095e 0xcd418f403f8efe) (w 0x1bec0dc86f10e5a 0x13bc587844280cf 0x129426685308373 0x110e3bf89b9072a))) (q (q (w 0x1e240048101116d 0xff45878535019a 0x23044d181b90886 0x26e43bf8395094a) (w 0x6e64d1846b08de 0x110e29c808f157d 0x26e2223c64b1189 0xd0c59b47378a62)) (q (w 0x2c5c010844a905b 0x299441649798762 0x4d406988b90d1e 0x298e2fa811f1372) (w 0xd0c1b88ac51609 0x2409b88b906e3 0x17d430985ab14c6 0x47c46189b90dee)))) (q (q (q (w 0x226c29c844714c7 0x22d439b853b1926 0x26e456c88cd0ca6 0x6e44bc88c70c9e) (w 0x112a39bc77f1346 0x1cdc1d484ef0886 0x26e44d1877f12f2 0x29fc60944438372)) (q (w 0x233419a88050dde 0x7b4416827b0bfe 0x10bc45c889b0c22 0x47c29581370262) (w 0x139c225427b891a 0x110c0dc89a3011e 0x24c22547378efe 0x1914221482d8762))) (q (q (w 0x1dfc4d189b90962 0x2432287368887 0x268c3bf882d0886 0x19144d141b98372) (w 0x1cde51585348887 0x232258ec1930485 0x28645654b378d1e 0x194c46188b5033a)) (q (w 0xbdc4d186fb0c9e 0x13bc0738443118e 0xfc43bf8c971196 0x28664dc89a30372) (w 0x22da609cb5f0efd 0x13fc4418c131432 0x26e40dc83fd09de 0x28663bf89a30752))))) (q (q (q (q (w 0x35fe576882515bd 0x36062e68c971195 0x2a146c1cc13116d 0x36042dd8193033a) (w 0x22d45328d7f0fe6 0xcc32786531186 0x14a400488c90126 0x2864258852f095e)) (q (w 0x26e41fe83f10efe 0x6e456688c51346 0x360a50cc443118e 0xff43bf84ef0f12) (w 0x2b2a6c1c9a31372 0x16e44b58837133e 0x16ac6258a650b9a 0x230a6c2c77f0b62))) (q (q (w 0x232c45b8d85075e 0x33406984f30f12 0x360c1cb83b10012 0xe5451584a50a6a) (w 0x2b34460877f1432 0x26e40dc83fd07e2 0xebe22188c71346 0x268a279c34d1135)) (q (w 0x2f1250cc1b90892 0x29cc46484af16b2 0x16ac64b88cd1196 0xfc41ed877f0b62) (w 0x2b3446289a31372 0xebc22188c70372 0xebc2978d82875f 0x6e450c8d7d1186)))) (q (q (q (w 0x29d20dcc8c11372 0x22dc17b8d7b08c2 0x21a446089a31826 0x13bc46288cd0372) (w 0x25ec4418c971196 0x133463243af8efe 0xebc1fe85310a72 0x26a1d7c9b91346)) (q (w 0x14e4587844b12f2 0xebc1f886530a62 0x6e44dc89a30efe 0x118451e8b048137) (w 0x324c531889a875f 0x14e446388b50a76 0x26e432286530a62 0xec446288cd0b62))) (q (q (w 0x1dfc4d1809b0752 0x26e4d1809b0892 0x19ec224ca910cc1 0x1bdc4658aa50b9a) (w 0x25c04c800892f3 0xd0c2a883ae9433 0x4dc09888b91136 0xfc441800902ea)) (q (w 0x108c29b84e90a02 0x268c37b8c9707e2 0x23340dc88691182 0x231c3bf89b90962) (w 0x29c3b68b1c875f 0x13a412f88031042 0x112c3298081116a 0x268c37d86f707e2)))))) (q (q (q (q (q (w 0x325c4dc877f091a 0x21a42308979075e 0x233430988c10372 0x299422188c7118a) (w 0x1dfc4dc84af1192 0x26c273809b091a 0x26e4d1864b0efe 0xaa2053c64b1345)) (q (w 0x27a42cc43af8582 0x118437b89bd0ed6 0x1d343d7476b84be 0x185c1f582b30f5f) (w 0x19ec34081970c2a 0x216411f85ff0c06 0x208440a876d14e2 0xf3c22549798df6))) (q (q (w 0x1dae0b7876b0102 0x21640f187850d01 0x3604564881512f2 0x19923c2c25f1192) (w 0x1daa4bcc61112f2 0x15842b2889b0f0a 0x10c429d852b1456 0x1dae257848d0a32)) (q (w 0x22e40f6897900cd 0x1dac29b811f026e 0x146421886f70082 0x118425788c9091a) (w 0x13a401f476b84be 0x231c45a876b0012 0x23044d186450ca6 0x12c446281b910d2)))) (q (q (q (w 0x1dfc4dc84af14ca 0x19a01fc09b014e 0x11a421288c704be 0x47c246827b089a) (w 0x4dc45c81ed00a6 0x23140dc88690a6e 0x29c2578a651192 0x12c41d880090b62)) (q (w 0xea41ca809b1456 0x1dfc25289a3007e 0xfe4d18d791372 0x1bc2033c6531345) (w 0x97c33286110236 0x35ec37d86f708c2 0x22d46bf8791102e 0x25ec441817500ce))) (q (q (w 0xfc1f8852f0a52 0x1dfc25788c914ca 0x6e443488c11346 0x26c05388c51372) (w 0x14c43c48534807f 0x361446540679372 0x24610839501a6 0xe5c1d883a91826)) (q (w 0x19c1f88d83116e 0x1dfc52a85310a6a 0x29c4dc88c11346 0xfe463803f0136) (w 0x16646c08af70fc5 0x15842b2889b02de 0x231c230803f0a76 0x26e43bf86f70886))))) (q (q (q (q (w 0x26c0dc88691182 0x268c5a389a31af2 0x260c553867a807f 0x16ec11b85fe80cf) (w 0x29b43fb88070cc6 0x7b44d8409b8dee 0x1f3c4a340a79006 0x26e04d88508237)) (q (w 0xe540dcc4cd0a69 0xea615e836684f7 0x287c1c34443844e 0x14dc2638ccc88d3) (w 0xb0415345998a72 0x1b723b5c68f0d0e 0xf2c1dd477f8c36 0x12c43c4c4ef0f0b))) (q (q (w 0x2146257868e8fc7 0x12bc34382c10d1d 0x268e1098aa092f3 0x12bc4bc82a70d1d) (w 0x26e60ff8c709363 0xb9213dcb6104f5 0xbc42344a1f836a 0x28f66bb88ea88d3)) (q (w 0xc6a531c4c5162d 0x18023c1c2410f06 0x17bc3684a75956e 0x73c15582e0954f) (w 0x2ade64a81bb031a 0x2b260cf81971541 0x1bbc37684290aed 0x2bde2d0867a959b)))) (q (q (q (w 0xe923aec75d0e35 0x209433f47a98f52 0x304e3b6823e963b 0x2f42632c28905a1) (w 0x1d8c11f4bd184ba 0x32c63738cb08ec7 0x3336112823100c9 0x1e1627780250f09)) (q (w 0xfd429b84290c1d 0x2adc0118c949aef 0x35fe12e8ab09afb 0x2aca3c1c6fb0f05) (w 0xcf41c24ab383da 0x2acc4af4d8184b6 0x241443c88dd12a6 0x31b6636832c9567))) (q (q (w 0x1f9c25c84c70a6d 0x2a5e54b86dc9b07 0x24f26c2c4c70971 0x12ac39b4d87833a) (w 0x303439b4d89872a 0x1b42606c3910aba 0xcfc18d4d8b899e 0x1bc21b7c36f04fe)) (q (w 0x34bc2ce4d8d8c6e 0x16844994d8f807e 0x364e30986dc9b23 0x2b2a6cac3cb0779) (w 0x1bdc180838712ea 0x168433e49758df6 0x36663538b7a9b2f 0x107415e8bb70c1d))))))))) (q (q (q (q (q (q (q (q (w 0x2ede31586eb0dda 0x1bb429483230c1d 0x1ba457045298dd6 0x1bbc192853695c3) (w 0x14a4302860715c2 0xf545f086d113aa 0x35c5db8395192e 0x356c35386890d0e)) (q (w 0x1c3c12e8a7c8a53 0x2b86042886894fb 0x14040c34bb79176 0x14dc03b8be109f2) (w 0x356c5ae80b3016e 0x28525aec081176e 0x23026cdc03f09f2 0x25f440a866708ae))) (q (q (w 0x22ec5b3825d0482 0x24743d5890e9b3b 0x9741204d9f9222 0x1c442c987e90eda) (w 0x368e27c8d9c9b43 0x229c380834d1afd 0xe7421f4d7f928e 0x5946d08d7e9b4b)) (q (w 0x155c2b1842b0172 0x368c5f085370a76 0x77c0ec8b5d0b96 0x356c1ea83950bde) (w 0x115c4384d7f9b36 0x3686388866708c2 0x13e408283b70059 0x116c33341058a1a)))) (q (q (q (w 0x24444398701076f 0x20546d08105128e 0x274435824112fa 0x172c34480d71afe) (w 0x297c45a8b5d177e 0xe542f781df03b2 0x231c3438d5b07aa 0xca44c4860d0c96)) (q (w 0x14a40f182010406 0xf542f7818d054e 0x416344868701ae 0x2d7638684571a05) (w 0x257c49a87ab1281 0x340c5ae88c09a07 0xd9a6bfca331b3e 0x5946bf4da382b6))) (q (q (w 0x10a421688b51b46 0x361c4754da78c22 0x90c21e84571b0f 0xe143c7897d148a) (w 0x367c681870f04ba 0x36a619a8a5f116a 0x36a26d5c45b10e5 0x291c2cb4da98102)) (q (w 0x291e460870d08ae 0x240b28da90059 0x107421083f91b46 0x3946d3860f07b6) (w 0x140427484e7007e 0x35dc1978be109f2 0x62c5df85cb0a52 0x17bc0c682a703be))))) (q (q (q (q (w 0x192c326868901ae 0x1a1c6ad83d5072a 0x183c1ed8a469aef 0x367c6818d7f0c22) (w 0xfc0408a5f116a 0x2463c8186948f 0x13a42738a47005a 0x14a45f084f90a02)) (q (w 0x63415383251ab6 0x291e344868701ae 0x231c50a8b5d1175 0x6742344d039182) (w 0x220c076870f04ba 0x231c45b88bd1186 0x22d4681850d1b3f 0x12bc3078a5f0c22))) (q (q (w 0x19343438a4707ea 0x18446814a478c96 0xfd4295860f0b3a 0x35dc523864b17c2) (w 0x17bc5df81df020a 0xf543438d5b072a 0x58c09d4d038b96 0x183c20e842107f2)) (q (w 0x193445a8d7f0c22 0x140425780e50c96 0x14a45238d0309f2 0xc940ef8bbf0b96) (w 0x35c0c682a71aee 0xe5408285ef0d12 0x291e3438d5b07aa 0x24f44a885410a45)))) (q (q (q (w 0x27ec121819d1262 0x340e41088150eda 0x24446d08dab0ccd 0x1dc05c4d7f9b42) (w 0x59402c809d0276 0x22dc6818d7e813b 0x26045808b67118e 0x13e404e80b7176e)) (q (w 0x356c246852917c2 0x1a2434380d7023e 0x230204ec165116a 0x22f446188bb0f82) (w 0x183c2ce8611118e 0x2741fa84af0a56 0x172c2468a4702ca 0x7646bb864b03be))) (q (q (w 0xe54082864d0bde 0x366c3438d5b07aa 0x192c6cd409d8c96 0xfd42ab8536820b) (w 0x5945198d9e8f83 0x193445a8b0b0b3a 0x1a1c25785090a1a 0x18bc0fe860e9467)) (q (w 0xfd428983110322 0x27541ca82bb071e 0x28846084a4781ae 0x223c510c37301da) (w 0x340e49188d911da 0x19344448a2111a5 0x2886473890d0c96 0x2f5457ccaf91169)))))) (q (q (q (q (q (w 0x32642a6875e97ab 0x23dc38684570716 0x1f745ea88f111d6 0x1f243e2877d0f6e) (w 0x22f41ce84df0f9a 0x19343258d031442 0x28cc52383bf0a1e 0x19cc2fa8519095e)) (q (w 0x356c246827d0a52 0x274368810505d2 0x23321c5c6890d0e 0x16443afc8bf0a82) (w 0x21723e4c70d08ae 0x23744af83730e06 0x1c0442e4a218f92 0x250446b894706e6))) (q (q (w 0x1c341b9885c91af 0x235c510891711a6 0x2f543bd877913d2 0x9740bb838691a7) (w 0x1f243f487991302 0x233c47588850e1a 0x233e17488e711e2 0x1fa43cc817717a1)) (q (w 0x223c1b9870d0f92 0x244c49e88d91296 0x19343e4c8cf11a6 0x2f8427c85010c96) (w 0x1b4417481050716 0x1a2413e8529013a 0x15442c9409d9ab6 0x63419482a6820b)))) (q (q (q (w 0x10942f785990c1e 0x291c24286d107ea 0x8121c5c3cf01ae 0x17c19482a7031e) (w 0x268421285370c1e 0x12bc1c5859b1632 0x356c344868701ae 0x192404e864d0c96)) (q (w 0x9f417487c8840b 0xe2e27c803f0a02 0x252c44982f111a5 0x2044c08d9d11e2) (w 0x1b442e58bbf005a 0x7f40c880310716 0x9f429483d91312 0x13a4280864d0d12))) (q (q (w 0x122c01f868709ce 0x109420d860f03c6 0x8145f084f9090a 0x2741e7864b1ab6) (w 0x63455340318c92 0x22d2102c2a713aa 0xf3c32682050062 0x1a1c06b8649013a)) (q (w 0x257a018c6410d12 0x115c21e409d8e1e 0xe2e12e8662840b 0x1d42245c1711135) (w 0x1f2619e859b95ea 0x1d82467c71f0ec1 0x10c0f980690e62 0x94432881bc8087))))) (q (q (q (q (w 0x6f632983e480d3 0x7ce29584c70975 0x200c398c7b30879 0x1ada3b0c45b07c6) (w 0x234e37886ed09a6 0x1be41f18a071609 0x2aa436148d78df6 0x23245328aa51313)) (q (w 0x232c37c827d0542 0x1be454b86c293ab 0x288634488c8940f 0xcd45038691154a) (w 0x233430989d50656 0x281e46585cd118a 0x2443f8845b10d1 0x16445e8009073a))) (q (q (w 0x8ac0f982510f0a 0x1be437686ef0c22 0x26223f8c8c31176 0x232453287f10d22) (w 0x9f415082db05b2 0xd5c1958d6f065e 0x230c46385cd140e 0x194c3288647153e)) (q (w 0x232c0c881f90c9a 0xda417486f91172 0xc24186830514be 0x3e417347f1946a) (w 0x1be43b04a338366 0x2dc44e347618df6 0x1f843624a478d12 0xece1d9802c8fc3)))) (q (q (q (w 0x29ea54bc2c30655 0x2bec35b4a7b86ae 0x10a4323863c954f 0x275c37786ed0412) (w 0x18f432382089553 0xe4c26986f1044a 0x33143754af59552 0x2f563c6852b15f7)) (q (w 0x94254bc2bb152d 0x1ad2662c1d5039e 0x118448b46b5954e 0x150c4594aa788b2) (w 0x31743c24d038a82 0x356637c8d589aef 0x1e226bfc3d50be1 0x1fbc2d24d9d8ca2))) (q (q (w 0x10ea6cfc7230fdf 0x12cc3c44da187c6 0x14e45b084049b47 0x36a60d982e69b4f) (w 0x24ea254c4a90729 0x340e68188a50aa2 0x254257fcaff1231 0x36ae3498697106a)) (q (w 0x21ea6d6c69312a9 0x19fa6d7c87f0d26 0x16aa3e9c7d314fe 0x1bb26d8c6410c86) (w 0x10a431e4db38d4e 0x2fce3488bf29b6b 0x36de1c783910af9 0x2d0a537cd0314dd))))))) (q (q (q (q (q (q (w 0x36d43774d039b6e 0x2340044db58dda 0x23126dcc0911b6f 0x2441284dbb8c92) (w 0x36fe13681ab1b7b 0xe526e0cbb91191 0x64223fc47908fe 0x9ac0c84dc3844a)) (q (w 0x28ac2bb426b84de 0x134c61d8423141a 0x1b441ea8bbe84df 0x14da6e2cd31177f) (w 0x115c2ca4dc78262 0x372e2e686629b93 0xd646a14dcd84ba 0xabc05f82ce9a87))) (q (q (w 0x373e2778a14859f 0x1bc26e8c79b0e35 0x297a137c6ed04de 0x19044624dd38c8e) (w 0x375e55881ed1bab 0xda419a88c10e22 0x226c0b683571172 0x21a412d8bb706ba)) (q (w 0x376631983cf04de 0x1bac3588a4b1bad 0x96c6ec8a0d1666 0x22e41b48335176e) (w 0x226c434816d06ae 0x18cc1e7826f06ba 0x376632388b49baf 0x150c4c64dd79bae)))) (q (q (q (w 0x375e3228dd69bb7 0x377638881711bb5 0x31426efc0610271 0x22fc2ae86eb0992) (w 0xfc46083951bba 0x375c241847508f6 0xd7445c889b06d2 0x18cc1e7826f06ae)) (q (w 0x19c432185f09baf 0x1acc1a986ec9bbb 0x146426685769bc3 0x2a526f1c1430b1a) (w 0x191c3688a97108a 0x378c50688c09bcb 0x28ac61d88bf1136 0x10a43598de50bce))) (q (q (w 0x32966f08627194a 0xfc388836b1745 0x7543384de18b1a 0x6743be8d1c9bc7) (w 0x22d446187e9117a 0x191c3218593192e 0x19c438881770c62 0x75451a8883116e)) (q (w 0x17a417483110616 0x3494460803f0a76 0x1c444c74d1d961e 0x297c0bc84591bcb) (w 0x191461f88bb10d2 0x1b4437186710c8e 0xfc2f48b0f1a3a 0xf9268ecd251182))))) (q (q (q (q (w 0x150c45f8de78c8a 0x27a46088593091a 0xe0c3c787970f8a 0x226c45e871102ee) (w 0x325c51a8883116e 0xc44185833506b2 0x1b44377863105d2 0xfc2f486eb15a6)) (q (w 0xfc53b4c118b1a 0x96c4344de98b1a 0x19c4226898e9bd7 0x226c0b8838504a6) (w 0xfc378833506b2 0x22fa6f6c7110b1a 0x230c45d8c8d182e 0x231446486430c8a))) (q (q (w 0x32363188c97117a 0x37be68e86110c4e 0xfc6f78de91bd9 0x1a9c35887110b1a) (w 0x374c2f48d1d1822 0xd640c28d269823 0x18c433886f1187e 0x230458c850d08ee)) (q (w 0x64468e85e91822 0x283462c4c11994a 0xe6c4cb4ca59632 0xe0c2dc81e905fa) (w 0x2bb43c787f70bfe 0x261437e898d082a 0x5a4388898f1716 0xcd41ad8a651136)))) (q (q (q (w 0x220c25e86ef1ab6 0x325c64d8395117a 0x172c37586110c62 0x3294460803f055a) (w 0x2b4c46285ab0bce 0x2b4e2f088c30d92 0x26326f4c6871191 0x30ec44d871102e2)) (q (w 0x23041b48ad30a76 0x1b240c88ca5007e 0x304445c85e90bce 0x329616186d095a7) (w 0x37844604ded8d66 0x22dc29d86311632 0x1b4418788831942 0x1acc6f686ed0d66))) (q (q (w 0xc3c68e8190861f 0x5dc604430f95a6 0x1b4417483690e22 0x2c64441803f1182) (w 0x1bac19a86311936 0x323268ec8b90dde 0x366c32086710c22 0xb7c45b4c8d8c8a)) (q (w 0x280418d827d0512 0x2edc19a82410eca 0x19ac61f81cd0de2 0x23440f68c8d04a6) (w 0x23143238645116a 0x1b3435888b90c82 0x19ae68e86a71192 0x31f445f83e30f69)))))) (q (q (q (q (q (w 0x37923dac8c9117a 0x1ed4280888302ea 0xe5423d8869176e 0x23044618bb91342) (w 0x234445d8d9b118a 0x190c3348b45116a 0x191c322864108fa 0x644335844d079e)) (q (w 0x19a61878ad31822 0x19a43598ca50ddd 0x22fa187cad3061e 0x2994461466987c6) (w 0x1ed61f185248cd7 0x1b7a569c4810729 0x192c45d4c8d9096 0x34760998534994b))) (q (q (w 0x306a6f2c64d1169 0x308260dc7010c26 0x4cc45c4ded941a 0x37be1a6833d1136) (w 0x1b3c0ee83d50be5 0x37c60f685fe8d9f 0x226f9c86109bd 0x27c41214df587fe)) (q (w 0x37de030814093e3 0xd8e1b1818f06c9 0x29344a3870912c9 0x280e3888a0286cb) (w 0x293661d835d0de9 0x37e6322864f0bdd 0x5dc38882f117d5 0x16844cc86fc9bf7)))) (q (q (q (w 0x1a1406b82aa9333 0xf8c4ac4dfd8582 0x380653285ba9bff 0x22701c8150cc1) (w 0x19444614e0581fe 0x382632988ba9c0f 0x22ec46288d7118d 0x382e329864d0c8e)) (q (w 0xb9416f80cf0555 0x159c31e86f49c1b 0x3f445e4e0f8726 0x14c216807a9c23) (w 0x1ee0ae81630de2 0x27b2709c38f13b9 0x341c34049ed8e06 0x30c270ac4991a2a))) (q (q (w 0x7fc5e64c3186d2 0x230270bc32d065e 0x1f270cc86902f2 0x156c4ed4e1b80ae) (w 0x387627b8b0a93b7 0x32c25efc4e917bd 0x3540f94cb189a6 0x327e3828c9e83e7)) (q (w 0x200a661c47b1985 0x85402148038e02 0x85637f8ce48087 0x3452582c7011609) (w 0x4046d44ce58b0e 0x32662c18c989a2b 0x352a642c5891909 0xda46a94d4b8dfe))))) (q (q (q (q (w 0x2d762c28b5c9aa7 0x37326d4c70d1b91 0x1c446214dc98e0e 0x30763868c1c9887) (w 0x276265dc5891975 0x1c041b849d986d2 0x36061b68d8086e3 0x29f25e8c36b17a1)) (q (w 0x5c469f4a7d86da 0x35de0108d769a7f 0x27b20dec64d0379 0x1c1c4cd49ed8b02) (w 0x2da637f8b689337 0x215a1cfc58b073d 0x1c146a648578e1a 0x2ac61b68ab09a9b))) (q (q (w 0x11a2641c3691905 0xda43e4446986d6 0x37361b58dfa8f93 0x347a6d5c6951b55) (w 0xdb45f84d1f8a06 0x2e8e3888ba297e3 0x2df2603c58b180d 0x1c0c64c4b7d8e1a)) (q (w 0x32263808c889933 0x8122c3c5871a2d 0x194c6ce42058b0a 0x36762c28da89a2f) (w 0x2762623c707188d 0x1c146c049d98e0a 0x26e600389b89b03 0x215a5e8c70f17a1)))) (q (q (q (w 0x16245b648578b0a 0x320e3828c8296db 0x305a3e4c7050f91 0x1c3c5f84c178b16) (w 0x29e38080a697e3 0x25ba311c7070c45 0x89431e4da98676 0x1164042843e9bf7)) (q (w 0x101a2c1c583073a 0x1a2270fc0610a5a 0x30ba710cb710d76 0x6cc64a4c2f8042) (w 0xc00281389c47 0x356624c8d589c4b 0x16ea713c21d132d 0x18544cb4e298b42))) (q (q (w 0x1bec37c89e09c57 0x38b632388d093c3 0xb82717c39d0b79 0x140dd4e31857a) (w 0xe744a84e338556 0x841724e35923a 0x38e60da8bbe9c6f 0xe742e68d6509c5)) (q (w 0x16726b2c6fb0df2 0x19344624e3b99ea 0x25442e689649c7b 0x390622b893c9c7f) (w 0x2c1a721cb5717c1 0x22fa583cd891456 0x1d640d14d898a6a 0x177663185dc8347)))))))) (q (q (q (q (q (q (q (w 0x223acc5c50d11 0x150c4fe4e458366 0x21cc22d891093fb 0x392614b82de9c8f) (w 0x2582725c39d1c0d 0x255a4b0c94d0b9a 0x1bba726c9490b9a 0x33944904e4f86be)) (q (w 0x180a490c943125e 0x1be44fe4e5187c6 0x388446449fd8df6 0x395609988be9ca7) (w 0xcb272bc0cd0659 0x3f41704845908a 0x384670888829cb3 0x22ea72dc2a1148d))) (q (q (w 0x18cc3784e5d8c8a 0x38840d785aa9cbf 0x259a730c2a1191e 0x1bc235ac6330d6a) (w 0x15b458a4e638ab2 0x94416c832a9ccb 0x256a734c0591ccf 0x230a735c95f0d26)) (q (w 0x2a443314e6d8b42 0x1be42d085cd0cfa 0x39be1098caa9523 0x2c623c5c74f0f15) (w 0x1a4c47a4e7187e2 0x18409d48f391e6 0x30a2739cd6f065e 0x30a645e88c314ca)))) (q (q (q (w 0x1a3a73ac5cd0d85 0x439f4e7781aa 0x39e625786868e7f 0x64273dc1330a6d) (w 0x232273ec0b7006e 0x1ce40794e7f8d16 0x26bc00447178e2e 0x374c463473994d6)) (q (w 0x32dc1aa832e935f 0x2c143bb88029d03 0x3a0674083328eef 0xcaa653cca70c1d) (w 0x3a164648e838542 0xb84743c0cd0665 0x3a2e01482e49d13 0xa84647802705c1))) (q (q (w 0x6b465b82e09d1b 0x1f9c45f4e8f804e 0x13a41ed83e30012 0x29c461485fd0202) (w 0x17d41b488b912d6 0x115467587a49d23 0x1be464486610cc6 0x32dc18382de9913)) (q (w 0x37bc6054e938322 0x1d8440188bf1042 0x297a3b0c45b0df2 0x244004426b84d6) (w 0x35d60108d749817 0x17ba74ac2e70666 0x297c3288e9787aa 0x3a5445c4e998316))))) (q (q (q (q (w 0x2f744014e9586d2 0x116c1338173119a 0xcbc434833506ae 0x7e437c8059011a) (w 0x1a025eec3691172 0x25ac42c8c2919ce 0x116c1338667102a 0x24012809110d2)) (q (w 0x9f414f82db17ba 0x232453288831d2a 0x23145bd82e90fe2 0x9443268a9f0da2) (w 0x22ec0fc88c30df2 0x2f761b488b90ca6 0x13e444189b71181 0x27a43688c290fe2))) (q (q (w 0x205440f864d12d6 0x9a47418869076e 0x1be45ee8253044e 0x7e474c88c70df6) (w 0xda445c86531176 0x1f3c6f78668936f 0x19f434886ed119a 0x1e6453888590712)) (q (w 0x2f7637c8821102a 0x200c46686cd0dd9 0xc54441817317ba 0x62c0c782e90fe2) (w 0x116c46485a104fa 0x14242b58dec97bb 0x20ac4f485911182 0x232c29d86910cfa)))) (q (q (q (w 0x23342e686f10dda 0x1bec37c88030cce 0x339e46285a1118e 0x1bb45528e990da1) (w 0x205442c867d0d22 0x168422d8bdd19ce 0x231446188bb04fa 0x1944329832b065e)) (q (w 0x231c11582530c9a 0x9a4434818f04d6 0x7e451a8e831192 0x2f761b488b9044e) (w 0x35dc45e4ded94be 0x16421f8009073a 0x35de21886fb0102 0x64c5df89710b75))) (q (q (w 0x12346bb82511cce 0x9f433e86810d22 0xcac1978d6f14ca 0x23242d886570c9a) (w 0x37b41b488b91d06 0x116c522896b10b2 0x22e452f81f9146a 0x9f4673497186d2)) (q (w 0x195c126824f1d2a 0x366446486650c22 0x19344628803119a 0x232c52f8a9f146a) (w 0x116c13386670b9a 0x339e1b488b90df2 0x20146bbc9730d81 0x1be453285cd0bfe)))))) (q (q (q (q (q (w 0x1a226f6c8c50c26 0xc2c7494def858a 0x2622749c3691172 0x7cc37749898df2) (w 0xf2c58641f38f1a 0x193c45d4b0d89de 0x23245528dec9d37 0x32dc7498a471196)) (q (w 0x22e40f181f90496 0x2a7c32686d306d2 0x19444618647118e 0x2c544604ded94be) (w 0xddc7258597117a 0x11441ef88030876 0x174439187a50816 0x27a440a8c890b9e))) (q (q (w 0x17fc4048a710f72 0x232453286990d36 0x1bec37c869116f6 0x22e4462861314be) (w 0xcd4195437786d2 0x212433e86dd04fa 0x17fc4028a7114fe 0x6cc6de4c898b42)) (q (w 0x21a445f81370012 0xe24300826707c6 0x21240b4879914e2 0x35436e889b10aa) (w 0x2d9419a8355044e 0x32244648e831682 0xda445c86f906ee 0x2a7c3f8888305d2)))) (q (q (q (w 0x194c45d86511186 0x231c32688c50c26 0xdde1078a5f0c8e 0x22fa644ce9504a1) (w 0x6cc00481371856 0x226c42489fb1912 0x47c24680d50dba 0x2d9419a8355044e)) (q (w 0x1be41508e831682 0x2a7c1b488b90df6 0x231c32688c50c26 0x47c0a24c2b8c8e) (w 0x32ac021833301b6 0x99c02783df04fa 0xe242fe867d04ca 0x1e643a18a7110b2))) (q (q (w 0x226c42a884902d2 0x1be419a83550dba 0x220c17483691172 0x83c309836d0fe2) (w 0x339c04888688087 0x20a47348a6d0012 0xb6433e8bdd04a2 0xcac1978d6f04fa)) (q (w 0x30ac4648a650086 0x191c46383691172 0x1944461864d118a 0xddc52f86531176) (w 0x5cc13387608087 0x204004809110d2 0xb645ee82511cd2 0x22e4195832f1ade))))) (q (q (q (q (w 0x1fc444182e906d2 0x19344628647118e 0x51652f86531176 0x1e94460840b1631) (w 0x173c2e8872313c2 0x230c52f82d9136e 0x5a410788c70c26 0x235a1bbc7f11106)) (q (w 0x33c445f47438a8e 0x322408f81b30e86 0x89c44d83770666 0x1a6c0a2833506aa) (w 0x1a445bd88c90d32 0x2a5c50381910086 0x231446188bb1bda 0x2a7c3288653118e))) (q (q (w 0xda445c86470c9a 0x10e3698a5f05d2 0x20520a2c9f91135 0x2444348ce712e2) (w 0x231c7338e690012 0xcbc461864717ba 0x194c0fc86511176 0x2f0452f829f196e)) (q (w 0xda445c8043119a 0x6441628aa886ef 0xcac0fc81ff0402 0x10c4668bc106ee) (w 0x10e1b488b914be 0x34541bbcd651179 0xb9c06680e70012 0xba41b488b9065a)))) (q (q (q (w 0x231c18588cb039e 0x22ec32888c30c8e 0x1a660218a5f0ca6 0x299455486911311) (w 0x9f415089d51192 0xda445c81ff0d32 0x230c2e6864d05d2 0x231c18588cb0ca2)) (q (w 0x1a660218a5f0c8e 0x18f44c4842915c5 0x234c4648a6504fa 0x1a645038e830656) (w 0x63417483691172 0x173454f864d0316 0xc2c46586511186 0x10c52f8647118e))) (q (q (w 0x12ec3c285148d33 0xe3c1c9841f0a6e 0x2e623a1c63d0dd2 0x23023b0c6f9073a) (w 0x20ac2ac89e91b3a 0x123426386810976 0x14ec3b088bd0f0a 0x262434887430dd6)) (q (w 0x226c4648a6502d2 0xa8414f82db064a 0x3224128835904fa 0xba41b488b9140e) (w 0x73c0c587f11106 0x22ec54f864d03aa 0x194446185cd0ca6 0x191c463830b1196))))))) (q (q (q (q (q (q (w 0x1d0e34c804314be 0xddc3c2cd151c09 0x7fc19182e701ce 0x230c45d86990e86) (w 0x191c3288653118e 0x73c1858a5f1196 0xba41b488b90086 0xdde29584b68087)) (q (w 0x36d44698d0d0d6d 0x10e0218a348d33 0x297a3a1c52d1ce5 0x19ac33e47f18ca2) (w 0x22ec42c864f0cd7 0x27f42c983e30fba 0x1bb43488ca7118a 0x1d0c45f842902e2))) (q (q (w 0x30ec51583951136 0x9f446486fb0df2 0x3a0c29d811f0656 0x13341b488b9065e) (w 0x29944114855946a 0x1d0c2c98ca70fba 0x1bec37c814302e2 0x28d474188c9065e)) (q (w 0xda445c832b04fa 0x5dc5bc48238a76 0x226c2b288bf0932 0x220c34886e31046) (w 0x13f428786d1117a 0x232402186f907aa 0xcbc08f8a351d06 0x215429d83691172)))) (q (q (q (w 0x2302411c7f11186 0x297a411c8231a4a 0x2bbc6ac88bf037a 0x35bc1c784fd117a) (w 0x47c51a8e831192 0x5c441186ef065e 0x6f61b488b91136 0x115c2a1854b15f9)) (q (w 0x17fc2cb8593009e 0x201c4f48b7d0bfa 0x19f4414882b14da 0x18ac46388c514ca) (w 0x6f41ca840b0c62 0x232437d86f902e2 0x1ac4348832b04fa 0x208c37886110dde))) (q (q (w 0x22e451a8e831186 0x112a0dec89b06d2 0xc02c88bb077a 0x231445f813b182e) (w 0x18ac21288bd1a3e 0x2c6427c8509083e 0x232419781bd1182 0x18446b78a351d06)) (q (w 0xda445c88230de2 0xe7427241bd9186 0x112c3e584991176 0x404014882b117a) (w 0xb9433e80e70042 0x18ac2128e8f14ca 0x22e437d841f0c6e 0x232451a804306d2))))) (q (q (q (q (w 0x235e0118e3690ab 0x19fa4b8c3ab0895 0x22f424c8c851a0e 0x2442a88c9192e) (w 0x22fc6b7832f025e 0x1a4446181bd1a86 0x9f441186f10dde 0xda445c8e830656)) (q (w 0x1f4c29349b7946a 0x25c445e83db0932 0xf3c4db88bb09fa 0x2442a839511ae) (w 0x6f46a1812f117e 0x232402186fb1186 0xcac13e8a351d06 0x1bc46b7832f023e))) (q (q (w 0x208c37786b10d22 0x6f63f883691172 0x15ec3e9c4f91181 0x207c4b589e91852) (w 0x99c0b683b7102a 0x22ec004808d10d2 0x944329864d0042 0x1bec37c85cb03b2)) (q (w 0x304446383591136 0xb7c17280cf191e 0xd5c0c88a5f0352 0xda445c81bd06a6) (w 0x207e3f88043146a 0x2304411c4f91179 0x27a421f857b1c96 0x19f4414882b0f6e)))) (q (q (q (w 0x21a4532845b02da 0x1bec040808d0c9a 0x143408148559192 0x15ec46089b789f2) (w 0x19f40b6882b13d2 0x19341368a6510d2 0x1bec004885504a2 0x304446383591136)) (q (w 0xb940678c8f1192 0x297c0d482df04fa 0x22e41a983570322 0x1a443f888c306d2) (w 0x28d4021881f0da2 0x38546c4457b837a 0x193445e8aef14ca 0x323c46486fb0202))) (q (q (w 0x33c07383691172 0x28d416f827d05ca 0x15ec45d482b8086 0x1b44373882b0ca6) (w 0xc943f888c3103e 0x297c0c881a905be 0x22e40de835306ae 0x6f651a804306d2)) (q (w 0x323c16f82951a65 0x28d402183691172 0xa5435c457b837a 0x30ac0c846b98542) (w 0x6f434888cd1a62 0x6a43688b73146a 0x10c51a857b14be 0x297a2bdc3691172)))))) (q (q (q (q (q (w 0x9ac66a481f8366 0xa5452f865104a2 0x22e446b881f05be 0xf5451a804306d2) (w 0x3a4440a426b8af6 0x21a4309845b0cc2 0x193404688c514ca 0x230c2f781d904a2)) (q (w 0x323c1ea85cb0df2 0xda445c8a350086 0x191c74c8bf7118e 0x6f446686531176) (w 0xb9413580090af6 0x28d402182df052a 0x6f652f83691172 0x1b2402186471c71))) (q (q (w 0x6f451a857b14be 0x9ae0d78190837b 0x22e40de829f1d11 0x6f651a804306d2) (w 0x23342bdc3531921 0xa7c0218e888bdf 0x207e1b488b9146a 0x22e40978e4514bd)) (q (w 0x382a415ca3506d2 0x226c08f83350a8e 0x2409b88bf1056 0xccc40f82e1004e) (w 0xb7c52f83691172 0x6a42f78043146a 0xda445c82df14be 0x21a22f7ca350086)))) (q (q (q (w 0x94c1338251011a 0xedc22d87309057 0x1be4040808d10d2 0x185c65547318df6) (w 0xe2430185fd05f6 0x208440a879914e2 0x9b4434816d076e 0x232c37c873104a2)) (q (w 0x1040df8235037a 0x20ac1b486531176 0x14da398ca350352 0x194136807f0ac2) (w 0x3f4441407f84a2 0xe24614830110ab 0x208440a879912d6 0x234434816d076e))) (q (q (w 0xf6c1f188bf00fe 0x19344628a650e62 0x1be432988bb1056 0x173451a81a91136) (w 0x1fe0de88cb1186 0xc0445d8a650ec1 0x220c329864d117a 0x1fc00487390202)) (q (w 0x207c0de88cb1186 0x10c17283691172 0x231c3288a350352 0xd641ab8cb70c8e) (w 0xc9451a82a1066a 0x1fe1b488b90bde 0x18443098ca71189 0x234434845b17d2))))) (w 0x286445d882b00ba 0x389903e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(12,70427603630808318149271692),(15,62871485144761566481203340),(24,9187577560622870315190),(31,1835103),(33,1515583),(51,36574286205943719618429010),(52,55012618834602977764950150),(61,626464157735231702525732356240),(63,1139514621319004223),(77,7727877866085110128723784175968303),(78,138554572284028),(83,2535581007247054731934273276076046),(130,106390195055573523063111709),(141,896344759033901351275193958474),(158,119859250954395),(159,123709286916303),(162,102814740168732),(196,222104838832168),(204,13208413748962376736809),(209,14462490573459618586630),(220,120410819149978),(222,16711499839),(248,13355924648406880313355),(249,76473708765672976156090523),(250,32038452888361113923944458),(258,12322934001327489499150),(266,14020088512500852293692),(309,1040432131317530791),(311,1139540462124204220),(316,131953275027600),(317,120410617741466),(359,1378133375638200343),(385,36269877760486248263516184),(391,139104932995244),(433,138551150198940),(434,138555109933185),(439,11585118260682304167978),(440,309519165923766777377276010522),(443,8154424767462272884882),(452,329422411490296899605319918184911419727932),(453,13577380161132188991535),(454,216059672625224),(463,12619077196526933065735),(467,846849518089057877544720253000),(468,1135011021960085660),(471,1103514961828012178),(473,69823103782471361639809159),(475,111225898279992691517685777),(483,15200585535083281694728),(492,1121529913046163637),(494,27506272503543844001349638),(498,8634067138824709456076),(502,32039633624114613744893962),(545,1135011021960126620),(547,1695850),(548,13688060625574446301264),(561,29017319088589939268976656),(564,38687655585709916623675414),(566,1035929630799093894),(574,139104395993297),(575,123709286916241),(581,10469777441),(585,53199119357155448965939336),(592,34458149440711615975153682),(593,56831271426891515259192789291678425158),(596,968389932053233811),(633,10470006845),(660,9335174031210683580598),(700,1135030266232520860),(701,139100906021032),(705,100949106403997718168330257),(707,1540294300586926150),(716,986403230916870298),(717,38689094494810157191938090),(750,36271648864101102147436584),(759,103915795595327),(783,37783101318056363772248104),(784,14610325769466728251436),(785,61147003124512628533347499552801423432),(820,119853948723275),(821,111834567592453638510764082),(844,626472622208523650349258932396),(855,1139544311555596466),(858,76473708765689468830515373),(860,9298262511619103187123),(871,16108036281),(894,233105055793214),(905,213856219643910),(906,13909651209998920245270),(907,1992356458997280227334),(908,218254266155014),(909,213308745809960),(910,34456525915544702910005266),(911,222652312666118),(912,224851335921670),(913,224853617901608),(914,2332742054721694262400277683683342),(915,1094495120404332698),(916,3023169),(917,38689205319407381120532512),(918,3547451),(919,21270183513565901537836806884918157372),(922,3514641),(923,1139531116342476954),(927,155582103371782),(929,66800641758581733673107611),(932,3350817),(933,216057524879400),(934,218256548134952),(935,220455571390504),(936,237503102304318),(937,3187043),(938,990912328437547147),(939,3186983),(940,1099011915244781735),(941,162183602864200),(942,164380478373928),(943,138553095626845),(945,11843088944889862635558),(948,166584602312766),(949,8966135548799832473746),(950,3547439),(951,3186995),(952,213310893555784),(953,168776242905094),(954,3350835),(955,37783101309053563100954672),(956,3449143),(958,3547447),(959,114852675792886373519163437),(960,3383611),(961,235226743528457478738983337998),(962,7932924208295196156042),(964,8486470663288824971398),(965,174276083023912),(966,136355885244595),(972,3547457),(973,3187015),(974,3099395317538511470598),(975,218258695880776),(976,3318099),(977,222656742391880),(978,224306009833544),(979,1441220604195176496),(980,25995004526041467670028294),(981,563003285842673696),(982,215418191484335433024773701642),(983,181972664418344),(985,3023183),(986,104576031423286146071388186),(987,3481935),(988,3514703),(990,27506272503542194532073478),(991,186372858675272),(992,1058469622188712090),(993,1067481768373346442),(994,3383639),(995,3449175),(996,563001634427650090),(997,3514711),(999,13356005721448725102666),(1000,3416411),(1001,16711868512),(1003,3514715),(1005,113643749955257345633656881),(1008,316949224343182218854402555936),(1009,69521315270132641979064454),(1010,3023201),(1011,986403780672577675),(1013,1035923583082487945),(1015,224308023312483),(1016,1892415),(1018,3449191),(1019,3481959),(1024,3023211),(1025,13577366650333239574576),(1027,3481963),(1033,96718788214908819870056477),(1037,13614273621238571466784),(1038,9335169527061367455956),(1039,11409711167),(1041,16711950422),(1042,3416435),(1043,3039595),(1046,7933036814230610911367),(1050,36573880323514957748928556),(1053,299615645461932319830211756064),(1054,968390482010407111),(1058,70729097265498520043225259),(1059,1035943925054292115),(1061,209465555796030),(1062,38690238436163497690366014),(1064,1094498968963571890),(1066,118209782145048),(1067,508960090381475902),(1068,3383667),(1069,824257699399393415),(1070,230906032537662),(1071,981878737481195666),(1072,188574834868286),(1073,73450877460088965743984778),(1077,95667176218673),(1102,8302030241399103266870),(1127,164378196393990),(1128,12483674175),(1129,9335169527061367193780),(1131,101167351849095),(1145,9150675031733708955702),(1168,103372086810108647520862230),(1200,9150675058121249792105),(1203,1139544862318100653),(1204,14228791500),(1205,3383655),(1206,9150621011627119288416),(1207,4722789855323505426464),(1208,7674777890850203615367),(1209,3449209),(1210,36574175471426182536495129),(1211,3088753),(1212,1094498968963571893),(1213,14430077081),(1214,3383599),(1215,3088687),(1216,12215238719),(1217,1693419988130340967),(1218,227057741840446),(1219,3088695),(1220,299616552599050415966396022834),(1221,4722911482202540195896),(1222,4722803383716721180704),(1223,4722803383715915874336),(1224,38690090808164962095530022),(1225,4464634545523806453830),(1226,131951059804241),(1227,3099395317540793450536),(1228,316947410622438425180156444710),(1229,4464634545523806421054),(1230,1103511116020621519),(1231,100617260548153),(1232,14228791499),(1233,18438037404183536125165574),(1234,202868486029374),(1235,116562259992721),(1236,15200693630821596790816),(1237,91277699689437103546294314),(1238,37480722275684918531293224),(1239,917567),(1240,73450582456316567458594962),(1241,96718788444594050133516320),(1242,235304079048766),(1243,1121520012408012934),(1244,8929066404873044705419),(1245,91277847263391892245962766),(1246,11142671185715952746510),(1247,1094477525801844870),(1248,34456378341592113233592338),(1249,1396182408629731366),(1250,1053958323832209555),(1251,1135043461982617785),(1252,14020088512500382261301),(1253,13577348635934796931113),(1254,109962371203209),(1255,38690090848700109802635312),(1256,316950433453541338962274484272),(1257,37783396483988588098682928),(1259,139104596893867),(1260,4611951757196500664346),(1261,1013430323420307610),(1262,15101165721),(1263,1139547611231568050),(1265,1139513522008596634),(1266,55314591967526261657600136),(1267,11806492700915725107232),(1268,3514721),(1269,2892097),(1270,37782510941179011878215697),(1271,1835137),(1272,12359597778953730048014),(1273,3121473),(1274,14631485535),(1275,120407060603014),(1276,102814874558598),(1277,3383643),(1279,12802319643320634392602),(1280,3416379),(1281,16913268865),(1282,66499000698551131796357178),(1284,623996742240588306150480822446),(1285,1139534414675706009),(1286,139103322218696),(1287,1139531116141191322),(1288,3481903),(1289,28714054462873773724016654),(1290,14362984543),(1291,3383607),(1293,4464634517483373920288),(1294,11843088949288446083094),(1295,1040432681274695830),(1296,134155586650226),(1297,9335065931623943520416),(1298,626472622208433566263493066932),(1299,38689094494803559316766734),(1300,1040432131183337622),(1301,139103053766856),(1302,2892119),(1303,3416445),(1304,1117015865104793657),(1305,824256600088977543),(1306,1491007),(1307,128650578813027),(1308,13023977810880134250528),(1309,842269349062525062),(1310,1008924526245576761),(1311,986402131471908998),(1312,1139547611231699122),(1313,316931390621086864594717376526),(1314,3383631),(1315,9298276039463032791218),(1316,1139543211977187537),(1317,2031745),(1318,9335151509361906786461),(1319,16644833409),(1320,8302016731701142880394),(1321,1540348726613688342),(1322,990912328639307915),(1323,8929260079443331440723),(1324,138548934582331),(1325,4612109390880442679325),(1326,1035930179346415677),(1327,1425471),(1328,13208413754460270542886),(1329,968391031765778567),(1330,133056611278947),(1331,8634085096041432768608),(1332,66196252509633430609363084),(1333,842274297670213779),(1334,3481969),(1335,1135030266030686301),(1336,3383659),(1337,37783396492999086157127754),(1338,1364650067902414890),(1339,176480206962750),(1340,96718788214907169998635025),(1341,76473487157030168680571050),(1342,4169450606595873783822),(1343,3449203),(1344,6494024117452704669832),(1345,13392912720395093475376),(1346,64987400504012844940984455),(1347,8486484158686758821927),(1348,255044362147287244147764895758),(1349,932325396946477190),(1350,113809252556943),(1351,3121515),(1352,20106926480521241346459497879342301232),(1353,1855553423341846584),(1354,102816753819802),(1355,102816753819818),(1356,103916265439409),(1357,316950433158366405036788400176),(1358,8633918497494601515146),(1359,1859759),(1360,1918659564040838266886),(1361,32340684347767820887670790),(1362,138555109056627),(1363,1080977166776803345),(1365,91277847263391892178780174),(1366,1117021357562339383),(1367,1630414672786972770),(1368,38687840053155602192662542),(1369,41875550224941886253657236224845545486),(1370,13651153631026661179442),(1371,599232499111764944048062873734),(1372,136349642858551),(1373,9150422825756194070571),(1374,131949784834155),(1375,85222285721734),(1376,94904920018759747295854618),(1377,13208332681418425950255),(1378,3121467),(1379,96718788480622847085379616),(1380,31131758528153741401669642),(1381,13872496541113814605880),(1382,76473561110659443088392348),(1383,139104060407925),(1384,6490997537324055928356929741979680),(1385,1085484072456257681),(1386,16643465271),(1387,1364661063958462520),(1388,1139531116342493384),(1389,136355885498548),(1390,139102985822317),(1391,7505387898412236316570225952514146),(1392,79170139185167),(1394,990912328639144083),(1395,94904919870141509616984090),(1396,13355929156954310008879),(1397,267427389981714209783853432858),(1398,3416427),(1399,1103514963975757970),(1400,13355960682153647882282),(1401,139102986403949),(1402,9335106460720444039306),(1403,13651113095330943262802),(1404,93698170950976262201860146),(1405,139104597278893),(1407,9298248997517256466510),(1408,131953073455153),(1409,131951059410991),(1410,14020088508102268911676),(1411,9335146996416430424203),(1412,8302003222551797006486),(1413,123709890977992),(1414,995413729243398294),(1415,1810641),(1416,936862535503896711),(1417,16443343048),(1418,15101255884),(1419,968389382498336903),(1420,16711950540),(1421,1670905838619754552),(1422,1878064824006098994),(1423,1116994424494465176),(1424,38690238458685343312314418),(1425,121510196502728),(1426,1914089222441615402),(1427,69519986937908557633470598),(1428,8486326530506415587462),(1429,17833685210871661313736710),(1430,1135043461982617789),(1431,136355885326525),(1432,134156727500975),(1433,132506252378321),(1434,128107333427404),(1435,124258908258418),(1436,134156726853683),(1437,1094477526070509718),(1438,76473413581743948660539564),(1439,1013430876666159264),(1440,1094477526070542490),(1441,123709823721632),(1442,16980476117),(1443,1695846),(1444,95667175931953),(1445,1103503417425625244),(1446,117661570228358),(1447,29319919527905869487800352),(1448,13577380165530571079721),(1449,101716906573991),(1450,1139539913039519898),(1451,133605831188693),(1452,1094498968963555482),(1453,1139544861244612796),(1454,4169450606599229530144),(1455,118209782145162),(1456,120410617782426),(1457,851278746333962378),(1458,1094498968359362743),(1459,16107888769),(1460,4612231017210527072312),(1461,38689094629935189986885658),(1462,38689574245281106435366974),(1463,11806479191216153165853),(1464,133605831123122),(1465,134702725243050),(1466,1040449725315375251),(1467,12765709902292852490266),(1469,1099011914909311159),(1470,13577312604388663763017),(1471,133604756594739),(1472,102815746965565),(1473,61057026490673648194666635),(1474,8966176068551893532811),(1475,106390194929471083222999072),(1476,1035925232752582790),(1477,228707009282110),(1478,38690238350587406040956957),(1479,824251651682672790),(1480,100616656593031),(1481,9335151511563212128465),(1482,55616491349509745386070151),(1483,15200693646216236204092),(1485,38689094494810157191938074),(1486,38689094494809606832078874),(1487,38689094494807957900247062),(1488,316949223531480426020239458329),(1489,436900847075967001),(1490,111225898279994891749154864),(1491,626471413208890032881827225804),(1492,8486331036855090659496),(1493,7626502961104250170341420549374024),(1494,1121498024323219628),(1495,13208413754460270772294),(1496,824256049930616982),(1497,950360688727310483),(1498,1121529913046130869),(1499,113259361722383),(1500,1139547611231781084),(1501,9187573047673904054422),(1502,1058469622188753101),(1503,9187577558973266985127),(1505,896342341883292443312474710090),(1506,9298276039463033012434),(1507,123709354016928),(1508,1139544861982859464),(1509,100949475365906288218857546),(1510,98416425255046),(1511,69520060747405050101547142),(1512,11806425144171730042905),(1513,101167352135815),(1514,76473708662090184122540187),(1515,9335151511563212128460),(1516,1842040971165335592),(1517,190773858123838),(1519,14631461015),(1520,9003105606939157643476),(1521,195164521971718),(1522,1013430876397346961),(1523,123708816728209),(1525,4722789855323236991008),(1526,11806713414681063030816),(1527,1445725857251131448),(1528,4464621029224211669024),(1529,133602609111123),(1530,134156726722611),(1532,264944558653512676857186967592),(1533,1040432130444902538),(1534,968389381894627466),(1535,990912328639324365),(1536,1094492920239800467),(1537,1040449725516660871),(1538,15975456862673662574624),(1539,2170475350252355925755882562535503),(1540,4722789855323505492000),(1541,788210208870621322),(1542,1139531116543705242),(1543,1139544860908806301),(1545,15975159617400802197542),(1546,33853797224871843798024232),(1548,111610833289350),(1549,37783101309060161110409278),(1550,111225787599529900205940815),(1551,103916265373864),(1552,76473745650166570851860680),(1553,9335174027361318961352),(1554,120960976576587),(1555,316946806048744553038756577312),(1558,103366642786331),(1559,118211594018951),(1560,3579091739246120534045),(1561,34457559077345613054541842),(1562,104576031423286146071412815),(1563,15827882929327721644112),(1564,931039717589282765553613455432),(1565,139103053611165),(1566,200664362090536),(1567,132503232192657),(1568,1139547061408858332),(1569,11806353090426855424025),(1570,15385161086953331720284),(1571,114852565094406983399596124),(1572,222664862629960),(1573,1139544311555875029),(1574,1040432681274646678),(1575,12322848430735546228806),(1576,8892321555856643178700),(1577,1139514621117661341),(1578,846853145309238580850876645446),(1579,968389381894381703),(1580,1139544862318362829),(1581,62871706699349633019265160),(1582,1040449725516931207),(1583,986406530055225478),(1584,1630361895557636173),(1585,198465338834984),(1586,93695994050526330485137446),(1587,11843386209406458495008),(1588,9298276039463033086162),(1589,1058466873409495179),(1590,76473192009122789901680778),(1591,1089975025887764626),(1592,8929066404872709161106),(1593,11437787504121840328726),(1594,15200693611577592905760),(1595,846779545692643467),(1596,1058449279075721355),(1597,63475173277808086433841299),(1598,8929215044004330766538),(1599,1085491220020101280),(1600,11806479223655571611689),(1601,563001634427633696),(1602,12618090917005437362255),(1603,111225898334040836526440525),(1605,70730278001249820706291850),(1606,38690238436155800974508092),(1607,1094477526137757862),(1608,1139514622124392616),(1609,121510733349021),(1610,8929061901822569136274),(1611,16711868620),(1612,12987070831177098764368),(1613,16711778457),(1614,96718788498637245863362592),(1615,1441220604195110944),(1616,1139547610493149365),(1617,1139539913106481325),(1618,1925198),(1619,1090000867967975594),(1620,76473745663681218024734920),(1621,17531343052985563827470346),(1622,38689906390261073732845630),(1623,842273746773524627),(1624,134706416558269),(1625,1062978719843696715),(1626,139100905865373),(1627,842273747646120104),(1628,8523238036351483216022),(1629,38689869442725882024812606),(1630,1094498968963268755),(1631,9335174031210750632136),(1632,8892393620597372199057),(1633,1085495067303846033),(1634,833262149740863630),(1635,130306826453197),(1636,1139547611231641815),(1637,73450729886136926427529384),(1638,8744666513181148037259),(1639,1094478076094898330),(1640,4206335084795594637352),(1641,73148683047312037466726602),(1642,1080992019110232241),(1643,129207314849999),(1644,73148129640483477639520461),(1645,8929215044004330725581),(1646,1103484725191131290),(1647,986399382491603098),(1648,13651153627726985224245),(1649,76473708765686172778922184),(1650,1540294300586926102),(1652,8265136760399987286172),(1653,224857711607857),(1654,34456489031063754745643026),(1655,986391133134405766),(1656,120409073868934),(1657,36272091640008665385730100),(1658,14832722120),(1659,8966176086144348250251),(1660,1121529913046376658),(1661,136354475983053),(1662,1094477525197996179),(1663,1666430276136091730),(1664,1013430876330262673),(1665,9298172442926029996188),(1666,133055538421906),(1668,9335169527061703000269),(1669,1121530463137489065),(1671,316949224232501754410131980320),(1672,13023977838920633810992),(1673,316946806048821131824070918161),(1674,968374537145409671),(1675,968389380350853254),(1676,37783396492971045456117792),(1677,8965964399367460831366),(1678,990912328639144093),(1680,207996898847108949220239237138),(1681,139104597410001),(1683,1139547610023592096),(1684,2974031),(1685,15975159623998677270554),(1686,1089988771796639923),(1687,136904298864847),(1688,138554908754100),(1689,9298280542513306992820),(1690,1612413472376422503),(1691,136355549880497),(1692,37783396502006285545832488),(1693,104575551798932480008347677),(1694,32038674276311596202786826),(1695,4612122919272450490397),(1696,1116992766971658265),(1697,1139531114798727325),(1698,114852675792881974466011165),(1699,34456378341592113233592347),(1700,103916399558813),(1701,11806479223652149010464),(1702,114859759342597480827494432),(1703,213308745850927),(1704,123709890822301),(1705,11806492700365566509081),(1706,222104838873135),(1707,102816485294234),(1709,16309305557),(1710,119861130453138),(1711,1139544860908757171),(1712,8929282598548832698575),(1713,120960977551507),(1715,1094478076094660755),(1716,123705595469969),(1717,76472675500278829288685715),(1718,8117414157133615882380),(1719,103366643761299),(1720,544755278406032920444406988938),(1721,91278068624314179287916558),(1722,10403111055),(1723,1896085819988279400),(1724,1695790),(1725,1695856),(1726,599232499111764944048062873743),(1727,136355080093864),(1728,11806479189566281744401),(1729,599229175598864247485581377675),(1730,1089992620221554834),(1731,8486511180284925698087),(1733,136904768659640),(1734,1139531665762648237),(1735,1121517267387154527),(1736,8634058074443668545626),(1737,114852675792886373922201660),(1738,126458200121478),(1739,13651113095330943262770),(1740,9335174031210079281335),(1741,16711794783),(1742,12987016787981905813536),(1743,4206317070397085155368),(1744,100949253964441708053258310),(1745,73450730012249808406995078),(1746,100949106390486919353589774),(1747,8634062630277010899082),(1748,38689094494809606697779229),(1749,623991297499098549949783703596),(1750,8929278042715825545322),(1751,9298248963432396005392),(1752,1974499),(1753,1139547611231781052),(1754,9335151511563211866284),(1755,788210208870621318),(1756,96217066512527),(1757,1892458),(1758,6494042137350181625991),(1759,788223404620783751),(1760,1139547610761887858),(1761,130304208887976),(1762,623997044361407791257462669479),(1763,990912328102027403),(1764,13577348635934797389871),(1765,111225898316026438285582384),(1766,436900844592824345),(1767,945869184734249055),(1768,179773641162792),(1769,1974335),(1770,1974378),(1771,139104395862189),(1772,1974318),(1773,38689205319406830156513309),(1774,74962293209714411527602344),(1775,914332989407846546),(1776,53332488413209),(1777,8892393620597372297385),(1778,1925166),(1779,8892384606801786192076),(1780,134155586912370),(1781,9664077871),(1783,1094498966681591986),(1784,13355929156955920621615),(1785,4722789869068877348926),(1786,1058466322579603590),(1787,981896331680506002),(1788,128106997809320),(1789,1080994218401956011),(1790,134704335896755),(1791,9298212923638247186507),(1792,13208958756535703232550),(1793,15200693639618629533776),(1795,1433702),(1796,1433678),(1798,8929061902373466046630),(1799,626471413208890032881357258924),(1800,100615448084504),(1801,15101141145),(1803,6936818041062713122950),(1804,15033565217),(1805,918845935957803149),(1806,123709890978007),(1807,1053963822531436699),(1808,9298276039463032750258),(1809,73146875099735434166681735),(1810,102265051635847),(1811,32946327979816186408239144),(1812,13208386729564038815782),(1813,279807396055062014500664606760),(1814,16174759999),(1815,13208337187767973437478),(1816,851281496925184150),(1817,599232499111751435999570624679),(1818,9298194954321929101383),(1820,75264635363083714307678375),(1821,1013424278992388256),(1822,1433706),(1823,9298276032309361516649),(1824,8486511142352177471567),(1825,9003105606939359002838),(1827,8265069165717538734161),(1828,828762948898177171),(1830,9150639029324163661929),(1831,76473561092627450245251228),(1832,13355924648408021327914),(1833,9298276030114096889970),(1834,102814874558554),(1835,846779546229465235),(1836,968375087236792473),(1837,76171477315281164759933111),(1838,1974350),(1839,1139543211641372845),(1840,5111781311830583955540573393682601),(1841,1139540463198101692),(1842,123709890945181),(1843,465521978879489530049099808910),(1845,9298249016208954138736),(1846,126451555590243),(1847,18438258805648117498970122),(1848,1121520016971915467),(1849,8043694750228364476572),(1850,113643749955257346237980728),(1851,1094498966211616915),(1852,1099011914909573335),(1853,990912328102273181),(1854,515037464498629473723766415502),(1855,134154512908402),(1856,6899906535768945041562),(1857,1094478076094898346),(1858,846779546565165170),(1859,842270998262898835),(1861,896317493198766215),(1862,1094477526137757831),(1863,6899911046515666509959),(1867,131957033582760),(1869,1892430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563741,get4 s2563741 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563741 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2437cc8d70011 0x2a9446683350086 0x6f415088c900fe 0x28d42f78647118e) (w 0xe2640f83691172 0x94c46286131521 0x1944128864d1186 0x232c32388c70712)) (q (w 0x1fc55288cd04fa 0x28d42f782a11192 0xe260de83691172 0x16ec2e68647118d) (w 0x299433e88290fee 0x64c0da88c30c9a 0x232c03f8aa50712 0xa84464827d037a))) (q (q (w 0xda445c8a350bde 0x17344d7407f94be 0xcaa1c4c1bd1196 0x17be1b488b900fe) (w 0x1cc634c822b11a5 0x68a39cc64d14bd 0x2ebc30b80170e96 0xbfc3fb8a910b76)) (q (w 0x2624414837505f6 0x1ce44628a650cfa 0x231c2f7827d06da 0x232c16583891ba6) (w 0x1fc74188c9037a 0x68e1b488b9146a 0x28d402180590df1 0x68c3f888c286eb)))) (q (q (q (w 0x22fc24c8c068347 0x243c48137117a 0x94429d81b305ba 0x1cc437781f31176) (w 0x1a4440f865306ea 0x232c2e68657052a 0xcac39c8a65118a 0xcbc52f86511186)) (q (w 0x3a0c46481a3154a 0xda445c81bd146a 0x2afa03fc9af00fe 0xca416f82e1004e) (w 0x10c1b488b900be 0x297a0d1c07f146a 0x10c16f81bd8496 0x22fa1bac07f146a))) (q (q (w 0x123424c83db0a72 0x1f2c57684e50c06 0x172c2dc87f90fe6 0x299445e81e1073a) (w 0x230c45d81010036 0x194c70b8cb7118a 0x7e410082470ca2 0x6f417280e714be)) (q (w 0xdd415083231192 0xda445c86fb0346 0x1fc0f18a350086 0x2414f832c8087) (w 0x68e1ed853880ff 0x1a620dec0ff05c1 0x8521bac2a1052a 0x1b7a1c4c6ff1096))))) (q (q (q (q (w 0x21242f7c52317e6 0x1be64da89850fae 0x1cc653285cd0b75 0x1ce645f886119c9) (w 0x128a3b0c39d1175 0x26c36e44a3873a 0x184c38086930b9a 0x1fc614482d28137)) (q (w 0xcb23f9c3071759 0x33745bd47f986a6 0x17c0318726903f 0x20a60fc8d6e9043) (w 0x20ae489819d11cd 0xda40f68a751375 0x37c4413867c90c3 0x1b42413c2890b42))) (q (q (w 0x7b457549898d4e 0x168449849af86d2 0x24441f1892e93ab 0x1b2e365896693c3) (w 0x5ae0b7816b10c9 0x31920b7c709131d 0x48444d486586d2 0x281e2c488ba93fb)) (q (w 0x253a50ccc130ea1 0x14d247ac8f5033a 0x29d62578b61161a 0x2a461b487010df9) (w 0x90c11f80471345 0x2aa61b48b9a9347 0x206e12e881b1b91 0x270c2dd86911671)))) (q (q (q (w 0x25cc3bc87f50d86 0x2b8e0fe8e82957f 0xb5a575c25d0709 0x10b431f4afd850e) (w 0x1a843ba88328c7f 0x2522148c2b30522 0x90c4dd88ef033a 0x2ce60ea82768eeb)) (q (w 0x2de6387870b12b9 0x9da5ccc6131be1 0x75e05a80b103ae 0x1a2a5cdc2f317d5) (w 0x182c1044bad8542 0x63c58f4bc1953e 0x27fe4ff8524963f 0x2f76118822b0169))) (q (q (w 0x1e8a5f4c53b02bd 0xc046214beb8a92 0x2f661a38bd897e7 0x321a5fbc69d1865) (w 0x33ac4194c0788ba 0x304e02381f69823 0x64260bc847096d 0x1e92614c26904da)) (q (w 0x1a82615c54d0a92 0x90a608c2b71822 0x2faa609c23f1826 0x3e41724beb8a9a) (w 0x3832621c1b71867 0x1a7c6cf4c658ce6 0x175c3d24c878d26 0x17760e585dc9913)))))) (q (q (q (q (q (w 0x8fc120800f034d 0x4e00981a4834f 0x1b720d2c12b0011 0x56266ec6630d7e) (w 0x4ac1964ce780d6 0x1b0c36b86629a0f 0x1c6c3ab81a69a1b 0x349618481909a3f)) (q (w 0x201c2ff4d59860a 0x1d563aa80089acb 0x2e1c3918c2b1319 0x1e3c4c287dd1a96) (w 0x17843684d89930a 0x18863a686208bc3 0x27d23a6cd2b0ea1 0xeda695ca1507f6))) (q (q (w 0x2dc425b4d9f84ce 0x1f442f74dd38d1e 0x155c66c45ef945e 0x119c4ee4cd98726) (w 0x381621289dc9bdb 0x1a92705c6311631 0x1d5c38d46a58982 0xfc2ac89f48eaf)) (q (w 0x385e2818c7e9c2b 0x2b9a71bc4d102c5 0x141423f4ae786d2 0x1a9c3774e458b3a) (w 0x39a63838e749c97 0x16ec2df83c30bbd 0xbd40ca82d09d13 0x3a4e2a086de9d23)))) (q (q (q (w 0x166e1b481ed0b35 0x200a74ac56d1631 0x3a542ce4e9984be 0x3a763c783809d2b) (w 0x1a9633e86a50d01 0x1c8c3a988330b46 0x79411f45a38e36 0xa9e06b82a69d3f)) (q (w 0x2f92750c6ad0ddd 0x38146204ea38906 0x1722702c5590b3a 0x3552752c6490b5e) (w 0x95c11f4ea797d6 0x2b4a4e0c9c11592 0x7b418d4ad388f6 0xc6c0618cec9d53))) (q (q (w 0x10ea676c369063e 0x1e941f7839908a6 0x1d405a43ef8f62 0x2efc1608dc49d57) (w 0x3abe2d086809d5b 0x2632758c0f50011 0xf5466a4eb38a76 0xf5461d4cd59312)) (q (w 0x328275ac9891c96 0xa643574ca19d2e 0x30f661e86249d6f 0x112a75cc4110c49) (w 0x20cc3524ebb87b6 0x3af65648723051a 0x22e38c87330115 0x16845c58aed0c05))))) (q (q (q (q (w 0x1c8c3ff8e888e67 0xaf416182de9d7f 0x3b0e12e8c829d83 0x32f25f2c55b17c9) (w 0x1f6c6e54cbd8546 0x2ba23edc70b0b9a 0x336458c4ae987c6 0x39160c18e449d8b)) (q (w 0x3b1e358860518f9 0x2b1a4d4c4591351 0x1eac45f4ac784b6 0x31de0ff8c769d93) (w 0xcb4199822106cd 0x3b3651d83329d97 0xe1a5f6cbed0165 0xd3a131c2ef04c6))) (q (q (w 0xe74561434f8f16 0x21c422b88788f17 0x134c35c4aa7954e 0x3b3e38089408d73) (w 0x1b4426683d50a25 0x3b4e2a08c8c9da3 0x221655c8d411109 0x25ba6a0c0ed1105)) (q (w 0x1a9c5f04ed584ba 0x22fc6ed889a9daf 0x3b6612e88c69bb7 0x1bc276dc9a50ccd) (w 0x3b7661d83950c62 0x21da513c19d144d 0x3ac243cc8790c4e 0xe744cc4eb181f2)))) (q (q (q (w 0x21141954edf833a 0x96c0428ab0908b 0x3b8e1ab8e5e9dc3 0x3b9643e82f310d9) (w 0x3b9e1c2838304b6 0x1f0a774c2f31811 0x2e92304c0630c12 0x3a3c00447c384ba)) (q (w 0x1f0c3f28d9c974b 0x115c6888d9c8fcb 0x22b41a6895e9a23 0x3bb602c813a9dd7) (w 0x3bbe6ce89eb1365 0x1e92778c7a31aa9 0x232a2a5c54f0a96 0x1c4a2a7c8b71dd2))) (q (q (w 0x10d42928521018a 0x232221ac089010e 0x27c46d24ee98d4e 0x9f455449f1833a) (w 0x397e1ae8e5e9b4b 0x2452779c3c118a9 0xb9277ac9170c82 0x90c1c3819305d2)) (q (w 0x184457488789def 0x3aae1398eaa90f3 0x1cac3e8840d0a49 0xcba77cc53f1716) (w 0x6dc1d94efb83f6 0xece01780f90126 0x57a77ec0750161 0x1409d4eff80ea))))))) (q (q (q (q (q (q (w 0x26cc7754f018006 0x32dc3fc4f038706 0x2f646154f058322 0x22c41a689649e0f) (w 0xc00281409e13 0x3c3619a82329e17 0x3bfa787c07702b5 0x35b46fb4eff86ba)) (q (w 0x38c0ad4df7885e 0x4722afc55f1e23 0x2aec4ab4f1381c2 0xc1414c8e589577) (w 0x33ce1e28cf29e2b 0x3c5e385825d1735 0x341a626c3091899 0xf5c61d4d07853e))) (q (q (w 0x1ac05843d7823a 0x3b563878ed49e33 0x2aa26fbcdf702bd 0x3bc0454f1b8512) (w 0x1cf40934f1d81e2 0x1c6606281278e32 0x1cf60b8817910cd 0x16aa78fc2a11191)) (q (w 0x6744614bfb97f6 0x3c8e22985909e43 0x1802717c19d1c5d 0xbcc3634af395e6) (w 0xbcc48d4f258e22 0x17943684f2791ce 0x157c5694f298622 0x290e1b68a429e57)))) (q (q (q (w 0x1bc2796c1711b51 0x114c4c74f2f8aca 0x3cce0b888a09e63 0x3cd614484990d01) (w 0x3c62796c7111e59 0x7443f54f378072 0x25642a089328fd7 0xd84116815a9e73)) (q (w 0x3cf65b888c89e77 0x3cfe057806b0011 0x2ba7a0cae91189 0x1be0898c9b00de) (w 0x3d0e09181250e3d 0x1c5a7a2c0810895 0x1c5e27184df0182 0x22e27a3c19d1c51))) (q (q (w 0x21ba7a4c19d10ca 0x1a227a5c9010b06 0x26f44624f4d858e 0x1c34381895e9e9f) (w 0x24140f689529ea3 0x233405388c69ea7 0x115c46340a79172 0x3d5e0bb88929eab)) (q (w 0x252a7acc1771105 0x115c0b74f5b873a 0x232c45d8043118e 0x3d7e22b898e9ebb) (w 0x5ac440817510cd 0x219e537898c82d7 0x154448e48818b1a 0x15444564f619142))))) (q (q (q (q (w 0x5d44414f6392be 0x3b04706417590d2 0x57c26a80e49ecb 0x2af446244d582b2) (w 0x231a7b3c6e1157b 0xf546fc4f698c86 0x356c2f585129ed7 0x182c4314f6d9312)) (q (w 0x211c0668cfd16ca 0x2eaa7b7c103000e 0x8459d4f718986 0xcb46068d2c9ee7) (w 0x303609985651a3a 0xb94277802b0f11 0x271e4ce89c69a5b 0x1924cec99d0d75))) (q (q (w 0x171c2774f75883a 0x257c5b4895a8b8f 0x165c22b8f609eef 0x7b44ac4f618b26) (w 0x3ddc4ae4f799216 0x2a4e4c28a929eef 0x3dee3538bdf0d0d 0xf2e27783cb0a2d)) (q (w 0x2a4a7bec6a7177d 0x13241f24f7f8b9a 0x1bbc37886b70c6e 0x261436a8e029f03) (w 0x115c2e6899b10ae 0x3e0e25788c89c07 0x20dc22e845f1ee1 0x26140b7898d1336)))) (q (q (q (w 0x13ac5a64f718b9a 0x26941db4b4d8052 0x173476d49a584be 0x2ea47198e0c9db7) (w 0x21bc2cd88769c67 0x254c7358d969f0b 0x184c6d64f8792b6 0x25243498d929b5b)) (q (w 0x364e4a58951129a 0x344a7c4cac91431 0x168456f4f8b84be 0x3d847b1898c95bf) (w 0x21327b0c9850fba 0x3d2c47c4f638c26 0x3e2c4af48fb91f6 0x29b474c4f4b90fe))) (q (q (w 0x257c71f8f4a9d33 0x18e42128bdc9e97 0x1a4c4cd4bdd8c76 0xb9c2e28a469f17) (w 0x2d41e9803c9f1b 0x21448d403d815e 0x107470f43d390fa 0x8c6118863e9c3f)) (q (w 0xc7a18ec3690639 0xda4190431f86d2 0xc6e1b4831a8643 0x368231fc3691375) (w 0x1c3c6cf49bb8b12 0x36861b489849b3f 0x207a72bc0cf1cad 0x1c3c4d9481f852a)))))) (q (q (q (q (q (w 0x301e3808c069367 0x372a5c3c585170d 0xdb453c4dcb8e0e 0x98e1b5826294f3) (w 0x2e9a791c7091e45 0xb0c7184ba78ace 0x1ad60c786b49c63 0x2b1a4ffc36913fd)) (q (w 0xdcc5134ac786da 0x3c5e1b98f16944f 0x206a5cec3691739 0xda43ba481b8e1e) (w 0x344e3868d128eeb 0x3b4a5cdc36b1735 0x1c447774ed38e06 0x1d361b4874c9ddf))) (q (q (w 0x303276fc58b1dbd 0x1d0c1974c0d86b2 0x36a61b48da88e87 0x26a730c18d1cc1) (w 0x1c0c4c6409b8b42 0x29e02180a69f1f 0x10d27c8c7090b21 0x10c2a744358b12)) (q (w 0x1fc61b487f08a9f 0x2e1a4d9c36d1365 0xdcc7484b878e12 0x3c8e2c28f229d23) (w 0x1ed2749c7031d25 0xda475445898b12 0x2e9e3568ba68f6b 0x1f0a688c70d1a21)))) (q (q (q (w 0x1c2c56347c38e1e 0x206e1b6881a958f 0x2a6a5cdc70b1735 0x16047694a9b8e02) (w 0x1f9638787e48b03 0x3b7a754c36d1ddd 0xdcc4f84ed386e6 0x1be087806e93e3)) (q (w 0x128a1f7c58507dd 0x3e1c4a544a38b16 0xe4c645458592ba 0x162e6d384b9098e) (w 0x344a645cd05185d 0x21bc12f8d138b9a 0x3b7e48289011212 0x26a2777c695132d))) (q (q (w 0x21bc47d88f9148a 0x26a610f820891f7 0x1b027c3c613127d 0x172c33845b38b66) (w 0x124414188349f27 0x32b433e86190c36 0x201c34985a11be2 0x3e5642e8a7f0dfa)) (q (w 0x377a3b0c7611185 0x1a3c29a85310546 0x2f1e5e385149f2f 0x100e653864b0805) (w 0x3e665498b691c7d 0x233271bc5691c6d 0x268463e4215842a 0x141463f4f9b8b3a))))) (q (q (q (q (w 0x2834512859c8a0b 0x3e762ac8c40944b 0x18040d3840d0eb5 0xda430981ed1006) (w 0xdc60908370834f 0x1d6e45481211261 0x22d27cfc5590b39 0x25dc4c14fa18ca2)) (q (w 0xa7c00449779b96 0x19e2d080669f47 0x25865498f9912c1 0x3e6646686931191) (w 0x23027d2c8c31336 0x25847bb473d8e7a 0x23fc5c6889e92c3 0x3dc44a84f779216))) (q (q (w 0x13c15a8e6e9ee3 0x17fc36e86c30386 0x28bc4b985bb0bfa 0x205c40c896b14e2) (w 0x16843498663102a 0x237c46d85cd0c26 0x237447088e311b2 0x231c39888c2902f)) (q (w 0x206634a87a88e63 0x28627d3c5a112b1 0x2fd469d45b58b6a 0x3ea63c089fb063a) (w 0x29a7d5c4af0a61 0x2c0c43488bb08b6 0xdc2053cbb7118a 0x231444d88bf0a8e)))) (q (q (q (w 0x11e458a43719172 0x3eb63b6863e88f3 0x3e5a053c0a7118d 0x266a7d7c4af18d2) (w 0x231c46588c30086 0x12bc2ac8f969f63 0x226c0b388689f2f 0x344c43441679106)) (q (w 0x25da689c8cb1182 0x194c47c4fb38c22 0x20ee41d84571f6b 0x16227dbc6971069) (w 0x1845fe4fb98242 0x3e5c29a85310b86 0x6f25fec4af0ab2 0x7047374fbb853e))) (q (q (w 0x16ec2ff804f0562 0x168453986dd0cfa 0x173440b88db0c26 0x20dc42c8a7112d6) (w 0x23644c18839145e 0x237447088df0d26 0x6f615181bc809f 0x3fc34584cf0795)) (q (w 0x2fc21e5c4b30546 0x1ac0c348178602 0x6ea46cc0b70166 0x55405948db83a2) (w 0x97411f4155816e 0x223c7c5889491bf 0x258418088931132 0x5dc44349618086)))))))) (q (q (q (q (q (q (q (w 0x323c1258b729cdf 0x2a7c5988e5b1c42 0x207c7104b738542 0x207e1508b850b56) (w 0x3e2e1508b271675 0x3dbe4b08b731ede 0x240444383011075 0x20ee1b488d1120a)) (q (w 0x3d2c5818c831dbd 0x3b0c47e4edf916a 0x112a7a5cf710f56 0x5bc7b0844d003e) (w 0x3b7c7a58131030e 0x16445a86730b1a 0x20d200fc06100a6 0x5bc20a85490d3e))) (q (q (w 0x2e8c4c58a9304aa 0x241444983011906 0x3b7e45a895f1296 0x14ec29b83fd1eb9) (w 0x22d476f8f4b131a 0x25843398f6f1076 0x3dbc41d8edf003e 0x3acc29a401f92c2)) (q (w 0x6340dd4f61896a 0x3d744e3899d05c6 0x1a3c2d58f61019a 0x2415184b50d16) (w 0x22d476f8f4b003e 0x25847b7883b0ce6 0x267619e8bf2803f 0x194c47c891d1112)))) (q (q (q (w 0x26143c789c79ebe 0x7e00f8f6f1076 0x257c482899d1125 0x26143c7801f133b) (w 0x7e7ac8f6f1076 0x3d7614f80ff1651 0x207c09b8ec91199 0x2dcc1e58a5f0012)) (q (w 0x7c2c689611eb2 0xda4737883a9d93 0x14d460c85309077 0x3d2c29d84af0796) (w 0x19cc2c68edf131a 0x22d400f89611076 0x267200fcf591d92 0x3d644c2878f138e))) (q (q (w 0x7e764883b003e 0x3d4535846d195d 0x231c0218fa488db 0x2f646aa896e9077) (w 0x25864c68c2b17d6 0x2444d812f103d 0x4dc433499d82e2 0x2440f858d025e)) (q (w 0x2dcc2368a5f133a 0x294a00fc01f1076 0x32524e3c0e701fa 0x34e2529c2e701ae) (w 0x266c6e5866708be 0x23344c288150b9a 0x230c60ccf7f05fe 0x3b2602188b504ba))))) (q (q (q (q (w 0x3b7e4808e031f69 0x9941308d4b132d 0x1e3c2a6854908be 0x26144c6816f1906) (w 0xdfc60c49979dbe 0x3dc260cc8c31efe 0x19cc7648c19132e 0x7e00f883b0086)) (q (w 0x231a41dc13119bd 0x3b6c461401f803e 0x2c9e5938cae932f 0x2dec6e986e70a6d) (w 0xcb419985ab00c6 0xd5c7824c19970a 0x341c0044caf865e 0x323a683c35918ee))) (q (q (w 0x1640c881a9198a 0x3a0c199835306ae 0x3062662c2a103fe 0x7ec7824c198542) (w 0x1c60c4caf995e 0x2fc418088829833 0x372430886f29d93 0x232439c88bc9dbf)) (q (w 0x260c56e8dc88e73 0x1e5429d897314da 0xcd41c28b4f0f26 0x1a4429d8ede95bb) (w 0x26144cd898d102a 0x9744618add116a 0x2b76021801f116a 0x1fc10181fb06e9)))) (q (q (q (w 0x226c1ac832f065a 0xdd656e8171003e 0xdd276fc12f1135 0x231c56e8171028a) (w 0xdd63b18384828b 0x1d8e17f82fb1c4d 0xe4713cc3b1dfd 0xe52782c0b103ae)) (q (w 0x11bc2358c3b1e22 0x3c16035808f1e0a 0x3c1445d8457132d 0x5c47ac8e191136) (w 0x59445a858d04ba 0x265e021801f15ba 0x30ec77f8c5302b9 0x472782c0370072))) (q (q (w 0x3c12788c0df02fa 0x226c07a8f1101be 0xba40048f591c32 0x17340b2858d1526) (w 0x265c56e81711186 0x1bca4cbc043003e 0x75c11380391876 0x113430880b50162)) (q (w 0x261440a8edb1b96 0x2e2446d80b28de7 0x34c0668b289e97 0x3ec434886f29ec3) (w 0x3d6470c813d1186 0x59445a825d0b1a 0x7c021814515ba 0x1bce4cb805900a6)))))) (q (q (q (q (q (w 0x5c437981311135 0xfb2379c99715ba 0xfb629285230982 0x2444d812d117d) (w 0x1d340f581ed07da 0x115c22e845f0fae 0x3b6c4da837b0b1e 0x230c45c8fb11efe)) (q (w 0x22d412e811f0de6 0x5144cb8add02e2 0x138445e41458086 0x5160a288c687db) (w 0x1c8c4b7821d1b95 0xbec26187a519d6 0x20547bf899b05fe 0x117422f88c3130a))) (q (q (w 0x1bce021816f131a 0x122a4cbc4a70d15 0x339c2454add9a0e 0xaac15e82bf02ca) (w 0x341e2b2853499cf 0x39c2708739091a 0x163470c8ce705c2 0x188a7b7c8bd0916)) (q (w 0x11742cf859118c2 0x12342608bab0d0e 0x39c4e384e10736 0x188e33986910b9a) (w 0x6424e3cd5d0d0d 0x271c75b85651dfe 0x64c0d485bb0b3e 0x1b4c7b7862305ca)))) (q (q (q (w 0x5942458e191eb2 0x261441b88150fba 0x2e2c57689b50f96 0x17342c6885d0fea) (w 0x266c3488f7f05d2 0xba47bf4f6f917a 0x339c7d2c2e11ee3 0x13fc71381909f63)) (q (w 0x38640b281a91c4f 0x3ed67ac848b0b1a 0x3c547da8f7105c9 0x2b747b780fd1f62) (w 0x230c2c68e191eb2 0xd6403f4add8012 0xba47828f109edf 0x163470c80df1efe))) (q (q (w 0x5947ac80f50916 0x10c00f8add1186 0x122a0a2c6f3028a 0x188c39c4add825e) (w 0x1f747ac86d301ce 0x1f2c4c28837102a 0x266c5c58aed136a 0xf5c0b14623917a)) (q (w 0xb8415582bd057e 0x122c7ac800702ca 0xb9469a89c68557 0xba434886230556) (w 0x17340038f7f1336 0x22e2155c85d0fea 0x396413e837b1552 0xaac7bf8f5905d2))))) (q (q (q (q (w 0x2b7424581311186 0x122a155c11f00a6 0x3e9446143d7834a 0xaac00480d3019a) (w 0x1bcc021801f028a 0x2a4c19c8834803f 0x1e3c1808bf31aa6 0xe40584145930a)) (q (w 0x232c00f88c68557 0x188e60c881e803f 0x1adc02a84d702c1 0x1ce61ce891889af) (w 0x271e1b68a7714f1 0x232456eccbb1cb9 0x34d646188bf117a 0x188e00f86230086))) (q (q (w 0x135a7b8c0431319 0x32bc19786ef031a 0x150c3af889b06b2 0x135e45f8f710a76) (w 0x1e3c07e8bf31105 0x7fc19a89851f16 0x135c1508333065a 0x2ca26bc6230086)) (q (w 0xa7c5934623806e 0xa7c6368866964f 0x22433c58d0012 0x1a5c6904f719eba) (w 0x2ec65686810782 0x242d0849909be 0x3ce4496896312a2 0x5bc3d5853d0a7e)))) (q (q (q (w 0x29fc4da87cb131a 0x3aba690c2cb10ba 0x3dbc6904fa58932 0x297c7b8831710ce) (w 0x219e00f864109ae 0x36ac1c382190705 0x262c3c7853f12c6 0x26144c687ab1526)) (q (w 0x7c32388669a43 0x191c320820890cf 0xa8419683330442 0x135e26b801f10ce) (w 0x1b0417f85d312c1 0x25cc3498b691a96 0x174e4c2878f10ba 0x253226bc4d7117d))) (q (q (w 0x39c67284e30e72 0x22ea39cc645156e 0x1c39c4867990a 0x10c45e89b50f96) (w 0x1d32642c01f09ae 0x180c61e821d0a3e 0xbec17f85a11be2 0x258c6908f3912a2)) (q (w 0x2e2c576890b1ef2 0x34864c6853f0f56 0x3f444181451171 0x5164c6853f0a7a) (w 0x36ae4618007156e 0x321626b8043190a 0x7a682cd050f11 0x191c00f4fb18c82))))))) (q (q (q (q (q (q (w 0x2332642cc851f6b 0x96c31f4fbd8f56 0x4423289011292 0x1eec3de839f0746) (w 0x13841e0851b071a 0x1bc2232c8bd09c6 0xcd412d8b4910f2 0x2eaa3ddc59b0c7e)) (q (w 0xce419b8f31106a 0x21744b9859b1176 0x263429f853d0f56 0x191413e88b9118a) (w 0x16ac33980071ba6 0x1e7243cc8b511a2 0x3cc41f1839f0246 0x191413e8913173a))) (q (q (w 0x24044a481ed1ba6 0x16ac020800710f2 0x14f44da87cb0f72 0x234445e898d0a7e) (w 0x147c5794879916a 0x7b42cd8b9d066a 0x355228fc8c50a76 0xcd4604896f05f6)) (q (w 0x1e345c386ef0f46 0x1914594878911f2 0x22d400f890b028a 0x14ec3d589b513d2) (w 0x23444c6853f0a7a 0x2ca413e851e95e7 0x263457988cd028a 0x22d45c58aed0f56)))) (q (q (q (w 0x23120a2c4d711a2 0x230a28fc8bb16da 0x7c6428879028a 0x23447de414589ae) (w 0x7c323814490f3 0x219c46441459f62 0x26d43e588bd0c8a 0x219e26b801f11a2)) (q (w 0xe9c09283e70a4d 0xf043b8879b0e26 0x2ec6728587002a 0x244a68a571292) (w 0x1f5c3e588bd10ce 0x165c0a288b9136a 0x1f742c9853f0a7a 0x49626b88d1130a))) (q (q (w 0x211c1d3c6450f11 0x514092800901fe 0x211c3474125803e 0x16ac00484d78546) (w 0x7c3208145024a 0x51602187aa824b 0x49645f8fb50249 0x3bca3cdc3690ba5)) (q (w 0x95c6aa89610f42 0x263464185491a96 0x1f2c4c2878f131e 0x16d2433c369136a) (w 0x262c3608df106f2 0x1bbc37886910c22 0x2bb44c28837066a 0x16d60f683691716))))) (q (q (q (q (w 0xbec17f82551a8d 0x30244b7859b063e 0x190449981ed0b6a 0x1cb429d88671276) (w 0x23f41b48751131a 0xb2c45e8dd90ce6 0x1e3c568431f9262 0x1c6c145b5930a)) (q (w 0x174c4964a5780c6 0x248e27089231252 0x2582568cd8915fd 0x263c56886c1078a) (w 0x25bc12b8255106e 0x26143c7838305f6 0x24b471a84de92c3 0x18c197833512c2))) (q (q (w 0x244da87cb07fa 0x14d429b848d138a 0x3ed445a898d0a76 0xcba568c1250086) (w 0x2b4252bc07f14ae 0x2562568c01f0c82 0x25844a889631d5e 0xcbc199833504fa)) (q (w 0x14dc24683fd00c6 0x217429d8a7f0a6a 0x4947b888b5131a 0x7c323804315a2) (w 0x3bd24b0c01f0c82 0x1a042d0872307de 0xccc13e88c31192 0x146402083fd00c6)))) (q (q (q (w 0x123425c84bd0f72 0x21ec311889487df 0x188c777867e8c47 0xfbc2528395077e) (w 0x25bc129825504b6 0xcbc199833504fa 0x32bc02e806300ae 0xbec17f83010012)) (q (w 0x34242da848d138a 0x113453f85350a6e 0x26d442e853b082a 0x22d432b898d131e) (w 0x7c092896114be 0x7c323801f0c82 0x248c0738ab687df 0x123445a89b50f96))) (q (q (w 0x262c36c88cc8c47 0x1e3c4c6830117e6 0x1e6c44a4923930a 0x248c4438899111e) (w 0x1c3118ab701fa 0x188e1f788d1116a 0x174c7bc873312b1 0x327c6a58ea68f37)) (q (w 0x258a491c90112a2 0x248c3cd890710ce 0x263445e84df0782 0x26d43e5878f131e) (w 0xf6c3118c5f130a 0x14ec29a8537091a 0x234445a8519131a 0x2462311c12507de)))))) (q (q (q (q (q (w 0xf04491839d0ba6 0x12341fd84df1c6a 0x1f2c29d85350a6e 0x26d44c6898f0f1e) (w 0x234445a88bd130a 0x14dc2588df487f7 0x188c1fd8eb30a6a 0xfee09283ef11a2)) (q (w 0x258c7bc8af112b1 0x35c5d9462392a2 0x7c32383fa8f37 0x225456f889087f7) (w 0x3f41f64895911e 0x211c55b43ed81ce 0x25861608d5e920f 0xc0444a83ed120d))) (q (q (w 0x14ec29a85b5091a 0x26d43e58125131a 0x2e2c576885d14fe 0x234400f83fb0c82) (w 0x2b7c46243ed87de 0x7c32383ec87df 0xfee40f800887db 0x207e45e839d1245)) (q (w 0x28fc71a886711f1 0x1f2c26f83c1103e 0x26d44c6898f0f1e 0x22d445e8519130a) (w 0x12bc1fd8fb511a2 0x14d429b848d096a 0x3acc09283ed0ce6 0x208460c43fb8086)))) (q (q (q (w 0xa845a0864118da 0xcd412d8f84903f 0x1e345db86ef0486 0xb840c98f4b04fa) (w 0x1db429a88b505ca 0x16d417488d10ea2 0x14dc02e805707fa 0x1f2c45e84e101ce)) (q (w 0x207c46884af136a 0x11340048535091a 0x14d425a898f0c82 0xfb41fd881f11a2) (w 0x2344759801f024a 0xfb41fd801f103e 0x49600f8647024a 0x4bc1f6ca5f1101))) (q (q (w 0x2409583ec87f7 0xfb609283fb024a 0x24c449b85d31275 0xfb446888b51a42) (w 0x7c323801f0cae 0x3de45c688aa87db 0x3ddc52c874d03da 0x10c1fdcdd90b1a)) (q (w 0xfea2e9c11f0262 0x174c0218009025a 0x7c1f68cf1023e 0x34121f6cfb1024a) (w 0x10c6ed43fb8c8a 0x494004812f103f 0x2084095881e9043 0x207e0928cf1024a))))) (q (q (q (q (w 0x22f445f86470e71 0x10c4da87cb003e 0x191c6d54739903e 0x10c0928141003e) (w 0x1ce639c88bf103e 0x334410c6471651 0x49400f873901a6 0x123452a83e48e73)) (q (w 0x26d43e584e10012 0x22063238ab690cf 0x14ec684886701ce 0x1ce400f8043131a) (w 0x219e40f88bd07da 0x263429d8d091bcd 0x49443380d50086 0x1ce61f68739003e))) (q (q (w 0x219e70883010b69 0x191c71684d9156e 0x4944c6853b1ec2 0x1ce4323881f1c5a) (w 0x7c320801f07da 0x2d945ef882087db 0x16ac1f6801f0542 0x23ec3dd88c48e73)) (q (w 0x19141728f4b176e 0x16d417488b50cae 0x16413e846501ce 0x246e9804100a6) (w 0x1eac2d58657119a 0x1db43e3811f1df2 0x1edc5c58aed0ea2 0x14ec4c7844d0dfa)))) (q (q (q (w 0x217418f898d0a7a 0x262a18fc8d1116a 0x3543468691133e 0x234418f80d3019a) (w 0x49400f86470b56 0x220a18fc73907da 0x1bac180863112f6 0x2ca43c4878d0b6a)) (q (w 0x263429d864510ce 0x22fc43c801f11a2 0x191c18f873909b2 0x34c73b431f803e) (w 0xc7c677812488cb 0x174e2e980088d1b 0x20843c68bd51c9d 0x14c424684e101ce))) (q (q (w 0x14ec00480610262 0x3adc42e898d0f8e 0x7c092831f0ba6 0x22f446885ab07da) (w 0x3acc29845d38d1a 0x12bc004804300c2 0x16ac18f84650ba6 0x7c323812507da)) (q (w 0x162445d41259f62 0x297c69a431f918a 0x16022e9c01f07db 0x233445c8aa5067a) (w 0xfea346c8bf1192 0x389a1fdcf5901fa 0x3c1478883050612 0x3d7434680df01fa))))))))) (q (q (q (q (q (q (q (q (w 0x386424585d307f6 0x7c2c68a5f1eb2 0xf5a1fdc12502ca 0x22041ebc48b025e) (w 0x2ca22e9cf5901fa 0xfb407e85d301a6 0x49400f83fb1eb2 0x11b44f1899c87db)) (q (w 0xfee2458f590542 0x3e222e9c39d1cb9 0x48c1be8339066e 0x7b413e8b9d0b36) (w 0x22fc2d588c51ba6 0x10446188b90c82 0x148c24683a68d1b 0x186c4e043a78a82))) (q (q (w 0x375419e81ed0b36 0x160437081230d3e 0x1d7c466833d074e 0x1db44c288490ce6) (w 0x1045c587d10ea2 0x1a442d94123917e 0x14ec2c786eb0876 0x2ba45b686030c22)) (q (w 0x1e2445d848d07c6 0x20dc46281ed0c8a 0x1edc5c58aed130a 0x48c32088bf0dfa) (w 0x2434680fd1172 0x230c7ac801f0596 0x20821d3c1250247 0xfec1d382a301ea)))) (q (q (q (w 0x7c52f88b51eb2 0x48a1d3c3ed024a 0x472091c12507ae 0x3245e782e311b6) (w 0x22d409180d3019a 0xfb41d38f5914be 0x337a064c12502ca 0x13fc4bd812387ee)) (q (w 0x14ec1c488cc874f 0x295c68e833506b2 0x297c1d388c90972 0x3864004806b0abe) (w 0x122c0b28f590b1a 0xdfc33a86c4874f 0x340cf82430b7e 0x174c27184df0e2e))) (q (q (w 0x3f459443ed8082 0x1fd43b683ed117a 0x21743a888370f8e 0x339c46488b91b42) (w 0x7c1658009074e 0x3d64083858d1c32 0x32452f88b51186 0x11b47ac43a7824a)) (q (w 0x1b047ca8dd487db 0x368441b8aa5119a 0xfba1fdc8b9116a 0xfbe46485650c82) (w 0x14ec3c483f10a65 0x22f41c484b112f6 0xfbc46683fb067a 0x21745c58a7f15da))))) (q (q (q (q (w 0x3d41f688c91172 0x122c7ac801f074e 0x4940648a5f1186 0xffc2d58bc4874f) (w 0xfb629a85390aca 0x12bc45e85d31be5 0x1ac2af83ed091a 0x163470c8f5902ca)) (q (w 0x31ea1f6c8c30916 0x2425a82a301ea 0x3d6400f83a707da 0x4940648a5f0916) (w 0x494064848b13ee 0xfa064c01f0c8e 0x193c50a412589f2 0xfa1f6c125074f))) (q (q (w 0x7b422343ef9d8a 0xfbc72588cd13b2 0x604434816504b6 0xfbe01f855b1b1e) (w 0x156c1f7814b1b1d 0xfc45c8e25116a 0x4fc58843ef823e 0x1a3c1738b710a5e)) (q (w 0xfb401f864b0b56 0x285432983ee87f7 0xa409f844a87df 0xfec5b8852f0042) (w 0x192c2d582a116ca 0xfb41f78a15007e 0x13e401f8a151d8a 0xfc27c89f5007e)))) (q (q (q (w 0x1e0413e87b487db 0xe140c9878f05ce 0x7b437d86f706ea 0xfc738853687df) (w 0x111e2ab8b1887f7 0xfb450a803f07f6 0x2e643098a8287db 0x2c6401f43fb8dee)) (q (w 0xfc27c83ec88db 0x281c45f43ed93ea 0xfc27c83ec8abf 0x5fc4ba888287db) (w 0x4fa2d9c03f02ca 0x174e01f859d1ab6 0x156c50a825d0b66 0x3e44414675807e))) (q (q (w 0xfbe12e83ef12ea 0x2dc058822904ed 0x21a4441802f1722 0xfbc0b2816d02d2) (w 0x23142d58b59027e 0x389444d833b0c96 0x22d41f688cb007e 0x285432288c71172)) (q (w 0x16ac33a468d9186 0x232c461868d0c96 0x285432288c707da 0x19d650a864f116a) (w 0x5940b48e051105 0xfc04d83ef119a 0xcec46483ed1196 0x184418089ce8137)))))) (q (q (q (q (q (w 0x16cc7028f9d1106 0x26c1fd889b119a 0x1914463825d0b9a 0xfc37b88c30b42) (w 0x23241f688cb142a 0x19d4325864f118a 0x26e45a8a151172 0x1bbc37886911f65)) (q (w 0xfee26284b887df 0x156c37845b38a6a 0xcf4308889b119a 0x1e0c53e83350676) (w 0x17345a34675807e 0x192c46281ed0cea 0x191458188b9118e 0x24c01082e704fa))) (q (q (w 0x22d404d80810046 0x194c1f688cb142a 0x46428a409b942a 0x14bc09f85d312e2) (w 0x2d944318b710a56 0xc01f8e8d0542 0x46604d8a1507da 0x5944ba89dd1105)) (q (w 0x19d646388c3007e 0x2d0c59e835707dd 0xfb44658e150cea 0x974461803f19b2) (w 0x285404d8645118e 0x184c4bb4675916a 0x232433a88cd154a 0x232c46388c304ba)))) (q (q (q (w 0x285432288c507da 0x16ac08c8675916a 0x1a3672d8e8c8233 0x285432786530231) (w 0x8459d86748233 0x46404c809b0046 0x192c50a864f142a 0x52c7124099942a)) (q (w 0x369c66386f11446 0x13dc58a8b0b0d76 0x39e458b8b6509e2 0xc01f84af12f2) (w 0x26e04c810107da 0x4661f88d7d0895 0x298c329813f072a 0x40400284f70762))) (q (q (w 0xfa33ac03f0132 0x345432a4717962a 0x14dc712814b03e6 0x331c212841f0b3a) (w 0x19d438b8393103a 0x2641f6803f0ab2 0x46233ac5ab0136 0x26c002871708ce)) (q (w 0x4041d8803f0b56 0x231a08cc6530132 0x11e405347399d92 0x13ec39c81650b3a) (w 0x230c1f688cb007e 0x1c5c2ab8e23116a 0x1401f86750232 0x16ac04d80990202))))) (q (q (q (q (w 0x19d641681848233 0x195468a832503e5 0x167429b81330cea 0x331c212841f09f6) (w 0x156438b8393103a 0x26c04c83ed007e 0x27420f9c1190b56 0x231445a88cd1606)) (q (w 0x1a0233ac6f7118e 0x273c12089630bee 0x173437d86f713a6 0x20dc42c88430eda) (w 0x36bc6cb45f79596 0x21642fb825f10f6 0x25622fbcacb106e 0x21642fb8955156a))) (q (q (w 0x16122fbcacb106e 0x1e0e37b8e6b1636 0x13e37b804f11c5 0x17dc4a68b2112a1) (w 0x13c46586f70f06 0x235c17382e904fa 0x20b42258b110102 0xfb438b846707e2)) (q (w 0x46418b85ab0136 0x2c5c246803f03e6 0x194c04c81010762 0x23145528d968233) (w 0x2b2c41b88591192 0xb9413e82e90f06 0x40432a81b31a2a 0x46446183ed1196)))) (q (q (q (w 0x16ac04d809903e6 0x1a4c0f689548233 0x8fc31186c51172 0x1e4c4be8a7112e6) (w 0x19c412983870f1e 0x1bec37b83db083e 0x21c20f9c03f08ee 0x21ec43b886f0e4a)) (q (w 0x38940c08bb71426 0x59446181f30a6e 0xfc1c9855718fe 0x220c68488cb0602) (w 0xfc38b855709f6 0x35fc0c981190c8a 0x16ac04d8c95035a 0x2641f68101000a))) (q (q (w 0xd3468c41f3916a 0x4cc46488cd1136 0x754338841f0a6e 0xb9414a831503ba) (w 0x342423b86fb05ce 0x220c180803f0aae 0x4cc0b041dd9196 0x19c40c282270452)) (q (w 0xa5431a8cc301ca 0x40400282e11d1e 0x82454b45f78726 0x35fc2fb8b1f062a) (w 0xc0f981dd035a 0x11dc2d5809b07da 0x155c63f816509f6 0x26408087170726))))))) (q (q (q (q (q (q (w 0x4643238119007e 0x190c36782e48137 0xed425785af0b92 0x40404d81b718ba) (w 0x2ef438b409b8132 0x90a08cc03f095e 0x220c581830115ae 0x64c27d85cd176e)) (q (w 0x230c46388cb116a 0x38943258c9517ce 0x1bec37b87170f82 0x4641f68005007e) (w 0x77604c81010136 0xca40f9c62f194d 0x17de08082e11d1e 0x273a0f9c1fd03e5))) (q (q (w 0xca41748ca70c22 0x188e37b82e705ca 0x78c363897f047d 0x17dc0c882e9152e) (w 0x9743118193035a 0x232c45a85cd03e6 0x1f041fa88c3118e 0x1bec37b81dd0e2e)) (q (w 0x26c08c83ed007e 0x26c32680990202 0x26c324809b0c82 0x2ac204dc9f50133) (w 0xcd40b2881b1ea6 0x2f246da859d0c22 0x19d401f86f7141a 0x2a1404080931602)))) (q (q (q (w 0xba458f831503b6 0xb9c17282990f1a 0x119c58b83ed1196 0xe3c01f88b509f6) (w 0x77604d81010e2e 0x2c4452881650e71 0x232c00188b503ba 0x119c04c88c307da)) (q (w 0x26c01f84fb0e2e 0x6b418a41dd8ca6 0xa843468b3b0d5e 0x16ac1f681dd1d1a) (w 0x1458b84bb09f6 0x2642af8a63007e 0x2c5a04dc09b0202 0x7760028a630976))) (q (q (w 0x2f220f9c0051915 0x157a1f6c38f0c56 0x26c04c85f78c96 0x188e322855e8137) (w 0x157a04dc09b0132 0x26c04c862f8c9e 0x2c2c08785d28133 0x264081803f0a16)) (q (w 0x26e2d5865309ae 0x16409f8d950895 0xfc52a85370956 0x2b1418d45d387fa) (w 0x184c0f683431a8a 0x233446388b91136 0x174c29d85590ab6 0x135c594827d0012))))) (q (q (q (q (w 0xfc37b88b51f16 0x16ac46286530132 0x7fc199409b8136 0x192c04d8a1489af) (w 0x13f41ca409b942a 0xfc5b08b148ba7 0x174c7d74635895e 0x14c47cb85570aaa)) (q (w 0x2431a80610262 0x26401f8cbd16ca 0x2ef458a45d3895e 0xfc2e985ab0c6b) (w 0x1a3a04dc09b095e 0x1abe2d5809b17be 0x25dc0c8825303c1 0x10bc01d86110c6e))) (q (q (w 0x112c3488051011e 0x2f7c2f683f30d0e 0x4fc27b84eb162a 0xee7bd8c4b007e) (w 0xec028c56b1629 0xb7416d8f7b1196 0x192c2d586af1d6e 0x242af88c301fa)) (q (w 0x27d4463809901fe 0x265a01dc03f0136 0x2f7c5e245ed8d5a 0x2332357c4f909e2) (w 0x1abc01f437186e2 0xee01d809b13ea 0x205441b8d0d0701 0x1abe3fd896b0f32)))) (q (q (q (w 0xec367c5f70b55 0x264c465403b8136 0x13e4348859f072e 0x12cc345868f09de) (w 0x205a392c03f0546 0x283439cc59d02ca 0x1e0e45a88c7007e 0x23c3c183010ce9)) (q (w 0x232c441844b0ca6 0xfcc27c84fb09ce 0xfc27b84a7072a 0x230c46387250012) (w 0x26404d89f50076 0x22d41748bf08ceb 0x64c04c8d1705ca 0x260c41b896b14c2))) (q (q (w 0x232c27783970d22 0x16740b2803f09f2 0x13e427886bb141a 0x19d434786870532) (w 0x231c01f84f70c96 0x26c4fa803b1186 0x4fc2538b088ceb 0x1b3c33a44a788ce)) (q (w 0x26c4fa803b094e 0x12cc347403b807e 0xd7c6da44a78546 0x26c01d855e8ceb) (w 0x232453988c68077 0x29cc494409b9186 0x156404d88cc8d9f 0x34429c853507b6)))))) (q (q (q (q (q (w 0x2c6408188cb019a 0xfc50a8cd913ba 0x184c40d40cd93ea 0x33446247258602) (w 0x232a066c0990076 0xf6c466846d0136 0x34c29a85390ab2 0x336404c8b29108e)) (q (w 0x27d401f803b142a 0x216457b4783918a 0x260c4c9883709b6 0x232c4648a65154a) (w 0x2854329878289b7 0x1eee14f8c6c8f07 0x26400480cd0f05 0x2f5a066ca150c96))) (q (q (w 0x336470a8a5515de 0x1c4fa803f142a 0x1c09b8d828f07 0x136e26d88c48f83) (w 0x136a3fdc653156d 0x33643c188bd08da 0x27d446388c3007e 0x192c50a80cd0076)) (q (w 0x26400440cd942a 0x1e241f88b0888db 0x11b407f84b11ac6 0xfc06680990ab2) (w 0x206e0b2881a8f07 0x220c51286110602 0xa5c27d84f11882 0x26432988b51652)))) (q (q (q (w 0x3fc27b8a0d1186 0xa5e465803f0abe 0x12a627b84a91611 0x334463803b052d) (w 0xfc3c1800909f2 0x14c214bc0cd0132 0x35dc427478389d2 0x12a240fc5cd0dee)) (q (w 0x155c38b482187e2 0x12c43c488211ac6 0x26401f846d01fe 0x1c9445a446d819a) (w 0x220c32981651186 0x12a4233859d09f6 0x233401f855f01fe 0xdc2392c8c7019a))) (q (q (w 0x231c32988b5164e 0x12a446287250ada 0x3fc04c855f007e 0x2640048297019a) (w 0x13e4465429788da 0xa5e066803f052e 0xa5e14b846d0bed 0x1e0c29b81370ff5)) (q (w 0x1c04c83fd06e3 0x3102236c03f0ab2 0x15642748b15198e 0x8bc7c044a9807e) (w 0x129440e863d031e 0x17de01f855907ca 0xa5c2368d9b0951 0x612392c03b019a))))) (q (q (q (q (w 0x294c12489cd0166 0x15642ce8099120e 0x4dc02c8131007e 0x10b4212853709f6) (w 0x17dc40e838f07ee 0x1e24252803f0ab2 0xa5c23680990e4a 0x11b46cd80cd0076)) (q (w 0x92614b80cd0076 0x33401d809906e1 0xdc614b83fd000e 0x311a236c7170199) (w 0x155c23645f7903e 0x14c21b8c03f06e2 0x13a458a846d87ee 0x29943e74725807e))) (q (q (w 0x184c330881514e2 0x123457b47838dee 0xf6c40a853110b2 0x173434987830cc2) (w 0x232446286130dee 0xa5c39280cc8f07 0x232c34980668ff7 0x1234033c03f09f2)) (q (w 0x33404c87fb0f12 0x232412488cd118e 0xdc446188c50076 0xdc634985f68493) (w 0x9242fbce1d007d 0x1c944834249819a 0x26463585310c9a 0xa5c124803b07fe)))) (q (q (q (w 0x9dc0594249819a 0xfc70e8248852f 0x4fc39c4249819a 0x230c27d84f11106) (w 0x157c32988b5118e 0x924465803f019a 0x33427b8a0d0e73 0x14ec1b847fb807e)) (q (w 0x232c3fd8739119a 0xec46488c71186 0xfc06684f9118a 0xee124855f0c96) (w 0x1bdc2fe88010cc1 0x184c2248af6819b 0x2b6c5ad42498dee 0x1564620818f045e))) (q (q (w 0x11246b0863c8893 0xfc66c85591882 0xe4c20f8c7c8e73 0x2006322803a8ff7) (w 0x3fc3f1481f942a 0xfdc09b85368fc7 0x1c9458a8ab71043 0x2643f18009007e)) (q (w 0xec6d885d30c8e 0x387440f88010abe 0x200440f855f007e 0x28542e9c64f0077) (w 0x200652c88b88e4b 0x16bc0048b5f1801 0x6f45fe8f8c903f 0x2407f813501a6)))))))) (q (q (q (q (q (q (w 0x12bc29a853100c2 0x1c9401d8099007e 0x242588ae4837b 0x38c4135484f9042) (w 0x18dc27484af14a6 0xec3758b5b198e 0x1c9401f8b15109e 0x28140de426b8132)) (q (w 0x1a7446481a7095e 0x175c13588cd0d26 0x1b1436386910bb2 0x25f4538897314da) (w 0xe1c3c787930f2a 0x594441825d0602 0x1bec37b859d09f6 0x16c404c82cb007e))) (q (q (w 0x232c46385190e4a 0x19244628651116a 0x11b41f241a78076 0xfc70e8724837b) (w 0x1c9401f84f9034e 0x290a0d3c5d30abe 0x190c01d426b84b6 0x29a0d3c1a708db)) (q (w 0x13c458a847f109e 0xfc3288649116a 0x285423681a70076 0x310201dc0990abe) (w 0x26627c8b15084a 0x28540d3803f0076 0x14c420d8b148077 0x69c01f803b095e)))) (q (q (q (w 0x25a201dc55f142a 0x157c01d85570aaa 0xee2e981a7007e 0x2f4445a40a7916e) (w 0x1b1442187990ca2 0x59437b88cd0d26 0xfc27d888305ee 0x231c05388cb142a)) (q (w 0x1e043c78bd0834f 0x59405381ed1582 0x7414b446d918e 0x172c2e481b10046) (w 0x4cc0c2825d139e 0x22d423688b9109e 0x14dc273811f0ca2 0x184420f8cc7085a))) (q (q (w 0x231c0d38449103a 0x1bdc46285af0c86 0x2c54278859d1192 0x232c27d888305ee) (w 0x29c50a803f09f2 0x2a8c45a41a78c92 0xf6c00586030c8e 0x123445c8531109e)) (q (w 0x2bdc14082890516 0x29c442c81991b2e 0x1a4c362883712d6 0x2c5437b8d09119a) (w 0x232c27d888305ee 0x29c50a803f09f2 0x230c46488c50b42 0x10cc25f87a8852f))))) (q (q (q (q (w 0xdc40338a730782 0x2c5420584d90f06 0x25ac2dd8baf002e 0x220c17b8acb106e) (w 0x29c50a803f09f6 0x232446285a10b9a 0x10dc1e0881886e3 0x12342fe866115ee)) (q (w 0x12a440e8dcf0c22 0xe5c00b8371119a 0x21645368baf0b76 0x20dc41f896b14e2) (w 0xa5c46385cd1596 0x232437b88c50b42 0x2c5420584f109b2 0x232c27d888305ee))) (q (q (w 0x29c50a803f09f2 0x22d200bc1a71186 0x231c326829797e2 0x69c46180170c82) (w 0x13ec0b2888305ee 0x13e446580a70b3a 0x22d200bca15007e 0x2c8446641a78402)) (q (w 0xbdc2988c41091a 0x232c44189a1084a 0x13e427d84f1162a 0x232450a803f0dee) (w 0x2ffc1f24371814e 0x22d474c883e886f 0x1a4c17b86510d8a 0x19c46588831186)))) (q (q (q (w 0xfc37b84f909f6 0x231c24680a7142a 0x2ccc462844d1192 0x10dc252847f10d2) (w 0x19e01f8017142a 0x19c224c0991199 0x19e01f8017142a 0x22d43b68bb71ae5)) (q (w 0x1b140f182011086 0x231c4348ca71172 0x1094144869305ee 0x232c4418b3308fe) (w 0x13c458a83711342 0x1bec37b84f909f6 0x29c4648a15007e 0x29a033c067002e))) (q (q (w 0x19c224420185e6 0x5e50a803f002e 0xfc033c3f11629 0x29b46e58d9286e3) (w 0x1e443ca8abb145e 0xc5c19e8c9f13b2 0x238c55c8a888893 0x112447b895110fe)) (q (w 0x10bc5808ab30c22 0xc5c09c8be70292 0x59408f803b0dee 0x25da0a4c03f0b3a) (w 0x2a34436861304be 0x97e47788f311da 0x260c41b896b0e61 0x67446488c30d26)))))) (q (q (q (q (q (w 0xec463825f1186 0x13c46588cd0c9e 0x20402c87170292 0x14dc273844b0ca6) (w 0x13ec1b88d630a62 0x191401f84f90c9e 0x209c478404f802e 0x252c4a9895b11ba)) (q (w 0x5241f788c28293 0x52c5ad8b010d22 0xec18b813917ce 0x4cc0c2403b807e) (w 0x232c01d88b9151a 0x139c225865300b2 0x18446b185310a6e 0x31042ce8067162a))) (q (q (w 0x13ec27c864f009e 0x192c00b8645007e 0x136c367403b802e 0x1914463864f1186) (w 0x233466c8b191196 0x5c01f803b118a 0x26a027c53107b6 0x31f41ed864f0c8a)) (q (w 0x2c64465804f098a 0x233401f801719b2 0x334a027c03b118a 0x1ce204dc0171a56) (w 0x2c6404d804f0c8a 0x5c01d803f19b2 0x184c2d080cc8077 0xec2338716809f)))) (q (q (q (w 0x14c204dc017007e 0x193c00b40cd888a 0x5261fe87c08273 0x24a40278c250491) (w 0x231c22684db0b9a 0x5c01f803b08e2 0x23144658f99119a 0x4e4461404f8136)) (q (w 0x13e00b864b009e 0x13c00b8d2f0075 0x1324066404f807e 0x11c409f846717ae) (w 0x5c01f804f0076 0x21a200bc0170c96 0x6746bc403b84ce 0x173441b896b0b76))) (q (q (w 0x168432288c71596 0x2324100864f1186 0x232c46280a70abe 0x27d401f84f9002e) (w 0x119c58a404f802e 0x157c325804e8137 0x39c6014017802e 0x9f406982d30012)) (q (w 0x25cc36286910d16 0x1bdc40588050efa 0x13ec44182f70df6 0x3da2027c0a7007e) (w 0x1841ed804f0f9e 0x5c25785350a62 0xe4c5e2859f0b56 0x231446588cd07ca))))) (q (q (q (w 0xfc0338017095e 0x13e00b84af0a62 0x80440d4139874e 0x231c3098d79118e) (w 0x167409c88c30c8a 0x232c4628a15007e 0x22f209cc04f119a 0x12ac06642499a82)) (q (w 0x5c01f8139027e 0x286a027c04f142a 0x5941008691066a 0x331c2ce86eb0de2) (w 0x1bec46583e5086e 0x5c257803f009e 0x5c257853100ce 0x191450a4067807e))) (q (q (w 0x230a09cc067019b 0x28543278653052e 0x4e4463820102ca 0x19c465803f0b3a) (w 0x119c5d3813e8273 0x19c50a813908e2 0x13e00b803f009e 0x19e44182f1014d)) (q (w 0xb5450b878f1365 0x231c0b286fb00ce 0x29c12488b5033a 0x191432786531186) (w 0x49450a8d8f0a1a 0x18d2027c03f009e 0x67895e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(9,10847144907794660253719),(11,16242147423),(12,70427603630808318149271692),(15,614090803521052000414520320094),(24,9187577560622870315190),(29,9664602161),(30,435805674616520401644369838214),(31,1835103),(33,63),(39,128657626194015),(40,139103322218711),(51,1094503917168582871),(52,55012618834602977764950150),(55,75262126214058377735159947),(61,626464157735231702525732356240),(63,6936818045460759527558),(69,2877773149089082458118),(76,9335142496116680614097),(77,123709488242895),(78,138554572284028),(83,778294),(100,614087779472288341232139903070),(102,16174989407),(130,106390195055573523063111709),(140,1094503916765896799),(141,896344759033901351275193958474),(145,8080597252170094690443),(147,2139948428184489377798),(158,119859250954395),(159,123709286916303),(162,68725987041312),(164,8929210537655454359691),(170,62871116281940435107168392),(179,85772108693537),(181,702645114417979425),(183,4464548966683982151712),(186,83572548182049),(196,222104838832168),(204,13208413748962376736809),(209,120410617364555),(210,842259452384067718),(211,129205167022126),(220,120410819149978),(222,8634067138824709456011),(235,594274089419844137426158207116),(238,8929206034605582499975),(248,13355924648406880313355),(249,1089990971020664967),(250,32038452888361113923944458),(256,8120950841),(258,12322934001327489499150),(266,14020660469653528346684),(280,138554573168781),(292,117657945169943),(305,11806492698165737947153),(309,38687840048647054091755534),(311,1139540462124204220),(316,131953275027600),(317,120410617741466),(328,36272091640008663909163026),(339,950361788171845811),(341,62871558931738411075223692),(359,1378133375638200343),(385,36269877760486248263516184),(391,139104932995244),(397,1414163272303001642),(398,1414163272303001626),(399,12766200854575686836250),(400,1414162721943142426),(423,37478951172067865624117276),(433,138551150198940),(434,138555109933185),(439,11585118260682304167978),(442,316931390621086864594985861152),(443,8154424767462272884882),(452,37783396492988639789695036),(453,13577380161132188991535),(454,216059672625224),(463,12619077196526933065735),(468,1135011021960085660),(471,1103514961828012178),(473,8523328107792261324935),(475,111225898279992691517685777),(483,15200585535083281694728),(485,74962366942651357987012755),(489,9150512881256066572303),(491,842258351462817825),(492,1121529913046163637),(494,27506272503543844001349638),(498,8634067138824709456076),(502,1139544861915750605),(509,133055269986450),(513,73148720008353628869181578),(538,963221926042033300959301853199),(545,1135011021960126620),(547,136904298963163),(561,29017319088589939268976656),(562,133605830647955),(564,38687655585709916623675414),(572,123709488242833),(574,139104395993297),(575,123709286916241),(581,10469777441),(585,53199119357155448965939336),(592,34458149440711615975153682),(593,6937411062853300212681509058510927),(595,1094498968694874259),(618,465519862336850895076083253388),(619,842270998598467723),(633,10470006845),(642,1085491220019675289),(655,70729761082525511001456702),(660,9335174031210683580598),(677,1837521980522823709),(679,9150404786067171934240),(687,14631419999),(700,1135030266232520860),(701,139100906021032),(704,4612208489316584243260),(705,100949106403997718168330257),(706,7505115550093248009750285254524978),(707,1540294300586926150),(708,12765628834750780792858),(709,599233709255209296722970951818),(716,986403230916870298),(717,38689574254271261716135983),(721,61479310120983581885907971940762877992),(729,8929215044004330291346),(730,626464155521392693809330454560),(739,8523418197380820164758),(750,36271648864101102483046444),(752,1121530463808970936),(758,1139544310817661106),(759,69290938346567771454956415572857290778),(763,121510733471839),(772,130305953980587),(783,37783101318056363772248104),(784,33853944816841031007174696),(785,16175022175),(791,15503933535),(799,11142315338119512449038),(820,119853948723275),(821,111834567592453638510764082),(826,626471413208890011438665793692),(838,76171477315281164759916679),(844,626472622208523650349258932396),(850,921139219441970303187357696050),(855,7281701998144403223534373467258928),(858,9335169527061702738093),(860,9298262516566905512115),(869,76473745654669618575777965),(889,69517957539321731019948064),(892,40378910957826702094111176657683841050),(894,233105055793214),(905,213856219643910),(906,13909651209998920245270),(908,3062420740409147867142),(909,213308745809960),(910,34456525915544702910005266),(911,222652312666118),(912,224851335921670),(913,224853617901608),(915,1094495120404332698),(916,3023169),(917,38689205319407381120532512),(918,3547451),(919,21270183513565901537836806884918157372),(921,316947410622438425180424880170),(922,3514641),(923,1139531116342476954),(926,123155772473377),(927,155582103371782),(929,8154375214670621786268),(932,3350817),(933,216057524879400),(934,4722789854223926640666),(935,220455571390504),(936,237503102304318),(937,3187043),(938,8117553794560386285702),(939,162181455118376),(940,1099011915244781735),(941,8486484144393913065499),(942,164380478373928),(943,138553095626845),(944,126457662332999),(945,36574027811894756190429241),(948,166584602312766),(949,8966135548799832473746),(950,3547439),(951,3186995),(952,213310893555784),(953,168776242905094),(954,747786514375139103323181146126),(955,37783101309053563100954672),(956,3449143),(958,3547447),(959,114852675792886373519163437),(960,3383611),(962,7932924208295196156042),(964,8486470663288824971398),(965,108202661326189092844003375),(966,136355885244595),(972,3547457),(973,116010826260627),(974,3099395317538511470598),(975,218258695880776),(976,3318099),(977,222656742391880),(978,224306009833544),(979,1441220604195176496),(981,563003285842673696),(982,215418191484335433024773701642),(983,181972664418344),(985,3023183),(986,11585037196439035723823),(987,3481935),(988,3514703),(989,626468388938756412872705859722),(990,27506272503542194532073478),(991,186372858675272),(992,8929210537655118815371),(993,13577312604388260962351),(994,3383639),(995,3449175),(996,563001634427650090),(997,3514711),(999,13356005721448725102666),(1000,3416411),(1001,16711868512),(1003,3514715),(1005,931042135182645058132356423741),(1008,316949224343182218854402555936),(1009,69521315270132644193656966),(1010,34156139337732942140399648),(1011,986403780672577675),(1013,126455515504777),(1015,224308023312483),(1016,11437499272096421175318),(1017,136901614297260),(1018,3449191),(1019,3481959),(1020,1139513522210095258),(1021,8929291605748087439565),(1024,138550948626493),(1025,13577366650333239574576),(1027,3481963),(1033,96718788214908819870056477),(1035,4464621029223607566361),(1038,9335169527061367455956),(1039,70730536237648054674604166),(1040,990912328303599755),(1041,16711950422),(1042,3416435),(1044,846779546028318867),(1045,8486430115490425069607),(1046,7933036814230610911367),(1050,36573880323514957748928556),(1053,986399382491603083),(1054,968390482010407111),(1058,8633923006042299809964),(1059,1035943925054292115),(1061,209465555796030),(1062,38690238436163497690366014),(1064,1094498968963571890),(1066,118209782145048),(1067,508960090381475902),(1069,824257699399393415),(1070,230906032537662),(1071,981878737481195666),(1072,32644945066125572801159182),(1073,73450877460088965743984778),(1074,11437499272096421175334),(1077,95667176218673),(1090,136351656902713),(1102,8302030241399103266870),(1127,164378196393990),(1128,12483674175),(1129,9335169527061367193780),(1131,101167351849095),(1132,554660008236408864685138469000),(1135,11142342361366476963878),(1146,9150620988537844391975),(1168,103372086810108647520862230),(1200,139102986346675),(1203,1139544862318100653),(1205,3383655),(1206,9150621011627119288416),(1207,4722789855323505426464),(1208,7674777890850203615367),(1209,3449209),(1213,14430077081),(1214,3383599),(1216,12215238719),(1217,1693419988130340967),(1218,227057741840446),(1219,3088695),(1220,1139547611231748280),(1221,4722911482202540195896),(1222,4722803383716721180704),(1223,4722803383715915874336),(1224,38690090808164962095530022),(1226,131951059804241),(1228,316947410622438425180156444710),(1229,4464634545523806421054),(1232,14228791499),(1233,50179614501320403205255507223513284614),(1234,316946806048807612779791245329),(1235,116562259992721),(1236,1053939631262097546),(1237,91277699689437103546294314),(1238,37480722275684918531293224),(1239,32644945066126123295170586),(1240,73450582456316567458594962),(1241,1441214006924009504),(1242,235304079048766),(1243,1121520012408012934),(1244,8929066404873044705419),(1245,12322906976431257542726),(1246,11142671185715952746510),(1247,1094477525801844870),(1249,1396182408629731366),(1250,1053958323832209555),(1251,4722789852024097996817),(1252,14020088512500382261301),(1253,13577348635934796931113),(1254,109962371203209),(1255,38690090848700109802635312),(1258,8486484121854260568154),(1259,139104596893867),(1261,1013430323420307610),(1262,15101165721),(1263,1139547611231568050),(1264,8265123242997524987979),(1266,55314591967526261657600136),(1267,11806492700915725107232),(1268,3514721),(1269,2892097),(1270,37782510941179011878215697),(1271,1835137),(1272,2089320948200596116642836349575182),(1273,3121473),(1274,14631485535),(1275,120407060603014),(1276,102814874558598),(1277,3383643),(1278,85768014356507),(1279,232760536037143348928926007322),(1280,3416379),(1281,16913268865),(1284,623996742240588306150480822446),(1285,1139534414675706009),(1286,139103322218696),(1287,1139531116141191322),(1288,3481903),(1290,14362984543),(1291,3383607),(1292,38689094494803559316799526),(1293,4464634517483373920288),(1294,11843088949288446083094),(1295,1040432681274695830),(1296,134155586650226),(1299,38689426680315922522431502),(1300,1040432131183337622),(1301,139103053766856),(1302,2892119),(1303,3416445),(1304,1117015865104793657),(1305,824256600088977543),(1306,1491007),(1307,128650578813027),(1308,13023977810880134250528),(1309,842269349062525062),(1310,1008924526245576761),(1312,1139547611231699122),(1313,38687840053155601924227086),(1314,3383631),(1315,9298276039463032791218),(1316,1139543211977187537),(1317,2031745),(1318,9335151509361906786461),(1319,16644833409),(1321,8929174493463661822102),(1325,4612109390880442679325),(1326,1035930179346415677),(1327,1425471),(1328,13208413754460270542886),(1329,968391031765778567),(1330,133056611278947),(1331,8634085096041432768608),(1332,66196252509633430609363084),(1333,842274297670213779),(1334,3481969),(1335,1135030266030686301),(1336,3383659),(1338,1094495120403939478),(1339,176480206962750),(1340,11806492698715896414225),(1341,76473487157030168680571050),(1343,3449203),(1344,6494024117452704669832),(1346,64987400504012844940984455),(1347,8486484158686758821927),(1349,932325396946477190),(1351,3121515),(1352,1909594969065898043),(1353,4722911475605470429240),(1354,102816753819802),(1356,103916265439409),(1357,37783101309054662612598832),(1358,8633918497494601515146),(1359,1859759),(1360,1918659564040838266886),(1361,32340684347767820887670790),(1362,138555109056627),(1363,1080977169931051089),(1364,4722789854223926706202),(1365,91277847263391892178780174),(1366,1117021357562339383),(1367,1630414672786972770),(1368,38687840053155602192662542),(1370,13651153631026661179442),(1371,599232499111764944048062873734),(1372,136349642858551),(1373,9150639005139001606187),(1374,131957099831405),(1375,8539496120686536751460354921783334),(1377,13208332681418425950255),(1379,11806461172968749006865),(1380,31131758528153741401669642),(1381,13872496541113814605880),(1382,76473561110659443088392348),(1383,139104060407925),(1385,132505379938449),(1386,16643465271),(1388,1139531116342493384),(1389,136355885498548),(1390,72842503516234865525317694),(1392,79170139185167),(1393,8966176069101918019757),(1394,990912328639144083),(1395,11585073225236054728730),(1396,109411771653779054783848495),(1397,96718788444594050401951776),(1398,3416427),(1399,1103514963975757970),(1402,9335106460720444039306),(1404,93698170950976262201860146),(1405,139104597278893),(1406,93694038682141518159069203),(1408,131953073455153),(1409,131951059410991),(1410,14020088508102268911676),(1411,9335146996416430424203),(1413,123709890977992),(1414,995413729243398294),(1415,1810641),(1416,936862535503896711),(1417,16443343048),(1418,15101255884),(1419,968389382498336903),(1420,16711950540),(1422,1878064824006098994),(1423,136351858401432),(1425,121510196502728),(1426,1914089222441615402),(1427,69520134534379144305860742),(1428,8486326530506415587462),(1429,17833685210871661313736710),(1430,1135043461982617789),(1431,136355885326525),(1432,134156727500975),(1433,132506252378321),(1434,128107333427404),(1435,124258908258418),(1436,1080965627274182828),(1437,1094477526070509718),(1439,1013430876666159264),(1440,1094477526070542490),(1441,123709823721632),(1442,16980476117),(1444,95667175931953),(1445,1103503417425625244),(1446,13826056343),(1447,29319919527905869487800352),(1448,13577380165530571079721),(1449,101716906573991),(1450,1139539913039519898),(1451,133605831188693),(1453,1139544861244612796),(1454,4169450606599229530144),(1456,120410617782426),(1457,851278746333962378),(1458,1094498968359362743),(1459,16107888769),(1460,4612231017210527072312),(1461,38689094629935189986885658),(1462,38689574245281106435366974),(1463,11806479191216153165853),(1464,133605831123122),(1465,9298276039460415529135),(1466,1040449725315375251),(1467,12765709902292852490266),(1468,16644964481),(1469,1099011914909311159),(1470,13577312604388663763017),(1471,133604756594739),(1472,102815746965565),(1473,61057026490673648194666635),(1474,8966176068551893532811),(1475,12987052816778052313120),(1476,1035925232752582790),(1477,228707009282110),(1478,38690238350587406040956957),(1479,824251651682672790),(1480,100616656593031),(1481,9335151511563212128465),(1482,55616491349509745386070151),(1483,15200693646216236204092),(1484,109412398870107956040917039),(1485,544987235649716256),(1486,4722789853673566847002),(1487,38689094494807957900247062),(1488,316949223531480426020239458329),(1489,436900847075967001),(1490,56524071293056340049674378),(1491,76473524289237686672859340),(1492,8486331036855090659496),(1494,1099011913835569335),(1495,13208413754460270772294),(1496,824256049930616982),(1498,1121529913046130869),(1499,113259361722383),(1500,1139547611231781084),(1501,9187573047673904054422),(1503,9187577558973266985127),(1504,124806113878154),(1505,896342341883292443312474710090),(1506,9298276039463033012434),(1507,74961702814824861019668632),(1508,1139544861982859464),(1509,100949475365906288218857546),(1510,98416425255046),(1512,11806425144171730042905),(1513,101167352135815),(1515,9335151511563212128460),(1516,224858516987944),(1517,190773858123838),(1518,76171182140358783877128334),(1519,14631461015),(1520,9003105606939157643476),(1521,195164521971718),(1522,1013430326641533073),(1523,123708816728209),(1524,6936696433977169379421),(1525,1824026575072108616),(1526,53173338931639727888657963056831627296),(1527,1445725857251131448),(1528,4464621029224211669024),(1529,11806461196059500052505),(1530,134156726722611),(1531,2535600817311252333751843924017170),(1532,264944558653512676857186967592),(1533,8634098644228005576842),(1538,15975456862673662574624),(1539,13577366650333038387277),(1540,4722789855323505492000),(1541,788210208870621322),(1542,9335142492817742848157),(1543,1139544860908806301),(1544,36272091640024608841080881),(1545,6126025544605040431963892701560870),(1546,33853797224871843798024232),(1547,69521278372144197561409710),(1549,37783101309060161110409278),(1550,111225787599529900205940815),(1551,103916265373864),(1552,76473745650166570851860680),(1553,9335174027361318961352),(1555,316946806048744553038756577312),(1556,98967926202513),(1557,1837537373954220104),(1558,103366642786331),(1559,118211594018951),(1560,3579091739246120534045),(1561,828762947891437703),(1562,104576031423286146071412815),(1563,15827882929327721644112),(1564,931039717589282765553613455432),(1565,139103053611165),(1566,37480832969660159670714408),(1567,132503232192657),(1568,1139547061408858332),(1569,1040432681274515591),(1570,15385161086953331720284),(1572,222664862629960),(1574,1040432130579177622),(1575,12322848430735546228806),(1576,8892321555856643178700),(1577,1139514621117661341),(1578,846853145309238580850876645446),(1579,968389381894381703),(1580,1139544862318362829),(1581,62871706699349633019265160),(1584,1630361895557636173),(1585,198465338834984),(1586,6863017558368784269427),(1587,11843386209406458495008),(1588,9298276039463033086162),(1589,1058466873409495179),(1591,1089975025887764626),(1592,8929066404872709161106),(1593,11437787504121840328726),(1594,15200693611577592905760),(1595,846779546028187787),(1596,1058449279075721355),(1597,63475173277808086433841299),(1598,8929215044004330766538),(1599,1085491220020101280),(1600,11806479223655571611689),(1601,563001634427633696),(1603,37783396502000237560561704),(1604,15053088161831360036940),(1606,38690238436155800974508092),(1607,1094477526137757862),(1608,1139514622124392616),(1609,121510733349021),(1610,8929061901822569136274),(1611,16711868620),(1612,12987070831177098764368),(1613,16711778457),(1614,96718788498637245863362592),(1615,1441220604195110944),(1616,76473745650164369345388712),(1617,1139539913106481325),(1618,1925198),(1619,1090000867967975594),(1620,76473745663681218024734920),(1621,17531343052985563827470346),(1622,38689906390261073732845630),(1623,9334894775043940892811),(1624,134706416558269),(1625,1062978719843696715),(1626,139100905865373),(1627,842273747646120104),(1628,8523238036351483216022),(1629,38689869442725882024812606),(1630,1094498968963309715),(1631,9335174031210750632136),(1632,8892393620597372199057),(1634,9335146978823103701131),(1635,130306826453197),(1636,1139547611231641815),(1637,73450729886136926427529384),(1638,8744666513181148037259),(1639,1094478076094898330),(1640,4206335084795594637352),(1642,76473745663680668939780273),(1643,129207314849999),(1644,8929237562002467578061),(1645,8929215044004330725581),(1646,63145794043468081231188187460934246448),(1647,986399382491603098),(1648,13651153627726985224245),(1649,76473708765686172778922184),(1650,1540294300586926102),(1652,8265136760399987286172),(1653,224857711607857),(1654,6368958884011645846577117779017768),(1657,297140974715045566830726447156),(1658,14832722120),(1659,8966176086144348250251),(1660,1121529913046376658),(1661,136354475983053),(1662,1094477525197996179),(1663,1666430276136091730),(1664,1013430876330262673),(1665,9298172442926029996188),(1666,599232500292500697545736077446),(1667,1139531116342124698),(1668,9335169527061703000269),(1669,1121530463137489065),(1671,316949224232501754410131980320),(1672,34155991763780352463994912),(1673,614085964644618292201150349344),(1674,968374537145409671),(1677,8965964399367460831366),(1678,990912328639144093),(1679,50180425800181033961131493015947657256),(1681,139104597410001),(1682,833266548458487961),(1683,1139547610023592096),(1684,2974031),(1686,69521167673662056447795350),(1687,136904298864847),(1688,138554908754100),(1689,9298280542513306992820),(1691,136355549880497),(1692,37783396502006285545832488),(1693,104575551798932480008347677),(1694,32038674276311596202786826),(1695,4612122919272450490397),(1697,1139531114798727325),(1700,103916399558813),(1701,11806479223652149010464),(1702,114859759342597480827494432),(1703,213308745850927),(1704,123709890822301),(1705,11806492700365566509081),(1706,222104838873135),(1707,102816485294234),(1708,101717107900569),(1709,16309305557),(1710,119861130453138),(1714,1914089222441812010),(1715,1094478076094660755),(1716,123705595469969),(1717,76472675500278829288685715),(1718,8117414157133615882380),(1719,103366643761299),(1720,544755278406032920444406988938),(1722,10403111055),(1724,1695790),(1725,1695856),(1728,11806479189566281744401),(1730,1089992620221554834),(1731,8486511180284925698087),(1733,136904768659640),(1734,1139531665762648237),(1736,8634058074443668545626),(1738,126458200121478),(1739,13651113095330943262770),(1740,9335174031210079281335),(1742,12987016787981905813536),(1743,1657386792259280913),(1744,227057741840443),(1745,73450730012249808406995078),(1746,6604510890821396422682),(1747,8634062630277010899082),(1748,4722789853673432547357),(1750,73148645725928042867335277),(1752,1974499),(1753,1139547611231781052),(1754,9335151511563211866284),(1755,788210208870621318),(1756,96217066512527),(1757,1892458),(1758,6494042137350181625991),(1759,788223404620783751),(1760,1139547610761887858),(1761,130304208887976),(1762,623997044361407791257462669479),(1763,990912328102027403),(1764,13577348635934797389871),(1765,13577348635934797389872),(1766,436900844592824345),(1768,179773641162792),(1769,8966135553199758000274),(1771,139104395862189),(1772,1974318),(1774,74962293209714411527602344),(1775,914332989407846546),(1776,53332488413209),(1777,8892393620597372297385),(1778,1925166),(1780,134155586912370),(1781,9664077871),(1782,123709085573273),(1783,1094498966681591986),(1784,13355929156955920621615),(1787,39216688545572550453213186462837874828),(1788,128106997809320),(1789,1080994218401956011),(1790,134704335896755),(1791,9298212923638247186507),(1792,13208958756535703232550),(1793,2596457950851410630761258081181758),(1794,76473708765680674817704089),(1795,1433702),(1796,1433678),(1797,1139547611097571553),(1798,8929061902373466046630),(1799,626471413208890032881357258924),(1801,15101141145),(1803,1121528813467697312),(1804,15033565217),(1805,918845935957803149),(1806,123709890978007),(1807,128657693171867),(1808,9298276039463032750258),(1809,73146875099735434166681735),(1810,102265051635847),(1812,13208386729564038815782),(1813,279807396055062014500664606760),(1815,108202698242195238399959087),(1817,599232499111769452597506064552),(1819,8301994203254759858316),(1820,75264635363083714307678375),(1821,1013424278992388256),(1822,1433706),(1823,9298276032309361516649),(1824,8486511142352177471567),(1825,9003105606939359002838),(1826,123709823328401),(1827,8265069165717538734161),(1828,828762948898177171),(1829,1139547611231649980),(1830,9150639029324163661929),(1832,13355924648408021327914),(1833,9298276030114096889970),(1834,102814874558554),(1835,103366643605651),(1836,968375087236792473),(1837,76171477315281164759933111),(1838,1974350),(1839,1139543211641249949),(1840,623996742166819330510323900585),(1841,1139540463198101692),(1842,123709890945181),(1843,465521978879489530049099808910),(1844,13872496542763753201720),(1846,126451555590243),(1847,837753100084658209),(1848,1121520016971915467),(1849,8043694750228364476572),(1850,113643749955257346237980728),(1852,1099011914909573335),(1853,990912328102273181),(1854,515037464498629473723766415502),(1855,134154512908402),(1856,6899906535768945041562),(1857,1094478076094898346),(1858,846779546565165170),(1859,842270998262898835),(1860,891425031574052344718489354278),(1861,896317493198766215),(1862,1094477526137757831),(1863,6899911046515666509959),(1864,11437526291494759424041),(1865,14020088509750865256508),(1866,1121520016233332893),(1867,131957033582760),(1869,1892430),(1870,15200693611577861406768),(1871,91276187042908412123127846),(1872,1139544311153205436),(1873,1085491220019650705),(1874,1089998668676251814),(1876,34155733486838174024327200),(1877,72845455256526777952116878),(1878,623997044361407791257462661287),(1880,100615582834826),(1882,9335174031207529119901),(1883,1139544311555612853),(1884,13429788193594314154028),(1885,936862535235256395),(1886,33798608172834084745915700856586253414964740284426),(1887,7261399777570449922909246547361830),(1888,103916131229862),(1889,4612194976866287083552),(1891,5132066197919072479645585781776598),(1893,9298001285247925452954),(1894,6899884020518647644294),(1895,1080987064529297504),(1896,75264635291046463315312792),(1897,316947410622438421332469669935),(1898,4169387533112218869792),(1899,76473745663672971553325268),(1900,16106528815),(1901,316949224232528776009104212016),(1902,9335137985368885264541),(1903,102814740209692),(1904,38688541083473598684069905),(1905,1139543211641364653),(1906,1116992772810154000),(1907,6490985146439458115533167367938080),(1908,139104933027954),(1909,1135039057962598461),(1910,981870491076804751),(1912,3099395317540793491503),(1915,53175245572228331539950776126208737294),(1917,846779545893945483),(1918,62870525914072482363588744),(1919,76472675437228434505547921),(1920,119857237680263),(1921,6490995067489639504845258354974752),(1923,4612122918723365871656),(1924,1135043456009175101),(1925,119859250946183),(1926,8707655931444491026493),(1927,66498483964537087903039633),(1928,55616380669045303061651592),(1929,55617266144289887205113992),(1930,1094492919233421465),(1931,4464621024276342235168),(1932,62870046285209169762017416),(1933,38689869402176441069002778),(1934,26297014516404308202872842),(1935,102816619585650),(1936,126447528566823),(1937,12987052816778924777545),(1938,1693419987324903479),(1939,1117005969499996217),(1940,1121530463137374361),(1941,4888602995389537308849468972605580),(1942,3579091722753446117405),(1943,1139540462795194525),(1945,927827291655487521),(1946,111829881506892948957519927),(1947,515043810768819082324989821067),(1948,9298212975316300472413),(1949,5111711970866114490478215791067284),(1950,124259109585010),(1951,435803256654173686345998860422),(1952,109416420237789229218226223),(1953,1824007880823758854),(1954,936862535504150543),(1955,108203104088588605979025455),(1956,93698613726899766747914287),(1958,1094498966950027442),(1959,11142887365099632590862),(1960,138554572284001),(1961,8855491099955487432747),(1962,131947905556559),(1963,1080947480969617441),(1964,10201341985),(1965,8855473044873370263623),(1967,38689795628729638152814624),(1969,316950433269073898224575283262),(1970,8929075414271926919334),(1971,114856808354457842120097852),(1973,15638061224),(1974,5132066197314019215469570044534936),(1975,76471457997153916479946886),(1977,8965959893569615552647),(1978,66800715464475091397607563),(1980,9298212957725321977899),(1982,76473745663680668939780263),(1983,38690090848697360352526392),(1985,120410953375858),(1987,8634085101539662078048),(1989,73450729886136376067539078),(1991,4612122919274463871008),(1992,12987052816779059101776),(1993,1085497266528452713),(1996,138554706436213),(1997,73148314112430563275735200),(1999,1139534415481405600),(2000,1892398),(2001,842273747645841542),(2002,111829881547431942942285874),(2003,9298212923639857995875),(2004,68626344792006845190309010120823250970),(2005,1094495670428688586),(2006,15975362285431414972430),(2011,299616854830509825973505589292),(2012,104576031414278396255363101),(2013,968376736571383955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563741 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e0278119002d 0x13c00b864b1429 0x22d2027c62f002f 0x13c4618653102e) (w 0x16740b28645118e 0x232c27d88830abe 0x5c4fa803f09f2 0x27d42af803f0136)) (q (w 0x13e2fb8017802e 0x35ea04dca9f1169 0x20e451786db0c26 0x192c17b88c50d8a) (w 0x14ec37b89dd1106 0x28542ac88cd014e 0x13c01f80170aae 0x33602780cc8233))) (q (q (w 0x231441c86131889 0x230c2e6864b0d86 0x233450a853b0dee 0x5c01f85591f32) (w 0x804327804f118e 0x3360278a15019a 0x155c0668b191195 0x1a22066c017007e)) (q (w 0x230c2d58acb0e2a 0x1a4432288c70c9e 0x277408c82490c96 0x155c50a80a70df6) (w 0x804066803f002e 0x155c58c804f1196 0x188c027c03f002e 0xbdc12e89ce819b)))) (q (q (q (w 0x1bdc30984fb1106 0x173405389f5007e 0x29e02788cb118e 0x22d405380511199) (w 0x33432786531186 0x27d42af8017007e 0x157c325804f118a 0x13c4fa84f9009e)) (q (w 0x6744e14017807e 0x13c40338ce2807f 0x2dc114807c809f 0xd3458240678162) (w 0x240c482890b00fb 0x1f449640a7913e 0x3364518925124e 0x22fa08cc0170a9d))) (q (q (w 0x5cc44141258a3e 0x5ce0ba88c08273 0x214a0bac3691939 0x1e6464f4201986e) (w 0x97e00b85930fd2 0x231c22b82011609 0x8064628017067a 0x5c1b48da50df1)) (q (w 0xdc600b8c82852f 0x5c0ce87690489 0xfbe2cf8c68874f 0xa5a21bc0170e5d) (w 0xa5a1a1c3430242 0x49214bc33d13fa 0xda4395444986d2 0x119e00b89350e02))))) (q (q (q (q (w 0x5d214bc705052d 0x2294180816914ee 0x14ec14b89391116 0x13e438284fb06d2) (w 0x230214bce65002e 0x22ec32182018402 0xa5c3248a030a76 0x11c67c3894088db)) (q (w 0x2f142468a030891 0x380c46344498b56 0xda432088c11186 0x22ec00b8a031196) (w 0xa5c266853b0892 0x30d4462444988da 0x19c43648687091a 0x97c3ee825313f6))) (q (q (w 0x22ec4608f590b26 0x80445f80170a76 0x108c29d85ab1176 0x280c26685750852) (w 0x1124280846d052e 0x97e1b487aa8403 0x1904310845708cd 0x353437081c50436)) (q (w 0xcf412f8c9f02ea 0x1e642fa840b06d2 0x164c3ef8a2f0fd2 0x23047ac80170a76) (w 0x112428082011176 0x133414b85751406 0x97e3098ae88403 0x1f3a14bc857118d)))) (q (q (q (w 0xa5c460444987c6 0x80610088cc852f 0x2222233c22d0dd9 0x3ee4453446d9746) (w 0x48419d89fe8953 0x24fc45389e103da 0x122c46044c9802e 0x147e2b788c089b7)) (q (w 0x22ea2a7c38f19d1 0x155e39585559eaa 0xda44538bdb1a75 0x9741c0455f802e) (w 0x1c3c7238c268ba7 0x5c2ab45f79282 0x18867ac88c08aaf 0x1cb446281ed0641))) (q (q (w 0x5c4fe85230fb2 0x188e5d788c28643 0xc7a317c9fd0639 0x27f42c987dd13f6) (w 0x293c29d84c909b6 0x8040288647116a 0x132632088bf002e 0x222231ac2010a3e)) (q (w 0x2632367c8e71bc2 0xda429d897b1eb2 0x5c2b78a4f0ae6 0x132626482010c6a) (w 0x1f4449f84a91221 0xda429d8b8b00a2 0x22b2254c201002e 0x2634799885702e2)))))) (q (q (q (q (q (w 0x2de41b48635802e 0x13245bc853b0952 0x266c5bf8aa88953 0x24f4090833b091a) (w 0x251445389410abe 0x18d400b8b7906d2 0xda429d84a90c92 0x80402884c916f2)) (q (w 0x3f450f86f28953 0xe0c17482f311d2 0x9743f488b50f32 0x5c419d8c310b26) (w 0x24e449788a5126a 0x1442a785170952 0x133410083690a76 0x12a600b84c916f2))) (q (q (w 0x11b228fc2010a3e 0x26344bd8f5710ae 0xda429d846d802e 0x12a42b984c916f2) (w 0xe1a254c51f0402 0x27f418f44c9910a 0x191c19088b48a3f 0x2904343827d091a)) (q (w 0x1a9c29d86430b56 0x3d5a190c4a90402 0x164c2c88f3308ae 0x148a2afc0170e22) (w 0x1cb44fe862f17ea 0x5c3ee89fb0fd2 0x1404190855f8abe 0x133456683350fa6)))) (q (q (q (w 0x80425484f90d4e 0x80461d88bf0a76 0xf1a190c4a909fa 0x1e9422a83990b9e) (w 0x279c1c18ceb0212 0x374320894116ce 0x1e3c3a0814701b6 0x24f409081691f52)) (q (w 0xda4488888d114e 0xcd428086a709f2 0x19042af40db802e 0xcd428086a701b6) (w 0x2b342bb840b117e 0xc8432486a7099a 0x12a427c853b0402 0x80425484fd1876))) (q (q (w 0x3764c0812481b7 0x426382870b12c9 0x123432388d116d9 0x2dec1508a08828f) (w 0x123432380dd0403 0x16ac0a38bc481bb 0x14ec47c89030c86 0x3745e241478212)) (q (w 0x13340a386430b56 0x37608480db0a76 0x29c45e2859f0891 0x29c21b8849091a) (w 0x242c44f8905069a 0x29e08488f91206 0x42400b88851811 0x227478b8f08828f))))) (q (q (q (q (w 0x51c190c0171dd6 0x28bc7b341479302 0x231c12e83850f22 0x3eea1e3c8cd0212) (w 0x17c0048209163e 0xcd4741832d1e02 0x51c1508a5f078e 0x29c32888b50afa)) (q (w 0x15e406e853b01b6 0x220c0b4889a828f 0x12a627988cc878f 0x4920a3c3c7028d) (w 0x2dcc10044f3946a 0x16ac5e2848d09e6 0x3740538109028e 0x1f2053c53b01b6))) (q (q (w 0x233446288c71096 0x1a445e14147802e 0x2e2c7b18b6d15da 0x22ac45684f387c6) (w 0x28d40a388b31142 0x29a0a3c0170212 0x1f2053c57909f6 0x227c4828449151e)) (q (w 0x157e47c89031216 0x167c2af8bad028d 0x29c26384d316ae 0x29e06d853b01ba) (w 0xe0a06ec0db1171 0x1d443cc8321110a 0x51e00b8109146a 0x2d045ef8f011651)))) (q (q (q (w 0x804504860b0d16 0x190427d81470542 0x15f406e864d116a 0x15e4053864909e2) (w 0x29c27d83c6814f 0x2baa053c8bf0af2 0x5c279414786da 0x231446388bb0643)) (q (w 0x13ce38288cc89e3 0x32322afc9f3028d 0x13e4053457d802e 0x31dc68d40a78af2) (w 0x18d636789108c5f 0x162402280830e31 0x29144fd843d0a42 0xf8c22c85950fba))) (q (q (w 0x20e4628869002e 0x822345c0171319 0x2cea367c06b00ea 0x692379c1b70202) (w 0x1bde7418ccf00be 0x25ec4c5840b17ed 0x1f742c48f23018a 0x2e2c4c28b6d0fa2)) (q (w 0x231446588b705e6 0x5c7ac84d9119a 0x123408481248817 0x191c52f85ab178a) (w 0x190c2d58b570a76 0x1bee5b6893e8df3 0x1de451e827d15f1 0x1bec246885d0d1e))))))) (q (q (q (q (q (q (w 0x5c2d5893d11d6 0x19c461f80828df7 0x49424686870d92 0x280c45d86fb0b56) (w 0x50c06d853b14be 0x15d4214842307b2 0x29c37c80dd09f2 0x191c32185ab16ae)) (q (w 0x1bec2808f588107 0x14ec04188bb14be 0x1be427c8a030c8e 0x2f7c5dd40838c86) (w 0x20c2bac2a116ca 0x190c2d586f901ba 0x2d446434083917e 0x201c42484490db6))) (q (q (w 0xd2c3ea89fb14da 0x184c1f184370a42 0x27a47c846db802e 0x1be600b84571012) (w 0x23fc37c83ef0891 0x242436d848d1cca 0x23e4481890b120a 0xfbe08485b10a76)) (q (w 0x1bcc5bd8b2f0ded 0x31dc0d2862e8db7 0x18be34588c0834b 0x251c49f83211281) (w 0xc84205862e8643 0x424339853b1176 0x20c73286511302 0x2edc55846f9814e)))) (q (q (q (w 0x2a0445a8b031c32 0x64459c81db03c6 0x55c40f8c8f1682 0xcd40a9835106aa) (w 0x1bcc37b85c30b8a 0x399432881090df2 0x36c053808307de 0x2db422b895282af)) (q (w 0x22ec190840b0e56 0x5c4c081090ce6 0x2d5c5e2848d0db6 0xfbc732865102ae) (w 0x20c05380db0a76 0xc8651e85f682af 0x22240bb8c6717a1 0x5c488891711ce))) (q (q (w 0x102e238894687df 0xa843f981af05bd 0x1f942808e6e88e3 0x241447f88b50c26) (w 0x17de47c89031216 0x1bda2afc55f1609 0x97468846db8de6 0x5c51c85948df3)) (q (w 0xa5e14b83ee8df7 0x1bdc1f7c981116a 0xfba38aca030a02 0x280c29d87150de6) (w 0x231a1f7c50109f2 0x164c3f48799028e 0x280c45a88c11eb2 0xfbc19a80170a02))))) (q (q (q (q (w 0x55c27c86510bee 0x20c05380db0a76 0x1c1404e4157917e 0x233451a84f0813b) (w 0x27629d8083013a 0x345437b81531d99 0x16ac25386550542 0x29c04188b9013a)) (q (w 0x20e45f815701b6 0x1904041409d8c9a 0x55e73280a681b7 0x38821f7c2f3157d) (w 0xcb419983510c16 0x12343058bc489e3 0x47c0a985230656 0x148e00b853b09e2))) (q (q (w 0x17de4c08af91185 0x3c9c179885712b9 0x21743bc85f7147a 0x5c29d898104fa) (w 0x22dc5c587d10a46 0x5c266898106ca 0x20c32480dd014e 0x36e04e815701b6)) (q (w 0x3a0a0abcbb70481 0x804278860b02a6 0x20c32480a7099a 0x134c5d642018542) (w 0x80406d4365898e 0x13e404ec0dd013a 0x252c0ce88f081b7 0x14ec28082968403)))) (q (q (q (w 0x19044c088b51406 0x20c06d864d013a 0x3d44767894681b7 0x3a0c0a98b40852f) (w 0x36c05385750c16 0x22fc06e8083013a 0x31ca028c0510107 0x2c34347877d01ce)) (q (w 0x14ec5b6848d0ea2 0x136c317409d802e 0x28d4028853b149e 0x26cc1f78792814f) (w 0x244c2e688e71056 0x226c0b6886881b7 0x3c9c06d891689e3 0x6741f740db9236))) (q (q (w 0x26cc49e896d0f26 0x1be2291c2f31d52 0x23ac47688f10b9a 0x17de79989108aeb) (w 0x5c4a28f171281 0x15cc29d864308da 0x20c053856f149e 0x11b645b8651116a)) (q (w 0x276497809d127d 0x272305c97b0c69 0x293c29d8ab9131a 0x182c4bd80170b56) (w 0x29c2b785730a76 0x27645b846d0106 0x15d429d8523118d 0x22d432480db1196)))))) (q (q (q (q (q (w 0x14ec04e86410c9a 0x20c053856f149e 0x230427f8f58813b 0x15bc04e8c3b01b7) (w 0x27651a8083014e 0x2daa053c0171309 0x19a4462446d802e 0x15d60ea8cd48a47)) (q (w 0x123446087110249 0x14ec32885ab0d0e 0x20c04e84f90d4e 0x5ae0b58b4e8c17) (w 0x262231ac0171606 0x1c560c885e91bc6 0x76c05c86351181 0x22d42f289891672))) (q (q (w 0x1c542bd8655030e 0xd4c1ab84230856 0x2b342bb83350dd2 0x1a9c06e853b099a) (w 0x182c041809d09f2 0x15ee51a809d0a02 0xc82305c4f90139 0x5c581816b02e6)) (q (w 0x2d9c0b98a4282d7 0x2c0c475893d033a 0x172c00c816a8643 0x2edc5a783208033) (w 0x26240ed80b91606 0x61c32085750032 0x10ac0c8850109b6 0xcd41a983570846)))) (q (q (q (w 0x182c2668acd0aee 0x14ec3268981116a 0x15ec32486a701ba 0x6600b8083013a) (w 0x27400c8573192d 0x217c74140198106 0x129c5bd8b2f199e 0x17c741409d9b62)) (q (w 0x2c0c37d405f999e 0x61c05c88c1154e 0x76c18484db149e 0x1d640c88c8f03aa) (w 0xcd4373835306ae 0x2452f88b500be 0x20c29d86510de6 0x15dc21584230542))) (q (q (w 0x374028809d06ca 0x17c004416b8032 0x19545bd8d15165e 0x274150816b0b56) (w 0x1e2204ec01901ba 0x3d4253881f0b86 0x1400383cb0966 0x27600c8051013a)) (q (w 0x3a34104897b163d 0x1bdc741805f1a2a 0xa8404e857306b2 0x27600c808301ba) (w 0x39620b5c35715c5 0x153c28b8f151a4a 0x5ac1b282a100a2 0x6406e809d0106))))) (q (q (q (q (w 0x230c68988c680a3 0x8c0578e191606 0x22d459d8b39003a 0x5340a881011d1a) (w 0x193436d8ccf0dee 0x1904028856f06b2 0x6404e80dd02d6 0x642028c0170106)) (q (w 0x17c1a9835708e2 0x2eb425986f30012 0x2f7c170409d8d4e 0x2742d5816b0fe6) (w 0x1a9c6cc82a1175a 0x20c00c805101ba 0x14600b87e08033 0x137a041c78505cd))) (q (q (w 0x5c2cb409d802e 0x53600b859281bb 0x14820a8c0170a49 0x5c2ca4321802e) (w 0x11c600b85908797 0x1392253c01709c5 0x5c27044df802e 0x138e00b852689c3)) (q (w 0x10fa21ec0170879 0x5c21d443f802e 0x110600b84408877 0x2d3a272c01714b5) (w 0x5c5b44517802e 0x149600b8b9e8a43 0x262a293c0171741 0x5c3a84575802e)))) (q (q (q (w 0x164600b885c8af7 0x26d22c9c0171715 0x5c37e4595802e 0x170e00b8b9c8b2f) (w 0x313a305c01718a9 0x5c6d04635802e 0x1bce00b898e8db7 0x34fa37dc0170f91)) (q (w 0x5c60d46fd802e 0x1c5e00b89988e2b 0x2e8a38cc0171959 0x5c6e64725802e) (w 0x1cc600b8da88e5f 0x266a395c0170e55 0x5c4264739802e 0xe2600b83888e83))) (q (q (w 0x2e6a3a8c0171551 0x5c0b74769802e 0x1e0e00b8a9082df 0x2a6a2cdc0170b35) (w 0x5c7614785802e 0x1ea600b896e8f2b 0x1cca2f7c0170bdd 0x5c7c74733802e)) (q (w 0x1f4e00b8a188f93 0x27c23eac017144d 0x5c3a647d9802e 0x1f7e00b8f2c8e9b) (w 0x3b523f0c0171e2d 0x5c78d47e9802e 0x201600b8f7e8fe7 0x412404c0171349)))))))) (q (q (q (q (q (q (q (w 0x5c5494105802e 0x206e00b8b8c9033 0x271a064c0170191 0x5c00f481f802e) (w 0x209e00b8f5e803f 0x3b6a415c0171a1d 0x5c2da4839802e 0x2ccc7058670802f)) (q (w 0x20fe3e584a68b6b 0x13ca124c249116d 0x3a2a425c5091952 0xf8c430484d8056) (w 0x2324281884a909f 0x15646d88be09097 0x214e27c86a70ace 0x212e464884b09e6))) (q (q (w 0x56a42cc1931d11 0x1064332485d80d6 0x11743ee88150796 0x217e0998e808833) (w 0x31625f80c50f39 0x1e2211fc1c3047d 0x347a423c005108e 0x1db477b423f847e)) (q (w 0xcdc1c048618f32 0x7ac38f818905d6 0x9040ca819b03ca 0xdac3cc876d0486) (w 0x16544f4847090cf 0x2c3c0ad486d8e12 0x21ee58780b890f3 0x329a055c0ab02c5)))) (q (q (q (w 0x28bc2c94881884a 0x22760218784912b 0x1dc0ad81170171 0x22b60538e9c914b) (w 0x3923f4c36d0fd1 0x57c26882bf022a 0xcbc196805502c2 0x170a02ac12f000e)) (q (w 0xd340a342bf83da 0x150c12e85169167 0x236e3a18ca68a87 0x3e8a46ec29f1d0d) (w 0x238e17282e10366 0x1b12473c7b30879 0x192c70f48e98d26 0x62c03448eb8896))) (q (q (w 0x11b2034c3a90886 0xc1417043a98932 0x23ce24c84e28887 0x232a47dc70f118d) (w 0x16844ab4907861e 0x24a612188b49247 0x24124a6c0811d75 0x140c52549698512)) (q (w 0x25d623b8b1892df 0x292a4b7c96f13dd 0xc3a4bbc9ef1632 0x316436485b5044e) (w 0x15ac378896f1496 0x13cc4bb863113de 0x17042d544f391f6 0x23ee0538c748b6b))))) (q (q (q (q (w 0x23924b7c63f1189 0x1dd63ba89010faa 0x137a4bbc18f061d 0x29b42cb49798932) (w 0x2606133866492ff 0x17ba1a1c5470685 0x1f2c26f45ef8a8e 0x262e12e88fa930b)) (q (w 0x15ea4c6cb1d0b25 0xbc05b498f980a 0x2c942cb49938122 0x15b62b68f0e932f) (w 0x14167098d510a09 0xd601a80f913c9 0x2e24ccc5410299 0x2cd24cdc07708f6))) (q (q (w 0x267605781e100ee 0x267e0c6818f04ed 0x2e5a4d2c8070b2d 0x26d63098701014e) (w 0x30824e0c2490a49 0x15741c9839119ae 0x35e06b82a88abb 0x2832154c4610795)) (q (w 0x1c72230ce450a16 0xac438e49c7817e 0x273e22b80dc8563 0x228c49685510199) (w 0x36d4107874e819b 0x19f43528691105e 0x1acc6da48a38da6 0x18443ed46b3831e)))) (q (q (q (w 0x71c60a47db8d22 0x14160bf8504925b 0x16524e8c2cd1d11 0x34c42f049d38f72) (w 0x2766017802c8bc3 0xdda4cbc3e3132d 0xdde196868f08ca 0x12da347cad30ce1)) (q (w 0x2786263852b01aa 0x19046d88f4d1089 0x138a14ec29d031e 0x2314464849907c6) (w 0x1b824f1c8bb117e 0x10341f549e5912a 0x115422887a493df 0x3745168ce488a3))) (q (q (w 0x1c0c2a8872a93e3 0x27d627987a893e7 0x27ee1ce883f0b29 0x1d024f2c33d13c9) (w 0x67c2df47418d26 0x13dc027419f8b4e 0x14c46ef8534809f 0x27fe021838889ef)) (q (w 0x280e27980430b25 0x24224d2c9a50c05 0x1da44654a0585e6 0x282627988fa940f) (w 0x281c45b4a138086 0x11cc2858e3a940f 0x39142858b0a942b 0x12a625487a89433)))))) (q (q (q (q (q (w 0x232c46685f90e81 0x232445e84990642 0x1db43e88241117e 0x13cc462857b0b26) (w 0x22da50fc0430a76 0x26f41798193191e 0x1e643b683810486 0x226c462834d0af6)) (q (w 0x10c45a84f31196 0x192c50f850d119a 0x35a450c82531416 0x204722850d09f6) (w 0x22b24dec653116a 0xba4466889b069a 0x94c5058043137a 0x3652456c4f31ad2))) (q (q (w 0x2c4225864f005e 0x13ec4ee842b115a 0x10ae50a84731c8a 0x279436e84c30d41) (w 0x1a860538849067a 0x1992394c7290f85 0x106c62d48ad91ce 0x4d44e28da691cf)) (q (w 0x1ca40a349bd800e 0x27161ac8f2e8e53 0x27762b7817f0b39 0x56250ac0d31dd9) (w 0x2b40554a1f8256 0x251c102891c8157 0x288e5ae88c0815b 0x36dc70c8abd1176)))) (q (q (q (w 0x19342e58021136e 0x74c17285e9118e 0xa7c32988cd1a66 0x74e150829505b6) (w 0xa541508e971a65 0x194432382db144b 0x115c3c241d383a6 0x280c412866a88af)) (q (w 0x230a513c8c90cd7 0x10c27988bd13f6 0x10c5818156945b 0x231c1db886882af) (w 0x244c7d2890c946b 0x24364878919122a 0x3b42487ca671279 0x206c44d46b98d72))) (q (q (w 0x18840218297119a 0xa8414f83fb1a3a 0x3e8c07c81010d72 0x28b445d46b985b6) (w 0x28e632286431233 0x3e8c08080e70d72 0x2bbc30286ea8d73 0x14e2302c5350a6e)) (q (w 0x1b9c25c832f0c1a 0x181630284cd1da2 0x3b44371852d194d 0x1bc476386ee8a5b) (w 0x181419283290a5a 0x30843fd86f08a5b 0x178c2c58a2b064a 0x16be2d785c90c9e))))) (q (q (q (q (w 0xd1447d82fd1145 0x1fa412e8a7f066a 0x231c44d8a650b22 0x16bc46488831186) (w 0x303451c852d09e6 0x9f435e86210d72 0xb74073829f0542 0xa408080f905b6)) (q (w 0x200a1a2cfa30086 0xd14460452d84ba 0x16be3288918868b 0x40407386058ca6) (w 0xd167d18345116a 0x144a306c4f301b9 0x112c203838f0726 0x28b4486860d089a))) (q (q (w 0x16544f4859114fe 0x183235cc4f30086 0x1ae4320864b0aaa 0x10c279859513d2) (w 0x23244f888bc8d73 0x190c3278555117e 0x3e431084f30d72 0x235c0808029068a)) (q (w 0xa8407382db1f46 0x2c621a2c8c104fa 0x2af433146b997ce 0x386a373c8c7119a) (w 0x88c10448038842 0x181445a48a38166 0x2af4536866304ba 0x39c46388cd0b2e)))) (q (q (q (w 0x3e8c02184f30202 0xb6c1508d330b96 0x34bc6934605852a 0x15642b58406921b) (w 0x78412987a893e3 0xcd41ab86c90322 0x2c6420f86f10dd6 0x594697844b13e2)) (q (w 0x7862798655121a 0x3084486c3571b19 0x17942f18191141a 0x15ac4864a2d9d4a) (w 0x7843298918921b 0xa541508605145a 0x40446b82dd01ce 0xb6c1a280290036))) (q (q (w 0x6120f0cfa30086 0x106c59f842117da 0xd643cc8ca7078e 0x1bc42bd83350646) (w 0x2c641c9856b0c56 0x22ea2b5c04309e6 0x18162798b03146a 0x8c61188421194d)) (q (w 0x2202302c0b30c09 0x8c430288818836 0xf1c76c84a88463 0x8c40f181570d72) (w 0x15ec2cb876d14da 0x172c02188b509e6 0x15ac6998a2503b2 0x78432686490c96))))))) (q (q (q (q (q (q (w 0x3e8c46b80f90036 0xa5416d83450542 0x7864bf866682af 0x55e1a281571631) (w 0xd6433882750309 0x349c37886c90322 0x28343188c59121a 0x6162848b1908fa)) (q (w 0x6142f086451231 0x3e4080834502ae 0x39c14a82a11f46 0x31240c4415785b6) (w 0x1a6c0cb8c970732 0x16ec48c88bb0982 0x191433e86810b72 0x20943fb864114ca))) (q (q (w 0x13cc45a8a030b2e 0x230c0c8820f0c8e 0x178446685cb0bd2 0x39c14a827d1a66) (w 0xa84464804305b6 0x1a44653866a830b 0x32bc32186ed00c2 0x62c319835703f6)) (q (w 0x9f44648185061e 0x40a0c2c1570542 0x3a02118cc971936 0x365c4554345825e) (w 0x13cc1b685948733 0x2504205838a88fb 0x1f9a1c5cc1d09e6 0x209c46044a989d2)))) (q (q (q (w 0x231c02184f31176 0x13e431081850983 0xa7c0ab80030206 0x3f407385ae8ad7) (w 0x28922b5c8b50ad6 0x74c328825103b2 0xb6c14a82a11a66 0x55c0ff818505ba)) (q (w 0x16be28683c683a7 0x57c197842d1bf5 0x31e42b7812f0de2 0x5940c281570b5e) (w 0x57c0398230885b 0x16bc001812f1aa2 0x18160b285eb0bc3 0x181451285e30bc1))) (q (q (w 0xa7c150842d1a66 0x5940c28157052a 0x4340ac442d85b6 0x136c70c812f00d6) (w 0x55c0b2842d0c42 0x8c42b98054885b 0x80c65340558006 0x2b343648ea50caa)) (q (w 0xe4c2b0841d0852 0x18ac75286548bc3 0x178437786f10d92 0x17860018231169a) (w 0x2302302c20311b5 0x178246dc8c71a22 0xb7414f82a100aa 0x6142b5823502ae))))) (q (q (q (q (w 0xa5c021862e80ab 0x24660fd82328bc3 0x614216853b0bc1 0x134407245e180aa) (w 0xa7c0b0815f022a 0x179432a4115852a 0x34cc0c2856b046a 0xa8402a829505b6)) (q (w 0x61c5ee8b0292ff 0x22ec46d82531232 0x16409b805314de 0x7ec2e580fd065e) (w 0x6f4537855691b7 0x10c46d88c107f6 0x4520dec2971a66 0x6440de812f00e2))) (q (q (w 0xa7c15085e112fe 0xb6c0c28157052a 0x1c602a842d0ad6 0x184445d8a23118d) (w 0x80c1978061194e 0x15469985cb00e2 0xb6c0ab82950542 0xe1202ac42d030a)) (q (w 0x9744af40719dd6 0xc14f89b6822b 0x15602a81bd82ae 0xd142bc84a90f81) (w 0x329c32a85e5195e 0x8c44db841d0852 0xa5e0018cb10da2 0xd1600188210461)))) (q (q (q (w 0x231a1fdc3f9194d 0x1be446044a98fd2 0x22fa2abc8c71176 0x231c460889b0a86) (w 0xd1419a804309b6 0x1541928323052e 0x55c0c2856b046a 0x150e150829f05b6)) (q (w 0x155e460875f0aad 0x2e432a88810909 0x155c0b28e1900d6 0x172c2f281df03b2) (w 0xd647408d330bd6 0xa5c14a83450a86 0x8d402a8323064a 0xb6c0ab81850ad6))) (q (q (w 0x26da02ac2a1053e 0xa7c0ab80550006 0xa5e3af88c080ab 0x136c70c812f10b9) (w 0x764057434582ca 0x4bc740806b03be 0x150e0b284db1c32 0x38622abcb030f51)) (q (w 0x155a2b5c165015e 0x136a2abc043011e 0x23c2a145798b5e 0xa8469981bd1c32) (w 0x1540ab82db052a 0x15e20dec42d0646 0x6f621681bd06b2 0x10b600181370ea9)))))) (q (q (q (q (q (w 0x9ba2a1c4eb0779 0xfcc2a1844b084a 0xc3278231071e 0x9be14f815700aa) (w 0x150c03284270895 0xc118838f07e6 0x9bc19183250c9e 0x9be14f815700aa)) (q (w 0xcbc45a83350aad 0x9bc02c805b012e 0x6f402a818502ae 0x205437341bd89e6) (w 0x23c137cb03014e 0x34cc2e584f302ae 0x10c45a829505b6 0x74c02a864b0542))) (q (q (w 0x23622a1c185037a 0xc4db823108d6 0x1bc081455781fa 0x77c13780030aae) (w 0x55c14f8a2503b2 0xb6c69985cb09e6 0xa8402188b5052a 0x6f40e980550c96)) (q (w 0x1543278543030a 0x55e12988fa80ab 0xf6001806d0079 0x1b618585e91a65) (w 0x1b41728cb91d59 0xa5415081910616 0x395c004406d80aa 0x1463848050830b)))) (q (q (q (w 0x12e20dec2990885 0x6bc64741d38996 0x26cc46341d98616 0x116c21f41df8f32) (w 0xb6e1e285dc84df 0x110e0e78a950321 0x193c7198f6b1311 0x155e2ac813a8a87)) (q (w 0x2cea02ac05505c9 0x3dca015c02b0052 0x88472b45798046 0x88422145dd91ba) (w 0x17bc46642219682 0xe0c3c888bf1136 0x2f045b2444389e6 0x1c46e80d10bba))) (q (q (w 0xb9c1108cce8bbb 0x3e2a110c2a105c2 0x8842328a9f0b8a 0xa8400285dd05ce) (w 0x178665285aa8bbb 0x179615082e70b8a 0x17a658183c71425 0x6441ab86cd0d19)) (q (w 0xb840e78689058a 0x17a22f7c2a105ce 0x112c34689a7061a 0x2784099852f0de2) (w 0x2d945b882e91ba6 0x17a62bc802b0542 0x25ec37885731e01 0x12bc36683151c42))))) (q (q (q (q (w 0x2b8c6e186550bd2 0x6dc0c885ef1d06 0xb9c0e782210bba 0xb8434482c516ca) (w 0x3e2a0e7c8b50542 0x179472e81cf1d36 0x1bf446041cf9c12 0x4fc58188cd1136)) (q (w 0x3c04297844b134e 0xa845b8802b0af2 0x110a2f2c5ab16ca 0xf1c2f28009026e) (w 0x2ea472d82e9061a 0x192c32788b50b56 0x177402188bb0ca6 0x3b2c08f818b066a))) (q (q (w 0x63c1ab82a106aa 0x2cc43ac81ba8887 0x17a60c682c71d82 0x374a2f7c5dd0011) (w 0x17742f781370bc2 0x4fc46045ef8542 0x331430786550896 0x366427686e5003e)) (q (w 0x17b42f08b650d12 0x4bc030805906ce 0x17a472e844309e6 0x73c2f783270542) (w 0x23022f0c5dd0012 0x64c647830b003e 0x4fc581817306ea 0x40c276844b134e)))) (q (q (q (w 0x158c118410389e6 0x374c2168b2f1696 0x2dc40c8810301fa 0x22d432a8b650d12) (w 0x18c5c281ff0b56 0x2d040f1800900b6 0xcd42ee80430bc2 0x17a472e81cf0886)) (q (w 0x24aa081ce9b0542 0x77c50d87cd09c2 0x4cc0c883c70616 0x1a246e9848d0d22) (w 0x193c2d5886316ca 0x10c45a88bb0c96 0xba400185dd0542 0x4041618e091d1a))) (q (q (w 0x110c0818e8d01f2 0x73c0738e5d066a 0x2dc41bb86f08207 0x21145e08e210c0e) (w 0xa840c6818b0616 0x37ba0b9ce8300be 0x8c658f83151782 0x17942d581331ba5)) (q (w 0x4042ee82a10c9e 0x2b8c1128db31176 0x5cc11883070322 0x3e40808e09116a) (w 0x17c74181851d1a 0x39740e78103199e 0x15ea081c0430542 0x3e94462417383be))))))))) (q (q (q (q (q (q (q (q (w 0x73c72a83c6839f 0x77c45e88c31192 0x10c2bd859114fe 0x123429c423189e6) (w 0x1ccc49a868107b6 0x254c4a58fa50b42 0x164447d8a7f04ba 0x192c322827d09e6)) (q (w 0xc5646481e30c9e 0x13cc18a898b124d 0x13541e343158c8a 0xcbc111831502ca) (w 0x9f40c780430462 0xc34327864b0c8a 0x8c6081829f05d2 0x29ea18ac56119b5))) (q (q (w 0x37ec31e8377831e 0x110e1f8844a885b 0x21da02ac05505bd 0x97412d89530d1e) (w 0x6b4185805489ab 0x133c04c8f9a89db 0xbc0c340999f3e 0x6122f0c0b50166)) (q (w 0x171c2d5418580be 0x3d4a2e3c851095e 0x341c26d45e584ba 0x43e0878f9e8bd3) (w 0xa722f6c6a70d0d 0xe4c5d3429d8c8e 0x41638181048bdf 0x1f8a303c5611a11)))) (q (q (q (w 0x1c140ba468f800a 0x51e387814682eb 0xaa2372c3731355 0x1c0c4cc42a98e1a) (w 0x15b60c0856c8df3 0x32237ec70d139d 0x10a43fd40c98e12 0x1d660028b268eab)) (q (w 0x22ca3c8c38f12f5 0x1bfc47447c18e1e 0x106638684188f9b 0x10aa3ddc0070f75) (w 0xda4409442b8306 0x1fee1b688de8fc7 0x1f7a01ec18b0079 0x1c0421b47df86d2))) (q (q (w 0x157e380855e886f 0x1ca2409c36913c9 0x10b431c47298e22 0x18e6381881a885b) (w 0x20e2381c70f184d 0xdb41ba470f8e0e 0x496021812486eb 0x3b9a40dc17d1149)) (q (w 0x13cc038483986da 0x218e1b68f0280e3 0x1812388c7111055 0x94c26a460598f2) (w 0xfbe38583ee89ab 0x5a415c36d10c1 0x13cc1c240178e16 0x32635e80c88e17))))) (q (q (q (q (w 0xe9a383c7071009 0x1bfc3a043a786e6 0x1c1638288128dff 0x13a386c70d104d) (w 0x3fc423404f89f2 0x1d061d5839481ff 0x22da26bc13709ad 0x954496480585e6)) (q (w 0xd061a0877e9027 0x31423bfc121114d 0x3e7c63f8477098a 0x230c3b08a6088ef) (w 0x209e45e88cb118e 0x138c190811f17d1 0x211e38788c28643 0x2332430c1a91169))) (q (q (w 0x37f45df48818afa 0x100620d8400914b 0x56c0a080590079 0xe5464d848709a2) (w 0x11ec587822d044e 0xf60b28e190c8a 0x3741c2825b10e5 0x1e1c3c089e90f1e)) (q (w 0x24fc4f68932890f 0x1e1e3da895910ee 0x23f412d85410a2d 0x1e1c47f890b10de) (w 0x38a443b4487890e 0xe14464825b10ea 0x29c2cb878f0fee 0x2cc0218167116a)))) (q (q (q (w 0x64c3f581bb11ae 0x38cc02a83550a1a 0x89c19a818f09e6 0x2720b3c18b045a) (w 0x1e1e3e585178ec2 0x123445e84f30b2a 0x234427c86c90d0e 0x190c0c581671996)) (q (w 0x36c432286410b96 0x166c45c41678cda 0x13cc66588b5118a 0x62c5d4827d066a) (w 0x21d2459c6410c86 0x3802135c4f304d6 0x2edc13585970fee 0x2cc39e8043116a))) (q (q (w 0x64c3f581bb11ae 0x22cc719805506aa 0x1904322866d02ce 0xcd40c784f30b96) (w 0x190c0c5822d044e 0x14c401e848682cf 0xcd42798b0f15a6 0xd8c4d083cf089a)) (q (w 0xa8c267867104fa 0x22d411782270c82 0x23445d486d10d0a 0x63c0b38d331996) (w 0x19c44ba818b0c86 0xf6117822702ce 0x150c6d8801917c1 0x2ee45a285e71456)))))) (q (q (q (q (q (w 0xd5c71986a71312 0x190c0c5818f007a 0x53201ec647045e 0x6420b3c8c1149e) (w 0x14c0b141bb92c2 0x57209ec141027a 0xbdc2ba426b9e76 0x6961ac81a486c7)) (q (w 0x2ec2336c4ed0321 0x1640a048b3839a 0x236602e840891a3 0x257c0568dff1275) (w 0x57c26d40ad923a 0x201446548db82ca 0x237e50288e491bb 0x23a64618e751195))) (q (q (w 0x218a48cc59112e6 0x8bc5dc492b8f32 0xbcc0ba493b9c96 0x17f4694843c92c3) (w 0xee01d88c692eb 0x1c0a4bfc0f71e21 0x10c46e88cb0b9a 0x26ae13387a89333)) (q (w 0x1554463825d1331 0x3624ccc8c11186 0x4f40ae40d981ee 0x273e1ce809c827b) (w 0x14e24f0ca1511d5 0x20ea4f2c5371b0a 0xe5c2de49ed87fa 0x674040865f0896)))) (q (q (q (w 0x197e22683a70dca 0x1382502cf5b122d 0x2c043d44a1b891a 0x3742298c2a9447) (w 0x8440fa4a25829a 0x7d618e831b0096 0x84644183011195 0x3a0a51cc2e91cb2)) (q (w 0x3e2a51fc05f0412 0xd641e34a439d1a 0x276e09989da9497 0x1bc43238be70c79) (w 0x193431083c70ade 0x2540924a4f9496 0x22fc05b88bd0932 0x15942b98b0f12f6))) (q (q (w 0x6946b588c90a76 0x696326800501be 0x1a4417483111231 0x231c6da8af5133a) (w 0x2446df81ab1326 0x69400486470ca2 0x136c1ac8c770c9a 0xdc614804309e6)) (q (w 0x5940c58a4f08c2 0x33ac6448818834b 0x1e3c58283810a9a 0x29c34f869d145e) (w 0x10c46289b51406 0x191c32688c709e6 0x233417483111196 0x22f44fd8e068357))))) (q (q (q (q (w 0x6ac788897f01ce 0x230427980370086 0x25604a88bb09b6 0x109c0d5c3cf0909) (w 0x254188c0b7015e 0xc4204ac165006e 0x191c32980951b72 0x30a401b81a5066a)) (q (w 0x934197409582ca 0x936460809107ae 0x109c32386530355 0x25412680b7015e) (w 0x2560b28c29006e 0x14ec44d889500f9 0x39146b488c7118a 0x233402186470c9a))) (q (q (w 0x25604a84f3034a 0x15b41788b151381 0x1fc13e80cb116e 0x1c4418043065a) (w 0x141e3812b09e6 0x93c23c80b68197 0x16443bc82d50492 0x6a40e888b705e2)) (q (w 0xd4461480430326 0x69644184f31a92 0x299404689bf0d11 0x78c2248dbf04a2) (w 0x26d44cb8aed0d22 0x22fc46280430b26 0x231c55e88bb1186 0x191c329865113b6)))) (q (q (q (w 0x321c2ff41a9953e 0x22f412489fa8357 0x9364cb88be83a3 0x30a432681a50351) (w 0x13cc1e383511a92 0xcd452588cd0c42 0x1c1c46341a582ca 0x22dc24182f70353)) (q (w 0x59400e81b3016e 0x22ea127c0910086 0x78c4ed8abd049a 0x93c12886470ca6) (w 0x24435c88cb0212 0x10c0b280cb0012 0x31dc46188c51106 0x232a065c8cd034a))) (q (q (w 0x32c310424d8e0e 0x232c18085748197 0x15bc60786b90d22 0x10c06584f30c42) (w 0x230a065c6511106 0xbc432886b9049a 0x220c0218295116e 0x30a43108271118e)) (q (w 0x91c195424d8196 0x19340d280cb049a 0x225458240cb878e 0x391446388c50a76) (w 0xd3402186470c9a 0x226c2798461119a 0x2520d2c0cb09b6 0x167204ac0cb031a))))))) (q (q (q (q (q (q (w 0x2302123c50b1616 0x14343c28b050b1e 0xb4c46e837f06f6 0x28bc3bc811d01ce) (w 0x242c98591005e 0xa5414d82bb116e 0x13cc021816504fa 0x265c704424d81c2)) (q (w 0x4cc45f88c50086 0x934195832d03c6 0x233427988c7157a 0x352463b864d118a) (w 0x191c06581a5012a 0x191c6058bdc849b 0x7e403a82331052 0x31dc1268c290322))) (q (q (w 0x2546a4864d02ca 0x37c50f424d834a 0x3e446e8574849f 0x10c164811d0d22) (w 0x27e401788cb09e6 0x38416082c50ff2 0x63c6da864d0d66 0xaee6a486470c9a)) (q (w 0x244162c02f0925 0x64441480090593 0x93463b82bb1852 0x32c04a81a51a92) (w 0x10c0e8409582ca 0x15bc5a18b128197 0x7465f38b14834b 0x280a084c84b0211)))) (q (q (q (w 0x231c03e824d945e 0x226c50688cd0a76 0xaee6dd86431aa2 0x14ec021834d0711) (w 0x232c6a8889b119a 0x15f2188c8c9141a 0x13cc29d80430d22 0x23346a8889b069a)) (q (w 0x2b7445e4389941a 0x2c2c45f804309f2 0xc4446482bb1186 0x38f445a444989e6) (w 0xf1c42487e9160a 0x1124463850d014e 0x14ec02184f3069a 0x354444d8a0d119a))) (q (q (w 0x16ac5f043118622 0xc4458583930c82 0x112658c82bb09f2 0x10c348834d0af9) (w 0x226c466853b0892 0x19cc50681091aa2 0x36c472144498622 0xc4458586450032)) (q (w 0x120e1a188b888f3 0x11e426986bb053a 0x2c2c45f81090892 0x354444d8a0d119a) (w 0xc2084c3110ce6 0x29842df88cb0b3e 0x305a018c2cb033a 0x22dc2418bad06ca))))) (q (q (q (q (w 0x2c2c45f82350062 0xaec4618d511136 0x231c38085970fee 0x4240218a0d119a) (w 0x197a018c3110712 0x1734197871503c6 0x11b446588b5023e 0x22dc00c84f90ca6)) (q (w 0xcd45f0848d1646 0x2c145ab868716f6 0x230c29d88c50b56 0x1db405388490576) (w 0x10c2cb87f70af6 0x22fc1a188b90712 0x1c046a8889b1616 0x42450688cd118e))) (q (q (w 0x1d8401841098622 0x193400c88b5117a 0xaec58581090c96 0x191c01d40318622) (w 0x21a46c08c9f116a 0x5942a3889b0302 0x42602180a70f1e 0xaee46485ab1dad)) (q (w 0x13c42b78461078d 0x13c21a1c56f0623 0x38ac4ab43658ade 0x19942e685d10b9e) (w 0x36cc46443898cce 0x11e627985968893 0x226a241ce2f0fee 0xf8c21e44858676)))) (q (q (q (w 0xe742d08bae8a9b 0x15f619d88a08adb 0x24c449c839d175d 0x1aee0f6874c8cbf) (w 0x22fc464876112f1 0x197c4ea89328e03 0x188a32fc91f126e 0x188e46388cb0ec2)) (q (w 0x2c6238ac45b1301 0x3e944a54829921a 0x249c4ad893512a6 0x225612e86649097) (w 0x2bec0c7882915b5 0x28546ca88ea9143 0xd5c197832b1e02 0x15bc2ac864f044a))) (q (q (w 0x13ac4f049199142 0x12ec4868919161a 0x35bc197832b0ace 0x15bc2ac822506ae) (w 0x22842b3813f1142 0x13ac58c88d289d7 0x13ae1ab890d031e 0x18b40fe86050805)) (q (w 0x22842ac8357121a 0x63c41488d28807 0x35bc09d460586ae 0xea44924829865e) (w 0x1fd432f858912aa 0x38e450185910fa2 0x94473382dd1a5a 0x14ec2798655118e)))))) (q (q (q (q (q (w 0xcbc02c811f0656 0x35bc25d88290086 0x1b8c11582250ace 0x156420184eb0c0a) (w 0x22ec1ab88a10ade 0x30b44c642dd89d6 0xd5c02184990752 0x228434884f30a76)) (q (w 0x10c1d44567917a 0x275c197811f117a 0x13cc29d83570ace 0x234a1d4c8c91142) (w 0x8940db83ad145a 0xcbc65787bb0012 0x100c1ab818b031e 0x228450682dd0ca2))) (q (q (w 0xeb408f89e2875b 0x247c46a847d0fae 0xb7432885590752 0x2c5445084eb0806) (w 0x2c6435a42dd921a 0xb761ab890d05ba 0x894378856f0aad 0x3a0c02f8ccf0bba)) (q (w 0x9e2112c35705ba 0x310a114c2290162 0x11844a242dd861a 0x5b40b8889710fa) (w 0xcec3a6416d82d2 0x146d143a98242 0x353c74f871a875b 0xe9a201c2eb05de)))) (q (q (q (w 0x2bf22abc1eb010e 0x105c2fe456781de 0x70c2dd440d881a 0x167470c46058396) (w 0x16a4232465f82ca 0x1eee2b88ea08b53 0x1f4c3c782cd0f4d 0xcf40f680a70b36)) (q (w 0x392c6cc835e9053 0x2402450ceb71276 0x1b9246ac9030b42 0x1ee4220491983da) (w 0x17ec3fa878a923f 0x274c22083a70b22 0x19142024925873a 0x1bac57d841f0c7a))) (q (q (w 0x24c62578c2e924f 0x394402583a10f39 0x10341e0849f092a 0x2db42d085890882) (w 0x201c3db83e30a9a 0xf062ca87d70b2e 0x3b4224fc5cd1e8d 0x15363538c9b1632)) (q (w 0x21b22c4c30d1865 0x2abc225479d8a82 0x2542499c44d0cb2 0x24d630087330c26) (w 0x104410e87af07d5 0x8fc1a488a88f5f 0x70c3d785ff0b42 0x1db412087d30092))))) (q (q (q (q (w 0x10c2cb88070af6 0x104c05441c3856a 0x7244f783eb10ea 0x1c8455187b10c0a) (w 0xcac13e8681093a 0x70c0f185fb03de 0x164c41285970fee 0x1ea419a88fb056a)) (q (w 0x2a627888c90086 0x2a8c195849d19fd 0x1684399860503c6 0x164c41285970fee) (w 0x23ec15a88c30387 0x22f446487a9066a 0x4cc45e84f10152 0x2322054c0430a32))) (q (q (w 0x83c45e823f0386 0xcd419781e30412 0xb2c47d87a9056a 0x13cc2bd876d116a) (w 0x14d40e98d708393 0x59470c84f10ab6 0x27941ed83f10392 0x2c27982cb0152)) (q (w 0x22d4327847d0e6a 0x10c408180430ca6 0x231432988b51bd6 0x11ac5eb40a98c96) (w 0x28ac4d384cf08ea 0x1bca0e4c46f0c96 0x74e02184f3089a 0x102c4a088951af1)))) (q (q (q (w 0x131468e420989e6 0x8244d381d309b6 0x10c27980a7102a 0xd26226847508e6) (w 0x14ec64984db0e55 0x20540e482090692 0x11d42378473014e 0x192c2798043089a)) (q (w 0x30fc3e788c68393 0x165c14a83db100e 0x233454e89e5016e 0xbc04a88c514ca) (w 0x122c7ac88c30266 0x46a104c16509e6 0x46e4a0893f121e 0x46a1a4c55b0b65))) (q (q (w 0x78c403885f04ea 0xbc39980b70b2e 0xd24310893f127a 0x10c09989e507b6) (w 0x192c327809309e6 0x10c408188c902ca 0x3364017806687d7 0x8241f584db078e)) (q (w 0x193c049804302ca 0x72421881030c96 0xba449542098152 0x1914172857b116a) (w 0xcc4e6801b0ca6 0xfae2798043005e 0xe242fe86590b71 0x205449a81e70b42)))))))) (q (q (q (q (q (q (w 0x165c40387f7014e 0x12f446188c51192 0x9741ed84f30a2a 0x104e4d488a28817) (w 0x38a2237cb1105c9 0x3a3c10783891266 0xe5c25e802d0326 0x29c40a840b0a2a)) (q (w 0x9742cb88070fee 0x231446485a108de 0x193c02184f31186 0xad458c84310206) (w 0x24c46382e90fd2 0x15ec3cc886307d6 0x19aa1c4c04309e6 0xb7c13e88c9154a))) (q (q (w 0x40c327802700aa 0x1f3c71f40278862 0x231446485a11c52 0x9f475685851186) (w 0xeac016819305c2 0x9c237838907b6 0x60c45a886305d2 0x1e6404983eb00ce)) (q (w 0x165c40387f70af6 0x10c3278593104a 0x194c218810309e6 0x9c0998348804f) (w 0x40c3258cd90c8a 0x82405481c90862 0x26a436780b4804f 0x16143f48335065e)))) (q (q (q (w 0x194c45a8a9d04fa 0x193c2c988250126 0x10c408184f30086 0x1d44d480b48693) (w 0x194c54e806d1d02 0xd26049834909da 0x8c401989cd00a9 0x1b474083550826)) (q (w 0x13b432988b5153a 0xb92118c0930862 0x104c01989cd0036 0x1fa41748335065e) (w 0x2a7413e85851366 0x1e640498653116a 0x193c2c988250af6 0x1fa2019c4f30086))) (q (q (w 0xe2645a84131702 0xd240be82310065 0x4cc32284310206 0x82405481c90c96) (w 0x25441a688a88067 0x260c6d68dc88463 0x3340e1895712b2 0x212441b88150236)) (q (w 0x3362cb8807014e 0x250c4b1855100f9 0x11ba03ec955115e 0x8c2014c44b0052) (w 0x2132066c2b5019a 0x2b6c493411b85d2 0xa54033818713e2 0xb9416f80f90036))))) (q (q (q (q (w 0x13ac0dd401b8006 0x6ee218810313e2 0x1d0a0e1cadb17ad 0x104c14a81c31922) (w 0x6c0d6801d1752 0x193c21881030006 0x1914329802907e2 0x143c0c3401b8126)) (q (w 0x15740dd8067072a 0x13b402a8ba9003a 0x10c40818c0d0036 0x194c1f8864f0c96) (w 0x72417480290c8a 0xc00280a90126 0x1f419280cc8037 0x9f42c283890fd2))) (q (q (w 0x3e401682e11d5a 0xcc1f58067030e 0x209400d8209004e 0x29c2c988b51092) (w 0xfc408d86530c8a 0x10c174802907b6 0x40c325800b09e6 0x24c0e4864f0862)) (q (w 0x6e00180050152 0x15ec3cc88631af1 0x10c10480330c8a 0x14001801b09e6) (w 0x194c0ef88b4804f 0x13cc2bd801b09b6 0x37ec4e2401b8086 0xc54325801b1a86)))) (q (q (q (w 0x19142188103004e 0x3104322863c8037 0x6c2ac82251632 0x40c01383150c96) (w 0x2a94474401b8862 0xce6978e94804f 0x134409f406782ca 0xd94112865f00f6)) (q (w 0x231c2788067004e 0x232470c8381066a 0x23ec3cc883702ca 0x10c581857b014e) (w 0x193c218810309e6 0x11ba03dcd7905d2 0x22fa010c0290042 0x22f4014c8c3039e))) (q (q (w 0x10c2c9882500fb 0x232400d864f09e6 0x2f4a054c4310206 0x192c03d80a904fa) (w 0x4e4434407b8c8a 0x25145f889408153 0x46e2188102819b 0x251444683010199)) (q (w 0x8642618fb6819b 0x2fcc47d86c512b6 0x1e6418086c7102e 0x105405388370af6) (w 0x13cc46586f30d16 0x117c3b141398086 0x14f43f48dc90e22 0x4e444588971126)))))) (q (q (q (q (q (w 0x334379868b082a 0x13cc02180a7102a 0x1c42066c6210036 0x252c49e888f0602) (w 0x10c31080cd129e 0x105c34a8462819b 0x1c3c6e489830736 0x6a209cc58704ba)) (q (w 0x4e444941878602 0x230c46581871116 0x3342c688bd1192 0x29c3e58815106e) (w 0x1ec05084f308fa 0x46c2188043116a 0x2da066c6450036 0x46e23981830856))) (q (q (w 0xb467d84d10e81 0x8a413b81cd006a 0xbc08d80f9016e 0x22cc13b411b8126) (w 0x4e6066864501f2 0x8409c821f1ce5 0xe1c3d482e9066a 0x6c2bd879904a6)) (q (w 0x5f40b2804309e6 0x33403d86450236 0x200c6ac80208273 0x8b4111832e8307) (w 0x3c0409c80b30306 0x191400d811b02fa 0x33403d8093005e 0x232c12e8846819b)))) (q (q (q (w 0x334226811b918e 0x193c02188b50c8a 0x11ac64d40cd8ca6 0xbc049864b0826) (w 0x3e4186800311c6 0x4ec0be8efc8273 0xd5c358832f134e 0x6443228ead177e)) (q (w 0x15417082950272 0x3e4017830d1d1a 0x6c00180050766 0x334276807b0126) (w 0x23ac20f86f08273 0x269c2258389080e 0xd5c358884b0c42 0x3ab45df882509d6))) (q (q (w 0x10c32586450b26 0x1ec049800309e6 0x3a3400d884d0272 0x9f402a8e8f003a) (w 0x6e06684ed1752 0x4ee31086b9078d 0x1914279804302e5 0x4ec45a801b05d2)) (q (w 0x193c03d80cd0272 0xdc44a3401b8ca6 0xdc4466407b91fe 0x23f43d5890a819b) (w 0x178203dc07b019a 0x94c58180931036 0x4ee7bc85c28273 0x121a0c1cb0100f5))))) (q (q (q (w 0x10942988233066a 0x386413c8423084e 0x11141e789a7072a 0x10c45a84f3089a) (w 0xc325820d0c8a 0x6c0218182830f 0x389409c807a8307 0x6c0c188e702fa)) (q (w 0xfc420e8043116a 0x2c470c407b8842 0x8c210807b02ca 0x1aa40c38021003a) (w 0xb042a181911b8a 0x6dc3228bbf1bfa 0x6b407c82e104fa 0xc34329801b0b12))) (w 0x7b9936 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(9,10847144907794660253719),(11,9335043359739669315616),(12,1094496220117393614),(13,963884132261617799),(15,74962256289190918019350625),(16,7674777890849063100551),(19,931007081019862647212843343928),(20,111834272426527463511351346),(21,1094484123408851079),(24,15101305032),(25,1121520016166224029),(26,6752269527285920596103),(29,16107307057),(30,9187564020133751349421),(31,11437526317883374059567),(33,63),(39,1139539913442287831),(40,4464634536726974890016),(42,1121499123901980838),(47,1094478076094898315),(51,1121520016166199329),(52,5111635216467800335646038409986182),(54,9298280512273448853676),(55,75262126214058377735159947),(56,792357796324418876072712863776),(61,75263897376239819997520007),(62,111834272426527470155358258),(63,6936818045460759527558),(65,7932924208295196278922),(69,2877773149089082458118),(74,102816082436129),(76,76473598085216232627986592),(77,1859630),(78,188022327492678),(83,27717009470),(84,10201727009),(85,66498631664601462463430801),(86,6774948801943641015287354764525582),(98,28110587807869520008265734),(100,1035928528602734689),(101,7896026202251344011343),(102,138542424916000),(107,1089987120515678387),(108,64987511238522682488291475),(109,123159732363297),(110,1585337444088807456),(127,8486470661088258408595),(129,133603213631566),(130,1585335794820972573),(132,68008017781444103574872123),(135,9335065931623674618007),(138,1135039055814598703),(140,1116992771736436768),(141,9150666050919712931887),(145,8080597252170094690443),(146,8634058124473125273682),(147,2139948428184489377798),(157,5111746632278380041845279126052890),(158,544759510679549847462585991314),(159,123709286916303),(162,68725987041312),(163,1441214007192444960),(164,8929210537655454359691),(166,1585337444088905760),(168,1558296054712582170),(170,62871116281940435107168392),(171,797207506949963808),(179,1585403423309398048),(181,9335147005211651268781),(182,1139547053219913757),(183,544988886594994208),(185,8855013650221507141664),(186,1441220604195176480),(194,8965964399369407094918),(196,222104838832168),(204,13208413748962376736809),(207,886472062269703258505560317959),(209,120410617364555),(210,9335156006914488533149),(211,129205167022126),(213,60150102410084754279964678472482504744),(220,120410819149978),(222,1094475326912929942),(232,123709487816849),(233,14026547232),(235,594274089419844137426158207116),(236,9187573050422951600297),(238,8929206034605582499975),(240,4722875446807511941168),(248,13355924648406880313355),(249,1089990971020664967),(250,6368939076971017257972522568499240),(256,8855473083357954695207),(258,12322934001327489499150),(264,16644243513),(266,14020660469653528346684),(272,1094477526070411414),(274,1139534413333717165),(287,50180425800181940729301195231133532202),(291,1013430326641557657),(292,117659959230487),(294,381),(295,56826413324833400894414988),(303,896306371543924372040243961903),(305,11806492698165737947153),(309,623988277582909994478114914452),(311,12322933991431280402446),(317,120410617741466),(328,36272091640008663909163026),(331,138553499271261),(334,133606837543093),(339,950361788171845811),(340,12987016787981905428497),(341,62871558931738411075223692),(344,34456636623030742931537938),(349,626472924144785604036578148466),(351,4722848400468722704410),(354,435807185773817442327222927495),(356,435807790716356108556700885127),(359,1378133375638200343),(365,36271648864106050285371436),(366,1121523313090437255),(385,36269877760486248263516184),(391,139104932995244),(392,1139534415615197217),(397,1414163272303001642),(398,1414163272303001626),(399,12766200854575686836250),(400,856711332602670283501880361034),(416,114852675792886373519155245),(417,139103322218529),(418,8265132239754171080737),(423,37478951172067865624117276),(433,4722911482200392654873),(439,11585118260682304167978),(440,68723436552224),(442,38687840053155602192711712),(443,9335142475223409205418),(453,500937519657846371587328445181204653269039),(454,216059672625224),(460,916146356987535491015058538524),(463,12619077196526933065735),(467,4722830383870988599310),(468,576510784042254365),(470,8966153565948462940307),(471,1103514961828012178),(475,111225898279992691517685777),(480,2596433187819015570080188353462286),(483,10470228001),(485,12987084341976316379168),(489,9150512881256066572303),(491,842258351462817825),(492,1121529913046163637),(494,27506272503543844001349638),(498,8634067138824709456076),(502,1139544861915750605),(503,127248408177052279909048358),(509,8929287110393857392779),(512,1053962173599563979),(513,960732746672498006682182737958),(518,1630361895557537869),(524,15200626076826045120544),(533,1013423727491358865),(534,73148867591322213893497014),(538,963221926042033300959301853199),(539,309519165923766794971811274812),(541,1504246261309063238),(542,1504246261309063182),(543,1504246261309030414),(544,1504245711217672206),(545,8080610766820489085070),(547,136904298963163),(548,1139547610761625714),(552,1837530776011939919),(555,37783101309056311812931632),(560,139103321661585),(562,133605830647955),(563,1139544861982433421),(564,38687655585709916623675414),(566,4722780864068645797914),(568,1585337444088905808),(571,76473450434699700439990432),(572,3473470),(574,3506223),(575,123709286916241),(577,31435871731116145161723951),(578,10469482555),(585,53199119357155448965939336),(591,886401642377635721902182293551),(592,34458149440711615975153682),(593,6937411062853300212681509058510927),(595,188022327394326),(596,131945422250016),(608,131956429406240),(612,792356585258758943290813710368),(618,71335257478441286274261039),(619,986391134678147211),(621,15033663521),(623,1540278906820018198),(624,188022327492630),(625,1558295504352788506),(626,562984041503260701),(630,1121499123834757255),(632,10470162465),(633,129),(635,8117553796211801292946),(642,132506251927705),(651,1540357530223042642),(655,104580717400719211002290235),(656,563016481592819768),(657,128657490829387),(658,4722645736836559159318),(659,38690090731581227435180057),(660,9335174031210683580598),(662,13577366650333239574575),(673,5132066186432210919250982914605224),(677,1837521980522823709),(678,76473745663670222505738424),(679,1008927827197239452),(682,131955220553809),(683,38689426612764127604891659),(687,37783101309053561758670880),(691,93694961032858202682998803),(693,8264934056631018258465),(694,886401642377635721902182555727),(698,576527280542040120),(700,1094477526070321287),(701,28992077886),(702,927827290380279867),(704,4612208489316584243260),(705,100949106403997718168330257),(707,1540294300586926150),(709,599233709255209296722970951818),(712,28186771518),(713,27918336062),(714,28723642430),(715,28455206974),(716,986403230916870298),(717,4722848401019082522671),(721,61479310120983581885907971940762877992),(724,1094503917570711699),(727,136904298430497),(730,15705383139),(737,576493191252230170),(739,73450877604221746274427030),(745,96718788444594050402025519),(750,133603213631635),(754,8855491099951259574315),(756,9335061428024181473313),(758,1139547611231699154),(759,9335147007963584798933),(763,1008919576698273825),(770,1612345298024603689),(771,9335169527061702992077),(772,130305953980587),(773,103375628089504463476916294),(774,193520556703776),(783,37783101318056363772248104),(784,15033630753),(785,108208011521560239305146455),(791,1008876691449692192),(794,1504253408134668358),(796,563003283896270877),(799,11142315338119512449038),(815,120960238878753),(820,119853948723275),(822,9187320822455069933703),(826,626471413208890011438665793692),(837,576514084791894048),(838,76171477315281164759916679),(839,8486488680436113793171),(844,626472622208523650349258932396),(848,7545373322991838050063338965524532),(850,921139219441970303187357696050),(855,7281701998144403223534373467258928),(857,9335174029561348718773),(858,9335169527061702738093),(860,136904298438801),(861,4722848401019082498074),(869,76473745654669618575777965),(871,8633859946850014077069),(877,27717009467),(882,11142297321521979711530),(883,111230473644551595707138096),(889,576514083986587680),(891,8965964399369407144070),(892,1585335794821455904),(893,68723436568618),(894,1585329197751590944),(895,4612231017211466842174),(896,103372086837130244748140566),(897,34155991687202664580775968),(898,68726725247035),(899,544997684231520312),(901,1441185969645944864),(902,508960089508921376),(903,4464621029225822404656),(905,213856219643910),(906,13577380161132188786705),(907,38689869460746876463071270),(908,4722888963654916128830),(909,213308745809960),(910,34456525915544702910005266),(911,222652312666118),(912,224851335921670),(913,224853617901608),(914,53332488470553),(915,1094495120404332698),(916,34156139337725794039750688),(917,4722803382616404246560),(918,3547451),(919,53330005327897),(920,576493191117930525),(923,1139531116342476954),(924,544999334170386494),(926,123155772473377),(927,155582103371782),(929,8154375214670621786268),(932,3350817),(933,216057524879400),(934,576493741612023834),(935,220455571390504),(936,576493741612089370),(937,3187043),(938,1090001416650145997),(939,162181455118376),(940,8486344547653704138899),(941,8486484144393913065499),(942,164380478373928),(943,138553095626845),(944,126457662332999),(948,66524144861216),(949,8966135548799832473746),(950,3547439),(951,3186995),(952,213310893555784),(953,168776242905094),(954,6125867125761287662362824324538382),(955,37783101309053563100954672),(956,3449143),(958,3547447),(959,8264843959346414444571),(960,3383611),(961,233104854622267),(962,4612194984014522073136),(963,1932170697804275794),(964,8486470663288824971398),(965,108202661326189092844003375),(966,136355885244595),(968,14430052505),(970,563012079788089376),(972,3547457),(973,116010826260627),(974,4612231007314721243198),(975,218258695880776),(976,3318099),(977,222656742391880),(978,224306009833544),(979,1441220604195176496),(982,215418191484335433024773701642),(985,3023183),(986,11585037196439035723823),(987,3481935),(988,3514703),(989,1139544310683238557),(990,27506272503542194532073478),(991,186372858675272),(992,11806479219253095694365),(993,13577312604388260962351),(994,3383639),(995,3449175),(996,563003285909782560),(997,3514711),(998,1693422187489157176),(999,13356005721448725102666),(1000,3416411),(1001,4722645732437975711782),(1002,4722830383871055749134),(1003,3514715),(1004,255041945181199821217651351566),(1005,931042139757982528365619109949),(1007,53330273763357),(1008,544997681010171936),(1009,11806492700365767835677),(1010,34156139337732942140399648),(1011,986403780672577675),(1012,62126433886240),(1013,126455515504777),(1015,224308023312483),(1016,11437499272096421175318),(1017,4722884429816101527578),(1018,3449191),(1019,3481959),(1020,1139513522210095258),(1021,1360149213027319846),(1024,138550948626493),(1026,12214804537),(1027,3481963),(1028,38689795660246588066226193),(1033,33853797224871843798065199),(1036,576527279736733752),(1037,544756488992145071750031548561),(1038,9335169527061367455956),(1039,576491541783379985),(1040,990912328303599755),(1041,16711950422),(1042,3416435),(1043,108208011521560239842902054),(1044,316950432936802794925910786095),(1045,1072111387911986396603986739214),(1046,7933036814230610911367),(1050,36573880323514957748928556),(1052,792356585258722914493660520480),(1053,986399382491603083),(1054,968390482010407111),(1055,235851083202582),(1058,8633923006042299809964),(1063,267427390608980068933149515790),(1064,1094498968963571890),(1065,9335174031211086225629),(1066,118209782145048),(1067,508960090381475902),(1068,891425033308082321392344514600),(1069,824257699399393415),(1070,66496823744058005491163275),(1072,100616656707630),(1074,11437499272096421175334),(1075,1072094761824330511264897974286),(1077,95667176218673),(1078,544988887400448062),(1084,7711459685072970612876),(1085,8154253602084701175944),(1088,9297735537679766372412),(1090,136351656902713),(1098,13577380161132188794927),(1102,563012083009585200),(1104,76473745663672971687288988),(1106,616566683599748890344946032807),(1110,316946806196318514975489785870),(1113,100617193595030),(1127,164378196393990),(1128,981886983751221391),(1129,9335169527061367193780),(1130,8634112156672665083962),(1131,101167351849095),(1132,1053962173398212751),(1133,8265132240304329556001),(1134,16644489273),(1135,1116994974383554617),(1139,7564079388915934544008),(1140,113648177664733993184927800),(1145,12765664862997775466522),(1146,9150620988537844391975),(1149,576494840922374176),(1155,139104395559032),(1158,1139534414541709485),(1164,91277847448039477437923375),(1167,1932087675817869326),(1168,103372086810108647520862230),(1169,9150638968851158327395),(1170,2596413379568870830008062401961998),(1172,11142617080943813640206),(1174,33853797224871843798065196),(1176,1094495120403849351),(1181,1139547611231649965),(1190,936862535234707471),(1200,11806479223651947700256),(1203,1139544862318100653),(1204,8855274888140710928435),(1205,3383655),(1206,9150621011627119288416),(1207,11142887295272188502030),(1208,7674777890850203615367),(1209,3449209),(1210,32644945174223510810738702),(1211,139104932995253),(1213,14430077081),(1214,3383599),(1215,64986551913254707258335368),(1217,1693419988130340967),(1218,1932092074401251350),(1219,3088695),(1220,1139547611231748280),(1221,4722875423716157022240),(1222,4722888963653842223154),(1223,576494841190875168),(1224,38690090808164962095530022),(1226,131951059804241),(1227,38689611206323248063561770),(1228,614090803521236687585284579360),(1229,72845344589573134576918664),(1231,131953543487662),(1232,14228791499),(1233,50179614501320403205255507223513284614),(1234,4722848421910810181674),(1235,116562259992721),(1236,1053939631262097546),(1237,4722875423716425334801),(1238,37480722275684918531293224),(1239,32644945066126123295170586),(1240,73450582456316567458594962),(1241,1441214006924009504),(1242,4612208498113751007292),(1243,1121520012408012934),(1244,8929066404873044705419),(1245,12322906976431257542726),(1246,8634062628076712738963),(1247,1094477525801844870),(1249,1396182408629731366),(1251,34456525915544702910005271),(1252,14020088512500382261301),(1253,13577348635934796931113),(1255,1540287703248683087),(1256,59822521210098784730594229708680224808),(1257,22482518078),(1258,8486484121854260568154),(1259,139104596893867),(1260,59847953079089831810809991),(1261,1013430325232271517),(1262,1139534414742790297),(1263,1139547611231568050),(1265,104581012674759272432328730),(1266,8929210537655118545042),(1267,11806492700915725107232),(1268,3514721),(1269,2892097),(1270,986402131270672523),(1273,4612122911575868964893),(1274,34088887386144),(1275,120407060603014),(1276,102814874558598),(1277,4722830401465322291222),(1278,85768014356507),(1279,563016481593065532),(1280,3416379),(1281,416),(1282,8855473096552094556231),(1283,136351656050720),(1284,34088618950688),(1285,1139534414675706009),(1286,139103322218696),(1287,1139531116141191322),(1288,3481903),(1289,3758489632),(1291,3383607),(1292,123709756219537),(1293,188030649032726),(1294,11843088949288446083094),(1296,134155586650226),(1297,72541969292404120653103136),(1298,123323420685049545634734112),(1299,1089999768120098866),(1300,1040432131183337622),(1301,139103053766856),(1303,3416445),(1304,1117015865104793657),(1305,824256600088977543),(1306,111230030490289986723242032),(1307,128650578813027),(1308,1117010917370249273),(1309,842269349062525062),(1310,1008924526245576761),(1311,73450877464594764998754476),(1312,1139547611231699122),(1313,73450729886136926427529366),(1314,3383631),(1315,9298276039463032791218),(1316,1139543211977187537),(1317,1139514622124163105),(1318,9335151509361906786461),(1321,8929174493463661822102),(1326,1035930179346415677),(1329,968391031765778567),(1332,66196252509633430609363084),(1333,842274297670213779),(1334,3481969),(1335,1135030266030686301),(1336,3383659),(1338,1094495120403939478),(1340,11806492698715896414225),(1343,3449203),(1344,6494024117452704669832),(1346,64987400504012844940984455),(1347,8486484158686758821927),(1349,932325396946477190),(1356,103916265439409),(1358,8633918497494601515146),(1360,1918659564040838266886),(1361,32340684347767820887670790),(1362,138555109056627),(1365,91277847263391892178780174),(1366,1117021357562339383),(1370,13651153631026661179442),(1371,599232499111764944048062873734),(1372,136349642858551),(1373,9150639005139001606187),(1374,131957099831405),(1377,13208332681418425950255),(1379,11806461172968749006865),(1380,31131758528153741401669642),(1382,76473561110659443088392348),(1383,139104060407925),(1385,132505379938449),(1386,16643465271),(1388,1139531116342493384),(1389,136355885498548),(1392,79170139185167),(1393,8966176069101918019757),(1394,990912328639144083),(1395,11585073225236054728730),(1398,3416427),(1405,139104597278893),(1408,131953073455153),(1409,131951059410991),(1410,14020088508102268911676),(1411,9335146996416430424203),(1414,995413729243398294),(1415,1810641),(1418,15101255884),(1419,968389382498336903),(1420,16711950540),(1425,121510196502728),(1428,8486326530506415587462),(1429,17833685210871661313736710),(1430,1135043461982617789),(1433,132506252378321),(1435,124258908258418),(1437,1094477526070509718),(1440,1094477526070542490),(1441,123709823721632),(1444,95667175931953),(1449,101716906573991),(1450,1139539913039519898),(1451,133605831188693),(1453,1139544861244612796),(1456,120410617782426),(1457,851278746333962378),(1458,1094498968359362743),(1462,38689574245281106435366974),(1463,11806479191216153165853),(1466,1040449725315375251),(1467,12765709902292852490266),(1469,1099011914909311159),(1470,13577312604388663763017),(1473,61057026490673648194666635),(1474,8966176068551893532811),(1475,12987052816778052313120),(1476,1035925232752582790),(1479,824251651682672790),(1480,100616656593031),(1481,9335151511563212128465),(1482,55616491349509745386070151),(1484,109412398870107956040917039),(1490,56524071293056340049674378),(1492,8486331036855090659496),(1498,1121529913046130869),(1499,113259361722383),(1503,9187577558973266985127),(1507,74961702814824861019668632),(1508,1139544861982859464),(1509,100949475365906288218857546),(1510,98416425255046),(1512,11806425144171730042905),(1515,9335151511563212128460),(1516,224858516987944),(1519,14631461015),(1520,9003105606939157643476),(1521,195164521971718),(1522,1013430326641533073),(1523,123708816728209),(1525,1824026575072108616),(1527,1445725857251131448),(1528,4464621029224211669024),(1532,264944558653512676857186967592),(1533,8634098644228005576842),(1539,13577366650333038387277),(1543,1139544860908806301),(1544,36272091640024608841080881),(1545,6126025544605040431963892701560870),(1551,103916265373864),(1553,9335174027361318961352),(1556,98967926202513),(1559,118211594018951),(1564,931039717589282765553613455432),(1565,139103053611165),(1566,37480832969660159670714408),(1567,132503232192657),(1568,1139547061408858332),(1574,1040432130579177622),(1577,1139514621117661341),(1579,968389381894381703),(1580,1139544862318362829),(1584,1630361895557636173),(1585,198465338834984),(1586,6863017558368784269427),(1589,1058466873409495179),(1591,1089975025887764626),(1592,8929066404872709161106),(1596,1058449279075721355),(1597,63475173277808086433841299),(1598,8929215044004330766538),(1600,11806479223655571611689),(1603,37783396502000237560561704),(1607,1094477526137757862),(1609,121510733349021),(1610,8929061901822569136274),(1611,16711868620),(1612,12987070831177098764368),(1613,16711778457),(1616,76473745650164369345388712),(1617,1139539913106481325),(1618,1925198),(1619,1090000867967975594),(1620,76473745663681218024734920),(1621,17531343052985563827470346),(1623,9334894775043940892811),(1624,134706416558269),(1625,1062978719843696715),(1626,139100905865373),(1627,842273747646120104),(1629,38689869442725882024812606),(1630,1094498968963309715),(1631,9335174031210750632136),(1632,8892393620597372199057),(1635,130306826453197),(1636,1139547611231641815),(1637,73450729886136926427529384),(1638,8744666513181148037259),(1639,1094478076094898330),(1640,4206335084795594637352),(1642,76473745663680668939780273),(1646,63145794043468081231188187460934246448),(1647,986399382491603098),(1648,13651153627726985224245),(1650,1540294300586926102),(1653,224857711607857),(1654,6368958884011645846577117779017768),(1657,297140974715045566830726447156),(1658,14832722120),(1659,8966176086144348250251),(1660,1121529913046376658),(1662,1094477525197996179),(1664,1013430876330262673),(1665,9298172442926029996188),(1666,599232500292500697545736077446),(1667,1139531116342124698),(1669,1121530463137489065),(1674,968374537145409671),(1678,990912328639144093),(1679,50180425800181033961131493015947657256),(1681,139104597410001),(1683,1139547610023592096),(1686,69521167673662056447795350),(1687,136904298864847),(1691,136355549880497),(1692,37783396502006285545832488),(1694,32038674276311596202786826),(1697,1139531114798727325),(1700,103916399558813),(1701,11806479223652149010464),(1703,213308745850927),(1704,123709890822301),(1705,11806492700365566509081),(1706,222104838873135),(1707,102816485294234),(1708,101717107900569),(1709,16309305557),(1710,119861130453138),(1714,1914089222441812010),(1715,1094478076094660755),(1718,8117414157133615882380),(1719,103366643761299),(1722,10403111055),(1724,1695790),(1731,8486511180284925698087),(1733,136904768659640),(1736,8634058074443668545626),(1738,126458200121478),(1742,12987016787981905813536),(1743,1657386792259280913),(1747,8634062630277010899082),(1752,1974499),(1754,9335151511563211866284),(1756,96217066512527),(1757,1892458),(1758,6494042137350181625991),(1760,1139547610761887858),(1763,990912328102027403),(1765,13577348635934797389872),(1768,179773641162792),(1769,8966135553199758000274),(1771,139104395862189),(1772,1974318),(1774,74962293209714411527602344),(1778,1925166),(1780,134155586912370),(1782,123709085573273),(1784,13355929156955920621615),(1787,39216688545572550453213186462837874828),(1788,128106997809320),(1790,134704335896755),(1794,76473708765680674817704089),(1798,8929061902373466046630),(1799,626471413208890032881357258924),(1801,15101141145),(1803,1121528813467697312),(1804,15033565217),(1806,123709890978007),(1809,73146875099735434166681735),(1810,102265051635847),(1812,13208386729564038815782),(1815,108202698242195238399959087),(1817,599232499111769452597506064552),(1819,8301994203254759858316),(1824,8486511142352177471567),(1826,123709823328401),(1828,828762948898177171),(1829,1139547611231649980),(1830,9150639029324163661929),(1832,13355924648408021327914),(1833,9298276030114096889970),(1836,968375087236792473),(1838,1974350),(1839,1139543211641249949),(1840,623996742166819330510323900585),(1841,1139540463198101692),(1842,123709890945181),(1844,13872496542763753201720),(1846,126451555590243),(1848,1121520016971915467),(1852,1099011914909573335),(1853,990912328102273181),(1854,515037464498629473723766415502),(1855,134154512908402),(1858,846779546565165170),(1860,891425031574052344718489354278),(1862,1094477526137757831),(1863,6899911046515666509959),(1864,11437526291494759424041),(1865,14020088509750865256508),(1866,1121520016233332893),(1869,1892430),(1873,1085491220019650705),(1874,1089998668676251814),(1877,72845455256526777952116878),(1878,623997044361407791257462661287),(1880,100615582834826),(1882,9335174031207529119901),(1883,1139544311555612853),(1884,13429788193594314154028),(1886,33798608172834084745915700856586253414964740284426),(1887,7261399777570449922909246547361830),(1888,103916131229862),(1897,316947410622438421332469669935),(1899,76473745663672971553325268),(1902,9335137985368885264541),(1903,102814740209692),(1904,38688541083473598684069905),(1905,1139543211641364653),(1906,1116992772810154000),(1908,139104933027954),(1912,3099395317540793491503),(1917,846779545893945483),(1919,76472675437228434505547921),(1923,4612122918723365871656),(1925,119859250946183),(1926,8707655931444491026493),(1929,55617266144289887205113992),(1932,62870046285209169762017416),(1934,26297014516404308202872842),(1935,102816619585650),(1936,126447528566823),(1938,1693419987324903479),(1940,1121530463137374361),(1941,4888602995389537308849468972605580),(1943,1139540462795194525),(1946,111829881506892948957519927),(1947,515043810768819082324989821067),(1948,9298212975316300472413),(1950,124259109585010),(1951,435803256654173686345998860422),(1952,109416420237789229218226223),(1953,1824007880823758854),(1954,936862535504150543),(1955,108203104088588605979025455),(1956,93698613726899766747914287),(1959,11142887365099632590862),(1961,8855491099955487432747),(1964,10201341985),(1970,8929075414271926919334),(1974,5132066197314019215469570044534936),(1975,76471457997153916479946886),(1978,66800715464475091397607563),(1982,76473745663680668939780263),(1985,120410953375858),(1989,73450729886136376067539078),(1993,1085497266528452713),(1999,1139534415481405600),(2000,1892398),(2001,842273747645841542),(2003,9298212923639857995875),(2005,1094495670428688586),(2006,15975362285431414972430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563741 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47c45c833d0275 0x25043ca89468273 0x1d44482413b91fe 0x14d408f81390fd2) (w 0x25c436884071bfa 0x9f400183cf07aa 0x144c6fc8d8a8273 0x14ec1c781388307)) (q (w 0xb042a1813b0d16 0x2ea40c183d50da2 0x22d400d84f311ae 0x193c32580430ca6) (w 0x4e603d86210c8a 0x97408a81751209 0x13cc2bd88fb0f32 0x22d42798172822b))) (q (q (w 0x4e40c1c2e902e7 0x188432280430ca6 0x974066413980f6 0x3d4c37d895e830f) (w 0x2df43d141a9830e 0x184c2a4834b0312 0x1fa420c82f90e4a 0x221c485890304ba)) (q (w 0x20540d489051202 0x3db408a80a70276 0xc2c16f8e0d04fa 0x4e40c681bf035a) (w 0x193c32286210b56 0x22d400d84f30c96 0x45603d80430ca6 0x288a09cc1751199)))) (q (q (q (w 0x58419a8361007a 0x220201ec4f30d72 0x22e445f88cd0212 0x16740b2803d1002) (w 0x142458c8cf50842 0x3c2c27980430ca6 0x1428680e50d22 0x1aac353813f0042)) (q (w 0x1a1a01ec6cd0d52 0xf4327864b0b56 0xf62818005096e 0x332084c0051c45) (w 0x383412e818d1942 0x19140b982e9118e 0x33602188b50c9e 0x2ea471982c1177d))) (q (q (w 0x3340b981ad05d2 0xf4329864f0c8a 0xf1a01ec8b90086 0x143401e81650066) (w 0x194c580403389f2 0x59412383c6807b 0x2c62066c4f3070a 0x38940668801141e)) (q (w 0x11cc5f284730086 0xba47388020819b 0x1e64066865f11f6 0xcc02184f30af6) (w 0xe1209dc4f90036 0x15642ad880109e2 0x1e640668d2f0276 0x10c27980330af6))))) (q (q (q (q (w 0xca066c4f90036 0x4ee27c801b088e 0x39c401086530305 0xcc09d859d02ca) (w 0x8627c801b0086 0x33401084730079 0x19144ca40218c8a 0xce27980430de6)) (q (w 0x77464b89a70885 0x24c08083b114c6 0xf601081150066 0x3c32066c0210229) (w 0x4ee1c3838304a6 0x1ed447e86f91215 0x3ce47858161066a 0x1e044f4814d14de))) (q (q (w 0x24ec09d878f0f2e 0x1a24591841f04fa 0x325c4d38079105a 0x192c2d5820d0322) (w 0x13f436684af01ca 0x40458b8a630206 0xc1c185803d019a 0x10c402182e9061a)) (q (w 0x193c27980050006 0xce01982350042 0x2c5c17288a505c1 0x454322864f0202) (w 0xd5c2b086f0807b 0x3a3c7568c970c6e 0x1545d4810103ba 0x193c00d84ed1d1a)))) (q (q (q (w 0x8d4019803d0c8a 0x22d401088c10042 0x140403d40338ca6 0x8601080330c42) (w 0x25ec4d388e71059 0x298c0b2802f0126 0xc14789403381f2 0x38c26680aa807b)) (q (w 0x1d411380b1134e 0xeac28840798926 0xd401680e300f7 0xf403c8191035a) (w 0x24c017803309b6 0x3e401081651c32 0x2fbc4d940338c42 0x2bec1af40358602))) (q (q (w 0x34411040798dde 0xa845b28dd301aa 0x108c21486708157 0x1cac32e8704819b) (w 0x17c40040e586e2 0x1a742ba4115866a 0x1e3c1c08bd90f4a 0x205433185d7014e)) (q (w 0x10c381413b814e 0xe0432d86dc827f 0x26cc4f586fc82c3 0x60e6f6859c82e7) (w 0x1a820d4c7b3076d 0x33ac33b81ad9066 0x184c1b785ff0df6 0x15ec3968783100e)))))) (q (q (q (q (q (w 0x6ee1b4833d136a 0x6b61b48ceb0359 0x6ec33b8cf30cc5 0x29b41b785ff0df6) (w 0x15ec3968783100e 0xda419e89b50986 0x6ee3098705082a 0x10540dd83c517f1)) (q (w 0x1e9c3c2866305de 0x15ec3cc878314da 0xda419e89b50986 0x383a0ddc6130e0a) (w 0x11fc0d28e3700ea 0x6962b7859d17ce 0x10c2a2848f16d9 0x7262238e168387))) (q (q (w 0x19c20e7c5651cf5 0x23ea0eec6330d96 0x26b20efc25705fa 0x18243784209882e) (w 0x88617b82d4841b 0xdda111c30d05c1 0x10ea114c1f9044a 0x78c128422d8a36)) (q (w 0x6cc0da80c88463 0x8ce1808016836b 0x1a020d4c1a904dd 0x1c4c3cf8285092e) (w 0x189461e880d101e 0x4410d81c70cb6 0x9143e983c30092 0x1fdc2bd876d1c52)))) (q (q (q (w 0x10442c988250b2e 0x1ce2123c5a1134a 0x1a4c4da42778086 0xa167308cca84f3) (w 0x542150c9d31375 0x1dc2160c43b0b1e 0x11c217bc53d0a7e 0x67c1ee422d845a)) (q (w 0x1d4c21a844107c6 0x114c227858f0ee2 0x1f5c4f487f7045a 0x12641b6847d0b2e) (w 0x23220cfc39d091e 0x3d64446422d8a52 0x219411b831a85fb 0x214446443158512))) (q (q (w 0x10c0b788c08693 0x1c2406e416f9196 0x2234076892081bb 0x15a45998e9486bf) (w 0x1564322847686cb 0xdb62ac853486d3 0x22fa1c2ca471191 0x19e459b43898a3e)) (q (w 0x26221cdc48d0b3e 0xeae4648a410b6a 0x1c621d8c9df1191 0x201c2fe8b6d0daa) (w 0x13cc1f180430b2e 0xede67e88c88767 0x284a1d6c3ad1191 0xfae46e83dd8076))))) (q (q (q (q (w 0x1154333837f1031 0x101e0188e4487e3 0x136c205c50b09e2 0x175c1f84413878e) (w 0xfc627980a7102a 0xbec17f861f19b9 0x101a20ac4f30702 0x102c1e344079c26)) (q (w 0x106604688b4882f 0x107646687a71171 0x1652210c4f30ba5 0x13cc0f0442989e6) (w 0x10d6726895283c3 0x71414482eb03e9 0x10ee0468b8283eb 0x1ada14cc2991191))) (q (q (w 0x26fc46444418ce6 0x111634188c88887 0xe021c3c4f3070d 0x19cc25d438189e6) (w 0x536279814c888f 0x1b1222ac6ad1191 0x13cc363446389e6 0x11d627986c088df)) (q (w 0x232223bc4f30d85 0x19cc25c44878956 0x124e25a88c88917 0x232224bc4b31191) (w 0x13cc332449d8d0a 0x12be27986608957 0x198a259c4f30dc1 0x13cc36e44b589e6)))) (q (q (q (w 0xf2e27983ca896f 0x1b7a238c4f308e1 0xa9446444b989e6 0xa8e15188c8854b) (w 0x199a1c1c4f30705 0x13cc4f344bb89e6 0x133e39388c8899b 0x2b6a268c6730b59)) (q (w 0x13cc34544eb8ce6 0x140e5b288c889fb 0x1492284cb851191 0x2cec464451189e6) (w 0x146e27985268a27 0x232228fc6731039 0x13cc05345258bde 0x149e2798574814f))) (q (q (w 0x15ea294c4f31871 0x13cc2c8453d89e6 0x150e27985928a7f 0x23222a2c4f30b85) (w 0x3324464455196ae 0x15d63398c7c8abb 0x23222bdcbe11191 0x13cc65d45859996)) (q (w 0x16463398c408b13 0x23222c9c4f30db5 0x13cc6a945959ab6 0x16b64d888c88b2f) (w 0x32522d9c673156d 0x13cc37945b58ce6 0x11a627984688b87 0x26e21ecc3d91191))))))) (q (q (q (q (q (q (w 0x19cc65845d38ce6 0x17be27987168bc3 0x1c622fdcd671191 0x2904464461f89e6) (w 0x196e27987308c4b 0x232232fce791191 0x13cc3954661960e 0x199633986b48cc7)) (q (w 0x2322333ce8d1191 0x323c464466b96f6 0x19e673088c88cef 0x1a62341c67311a5) (w 0x262446446858ce6 0x1a263b588c88d0f 0x1d42345ccbf1191 0x2b8c464469989e6))) (q (q (w 0x1a9e53a88c88d43 0x3812354c673194d 0x13cc2cd46ab8ce6 0x1ab672588c88b37) (w 0x232235aceb51191 0x3adc46446b799aa 0x1b0e5da88c88d83 0x3ab2362cdd31191)) (q (w 0x13cc3e946c78ce6 0x46627981188d97 0x1f52366c4f314f1 0x13cc3a646db89e6) (w 0x98e27982628dbb 0x3b4a36fc4f31dc1 0x13cc4c846e189e6 0x1be627987f28de7)))) (q (q (q (w 0x3d92381c4f31011 0x3df446447058ce6 0x1c4627988188e13 0x232238bc4f3103d) (w 0x13cc00f47199f16 0x1c9e65e88c8803f 0x1d521bac4f306e9 0x19cc303472b8ce6)) (q (w 0x7ce33981f28c0f 0x3412398c67314a5 0x1a3446447338ce6 0x52633981488d1b) (w 0x2322232c4651191 0x13cc1d340198032 0x132627984c8874f 0x232239acfab1191))) (q (q (w 0x1bdc464405f80be 0x5ae0b588c88def 0x232239cc67318dd 0x13cc23643ef87de) (w 0x496279812488db 0x23223a0c6731d49 0x19cc2c5474d9682 0x1d46279882a8b17)) (q (w 0x1dd23aac4f310cd 0x3b5c464476389e6 0x17b62f688c88ed7 0x23223bac8531191) (w 0x19cc1d747859952 0x1ea627987e2875f 0x27ea3d5c4f31071 0x13cc45647af89e6))))) (q (q (q (q (w 0x1ece27989a48f63 0x265a3e9cccf1191 0xa7446447d589e6 0x1f8e33989e2853b) (w 0x2322216c6730859 0x76446441038206 0x6160c288c883b3 0x1b9a3f9c4f31469)) (q (w 0x19cc1fd46e789e6 0x200e3398c7087f7 0x232204cc6730131 0x19cc51345c78b8e) (w 0x17762ee88c89013 0x2322406c4f31319 0x13cc1a045798af2 0xae01588c88683))) (q (q (w 0x23221bbc67306ed 0x19cc4f2480f99f2 0x206649d88c8902f 0x288a40eca3f1191) (w 0x13cc1d4481f89e6 0x20ae27989aa8753 0x32a416c4f3131d 0x13cc38a40cb89e6)) (q (w 0xafe27982be8e2b 0xd8a41cc4f311d1 0x13cc512436389e6 0x1c063398700908f) (w 0x155a425ca431191 0x13cc0ab455789e6 0x45608a88c882af 0x77a3ddc7bb1191)))) (q (q (q (w 0x13cc01a41df89e6 0x15362a688c8806b 0x232235dc4f30d75 0x13cc4c545a98b52) (w 0xf0627983c0909b 0x2492072c4f301c9 0x13cc0dd485189e6 0x42633981088377)) (q (w 0x582013c4f3004d 0x33dc464416189e6 0x217e279889490a7 0x35a09dc4f30275) (w 0x13cc41440d78ce6 0x218e45088c89053 0x23220d6c4f30359 0x13cc0e140ab8156))) (q (q (w 0x219e49888c88387 0x8a2357c4f30d5d 0x13cc0d442298ce6 0x91e27982468353) (w 0xa82142c2851191 0x13cc66e42a189e6 0x67e279819e90eb 0xd7a279c4f30c5d)) (q (w 0x6f4464435f8ce6 0x18be4358928837b 0x3942339c17d14d1 0x28ec197486b8b42) (w 0x1a4c23b45fb8bf6 0x221e178882c9103 0x222e23c85a11ac9 0x223e0218913122a)))))) (q (q (q (q (q (w 0x201c3ea89d50bfd 0x1f5244ac04308f2 0x10c21447d58086 0x240c2f78900912f) (w 0x231451b8df09143 0x5040af48a39186 0x173471448a59ada 0x12ac16d84b4915b)) (q (w 0x22be0c68ca085b7 0xa230fc0430c3d 0x3d1c47240298512 0x2932464c9031202) (w 0x20bc35246378c6e 0x238e4578c6491a7 0x149a474c289057d 0x23ee73f88eb8d22))) (q (q (w 0x14fa487c50d0491 0x2c2490cce50f8e 0x75460f4925822e 0x24a61138360924f) (w 0x1ec2161c2c30625 0x37a2189c61307c6 0x142c6a847b1891a 0x277421286f08a17)) (q (w 0xfd473d492b86b2 0x163439e84fc9263 0x230417980509267 0x1cf437686911196) (w 0x14ec3198273044e 0x1f62028c5590aca 0x21f41e9845904b6 0x172c24143d39236)))) (q (q (q (w 0x246c1e984810ce2 0x2514470894f06e6 0x190c3238645117a 0x120433843738c66) (w 0xfbc04285cb10e6 0x361c49e853f10a2 0xdac165893f1222 0x11347c985bc87a7)) (q (w 0xe7429f886d0fea 0x22d40ce836b0a76 0x13f2241c6330c8e 0x5c427e45bd8bee) (w 0xf4c2de84831152 0x190c1b9836b116a 0x14432086450c8e 0x159429d8633117a))) (q (q (w 0x1322028ca2b0ab2 0x1cf43c88ab9143a 0x9f41b5825304e6 0xf3c1a480e70ce2) (w 0x1447c18b0d07aa 0x18cc1658a2b1b62 0x1462b085590aca 0xdce34484650a69)) (q (w 0x120e1b582f30a4d 0xe0c20180890e25 0x2aac2ab856702da 0x246c4a788f51212) (w 0x1e6416588b112ae 0xdac29e877d0eda 0x191c45a88bd0906 0x19046d883731f06))))) (q (q (q (q (w 0x1a4419a8e5f0c8a 0x1bc41658ee315f6 0x146321863300a2 0x308c2f38d230ce1) (w 0x3ba42248561044e 0x14631980511032 0x19c444682f102ad 0x15845878c9b029a)) (q (w 0x14ec2ac8a2b0bce 0xdac05387dd0c66 0xdce2408cc082db 0x179c1b9873d02d9) (w 0x15942ac86331456 0x47c246873682db 0x232414486f90cfe 0x172c2f38647116a))) (q (q (w 0x29fc3fa86910596 0x190c320836b0a7e 0x18cc378833515f6 0x1206028816d1dc6) (w 0xa24266859b09a9 0x21bc12d89f48907 0x191c39e88b50906 0x12043388ad31666)) (q (w 0x1ac4320853d0f32 0x3b8c57d8335044e 0x18cc0b686f11cbe 0x23fa0b6c05106d6) (w 0x20b40b2817106d2 0x2522240c89f11be 0xc6c2cd8abb007e 0x1df439684810512)))) (q (q (q (w 0x191c32088b50a7a 0xd5c19a836b0596 0x1440b6866506ba 0xd74332403f8c86) (w 0x63c1ab868280a3 0x191432183d282db 0x18cc3768455072a 0x232a1e9c8b50c82)) (q (w 0xdac31986ed11d6 0x12041ae84128903 0x1bc432280188903 0xb2c46e84808907) (w 0x385c5248d268903 0x179c1b944c982ca 0x158461d8e5e8ac3 0x136c70c85bd8c66))) (q (q (w 0x120624084c90902 0xd74319856f0de1 0x13f43e3835e8993 0x325c64d88bd0a7e) (w 0x132472f853b0ae6 0xfc319844906d6 0x1441afc35d0902 0xf2c1e988bc80a3)) (q (w 0x172c338844d0906 0x1f74179847702ae 0xfc29f80a712e6 0x15cc2b7853b0902) (w 0x14437686910de2 0x191c1b5863306ba 0x172c71788bc8797 0x19141b9891b0032)))))))) (q (q (q (q (q (q (q (w 0xbac48c834e86e7 0x21f4366825b04c6 0x1db43fa83730f56 0x3b7429e853f0f32) (w 0x22d41e58957129e 0x83c16586d30c8e 0xd7c0a18481007e 0x18cc02886f10f76)) (q (w 0x1904321836b06ba 0x98e1b58a0880a3 0x20bc3ff89d10d49 0xbac177874f0e46) (w 0x394411c83c086bf 0x191432388f9116a 0x20b419a86f10a76 0x240c47e835f1412))) (q (q (w 0x18cc10786d30cae 0x14fc53f87f50902 0xfc1b58479100e 0xf4e12b8ebe8797) (w 0x282432388b5033a 0x14fc3fa820f0cae 0x19f4140835f06d6 0xf2c1ab86ed0d22)) (q (w 0x18cc10786d30cae 0x14fc53f87f50902 0x1b2426a43cb86d6 0x6741bb81e30d96) (w 0x1bb432386b1116a 0xf2c2d088d506ae 0x1af41b586330596 0xcd441643778c82)))) (q (q (q (w 0x18cc332816d11be 0x5b41bb88c282db 0x5b61b584810596 0x1d6c454833b0df1) (w 0x19046c8835e86ef 0x1ea457382f30242 0x83c36986570676 0x14f439687990902)) (q (w 0xdac29f8a7f0fea 0xfc028816d06ee 0x120e2d088aa8797 0x1bb434886410731) (w 0x120c1af43998c66 0xcd4416864105e6 0x29fc1bb83cb0732 0x5b4144853f0fea))) (q (q (w 0x120410786d30cae 0x5b601f836b00a2 0x24e21afc77f125d 0x190c0b641218242) (w 0x48609088b082db 0xdde40c853b09f9 0xddc09082f31059 0x144240803f06be)) (q (w 0x20b2090c16d06d6 0x22d432086bb155a 0x4841b584810c8e 0x24fc35d88b486bf) (w 0x14ec320864709fa 0x1204090835f1032 0x27d2090c16d06d6 0x17c42bb80cd04a6))))) (q (q (q (q (w 0x3361b5854f0aa2 0x33477188df1059 0x62c16586431b62 0xdac0288481007e) (w 0x23fa066c12102da 0x334224835706ee 0xdac24086330242 0x1dd440c40cd82da)) (q (w 0x48456a882c8243 0x12041b5816d019a 0xdcc38b887c819b 0xdac29f87f5129e) (w 0x172c0ab867086bf 0x14fc4b9835f08ee 0x1a441b58481007e 0x28343218647116a))) (q (q (w 0x1bc437684d31666 0x18cc06683350892 0x112416588dd02da 0x18cc066833502da) (w 0x14ec1b5893282af 0x377413982cb1462 0x1bb426985770846 0xfc0ab854f0316)) (q (w 0xcd422480510de2 0x98c0b68633019a 0x15dc2118ddd04a6 0x112426981570a9e) (w 0x33419a86f10dda 0xfc240805102da 0xb4201fc18b0c66 0x2e2009c2d30026)))) (q (q (q (w 0x14a2028c27300ea 0x1e8c3fe88310d46 0x1264247819f071a 0x22ec0928837089e) (w 0x1914053886d0f72 0x30fc45a82ad08fa 0x10c32b86d304e2 0x38641df88bf1182)) (q (w 0x188427f88bd0c82 0x22ec2c4857a819b 0x19142d588c30dc6 0x22f406686430ce2) (w 0x14ec32084ff07aa 0x241c2b288bf0086 0xe54310803900a2 0x38642b88ad30ae6))) (q (q (w 0x562066c16509b6 0xc4426d4157823e 0x24f40b888a882db 0x98e1b685e8833f) (w 0xd2423280cf0d4d 0xbcc1c140cf8b5a 0x14f43cc838085a7 0x2c1451785428623)) (q (w 0xd7e309888a8693 0x4221b5c21703ed 0x14ec6ce41018202 0xdce5458e188213) (w 0x10c29f87c709c1 0xdde073848d117a 0xe3604789a70895 0x24121bbc4e906ed)))))) (q (q (q (q (q (w 0x1840ad4399909a 0x2614214406180ae 0xf560be885c8797 0x20e2240cb010e15) (w 0x136a241c8cb100a 0xe52030c16500c2 0xe341f980570556 0x213202bc9a7011e)) (q (w 0x22d2155c8c711ba 0x111c00c425184a2 0x1cc7ba815e87e7 0x2edc5818f4e80e7) (w 0x158c1f94447916a 0xfd42ba43f38726 0x3b411043f58726 0x27d42618c108443))) (q (q (w 0x123e4da8349105a 0x9f4270848d0761 0x3b421485110f96 0x10a601d84cc81db) (w 0x152264c0951c31 0xc1e0c783071d1e 0x34f2269c4e71b29 0x316464b44d58426)) (q (w 0x171428944e79dd2 0x1fe63c807e8a53 0x1222183c3070cd9 0x282c495859d0a0a) (w 0x150e2b78b4308c2 0x139a29ec0430a79 0x2a441644e78032 0xc240ea81db015e)))) (q (q (q (w 0x15e4333819105d2 0x53c1a8835513f2 0x10c74283350296 0x53e1348dbc8297) (w 0x76e10181fd1749 0x2a20dcc4a50371 0x18841e3826983a2 0x97412b8c3c8a9f)) (q (w 0x5a43d4421b8436 0x224043871282d3 0x14fe021853e8aa3 0x170a2b8c6090a3d) (w 0x10c05345758086 0x15de7248c64814f 0x13341c181c519d9 0x71602187990e5a))) (q (q (w 0x2502266c7ff0bb5 0x3dc58645ad803e 0x113412980b88b87 0x176e02188868b8b) (w 0x14d41fa84ad0729 0x67411043f59926 0x142c0c142218086 0x4ac7b7418382fe)) (q (w 0x362256c007000a 0x10c121450b892e 0x90602182408487 0xe1a122c0430489) (w 0x10c38543878086 0xe0602183808bcf 0xe0a16ac04305a9 0x10c16843838086))))) (q (q (q (q (w 0xb5e02182d685a3 0x13f2272c04309c9 0x10c5b744fd8086 0x148602185208bd3) (w 0x146a288c0430a21 0x10c293451b8086 0x17c602188568a4f 0x162223cc04308f1)) (q (w 0x10c6a545898086 0x17be02185ee8bef 0x198a323c0430e49 0x10c60946638086) (w 0x19fe02189a28cdb 0x1f22344c04313e9 0x10c36546a78086 0x160602185808d63))) (q (q (w 0x347a364c0430e0d 0x10c38146cb8086 0x1b8e02187108d9b 0x1c3231cc0430c71) (w 0x10c38747038086 0x5e02180168e0f 0x8fa236c04308d9 0x10c436423f8086)) (q (w 0x1bfe02186fe8e17 0x26d2386c0430f5d 0x10c3d9470f8086 0x1c9602189f28e23) (w 0x1c239bc0431019 0x10c40f40718086 0x1d6e021882a8e7b 0xd8a3bac0431059)))) (q (q (q (w 0x10c2b343638086 0x100e02184028acf 0x46a0efc04303bd 0x10c426411b8086) (w 0xf0602183c08eff 0x2142072c04301c9 0x10c3ce47ab8086 0x78602181e08f3b)) (q (w 0x4ea0b0c04302c1 0x10c414413b8086 0x1abe02186ae8f5f 0x13ca119c0430465) (w 0x10c22b44f38086 0x91e021824688af 0xa8220ac0430829 0x10c31742a18086))) (q (q (w 0x9e602182788c5f 0xfc2210c0430841 0x10c15543f18086 0xb4e02182d28557) (w 0xf2a1afc04306bd 0x10c49043cb8086 0xd2602183488f67 0x23ea3e4c0431115)) (q (w 0x10c55547ff8086 0x207e02188a0901b 0xc42240c0430901 0x10c00943118086) (w 0xe6602183988027 0x3b2247c043091d 0x52c3a640438086 0x52e1b28e1681db))))))) (q (q (q (q (q (q (w 0xd9628084fb0b59 0xa6403c88010fd1 0x231c3278b291bfa 0xddc21881030006) (w 0x22d409884130a56 0x196a03cc6450ca6 0x21a445c889b04b6 0xdc22d6c8b50826)) (q (w 0x21a445c88cd04b6 0xdcc4d38f369053 0x27b42ad8e190c42 0x1c00181650826) (w 0x2cc10f82069057 0x1ac1e680650ca6 0x23c4d3864b071a 0x2efc17240b387fa))) (q (q (w 0x284c46082e9003e 0x194c5a48b291bfa 0x19141bb80030c9e 0x121c05985371056) (w 0x10c408183fd0a72 0x40c04b85ac8167 0x119c03240978862 0xa6433a89d7199a)) (q (w 0x193c3298b291bfa 0x10c408180030c96 0x19141fe853906ee 0x81c0478096840f) (w 0x121c1c780b30afe 0x25e1fe85370a72 0x12043c7897d1e9d 0x23e040808f1602)))) (q (q (q (w 0x23c225864f0779 0x27b432988010c96 0xc04b86610b32 0x191426784310206) (w 0x14dc29c84871056 0x12a445a408f87fa 0x20ac04bc6450ca6 0x156c08a8539090e)) (q (w 0xff429b808f0ab2 0x200434c88b8811f 0x4c427b811f0ab2 0x9f42188103000e) (w 0x192c32785ab166e 0x23fa059c08f00f2 0x17b400f893f057e 0x2cdc13e80b30afe))) (q (q (w 0x193c32985ab116a 0xe3c1c8864b0c8a 0x4c427b811f0006 0x40c0478079000e) (w 0x157c48140b38862 0x257a08ac9051216 0x1e3c42484b9028e 0x9f408a831d0f02)) (q (w 0x22d46f48b370d22 0x192c32985ab0c8a 0x13dc29d8413023e 0x2cc56c8801000e) (w 0x10c4081807907fa 0x1e6327808f0262 0x2d2047c801012d 0x13c41e384730856))))) (q (q (q (q (w 0x14c047816509b6 0xddc2d9405380b2 0xff400380030a72 0x7c460405980f2) (w 0x25e3278058811f 0x162029c65300a6 0x14c329864f0262 0x16670c873c80a7)) (q (w 0xcbc0fd806d011d 0x1660018059066a 0x164036c4d30719 0x193c1bb80031652) (w 0x1f9c70e84a50c8a 0x52409b83fd0a6e 0x14e329807900a6 0x15643228c97011d))) (q (q (w 0x4dc50785370c9e 0x1e41fe80030292 0x23e04b805980a6 0x193c00380030b65) (w 0x14c41bb805900f2 0x9743ef407987fa 0x231c46088b91136 0x4c403c85590c8a)) (q (w 0x16402988b5011e 0x1f0444d40538ca6 0x14f43cc8071119a 0x14dc2ac855b09e2) (w 0x22d41fe86451606 0xaa446040598ca6 0x21a4463889713d2 0x38641fe85370a76)))) (q (q (q (w 0x25844ab405980b2 0x1c64ac88ef1206 0x14e202cc64500b1 0x193c036407987fa) (w 0x1e41fe8003098e 0x1661fe853700b2 0x230444d87251199 0xe8c00684a680db)) (q (w 0x1f2c12c88bd1656 0xe9c35880cf0432 0x23a42a286bb112e 0x22e446381ed033a) (w 0x16ac45b88c51186 0x14c020864b0c8a 0x4dc08f8653116a 0x14d2029c64f00b2))) (q (q (w 0xbc47340599f06 0x2b43dc889680f3 0x96c0428240811f 0x38a43fb8478812f) (w 0x199c0c282e0815b 0xbfc38d40b39e3e 0x17dc3448a130696 0x22f2067c0a70f1e)) (q (w 0x1a443d841158e02 0x7c20a4c983139e 0x12c18e418587ce 0xdec18d404b8636) (w 0x14f43bc872d0fe2 0x1f220f8c2890a7e 0x247c44b4207848e 0x25a4478421f873a)))))) (q (q (q (q (q (w 0x96607e8210848f 0x1bf2154c5011105 0x14ec00b431d8fba 0x10f42078662802f) (w 0xdde44b87b9089e 0x394a1c6c5410dfd 0x1de429f43919b62 0x23c14b89fe877b)) (q (w 0x7cc0048a8107f6 0x11ac212841b0b32 0x266c05780b90102 0xdc27f897b00ee) (w 0xf3607d8b94811f 0x14f21f3c2890e6d 0xff649f88ff1f5a 0x103e05b8427015d))) (q (q (w 0x106e20984fb04d1 0x188470c807912f5 0x219c0b287350836 0x36e06d8c9280f3) (w 0x1e620980791cca 0x136c215c7911925 0x1672233ce1d0c42 0x3902239c46702ca)) (q (w 0x10bc30884ab1b96 0x8c61787410a5e 0xf40c84481804a 0x231c32082750ec6) (w 0x8c07d87410902 0x8ac0538815004a 0x1db4617852f085e 0x232c04988bb0a7a)))) (q (q (q (w 0x22d409980790a02 0x2c404082530122 0x25ec03b80b908ce 0x1884017816509b6) (w 0x34da240c4731c32 0x14bc21784810cde 0x2e42808467185e 0x136c4bd80770162)) (q (w 0x3864310802f02ca 0x9e4466448188e6 0x24c41ac88c7118a 0x231a253c33509b6) (w 0x337c1fe83db040a 0x24a444b8b550f72 0x89c0c88275094e 0x1204339815f01c2))) (q (q (w 0x24c12988b51176 0x2c405c80810122 0x13fc4bd88cb00ee 0x119c03c81650a02) (w 0x188470c802f09b6 0x2a640af407988e6 0xb0c0b142058172 0x644070803d079a)) (q (w 0x140407d805104ea 0x1dc0b2802f0172 0x13ec70c84db12f6 0x50410288d68587) (w 0x267c00280030af2 0x59405880910172 0x81670c84db00ee 0x67412183ef0ecd))))) (q (q (q (q (w 0x22e21e6c0810b9a 0x8ac31d863f181e 0x14f4222842f0eda 0x19242e488c50812) (w 0x81445b83cd1186 0xfcc1618d37118e 0x140018c2f03e6 0x20428088cb00f2)) (q (w 0x2e412980250046 0x2c40498091116a 0x25ec03b8165005e 0x153c27d8e1909b6) (w 0x24627d8e1880f3 0x7441e340938152 0x24c01781f38c42 0x9e01388c6840b))) (q (q (w 0x644136811b1169 0x18840b2811d01c2 0x89c4938e1909b6 0x59401283b5081e) (w 0x140407d8205089a 0x188427a8ad312f6 0x9603c841b1c32 0x47620d8c570c41)) (q (w 0x1b24115c37f03c1 0x232c226826d8b9a 0x13d456988c70a02 0x1e420d8e190c42) (w 0x167c33489748587 0x20401185f30b92 0x24a41b0840f0316 0x56c46280e10c26)))) (q (q (q (w 0x11340b281410c92 0x14041e784db040a 0x231c4d388bb084e 0x233470c84f515a6) (w 0x1bac16188c30006 0x1403c8b0f084a 0x106c310897b004a 0x1cd413c8dba804b)) (q (w 0x233416188c3004a 0x14044658b0f0dd6 0x231c4bd84251342 0x386431084f515a6) (w 0x9619a841b00f2 0x172c053883708e9 0x140446581b10b92 0x13bc222841b0c42))) (q (q (w 0x64413b88c3076a 0xb1c596844106ba 0x3ec26d80250d22 0x2b4c46385011196) (w 0x106c70c862109ea 0x97444e402580f2 0x192432888c5116a 0x232c226826d1186)) (q (w 0x386456988c70a02 0xd64466807909ea 0x106c26d80250c42 0x225c3eb8320804b) (w 0x123432488c507c6 0x9b446183b509de 0x3ec2268e7b117e 0x231c4d085011196))))))))) (q (q (q (q (q (q (q (q (w 0x13d44d388bb15a6 0x59458780251c32 0x136c03c897b084e 0x237a07dc41b0c42) (w 0x6dc24688b707ce 0x172c1da8741023a 0x1a4c13684751186 0x29c46688370a42)) (q (w 0x229439a84eb0dea 0x940b180e101f6 0x26842138425118e 0x13d44bd88cb15a6) (w 0x136c70c8b0f0a02 0x1e4226841b0c42 0x14ca012c1650006 0x2203cc4b1025a))) (q (q (w 0x136c01280791b8e 0x233203cc4db01b6 0x136c258812d04c6 0x7343a0865481b7) (w 0x2b4c1e883c91852 0x64401c80b1015e 0x3840718eff072a 0xffc02e83f700b2)) (q (w 0x1ac03080530262 0x36c46680090aca 0x136c310802502ca 0x24a2057c0791c32) (w 0x1ac1ea815f01c2 0x18841fb897a81b7 0x57415e826a81f7 0x37c25880d90856)))) (q (q (q (w 0x940b280fb0012 0x27dc36984db0c42 0x9426d8079015e 0x1e413484fb00f3) (w 0xf1c50c84f0815f 0x90a03cc079015e 0x1ee43b6843f0b8a 0x36ea057c8970a7a)) (q (w 0x22ec22683970542 0xf2401283bb117e 0xa5c21b40d980f2 0x123445f8649118a) (w 0x231c13688c3119a 0x140446588cd067a 0x2b3c29340fb8c42 0x25b4115411d85e6))) (q (q (w 0x230c00f83650d92 0x188428088cb004a 0x1bc46268cb48283 0x3ec08e88b70282) (w 0x232c26d844d09de 0x38645698b0f0a02 0x18844bd842509ea 0xc44129856a81f7)) (q (w 0x56c179833511a2 0x3dc08688b7027a 0x59407d811301fa 0x22ec45c84db00f2) (w 0x2c3c28088cb01b2 0x106c310897b084e 0x3864235897a81b3 0x36620d80d90c42))))) (q (q (q (q (w 0x3ee1748e591461 0xb92086c0c91181 0x22b445b819301fa 0xba43488de91e8e) (w 0x1fd42e686c91306 0x16ac45a88c7106e 0x1914053853f118a 0x232c461864b0ca6)) (q (w 0x187c61d8aa4823b 0x125c06a85a102b6 0x192c00488c501be 0x47424684d300ae) (w 0x136c461839500ee 0x59427d84f509fe 0x24c0f98093004a 0x4766dc88b48127))) (q (q (w 0x22dc07e80ff0b65 0x39a4012864d05e6 0x230c05388370a9e 0x3fe46586930126) (w 0x4f6349833d096d 0x3fc0a0c641118d 0x3ec23b40ff919a 0xa0c18c88350b02)) (q (w 0xecc33e849504fa 0x168430c861b10d6 0x280c4128aed118a 0x4f407f88cb0d26) (w 0x20dc46688cb1092 0x24c45d88c3014e 0x106c45c8079117e 0x30a405a40fb8a9e)))) (q (q (q (w 0x37dc217835b11b2 0x17f40f68611116a 0x23142d083e310d6 0x22ec45f88b902ca) (w 0x3fe26d8e1900ee 0x30ec07f862b0a3d 0x3ec27a84ff12f6 0x136c4618a0315da)) (q (w 0x24c06c80790836 0x3dc1d640fb8a9e 0x1b241bf8dca81ff 0x10bc3088629118e) (w 0x232c053881507f2 0x237412983108363 0xcd408f80c91036 0xf8c19084e31182))) (q (q (w 0x5944bd81b1118a 0x230c44b87d7004a 0x123470c806b1196 0x22fc00c80d90f12) (w 0x3fc00488bb00f2 0x104c01280930a9e 0x1b6c45a41b181f6 0x2c41298c290102)) (q (w 0x1ac070810b0172 0x234408980b08217 0x3f445b810b02b6 0x230c004806b0362) (w 0x36401281651c32 0x3fc03c80190826 0x13ec049854f01f6 0x140431040938a9e)))))) (q (q (q (q (q (w 0x27fa049c09309f2 0x140446580fb867a 0x22e4466864f0032 0x14ec04980791876) (w 0x17f425f84a081ff 0x1f5c576815109c6 0x10bc30888971406 0x16a4462840907c6)) (q (w 0x47c05d80070b62 0x75a085c8bb117e 0x4f404f88cd0c62 0x280c45b8a2f1452) (w 0x594308822f0df2 0x230204fc335004a 0x225c3dc87d70582 0x42c04f842f07b6))) (q (q (w 0x232c27788bb072e 0x34c5ba88b9117e 0x13ec280811f01aa 0x3fc03b815b02c6) (w 0x59426c84ff072a 0x3dc00380d900f2 0x24406f809309ea 0x30a445a40918826)) (q (w 0x26bc13888b4813f 0x58c468892481ab 0x386426d816511b6 0x233407d801881ef) (w 0x3dc29d8c3b0c9e 0x22e427f809301b2 0x1ac28088cb00f2 0x136c01280910012)))) (q (q (q (w 0x85207bc4fb1c32 0x3ee26d853b1876 0x36c308862b1e81 0x28bc07d842f1036) (w 0x22e40b28a0315da 0x36e70c84db00d6 0x23143088253109d 0x64324842f1036)) (q (w 0x234445d88b501b6 0x2041b9805d011a 0x22fc45c809301b2 0x13d427f839500f2) (w 0x2403585011196 0x386426d80250122 0x23607b833509f6 0xf8c30880d50c75))) (q (q (w 0x184462811f085e 0x22fc00c864907aa 0x22ec70c84db00d6 0x1844126813c81ab) (w 0x1ac030842e81f7 0x22d2030ce1909b6 0x33d40a9865101b6 0x233406a80fb00c2)) (q (w 0xdc08b8227196a 0x193c05880b51176 0x1ac07b8335011a 0x22fc00483951196) (w 0x140426d8e191172 0x24427d84f509fe 0x36403c802502ca 0x3c62030c54f0126))))) (q (q (q (q (w 0x2401c83cf00ba 0x133c5b085c31926 0x5940998f8300b2 0x386426d8621004a) (w 0x37c285403980c2 0x9400484430256 0x1e626d862100c2 0x1e409782030665)) (q (w 0xb42046c06109b6 0x1b6c29e877d06fe 0x22d404088c3033a 0x1ac21d80650c92) (w 0x25ea048ce1909b6 0x23413e809107f2 0x142445b82030c42 0x18426d8079025e))) (q (q (w 0x64217897a811b 0x1c012806506e6 0x1e4035812f0072 0x3864310806109b6) (w 0x113412e83128123 0x22fc463863b0122 0x10ec45a808d118a 0x23341aa88bb0102)) (q (w 0xdcc00c88db06b2 0xe4003802500ca 0x386403c806b025e 0x2e2048c4db00c2) (w 0xdc0488ad304ea 0xd541a880e30322 0xdcc00c88db068a 0x1884012816500ca)))) (q (q (q (w 0x18409780070072 0x386426d807900d6 0x3841a8815880cb 0xa5c3bb88cc8123) (w 0x6446d833506b2 0x231c43c80e3134e 0x2c41298275089a 0x16c0c880371502)) (q (w 0x234462803903f6 0x4bc70c806b0122 0x18431084db00f2 0x38c43c409382ca) (w 0xdc0588401134e 0x38c41e8056816b 0x57c0ac80730032 0x17405a819106aa))) (q (q (w 0x234048809300ca 0xe403c812f00d6 0x136c310806102ca 0x4bc77d40399c32) (w 0x1d41aa824f0012 0x1884030802502ca 0x18202bce1909b6 0x22cc0474065865e)) (q (w 0xcd470c816501fa 0x232c26d806106b2 0x1ce01c86210a02 0x148203cc2751335) (w 0x22fc308838d147a 0x9e4462812307f6 0x232c0398079118e 0x59427f850112f6))))))) (q (q (q (q (q (q (w 0xdc09780070072 0x386431080570322 0x1841ac88cd066a 0x4bc048806509b6) (w 0x594030862109b6 0xe644e88cc800f 0xe5421188db06b2 0x21e446380e3079e)) (q (w 0x2c41298275089a 0x80c02d8a81118a 0x2440c88037000e 0x18840308165025e) (w 0x1e02b8e1909b6 0xdc4bf81d510f5 0x37c048815b0322 0x59400380090256))) (q (q (w 0x136c3108061004a 0x25ea003c0571c32 0x136c70c800700ee 0x58423b40078c42) (w 0x1e20d8006804b 0x28f444487031125 0x370201bc0070a02 0x86425940578c56)) (q (w 0x12bc25a81890b1e 0x1a746038d390f46 0x1c2c36a84ae80c3 0xbb423a806108be) (w 0x28bc40a883705ea 0x18650180a70dc6 0x100c0f282cd0635 0xdec3aa85510e36)))) (q (q (q (w 0x1db41bf82ef05d6 0x3c00885ee80cb 0x460fc88b4801f 0xe6a039c33d0bb5) (w 0x6743c582d704fa 0x5e00b84fc80f3 0x229a046c339047d 0x1c34461408f8aca)) (q (w 0x121c40740919176 0x22ec2c488be8127 0x182a058c8bd1186 0x18d42a484530f7e) (w 0x13f42ba87c70f6e 0x13ca05ac53f08f2 0xde40fa40b98a76 0xa5c07288cc81ab))) (q (q (w 0x36e22f857481b3 0xeca067cd4f019d 0x22fc46688c50932 0x5d2071c8bd146e) (w 0x29c3c7837101aa 0x123a06aca031402 0xcf41a440e5867a 0x1b207bc8cd052e)) (q (w 0x6b40dd406d8aaa 0x3d40968c7a81f7 0x3fe00484930546 0x179c1c182671dc9) (w 0x326c315868a8217 0x1d5c00941138a1e 0x45e12a81c48027 0xb42095cbe30b4d))))) (q (q (q (q (w 0x1794121412d84fa 0xc040b4412f848a 0x14f408b8370827b 0x5462b78d00822f) (w 0x54e17c8723108d 0x5f403a8f2b1d55 0xcdc132801280eb 0x3e7a009c2d30672)) (q (w 0x15641b480991726 0x60c68080a88133 0x2254447415982ca 0x57e11888b482b7) (w 0x1e6c0b0c2e90d91 0x40608087890e66 0xe920b1c28d1591 0x1f8400941699ba2))) (q (q (w 0x23b4144876905e6 0x1de4053878f1296 0x186c2ff40138a7e 0x3ae438841b183d2) (w 0x20cc35283190bfe 0xcdc19c87231022 0x2b20dbc53f14fe 0x284c0db81c70382)) (q (w 0x8220e0c5a10eea 0xde46e584bb043a 0x7162e682fb05fe 0x11ba0d2c1810349) (w 0x17341c1879312e6 0x75629d89fe839b 0x75e37887db0ddd 0x60423f8b43178d)))) (q (q (q (w 0x7a62b7846103a2 0x2f5a047c559011d 0xcd40eb41f3883e 0x7d6230888483af) (w 0x5867c181611a59 0x920fcc34b0d11 0x12ea012c2fb0d3e 0x167422686c906fe)) (q (w 0x7ee2e681650ade 0x8161778265070d 0x48a104c057192d 0x1bec4a841238262) (w 0x2f5c66386ea8263 0x19f43408691091a 0x5b62b2816c842b 0x172c10cc3970e81))) (q (q (w 0x2d0c244421d8326 0xcfc2cd422b8b3a 0xd7c103422f8506 0xf843de846c8463) (w 0x184c5bb854116fa 0x225c3eb80a7102a 0x8c41d18aa2847f 0x207c2e8828b0502)) (q (w 0x24040ce88c905ae 0x1fd43bc890311ca 0x3404542318a7e 0x93e2aa8574849b) (w 0x98e2aa82970cc5 0x4ac07880790795 0xe743c585570ace 0x14f43be85f5033a)))))) (q (q (q (q (q (w 0x220a132c53f0fea 0x169438842698086 0x2fac219839d0fda 0x2e1c2ba814d016a) (w 0x2d20a6c89713d2 0xa9c2f640b5828a 0x68c388426b8c4a 0x14fc53f8681091a)) (q (w 0x9b65028ac28347 0x9c65818bb70db5 0xc213ac6111965 0x52c70b81c91a06) (w 0x72632884468063 0x22d20d9c1b31169 0x8d432a41ff83fe 0x92e12588b48507))) (q (q (w 0x22d2146c2350b09 0x28cc45a42a18ba6 0xb0668a88b4854f 0x1c62161c2351751) (w 0x8d43ac42c7846a 0xc4e11a8b8885f3 0x2a7218cc2350fd5 0x8d43674321846a)) (q (w 0x20e04188b4867f 0x2112034c0691169 0x8d44de4345846a 0xd5611a89a886a3) (w 0x22d21adc4d71169 0x8d440e4095812a 0xb2616488b486bb 0x22d21b0c2351095)))) (q (q (q (w 0x8d414242298452 0x8d611a862e850b 0x22d20dac1b51169 0x17ec45a43659476) (w 0xe6e26488b4871b 0x22d20a7c14f1169 0x1c45e41018202 0x2940518242874b)) (q (w 0x2961328ca48147 0x6c41a08aa50b49 0x36ec30989c90312 0x17644248beb0fda) (w 0x18405388070bae 0x16c445d85f10f06 0x18646588cd118e 0x99646e86c9118d))) (q (q (w 0xd0646588c30596 0xe9425184bf139d 0x1f144f486fd08e2 0x11bc41b8841148a) (w 0x19041a043ad8b9a 0xed619e87748767 0xc421ddc56700c9 0x4fa1e4c34b04aa)) (q (w 0x7a4434803b08b6 0xcec5ad889b08aa 0x231c2e681cd066a 0xf3636488c28797) (w 0x826104855d0031 0x1ab21e7c11f0a6d 0x15cc02b43d1866a 0x3c433f40579936))))) (q (q (q (q (w 0xf560ce82d70ace 0x1b6c372804709a9 0xf542d143e19202 0xad41f082890672) (w 0x9743f482050efe 0x1df43b680a70f1e 0xf5629f8a7f0a7a 0xcd417486b51599)) (q (w 0xf9e77487e90efe 0xcd4174854d0d59 0xda1f7c7e90efe 0xf5445e40378596) (w 0x1af45e8877f006e 0xde053878f0da6 0x22f42b380f10e25 0x155c17888930a02))) (q (q (w 0x91c43282d70806 0x252c4828201122e 0x1df43b682cb006e 0x18ac22440378a7a) (w 0x91e3f483ef066a 0x91c136c26d1295 0x8b42cf8209117a 0x17d4165864b006e)) (q (w 0xecc6f2853f0fea 0x8267a488c2806f 0x84c0fb80bf119d 0xb4416a8047001a) (w 0x67436d86e510ca 0xcdc0ca85a283ef 0x2404144833910ca 0x91e12e842103ee)))) (q (q (q (w 0xfce18d81e50b45 0x326c174804305f9 0x1082021c3a50d0e 0x2f2a0fbc25d03ee) (w 0x23fc47c87c304ea 0x7943d682d684eb 0xbac13a82890ace 0x11c0f181f705de)) (q (w 0x17d40ce86db0dca 0xfca13ac25d09a2 0x91c1bd82ef05d6 0x17d413a89010512) (w 0xe9436983b30d7a 0x245c1dd886484eb 0xb2c13a89050402 0x1db405388150f1e))) (q (q (w 0x1ee429e872d0efa 0x379429f8a7f112e 0x8063258037074a 0x14fc3fa878b1175) (w 0x143c61d4275874a 0x1f0c17e86111b82 0x24f40cf891302ee 0x167c053881504ea)) (q (w 0x9b41d982cb045a 0x192c100822d0b3e 0x14fc3fa8037074a 0xde1d982cb1bca) (w 0xf1a0bbc50d1105 0x67e58c80a917ce 0xf5441142018a1a 0xecc36986bd0bea)))))))) (q (q (q (q (q (q (q (w 0x8b66f28037118e 0x1fa410282eb07c1 0x1e3c482839904ba 0x9b629e876d014e) (w 0x159c16b800d0e25 0x168c38d819d0db6 0xbac025831b03ca 0x974123837b05de)) (q (w 0x8b2006c289074a 0x7961d980370402 0x3ba4116c3ed1631 0xde1d9803703ca) (w 0xdc2fa80d51199 0x61c46340d59172 0x3541368037030f 0x140445e40d58bea))) (q (q (w 0x2f441ea889903cb 0x29c3c786bd0f2a 0x159c03288ba848f 0x22e4104819d0c96) (w 0x1df406a83a51186 0x1966f2853d0e5a 0x159c078804b0e25 0x230206ac40305ae)) (q (w 0x61c45c420984c6 0xde01b8de504c7 0x1cc2148a191105 0x22e2039c8cd067a) (w 0xe9403288c3014a 0xb5201bcde5006e 0x190401b4065817e 0x29601f830e806f)))) (q (q (q (w 0x3bc078873f0251 0x1cb428886990096 0x1414441404b8a7a 0x1cb418a87a68253) (w 0x9b619e87990efa 0x9d6078819b05ad 0xda17ec25d0969 0x64c10c40378c92)) (q (w 0x90c10e843e8433 0xc566bc84c0843b 0xcf40dd837f0095 0x3cd4349869b118e) (w 0x14fc53f85a10cfa 0x8520ddc3a50512 0x22fc0dd88cd02da 0x168414481431e6a))) (q (q (w 0x231446188b909b6 0x14fc53f8315074a 0x4c4a7416d806e 0x39b401b88c48377) (w 0x14fc53f8559042a 0x22e4144816d006e 0x233419e8428842b 0x29c3c78072862b)) (q (w 0x1ce10a88b902da 0x232a0a8c18102a1 0x1f210ac2cb04ca 0x1f629f8a7f0512) (w 0x6ee16582150375 0x22e40dd84f900f9 0x1ce01b816d00e6 0x22e203ec3350349))))) (q (q (q (q (w 0x59404c83a50052 0x5b401b853f14fe 0x173c062402980e6 0x1be458283df0342) (w 0xcf43e785ef0b72 0x22ec4668761030a 0x29c42485a10d02 0xe945018aed0fea)) (q (w 0x231c29f8a7f0512 0x22e46bc88c51186 0xa601b80730052 0x2a8c3a7828b11a5) (w 0x1fec109800f00e7 0x17440a382eb025e 0x24141cc819d0b9a 0x240446a88c91206))) (q (q (w 0x1db4053878f0596 0x14fc53f87f50a7a 0x792062c029006e 0xa44a9889107aa) (w 0x2f444ab86bd006e 0x29c3c789530fc2 0x21920b6c0370052 0x166c0ce891906f2)) (q (w 0x3cbc54341a18512 0x6240cd86111e86 0x1dfc10287fb05b6 0x252c0098a5d04ba) (w 0xcd419b83390342 0x5b40f688e90b36 0x1e3c16580c50512 0x1df43b680a7102a)))) (q (q (q (w 0x4e36980290a7a 0x2a8c34082b30c3d 0x3c407787fb09ba 0x8c40ce8ac30ba2) (w 0x23544648903120a 0x14f43b682cb1202 0xdc29f8a7f0fea 0xbcc0fb40c58052)) (q (w 0x1e3c4a98949001a 0x1cb43be876d014e 0xdc29f8a7f0a7a 0xe9406286d30052) (w 0x684461400d8026 0x4c1d280c5001a 0xa429e877d0eda 0x20422588f8801b))) (q (q (w 0xe5c1ed8439089a 0x2b0c3e7852d025e 0x240c482890b033a 0x29c40a890111aa) (w 0x14fc3fa853d0eda 0xa401b8a0315da 0x91c0384013801a 0x29c3c782cb12a6)) (q (w 0x4c0068029006e 0x7b40d0813080e3 0x3541d240c58512 0x1c4136833d033a) (w 0xa2406289591292 0x1cb4014800d0026 0xdc29e876d0efa 0x32009cfa1001b)))))) (q (q (q (q (q (w 0xc7445d400d8c9e 0x231c053800d1182 0x1e3c5e88176801b 0xb2c15588c7014e) (w 0xb6a006c013001a 0x122a014c6130696 0x341c0ae84cb01be 0x65455040718aca)) (q (w 0x1fec19b833901de 0x23a42cd804503e2 0x1db4462896f03da 0x14f43be828904ea) (w 0x231c12e83a5006e 0x3600680131172 0x189413582bd0d65 0x4e00680370596))) (q (q (w 0x18444f481091b81 0x3160a387290f2e 0x112429d86110fc9 0x31606283350d5a) (w 0xbac1a5881505b5 0x9743bf87e9014e 0x3c1c35340d58fc2 0x1dfc3f4845f05de)) (q (w 0x36d206fc25d113a 0xcd4369834f041e 0x4be22e813a8213 0x30ec2b985e30085) (w 0x3ba47948cb50d5a 0x116c2fc843c8087 0x4c604b8715010a 0xd020a3c4c31069)))) (q (q (q (w 0x1964385415d9f42 0x16943518df10986 0x1c6c3a78753105e 0x176429383370672) (w 0x232c46e8f250842 0x20dc3c782cb1182 0x5745018aed014e 0xd042d886d31172)) (q (w 0x231c01b88c5001a 0x4c7d085aa82bb 0x5de0ae803702db 0x230446380c51175) (w 0xe0416686b0818b 0xcd43da827f0436 0x37c430884110892 0x1c443c7872d15da))) (q (q (w 0x7b4053853d1406 0x4c2cf8177118a 0x3401b86d302ba 0x2b5409c415d9172) (w 0x4e645c80a70f1e 0x193c1a0417782ba 0x62403088c08313 0x5dc0ae88b90682)) (q (w 0x5de0ae88cc80c3 0x1af40d6865d0ae9 0x1dd417588c706e2 0x5dc0068061067a) (w 0x12a0bbc8c11172 0x22741bf81ad04fe 0x184c1a4858f0a82 0x231c1d2833d02e2))))) (q (q (q (q (w 0x1af446088c5119a 0x3445c815d00c2 0x1212025c177006e 0x22e41f5811903d2) (w 0xb2c01b800d0a4a 0x18601b816d0096 0x4e20aec3b51199 0x394462413980c2)) (q (w 0x340b6c8cd118e 0x1af401b80611172 0xb2c15540618272 0xba4134413980c2) (w 0x13e42868687117a 0x3400985ab0b82 0x4e4009c0370096 0x18603088b9030e))) (q (q (w 0x8ac34884251791 0x149c0ac8b430b3a 0x2374465856f03d2 0x149403081650826) (w 0x12c1658037001a 0x175c37140138026 0x130c6438c610f4a 0x16c4130870f19d6)) (q (w 0x320419e8025160a 0x231446683cd083a 0xb2c46e88cb118e 0x280c5178aed1172) (w 0xdc05388370f1e 0x9fc4878510804b 0x184c38780fb056e 0x231c46688c5067a)))) (q (q (q (w 0x3416580250d7a 0x184003804b1172 0x3764006c0370026 0xb2c46e80168027) (w 0xf3c29140259196 0x180435d88bb07b6 0x1bbc30883350c8a 0x33429386910dd6)) (q (w 0xb2c46e88c1004a 0x2bb445c81ed1196 0x3400988c51406 0x15bc7514025806e) (w 0x1ea4025c8691136 0x25c0254061958e 0x191445f88bb0752 0x94030816506d2))) (q (q (w 0x29c29e878f0eda 0x237446588c503da 0x3401b82cb1172 0x154440640258026) (w 0x166c6a78287059a 0xbac29e876d0d12 0x18663185de8097 0x25e0f382550dc9)) (q (w 0x241a07dc55d09cd 0x294006403f807e 0x95c4e34025804a 0x284c16882d5068e) (w 0x1df4053878f0706 0x9446641398a7a 0x231402588ba82b3 0x12c322800c8097))))))) (q (q (w 0x1e3c0ac833d02ea 0x4c45c8037014e 0xb542a8824c8097 0xdfc1438d4f008a) (w 0xdbc0ce83a70d76 0x28419e87af0df6 0x1df470c88cd1186 0x4c0f6853d0e5a)) (q (w 0xdc01288c51172 0x88409440378096 0x1df400688cb1186 0x4c01b83a50a7a) (w 0x34018804b0826 0xdc0258165004a 0x27 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,220453289410566),(3,1761313),(6,16107651127),(7,517972787932028935),(8,102815948431406),(9,15436562487),(11,1139477232688234528),(12,995415378846400626),(13,963884132261617799),(15,9150666050926625734753),(16,136903090692231),(19,113648325319812956455591992),(20,61147023404446352143336129904047980592),(21,896319142465953906),(25,1008920128266493985),(26,4464621029773363380249),(28,1134969235685638192),(29,16107307057),(30,55315034689386229911437448),(31,139104395132983),(33,5132066193687167667874672845185057),(39,1139539913442287831),(40,72845455256526777952116872),(41,14698537099),(42,1121499123901980838),(43,9335174026807401980018),(44,990912328974418034),(47,846779546564911218),(48,36271907132028932963270696),(50,11437233557519047376915),(51,1121520016166199329),(52,5111635216467800313120342752149550),(54,76171182081796595289694240),(55,75262126214058377735159947),(56,5131991912145547659635698408038515),(57,33798608172834084827045338062267115496124772057094),(58,596753294007457792766359249038),(60,7261870192064704909931283600498710),(61,74961665921338913093902471),(62,76473413581746694285041725),(63,71031328720404924974973062),(65,7932924208294592069678),(69,2877773149089082458118),(70,50180425797706665224329715836525076522),(71,1139532216457232412),(72,126457662332950),(73,1121520566727778418),(74,102814068359201),(75,11142315362309238022189),(76,9335106467319594090611),(77,1859630),(78,188022327492678),(79,98967925956654),(81,11142198237931459846161),(82,139104932995127),(83,413),(84,10201727009),(85,8338910223695779127410),(86,517972787999858726),(87,3245544581513081584834207688212494),(88,1035947775425626227),(89,846779546632380530),(90,37783138157502965400256544),(92,15034196000),(98,626472924366119504719546540064),(100,1035928528602734689),(101,963870386016804943),(102,1139543211910078497),(103,14315236417675976892448),(106,37783101313562658608635936),(107,950359589014364275),(108,76170591758913507569393696),(109,62128917127200),(110,1585333595798110240),(111,37783101309056310202196000),(113,76170960693850508305948751),(114,37783359595007339110293536),(118,842273747042017394),(123,9298167939320496611387),(125,9335174030109829611634),(127,66195440839381188409868402),(128,2564882459782157743283722497386442398364393518),(129,102816619053134),(130,1585335794820972573),(132,5132053817007226410688518497304604),(133,96723215973965198516518944),(134,1035951071879544953),(135,9335065931623674618007),(137,9335174026811562729586),(138,103371644061227081167429654),(139,309519466421079116569389645856),(140,136351656149024),(141,1117024664418910255),(142,80274080784430),(144,9335174030110500429938),(145,986401031759044747),(146,1053962173397303378),(147,2139948428184489377798),(149,4206335084793312657414),(150,1396214294534086694),(151,2535600816102105202746825281765416),(152,911224825362320089969479507985),(156,2535583468316906537168282895826976),(157,309521583996839002460630941736),(158,1441218405171699737),(159,4169432579003828797472),(160,1925232),(162,68725987041312),(163,299616854461565931801964609580),(164,7627032830268672713277070407032911),(165,1121528813467205789),(166,20771641887984023668058399041883815968),(167,6383339152709354840110),(168,1139534414675681425),(169,7139717694814575302245931530059801),(170,62871116281940435107168392),(171,6936696433976766726171),(173,579425459663894030720105799722),(174,138542424981536),(175,792724803412148267),(176,38219747258896014386414906490118611047),(177,2332732137901609417499431710023690),(179,1585403423309398048),(180,212949263467218823329530314758),(181,9335110950026084720754),(182,76171182126785309744521248),(183,136354474885152),(185,4169401053256681381920),(186,1441220604195176480),(193,123708950945945),(194,13355924648407215857675),(195,1135039051452506144),(204,13208413748962376736809),(207,136904298397729),(209,66194370739048437453832234),(210,76473413581746696365514897),(211,129205167022126),(212,34155991682703462462791694),(213,60150102410084754279964678472482504744),(216,13356005718149585920045),(217,100616522227758),(218,824250549150687278),(219,60150082125198666234387637052639764520),(220,120410953392282),(222,824258247879999602),(224,60150082125198666234387639801284591648),(225,4612167953621134778447),(226,911161350079068966706804662329),(228,91282754872029203498746000),(230,4464621029224480178208),(231,1139531115805499549),(232,123709487816849),(233,14026547232),(234,995364245246730300),(235,931042140053053872351306637373),(236,9187518983037898793074),(237,71031291813405979613388946),(238,626472924402940925382088851629),(239,25841274978329),(240,62129386946608),(244,9335169517713907490961),(249,76473561182727483963441355),(250,9335169517711894126649),(251,53175408126124311449108911534423597103),(252,68722698330144),(253,911200341773872472459888615457),(255,102815813951534),(256,16711950369),(259,307043890308155370335036063782),(260,9298240000220116664352),(262,9335043406478376927403),(264,16644243513),(268,1044962114861064231),(269,4575283464424284102703),(270,55501394683683599139538171311887343630),(271,463918595677175822),(272,93696215596118192817561625),(273,1121496924475826326),(274,1139534413333717165),(276,9335065914029139451950),(278,1139547611298881761),(279,4612203991212367454255),(281,1139531660124225561),(282,11142482000992471924750),(287,20771479611374824978884572582181421062),(288,1360113478899417102),(289,1360113478899384334),(290,1360112928808026126),(292,117659959230487),(293,11476983854),(295,131955220553760),(296,792727004046802990),(300,1117010917370028089),(303,896306371543924372040243961903),(305,1135039059975331872),(311,12322933991431280402446),(312,8855364976075572961327),(315,66528239034471),(316,4612231017211802509372),(317,120410617741466),(321,1080992568866095151),(322,5111781309110353287455068073639983),(326,69520134538887692943245359),(328,36272091640008663909163026),(331,138553499271261),(332,100617462112370),(334,132503701987442),(336,6899902023371278147630),(337,100617327632498),(338,102816350888050),(339,824256598612434990),(340,16711868440),(341,1117024661197414432),(344,34456636623030742931537938),(349,626472924144785604036578148466),(351,481917599077490714),(352,968374537145081902),(353,8486331036855090610223),(354,435807185773817442327222927495),(355,69520134534365949092315183),(356,435807185773817442327222870062),(359,1378133375638200343),(360,1396146674501828646),(361,1441218405239021600),(362,1396146674501730326),(363,1396146124410372118),(366,1121523313090437255),(379,1747449987975569480),(380,8486344547652093501487),(382,1657386792527921199),(385,36269877760486248263516184),(387,1121499123834781831),(391,139104932995244),(392,4026990640),(393,1035925232282550319),(394,11807051246231269892128),(396,126455045496879),(398,1855545175393820704),(399,12766200854575686836250),(400,8633918497493259206703),(415,8633846428353745231919),(417,139103322218529),(418,8633923006042299793455),(420,563012083009683516),(424,8634062628076712517679),(426,1053939631060500527),(429,986391134677852206),(430,70729097265501268687601711),(431,4612203994514123972650),(432,69520134538887691735285807),(433,66528238559257),(434,842267148361449518),(437,10994750418568285085706),(438,1139534415481421978),(440,68723436552224),(441,8265073670418691309601),(442,2213825487468602114080),(443,436892599731879950),(448,175925887434800),(449,175925887434784),(450,9298276030114432434290),(451,175925618933792),(452,104580717454789898616406075),(453,500937519657846371587328445181204653269039),(454,6936818029516498550830),(456,9298276038360434098290),(461,123157852045345),(463,12619077196526933065735),(466,704545),(467,463901001343385614),(469,9335174026259458310258),(470,2454453846526764058291400006557752),(471,1103481976277581939),(472,1139547609016713330),(475,842266599142613106),(478,311),(480,34760565381073707878440974),(483,10470228001),(484,68723235217453),(485,2821381867603513356322633261421655924939358240),(488,1139547609687277629),(489,59485386977857125768472550465236992038),(491,842258351462817825),(492,1121520564580032626),(494,131951059468320),(498,8634067138824709456076),(499,5132066191571326370296726236291104),(501,1117024661198209056),(503,626472923406798690316500459552),(504,544997682620997665),(506,581898015048859899945064489075),(515,15100747921),(517,123705528360993),(518,1630361895557537869),(521,1277985),(522,63145794518837056316774199828863746096),(523,15100772385),(524,79724190720046),(526,1441290431706366000),(528,1441214007192518703),(534,72544293987523164351414387),(538,9150666053128802877545),(543,1504246261309030414),(545,842271545871089778),(552,1837530776011939919),(555,4612194984015663063088),(560,139103321661585),(561,206716307144760),(562,124255217016946),(564,2029358041783033077782),(567,206716307046456),(572,424),(574,3506223),(577,13873068562593222656113),(585,120410684416114),(590,134704335839346),(591,886401642377635721902182293551),(597,1657386792527724592),(598,1139513522344140947),(601,1711436585126035516),(604,1711436585662906428),(608,131956429406240),(614,15053047625036465766440),(621,15033663521),(623,1540278906820018198),(624,188022327492630),(625,1558295504352788506),(626,68722698223645),(630,1121499123834757255),(632,10470162465),(638,6510313504),(641,1017928977057505394),(642,132506251927705),(648,30790016974870),(649,842273746773524594),(651,1540357530223042642),(653,544983387359035417),(656,68727597850680),(657,128657490829387),(658,9335133493865563725938),(659,8121122872),(660,8523418181985845297266),(662,13577366650333239574575),(670,432),(671,420),(673,9335065914028267380889),(677,1837521980522823709),(680,1751943688910684175),(682,131955220553809),(688,9187564045973415370897),(693,8264934056631018258465),(694,886401642377635721902182555727),(696,626472621396740794924316057715),(698,6510215200),(699,6863017558367844589683),(700,842273745229897842),(701,9003029041347177382002),(702,927827290380279867),(705,100949106403997718168330257),(707,1540294300586926150),(709,579422134970316159343226077299),(712,1139547061006073971),(713,3383355),(714,15168348274),(715,1441184319908610073),(717,481918149437308975),(727,136904298430497),(730,6863013045421294633075),(734,9335174030107010637969),(739,70730241089731879131857010),(749,32989040082969),(750,102816619323506),(752,134705007009907),(756,1441220603993653277),(758,1139547610090717298),(759,517972787932479526),(763,1441220608355901472),(770,1612345298024603689),(771,9335169526510470668403),(772,130305953980587),(773,103375628089504463476916294),(774,193520556703776),(783,63779392733266),(784,15033630753),(785,108208011521560239305146455),(786,1139547610090455154),(795,9335151492319476555933),(796,68725986557981),(799,11142315338119512449038),(803,6510313497),(813,32438814507037),(815,1099002568590942322),(817,53332488618016),(818,9335169526508390031475),(819,842274297670066290),(821,1099002566443196530),(822,747805852612901954708832616486),(827,842274297670320242),(828,623996741834566266351730892914),(833,9335169523759611019379),(834,626472622134709627167352127603),(836,4026925088),(838,76171477238698530349047922),(839,8486488680436113793171),(848,8670816494190054449266),(852,1062978718233084019),(853,76473708689116178658041971),(854,1139547609687883890),(855,108505704541429080116363312),(856,26391433527334),(857,9335174029561348718773),(858,9335174000970690699378),(859,76473745650164369412464754),(860,136904298438801),(861,481918149437284378),(864,1139534962821079154),(865,1121520564311597170),(866,8338910223695174844530),(867,623997044287575753677247668339),(868,66528037625912),(869,6125540256393235927987932551790632),(870,508963937799495697),(877,463901001410535438),(878,32989308600346),(879,2914855805465093472273),(880,34760565381070958293868591),(881,8121024568),(882,11142297321521979711530),(883,13577938677313427013680),(889,4464580496828504932390),(891,6936818045460960821362),(893,68723436568618),(898,6973707030560253460595),(899,544997684231667760),(900,76473745650164369412382834),(901,66526963794000),(902,56630687948822),(903,563013732679901244),(904,58830449360938),(906,1657386792527716369),(907,30789479956497),(910,34456525915544702910005266),(911,222652312666118),(912,224851335921670),(913,224853617901608),(915,1017933924591100018),(917,1067473522573025395),(918,3547451),(919,53330005327897),(920,7785363769252576936051),(921,569518312461471699435135221875),(923,63779392602162),(924,851280397144834163),(929,8154375214670621786268),(932,3350817),(933,216057524879400),(934,842273747041992818),(936,130872972157180921396854798),(941,62126433763345),(942,164380478373928),(943,138553095626845),(944,126457662332999),(948,66524144861216),(949,76473745587107379573063794),(950,3547439),(951,3186995),(952,213310893555784),(953,168776242905094),(954,4026990624),(956,3449143),(958,3547447),(959,62126165450784),(962,76473745654662473360932978),(963,1932170697804275794),(965,108202661326189092844003375),(966,136355885244595),(970,563012079788089376),(972,3547457),(974,563016480385097808),(975,218258695880776),(976,3318099),(978,224306009833544),(981,32342566095827116572925966),(985,63228026216470),(986,11585037196439035723823),(987,3481935),(988,3514703),(989,1139527816330846322),(993,13577312604388260962351),(995,3449175),(996,517973337956999210),(997,3514711),(998,1693422187489157176),(999,13356005721448725102666),(1000,3416411),(1001,846779546565034098),(1002,486447589735653418),(1003,3514715),(1004,255041945181199821217651351566),(1009,104580717454789895864901658),(1012,62126433886240),(1015,224308023312483),(1017,13577884581332616077360),(1018,3449191),(1019,3481959),(1020,1139513522210095258),(1021,1360149213027319846),(1023,945853786403782712),(1024,138550948626493),(1025,6899902032168378056819),(1026,12214804537),(1027,3481963),(1028,1053968764427460658),(1033,33853797224871843798065199),(1035,8080637785666051260531),(1036,1139547609687761010),(1040,990912328303599755),(1042,3416435),(1043,108208011521560239842902054),(1044,1135009370342809632),(1052,13873068562588793446456),(1053,986399382491603083),(1055,235851083202582),(1059,15054128499941815476256),(1065,8670956105778502656114),(1066,118209782145048),(1068,891425033308082321392344514600),(1069,824257699399393415),(1071,1657386792527724591),(1072,100616656707630),(1073,76473745587108477003858034),(1077,109412029908202684592807978),(1082,7708226811039945284971416212938800),(1088,13872514559911175979064),(1090,136351656902713),(1099,428),(1102,563012083009585200),(1105,109416420787241579843117103),(1111,9335174029561080242357),(1131,101167351849095),(1133,8265132240304329556001),(1134,16644489273),(1137,5132066196407472253557909258289267),(1139,7564079388915934544008),(1145,12765664862997775466522),(1155,139104395559032),(1158,1139534414541709485),(1169,9150638968851158327395),(1174,33853797224871843798065196),(1176,8670960626971792859293),(1190,936862535234707471),(1203,1139544862318100653),(1205,3383655),(1211,139104932995253),(1214,3383599),(1217,1693419988130340967),(1219,3088695),(1226,131951059804241),(1228,614090803521236687585284579360),(1241,1441214006924009504),(1243,1121520012408012934),(1249,1396182408629731366),(1253,13577348635934796931113),(1255,1540287703248683087),(1260,59847953079089831810809991),(1261,1013430325232271517),(1262,1139534414742790297),(1268,3514721),(1278,85768014356507),(1281,416),(1283,136351656050720),(1285,1139534414675706009),(1287,1139531116141191322),(1288,3481903),(1289,3758489632),(1291,3383607),(1292,123709756219537),(1293,188030649032726),(1296,134155586650226),(1301,139103053766856),(1303,3416445),(1307,128650578813027),(1308,1117010917370249273),(1317,1139514622124163105),(1333,842274297670213779),(1334,3481969),(1336,3383659),(1343,3449203),(1344,6494024117452704669832),(1346,64987400504012844940984455),(1360,1918659564040838266886),(1361,32340684347767820887670790),(1362,138555109056627),(1366,1117021357562339383),(1370,13651153631026661179442),(1374,131957099831405),(1377,13208332681418425950255),(1385,132505379938449),(1392,79170139185167),(1394,990912328639144083),(1398,3416427),(1409,131951059410991),(1418,15101255884),(1430,1135043461982617789),(1433,132506252378321),(1435,124258908258418),(1449,101716906573991),(1453,1139544861244612796),(1457,851278746333962378),(1475,12987052816778052313120),(1479,824251651682672790),(1480,100616656593031),(1484,109412398870107956040917039),(1499,113259361722383),(1503,9187577558973266985127),(1509,100949475365906288218857546),(1510,98416425255046),(1512,11806425144171730042905),(1515,9335151511563212128460),(1516,224858516987944),(1519,14631461015),(1528,4464621029224211669024),(1533,8634098644228005576842),(1543,1139544860908806301),(1566,37480832969660159670714408),(1567,132503232192657),(1577,1139514621117661341),(1586,6863017558368784269427),(1589,1058466873409495179),(1611,16711868620),(1612,12987070831177098764368),(1613,16711778457),(1617,1139539913106481325),(1621,17531343052985563827470346),(1623,9334894775043940892811),(1627,842273747646120104),(1635,130306826453197),(1640,4206335084795594637352),(1648,13651153627726985224245),(1650,1540294300586926102),(1669,1121530463137489065),(1678,990912328639144093),(1697,1139531114798727325),(1700,103916399558813),(1706,222104838873135),(1707,102816485294234),(1708,101717107900569),(1710,119861130453138),(1719,103366643761299),(1722,10403111055),(1724,1695790),(1743,1657386792259280913),(1747,8634062630277010899082),(1752,1974499),(1754,9335151511563211866284),(1757,1892458),(1760,1139547610761887858),(1771,139104395862189),(1772,1974318),(1778,1925166),(1780,134155586912370),(1784,13355929156955920621615),(1804,15033565217),(1806,123709890978007),(1812,13208386729564038815782),(1836,968375087236792473),(1838,1974350),(1841,1139540463198101692),(1854,515037464498629473723766415502),(1855,134154512908402),(1858,846779546565165170),(1860,891425031574052344718489354278),(1864,11437526291494759424041),(1865,14020088509750865256508),(1866,1121520016233332893),(1869,1892430),(1873,1085491220019650705),(1880,100615582834826),(1886,33798608172834084745915700856586253414964740284426),(1887,7261399777570449922909246547361830),(1888,103916131229862),(1903,102814740209692),(1905,1139543211641364653),(1908,139104933027954),(1912,3099395317540793491503),(1934,26297014516404308202872842),(1935,102816619585650),(1936,126447528566823),(1938,1693419987324903479),(1943,1139540462795194525),(1950,124259109585010),(1951,435803256654173686345998860422),(1954,936862535504150543),(1955,108203104088588605979025455),(1985,120410953375858),(2000,1892398),(2001,842273747645841542),(2003,9298212923639857995875)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563741 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65437181c70d61 0xf0c305402585ea 0x9546aa892d0f42 0xde5ec84cc8063) (w 0x3600986430019 0x231c45c80d91181 0x11600688b68027 0x1b9a025c1831135)) (q (w 0x1734278803b03f6 0x5b445c403b918e 0x436019810c81b3 0x1e9401684bd00f5) (w 0x36c01780f9150a 0x204460801f132a 0x64c31f861513ba 0xbf4226889b0e46))) (q (q (w 0xbfc35888150eda 0x196c19b83390422 0x29c29e85cd0e0e 0x1fa43bf818703da) (w 0x22e446288c304ba 0x192c6bc88c71196 0x282c1e3402d808a 0x4342e686e703f6)) (q (w 0x231c46588c304ba 0xb4053881502ca 0x19146bc864b008a 0x1db419b808c805b) (w 0x97429e87e90efe 0xb6327802c80f7 0x282c0548151078d 0x19c2d7408d82ca)))) (q (q (q (w 0x1844797889a80cf 0xcd445c88a30676 0x192c50187e915da 0x35e413188c71af2) (w 0x20941f48ebc81b7 0x1c4415a8339032e 0x284c34486b11406 0x22fc462825d03da)) (q (w 0x22e446388c3146e 0x192c01686bd0da6 0x4a086c0db1af2 0xf9a009c10d01b6) (w 0x1654151800900a6 0x231c3ca88cd0c4a 0x842d580131172 0x35e4325802d008a))) (q (q (w 0xa615a80288027 0x2415184930761 0x1ea06dc02100a6 0x22e446388c503da) (w 0x192c00680130b62 0x13e42bd40139af2 0x193c77485250b56 0x16c403d412981b6)) (q (w 0x544086818682a3 0x23140f688c7001a 0x43645c8d790c96 0x22e40868129030d) (w 0x192c022802d0026 0xd7c46340139af2 0x192c45c88c503da 0x1daa086c8cd1af2))))) (q (q (q (q (w 0x314a06dc0db0b2a 0x326c2878d0b0c6e 0x4a61868ee90d6a 0x3fe310805301fd) (w 0xc3446188e30219 0x1ac40c980450c42 0x4c45c88c503da 0x231c12e864b005a)) (q (w 0x3da086c64f1af2 0x231c00385ab01b6 0x8426d80ff118a 0xb4022810d0c9e) (w 0x19c45c864b0026 0x4e322802d0026 0x10fa010c33d022d 0x1302016c2430432))) (q (q (w 0x64c63240db8026 0x64c34785b481ef 0x23142b680ad117a 0x232c2e688bb1bca) (w 0x11e43fb88c71186 0x2c2056c013008a 0x232c02280ad0202 0x2b646380131186)) (q (w 0x9c3ba808f03ad 0x22f442a8301027a 0x16346f288c50ada 0x231c45d88cb01b6) (w 0x164c41b88150f1e 0x11e43fb88b91186 0x23e0568013008a 0x215409e81d11135)))) (q (q (q (w 0x2b4073808f022a 0x20543e58d9f10d2 0x164c44b85cd0f1e 0x232c45c88bb118e) (w 0x11400980db1186 0x2b600988ba811f 0x36a07fc5590629 0x436047810189f2)) (q (w 0x200208ac5ef1189 0xba4069877506da 0x16d4172873105ce 0x45e073870c81a7) (w 0xe742f7819301a6 0x379435c88c5015a 0xba407b40ad808a 0xf743b085ef115e))) (q (q (w 0x14f43cc88c5062a 0x22e405680d38026 0x1146f2810d117a 0x2b646180db011e) (w 0x1ae44fe8de50fc5 0x1f5c45e80db117e 0x23c009810d112e 0x379406940ad815a)) (q (w 0x22f402288b9015a 0x23e461808f021a 0x4c438857d0eb5 0x8441e5815c815b) (w 0x22ec465816101fa 0x188c2cf814881a7 0x20dc3e580d3117a 0x11e405388970fee)))))) (q (q (q (q (q (w 0x11446588b91176 0x34e04780db0026 0x22e40b6855910c5 0x36c35e80450d72) (w 0x24741e88688808b 0x245407282670ab6 0x1af40098871015a 0x5b43088dc0815b)) (q (w 0x29b435e88690e2a 0x22e405680ff08f2 0x36c29e8799008a 0x23c0698de50136) (w 0x26e0d982de808b 0x11646380451185 0x2b646582110d91 0x367c43480d3880e))) (q (q (w 0x231c23c85cd14da 0x4c06d88cb1176 0x3de292876a81cb 0x40407b86bd01b1) (w 0x1140728de50b56 0x11646180db011e 0x844047c40710d1 0x231c2e6877f0d9a)) (q (w 0x4c46588c31176 0x9ba06cc04501b6 0x21a43f982350b6e 0xcec44d86b9176e) (w 0x22ec463825d0fd2 0x28443db88b91186 0x36c06c847914da 0x3e84022c0450026)))) (q (q (q (w 0x1ec0f68dba81b3 0x36400688b90b62 0x21a2022c8c7008a 0x82c128407b8352) (w 0x27c0da82c91bca 0xf40028003023a 0x3445b80f9005e 0x155400f811b02ca)) (q (w 0x230431084db1c32 0x4c022800d116e 0x34c46140d99196 0x101c01d40d381b2) (w 0x379423c80ad14da 0x36446180451196 0x22ec5db807a81b3 0x36412e80d300f7))) (q (q (w 0xe943b088c30b9a 0x34e00988cb008a 0x1b2c17d83370621 0x7b40f086170bb2) (w 0x28447d0825d0f86 0x1924462847914da 0x232c00688c10aaa 0x16c400988bb1172)) (q (w 0x192406940d981a6 0xe0403e841c81b7 0x29c3c783c70422 0xcf443a407d808a) (w 0x1184466841d157a 0x1e3c7d0825d00fa 0x280c0538a6d145e 0x232c06c80db08f2))))) (q (q (q (q (w 0x72203ec0d31172 0x1f406d84791422 0x1f6463801301a6 0x64c069c11705c9) (w 0xc346f288c50bde 0x230c45d839d0c42 0x22dc03e8013074a 0xb9206cc00d008a)) (q (w 0xb9206dc0f90366 0xc3435b870900de 0x57a072c00d116e 0x9f414c86fb013e) (w 0x1a445df841905be 0x394466833d0e1e 0x36c45c80090832 0x37944628621061a))) (q (q (w 0x27e022800d116e 0x27c07a82a305c1 0x22dc310830d01b2 0x27e03e800d008a) (w 0x36618c83130ad5 0xc6406c8081015d 0x230c1ce81650326 0x2f2c46040af874a)) (q (w 0x188418680d281b3 0x18443e140d3874a 0x167c46088c50c1e 0x1fec2df81e303da) (w 0x4c45d839d1172 0x45c17140e5874a 0x3940c980d281ef 0x1fdc04f80d907b6)))) (q (q (q (w 0x11e45368a110f6e 0x22dc1d288bb1186 0x4c03e800d008a 0x34e35c85ae813f) (w 0x27e022807d013e 0x36670c850d0151 0x27a072c04500fa 0x3fe07288c71f42)) (q (w 0x231c0728649013d 0x1ac0ab82be8203 0x15dc070800904fa 0x64c3828c6505be) (w 0x40446281ed0ff6 0x39404f816505ba 0x188418688b909b6 0x284407f800d116e))) (q (q (w 0x1f402288c708f2 0x1cb419e87b480d7 0x23342cf8df11016 0x22dc31084db0252) (w 0x9f445c88c5001a 0x29c440a838a81c3 0x48c2e588bf04be 0x141c1dc83950b92)) (q (w 0x3d400480e10a1e 0x22e400382e505be 0x3fc18680131176 0x404462861305ba) (w 0x136c0358129119a 0x188407288c7013e 0x11403e800d116e 0x24287883a81c3))))))) (q (q (q (q (q (q (w 0x167c45f83db0e4e 0x2bb45cc825f0c02 0x3840c987fb0eca 0x40446281ed0c26) (w 0x4c45d88b905ba 0x1ac09488cd01fe 0x394463809f09b6 0x1f400688b70c42)) (q (w 0x1f407280d3008a 0x8c5c74045808a 0x74c02880b70322 0xbc07c803d187e) (w 0x11428288c10192 0xf600688b71196 0xf601e86430089 0x114751856f02b9))) (q (q (w 0x113c0a340519172 0x149c3718255066e 0x284c3ba816f09fa 0x1ae6ec88c11196) (w 0x22e402288c300a2 0xf410880131176 0x230a01ec0450c86 0x22ec45c804500d6)) (q (w 0x5f40c082110026 0xf60228643007a 0x5ba028cdd90089 0x21a445d88c108b2) (w 0x84438b406b8026 0x114028806b0a0a 0x13f201ec03d10d2 0x101c4608b870a96)))) (q (q (q (w 0x96c12a88690e46 0x1a244f482fb05fe 0xcec465847d0eea 0x84400988bb1172) (w 0xf444d833b0eea 0x1b7201ec0511172 0x90410f837d009a 0x1cec00081eb010e)) (q (w 0x1db44e780c101e6 0x11f429e870d0f96 0x32400583a5001a 0x3445b88cb1182) (w 0xf400988bb1172 0x608388c300a2 0x11400085050815 0x36c42bd4001807a))) (q (q (w 0x15a405885270d22 0xf1c1088ea30ab6 0x11400086210152 0x4c01e80071196) (w 0x30f2000c0450c86 0x6dc1ef859b055e 0x7b40e086050c06 0x83c4628a371146)) (q (w 0x195c369830f0c82 0x22ec45c86bd008a 0x1fdc5018aed1186 0x54a01ec01308f2) (w 0x1361b8817504aa 0x134466803d01f5 0x29c0ef89e90f1e 0x4c45d88b908fa))))) (q (q (q (q (w 0x11400080510552 0x13600084f91182 0x17bc035c18502c5 0x231451b822f0b36) (w 0xcf41b882550c82 0x22e4022803d119a 0x1d840288a0315da 0x230c00988bb0002)) (q (w 0xe2201ec04d117a 0x14ec2b086411456 0xc3c40c86330b7a 0x22e400080450026) (w 0x1f405a88cc80fb 0x1442c18869007a 0x22f43b088c31176 0x11e43db8a030fa2))) (q (q (w 0xc3a03ec013009a 0x33442df409f8242 0x95c0f682370b2e 0xdc4010888304aa) (w 0x27c41488cd080e 0x1f44608051007a 0x29c23c878f0fee 0x230c02688bd0ec2)) (q (w 0x114009800d1172 0x8602286430002 0xc3a01ec6410089 0x1ac2cd404d8b7a) (w 0x28dc2f7822f0362 0x233419e803d118a 0x11426d8e19009a 0x1d8446188bb1172)))) (q (q (q (w 0xe940098a0315da 0x80402880010042 0x11432180210002 0x1460668784809b) (w 0x30fc00e802302a9 0x1b0c07b88db0012 0xe9409185630e4e 0x3445b8621061a)) (q (w 0x11ec2098077071e 0x4c45d80d9008a 0x3a4c0e18290803b 0x9f4061801d117e) (w 0x16ac35d859b023e 0xcf4424803d118a 0x230c6ec88c1014e 0xe3c02888cd0c86))) (q (q (w 0x188445c8c9b0a0e 0x134209814b1176 0x1af40108165074a 0x114009800d0002) (w 0x3617d821a8003 0x2009cd5d0bd9 0xebc6da401d862e 0x253c1af89648043)) (q (w 0x10d455688808047 0x20dc477895712b2 0xd7c466403d814e 0x8e011895c808b) (w 0x13613c82d311ed 0xccc15080d71b4d 0x230a028c0011aae 0x16844a84045808a)))))) (q (q (q (q (q (w 0x231402288c680d7 0x1de14a8000808b 0x203ec29b0001 0x7f4000409f86a6) (w 0x30e1018000816f 0x2069c1a70001 0x4dc00040d78886 0x38609a800081b3)) (q (w 0x2072c1330001 0xc9400040f38652 0x3de195800081eb 0x207dc32f0001) (w 0xcb400040ff8662 0x4361ac80008203 0xa4a08bc3330001 0x74147411d803a))) (q (q (w 0x48e78f80008243 0x2008c0110001 0xa94000412983fe 0x4d614f80008267) (w 0x209bc3230001 0xc9c000413d86ae 0x5265358000828f 0x20a8c5030001)) (q (w 0x31ac00041558a26 0x566146800082af 0x20aecca30001 0xedc000415f95ca) (w 0x58e6b7800082c3 0x20b6c3d90001 0x74167416f8542 0x5d668e800082e3)))) (q (q (q (w 0x20bbcd430001 0x19ac000417d996e 0x61600e8caa8303 0x20c3ce850001) (w 0x19e400041898cee 0x66e00e866c832f 0x20d0c7f90001 0x7409341a78d42)) (q (w 0x6a66a48000824f 0x20d6c7430001 0x32bc00041b1858e 0x6de17c8000836b) (w 0x20ddc68d0001 0x3b7c00041c19042 0x7261eb80008387 0x202fc05f0001))) (q (q (w 0xc8400041d18dee 0x7963a6800083a7 0x20f5c3450001 0xd4400041ed8fa6) (w 0x7ee14e800083e3 0x20fec42d0001 0x40c00041ff921a 0x80e1ad80008207)) (q (w 0x20ecc1d90001 0x154000420589da 0x82e401800080ab 0x2107c01d0e39) (w 0xac00042158af2 0x25604a80008057 0x210cc2250001 0x276c000421b86ba))))) (q (q (q (q (w 0x8965258000843f 0x2115c3610001 0x214c000422f981e 0x91e77180008463) (w 0x2055c0ab0001 0x8a4000401b8036 0x9366ab80008453 0x20b5c16b0001)) (q (w 0xa14000425f8cce 0x9961b2800084c7 0x2134c01d06d5 0x24c4000426b871a) (w 0x9be1cd800084db 0x213ac5290001 0xc1c000427f9f46 0xa1e2a18000850b))) (q (q (w 0x2076c0ed0001 0x73c00041db83b6 0x1fe03f8000839f 0x2144c5dd0001) (w 0x2cc000428d895a 0x2ce00e82b08003 0x4e2084c01d0211 0x1594106401d803a)) (q (w 0x230209cc10d039e 0x124c59b406d80da 0x145a06bc26501ae 0xeb20e7c7cb091a) (w 0x230c465855511ba 0x1ab2106c8c71176 0x152147c0f50a56 0x152148c30b10c2)))) (q (q (q (w 0x85412842938d8e 0xa5600482270366 0x254214cc923129d 0xa6e14c86931f4e) (w 0x1a1214ec09f0321 0x22fa03ec13700fa 0x231445d88c310d6 0x11e440381e3053f)) (q (w 0x23c2150cd791bca 0x3ea026c04d05a6 0xcd408c42a3866a 0xabe3b488b6854b) (w 0x860b1802101ed 0x23041378d79049d 0xa1413241639bb2 0x4e40bb426f8022))) (q (q (w 0x9e40280268273 0x34c13284b11b4d 0x1466f280508563 0x225a159c16f0562) (w 0x5bc0698da7039e 0x1446bc82b3117a 0x15c429b40519af2 0x2ad403541cf8ab2)) (q (w 0xcd4080827d0346 0x1e3c01e8023009a 0x376429f8a7f014e 0x162c24684a5039e) (w 0x82c0f180d31b4e 0x5bc6bc8051000a 0x387402c402382c6 0x4a406b405182c6)))))))) (q (q (q (q (q (q (q (w 0x1e346ec8bd680b3 0x1ae2ac836d0382 0x5fc44282490a21 0x14403488b7043e) (w 0x584004806b04fa 0x37942d58059022e 0x1a60b1802304d6 0x3764034841907d5)) (q (w 0x16ac02c81610012 0x225a034c0231bca 0x369c24688bd0f0e 0x379403480510006) (w 0x14da001c0231af2 0x15646ec86eb03e6 0x1a609b86848047 0x1ae08581f50705))) (q (q (w 0x29c3c78101066a 0x9946ec88c700fa 0x1f600881631bca 0x231206bc2a50201) (w 0xebc376861102b6 0x1f400280d70e72 0x78c0018de51af2 0x35e0f1804480fb)) (q (w 0x1f63228de500fa 0x42e23c8807053d 0xc6f281e300fa 0x29c3c7806a80fb) (w 0x1f407d88c7066a 0xa8c026406b82c6 0x29c3c7806b007a 0x376403e88cb1bca)))) (q (q (q (w 0x118400c80ca807b 0x231c45d877503ae 0x230c46583eb100a 0x58c0538837102a) (w 0x6601e8d790006 0x4dc01ecb2d1441 0x22fc55e87d4809b 0x1ae46288cd1176)) (q (w 0x78c00180191af2 0x3ea001cdd901a6 0xa62001c003054a 0x13ec33d888306c6) (w 0x1cac663848d116e 0x36d4378869103fa 0x11429f8a7f0ab2 0x440f181631bb2))) (q (q (w 0xa7c0698003028e 0x34c6bc8479100e 0x9c465401983c6 0x8a41528020804f) (w 0x9c6f2801902c6 0x666ec80a7106e 0x2d6c3488483118d 0x226a010c0a7106e)) (q (w 0x232c40288cd0bd2 0x51c29e87990042 0x8600180e502c6 0x1bc424e8cc707c9) (w 0x3640728b6316b6 0x20140e640278ab2 0xcd446188cb118e 0x1dd2013c02701ee))))) (q (q (q (q (w 0x2014466889b069a 0x39401080271196 0xc00c8d791bca 0x3da010cdd902c6) (w 0x1a442414027807a 0x148c271848d1bd2 0x376446388bb117e 0x225c3eb85ab0032)) (q (w 0x47c01080a7106e 0xe6bc8de50006 0x66072809509e1 0xa1c08681a50151) (w 0x25401d402182ca 0x205401dc8c31196 0xc0b18dd9014e 0x38c45d40039bca))) (q (q (w 0xa3c2f6403d9186 0x13e4124407d8c4a 0x32e27c803c812b 0x143445e80950121) (w 0xc0b18d7909f2 0x2460f180fa8007 0x2560b2821f0b5d 0x220a069cde501ad)) (q (w 0x1dd417483011cb2 0x1b1a071c0ff066a 0x5f408b415b85b2 0x1a0414d873682c3) (w 0x369c160848d04fa 0x58c09482b1039e 0x14429f8a7f0372 0x13ec44140518006)))) (q (q (q (w 0x3ec19a87750602 0x58c00380511196 0x5be153851480a3 0x16441c7813700b2) (w 0x182420284c50de2 0xc0b185590a6e 0x4a46d380510b56 0x21fc13c8876826f)) (q (w 0x5fe0838a190606 0x1646bc813701ad 0x6ea02ccde50b56 0x4dc02c80050b16) (w 0x1442d580030252 0x8a002cde51af2 0x2242011c36d0f1a 0x99c0bf889904f2))) (q (q (w 0xbfc18082fb04c2 0x8c01d87750d12 0x232c07d8117066a 0x29c40a800503ca) (w 0x231c6f282cb02c6 0x1a409140058006 0x42c055402380ee 0x6840c888610106)) (q (w 0x35e400185ab0046 0x440f180051bca 0x14606980238252 0x48c0f68f3d0099) (w 0x37942d5800300a2 0x6cc00440238046 0x9840c2829e809b 0x201c3ba868905f6)))))) (q (q (q (q (q (w 0x58a028c33508f2 0x2f3202ccde50076 0x14417288d70082 0x1a24174825304a2) (w 0x6fc43080590eea 0x3ec08b833502fa 0x1446381630432 0x79405388151196)) (q (w 0x37946bc80030046 0x36c07e87328083 0x14617483011106 0x4d402882a30ee9) (w 0x794465800701c6 0x8c0f28041007a 0xc6f28d79000a 0xa244578044800b))) (q (q (w 0x78c008826f0322 0x8e00182911bca 0x162c02e815b04a1 0x86411384f9102e) (w 0x3ec08b813502fa 0x582020c1e50522 0x79402080cb0432 0x58c00282910046)) (q (w 0x37646f28d790006 0xe3c1c9816e800b 0x398c132863d0582 0x446f2800301c2) (w 0x58c002814701e6 0x20a020c2a10023 0x4402080ab0496 0x4a46f285ab0006)))) (q (q (q (w 0x34c008c00501e6 0x6ec23280088083 0x16ac00180110082 0x376400281291bca) (w 0xba404d80088023 0x4407b83350706 0x384001853d0f32 0x1a12020c00501b2)) (q (w 0x102022c07701ea 0x864022809902ca 0xc6f2800502c6 0x1f8c51c88bc80a3) (w 0x1e6444b87d70706 0x1446bc80590a7a 0x205402280f7066a 0x44002811f014e))) (q (q (w 0x58c00182191bca 0x6241748838808b 0x642028c0a7106e 0x1b04348805110c2) (w 0x86402281231442 0xc46385ab02c6 0x6402040459bca 0x28e401e4019800a)) (q (w 0xf629e87990706 0x4401e833501ed 0x379402280191af2 0x20540b1803b0006) (w 0x202200ccde5014e 0x6413e803b954a 0x9a00cc0451bca 0x11400c81231e7a))))) (q (q (q (q (w 0x446f285ab0006 0x86414e80f68023 0x466ec80108033 0xa4400c40238046) (w 0x35d411382508033 0x13476082e706ce 0x32c07280e101b2 0x440118019000a)) (q (w 0x35e46f2800302c6 0x61a00cc02301ee 0x13e40554027852a 0x11941b380270406) (w 0x61c0b6862501da 0x146f285ab0032 0x8c001801102c6 0x9fc0a783dc8033))) (q (q (w 0x1401180d9012a 0x86414982d905d2 0x44091829102fa 0x32c00c800302c6) (w 0x48c0be8d790432 0xa440b18de50032 0x3e846ec80030022 0x226c2a3831e8007)) (q (w 0x9ea002c8cd117e 0x57c2f086d10bd6 0x1de479082d08023 0x20140fb40198a7e) (w 0x28443bc88c31196 0x29c23c853f0f1e 0x232a011c8b70006 0x231c01188c3093e)))) (q (q (q (w 0xc45b84790fee 0x9e13e80fe8047 0xf6109875d0335 0x230c45b80910dc9) (w 0x28443f4825d066a 0x9a2020c00308f2 0x231a022c2170eba 0x3d1445d40418082)) (q (w 0xa0417582d0809b 0x231c04887fa80a3 0x136c08684791422 0x22dc10088c3033a) (w 0x21a420388c080b3 0x217c25980a30b1e 0xbbc0238883008a 0x1fec12182f106f6))) (q (q (w 0x6740fb825d00a2 0x22dc2fa88c3119a 0x1e3c5018a2f118e 0x11e450880a7102a) (w 0x176001853f0ef2 0xe5c3b0844d1299 0x14b412e87cf0486 0x233451b819d0bde)) (q (w 0x16402e88c3118a 0x11e457688151422 0xe940018a03014e 0x8c02088c7116e) (w 0x10608680708047 0x59410084db0c42 0x19040114059800e 0x1a24006838280bb))))))) (q (q (q (q (q (q (w 0x18442088683066a 0x1e3c36987c90e22 0x78c013400d814e 0x341688335004f) (w 0x201408c8a37033a 0x230c45b88cb118a 0xc02e853f0ef2 0x1af401f88b680d3)) (q (w 0x118a01fc02300d2 0xb42034c2f3106e 0x2a82038c28105da 0x1c44007861b0092) (w 0x3972024c3a70f92 0xa2c0248aa30742 0x664561867d00e2 0x23144668a37033a))) (q (q (w 0x1fdc4618aa51196 0x14fc53f877908f2 0x17445b80498006 0x182041c03f0046) (w 0x1b6c1d381c703ce 0x19c423d8c9680c3 0x10e445e85fd0c22 0x2edc45d8761187e)) (q (w 0xf0c67080610c8a 0x28dc7a38ac30b96 0x29fc46188c5119a 0x11e429f87f7100e) (w 0xfc32b800300ba 0x22dc01180830d7a 0x2a8c2908206807f 0x66440282d501de)))) (q (q (q (w 0x1de423c87f700e2 0x6742f783a30a7e 0x23143708e5c80bb 0xe9445b88c30c82) (w 0xfe0118003007e 0x26cc177803d0ff5 0x67401ec25d0fd2 0xfc15688c3118e)) (q (w 0x11e450880a70f1e 0x1c645b85f50006 0x1a02041c1e30499 0x2a8c14582d70182) (w 0x9743fd86db001e 0x28dc0ce8f470ba2 0xab446188c7118a 0x1de423c87f71422))) (q (q (w 0x1c445b853f14fe 0x1ac2038c03f0006 0x28441204091833a 0x20c048409588f2) (w 0x26632080708107 0x26e50982f10551 0x17bc3228761117a 0xc461819d118a)) (q (w 0x28e03880990092 0x28dc12b82551d7d 0xab402486bd0146 0x1fdc0388657007e) (w 0x230c0ce809908f2 0x25dc46e40498006 0x78c07f827d05a2 0x67429f87790122))))) (q (q (q (q (w 0x5455140a3813e 0x270c16a82070516 0x231448388dd0bde 0x1b4c051897704ae) (w 0x63c461819d0092 0x1de4038803f055a 0x22dc00180990a7e 0xc04188c28093)) (q (w 0xf4a038c03f116e 0x28dc0ce809700ba 0x28443fb88c3118a 0xc038864108f2) (w 0x22dc1d2803f055a 0x33201fc6570092 0xfc01140498686 0xfe03c84de8047))) (q (q (w 0x1de4028803d0281 0x11e429f878f1422 0x230c0ce85f5014e 0x2a8a02ec8b70006) (w 0x1a4c0cc867d0516 0x29fc67083a700c2 0x6742f783c30a7e 0x1c623c87f71e8e)) (q (w 0x1c4402801505a9 0x29fc670877900c2 0x6742f783c30a7e 0x1c623c87f71e8e) (w 0x180c11c809b140d 0x22ec3b08439117a 0x201c32b80710c8a 0x17bc23c88cd146e)))) (q (q (q (w 0x1c6461819d118a 0xf6c21c844d0099 0x9743e7852d0db6 0x17bc1cb8071118e) (w 0x231451b88cd033a 0x201c05388151186 0x136001805d08f2 0x1ca038c2070bdd)) (q (w 0x8e43b48a130396 0x1fd47a38a7f001e 0x14403881e70a7e 0x1ce29e877d033a) (w 0xb5414580150e3d 0x355403082f31386 0x144039824304ba 0x7bc29e877d0eda))) (q (q (w 0x1fd47a383c300e2 0x28dc0ce85ef0a7e 0x13436988c3118a 0x5645b805d0006) (w 0x21a4230831d1181 0xc5e881311106 0x1db405388150f1e 0x231444b87b90a7a)) (q (w 0x13600a8e9b118e 0x22dc02686430029 0x372026c0150c92 0x30c35440518aaa) (w 0x192400a405d87fe 0x231c55e80d480c3 0x18400180150b62 0x54321804d119a)))))) (q (q (q (q (q (w 0x6bc02a4015916e 0x2f64423404d8616 0x17437480fa80c3 0x1ce061815701b2) (w 0x18b40ae81ad0d51 0x40203cc0b7027a 0x3840db80d10022 0x644004827f0616)) (q (w 0x22bc09c8079050a 0x1ea008c0730006 0xd43b08883080e 0x232c02785cd117a) (w 0x97432488c30022 0x23040018015118e 0x13e40584011849e 0x1fa440a81c51196))) (q (q (w 0x1b4c00880a70efe 0x230c46385f50006 0x4612788c10c92 0x1ae40c98bb70469) (w 0x260a01ac00300aa 0xba401a88cb154a 0x1dfc44d876d106e 0x2334272853d014e)) (q (w 0x97412788c10022 0x5432488c3118e 0x205401440118006 0xa6053877f0fd2) (w 0x8640c8809f0d65 0x13c01488cc809f 0x231435e804f809a 0xc463825d0022)))) (q (q (q (w 0x1ce26080150b62 0x20541088131011d 0x29c3bf876d0f72 0x1304039853d112e) (w 0x231c00888c51176 0xc00882830006 0x54c03087748023 0xe0a030c89713d2)) (q (w 0x95412b815317b2 0x1ce3c787dd108e 0x1d2c02a87fd10b1 0xd2c1a382e90c0a) (w 0x1fd435e86891426 0x1a5477840798a7e 0x8ec038407b8d2e 0x190c00840718472))) (q (q (w 0xb0c13981dc8107 0x202422c827d10d2 0x230429d86910cc6 0x864123813d12ce) (w 0x1904187818b1bae 0x14e40318116811f 0x14741e040639b4e 0x22ec08f8063117e)) (q (w 0xb0a04cc48d118a 0x226c10285e905d2 0x18c06c80e50012 0x1ae414b406383e2) (w 0x18c45f80050782 0x187c13e848d0132 0x225c3eb88c51012 0x96c434853d0f32))))) (q (q (q (q (w 0x28dc04788cd00f2 0x190445d80831186 0x5400180110cae 0xba436b8774800b) (w 0x64c11b80550f92 0x1a6c3a587fd1d12 0x95429f87f50d7a 0xa7a04cc07904ae)) (q (w 0x9f4246823900c6 0x264404861f000a 0x2bb404788cd00f2 0x28dc29e8a030f32) (w 0x4432b8641118a 0x230c00188bb002a 0x190400840058106 0x14ec2ac816680c7))) (q (q (w 0x28dc30f848d07ca 0x1e6461889713d2 0x1ee5c3837700f5 0x11842ac82331105) (w 0x96c434807b1182 0x22ec44b89e91196 0x18c008860700f2 0x1ee0018083000a)) (q (w 0xcd43778b5b0171 0x1e4348807b0d12 0x18c00280830c0e 0x18442c840798022) (w 0x148c1e085fd0a76 0x23140028079117e 0x18c5018aed146e 0x1e604188c31176)))) (q (q (q (w 0x3435f823d1c51 0x7ac13e80771012 0x1a2450983350cca 0x44466807900e2) (w 0x231400288cb002a 0x18c29f87f5146e 0x3604188c30006 0x31c090876f019d)) (q (w 0x1a4c2fb803b0c3e 0x28dc3cc800d0da6 0x1446580630a7a 0xb2c00180831186) (w 0x3840e94005802a 0xc029800904fe 0x7ac03b8684801b 0x192c00240118432))) (q (q (w 0x14e32780048077 0x173c0f3800f02d1 0x16ec2df87fb0486 0x964172400f84ba) (w 0x1364007819300aa 0x152007c60505d2 0x444604063977e 0x1a44031801f154a)) (q (w 0x3445f84990cf6 0xcd400788bd0036 0x1dfc3f482e9056a 0x1db451b8431118e) (w 0x14fc53f87f50a7a 0xec46280531186 0x191400a80050006 0x39426d4005800a))))))))) (q (q (q (q (q (q (q (w 0x102006c20100b2 0x87c1e3400f81ca 0x4600281650d56 0x4426d800f0c41) (w 0x3e002800702ca 0x152006c005001a 0x19240104011861a 0xd418680a8802b)) (q (w 0x1dc200dc8c70d72 0x2ec1fa8551077e 0x239c64d402181ca 0x840048817005e) (w 0x1c0b2802d0102 0x172c0728003000a 0x232c46e85208043 0x184430e805d0042))) (q (q (w 0x1db440a8c990f86 0x78446287b913d2 0x115c44b853d014e 0x23041d2800d119a) (w 0x1431084db1c32 0x1bc2010c00304ba 0x494466853b021a 0x126426d8649157a)) (q (w 0x20543e18611117e 0xe942aa8021014e 0x230445d8003000a 0xe44624021918e) (w 0x724004807f036a 0xc3416e81a90292 0x188426d88c1009a 0x36ea017c00304ba)))) (q (q (q (w 0x231c46088cd08ae 0x10e405e88f2806b 0xbdc2c3802d0aa2 0x1f2c3eb876d0b96) (w 0x7841f8870b0f72 0x22fc44b853d0f66 0xbc4658035001e 0x97400283a50042)) (q (w 0x155445d8003118e 0x394058400f9182 0x4341494021800e 0x23140ed80fb022e) (w 0x440a481930bde 0xb601188c3061a 0x46a007c64f001d 0x15543b08021005a))) (q (q (w 0x188426d88c1074a 0xb60078003000a 0x2c04580ef19c9 0x3940e48047117e) (w 0x22dc01186db0122 0x974460817909b6 0xc46388970f96 0x3c4618005074a)) (q (w 0x3cfa017c02d0862 0x52418c831306e6 0x38640b2830d0022 0x7c019862109b6) (w 0x3c016802f0066 0x3e46080050006 0x23343488049045d 0x3a016c52108c6))))) (q (q (q (q (w 0x20dc016402f8c86 0x64c08a4033814e 0x5d201ac0110c82 0x3424688cd03aa) (w 0xb405889cf06f6 0x8401180351196 0x136c00388bb0ec2 0x225c3e5800f0c42)) (q (w 0xbc46180a7106e 0x3c3228005074a 0x1fcc226821c801b 0x105c35c8e95176e) (w 0x1ee412e800d02ca 0x205429e876d112e 0x1400188c7014e 0x154c20a400f9176))) (q (q (w 0x2334552834d0972 0xf1c278889b08c2 0x14f43cc825d001a 0xc0538849102a) (w 0x1f32010c8cb000a 0x12aa011c8cb0422 0x1d1c3cf84510c3a 0x5c4270402d8e92)) (q (w 0xb424885210e6e 0x225c3e587450ede 0x367a016c0a7102a 0x5ec042845b043a) (w 0x2a940118107005a 0x840a18015119a 0x22ec00788cb07e2 0x1ee412e800d0b1a)))) (q (q (q (w 0x205429e876d112e 0xc46380a7106e 0x32007c005074a 0x8c0c18005082e) (w 0x3c0468067119a 0x140538837001a 0x6c13888b6801f 0x5600184170d72)) (q (w 0x2334552802d02f5 0x1b3401084610286 0x17341f881070fe6 0x22ec00a88cb015a) (w 0x1db412e800d0b1a 0x231c05388150a7a 0x230c00283a50006 0x9dc4654015801e))) (q (q (w 0x540468067154a 0x14463800f1186 0x844019400f801a 0x105c0a585051196) (w 0x140b2800d001e 0x361ce803e800b 0x1400186210189 0x14774822d0c82)) (q (w 0x3c3248998801f 0x5632080030c42 0x6e4618bf11195 0x7a2010c885118e) (w 0x104c05482250f76 0x19040104023800a 0xc00a86490046 0xba412f4015801e)))))) (q (q (q (q (q (w 0xb60b988c08043 0x84400180050206 0xa017c621118e 0x231c10880230036) (w 0x543208649005e 0xbc445b400f801e 0x285c03940159106 0x18200dc46905aa)) (q (w 0xc466825504ae 0x211c04387208047 0x1e5c4be89e90486 0x3ac01183870f1e) (w 0x23340ce801b01d2 0x22ec46088b71186 0x188400a80031106 0x7200dc00f0c92))) (q (q (w 0x8e509801d84aa 0x22dc46188cd033a 0x1924001800f000a 0x20fc3bd4015802a) (w 0x230c0ce839d05aa 0x22ec12486b9110a 0xe9420988b70152 0x192400d8015000e)) (q (w 0x78c07640158006 0x40c0b981408037 0xbe4608003000a 0x97407681e306e9) (w 0x64c19a88c706ce 0x4320818d0316 0xbc17481590312 0x192400180050c42)))) (q (q (q (w 0xa007c00f002a 0xbe32088c70efe 0x8ac12f8289136d 0xc01782e90422) (w 0x1400a800f0c92 0x230c05688c6802b 0x5420980a90d72 0x3e324800f0c82)) (q (w 0xc321802d118d 0x22dc17888bb0c42 0xef416a40159106 0x2ca016c88305e2) (w 0x176c397801904aa 0x67401680e903be 0xc00280151186 0x22dc17888c10c42))) (q (q (w 0x3a416a40159106 0x230c00c819d0166 0x1df446382550c86 0x77c3bf8a130bb6) (w 0xbc400180050a7a 0x1ffa00cc8b71106 0x225c13e87cb1436 0x92435c88cb0a36)) (q (w 0x1c1d284130152 0x220c45b82f10032 0x241a00ac005002a 0x155429d82470466) (w 0x220c4f4860d0c8e 0x6631088971182 0x233403981f900c1 0x220c46081df0032))))) (q (q (q (q (w 0x140818003014e 0x200cc621002a 0x6c2016c2e9066a 0xe440ff815510b6) (w 0x54427c8b1509d2 0xc3218db103f6 0x1dfa017c0050246 0xbc46384f91472)) (q (w 0x140918003000e 0x13a019c019002a 0x231c141825d0b62 0xd635e88c50006) (w 0x225c24687cb0139 0x190c6d8876102a2 0x64002819f006a 0xcc45e800f002a))) (q (q (w 0x138407382748033 0x39fc0c0848d0b56 0x149c44b86910f96 0x22f400c88cb0422) (w 0x3c00a81230066 0xdc188400f800a 0x231c178877e802b 0x40c0018883116e)) (q (w 0x1914002800f0862 0x741574019801e 0x7645b80050006 0x193c46183bd0441) (w 0x22dc0cf88cb1106 0xc00c83a50c42 0x1400784310206 0x360068002801f)))) (q (q (q (w 0x1b400780050225 0x326c2b1826c8033 0x192c00780190067 0x83446040198c82) (w 0x643248519000a 0x1e3c175803c806b 0x192c01a40399422 0x1e3c1c140358c82)) (q (w 0x209c7c184ee8077 0x69c19a803b12d6 0xc140aa81910326 0x97c07c8b9105d2) (w 0x190432580090056 0x6401a82310512 0x2600780050c92 0x11e43bf819d0071))) (q (q (w 0x22dc46188c7014e 0x662fa80030c92 0x3c1118bdf0761 0x32201ac0050246) (w 0x25744a08d5904be 0x4fa01cc00f000a 0x7c2e6825f05d2 0x230c465855504ba)) (q (w 0xd432480391182 0x40c218800902d6 0x82400180050032 0x1400c81030862) (w 0x2cc4e140098012 0x19040044019833a 0x7e286800e8013 0x1184434825b140e))))))) (q (q (q (q (q (q (w 0xc004800f006b 0x8c28688dc8073 0x230c0ce8039119a 0x1400188b70c92) (w 0x284a004c009001e 0x8e12e8689005a 0xc0048641118e 0x1402b4009800a)) (q (w 0x261c16a402d801e 0x334378403988de 0x11c045403b8c4e 0xe743b682430dca) (w 0x1bcc42180f101de 0x6742e68f250072 0x230446188dd04ba 0x232c01d88c70c92))) (q (q (w 0x104c001810d005a 0xe9445b8e190142 0xcc007402d8012 0x4aa019c0090826) (w 0x343c5808901de 0x12ca006c0050006 0xbbc175837b008a 0xe478e82d48073)) (q (w 0x1fec36d8047001a 0xc0ce83a504ba 0x1f1c3fa8a110282 0x14fc23c8a2f0ef2) (w 0x17d401982971406 0x233445b8e190142 0x19244618009005a 0x2fc1e4820e801b)))) (q (q (q (w 0x175434f89c305aa 0x14fc37185270ef2 0x67400688cb11ba 0xb446686491186) (w 0x360028003116e 0x2d4a016ceb1001d 0xb40aa82e1037a 0x48c07680c3016e)) (q (w 0x230a019c00f000a 0x2b84581844d0fb2 0x192435c8e951176 0xe940b2800300ce) (w 0xcc0068505116e 0xe60048413001e 0x17343578183104d 0x231c465819d04ba))) (q (q (w 0x192446188cd11ba 0x3428282870072 0x1c2098033116e 0x3c001800902ca) (w 0x36280800e8013 0xce08685650d59 0x189409985010025 0x312009c00f000a)) (q (w 0xe600280030c9e 0xe401dc0df1199 0x230445b8003118e 0xe63218009118a) (w 0x197c03e8a0f07dd 0x16ac77480c50026 0x231c00180050012 0x230400188c70076))))) (q (q (q (q (w 0x22ea009c009118a 0x22f43228761016a 0x23344608005001a 0x22fa006c8b7014a) (w 0x34009403b828a 0xa006c8b70072 0x4e3bc80050032 0x2bb403486d70355)) (q (w 0x6540ce823704aa 0xabc08c8a03014e 0x22dc00188cd003a 0x2446288cb11ba) (w 0x4c03289c28033 0x1de432188c3033a 0x46429f825504ae 0x237446582ab055e))) (q (q (w 0x36001800d116e 0x48c007830d0755 0x171c0aa4013800a 0x14091800f01fa) (w 0x21a4129806e803b 0x78c02d86df06ea 0xcd40c98003001e 0x79431c81c28073)) (q (w 0x3ac400088cd0072 0x88c18680110026 0x40c0048123001e 0x840644001800a) (w 0x226a008c643002e 0x2334082814d0036 0x29c2aa87dd0022 0x146400e88bd0aea)))) (q (q (q (w 0x231400281030862 0x4402840139196 0x40c21880a70fba 0x2332008c8cb000a) (w 0x400980110076 0x6004800d1182 0x4343dd80430575 0x104c003800f0066)) (q (w 0x360048001000a 0x231c296864f0aa9 0x29c40a88c10c86 0x24462800d119a) (w 0x3fa008c003116e 0xd2419a837b025a 0x14b43fd858f03c6 0x4e00180a7102a))) (q (q (w 0x1eac04080751cf9 0x19145698c3f1176 0x24c0ce8013118e 0x442d588c302da) (w 0x104c0b2800f01ca 0x230470c88c5000a 0x284429f8779119a 0xe9445b800d08f2)) (q (w 0x5e00480030002 0x7240f7800b047d 0x231400987fb023e 0x11e4508853f0ef2) (w 0x6740048001074a 0x21c093400b8006 0xf8c3d5849b073e 0x231445d8125063e)))))) (q (q (q (q (q (w 0x280c3e884130286 0x11e43db853f0f8e 0x22fc0048003074a 0x2304006875f0002) (w 0x230c00588c70c8a 0x233400b88bf0022 0x2e45b88c1001a 0x159446d833f02ed)) (q (w 0x38640048003021a 0x36000841301ca 0x4ec5ec87ef0819 0x176415c81088023) (w 0x104c0a188c70842 0x149c34880a70f1e 0x2400188dd0dc6 0x4e000800b1196))) (q (q (w 0x1a4400980cd045d 0x232c46e84130a4e 0x4ba009c0010016 0x2af412e852d0bb2) (w 0x205446086e3118e 0x9200bc8c5014e 0xf1401b8e91004e 0xc4419a86d90e16)) (q (w 0xc28c80e50062 0x1f1c3bc86e3000a 0x149c34f869d0a7e 0x7bc07887728037) (w 0x9416a80bf023a 0x1400181951d22 0x5200ec53f0ef2 0x22fc3ce83c51026)))) (q (q (q (w 0x195c37184130036 0x149c34f801d002e 0x23744608013119a 0xc45b800b1196) (w 0x41d28009118a 0xb5405f820e802b 0x540ce80971386 0x1de4508869f003a)) (q (w 0x233429f84790a4e 0x2c46588dd0026 0x23141d28005116e 0x2e00480030002) (w 0xb410a802b13b1 0x17c0e886c517f6 0x3c086828d001a 0x48c70c80070012))) (q (q (w 0x1400084130016 0x444540802c800f 0x64c12981550312 0x140018245012a) (w 0x11e450881e3001e 0x7641848196801b 0xb12009c00f000a 0x17c10d81d106aa)) (q (w 0x14076800f0006 0x4c0578188802b 0x40c0078b910612 0xc00580ed067e) (w 0x386400284130012 0x52003c0070002 0x1c00680810352 0x104c70c800b01da))))) (q (q (q (q (w 0x24002800102ca 0x3c01a80028003 0xa446340078002 0x96c35e85b10c86) (w 0xc007840710d2 0x2edc1a6804a8017 0x2c46186db0d12 0x64203886904b6)) (q (w 0x1c45b88c5119a 0x4004800f0006 0x272c0088310800f 0x3a5446588dd0b9a) (w 0x2bb440a844d0dce 0x97450180a7113a 0x231446688c7157a 0x5942098505050e))) (q (q (w 0x3c0028003000e 0x7b2003c0010012 0xa005c0e50352 0x1aa006c0050046) (w 0x3b400981e30016 0x340b28413050e 0x10c40078643118e 0x400380050206)) (q (w 0x43c3a8400b8012 0x2ac0fd839104b6 0x2ccc017886915c2 0x3c00688c7080e) (w 0x40c29e81231e7a 0x98a006c003000a 0x5942098287070a 0x7c00585ab001a)))) (q (w 0x2400080070246 0x780050006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h55 h59 h61 h79 h95 h96 h108 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2563741 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3801,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1064,(R Z1899 u97 97),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z300,Z3918,Z300,Z300⟩,Z1239,Z2056,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z558,Z4059,Z558,Z558⟩,(R u32 Z1413 32),(R u108 Z2259 108),(R u63 Z3266 63)⟩,⟨Z818,(R u32 Z1628 32),(R u63 Z2385 63),Z3589⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3832,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1107 82),(R u98 Z1938 98),(R Z2776 u50 50)⟩,⟨⟨Z353,Z3949,Z353,Z353⟩,Z1274,(R Z2088 u33 33),(R Z2989 u50 50)⟩,⟨⟨Z628,Z4115,Z628,Z628⟩,(R Z1473 u61 61),(R Z2297 u61 61),Z3327⟩,⟨Z937,Z1765,Z2499,Z3635⟩⟩,⟨⟨⟨Z194,Z3863,Z194,Z194⟩,(R Z1153 u55 55),(R Z1984 u55 55),(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨(R u1 Z421 1),(R (R Z3972 u15 15) u79 79),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1323 82),(R u34 Z2125 34),(R (R Z3092 u44 44) u59 59)⟩,⟨⟨(R Z670 u79 79),Z4137,(R Z670 u79 79),(R Z670 u79 79)⟩,Z1509,Z2332,Z3451⟩,⟨(R u18 Z971 18),(R u34 Z1800 34),(R u119 Z2621 119),Z3704⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3885,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1197 32),Z2031,(R Z2880 u55 55)⟩,⟨⟨Z497,Z4032,Z497,Z497⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2193 u44 44) u59 59),(R Z3201 u61 61)⟩,⟨⟨Z722,Z4165,Z722,Z722⟩,(R Z1548 u96 96),Z2363,Z3524⟩,⟨Z1021,Z1860,Z2678,Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3808,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1072 u81 81),(R Z1904 u97 97),Z2736⟩,⟨⟨Z319,Z3928,Z319,Z319⟩,Z1248,Z2060,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z579,Z4063,Z579,Z579⟩,Z1428,(R u108 Z2266 108),(R u63 Z3270 63)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u32 Z1632 32),(R u63 Z2396 63),Z3596⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3839,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1114 82),(R u98 Z1948 98),Z2782⟩,⟨⟨Z379,Z3955,Z379,Z379⟩,(R Z1285 u81 81),Z2094,Z2994⟩,⟨⟨(R Z640 u15 15),Z4121,(R Z640 u15 15),(R Z640 u15 15)⟩,Z1490,Z2307,Z3335⟩,⟨Z948,Z1777,Z2525,Z3644⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3873,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u119 Z1162 119),(R u119 Z1996 119),(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z3978 u15 15) u79 79),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1337,(R u98 Z2151 98),(R u108 Z3111 108)⟩,⟨⟨Z699,Z4153,Z699,Z699⟩,(R u32 Z1514 32),Z2341,Z3475⟩,⟨(R u18 Z984 18),(R u98 Z1826 98),(R Z2644 u123 123),Z3721⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R Z3897 u15 15) u79 79),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1211,Z2040,(R u119 Z2888 119)⟩,⟨⟨Z515,Z4040,Z515,Z515⟩,Z1394,(R u108 Z2200 108),Z3223⟩,⟨(R u32 Z789 32),(R u63 (R u32 Z1557 32) 63),Z2368,Z3540⟩,⟨Z1032,Z1872,Z2691,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3817,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1077 18),(R u34 Z1911 34),Z2753⟩,⟨⟨Z332,Z3935,Z332,Z332⟩,(R Z1259 u17 17),Z2067,Z2965⟩,⟨⟨Z599,Z4105,Z599,Z599⟩,Z1440,(R u108 Z2270 108),(R u63 (R u32 Z3274 32) 63)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1736 98),(R Z2456 u44 44),Z3615⟩⟩,⟨⟨⟨Z173,Z3848,Z173,Z173⟩,(R u82 Z1121 82),Z1958,Z2793⟩,⟨⟨Z401,Z3959,Z401,Z401⟩,(R u18 Z1293 18),Z2103,Z3003⟩,⟨⟨Z653,Z4127,Z653,Z653⟩,(R Z1498 u125 125),(R (R Z2323 u111 111) u125 125),Z3378⟩,⟨Z953,Z1790,Z2594,Z3670⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3877,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1176 u95 95),Z2014,(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨(R u65 Z447 65),Z4018,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1363 u59 59),(R u108 (R u98 Z2158 98) 108),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z706,Z4157,Z706,Z706⟩,Z1532,Z2345,Z3493⟩,⟨(R u82 Z999 82),(R u98 Z1837 98),Z2654,Z3735⟩⟩,⟨⟨⟨Z281,Z3906,Z281,Z281⟩,Z1218,Z2045,(R Z2911 u128 128)⟩,⟨⟨Z532,Z4046,Z532,Z532⟩,(R u32 Z1400 32),(R u108 Z2250 108),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u32 Z793 32),(R u63 Z1568 63),Z2374,Z3559⟩,⟨Z1043,Z1880,(R Z2697 u114 114),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3828,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1087 18),(R u34 Z1922 34),Z2761⟩,⟨⟨Z345,Z3939,Z345,Z345⟩,Z1265,Z2076,Z2971⟩,⟨⟨(R u108 Z610 108),Z4111,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1452,Z2276,Z3321⟩,⟨Z926,Z1752,(R Z2461 u44 44),Z3619⟩⟩,⟨⟨⟨Z185,Z3859,Z185,Z185⟩,Z1132,Z1971,(R Z2800 u114 114)⟩,⟨⟨Z405,(R (R Z3965 u15 15) u79 79),Z405,Z405⟩,(R u18 Z1306 18),(R Z2114 u97 97),(R Z3016 u114 114)⟩,⟨⟨(R Z665 u79 79),Z4131,(R Z665 u79 79),(R Z665 u79 79)⟩,(R u32 Z1502 32),(R (R Z2328 u111 111) u125 125),Z3424⟩,⟨(R Z965 u81 81),(R Z1794 u97 97),(R (R Z2615 u55 55) u59 59),Z3686⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3881,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1189,Z2020,Z2871⟩,⟨⟨Z455,Z4028,Z455,Z455⟩,Z1369,Z2170,Z3196⟩,⟨⟨Z718,Z4161,Z718,Z718⟩,Z1536,Z2358,Z3500⟩,⟨(R u82 Z1009 82),(R u98 Z1841 98),Z2665,Z3741⟩⟩,⟨⟨⟨Z289,Z3914,Z289,Z289⟩,(R Z1232 u96 96),Z2052,Z2932⟩,⟨⟨Z546,Z4053,Z546,Z546⟩,(R u32 Z1406 32),(R u108 Z2255 108),(R u63 Z3236 63)⟩,⟨(R u32 Z797 32),(R u32 Z1617 32),Z2378,Z3575⟩,⟨Z1051,Z1888,Z2710,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3803,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1069,(R Z1900 u97 97),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z307,(R (R Z3919 u15 15) u79 79),Z307,Z307⟩,Z1242,Z2057,Z2946⟩,⟨⟨(R Z560 u79 79),Z4060,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1418,(R u108 Z2261 108),(R u63 Z3267 63)⟩,⟨Z821,(R u32 Z1629 32),(R u63 Z2388 63),Z3591⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3833,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1108 82),(R u98 Z1942 98),(R Z2778 u50 50)⟩,⟨⟨Z362,Z3950,Z362,Z362⟩,Z1277,(R Z2089 u33 33),(R Z2990 u50 50)⟩,⟨⟨Z637,Z4118,Z637,Z637⟩,Z1478,(R Z2299 u61 61),Z3328⟩,⟨(R Z938 u17 17),Z1766,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3639⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3864,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1154 u55 55),Z1985,(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨(R u1 Z423 1),(R (R Z3975 u15 15) u79 79),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1325 82),(R u34 Z2134 34),(R Z3093 u59 59)⟩,⟨⟨Z671,Z4138,Z671,Z671⟩,Z1510,Z2333,Z3458⟩,⟨(R u18 Z972 18),(R u34 Z1802 34),(R u119 Z2632 119),Z3706⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3886,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1199 32),Z2033,(R Z2881 u55 55)⟩,⟨⟨Z498,Z4033,Z498,Z498⟩,(R Z1391 u123 123),(R (R Z2195 u44 44) u59 59),Z3220⟩,⟨⟨Z723,Z4166,Z723,Z723⟩,(R Z1549 u96 96),Z2364,Z3536⟩,⟨Z1023,Z1866,Z2681,Z3761⟩⟩⟩,⟨⟨⟨⟨Z88,Z3809,Z88,Z88⟩,(R Z1074 u81 81),Z1905,(R u119 Z2739 119)⟩,⟨⟨(R Z322 u15 15),Z3930,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1251,Z2062,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z593,Z4064,Z593,Z593⟩,Z1429,(R u108 Z2267 108),(R u63 (R u32 Z3271 32) 63)⟩,⟨(R u82 Z906 82),(R u34 Z1723 34),(R u63 Z2399 63),Z3602⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3840,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1115 82),(R u98 Z1949 98),Z2787⟩,⟨⟨Z395,Z3956,Z395,Z395⟩,(R Z1286 u81 81),Z2096,Z2995⟩,⟨⟨Z650,Z4122,Z650,Z650⟩,(R (R Z1495 u95 95) u125 125),Z2309,Z3337⟩,⟨Z949,Z1779,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3652⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3874,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u119 Z1168 119),(R Z2006 u111 111),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z3979 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1341,(R u98 Z2152 98),Z3112⟩,⟨⟨Z700,Z4154,Z700,Z700⟩,(R u32 Z1515 32),Z2342,Z3488⟩,⟨(R u18 Z985 18),(R u108 (R u98 Z1827 98) 108),Z2647,Z3722⟩⟩,⟨⟨⟨Z275,Z3900,Z275,Z275⟩,Z1212,Z2041,(R u119 Z2889 119)⟩,⟨⟨Z520,Z4041,Z520,Z520⟩,(R u32 Z1395 32),(R u108 Z2205 108),(R (R Z3224 u125 125) u128 128)⟩,⟨Z790,(R u63 (R u32 Z1560 32) 63),Z2369,Z3542⟩,⟨Z1037,(R Z1874 u33 33),Z2693,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1081 18),(R u34 Z1912 34),Z2755⟩,⟨⟨Z333,Z3936,Z333,Z333⟩,(R Z1260 u17 17),Z2068,Z2966⟩,⟨⟨(R u108 Z600 108),Z4108,(R u108 Z600 108),(R u108 Z600 108)⟩,(R Z1442 u96 96),(R u108 Z2271 108),Z3317⟩,⟨Z917,(R u98 Z1739 98),(R Z2458 u44 44),Z3616⟩⟩,⟨⟨⟨Z174,Z3849,Z174,Z174⟩,Z1126,Z1959,Z2794⟩,⟨⟨Z402,Z3960,Z402,Z402⟩,(R u18 Z1297 18),Z2106,Z3004⟩,⟨⟨Z654,Z4128,Z654,Z654⟩,(R (R Z1499 u95 95) u125 125),(R Z2324 u111 111),Z3385⟩,⟨Z960,Z1791,Z2597,Z3680⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3878,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1182,Z2016,(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨(R u65 Z449 65),Z4022,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1364 u59 59),(R u98 Z2160 98),Z3177⟩,⟨⟨Z707,Z4158,Z707,Z707⟩,Z1533,Z2348,Z3495⟩,⟨(R u82 Z1000 82),(R u98 Z1838 98),Z2655,Z3737⟩⟩,⟨⟨⟨Z282,Z3909,Z282,Z282⟩,Z1224,Z2046,Z2912⟩,⟨⟨(R Z533 u15 15),Z4047,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u32 Z1401 32),(R u108 Z2252 108),(R Z3228 u125 125)⟩,⟨(R u32 Z794 32),(R u63 Z1571 63),Z2375,Z3560⟩,⟨(R Z1044 u17 17),Z1882,(R Z2699 u114 114),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1089 18),(R u98 Z1932 98),Z2762⟩,⟨⟨(R Z347 u79 79),(R (R Z3940 u15 15) u79 79),(R Z347 u79 79),(R Z347 u79 79)⟩,Z1267,Z2077,Z2972⟩,⟨⟨(R u108 Z611 108),Z4112,(R u108 Z611 108),(R u108 Z611 108)⟩,(R Z1469 u61 61),Z2281,Z3323⟩,⟨Z934,Z1754,(R u108 Z2472 108),Z3620⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3860,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1135,(R Z1979 u55 55),(R Z2801 u114 114)⟩,⟨⟨Z406,(R (R Z3969 u15 15) u79 79),Z406,Z406⟩,(R u82 Z1316 82),(R Z2115 u97 97),(R Z3017 u114 114)⟩,⟨⟨(R Z666 u79 79),Z4132,(R Z666 u79 79),(R Z666 u79 79)⟩,(R u32 Z1503 32),Z2329,Z3427⟩,⟨(R Z966 u81 81),(R Z1795 u97 97),(R (R Z2616 u55 55) u59 59),Z3690⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3882,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1190 32),Z2021,Z2872⟩,⟨⟨Z471,Z4029,Z471,Z471⟩,Z1370,Z2181,(R Z3198 u61 61)⟩,⟨⟨Z719,Z4162,Z719,Z719⟩,Z1545,Z2359,Z3506⟩,⟨(R u82 Z1010 82),Z1852,(R Z2670 u50 50),Z3756⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3915,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1233 u96 96),Z2053,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z547,Z4054,Z547,Z547⟩,(R u32 Z1407 32),(R u108 Z2256 108),(R u63 Z3246 63)⟩,⟨(R Z799 u15 15),(R u32 Z1618 32),Z2379,Z3578⟩,⟨Z1057,Z1892,Z2719,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3805,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1070 u81 81),(R Z1901 u97 97),(R u119 Z2729 119)⟩,⟨⟨Z310,Z3923,Z310,Z310⟩,Z1245,Z2058,Z2948⟩,⟨⟨(R Z561 u79 79),Z4061,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1423,(R u108 Z2262 108),(R u63 (R u32 Z3268 32) 63)⟩,⟨(R (R Z824 u79 79) u96 96),(R u32 Z1630 32),(R u63 Z2390 63),Z3594⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3835,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1109 82),(R u98 Z1943 98),(R Z2779 u50 50)⟩,⟨⟨Z373,Z3951,Z373,Z373⟩,Z1280,Z2091,(R Z2991 u50 50)⟩,⟨⟨Z638,Z4119,Z638,Z638⟩,Z1479,(R Z2300 u61 61),Z3331⟩,⟨(R Z940 u17 17),(R Z1768 u33 33),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3641⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3866,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1155 u55 55),(R u119 Z1987 119),(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨(R u1 Z424 1),(R (R Z3976 u15 15) u79 79),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1329 82),(R u108 (R u98 Z2145 98) 108),(R (R Z3094 u44 44) u59 59)⟩,⟨⟨Z692,Z4139,Z692,Z692⟩,(R u32 Z1512 32),Z2335,Z3469⟩,⟨(R u18 Z981 18),(R u34 Z1811 34),(R u119 Z2633 119),Z3716⟩⟩,⟨⟨⟨Z244,Z3895,Z244,Z244⟩,(R u32 Z1200 32),Z2034,(R Z2883 u55 55)⟩,⟨⟨(R Z509 u66 66),Z4034,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1392 u95 95) u123 123),(R Z2196 u59 59),Z3221⟩,⟨⟨Z777,Z4167,Z777,Z777⟩,(R Z1550 u96 96),Z2365,Z3538⟩,⟨Z1025,Z1867,Z2682,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3810,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1075 u81 81),(R u34 Z1906 34),(R u119 Z2742 119)⟩,⟨⟨Z329,Z3931,Z329,Z329⟩,Z1254,Z2064,(R Z2962 u123 123)⟩,⟨⟨(R u108 Z595 108),Z4103,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1430,(R u108 Z2268 108),(R u63 Z3272 63)⟩,⟨(R u82 Z907 82),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2435,Z3613⟩⟩,⟨⟨⟨Z139,Z3841,Z139,Z139⟩,(R u82 Z1119 82),(R u98 Z1950 98),Z2788⟩,⟨⟨Z399,Z3957,Z399,Z399⟩,Z1288,Z2097,Z2997⟩,⟨⟨Z651,Z4123,Z651,Z651⟩,(R (R Z1496 u95 95) u125 125),Z2311,Z3339⟩,⟨Z951,Z1782,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3661⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3875,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u119 Z1171 119),Z2011,(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨(R u65 Z443 65),(R (R Z3980 u15 15) u79 79),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1343,(R u108 (R u98 Z2154 98) 108),(R u108 Z3113 108)⟩,⟨⟨Z701,Z4155,Z701,Z701⟩,(R u32 Z1516 32),Z2343,Z3489⟩,⟨(R u82 Z997 82),(R u98 Z1829 98),Z2652,Z3724⟩⟩,⟨⟨⟨Z276,Z3901,Z276,Z276⟩,Z1214,Z2042,(R u119 Z2891 119)⟩,⟨⟨Z522,Z4044,Z522,Z522⟩,Z1398,Z2211,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u32 Z791 32),(R u63 (R u32 Z1562 32) 63),Z2370,Z3543⟩,⟨Z1038,(R Z1875 u33 33),(R Z2694 u114 114),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3826,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1082 18),(R u34 Z1916 34),Z2756⟩,⟨⟨Z336,Z3937,Z336,Z336⟩,Z1262,Z2070,Z2968⟩,⟨⟨(R u108 Z604 108),Z4109,(R u108 Z604 108),(R u108 Z604 108)⟩,(R Z1446 u96 96),(R u108 Z2273 108),Z3318⟩,⟨Z922,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2459,Z3617⟩⟩,⟨⟨⟨Z175,Z3854,Z175,Z175⟩,Z1129,Z1962,Z2795⟩,⟨⟨Z403,(R (R Z3963 u15 15) u79 79),Z403,Z403⟩,(R u18 Z1299 18),Z2109,(R Z3013 u114 114)⟩,⟨⟨Z663,Z4129,Z663,Z663⟩,Z1500,(R (R Z2325 u111 111) u125 125),Z3397⟩,⟨Z961,Z1792,Z2598,Z3683⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3879,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u32 Z1184 32),Z2017,(R u119 Z2855 119)⟩,⟨⟨(R u65 Z450 65),Z4024,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1366 u59 59),(R u98 Z2161 98),Z3194⟩,⟨⟨Z711,Z4159,Z711,Z711⟩,Z1534,Z2356,Z3496⟩,⟨(R u82 Z1007 82),(R u108 (R u98 Z1839 98) 108),Z2656,Z3738⟩⟩,⟨⟨⟨Z287,Z3912,Z287,Z287⟩,Z1227,Z2047,Z2920⟩,⟨⟨Z541,Z4048,Z541,Z541⟩,Z1403,(R u108 Z2253 108),(R Z3229 u128 128)⟩,⟨Z795,(R u32 Z1611 32),Z2376,Z3561⟩,⟨(R Z1046 u17 17),Z1886,Z2700,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1094 18),(R u98 Z1936 98),Z2767⟩,⟨⟨(R Z350 u79 79),Z3944,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1268,Z2080,Z2977⟩,⟨⟨Z612,Z4113,Z612,Z612⟩,(R Z1470 u61 61),Z2283,Z3324⟩,⟨Z935,Z1763,(R (R Z2485 u111 111) u128 128),Z3632⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3861,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1141,(R Z1982 u55 55),(R Z2802 u114 114)⟩,⟨⟨(R u1 Z417 1),(R (R Z3970 u15 15) u79 79),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1319 82),Z2117,Z3071⟩,⟨⟨(R Z667 u79 79),Z4135,(R Z667 u79 79),(R Z667 u79 79)⟩,(R u32 Z1504 32),Z2330,Z3445⟩,⟨(R Z967 u81 81),(R Z1796 u97 97),(R (R Z2619 u55 55) u59 59),Z3691⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3883,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1191 32),Z2025,Z2875⟩,⟨⟨Z472,Z4030,Z472,Z472⟩,Z1381,Z2185,(R Z3199 u61 61)⟩,⟨⟨Z720,Z4163,Z720,Z720⟩,Z1546,Z2361,Z3517⟩,⟨(R u82 Z1011 82),Z1854,(R Z2671 u50 50),Z3758⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3916,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1235,Z2054,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z548,Z4055,Z548,Z548⟩,(R u32 Z1411 32),(R u108 Z2257 108),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z814,(R u32 Z1620 32),Z2380,Z3579⟩,⟨Z1058,Z1893,(R (R Z2721 u55 55) u61 61),Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3806,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1071 u81 81),(R Z1903 u97 97),(R u119 Z2730 119)⟩,⟨⟨Z316,Z3924,Z316,Z316⟩,Z1247,Z2059,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z565,Z4062,Z565,Z565⟩,Z1424,(R u108 Z2265 108),(R u63 Z3269 63)⟩,⟨(R (R Z826 u79 79) u96 96),(R u32 Z1631 32),(R u63 Z2394 63),Z3595⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3837,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1113 82),(R u98 Z1944 98),Z2781⟩,⟨⟨Z377,Z3952,Z377,Z377⟩,(R Z1282 u81 81),Z2093,Z2992⟩,⟨⟨(R Z639 u15 15),Z4120,(R Z639 u15 15),(R Z639 u15 15)⟩,Z1481,(R Z2302 u61 61),Z3333⟩,⟨(R Z941 u17 17),(R Z1769 u33 33),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3642⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3868,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u119 Z1159 119),(R u119 Z1994 119),(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z3977 u15 15) u79 79),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1332 82),(R u98 Z2148 98),(R (R Z3096 u44 44) u59 59)⟩,⟨⟨Z694,Z4140,Z694,Z694⟩,(R u32 Z1513 32),Z2339,Z3471⟩,⟨(R u18 Z983 18),(R Z1824 u44 44),Z2636,Z3719⟩⟩,⟨⟨⟨Z247,Z3896,Z247,Z247⟩,(R u32 Z1202 32),Z2039,(R Z2884 u55 55)⟩,⟨⟨Z512,Z4038,Z512,Z512⟩,(R (R Z1393 u95 95) u123 123),(R u108 Z2198 108),Z3222⟩,⟨Z788,(R Z1552 u96 96),Z2367,Z3539⟩,⟨Z1027,Z1868,Z2690,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3813,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1076,(R u34 Z1910 34),(R Z2751 u125 125)⟩,⟨⟨Z330,Z3934,Z330,Z330⟩,(R Z1256 u17 17),Z2065,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u108 Z598 108),Z4104,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1436,(R u108 Z2269 108),(R u63 (R u32 Z3273 32) 63)⟩,⟨(R u82 Z910 82),(R u98 Z1735 98),Z2450,Z3614⟩⟩,⟨⟨⟨Z172,Z3847,Z172,Z172⟩,(R u82 Z1120 82),Z1955,Z2789⟩,⟨⟨Z400,Z3958,Z400,Z400⟩,(R u18 Z1290 18),Z2102,Z2998⟩,⟨⟨Z652,Z4124,Z652,Z652⟩,(R (R Z1497 u95 95) u125 125),Z2320,Z3341⟩,⟨Z952,Z1789,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3665⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3876,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u119 Z1174 119),Z2013,(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨(R u65 Z446 65),Z4017,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1344,(R u108 (R u98 Z2157 98) 108),(R u108 Z3117 108)⟩,⟨⟨Z705,Z4156,Z705,Z705⟩,Z1525,Z2344,Z3491⟩,⟨(R u82 Z998 82),(R u108 (R u98 Z1836 98) 108),Z2653,Z3733⟩⟩,⟨⟨⟨Z277,Z3902,Z277,Z277⟩,Z1215,Z2044,Z2898⟩,⟨⟨Z528,Z4045,Z528,Z528⟩,(R u32 Z1399 32),(R (R Z2222 u111 111) u123 123),(R (R Z3226 u125 125) u128 128)⟩,⟨Z792,(R u63 Z1566 63),Z2371,Z3553⟩,⟨Z1039,(R Z1877 u33 33),(R Z2696 u114 114),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3827,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1083 18),(R u34 Z1917 34),Z2757⟩,⟨⟨Z342,Z3938,Z342,Z342⟩,Z1264,Z2074,Z2969⟩,⟨⟨(R u108 Z606 108),Z4110,(R u108 Z606 108),(R u108 Z606 108)⟩,Z1447,(R u108 Z2275 108),Z3319⟩,⟨Z924,Z1746,(R Z2460 u44 44),Z3618⟩⟩,⟨⟨⟨Z184,Z3858,Z184,Z184⟩,Z1130,Z1969,Z2799⟩,⟨⟨Z404,(R (R Z3964 u15 15) u79 79),Z404,Z404⟩,(R u18 Z1303 18),(R Z2112 u97 97),(R Z3015 u114 114)⟩,⟨⟨Z664,Z4130,Z664,Z664⟩,(R u32 Z1501 32),(R (R Z2326 u111 111) u125 125),Z3399⟩,⟨Z963,(R Z1793 u97 97),Z2604,Z3684⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3880,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1187 32),Z2019,Z2859⟩,⟨⟨(R u65 Z452 65),Z4025,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1367 u59 59),(R u98 Z2163 98),Z3195⟩,⟨⟨Z713,Z4160,Z713,Z713⟩,Z1535,Z2357,Z3498⟩,⟨(R u82 Z1008 82),(R u108 (R u98 Z1840 98) 108),Z2664,Z3739⟩⟩,⟨⟨⟨Z288,Z3913,Z288,Z288⟩,(R Z1230 u96 96),Z2051,Z2921⟩,⟨⟨Z542,Z4049,Z542,Z542⟩,Z1404,(R u108 Z2254 108),(R u63 Z3235 63)⟩,⟨(R u32 Z796 32),(R u32 Z1614 32),Z2377,Z3572⟩,⟨(R Z1048 u17 17),Z1887,Z2707,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3831,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1103 82),(R u98 Z1937 98),Z2768⟩,⟨⟨(R Z352 u79 79),Z3945,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1273,Z2083,Z2978⟩,⟨⟨Z618,Z4114,Z618,Z618⟩,(R Z1471 u61 61),Z2285,Z3325⟩,⟨Z936,Z1764,Z2488,Z3633⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3862,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z1151 u55 55),(R Z1983 u55 55),(R Z2805 u114 114)⟩,⟨⟨(R u1 Z420 1),(R (R Z3971 u15 15) u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1322 82),(R u34 Z2122 34),Z3086⟩,⟨⟨(R Z668 u79 79),Z4136,(R Z668 u79 79),(R Z668 u79 79)⟩,Z1507,Z2331,Z3446⟩,⟨Z970,Z1799,(R (R Z2620 u55 55) u59 59),Z3697⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3884,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1192,Z2028,Z2878⟩,⟨⟨Z486,Z4031,Z486,Z486⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2191 u44 44) u59 59),(R Z3200 u61 61)⟩,⟨⟨Z721,Z4164,Z721,Z721⟩,(R Z1547 u96 96),Z2362,Z3521⟩,⟨(R u82 Z1012 82),Z1855,(R Z2673 u50 50),Z3759⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3917,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1236,Z2055,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z554,Z4056,Z554,Z554⟩,(R u32 Z1412 32),(R u108 Z2258 108),(R u63 Z3265 63)⟩,⟨Z816,(R u32 Z1623 32),Z2381,Z3582⟩,⟨Z1063,Z1898,(R (R Z2722 u55 55) u61 61),Z3800⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
