import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 4094107701) (lf 139103053652125) (lf 3424615)) (node (lf 10182981059645284720658) (lf 9150418326558640242840) (lf 129207784521898) (lf 138548666662936)) (node (lf 4362346521) (lf 96718788228421268288241696) (lf 139104933028021) (lf 4362346521)) (node (lf 15906218155) (lf 7583965257) (lf 3178789) (lf 15906218155))) (node (node (lf 11208417415) (lf 31339772698647) (lf 194620672491619) (lf 3482023)) (node (lf 100615582834835) (lf 103366643761306) (lf 139104396091565) (lf 133052584837166)) (node (lf 127005875314855) (lf 843847) (lf 136905641238713) (lf 127005875314855)) (node (lf 97318524510375) (lf 14832836821) (lf 3424567) (lf 97318524510375))) (node (node (lf 11476787339) (lf 100617260679318) (lf 1044962122311188646) (lf 3375485)) (node (lf 972878684850651272) (lf 106115557187741) (lf 132506722107568) (lf 136351925076026)) (node (lf 11342766217) (lf 14564270217) (lf 139104060407996) (lf 11342766217)) (node (lf 132503030849709) (lf 991321) (lf 3293509) (lf 132503030849709))) (node (node (lf 1204243) (lf 136901614297269) (lf 136905372803273) (lf 1884262)) (node (lf 85837127663781805736280084) (lf 9298023808194401697948) (lf 68727597867123) (lf 138554169589866)) (node (lf 129204361732267) (lf 15906513101) (lf 3227907) (lf 129204361732267)) (node (lf 11289920815357093109778) (lf 190221686226970) (lf 3473755) (lf 11289920815357093109778)))) (node (node (node (lf 9799024774) (lf 12416622771) (lf 138553297830044) (lf 3309929)) (node (lf 99516339658901) (lf 33539064422427) (lf 68727060930637) (lf 105563585773596)) (node (lf 1482925) (lf 106115557171377) (lf 1117027414004367540) (lf 1482925)) (node (lf 12684992653) (lf 7718215763) (lf 3309861) (lf 12684992653))) (node (node (lf 92919001325703) (lf 11437260579666835947558) (lf 15705358563) (lf 3424627)) (node (lf 12282159251) (lf 35738222026797) (lf 1135037413930401964) (lf 105565330604086)) (node (lf 127005875298439) (lf 13423403142) (lf 136905573990584) (lf 127005875298439)) (node (lf 792729753094504590) (lf 14832803989) (lf 3391803) (lf 792729753094504590))) (node (node (lf 13624500363) (lf 35737953558569) (lf 66528037642343) (lf 3383707)) (node (lf 3959660571) (lf 103916399599773) (lf 1666395641519816754) (lf 131954281152576)) (node (lf 15637815465) (lf 876619) (lf 8658067577) (lf 15637815465)) (node (lf 132504104607917) (lf 8120901657) (lf 3440975) (lf 132504104607917))) (node (node (lf 3422773267) (lf 101717107875993) (lf 1117020816129196200) (lf 2031736)) (node (lf 846763051944411276) (lf 4362592315) (lf 68727329415221) (lf 136355683172466)) (node (lf 129205167055019) (lf 5436432455) (lf 3350935) (lf 129205167055019)) (node (lf 102816485367955) (lf 761933) (lf 3375457) (lf 102816485367955)))) (node (node (node (lf 2617434119) (lf 12685090997) (lf 8657772625) (lf 3506539)) (node (lf 954862087519248530) (lf 11584834533905444192282) (lf 13429788193594314162220) (lf 133051376877596)) (node (lf 30239724199943) (lf 12953518256) (lf 66528306077753) (lf 30239724199943)) (node (lf 26941189349415) (lf 133604958691475) (lf 3457327) (lf 26941189349415))) (node (node (lf 1812045835) (lf 101717107957927) (lf 1612345848116297798) (lf 3309941)) (node (lf 48930482233367) (lf 68723570860085) (lf 13577380161132188991568) (lf 133053121708086)) (node (lf 1384489) (lf 14027399367) (lf 68727329235005) (lf 1384489)) (node (lf 96218677297294) (lf 5973270551) (lf 3350935) (lf 96218677297294))) (node (node (lf 94568470126730) (lf 66524279136281) (lf 13282160193960348811304) (lf 3506559)) (node (lf 10537361555) (lf 139101174472885) (lf 134706483585203) (lf 128658296356966)) (node (lf 8560118009301034123400) (lf 1679437) (lf 8658034801) (lf 8560118009301034123400)) (node (lf 1466419) (lf 119311240331416) (lf 3408215) (lf 1466419))) (node (node (lf 12013707411) (lf 136902151184565) (lf 1630362445917274154) (lf 100065759117336)) (node (lf 990895282651824268) (lf 4228341807) (lf 13724936101522781667380) (lf 990895282651824268)) (node (lf 1053937981860438154) (lf 183623811153934) (lf 3547567) (lf 1053937981860438154)) (node (lf 133603213631667) (lf 8389369933) (lf 3490145) (lf 133603213631667)))) (node (node (node (lf 13355786375) (lf 16443220149) (lf 1585337443753263136) (lf 3285391)) (node (lf 3691175955) (lf 102816351084699) (lf 139104127639757) (lf 102266258800686)) (node (lf 100617059377319) (lf 1745101) (lf 13872528070710125199416) (lf 100617059377319)) (node (lf 11142112670088899674150) (lf 5973385237) (lf 3277107) (lf 11142112670088899674150))) (node (node (lf 2885902347) (lf 828762948696850582) (lf 128108608643239) (lf 3449251)) (node (lf 972861642219094152) (lf 68723839311901) (lf 132507057856689) (lf 126456320278586)) (node (lf 7046832169) (lf 14564335817) (lf 139104664527037) (lf 7046832169)) (node (lf 62126769446959) (lf 188021991850006) (lf 3506497) (lf 62126769446959))) (node (node (lf 3154239495) (lf 66524816023577) (lf 132506789404873) (lf 1425454)) (node (lf 102814874558603) (lf 139100905971869) (lf 134156727763122) (lf 138553901154406)) (node (lf 58827831894059) (lf 14027432139) (lf 8657969217) (lf 58827831894059)) (node (lf 32439284424723) (lf 5570650139) (lf 3539287) (lf 32439284424723))) (node (node (lf 12013756563) (lf 136902151184537) (lf 129207851638955) (lf 128653061865496)) (node (lf 10335993998) (lf 35738222010401) (lf 139104664576213) (lf 10335993998)) (node (lf 3288702989) (lf 663629) (lf 3162391) (lf 3288702989)) (node (lf 1089971177462849682) (lf 8389369933) (lf 3228003) (lf 1089971177462849682))))) (node (node (node (node (lf 1138823) (lf 3825639445) (lf 138553297895628) (lf 3457383)) (node (lf 86321931657363) (lf 9150449853405299277976) (lf 1941613) (lf 95667980976156)) (node (lf 160532187676712) (lf 96718788228421268288176160) (lf 136905641074869) (lf 160532187676712)) (node (lf 12685025453) (lf 14027423944) (lf 3195173) (lf 12685025453))) (node (node (lf 13355901063) (lf 34638307680279) (lf 194621209362531) (lf 3506545)) (node (lf 10268893319) (lf 102816283967642) (lf 132507057627309) (lf 136351119769646)) (node (lf 100617059360903) (lf 581639) (lf 136904835801273) (lf 100617059360903)) (node (lf 97318524510351) (lf 16443449557) (lf 3522871) (lf 97318524510351))) (node (node (lf 13624270987) (lf 1515577) (lf 127558852591782) (lf 3391869)) (node (lf 1269787) (lf 139101174472891) (lf 1990771) (lf 138550948364346)) (node (lf 15637749927) (lf 15638012041) (lf 1139544861982818492) (lf 15637749927)) (node (lf 106114751783081) (lf 729113) (lf 3342661) (lf 106114751783081))) (node (node (lf 5570207763) (lf 106115288719529) (lf 136905372803241) (lf 1917034)) (node (lf 85837127663781805736280076) (lf 9298023808194401632412) (lf 66528306159701) (lf 133057014022256)) (node (lf 102815948431499) (lf 15906611405) (lf 3260675) (lf 102815948431499)) (node (lf 102816619602099) (lf 190221015138330) (lf 3490139) (lf 102816619602099)))) (node (node (node (lf 1105927) (lf 12685058227) (lf 6241853521) (lf 3342697)) (node (lf 117108525703317) (lf 11584834534455804051498) (lf 68727060930605) (lf 126454307012636)) (node (lf 12081004712) (lf 106115490054320) (lf 1135041812513849524) (lf 12081004712)) (node (lf 15906349229) (lf 942163) (lf 3326245) (lf 15906349229))) (node (node (lf 110511187370119) (lf 11437260579666835947542) (lf 16242229475) (lf 3506547)) (node (lf 12282159239) (lf 35738222026781) (lf 1135039063399170220) (lf 126456051843126)) (node (lf 819750800968704134) (lf 1646665) (lf 136904768684216) (lf 819750800968704134)) (node (lf 96768768688294) (lf 16443416725) (lf 3506491) (lf 96768768688294))) (node (node (lf 7453250302387237781643) (lf 35737953558553) (lf 62129454243881) (lf 3408255)) (node (lf 3959644179) (lf 139100906021037) (lf 1666395641519685682) (lf 133053792796736)) (node (lf 12416524425) (lf 614411) (lf 8658067569) (lf 12416524425)) (node (lf 132504104607913) (lf 136903762026649) (lf 3457359) (lf 132504104607913))) (node (node (lf 5570256915) (lf 136901614297257) (lf 1117024664621220008) (lf 2064508)) (node (lf 990878240020267148) (lf 4362592311) (lf 68727597867093) (lf 138554706460786)) (node (lf 129204361715851) (lf 5436432399) (lf 3449251) (lf 129204361715851)) (node (lf 133603213615283) (lf 1024093) (lf 3408225) (lf 133603213615283)))) (node (node (node (lf 4764917767) (lf 12416622741) (lf 5973352481) (lf 3244397)) (node (lf 1237015) (lf 103916399648939) (lf 139104396091627) (lf 136349911810076)) (node (lf 56628540203047) (lf 178126521466952) (lf 66528305946681) (lf 56628540203047)) (node (lf 26941189349391) (lf 16242082003) (lf 3506479) (lf 26941189349391))) (node (node (lf 1812062219) (lf 101717107957911) (lf 1612345848116297766) (lf 3252619)) (node (lf 48932092846101) (lf 68723570860061) (lf 13577380161132188991536) (lf 136351656640566)) (node (lf 3825541159) (lf 14564270279) (lf 14020102025498824900700) (lf 3825541159)) (node (lf 1450033) (lf 188022394601542) (lf 3375425) (lf 1450033))) (node (node (lf 112161729912970) (lf 35737953542169) (lf 13282196222757367775272) (lf 3539327)) (node (lf 10537361547) (lf 106115557073053) (lf 133605898215603) (lf 131956831289446)) (node (lf 1400875) (lf 5436448843) (lf 1056889) (lf 1400875)) (node (lf 32439284441139) (lf 136354006204568) (lf 3424599) (lf 32439284441139))) (node (node (lf 10403111059) (lf 136901614280857) (lf 1630361895557480490) (lf 102264782405656)) (node (lf 1269911) (lf 4228309039) (lf 139104933028083) (lf 1269911)) (node (lf 1053944578930204810) (lf 183623811121166) (lf 3383707) (lf 1053944578930204810)) (node (lf 133602945163411) (lf 8389369885) (lf 3514795) (lf 133602945163411)))) (node (node (node (lf 10134610055) (lf 16443154581) (lf 1585337443484827680) (lf 3375473)) (node (lf 3691175943) (lf 846779546229620890) (lf 139104127639725) (lf 105564793733166)) (node (lf 96218610196615) (lf 14228750536) (lf 13872528070710125068344) (lf 96218610196615)) (node (lf 11142112670088899674126) (lf 14564368595) (lf 3309875) (lf 11142112670088899674126))) (node (node (lf 10403029131) (lf 101167352135846) (lf 128108608413863) (lf 3506553)) (node (lf 972878684850667668) (lf 95509714830349899516968988) (lf 132506990739664) (lf 128655343566906)) (node (lf 7046897705) (lf 15638077641) (lf 139104597410012) (lf 7046897705)) (node (lf 62126769446957) (lf 1777753) (lf 3522881) (lf 62126769446957))) (node (node (lf 11745222795) (lf 94300641405253634983526424) (lf 132506789404841) (lf 1490998)) (node (lf 12550627475) (lf 139100905906333) (lf 1099011914909499570) (lf 131957099724906)) (node (lf 58827026554891) (lf 14832738507) (lf 1056833) (lf 58827026554891)) (node (lf 63225878470707) (lf 190221686292554) (lf 3359067) (lf 63225878470707))) (node (node (lf 14161240211) (lf 136901614182553) (lf 129758144512202) (lf 131951596797976)) (node (lf 35736342732825) (lf 35738221944865) (lf 139104664576181) (lf 35736342732825)) (node (lf 7315365933) (lf 663625) (lf 3244315) (lf 7315365933)) (node (lf 1089973376486105234) (lf 6241755165) (lf 3309923) (lf 1089973376486105234))))) (node (node (node (node (lf 1204359) (lf 7852204085) (lf 121510263619740) (lf 3506535)) (node (lf 99516071190675) (lf 1531963) (lf 68727060930667) (lf 100066027552796)) (node (lf 1417385) (lf 96718788228421268019740704) (lf 139104664330421) (lf 1417385)) (node (lf 11879686285) (lf 1728595) (lf 3227941) (lf 11879686285))) (node (node (lf 13356032135) (lf 30239992635415) (lf 194621209395299) (lf 3359091)) (node (lf 12282175639) (lf 1548349) (lf 139104127393965) (lf 138550143057966)) (node (lf 127005875364007) (lf 6912794631) (lf 136905574121688) (lf 127005875364007)) (node (lf 97318524477583) (lf 14564368533) (lf 3309881) (lf 97318524477583))) (node (node (lf 11476885643) (lf 35737953558581) (lf 127008761233574) (lf 3416479)) (node (lf 32437539397651) (lf 103916399665309) (lf 64329148555347) (lf 126456722931776)) (node (lf 12416589993) (lf 1663051) (lf 1056831) (lf 12416589993)) (node (lf 132503030849705) (lf 8120901657) (lf 3391821) (lf 132503030849705))) (node (node (lf 1812127763) (lf 106115288719513) (lf 136904835670185) (lf 1966192)) (node (lf 103914386186389) (lf 9298010295745849426076) (lf 66528306159669) (lf 136355548954736)) (node (lf 129205167038635) (lf 14832738445) (lf 3293443) (lf 129205167038635)) (node (lf 100617462112403) (lf 1810525) (lf 3539291) (lf 100617462112403)))) (node (node (node (lf 1543626759) (lf 12148170901) (lf 6241853473) (lf 3391851)) (node (lf 117110136316053) (lf 11584834534455804051482) (lf 13429788193594314407980) (lf 128653330300956)) (node (lf 1368103) (lf 12953551032) (lf 1135043461982617780) (lf 1368103)) (node (lf 15906218125) (lf 679955) (lf 3326247) (lf 15906218125))) (node (node (lf 109962438189190) (lf 11437260579666835849238) (lf 16242262243) (lf 3539315)) (node (lf 819738705199775878) (lf 68723839311931) (lf 1974385) (lf 128655075131446)) (node (lf 1035923583082487942) (lf 7047028807) (lf 2072701) (lf 1035923583082487942)) (node (lf 96768768688270) (lf 5973368903) (lf 3522875) (lf 96768768688270))) (node (node (lf 1206988891270258698) (lf 66524816023607) (lf 66527500755017) (lf 3441023)) (node (lf 3959644171) (lf 139100906021021) (lf 1666395090623021106) (lf 136352327729216)) (node (lf 15637881001) (lf 15705145547) (lf 1056893) (lf 15637881001)) (node (lf 1080961229026328744) (lf 136903761928345) (lf 3490127) (lf 1080961229026328744))) (node (node (lf 10134659219) (lf 136901614297241) (lf 1925227) (lf 85772107743256)) (node (lf 990895282651873428) (lf 4362592303) (lf 68727597867061) (lf 138555109113976)) (node (lf 129205167022219) (lf 5436399631) (lf 3482023) (lf 129205167022219)) (node (lf 133602810945683) (lf 761885) (lf 3440993) (lf 133602810945683)))) (node (node (node (lf 9597689991) (lf 16443187381) (lf 1585337443753328720) (lf 3260781)) (node (lf 1677910035) (lf 103916399648923) (lf 132507057873101) (lf 138548935098396)) (node (lf 56628540137479) (lf 1679561) (lf 66527500640313) (lf 56628540137479)) (node (lf 26941189316623) (lf 14228807826) (lf 3522863) (lf 26941189316623))) (node (node (lf 2885804043) (lf 101717107859607) (lf 1612345848116068390) (lf 3375481)) (node (lf 48932092911641) (lf 68723839311925) (lf 13577380161132188794928) (lf 138550679928886)) (node (lf 7046766631) (lf 15638012103) (lf 14020102025498824769596) (lf 7046766631)) (node (lf 35737416622125) (lf 188022394601494) (lf 3440961) (lf 35737416622125))) (node (node (lf 1171471) (lf 66524816023605) (lf 13282196226605859799080) (lf 1245208)) (node (lf 12550643867) (lf 139101174472877) (lf 134156727894226) (lf 133056342933606)) (node (lf 32438747504683) (lf 7315529805) (lf 8658034753) (lf 32438747504683)) (node (lf 63225610018867) (lf 136354006106264) (lf 3473751) (lf 63225610018867))) (node (node (lf 12013723795) (lf 106115288604825) (lf 130307900334283) (lf 105563317338136)) (node (lf 1269903) (lf 1581121) (lf 136905641320661) (lf 1269903)) (node (lf 1417261) (lf 183623408467982) (lf 3244301) (lf 1417261)) (node (lf 133603213598867) (lf 8389369941) (lf 3539297) (lf 133603213598867)))) (node (node (node (lf 11208351879) (lf 31339772796967) (lf 1859683) (lf 3441009)) (node (lf 10256632912558071889926) (lf 103366643826858) (lf 130307900154029) (lf 126455514972206)) (node (lf 127005338443943) (lf 1630279) (lf 13872528070709319761976) (lf 127005338443943)) (node (lf 11142112670088899641358) (lf 14832804051) (lf 3359031) (lf 11142112670088899641358))) (node (node (lf 11476770955) (lf 101167352135830) (lf 127558852821190) (lf 3187075)) (node (lf 7969822186296669536392) (lf 106115557187765) (lf 132506990739632) (lf 131953878499386)) (node (lf 11879653543) (lf 14027399305) (lf 139104597409980) (lf 11879653543)) (node (lf 62126769446953) (lf 729173) (lf 3547567) (lf 62126769446953))) (node (node (lf 11745222791) (lf 106115288719541) (lf 136904835915977) (lf 1523770)) (node (lf 12550627467) (lf 7084401006900703232156) (lf 133605831098546) (lf 133056611369066)) (node (lf 102816082665643) (lf 15906480331) (lf 3162371) (lf 102816082665643)) (node (lf 11289668611578937106450) (lf 1558296054108602394) (lf 3391835) (lf 11289668611578937106450))) (node (node (lf 14161436819) (lf 7084382990303170461848) (lf 129758144512170) (lf 133051108442136)) (node (lf 2214830105) (lf 35737953509409) (lf 134706483601589) (lf 2214830105)) (node (lf 11879686315) (lf 925777) (lf 3326235) (lf 11879686315)) (node (lf 3825639475) (lf 8389369885) (lf 3342691) (lf 3825639475))))) (node (node (node (node (lf 1204363) (lf 7852236853) (lf 138553297895580) (lf 3211625)) (node (lf 117108257235091) (lf 33539064487979) (lf 62129722712141) (lf 102265050841116)) (node (lf 1482921) (lf 96718788228420168508112928) (lf 1135043461982863540) (lf 1482921)) (node (lf 15906250925) (lf 696403) (lf 3260709) (lf 15906250925))) (node (node (lf 7305658333200028598407) (lf 34638307581975) (lf 133606435250403) (lf 3391859)) (node (lf 100615582834823) (lf 35738222026805) (lf 1080994218401956012) (lf 102266795671606)) (node (lf 127005338427527) (lf 15436677319) (lf 136905574121656) (lf 127005338427527)) (node (lf 96218744414351) (lf 16443482325) (lf 3359035) (lf 96218744414351))) (node (node (lf 13624369291) (lf 66524279136309) (lf 1908841) (lf 3359103)) (node (lf 32437539397643) (lf 139100906021045) (lf 1666395641519816786) (lf 128655746220096)) (node (lf 11879653513) (lf 630859) (lf 25636634686) (lf 11879653513)) (node (lf 132504104607919) (lf 8120901705) (lf 3359055) (lf 132504104607919))) (node (node (lf 3422740499) (lf 136902151184567) (lf 1080992019110232232) (lf 1982578)) (node (lf 121506572230805) (lf 9298023808193998979228) (lf 68727329415253) (lf 138554572243056)) (node (lf 102816082649227) (lf 15906480269) (lf 3326211) (lf 102816082649227)) (node (lf 133602945179827) (lf 761941) (lf 3318163) (lf 133602945179827)))) (node (node (node (lf 4764852231) (lf 16443154611) (lf 6241787937) (lf 3457387)) (node (lf 954862087250813074) (lf 11584834534455803985946) (lf 13429734148749316948012) (lf 131951865233436)) (node (lf 30239724216359) (lf 12953551024) (lf 2039929) (lf 30239724216359)) (node (lf 1433647) (lf 7718199315) (lf 3440943) (lf 1433647))) (node (node (lf 109962438312073) (lf 11437260579116744491030) (lf 1892455) (lf 3277173)) (node (lf 1253401) (lf 33539064504349) (lf 62129454063665) (lf 131953610063926)) (node (lf 1035927981128999046) (lf 7047159881) (lf 68727329366077) (lf 1035927981128999046)) (node (lf 96768768655502) (lf 5973368855) (lf 3277117) (lf 96768768655502))) (node (node (lf 95118293049483) (lf 66524279136297) (lf 66528037642313) (lf 3473791)) (node (lf 10404224881745549475850) (lf 106115557138589) (lf 134706483716275) (lf 138551351017536)) (node (lf 15637749897) (lf 13691871370) (lf 8658067521) (lf 15637749897)) (node (lf 1080969475564863656) (lf 136354006204616) (lf 3359063) (lf 1080969475564863656))) (node (node (lf 10403094675) (lf 106115288703129) (lf 1630362445917470794) (lf 95667712540696)) (node (lf 990895282651873420) (lf 4228341815) (lf 13724918087124272185396) (lf 990895282651873420)) (node (lf 837765199746654346) (lf 183623811153990) (lf 3514795) (lf 837765199746654346)) (node (lf 102816619585683) (lf 6241820701) (lf 3473761) (lf 102816619585683)))) (node (node (node (lf 11208302727) (lf 12685058197) (lf 1585337443753328672) (lf 3309933)) (node (lf 3691192343) (lf 103916399583387) (lf 132507057873069) (lf 100067235512366)) (node (lf 10846928735012546469894) (lf 1745097) (lf 13872528070710125199448) (lf 10846928735012546469894)) (node (lf 25841409253391) (lf 5973385299) (lf 3162419) (lf 25841409253391))) (node (node (lf 5033287691) (lf 100617327796375) (lf 1612345298024710182) (lf 3424633)) (node (lf 828746454143238280) (lf 68723839311917) (lf 13577380161131920359472) (lf 105565599039546)) (node (lf 3825606697) (lf 13490512009) (lf 14020102025498287898684) (lf 3825606697)) (node (lf 35737416622121) (lf 188022394503190) (lf 3473729) (lf 35737416622121))) (node (node (lf 3154239499) (lf 66524816023593) (lf 136905372803303) (lf 1277980)) (node (lf 102814874558611) (lf 139101174472861) (lf 134156727894194) (lf 136354877866086)) (node (lf 58827026571307) (lf 100344827939109294114947084) (lf 1056881) (lf 58827026571307)) (node (lf 63225878454323) (lf 6241804363) (lf 3490135) (lf 63225878454323))) (node (node (lf 14161207443) (lf 136902151184553) (lf 130307900334251) (lf 126454038577176)) (node (lf 1237135) (lf 35738222010417) (lf 136905641320629) (lf 1237135)) (node (lf 4094042157) (lf 1712209) (lf 3277077) (lf 4094042157)) (node (lf 837769598330101906) (lf 6241820701) (lf 3162467) (lf 837769598330101906)))) (node (node (node (lf 13355835527) (lf 31339772796951) (lf 63229100089443) (lf 3457393)) (node (lf 10268893331) (lf 103366643826842) (lf 139104396091597) (lf 128654538260526)) (node (lf 100616656707719) (lf 598087) (lf 136905641238745) (lf 100616656707719)) (node (lf 11142112669538808283150) (lf 16443416787) (lf 3408183) (lf 11142112669538808283150))) (node (node (lf 10403045515) (lf 101167352037526) (lf 127558852821158) (lf 3219847)) (node (lf 972878684850667656) (lf 106115557187757) (lf 132506990543024) (lf 133053390143546)) (node (lf 12416524455) (lf 15638143177) (lf 139104597278908) (lf 12416524455)) (node (lf 106114751783085) (lf 729161) (lf 3178821) (lf 106114751783085))) (node (node (lf 95667109314694) (lf 101717107974297) (lf 136904835915945) (lf 1572928)) (node (lf 837755303000948874) (lf 9298023808194401697964) (lf 2007157) (lf 136355146301546)) (node (lf 96218878664843) (lf 14832771277) (lf 3187075) (lf 96218878664843)) (node (lf 11289920813158069854226) (lf 190221686292506) (lf 3440987) (lf 11289920813158069854226))) (node (node (lf 7748434236364146507923) (lf 9150449853405433594024) (lf 129758144315562) (lf 136349643374616)) (node (lf 4362346525) (lf 96718788228421268288241712) (lf 139104933028053) (lf 4362346525)) (node (lf 12684992683) (lf 7583965261) (lf 3522845) (lf 12684992683)) (node (lf 7852171315) (lf 139103053717661) (lf 3359079) (lf 7852171315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bbe32c81b90cbd 0x1b94378c37d06dd 0x1bd619c831a8de7 0x16ca2ffc6490bfd) (w 0x15c42dd46f78c92 0xf261e486548b77 0x19a237cc6390c6d 0x18e430e46fb8792)) (q (w 0x109c21e46fd8c6e 0xbb417586968dff 0x1c0e31c85ec8e03 0x146c20d86378c6e) (w 0x1c1e22485168e0b 0x1c262b986470a8d 0x19242f4470b8c6a 0x17a432486468e1b))) (q (q (w 0x1c4620d870f8a8e 0x180a2d3c6490b4d 0x1c4e21b86038ada 0x11aa383c70b0e0d) (w 0x192430d47158286 0x15bc31d47178c8e 0x1c660b481b08c77 0x1c6e0538123047d)) (q (w 0x1a3a38ec1b90609 0x1c2c28d471f87da 0x151a390c24d0e17 0xaac34747238ca2) (w 0x6c409e812e8e4b 0xbc434d4727835a 0xba417586a68e53 0x1cb60ac819a8e57)))) (q (q (q (w 0x1a6617682e90d31 0x165a397c1f50011 0x40c0ef85810c7a 0x165e15682fe83bf) (w 0x11fa398c2150a19 0x8240fb47338086 0x5fc0c0853c8e6b 0x1ce624984ba8e6f)) (q (w 0x42a39dc4f309b1 0x19142f5473d84de 0x16c004473f8c86 0xba418147418d2e) (w 0x1d162f985f08e87 0x1d2620c87478b72 0xc422e5c6210b95 0x17cc2e6474b8396))) (q (q (w 0x42a2c9c5930b9b 0x60c0e5874d85a2 0x16823a7c311061a 0x19242ed456b8ad6) (w 0x16aa2edc5e90b43 0x19142d445ab8ade 0x16ae2d585e28b53 0x223a8c5a10c81)) (q (w 0x1d56068875381a6 0x40c2bb86190b0d 0x60c17240818102 0x170a2bbc30d0622) (w 0x1d5e2c583130ad2 0xc3a326c64d0a8d 0x1d6616a8541030e 0x6aa39ec2750e79))))) (q (q (q (q (w 0x19242ce475b824a 0x18ee31d851a8b3b 0x173a3aec6390ba5 0x1884327475f8c92) (w 0x16460ce85470b22 0x6742cac5710b29 0x18ee31d85d68ec3 0xc3a3b1c75d0b91)) (q (w 0x1d9e16a8765837e 0x1aca3b4c1250481 0x1d7c2f4476b8782 0x1dbe32286428edb) (w 0x10623b8c1430215 0x42a2b7c56f0be2 0xafc39e47738386 0x1dde0df810a8eeb))) (q (q (w 0xc4a3bcc7750d4d 0x9d4085477b8b7e 0x1dfe16a830e8efb 0x15a608185690b15) (w 0x1dda2c5c4f30a51 0x5f414e47818386 0x1dc23c1c2bf0616 0x1dc6294852b09ee)) (q (w 0x1e1614f80450539 0xc0a3c3c3c10d81 0x59c00447898e8e 0x1e3606d80088f17) (w 0x5a40d5478f81ba 0x1e4e179869a8f23 0x135a3cac1c70615 0x109c23e479789e6)))) (q (q (q (w 0x171e32485c68f33 0x19142ee479b8bd2 0xf7c3cec5d10bbb 0x1b6422b86e68f3f) (w 0x1e8e1c583de8f43 0x110a3d2c4f30a49 0x1aca3d3c11d08b6 0x1e043bf47a98aa6)) (q (w 0x724187477f8216 0x8ea3d6c2d50f57 0x1ebe09287810416 0x1b523d8c1250361) (w 0xaac34a47b38716 0x1bdc32347b5855a 0xae437bc5470606 0x1a4415586be8f6f))) (q (q (w 0xea407380908f73 0x83404840e780de 0x1ef62a986d68f77 0x12fc25e833b08d1) (w 0x19462f986508f7f 0x1f062ab85530dc9 0x1f0e15e81e30539 0x1f1605081ef0479)) (q (w 0x1f1e19c833f0981 0x11fa2b6c56d0c3d 0x147230fc17f0316 0x56414746fd8dfa) (w 0x1e40fc47c98566 0x1f3614e87cb8542 0x1892314c6390c51 0xd8425447cf8c92)))))) (q (q (q (q (q (w 0x13023e8c4c1097a 0x12a418a836108d2 0x42413f44a98f7e 0x7bc14f47d3820a) (w 0x189c322859e8fab 0x824108829e8b3f 0x1f660be810a8faf 0x51408547db8362)) (q (w 0x6bc0d8815d0fbb 0x1f8631e855c8fbf 0x1f8e08180010b02 0x146a0abc15702b6) (w 0x191431347e589c6 0x1f9e1d280908c4f 0x51c3f4c3410059 0x23f5c0b70176))) (q (q (w 0x222aec55f0aba 0x6622afc0ab0152 0x5f40b947ed8366 0x42a3f7c1b1035e) (w 0x93433f47f1858a 0xb9418547f38496 0x1b040ac86a28feb 0x1fe610581f88fef)) (q (w 0x14d22b8c5710b59 0x44c21b45ad89c2 0x11402384808ff7 0x12fc19d83828ffb) (w 0x10c24047ff897a 0x124c23e48018082 0x20161d384049007 0x201e26f82a50a7d)))) (q (q (q (w 0x14ea37ec6fd096d 0x1540cd48098926 0x203602e80089017 0xf94407c4df0a7d) (w 0x183e310860e9023 0x18862a082190a75 0x204e0bf81830359 0xa3240ac13d0359)) (q (w 0x564238481783b6 0x1836322860c9033 0x206e051809f0011 0xa9440ec4830a81) (w 0x20862b8828a903f 0x42a411c3a70a81 0x111c28e482585aa 0x1992414c4c1104f))) (q (q (w 0x1bbc332482b8372 0x20be2428536905b 0x42a418c50d09ad 0x94436648338432) (w 0x20de24284b4906b 0x1a22300c6390c01 0xe8418d46398566 0x20ee08481ce9073)) (q (w 0x90241ec18305b9 0x1894263483f83a2 0x85428545738ae6 0xa8a312c5250a56) (w 0x111c295484183a2 0x14a40a684669087 0x52429548458a4a 0x21260b581b0908f))))) (q (q (q (q (w 0x129a425c60f08e1 0x213629d853f0316 0xc3a427c1b30621 0x734428c3110422) (w 0x16fa429c1070212 0x16fe18980010fc2 0x1f8a3f0c20b0619 0xa020ecc1d303b2)) (q (w 0x2156187830d028a 0x90242bc41d09ad 0x7c4151485983e2 0x217615f82a090b7) (w 0x14ea3abc7570205 0xccc194485f8746 0x1e263c4841690c3 0x101e20383190811))) (q (q (w 0x42a204c5f30c45 0xe9c26a4623827e 0xfc00e800890c7 0x14940a68528807f) (w 0x219e0f884dc90cb 0x8f2434c25d0f01 0x1384385486b83ca 0x21be387841690db)) (q (w 0xf6c438c5dd0c95 0x15341f588738a8e 0xd1c1a585be90eb 0x21e60c5853a90ef) (w 0xc0243dc18b0215 0x105215cc54f0572 0x1e6e1be83710f36 0x106a43ec4570981)))) (q (q (q (w 0x16fa43fc3b70eda 0x13022dfc38d070e 0x57c0854881888e 0x220e093811d0012) (w 0x1f1c25e84a30635 0x83c10c829c910b 0x22261f583e0910f 0x105a40ac8150361)) (q (w 0x17c2445c3df0bb6 0xbec29b44098812 0x223e13b810a911b 0x174e2e98703082d) (w 0x10fa381c37d0961 0x106a448c12108b6 0xb5c186489386f6 0x151c32885d6912b))) (q (q (w 0x225e32585468ca3 0x8fa44cc3fd10dd 0x21ba08fc11f04d2 0xb04186489b87d6) (w 0x190c322864a913b 0x192e29986438a8e 0xde42e1c5c30625 0x2286131810a913f)) (q (w 0x173c21b8227076d 0x17a42f986490c0a 0x1c3420a42278be2 0x17cc2eb45cf8c8e) (w 0x17c60b6872e8baf 0xa44323c5710ca5 0x51c08546498a8e 0x17d42dd82b88e1b))))))) (q (q (q (q (q (q (w 0x168e2de85a28573 0x228e2a3822b0ca6 0x8ba452c10110dd 0xdf425a48a78b46) (w 0x8f4010812c9153 0xeec20a48ab8476 0x1c5e38b8546915b 0xed2457c145047d)) (q (w 0x8f2458c5ed0eba 0x4fc29548b380ee 0x42a45ac45f087e 0x48421f48b78412) (w 0x13dc0f384d69173 0x22f6139810a9177 0x10f421f80250651 0x10f438a8444917f))) (q (q (w 0x230622b85248e2b 0x119a461c4f30a75 0x50c23348c58292 0x13dc0f384d8918f) (w 0xedc3b684149193 0xc4e2e083129197 0x14322e0c41d09a9 0x233626a84dd041e)) (q (w 0x10c421b813508a9 0x173e2e78546826b 0x21da467c4630215 0x234e1c688d1870e) (w 0x151a2f1c5f30bc5 0xae420b45f38c8e 0x11ec024834e8573 0x17cc146464788fa)))) (q (q (q (w 0x17ce0e4810a851b 0x235620e834508f5 0x21c62a3887107bd 0x235e06a82c1053d) (w 0xdba46cc3e50829 0xc8437848db8642 0x237e23588be91bb 0x12ea470c0750011)) (q (w 0x8411d48e388ae 0x99c29448e5847a 0x1eee03887ba91cf 0x1de2416c2f51059) (w 0x16c424477984ca 0x47e053811e9093 0x1eba2cbc2e90b2d 0x155c3cd47af8612))) (q (q (w 0x1e262ad87888f37 0x22b2c5650001 0x158400045678ace 0x62b180008ac3) (w 0x40a2b1c5810205 0x161408145818b06 0x16162c381028b07 0xd5a081c5890205)) (q (w 0x194c2a343578b8a 0x151e32785468b0f 0x15fa1abc64506ad 0x18f42fb457f8b7a) (w 0x15e631e85788b13 0x17e22c0c63f0b01 0x18cc2b045bd8c66 0x160e31985828ac3))))) (q (q (q (q (w 0x22e2c6190c29 0x18642c240018c32 0x15962f385648b0b 0x15f2189c5e70625) (w 0x16c42c6457d8b62 0x159e2d885668b1b 0x1f222cbc54f0b2d 0x153444d45b185e2)) (q (w 0x17de1a488da8bcf 0xc022fcc1830215 0x1140b846158556 0x18ce38485b28c33) (w 0x42a31ec7170969 0x15942cd463f8396 0x19160e4863e8b37 0x218a327c76306e9))) (q (q (w 0xe7c26e4653873a 0x1e741f1439f89ae 0x1f2606a829e8ec7 0x22431c2b70ad1) (w 0x1d441f0489b81ba 0xacc1f980c90a6e 0x1d46094800887e7 0xe522e0c3850b81)) (q (w 0x1f41ca48db80ee 0x23ae319830491d3 0x42a476c38509b1 0x1406f48ef88be) (w 0x7cc054823c91e3 0x18f6242863c91e7 0x14d247ac45b0215 0xe3c43b48f78ede)))) (q (q (q (w 0xf7c3ce83b4871f 0x23e632085348f3b 0x223a47dc2430619 0x1cf4186488f84e2) (w 0x23fe04b83b491fb 0xc8c480c31f10ed 0x241618986089207 0x146a483c4930c8d)) (q (w 0x16ec31a8301100e 0x185a484c5d90ebe 0x114230bc48f0626 0x42a485c5810c0e) (w 0x1384352490d859e 0xc440d984b68d4b 0x732487c2430a22 0x2446188830d0306))) (q (q (w 0x186c31a890f0a39 0xc32487c6350a2e 0xafc1874913854a 0x12c248bc1c9122b) (w 0x13fc42649198e2e 0x246e1908430909b 0xa7a48ec2190a81 0x132a48fc0c303a2)) (q (w 0xd6c23d4921843e 0x21ce1a488729247 0xe0a492c37d0b9d 0x100418d492786be) (w 0x1df4188492987fe 0x217e1d0885e8efb 0x12f2247c613091d 0x2332495c4bf0676)))))) (q (q (q (q (q (w 0x341ba48cd884e 0x11ea496c323076e 0x814278492f884e 0x135a278c5170a3a) (w 0x48411f493189f6 0xdc00685669267 0x42a006c37306de 0x15a43054037827a)) (q (w 0x14d439f84168c17 0x24de107810a926b 0xcd62228335087d 0x105a49cc2c30541) (w 0xddc25d48b19162 0x24bc1ad86469277 0x1fe4150492f884e 0xcfc39c47f98546))) (q (q (w 0x364150493d8672 0x1d0a49fc16d01b3 0xeca4a0c2ad0c66 0x144c29a49438642) (w 0x25161d6836e8a27 0x251e14f817d0c31 0xafc4a4c1650541 0x253626f870a9297)) (q (w 0x8ea4a7c2110c45 0x1b4048495183e2 0x42a4a9c0bf0182 0x201c18049558596) (w 0xb1c4aa48078e16 0x15be2b7872292ab 0xc2a4abc90508a5 0x94095495984ce)))) (q (q (q (w 0x14ee24f853a92b7 0x256e21f895b0879 0x90411f820903f5 0x257e055812912bb) (w 0x90c4b0c3bb0a51 0x2596180886f12c7 0x10524b3c4610635 0x22fa4b4c3f5077a)) (q (w 0xc6a4b5c43d0666 0xc424b6c3cd0796 0xd7c37a496f84f2 0x9ec08546f58742) (w 0x25ce13c852a92e3 0x25d624d82cb0a81 0x14044bbc2c70a7d 0x25ee223843c92f3))) (q (q (w 0x9023eac7d50011 0x984294497d83de 0xb140f1829e92ff 0x260e10c850a9303) (w 0x126c4c2c2db0a81 0x2626135852a930f 0x514295498b88be 0x26362498463097a)) (q (w 0x11f24c7c5010215 0xe241c74991883a 0xe3e0f780088713 0x4844c9c1e30215) (w 0x105c2ed83e0932b 0x26660118860932f 0x21da4cdc0c301f1 0xe2c4a1499d8132))))) (q (q (q (q (w 0x12fa328c651133f 0x13dc4bf49a186ee 0x268e432810a92ff 0x24324d2c8b512b5) (w 0x1d14308490d85a6 0x269e0f8829e8c23 0x26a627b81eb09b1 0x135a4d5c4a10a79)) (q (w 0xc2a474c4d511d2 0x125418d49ad857e 0x20ce0c18832935f 0x211215bc2b70fc5) (w 0x4b2422c31709fe 0x1f8a4d8c46308ae 0x126c29e49b38136 0x23fe1e188fe936b))) (q (q (w 0x26de295826d1349 0xb2426c84d0635 0x217c1e749b9828e 0x15ca4ddc493127a) (w 0x18dc20b4573883a 0x1d3616a874c8c6f 0x15a24dec3170809 0x77a0ddc1bb037a)) (q (w 0x99c18641bd83fa 0x20e61ad883883bf 0x15724dfc4f509a9 0x217c18d49c180d2) (w 0x130249ec493127a 0xc641e749c3828a 0x86418649c5862a 0x27262868731138f)))) (q (q (q (w 0xc3a4e5c20b0bf1 0x27360e484bf0316 0x7724e7c1f50545 0xc4c31841dd8b32) (w 0x12c4204841a8b33 0x12c601989c08813 0x14aa318c5d70c55 0x274622f89c184f6)) (q (w 0x11ca4e9c0830011 0x9542b449d58846 0x276618c84a693af 0x106c28e84af0609) (w 0x1c243a286f90b66 0xed2257c7230c9a 0xe2c1d949db8716 0x277e17e851c93bb))) (q (q (w 0xa3a4f0c72f053d 0x1d3418645ab8b56 0x2796280852893c7 0x14fa4f3c5010a7d) (w 0x13ec29e49e989f6 0x27b62b8828e93d7 0x42a4f7c1870a79 0xe8c28549f1857a)) (q (w 0x7324fac52713e7 0x12da4fbc1070212 0x113e2a28381089e 0x1c524fcc0c907bd) (w 0x49c21449fb884e 0xda4fec169035e 0xb3434240378416 0x27fe1f583ed0d6a)))))))) (q (q (q (q (q (q (q (w 0x202500c1670541 0x2cc1cc820300c6 0x3841ef813702f2 0x1684180874301c6) (w 0x17d42f485bb0afe 0xff415c40638556 0x2ce12c86b28103 0x1202070c1690545)) (q (w 0x18cc2cb40e3884e 0x5e616487f0826f 0xad418042038542 0x94c18042b984aa) (w 0x6dc0814253854e 0x82c1514399836a 0xfb4445457f8542 0xe8c1cd84d48b2f))) (q (q (w 0x280e0b482a08e87 0x6b2502c4270e85 0xe6c1ca4a078382 0x282e105853e9413) (w 0x1e7e4ee838b0f3d 0x10fa506c11d0215 0x1be428b4a0f823a 0x236e1cd88da9423)) (q (w 0x176e20b85db07b5 0x193e190864f133d 0x1d8e1c58763133d 0xd3a509c1eb0539) (w 0x2856240847d06ba 0xf4e1e9831707a9 0xc421eac59909e1 0x9bc18644f184ea)))) (q (q (q (w 0xa7a50bc2cf0b33 0xb3c1864a1983ea 0x286e0a1812e859f 0x28760f584f709ad) (w 0x27c250fc11d0355 0x1e414e49f1857e 0x3242d84a218542 0x288e03481568b63)) (q (w 0x1efa512c14b005d 0x66a513c1050382 0xd641c14a298b2a 0x60c10582e69457) (w 0x135410781f6945b 0x6040854a2f89ba 0x28ce0b387f89463 0x12f251ac125047d))) (q (q (w 0x50c0954a378302 0x11ca51cc43d088a 0xcfc2214a3b883a 0x28fe1b18404947b) (w 0x132a520c53f0a7a 0x120c23f4a4383b6 0x54c4204a45868a 0x137c1dd85249083)) (q (w 0x292631384ca948f 0x8a2525c5950331 0x83c29e4a4d83b6 0x29460e489ac949f) (w 0x8a4529c1910515 0x7400f844494ab 0x29661cd831a94af 0x202a3dac7b50cb9))))) (q (q (q (q (w 0x2ac470480b82a6 0x2252dc23f0476 0x115c21f4a5d8146 0x41409e87f494bf) (w 0x8ec055812d020e 0xddc44047f5847a 0x74c158828a9103 0x12942a042b185de)) (q (w 0x26be3e389ae94c3 0x1d0c531c4f311d1 0x126c165853c94cb 0x219439a82090216) (w 0x135403e8a650a52 0x1202532c4f309ae 0x23a21aec47d06ba 0xc841b94a678e86))) (q (q (w 0x1c043c986a894d3 0x155c1be84088f27 0x3ac18882e68813 0x29b6179865a94d7) (w 0x11f2537c1450a4d 0x11c1a74a71892e 0x11f40c584810542 0x824085816506ba)) (q (w 0x1f4294873510ca 0x299e26a8a6709ae 0x1c0a539c37d06e1 0x20842c347038aae) (w 0x196a53ac2ad1043 0xbbc32e4a7784ca 0x1d143154a7794ee 0x29e61e0888a8c57)))) (q (q (q (w 0xfe0d6803f0355 0x9d413789150215 0x29ee15f810a922b 0x29da53ec05b1019) (w 0x9bc3bb4915922a 0x19623bbc91504ea 0x9943bb891594da 0x29b60ae810a8eef)) (q (w 0xfa53bc0dd0541 0x57453fc2a11442 0x14f41d385089503 0x2a163bb865e9507) (w 0x2a1e09180a70481 0x2a2626b839f0e61 0x6ac0d7815f1019 0x18dc28d4a8b8382))) (q (q (w 0xa8c0bf829e8c6f 0x1ca639486b6951b 0x111412081f30859 0xbc4354869b14fa) (w 0xcd4194469b85de 0x2a4619086c4951f 0xa72549c427087d 0x4fc0d54a958422)) (q (w 0x2a0c4ba4a97828a 0x1112541c2cb0936 0x13743654a99863a 0x15141c58a789537) (w 0x2a7616587cc94f3 0x2a7e26c839d0729 0x208c2844aa18a7e 0x2a8e174865c9047)))))) (q (q (q (q (q (w 0x2a9e0f78aa5950a 0x902554ca6d0545 0xbb432c4aa7954e 0x289a556ca851557) (w 0x126c23e4aaf8942 0x2a92559c1611563 0x2a9c1188aad1552 0xa82552c26904be)) (q (w 0x42c553c15d1026 0x197453e826904be 0x2ab45528a8505d2 0x2aa6175865a954b) (w 0x2a965528ab5950a 0x6b43eb8aa70fb9 0x1a9c3a0800902ce 0x294051809f0e02))) (q (q (w 0xbac17682e9154a 0x82454a4701950a 0x141e41185068e83 0x1f761f583ed0d29) (w 0x208e55a81230361 0x197254ac0dd0cb9 0x2a540048aa581b6 0x2ade1748aa4952b)) (q (w 0x208c55b889b1545 0x1c02411c701150a 0x2454282e9154a 0x2ab4411805d00b6) (w 0x9a412f810a8e03 0xbb40ae86589047 0x97c13487010216 0xba432e8a85156a)))) (q (q (q (w 0x9740854701950a 0x1a0c07e866e9137 0x2a8e17886588d07 0x12fa34cc6990e51) (w 0xb4c08547298706 0x1adc17786a8954b 0xbbc32d472b8e56 0x2ade1f68686955b)) (q (w 0x12f255cc3ed0d09 0x4fc0974abb8926 0x2af60d681ab00ba 0x197a55fc34906dd) (w 0xb240854aa99552 0x105c30884729583 0x18462a283ed0692 0x2b0e36382eb0d59))) (q (q (w 0x197a555caab0cbd 0xd243314ac585da 0x2b26131889a958f 0x1f62113c227082d) (w 0x13cc29e4acb828a 0x174e2e989da959b 0x2b3e187817d0541 0x2da458c5451161)) (q (w 0xa43f3c0bf0fce 0xa5c0d44ad18146 0xaf41864ad3861e 0x19ec085877715ab) (w 0x197c0e381c3037e 0x113c4694ad7922a 0x16842b683e107be 0x3e42f485ef0186))))) (q (q (q (q (w 0x19d41be80a3082a 0x1e02227c00b0a8a 0x1ddc56cc30d057a 0x2b5c227865515b7) (w 0x113e0d9891500ba 0xd2450487631535 0x1b1c3628a85017e 0xa6414b830f0cea)) (q (w 0x8409380f90186 0x6bc0b489fd002e 0x27f602e8005035a 0x113c33f8adb0d99) (w 0x2b62227c91513fa 0x42a56bc1bf111e 0x111256cc00515a2 0x18a42668127083a))) (q (q (w 0xc842ef82230d8a 0x1e7c1ef879d063a 0x1362111c2eb0716 0x13dc0f585291412) (w 0x2dc1e580908f3b 0x29b40d88017017e 0x88c365879d15a2 0x28c54280f90186)) (q (w 0x27f42278ad70cea 0x245402e80050fba 0x2b6c188422385d6 0xf0433f444f8eee) (w 0x574447444f889e 0x113c56b81ad0622 0x86c536444f80ba 0xa436681b10a52)))) (q (q (q (w 0x2ec05f83c1002e 0x113c33a80a3150a 0xbac02e82230776 0xd8c2534223922a) (w 0x14fc29e8169089f 0x1e7610a87410eef 0x27f618687010ca9 0x101456dc9c50175)) (q (w 0x150428085050436 0x183c23884830a7a 0xd2456c83e10bc2 0x1a2436383ed150a) (w 0x57414b89fd0cea 0x3cc061815302d2 0x1c04104828093fb 0xb0c1868ad7053a))) (q (q (w 0xb1c14e4281922a 0x2dc1d280910f76 0xa0433a8a85017e 0x6b40d880170236) (w 0x17400280f313fa 0xa0648a82eb0446 0xc343c08209053d 0x28c0d786750586)) (q (w 0x88c14080f90042 0x196c48a805d05d6 0xa060a380b68447 0x2a9c0d680370361) (w 0x3740b382a10546 0x2a1600489fd922a 0x2b5e06d809f01f1 0x29f448a4a85950a))))))) (q (q (q (q (q (q (w 0xa8c03887ea95b3 0xc4432f47eb8346 0x2b6406d809f0fd6 0x2a1648a8ab5150a) (w 0x42c15e81e90535 0xa6e0d181bf0386 0x196c1758a850ca9 0x4fc0d742238446)) (q (w 0x42c20381c314d6 0x2a9c16182bd00a2 0x3e40368075053e 0x1dca028c00701b6) (w 0xc341878aa70fae 0xa6c1874407922a 0x29ae02e805b0012 0x19d406a82c1080e))) (q (q (w 0x88c48a867105d6 0x1fac1888aa8950b 0x3545428ab5013e 0x29f448a805d0446) (w 0x83408547eb922a 0x3b41b28052956b 0x27f452e4add81d2 0x1fac06a8ad701f2)) (q (w 0x101a111c223150a 0x35455482c114fa 0x5a450a47eb922a 0x2a163c081ae93fb) (w 0x101c15e80ad0042 0x2bc48a8ad901f2 0xbac35540ad8446 0x107454d44078d8a)))) (q (q (q (w 0x22c430883850716 0x13743584a9b8786 0x18441c2838b083a 0x2a6c17583c31162) (w 0x2a6e1c588b08c23 0x2b6634282eb0d11 0x265a056c0ad1551 0x3f41e183ed0692)) (q (w 0x265e06182230a8a 0x3f41e183ed044d 0x101c50a8321083a 0x2b0c0b48719024e) (w 0x2b6432d8009132e 0x88c48a854514fa 0x89e05680dd0fd6 0x101e15e87410619))) (q (q (w 0xc3a4cbc03f0f02 0x2b7e4cb82970342 0x1e04186821509b1 0x6c436e82970532) (w 0xe2c56f8ad30e32 0x3f41e1888b070a 0x5a44cb4ad38186 0xfb456949978d1a)) (q (w 0x23b24cbc0f5132e 0x15144cb48ed89be 0x2b43f58223122a 0x3f453c4997844e) (w 0x1f7432b86690cce 0x129c1ca853d09b2 0x9c0178315062e 0x71c0df846d015e))))) (q (q (q (q (w 0x25c43f402f8386 0x199407e83c506fa 0x151432b865b0cd2 0x101c0d0802f063a) (w 0x223c104821501e6 0x88c3c082bd061a 0x265c05680c30fd6 0x89c0e381bf00ba)) (q (w 0xa5c187402f922a 0x89c056802f007e 0x2b406e8009122a 0xaf43118310805f) (w 0x3f41f68610815b 0x14401742279586 0x89c56c4051922a 0x54c049822300a2))) (q (q (w 0x3e403a82a302d2 0x14648a802f01b6 0x89e36782eb0d69 0x2aa2203c2eb0cbd) (w 0x3e403a805111ae 0xc3a028c02f01b6 0x184616189390346 0x1992311c0db14d5)) (q (w 0xf0c3cd814d0fa2 0x88c33183490216 0xaf415f861100aa 0xbc06d81690c46) (w 0x1440d18aa90622 0x36c30887dd122a 0xbc02886230582 0x6aa111caa9122a)))) (q (q (q (w 0x14431182bf015a 0xbc1118aa9122a 0xbc06d89150536 0x2a5a017caa900a2) (w 0x9dc188405182d2 0x286403d84d8815b 0x14f4227853e8447 0xaf43ce830c8537)) (q (w 0x295c09381ae889f 0x6c01081ae8c23 0x8fc11d862391c2 0x1e760e0810a8f37) (w 0xd7c20247eb838a 0x265e1d3892906bf 0x28660c581871501 0x10ac535c16114e1))) (q (q (w 0x7960f981e50216 0x149c294833f118d 0xc5c463852a94f3 0x231e53c850b0746) (w 0x6aa561c3190705 0x1062569c181030e 0x1040b94ad986fa 0x41454b8adf835e)) (q (w 0xc2a570c145027e 0x24744044ae38586 0x265c2a0491d8926 0x115c25e49978a7a) (w 0x1404163853c95cb 0x2ba613b8ae295cf 0xf82575c4930a79 0x121448c4aed8692)))))) (q (q (q (q (q (w 0xb6429f49198a96 0x53419f846a95df 0xccc37f45238a46 0x117c21f4af1867e) (w 0x164e2c9819c95e7 0xb8a57ac3e50a81 0x26b2170c2e10212 0x154c37642e384ce)) (q (w 0xb6c2a14af78a9a 0x92c47545439252 0x151a57cc1010ab6 0x2ea389c41f0e26) (w 0x1d940854afb8e02 0x2ac0044afd921a 0x2c06133852a95ff 0x1740558123004d))) (q (q (w 0xc3441983109607 0x1bec419c2670a52 0xc42582caad0776 0x2c260e18b0784c6) (w 0xba432f8aad160a 0x2c2e174865e960b 0x19e2586c3490dc1 0xf0c33e4b0f8786)) (q (w 0x21ee43d84be8cfb 0x7ea020c0410355 0x2c4611f823b00ea 0x2c161788b050cb1) (w 0xc440c182170e19 0x29457d80bf061a 0x1c041dd86990d2e 0x14ac1e086cc8d2f)))) (q (q (q (w 0x464091802d0686 0x2fc05283bb047e 0x1c041dd872b014a 0x2bec55a823c8e1b) (w 0x6fc0e183bb014a 0x1daa55ac7010622 0x2ad408582190a52 0x6fc0e1830d0776)) (q (w 0x1a5c38687010622 0xbbc17882e9050a 0xcf401642ef960a 0x10602081ae8d2f) (w 0x1f4429383a3135d 0x18c4266470d8a56 0x6ba318c38b13b6 0x1f424d7c1490286))) (q (q (w 0x7a414f4ab588c6 0x2c16190887e95f7 0x2c4e1dd852b0df5 0x3e2506ca0d0851) (w 0x102c1ed4b158f1e 0x255e18f8956962f 0x23da58cc2791139 0x179c44b870b05f2)) (q (w 0x207425a48f787d6 0x1c24492861b07ca 0xfb41f04b1b86fa 0x2c7e04480c0963b) (w 0xf42282c5050635 0x20da590c3150632 0x15242d648378a96 0x20be2a5882e8b5b))))) (q (q (q (q (w 0x94a15cc5490571 0x155c56c425385d2 0x2a0e0848a8295b3 0x113a4afc00512bd) (w 0x41c568444f8212 0x2ad60828ab495a3 0x1c1a4abc32112ad 0x152443647078aa2)) (q (w 0x24962ab892490db 0x29d24a0c2e91281 0xbac57c4a7585d2 0x22962ad88a485d7) (w 0x24222a8c551121d 0xbbc03149098aaa 0x243e2a6896880c7 0x28ca111c1f50445))) (q (q (w 0x145684969800e 0x25062a789409467 0x18a53ac54f14e9 0x155c58d40638192) (w 0x2be615586f695a3 0x2572418c39f1061 0x138431d495d8246 0x11242a8463b93ba)) (q (w 0x2c8e24986ae9637 0x286a478c00311e1 0x21ea21dc0250876 0xc44187885104c6) (w 0x5ca43dc377155a 0x2c960d580410302 0xfca593c25d0615 0x21ec58543f38692)))) (q (q (q (w 0x2ca6190843490f7 0x6b4091816b0011 0x18ea595ca7d035e 0x11dc21f86c50642) (w 0x2aec25e86cd0d9e 0x42c365814d04d6 0x584121820903e6 0x15140d58a5b0482)) (q (w 0xa1434c82e905de 0x18ee55680a9000e 0x267c21b85fd0849 0x171c3af85ff001a) (w 0x151420a88cb0bd2 0x2aec29087be801b 0xfac36784931012 0xbbc190800d07ca))) (q (q (w 0x464086846d10f6 0x1a6455681250d8a 0xd3a006c2e9050a 0x79411e45c786b2) (w 0x18ec0928119001a 0x2a403082850d32 0xd24327400d955a 0x7960c087be80c3)) (q (w 0x10cc30285cd0bed 0x12f436286c7088e 0x6bc08686c7083e 0x148426b463b8d8a) (w 0x7cc3808283097a 0x18ec365452191e6 0x10a408481810a42 0x6b4092811902e6))))))))) (q (q (q (q (q (q (q (q (w 0x1a6443d82e9035e 0x345568007050a 0x111c59284bc8a43 0x107c21b8431021a) (w 0x1724300800d0d8e 0xc8443d805506e6 0xba414286990a42 0x1b2c0f984dc8c77)) (q (w 0x1d741d983850c76 0x10a419083730b92 0x21ec55682ef0d8a 0xba42908055001a) (w 0x7cc21683348b93 0x49434d82410652 0x1a6417485210b92 0x2ab40548005050a))) (q (q (w 0x172c2fb400d801a 0x3e404983b70baa 0x1b1c43d82ef0642 0x11409286c51656) (w 0x6b40d781230012 0x1a640068a7d155a 0x2144006c2e9050a 0x172613383108a43)) (q (w 0x12f4495812508d2 0x2ab40bf818b0356 0x11a600685210216 0xc3a290c3210db1) (w 0x2ab4583800d08d2 0x1efa006caa3001a 0x8fa234c1250232 0x8ec470801b8036)))) (q (q (q (w 0x172432f45d5847e 0x10522e4caad05d2 0x29e231dc3b307ae 0x7cc120464f824a) (w 0x193c11f469b8152 0xfe022803e8c9f 0x1b2e21f833508d5 0x902404c30f1615)) (q (w 0x5fc404487b8abe 0x2c2c5568ac90356 0x1040d78aad0baa 0x20262a28b048bab) (w 0x16c0d6804501f1 0x15442ff8b289197 0x49433045518892 0x19a2470caad0baa))) (q (q (w 0x172417788e10aa2 0x199458585d5021a 0xdf43324551801a 0x3600685510b93) (w 0x23a22a8c4490cc1 0x3432c45d58ca6 0x1240b7400d85e2 0x114a024c47d08f6)) (q (w 0xb3c085416f8c16 0x114e091800885e3 0x864293460b94b6 0x23860f3823a8ca7) (w 0x12aa30eca110c39 0x1ba2508c47d06ba 0x12da582c6d50892 0x6cc17785450c3a))))) (q (q (q (q (w 0x1bf230ec37d001a 0x340d982ef0a8a 0x2a3c22246fd86fa 0xba4434865e951f) (w 0xba6551800d155a 0xc32434c9c70a4d 0x42c43484670f5e 0xba400681c3037e)) (q (w 0x2ab455184ad1616 0xc3419f865290d3 0x2ab408588691066 0x2c2c0e181bf05d2) (w 0xba6334800d1546 0x2ab412e87e10479 0x2a8c0e181bf0216 0x199a419cb0b001a))) (q (q (w 0x10cc20e84c509b6 0x17fc5568237021a 0x186c3af83b5070a 0x137c17788330126) (w 0x49433082e90c3a 0xba42a88aad1546 0xbbe5568aa3024a 0x15141778551096d)) (q (w 0x494174837d0366 0xbbe5568aa3001a 0x90c11d87e11615 0xbbc55682e90dfa) (w 0x2c2c0e181bf0216 0xba42a8800d1546 0x974470842c898b 0x1b2c004810b1092)))) (q (q (q (w 0x6fc0e182ef098a 0x20cc05480ab1616 0x2ab425682e90a1e 0x11ca174caa3001a) (w 0x71c33242ef8692 0xba4551800d1616 0x1fc1cd80bc801b 0x5840d54087810e)) (q (w 0xba606b8008817b 0xb8a262c00d0cb9 0x1cc14f42e38392 0x136e30c829e80e7) (w 0xd7a2a2c4770979 0x15021afc4bf09f2 0x141c4d545518942 0x60414e45ff8942))) (q (q (w 0x1bf60df89ac8c3b 0x1f0c3f0c1a10615 0x70c18547c3857a 0x21a622485189067) (w 0xa72470c16914fd 0x8c11f49c783e2 0x2ab60dd85c29547 0x2a0a583c5070a79)) (q (w 0x2c2e15f8165138e 0xa6c58389d90a11 0x6e00e801a93b3 0xce619d83390a55) (w 0x142e0f881e30a15 0x2cae4ec8187160d 0x2cb6508818708f9 0x265611e8995047d)))))) (q (q (q (q (q (w 0xf7c476c8ed0a69 0x105c39f85ac965f 0x27d64fa8b008b5b 0x1c2447c4b3188c6) (w 0x149c4f9852a91f3 0x2cd613b845f1667 0xa7a59bc1db0455 0x21e429f4b39858e)) (q (w 0x9a408c823e90f3 0x2cf60ae8a209677 0x2cfe120894f0479 0x2d0629385390979) (w 0x19825a1c1cb0615 0x149a5a2c65b0226 0x2d1e185853d0972 0x2d1a5a4c45712b5))) (q (q (w 0xc2c0e48b43131e 0x13cc293498f8e9a 0x1afc03086b89687 0x241422a40618d76) (w 0x24160e580ac88ab 0xb0c14e498f931e 0x223e447898e968f 0x6aa5a5c2c30a79)) (q (w 0x223a5a6c10d02a6 0x154c2b747ad8f5a 0x2d3e07e8654911f 0x6b2526c00d1499) (w 0xc00e8b5182e6 0x2d56168830c96a7 0x1b5a525ca4b0b0d 0x151a5abc6b30226)))) (q (q (q (w 0xa325acc00d0a96 0x7ac498428d801a 0x2ac60b28ab09263 0xc0a5adc165138d) (w 0xe2c5214b5d8372 0x258626f89609487 0xdc419083490da1 0x1bbc3644b5f86e6)) (q (w 0x44c36846ef9056 0x20ae0ce872d0d5a 0x7da09bc54f026d 0x9344754b61800e) (w 0x264c3e1823a96c7 0xc2c37e81c30216 0xa7411881aa8f87 0x25c6139897096cb))) (q (q (w 0x2b4a2d5c5ab07c1 0x28c07c4b67824a 0x218a5b5c05d16d3 0xfd42e14863856a) (w 0xf1c44943f587f2 0x10fc4d786ca87f3 0x2db608984329127 0x6b25b7c93f0011)) (q (w 0x2dce4008b7182d6 0x21ba5baca57151d 0xfd438486410a26 0xae418083f90ad2) (w 0x1c242d987090bd2 0x157c4be80088573 0x2dde0d38b148a27 0x2bca5bcc4570a4d))))) (q (q (q (q (w 0x2dee2138af3823a 0x1f42247c583091d 0x161a5becae50302 0x34407c49ed93da) (w 0xe7c1ca4b7f813e 0x19044764b8189ba 0x23b61f5870910ea 0x2cba5c1c8510215)) (q (w 0x287a597c76f0bba 0x9c42944b8595be 0xcc41944b8789ee 0x2e2e1a1802c9713) (w 0xc125c6c45b1575 0x24ac49447498e92 0x2bd25c7c4a10a82 0xcf42604b918906))) (q (q (w 0xdfc556433d8686 0x2dc00b87e886ff 0x2e4e10882170176 0x10a250dc01d1435) (w 0x27e25cac96d0932 0x25b42954b9787da 0x2e6613d849f08c6 0x205a5cdc09301f1)) (q (w 0x13cc29f4817801a 0x16cc2d38816973b 0x53455d8ae08b4f 0x2e861f6856e973f) (w 0x16ec4b24ba3801a 0x1643f149658b0e 0x4dc10e8198974b 0x342a785870b2a)))) (q (q (q (w 0x13a42644ba794ea 0x15942fe81030842 0x44408780650ace 0x76c0068a4d166e) (w 0x93c08782289753 0xf1e1e38414849f 0x3e25d5c2710619 0x5644104bad80aa)) (q (w 0x1545cd4821801a 0x2b925d7c19d045e 0x16242104bb18906 0x132429784b49767) (w 0x193438486290c36 0x109c53244b58a96 0x2ed603e81f68a5f 0x15925dbc4f90a7d))) (q (q (w 0x16bc15d80c7018a 0x12fa063c1030b0a 0x9d42f94bb98926 0x109c5474bbb861e) (w 0x5f40c3847e977b 0x13042518966977f 0x1a40de44a3897e 0x6f6006828f0516)) (q (w 0x28d411d80410c45 0x83c4634623824a 0x1544cd48c794f2 0x2f06108853c92cf) (w 0x2f025cfc1c5173d 0x1043cd4bc1842a 0x2f0e20f84cc8f37 0x2f1625f892b132d))))))) (q (q (q (q (q (q (w 0x162c5a1833f1189 0x2e7419f8928918b 0x15ba5e3c58b1686 0x53445c4bc987ca) (w 0x30c41f82909173 0x66402a810d01f2 0x15c40ac800d0e5a 0x210c25b41998b2a)) (q (w 0x210e30d83bb107f 0x2f2e1be870915a2 0x2f3610582110475 0x6b245bc17d116d) (w 0xd2440c4bcf94fa 0x41c5c9823897a3 0x1c3425e42398416 0x115c0e388aa8e1b))) (q (q (w 0x138434a4bd384ce 0x179c3674bd58d22 0x2f66126868497af 0x7825edc18305cd) (w 0xfac37641e18b36 0x3660b380d88b37 0xa7c151817f05cd 0x2f7e2b2839897bb)) (q (w 0x62c5f0c1810541 0xc8438986de97c7 0x42c23186ae97cb 0x14d426f896497cf) (w 0x6bc32c49658c86 0x6cc02a810d032a 0x78603481e0832b 0x14ca514ca290b0d)))) (q (q (q (w 0xfd42e1841906aa 0x1e221aac3bf077a 0x127423f43f58776 0x1fee19087fa893b) (w 0x28225f4c4630e19 0x1e842954beb80f6 0x2fb620b8ad90776 0x134626884d314cd)) (q (w 0x2b92269c96d0a51 0x132a5f7c18b0306 0x175c31483b512c2 0x228c391864d0486) (w 0x2fce2a6866a97e3 0x105c5fac3c10cd1 0x1aac22b86ae97ef 0x2fee22b866097f3))) (q (q (w 0x26b64d6817d10b9 0x199a5fec45f0885 0xcfc1e84bff83d6 0x300629485270742) (w 0x19c247cc3eb11f1 0x19d2059c7f30166 0x19523f9c7f3106a 0xe8c28548358786)) (q (w 0x300e22b8b790a56 0x301633a82ed0cdd 0x14a2603c1b90ded 0x2b32604c50104e6) (w 0x268a51fcb9d147e 0x156c32f4c0b89e6 0x16460898590981b 0x19a2607c13d12b5))))) (q (q (q (q (w 0x204420b4c11849a 0x16e437c87450a36 0x124c36f45b58b6a 0x124c3314c138dca) (w 0x203c2654c158cca 0xb2c30e480f87ca 0x305e411823c8c3b 0x1f2e08481810f95)) (q (w 0x7e400381711441 0x30663e5829b0a02 0x306e08983210e25 0x252226dc4db0539) (w 0xb2c5f049498596 0x307624c896c97c3 0xf2c22f8b9511d1 0x42c13d88651686))) (q (q (w 0x7e25cac4f303d6 0x127c003896d1812 0x2f841508c1902e2 0x30662e4871082e3) (w 0x195a2a8c2cb0aa1 0x2fde5fb8c1f87da 0x3086334824d0cb5 0x308e385881110dd)) (q (w 0x2c1a454c1b91151 0xa7c08581f117c2 0x1ba45f286d697c3 0xa840b689d897cb) (w 0x1bc1d5809093b3 0x30961f5866a8123 0x249e4958927097d 0x19642e486ef0e91)))) (q (q (q (w 0xde418983988ddf 0x111c4e0810a8e93 0xc0c2db856d096e 0x170a4e0c37d0372) (w 0x1d5a1fbc3fb07ee 0xf9420c43fb86f2 0x309e30e8c168eaf 0xf841ed806b0ab9)) (q (w 0x30a602c805706d6 0x29a2615c993182d 0x227a2c9c1130b26 0xab4335489f877a) (w 0x30be6128416985b 0x1a32618c9b11575 0xaac3dc8acd0926 0x275c18047b9854a))) (q (q (w 0x21bc1bd85b307ee 0x198a1fbc7110e12 0x90c11f49d78e5a 0x30ce0ce8305021a) (w 0x30562418bd11829 0x30d61f483e70625 0x1b4261bc4570a55 0x18740854b6f96de)) (q (w 0x30e43e5810a9873 0xeec205883e9873 0x229e45385d8907f 0x28fa61dc1eb09b5) (w 0xf8251fc58b0796 0x225c2b785dd06a6 0xfb4348435387d2 0x22ae4c988aa987b)))))) (q (q (q (q (q (w 0x2fc05b83a50f75 0x42c4c98b388f77 0xa7c49f872e9673 0x8fc00b87ba8e5f) (w 0x12fa61fc0a711ca 0x22495c92b1456 0x11842954a2b987e 0x14aa620c96d0636)) (q (w 0x22405b4c4388c6 0xb6c2008a60988b 0x162c0a18b1094c3 0x5c6224c478a56) (w 0x29c08f823f0216 0x156c2da8304988b 0x40c0aa828a8b6b 0x95412b823d03a2))) (q (q (w 0x111c49d41038486 0x31260f88c169277 0x1b4a625c2cd0cad 0x9a44994c4d8a5e) (w 0x132c40883de9267 0x156460348118716 0x313e0aa819a980f 0x24a254cc41d1531)) (q (w 0x4fc21f4c5188ba 0x76c1464c53829a 0x35406e8a2a98ab 0x55a62bc7c51457) (w 0x55e12482450132 0x3e231ec37d0c79 0x206e06a893f1036 0x13b404c82b705fd)))) (q (q (q (w 0x161c38588a30b76 0x26c0ab42b7849a 0xa740e8822f0452 0x161c2d18a4b02a6) (w 0x297407c415785da 0x156c07f87b6927f 0x55c06a868c8f6f 0x44c52581530542)) (q (w 0x15ec0674c5985da 0x16f44ea45618ac2 0x33c150857b02a6 0x22241c5838d0186) (w 0x3164331834910e6 0x183c39185e307d6 0xbb43db855b0a8e 0xd7406e834e8af7))) (q (q (w 0x54c20e82a10902 0x44c1908a4b086e 0x2dba240c5470c06 0x2b5c34580d516d2) (w 0x23441df84148b7b 0xf7c444838d06d6 0x5b452e49d587d6 0x275406182a101f2)) (q (w 0x1d1402b80590af6 0xbb42ad87230bc6 0x15822bdc05515ae 0x21cc2f1888900d6) (w 0xfac2ad87230f6e 0x1bc43d0406b8692 0x1074222843f063a 0x65c08984730db2))))) (q (q (q (q (w 0x17341a48157021a 0xbb42a3860f0e46 0x90c5f641578ab6 0x1f7434a80ff060a) (w 0x55c37084811036 0x1c8c2c387450b76 0x154176855b0af6 0x55e32c865d0cb6)) (q (w 0x3e40e880931145 0x1b7a240c0d5053e 0x24c451824d00d6 0x156c14f80f903a2) (w 0xd24346457b85da 0x297606180d51112 0x1edc39185e30af6 0x17c22bdc55b05da))) (q (q (w 0x3e45ea85f18146 0x30c47b829f0542 0x206c34989d50782 0x178c02b80590af6) (w 0x1edc2ad87230e8a 0x1ab22bdc2ed00aa 0x15c02c881b00d6 0xbb43db80550d0a)) (q (w 0x120434a457b8af6 0x1ad41268b6301fe 0xbb42ad857b0dda 0x93c15b448180aa) (w 0x168c27689d503c2 0x23dc43685e30e8a 0xf0412687230b0e 0x1b0c360805700b2)))) (q (q (q (w 0x156c0ab84810d4e 0xf720abc65905da 0xefc1bc836b0b7e 0xa820f0c4170832) (w 0x16540cd815314ba 0x1c8c2c387b70bc6 0x1a4215bc2ed0ab6 0x22241c5834501c6)) (q (w 0x54c15080c307be 0x16542de819b1036 0x1c8c2c387b70bc6 0xbb42ad859107d6) (w 0x28c397436b88da 0xada1eec0d501f2 0x54c514436b86d6 0x1a12240c0f50542))) (q (q (w 0xbb43db82b71036 0xbb42ad848106d6 0xdae33581570cb2 0x56e176815b00d5) (w 0xd141c580e30d7d 0x12061f5888907be 0x38c3608bf10d7d 0x21d41da83450782)) (q (w 0x15841c6809900d2 0x56c35d84810072 0x66c0ce81530222 0x161c2eb85e30b2a) (w 0x164435c87b70e46 0x55c1b586a70d86 0x38e32c82ed0ab6 0x30220abc0ff0b69)))))))) (q (q (q (q (q (q (q (w 0x28ca1b5cae7183a 0x3fc32b448184f6 0x28fc12186ef0ac3 0x2e544d58be301aa) (w 0xbb42ad8ad71542 0xf9456684f30cb2 0x2f8c5ca457b973a 0x2b342bd80f5053e)) (q (w 0x15040b8829e8af7 0x21cc1f183e50186 0x16d636887b30692 0x1a3407f83ed03c1) (w 0xe2c61e41e18ab6 0xd241f183e10b7b 0x1bbe06180d503c2 0xa7c0b88ae703f1))) (q (q (w 0x2b5c02b80590dde 0x1c8c3a285e300aa 0x10120b8c2ed0ab6 0x30244bc83630796) (w 0xa843e680d515ce 0x16540b8819a83f3 0x5c6176855b0b0e 0x3e408580d50901)) (q (w 0x240b280a306d6 0x28a21b5c16d15ae 0x5c41b5848180aa 0x7e40a982ed0ab6) (w 0x1c820b8c6590af6 0x14fc34984df0782 0xd241f083e507da 0x1c8c3a285e303c2)))) (q (q (q (w 0xbb402b80590ab6 0xf04126815683c3 0x1a4a0abc6df0d1a 0xf8420783ed16c6) (w 0x17342f1834906e2 0x3540ab872303c2 0x55e176855b0186 0x1b5c1a48a3b151d)) (q (w 0x434089824d0dbe 0x151c52588a30c1e 0x3e404980a305da 0x28a40a9855b00aa) (w 0xa7c15081d102a6 0x55e176855b02ae 0x101401483a10171 0x126c1b180e70216))) (q (q (w 0x24267853d0a7e 0x3cc06a80dd142a 0xa741508a2103d6 0x10144e280b883c3) (w 0x2408585410052 0x13ec27c809108ee 0x3cc14c8aa11702 0xdae0f0816502da)) (q (w 0xdac14f85f101f1 0x55c0f08ad707ba 0x17521b5c65902e2 0xf7629e853f08ee) (w 0x137c202c3c10a35 0x1be4334824d07ba 0xdac02a819b0b1e 0x156c0ab81e102a6))))) (q (q (q (q (w 0x7860b8865905da 0xd8c1d0802b0635 0x14fc05d80b70012 0x83444387410a7a) (w 0x28843e680f301ba 0x21c2015c29d0542 0x1ba41f6820d8716 0x8944ed436b8d26)) (q (w 0x3fc34883c11022 0x2d8c2eb85e30c52 0x156c391864d1496 0x30c06a836b05da) (w 0x2b5c49f82ed0ab6 0x55c015816d02a6 0x8965278b0682af 0xac0a9848102ad))) (q (q (w 0xbb42ad817103c2 0x2ae41f0402b8cb2 0x196a0abc0c301aa 0x1704439402b8056) (w 0x2e7424183e508de 0x5c61a484f3159a 0xd9c0858b99094d 0x15040778501031a)) (q (w 0xf9455b80c30a7e 0x1afc1c5887307c6 0xd242f1860f02e2 0x78635d87230a8e) (w 0x12644b68c091345 0xd9e2798acd0936 0x120c24988a90d79 0x23541ed436b8ab6)))) (q (q (q (w 0x150426f83e5098e 0x186c314836b0a7a 0x1c8c384864d0bc6 0x7841b386bf0716) (w 0x19721b5c2ed0ab6 0xa82015c0e30056 0x43452581531456 0x9b43e280a5047e)) (q (w 0xada071c2ed0ab6 0xc1407f869513aa 0x178c0058c3f0486 0x161c2dd87230e8a) (w 0x35406182ed0ab6 0xade06d80dd0012 0x1206150880b01f1 0x156c2c38595056e))) (q (q (w 0x312215bc0a505da 0x1e8c34844a796b6 0x163e1e086ec89f3 0x13e407f87b710de) (w 0x3543ee87230bc6 0x13e6176855b0186 0x2942c385950901 0x129c176855b09f2)) (q (w 0xade07180a5056e 0x7441f28c270a81 0x13e61c5881107be 0x10a2071c0e30cb1) (w 0x1e1406d8b810ea2 0x17060f88859053e 0x1b7434883491639 0x18a439185e309f2)))))) (q (q (q (q (q (w 0x30c06a855b0c9a 0x156c2c385950902 0xadc05285c105da 0x276400444818cb2) (w 0x7bc1128c570926 0x305c0838269023e 0x38c2538a831856 0x196415b80a50902)) (q (w 0x56c02c819c81c7 0x156c2c38a4b0b2a 0xcc0cd411f85da 0xac071865c856f) (w 0x1ac15b88888057 0x4442f1859502b6 0x156c08f87230b0e 0x14fa035c34905da))) (q (q (w 0x38e1f2840d129a 0x292c21981531321 0x4462a386030226 0xf7a08fc37b078d) (w 0x10520adc3e10712 0x18d4071851d1102 0x1c8c3848c230e8a 0xade13d8c4281c7)) (q (w 0xe2613984f70a51 0xbec431835510dd 0x107426a84df11f2 0x30c150815308e6) (w 0x190430786e31112 0xe141c585e30e8a 0x21cc39187090a8e 0x1b9c36d83eb0692)))) (q (q (q (w 0x6dc0dc82ed0ab6 0xddc2fb866086ab 0x42c0c084bf15ca 0xe1406189a90542) (w 0x30941a488731112 0x15ba1e3cab50cc6 0x12f41bb8483111a 0x1c2432081b30982)) (q (w 0x44c59444818ab6 0x178c2e683c6894f 0xbb40d9855b0e46 0x129c44085f6878f) (w 0xf1e1e3866a8be3 0x1f440c087cb0539 0xfac36c46ef897a 0x129c36887b310e6))) (q (q (w 0x10b45a486ef088e 0x151c3018ab5078e 0xf1e17681b30ab6 0x7ac08581811341) (w 0xa7c15085f70d62 0x21cc0ab8bf90716 0x1ad41f583490902 0x2ad40dc83c70d5a)) (q (w 0x1c8c2f185cd0366 0x55e1aa82ed0ab6 0x183c1f2881d08e1 0xd241c5854710e6) (w 0x16d20c0c6db0dc6 0xd242f884711762 0x180c39185e30b9a 0x21ca1e3c5470c1e))))) (q (q (q (q (w 0xd241c584711722 0x151c30783c70d62 0x7e40a981810cc6 0xbb42ad81570af6) (w 0x55e32c81b90366 0x17c40c0c4570d71 0xfac2e686030902 0xdac36187230a8e)) (q (w 0x55c35386bd0d76 0x6e40d982ed0ab6 0x12020abc6590056 0xfac12683c1104e) (w 0x1c2431a86e10dbe 0x218c47c41f98ab6 0x13541b5c5fd09be 0x54c239841d0846))) (q (q (w 0x22241c280c30542 0x183c39185e310ea 0x19ac261855b0a8e 0x6dc0d983490be2) (w 0x151c30187230b9a 0x14721e3c55b05da 0x15ee2ad824d0782 0x16d61a4838b10e9)) (q (w 0x111c2bd86ed0dd2 0x6cc0fc83c70dde 0xd542ad87090c6a 0xbf441341f985da) (w 0x1acc1f585e70902 0x1c2431a86b50ed6 0xbb40fc83c78ab6 0x3545f141f986aa)))) (q (q (q (w 0x137c347853d0536 0xf04611851b01fe 0x18d435786e5049a 0x38a1aac55b0e12) (w 0x156c12687218782 0x1d4617686690e5f 0x21bc1fc8c350731 0x38c12ac2fd04aa)) (q (w 0x1d140d9876b0d66 0xfe6176855b0e46 0x6cc17683550ea2 0x7e632c81f90372) (w 0x15ec1f584470901 0x1c2439786350d86 0x7e435386bd0d82 0x6cc176855b02ae))) (q (q (w 0x55e32c802b0372 0xc6c15a8351091d 0x137c27a88f90c96 0x1b4c213845d14ce) (w 0x6dc0da8447094e 0x151c30183eb08da 0x156c17681b90d5e 0x10941b58a6683f3)) (q (w 0x130c236855b083a 0x109c4b589a4856b 0x7e415a87fb0da6 0x1abc2a38603036e) (w 0x7e62ad82ed0372 0x13a404d809917bd 0xa7c0e884cb17e2 0x21d41ef834b0186))))))) (q (q (q (q (q (q (w 0x18a40fc86e30716 0xfac391864d0bc6 0xbb42ad86af0dce 0xadc45e42b58372) (w 0x13041b0896d0e1a 0xfac2404355897a 0x12f424b835486d7 0x180c0d984a7088e)) (q (w 0xd562ad82ed0a8e 0x2fec274c36b0cd5 0x196c17682b506aa 0x47c3a48414856b) (w 0x1c2c3a284ed09d6 0xfac12683c10e46 0x156c35786e70dca 0x1b5a1aac1b905da))) (q (q (w 0x18ea397c4a70af6 0x1bb4290836f0782 0x111c260836b06ee 0x175c2e681b30e5e) (w 0x1c2431a87230e8a 0x156c17685470c06 0x111c2bd86688a43 0x156c384863509d2)) (q (w 0xbb41e382ed09d3 0x196401582b506aa 0xcec4cb42b582ae 0xcee55d8bb90926) (w 0xac0d982b5105a 0x60436042b582ae 0x18d4301857b094e 0xdac3848547088e)))) (q (q (q (w 0x6e435e82ed0ab6 0x60419d86c28303 0x55c15a86a70d7a 0x196401581b90366) (w 0xbf417b82b882af 0x35407c42b58ab6 0x300c0968c3f0036 0x9b455a823d047e)) (q (w 0x1540cf42b9814a 0x4342ca81530c77 0x8fc2c382a101f2 0xbb42ad826d18ae) (w 0xbf42f34751814a 0x111c33483c10a3a 0x156c384863506d6 0x1d463a882ed0cd6))) (q (q (w 0x310429483ab0175 0x19723d1c26d12da 0x1964015882d0ea2 0x203c439475182ae) (w 0x13e23e5c6670716 0x199c33187cb123e 0x18a439185e3014a 0x1704176855b0c9a)) (q (w 0x1d1412a44f9814a 0x1b0439183c101c6 0x6cc17684f903c2 0xac0ab8751105a) (w 0x20b419d855b0cb2 0xae01581b30ea2 0x1aba071c2b70215 0x10541be86db00d6))))) (q (q (q (q (w 0x23e426f85290776 0x90c391874507d6 0xbb42c385bb05fe 0xb1447741578ab6) (w 0x249434786d30592 0x14a422383bb0222 0x14dc26f84830a4e 0x1c2432083eb11f2)) (q (w 0xbfc12186f701fe 0xbb415285870b76 0x258449241e18ab6 0x78435789ff11f2) (w 0x16ec17f824302ae 0x156c17682a50b0e 0x292c4208bae82af 0x7862c385a30b2a))) (q (q (w 0x255c0f08221076d 0xeec20a83e907ce 0x35425b84470a56 0x1b9c34a824906fa) (w 0xbfc12181570d6a 0x1d142dd861b01fe 0x161c38486f70bae 0xa94176855b0e46)) (q (w 0x55e41686590a1e 0x88634284a70d15 0x12fc0c1810b058a 0x118c1dd841506ee) (w 0x2de42938529088e 0x23e429b84df0906 0x180c17f824307d6 0x1edc3a285bb0c82)))) (q (q (q (w 0x1c8c2c387090a8e 0x19ac15282ed0ab6 0x3fc11042558cb2 0x12f45728965088e) (w 0xa94164818b0fba 0x156c17685470c06 0xb14467836a856f 0xade0d982b705da)) (q (w 0x3fc22384570441 0xadc3ee89650902 0xbb42ad85470c06 0x196412a866b054a) (w 0x2f64349415782ae 0xefc0b784b68443 0x2494245837d02df 0x9340f086e50226))) (q (q (w 0x156c17687090c36 0x1abc3b5892484ab 0x23e429b820504aa 0x354384864107d6) (w 0xbfc37b80ff0442 0x156c17685870b76 0x1ad412686ec84ab 0x42c0988255056f)) (q (w 0xbfc11082c9058a 0x161c37b85bb01fe 0xd5415282ed0ab6 0x16ec61082fe84ab) (w 0xa94176855b0b0e 0x122e1e086928903 0xddc2b780ff082a 0x1d14164818b097e)))))) (q (q (q (q (q (w 0x148227cc55b0e46 0x22c060452191ea 0x122c16285208ea3 0xddc2b7841501fe) (w 0x13e41b58483097e 0xf1c3a286410a6e 0x156c1f587230e12 0x19ac0d982a505da)) (q (w 0x19640ab82550902 0x2de435c41578056 0x111c49281110d7a 0x1b0429485270776) (w 0x14dc121824d0906 0x1aec2dd864105fe 0x1ac2c3870909be 0x1b0c0c088f907d6))) (q (q (w 0xbb42ad81570d4e 0x1ae01582a50cb2 0xeec1c5892113b5 0x149c295869109be) (w 0xdf425b84471686 0x3fc17f868f0486 0x175c2dd861b0c52 0x161c384864d0dee)) (q (w 0x446176855b0e46 0x27fc07f83f51381 0xbb42ad86af0d0a 0xb1c1658111054a) (w 0x1052088c2cd054a 0xdf41e082ff0e8e 0x156c34786930442 0x1d1456c86e482af)))) (q (q (q (w 0xc0c3c485b90782 0x55e2ad815701fe 0x8840c0c63305fd 0xbb42ad815707da) (w 0x44616682a50222 0xfb43c483bb01c5 0xa941768c4b01fe 0x2fda071c2cb058e)) (q (w 0x3fc18185b90e8a 0xa94176855b0cae 0x196408880e3059a 0x4463fd86d281c7) (w 0x42c231827b1681 0x2fd443741578366 0x156c32b80ff07da 0x20b40ab82cd05da))) (q (q (w 0x196416382cb01c6 0x1c24421892481c7 0x38c32e415786fa 0x22035c06b0056) (w 0xae4601842b1002 0x16540ce81b3105a 0x3e42c380550036 0x8fc0f88295021a)) (q (w 0x9b43e280a5047a 0xac32c82ed0ab6 0xb24615401b80d6 0x1543b040e3814a) (w 0xa5408680f90b0e 0x60212ac23d047e 0xbb42ad82550486 0x2020c0c0a5054a))))) (q (q (q (q (w 0x1b9415a80ff0782 0xbb42ad868f0dce 0x2060db81b50372 0x1f7404084f91855) (w 0x6cc05282ed01c6 0x1f444008a148103 0x50c21580f9105a 0x265406a81f10526)) (q (w 0x9a41738c17047e 0x6cc0408107020a 0x196400d80a50302 0x1eea00dc06b0056) (w 0x305c134823f0282 0xb3416580a50216 0x1ac015801b058e 0x22c05d401b8cba))) (q (q (w 0x22c078402b8796 0xe2c1c384ee80d7 0x30940ab408190ea 0x2afc1d6887281c7) (w 0x95609b866a8303 0x156c176824301c5 0x196400d82ed04aa 0x123c1a8896c852b)) (q (w 0xad626f85370a52 0x1c2432088f907d6 0x309415a88f88573 0x5640aa87090c82) (w 0x196417682ad174e 0x914335855b0036 0x95414a82430492 0x196c32c801b05da)))) (q (q (q (w 0xefc1bd871084ab 0x115c2538660852b 0x151c301836b088e 0x199415ac55b05da) (w 0x19ac32c82550372 0xd1404042558cb6 0x161436f862f08fe 0x9340a9815902aa)) (q (w 0x23e41028249174e 0x2062ad82ed055a 0x170c6148c4f0ad1 0x95c27583790ef6) (w 0x1dac3598415023e 0x14dc10284830102 0xab409b83eb11f2 0x165439187450bc6))) (q (q (w 0xbb438486410b0e 0xe2c26640818ab6 0x204335413783b6 0x81632c801b04aa) (w 0x95e1aa84e9078d 0x19641768255040a 0x95626f8a42840b 0xc0e2ad80ff15f1)) (q (w 0x21bc2b78295113d 0x92417c83558ad2 0xa1c114436b8ab6 0xf1e2c385a31496) (w 0x156c1be816f15a1 0xc4026416f85da 0x12341a3835707c2 0xefc1de81810b86)))))))))) (q (q (w 0xa241ef40318826 0x30a42e1819b070e 0x13620a837906f6 0x15a42ba86130062) (w 0x43c0b785630b06 0xdac18283c70226 0x173444b850f0a5a 0x16ec39187450bc6)) (w 0x1c2430d85870b2a 0xaa417683030ab6 0x16f854e 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,516155),(13,864786796234940474),(21,9187437916593593720982),(23,12550848575),(24,2556507897263355224896885045858900561775230377618714140700),(27,851278747743387815),(31,792729752087707787),(32,96768768655499),(36,8707921672960638042284),(38,37272629726054206481498686860806066759429884608559),(40,1058448729185837225),(48,73148646198841735922532366),(49,874024356756307907879853359133),(53,8117526762517462982796),(57,846779546229465235),(64,74960115993935530617602095),(67,527418073891008798754985894024),(72,1103480875222524053),(86,136902151110825),(89,1116992773347090489),(94,1058442681200779430),(99,2515177265616131360379811452379142),(108,846779546028187787),(112,1058448728716075162),(113,76171513943003053127352368),(115,121508115734677),(129,549948480855123490957270541029951138111535),(136,108207716328554185244467247),(143,1585337445699518537),(154,891425031574052344718489616454),(155,1666395090622832695),(171,75262421249352672125370416),(173,12765664863546524254214),(183,42041886152182536210024062578820775983),(184,896345062188278971101757661246),(188,103916399558813),(192,100950028786240149370044478),(202,3288653839),(204,130872972157213357795311663),(221,1842034374364004401),(222,6368958884011645846577117779017768),(236,17833685210871661313736710),(238,14757656497436332810258),(239,136902151209143),(240,463036123059433122321832206374),(242,74962293182675219765354664),(252,41377150588621443864327443238160310319),(257,842266600082219162),(258,9298023804345305473089),(262,576523980396544026),(272,9150404801458388541468),(273,1099011912359174291),(274,9335169527061367193779),(275,1135012671428460607),(284,6973698022811108581526),(295,93696215411453015573782569),(297,96718788228419618550841369),(298,1666466560019488823),(299,76171477040473068414574639),(320,6789199049178161004692),(326,576493741612089370),(330,70373643632672),(333,9335151511563211866284),(344,11585118260682304167978),(346,75264524164639885369942063),(347,9298276005921082056761),(348,2776693250463198269164953107038644198757990440),(359,106115221594269),(368,1135012671898730652),(369,9187564022332975931565),(372,842259452384067718),(373,35737819283481),(375,199018786078762),(376,869295894696362141),(385,292768064599359517),(393,222656742391880),(410,127008761258150),(412,136903225057464),(413,1139543212648005808),(414,132504641470601),(425,576503087662104602),(426,38689020707829463300505632),(430,129207784546474),(431,626471715551056932226150563996),(435,9335174031210683269273),(437,227800614560749724362554638380),(447,34155253821948813988233265),(452,1121529912375025817),(455,842273747645841542),(460,1819489987075645487),(463,133605831123122),(483,2596301952270580918574947221495846),(484,10201538649),(489,16644776088),(490,62476312257366017395436919340032163912),(494,9335151513212546416811),(505,4722929492203875557405),(507,21270102322017790065044381997793017885),(508,5132063720828075593118997042044975),(509,3099417835538930303016),(514,1693423836756607032),(515,12885418039),(516,508966138500808736),(541,128106460790951),(551,9335133471323024957615),(553,824254950284607626),(554,36271907132035531643879464),(564,74962293209700666021634215),(583,33853944816841031007174696),(590,1058458625931321514),(593,9187564032779745624237),(595,1612345848115945519),(596,623996742093032377854448730280),(599,316949224232461206070567043104),(600,1751928294405693446),(602,2535585960821264766730413611040816),(610,1523775),(616,9187573052623585460403),(617,1121530461325557913),(621,8633923006042299809964),(632,106114684625049),(642,1139545409590984885),(643,9150688575525389566132),(645,9298262511619103187123),(649,842273746773426310),(657,131957033476281),(663,9335174031210683621558),(669,1139544862318362829),(673,9335151509361906786461),(674,8892389116999019921579),(675,28455206974),(680,1139543211641364653),(686,213856219643910),(687,12282159242),(688,10469515297),(689,213308745809960),(690,222652312666118),(691,224851335921670),(692,224853617901608),(693,3449143),(694,3481969),(695,576511335207518240),(696,3547451),(697,1860111448459337810),(699,9298028310144627409052),(700,3186967),(701,1693419987324641335),(702,3350811),(703,102816485294234),(704,216057524879400),(705,218256548134952),(707,28992077886),(708,3187043),(709,1139547611231617208),(710,3350823),(711,138555109113945),(712,38689426536200734446575630),(713,31132791613381911465287694),(714,3547439),(715,4722762844718978277402),(716,106115490029721),(717,138555109081181),(718,3383607),(719,3039543),(720,3383643),(721,3547447),(723,11843327642267988451354),(724,3416379),(725,27808024248515546237452314),(726,316950433453550337914185416736),(728,11585118287070851620893),(730,68727195131966),(733,3547457),(734,133051376705619),(735,373840555345526790),(736,8966171565502290649238),(737,224306009833544),(738,3285357),(739,14027415690),(740,1966161),(741,3481935),(742,3514703),(743,576511335744536638),(745,4722884447410233540630),(746,134156727894237),(747,3514711),(749,4722780862419378454560),(750,3416411),(753,3514715),(755,68725382823968),(760,886466022326393434257066745903),(761,1085473625149415592),(763,183625623330896),(764,103915929870504),(767,76473708765689468830515373),(768,3449191),(769,3481959),(773,828762948495360138),(774,3416427),(775,3481963),(776,1040455770549117063),(778,792320313167227029267520159773),(779,33853944816845430664527916),(780,1053937981860438171),(782,1139541010403442861),(783,129206173802669),(784,139104060407989),(785,1040432681274704047),(786,9298280542513307254996),(787,3416435),(788,3449203),(789,3039585),(792,517967839123357718),(793,21542993982),(795,38690090862202111517982752),(796,7084252354570109820987),(797,11142477469355298078758),(798,4722929494952654651440),(799,1085473625149415596),(801,25569525822),(802,132504104632497),(803,129758144512204),(804,4722645738485490991130),(805,4722929496601989447742),(806,28186771518),(807,75264635363083714307678358),(808,576523981134954558),(809,1121523863249158325),(830,133051108442201),(833,783712107270357025),(843,114910240514182),(844,105565599940671),(845,133602945056915),(850,9297942706013082640430),(869,9150666051479267508390),(887,5111766455945649823834142540218544),(888,183626025746502),(889,12323542065895017365574),(890,14832836817),(891,4722659250934311682080),(892,3449209),(893,16644243545),(894,869297544769167533),(895,1094503917638443206),(896,12416393279),(897,202317723697256),(898,38690090862199911957856288),(899,4464634545523806371902),(900,27717009470),(901,4722911482202137542712),(902,76171514199765411257778348),(903,23690477630),(904,576509136184262688),(905,38689869460746876463071270),(906,9150666051479267770566),(907,24764219454),(908,1058448728514674830),(909,828762948495417479),(910,792320314938127972791786790944),(911,131951865233501),(912,626470504595802676132806377528),(913,28723642430),(914,8855139778499468304443),(915,8486322025257252274310),(916,1085497266260213936),(917,105565600006207),(918,91277847263391892245962766),(919,931039117554082421688477605935),(920,1135043461982617785),(921,1062978716085379211),(922,837771247731761298),(923,139104596893867),(924,1139543212648366288),(925,1139547611231568050),(926,106115288629401),(927,3121505),(928,102816753819818),(929,133605831155925),(930,3514721),(932,25390430908742064404832303),(933,132504104665257),(934,139101174472872),(935,139104395731128),(936,7969952807728763314312),(937,86322065850502),(938,10537361542),(939,1585388573459873824),(940,139102986444973),(941,1040432131049119914),(942,3449175),(943,3383639),(945,517970587902623770),(946,106115489980589),(947,139101174358189),(948,1040432131183337622),(949,136351656386614),(950,2892119),(951,3416445),(952,9187573042176412975271),(953,869293696008708268),(954,869298644482203801),(955,626471413208682846405227020459),(956,7121294494496553648182),(957,213310893555784),(958,869293695941574809),(959,1139516820677845160),(960,106114953126063),(961,869297544769192109),(962,103366643826827),(963,136351924822074),(965,842269349062525062),(966,102814740201606),(967,12550627462),(968,1058448728581857446),(969,105565331505215),(970,1085473625686343855),(971,1139547611231699122),(972,1094504467595583658),(973,828762948562706598),(974,1085466478122492072),(975,517964540588638234),(976,9298280537558256320614),(977,9187564028380021203094),(978,1139547611231748312),(979,1085494517078286505),(980,136351656714294),(981,132504104698029),(982,139104932995265),(983,8523265060698026549423),(984,1040432130981970062),(985,133056342835283),(986,1135009371148263485),(988,42041886283432593488581453538317017147),(990,136354877939814),(991,9150670557827942449320),(992,16644964481),(993,7121289991998519304367),(995,132505715417264),(996,103366643826845),(998,8929070911221921120426),(999,3383667),(1001,1116998273120780461),(1002,6936818045460759527558),(1003,102816753819802),(1004,98967926169768),(1005,6641625099888026239118),(1006,16912711773),(1007,6899915548466227757198),(1008,7121289990348647784615),(1009,1918659564040838266886),(1010,113643749955256794804297784),(1011,55617229232785142051913864),(1012,119308287025286),(1013,132503232192687),(1014,11142630591742628675622),(1015,8633913992245169733770),(1016,851283145454321821),(1017,1116998270905163831),(1018,5111736730875826035725387250909340),(1019,9150422825756194070571),(1020,8929066404872709161106),(1021,1612345298024587311),(1022,129207784136843),(1023,132506990510256),(1024,129207784038539),(1025,1139543212648317098),(1026,134705007132828),(1027,53174251825758666165072948498203607072),(1028,3800425639936069468182),(1030,96217066496138),(1032,111838404600766273205714970),(1033,103915594293390),(1034,96218677321870),(1035,11585073225236054728730),(1036,13355929156954310008879),(1038,139102986403949),(1039,139102985756733),(1040,4722848401019082522671),(1041,101717107900569),(1042,1139516821281865896),(1044,931003754997875986706373214264),(1045,6125867125761139547940346212507662),(1046,131953072807985),(1047,14020088508102268911676),(1048,9298276039463032750258),(1049,869298094524981417),(1050,1245273),(1051,13577366650333239574576),(1052,121510599155912),(1053,1080969475833340072),(1054,7084401006900703273116),(1055,911199131335289234997948129328),(1058,9335174029561080512725),(1059,1121515066820534441),(1060,129204361674891),(1061,1914089222441615402),(1062,76473745650166570851860680),(1063,12953518129),(1064,12953493680),(1065,131954348826798),(1066,9150454358654328406168),(1067,134156727500899),(1068,1094477526070509718),(1069,1094477526070542490),(1070,869297544030929050),(1071,139104060383445),(1072,14564253830),(1073,1842040971433844776),(1074,136905573990569),(1075,1094498968359362743),(1076,113643749955257346237980728),(1077,828762948898046099),(1078,4612231017210124419128),(1079,576511335744389152),(1080,576511335341735962),(1081,576519582350196798),(1082,68724980269118),(1083,378343605217148934),(1084,139104597278893),(1085,100617260679306),(1086,1121528813870252208),(1087,4722762843622016811030),(1089,8523206506205483950226),(1090,8892375597952793968813),(1091,134702725243050),(1093,4722780862419378110490),(1095,544986137815924768),(1096,1085494518957400233),(1097,74962256293718159898493070),(1098,139101174431901),(1099,27918336062),(1100,4722929481205739159581),(1101,869296445190406312),(1102,106115422945437),(1104,869296445190471852),(1105,4722645736836559159318),(1106,414379548592291865),(1107,12654745687981574897686),(1108,13577380161132188672047),(1109,69520134538887693346373800),(1110,1585386374436716624),(1111,824256049930616982),(1112,3394597271413970960406),(1113,950360688727310483),(1114,1121523315976634537),(1115,833264349233897640),(1116,1040455771153162409),(1117,1121529913046130869),(1119,127558852821192),(1120,1121530463808970968),(1121,1139547611231781084),(1122,76473745663680668939780273),(1123,623997044361407791257462661287),(1124,1121529911972389045),(1125,96768768524427),(1126,76171477315286115515269330),(1128,373840005589778438),(1129,45634766307334),(1131,106115422896285),(1132,1585388573459939408),(1133,14564352151),(1134,183626025984074),(1135,9150666051479267770536),(1136,1058449279075877039),(1137,1121528814205984976),(1138,101167352135815),(1139,1121530462130938039),(1140,134156727894228),(1141,4722659250934043246624),(1142,73448811159008439710498876),(1143,1121524415823511724),(1144,102265051635847),(1145,133603012305043),(1147,38690238458685893470855230),(1148,576529479565295676),(1149,12953550905),(1150,106115489955993),(1151,188021991727129),(1152,378343605150040070),(1153,46184522113042),(1154,136905372475561),(1155,1139543212648317132),(1156,6957492958207785945055953966006304),(1157,33853797224871843798024232),(1158,106115557032093),(1159,193522435792976),(1160,1080970025790455976),(1161,12953518141),(1162,12215238719),(1163,132504104689837),(1164,4612194984016132833342),(1165,196819561537634),(1166,1139543212648267957),(1169,1062978719844114637),(1170,62128581705790),(1171,132506990649520),(1172,139103053611165),(1173,132506990502064),(1174,1540414696908734471),(1175,1094504467595583709),(1176,1139544311555645621),(1177,1040432130579177622),(1178,38690238436154701194428448),(1179,134702188298408),(1180,1139516821147566234),(1181,132506989699153),(1182,1139543212648243404),(1184,562985691509030944),(1185,188023401283666),(1186,1504251209379872842),(1187,70729097265498520244568235),(1188,1139539910891774106),(1189,1058452027854921882),(1191,103916265373863),(1192,1094477526137757862),(1193,65289816507438526236926088),(1194,139100906021032),(1195,4427691501835755511848),(1196,1121502422705299632),(1197,8560329705972183711912),(1198,73146875099735434166681735),(1199,1089998115900416135),(1201,136905572950073),(1202,616532829802447430364749594656),(1203,10066550799),(1204,8929066404873044705419),(1205,127558852821209),(1206,136903761952921),(1207,136902151110809),(1208,136901614207129),(1209,1121523865061171353),(1210,1139539913106481325),(1211,1139544860908806325),(1212,1139547609687875765),(1213,127008761233513),(1214,842273746773524627),(1215,1121529912375042229),(1216,842273747780214938),(1217,1135041812513849533),(1218,1139540462862180509),(1219,1139539913106366621),(1220,1121523865061089449),(1221,1121523315305275561),(1222,9335174030111171870889),(1223,1139547611097211064),(1225,842273747646120104),(1226,8523238036351483216022),(1228,14564253847),(1229,10067492891),(1230,3099390813941367234566),(1231,188024206712920),(1235,1094478076094898330),(1236,1121529911972421813),(1237,1139544862318100653),(1238,869297544769151130),(1239,128104850071694),(1240,9187564044322335940742),(1241,16624648679265192326086666),(1242,1139544861915447469),(1243,75264192600716640590872729),(1244,109963042168966),(1245,1139547061341741273),(1246,121509726724252),(1247,1121529913046376658),(1249,1085495067505270953),(1251,1094478076094898346),(1252,1135043461982617793),(1253,103915862761640),(1254,132505111371949),(1255,1094477525197996179),(1256,1121523315305160857),(1257,707149264137044102),(1258,106398237849515847908974598),(1259,91282532736386614472073230),(1261,188024206589974),(1262,188024206590022),(1263,930969599633414123439564136481),(1264,8965964399367460831366),(1265,139101174431912),(1266,1139547609419415733),(1267,1139547609687883957),(1268,1139544311153000629),(1269,1139544312226742453),(1270,4722645739035850784794),(1271,1139544858761240749),(1272,106115557187752),(1273,1135041812513890484),(1274,623997044361371742119478616244),(1275,131953543487662),(1276,1558296054108479517),(1277,74962367014719950362837190),(1278,1058470169796796554),(1280,846779546028163211),(1281,1058449279075868826),(1282,1094503917571219669),(1283,1085463729074946190),(1284,14564352146),(1285,1139544860908757171),(1286,8634098642579275219111),(1287,1044962122311000233),(1288,9298240006267967209642),(1289,1094478076094881962),(1290,129207784259722),(1291,106115020071065),(1292,130304678682797),(1293,1049465169229701263),(1294,1121529913046163637),(1295,1040428282691272873),(1296,103366643761299),(1297,264934886324505957350729015302),(1298,109963579162761),(1299,9150670557827942441133),(1302,9298023808193931911324),(1303,8966135548799832473746),(1304,130304208887976),(1305,828755250638954631),(1306,1040432681274695830),(1307,1085495065357689003),(1308,8523413684433464967302),(1310,1040450824424702118),(1311,76473745663652078550220953),(1312,1139544860371943580),(1313,1666395641519497271),(1314,129204025663563),(1315,136904767873113),(1316,1878064824006098994),(1317,4722645732437975711782),(1318,11437499272096421175334),(1320,1085473625619234989),(1321,777445085235297868103098425383),(1322,52178486535057780964955256805799632943),(1323,127008760782983),(1324,119311173255368),(1325,101167352037514),(1327,1121528813870399654),(1328,139101979648157),(1329,1139547611231699156),(1330,9335174031210683580598),(1331,9187577560622870315190),(1332,183625354706958),(1333,1085496717980590253),(1334,842272098110234792),(1335,1121530463204548777),(1336,1085496717980573866),(1337,183626025746446),(1338,562985691509047338),(1339,103366643761291),(1340,9187577558973266985127),(1341,869298644482162856),(1342,11745247375),(1343,846779546095444138),(1344,846779546095444141),(1345,9335169527061300076717),(1346,869293695874416782),(1347,824256600088977543),(1348,9298276039463032791218),(1349,1085463729074913426),(1350,102816283992218),(1351,127008760971398),(1352,126456722677824),(1353,1094503917638443174),(1354,10402971706),(1355,101716571013289),(1356,127004733890631),(1357,4243165516501654700054),(1358,76473487157030168680571050),(1359,1099011914573693074),(1361,896317493198766215),(1362,869298644012302493),(1363,842269349196808334),(1364,12886392895),(1365,12886327359),(1366,34155253799430815851380785),(1367,9335169526511208620205),(1368,1139539913509134509),(1369,1139539913509036205),(1370,9298280541963685331113),(1371,102265051127866),(1373,1139543212648366256),(1374,8486335539904828006570),(1375,183625623142470),(1376,851283145991192733),(1377,14295900360),(1378,12885418031),(1379,1917003),(1380,106115288719532),(1381,101716906614955),(1382,1139547611231781052),(1383,869298094726291610),(1384,9334899240155291828272),(1385,130303873360038),(1386,106115422945461),(1387,102814606057614),(1388,193521630543904),(1389,9150508399648887193748),(1390,6936750477172697890954),(1391,70729023428980979902275750),(1392,1053944579802652841),(1393,1139516821147680944),(1394,1121528814205984944),(1396,9335174003719671251113),(1397,1139544862318485692),(1398,190222693007386),(1399,1139544860908757149),(1400,1094503917571219657),(1401,1121523315976298665),(1402,139104060145757),(1403,16913465473),(1405,846779546430816403),(1406,869293695874433181),(1407,100615448576138),(1408,1121523865061171383),(1409,891813343278465159),(1410,9150675058121249792105),(1411,9335169527061367193780),(1412,106115154436265),(1413,76473708734137883092770989),(1414,138554169589835),(1415,128653061865561),(1416,8929061902373466046630),(1417,127555698098265),(1418,102814404690054),(1419,1558294404841218122),(1420,1121502422637977753),(1421,124526480408516941113393232),(1423,7969822201690302128264),(1424,14564303000),(1425,9335119983613550919734),(1426,8744810635517526139046),(1427,869298094457921712),(1429,626472622208523650349258932401),(1430,9298240006267967250602),(1431,1032515441575166157706788044826),(1432,5111783787408689352836095596200105),(1433,9298280542513306992820),(1434,76171514204268461733347497),(1435,93695994050526330485137430),(1436,9334894775044209442970),(1437,824254950418882710),(1438,846779546028318867),(1439,851280946833752214),(1441,1139547611231748280),(1442,126456051392551),(1443,1139516821147631786),(1444,75264524642109965081100456),(1445,1139544861982597307),(1446,96768767647783),(1447,10200817693),(1448,70729023428980979902038154),(1449,70729023428980979902242951),(1450,139101174431925),(1451,9150620988537844391975),(1452,233104854622267),(1454,792320314938127972792055226400),(1455,1504330933837889550),(1456,837769598330101899),(1458,56826413437437686773571754),(1459,1067480117562171565),(1461,96217603448967),(1462,13208337187768711438383),(1464,1058442681200525451),(1465,1058470169058599051),(1466,127008760971407),(1467,6899870507521614725254),(1468,1121530463808970936),(1469,9187573052624927580329),(1470,623997044324487282614945054891),(1471,86321931640974),(1472,133605830836370),(1473,106114684649640),(1474,579425760714622238660811366566),(1475,1121529912375124149),(1476,14027382918),(1477,128104380047494),(1478,9335137998015349260457),(1479,9335137972173134995613),(1481,6973684503764949737622),(1483,190221015015453),(1485,10335928343),(1486,1139547611231649980),(1487,9335137971074227364009),(1488,576504736929546269),(1489,576504736728219677),(1490,15717769847113483013971978),(1491,37781330205429361757511722),(1492,33800682148943195493143765279070006158297338699786),(1493,136902151209141),(1494,10335993871),(1497,213862125977699),(1498,950361788171845811),(1499,1139544311153205436),(1500,1139543212648169648),(1501,8892199941622596010137),(1502,1094503917570801798),(1503,129206173704365),(1504,139104060121269),(1505,13651108587333000773682),(1506,1139543212715114672),(1507,9335174031207529119901),(1508,995365891762274336),(1509,626472922447477934187637882928),(1510,103916131229862),(1511,96768768688274),(1512,1630362445917151279),(1513,616566985941803192001534238888),(1515,9298023752660876247072),(1517,9298023808193999020188),(1518,76169411027718040785748122),(1520,626472620216036571570293244058),(1522,614091408131747426202198458406),(1523,75264229273503114548084790),(1524,76171514199739022441808041),(1525,14564352155),(1527,1121528813870096557),(1528,616532829433467511244547571734),(1529,2064513),(1530,2031705),(1534,1121523314097201318),(1535,102816485367922),(1536,1121530462466408600),(1538,864786796167815192),(1539,4169256928723025125408),(1540,1139547609419391129),(1541,9335174031209408135340),(1542,1572993),(1543,70126220951324129169359015),(1544,136343804387383),(1545,9335169524304802873450),(1546,13356582250371084673071),(1548,1080934285219184672),(1549,38689869460746875926143023),(1551,1278045),(1552,136351656190009),(1554,2064477),(1557,6899906536868456636566),(1558,138542827675707),(1559,1585405615890169888),(1560,626472924403062515974219817094),(1561,435611611727694491975387501541289779003406),(1563,1121528813870317752),(1564,626470808635092574648852185256),(1565,73450877464594764864536748),(1568,9187564032779477254297),(1570,6789226072425461129351),(1571,626472923480504640305651679401),(1574,626472924476872042703324315750),(1576,9335174025712856965277),(1577,127008761127081),(1578,4722884429816101527578)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178c2e68031112d 0x15d4309804d0e46 0x178c2b185830ad2 0x161c2ca87230e8a) (w 0xc618283c7021e 0x1b8c026c4930db9 0x120c5218bd11152 0x2e7429f854109be)) (q (w 0x1c2430d816f07ca 0x193431485470c1e 0x26ca0cdc2ed0ab6 0x2fc406680cb02aa) (w 0x76c1c588110516 0x161c2b887230bc6 0x199c1abc64d0c52 0x90c1248245178e))) (q (q (w 0x161c2dd819b05fe 0x1a420cdc2ed0ab6 0x9565ce853f04aa 0x91451f83570d21) (w 0x5bc17f82430492 0x16ec0cd825507ca 0x156c32686290b0e 0x1ab20b7c2ed0606)) (q (w 0x120c5e888a91646 0x5bc32d419b8ab6 0xd520b7c6590036 0xbb42ad82a705f6) (w 0x1b6a12ac1b7036a 0x29321e3c36702e2 0xd5c1458191048a 0x161c2b885a303b6)))) (q (q (q (w 0x1b8a1abc1b705da 0x2f1c33343c7878e 0x183c1e38b8f12e2 0xbf41aa43df8a8e) (w 0x5c434643558ab6 0xd520b8c69106ce 0x5c407f8301048a 0x16ec12a835707be)) (q (w 0x6d42a3860f0b0e 0xbb40d981b9036e 0x1341e341718ab6 0x137c2418a4317a2) (w 0xf945ce853f0a82 0x18a42a3860f02e2 0x156c17681b90c9a 0x66c5e286ae809b))) (q (q (w 0x5bc0d981b9009a 0x1c242a3861b0c1e 0x6c32c82ed0ab6 0x1fec36b404d840a) (w 0x1ba4323892f083a 0x6042008a430dbe 0x150434984df07ca 0x2b4424183c10a7a)) (q (w 0x1c8c2e6837d1152 0x151c30187090c36 0xc0c2ad864d0c52 0xdac018416f85da) (w 0xc0c2ad85870b76 0xc615382a905da 0x2f44609824d0809 0x14fc2a084df0906))))) (q (q (q (q (w 0x304417f41718ab6 0x183c0b883e50062 0x14b438486350a8e 0x156c17685870b76) (w 0x24ec20a403182de 0x1abc26f83e50a2e 0x66c568853d0a82 0x1d14018876b0d66)) (q (w 0x1c2431a861b0e46 0x156c17685470c1e 0xa541de87488063 0xbf4122886f0ade) (w 0x250a0b7c2ed0ab6 0x181c1898451070e 0x10541cc858106f2 0x19a41e0857b023e))) (q (q (w 0x18d439187450bae 0x6e42ad82ed0e12 0x66e1f281b7036a 0x5bc0cd81d314a9) (w 0x168c0b883e504aa 0x1c2431a85870ae2 0x156c17685470c1e 0xfe4357416f8372)) (q (w 0x13401881b902de 0xc600d8659040a 0x3e40618c2d0519 0x8fc086819d00aa) (w 0x9b4052823d03a2 0x13617685870b2a 0xc6429588850e19 0x7433287a31362)))) (q (q (q (w 0x74414680c301f2 0x9b4052823f047a 0x1340d981b9185a 0xc400d86590ab6) (w 0x14dc1bc848e809b 0x259c146416f882a 0x8f408681d1033a 0x5c617f8243047e)) (q (w 0x16542dd80a5185a 0x66e176855b0b0e 0xa541f483e70b85 0xa9c17d856904aa) (w 0x6dc0da82ed0ab6 0x13ac1fd841483a7 0x19a41e0811f09da 0x1c8c3a283eb11f2))) (q (q (w 0xddc41442058ab6 0x1d14437841505fa 0x156c38486350e46 0xa5418943558366) (w 0x161c2b882fd0206 0x19aa081c2ed0ab6 0x6d40db81d3040a 0x1964176804d0336)) (q (w 0x1b8a026c0310036 0x66e3478811178e 0x240fd81091889 0x20443dc8bc701a6) (w 0x30c03c828d0336 0x6745e5805501f2 0x43414283030332 0x9b411e81d1047e)))))) (q (q (q (q (q (w 0x161c2ca87230bc6 0xbb42ad864d0c52 0xddc5e4419b814a 0x74e2498bb90a82) (w 0x67c06680cb1749 0x74c33181590c92 0x8fc08682a705f6 0x1654136823d03a2)) (q (w 0x6cc2ad82ed0b0e 0x26c20cfc1b7036a 0x30c55d80f9003a 0x67c410828d0cc6) (w 0x156c0cd81b3105a 0x9b411e81d1047e 0x16ec0b8419b814a 0x5c617685870b2a))) (q (q (w 0x67e28d82f910dd 0x7ee2a084df07ca 0x8161768bf515a1 0x2426789b51889) (w 0x204406986e3142a 0x54c14480f916fe 0x7440ce8a4b00aa 0x178c11f823d021a)) (q (w 0x193431485950e46 0x2942c381990db6 0x42c26f89b4852b 0x90c134825f0e16) (w 0x1a3c36d83c1052a 0x2942c381990dca 0x3e45bf8752852b 0x3114086819d00aa)))) (q (q (q (w 0x67641180a5047e 0x6744d584a103f5 0x165436f868d0782 0xbb438486350b0e) (w 0xf040cf419d8ab6 0x150426f83e50cd2 0xa540ce84930a7a 0xc0c0cc8171040a)) (q (w 0x1c2431a8587014a 0x1b7a0ccc2ed0ab6 0x1504241872117a2 0xbdc12a81d307ca) (w 0xbb42a3860f05f6 0x40a0cec1b30ab6 0xd5439083e907ce 0xbb42ad86df0782))) (q (q (w 0x18ea081c19d0366 0x30c12080f9021a 0x56441089ed03a2 0x40a0cfc5870b2a) (w 0x20b40ce819f0676 0xbb42ad81990366 0xc4026819b014a 0x1b82018c01b0cb2)) (q (w 0x8740de404d87d6 0x1340ac88211496 0x27cc16f84c302ea 0x4ec293852b0432) (w 0xdf40ab84b7088e 0x1c2430d8571050a 0x16ec15282ff0486 0x40e2ad82ed0b0e))))) (q (q (q (q (w 0x1b9c36d8159174d 0xae2081c1030d5e 0x2e9c124824502aa 0x11b407186af0dce) (w 0xa9417f82430206 0x156c17685870b76 0x96c2b285a481c7 0x7f4034821d0266)) (q (w 0x27b4525805700b2 0x16540ac872d1042 0x123c29b41038b0e 0x19045d383eb02aa) (w 0xbfc12282490e12 0x156c17685870b76 0x196c1a884ad0cd6 0x6240754155854a))) (q (q (w 0xe9c079818985be 0x14a401585030756 0x40c0aa896d1882 0x2bc17f824301c6) (w 0x16ec14282e1054a 0x143c176855b0b0e 0x76c47686e28057 0x38e410834903a2)) (q (w 0x76c526819114e9 0x38c36d81f90dc6 0x1b9c1f5896505fa 0x156c2c385a30d5e) (w 0x1b42071c1b905da 0x251443a4155894e 0x196c15a866a8333 0x1964152802b01c6)))) (q (q (q (w 0x4b4572882c8057 0x4140c580f9003a 0x82c14682df0186 0x8fc11e81b303a2) (w 0xac052826d02e2 0x196414282a50ab6 0x20415b82fe8057 0xbb42ad85870b76)) (q (w 0x20617682a504ae 0x23dc1f584ed02dd 0x1d1437286e70782 0x156c38486410e46) (w 0x185c1a3819881c7 0xddc20a890f077e 0xfac29b8483097e 0x190439187450b9a))) (q (q (w 0x6dc071866b0e12 0x67c0d981b9036a 0xac04080a502e2 0x6c32c82ed0ab6) (w 0xfda015c031054a 0x134a040c55b01fe 0x199a071c5390932 0x4dc223812d9686)) (q (w 0x1724332865b096e 0xdbc1eb83b282df 0x20fc1f383e912ae 0x143c1be8157096e) (w 0x186c39185d70b9a 0x186c0b741998e12 0x107432686290e12 0x199a0b7c2850092))))))) (q (q (q (q (q (q (w 0x118c32d8b43026e 0x124085841d02de 0x193431482db05b2 0x198c32b828501c6) (w 0x16ec17f82430206 0x156c05785870606 0x143c152865905da 0x5be05281708207)) (q (w 0xa9432c855b0206 0x5c65e886da8207 0x5c424f897109a5 0x5c6241818b0a72) (w 0x11cc371841d0f2d 0x20841a481d103b6 0x66e36d86af02b2 0x1aaa0aac1550d59))) (q (q (w 0xa2c0aa85f703b2 0x2d7c0c9805700b2 0x12fc572844706ee 0xa940b8819b097a) (w 0x15c439185cd0366 0x151c30786030b0e 0x6cc572866082e3 0x65421a41938926)) (q (w 0xddc0c9832114d2 0x6cc55d8bb9088e 0x1fec62686e28327 0x1220cdc6af026e) (w 0x2932024c47d02fe 0x38c14582430322 0x2994371804903b6 0x64c357819b083a)))) (q (q (q (w 0x17340dc82a5050a 0x161c2b885a30e46 0x193431485470c06 0x6e4176817105da) (w 0x38e2ad81b7036a 0x743318c311059 0x67c14680c301f2 0x74411f81b305da)) (q (w 0x38c13680a5047a 0x1964152855b0206 0x1b7c2bd86ac81c7 0x17f40eb84228207) (w 0xc8c06685670fc6 0x2afc4f6806908e6 0x56441083490bee 0x12fc22383770206))) (q (q (w 0x6dc0da81b3097a 0x1c2431a87230b9a 0x156c17685470c1e 0x76c5298a4c8207) (w 0x135c03e873482e3 0x3054081419189aa 0x151c30781b9054a 0x1b8a081c55b05da)) (q (w 0x74423984df10ae 0x20841a4870b02e2 0x1abc1e0824d02b2 0xa9408186e50db6) (w 0x161c2b885a30372 0x156c17685470c1e 0x4dc21386e88207 0x64e20e857b0e5e))))) (q (q (q (q (w 0x1acc0cdc9df0e21 0x156c38486350ed6 0x12422383770326 0xa142498abb1772) (w 0x180c38486350366 0x156c32686290a8e 0x2ed426b404985da 0x109c088419389aa)) (q (w 0x1b8c16c8193083a 0x1c2c0b8868f09be 0x1abc1e0824d0102 0xa1408180490dca) (w 0x6dc0da81b9054a 0x180c2c385710b46 0x1262ad82ed0a8e 0x1c2431a83c10335))) (q (q (w 0x111c1bb86690ab6 0x6cc3318abb1772 0x124052819f105a 0x196415282ed0ab6) (w 0x6c018802b01c6 0xbfc0b78c208093 0xbb42ad85870b76 0xac0718049054a)) (q (w 0x6e00d86590062 0x42a015c4f716f1 0x133c29e403197de 0x10444cf4049853a) (w 0x18142e685d70bee 0xf8a040c41f0ff6 0x28e42df80a31336 0xc8c18f805500ae)))) (q (q (q (w 0x1bc45398487063a 0x5ec06340e38692 0xf8c410824f09ca 0xe2c0ed8a4310ea) (w 0x161c2d187230bc6 0x1c0a063c64d0c52 0x1bc4071831d12f6 0x291c52140e38692)) (q (w 0x6c32f41038ca2 0x44658b836e8037 0x26c04c816f90ee 0x19441dc83bf077a) (w 0x178c2eb85cd0716 0x15c2b241718e46 0x113446885fb06ea 0x129c1c6809b084a))) (q (q (w 0x180c1d983b70ff6 0x1c8c2a385cd0bae 0x11d4024419b8ca2 0x13dc293404988f2) (w 0x67e4b589b6833b 0x1a220dac31513f5 0x127c47141b787da 0x2742bc877a837b)) (q (w 0xf8c496831f00ca 0xf9c1f489db13ba 0x21cc3ae85dd0b96 0xd2432688970a8e) (w 0x62c25e409d8716 0x22b40cc871e83a7 0x4c40a485c912e6 0xb5416881b30216)))))) (q (q (q (q (q (w 0x1eb444a830d0622 0x1f620ebc7090bd2 0x2c6c34941f98292 0x10545cb871f0d16) (w 0x7ee2e485e90cba 0x7ea102cb5717c9 0x8141e084150b7a 0xb4408581cb0b92)) (q (w 0xc3418882c305aa 0x177438485e9112a 0x196400d81d7112e 0x155c04086ae83af) (w 0x1eb437186d30db6 0x6c2a986690aae 0x1b420ebc1d70cb2 0x31c40c41fb933e))) (q (q (w 0x267c04e83490d72 0x276c00988970c1a 0x19343ae83c113ba 0xf04326875d03f6) (w 0x292c0d985f08027 0x2c140ac81130dc6 0x1afc35886d50dba 0x8141e0851d0026)) (q (w 0x193430087090c6a 0x2c1a009c5470b96 0x17fa04ec2c31872 0x1f0408580c785aa) (w 0x9d4137809d0026 0x2bc0eb824304f2 0x27632c801b05ea 0x1aec0aa84470205)))) (q (q (q (w 0x193431486011836 0x56420f82ee8207 0x40c0aac6a70d5a 0x292a081c8970c1a) (w 0x1b740ac8113109e 0x40c0ebc6bf0d62 0x76c48988208207 0x1ae435586d10daa)) (q (w 0x138448988f883f7 0x1332102c6df0dc2 0x76c324847307b2 0x1834326862902b2) (w 0x288c264421d912e 0x14441f5815b08e6 0x1b0c1928349048e 0x1774314821d0d82))) (q (q (w 0x1c4c19688970c1a 0x180420f84330276 0x55410281130c9a 0x4c0eb88970c1a) (w 0xbd405781fb0206 0x55619081708207 0x260c084820f09b5 0x25cc29383cb13e6)) (q (w 0x1ab420f891a82e3 0x75e326860102aa 0x1a2c1fe838b10e5 0x75e0eb86d10db2) (w 0x1b543268601094d 0x5c422381d70d62 0x1b420b8c6591632 0x56a0aac6ad02aa))))) (q (q (q (q (w 0x16440f0800f0186 0x225c2ee83110366 0x1c4c44e87dd0226 0x44c389832d0226) (w 0xa943c184da801f 0xff4264853503a2 0x1acc35a868509c2 0x75c0b8841f001e)) (q (w 0x193431487090c82 0x274081889d02aa 0x14d2007c6590036 0x1a2c27083fd1226) (w 0x190400786d70db2 0x40c44e81710e12 0x3e00d8659013a 0xf84061884f03c1))) (q (q (w 0xff444b85dd0692 0x1b7437586910226 0x227400786b10daa 0x27432c801b0206) (w 0xc3c4a387cc801f 0x306c0aa41038582 0x1bbc35741558cb2 0x14640be84470892)) (q (w 0x1ad43bc84e10f9a 0x2740aa86b30e7a 0x9e4009828504de 0x6c17a800f0486) (w 0x19643848635015e 0x1b641e0886c82ab 0x9e404e81550dae 0x55600d800f0486)))) (q (q (q (w 0x2bb20adca7b053d 0x1a441fe815b0186 0x177411481d10206 0x44c32688970ad6) (w 0x1ac436a86dd0dd6 0x9d4137801302aa 0x2bc007824304f2 0x27432c801b05ea)) (q (w 0x1bac04086e0801f 0x3c2a686b50db2 0x1422007c659013a 0x9e429f80ed0116) (w 0x4e50b889505ae 0x76c5e8881f0515 0x30c009868702b2 0x21cc1f183e507da))) (q (q (w 0xd2432c801b0716 0x225c30685dd0b52 0x4c34240818cc6 0xf8c5cb83e50186) (w 0x1a9c1a4838b10e6 0x198c44b85dd0102 0x17fc08540138036 0x12442e285ae8103)) (q (w 0xa2c0bd82070576 0x5640ed8bd11486 0xfb41f486c301c6 0x19641a4887310ea) (w 0x193431487090c36 0x225c30685dd0b52 0xbd41c585470b96 0x16d435a408b8036)))))))) (q (q (q (q (q (q (q (w 0x3c21686630116 0x17fc59540138026 0xc3413c826f0e7a 0x1f32045c2c3061e) (w 0xc3413a826f0fb2 0x4f4547409d861e 0x42c13a84f11466 0x27415e82c1057e)) (q (w 0x6c216800f0026 0x2763ba83108027 0x1b7a009c0130ccd 0x38e37086db0f5a) (w 0x9d4040c0810f81 0x285c16b889504f2 0x3240ac85aa8207 0x556347871f0d7a))) (q (q (w 0x1fdc06483ed0b55 0x5543d686c10d26 0x9bc040415b8cb2 0xa94186827904ea) (w 0x154c2ab810302b6 0x1e840cf40818036 0x15342ab842f15ee 0x40c1a480808207)) (q (w 0x1534071800f085a 0x6c00985570aa6 0x4c04581028103 0x6c216800f0102) (w 0x64c0838466801f 0x162c2798b43079a 0x66a009c2790f5a 0x1b4436f83210782)))) (q (q (q (w 0x2eec44a40818d5a 0xc3a045ca1705ae 0x9bc41280e38be6 0x1c2a081c74f04ea) (w 0x1fdc52541718782 0x5ee0d9817116ae 0x64c187824309be 0x196450b82d7112a)) (q (w 0x2374330419b8026 0xd2418682a502aa 0x137c0bd830e82ab 0x9d41378191104a) (w 0x10a400986590486 0x204081819b02aa 0x4c32c85470b96 0x20600d800f0852))) (q (q (w 0x1b4436d88690dbd 0xc3c2ca87ec82ab 0x56c1f082a50bca 0x1a4c1a483ed0192) (w 0x1fdc36086590116 0x1ea43e081130dbe 0x2043de85570aa6 0x196400d84290026)) (q (w 0x40c00d4013801e 0xc3422f874c8103 0x1b7a045c2791686 0x172420a83c10302) (w 0x56e085875907ca 0x17a450b889504ea 0x22c2a385cb0e12 0x218418b895282f7))))) (q (q (q (q (w 0x52409e84430652 0xb443a68a33028e 0x56a0c0c30d0622 0x5ec0c0827504de) (w 0x1c242a385e90b96 0x3c00d80810116 0x12dc33240818026 0x40c04587c082b7)) (q (w 0x40e2a986688117 0x5ee08482d10535 0x6c009808b0101 0x2bb40aa4013801e) (w 0x1c2444b86350bba 0xd0c01080b88103 0x1b2c291846b0256 0x137c267808112b6))) (q (q (w 0x2d1c5a580c301ce 0x5f40c3885d07ca 0x9bc39e89170eb2 0xc3c121827904ea) (w 0x1912010c2c3061a 0x1542040c1c91876 0x2b8c39e84a1124e 0x3a045c2c30102)) (q (w 0x8600d80130042 0x1f0413c8b19147d 0x4c16180210116 0x135a009c00f0036) (w 0x8632284f70416 0x84214802b0215 0x25bc18681cb0392 0x86426b402184f2)))) (q (q (q (w 0x16c4349402b8416 0x22e36086df0dda 0x10541d9836d13ad 0xe1404583c10cba) (w 0x82c10c87dd09b2 0x16a42ca810b142e 0x225c2c385e90eba 0x6cc0e587090c9a)) (q (w 0x196418683110306 0x6c00780210026 0x10541e0808a81cf 0x1c2444b85e90b52) (w 0x12fc1bb808b8fba 0x72418782d30316 0x39c13a826f0216 0x3c32c801b0042))) (q (q (w 0x226432b40218026 0x2fcc01040e78cd6 0x7dc5c040218026 0x1c02f8b7e82ab) (w 0x285c0aa805f800a 0x2dc07280f882ab 0x110c194801f0046 0x117c0a3813d079a)) (q (w 0x554214810b13a2 0x9e4186896f0306 0x39600d800f142e 0x39417281071221) (w 0x9e4186896f0306 0x39600980210036 0x5562ab854d0dcd 0x285c18784f11549)))))) (q (q (q (q (q (w 0xe541ce806a8303 0x3c2035c1f709b2 0x1ac39883ab074e 0xc34085818500be) (w 0x6460c08a17154a 0x66e1ca8a090ea1 0x14341d583a30181 0x17c0fb819b09b2)) (q (w 0x6040c88275028e 0x17240454181942e 0x3c32c801b0302 0x4c010815501ca) (w 0x214415e80808043 0x20431f877c8103 0x84007801b122e 0x20615e8598801f))) (q (q (w 0x1992045c09d061d 0x554331866b0c7a 0x8400d808b0366 0x1662007c013001e) (w 0x29411f401385a2 0x1502045c13d0043 0x994188409d8eae 0x8e2072c01b001e)) (q (w 0x72c0e4810b014a 0x6c007826501ca 0x6c0078265061a 0xc44045891081cb) (w 0x3c072808b84ca 0x60c01b400f8036 0xc34188823d047e 0x3c48a8701014a)))) (q (q (q (w 0x2cbc333400f8036 0x1534064889718aa 0x197432d866b0cae 0x42c50b820b0fba) (w 0x60c152891513c6 0x6c18881cb061a 0xfb45fa8924806f 0x199432b85570332)) (q (w 0xc440d989e30262 0x6c48a8037112a 0x24940ab8bf481cb 0x6cc0aa8665184a) (w 0x6c48a831102af 0x187a01bc0e5006e 0x1992072c4971256 0x39408541818aae))) (q (q (w 0x9d42f980e5861e 0x6c01b800f04de 0x17245fa84148323 0x6663ee87090bd2) (w 0xc3c08582d305aa 0x1f0448a826f04ea 0x6c01b82790322 0x1b9446e86d68337)) (q (w 0x137c2838171084e 0x27520b8c5470b96 0x196c33586671752 0x19741b8805900ae) (w 0x14f4035842b085e 0x17a431485dd02e2 0x193444b85a30b96 0x11b42c385470e12))))) (q (q (q (q (w 0x1964121805f0b92 0xc240c887c1122a 0xd140c2817504f2 0x61c0be847d177e) (w 0xdc13a826f0216 0x17e007819b0036 0x1d6429e835b1009 0x61c5df805f0332)) (q (w 0x9bc13a800f0216 0x9e40c887c1122a 0x6c01b819b0612 0x13c404080e4806f) (w 0x1ae040810a80bf 0xdc02f81cb0392 0xc3202fc01b001e 0xdc00d806b057e))) (q (q (w 0x2854024819881cb 0x35406e87cd177e 0xafc4a58165061e 0x9e413787c100d6) (w 0x6c48a800f01ca 0x13c2007c05f006e 0x9d418682c302ae 0xdc007891500be)) (q (w 0xff456c400f8036 0xc344e5823c806f 0x3c13280a50622 0x72c04540498036) (w 0x6c007804909e2 0x42427d829a801f 0x12648b810a8037 0xc2a02fca170215)))) (q (q (q (w 0x300429f406b8392 0x19ec08086c88117 0x117c5a18b1081cb 0x172420d41218242) (w 0x12840e487fe82af 0x646085817194c2 0x2760c385c90139 0x105a0ccc2d702e2)) (q (w 0x2cac187419b8df6 0x2f8458580f30b82 0x17fc1af8540833f 0xb5425089ab0392) (w 0xb540cc830e83af 0x1bec0eb81568333 0x263c04e895882af 0xb540cc815704ce))) (q (q (w 0x63c007870f0216 0x55e12e8b54813b 0x271c360409d813a 0x14f426f85070e0a) (w 0xc3c2e4818702fa 0x5c616a800d02e2 0x5c40eb819f0989 0x3c12182670df6)) (q (w 0xb5418682d5031e 0xc320b8c1570216 0x307c0cd419984c6 0x27413188950e1e) (w 0x30620cfc18f001e 0x274131819f131e 0xeec62386fa833f 0x98c0cc82c3033e))))))) (q (q (q (q (q (q (w 0x63c007809d020e 0x67e161865c813b 0x27400681710332 0x172446c8758813b) (w 0x9743878191039a 0x63c00782670df6 0x2f820b8c2d7061e 0x2d3c32b419181aa)) (q (w 0x63c007817103af 0x75a0b8c9e3013a 0x19720f0c263112a 0x9740f082d70322) (w 0x344f181d704ce 0x3c04e81e102e2 0x30ba04ec65f031e 0x24dc5e941718e1e))) (q (q (w 0x6464738b010392 0x19aa0f0c3c30d01 0xdc33d41fb8bce 0xde0f083c30cda) (w 0x27d2102c6fb10dd 0x41c09e814912a2 0xb3c552420784c6 0x916133821d861a)) (q (w 0x63c00786fb02e1 0x97448680e282e3 0x98c3a540e3843a 0x5c2071c0e3043b) (w 0x2c4c3884171848a 0x98c18885c90292 0x63c00780e302e2 0xb940c1872881c7)))) (q (q (q (w 0x1fd41e8820b0632 0x239c2938b79067e 0x14d429b84df0906 0x39a0b8c2a504ce) (w 0xf0c33b424781c6 0x256432181708493 0x91c1dd81e10322 0x38c3ee818f001e)) (q (w 0xb8c56a810a82e3 0x3c102826702e2 0x5c607187dd031e 0x25640d985c902b5) (w 0x15b43b78535054a 0xdc26f85ef0bd6 0x2c4c0f088e7088e 0x63c00782470776))) (q (q (w 0x99c0b880e30fba 0x3c07187dd040a 0x81c0564037831e 0x664172820502b7) (w 0x1f7401b8107020a 0xde0c7800f01c6 0x63c007824503ad 0xbc40eb40e3806e)) (q (w 0xdc18683110306 0x173a0b8c18f001e 0x1bec0c8c5c9184a 0x63c007830f0be6) (w 0x12fc1bb85ce840b 0x42c169818b0fba 0x8140c7800f0df6 0x19ec07e868e848b))))) (q (q (q (q (w 0xb4c3ee80fd924a 0x81418482450216 0x38c37d817104ba 0xde01b818f001e) (w 0x38e13389f10619 0x5242e48b130b9d 0x98c1888c250396 0xde0c7800f006e)) (q (w 0x38e0718171898a 0x2b3a102c9ad1325 0x2efc563424581aa 0xa8406183e1068a) (w 0x1f7412e810b02fa 0x105c18785e90b42 0x97408582450fba 0x3c07186fb061a))) (q (q (w 0x5c44f88171031e 0x226c12281d681c7 0x38c32e89f1061a 0xdc006818f001e) (w 0x110c40487b281c7 0x24c458887f063a 0x5242e4823f12a2 0x75c18881cb027a)) (q (w 0x56c16086fb0fba 0x38c1318199098a 0x197c0c7800f006e 0xea40474037813a) (w 0xf42047c0e901de 0x2d0c2c5874308ca 0x31e08480c6813b 0x66a071c37d0e21)))) (q (q (q (w 0xb8c4554171984a 0x41c598419b84ce 0xb5403541cb84c6 0x91e4f7829a80d7) (w 0x29e2127c2d51369 0x141c127425589e6 0x73212bc2d50936 0x28443541cd830e)) (q (w 0x96e04180b68143 0x42a14ac4850c95 0x81e15e82bf040e 0x19ca15ac3c30cf5) (w 0xf0c33642b78786 0x240948a5a8573 0x3f607e886e8253 0xc3a15dc2f5006d))) (q (q (w 0x42c0e9c1c903a6 0xb8e16987aa85c3 0x242172c0150d2d 0x3414740918436) (w 0xa3e00682908437 0x912145c00d0515 0x1eb4063424585a6 0x95e0848256818f)) (q (w 0x2cd2039c07500e5 0x156438e4075820e 0xbc60838b928523 0x72a08fc553023d) (w 0x4242ff41cb8f5a 0xbde0bf8b3e85eb 0x164211cc2110471 0x9ac09042f985e6)))))) (q (q (q (q (q (w 0xbee00686488243 0x23e217ec00d1055 0x3454a43098a9a 0xcb621384d4864b) (w 0xa421a1c00d166d 0x41c090429185da 0xd4617985928243 0x165a1aac3171585)) (q (w 0x3443743578192 0xb444fb8b2686bf 0xdae10e810a86cf 0x1a521c3c41f0c61) (w 0x1f6418743a98192 0xeae0ab82c3138e 0x1b2a1e3c1190f21 0x40ee43d9824a))) (q (q (w 0x77619e802c8003 0x2e0a19ec0a50471 0xf7e10e8659038e 0xc2a1fac2d30ec9) (w 0x974167430b837e 0xfe656f81aa87ef 0xc421fdc3c10dc9 0x98c1d544018386)) (q (w 0xb0c187830d1656 0x40433943ab82ae 0xb2c59c44058d6e 0xfb42e944118542) (w 0x10440b18b388847 0x2ec3f480b68823 0xe5c0fe8aac8867 0x21bc1a9828d0702)))) (q (q (q (w 0x3245d18b970602 0x16cc15583ed0606 0x3439185e30e12 0xa361c58bc283fb) (w 0x714181c1190355 0x1c242d9880686a7 0x10d650087d4872f 0x282a03ec07d1165)) (q (w 0x1ff40044449841e 0x11460808654889b 0x14fa233c5610cbd 0x195a235c87905ba) (w 0x1a9435040fb81f6 0x11e608a87e288eb 0x2ad2240c45712d5 0x2d2422b843f027a))) (q (q (w 0x122e0bf8abc890f 0x1b82246c7f30d51 0xd6c1a6448f95da 0x12142a583f28923) (w 0x1b2434486c70d9e 0x2bb4144882e87e7 0x183c2f1864108e2 0x345ac87230e12)) (q (w 0x19e2144c4850a96 0xb3a238c6c70202 0xc5c20142cf84e2 0x13dc4604403862a) (w 0x12b62318988890b 0x2b2144c3490511 0x2b2269c277108e 0x9d420044d78386))))) (q (q (q (q (w 0xfd4200c10b04eb 0xc544de44db942e 0x13ae228865e89d3 0x249436480ff0d1d) (w 0x1c9436444ed90de 0x13e61768b5c89df 0x2782281c1eb14d9 0x140c14f450781b2)) (q (w 0xba428345038542 0xdf436d40d981b2 0x141e08e8bfc85d3 0xdd41b9834905d1) (w 0x6cc1528a7e85d3 0x44c357450f8602 0x143c18245118da6 0x145e42988548a1f))) (q (q (w 0xeda28cc1451189 0x9455145218bae 0x1216242810a804b 0x4ba291c2111815) (w 0x286c0d6401d803a 0x85413e45398356 0xde41f484188a97 0x238c0c3887c8aa3)) (q (w 0x16ec2ca8c328ac3 0x159e3e380b88acb 0x154e2a983c10b9d 0xfa2b4c05b140d) (w 0xbb4603403f800e 0x15e60ac82fa8aeb 0x8fc11e8123071d 0x6a651681a88af7)))) (q (q (q (w 0x59c55388150215 0x160e09284448b03 0x269c11e817f129d 0x16160f8885910b6) (w 0xf422c8c25f0479 0x514007852b0672 0xce623184bd038a 0x164e2318a6f0981)) (q (w 0xf8a2cbc02b0ccd 0x84429f45998716 0x168e1ad834e8b43 0x16960e08a37140d) (w 0x1aa22d5c7410f99 0x12322d7c675012e 0x12844c240b38166 0x22d44c6842c891b))) (q (q (w 0x10422d8c4630f4a 0xbe4353441181ba 0xee217cc2fd0d72 0x18cc18042fd8716) (w 0x11ec1ac86468b6b 0x11ee0e08a8086b3 0x1e6a2dec7410a51 0x171613585c18232)) (q (w 0x173e45f83310879 0x25d44a480470b45 0x26bc21f4047977e 0xee22f5c6cb16ea) (w 0x6e447545ef8bae 0x17ce52488968be3 0x82e10c820b09b1 0x151a131c2631065))))))))) (q (q (q (q (q (q (q (q (w 0x116c26045fd9096 0x180e10886528bff 0x57415f81bf14fd 0x676138819c8c0b) (w 0xf42303c01f0651 0x152c2954613801e 0x2fbc23d454b8a4a 0x185e307854688f7)) (q (w 0x13741cf807b0729 0xae0f5802b053e 0x760d6801d0355 0x16aa1cfc96d0b15) (w 0x18be0be8187159a 0x20ea287c1690a1d 0x4e44854631820e 0x110419886068273))) (q (q (w 0x116c08e85ff035e 0x11062e687228663 0x150458386f50b61 0x116c39c81070926) (w 0x30da303c42d0856 0x1862319cb7913e6 0x2f043a087d70926 0x88c0f58a9e8c33)) (q (w 0x17f61a485fc8c77 0x18f614e81690851 0x14da31fc26f0f29 0xefc2e145378c86) (w 0x11042fb4643877a 0xc3c565830c8bef 0x106c3b689da8c8b 0xff42b746498786)))) (q (q (q (w 0x148439143fd8a9a 0x14da329c3210a43 0x109c50a4537855a 0x1a5652b87b08d23) (w 0xbea239c61708e5 0x81c188461783b6 0x287a103c26703be 0xafc5b24697838a)) (q (w 0x1a9637e81bf02ba 0x7bc0b38a7d0361 0x7bc57f81190476 0x1a9e08c823b047e) (w 0x144a054c0a912f9 0x2a5c3ef816700ba 0x144e08c81070d4e 0x5a40d6813d0e31))) (q (q (w 0x1ac616687c88d4f 0x6aa35cc16d14ed 0xd4e0f183530f3a 0xaea0cdc1cb0335) (w 0xbf20e5c6590302 0x1c5c25b42fd8642 0x1afe055838e896f 0x23a1a9c16706a5)) (q (w 0x2940f782c9009e 0x118c08586bf01ba 0x78c11981f11666 0x1b560eb886e811f) (w 0x3ec1768a9b0d41 0x1f7436a8c050cbe 0x29411b83530126 0xd4c0cd81f1181a))))) (q (q (q (q (w 0x78c31986bf046e 0x23c1dd81f10466 0x1a7c1c3869c811f 0x194c33040fb8d42) (w 0x12fa07dc0fb158a 0x12a0c6c185031a 0x30120cdc0f7069a 0x6340cd434d8786)) (q (w 0x58c53880dd06aa 0x2ccc231810b0d7e 0x7c40f186330856 0x23c294850b0632) (w 0x303407d408f8466 0x110c215880302c7 0xeec3d680931332 0x181c44880fa831b))) (q (q (w 0xeec0c6829302da 0x1eb423184ad181a 0x7441a9808f0822 0x1afc11b809303e2) (w 0x30345628722811f 0x2464205829481f7 0x1eca0c6cc0d158a 0x19f426484cb083e)) (q (w 0x8120cdc64d0c52 0x81635f80dd0466 0x8140ad82c30331 0x524589816282b7) (w 0xe8c1a083d0840b 0x546295852702a2 0x184c60083191099 0xd340cd42958a3e)))) (q (q (q (w 0x14a426f8163161e 0x8140a88465052a 0x10b40018a8f181a 0x137c0c681e10822) (w 0x2c4c2948659088e 0x58c1dd8b0f056a 0x24c07b8581151e 0x10b406e80a50006)) (q (w 0x78c0f881d102b6 0x1afc04782370466 0x56e1c584ca82a3 0x1ae415284510ae9) (w 0x58e332865f0cb2 0x21240b18939040d 0x23c11b815102da 0x23e35f80dd014a))) (q (q (w 0x54613584631665 0x54411f8995118d 0x78c0f8810b04d6 0xaec32c4151811e) (w 0x1a94528815502c7 0x1a8c23a863682db 0x1bec3ee82bb0d06 0x90c1338af7048a)) (q (w 0x1a9400781f102da 0x31c54183aa82db 0x7c415f816d03be 0xb0c0cc810a818f) (w 0xaea0b6c0c703c6 0x6660b6818d95ee 0x6660cc87c30cb1 0x78c08581c30605)))))) (q (q (q (q (q (w 0x31c0cc829302c6 0x11f20b1c16d15ee 0x22840b1419982d2 0x5b40a880c703c6) (w 0x1cc00440c7818e 0x31c472823d0f0a 0x42c09e831080e7 0x8ec3c18073057a)) (q (w 0x9743224073818e 0x31c56482bf053a 0x55c3bf407380e6 0x2c2408540c784c6) (w 0x31c16a82d102a3 0xc3419e8576818f 0x2bf20abc1d704ca 0x1964584815707ee))) (q (q (w 0x5b62e4888e82c7 0x97405282390619 0x77e0f385908337 0x19a457b83c906bd) (w 0x58c0a8819b018e 0x30940398659018e 0x1cc32e8659018e 0x816039865c8337)) (q (w 0x5b2103c1bf0621 0x5fc0c581ab08d2 0x6fc1fa830f0fba 0x34063816d8cd2) (w 0x31c0b1819b040a 0x55a0b1c0730cb2 0x99c103415787ea 0x5c657b81708337)))) (q (q (q (w 0x31c039815702d9 0x31e03984c50336 0x1ebc53c818f02c5 0xc441868bcd0432) (w 0x31c0c7825d07be 0x55c063815082af 0x8740aa82ba818f 0x54608580c70cb2)) (q (w 0x48409e85191621 0x1cc08587ad0622 0x72a039c15104ce 0x1ac3354121818e) (w 0x1cc15d854d0242 0x1ae063865904ce 0xb54063818d0cb1 0x1ce035836b0f56))) (q (q (w 0x196403987c10575 0xaea035c06b018e 0x1ce3d686590206 0x19640398bf30575) (w 0xd9c0aa4073818e 0x1ae039806b018e 0x8fa063c4f3048d 0x42454e408f811e)) (q (w 0x556093833482a3 0x8ea0abc3c1082d 0xa4432c408f811e 0x1ae0358c0c82c7) (w 0x2820b6c4f309a9 0x156427c40a184be 0x66e0af8568831b 0x185201bc06b006d))))) (q (q (q (q (w 0x28640cc406b801a 0x72e2a689348333 0x1862102c00d0a6d 0x60c31742078212) (w 0x8762a485ac8433 0xcc2119c0dd0b01 0x156c2574239838a 0x91e60684ec848b)) (q (w 0x7f212ec2ed0ac9 0x15541cb41fd81fe 0x125c3998a0684c7 0x5a40d6426582c2) (w 0x8162a7820484cf 0x8ca071c55701c5 0x156c0fe423380b6 0xa4622f842883fb))) (q (q (w 0x2b32149c9090769 0x255418d853f06c6 0xa56279845f08ba 0x2215dc9550a7d) (w 0x2b1c1f142ed8236 0xcc616889e88607 0xcf60df8813061d 0xae21a0c0e30d1d)) (q (w 0xd3638881e107fa 0x56a039c0730241 0xf0c2f341218c4e 0x10641f581e082b7) (w 0x200435343538836 0xd8e224810a86bf 0x42a1afc35f13f9 0x20c21b3ca6b0472)))) (q (q (q (w 0x664559869116c2 0xd9c08583d902c2 0x171c23f436b884e 0x58413281c1097e) (w 0x12ac3234265892e 0x200459681ac870f 0x12fc0fc84ba872f 0x7e61ae849506b2)) (q (w 0x3620c4c18901d9 0x52450f40d9859a 0x18742a04359941e 0x58400e435d8596) (w 0x28521d5c10b0747 0x4f44574397872e 0x1b9c5868a728793 0x7e60fc890687b3))) (q (q (w 0x42a1efc0e30dc9 0x191414e435d86ba 0x62c46143f7857e 0xd2423743fd973a) (w 0xf1c0a289508823 0x28345c243c78232 0x6ba224c1050852 0x2bba00ac017002a)) (q (w 0x7443b4446589f6 0x130c20e842b099a 0x11be4b6897288d3 0xed435580970ced) (w 0xdf436444759286 0x13dc45d8a6688fb 0x28c02e8026892b 0x303432986c4804f))))))) (q (q (q (q (q (q (w 0x12be0e285c08957 0xd4632d83510cc1 0xa7225dc34906e1 0xb1c0f5801b07ba) (w 0x2fc10980b887bb 0x132e02185a28993 0x58a276c4f310c9 0x303433a867b0a1e)) (q (w 0x13e6039865a82c7 0x142e03982d710a9 0x1a2a287c44116bd 0x14de34786930e0e) (w 0x21ba2a4c2150b41 0x2cec615454f983e 0xa840f586448aab 0xd8443e4557853e))) (q (q (w 0x148c2c5436195ca 0xffc5db4523973a 0x15661e0871087ff 0x148a2b2c01d001d) (w 0x248c483452387fa 0x4f45a445698926 0x284a2c0ca5f15ca 0x146457442bd857a)) (q (w 0x30022c8c2bd0216 0x2e2a1cfc4f3073e 0x20c05c45a1829e 0x2814578831a8173) (w 0x17061f585528b5b 0x2309c0730cbd 0x225a000c1ff00ce 0x175c1da40678242)))) (q (q (q (w 0x7fe002895c8243 0x2e0403d80770b09 0x11fa03bc1f110ce 0x49c449407b892e) (w 0x29c0ff449794ae 0x7fe0cc8a10814f 0x118e23189c30a55 0x22e40d788b70ed1)) (q (w 0x9434a801f0046 0x7e0928583151e 0x8e2228023151d 0x2c5200fc42d003d) (w 0xc15181b1046e 0x354012c16700b6 0x1743ef860a8b07 0xa8a30ac0050246))) (q (q (w 0x7bc4be861996ee 0x26042af86150012 0x2aa426280d50b06 0x904091878e83df) (w 0xa8c11b81a88b07 0x16c0b380dd086a 0x7bc296855f0156 0xa8c17b829e8353)) (q (w 0x7be0d4878d071e 0x48c30a81e30481 0x92091c1a903de 0x2aa409181a981ba) (w 0x3e2091caab098a 0x78e02e80a311e2 0x1cc0f7c02f0989 0x15ba091c123046f))))) (q (q (q (q (w 0x14e217bc54d07d6 0x5a40ff41e583ca 0x10d65d5864483ff 0xeda246c48d0215) (w 0x115229cc3210782 0x4ee09d832f0a2a 0x5a43a088870a4d 0x11560b48886865f)) (q (w 0x1456082814307f1 0xdba11ec26d0479 0x116c2a2454d87ae 0x173a2a2c2390d2e) (w 0x151230ec56108ae 0x29451a4545838a 0x18ce0e383108c5f 0x2df231bc0ff1741))) (q (q (w 0xfd402f467d88ae 0x9641e2826280bf 0x1a0e0918680878b 0x2afa34ac5150981) (w 0xb3440e44418882 0x23e092808e8d2f 0x1bea201c2d90805 0xdba34ec3bb0a96)) (q (w 0xee41df841311a6 0x175c2e683210ca6 0x21dc1ed43b98e46 0x108403484cc8827) (w 0x1dec2be8589019e 0xf6c1a3834b0c86 0xefc1de840d10e6 0x1a61c580ff0ab6)))) (q (q (q (w 0x33e1f383e90ef5 0x10521a5c54d0829 0xc3a1bcc3e906f2 0x13ec3bb43e98586) (w 0x70c0df810b057a 0xaf616183e9038e 0x71c0e1844f0215 0x5421f4c2c3061e)) (q (w 0x1cc15e83e902ba 0xc3c10c8854857b 0x4241618073061a 0xfa415e800e87d3) (w 0x299423b859087d3 0x13cc566829b0a5e 0x1eb41f482c300e6 0x8240e68ae28843))) (q (q (w 0x10d414e41cd820e 0x19143e6444f8586 0x73416180730a9b 0x7363d68b4b089e) (w 0x1cc0e685010a99 0x73621082bd0586 0x1aba227c0730a2d 0x113a28bc67b012e)) (q (w 0x1cc42a82bd040e 0x23f4161830d039a 0x2fca0e6c2c307d2 0x133c21642078f5a) (w 0x199a15ec48716f2 0xc51c42c39512 0x113e26e866687d3 0x31606282af0fc5)))))) (q (q (q (q (q (w 0xa2a157c0c70ccd 0x303c21f448783b2 0x153627d817a89bb 0x602090c3850241) (w 0x199a0c0cc0d040e 0x60408142078e76 0x6064e786668207 0x191a242c5610909)) (q (w 0xe5424b83190972 0x2e045178a9309a2 0x109c0028611024e 0x191c25c81ac872b) (w 0xc640b588010e2a 0x7b44748009062e 0x474213836b041e 0xe5a0f6cbbd0876))) (q (q (w 0x6d41c3431982c2 0x3c13e41b5884e 0x61c2528a81073e 0x42c4aa82bb0a7a) (w 0xb042ab44218842 0xb0600781d701aa 0x19d221dc4510b5d 0x90c15e445188a2)) (q (w 0x249445186c501ca 0xfac35485af0ca6 0x114408083c30d9e 0xbc0e8800f0582) (w 0x42a15ec10303e2 0x29f43c0833d015a 0x18143b942c189d6 0x354233449792de)))) (q (q (q (w 0x22252c0a301f2 0x125c53e84a50466 0x7ac15e81f50582 0x2184221850e83d7) (w 0x2dc05d85c9029e 0x69c0178083156a 0x42c0d1897100aa 0x27c2c28a8d17ba)) (q (w 0x1406d89cf15ae 0x35451942bd8206 0x6c43ef80f90fb2 0x2409380a3035e) (w 0xaf45c08a7d0852 0x119a15ec1eb0466 0xe245048223058a 0x88e15e84f71352))) (q (q (w 0x88c04083f70801 0x235c0eb422383d6 0x7ac11184eb057b 0xb0600784ea8447) (w 0x88c160800f0579 0xeec0c841eb83d6 0x646081890509a6 0x2c3c0f082890569)) (q (w 0x172438485e9082a 0x42c171865d184a 0x1cc48a82cf0322 0x75c08181eb001e) (w 0x10742c041e1801e 0x120c23980e50956 0xfac1a482890b5e 0x56436780370bfa))))) (q (q (q (q (w 0x1a6420281010786 0x3c0f0847108a2 0x39608181eb0cb2 0x2bb41bd80cd0b7d) (w 0x178c20a8379125a 0x1c8c2f4875d0b9a 0x21cc1a487090c9a 0xf0c00686cf07d6)) (q (w 0x11c422884050202 0x64408541e18206 0x3940eb82cf07ea 0x7ac26281eb03c2) (w 0x2b9413987ea8323 0x120c26a842916f2 0x8141c2866509be 0x21cc14482ad0612))) (q (q (w 0x198c32e866b184a 0x7ac262819101ca 0x1f7420a41e18206 0x17a45c382cf0776) (w 0x71c384810b0b92 0x197c4b78275037e 0x3940f584c503c2 0x1ada072c1030322)) (q (w 0x5fc21a419187e6 0x88e08184b683c3 0x40c1f884890c95 0xaf648183708513) (w 0xb0646684fd0659 0x12ba05ec1c10179 0x8540bd437184d2 0x30c5cd88a282f7)))) (q (q (q (w 0x40c006861703b6 0x31c007850a87e3 0x5ec27c83f10cce 0xb5c1878243031e) (w 0x2152063c055112a 0x1cc0c7817b801e 0x5140858219033e 0x1cc0cf865d061a)) (q (w 0x5ee039817a833f 0x9e42e481d70699 0x63c2ab80d502f6 0x1f34081830d05e6) (w 0x13e43ec804900e6 0x42c15f8285033e 0x5ee47d82288093 0x61c0398799168a))) (q (q (w 0x5f415f829d03a2 0x40c179864d0ad6 0x4240828048833f 0x31c06286568093) (w 0x15e42e488370cd6 0x292c08781d9090e 0x161c0ac861b0ae2 0x198c024865d0e12)) (q (w 0x5d40d9805700b2 0x13e417981c90cca 0x67c27c40498206 0x7640bd40c58092) (w 0x15ac22580c50cba 0x5d40d9864d096e 0xbcc0e486650306 0x2d1427c805900ae)))))))) (q (q (q (q (q (q (q (w 0x5f43cc866100e6 0x172408181870092 0x2ecc25a40c58392 0x65c15884870ac6) (w 0x15c40ed810f0226 0x31e08182f30b0e 0x8bc04b800f0ca9 0x15ac0ed818f018e)) (q (w 0x31e08182f30c9a 0x195405a80b10685 0xf941ad846f0ade 0x150412b847f15a2) (w 0x12dc22380c70cd6 0x1974326856b0b92 0x16406286670f9a 0x5d40d9807300ae))) (q (q (w 0x19940c1817d030e 0x42427c82f30392 0x126081804908da 0x199a02bc4270929) (w 0x13dc333405983ce 0x2d627d86668163 0x199a062c4d50ccd 0x109c33340c789b2)) (q (w 0x44e2618508821f 0x199a0acc4c30859 0x40c1824175899e 0x65e081830682f7) (w 0x106a0cfc10305fd 0x40c20b41d98206 0x866279866683cf 0x147212bc1030a35)))) (q (q (q (w 0xe4433342b18206 0xbce2618392857f 0x12ca17fc1030a65 0x40c20c43058206) (w 0xd0e0818414860f 0x199a1a6c1030a69 0x13d433341f183e2 0x7d60fa866686b7)) (q (w 0xc020f9c1f30ccd 0x1dc433343018206 0xe4e261842a8723 0x18921f9c1030fc9) (w 0x40c43743f58986 0x100608188a287ef 0x222a202c8c90ccd 0x1bfc33344158206))) (q (q (w 0x10660818708882f 0x161a20dc1030e15 0x40c32644278206 0x10b608188968857) (w 0x151a21ac1030e45 0x40c439446d8206 0x11c6479866688df 0x257a17dc10305f5)) (q (w 0x23a433344738986 0x12264bf8666890f 0x18a24ac1030ca1 0x1d0c33340638206) (w 0x94e0818252892f 0x1c42252ca670ccd 0x287433344ab8206 0x12ce2618968895f))))) (q (q (q (q (w 0x1c4a1eac10307a9 0x20c433344b58206 0x133e081856e896f 0x199a17ac4c305e9) (w 0x130c58344d192a2 0x1d6261807489ab 0x199a26cc9a90ccd 0x130c03044f3945e)) (q (w 0x13d6498866680c3 0x1bda27bc4c313e5 0x2e7433344f98206 0x13f62c5866689f7) (w 0x199a284cb810ccd 0x2dec333450f8a5e 0x147608185d28a37 0x199a297c4c30f99))) (q (q (w 0x130c11241938326 0x6e00d8666844b 0xd5a196c32d0ccd 0x27433343578206) (w 0x95612a8666813b 0x108a07ec10301f9 0x40c2ed44238206 0x140e28186668a67)) (q (w 0x199a29ac10310e1 0x40c2a845198a32 0x836081820c8a8f 0x16aa2a8c85b0ccd) (w 0x40c47545578986 0x976081825c8ab7 0x199a17cc10305f1 0x5b4333456394c6)))) (q (q (q (w 0x15be3d2866682db 0x199a2bccb870ccd 0x1a44333402b8056 0x1ae081806a8afb) (w 0x194a2c0c1030c91 0x67433345858206 0x161e31d8666833b 0x199a2c4c1030bf9)) (q (w 0x130c303420b8416 0x164608185f68b17 0x14820abc10302ad 0x40c1a945218206) (w 0x16ae2ea866686a7 0x1fe214ac2950ccd 0x40c07345d38986 0x175608185f281cf))) (q (q (w 0x199a0a8c4c302a1 0xff433345db937e 0xf761ee866687fb 0x199a2a7c1030a9d) (w 0xcc433340d981b2 0x119623286668663 0x16d21b5c36b0ccd 0x13b433345b58206)) (q (w 0xf1e1e3866689db 0x199a1ffc3ff0ccd 0x16b4333439f873e 0x7e261801e8b5b) (w 0x19a2f8c1030be1 0x130c05340678206 0x130e2918666814f 0x199a03bc0770ccd)))))) (q (q (q (q (q (w 0x40c31b45238d36 0x156608185588be7 0x11022fbcbbd0ccd 0x40c1dc44418206) (w 0xd2e081834a8773 0x199a081c10306f1 0x1534333437993d6 0x121624286668a9b)) (q (w 0x199a1c4c3890ccd 0xe5433341df83be 0x7b60f68666872b 0x199a0dac1b50ccd) (w 0x7ac33344218842 0x396072866683d7 0x199a160c2c10ccd 0x10c406405780ae))) (q (q (w 0x5840d88ad308fe 0x1d141834043824a 0x119c3ee81970b72 0x1c42e480e90f6a) (w 0x6140218b3d00f2 0x5840d581b30306 0x184c0928073017a 0x1af2021ca350486)) (q (w 0x58449b40bd89de 0x8bc2b5842a830b 0x89e0918226832f 0x1a02277c4190c81) (w 0x5ac39345b98bce 0x2a3a2fec00300b6 0x494303c16b02b2 0x184602d80030f62)))) (q (q (q (w 0x14260fb8a0d0a11 0x150429f849f0a09 0x14162c486ac893f 0xfb41ab8063060d) (w 0x18e36086cd0d26 0xf040ab876d13b9 0x2e5c349415787da 0xf9c1c0837e8c2f)) (q (w 0x229417584ab04a6 0x94e21385bb0202 0xfda175c3e507ed 0x94c342437f956e) (w 0x94e1f6871f0cda 0x8321c0c0e30d79 0x5740a8461b8192 0x1d7421546258216))) (q (q (w 0x744063463793b6 0x18ee08785aa818f 0x1a1a0ffc10f03fd 0x1052323c6b701fe) (w 0xfb434946498716 0x169a325c4cf0ab2 0x1aec064806b0556 0x10b2035c68d0d8e)) (q (w 0x57400e45a78b52 0xb644f3464d820a 0x194e22e856e8ca3 0x19ca199c3331479) (w 0xf0c31b4667826e 0x196c04b84c50d0f 0x13ac32a8073039a 0x1a6606980f88d23))))) (q (q (q (q (w 0x41c0958a7d16e1 0x3c228412b8012 0x16dc2b683048d37 0x31a0c6c18d0372) (w 0x169c14540c789be 0x76c07b81b102a6 0x89c3ee8246860b 0x7860f0810a8adb)) (q (w 0x153a2d3c5c9099d 0x42a0ebc1d7106a 0x20613a80810c0a 0x19ac15988170cb5) (w 0x27e406485e50ae2 0x197403986570716 0x1f740eb800f0102 0x3a0ebc07303de))) (q (q (w 0x25c31b42b389b6 0x21b410f85d489b7 0x19fc1c5863709c2 0x196a10fc6710d02) (w 0x87e37d821f09b6 0x138632d80970d0d 0x19e22dbc07303de 0x11bc1a2830f177e)) (q (w 0xe2c1f5887505a6 0xb3c2db86810216 0x75c159821f00ea 0x169a03ac07303de) (w 0x1d6400783e50d22 0x107433341d78ece 0x196c0e184dd001e 0x2b603980ad08be)))) (q (q (q (w 0x2b408582d11755 0x1d40e687ad03ae 0x186a056c42b0c52 0x19b433981d787da) (w 0x4c13a877e843f 0x3a10fc21f001e 0x79a159c50b15fa 0x152437d83e50d22)) (q (w 0xc3c0a282b3142e 0x2b410f82d7112a 0x1d40e684190bd2 0x734262807309c2) (w 0x1774034407580ea 0x10ac216820d0c52 0xfac1be892505ee 0x2fd4436866880d3))) (q (q (w 0x90c13980ad801a 0xace2a2810a839b 0x2a3c085804302b1 0x9a405281250ed2) (w 0x21d2167c00f08e6 0x34569847f068a 0x4da16bc1610716 0x43432d8a4d0b3e)) (q (w 0x9941cb841d05ae 0x21da16bc10b02c2 0x32c273809b077e 0x21d41848401124a) (w 0x76c15686db041a 0x1ab408586c70c3a 0x11bc03a82d702b2 0x2b413d838b001a))))))) (q (q (q (q (w 0x3c12181cd059e 0x32c04d8412815b 0x10041df83bd0bba 0x34492842d041a) (w 0xf6a0e6c1db0716 0x26c27189dd1202 0x17543ae85dd0196 0x10ac216820d0802)) (q (w 0xf040ed838b001a 0x151408582730dda 0x90c0e686e704ca 0xe2c006846f0dc2) (w 0xb3e12f82ce841b 0x1ad4056c3eb0159 0x54c1f842cf859e 0x3d400481270362))) (q (q (w 0x3c4076803b01a2 0xf9412182110426 0xee007820d0fba 0x2dd40d78c530fb5) (w 0x8a409b810d083a 0xec215856b0c52 0x90c16781db015a 0x16d201dc00f001a)) (q (w 0x114433a8681055a 0x3412180750076 0x5642e7403b8cba 0x2b622b833b10fa) (w 0x19ec07181bb0c85 0xa9c0d98547015a 0x16d42ad85e9054a 0x90c22886750832)))) (q (q (q (w 0xa1c28240ed801a 0x120c24d85d51486 0xa9429f854109be 0xe2c006842b0c52) (w 0xf940e6865a81e3 0x107419a41bb81e2 0x293409b8929021a 0x6ec35780bd01e2)) (q (w 0x34215856b0c52 0x2dd40b08158817b 0x42a078c1af0356 0x90c1368075017a) (w 0x1b2205ec27b04e6 0x16cc0cf86a9039a 0x15041f2800d0832 0x6cc08581870306))) (q (w 0x2d34145418780ea 0x16a432d81db149a 0x61c215842d0ad6 0x3c0068243017a) (w 0x2f613d827304da 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,35363220289262872636243974),(6,516155),(7,1425561),(9,139101174407321),(10,96768768417927),(13,9335133493863080435826),(14,8486322025807343861928),(15,1053969318680060019),(16,101167352037529),(17,127008760971415),(18,842273747377537163),(19,7305698874393506152583),(21,124257364779122),(23,12550848575),(24,9187564043223831052456),(27,12281446447),(29,9298199446930534064152),(31,96768768565387),(32,96768768655499),(33,623992812714954037216830398614),(35,1139539910891806893),(36,869292046471782415),(38,138554169442397),(40,1058448729185837225),(43,1121525515335147634),(44,100617462112370),(47,869290946625511577),(48,70730646787462471629619214),(49,614076294787781541488375758880),(51,63779392438322),(52,37783175123056952254906426),(53,4746559272450382979432707090997280),(57,1581239),(58,15503728755),(59,124257364795506),(61,1085496716369961130),(62,116010826260627),(64,106115422871705),(67,527418073891008798754985894024),(69,9335174031757284933784),(71,9187518983037966016687),(72,134700644655253),(78,76473745587088684855001202),(80,100617461899411),(83,6863013050369298194547),(84,102816619479187),(86,76473745654668519064076403),(88,136905640812658),(89,1116998272919207993),(90,139104664068210),(92,7969700589106730524808),(94,5132066196407509147046604419522619),(98,134155586912370),(99,115456573587507),(103,26039001160),(108,9334894770645156020338),(112,1058448728716075162),(113,62128313057312),(114,1135044010999431201),(115,1134992873910419488),(118,5132066193685987202354195311583256),(120,8523188491807108677747),(125,28724166703),(126,8855139800491513020478),(129,23623041101),(135,129208120270962),(136,12766651150216322433094),(137,1117027411990839411),(143,193522167414857),(144,235859404849174),(145,1024063),(148,1040432681274458250),(149,71031107332450595076456582),(150,1139547610493157490),(154,891425031574052344718489616454),(155,1666395090622832695),(156,33853797224871843798065196),(157,4132543599405718667321),(168,9334894774494520754291),(170,1040455772226838663),(171,544998781528309789),(172,15705333875),(173,68723637747737),(177,53173988191591365120291125953848147992),(182,1139547610090717298),(183,7018540693711419509474020462575622),(184,1585405623943757856),(186,134705409581170),(188,103916399558813),(189,11806208975238511067168),(192,842266599142613106),(194,9039963040448148496552),(196,623988277804297955955510034580),(198,34156139369243294849949728),(200,76171182126824896995754048),(201,9003029023752843591794),(202,3288653839),(203,279253416822489110),(204,1058470169796796589),(205,132502896615563),(206,1121523863517569138),(212,102816619552907),(218,623996742056143393857889206386),(219,105563586011200),(222,9335174030110903369933),(229,4612208486567603830816),(233,132506721984685),(235,63226079830045),(236,193519952724000),(238,1085464278494945414),(239,824258247879999602),(240,1121502422168330408),(241,837765748428578951),(242,5030634339232965133009376467329192),(243,193520221224992),(245,9298280538112240009249),(246,5030619483952530601935874364063858),(247,1491007),(248,102816619585650),(249,100617327632498),(250,102816350888050),(252,1139543212648317108),(253,138544371187744),(254,62126769528861),(255,76171182131349937167130738),(257,842266600082219162),(258,563009333223759931),(259,1139547609016713330),(261,115461405974642),(268,139104933027954),(269,1414163272302936090),(270,37783396492987540009615392),(271,76471679371593047502995480),(272,9150404801458388541468),(273,508963937866727472),(274,9335169523759611011187),(275,138551351492671),(281,102816418226315),(283,1581119),(284,1085494518957334697),(286,1121496924475826326),(290,36574175403855696391241760),(291,8855301932277121613886),(292,126454038577241),(295,1139544861915488429),(297,4868228962204415974219497326755899),(298,76473745650164369412382834),(299,1693419988130136120),(301,6789108968389319221384),(302,1072111387911702669827462397966),(305,626464155262989642046774902816),(306,132506923163821),(307,1058448728581857422),(314,106114617516185),(320,6789199049178161004692),(324,563013732679655486),(325,1414163272303001642),(326,1666395091227172914),(327,1414162721943142426),(328,1121524965713928361),(329,42041297796418856748728511196844785686),(330,76473745618639723655815282),(333,9335151511563211866284),(343,76473745650166568704155762),(344,1693419987324829752),(345,8892389116446109982892),(346,131951596798041),(347,102264782659642),(348,85772108242972),(349,1139544860908806312),(350,12322803387591909589006),(351,117112149532786),(352,76171477279255118063509618),(353,9298276030114432434290),(368,1085495066498597032),(369,132504104575133),(370,114910240563337),(372,1504334232641126414),(373,121501940957216),(374,788222854730760330),(375,199018786078762),(376,851279846583771286),(377,14228807795),(378,9335169526508390031475),(379,68724845953056),(380,747786514375157185341655736334),(381,32438948806682),(382,188024206712854),(383,1711436585663037532),(384,11806208975238779568160),(385,190231215751194),(386,433329189742831761631763456055),(387,193520221159456),(388,68727261872188),(389,869298094524981421),(393,222656742391880),(396,9298240006267967234221),(402,10402971711),(406,1099007517198532722),(407,9187537022175688433839),(408,1139531664957284466),(409,127008157278374),(412,9187564045974153863337),(413,1139543212648005808),(414,106114617548942),(416,8855139765305127206940),(417,193520221225040),(421,12988012078551148396614),(422,1711436585662906428),(424,8486321973022261895182),(425,1585405617500717088),(426,1745105),(427,396361851145027613),(428,1040455770481967273),(429,136905641074802),(430,9335043396031472877736),(431,1058470169796796585),(432,1121528813870227632),(433,1139531664017686696),(435,8892389116449197031599),(437,74962071826252134035554418),(440,1085468127255666841),(444,1139540460714762354),(447,6862891405344495845408),(448,8855274873293948534816),(451,9298240006267967471788),(452,1121515066619011186),(455,842273747645841542),(456,9187451427393482580082),(457,15436898419),(458,71032915135891115821031538),(459,9298240006267967234218),(460,1819489987075645487),(463,9335174019113974956146),(465,71032878224385271357874344),(468,1134992876326314011),(469,71032878224387470448255144),(476,463904848694394886),(482,76472675202989020703621145),(483,8670811988390866919538),(484,100617193595030),(489,16644776088),(490,7626493056676983223126425174900808),(492,12323560080301177667598),(494,9335151511560057692274),(495,9150665990447110275104),(500,8523413684433464967307),(505,13872496542212319518776),(506,9298280537014675341427),(507,50583440965664),(508,8633913992795529773222),(509,136355548889177),(510,1139547609687761010),(511,1139527816330846322),(512,279253966913945622),(513,995406031252529309),(514,1121511768218574962),(515,12885418039),(516,508966138500808736),(520,199018853261410),(522,414379549732896794),(523,1058473471284658290),(524,3383358),(525,544999332492329016),(528,626472924513526810933300887666),(529,517962337806950422),(531,3539006),(533,3440702),(534,3407934),(537,6789158507985220305030),(538,3506238),(541,864791194214080535),(544,58829241368638),(548,70730536107033769406750889),(550,1058470167649075334),(551,124258908258418),(552,105563317084184),(553,824254950284607626),(554,1103511113872875695),(561,1121528812863619241),(562,1139531664151781490),(563,12886179873),(564,111834013960417611940257874),(565,76473561092630749182853276),(566,3473470),(567,58830046773310),(568,101167351881842),(570,12618608874397387915346),(572,255032272741467601822619418634),(573,9187564043223696793773),(574,131954280898624),(576,1121528813870399705),(578,75264524642104469267742834),(579,134155586928754),(580,1121515066753458290),(581,69520208330367038190379181),(582,9335137989765589434525),(583,12766281934764289785882),(584,15705284811),(586,63228831531070),(587,124259378307186),(590,1058458625931321514),(591,9335137989766931775669),(593,9187564032779745624237),(594,9187577556224219463794),(595,1612345848115945519),(596,623996742093032377854448730280),(597,48383880839200),(598,1121528812863414441),(599,1121520564580032626),(600,1751928294405693446),(601,6899902034917157068915),(602,4243233078742872473638),(603,9298276030114096889970),(605,183625623142414),(609,1139547609688113266),(610,1523775),(612,972877035583225992),(613,14832722063),(615,50582904094752),(616,842274297670320242),(617,136903694753961),(618,9335169523759611019379),(619,136902151102633),(620,1121511768487010418),(621,517962339820429337),(628,14832705692),(629,12886147105),(630,1139547609419292786),(631,3121214),(632,106114684625049),(633,8338874179505261527154),(634,1139534963089514610),(635,1135041810835865715),(636,292768064666468384),(637,1139547609687883890),(638,1139547609419415666),(641,6936818041063652671602),(643,1121523314097250473),(644,4746544415961871449222586161053810),(647,9335174026812368273522),(648,8855473083357954695207),(649,102816619552937),(650,8634125667475641458857),(651,1080963976328511511),(652,76473745650164368942637170),(653,9187537021625127215218),(654,517964540588326934),(656,48383209750550),(657,100616455217266),(663,6936818044912748806259),(665,414379549733240864),(666,50583038312474),(667,614090803520930393326292025372),(668,188024609366038),(669,1139544862318362829),(673,9335151509361906786461),(674,1085496718316134569),(675,23622950944),(676,139102986379445),(677,75264192533143952200892568),(678,9335133493863415980146),(679,85767813054496),(680,842273747041992818),(681,66526628151358),(682,6899906538517992513686),(683,6936818046562150465651),(684,66525822697504),(685,292768064398032928),(686,213856219643910),(687,12282159242),(688,1121528813870252205),(689,1139547610090733682),(690,8486322025807008301209),(691,72845197015616696140071048),(692,1139543212648317149),(693,3449143),(694,9298239982625514291288),(695,1139547610493419634),(696,3547451),(697,1860111448459337810),(698,508942496047685664),(699,9298028310144627409052),(700,1121515067424546930),(701,6899911046515867697290),(702,1058472917434712178),(703,102816485294234),(704,517957939760406550),(705,6899906540167461298326),(706,56630754918422),(707,9003006506854553919602),(708,59380809056298),(709,9335137993614417010803),(710,3350823),(711,138555109113945),(712,58830784954430),(713,1121530463808782505),(714,3547439),(715,124257498996850),(716,190223229730842),(717,138555109081181),(718,3383607),(720,15637487750),(721,14832722058),(722,1085495065290580110),(723,131947569856544),(724,3416379),(725,134155587002482),(726,1058472920589369458),(727,864791194214334487),(728,9335174030110903435433),(730,292768064666533920),(732,9297843608675646963736),(733,3547457),(734,9187577545776241746090),(735,373840555345526790),(736,68727597563966),(737,224306009833544),(738,1121496924341788841),(739,14027415690),(740,1966161),(741,3481935),(742,3514703),(745,6899902032168378056819),(746,522480784197009458),(747,3514711),(749,1121520566325100658),(750,3416411),(753,3514715),(755,68725382823968),(757,9150666051479267565734),(759,235850747658262),(760,4169256928722756689952),(761,43984827695133),(763,1058472917166243954),(764,103915929870504),(766,1058472368484507787),(767,1085494517749383337),(768,3449191),(769,136904768463029),(771,69821923213377438257037427),(773,828762948495360138),(774,3416427),(775,3481963),(776,1040432130981716083),(777,1499200),(778,6899906541266972786823),(779,12766263877484558303291),(780,56523849896095908864639110),(782,1121528813870399661),(783,129206173802669),(784,139104060407989),(785,1040432681274704047),(786,76471457992662962645827699),(787,3416435),(788,3449203),(789,3039585),(791,1040432681274695833),(792,131954281717937),(793,132504104665263),(795,63227824685078),(796,7084252354570109820987),(797,1099007517198622834),(798,8486524694388450672815),(799,8892199941622327533721),(801,27381145676),(802,106115490021547),(803,864793393505976353),(804,517964540588326938),(805,1116978474864066592),(806,8486344547104082747565),(807,75264635363083714307678358),(808,1139547609687826589),(809,9335174024612338540658),(830,76171514199766513923522731),(833,138548666163224),(842,72846414644858892733243561),(843,1139531664554434669),(844,86321730273419),(845,105564793479192),(846,8560154041396520747097),(851,1058448728514699406),(856,139100771729565),(860,129205234262155),(869,9150666051479267508390),(888,183626025746502),(889,12323542065895017365574),(892,3449209),(893,16644243545),(896,12416393279),(908,1058448728514674830),(909,828762948495417479),(915,8486322025257252274310),(917,105565600006207),(923,139104596893867),(927,3121505),(928,102816753819818),(930,3514721),(938,10537361542),(941,1040432131049119914),(942,3449175),(943,3383639),(945,517970587902623770),(947,139101174358189),(948,1040432131183337622),(949,136351656386614),(963,136351924822074),(965,842269349062525062),(966,102814740201606),(967,12550627462),(968,1058448728581857446),(969,105565331505215),(974,1085466478122492072),(975,517964540588638234),(979,1085494517078286505),(982,139104932995265),(984,1040432130981970062),(986,1135009371148263485),(991,9150670557827942449320),(995,132505715417264),(999,3383667),(1001,1116998273120780461),(1003,102816753819802),(1004,98967926169768),(1006,16912711773),(1008,7121289990348647784615),(1011,55617229232785142051913864),(1013,132503232192687),(1015,8633913992245169733770),(1016,851283145454321821),(1022,129207784136843),(1033,103915594293390),(1034,96218677321870),(1047,14020088508102268911676),(1050,1245273),(1052,121510599155912),(1054,7084401006900703273116),(1058,9335174029561080512725),(1060,129204361674891),(1062,76473745650166570851860680),(1071,139104060383445),(1072,14564253830),(1073,1842040971433844776),(1074,136905573990569),(1082,68724980269118),(1083,378343605217148934),(1085,100617260679306),(1086,1121528813870252208),(1089,8523206506205483950226),(1107,12654745687981574897686),(1119,127558852821192),(1120,1121530463808970968),(1125,96768768524427),(1129,45634766307334),(1133,14564352151),(1134,183626025984074),(1135,9150666051479267770536),(1136,1058449279075877039),(1143,1121524415823511724),(1151,188021991727129),(1152,378343605150040070),(1154,136905372475561),(1162,12215238719),(1165,196819561537634),(1166,1139543212648267957),(1170,62128581705790),(1172,139103053611165),(1174,1540414696908734471),(1177,1040432130579177622),(1179,134702188298408),(1182,1139543212648243404),(1184,562985691509030944),(1185,188023401283666),(1194,139100906021032),(1201,136905572950073),(1205,127558852821209),(1206,136903761952921),(1207,136902151110809),(1210,1139539913106481325),(1211,1139544860908806325),(1212,1139547609687875765),(1219,1139539913106366621),(1221,1121523315305275561),(1226,8523238036351483216022),(1230,3099390813941367234566),(1239,128104850071694),(1244,109963042168966),(1245,1139547061341741273),(1252,1135043461982617793),(1254,132505111371949),(1256,1121523315305160857),(1257,707149264137044102),(1261,188024206589974),(1262,188024206590022),(1266,1139547609419415733),(1267,1139547609687883957),(1278,1058470169796796554),(1281,1058449279075868826),(1283,1085463729074946190),(1284,14564352146),(1288,9298240006267967209642),(1290,129207784259722),(1295,1040428282691272873),(1296,103366643761299),(1298,109963579162761),(1299,9150670557827942441133),(1304,130304208887976),(1306,1040432681274695830),(1312,1139544860371943580),(1314,129204025663563),(1318,11437499272096421175334),(1324,119311173255368),(1325,101167352037514),(1328,139101979648157),(1332,183625354706958),(1333,1085496717980590253),(1334,842272098110234792),(1342,11745247375),(1346,869293695874416782),(1347,824256600088977543),(1349,1085463729074913426),(1350,102816283992218),(1351,127008760971398),(1352,126456722677824),(1355,101716571013289),(1356,127004733890631),(1363,842269349196808334),(1364,12886392895),(1365,12886327359),(1367,9335169526511208620205),(1368,1139539913509134509),(1369,1139539913509036205),(1370,9298280541963685331113),(1371,102265051127866),(1374,8486335539904828006570),(1376,851283145991192733),(1378,12885418031),(1381,101716906614955),(1385,130303873360038),(1387,102814606057614),(1389,9150508399648887193748),(1390,6936750477172697890954),(1392,1053944579802652841),(1394,1121528814205984944),(1397,1139544862318485692),(1398,190222693007386),(1401,1121523315976298665),(1402,139104060145757),(1405,846779546430816403),(1409,891813343278465159),(1415,128653061865561),(1417,127555698098265),(1423,7969822201690302128264),(1424,14564303000),(1426,8744810635517526139046),(1430,9298240006267967250602),(1437,824254950418882710),(1438,846779546028318867),(1448,70729023428980979902038154),(1449,70729023428980979902242951),(1459,1067480117562171565),(1461,96217603448967),(1462,13208337187768711438383),(1465,1058470169058599051),(1466,127008760971407),(1468,1121530463808970936),(1471,86321931640974),(1476,14027382918),(1478,9335137998015349260457),(1483,190221015015453),(1487,9335137971074227364009),(1494,10335993871),(1503,129206173704365),(1504,139104060121269),(1511,96768768688274),(1515,9298023752660876247072),(1517,9298023808193999020188),(1523,75264229273503114548084790),(1524,76171514199739022441808041),(1525,14564352155),(1527,1121528813870096557),(1530,2031705),(1535,102816485367922),(1538,864786796167815192),(1540,1139547609419391129),(1554,2064477),(1563,1121528813870317752),(1576,9335174025712856965277),(1577,127008761127081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e74018c0310159 0x3c139827b017a 0xec32e807501da 0x15ac526876a815b) (w 0x24c006842b0a42 0x43418e83370992 0x10fc21e88bf12d6 0x2f0457584b902b2)) (q (w 0x42c12f8211042a 0x51400782430382 0x2d9c0c184d4817b 0x2f4318827f0216) (w 0x2f60078075028a 0x3b609280f10215 0x11dc26a418784d2 0x9fc6298a1f15c2))) (q (q (w 0x218405c419f830e 0x110c02e80f70012 0x5340a581af0082 0x1f4c13f82dd027e) (w 0x1d40cf8187001e 0x11dc2f540b9801e 0xe74179414b8356 0x13a423b88de829b)) (q (w 0x1fc07a80d1035a 0x52c093812b013e 0x424083800f0536 0x5cc07a81ac81a3) (w 0x3c003809f00fe 0x3d401f8b50800f 0x3c0d380f8807f 0x3c084803f179e)))) (q (q (q (w 0x11bc035865a8257 0xf407484670716 0x4ac07b81ad02e6 0xcec5928007007e) (w 0x84c1f2814d01a2 0x152410a82091782 0x2e4084825f0422 0x90c03a800f017a)) (q (w 0xbac1314007801a 0x114433a86fb0cfe 0x90c03a80ad000e 0x1e01d865d001a) (w 0x314c50f816902b1 0xfb420a403b828a 0xf942a487dc807f 0xeec233864880d7))) (q (q (w 0x49c22280190992 0x5a40ac806b0f1e 0x1d0406180d501e6 0x2b600780750fae) (w 0x2e63b482990f61 0x29b40d68bdb0aad 0x3cc07a80b90c4a 0x3c01d807501aa)) (q (w 0x119c2d340bd815a 0x25543ee82e708f6 0xec13f82a10e02 0x2f40078075015a) (w 0x2b4007803b1582 0x1d6a068c0bd0542 0xec15080d10bf2 0x29b405e80ad001e))))) (q (q (q (q (w 0x2b6007803b015a 0x984460802f0b4d 0x1ac20a83bb0df6 0x8543eb80c301aa) (w 0x17a41bb835280d7 0x19ec20c8b8d0bfe 0x5643378c050be2 0x90c0a28c530076)) (q (w 0x171c03d403b8cea 0x2fbc0ac86b902ca 0x2bd203dc5610c3a 0x1a042678b67054a) (w 0x17c403486590b6a 0x2f61be8285085e 0x7c165804711c1 0x19ec05e8683180a))) (q (q (w 0x9f4085828300f6 0x19d41c5806b0076 0x90c00380ad08a2 0x2cf4305400780ea) (w 0x101c60286710466 0x2984426403b8212 0xf94336845d12ea 0x17cc34086fb1626)) (q (w 0x10bc03480e3099e 0x11e33d837d050a 0xee34182cb0075 0xb2434087dd0439) (w 0x16e2035c2a50596 0x1bec33f806b05ea 0x1c01d804700f6 0xee03a867508a2)))) (q (q (q (w 0x179c1dd8c370df5 0x1a0c34080690cf6 0x27944774047885e 0x1ae1dd8b1300d3) (w 0x38a034c0690a55 0xccc33d811d180a 0x42c1e8896b0b16 0x22c28084ff0a3e)) (q (w 0x22e228806b00d2 0x1ae42978a210251 0xc5c45f815908ee 0x19b2056c4d50226) (w 0xa7c35880c3007e 0x2b610780ac807f 0x2cc249840702c5 0x26542dd86790ce2))) (q (q (w 0x14cc04985f50692 0x2f61c5851d03ce 0x111c22d84090cf5 0xf9429f8363015a) (w 0xfc1128483017a 0xec1c5808b0df6 0x1d42288675008e 0xfca01fc007050a)) (q (w 0x265437c89010166 0x24c03285ed0646 0x10540f3853302ae 0x114437d867f0846) (w 0x15ca045c3ed0716 0x149c4b585e909be 0x1ac034845f03ce 0x19b408583ed0116)))))) (q (q (q (q (q (w 0x11c01f82cd058e 0x114433a838b0076 0xee142800700ea 0x79c2f48aa90831) (w 0x10644bc8226807f 0x277418e85070216 0x1722023c3e50ebe 0xddc295896d037a)) (q (w 0x764335897911de 0xf941f580470bd2 0x3c3178075007e 0x38c2f386e6808f) (w 0x57403d8151044e 0x3c3178075008e 0x56419782b2808f 0x1ec61b84570902))) (q (q (w 0x89c280862480d3 0x744280835c80d7 0x133c2ea8c2507ca 0x1ac2e4838b09be) (w 0x11c1dd852913a2 0x3c034862f00ea 0x56402e86a6808f 0x27442838af310c2)) (q (w 0x56411c4069801e 0x374259406b8a8a 0x2fc04683ce80f7 0x5542228019016e) (w 0x3c0ac80a3024e 0xbcc0ee80868117 0x7a42bf807f0342 0x2406d809f010a)))) (q (q (q (w 0x11c03d808b151e 0x564007806b0c5e 0x42c0938a8a80ff 0x1c405b4085800a) (w 0x3d407b8a8d0ba6 0x5740e08a0703ba 0x18bc03f80850216 0x1c6203fc00f00d6)) (q (w 0x3d406d8009024e 0x9940b4810b0afe 0x18bc03d806b00fe 0xa040e7407f801e) (w 0x3c0b481ab0306 0x187c56d834e810f 0x1c4043811d0216 0x27c510857f0546))) (q (q (w 0x3c0b4800901b6 0x17240178558810f 0x18bc023807f0cd2 0x2b5c004402f801e) (w 0x2882023c00f00f6 0x69c53e846702f2 0x1d408e8127008e 0x29042b64047801e)) (q (w 0xa5c048808d0776 0x1f6405b80bf01aa 0x6c4034801901f2 0x11140118a8f035e) (w 0x5640238b750bd6 0xbc007862f00ea 0x280c0348ac08033 0x3d404384670c62))))) (q (q (q (q (w 0x1d438c81ab00ba 0x1ec00c8169005e 0x13da011c00f0c5e 0x149c295832f12aa) (w 0x49c00480871442 0x27f4011811d0872 0x1ec03a801902d2 0x80a00cc00f0c5e)) (q (w 0x2b72011c46701aa 0x119c06a8089058a 0x1ac011815d0216 0x18bc03d802f0032) (w 0x1c03a803b001e 0x8e31581368033 0x86c0ed82ab0d51 0x2e5c2f28571051e))) (q (q (w 0x24c0cb402f8192 0x1cac0eb8656808f 0x64003800f0c5e 0x26e2034c075015e) (w 0x20c05d80b70666 0x17407b81a514fa 0x11c07c407b801e 0x6c408681270eaa)) (q (w 0x1cac0ed806900f6 0x1d4003800f0c5e 0x18bc32d80af0032 0x19740578007001e) (w 0x22023c0af0032 0x6432e40698c0e 0xa43ec407b815e 0xa605d80bf0112)))) (q (q (q (w 0x18b44ee8a990999 0x76c14785710bb2 0x1fe1c583bb0cb6 0x1bc06f802900d1) (w 0x30c022807f0176 0x64003862f01f2 0x68c0d08153015e 0x28c0344029801e)) (q (w 0x68403d8029013e 0xb2014c00f008e 0x2c7c07480eb0806 0xf40af810b0112) (w 0x27c05780070012 0x6bc08e80a301e6 0xb6007802901ee 0x196c4ed81db114d))) (q (q (w 0x76c0cb403d8776 0xe2c395802f0d0a 0x1cac01e802d02a6 0x18bc00c809300ea) (w 0x1a408680af000e 0xb6007809f0146 0x1e1c43a8c090d85 0x1aec31b83490776)) (q (w 0xb4004888302d6 0x24c04f80a300d2 0x1c007862f0e56 0x2bc00c838b00ea) (w 0x2fc00a85a0805b 0x1c007852b0052 0xb45fa8015815e 0x49c01481ae805f))))))) (q (q (q (q (q (q (w 0x116007803d80ba 0x20c023c4670a9d 0xbc05d88cb0012 0x3c317872b0052) (w 0x2bc00c8075000e 0x110a017c02d008a 0x20c0d380b70b42 0xfa022c00f16fe)) (q (w 0x11a01fc647156e 0x18bc01783bb0e56 0x1d40578019000e 0x1140044047801e) (w 0x218401480471196 0x1c007802f005a 0xb6007803d015e 0xbe02e81270361))) (q (q (w 0x3c01680290359 0x10cc02d89d2807b 0xd02022c00f01ee 0xc6a023c72b06ae) (w 0x1f1c034c3cf06c2 0xeec1d2803f008e 0xf04023403f8716 0x7742e480630cba)) (q (w 0x119c01f8015017e 0xa450f8433008a 0xb4017803d01ee 0x1c00c862f0716) (w 0x1e03a80af001e 0x11c15c83ed0b4d 0xe0200ac38b0e56 0x563958015056e)))) (q (q (q (w 0x13ac1c583570cad 0xd542d883f48033 0x1bec22b887d0d3a 0xa400c865c8053) (w 0x195a00ac4eb002a 0x13ac32d80970846 0x1d400a803b0786 0xc41fa4015800e)) (q (w 0x115c43e826106aa 0x21ea00cc98b186e 0x49431180410412 0xa428980ec8053) (w 0x34562865d0cb2 0x153a00ac075002a 0x1d4003883509d6 0x17fc2464015802a))) (q (q (w 0xddc2e483e502e2 0x106425583f70bd2 0x12aa016cac509d6 0x116424f40318b92) (w 0xf940b884c105b2 0x12ac1fb85e906ee 0xc400c802d0832 0x6641a84eb158a)) (q (w 0x1964014c02901d9 0x19640358028805b 0x157c1c584688077 0x196409280410bd6) (w 0x17240ec85e90f9e 0x1d400384eb0076 0xec4c5802c8077 0x1d400388350032))))) (q (q (q (q (w 0x5645ba4015802a 0x660d581af02d2 0x4742a584570061 0x1c2758019005b) (w 0x6603a80151552 0x762016c4eb0059 0x172432e865b0046 0x2dd423b841d15ca)) (q (w 0x1040d581af02e6 0x64275802d01e2 0x1d400a8aa9000e 0x14741f282928033) (w 0xe2c2f380970cd6 0x1954334865b0cbe 0x13ac41a80190166 0x1d400a8aa9000e))) (q (q (w 0x19a41e2865e8033 0xf94612887d0caa 0x12ac1fb83770b92 0x643c9883509d6) (w 0x5603a8007002a 0x661bb887d0b91 0x196c32a80970b01 0xf4c00c807509d6)) (q (w 0x1a200cc007002a 0x8e3e3887d06aa 0xa6311826b0051 0x8c0148aab0061) (w 0xeec03a84eb0032 0x56003801507a6 0x24c4ee836d04b9 0x109c25586370bae)))) (q (q (q (w 0x66275861301f6 0x175c32a88ff0cb5 0x20d400c838b01f6 0x540d98075000e) (w 0x8e00388348033 0x5ea014c4eb01c5 0x145c2dd8a350486 0x7642c085f50126)) (q (w 0x1724014867b0d92 0x6cc03a800709d6 0x8c00c8659002a 0x140412585b88053) (w 0x2cc5bc865b0216 0x13ac32f855b0486 0x4943088a5a805b 0xec121855a8077))) (q (q (w 0x1c275802d0c26 0x71401181b300ea 0x6432c80290382 0x132c2a04019802a) (w 0x2d9c0c18bbf0086 0x8243ec810b0f62 0x296c0a2855f0ed2 0x5400f81251092)) (q (w 0x1d400c8ac50cb2 0x1d400c84070cb6 0x16bc2f88516802b 0xc0200cc4010876) (w 0x17bc21a401f849a 0x1ed431c86ce8047 0xb6277882e8053 0xee12683c10489)))))) (q (q (q (q (q (w 0xa601487b50d6d 0x4ba01ec6170d81 0x1cc3d68ab50cfa 0x10614a8428807f) (w 0x234c1b4809b076d 0x103c1bd853507c2 0x10e21a85e30bae 0x7a022c2bd06e5)) (q (w 0x1804215401f855a 0x2ac41ac810a808f 0x43c0ff816909ea 0x1ae0e281ae80c7) (w 0x2bea037c497090d 0x137c4b14075858a 0x1ee2ea84010c6e 0x140a035c11d00d5))) (q (q (w 0x139409c407f8fe2 0xe8a043c2b104ae 0xafc18d408b820a 0x82c29484611412) (w 0x23605882110c06 0x309418489250dcd 0x1cc48a82a50776 0x524096852709be)) (q (w 0x134c188830d09ae 0x13ac048c277120a 0x3c53e81ae8147 0x52406080bf00da) (w 0x4141c8852b029e 0x96a036c0a304f6 0x2b60078a7d01ee 0x1e2c004816b0a11)))) (q (q (q (w 0x6bc40a8b7f0236 0x3a2059c105020e 0x41c16f818906ca 0x1e4407240bd820a) (w 0x16840a0812d017a 0x17407a80ad0106 0xc6c2e280b314fa 0x135c1e6827b08ce)) (q (w 0x28c03683cb001e 0x32605283c88183 0x17f419380270011 0x2dfc06480e50a36) (w 0x52423380ad025a 0x135c060813d028e 0x9ec03683cd001e 0xeec255406d8146))) (q (q (w 0x28e2e4852b044e 0x7140e181490192 0x2b6007827b00da 0x17407a81810011) (w 0x32613380c182d2 0x6bc0a780f7017d 0x9ec08283910a56 0x89c5f4803081a3)) (q (w 0x13c413d806d020a 0x3c05680d10776 0x8608c8020815b 0x2dc29e808305b9) (w 0x9c07b84990012 0xc9c4b684f10192 0x53c0a48143135e 0x13b410c812d079a))))) (q (q (q (q (w 0x41c28d85fd015a 0x9ec0078021020a 0x5240208514804f 0x86409683cb090e) (w 0xc2020c27b09da 0xeec55a822700da 0x9ec01084f101a2 0xc600780270082)) (q (w 0x7140e181490145 0x8401380410062 0x86007827b00da 0x9e04e82910259) (w 0xe8442683830b25 0x13b4590833307a2 0x84013813f0432 0xc624b8562804f))) (q (q (w 0x13b401880270851 0x16d400c86a8804f 0x2a5c32c87930033 0x244036824304d6) (w 0x11dc0108b21127a 0xa94018802710be 0x81c0e883a109f6 0x1aa2020c4ed0736)) (q (w 0x2f9a04ec6c516da 0x2742ba867b0496 0x41c00c842b0c02 0x665628447020a) (w 0x24c0c685850da5 0x2b1400c823f006e 0x95422381ab0cb2 0xa940e88041025a)))) (q (q (q (w 0x13ec103848308ee 0x1b41d0839b10be 0xc420e83bb0122 0x9c49e85ad0a32) (w 0x6627680211642 0x144435785170459 0x10621585f10ad6 0x8ac1c281d1040d)) (q (w 0x2763af859d076a 0x2742f4847d03b1 0x2b1402085af0d52 0x16cc180865e8083) (w 0x1cac29e82a50832 0x196454b805108ee 0x4b4121826b0082 0x16b400c83d1067e))) (q (q (w 0x2c840188027127a 0x1b427682190776 0x19ac00cc0910042 0x10609185e6804f) (w 0x14603680270776 0xad40dc8941056d 0x19ac32c80370082 0xe440a484d10b8a)) (q (w 0x41413584ad0a56 0x14400c802100da 0x10639f82fe806f 0xc2443182890c85) (w 0x56c33a867b07ee 0xfac43284df0262 0xd4c2418040813b 0x27423183770672)))))))) (q (q (q (q (q (q (q (w 0x21941ad84df07d6 0x640288037044e 0x9c03680210122 0x6641af810a8033) (w 0xfb41fb40218056 0x1b9400f86bc804f 0x7e37386c90d5e 0x127201bc0270a6d)) (q (w 0xe7c214833f1072 0x16ac09684fd0e6e 0x2472020c21907fa 0x8dc55540518ad2) (w 0x1b40d4857a80db 0x2762af8091898a 0x244051c0ab0f1d 0x9404e4091898a))) (q (q (w 0x9603684c50122 0x2048c0a30989 0xa341ba84c7006a 0x341a4841f05de) (w 0xe2c1908237080e 0x943808b0e8003 0x183c3148000801b 0x16642f085df0b96)) (q (w 0x289458140018692 0xfbc43b832b064e 0x3404a879f0ec6 0x30c00086790d1a) (w 0xc94005832101aa 0x374217839313fa 0x60128701098a 0xbf42e885dd0605)))) (q (q (q (w 0x27f4061838b0002 0x131406e842f0726 0x40f885828003 0x2b1432c84c50122) (w 0x2e43304001846e 0xc9426280ab00ba 0x1852000c00100da 0x9426280030fae)) (q (w 0x2a426240038002 0x13140b380030012 0x6a41c7400b80da 0x4262800b0546) (w 0x1862005c06d0006 0x2c11a82310006 0x1b400084c5004a 0x12c4067400183de))) (q (q (w 0x1b5c1f184bb00f6 0x172c19183b10d56 0x11b422085910bba 0x11bc1a4840b085a) (w 0x41c583bf0782 0x2e00a86608007 0x26c2ee85cb02dd 0x8c216846d0132)) (q (w 0xef41df800b0642 0x2e32d80010716 0x112c008899d022d 0x10942188437026a) (w 0xc4c2c685fb0c12 0xd1c1a483210b86 0x177430085cb0222 0x10b4215846d0046))))) (q (q (q (q (w 0xc841de83bf0782 0x36005818f0002 0x6c42e480550089 0x42c1d587d90382) (w 0x434292852b042a 0x10742188437088e 0x2852008c321085e 0x44252844f030a)) (q (w 0x4600c842f0bfa 0xba4011c3770945 0x4bc3f7805514d2 0x57c3ec84f3000a) (w 0x83c2ed832102ba 0x10a4062844f126e 0xbdc3704005885e 0x743f585c90882))) (q (q (w 0x314072820f000a 0x44214816d089e 0x1804190842f0032 0x423685cb0856) (w 0x26bc0f2810a800b 0x83c02a87eb0982 0x3141ba86f306ee 0x10a41a48591089e)) (q (w 0x4190842f0dbe 0x33409984788023 0x8ac11782010552 0x7440a9828b05f6) (w 0x842278a150f0e 0x10ac2b5842d0b52 0x6542ad40218002 0x1bc41ba85470276)))) (q (q (q (w 0x10dc08a88770772 0x17f4010841d0862 0x1435986cd0022 0x106430085cb0bd2) (w 0xe341d7842b08da 0x10bc190800d070a 0xef41df83c10776 0xcb2002c0010016)) (q (w 0x1722006c2c1016a 0xeec1b78377090a 0x1b6a008c3ad0032 0x861bb837d090a) (w 0x962b78c510985 0x133c2f980e50d1a 0x41a483d70042 0x172c00c83bb0022))) (q (q (w 0x11b201ac00108da 0x1b0a022c0010b96 0x42c553855d0196 0xe2402a8033019e) (w 0x30c26183530976 0xf94206840b0646 0x11bc43a811107c6 0x641df83bb0692)) (q (w 0x10642f4842d0bba 0x130c026406d8002 0x94072404d87ca 0x17cc346804d060e) (w 0x10642f4806d0042 0x641dd8035008a 0x4403640218002 0x8436380450692)))))) (q (q (q (q (q (w 0x128a008c00b17ea 0x1bc41bb86d30382 0xe141d685db0882 0x1141a4810b00da) (w 0x19dc36884290712 0x141e183bb0022 0x40058bf50032 0xd9c18c810a8023)) (q (w 0x64287810f00ae 0x2fd400886610043 0x88a002c00b000a 0x2e00081b906fa) (w 0x115c1248047094d 0x1bec223800b056a 0x2e00083c30ce2 0x17a41cc85470625))) (q (q (w 0x19c0ea84190ab6 0x152c26f82430032 0x19c400585250a56 0xf0c1de869b0cea) (w 0x196400786fb077e 0x1600083bb000a 0x3ba005c8450ac5 0x34c409804b0922)) (q (w 0x3c0af804f00b6 0x9600084348023 0x12aa01ac001084d 0x1ff425940478002) (w 0x1a5c2c4404b93fa 0xcc066803900c2 0x33c36c868b0aba 0x11bc1f2887507da)))) (q (q (q (w 0x24b42f185990716 0x277418f83490b9a 0x436884350bae 0xcc1d881108067) (w 0x16642e6838b00ca 0x1b441a484350bc6 0x2eb425d40338002 0xc124840b014a)) (q (w 0x1664061803313b6 0x11bc2e685d70bc6 0x1b441a4838b086a 0x1440fc40038002) (w 0xe609285228067 0xc02026c00102f5 0x41fb404f8002 0x186000840080a3))) (q (q (w 0x106a032c0010831 0x421540678002 0x1ee000842c80db 0x1252048c00108dd) (w 0x425a40958002 0x27600084f88133 0x912051c00101f9 0x413140a98002)) (q (w 0x2b60008bd68157 0x154a05cc001048d 0x42c840c38002 0x32600080e6818b) (w 0xf7a065c0010a9d 0x42da40cf8002 0x34e000853681a3 0x17ca06ec0010b81))))) (q (q (q (q (w 0x422040df8002 0x39e000864a81c7 0xdfa01dc0010075 0x401640eb8002) (w 0x3b60008304805b 0x87a077c00104a5 0x426d40f18002 0x10e000804281f7)) (q (w 0x9a07ec00103f5 0x400f40278002 0x60008036803f 0x10a407280310015) (w 0x19c06380608017 0xde08384488063 0xfe2010c0150041 0x2d41ee406196a6))) (q (q (w 0xd42ca82f8818f 0x11602283d88223 0x1014130807d1411 0x43c161407d8912) (w 0x20c2b3831a8227 0x5ac1764115813e 0x71440a81af16fe 0x5f40c182a0822f)) (q (w 0x1d6c165883c8233 0x1cc39b85430a7a 0xc6208dc12515a6 0xf9405541239566) (w 0x4a6132810a8157 0x1962095cc250685 0x7240df8b2d0222 0x1cc18786450366)))) (q (q (q (w 0x6bc56581b08223 0x4a62a28128825b 0x4c60b484550b79 0x1340278177010d) (w 0x2a4436b82590152 0x175c4ee8095063e 0x19431a85b3004a 0xe2c23a404d802a)) (q (w 0x20d400a804d00e6 0x2a42026c0250bae 0x20d400a89dd0202 0x196c04b89da809f) (w 0x20d4026804f00e6 0x196a026c0250bae 0x2ac028404f81f6 0x344298866a810f))) (q (q (w 0x964043805100ce 0x13ac33488350c26 0x43c019408780e6 0x9409080308067) (w 0x13441a866904a2 0x13616485028063 0x25c018407f80fe 0xc632a80870cb6)) (q (w 0x10a40708beb0261 0x21e5ff84d9095e 0x20d404ac0950cc1 0x20d407e40a9802a) (w 0xff41f280508157 0x42c0558031106a 0xc400c807d01a3 0x14ec04640fb8152))))))) (q (q (q (q (q (q (w 0x3aa046c9e70162 0x25dc046847d01de 0x14402383e508ca 0x3f401880b1106a) (w 0x34405480fb106a 0x13ac05480310032 0x2a62e48046811b 0x2ac01888350f5a)) (q (w 0x6fc04540ab811a 0x1cc41a804e8117 0x674170404f811a 0xc32068c01908ae) (w 0x15f2075c2710416 0x3be087802107d2 0x39416a82af061d 0x42c0f080ef01f7))) (q (q (w 0xed418e838501d6 0x20d4036875d076e 0x1cc00c865b012e 0x234055804f01a2) (w 0xcfc52c40978062 0x15e40ce80eb1642 0x346027808d0062 0x12fc3a283770685)) (q (w 0xc3c3ee818b004a 0x20d43d681c905c6 0x13c00c80d10216 0x22a075c08d0062) (w 0x864127408b80e6 0x1242e4835081df 0x12632c80730366 0xc3c16987dd0145)))) (q (q (q (w 0x20d404580ef0092 0x3440858097011a 0x3ac02780310032 0x23405580eb01f6) (w 0xc400c80d10216 0x1882018c655009e 0x24a432840498932 0x1d606b8074809f)) (q (w 0x1552046c26d011d 0xc4007804b014a 0x2cec0e78b728097 0x2840048031014a) (w 0xc40528b3b0216 0x541c98123014e 0x1a52047c031001e 0x7043264097838a))) (q (q (w 0x1b7c1a488dc8147 0x3e2055c3c107f6 0x42c0508a7d089a 0xe4c04780a714d6) (w 0x3c0528b3b002a 0x664025408f8062 0xe4c018800f011e 0x744146404b802a)) (q (w 0x29404c810d0482 0x198c00a80030062 0x12c00a80030642 0x252001c07b0c4e) (w 0xe0018015000a 0x1841fc803f0951 0x42431f82d10aca 0x3c0e38073020e))))) (q (q (q (q (w 0x9e418540158062 0x42c518817f0f7e 0x3c0e380730aca 0x3b4219403f8062) (w 0xc3415282170cba 0x78c097865b04de 0xc13a8073000e 0x442025c031001e)) (q (w 0x42c2bb81bf0916 0x12c542805501e2 0x1cc05781e3025e 0xe4c007800304ea) (w 0x9d402f8031000e 0x1e018800f0006 0x1c0188081001d 0x16411d40038006))) (q (q (w 0xc018812504be 0x9cc0588b78800f 0xc2025c0030062 0x18ec00d405986e2) (w 0xc23282d9016a 0x10e431883f880c3 0x194a047c06f0a4e 0xff4530892912da)) (q (w 0x18ea04ac0030062 0xc2a68331016a 0x28443f086ca8133 0x41c001810f0b2e) (w 0x264018826f0212 0x1efc23b85968133 0x71c31f80150aca 0x1cc018800f0006)))) (q (q (q (w 0x17c0184015820e 0xe4545810a80bf 0xc092800700b2 0xce00180328143) (w 0x284053c0050195 0x2be2338031001e 0x1441f284651849 0x10ca068c0050006)) (q (w 0x24c20b81ed0226 0xe141d983b5063a 0xc400683950066 0x3608380a10006) (w 0xce241841d0821 0x119416c83790b56 0x1972049c003016a 0x24b4066c5bf019a))) (q (q (w 0x2445768103023e 0x198c3348c250692 0x34331809301af 0x17342eb85e30c1a) (w 0x194012807b0bd2 0x22400780a1000a 0x8e2006c0af0062 0x10ca01bc1c5006e)) (q (w 0x66c004809f0106 0xdc085827f010a 0x284057800d0252 0x1a3a006c031001e) (w 0x9c06786890076 0x16ac29f40278cb6 0xde0018597016a 0x6d41c383150651)))))) (q (q (q (q (q (w 0xc0878395006e 0xda044c0070212 0x1f7433186210066 0x183400280b907ca) (w 0xec00f403380f6 0x16ec32d80ad019e 0x17a406b401f806a 0x178c2eb85cd00ca)) (q (w 0xcc0308035804a 0x3c00380050112 0x4b2003c00d0062 0x494317803914fa) (w 0x17da019c0030062 0xc1b58395023a 0x1a4c11082568073 0x6dc23580df09be))) (q (q (w 0x9c1f2840f0fba 0x19431a80050172 0x3c00680070066 0x4400440278062) (w 0x110c08e81270216 0xf9c5bf83d5088e 0x40c18e831f00aa 0x38c25d83430a5a)) (q (w 0x1433180350cd2 0x173403286350bd2 0xe401385c9004a 0xc018800f0066) (w 0x77a003c00d000e 0x360018031014a 0x2baa013c467014e 0x342019c0b505b2)))) (q (q (q (w 0x3340214035801a 0x37408f89430136 0x19ac61285390206 0x942eb85e90cc2) (w 0x196c01dc66900ca 0x340028007006a 0xc0138033006b 0x1423380ca8067)) (q (w 0xdc01a80268087 0xce00380330852 0x1419d84670191 0x42c16e8059038a) (w 0xcc018800f04ca 0x2b4c0f98452806b 0x66c5578a27096e 0x18600180590216))) (q (q (w 0x25c1bb846701cd 0xc40078aaf0216 0x1ee0198007006a 0xd3432383a9091d) (w 0x1ec3ee802900a2 0x184002819309be 0x19401286410bc6 0x3c00180350852)) (q (w 0xd601980070062 0x2ec0a089bb07f1 0x3dc0048083016e 0x2e7c059805d00b6) (w 0x2abc0858059038a 0x166018800f0006 0x20c07480bd00a5 0x17402d80f50012))))) (q (q (q (q (w 0x994085811705be 0xe9c0c440538062 0x14340fb807900e2 0x10a40308193096e) (w 0xcc01a805900a6 0x1c018800f0006 0x11dc318801c8067 0xb6401b853d0036)) (q (w 0x340838003016a 0x196c01d801e8037 0xc400780270036 0x340028033000e) (w 0x1b340fe8692801b 0x6e3c383c107f6 0x137c06980ff0001 0x2e41f281b708d6))) (q (q (w 0x3400380330036 0x1f7400d80b88003 0x11fa000c0330002 0x2ac1a281610936) (w 0xf041fd86d711ba 0xcc0038031001e 0x132c34c85a28037 0x58424d898708fe)) (q (w 0x1b7c1be80c4803f 0x22013c6e50dae 0x90c01ac71b08e2 0x121c26f802700ce) (w 0x6c00f84290022 0x2cec08582db07fe 0xc40078003014a 0x942e68001001a)))) (q (q (q (w 0xd2a000c0070066 0x172433089430642 0x175c2e680650bd2 0x7e002801b804a) (w 0x601980070002 0x81446e81611489 0x1b342cd86d7004e 0x1e1c1e083fb0b1e)) (q (w 0x942e68031001e 0x6c00380330002 0x3c0528b3b0216 0xc40068033000e) (w 0x60198007003e 0x82c33183850121 0x18cc18687dd0132 0x17c001826f0026))) (q (q (w 0xc4007800104ea 0x10e44e48486800f 0xc4e681d306aa 0xc3c0bf81ab0ece) (w 0x36018800f037e 0x34022802d0cc9 0x1f741878055054a 0x1d9c0df833d0cc6)) (q (w 0x1cc003810b0072 0x4007827500be 0x178c01e40078062 0x82c01280c3070a) (w 0x4c18685c90fba 0x17c001826f002a 0xc4007800104ea 0x30c013400d800e))))))))) (q (q (q (q (q (w 0x17243b3808b0fba 0x1c006803f0216 0x3c000827500be 0x12c04740018062) (w 0xe24058827300ae 0xc400780030212 0x72c33540078002 0x137c23387dd0052)) (q (w 0x25b41aa88c1022a 0x2417283610942 0x7042d284bd000a 0x2840cd80850ac2) (w 0x42c018800f08ae 0xc0008019000e 0x4e00280b8801b 0xf9404a84e90236))) (q (q (w 0xc4007821907fa 0x400c80070216 0x18ba003c00d0006 0x394054401584da) (w 0x840028003000e 0x4018800f002a 0x119c0284007801a 0x10a4027804907ca)) (q (w 0xdc00283cd12da 0x1c018807d0712 0x6a006c0030002 0x9b455e80050382) (w 0x3408587370082 0x64018800f0432 0x3600380030002 0x1b4300891b0cc1)))) (q (q (q (w 0x149c0378447083a 0xe2400380b104e6 0x5601880030002 0xc018826d0069) (w 0x11c1ad80228037 0x39400d80050326 0x66c13281c10852 0x340038031001e)) (q (w 0x400c80150216 0x6cc04e40238006 0xe5c0d6800b0322 0x193c02d815f02ea) (w 0x9b4052801b047a 0x540858031001e 0x8c00180010032 0x4c0068029000e))) (q (q (w 0x2e011800d0fba 0x5d409180110035 0x9b4052823d0c9e 0x540858031001e) (w 0x8c00180010032 0x1c011801f0016 0x85c46d8432800f 0x6fc08583890416)) (q (w 0x17c4b781e3061a 0x400c800704f2 0x6018800f0006 0xb1c05a85870575) (w 0x408380c90006 0xc400780a1000a 0xe94034400788ce 0x3dc05f80b70f8e))))) (q (q (q (q (w 0x5740e08a0703ba 0x413f810b010a 0x2e018800f0142 0x1e9c2ff805d1711) (w 0x2e005806b038a 0x1e018800f000e 0x14006c7dd0171 0x2406d81808023)) (q (w 0xc085815d005e 0x29449940138466 0x172407340158062 0x1fa003c00708ce) (w 0x3a00dc003020e 0xa6a005c0310016 0xc35882cd02ea 0x1942f4812a803f))) (q (q (w 0x17ac0028063003e 0x41408e80150b92 0x35400d800b0026 0xc40078003000e) (w 0x86421040078002 0x142005c0030032 0x12c06387dd03d6 0x404680210006)) (q (w 0x32009c031001e 0x4c085800b08f6 0x2340018019000a 0xc4000800f000e) (w 0x1d45048388800b 0x36001803109b2 0x42c16480d50a05 0x1c00c8005001a)))) (q (q (q (w 0x4018800f0006 0x1dc1e38428800b 0xbc414e40078006 0x5a407a80f30362) (w 0xac5ff842901c2 0x1542006c0030062 0xc40f88a870f1a 0x5c3f340138006)) (q (w 0x3d407987270362 0x9fc00e811901b6 0xc4085815d0026 0x1a9a006c00d0466) (w 0x5600184290182 0x1400680070085 0x1e018800f0002 0x4c00580a30021))) (q (q (w 0x21c085815d0466 0x3c00180070032 0x1e00280010062 0xac5ff82c50c79) (w 0x36425b400b8006 0x134085400d83ea 0x2dac01840118006 0x4c00680088027)) (q (w 0x8cc0088019002a 0x14003800b01aa 0x4018800f0006 0xc400780010102) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  intro h8 h55 h59 h61 h72 h79 h80 h95 h111 h123 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u39 := (R (R (R Z3906 u8 8) u72 72) u103 103)
  have u43 := (R (R (R Z3907 u8 8) u72 72) u107 107)
  have u45 := (R (R (R Z3908 u8 8) u72 72) u109 109)
  have u48 := (R (R (R Z3909 u8 8) u72 72) u112 112)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1299 18),Z2375,Z3787⟩,⟨(R Z483 u2 2),Z1444,(R (R Z2752 u119 119) u125 125),Z3939⟩,⟨(R u48 Z796 48),Z1629,Z3004,(R u48 Z796 48)⟩,⟨(R u82 Z1109 82),(R u48 Z2028 48),Z3488,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1349,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3830⟩,⟨Z541,(R (R Z1497 u95 95) u125 125),Z2794,Z4031⟩,⟨Z952,(R u43 (R u39 Z1763 39) 43),Z3112,Z952⟩,⟨Z1156,(R u98 Z2154 98),Z3575,Z1156⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1393 u95 95) u123 123),(R Z2643 u119 119),Z3873⟩,⟨(R Z617 u80 80),Z1529,(R (R Z2910 u119 119) u128 128),Z4063⟩,⟨(R u82 Z999 82),(R u98 Z1840 98),(R (R Z3227 u125 125) u128 128),(R u82 Z999 82)⟩,⟨Z1212,(R u48 (R u43 Z2229 43) 48),Z3639,Z1212⟩⟩,⟨⟨Z406,Z1424,Z2690,(R (R Z3912 u8 8) u72 72)⟩,⟨Z694,Z1549,Z2966,Z4161⟩,⟨Z1053,(R u98 Z1943 98),Z3321,Z1053⟩,⟨(R Z1260 u17 17),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3738,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1316 82),(R (R Z2379 u109 109) u112 112),Z3799⟩,⟨Z497,Z1455,Z2767,Z3946⟩,⟨(R u82 Z910 82),Z1643,(R Z3015 u114 114),(R u82 Z910 82)⟩,⟨(R u82 Z1119 82),(R u45 Z2070 45),Z3495,(R u82 Z1119 82)⟩⟩,⟨⟨Z175,(R Z1363 u59 59),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3837⟩,⟨(R u79 Z550 79),Z1502,(R Z2804 u114 114),Z4035⟩,⟨Z963,(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R Z3120 u123 123) u128 128),Z963⟩,⟨(R Z1176 u95 95),(R u98 Z2161 98),Z3591,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z239 65),Z1399,Z2652,Z3881⟩,⟨(R u45 Z628 45),Z1534,(R (R Z2934 u59 59) u61 61),Z4075⟩,⟨(R u82 Z1009 82),(R u45 (R u39 Z1866 39) 45),(R u63 Z3265 63),(R u82 Z1009 82)⟩,⟨Z1223,(R u48 Z2242 48),Z3683,Z1223⟩⟩,⟨⟨(R u1 Z423 1),Z1428,(R Z2697 u114 114),(R (R Z3916 u8 8) u72 72)⟩,⟨(R Z718 u80 80),(R u63 Z1557 63),Z2972,Z4165⟩,⟨Z1064,(R u39 Z1959 39),Z3328,Z1064⟩,⟨Z1267,(R u48 (R u45 Z2331 45) 48),Z3758,Z1267⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1325 82),(R u48 Z2452 48),Z3808⟩,⟨(R Z510 u66 66),(R Z1473 u61 61),(R Z2779 u50 50),Z3958⟩,⟨Z934,(R (R (R Z1657 u80 80) u95 95) u128 128),Z3086,Z934⟩,⟨Z1130,Z2100,Z3540,Z1130⟩⟩,⟨⟨(R u1 Z199 1),Z1369,(R (R Z2615 u55 55) u59 59),Z3848⟩,⟨Z572,Z1507,(R Z2880 u55 55),Z4047⟩,⟨Z970,(R u98 Z1826 98),Z3196,Z970⟩,⟨(R (R Z1181 u95 95) u119 119),(R u43 Z2179 43),Z3613,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),Z1404,(R Z2670 u50 50),Z3885⟩,⟨(R u79 Z645 79),Z1539,Z2948,Z4153⟩,⟨Z1021,Z1905,(R u63 Z3269 63),Z1021⟩,⟨Z1235,(R (R Z2271 u107 107) u112 112),Z3718,Z1235⟩⟩,⟨⟨(R u65 Z440 65),Z1433,(R (R Z2724 u55 55) u61 61),Z3923⟩,⟨(R Z723 u80 80),(R u63 Z1568 63),(R Z2990 u50 50),(R Z723 u80 80)⟩,⟨(R Z1072 u81 81),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3339,(R Z1072 u81 81)⟩,⟨Z1274,(R u45 Z2337 45),Z3762,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1332 82),(R u48 (R Z2459 u47 47) 48),Z3823⟩,⟨(R u43 Z528 43),Z1490,Z2787,Z4018⟩,⟨Z948,(R u98 Z1739 98),(R Z3093 u59 59),Z948⟩,⟨(R Z1151 u55 55),(R u34 Z2132 34),Z3559,(R Z1151 u55 55)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1388 u95 95),Z2624,Z3861⟩,⟨(R Z613 u80 80),Z1516,Z2898,Z4059⟩,⟨(R u18 Z983 18),(R u98 Z1836 98),Z3221,(R u18 Z983 18)⟩,⟨Z1191,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3618,Z1191⟩⟩,⟨⟨(R u39 Z319 39),Z1413,Z2679,(R (R Z3900 u8 8) u72 72)⟩,⟨Z652,Z1545,(R (R Z2961 u123 123) u125 125),Z4157⟩,⟨Z1038,(R u98 Z1932 98),(R u63 Z3273 63),Z1038⟩,⟨Z1247,(R u45 Z2294 45),Z3724,Z1247⟩⟩,⟨⟨(R u65 Z449 65),Z1439,Z2745,Z3935⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1618,Z2997,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u18 Z1088 18),(R u48 (R u39 Z2013 39) 48),Z3422,(R u18 Z1088 18)⟩,⟨(R Z1285 u81 81),(R u48 Z2343 48),Z3769,(R Z1285 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1302 18),(R (R Z2376 u109 109) u112 112),Z3789⟩,⟨Z486,Z1446,Z2753,Z3943⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1630,Z3007,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1113 82),(R (R (R Z2059 u72 72) u103 103) u112 112),Z3489,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1353,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3831⟩,⟨(R u79 Z543 79),(R (R Z1499 u95 95) u125 125),Z2795,Z4032⟩,⟨Z960,(R u43 (R u39 Z1764 39) 43),Z3117,Z960⟩,⟨Z1158,(R u98 Z2157 98),Z3579,Z1158⟩⟩,⟨⟨(R u65 Z233 65),Z1394,(R (R Z2645 u119 119) u123 123),Z3874⟩,⟨Z618,Z1530,Z2912,Z4064⟩,⟨(R u82 Z1000 82),(R u98 Z1841 98),(R Z3229 u128 128),(R u82 Z1000 82)⟩,⟨Z1213,(R u48 (R u43 Z2230 43) 48),Z3641,Z1213⟩⟩,⟨⟨(R u1 Z415 1),Z1425,Z2691,(R (R Z3913 u8 8) u72 72)⟩,⟨Z695,Z1550,Z2968,Z4162⟩,⟨Z1057,(R u98 Z1948 98),Z3323,Z1057⟩,⟨Z1262,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3739,Z1262⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1319 82),(R u48 Z2446 48),Z3800⟩,⟨Z498,(R Z1469 u61 61),Z2768,Z3955⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1654 u95 95) u128 128),(R Z3016 u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1120 82),(R u45 (R u43 Z2076 43) 45),Z3496,(R u82 Z1120 82)⟩⟩,⟨⟨Z176,(R Z1364 u59 59),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3840⟩,⟨(R u79 Z555 79),Z1503,(R Z2805 u114 114),Z4044⟩,⟨(R Z964 u81 81),Z1799,(R (R Z3122 u123 123) u128 128),(R Z964 u81 81)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2163 98),Z3595,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z244,Z1400,Z2654,Z3882⟩,⟨(R u45 Z637 45),Z1535,(R (R Z2935 u59 59) u61 61),Z4076⟩,⟨(R u82 Z1010 82),(R u45 (R u39 Z1867 39) 45),(R u63 Z3266 63),(R u82 Z1010 82)⟩,⟨Z1226,Z2265,Z3684,Z1226⟩⟩,⟨⟨(R u1 Z424 1),Z1429,(R Z2699 u114 114),(R (R Z3917 u8 8) u72 72)⟩,⟨(R Z719 u80 80),(R u63 Z1560 63),Z2977,Z4166⟩,⟨Z1065,(R u39 Z1962 39),Z3333,Z1065⟩,⟨Z1268,(R u48 (R u45 Z2332 45) 48),Z3759,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1328 82),(R u48 Z2453 48),Z3813⟩,⟨Z512,Z1478,Z2781,Z3959⟩,⟨Z935,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3087,Z935⟩,⟨Z1132,(R (R (R Z2111 u97 97) u107 107) u109 109),Z3542,Z1132⟩⟩,⟨⟨(R u1 Z205 1),Z1370,(R (R Z2616 u55 55) u59 59),Z3854⟩,⟨Z581,Z1510,(R Z2881 u55 55),Z4048⟩,⟨(R u18 Z972 18),(R u98 Z1827 98),(R Z3198 u61 61),(R u18 Z972 18)⟩,⟨Z1182,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3614,Z1182⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1406,(R Z2671 u50 50),Z3886⟩,⟨(R u79 Z646 79),Z1540,Z2958,Z4154⟩,⟨Z1023,(R u34 Z1906 34),(R u63 (R u48 Z3270 48) 63),Z1023⟩,⟨Z1236,(R (R Z2272 u107 107) u112 112),Z3719,Z1236⟩⟩,⟨⟨(R u65 Z443 65),Z1436,(R (R Z2726 u55 55) u61 61),Z3924⟩,⟨(R u111 (R u79 Z763 79) 111),(R u63 Z1571 63),Z2992,(R u111 (R u79 Z763 79) 111)⟩,⟨(R Z1074 u81 81),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3341,(R Z1074 u81 81)⟩,⟨Z1277,(R u45 Z2339 45),Z3763,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1334 82),(R u48 (R Z2460 u47 47) 48),Z3826⟩,⟨(R u43 Z532 43),(R Z1494 u95 95),Z2788,Z4019⟩,⟨Z949,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3094 u59 59),Z949⟩,⟨(R Z1153 u55 55),(R u98 Z2145 98),Z3560,(R Z1153 u55 55)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1389 u95 95) u123 123),Z2630,Z3863⟩,⟨(R Z614 u80 80),Z1526,(R (R Z2906 u119 119) u128 128),Z4060⟩,⟨(R u18 Z985 18),(R u98 Z1837 98),(R (R Z3224 u125 125) u128 128),(R u18 Z985 18)⟩,⟨Z1197,Z2223,Z3619,Z1197⟩⟩,⟨⟨(R u79 Z340 79),Z1418,Z2680,(R (R Z3901 u8 8) u72 72)⟩,⟨(R u79 Z656 79),Z1546,(R Z2962 u123 123),Z4158⟩,⟨Z1039,(R u98 Z1936 98),(R u63 (R u48 Z3274 48) 63),Z1039⟩,⟨Z1248,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3733,Z1248⟩⟩,⟨⟨(R u65 Z450 65),Z1440,(R (R Z2747 u119 119) u125 125),Z3936⟩,⟨Z789,Z1620,Z2998,Z789⟩,⟨(R u18 Z1094 18),(R u48 (R u39 Z2016 39) 48),Z3445,(R u18 Z1094 18)⟩,⟨(R Z1286 u81 81),(R u48 Z2344 48),Z3773,(R Z1286 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1303 18),(R (R Z2377 u109 109) u112 112),Z3791⟩,⟨Z488,Z1447,Z2755,Z3944⟩,⟨(R u82 Z906 82),Z1631,Z3010,(R u82 Z906 82)⟩,⟨(R u82 Z1114 82),Z2064,Z3491,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1355,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3833⟩,⟨(R u79 Z544 79),Z1500,Z2799,Z4033⟩,⟨Z961,(R u39 Z1765 39),(R (R Z3118 u123 123) u128 128),Z961⟩,⟨Z1161,(R u98 Z2158 98),Z3586,Z1161⟩⟩,⟨⟨(R u65 Z237 65),Z1395,(R (R Z2646 u119 119) u123 123),Z3875⟩,⟨Z624,Z1532,Z2920,Z4073⟩,⟨(R u82 Z1007 82),Z1852,(R u63 Z3236 63),(R u82 Z1007 82)⟩,⟨Z1215,(R u43 Z2233 43),Z3672,Z1215⟩⟩,⟨⟨(R u1 Z417 1),Z1426,Z2693,(R (R Z3914 u8 8) u72 72)⟩,⟨Z703,Z1551,Z2969,Z4163⟩,⟨Z1058,(R u98 Z1949 98),Z3325,Z1058⟩,⟨Z1264,Z2329,Z3741,Z1264⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1322 82),(R u48 Z2448 48),Z3803⟩,⟨Z501,(R Z1470 u61 61),(R Z2775 u50 50),Z3956⟩,⟨Z917,(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z3017 u114 114),Z917⟩,⟨(R u82 Z1121 82),(R u45 (R u43 Z2077 43) 45),Z3506,(R u82 Z1121 82)⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R Z1366 u59 59),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3841⟩,⟨(R Z562 u107 107),Z1504,Z2859,Z4045⟩,⟨(R Z966 u81 81),(R u34 Z1802 34),Z3177,(R Z966 u81 81)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u43 Z2172 43),Z3596,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z268 u2 2) u8 8),Z1401,Z2655,Z3883⟩,⟨(R u45 Z638 45),Z1536,(R (R Z2938 u59 59) u61 61),Z4077⟩,⟨(R u82 Z1011 82),(R (R (R Z1899 u97 97) u103 103) u109 109),(R u63 (R u48 Z3267 48) 63),(R u82 Z1011 82)⟩,⟨(R Z1231 u72 72),Z2269,Z3686,(R Z1231 u72 72)⟩⟩,⟨⟨(R u65 Z434 65),Z1430,Z2700,Z3918⟩,⟨(R Z720 u80 80),(R u63 Z1562 63),Z2978,Z4167⟩,⟨Z1069,(R u39 Z1965 39),Z3335,Z1069⟩,⟨Z1271,(R u48 (R u45 Z2333 45) 48),Z3760,Z1271⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1329 82),(R u48 (R Z2456 u47 47) 48),Z3814⟩,⟨(R u43 Z516 43),Z1479,Z2782,Z3960⟩,⟨Z937,(R u98 Z1735 98),Z3091,Z937⟩,⟨Z1135,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3543,Z1135⟩⟩,⟨⟨(R u1 Z206 1),Z1375,(R (R Z2619 u55 55) u59 59),Z3858⟩,⟨Z584,Z1513,(R Z2883 u55 55),Z4049⟩,⟨(R u18 Z974 18),(R u98 Z1828 98),(R Z3200 u61 61),(R u18 Z974 18)⟩,⟨Z1184,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3616,Z1184⟩⟩,⟨⟨Z300,Z1407,(R Z2673 u50 50),(R (R Z3895 u8 8) u72 72)⟩,⟨(R u79 Z647 79),Z1541,(R (R Z2959 u123 123) u125 125),Z4155⟩,⟨Z1025,(R u34 Z1917 34),(R u63 Z3271 63),Z1025⟩,⟨Z1239,(R (R Z2274 u107 107) u112 112),Z3721,Z1239⟩⟩,⟨⟨(R u65 Z446 65),Z1437,Z2732,Z3925⟩,⟨(R u111 (R u79 Z765 79) 111),Z1606,Z2994,(R u111 (R u79 Z765 79) 111)⟩,⟨Z1076,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3375,Z1076⟩,⟨Z1280,(R u48 Z2341 48),Z3764,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1343,Z2488,Z3828⟩,⟨(R Z533 u15 15),(R (R Z1495 u95 95) u125 125),Z2789,Z4028⟩,⟨Z950,Z1746,(R Z3096 u59 59),Z950⟩,⟨(R Z1154 u55 55),(R u98 Z2148 98),Z3572,(R Z1154 u55 55)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1390 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z3866⟩,⟨Z615,Z1527,(R (R Z2907 u119 119) u128 128),Z4061⟩,⟨(R u82 Z997 82),(R u98 Z1838 98),(R (R Z3225 u125 125) u128 128),(R u82 Z997 82)⟩,⟨Z1200,(R u48 (R u43 Z2224 43) 48),Z3620,Z1200⟩⟩,⟨⟨(R u79 Z343 79),Z1421,Z2681,(R (R Z3902 u8 8) u72 72)⟩,⟨(R u79 Z658 79),Z1547,(R (R Z2964 u123 123) u125 125),Z4159⟩,⟨Z1051,(R u98 Z1937 98),Z3317,Z1051⟩,⟨(R Z1256 u17 17),(R (R u45 Z2298 45) u47 47),Z3735,(R Z1256 u17 17)⟩⟩,⟨⟨(R u65 Z452 65),Z1441,(R (R Z2748 u119 119) u125 125),Z3937⟩,⟨(R u48 Z790 48),Z1623,Z3001,(R u48 Z790 48)⟩,⟨(R u82 Z1103 82),(R u48 (R u39 Z2019 39) 48),Z3449,(R u82 Z1103 82)⟩,⟨(R u18 Z1290 18),(R u48 Z2345 48),Z3774,(R u18 Z1290 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1306 18),(R (R Z2378 u109 109) u112 112),Z3794⟩,⟨Z489,Z1452,Z2756,Z3945⟩,⟨(R u82 Z907 82),Z1632,(R Z3013 u114 114),(R u82 Z907 82)⟩,⟨(R u82 Z1115 82),(R u45 (R u43 Z2065 43) 45),Z3493,(R u82 Z1115 82)⟩⟩,⟨⟨Z139,Z1358,Z2525,Z3835⟩,⟨Z546,Z1501,(R Z2802 u114 114),Z4034⟩,⟨Z962,(R (R (R Z1793 u97 97) u103 103) u107 107),(R (R Z3119 u123 123) u128 128),Z962⟩,⟨Z1167,(R u98 Z2160 98),Z3589,Z1167⟩⟩,⟨⟨(R u65 Z238 65),Z1398,Z2647,Z3880⟩,⟨Z626,Z1533,(R (R Z2933 u59 59) u61 61),Z4074⟩,⟨(R u82 Z1008 82),(R u45 (R u39 Z1854 39) 45),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),(R u82 Z1008 82)⟩,⟨Z1217,(R u48 Z2240 48),Z3680,Z1217⟩⟩,⟨⟨(R u1 Z420 1),Z1427,(R Z2696 u114 114),(R (R Z3915 u8 8) u72 72)⟩,⟨Z704,Z1552,Z2971,Z4164⟩,⟨Z1063,(R u98 Z1950 98),Z3327,Z1063⟩,⟨Z1265,(R u48 (R u45 Z2330 45) 48),Z3756,Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1323 82),(R u48 Z2450 48),Z3806⟩,⟨(R Z509 u66 66),(R Z1471 u61 61),(R Z2776 u50 50),Z3957⟩,⟨Z922,(R (R (R Z1656 u80 80) u95 95) u128 128),Z3071,Z922⟩,⟨Z1129,(R u45 Z2083 45),Z3539,Z1129⟩⟩,⟨⟨(R (R Z193 u66 66) u72 72),(R Z1367 u59 59),Z2594,Z3847⟩,⟨Z565,Z1506,Z2878,Z4046⟩,⟨(R Z967 u81 81),(R u34 Z1813 34),Z3195,(R Z967 u81 81)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u43 Z2174 43),Z3602,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z281,Z1403,Z2664,Z3884⟩,⟨(R Z639 u15 15),Z1538,Z2947,Z4078⟩,⟨(R u82 Z1012 82),(R (R (R Z1900 u97 97) u103 103) u109 109),(R u63 Z3268 63),(R u82 Z1012 82)⟩,⟨(R Z1234 u72 72),(R (R Z2270 u107 107) u112 112),Z3716,(R Z1234 u72 72)⟩⟩,⟨⟨(R u65 Z437 65),Z1432,(R (R Z2721 u55 55) u61 61),Z3922⟩,⟨(R Z721 u80 80),(R u63 Z1566 63),(R Z2989 u50 50),(R Z721 u80 80)⟩,⟨(R Z1070 u81 81),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3337,(R Z1070 u81 81)⟩,⟨Z1273,(R u45 Z2336 45),Z3761,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1331 82),(R u48 (R Z2458 u47 47) 48),Z3816⟩,⟨(R u43 Z522 43),Z1481,Z2783,Z4017⟩,⟨(R Z938 u17 17),(R u98 Z1736 98),(R Z3092 u59 59),(R Z938 u17 17)⟩,⟨Z1141,(R u34 Z2119 34),Z3553,Z1141⟩⟩,⟨⟨(R u1 Z207 1),Z1381,(R (R Z2620 u55 55) u59 59),Z3860⟩,⟨(R Z612 u80 80),Z1515,(R Z2884 u55 55),Z4050⟩,⟨(R u18 Z981 18),(R u98 Z1829 98),(R Z3201 u61 61),(R u18 Z981 18)⟩,⟨Z1187,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3617,Z1187⟩⟩,⟨⟨(R u39 Z316 39),Z1412,Z2678,(R (R Z3896 u8 8) u72 72)⟩,⟨Z650,Z1542,(R (R Z2960 u123 123) u125 125),Z4156⟩,⟨Z1027,Z1929,(R u63 (R u48 Z3272 48) 63),Z1027⟩,⟨Z1242,(R u45 Z2281 45),Z3722,Z1242⟩⟩,⟨⟨(R u65 Z447 65),Z1438,Z2733,Z3934⟩,⟨(R u111 (R u79 Z768 79) 111),Z1617,Z2995,(R u111 (R u79 Z768 79) 111)⟩,⟨(R u18 Z1087 18),Z2011,Z3417,(R u18 Z1087 18)⟩,⟨(R Z1282 u81 81),(R u48 Z2342 48),Z3765,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1344,Z2499,Z3829⟩,⟨(R u79 Z539 79),(R (R Z1496 u95 95) u125 125),Z2793,Z4029⟩,⟨Z951,(R u43 (R u39 Z1751 39) 43),Z3111,Z951⟩,⟨(R Z1155 u55 55),(R u98 Z2151 98),Z3574,(R Z1155 u55 55)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1392 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z3868⟩,⟨(R Z616 u80 80),Z1528,(R (R Z2909 u119 119) u128 128),Z4062⟩,⟨(R u82 Z998 82),(R u98 Z1839 98),(R (R Z3226 u125 125) u128 128),(R u82 Z998 82)⟩,⟨Z1210,(R u48 (R u43 Z2228 43) 48),Z3632,Z1210⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z1423,Z2682,(R (R Z3903 u8 8) u72 72)⟩,⟨(R Z669 u109 109),Z1548,Z2965,Z4160⟩,⟨Z1052,(R u98 Z1942 98),Z3318,Z1052⟩,⟨(R Z1259 u17 17),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3737,(R Z1259 u17 17)⟩⟩,⟨⟨Z455,Z1442,(R (R Z2750 u119 119) u125 125),Z3938⟩,⟨(R u48 Z793 48),Z1628,Z3003,(R u48 Z793 48)⟩,⟨(R u82 Z1107 82),(R u48 Z2025 48),Z3458,(R u82 Z1107 82)⟩,⟨(R u18 Z1297 18),Z2374,Z3784,(R u18 Z1297 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
