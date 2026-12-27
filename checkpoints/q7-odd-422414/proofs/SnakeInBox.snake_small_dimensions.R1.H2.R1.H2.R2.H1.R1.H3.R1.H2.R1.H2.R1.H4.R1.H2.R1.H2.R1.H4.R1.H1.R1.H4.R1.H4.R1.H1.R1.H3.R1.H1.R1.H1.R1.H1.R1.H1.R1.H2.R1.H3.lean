import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1247297 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 704579) (lf 90119) (lf 90119)) (lf 11745452199) (lf 53332555817037) (lf 3293443)) (node (node (lf 11745353871) (lf 138554169589866) (lf 11745353871) (lf 11745353871)) (lf 33539064438813) (lf 860261) (lf 3473751)) (node (lf 32437673615379) (lf 5436448843) (lf 1941613) (lf 3473791)) (node (lf 319523) (lf 7852433429) (lf 66528306159669) (lf 10603905054))) (node (node (node (lf 4764917767) (lf 16643981379) (lf 4764917767) (lf 4764917767)) (lf 1384593) (lf 139103053766861) (lf 3522845)) (node (lf 5570453523) (lf 1728707) (lf 131407277777063) (lf 3539297)) (node (lf 120409073901723) (lf 14966989003) (lf 139104396091565) (lf 15369109520)) (node (lf 1026919682631073954) (lf 12617996333166656897094) (lf 139104664330421) (lf 1335363))) (node (node (node (lf 5033385995) (lf 126458467762266) (lf 5033385995) (lf 5033385995)) (lf 1482805) (lf 6376087639) (lf 3457327)) (node (lf 1237015) (lf 56630687883271) (lf 108807751488355205353373736) (lf 3375473)) (node (lf 14832345237) (lf 62127843385361) (lf 62129722695761) (lf 119856968712216)) (node (lf 15637749927) (lf 53332287234073) (lf 136905574121688) (lf 16107462768))) (node (node (node (lf 1171471) (lf 15704342629) (lf 1171471) (lf 1171471)) (lf 66524279119897) (lf 15101321433) (lf 3178821)) (node (lf 48929945346057) (lf 15638012041) (lf 1630362445917470762) (lf 3449251)) (node (lf 1302685) (lf 63227757748243) (lf 63228563054643) (lf 10469687324)) (node (lf 8633913991695816810658) (lf 12765570287955625000986) (lf 1056831) (lf 133052584837166)))) (node (node (node (node (lf 1335431) (lf 15033172035) (lf 1335431) (lf 1335431)) (lf 16040452263) (lf 68725987057749) (lf 3482023)) (node (node (lf 1225023080250851340) (lf 136355683172466) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 11658617006051033448476) (lf 1908965) (lf 3391835)) (node (lf 50031738740763) (lf 6241787981) (lf 68726792478797) (lf 85771570872336)) (node (lf 1400995) (lf 14295916693) (lf 112434528969722038816768052) (lf 15369224222))) (node (node (node (lf 11208351879) (lf 15033172054) (lf 11208351879) (lf 11208351879)) (lf 1466419) (lf 139103322218701) (lf 3473695)) (node (lf 14161191059) (lf 1646787) (lf 1071984270166999206) (lf 3359079)) (node (lf 8043492070650799079562) (lf 1071978771065159878) (lf 9298240007367613317292) (lf 133050571571216)) (node (lf 10847144904496058220550) (lf 1777753) (lf 9298262528114529304756) (lf 14630469667))) (node (node (node (lf 11476787339) (lf 136354072559706) (lf 11476787339) (lf 11476787339)) (lf 7852171315) (lf 1843423) (lf 3309875)) (node (lf 47830836387863) (lf 13490512007) (lf 136904835915977) (lf 3482023)) (node (lf 34636696870935) (lf 15101206729) (lf 1657395039200673872) (lf 126454038577176)) (node (lf 32438747488267) (lf 123709622493337) (lf 68726792364093) (lf 16912769148))) (node (node (node (lf 25840603750411) (lf 16242221170) (lf 25840603750411) (lf 25840603750411)) (lf 11584834534455804051498) (lf 1013431976714764496) (lf 3342661)) (node (lf 119307280507029) (lf 58829979607051) (lf 131407546245291) (lf 3219847)) (node (lf 1302673) (lf 133605361361107) (lf 1666395090623021106) (lf 126454307012636)) (node (lf 7315365933) (lf 122610379350171) (lf 1949918) (lf 13087752250)))) (node (node (node (node (lf 1597579) (lf 1876163) (lf 1597579) (lf 1597579)) (lf 1433773) (lf 68725718556701) (lf 3326223)) (node (lf 1712273) (lf 1432179320012783646) (lf 57731273482311) (lf 3244381)) (node (lf 120407060603027) (lf 14027432139) (lf 110016382146554406048989228) (lf 95667175669776)) (node (lf 1384611) (lf 16443482325) (lf 136905641320661) (lf 133051511095326))) (node (node (node (lf 13356032135) (lf 15704342614) (lf 13356032135) (lf 13356032135)) (lf 12550840499) (lf 139103053652125) (lf 3260709)) (node (lf 12013756563) (lf 1745097) (lf 1908841) (lf 3309929)) (node (lf 51131384569883) (lf 1071978771065127054) (lf 16175194287) (lf 86871619387416)) (node (lf 11745419399) (lf 66526963769431) (lf 13872528070710125199448) (lf 1876003))) (node (node (node (lf 13624500363) (lf 126458870415456) (lf 13624500363) (lf 13624500363)) (lf 16443154611) (lf 1843297) (lf 3440955)) (node (lf 10268893331) (lf 5973352521) (lf 136904835670185) (lf 3391859)) (node (lf 10551960982613777367054) (lf 132506252353741) (lf 132507057856721) (lf 136349643374616)) (node (lf 102815948431499) (lf 136904298930329) (lf 14020102025498287898684) (lf 11677646894))) (node (node (node (lf 9731956871) (lf 128658296356966) (lf 9731956871) (lf 9731956871)) (lf 102816351084699) (lf 106994141352965631956762658) (lf 3162443)) (node (lf 1269787) (lf 15772262603) (lf 131407411962027) (lf 3441021)) (node (lf 15100780697) (lf 1089987672217763986) (lf 134156727894226) (lf 136349911810076)) (node (lf 1941677) (lf 120410684874907) (lf 8658034801) (lf 12483076154)))) (node (node (node (node (lf 1105927) (lf 15705071722) (lf 1105927) (lf 1105927)) (lf 1433745) (lf 123709890977997) (lf 3522841)) (node (lf 3422740499) (lf 680003) (lf 1612345848116068390) (lf 3440993)) (node (lf 102815008776339) (lf 15906513101) (lf 139104127639757) (lf 9664380944)) (node (lf 1876137) (lf 48934106587207) (lf 134706483601589) (lf 11678277678))) (node (node (node (lf 1006739467) (lf 16912449622) (lf 1006739467) (lf 1006739467)) (lf 16308986035) (lf 1826911) (lf 3326247)) (node (lf 99516339626131) (lf 1876181) (lf 66527500755017) (lf 3457387)) (node (lf 10478164998020038606860) (lf 53331750395921) (lf 1958119) (lf 102264782405656)) (node (lf 3825541159) (lf 66526963769429) (lf 136905574121688) (lf 15436374118))) (node (node (node (lf 42333143965709) (lf 136354475212896) (lf 42333143965709) (lf 42333143965709)) (lf 1458342) (lf 12987084341976450695248) (lf 3277117)) (node (lf 10671546503) (lf 15638012103) (lf 1925227) (lf 3309941)) (node (lf 10671546511) (lf 63227757764691) (lf 1085498367919587536) (lf 95667980976156)) (node (lf 129205167055019) (lf 1794139) (lf 16980541676) (lf 15369355310))) (node (node (node (lf 10671480971) (lf 138553901154406) (lf 10671480971) (lf 10671480971)) (lf 12550750362) (lf 8929260084949279064226) (lf 3277139)) (node (lf 50029859676187) (lf 14698504331) (lf 1071986469458690218) (lf 3359103)) (node (lf 1843353) (lf 5704933397) (lf 133605831098546) (lf 95668115193886)) (node (lf 1360121175480811558) (lf 990912328639266970) (lf 3187075) (lf 131953878499386))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1597526) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11745452175) (lf 68725987057755) (lf 3326211)) (node (node (lf 6420178585566483398790) (lf 133057014022256) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 68723570860061) (lf 893029) (lf 3490135)) (node (lf 50029859659795) (lf 6241755211) (lf 68727060930667) (lf 3506559)) (node (lf 417827) (lf 14564368595) (lf 68727329415253) (lf 119857371365406))) (node (node (node (lf 10134560903) (lf 16644595832) (lf 10134560903) (lf 10134560903)) (lf 1974441) (lf 139103053766813) (lf 3359007)) (node (lf 10134659219) (lf 1859779) (lf 128108608413863) (lf 3162467)) (node (lf 120409073868947) (lf 16040730827) (lf 139104127393965) (lf 126453501706256)) (node (lf 1368103) (lf 12617996333166656897046) (lf 9298276040563618513108) (lf 1597603))) (node (node (node (lf 5033517067) (lf 128657491050586) (lf 5033517067) (lf 5033517067)) (lf 3825639475) (lf 6376087583) (lf 3506479)) (node (lf 17044108140563) (lf 12027664485213765386246) (lf 136905372803303) (lf 3408241)) (node (lf 990878240020267148) (lf 62128917192721) (lf 13577380161132188991568) (lf 123155503644696)) (node (lf 1908905) (lf 66526963769369) (lf 2072701) (lf 16241680498))) (node (node (node (lf 17043571204107) (lf 15705350250) (lf 17043571204107) (lf 17043571204107)) (lf 66524279021593) (lf 15101305049) (lf 3195205)) (node (lf 10330573011789929414664) (lf 8560262142083443769480) (lf 1630362445917274154) (lf 3473785)) (node (lf 15100797085) (lf 63228026183699) (lf 1666395641519816786) (lf 119857237147676)) (node (lf 8633859947400709554314) (lf 12765570287955624935450) (lf 778303) (lf 136351119769646)))) (node (node (node (node (lf 1597575) (lf 15033983072) (lf 1597575) (lf 1597575)) (lf 131403384971431) (lf 53332555767837) (lf 3514795)) (node (node (lf 1225023080250851336) (lf 138554706460786) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 4228341807) (lf 1941733) (lf 3440987)) (node (lf 85232590957988797898440714) (lf 5436448781) (lf 68726792478765) (lf 86871082516496)) (node (lf 1466531) (lf 14832836821) (lf 112434676543674628493180980) (lf 126454441230366))) (node (node (node (lf 13355835527) (lf 827478) (lf 13355835527) (lf 13355835527)) (lf 63225878454323) (lf 123709890863261) (lf 3490079)) (node (lf 10403111059) (lf 1679555) (lf 1044962122311188646) (lf 3408231)) (node (lf 8043618172539944263826) (lf 999913480043151502) (lf 16175194347) (lf 136349106503696)) (node (lf 11745435815) (lf 53332287348821) (lf 9298276040562678857908) (lf 14631067738))) (node (node (node (lf 13624270987) (lf 138553095848026) (lf 13624270987) (lf 13624270987)) (lf 7852204085) (lf 1827035) (lf 3326259)) (node (lf 47830433718279) (lf 15503777927) (lf 136904835915945) (lf 3506545)) (node (lf 10551960965571011592206) (lf 16174948553) (lf 132507192107217) (lf 128653061865496)) (node (lf 58827831894059) (lf 136903762026649) (lf 14020102025498824900700) (lf 102266258800686))) (node (node (node (lf 25840603750407) (lf 16643981413) (lf 25840603750407) (lf 25840603750407)) (lf 11584834534455804051482) (lf 1859683) (lf 3162439)) (node (lf 14563877015) (lf 12175256454401242972170) (lf 130307900334283) (lf 3375485)) (node (lf 1843359) (lf 133604958691475) (lf 134706483716307) (lf 128653330300956)) (node (lf 1417387) (lf 121510733439131) (lf 8658067577) (lf 12482953274)))) (node (node (node (node (lf 1335443) (lf 15435874371) (lf 1335443) (lf 1335443)) (lf 16174669997) (lf 68725718491165) (lf 3375377)) (node (lf 1543675923) (lf 1597507) (lf 57731273482279) (lf 3318163)) (node (lf 102814874558603) (lf 14832738507) (lf 139104396091627) (lf 102264245534736)) (node (lf 1482915) (lf 14832803989) (lf 136905641320629) (lf 136350046027806))) (node (node (node (lf 22541666230281) (lf 16107044950) (lf 22541666230281) (lf 22541666230281)) (lf 12148170899) (lf 8265136760400524181660) (lf 3309861)) (node (lf 14161240211) (lf 1876169) (lf 66528037642343) (lf 3359083)) (node (lf 51131384569877) (lf 1071978770662473870) (lf 16040943847) (lf 10200834072)) (node (lf 15503581351) (lf 53332287348761) (lf 13872528070710125068344) (lf 1335397))) (node (node (node (lf 7453250302387237781643) (lf 128657893703776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 134152566751380) (lf 53332555800657) (lf 3473723)) (node (lf 10671562903) (lf 7047094345) (lf 8855486620552901755048) (lf 3424627)) (node (lf 10671579287) (lf 8855446076609772716176) (lf 16175177961) (lf 138548666662936)) (node (lf 129205167038635) (lf 136903761928345) (lf 14020088509751603462204) (lf 119858445107246))) (node (node (node (lf 10671497359) (lf 131956831289446) (lf 10671497359) (lf 10671497359)) (lf 102816283967642) (lf 106994141370980030466244642) (lf 3244363)) (node (lf 17044376608787) (lf 13758980235) (lf 131407411765419) (lf 3473789)) (node (lf 1286289) (lf 1744981) (lf 134156727894194) (lf 138548935098396)) (node (lf 15906218125) (lf 999920078253867210) (lf 8658034785) (lf 15369453626)))) (node (node (node (node (lf 1543626759) (lf 16107044931) (lf 1543626759) (lf 1543626759)) (lf 1974447) (lf 139103322218715) (lf 3244315)) (node (lf 5570224147) (lf 811075) (lf 1612345298024710182) (lf 3473761)) (node (lf 120407194820755) (lf 15906611405) (lf 139104127639725) (lf 119856431841296)) (node (lf 1482925) (lf 48934106587159) (lf 139104933028053) (lf 12482723875))) (node (node (node (lf 1812062219) (lf 123159932829786) (lf 1812062219) (lf 1812062219)) (lf 16308920467) (lf 6510338139) (lf 3359023)) (node (lf 954848893111279762) (lf 1026937276964864194) (lf 66527500754985) (lf 3539307)) (node (lf 10478164998020038557708) (lf 62127843418129) (lf 16040911023) (lf 10201096216)) (node (lf 7046766631) (lf 53332287332377) (lf 16712106216) (lf 15704342563))) (node (node (node (lf 86321394720907) (lf 138553498501216) (lf 86321394720907) (lf 86321394720907)) (lf 1458326) (lf 12987084341976450662480) (lf 3162431)) (node (lf 711652314142883974) (lf 14564335817) (lf 59930565173323) (lf 3252619)) (node (lf 14966579351) (lf 63227623530515) (lf 1990771) (lf 102265050841116)) (node (lf 129204361715851) (lf 51133398278219) (lf 16980541660) (lf 126455514972206))) (node (node (node (lf 11745222795) (lf 131957099724906) (lf 11745222795) (lf 11745222795)) (lf 102816283967642) (lf 8929278099347788546210) (lf 3359063)) (node (lf 32437539397651) (lf 15772246155) (lf 1071986469458493610) (lf 3383707)) (node (lf 1843345) (lf 6241853525) (lf 2007157) (lf 102265185058846)) (node (lf 1360121175480811534) (lf 999919527894007962) (lf 3195139) (lf 133053390143546))))) (node (node (node (node (node (lf 1138823) (lf 14630469699) (lf 1138823) (lf 1138823)) (lf 16040452267) (lf 53332555816989) (lf 3350935)) (node (node (lf 1187857) (lf 136355548954736) (lf 1187857) (lf 1187857)) (lf 68723570810909) (lf 958565) (lf 3539287)) (node (lf 32437673615371) (lf 7315497035) (lf 62129722712141) (lf 3539327)) (node (lf 811043) (lf 14832804051) (lf 68727597867093) (lf 123155906297886))) (node (node (node (lf 11208302727) (lf 16913031292) (lf 11208302727) (lf 11208302727)) (lf 1974417) (lf 139103322218709) (lf 3408159)) (node (lf 10403094675) (lf 630857) (lf 131407143526567) (lf 3309923)) (node (lf 120409073868939) (lf 14966939847) (lf 8855504637150434525356) (lf 128652524994576)) (node (lf 56628003266567) (lf 12617996333166656798742) (lf 9298276040563618513076) (lf 704547))) (node (node (node (lf 11476770955) (lf 131956025983066) (lf 11476770955) (lf 11476770955)) (lf 4094074931) (lf 6376054815) (lf 3522863)) (node (lf 47830433718291) (lf 12027736542807803314182) (lf 132506789404873) (lf 3441009)) (node (lf 1302559) (lf 15101206733) (lf 1657395039200706664) (lf 10201374744)) (node (lf 1400875) (lf 66526426767385) (lf 68727329366109) (lf 16643981347))) (node (node (node (lf 25839664226315) (lf 16107044965) (lf 25839664226315) (lf 25839664226315)) (lf 1531963) (lf 15101305041) (lf 3227973)) (node (lf 10330573028832560971784) (lf 1663051) (lf 1630361895557480490) (lf 3506553)) (node (lf 1302681) (lf 102158438002440724053245970) (lf 1666395641519816754) (lf 123155772080156)) (node (lf 8633913990596238000266) (lf 12765570287405265141786) (lf 210015311609918) (lf 138550143057966)))) (node (node (node (node (lf 1204363) (lf 1876035) (lf 1204363) (lf 1204363)) (lf 131403384938639) (lf 68725987057741) (lf 3547567)) (node (node (lf 1225023080250834952) (lf 138555109113976) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 4228341791) (lf 2007269) (lf 3490139)) (node (lf 120407194837147) (lf 7315628109) (lf 68727060930637) (lf 9663963152)) (node (lf 1859747) (lf 16443449557) (lf 112434676557187076642734132) (lf 128653464518686))) (node (node (node (lf 11208417415) (lf 1876054) (lf 11208417415) (lf 11208417415)) (lf 11289668610479358230546) (lf 139103322218653) (lf 3522847)) (node (lf 12013723795) (lf 1745091) (lf 1071984270166769830) (lf 3424615)) (node (lf 8043618172539944263818) (lf 1071971074081079438) (lf 16175194343) (lf 138548129792016)) (node (lf 11342766215) (lf 66526426882133) (lf 2039929) (lf 15033172003))) (node (node (node (lf 11476885643) (lf 15033213024) (lf 11476885643) (lf 11476885643)) (lf 7852236853) (lf 14967070879) (lf 3359035)) (node (lf 47830836371475) (lf 1035937878814244998) (lf 136905372803273) (lf 3539313)) (node (lf 10551960982613777399830) (lf 16175079633) (lf 16175194349) (lf 131951596797976)) (node (lf 58827831861259) (lf 136904298930377) (lf 14020102025498824900668) (lf 11677491246))) (node (node (node (lf 9961448974183116652550) (lf 16644874360) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 11584834534455803985946) (lf 63229100089443) (lf 3211591)) (node (lf 14563877013) (lf 12175328511995280900106) (lf 130307900334251) (lf 3391869)) (node (lf 10537345169) (lf 133605361344659) (lf 134706483716275) (lf 131951865233436)) (node (lf 15906218155) (lf 121510733373595) (lf 8658067569) (lf 119859250413626)))) (node (node (node (node (lf 1597587) (lf 15436636262) (lf 1597587) (lf 1597587)) (lf 1433769) (lf 105181121517887267174711324) (lf 3490065)) (node (lf 3422724115) (lf 581699) (lf 1612345848116297798) (lf 3375457)) (node (lf 120407060603019) (lf 15906480331) (lf 132507057873101) (lf 9664225296)) (node (lf 1417385) (lf 16443416725) (lf 139104664576213) (lf 138549069316126))) (node (node (node (lf 40133852274697) (lf 16241279062) (lf 40133852274697) (lf 40133852274697)) (lf 16308936883) (lf 9298154428528259072156) (lf 3326245)) (node (lf 14161436819) (lf 1745101) (lf 62129454243913) (lf 3391851)) (node (lf 51131384569869) (lf 1712209) (lf 1958123) (lf 10939990040)) (node (lf 15503515783) (lf 66526426882121) (lf 13872528070709319761976) (lf 1876131))) (node (node (node (lf 15944059559947) (lf 131956428636256) (lf 15944059559947) (lf 15944059559947)) (lf 12013854871) (lf 106390194929471084095537232) (lf 3506491)) (node (lf 10268893319) (lf 14027399367) (lf 9150634525732254580904) (lf 3473779)) (node (lf 10671579279) (lf 1728595) (lf 16175177937) (lf 86871887822876)) (node (lf 129204227498123) (lf 1008925627771322520) (lf 139104664527069) (lf 123156980039726))) (node (node (node (lf 11745239183) (lf 133056342933606) (lf 11745239183) (lf 11745239183)) (lf 12550815914) (lf 133606435250403) (lf 3342667)) (node (lf 17044376608779) (lf 120410282221707) (lf 129207851638955) (lf 3506557)) (node (lf 1843357) (lf 5973385299) (lf 134156727763122) (lf 10603487262)) (node (lf 1433647) (lf 999920078253867162) (lf 8657969249) (lf 126456320278586)))) (node (node (node (node (lf 4764852231) (lf 16107724912) (lf 4764852231) (lf 4764852231)) (lf 1417361) (lf 123709890977949) (lf 3391773)) (node (lf 3422773267) (lf 1630403) (lf 131407277777123) (lf 3490145)) (node (lf 102815008776331) (lf 14832738445) (lf 130307900154029) (lf 123154966773776)) (node (lf 1876141) (lf 52232775721031) (lf 139104933028021) (lf 12483584058))) (node (node (node (lf 2885804043) (lf 14630559834) (lf 2885804043) (lf 2885804043)) (lf 133603213598867) (lf 6510338135) (lf 3408175)) (node (lf 954862087250813074) (lf 1630279) (lf 66528037642313) (lf 3309933)) (node (lf 14832345243) (lf 62128917192777) (lf 1958063) (lf 13087473688)) (node (lf 7046897705) (lf 66526426865689) (lf 16712106200) (lf 15704809578))) (node (node (node (lf 918828891648401546) (lf 15435874405) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360022) (lf 12987084341976316444752) (lf 3350935)) (node (lf 1253401) (lf 15638077641) (lf 59930564976683) (lf 3375481)) (node (lf 999886538786652302) (lf 63228026216531) (lf 64329148555347) (lf 10469531676)) (node (lf 129205167022219) (lf 51133398278171) (lf 16980476124) (lf 128654538260526))) (node (node (node (lf 10671480967) (lf 133056611369066) (lf 10671480967) (lf 10671480967)) (lf 33539064504349) (lf 1876069) (lf 3408215)) (node (lf 32437539397643) (lf 8634058123378647646346) (lf 1062978719843958954) (lf 3408255)) (node (lf 1008893188419813520) (lf 7852466261) (lf 68727597867123) (lf 10603749406)) (node (lf 1360121175480778766) (lf 1810525) (lf 3227907) (lf 136351925076026))))) (node (node (node (node (node (lf 1204359) (lf 14631329882) (lf 1204359) (lf 1204359)) (lf 11745419407) (lf 68725718605853) (lf 3416479)) (node (node (lf 1224988445433233416) (lf 138554572243056) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 68723570745373) (lf 1876195) (lf 3359067)) (node (lf 50029859659787) (lf 5167996941) (lf 62129722712109) (lf 83572547584016)) (node (lf 1368227) (lf 16443416787) (lf 68727597867061) (lf 10604027934))) (node (node (node (lf 10134610055) (lf 14630469718) (lf 10134610055) (lf 10134610055)) (lf 1080959579624636560) (lf 123709890928797) (lf 3440927)) (node (lf 12013707411) (lf 11953940565911115726914) (lf 1071984270166999238) (lf 3342691)) (node (lf 6862900449933387776138) (lf 16040681615) (lf 9298226494919463764140) (lf 131951059927056)) (node (lf 10846892702916925472774) (lf 12617996332616565440534) (lf 9150688575524852891828) (lf 1335382))) (node (node (node (lf 10403045515) (lf 133055537627226) (lf 10403045515) (lf 10403045515)) (lf 3557187605) (lf 15101321435) (lf 3162419)) (node (lf 17044108140551) (lf 15503794375) (lf 132506789404841) (lf 3457393)) (node (lf 17044242358287) (lf 16174948557) (lf 1657395039200706640) (lf 15369175064)) (node (lf 32438747504683) (lf 136904298930389) (lf 68727329235005) (lf 16644333688))) (node (node (node (lf 25840603766799) (lf 16108003440) (lf 25840603766799) (lf 25840603766799)) (lf 33539064487963) (lf 15101272273) (lf 3293509)) (node (lf 10268893333) (lf 58829979623499) (lf 131407546245323) (lf 3187075)) (node (lf 15100797081) (lf 102158438020455122562727954) (lf 1666395641519685682) (lf 15369207836)) (node (lf 1417261) (lf 122610379350227) (lf 1958111) (lf 12482797626)))) (node (node (node (node (lf 1335435) (lf 1597541) (lf 1335435) (lf 1335435)) (lf 1071952929991475342) (lf 68725987057693) (lf 3383707)) (node (lf 1187983) (lf 4228243487) (lf 1892455) (lf 3539291)) (node (lf 102814874558611) (lf 7315496973) (lf 68727060930605) (lf 10939924496)) (node (lf 10773348927599370633250) (lf 14564368533) (lf 139104933028083) (lf 131951999451166))) (node (node (node (lf 13355901063) (lf 15435874390) (lf 13355901063) (lf 13355901063)) (lf 11289920812058490978322) (lf 139103053717661) (lf 3178789)) (node (lf 14161207443) (lf 1679561) (lf 1071983720075411622) (lf 3457383)) (node (lf 1286173) (lf 1071978771065159822) (lf 1974511) (lf 85772107743256)) (node (lf 15503532199) (lf 53332287348809) (lf 66528306077785) (lf 15033720928))) (node (node (node (lf 13624369291) (lf 15369764960) (lf 13624369291) (lf 13624369291)) (lf 12148170901) (lf 1826975) (lf 3391803)) (node (lf 47830836371463) (lf 1646665) (lf 136905372803241) (lf 3359091)) (node (lf 10551960982613777399822) (lf 16174948497) (lf 16175194345) (lf 133051108442136)) (node (lf 102816082665643) (lf 123709622395033) (lf 14020102025498824769596) (lf 13087653934))) (node (node (node (lf 9731956875) (lf 16913309820) (lf 9731956875) (lf 9731956875)) (lf 11584834533905444192282) (lf 106993846205060452603936802) (lf 3342663)) (node (lf 972861642219094152) (lf 14698520779) (lf 130307900137643) (lf 3416479)) (node (lf 1286297) (lf 981901281160872082) (lf 134706483585203) (lf 133051376877596)) (node (lf 1417357) (lf 122610245001371) (lf 8658067553) (lf 123157785346106)))) (node (node (node (node (lf 873787397950750854) (lf 15704342595) (lf 873787397950750854) (lf 873787397950750854)) (lf 16174669993) (lf 123709890978005) (lf 3522833)) (node (lf 1812127763) (lf 614467) (lf 1612345848116297766) (lf 3408225)) (node (lf 120409073885339) (lf 14832771277) (lf 132507057873069) (lf 13087408144)) (node (lf 1482921) (lf 52232775721043) (lf 139104664576181) (lf 11677319203))) (node (node (node (lf 1138699) (lf 16643981398) (lf 1138699) (lf 1138699)) (lf 12550824083) (lf 9298167940976408625308) (lf 3211559)) (node (lf 1220629) (lf 1876173) (lf 62129454243881) (lf 3441003)) (node (lf 10478164998020038606868) (lf 62128917192781) (lf 16040943791) (lf 95667712540696)) (node (lf 8486285992611741450374) (lf 66526426882073) (lf 136905641238745) (lf 15435874339))) (node (node (node (lf 24740957921293) (lf 133055940280416) (lf 24740957921293) (lf 24740957921293)) (lf 11946737814) (lf 12987084341976450695256) (lf 3522875)) (node (lf 10671546515) (lf 14564270279) (lf 9150666052578913616040) (lf 3506547)) (node (lf 14966579355) (lf 50033618231379) (lf 16175145169) (lf 10940022812)) (node (lf 102816082649227) (lf 1117012018828214424) (lf 139104597410012) (lf 11677769774))) (node (node (node (lf 96217938911371) (lf 136354877866086) (lf 96217938911371) (lf 96217938911371)) (lf 12550815898) (lf 8634112179769926238370) (lf 3162451)) (node (lf 32437673631771) (lf 15772377291) (lf 1071986469458690250) (lf 3539325)) (node (lf 1253521) (lf 6241820755) (lf 1099011914909499570) (lf 10940039198)) (node (lf 34637770743847) (lf 999920078253801626) (lf 3162371) (lf 128655343566906)))) (node (node (node (node (lf 2617434119) (lf 16241942642) (lf 2617434119) (lf 2617434119)) (lf 1974445) (lf 139103053766869) (lf 3490077)) (node (lf 5570256915) (lf 1663171) (lf 128108608643239) (lf 3514795)) (node (lf 120407194820747) (lf 15906480269) (lf 139104396091597) (lf 9664503824)) (node (lf 1876149) (lf 47834326425623) (lf 136905641074869) (lf 1597475))) (node (node (node (lf 5033287691) (lf 15369715802) (lf 5033287691) (lf 5033287691)) (lf 8929061900174174208146) (lf 6510338079) (lf 3440943)) (node (lf 954862087519248530) (lf 56630687899719) (lf 66528037642281) (lf 3285391)) (node (lf 121506572230805) (lf 53331750363153) (lf 1974385) (lf 10201251864)) (node (lf 1384615) (lf 66526963769417) (lf 16712007896) (lf 16107044899))) (node (node (node (lf 918828892453732493) (lf 15436914790) (lf 918828892453732493) (lf 918828892453732493)) (lf 11946737814) (lf 15101321437) (lf 3547567)) (node (lf 31337759301641) (lf 15638143177) (lf 1630362445917470794) (lf 3424633)) (node (lf 10671595665) (lf 50033618214931) (lf 64329148424243) (lf 13087506460)) (node (lf 6862972516324592599178) (lf 12765570287955625001034) (lf 1056863) (lf 131953073193006))) (node (node (node (lf 11745222791) (lf 136355146301546) (lf 11745222791) (lf 11745222791)) (lf 68723570860085) (lf 827491) (lf 3424599)) (node (lf 50031738724379) (lf 1679437) (lf 1071985919098699946) (lf 3441023)) (node (lf 1335331) (lf 7852499029) (lf 66528306159701) (lf 13087522846)) (node (lf 11142112669538808283150) (lf 53332555817045) (lf 3260675) (lf 138550948364346))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223e14a829b0929 0x22460c08185092d 0xcba449c2db0575 0x1aa244ac33305aa) (w 0x1bec31148978df6 0x214425988588c47 0x226e07882769133 0x1b1244ec6e10dbd)) (q (w 0x152444fc6df0dc2 0x228e23a84a69143 0x1a6231dc6fb0c75 0x229e36f88a58dc2) (w 0x1a52454c4b30b61 0x1be42f248ab8c46 0x1bec37c48ad8c1e 0x22c62f28695115f))) (q (q (w 0x225c36e48b388b6 0x22de37d864c916b 0x22e643983430e45 0x1aba45dc3430e15) (w 0x22bc36e46af8c12 0xfca45ec5e5115f 0x70426b48bf85ee 0xcc418888929183)) (q (w 0x230e37d86c08623 0x183431648c58df2 0x185634f8614918f 0x22a2464c1d9041d) (w 0x8e412d48a19142 0x23360d8825c9197 0x18ec36048cf81aa 0x234e078827891a3)))) (q (q (q (w 0x1db246ac23904e9 0x179246bc845080a 0x183438248d98e06 0x18a246dc62d0bca) (w 0xcca46ec6410d92 0xaf419848df857a 0x238e060825a91c3 0x116a472c1a304bd)) (q (w 0x10f441348e78686 0x110441d48e98876 0x53a474c8e91052 0xc4419948eb8212) (w 0x23b60e581fa8623 0x5a477c7790ef6 0x191a11ec18b047a 0x230c35446478dce))) (q (q (w 0x23c646e814e8d53 0x1a5a479c5130ab1 0x5a47ac6ed0dde 0x1a7247bc8030f4e) (w 0x22ac22c48f98d3e 0x23f6220878291f7 0x1a54343c6fb0d0d 0x2406377864e91ff)) (q (w 0x1eac00b49038c4a 0x1a1c37547ab900e 0x1f244128016920b 0x1ebc4058016920f) (w 0x1fa43ce80168f5f 0xa9c30286688f3b 0xd2415d49098c6a 0x1bfc2f2490b8832))))) (q (q (q (q (w 0x10a421282ba921b 0x244617783f6921f 0x182432049138842 0x245603c87ae8c83) (w 0x200c3d38079002d 0x1baa48bc915087a 0xbe402949198c76 0x10f43ea491b8f5e)) (q (w 0x34095491d8fa2 0xd1415d412b825a 0x1e542228838825b 0x1ed63da8016923f) (w 0x248614f82a107e5 0x175a491c22904d5 0x19fa492c48b091a 0x24a631389278dc2))) (q (q (w 0x1bec33d492b874a 0x191630686448cf7 0x1a52210c4210575 0x1bbc376492d8cf6) (w 0x182e305862a925f 0x682498c1c10341 0x21bc3e487e50422 0x24cc10a87e49267)) (q (w 0x20b43d381a09267 0x24d633082a68f4f 0x24de245848d0bb1 0x1f2643787c90341) (w 0x18160c786050c69 0x18d60eb807b041d 0x1e1249cc58f0b79 0x9d249dc445087a)))) (q (q (q (w 0x164c498493d83d6 0x61c2de85bf091a 0x9dc02682749263 0x250631d8694927f) (w 0x10f43f5494383fa 0x75c3d749458fde 0x113c0ae49478faa 0x14f42f449498102)) (q (w 0x253623a84f89297 0x1a224a7c4490bd1 0x254e33e89518dde 0x25563f2821b110d) (w 0x255e2f785eb10b1 0x25663c285f30f25 0x256e2f885f510b1 0xe9424c86af0d01))) (q (q (w 0x1de422287d092bb 0xca4025808292bf 0xa7416640838662 0x1e24222882c92c3) (w 0x1f44495815092c7 0xa343e549658ef2 0xa2c3bd49678ef2 0x1e024b3c967051e)) (q (w 0x110c41348fd91fa 0xfca47ec8fd088a 0x14ec256496985f2 0x1114401496b8366) (w 0x6cc10748038efe 0xcbc166805112db 0x25be03d853d0662 0x1dfc3bd8635002d)))))) (q (q (q (q (q (w 0xa8c25749718a7a 0x12cc24c4973853a 0x25de3c5878f12eb 0x25e63c98445106d) (w 0x12cc4bb86a90a91 0x18d2354c78b0f1e 0x1f3c00b46358bce 0x4fc05f49778f32)) (q (w 0x1e02052c0a50726 0x4fe49d8829087e 0xe4e3c8846d0f19 0x2fa49dc46d10a5) (w 0x1aa43c940bf849e 0x1d9407c883a8d53 0x7f446e815092f7 0x61c0db497d851e))) (q (q (w 0x1e2c07b876892ff 0x1a7c38149818fea 0x542315c62b0e07 0x17cc442498391b6) (w 0x9d24c2c95b10aa 0x12342dd49878462 0x8dc12d49898912 0x1b1a4c6c0d11317)) (q (w 0x13ec23d46c78c12 0x1f8a4c7c011009e 0x20ea4c8c7d10762 0x264e3b2885b080e) (w 0x265615882b506a5 0x1b744cbc6fb0d65 0xa0c0e5826c9333 0x1b4e37086d29337)))) (q (q (q (w 0x1aca4cec11702f9 0x1bec36746b39186 0x1ace35984e09187 0x16d24cfc8c30d81) (w 0x122c29349a18dba 0x268e37385f68a4f 0x26960c780030c5e 0x1b424d3c57d0f25)) (q (w 0x1b3c2b249a98dde 0x1bbc35549ab8c1e 0x269c3ca46ab8da2 0x269e17284de8da3) (w 0x17de2fc85f70005 0x78a2fcc2d512c1 0x24bc36149ad83d6 0x26c60178330935f))) (q (q (w 0x83a4d9c57b0b99 0x46c3d749b58362 0xccc2fc832e936f 0x26e60f581e48bf3) (w 0x193c4ddc6ef0c79 0x1ff40e587e2937b 0x27061a582ba937f 0x11e2306c60d0cad)) (q (w 0x1baa23cc18d090e 0x103c2e549c3916e 0x271e17b8332938b 0x2726024804b09fd) (w 0x15224e5c2f711d1 0x273e2ef89cd8686 0x10824e8c3910865 0xe342d34421883e))))) (q (q (q (q (w 0x275610d878e93a7 0x1c724ebc2510bb5 0x176a4ecc78500ce 0x1ae24edc3fd0af6) (w 0x1bbc35a46c98d92 0x277e1c3837093bb 0x14924f0c34b0661 0x14042ee49e38aaa)) (q (w 0x279e306826893cb 0x1ad2468c8d103f5 0x178c27281fb1376 0x26ee1c885dc8d6b) (w 0x27a614f82a107f5 0x198433bc6e70ced 0x19c6373867093d7 0x27b615382eb0cc2))) (q (q (w 0x11a2485c4171215 0x2044bb49ef869a 0x140c2e849f180fa 0x27d6114825a93e7) (w 0x27de03e802d02b9 0x1ab24fcc5030a8d 0x14f419749fb8dc2 0xc419549fd8102)) (q (w 0x70c26a49ff8052 0xf3415d44d58ab2 0x183c36785629403 0x7e424984e08d9f) (w 0x1b0431e86b90a8a 0x194c30786070c12 0x140c136864d0c9e 0x72c2f185df0506)))) (q (q (q (w 0x181e25885be8927 0x83a304c1c30b7d 0xd24096460f83b6 0x7ec48c85d0825b) (w 0x178c2ef81cb0a06 0x14f404083328693 0x14bc1a683288c9b 0x1ae6058825a8c9f)) (q (w 0x1cd639e8735002d 0xa9c00189a30cc1 0x14ec29b84769233 0x6460c880169347) (w 0x9ea501c23904bd 0x6dc12c4a058472 0x24240c74a07832e 0x282616e85be9213))) (q (q (w 0x1f4a505c38d0bad 0x11da506c7d10882 0x1a7c3654477890e 0x28461c88570941f) (w 0x2812509c36907ea 0xbdc1944a0583ba 0xecc22b4a158a6a 0x286620d85da942f)) (q (w 0x253250dc5db0fc9 0x22ac22b494d8a66 0xfd250fc14d143b 0x532510c3fb0626) (w 0x15e2511c4450192 0x8cc12d4a258472 0x28a63778624944f 0x22be2f288af0b65))))))) (q (q (q (q (q (q (w 0x22c422b4a2b8afa 0x28be4a886fc945b 0x17bc20185e507be 0xb542564a318876) (w 0x15bc2d34a3385ba 0x140c26f4a3584a2 0x193e224864e946f 0x28e61d2892d08b5)) (q (w 0x28ee084828d0299 0x28ec514ca290d11 0x246251ec10907c6 0xaea1abc35f06ae) (w 0x28021afc3cf0792 0x94413a4a01878e 0x2906455845a947f 0x290e14680f70299))) (q (q (w 0x288c06483b31255 0x291620183e29257 0x291e29e81bf041d 0x292619880290105) (w 0x292e0278047065d 0x29361f088ff08ad 0x18ae2f2862b029d 0xbb4301865d0ce9)) (q (w 0x8e43e54a4f8006 0x294e507869c94a3 0x150a52ac2390ae5 0x1f2a52bc4b5067a) (w 0xbec27f4a599196 0x297623a85e714b7 0x1f9252fc2770f95 0x17ac530c7df0a26)))) (q (q (q (w 0x229422b4a638be2 0x184196467f8cfe 0x10e451c8965066a 0x1f543e8844f0bce) (w 0x231c51148a58892 0x1d6422d80f90d42 0x14c196805b066a 0x1f442f3843900de)) (q (w 0x11243ea844b0fa6 0x150a02dc44f0ef2 0x1f7c34e84b3141e 0xcb419a834f08b6) (w 0x1f6c2f3843900de 0x5421a7c4490faa 0x184507c3a31252 0xcd419c832d06ae))) (q (q (w 0x298251cc5e70872 0x532530c5f50bde 0x10145164a419482 0x6bc26384a894cb) (w 0x16540d0852914cf 0x29742b881d50b32 0xad43ec879908ea 0x236c0a64a5d8bce)) (q (w 0x29ae1e1845694d3 0x28e615f82c11471 0x16c4958a410e22 0xea41e587370192) (w 0x16442b884ed0b7a 0x10e43eb87970f9a 0x112c3e987db006e 0x11243ea844f0ef2))))) (q (q (q (q (w 0x1a5419f845a80b7 0x1be420086fb054e 0x197433485e5145a 0x33c06680030c06) (w 0x24ae3eb87970f9a 0x24ac4528a391481 0x1e5c3e6834f0e22 0xdc21c85010fae)) (q (w 0x42422487d50fb6 0x112c3e9844f0ef2 0x16c3f18991114b 0x1de44b387d50212) (w 0x112c22784490fa6 0x28143e587d106e6 0x24ae1fe8a2c80b7 0x16a502c1bf12fd))) (q (q (w 0x16e52e87cf059a 0x259c39b80c91481 0x16f411c83a90796 0x3c421c85910aea) (w 0x259c4524a398ef2 0x15ec2ba82390f96 0x1f9437a84030b96 0xd4c34e85130d3e)) (q (w 0xad4280834f08b6 0x1f4c227843906e6 0xcd422487d50896 0xcd451c87e31322) (w 0x113c224832d0faa 0xd3e02387d10bce 0x16a1b9c17901b5 0x29743e782cd069e)))) (q (q (q (w 0x280453087d480b7 0x298c3f185910b7a 0x1f3c3ec805b069f 0x1a0a02dc2fb056a) (w 0x28ea34ec5e50e06 0x1bf42f246f591b6 0x22962078a2c8e07 0x13fc11e81ed03bd)) (q (w 0xd3a51cc5e70af2 0xd3e15a87cf0fb2 0x96a52eca0504b1 0x11243ea4a618156) (w 0x11d411d8a5c94db 0x1f3c02d80171472 0x8ec00b4a398f32 0x13ac2bc879914df))) (q (q (w 0x16e02d8a390f9e 0x1de43e589670de9 0x28e62018a1a89d7 0x1de4064823909d5) (w 0x10e4225844f0fa6 0x1f442de83cb0e6e 0x9d2538c5910aea 0x29ce512823909da)) (q (w 0x29d637686ef0e05 0x1f942018a778b96 0x97253cc57b0b2a 0x100c5164a7b835a) (w 0x68428d87e514fb 0x1e6427580c114f6 0x15d411a89670fb2 0x1404539896714f2)))))) (q (q (q (q (q (w 0x28e2275c7d30872 0x26442754a3987fa 0x112c22784490faa 0x1bb437786fc89d7) (w 0x19a633482a694e7 0x1bb4377869708ad 0x29fe0d1825c94f3 0x13aa540c02d04b1)) (q (w 0x1f2a02dc05b14e2 0xd3c02d44eb944a 0xd3e29a85e880b7 0x1a0a538c3c70b79) (w 0x29cc2e846838d3e 0x77411e4a738bca 0x2a0e3068704847b 0x150a542c5e504de))) (q (q (w 0x1f7c25988a9113e 0x16c1a74a878fb6 0xcbc015832880b7 0x2a26141826a8057) (w 0x12a2545c34d0055 0x29c43ea4a8d835e 0xea42df4a718bde 0xca401582cc951f)) (q (w 0x2a4e455814e9523 0xcb254ac02f04b9 0x28ea166c5e7059a 0xf840218357019e) (w 0x1a2452b826f07c6 0x1bbc360862d0cae 0x1c1437e86fb0cbe 0x259c08485e50df2)))) (q (q (q (w 0x1f3422787d10ef2 0x10ec2f687d70f2e 0x8a411c87cb0806 0x1f6c3ef82ff0a02) (w 0xaec28c87e50a2a 0xd3c3ec87cf00b6 0x24c41d484568caf 0x259c4c385ab04b2)) (q (w 0x1a5c3ec844f0bca 0x172c37686ef0dfa 0x15d42bc857b09da 0x10ec201834f0cae) (w 0x1f7c2f6851d0a02 0xaec28c87e50a2a 0x195e3ec87cf00b6 0x22a2344c16b12cd))) (q (q (w 0xb44bf46ed917a 0x2a1237ec25904b6 0x8e44b348bd8212 0x2a66224834e952f) (w 0xfca32bc6570faa 0xc5432b87d30896 0x1f3c02d82bb0636 0x132c54646578fb2)) (q (w 0x9440d085ab151b 0x11d429985710af2 0xaec28c851d0cae 0x1f3c3ec879900b6) (w 0x195e1c385bc80b7 0x17a254dc2bb0706 0x3540774a9d8a56 0xaec5008656953f))))) (q (q (q (q (w 0x2a860b587788caf 0x2a8e234817907ad 0x1982462c8c50bc9 0x198615386a30dce) (w 0x259a552c56f04b5 0x15ec2de4aa79196 0x172c1d489911553 0x1be437d86eb145a)) (q (w 0x100c0578aa70bca 0x112c22787d306de 0x10e402d85010f9e 0xad43ef85f5069e) (w 0x259a553c5190fca 0x7b45168a4d11a6 0x1f642e184030a52 0x286c3ef85f50872))) (q (q (w 0x1f4c2de8991089e 0xda41c18387070a 0x1f3c3ec8aa70576 0x29b41a7805b06aa) (w 0xe0c2de4aa7869e 0x2a9c28a8a9a9557 0x2a6e02d87d90f9e 0x1a64556c9270745)) (q (w 0x293422b8149155f 0x113c3bc4149945a 0x100c54d89910292 0x1f4c1a7843906aa) (w 0x1f4428987e506d2 0x1f3c55385150576 0x1cda0a4c05b0fb2 0x29b254dc3b702f2)))) (q (q (q (w 0x1f8a0a4c34f0292 0xe1c0a48a630b7a 0x2a9c28a82bb0706 0x16e02d87cf0fb2) (w 0x17a20a4c0af04b5 0x132c2df4a638a66 0x164c11a8572954f 0x199633282a69563)) (q (w 0x2ace2a189af0b95 0x230625388c1095d 0x9ba55ac58f0bad 0x27d41374ab78212) (w 0x1bec34a84589573 0x2af62f28abb8df2 0x243c55a4abf8806 0x17b42fa87e50faa))) (q (q (w 0x134a560c7cf0fb2 0x2b162df8ac38382 0x2b1e2c982350ae9 0x172c564c57b0b75) (w 0x2b3625885411597 0x8ec12f80c102a1 0x184038806f002e 0x125c15e81a3065a)) (q (w 0x18b43568acd092a 0x197c37087110dd6 0x1bfc19a83430df6 0x179455f86f90e0a) (w 0x100c3ed87df0f32 0xf52316c7cf0faa 0xb44988017131a 0x74c0ee825b04b2)))))))) (q (q (q (q (q (q (q (w 0x11ac31689670472 0xbc43bc84f709f6 0xaec3cc844f0892 0x1f7c56087d90f9e) (w 0x18b62f3843900b6 0xd3a356c10907c5 0x24b422a462d8c5a 0x112c3e946f9874a)) (q (w 0x18b61a7862d0df7 0x1f9437fc58f0bb1 0x1c42316c05b0c5a 0x199c1534abf8686) (w 0x2b3622185e48ccf 0x15c42bc82510b55 0x59e0b383d6959f 0x28b21ebc8a70b61))) (q (q (w 0x6da568c4030be2 0x96412d8197005a 0x259c11c85750b56 0x1e642e1844f15a2) (w 0x6de21c87e30fb2 0x1a642ee83fd08ad 0x15ec2d886df0dc2 0x10e425985f10bb2)) (q (w 0x1f6c4c881b70fca 0x17920dbc7e30fbe 0x6dc53647018e02 0x1bec02d862d069e) (w 0x6ec26041b7869e 0x6820ddc4950936 0x156426781eb158e 0x14ac178834709f6)))) (q (q (q (w 0x16c3e782bb036e 0x16f2260c7990fb2 0x30412e462d8b26 0xd1c26a4ad18346) (w 0x1f3c15d805b0982 0x6de0db852b0fb2 0xa9a260c44b0bd1 0x1a7c34649eb93d6)) (q (w 0x2b4e50085bc8d1b 0x179256ac12507f5 0x2a5c5164a839506 0x164422785bd0752) (w 0x16f256bc4030872 0x2b5c2ba4ad98752 0x29b41a781b70b22 0xe2c2de4ad7869e))) (q (q (w 0x2b763f28ab515b7 0x6dc2c8805b15ae 0x2b742c88a7095af 0x2b5c37d4a718b22) (w 0x6dc02d834f14e2 0x1f6c37687de94e3 0x1a2256eca9b15af 0x1a6422b4adf8472)) (q (w 0x2a0c1354ae18806 0x165421285d69507 0x17cc3f287d5084b 0x24ac2eb4ae38bd6) (w 0x26445718a7d0fca 0x11243e98a970faa 0x10e42ba844b089e 0x6dc53887e3069e))))) (q (q (q (q (w 0x87c0d04ae580b6 0x1b7c3708ae095cf 0x1b7e3ed87df1152 0x13ec0f582230341) (w 0x1f4c36f84d50642 0x11243ea89910896 0x15ec2cc85950fca 0x10e43ec879915ca)) (q (w 0x1f8c571834f0bce 0x6de02d81b714e2 0xc862018abb1599 0xf8236fc3fd1579) (w 0x175a370c5e5145e 0xb2c5374a2f921e 0x11244f74a719182 0x132c0f581a093df))) (q (q (w 0x2b3617882ba9577 0x1f3c3ec879914e1 0x131c5734a7180a2 0x29c42f48325094e) (w 0x25343ec87990b22 0x13dc2b8857904a2 0x6dc299805b08ea 0x1f643cc8aba94e3)) (q (w 0xc45374abb84a2 0x2b3c55d84a70952 0x15e402885710bba 0xaec1898799129a) (w 0x13dc3ec87cf14e2 0x6dc299805b08ea 0x1e662618558836f 0x2bc4a6c0b504b5)))) (q (q (q (w 0x29c60d6825e94df 0x1f8a540ca8104b5 0x11e255dcac10be2 0x29c05f44798546) (w 0x2fe0c68476814f 0x168a11fc18b047d 0xa841b74477891a 0x168e24685a686df)) (q (w 0x11ea2d3c48d0b51 0x6240ef447b831a 0x7860c481e083bf 0x78a0f2c18903c9) (w 0xa841b841e38312 0x169624685a486e3 0xbf22d4c48d0b55 0x122c29242fd853e))) (q (q (w 0x134e24484d28a4b 0x14a226bc48909ad 0x112c48945298916 0x244e22789fc8b57) (w 0x277a4f8c07913e1 0x12344e949df8542 0x26e60c489b893a7 0x268a326c44f0c99)) (q (w 0x123451a49a3831a 0x22a62f888a893fb 0xbb22c5c4850b15 0xa5c17542ed852e) (w 0x1636242858c85d7 0x8ba2c4c4850b11 0x60c116422f8306 0x69e0c081a68307)))))) (q (q (q (q (q (w 0xd9a116c4830a21 0xa641b243678532 0x6a60c081a886cb 0xb0a162c2950589) (w 0x61423842c3852a 0x11be0c2846e88e3 0x4fa0c2c18508e5 0x112c4b44473922e)) (q (w 0x245e22789f68a23 0x28ea4b4c48b13c5 0x1dc30749e38886 0x28d62248a8a93ef) (w 0x291251dc0d514f5 0x112c45f4a458876 0x239e2fa88e6917f 0x281a4d6c1891359))) (q (q (w 0xa5c5274a078326 0x23be4b388ee852f 0x25ba4b8c77712e1 0x6344c7496f8022) (w 0x293e21d8a7c931f 0x1be21abc29906ad 0x10fc52046f9887a 0x293621d8a4c9483)) (q (w 0x2592190c43f0641 0x1804001496592be 0x180e30180028c03 0xa2fdc5fb0005) (w 0x17fc00145fd8bfa 0x17fe317818e8007 0x63a317c631031d 0x196c148418f8c66)))) (q (q (q (w 0xa9e33182a68523 0x18722f2c7050bc9 0x1a7c30f461d8dde 0x185e32f86168c3f) (w 0x188230cc65f0c31 0x1b9c35146218cbe 0x18ce373866a8c63 0x17ea148c6e70521)) (q (w 0x1ba415345fb8dd2 0x17f636d85fc854f 0xa32dc6db0cc9 0x1afc31740038d7e) (w 0x180634986008c5f 0x184232fc6930ccd 0x197431c46118cba 0x192e32e864a8c73))) (q (q (w 0x5a301c65d0c05 0x64c00b4187830e 0x6360c680168327 0x5a0bfc17f002d) (w 0x62c00b41898312 0x19763d080168317 0x5a331c7b3002d 0x1ee400b46658eee)) (q (w 0x19ae3e180168ccf 0x5a349c7c1002d 0x1f1c00b469f8eae 0x1afe3de80168d47) (w 0x68200bc70f002d 0x3c0d040098012 0x4e00981a0801f 0x11c20d0c7a30341))))) (q (q (q (q (w 0xa6c23744718536 0x61614d818488df 0x11ba14dc47f08e1 0x11fc0c2446f88fe) (w 0x11c640887b4830b 0x11ea23fc2a3017d 0x121c4d1447b890e 0x1b9e1c389fc8db7)) (q (w 0x5fa0c6c2a30319 0xa4c32e417f8f3e 0x197640786628527 0x25a20d0c8110341) (w 0x14dc4fb46638632 0x1bbe2978a348dd3 0x199a332c77f0cc9 0x207c3354667902a))) (q (q (w 0x1a4e40e86928cd7 0x1a8a34fc75f0d3d 0x206435f46a39046 0x5e38b80168d7f) (w 0x28f2382c28b1335 0x144b7470f8886 0x1d5e026898e8e2f 0xc823afc5ef149d)) (q (w 0xaf419443218bde 0x1e7e4bf825e8eef 0x1f7c2818a9b150d 0x1e862f583350fba) (w 0x1f943f187d10a5e 0x16542c8839108d2 0x2fc2b8857b071a 0x1f923d1ca990f9e)))) (q (q (q (w 0x150c2808503145e 0x1f743ec87cf0966 0x195c3f187b39532 0x1c04363852f0fbe) (w 0x1f3c3ec82bb070e 0x152c3ef47b58fb6 0x1f8a2a5cae30be2 0x2b7c3da854b0cae)) (q (w 0x28342348573066a 0x1e8c1c28383070e 0x1f6415d8a99017e 0x3fc544454b8f9e) (w 0x1f3c05f85708f47 0x152c2f447b59532 0x101c0ba87588a97 0x1ef619185e88f73))) (q (q (w 0x15c41f9838d08d2 0xaec2a58369082e 0x2a643e780bf0fb2 0xdbc05a85728a97) (w 0x1f0e3e780bf0f83 0x1f1e00780090315 0x1cdc3bc81091445 0x1f7a0b1c17102c6)) (q (w 0x5c619a83510f66 0x1f0a3d9c4431541 0x1ed42a582b51532 0xf8407f87588f6b) (w 0x1d623e1c3fd0856 0x182c48087a302c6 0x11a20b1c8d90e06 0x2b3c214880f868a))))))) (q (q (q (q (q (q (w 0x1f3c05f82b50fb2 0x2b5a214ca990a96 0x20461d487d30f66 0x147c40ac52f09a9) (w 0x2b3c56f83451022 0x1f3c05f87d90af2 0x15ec54c854b056a 0x10a63da84290fc6)) (q (w 0x12e625c84bb1211 0x1f44506816314a1 0x2fc2bc822915be 0x1f9454c87d30f9e) (w 0x58e3da84290b1e 0x9d40cd804d03c5 0x2cc13b442984ee 0x254444d83e08977))) (q (q (w 0x23142a348118e06 0xad425d836e9033 0x15bc0a4836e8977 0x1ed42a582b502c6) (w 0x147c1a8881482c7 0x17ac2f887e50fbe 0x152c40ac7d90fc6 0x1f3c05f8a24903f)) (q (w 0x13742e949699532 0x2544497826d07c6 0xa0c312896f9202 0x1d640848a23080e) (w 0x5e40ba87790e6e 0x25a43e587d102d6 0x1f7440f858f0fca 0x17842ef857b1532)))) (q (q (q (w 0x263e300864892d3 0x25412380c7045e 0x1de409b87370e1e 0x1e5c3e6816b02f2) (w 0x174c0e684dd01fe 0x183437587a304da 0x1a1c07f82830c42 0x10ac3e187590d1e)) (q (w 0x15ec3ee87d307fa 0xe8a04ac7e506aa 0x101c141896f0cfa 0x1cdc3ac81090192) (w 0x5e40ba83a90ef2 0x25423487d102d6 0x1f7c1a884bb0f96 0x20542c787e50bda))) (q (q (w 0x17844b483550ade 0x1ed42bd81630bbe 0x152c54c87dd0ab6 0xbbc1f940958fa6) (w 0xbd41fb41638832 0xb406d89770242 0x1a240bc825904b6 0xdb42a5841915be)) (q (w 0x5c4551442b812a 0x1b043f18419056a 0x152c0b1842b115a 0x2b720b8c7db012a) (w 0x2a4225dc46906a2 0x2b5c1a882ef0a5e 0x5c42bd84bb0752 0x10ac3e884190f9e))))) (q (q (q (q (w 0x1f8c2a5809502c6 0xd140b3846882e3 0x106415a817112be 0x203a0b3c0950a96) (w 0x27c419541718832 0xaf4064877905de 0x1a7425dc3a10746 0x5ac4af44dd868a)) (q (w 0xf4439b84dd0ba7 0x10ac0b381710752 0x58c1aa836d0fa2 0x207c0b1c54b012a) (w 0xd4455d87de82cf 0x88c00441718632 0x62c55d87df043e 0x2c42c982f5062a))) (q (q (w 0x28842b8857907e6 0x244217ac7d90f9e 0x5ac3bc8a2301e2 0xdb425d8685118e) (w 0x1f4439b82f506aa 0x5c423483a907a2 0x58c2ef85e102ce 0x106454c87cf017e)) (q (w 0x284204ac54b012a 0xe1c2bc4163870a 0x112404a41678ae6 0x5c629c85e8812b) (w 0x1de217ac52d0bd1 0x12c17e4351829e 0x149a025c3310652 0x1c02215c55903e2)))) (q (q (q (w 0x1f743ef8a370d92 0x1bac3dc85ca8977 0x149e0b8809489bb 0x33c2a5c0cd0c05) (w 0xf8a342c1510cfb 0x101c07f85d1120a 0x254438147b58506 0x149e22485268f73)) (q (w 0x9723e1c0af06dd 0x1732407c0d9036a 0x15ec52a4815935e 0x4c0048976903f) (w 0xd542ba4905801e 0x25be07c8a2292d3 0x5e40ba87370eb2 0x268e2818a729337))) (q (q (w 0x96a4d7c7dd0fbe 0x2ab24fbc23b01ae 0x25da4fec627076e 0x140c40c4a0d836a) (w 0x1de451187369423 0xfd2510c16b02f2 0xe8c0788a2f86aa 0x28f611c8276946b)) (q (w 0xe8a527c8db1445 0xedc06483e112a6 0x14bc2f4495386ba 0x3e44a987d094a3) (w 0x5ac0bc87790e6e 0x109c3ac85270fc2 0x1f8c1fe84170fa6 0x1ecc3e787d90576)))))) (q (q (q (q (q (w 0x1f6415d84170fa6 0xe4456d44278f9e 0x109c3e787d90576 0x288c51483e0884f) (w 0x5e43bc873701f2 0x157c1f047b382d6 0x159a2afc5cf0f46 0x1c0c40889a90452)) (q (w 0x295607c89529023 0x29ce06c80d712ed 0x14a253dc3870bb5 0x2a1e27f8a7d83da) (w 0x1b1c2a44a8989ee 0x1de406483a30d02 0x5e439b83b702d6 0x14e43ed84b306ba))) (q (q (w 0xcd43ef85270fc2 0x109c23485e90fa2 0x266c3bc46818892 0x23643058a8b82d6) (w 0x1a043f14a918fa2 0x266c06489fc8d03 0x1cdc0b5877906ba 0x8a4471499b82f2)) (q (w 0x236434183a293fb 0x101c50d4aa38192 0x5ac3bc80f912a6 0x1f4439b81750eb2) (w 0xaec34083c9071a 0x1f8c21387cf0fb2 0x283a340c5270fc2 0x29524a9c3b70192)))) (q (q (q (w 0x5ac3ac8779080e 0x29560bc873702ea 0x27ba556c0c90745 0x295450d4abb884e) (w 0xe3429387e1084e 0x1f6415d8abb0fa2 0x1a063f186810f9e 0x111c3dec7bd07e5)) (q (w 0x14d429c87a09437 0x1e86223857d0bd2 0x1e8452aca190fc9 0x11a43e88a1b070e) (w 0x1f6415d85270fc2 0x1e8622384270f9e 0x11b44548999146d 0xb2c46049998afa))) (q (q (w 0x11ec4cc87db0a72 0x1f643e788bf0fba 0xb943ef87e30fc2 0x48c4bb8a5507e6) (w 0xfcc1fa804f0d12 0x1e841d48383071a 0x1f3c3ec82bb0a4e 0x1f4c22387e3084e)) (q (w 0x18447047a18d02 0x249c0a588c1874a 0x137c35d86b7118e 0x13543ee850108da) (w 0x1de4064852f117e 0xb94078846702d6 0x1f441f983f50e6e 0x27bc1d483830792))))) (q (q (q (q (w 0xaec3d082f50fb6 0x1f8421387cf0fb2 0x1a043e984470a4e 0xf2605589768297) (w 0x3c42f288c71441 0x2a8226ac44707ea 0xd540bc87371546 0x109c3e88a9b09aa)) (q (w 0x292c015897689ab 0x13543f146b787e2 0x174c0a586810fa6 0x143c28689088297) (w 0x47c08d897689ab 0x174e2cd85bc8a1b 0xd7436746818fca 0x11b42bd87d109ba))) (q (q (w 0x14e428187db0b7a 0x11244f785e90fbe 0xf1c21385270fc2 0x52c3e787d90576) (w 0x137654c87dd0fa6 0x1f9435dc59b0bb5 0x1f6415d842709ba 0xfca26ec14b0f9e)) (q (w 0x11a42f483230cae 0xf1c21384dd088e 0x1f3c3ec82bb0296 0x1d6420387b28297) (w 0xb12213c35d02ea 0x2a2226ec6030cde 0x3fc2af465785ee 0x101c1f0455f880e)))) (q (q (q (w 0x266c3e846cf81f2 0x238628f85dc8f43 0x1f64482499b87fa 0xd964f58364920b) (w 0x158a4f5c3fd0bb9 0x10c415d4a1b87b6 0xd541ef442f885e 0x13dc17283de9443)) (q (w 0x6dc23a853306aa 0x282e1c58a0a946f 0x172a52ac4bf0a91 0x7a41164a898a06) (w 0x15920f4c5cb0b9e 0x14cc451422d88de 0x2a6e23a8ace9147 0x14cc551c47509ed))) (q (q (w 0x16d4125858a9577 0x165c2b9458b8b62 0x1cda56ec2351583 0x3243bc416d82da) (w 0x2b7e0b781610e6e 0xe841d2809b06cd 0x2b8622682f486cf 0x1052571c1bf1209)) (q (w 0x15c220ac65b0d22 0x159a32dc3a306aa 0x2b7c1d1469193ea 0x23ce29588f293eb) (w 0xc0e186830309bd 0x6da186ca790b9d 0x2a6e3ec8a9b0562 0x7a632f86bd03d1))))))))) (q (q (q (q (q (q (q (q (w 0x14a235ec57d1511 0x13fc02d81ed055e 0x2a2629984751546 0x12a256fc57b0ae5) (w 0x115a572c4af05b2 0x103c22b4aaf955e 0x532573c1170eb2 0xb7c4794ae991f6)) (q (w 0x44c13c4aeb85b6 0xdc2577c1dd15db 0x173a578c3f70166 0x173a579c28314ea) (w 0x24bc2b383e104ce 0x243438186d312a2 0x2a6c1728a2084cf 0x3244c14a219512))) (q (q (w 0x10d60ba84349537 0x204257ac1d30a51 0x13da408c57d06ba 0x9e257ac4ff15ea) (w 0x8e412c4af783a6 0x2b7e2358ade95f3 0x29f257dc40f08b1 0x29f627b84ff0636)) (q (w 0xb942b185c509bd 0x4341fa83f706aa 0x2bf6226840f0eb2 0x1cda47ac8f50ba1) (w 0x13da57fc7d10766 0x13242534b018a2a 0x2c1626185be9607 0x2c1e1e983cb0575)))) (q (q (q (w 0x224a584c5011595 0x16fa449c38b062e 0x169c2de4b0b899a 0x2bc657883f2961b) (w 0x22b436086070a85 0x22c0708150961f 0x44608883f481c3 0x16ea303c6070929)) (q (w 0x146c2ee4b118b3a 0x2c562ce85da9627 0x12c426685430fbd 0x11e258cc5bf162f) (w 0x1b4c2b14b1b8a66 0x8dc12f4b1d921a 0x2c861188276963f 0x24120f4caa903d1))) (q (q (w 0xad40a54b238b3a 0x11e427b4b258562 0x2ca62ce85bc964f 0x2cae26f850113d5) (w 0x2c4a596c3fd0bb5 0x23fc1f14b2f87fa 0x294c22c48ff88ae 0xc6c18a83f29663)) (q (w 0x2cd618b82ba9667 0x176259bca2d0fa9 0x1f042b84b398a42 0x2cee11c86fc8f83) (w 0x17fa585cb0b0fbd 0x1dda59ec1850c62 0xa0c2af477785ca 0xe843bb83de8abf))))) (q (q (q (q (w 0x2bc259fc67b0d0e 0x29f632b8a7d056a 0x2cda5a0c1c309a5 0x10c4f64b438752) (w 0x172c2708583168b 0x1844f88350968f 0x2d2e1778af09693 0xf4c1e584210576)) (q (w 0x19bc15282c4969b 0x10404b8603052e 0xe841ef83e10042 0x14341a842978746) (w 0xe841aa83fb01e2 0xcbc01582bd00c2 0x7b40ef42a58652 0x14362e982ba86a3))) (q (q (w 0x1be038806f12ed 0x1c649a867105d9 0x25fa176caa90b95 0x1252337c4cf0986) (w 0x16e42fb84b10582 0x158c2b4857b013a 0x9242c6409d88da 0xaea2c6c5630ad2)) (q (w 0x27449a45f78b36 0x1f343eb81e89553 0xe441c388be83d3 0x1f7c28182ec969f) (w 0x22b437585bf0986 0x140c5a342ed8fba 0x1bac3e687d70976 0x1f7438189dd115a)))) (q (q (q (w 0xc0458b4b478fbe 0x2d461a18458962f 0x15945a9c22904b1 0x125c0d185bd0af6) (w 0x1b4c4fd846d0962 0x1f742df87e1121a 0x181a5aac7db069e 0x5c45aa46078732)) (q (w 0x1040384b439686 0x29f617b8a7c96ab 0xb125abca530a8d 0x2d661d183a10042) (w 0xcba14bc35d052d 0xbec27f8b5b8092 0x123c5934b5d8a6a 0xbc45804b2785ca))) (q (q (w 0x2cc35b4b018a6a 0x14d445f83f70d6f 0x2d2446f4b5f85ee 0xd5407880b30742) (w 0xbdc29a88bf07ee 0x2d862be85ce91bf 0x1512453c8a708ad 0x197c0dc818f0a0e)) (q (w 0x15fc2c085b5092e 0x2b5c259833d066e 0x1e5c3e687d70fbe 0x22b436e86c108da) (w 0x6e63ed890d13f6 0x1a544c8845514a2 0x1f843ee87e3115a 0xa9e153866c96c7)))))) (q (q (q (q (q (w 0x1f541a7817116c5 0xac4219466d9686 0x2cfe1ae8b3e9687 0xd7414b8b2707bd) (w 0x2c9e343867b09b2 0x6dc5b1c36b0575 0x1f3c16582c712ee 0x12c42a24b658fb2)) (q (w 0x1f2a5b4c5bb16cf 0x1b642c44a039406 0x7416245898cbe 0x2db62bd87c096d7) (w 0x1f2a5b7c0b107e9 0x1a0c32d4b71903e 0x196e56b88d90af6 0x6dc15d836b1419))) (q (q (w 0x2d9445184af0992 0x11d454482f105f6 0x283629c87d90f9e 0x936126837d0b11) (w 0xdf62e885cb066e 0x172a2c4c34f0fb9 0x151a126c5d1049a 0x1bac52b824d066e)) (q (w 0x1f7428188ad0d82 0x1f940b887db069e 0x156c3ea87cd0fae 0x24e459b87df0cda) (w 0x1f8c59b83a90cda 0x19b42d689908cdb 0x19b652887d5166e 0x10aa4e0c3471381)))) (q (q (q (w 0x14bc15d834b099a 0x2a2611189048857 0x144c5758a0b0575 0x2d9608380709417) (w 0x1a3419b8b7387c2 0xc8451883af0756 0x1f5c1ae8a2d11b2 0x113c3bc87d50f9a)) (q (w 0x1f843f2844b0fa6 0x13643ef866d0fa2 0x204413387ca96eb 0x1f441ae87e30afa) (w 0x24d404e87da84cf 0xcdc17482ed07c2 0xeac34689a913f6 0xc8451883a9075e))) (q (q (w 0x28b446c8703121a 0x1f343eb8b750fba 0xd7422787790f2e 0x1f843ef82670fa2) (w 0x19b422587d30fca 0xc040f4409d8faa 0x22b41908a310dd6 0x1d7c1d483af0756)) (q (w 0x1f441ae853f09b2 0x112c3e987e50fc2 0x19b43ea844f0ef2 0x2aa41f041e9813a) (w 0x26a44fd82e705d2 0x1c0c4868a310d1a 0xeac58287db11b2 0x1f743af83a9075e))))) (q (q (q (q (w 0x1e5c3e687d703d2 0x1f841ae87e50faa 0x19b43e8844b0fa6 0x26443af409d813a) (w 0x1f4c3f287d5013a 0x1f9204ec66d0896 0x7a622587d30ebe 0x12541cc8b7307bd)) (q (w 0x197c2a086a5030a 0x24bc4fd8337049a 0x1c0c486832112a2 0xebc1d58a0d0fb6) (w 0x1f343eb84d903d2 0x1f9422787790fa2 0x1f7c2ad844b0fa6 0x1bac1be41e98b5a))) (q (q (w 0x28b41d788ad0642 0x16b40f487dd0a06 0x1de43e887cd0fae 0x112c3e987e5089e) (w 0x28b20f4c7df0ab6 0x7a60f482679322 0xd2c2668b090ab1 0xbb634b892f036e)) (q (w 0xe8c08480c114b1 0x19ec1768355149a 0xbb63f284570d2a 0xf7c1f0830116c9) (w 0x15ac58082ba86fb 0x13340db85bd0b22 0x1f3c17683a90b7e 0x42427542ed8fb2)))) (q (q (q (w 0x13ae1aa839b14d2 0x1ac430182c10375 0x93432f866909b6 0xf8417382e90206) (w 0x1f6c05f84eb07be 0x1bac34689fb160a 0xeac45688d9121a 0x1f7459b83a9075e)) (q (w 0x1f5c3e785ad05da 0x1f442f387970f9a 0x1f4c3f2844f0ef2 0x7a429f855b0896) (w 0x99c3ea866d013a 0x1ee41be409d8faa 0xeac456869508b2 0x1f5c26c8a2d075e))) (q (q (w 0xe9a0ddc35d0f9a 0x1a143018147003a 0xcdc17481030cd2 0x1a3422c83df07c2) (w 0xeac34a860b0d06 0x28b445688d9075e 0x1e5c3e687d70fba 0x1f440dd87df06ba)) (q (w 0x115c59386948377 0x11e4580850c83d3 0xcd447984c3099a 0x1f3c456869508b2) (w 0x7a41d489910fb2 0x1f843cb87cd0a26 0x197c36c424d8fa2 0xf7c2c682e704cf))))))) (q (q (q (q (q (q (w 0x2364381868d1352 0xeac58287db08da 0xea41d88991075e 0x6ec12687dd145a) (w 0x1f343eb87e106ba 0x113c3bc87d10bce 0x6ee2e1844b0fa6 0x2642126c3830ba5)) (q (w 0x28b4176c3a91272 0x1f54336809d0376 0x3c40848a5e813b 0x138452b8b448377) (w 0x1c0425d89dd0d8e 0x1f343eb846d0e06 0xdf63ee87df0a06 0x249c1d28b6b1305))) (q (q (w 0xfc0a743a7921a 0x7360e6810509c6 0x24d4319867d074d 0x1024229833d0cd2) (w 0xb2c19943a7881a 0x4544ca897700de 0xfdc57884790166 0x2d7c45f82f714fa)) (q (w 0x28ba26dc44b0a6a 0xb143e583a115ce 0x24d400081cd0c66 0x1f5c22d833d074e) (w 0x10241fe87970f9a 0x100c3e9844b081a 0x1a5428187d5013a 0x2364341860b115a)))) (q (q (q (w 0x2642000c70313ba 0x41d48453161e 0x136c3ee837d0a06 0x10241fe87df0fa2) (w 0x1d6420187d3081a 0x1f843ea809d081e 0x19ec46f40018fca 0x116c3508695118e)) (q (w 0xff45af83350faa 0x13020e6c44b013a 0x27420187d30a5e 0x600087e50faa) (w 0x1f7c28183431031 0x57c38842c58fba 0xfdc17b8ae1058a 0x1f4c1fe844b021a))) (q (q (w 0x103c3ac80010ef2 0x1f543f2809d0806 0x27744d48afc858b 0xbdc3ee846d0e06) (w 0x103c3ac810d07ee 0x100c3e983fd0896 0x1f6a1bec7d5013a 0x43bc837d058a)) (q (w 0x12ea000c7e50fc2 0x14e414d82a505ca 0x1a0c305844b091e 0xdb408842c591b2) (w 0xcf433082c48223 0x22b434a845b066a 0xbd43e687d70fbe 0x156c2068409039a))))) (q (q (q (q (w 0x1f4c22580010fa2 0x2743ea87e50806 0xe8c064816c858b 0x1b20b6c3f506aa) (w 0x5b4078814f007a 0xb940af84e30ef2 0xd9c15e82c10656 0x24d403786110cee)) (q (w 0x239c19e87110cd2 0x1f343eb87df0a06 0x4442ad840d0812 0xff420787590896) (w 0x277446c86830c16 0x1a5422d83350e06 0x40e687dd115a 0x1f9404e84030fa6))) (q (q (w 0x1f543e882c50fb6 0x1a140828a0280db 0x27c45a480290ef2 0xafc198866900c2) (w 0xe8c1d080c1057a 0x57e3cb87cd0fae 0xc114803d1509 0xd9c15d867902ce)) (q (w 0x53c15e82c90136 0x1f2c3bc8331029a 0x3c408b810d1692 0x640af835507ea) (w 0xa9417c82ef12ee 0x116c19a806d0a5e 0x236434a860b0d06 0x1f6c0e680bf115a)))) (q (q (q (w 0x1f343ec87cf058a 0x156c20684090f2e 0x112c00081110fa2 0x100c3e9840f0eb2) (w 0x2741fe87d50fca 0x140c3608b188007 0x10ac15d87df115a 0xbdc17783690fba)) (q (w 0x1f643e783f707ea 0x8ba036c44b0fca 0xf4137826d04fe 0x2404066814f0c06) (w 0x23643818a690c16 0x25dc3bc80190c96 0x45c08a810d0f96 0xebc334806d01e2))) (q (q (w 0xc1d484531322 0x42ad87d10222 0x10343e987590896 0x1f94201840f0812) (w 0x1f543cb87cd0fae 0x6ea000c09d07fa 0x53c47587cb046e 0x1b60df84ac8007)) (q (w 0x18403980030ef1 0x13e417d81de8007 0x144c4f5407389ee 0x4461eb845a821b) (w 0x1ba08ac33d097a 0x18cc5ac40038006 0x1a0c36b406f926a 0x5b62bd856682bf)))))) (q (q (q (q (q (w 0x30412d8229165a 0x1bc4ed81148377 0x1f343eb86950cf6 0x73624783ff0802) (w 0x180a0efc5130bb9 0xf943bc8097020e 0xcb419882e5089e 0x8415e86690006)) (q (w 0xe8419a833d0e22 0x1a3422d88e70746 0x236434a860b0d06 0x14d408687df115a) (w 0x43cb87cd0fae 0x1f5404e83ff0802 0x1f4c3f087d106ba 0x116c19e806e84ff))) (q (q (w 0x22b446c86950d06 0xa963e687d70fbe 0x27d2162cb111209 0xcd422d86950cf6) (w 0x1684290890486cf 0x131459682bb0bba 0xff43ec87cf098e 0x2cb42d0890486fb)) (q (w 0xb1c0df81f10576 0xdf425385590952 0x14e4152836711c2 0x41fe87d9091e) (w 0x10143ac83ff0802 0x1f441ae87d5013a 0x9fc23d87d30fc2 0xba430143678f9e)))) (q (q (q (w 0xafc04c86691656 0xe8c1d085690042 0x1c0c34189dd1352 0xd9c3ed846d11b2) (w 0x1f343eb827f0fba 0xffc20080010f2e 0x1f441ae87d5013a 0x1d6204cc7d30fc2)) (q (w 0x1f5404e840502de 0x1f4404c83b30e6e 0x2c0a04cc7d50fa6 0x5c213fc539058e) (w 0x2621b3c0990896 0x279426f43a78982 0xff41aa83f305ca 0x99c2c643d788da))) (q (q (w 0xcf41eb856306fe 0x26a422d83030372 0x22b4381869513ba 0x14bc3ee87df08da) (w 0x1f543e687d70a6a 0x112c00085c3013a 0x1f841b387db0132 0xc6415d4099874e)) (q (w 0x1b64303858c8373 0x26441d883af0cbe 0x170c3e687d70fa2 0x1f6c3f0846d0752) (w 0x27744d489fb0606 0x1f742368703121a 0x2641bd83a70a6a 0x1f543f083670fb6))))) (q (q (q (q (w 0x241204cc001013a 0x2b9412884a70382 0x6dc2bc8571058e 0x9fc02d41b788ea) (w 0x1ba02dc475156a 0x73422d833d0d3a 0x6dc02d83550fc6 0xff43e687d7091e)) (q (w 0x1f7c59783ff0802 0x2740008099021a 0x12dc0d3405b8faa 0xe7c06784950936) (w 0xf92037c3dd029a 0xcb430182e5020e 0xe8c15e82c1019a 0x18c40c2806f0742))) (q (q (w 0x19a449a80030c72 0x239c19a833d0e22 0x1a3447c89fb08b6 0x2364486860b0d06) (w 0x156c3cb87cd0fae 0x2741ff84010132 0x1de402d87db0faa 0x13642f4844f0fa2)) (q (w 0x43e9810d0fbe 0xa6c2724003813a 0xd5c49a803d0c62 0x53c22d80cf067a) (w 0x182c47c89dd14d2 0x236438183db07ba 0x1f343eb87df054a 0x100404c855b0f2e)))) (q (q (q (w 0x1f743ea809d07fe 0xf622787790fa2 0xaec48282c700d9 0x148459685950b2e) (w 0xdf43ec87cf0ab2 0xaec2ca8b2c80b7 0x1f643e7805b0696 0x264247803d1336)) (q (w 0x1f8a01ec09d0002 0x16e2bd858f15ae 0x12c42ac85211511 0x165c02d87e30b62) (w 0xcd4596857b0b1e 0x243447c889d08b6 0x42f4803d11b2 0xc3ea809d0132))) (q (q (w 0xbb404c40038fa6 0xe3ea80030002 0x22b436089e50a85 0x41fe87df0966) (w 0x2743ea87db08a6 0x2745968000807b 0x16c01e87e280db 0xf604c80010b1e)) (q (w 0x1b2037c2b50a49 0xc29c852f007a 0x16ac35b83f28007 0xa01ec44b05de) (w 0x1b629c80038982 0x239c086ca530a91 0x16c2ed41858686 0xbb4001805b8a5e)))))))) (q (q (q (q (q (q (q (w 0x1f54000809900da 0xe8a000c09d07fa 0xd741d0400386ba 0x2664a7800080db) (w 0x283a04ec57d15ad 0x25920d3c0c906ba 0x1f4419480c9057a 0x1f643e78a0105de)) (q (w 0x6de3bc83a90892 0x6da0e6c35d0f65 0x1841e8873702d6 0x6de22482ef065e) (w 0xafc2c180c51231 0x1b42b183a30042 0xf443e8873706ba 0x1e5c3e687d70752))) (q (q (w 0x845b385be8043 0x1b4c36382e905ce 0x243438084bb0d06 0x43f0846d11b2) (w 0x1f7428185390fb6 0x26429787df0a6a 0x10d423440218fca 0x149c15783cd04ff)) (q (w 0x2c9409684490042 0x1f4c3e787d90002 0x1af450d84ba8043 0x14bc3ef846d0afa) (w 0x24bc48686d30fa6 0x1f6c01087e30e06 0x1f9429a87dd0a72 0x2db456b429b8132)))) (q (q (q (w 0x2fc2978b250752 0x26429a87cf0a72 0xa6c3f080210fc6 0x149c157827f0002) (w 0x4b4224829b0fc2 0x1f3c3ec8001164a 0x9fe20c8af08043 0x2743f1429b9402)) (q (w 0x1f643e783a90536 0x840008449164a 0x1f8423684bb05ca 0x14d43ee85390fb6) (w 0x27604c852f0fca 0xb3c2df8b17168d 0x106435e814b0fc6 0x1b1c04e846907fa))) (q (q (w 0x1c0c38084bb125e 0x4b422487e108da 0x1f3c3ec8001164a 0x1f7428185390fb6) (w 0x26429787df0a6a 0x27601083d90fca 0x1cdc32d80c91541 0xf341e787e30fa2)) (q (w 0x1f3c29c80bf0752 0x149c04c85350a5e 0x172a152c001013a 0x26bc497828316e2) (w 0xff420e87590e06 0x8404e82a508d2 0x1f7405f87df0a06 0x26429a85390a5e))))) (q (q (q (q (w 0x2c9409684490fca 0x863e787d90002 0x12a04eca910001 0x2743e940bf85ae) (w 0xb5c575804a813b 0x282c05f404b855e 0x286205fc52f055e 0x1774292819b0b46)) (q (w 0x11a45a5841b1402 0x8404e841b16be 0x1f3c3ec8b25025a 0x1de2152c0010892) (w 0xd7c39b87d11536 0x52c16b833100c2 0x11a4152852f007a 0x4b4010809d0836))) (q (q (w 0x11243e787d9164a 0x52e000816b0002 0x52c04c853900b5 0x27420d84690752) (w 0x2c94224812d0042 0x63ec87cf0002 0x2412010c5b70bb5 0x15642908223162a)) (q (w 0xc6c2ec40218042 0x1f3c16f85b70576 0x16ea02dc38b0fb2 0x8402d85590baa) (w 0x17d43ef85f30fc6 0x17da04cc5ef0fca 0x13342ee85db0a3e 0x170204ec7d90f9e)))) (q (q (q (w 0x148411189050b3a 0x87c591414b8ab2 0x133c2a982a58bb2 0x1f8c04c814b8296) (w 0x1f942fa87df0be6 0xe342dd40998bde 0xe4415d42cf8576 0x154404e83170bb2)) (q (w 0xb9e3ec87cf05ba 0xa962aa82230549 0x1f7c2f987e30132 0x1f542f787e50bea) (w 0x87c11182c48133 0xba62cb85d8858b 0x16c15d831b0ab1 0xe2c3ec87cf017e))) (q (q (w 0x17cc3f1852f0042 0x17d43ef85ef0fca 0xb9c2cd85ba8043 0x841a3834b0576) (w 0x17cc3f187d90f9e 0x17d43ef85ef0fca 0x2fe17385c08043 0x52c1a3834b0a19)) (q (w 0x1f7c3f2852f0042 0x17cc2fa85ef0fc6 0x8600087d90f9e 0x7360ba81cd0eb1) (w 0x1f942f68a510fbd 0x249c55642e78002 0x2a2c0b586270ef2 0x1f4439b87e106ba)))))) (q (q (q (q (q (w 0x1f4c1e683d10a4e 0xbb61d480210faa 0x1f4c29387a10fc1 0x843ea82ed0fc6) (w 0xc0c297804a8607 0x1f8c2f887df069a 0x843ea800105da 0x7343e8404b85ce)) (q (w 0x1f541fe87d30fc2 0x12c23489390042 0x73617380210faa 0x249c1f187770749) (w 0x324312862712a2 0x3e43e883b71516 0x5ac29787370ef2 0x1f8c2f887df02f2))) (q (q (w 0xff42168759039a 0x12c3e9800108d2 0x73601087d505ce 0x4b42f885d30fc5) (w 0x40e6834d0fbe 0x1f3c17387d90096 0xb12010c0210faa 0x8fc12d404b813a)) (q (w 0xb9e05a8370839b 0x1f7c500852f036d 0x1f3c2f785ed0faa 0x16c16241b78fb2) (w 0x1f942fa87df0096 0x106c2938b4a8097 0x1f541e68a01078e 0x1f3c0db87e50096)))) (q (q (q (w 0x12e01080010fb2 0xb3a02dc3451401 0x1f7c3f28347013a 0x16c3ea85f50bde) (w 0x1f3c02582db1126 0x2862025c0010fb2 0x14bc01e82bb071a 0x1f643e7841b069a)) (q (w 0x27609383f4807b 0x26b42cb89df147e 0xbe400389051432 0x193c04181f10446) (w 0xf416f82d70ab2 0x2d7c0b5817502f6 0x1f7c20d852f069a 0x17ac2f887d50fca))) (q (q (w 0x402587e30be6 0x153c162403d8042 0x1f7c3f2804b8296 0x17cc2fa85ef0fc6) (w 0xaec2cd80be8297 0x1f7c3f283470696 0x1f3c2fa85ef0296 0x17b458540bf8fb2)) (q (w 0x105c20c87e50576 0x1f643e784690836 0x1a020a5c0bf0faa 0x4b41a687df0bda) (w 0x1f3c05f87d50296 0x106c4f740bf8fb2 0x17c43ea87e50fbe 0x2fc3f185f30bd6))))) (q (q (q (q (w 0x860008021007a 0x179c00084610131 0x17d4536403d8042 0x176204cc0210002) (w 0x109c3f040bf83e2 0x1f7c26184cd012a 0x111c3e987d10132 0x8400085ef0faa)) (q (w 0x25601e87e50b7e 0x1f7c04a82a50095 0x29b201ec03d0132 0x8401e87e30be6) (w 0x12842f440018002 0x103c47a84568043 0x17a429c8b40807b 0x28dc3f0404b85be))) (q (q (w 0x140c24787dd052e 0x70c2a284d30a02 0x42f087970f9a 0x1f8204ac4b10fbe) (w 0x1b1c04a4099952e 0x1a5434d867b0d0e 0x1f443e98a3908ae 0x17842db804b0896)) (q (w 0xea43ea87e50002 0x70c26b404b85be 0x169a025c04b05be 0x52e2dd8095871a) (w 0x6de4b38a971279 0x52a14bca9704b1 0xa960b982270336 0xd3c3ee85031595)))) (q (q (q (w 0x103c22b8697125e 0x1f7c2f082a50eb2 0xb1600083a90fca 0x151c167c5030b11) (w 0xd0c473869b0d8e 0x178416282210e22 0x41d487e50fbe 0xd0c5ab88e6858b)) (q (w 0x88410e890485db 0x1f7428182ed0e22 0xb142dd8593069e 0xea43f287df0bc2) (w 0xb1602587d50002 0xa92181c40f0619 0xa961c685a7032e 0xc3614b81b715c5))) (q (q (w 0x16ec0b082a50b26 0xd1e05580da854b 0x5a412c825b005a 0x944113827702ee) (w 0xc321a5c1970336 0x1f2c1a585a7089e 0x1a5c49785cf0506 0xa943ac840f08ae)) (q (w 0xea43f280010bc2 0xb142dd838d0af6 0x2422152c04b0faa 0xcf425f8585050e) (w 0x15142e585d1066e 0x1a5c363892f0a8e 0x103c12084570d36 0x5cc10e8759120a))))))) (q (q (q (q (q (w 0x1f5c17687110442 0x42f087970f9a 0xea43ea82cf0483 0x12cc45042c58fc6) (w 0x102414485ce859f 0x98431784d50cb2 0x24bc44e85b314aa 0x1a6c34b86990d8e)) (q (w 0x1de41a188e7051a 0x5bc0b087110e6e 0x1f343eb812f02e6 0x15f408a850f0f2e) (w 0x60a144c0010bc2 0x11bc2b1856506b6 0x18142ff86a70c8e 0xa0c25f830d89aa))) (q (q (w 0x173c2d888a9050a 0x1a64461892f113a 0x103c22b86950d2e 0x15f408a82890eb2) (w 0x17843cb87cd0fae 0x45628785030002 0xa5c144c1bf044d 0x6de0b98161036e)) (q (w 0x179c45183251545 0x98c0bb8736864b 0xcf41a184d50e22 0x16d42a485870b0a) (w 0xc943ed84b31152 0x1a6c34c86c7113a 0x6dc3ac840f08ae 0x140c3ee81150fc2)))) (q (q (q (w 0x1f343eb82410a02 0x1f7c00085e10f2e 0x178418141b78752 0x68c2358496864b) (w 0x6dc162434b8ae6 0xa943f187d50fbe 0xc32025c7e50096 0xa1414184bf097a)) (q (w 0x172c2d888a9050e 0x17842be85cf0d7a 0x1a5c49786951186 0x8b20dbc699113a) (w 0x24d426a86310486 0x102420684bd0a06 0x16cc2d888a90b9a 0x230c2f0857d0b9e))) (q (q (w 0x227434b892f0d2a 0x4542e5422d8d32 0xa9600085e10afa 0x178425f82630b69) (w 0x1f4c0f487e0858b 0x241422585930fa2 0x1c4429a821d0bd2 0x140428183430fba)) (q (w 0x12c40e185450a92 0x1e5c3e685bf0b7a 0x178422b869b0d8e 0x7741e441e98002) (w 0x9d413b825b005a 0x140c54b82970fba 0x1f8c15282410fc2 0x1a5c497896703d2))))) (q (q (w 0xa5e00085e108ae 0x298c510844d0fa5 0xa9425987e10fb6 0x140c3ee81e90fc6) (w 0x1c441a182ed0a92 0x1a1c3ef829702d2 0x24bc34d86c70d2a 0x42f084570d2e)) (w 0x7a63f287d50096 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(1,103367400751576146292432918),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,128108608602279),(21,1071978771065159815),(30,316950432973853928303956033565),(37,76171182081802643811581998),(45,9187505493132019638466),(54,103367400751576146292432966),(55,1080994218402029740),(56,262473514573386303199385239562),(57,71939794188743396533059756),(65,589326561757566965828688150662),(74,1135041812513890484),(76,6604718091592251465774),(78,4503239691824393495605553306681482),(82,121508115734677),(83,116560246309013),(95,16980541613),(112,47525417897482564647562625252078002190),(134,1589841044790116432),(136,316949224343213745701196070992),(138,28913244509138626988291850432234061870),(149,981886983952629915),(150,1026944424327389378),(159,15033679967),(164,14161428627),(165,9298280542513307263156),(175,3039575),(177,133605831188693),(179,133605831123122),(182,1666466560019677234),(184,1892574),(191,80273610948643),(193,1378133375302656018),(194,38689795660256485818695697),(195,873790146729820294),(196,873792345753075846),(197,873796743799586950),(198,124804368777350),(199,14905419600110310195234),(200,873791246241448070),(201,873797843311214726),(208,107214464712872),(211,2332709864653637165282656061169678),(212,1324114368224616454),(219,3936251688831021646868733900778557884997058589),(220,8744783628215627874498),(221,13651730088478953324567),(230,1089973376485867666),(239,139104396075228),(240,1053944579064430763),(241,1053937981860438154),(242,1053944578930204810),(244,623994323613933559339903811630),(278,32245773834903729331148669626335220712184117264418),(279,1378164161628233746),(286,73450914385104509913620614),(287,1089973376486105234),(288,3529448792619387492780829777264686),(294,139104932765907),(307,13761721485134651785282),(319,73148314121437762396201162),(324,1080959579624628368),(328,1751934893556088862),(329,80273610948675),(333,41377130276498258431201094587790213314),(339,12064621030353373036610),(353,1468220762355195910),(354,113643491664796120766554137),(358,569519823360473813782172385414),(359,38690090862213657396969552),(371,133055135768755),(372,139104530301109),(373,1486237360156401674),(374,38689795678270884328177681),(378,16175128798),(382,1053962173263995018),(385,316950433269001833483308859421),(392,589328375662890811122643386510),(400,4612122917624391122975),(402,309520072249205630018213347357),(419,711653963477475462),(420,2535581007247608269365023877750798),(421,108207863961089858591326311),(423,1925342),(424,1067455377946534026),(427,2028466291749516060052333485178886),(434,2312442308819152052944432278290450),(439,119860996235410),(440,133055135768722),(441,1013396787711590534),(457,8929278060856559296542),(522,2515266406971510306941989988876316),(528,9335079443522806939842),(530,1139544312227045589),(532,1053945129290055854),(535,9335079443521531822237),(568,125903880405126),(569,1008886590477484127),(571,1135043461982863572),(572,16242229475),(573,133056612294850),(575,15705358563),(585,2535581007247903430780451551420442),(604,20106703344301110340738612848971055138),(617,1080992019110232232),(618,20771479616325677961960456857401491490),(619,1117024664621220008),(622,252561531298705554139634548742),(648,120960977617035),(658,1080994218401956012),(660,1135039063399170220),(677,1012661248707141040212998701062),(687,517286693199637728055689100903967705489437),(709,7627107077052457967525339046019156),(721,1117027414004367540),(722,1135043461982863540),(723,1135041812513849524),(724,1135043461982617780),(725,139102919434394),(745,139104932790485),(754,237503102304318),(763,76473745672681269380055234),(764,8781686129059389620358),(765,14499438098204019736582),(766,14647012050793696149510),(767,14315123789751604543522),(768,14942159955973048975366),(769,15089733908562725388294),(770,15089887040847405711394),(772,16711876777),(773,3514655),(774,3547451),(775,8781708621216587301003),(778,3514641),(779,3547409),(780,3547417),(782,3416349),(783,3514653),(784,3547421),(785,3383583),(789,4722789855321559089166),(790,136905506881717),(794,1004405532986228875),(797,3383599),(800,3481903),(802,3547439),(806,111063963394207),(811,76171182144862937690104012),(814,80273610948709),(815,14942313105852063088706),(817,130307833077932),(818,711649014735487006),(819,1035908187906162790),(820,15052993570294320398402),(821,1089951383434608754),(823,9187564044322335940742),(824,3187019),(829,3383639),(831,12655042948649678766168),(833,3514711),(835,3383643),(836,123707541798975),(838,3514715),(840,1666414333284737106),(841,1080944184179867760),(847,702641815480746012),(849,1116972981198831736),(852,5030631862443535623144077128941598),(853,3039591),(854,104575551798932479471476767),(855,3481959),(857,1661887643309064234),(858,32342381664412427180392462),(860,10403102867),(861,139104932823253),(862,940873120095347694268727517276),(863,1053922586415644778),(867,3481969),(868,3481963),(871,104576695506072249255059485),(872,9298275992726473170974),(873,3449203),(877,131406874820783),(879,8154037394664548073534),(880,38689094629935189986885658),(883,136355885244595),(884,1058442130840871051),(886,316949224343254281396377288766),(887,132506252296327),(890,38689094625415645897154582),(892,316941969902780279295553617942),(893,122607224176686),(894,126455783997608),(895,139104933011692),(896,233105055793214),(897,228707009282110),(898,94905289007684416478355482),(903,3394610777814538117142),(907,999913479908745355),(922,684627416971264024),(939,73148793799839022436278411),(943,563003285842886718),(972,9187564047075276284112),(974,837749804301860922),(975,8486304010308852826246),(977,94905288935628472513347613),(979,98967590600790),(981,981864992377716826),(983,1008886590141939808),(986,316950432973840415854866948125),(990,999920078253867217),(992,1099011914909565140),(993,119860996235415),(995,68915929865480813025755282),(996,1135006073687965820),(1025,13087522911),(1031,15503450247),(1034,13614273655877214765116),(1039,133605830910069),(1095,196819561537603),(1096,196819561537571),(1098,1071978770662498446),(1099,3383655),(1100,9150621011627119288416),(1101,12550815771),(1102,3449209),(1103,3088753),(1105,1094503917638443206),(1106,38690238350587407786033181),(1107,13909421545661928276056),(1108,13872496542763753201752),(1109,2892063),(1110,227057741840446),(1111,38690090862203211029659704),(1112,194072393007166),(1113,4722803383716452892734),(1114,3088743),(1115,3383611),(1116,8855473062466563088465),(1117,5829819707767476854814),(1118,316941063171404971190765568031),(1119,129207382008018),(1120,6937173411010628383534143615713295),(1121,3383667),(1122,202868486029374),(1123,3547423),(1124,8781708627814261244046),(1125,16308986006),(1126,11745280135),(1127,11745304711),(1128,1661862350514634766),(1129,12550750235),(1130,16308986026),(1131,8855419025868775497821),(1132,235304079048766),(1133,157788509290558),(1134,2482463),(1136,139104395952333),(1137,1458199),(1138,11946606631),(1139,12987016787982040104977),(1140,15034171487),(1141,86441664500193498298048526),(1142,11142315339769518088206),(1143,91280762353413126405472270),(1144,11179150281119902154766),(1145,1139543212648366288),(1147,80273610948694),(1148,3514721),(1149,10589007612394208985168),(1150,14631026783),(1151,316941969976585272188461465626),(1152,3416379),(1153,2580767),(1154,810743601982406702),(1155,1134987379708313724),(1156,2028448957264014187371642338213922),(1157,8412728729038447321282),(1158,230906032537662),(1159,9335079445721964413122),(1160,999920078253826202),(1161,114362766712991),(1162,8264857497636577525856),(1163,91819892490375),(1164,2028448957264014187361744988487686),(1165,4543802020340210759924652889391200),(1166,123156980031534),(1167,138549069316191),(1168,122060556427459),(1169,11585361456711785209882),(1170,16980418780),(1171,3449175),(1172,2810143),(1173,8154037394664548139070),(1174,2892119),(1175,3416445),(1176,1121529912374952103),(1177,138550545711150),(1178,14315123807345938333762),(1179,2072805),(1180,139104933011672),(1181,8634085096041432768608),(1182,12550815917),(1183,12550815883),(1184,2892079),(1185,1589804756476674062),(1186,123157785337914),(1187,67706745750898610778406958),(1188,96217939001494),(1189,1818799),(1190,14161199251),(1191,1949921),(1192,3416411),(1193,299609902473925768393041059854),(1194,138546787516462),(1195,136354475286653),(1196,1117015863494451230),(1197,136354475286641),(1198,257522661479598424338324570134),(1199,95668115595310),(1200,126457260597382),(1201,15369224287),(1203,102266259619903),(1204,134156727500883),(1205,127558852591791),(1206,1071983716652630158),(1207,86441553801714655652192281),(1208,52896629638821512430960670),(1209,130857387450534),(1210,13208413754460270542886),(1211,783706608773414958),(1212,136350046027871),(1213,8265123215508995563547),(1214,3468199575932683599886),(1215,1035923583082487942),(1216,8486340030308973068315),(1217,4722789855321559056398),(1218,136355549806721),(1219,12550840490),(1220,2040037),(1221,12550586515),(1222,12550611091),(1223,11326598117525976858630),(1224,1116988371609788462),(1225,9298167939323382202461),(1226,1080987070167130256),(1227,3383659),(1228,309521584070648513799190675530),(1230,67707926414583520707149968),(1231,3039601),(1232,15200693644016407478328),(1233,316950433158366405037593706556),(1234,2028404384168011861222355525255174),(1235,1630414672786972770),(1236,3416435),(1237,1860050425496748082),(1238,128654538793098),(1240,8781650092562366709895),(1241,14020628948305098670140),(1242,1071952929991278727),(1243,67707926288481080732336224),(1244,128655344099466),(1245,139104664518869),(1246,2580783),(1247,9150422825756194070571),(1248,1085492868750647490),(1249,3121467),(1250,114852675792886373586575389),(1251,8781708647058667782286),(1252,1071985919098216587),(1253,129207650312287),(1254,13577380161131920498705),(1255,13577312602189237837841),(1256,9039913523944877555868),(1257,1117027414004408500),(1258,96217871548446),(1259,139102986346675),(1260,8264852992934283698191),(1261,16979501149),(1262,3416427),(1263,134706416476306),(1264,8892402622298599243918),(1265,1288079525166702614),(1266,16980344941),(1267,15975159623998677336106),(1268,122060489121946),(1270,247615211787412703327658983434),(1271,132506252443864),(1272,87420973473838),(1273,114852675792884724251983932),(1275,16308756627),(1276,13577380167729594327120),(1277,3449191),(1278,417815),(1279,999913480042897543),(1280,9187505493132019597506),(1282,126455515504774),(1283,1035927432044331142),(1284,136903694885065),(1288,38690238422652149052342334),(1289,8966135555399117086874),(1290,1058467972921295046),(1291,106390194929471084095528985),(1292,139104597319899),(1294,10589007612394208985176),(1295,2596388618048186536242780907454486),(1297,10551929457416385806361),(1298,133605831098555),(1299,12147933331),(1300,2842911),(1301,316950433453550339013697060920),(1302,4722803383716721393726),(1304,4612122917624525439038),(1305,1071983718934585510),(1306,6937133796325314169927653866561558),(1309,11342651527),(1310,16308986010),(1311,134702725243050),(1312,316941969755170284161674199062),(1313,10551960980964509982742),(1314,12765709902292852490266),(1315,96218677321870),(1316,589326561757566965829292245136),(1317,1071978771064774795),(1318,38689205310399632647012378),(1319,38689094607401245508583449),(1320,1974494),(1321,3023201),(1323,111225898279994892151955529),(1325,1071985919098437771),(1326,126455783997574),(1328,11946647699),(1329,15772475614),(1330,38689205319406831901589533),(1331,1085498367583994025),(1332,4722789855321559089174),(1333,106390195037559124554121241),(1335,1728659),(1336,97867877499015),(1337,783713756471443502),(1338,209465555796030),(1339,38690238436163497690366014),(1340,14056995498251604688984),(1341,139102986608851),(1342,623994928667427484913911972059),(1343,1228839),(1344,1458311),(1345,38689094494810157191938074),(1346,38689094494809606832078874),(1347,623994324130726197704858894538),(1350,1121527164602957993),(1351,16712007769),(1353,13023824688490857316366),(1354,13356023943),(1355,1094473127419953215),(1356,1925345),(1357,38689094607401245508575246),(1358,16175161566),(1359,972861642084778119),(1361,8966189606292300816586),(1362,134706483585174),(1363,136904701575337),(1365,136905573966035),(1367,316941969976585270539126980630),(1368,136905506963637),(1369,316950433269073898775002185808),(1371,94904034426425421198606367),(1372,11585230852322524217370),(1373,1094504467595583690),(1374,4722803383716721328190),(1375,6420115518126182506542),(1376,1139544311555596466),(1377,8855486620552901755047),(1378,75264487744119319828168871),(1379,136905506832565),(1380,16712007797),(1382,8670996651920387014850),(1383,76171477315282266889027794),(1384,319511),(1385,9187577552375861838018),(1386,8191340772507713495179),(1388,16712106073),(1389,136905574031573),(1390,139104530219189),(1391,133602609111139),(1394,1071983720075436198),(1396,2596388618048186500213983888490518),(1398,102815746990219),(1399,129205166907531),(1400,8929224051753676865738),(1401,316950433268988321583170281501),(1402,623994324130717185556325417147),(1403,129205167038618),(1404,16308986022),(1405,106390195055573523063504925),(1407,783709904556466222),(1408,132506923581645),(1410,136905372786904),(1411,9187505488733100589209),(1414,9298280542512233480372),(1416,139104932921525),(1417,139103993299117),(1418,139104932823221),(1421,133056947904739),(1422,38689906390261073732845630),(1423,102815478497427),(1424,12550840474),(1428,139104932790453),(1432,13614273640482575450192),(1433,1067475172176052429),(1434,8412710709691464351938),(1436,139104597450925),(1437,1094501165839007912),(1438,282282369181081190045405478946),(1439,68626223045590196864723267606886940759),(1440,131957033582792),(1441,8265136760399987286172),(1445,8929224051753676865741),(1446,5132066197011861538537759328190617),(1447,134705946779861),(1448,106390195001530327535157265),(1449,1359923),(1450,262473514573386303199385239579),(1453,8781650092565789499531),(1454,1058470172145877131),(1456,114852675792889122835365948),(1457,73450656207258018903507091),(1459,1657452764567838828),(1460,13577925168706454691948),(1463,8191345281055679996051)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1247297,get4 s1247297 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1247297 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4214bc0ff07c1 0x5dc57f42a58766 0x1524186c3430e22 0xd362f0869b0d8e) (w 0x12c41a6830d08b1 0xc3600085e10b7e 0x1b1c1a6c4b10a91 0x135414285ce86b7)) (q (w 0x15242a384bf0b5e 0x1a6c34b86c7125e 0x1d64388834308b2 0xf0c39b816f02ee) (w 0xc343f183b9077e 0x17843cb87cd0fae 0x12c3ef81e90002 0x9020f4c7e50faa))) (q (q (w 0x16fc3f183c3022a 0x7ac3f082270386 0x45c13b8279152e 0x5bc0b0873712ce) (w 0x103c3e9875902e6 0x1f7c00081e90806 0x12e02587d50fca 0x45601680af030d)) (q (w 0x6220f4c1d704f1 0xa0c2e84241809a 0x4040828602861b 0xd7e08b8278820b) (w 0x15c21b3c4051499 0x11d41bdc38d0706 0x9fe13f82ba86fb 0xfca1cfc9b9041d)))) (q (q (q (w 0xcc21d3c3f70166 0xe0c3e143af8102 0x99e133858a8707 0xee62da88b50931) (w 0x2a1a1dfc1f10bb9 0x9d21e4caa308ea 0x53a1e7c2790162 0x17a21ebc0f90886)) (q (w 0x16fc3c943db8872 0x1c144e189f2884f 0x10e4528442b8506 0x11be21083f4886b) (w 0x158a24cc1a303f9 0x191424c449b8d56 0x177c36385448933 0x27e40e588d08977))) (q (q (w 0x131e2df88988983 0x2cd2266c0ad0315 0xb541fd83f7070a 0xf6e29e83da85ab) (w 0x83a26dc1b304b9 0x1932275c189030e 0x9b2286c29d053e 0xd3c4294527937a)) (q (w 0x154608f89b68a87 0x15560fd89bd04d1 0xd4627f835109ed 0xb5619982d5065d) (w 0x9744bf81970399 0x27e4529845c8ab3 0x160e18d84328ad7 0x15ec2c4c8150a89))))) (q (q (q (q (w 0x162e2df85bd0962 0xb0a2c6c98910d9 0x159a14ac295054e 0x19140fc42a79352) (w 0x16be12885d88587 0x14a1a8c52b06a1 0x15522e0c1ed03e6 0xf6c48e45558bc6)) (q (w 0x181e1a788308ba3 0x1d84141840f0692 0x10f409f843902c2 0x91448443498ba2) (w 0x1174137826d0776 0xfcc1fd83fd01e2 0x18462c785ba848b 0x2bc0ae462f86e2))) (q (q (w 0x93431746318236 0x163c2b8424d8c62 0xb9435a846d106a 0x12cc41b824d048a) (w 0x15c01980350962 0x22c4e78547061e 0x185447c86c10112 0x18f4321863b1202)) (q (w 0x20c441781cb03f6 0x1cfc1a7853908fe 0x5840b285e90ec2 0x1e942f185df0872) (w 0xd0c21e882b1002 0x4fc4a283491072 0x2262e8843d11d2 0x1332045ca3d06e1)))) (q (q (q (w 0x35c47b424581b2 0xe14045424d81b2 0x93417c8ad507ee 0x4840ae808b81ae) (w 0x23a409f84390112 0x29bc1fd4089887a 0xc9c2f4430f8872 0x55421c830f064f)) (q (w 0x4fc044807d08e6 0x10e41a7408991d2 0x2240b487188693 0xfda044c43d027e) (w 0x18be56a8371070a 0x57421e81210115 0x48404480610872 0x17a045c8e9027e))) (q (q (w 0x5a40b0831d03de 0x7ac0f041ef827e 0xbe41fb81ef00a6 0x22c47483db049a) (w 0x18421c815d087a 0x181c26c813f0112 0x1172044c43d0872 0x1814334840b0776)) (q (w 0x151c25b84b50a0a 0x18ec47c86c1139e 0xa0447281f90c86 0x9bc136822904fa) (w 0x20043d285e30bbe 0x72c1a1843d1056 0x190453f81f883df 0x20bc0f7824d8ca6)))))) (q (q (q (q (q (w 0x10e40e585e90a72 0x54c303843d0bc6 0x1cfc38c808901e2 0x5840b281690ec2) (w 0x10f404589450872 0xb52044c13f0ba2 0x23a421c85351396 0x17642bd88a88117)) (q (w 0x89c31f81f1113a 0x14fc0d181bf03f2 0x17642e0852483df 0xbe41fd86e704fb) (w 0x36406b85ab0316 0x97412c815902a6 0x178c2d683b703de 0x202c29f85d107b6))) (q (q (w 0x5a40b287431052 0x17a429c8851069e 0x22421c88e9027e 0xdc42c7827c83df) (w 0xbe41fd83f7070a 0x36406b85ab0316 0x97412c815902a6 0x163c11f427d869e)) (q (w 0x1c06c85d904b6 0x89c4bf819b03e2 0x14e40b4827d037e 0x7bc42c827d8bd2) (w 0x216c1a788530396 0x10e40b087650506 0x174447483db027e 0x994044880b0a7e)))) (q (q (q (w 0x1f4187847283df 0xc3e09f88e902aa 0x174421c81cb0a85 0xc9c187431d8112) (w 0xedc454430f8872 0x15ec2c78859064f 0x27cc1b8885b0ae6 0xff41c2885108fe)) (q (w 0xb541fb83fb0a72 0x36406b87af05f2 0xc3c045815d10a6 0x24bc44e826d01e2) (w 0x8a431e863f1202 0x177c21c855503f6 0x213c2e888e90bc6 0x1d0c0f788291016))) (q (q (w 0xc74044813f02ca 0xf6c1148a5c8117 0x7c4292430f8a72 0x17c48d445d8bb2) (w 0x17e47483db03c2 0x176442c857b064d 0x16ac02f85c104fa 0x227437589f310b6)) (q (w 0xc3c1348651116e 0x35c1fb87af07fa 0x177c21c815301b2 0x14fc47483db0bc6) (w 0x7bc13288291016 0x5943a1816902c2 0x22c030831d027e 0x14e4428853510a6))))) (q (q (q (q (w 0x934136405f8112 0x10e402f815d01e2 0x4fc0f785d10bc6 0x17a40458061063a) (w 0x68c5a9405f8872 0x191430681f904d2 0x97412282588117 0x245c06b87ae848b)) (q (w 0x9b411480f104b6 0x7e431e890104d2 0x17442f182450346 0x4fc0f780891016) (w 0x23a402f82f9063a 0x4544a687ae80bf 0xfd417c8245122e 0x224405843907ee))) (q (q (w 0x17c4a2813f0242 0xe141b841ef91d2 0x35c11c82f915aa 0x93612e8259048a) (w 0xf6c2f485391409 0x202c0f7824d122e 0x17c4a288e90242 0x17e21c813f0112)) (q (w 0x17c419843d10a9 0xb244f0405f886a 0x29ec23740898a5e 0x4fe4f482b1083e) (w 0x96c12c80d91409 0x93616c896083df 0x17a136c5030b99 0xc3e47e827d82d6)))) (q (q (q (w 0x6a62fd86370351 0x269218ec2d712c1 0x159202bc05500ae 0xc5427f432788da) (w 0x3dc3b643db89f2 0x13e220fc7f90f1e 0x1792237c52b0a2e 0x14dc307447393ce)) (q (w 0xa3c0a28098896b 0x3c004866a8133 0x844004450590d2 0x8443e34517842a) (w 0x243ce4555842a 0x29322e0c7f3001e 0xd7452645d18762 0x170600985c08bf7))) (q (q (w 0x1e24004800f0cc9 0x168a303c7890026 0x1774307c5d90722 0x18ce06a825e8c63) (w 0x2c4a2d9c8a70b65 0x125a307c51b0c1e 0xd742e84637912e 0x26ec2d145d18bc2)) (q (w 0x10143b945a58b4a 0x4643d746398806 0x152231fc7ef023a 0x178417646479662) (w 0x17841b3464b8bc6 0x193629d85e886cf 0x193e3f784050eb5 0x12b2328c12104f1))))))) (q (q (q (q (q (q (w 0x74413c46538a66 0x1d8c207884a8cb3 0x15f443e465b8c72 0x1cb42be87288cc3) (w 0x178c2f085b28cdb 0x1a2c36985668b67 0x19e633f80028cef 0x19f62f185e1155d)) (q (w 0x2322340c31b0a49 0x15ec4b446858a6e 0x1a9632d89928d3b 0x176a353c5030f19) (w 0xbb2340c5d90d02 0x108421946ab8786 0xe442178317121e 0x16f416f8ac28d63))) (q (q (w 0xac456246b58b76 0x1ade35a85a7071a 0x9da36cc5ed0a89 0x1dde1288a3f009a) (w 0x151231ac1b30c69 0xc5c21947a18966 0x176435885dc8f67 0x1ee61ae87808d63)) (q (w 0x1e323e6c5130bb1 0x45c1fa48119532 0x126e24d8494902b 0x1e0a40cc1cb09c1) (w 0x6bc30348938806 0x228623a85710b26 0x164c453ca8d0c0d 0x2d7245ac4750a66)))) (q (q (q (w 0x8d445348c98896 0x11d429988b50ae6 0x19941788b62914f 0x229c0f681d51546) (w 0xb2c29987890efe 0xdac33248a7858e 0x13fc1ed82fb0576 0x14cc3c4877f114e)) (q (w 0x229e16382cb08ea 0x228430384cb0951 0xaec1788abb0a3a 0x229c2b885910b26) (w 0x11d429987890efe 0xed45aa451d858e 0xe841ef83e1075a 0x172c375867b0d0e))) (q (q (w 0x23f40a18755080e 0x1df41b680b30f06 0x2ce1aa87810f0e 0xeb633288c906dd) (w 0x2a43e0857b0165 0x1e5456783ad06da 0xc6c18f83190a32 0x1e3c55d85f10a02)) (q (w 0xad417f8b0105e2 0x1e4c23a84d90f12 0xec433f83a08153 0x17ac4f787850806) (w 0x2ce29987950792 0x3fc1d0c1430ea9 0x144c3c785f1150a 0x1143bd89670166))))) (q (q (q (q (w 0x71411e81db009a 0x199417d8abb09fe 0xe241b5878311fa 0x14cc3bf835506d2) (w 0x8a41be81630f02 0x181a059c47502ce 0x13fc1e481ed14ce 0x8f623a85331576)) (q (w 0x14a43da81f30741 0x19921b5c7950a02 0x165411e82fb0476 0x59c05985710b32) (w 0x14743c980a90576 0x1e243bf82cb058e 0x96a054c2bd08ea 0x131415d40b3846a))) (q (q (w 0xabc1e4423d8a2a 0x164c2cb823d09ae 0x181c11a857302ce 0x1dfc02881d51576) (w 0x14cc25781c10f12 0x75605488a308ea 0x2a425781151549 0x1dfc0ea84750a66)) (q (w 0xdf60da8664858f 0xb1c2b943a1816a 0x14cc25781d50742 0xdf2163c0a908ea) (w 0x15e21bec4af0476 0x14cc0ea837d058e 0x181a0eac0a908ea 0x12bc0e0851b15ba)))) (q (q (q (w 0x75427c80a91146 0xdf2163c53308ea 0x75427f80a905f6 0x16a42b9853308ea) (w 0x12bc0e084d70562 0x14a40cd80a91146 0x75427c82c707b6 0xdaa1d0c53308ea)) (q (w 0x8e43bd837d009e 0xda41c4830f0f06 0x16440b181670ae2 0x17b41d084c90576) (w 0x228c3c4877f0f1e 0xb941ed84f90152 0x11d429981d509fe 0x59a0b1c2c70f2a))) (q (q (w 0x11bc11e8607046a 0x7043c4877f02c6 0x13e405488a3095e 0x2a6299847503aa) (w 0x28041e382391695 0x304131879304b6 0x1b3430c80e301ca 0x18143bd80330a8a)) (q (w 0x4cc14382850506 0xea43ba87890efe 0x1e0c0bc873108d2 0x10441a08669080e) (w 0xc243be81750eaa 0xcd40bd870b0f0e 0x3940de858907fa 0x17b430b8619011a)))))) (q (q (q (q (q (w 0x4d409985c90b8e 0xcc2038783088e 0x12dc0b8878a8067 0x17b401986cd0a8a) (w 0x1e0c22385c90f1e 0x1b2c2a34033880e 0xd0401a808d0c2a 0x1cc401986050cd2)) (q (w 0x4d4143828502f2 0x1df43ba84130822 0xea43c785ed0f0e 0x179c19640338b92) (w 0xec421340358656 0x17cc446408d8752 0x962071c95710b6 0x14e426940e5830e))) (q (q (w 0x26443ea41338a5e 0x1ff41db8738826b 0x6f616e84d682c7 0x1e020eac5310bd1) (w 0xb1e3c9823d876e 0xcae42783b10b19 0xcb61d883b70e85 0xcb43a883b310b1)) (q (w 0x20a41e1873e86d7 0xe261b5883706fb 0x9442b780b5047d 0xb742ab84d2816b) (w 0x46c08f81868743 0xed60ab85e8875b 0x1e542a484031661 0x16f42df859d0962)))) (q (q (q (w 0x1e141e183430f26 0x4ac303878f02ea 0x17841d483b50e62 0x84410d82150bc6) (w 0x1c2a095c265051a 0xa340958219076a 0xed612882588257 0x209a095c53d0255)) (q (w 0x1d040b5883b0766 0x4ae146812b0f06 0x46c08f88cd11ed 0xf261d9878102a6) (w 0x46c08f88cd0e69 0x1542208c73102a6 0xf243c28153119a 0x14ec4b643c98822))) (q (q (w 0x104e223894a8823 0x4ae146812b0792 0x1e021e4c1b101b5 0x12de3c284278766) (w 0x104e14687310826 0x104e209844d1295 0x57412e820d0bd1 0x8440d08554841b)) (q (w 0x24c2262c251042a 0x86c35b44d98422 0x2824198451b9312 0x93410d8ac30412) (w 0x9640d980d90b7e 0x35c0ac8989098a 0x4ac1c485bd041a 0x4a095c3a902d6))))) (q (q (q (q (w 0x9442c7823f0422 0x82426c851a8413 0x97412d81b304a2 0x16f4095815b042a) (w 0xea40b583891312 0xd0c323412b84ca 0x86c3c782190e16 0x83625b87308413)) (q (w 0x162a25bc5e10a91 0x12dc16880710a06 0x173c37986c70752 0x1541bc89d50bc2) (w 0x4dc14b83e300b2 0x1bac31086870272 0x101c14185cf0dee 0x1e1c3be85e30bc2))) (q (q (w 0x15ec146875501fe 0x2b411f40558962 0x181a02cc25d04b2 0x167402c81ab0422) (w 0x16fc02a87950b1e 0x5d43c183a90b7a 0x104c106817b0e16 0x156095828d04ca)) (q (w 0xb1a038c5370bd1 0xa34095873100aa 0x5ac15287d480ab 0x99402a89670e6e) (w 0x4ae0b280558516 0x1e4c106c3b10f01 0x181c2ce8794854b 0x8541048211081e)))) (q (q (q (w 0x2343c984b10b7a 0x5bc3aa87810762 0x17841d481790f0a 0x259c14680550bc6) (w 0x2bea02ac2650256 0x5bc38587550686 0xc7c02e412b82ee 0x88c10f860680bb)) (q (w 0xc0af85688413 0xe84198415f86ba 0x35c4c542c7849a 0x7a608e81e886f3) (w 0x104e1d485bf0711 0x7a41bc850d030d 0x12241ea85b883d3 0xace159848d0572))) (q (q (w 0x2dc114857b04a5 0x24bc09b826b0b9e 0x2de141861d1202 0xde633480690c05) (w 0x11ea25bc5a10575 0xa8c36d447b8546 0x13660f88662898b 0x1e6208ac2a10229)) (q (w 0xcb41be451b8a5a 0xdf622186ac865b 0x1f1a28ec5ed13f1 0x112c1a745518026) (w 0x16262f58b608adf 0xa2c9c5ed13e5 0x121c3ab40038882 0x166622186ce8b2b)))))))) (q (q (q (q (q (q (q (w 0x12a2e3c44311d5 0x66c307404b80be 0xa6614c83648c0b 0x4fa1b2c5ed0855) (w 0x262435a413f8572 0x183e2f886ec8857 0x2aca30ac5eb1455 0x11144a946198bda)) (q (w 0x120e24184d48c3b 0x29f2176c5f505d9 0x17bc18144d58a6a 0x69e22181a68607) (w 0x12e216ac44b05a9 0x17b42b544b98902 0x4462f981108ad7 0x9fa323c5f30d55))) (q (q (w 0xf1c14d427f888e 0x4ae2fa812a8537 0xb1a331c445149d 0x17b42c542c78a7a) (w 0x22e145808a8b17 0x154233fc44b1429 0x17d452b45518342 0x171e14685c68d57)) (q (w 0x195a036c44100d9 0x17c435e46578a6a 0x135622584d48d5b 0x4aa14dc4470535) (w 0x17b4260412b82ca 0xb1e52382c68983 0x149235ac441167d 0x1044c746bd83da)))) (q (q (q (w 0x25c06582490306 0x15a42b183e107be 0x178c236835d0006 0x13c1f682fc8083) (w 0xbf63f985c08493 0xf7e0b385a90ae5 0x49e0028007024d 0x17ea2d4c35d06cd)) (q (w 0x1b3e20285c181fe 0x170602a85e10b81 0xa0c2f185e10079 0x35c513403d80aa) (w 0x8fc003897e8db7 0x1bce013825c8ddb 0x9623abc07b0cc9 0x178c192434b8696))) (q (q (w 0x1e660d9842a864b 0x15de1aa846b0aed 0x36a3dac0510bf1 0x10142e047c781d6) (w 0x1f543f087d10fa6 0x36a2e0c28b0eb2 0x1e6412e47f3800a 0x228e2f1895c9143)) (q (w 0x229e2548ae509ad 0x22d63c2817b0e15 0x22a4116824b1679 0x4a116c699113a) (w 0x12cc446424b8db6 0x17841dc48c990f2 0x2336202871a8773 0x178c141857d0605))))) (q (q (q (q (w 0x11244a548d180aa 0x1014225878291bf 0x5cc03a87550662 0x239c22b83350e16) (w 0x1b9415e88f908b6 0x178c2f085b50772 0x14f42598055051a 0x1e0c22583308773)) (q (w 0xcd4385840500ea 0x116c4738457057a 0x1b9444b88f912ea 0xa342f185e10dba) (w 0x18da03ac53d00aa 0x140c2878695045a 0xa0c207803d08ae 0x12cc02a85e30bc2))) (q (q (w 0x5dc45d8548807b 0xb1434d87310d8e 0x1d4207803d08ae 0x1df402a85e30bc2) (w 0x12cc14687870eea 0x614385403d8772 0x178401e875502e6 0x12cc14680550bc6)) (q (w 0x1d61328688807b 0x12a116c57f0cd1 0x113c0b842c582d6 0x1621dcc26512ce) (w 0x5ac3ea450f837e 0x1a2626185ba8c6f 0x1f8c2dd854f0bd1 0x7bc11a87e111a2)))) (q (q (q (w 0x1f9414183250af6 0x1d43ea83b900aa 0x88c48281610eb2 0xa2c1328967043e) (w 0x96c06c8a06864b 0x17a42a685d904a2 0x87c11189050772 0xc94145826512ce)) (q (w 0x1f603e8088864b 0x113412d82350b81 0x58403a832502b6 0x259c10f8223120a) (w 0xd5a03ac28b04ca 0x3640e64089857e 0x1640df897f000e 0x1f8c58885bb0b1e))) (q (q (w 0x1b1c2a484b10966 0x1c441a188e70d36 0x17843ea804b02d2 0x9944b380550bc6) (w 0x1d43ef83b90fb6 0x9944b3816b0516 0x9140d8818680eb 0xa2e20288fe839b)) (q (w 0x364275432581fe 0xc9438d43b981ae 0x7340b082f90e12 0x1542f185e10496) (w 0x143439082150422 0xa3403a82190e16 0x864385891305ca 0xcd403a828d0686)))))) (q (q (q (q (q (w 0x143412581cc864b 0x84410a816b109e 0x228a125c32500ea 0x21440d182d7098e) (w 0x3044148717058e 0x1444a48411041e 0xebc4898a4b057a 0x1dc0b5844f0a7a)) (q (w 0x1d402a824b000a 0x1d5a125c325066a 0x1fc4d842d780fe 0x237c3c243af8a7a) (w 0x1d414683250496 0xc964a580748497 0xb5c263c23304b1 0x8541088607040e))) (q (q (w 0x96a2e0c28d00ea 0x1aa2372c5bb04a2 0x96c0d182510856 0x92c29f85e104ba) (w 0x854108860709b6 0x1e5238bc075051a 0xbec179845d007a 0x10ac33280350f26)) (q (w 0x6c41288233057a 0x1c5c3c581a3040e 0x14fc26d825d04b6 0x1d410a82110c0e) (w 0xa3419284490f0a 0x11542008356807b 0x1b2c33d88f90746 0xbce2f185e10d82)))) (q (q (q (w 0x12cc3ca8b110f25 0xbcc2a4851d0962 0xafc01a82fb0f1a 0x1542f082bd0582) (w 0x181c3c387750496 0x1e0c03a82150422 0x170406087810896 0xc942248785007a)) (q (w 0x1e52160c037051a 0x1aa420184b11622 0x1542f086f91146 0x844303824b0a7e) (w 0x6cc3c581a3042a 0x1e4a179c28d00ea 0x15243c884b3158e 0x1a6c33d86c70006))) (q (q (w 0xb0408a88e70d2a 0x17840d9878b05e6 0x1c2c12580550bc6 0x85410886070432) (w 0x1e0c224878500ea 0xa3419287810896 0x239a08ac03d0182 0x1e44001867b0d2a)) (q (w 0x30408a8259046a 0x1e143c18781007a 0x178c19284490896 0x181c10c870b00aa) (w 0xa3403a82150422 0x178c2f0845a807b 0x8cc1b9411580aa 0x136c4b58259005e))))) (q (q (q (q (w 0xb0610886070366 0xb02179c23504b1 0xf429f81bd051a 0x176a160c075042a) (w 0x8d41a5432588ca 0x15ec19286d10f22 0x1b1444b889d0b62 0x1e2c25985490d82)) (q (w 0x92c02a85e10582 0x1d410a82110c0e 0xb061468793007a 0x225c1d18577092d) (w 0x15243c086c10cf6 0x68c0d9878b0966 0x8d412d82590182 0x92c02a85e30bc2))) (q (q (w 0x1d410a82110c0e 0x16c2192c28d0f26 0x22741d184970aba 0x1b04362867b112e) (w 0x1e2c25985490f02 0x178c2f081a30366 0x1e4c125807500aa 0x4521a5c0c1051a)) (q (w 0x115614687850496 0x11ec01784b50cc9 0x12cc3c588a712d6 0x115434d86c70a92) (w 0x17041a582590466 0x844303824b0bc2 0x14f410a81bd0f26 0x1d401e853f0582)))) (q (q (q (w 0x4521a5c28d0f22 0x12cc2a486cb11f2 0x17841a584db0f16 0xa343c287930496) (w 0x1e2a08ac0750582 0x9642bd81b3059e 0x1e4c08a8235064a 0x181c12580550bc2)) (q (w 0xa3403a82150422 0xb6c07583d4822b 0xe842cf85bf08ce 0x96c12c81b30f32) (w 0x181c29f8115007a 0xa3403a82150422 0x152452984548583 0x16ec2de84b108ce))) (q (q (w 0x178408a82c104a2 0x85410886070496 0xf601e828d00ea 0x45627c83db0a51) (w 0x145c007801309d5 0x84410a81a10497 0x3c00986668583 0xb3e10a82110a2e)) (q (w 0x2400780130d45 0x35c35c432590da 0x1417d85f88697 0xee41a589488743) (w 0x7362868081039a 0x20a21a5c50305d9 0xf6e42b883b0006 0xf62f4844f0079))))))) (q (q (q (q (q (q (w 0x115641a857d1071 0xf603a853d0079 0x16c22ec99507a9 0x2b9445385bd1226) (w 0x34c128823508f6 0x83c02884db04b2 0x25cc03b86e9001e 0x85443382450366)) (q (w 0x25cc10c821b0422 0x16e01e80750366 0x1de2f185e10515 0x17e2145c1cd00e9) (w 0x16c1458005009e 0xa2e03a8081089e 0xbe442280ff00ed 0x17e442a876d05ca))) (q (q (w 0x3641dc816b02c2 0x204286828b02ba 0x16c01e8055089e 0x1d429e80750436) (w 0xa3403a803d13aa 0x15622383f6807b 0x8c402dc2230aa1 0x1de10f898900eb)) (q (w 0xa2e104828f1209 0x1992146c0ab04ed 0x36a1dcc977051e 0xa34275c259005a) (w 0x86c4b3823104b6 0x15de07c85d08a2f 0x145c073877704a5 0x964146802d0772)))) (q (q (q (w 0x86c4b3823104b6 0x1c055879e8a2f 0x170620d85dc8b3f 0xa2a2fcca610251) (w 0x145c10d821f0446 0xf7c0d7847e8517 0x1cc40bc87848a2f 0x2ce2354c3b70762)) (q (w 0x16ca290c5210b4a 0x120a2d9c3c3081e 0x6fc57c44838682 0x15f443746b99676) (w 0x1412365c86d10d2 0x4c35189070afa 0x1ba63658009001e 0x2400780130319))) (q (q (w 0x8c42a846f9890e 0x3c00981868e2f 0xe1c2d347578342 0x221c2be8882870f) (w 0x228e10089868f3f 0x12cc2b2899f0a89 0x11a245dc5e108da 0x4a2177c2ef1402)) (q (w 0x23461e78279009e 0xa8c14f82ab15e9 0x3d4079860291cb 0x3d6224832e81e7) (w 0xcbe2f083430a8d 0x87430387170851 0x1c2a474c2190442 0x1a6c363832f02ee))))) (q (q (q (q (w 0x1e24474432f8a06 0x178c2f08b5091d3 0x23d6110860691d7 0xcbe19785e30255) (w 0x1c5a47fc1dd04e9 0x11e4553890983e2 0x13fc3c988ff0472 0x77417d83b109f6)) (q (w 0x1e2406a86650f02 0xf43bd898d0752 0x296c1dc49138a6a 0x6cc0da849f03a6) (w 0x1e4c0e086b70e2e 0x170c3c083b1011a 0x8c411c85350f12 0x96c12e803d0ef6))) (q (q (w 0xf43bd898d1226 0x4540d784788773 0x13da489c2390e2e 0x2bdc0f8804f0b2a) (w 0x8e43c485c31226 0x244e01e877b03ba 0xcbc3c6853f0771 0x4a21dcc7850e62)) (q (w 0xf644c6827711fe 0x1cc401e877b025e 0x245e2b7878291ff 0x1cc4197878d11fe) (w 0x9740da86b691ff 0x14cc489491b81aa 0x8e43c485c30d6e 0x244e01e877b0462)))) (q (q (q (w 0x3043c08003122d 0x246c332891304ba 0x1a540db867b0f26 0x8c411b879108ae) (w 0x1e341dc88ff0472 0x178c2f0853f065e 0x1e2401e877b0b86 0x1e143c387750efa)) (q (w 0xa2c3c7432f8e62 0x9ca197c32f0773 0x5bc39848ff8462 0xcbe19787551237) (w 0x13f248ec2310aa9 0xb9427ec4fb1636 0x3c408b8783148a 0x151c3c6850104f2))) (q (q (w 0x1a6c34386c70a3a 0x17841a184590d2a 0x1dec145878f0bc6 0x88438b4945807a) (w 0x5cc385494d843a 0x1dec11c894512a7 0x1e244a64945807a 0x25140be803d0ef6)) (q (w 0x251619780dd0f0a 0x255e01e82750ef5 0x2ac13d4945928a 0x8dc530827692bb) (w 0x1ab24b2c03d0ef6 0x178c2f083c314f2 0x24f40df860692d3 0xf43bd82590852)))))) (q (q (q (q (q (w 0x70c547864a92db 0x23a43c987170e16 0x8e43c8896903d6 0x140c3c4803d0ef6) (w 0x25b4145878f0f1a 0x192e3c2832f128a 0x12c40da8a950ca5 0x178445485b10f16)) (q (w 0x2be4016825a92d3 0x1c5c12d496d8472 0x263e01681ad12eb 0xecc33e835d122d) (w 0x263c12e80c10f02 0x74c332896d0f22 0xf43bd864b03ba 0xcbc4a289650f12))) (q (q (w 0x294c28e432f8f0a 0x19f61a184590c97 0x1e2448bc71704b1 0x8dc4ae8b1e928b) (w 0x73c29e820f05ae 0x2ec0b9822685af 0x94c146838f01d2 0xa2c01e877b0c0e)) (q (w 0x3ac1a3827281d3 0x1dec12d80e903d6 0x16ec0e085bd007a 0x3a6145842b036a) (w 0x1e1423384610105 0x1c5c10e870b05da 0x128c0e081b501d2 0x178c3c4842b0942)))) (q (q (q (w 0xa2c3c7803d0ef6 0x20e2dd85bd0752 0x1e0c2ae89a704fd 0x36c00183a30016) (w 0x19ec4cb83c70f02 0x151417686c10f0a 0x178c2f087890a06 0x3a61d480c10f22)) (q (w 0x1e1419785c505d9 0x3a43c68a6308c2 0x3a607583a90bc6 0x134c07485d90f29) (w 0x1e3c2bd85bd05be 0x57c3c140e98962 0x13ec235878107de 0x178c531853309f2))) (q (q (w 0x1d52139c3a90182 0x172c2e681750066 0xbb43618785125e 0x9cc3c685030a8a) (w 0x178c2f0853f09a6 0x70c16f83a90962 0xf43bd827903e2 0x1dea019c79103d6)) (q (w 0x1c2a139c03d05ae 0xa2c3c7894d0066 0x25140f885d90f2a 0x8a457c87890386) (w 0x16f412e803d0ef6 0x8dc074870a8067 0x97401981f1129a 0x1dec3c48af904b2))))) (q (q (q (q (w 0xce1398195007a 0x13844cb86c10db1 0x1e3428183930966 0x8f611e873081d3) (w 0x9ce2f185e114d5 0x9fe0e988d50c09 0xb5e01e88d50ef5 0x168a1a3c3b70005)) (q (w 0x1be340863100de 0x23421e3cb330a49 0x44332446787da 0x166c56d455d8016) (w 0x115c1cc87808b8b 0x1a3447c849507c2 0x159436a86d70d5e 0x1e442f185e10726))) (q (q (w 0xd0c08688ea8733 0x1c5c3c7821d0e16 0x17843c48aa70986 0x16fc258803d0ef6) (w 0x4341cc878a821b 0x8a446a85bf0962 0xd9a086c03d0ef6 0x13f408683a90f72)) (q (w 0x1e0c18d85d90af6 0x108415d875508ce 0x9d43c88789085e 0xff41e7855d01e2) (w 0xf43bd827911aa 0xe4c4d5410d8b8a 0x119c22b84fd0d2a 0x9e42f185e1025e)))) (q (q (q (w 0x9d411488d50f22 0xd9e1fe803d0ef6 0x17541b3813d0ea9 0xea416f85bb0af6) (w 0x43401e877b04f2 0xecc54f87308733 0xd9c09286650f02 0x175409e87550866)) (q (w 0x16fc2de82e10af6 0x2941e7878b0732 0x1dec13c82750462 0xabc22885c5007a) (w 0x25340be40a5821a 0x16fc1e9813d05c3 0x114408680a50992 0x1dec13c82750f12))) (q (q (w 0xb6401a40a5807a 0xf3402385bf05ba 0x243c21688d10252 0x1e2405287850836) (w 0x1dec1e7855d04f2 0x134448440a5807a 0x148c0e18716821b 0xb6601e877b0f12)) (q (w 0x16fc16c810d0575 0xf3c2ae82750f12 0x2942ee85db0b36 0x1492086c03d0ef6) (w 0xf4c17042d989fe 0x1dec22882750f12 0x102c4f642e1807a 0x138422b8043080a))))))))) (q (q (q (q (q (q (q (q (w 0x1b2447c86ab09be 0x159436a86d70d8e 0x14643c7878d0726 0xb8415d82ff0a3e) (w 0x17843c3877d0f12 0x9d411487910bc6 0x166c2bd83cf0aba 0x2942ee85010bb6)) (q (w 0xf43bd88d50f16 0x10e08683a90eaa 0x1402389610069 0xc5418c829b0252) (w 0x10c3c28a01079a 0x235413c8789021a 0x2942ee83cf0aba 0xd2021c03d0ef6))) (q (q (w 0x263c12e8027005e 0x1e2418a85230632 0x1bca086c03d0ef6 0xb6c2df40298052) (w 0xb2401a429b85ba 0xd7433b83e48593 0xa6c164878105ca 0x199408682bb0052)) (q (w 0x10c1af81130f06 0x23543c885e30f12 0x9e407882750452 0x15ec2ee83cf0aba) (w 0x1dec05285db0b36 0x28cc0dc4043807a 0x6d401482cb006a 0x10143aa81130cca)))) (q (q (q (w 0x1a341f283e105ca 0x1e0c1ae85670dae 0x112422587850f02 0x178c3c485390bd2) (w 0x1574078803d0ef6 0x17742bd859b0086 0x1e4411480a50bb6 0x235413a8279079e)) (q (w 0x36a021c03d0ef6 0x2bb43aa40a587a2 0x1dec3c2832f081e 0x8c42d3410d807a) (w 0x235404a41b98472 0x28fc01e877b0086 0xb6e01e877b0b76 0xb760da828b0855))) (q (q (w 0xa2c01981c30c0d 0x16dc16e82590462 0xce16d803d0ef6 0x43216ec03d12e2) (w 0x1e5412e82dd014a 0xb7601986650086 0x96c28189130f19 0x1e3c1e880db0106)) (q (w 0x10c3ca866f021a 0xb7401986650b6e 0xa2c3cc403385b6 0xb7416d80330b6e) (w 0x6c410889448067 0x169a041c03d0ef6 0x134c51f82b105ae 0x1dec29d85bf0b7a))))) (q (q (q (q (w 0x134a16bc043007a 0x9d40dc82b10c6a 0x10c01e877b0bd2 0xa2c16b80830cca) (w 0x16f401985bf0066 0xcc30440838066 0x432041c08305af 0xbc33280db02f2)) (q (w 0xb6e04180430f2a 0x1e0c3c0835d07c9 0x1b5c17283ef0d1a 0x11ac23d856509f6) (w 0x9e407882db095e 0x1e4412e857b0bc6 0x25140f8822915f2 0x9640dc82b109a6))) (q (q (w 0xf43bd80430b7a 0xb5c14580330b7e 0x112408642db8bd2 0x235435b81b50cca) (w 0x1e2416d85e9130e 0x10c3ca803d0ef6 0x4ca041c0830516 0x181c49e81b90562)) (q (w 0x16fc16b8083130e 0xf43bd80330b7a 0xf43bd83cf0086 0xf41e7877a8067) (w 0x20e29b84fe8087 0xee2086c5031175 0xb5e01987930966 0xb6e01e89870ef5)))) (q (q (q (w 0x18c216ec5030db1 0x1e54170c06f03e2 0x159436a86c705ba 0x1e44019878d0726) (w 0xb6c01e877b11aa 0xa2c3c789570452 0x1aa43c042dd85ae 0x1514362889d1152)) (q (w 0x1e4c2f086310a02 0xf43bd88d50066 0xb5c145878f05b6 0x4540f884f885af) (w 0xb7416b853505b7 0x1dec46a848f08f2 0x12ba16bc28b007a 0x6d412e802f0a72))) (q (q (w 0xf8216ec2d70f16 0x1ab437586870f72 0x1e0c1708795080e 0x199408981250eaa) (w 0x9e411880f105ba 0xcc3c985e304ea 0x11ec3c687910086 0x14fc01e877b11aa)) (q (w 0xb740278664865f 0x9e4299804309fe 0x1dec145878f065e 0xb7616b878b007a) (w 0x8f606a823d12d1 0x151c1a184490f09 0x17843c4894d0e16 0x17a4280803d0ef6)))))) (q (q (q (q (q (w 0x1b1c13c85330b2a 0xb7423585650daa 0x9d411488d50f22 0x1e2c145878f065e) (w 0xd9e01e877b05ae 0x19940da823d04b9 0x159446186dd06ce 0x9d411482dd08d6)) (q (w 0x1e2c145878f065e 0x10c019879305ae 0xf43bd88d50f22 0x1e142e887808087) (w 0x17a41f4845f0f06 0x176c1fe80f10f26 0x10c36882790af6 0x1dec01988d50f22))) (q (q (w 0x8c41708535007a 0x1e4402186d104ea 0xf43bd803311aa 0x1992019c3b90a7e) (w 0x96412d802d0156 0xf43bd804d04e2 0x14d40f140438066 0xf413b877a85af)) (q (w 0x253414440438086 0xa26105828b03d6 0x1e5407485390f15 0xcc145878f038a) (w 0x10c11c87930a6a 0x14d4037803d0ef6 0x7ac14582310472 0xcc01e877b0086)))) (q (q (q (w 0xb5c07587f281d3 0x89c0e180e90b7e 0xa2c0f58555129a 0x97411b855d0462) (w 0x1dec01980430512 0x962074c789007a 0x2bdc4d642898366 0x9c43c48717039e)) (q (w 0xf43bd80430066 0x8c43c48554839f 0x1dec02182370aba 0x19ec1a342d7807a) (w 0x135411e87830dba 0x6540f187910da2 0x16b411c84790e62 0xb5c3c08a3b0066))) (q (q (w 0xbc256828b0f1e 0x97406081c301d2 0x8dc33281cf035a 0x8f601e877b0086) (w 0x18c43c285010c8d 0x178c2d6823d1532 0x8c411c828b0f1e 0x65401982d703c6)) (q (w 0x1cc43c4894d0e16 0x10c11b86651476 0x8f60e7803d0ef6 0x1a543c1867b0005) (w 0x11843c288e70ade 0x1e4c2df85e90752 0x9740608781047a 0xa2c3c780e90bc6))))) (q (q (q (q (w 0x19940d682390f22 0xcc16b81e3046e 0x1c2c0e781c3032a 0x1dec3c48043129a) (w 0x3d43c24043807a 0xa2c3c780e90686 0xcc021804900a2 0x77447440f5866a)) (q (w 0xcc021803d0ef6 0x1c5a07ac0f50e16 0x73e12d825d035e 0xe8c3c883551449) (w 0xf43bd85e30006 0x22a440f8392847b 0x8f406081cf0f16 0x265c44e84e108d6))) (q (q (w 0x147436086c50cf6 0x1e340e881c50a06 0xf43bd80f503ba 0xb543c1828b0f1e) (w 0x144008804901d2 0xcc021804d0f12 0x8e4118806e8093 0x774024879504ee)) (q (w 0x10c2d6804d03a2 0xa2c01e877b0066 0x972024c7810d52 0x70c0df85bf0f8e) (w 0x1243c982770e2e 0x1400681d1009a 0xf43bd80330086 0x3406d40338f12)))) (q (q (q (w 0x17ac53a85888087 0xf8434e85ce8093 0x22b434686eb01d3 0x52c2df40f591b2) (w 0x2a9a16ac4cf047b 0x1e320a5c4cb0296 0x14e44a742d78a6a 0xcbe1a7874a85bb)) (q (w 0x1d1c00780130e69 0x1afa1b3c7470012 0x218c009800f0012 0x4c00481888733) (w 0x401e87ca8773 0x171c07b8762879b 0x154c2dd43e5829e 0x68407243e98bb2))) (q (q (w 0x4c0078009043e 0xfa4246859d0aa2 0x3921f4c21f0446 0x10b600783ef8012) (w 0x11862a881a10026 0x3c2a8801307dd 0xfbe0d085ad0b1a 0x28b2233c0f70ed5)) (q (w 0x215c3a785f30786 0x243d744ad80be 0x22ca26fc00f0026 0x4243aa451f8be6) (w 0x3e43ad453381fe 0x1dec06487ea8a8f 0x23742e3455d8e72 0x5a2c4c03d03f6))))))) (q (q (q (q (q (q (w 0x213c26f4017801e 0x16564a081fa89bf 0x1e322dbc0130a09 0x172e0e5872500ce) (w 0x17922c4c0670b11 0x17b438042c38586 0xf454145d1807a 0x18d618f85288bc7)) (q (w 0xb43bb828d030d 0x191e128825904b6 0x26142f6859d10b5 0x19c38e822510aa) (w 0x42402f897d14d2 0x56c3c2844b1076 0x30412c81a30faa 0x1fbc01e825104b6))) (q (q (w 0xca323c80b0c8e 0x27044794677851e 0x15ec56c447788ee 0x1aa62e784570d3b) (w 0x16e624684890b71 0x53a355c1d111a9 0x1b0e08486af80ce 0x1e02362c1cb0b11)) (q (w 0x102432f46d980ce 0x103420486688de7 0x1bce20686f28e6b 0x52611d81490af1) (w 0x11623ccc6c909c1 0x180c39a47b98806 0xf461e885bc8e6b 0x17423e3c0f70ec1)))) (q (q (q (w 0x13ea3ccc5030f32 0x59c1b7481f85e2 0x2544074436f8af2 0x10645a540e9925e) (w 0x1ee215ac447056a 0x2af220cc5ed0686 0x17c4148343081e 0xb4448c44478bda)) (q (w 0xe41c080930036 0x115c22c85cf0616 0x4e409b814f029a 0x187c30588f90dd6) (w 0x103c1358655116e 0x10fc01e828301ee 0x100c57440398bde 0x17bc21f803d0212))) (q (q (w 0x4de09684688127 0x4e602f841b11f9 0x1732185c58f0bb5 0x11ca1c0c81915be) (w 0x180221fc03d0396 0x12aa239c06b00d2 0x7ea2e6c65308f6 0x42407445cf91ba)) (q (w 0x424491861f8806 0x7c427d4653807a 0x72c13444fb83d6 0x1e6623687988f73) (w 0x22de21582510d6d 0x96c1f383850f85 0xe1611a85970aea 0x24e430882df1681))))) (q (q (q (q (w 0xc2c16f842e87cf 0x16fa2bac9390c22 0x13921e9c4c907a6 0x1f0e236870313ba) (w 0x4da46ec06711d9 0x2b440a841378ba6 0x2bc2474c1ff0ba7 0x23b2479c59b09ce)) (q (w 0x1b0a293c1cb0a4e 0x17bc01e8403143a 0x130c10d86fc9213 0x1dbc2be87729227) (w 0x9601280ee9247 0x1e0a02ec05d0285 0x186c08540ef8ebe 0x7b413c410b8bfa))) (q (q (w 0x250607488568c37 0x1a54312892f0d51 0x112c38d46a98c46 0x221a4abc067128b) (w 0x84c38b49618686 0x97426d81ab116e 0x53403380c10002 0x8e40788989029e)) (q (w 0x25a603d8a4692cb 0x16fc2bd83a90605 0x11343b149718b76 0x264631c840f0eaa) (w 0x1a2c2de86d302d9 0xd7452683e10752 0x5b60b685bc9327 0x83a4c9c0f91325)))) (q (q (q (w 0x1a742b3407f80fe 0x87c26787168d3b 0x21144cfc5bf1337 0x116422b83430752) (w 0x26964c4871b1162 0x269e3b689931105 0x26ae38489930e51 0x10641d4899f134d)) (q (w 0x8a42f7898908ae 0x27344d3499f8472 0x26242df84b11336 0x1b1c11c82290bde) (w 0x9e24d3c99f0d36 0x70438b89af83d6 0x3ac04a825d0b76 0x1a844638965134e))) (q (q (w 0x8c44d289ab133e 0x5dc0b782290472 0x3a04ac5ef1312 0x4a413b47778eee) (w 0x16fc2de81c10eee 0x96c12c893d01d6 0x26244c6816502de 0x266c56485668eef)) (q (w 0x17d434588870da6 0xd7407c899307c2 0x25444587731096 0x1a943bb82290472) (w 0x256225898902de 0x53400d80630a95 0x166434788c7029e 0x212433480f906ba)))))) (q (q (q (q (q (w 0x21ac3e287711112 0xcfc1d883ab1042 0x18e22c84570672 0x18403382c10001) (w 0x8e445880628673 0x152e07c85fa80c7 0x1c2438d87290762 0x38c35280630e56)) (q (w 0x212a031c44b0472 0x222c3b986a50a96 0x18c44683b10896 0x29a2031c0e30472) (w 0xec43b8884901f2 0x231c44d814c8a97 0x3042a584570d42 0x18c07186a504b6))) (q (q (w 0x17ee07c8a1e8a97 0x5bc04a844b0a95 0xd0c55e409582ee 0x8c4104878f0a97) (w 0x902345c7950bde 0x96c13b827501aa 0x26443bf870b0d16 0x5dc0b780950f2a)) (q (w 0x1c5a04ac98d02ca 0x226e1088989042a 0x115c1a183b11109 0x6dc475496588b2) (w 0x1d9c43387c9081e 0x1ec4406832b0e42 0x1c5c192850508fa 0x8e4118889b042a)))) (q (q (q (w 0x75c13a41b78422 0x6ac45181a1030e 0x233c10881b704b2 0x25433b828b0096) (w 0x5940bb816f131a 0x61e46d83d6812b 0x61c0dbc44b1075 0xce6118884f0672)) (q (w 0x17b442a821f00e9 0x1d642d884f0672 0xf5c1ae82a70c49 0x19dc2aa87d4854f) (w 0x202c427823100ea 0x1eba03ac98d0f0a 0x1d412d80d5127e 0x2543b2871d131a))) (q (q (w 0x1d60b7817702ca 0xec404ac44b1091 0xe440dc433988ae 0x226e2f688548a0b) (w 0x16ec1c582df07a9 0x74c237438b8b7a 0xec00e810a88df 0x5441d183a5013e)) (q (w 0x1a54463867b1446 0xee200ec0c90d42 0x105201dc1a1001e 0x160c37f409f86ee) (w 0x3cc33441a18616 0x2c1c28c881e8773 0x1f0426582a308fe 0x112c2f3858f0c22))))) (q (q (q (q (w 0xf822c1c9890796 0x2b3240fc68d0736 0xa27bc4f7053e 0x26a438148eb9252) (w 0x1e0c3c8835d0ace 0xc0403583789253 0xf8c1eb836306ea 0x254416888c707c2)) (q (w 0x1c0c55e85e5145a 0x1caa1b1c0f9080a 0x1eec1b1437980ce 0x21f43b58861102e) (w 0x236440f8a688f77 0x10142fd4817945a 0x1a0c1ee83a28bf7 0xf7646c8a2d14d2))) (q (q (w 0x207e13a893f03c5 0x78a2dbc8690b6d 0x186c1fc805109de 0x176c13b85dd0dce) (w 0xfe61af8423022e 0xadc15c84331249 0x9e40ee806e856f 0x221c20188448573)) (q (w 0x1cb4201871a8c37 0x29e1ca80a68dcf 0x21121cac8930f29 0x1052430c76d01f2) (w 0x944bf4415907a 0x126624c825c804b 0x3ba43ec109102d 0x112c3c987950762)))) (q (q (q (w 0x30424c4893889e 0x290a24cc9830bca 0x1aa4471c22911c6 0x178e11485e29323) (w 0x16c24cfc1af00b1 0x632240c4850902 0x8e44b6836f127e 0xeac0818918890b)) (q (w 0x28c440b82d10602 0x1cb437383210ebe 0x1c7c38687150e36 0x5340dd88168207) (w 0x231c48686d306ba 0x8a434e41bb8bca 0x3c40a382770006 0x1ac03481030376))) (q (q (w 0x1b4c493871b06ba 0xa742534103921a 0xf2c0d041bb8546 0x3341d141a19272) (w 0xb4c33483570c06 0xffc2ed857b0b62 0x227449383fd0802 0x3364868a2d1166)) (q (w 0x231c067814f020e 0xf8a067c5e51306 0x1c0c55e89510602 0x6341b741078802) (w 0x205a0c6c23912da 0xb4e423876f01f2 0x4a2190c7170df9 0x20d21abc005000e)))))))) (q (q (q (q (q (q (w 0x1e94413876106c6 0xd8a1d5c8011056 0x19ac149817f0cba 0x5fe0c6869f0f56) (w 0x5a0c6c71704ed 0x154200bc0090026 0x154437e429384a2 0x17dc4c483d309a2)) (q (w 0x2c1c59485bf0b7a 0x154421643d39312 0x3960c580e487c7 0x21fa1ffc40510f9) (w 0xbac2714401937e 0x24fc5408188885b 0x276c1f044a784ea 0x16f22fbc35d0ace))) (q (q (w 0x113c3c1465d8372 0x16bc318469d8896 0x1c360d182c28b5f 0x199e00880150ccd) (w 0x1a7a1a6c6c10699 0x1c5600780090026 0x146a4d2c4230bb9 0x4c34945158a2a)) (q (w 0x210a28dc00f0012 0xd424d3c8810806 0xd461518011053e 0x13de15d851909ed) (w 0x2261d180890749 0x145228cc1cb156d 0x16fc1e58b071382 0x10cc2ee45158986)))) (q (q (q (w 0x26c60f5803a9357 0x16e49b805b00dd 0x21fa4dbc0f7029d 0x26e6440887b07d2) (w 0x23ee20288fb07ad 0x221a4ddc19b0d01 0x21ea4dec5f50bde 0x176a4dfc7f90396)) (q (w 0x279a1c2c597070a 0x89a4e0c6a10396 0x9724e5c1970336 0x190447649cf837e) (w 0xa2c02549d58c52 0x1c0c306865293b7 0x1f1c3f546538bca 0x1e4c1d881848f8f))) (q (q (w 0x27863c7870b0f02 0x1da44f3c46d1031 0x176417889d093d7 0x89c0f884fb0bba) (w 0xbc622585e702ee 0x23ee1a1806711f5 0x1d843c088271066 0x179c0bb80750e32)) (q (w 0x10143aa49d1937a 0xf6a4f6c44f0d3a 0x112c55383a90b06 0x27be1d88a2c8b07) (w 0xfa4145879313da 0x1c4a4f9c44f02de 0x255c033870907fe 0x5dc14580010932))))) (q (q (q (q (w 0xffe4f9816f089e 0x1c5c06a893f02fd 0x27cc1ff898d12ea 0x87c227828b0002) (w 0xffe225816f056e 0xd740d182f31111 0x254432083e103fa 0x19c0a786250c52)) (q (w 0x212439580f9080a 0xffc2f989590ee2 0x5dc145800107d2 0xadc10f8461089e) (w 0xeaa179c44b02de 0xbcc3c088370be6 0x113c145800107d2 0xadc10f8461070a))) (q (q (w 0x1c2a179c44b02de 0x1c4a1ffc78f0a96 0x255c033810310fa 0x6841ff82d30932) (w 0x23451641038cee 0x21f42a3881685a7 0x210c4ea83e4902f 0xb4c40b87ed12ae)) (q (w 0x40c2d284d711aa 0x10cc15783fd02ee 0x5bc2ee85d90722 0x8a413a41038cee) (w 0x1b1444182a70ff2 0x1db443d81a100ce 0x26143c788450e4e 0x5dc33b81030bea)))) (q (q (q (w 0x40e0b785d90af6 0xb843f082291325 0x1f4c2f088d504ea 0x41e687790eb2) (w 0x7ac4e5844f0206 0x7c42ee83fd05e2 0x5bc0bb82f3044e 0x17d447d41038896)) (q (w 0x209c41987190cee 0xb4e3e887610f02 0x113c17981770206 0x1c22081c44b02de) (w 0x182c32784050d86 0x40a178c8d9102e 0x27b42a542f38446 0x113c0b7878f0e16))) (q (q (w 0x169645583e48723 0x3ac12e48fb91ce 0x70c0df85bf13e7 0x255c1d888fa93eb) (w 0x1fb442288490e36 0x113c33b844b05e2 0x3c40608a6885e3 0x12140df82b904ba)) (q (w 0x27d4178898d02fe 0x6540cb844b0722 0x19dc0b781771476 0x40e1798103089e) (w 0xf841ae81a11105 0x19c1eb862512a2 0x2114393876d10c2 0x17d44c288d70f1e)))))) (q (q (q (q (q (w 0x5dc22586770206 0x40e179844f02de 0x2642d489930269 0x129c07c84050452) (w 0x1d643e985e1131a 0x41e687cf0ef2 0x113c0b7844b0206 0x112c0bb82f305a6)) (q (w 0x126204cc16f089e 0x5dc38e80670cee 0x2643ea844f0f0a 0x5fe03381868207) (w 0x684230821f1309 0x8a42fb8857046a 0x19040fe81a304b2 0x189431489511352))) (q (q (w 0x5dc38e806707ae 0x1d944bd883b056e 0xea4304418782de 0xdc42881a50112) (w 0x304068818b0b06 0x68c0e2825d04b2 0xf4c0fe81fb05fe 0x249c3208223130a)) (q (w 0x19c1eb86270c52 0x65451d81770e3a 0x1d9433b8103030e 0x1f543c288291076) (w 0x26442687ad1016 0xde227844b02de 0x25c426185e30df9 0x2263aa85330506)))) (q (q (q (w 0x224a04cc5e700e9 0x40e22787810cee 0x1e0404c877b0112 0x5bc01b87950d3a) (w 0x5dc1ff4089889e 0x113c22583950cee 0x1aa2044c0370112 0x1c643f586c30506)) (q (w 0x19dc40b87611072 0xf920c3c44f02ee 0x212c4ab82830d52 0x112c0c387ed0ec6) (w 0x61e22781770cee 0x61c10f87170eed 0x61e225816f1312 0x1b0c114861f0c49))) (q (q (w 0x1fac1d580390506 0x1e94400882b0e32 0x68640b87611072 0x209c4ab85a50671) (w 0x68633b81a10fda 0x26415cc4850755 0x5dc0c381a1131a 0x19dc0b786a50112)) (q (w 0x61e2258037089e 0xb4e01c82831321 0x212c41e87a9100a 0x1faa178c7ed0ec6) (w 0x1e94400882b05a6 0xbc440b87611072 0x19dc0b786a50112 0x27442258037089e))))) (w 0xdc227867702de 0x169c1870896 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95663820357678),(1,12618090910408166268950),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,8412526040113757683728),(14,3936209488666217277390257820477268762900529177),(16,128108608602279),(18,569517706485757750636843286676),(20,1171591),(21,1071978771065159815),(25,10603716638),(26,114362766901390),(27,9335061430220788801630),(28,2535548817783202240660741470543901),(29,1026919682631098536),(30,516155),(32,2268352339660451890939053325606752926706107787283620184089),(33,711652314142826630),(36,37783396492988639789695036),(37,1135039062526509102),(42,1013430877135913114),(43,16616688715103144019930474951534026758),(44,133053390684326),(45,76473708765685620002939052),(46,586850075887736166076705276042),(47,1835103),(49,23021416385296395543774779907834707418240092979231),(54,12618090910408166268998),(55,76473708765688922161709228),(56,15772401839),(57,71939794188743396533059756),(58,623993719151244479538441994327),(59,136905372426419),(62,1085489569477156999),(63,1071952929991475335),(65,1058470170803429546),(68,37222907290173172964827488655168102430),(69,1950091627960066090),(70,8560000872274643836958),(73,37782510941179011878084630),(74,136354408104026),(76,76170591781472191394857047),(78,4503239691824393495605553306681482),(79,2515266406971510302438390361505820),(82,75263934283211826116313222),(83,134702188167317),(84,1094503917570736158),(89,16308936854),(90,134704335896755),(91,8458212977707206202497332785946650),(95,16980541613),(102,1550981279381304944332353078429527382560691918919589511174),(103,189328769455725701212445444144229416816490712758738958),(112,47525417897482564647562625252078002190),(113,138555109933185),(114,106662426919046),(116,69290938346567771454956415572857290778),(119,65892286903127867881144350),(121,123615100178952994481725446),(122,40378910957826702094111176657683841050),(129,9298276028459258339358),(130,123615100291544634567647238),(131,38689205319406831163392026),(133,1825580289944514897476308764278790),(134,2535600817009057893946719939846194),(136,36574286156395327020269648),(138,76171182144862937689718954),(147,837756402579759239),(149,106391117392786004835549214),(150,1026944424327389378),(153,131407277523112),(154,1117015864567865390),(155,626472923923402159353352618178),(156,139103053267039),(159,1139532766214004890),(164,16309305491),(165,9298280542513239851177),(175,284755831186615783449415794710),(177,9150422813659485626426),(179,133605831123122),(182,13651712129607257440306),(184,1892574),(191,316941063171404964592420626449),(193,1378133375302656018),(194,38689795660256485818695697),(195,40047537184945660638630120733994106927),(196,873792345753075846),(197,873796743799586950),(198,1026923530921771162),(199,14905419600110310195234),(200,873791246241448070),(201,873797843311214726),(208,188591443017190893881419836590154771061518469934997535),(211,284753715345052500267926495246),(212,252559716766156402435941285894),(219,123160268374106),(220,1135041810500378803),(221,130857454854339),(222,1117024664621293736),(230,130853629059210),(231,1040456870798917782),(234,16175055023),(239,139104396075228),(240,1053944579064430763),(241,1053937981860438154),(242,1053944578930204810),(244,842269348794196102),(247,126455783997599),(260,132503232036894),(262,711635268088307742),(278,1010195646379969729036085166146),(279,1378164161628233746),(286,1135044011537268916),(287,1089973376486105234),(288,873792346357121158),(290,106663769268362),(292,1053963822531436699),(293,589328374629706489465985630350),(294,128108541304966),(307,4192714342501109059612010883309064809450373186),(310,114852675792886373922201660),(313,12987052816778924646425),(318,1302623),(319,1139547060938694829),(324,15503605935),(325,16174530623),(326,102816283811987),(328,1751934893556088862),(329,1103507265045233832),(330,30226318708690562383929350),(331,104575551798932480008347677),(332,282280555275775397087943393298),(333,16711819465),(338,1116979575516766238),(339,2353044267738901815593413902573582),(345,136904567423128),(346,133056008249549),(347,1139536614840287388),(348,296757297823877227898929020750659055902751),(352,1071982067720773774),(353,4722789855322632962086),(354,1135039059170943022),(355,70428415494721391773728902),(356,936859786657513607),(358,569519823360473813782172385414),(359,1035953270701809766),(361,41376765180730576511533927794274451503),(362,9298280542513910939817),(363,131402243588126),(364,594283158688024219005331275946),(365,9298240007917839073450),(366,1892577),(368,9335169527061636006068),(371,133055135768755),(372,139104530301109),(373,1486237360156401674),(374,4169450602750737580049),(375,5050884559977448767572166194061506),(378,16175128798),(382,837768498281513018),(385,37783211944483109133058077),(389,139104933011676),(390,114852675792881974466011165),(391,1785951),(392,589328375662890811122643386510),(398,126458401448070),(400,8486529197437449765032),(402,1116991675178483832),(403,13651113095330943262770),(405,125909114495063),(406,123155503849561),(407,122055992098840),(419,103367622207080622914215958),(420,1925215),(421,37783101309056312819777553),(422,1855611148172140624),(423,1925342),(424,1085496715900305582),(427,981871590655615111),(429,1914157943327957072),(431,120409073991837),(433,1427404239212061086554714628394816128761978909),(434,309519165923766777377276010522),(435,810742502202212376),(437,1117015863091470423),(439,1094498968896159890),(440,133055135768722),(441,1013396787711590534),(444,9150233644880130990095),(445,133605831155925),(446,12765561280205473407007),(448,517289350215702010939158209096960151347247),(449,119861331779735),(450,139104530194613),(451,1135041812513841332),(452,136354475475033),(453,1121530462668038296),(457,8929278060856559296542),(458,9298140884736309698590),(460,1053941280395296874),(463,71939720181062681064751242),(464,8781708651456915161227),(467,999920078253801619),(469,40213568824063282681850633924165099551),(470,8080547694432385982598),(471,999913478230827143),(474,16443154598),(476,16617053857906804222867422093791944710),(479,16980345005),(483,72544293987533062103777452),(484,6457112613807734317202),(486,102266259095598),(487,12550750355),(488,136905574064281),(491,10551947471814895312910),(493,103372086810108639601950742),(494,2596388618048149642768379464114198),(495,9298276039463032750258),(497,8412589094906856013970),(498,708167594684214037983493611534),(499,1139547611231813862),(500,16980582641),(503,136901278662824),(508,9335169514413695025309),(511,4868169537454867391424575442501662),(512,9150639005139001606187),(520,127005338452110),(521,127558382452825),(522,4421872330836653025046226767724572),(524,106390084321065885277839377),(527,8855274911783164182555),(528,9335079443522806939842),(530,1139544312227045589),(531,711622073411420185),(532,1053945129290055854),(533,1121530463741853863),(534,896368328807712180498394857482),(535,9335079443521531822237),(538,1974367),(543,38689574254271261716135983),(547,67704458093391702225297425),(554,1135040155125456982),(558,72543814295618803889012880),(560,125356406571176),(563,8633778846316015902747),(567,1085496717980688557),(568,125903880405126),(569,122406174417886809864421391),(571,5030644245473768577275683046850754),(572,16242229475),(573,16242262243),(575,15705358563),(576,1693423836756484184),(577,20771479616320842147974504603294384145),(585,2535581007247903430780451551420442),(588,4722789855322632871950),(589,35063091988392191936053318),(595,106665178710162),(598,73148276912643758413807678),(602,1058442130840731787),(603,76473598022154291630325941),(604,2454431560583041301546289728946210),(605,1914091971288039519),(608,309519165923712735831820460046),(610,16040878255),(611,12148064403),(614,873796744135131270),(617,1080992019110232232),(618,9298249016216605442267),(619,1117024664621220008),(620,15906717905),(621,15503581334),(622,252561531298705554139634548742),(623,1008905284121591904),(629,801727605292327058),(635,626469599635666149152424263874),(637,130857655943341),(638,1090000867967975594),(642,1135041811104358579),(646,13087662239),(647,133053390684329),(648,120960977617035),(650,75264524660127115456823449),(651,623996742166819326661630435495),(652,777458686794480180998057615391),(653,8855464075063215849584),(654,1657393389933256784),(655,4464548966684519170110),(656,9335169527061702672557),(658,1080994218401956012),(659,32341053341204886797369358),(660,1135039063399170220),(665,711654509138894875),(673,123160201347168),(675,6862891406993494630427),(677,38689795628729639025229841),(680,1026919683100868776),(682,8412589094907325833362),(684,73148498426724169733521542),(686,837756402310529047),(687,517286693199637728055689100903967705489437),(693,37783101309056312685559888),(695,1925339),(698,9335174031210213556381),(699,2454456317570733495200563322937373),(708,3357573159634495332369),(709,9187451394953929654332),(710,1876088),(713,14020088508102268911676),(714,1589804756476706830),(716,12765709898993713274909),(719,8486304010308852867219),(721,1117027414004367540),(723,1135041812513849524),(724,284755528844466903999616098330),(725,139102919434394),(727,1139547061408858291),(729,309521584107469920160161439769),(731,1089970077414260850),(732,16711983320),(736,139104060448987),(738,139104932831445),(739,1288079525166702606),(741,70727990267133884027461647),(742,1089998668676251814),(743,1292567181070254094),(744,1909594969065898043),(745,10551960982614314311694),(753,6604510890821396422682),(754,237503102304318),(764,8043582143742925299850),(765,2596388618048149642754633488375830),(766,14647012050793696149510),(767,14315123789751604543522),(768,14942159955973048975366),(769,15089733908562725388294),(770,1139547061408850093),(771,810742502202261534),(773,3514655),(774,3547451),(775,36574286196931022201487422),(776,139104933011688),(778,37783396492988639521259576),(779,3547409),(780,37783212016548400826384464),(781,9298239996914467348573),(782,36573216146140614382264334),(784,3547421),(785,3383583),(789,4722789855321559089166),(790,136905506881717),(791,599230082477696399194557923467),(792,1139547061408858292),(793,97867676196999),(794,1135039063398908045),(795,95668182712366),(796,1134992874514653275),(797,3383599),(799,8264857502583775559738),(800,3481903),(802,3547439),(803,9039913525041905909856),(805,1589839395522699344),(806,15503966383),(807,8264979100320718872634),(808,120409073991839),(809,40377896829910416794135875698821652511),(811,9298240006267967594700),(812,102815948292235),(813,1135026963334570077),(814,9298280528218313679027),(815,14942313105852063088706),(816,8929278042715825545322),(817,4722758330124167495705),(818,711649014735487006),(819,126456924520550),(820,15052993570294320398402),(821,1089951383434608754),(822,9298248963432396005392),(823,9187564044322335940742),(824,3187019),(827,10603716655),(828,2596433184796368979650289248952342),(829,3383639),(830,316950433158366406686995611665),(831,129207314809030),(832,1139544862251368620),(833,3514711),(834,1058448728514674830),(835,3383643),(836,136905574195431),(837,41874475121051023071971856047430418449),(838,3514715),(840,1666414333284737106),(841,1080944184179867760),(846,14966013982),(847,702641815480746012),(849,1116972981198831736),(850,1135030266030686301),(851,8633787863964255625246),(853,133603213549707),(854,114852565094406983399596124),(855,86441664369580860888006673),(856,9335115476167445512386),(857,1661887643309064234),(858,8377224492869897078212189924032599),(859,623997044361407791260415459495),(860,133606099345582),(861,139104932823253),(862,1080994218401956011),(863,1053922586415644778),(865,708130115585585138058687406097),(866,3948013091778682150929),(867,3481969),(868,3481963),(869,1135043461781430389),(871,316947410253449497213042909213),(872,9298275992726473170974),(873,3449203),(876,711616023278788623),(877,12148007059),(879,8154037394664548073534),(880,38689094629935189986885658),(882,136904768397462),(883,9298140877039728304144),(884,76171477310752275358351477),(886,599232499111751435999570624679),(887,132506252296327),(889,122408351372412926619615298),(890,38689094625415645897154582),(892,124806650757288),(893,122607224176686),(894,126455783997608),(895,139104933011692),(896,233105055793214),(897,228707009282110),(898,94905289007684416478355482),(902,6161789033052501303338),(903,3394610777814538117142),(906,8412526040113757782044),(907,1026923531391565992),(922,20771215915288153484462596383238602758),(939,8412526040113757872262),(943,563003285842886718),(972,309519770608105091763198713898),(974,837749804301860922),(975,9298249016208954138736),(976,13577380165530571079783),(977,94905288935628472513347613),(979,98967590600790),(981,981864992377716826),(983,1008886590141939808),(985,8265136760400524222620),(986,71939572769237477339783302),(988,94904624722236330264117295),(989,329432214262717984281660011362979900940319),(990,999920078253867217),(992,1099011914909565140),(993,316947410622438425180424880170),(995,837755298369495067),(996,1135006073687965820),(998,139104597450987),(1017,711652314142883979),(1025,13087522911),(1031,15503450247),(1032,123705662193694),(1034,8191345281055680061597),(1035,30907715274839433682184922111112888351),(1036,13355929156955920621615),(1039,1053945129088696492),(1086,2596388618048186549767325765558303),(1095,196819561537603),(1096,196819561537571),(1098,1071978770662498446),(1099,3383655),(1100,9150621011627119288416),(1101,1080987064529297504),(1102,3449209),(1103,3088753),(1104,1121530463741403286),(1105,102816485335207),(1106,38690238350587407786033181),(1107,74962256325246109491724454),(1108,13872496542763753201752),(1109,2892063),(1110,227057741840446),(1111,38690090862203211029659704),(1112,194072393007166),(1113,4722803383716452892734),(1114,86867861291024),(1115,623997044361407791260415451303),(1116,8855473062466563088465),(1117,2454458798891753094050231674724402),(1118,316941063171404971190765568031),(1119,129207382008018),(1120,6937173411010628383534143615713295),(1121,3383667),(1122,202868486029374),(1123,3547423),(1124,9298276032309361516649),(1125,16308986006),(1126,8043428987816261165072),(1127,11745304711),(1128,8043694749677467713692),(1129,12550750235),(1130,16308986026),(1131,8855419025868775497821),(1132,235304079048766),(1133,157788509290558),(1134,91277847263391892178722833),(1135,1843375),(1136,139104395952333),(1137,10551960980965852176413),(1138,9298240007917838819515),(1139,12987016787982040104977),(1140,747802225392739266900697276430),(1141,10588949062300115591190),(1142,11142315339769518088206),(1143,91280762353413126405472270),(1144,11179150281119902154766),(1145,42041886293353041827052630464945422555),(1146,810742501531066398),(1147,80273610948694),(1148,3514721),(1150,14631026783),(1151,102816485294234),(1152,3416379),(1153,2580767),(1154,810743601982406702),(1155,1134987379708313724),(1156,2535541389237194631481143540834321),(1157,8412728729038447321282),(1158,230906032537662),(1159,9335079445721964413122),(1160,999920078253826202),(1161,1121528814004224168),(1162,8264857497636577525856),(1163,1026923530921771174),(1164,2028448957264014187361744988487686),(1165,86871954931736),(1166,8412589098755616530578),(1167,138549069316191),(1168,122060556427459),(1169,9298248970029465772060),(1170,16980418780),(1171,3449175),(1172,40213568829015043539968430374480396318),(1173,8154037394664548139070),(1174,2892119),(1175,3416445),(1176,1121529912374952103),(1177,138550545711150),(1178,14315123807345938333762),(1179,2072805),(1180,139104933011672),(1181,8634085096041432768608),(1182,12550815917),(1183,12550815883),(1184,4650010296472315450036573778821751334825852954),(1185,1589804756476674062),(1186,122605210910736),(1187,67706745750898610778406958),(1188,96217939001494),(1189,1818799),(1190,125356876390545),(1191,1949921),(1192,3416411),(1193,86871954931728),(1194,138546787516462),(1195,8227896424701978992655),(1196,1117015863494451230),(1197,136354475286641),(1198,842270998262898835),(1199,95668115595310),(1200,9298239945236414078993),(1201,15369224287),(1202,7140022271285145518107249622048785),(1203,102266259619903),(1204,96218677321867),(1205,127558852591791),(1206,16308985991),(1207,86441553801714655652192281),(1209,130857387450534),(1210,1026923530921771158),(1211,783706608773414958),(1212,136350046027871),(1213,8265123215508995563547),(1214,3468199575932683599886),(1215,1035923583082487942),(1216,8486340030308973068315),(1217,4722789855321559056398),(1218,136355549806721),(1219,12550840490),(1220,2040037),(1221,12550586515),(1222,12550611091),(1223,1026923530921762951),(1226,1080987070167130256),(1227,3383659),(1228,309521584070648513799190675530),(1229,9187564044325959983283),(1230,67707926414583520707149968),(1231,1089998115900391593),(1232,15200693644016407478328),(1233,316950433158366405037593706556),(1234,139104060399773),(1235,9298212975316300472413),(1236,3416435),(1237,76473265962754263735697564),(1238,128654538793098),(1239,12550774938),(1240,125356406562984),(1241,14020628948305098670140),(1242,1071952929991278727),(1243,86441664369587457957797902),(1244,1053910490579599466),(1245,1139544862251368629),(1246,138554572284001),(1247,8855491099955487432747),(1248,106691651463478964717502511),(1249,3121467),(1250,114852675792886373586575389),(1251,8781708647058667782286),(1252,1071985919098216587),(1253,131953543463056),(1254,13577380161131920498705),(1255,1384598),(1256,23021327182315602050056719123697849919869731455023),(1257,1117027414004408500),(1258,10588913017558231539726),(1259,139102986346675),(1260,8264852992934283698191),(1261,9298167915134260338734),(1262,3416427),(1263,134706416476306),(1264,5030631840682354361259884068716574),(1265,1288079525166702614),(1266,16980344941),(1267,109412029912708484048576559),(1268,122060489121946),(1269,7342801776092326170950437161000988),(1270,1004388485320908830),(1271,38690090776634818378260542),(1272,87420973473838),(1273,14563983513),(1274,16711491737),(1275,16308756627),(1277,3449191),(1278,417815),(1279,999913480042897543),(1280,9187505493132019597506),(1282,126455515504774),(1288,38690238422652149052342334),(1289,8966135555399117086874),(1291,106390194929471084095528985),(1292,139104597319899),(1297,10551929457416385806361),(1298,133605831098555),(1299,12147933331),(1300,2842911),(1302,4722803383716721393726),(1306,6937133796325314169927653866561558),(1310,16308986010),(1312,316941969755170284161674199062),(1313,10551960980964509982742),(1314,12765709902292852490266),(1316,589326561757566965829292245136),(1318,38689205310399632647012378),(1320,1974494),(1329,15772475614),(1330,38689205319406831901589533),(1332,4722789855321559089174),(1335,1728659),(1336,97867877499015),(1337,783713756471443502),(1339,38690238436163497690366014),(1344,1458311),(1346,38689094494809606832078874),(1350,1121527164602957993),(1353,13023824688490857316366),(1355,1094473127419953215),(1356,1925345),(1357,38689094607401245508575246),(1358,16175161566),(1365,136905573966035),(1368,136905506963637),(1372,11585230852322524217370),(1374,4722803383716721328190),(1375,6420115518126182506542),(1376,1139544311555596466),(1379,136905506832565),(1385,9187577552375861838018),(1390,139104530219189),(1398,102815746990219),(1399,129205166907531),(1401,316950433268988321583170281501),(1403,129205167038618),(1404,16308986022),(1410,136905372786904),(1411,9187505488733100589209),(1414,9298280542512233480372),(1416,139104932921525),(1417,139103993299117),(1418,139104932823221),(1422,38689906390261073732845630),(1424,12550840474),(1428,139104932790453),(1437,1094501165839007912),(1440,131957033582792),(1441,8265136760399987286172),(1445,8929224051753676865741),(1446,5132066197011861538537759328190617),(1447,134705946779861),(1453,8781650092565789499531),(1459,1657452764567838828),(1460,13577925168706454691948),(1463,8191345281055679996051)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1247297 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2122178c16f102d 0xeaa178c2f113de 0x209c3f582830ca6 0x22417887611072) (w 0x113c33b816f0d4a 0x2744169844b006e 0xdc225816f030e 0x260a044c44f0cee)) (q (w 0x27d4081418780ce 0x96403181a085a7 0x5dc3528677037e 0x112c22789f505a6) (w 0x6844c682b880c7 0x1a9416989f500c6 0x112c044817702de 0x18e2278677006e))) (q (q (w 0x8ec11a821f07c5 0x14541ae86fd1116 0x27544a8888107c2 0x3e41eb87ff0c4a) (w 0x1a944fa87730132 0x5dc396806702de 0x20943ca884b1072 0x17bc07189bd0b1a)) (q (w 0x112c33b80630be6 0x2031c037089e 0x8a44a0408993b6 0x254449787a30abe) (w 0x26638182831202 0x179c04c80750fdd 0x1d944bd86a51052 0x112c41d885b02de)))) (q (q (q (w 0x22403186770f0a 0x126203ac44f006e 0x87c26f409980ce 0xd541ae8857158e) (w 0x53c31289510b32 0x5dc38e806712f6 0x19dc42d816f0eca 0x2154111883b0f0a)) (q (w 0x216c03a80e30bda 0xdc04480631052 0x176a01bc44b089e 0x1d62ce80638716) (w 0x3e63a086f50e71 0x6861d980c907b9 0x21140a888ab11cd 0xecc0d089570e36))) (q (q (w 0x61c38c42b98cee 0x112c33b82b905a7 0xbc604c87188573 0xae633b82b90192) (w 0xae404cc0990e0d 0x7d401b83e902e6 0x105215cc67708a2 0x115c19f830906ee)) (q (w 0x544311869508b6 0x19dc4ab871b0c3a 0x1eaa179c8050192 0x4e009800f0012) (w 0x684424817305e5 0xbc2179c12f0cee 0x19dc2e182f302e6 0x11440fa80370712))))) (q (q (q (q (w 0x1a403580cc85e3 0x1cec3a08751019e 0xbc43a287330e7e 0x7d401b82b90712) (w 0x336225867708a2 0x1e3c067c3431165 0x1cc43c083b30cee 0x1c2c22881f5006e)) (q (w 0xae41c282088573 0x1a4215cc0cd02e6 0xe8c2ed80c10af6 0x1c0c34183fd1352) (w 0x1e441ae88d9145a 0x1e0439883b30572 0x7d401b80cd0f06 0x336225867708a2))) (q (q (w 0x6bc265861100b1 0x87403a8460835f 0x1dc215cc17d0442 0x29a2178c8490bf6) (w 0x1d8c3f682f381ee 0x205a07cc0f90342 0x3243978741080a 0x299441340f981f2)) (q (w 0x11441c480f90ec2 0x9dc49f85f885ff 0xbfc19cc17d129a 0xdc15c8451056e) (w 0x33415b867703ea 0x28b215bc4510896 0x1e0439889ed0766 0x19dc0fa8037056e)))) (q (q (q (w 0x5f2066c451019a 0x219c28d42b7844a 0x12fc0c081a88573 0x4a0c0c54903fa) (w 0x4f42ee4013907e 0xbfe2e981fc8353 0x386463861701c1 0x5a1bbc15b139d)) (q (w 0x113c06640178e42 0xe163618718819b 0xe460a880670e25 0xeae3a983c31119) (w 0x11440fa80370711 0xf5e228838887a7 0x20e21eec40f0ee1 0xf8e45884570806))) (q (q (w 0x4243618a230e0d 0x12160338150882b 0xe4620a855d0721 0xdc1f1810311b6) (w 0xdc1c4845103ea 0x1e02081c45103ea 0x3ba1c2c7eb070a 0xe443ca87310766)) (q (w 0xdc35088c7070a 0x3be1ec845103ea 0x262410f82931225 0x20cc149c5bd0b7e) (w 0x1c6448484190752 0xe163f587811072 0x2ac411a84750df9 0x222c10f87c90723)))))) (q (q (q (q (q (w 0x1b140d38887134e 0x1ffc3a9806711ce 0x115c20183950dce 0x1c1a1f1c3d903ea) (w 0xa4c3a687530832 0xe141f183a90766 0x7d401b810301de 0x255c54d40ef88a2)) (q (w 0x112c34e8741104e 0x7d401b817301de 0x103c3b640ef88a2 0x285c4134103910e) (w 0xdc22587410d4a 0xe16458845103ea 0xf8e40b83b30e61 0xf8c3f5870f0f01))) (q (q (w 0x128c060803505ca 0x94412c825b0dfa 0x16e42df85bd08c2 0xdc22b83a907a6) (w 0xf4e31c845103ea 0x1d843e380b70f4d 0x18e440b87eb1072 0x181c29980b687c7)) (q (w 0xf8c3ca877b0eaa 0xe1431c83d30d2e 0x5f410e808f0122 0x11440fa803701de) (w 0xea42df83d6811f 0x24622881f5006e 0x112c37388e70c35 0x3be45880b788ae)))) (q (q (q (w 0x88411181c30122 0x43c253408f811e 0x4c048c7171642 0xecc0b980b7043e) (w 0x201c3a088270672 0x1f221c2c451107e 0x24643788250122 0x115c1d482930711)) (q (w 0x114410f80910806 0x1d4c1d988388123 0x53449487808527 0xa4c522868f118e) (w 0x97401a80c105ca 0x62c0da80290596 0xac4156899509a6 0x44c2de85a70af6))) (q (q (w 0x8a411b823901e2 0x26bc1d484130712 0x272c11380b7127a 0x112c1c2817d0122) (w 0x11440fa8037011e 0x115c195882c8123 0x2440b986390672 0x7d401b844b070a)) (q (w 0x2232048c08f08a2 0x255c0a840b787ba 0x209c19c80c902e6 0xdc34e883f0e82) (w 0x96a195c44b03ea 0x2c84118810f09d6 0xe160648484821f 0x118410483670e42))))) (q (q (q (q (w 0x1c1a1e9c21f0f4e 0xf760a78a2300ce 0xf8e38c86af0f01 0xf7438583950d15) (w 0x24f44d780f107c6 0x5f408783d3044e 0x43e22881f5006e 0x1d1c3b3896f1059)) (q (w 0x43c0b983390f12 0x7d401b844b0656 0x24435088c708a2 0xe240774091811e) (w 0x6fc0e18af9047a 0x2440cb82210446 0x23c22881f5006e 0x70c57c823c811f))) (q (q (w 0x21fa048c197037e 0x96a077c8850ad6 0x113c047410f82b6 0x23c2278676811f) (w 0x40439a408f819a 0x33619e806900d6 0x2362080ca630f19 0x1542195c8f90cee)) (q (w 0x249c51a43398b1a 0x3241cac90d14d2 0x260c49388c087a7 0x14bc33b8415921a) (w 0x172421644758192 0x72c477808b00ca 0xf640fa856f0f1a 0x1c0c4ee86450ef6)))) (q (q (q (w 0x24d433886770bca 0x1d540b9870b067e 0x102423a877d0f0e 0x10262078335081a) (w 0x1d543c7834312a5 0xff433b840907a6 0x102633b88b3081e 0xcae204832b08ad)) (q (w 0x227453b85410b61 0xcd420a4409921a 0x24ac1e9440d9166 0x19dc1958795082b) (w 0x211443e87f88657 0x11d6297840c885b 0x22ca242c0c90cee 0x21145348983019a))) (q (q (w 0x1ea4402883d090a 0x32433b84030fda 0xd2c42240cd8656 0x170c20186e7134e) (w 0x24e416f8132890b 0x13441ea44998c22 0x11fc308893906f6 0x36c0558a3c86f7)) (q (w 0x128e11c896d04b6 0x12fe2c7838b0615 0x68451680cd1095 0xecc33b808f0656) (w 0xcae1d98414819b 0x5f220ac08f0cee 0x13ae10e81f1134a 0xc2444e837f04cd))))))) (q (q (q (q (q (q (w 0x2434259860f067a 0x69a133c51f145a 0x66c290451580ce 0x14ac28980728a37) (w 0xbd428d84790a27 0xcae047832a8a43 0x11d2295c9c90741 0x19dc06483b3011e)) (q (w 0xcf404f83a288eb 0x211409789270612 0x24344598805107a 0x11d40d080f9145a) (w 0x19dc06685c30656 0x27e06483b301ba 0x1a9429781730909 0x684516840d1096))) (q (q (w 0x23c2288415069e 0x33606483b30cee 0x198a07cc08f14a1 0xcae11c827701e2) (w 0xada206c94d0df9 0xec21481df027a 0x146c38b827504ee 0x1af20efc93707d2)) (q (w 0x9dc2ee87170a46 0x28b407883fd04f2 0xcac0ef834f14d2 0x7d404f80cd126e) (w 0x37433b808f08a2 0x19fa20ac0c90766 0xdb406d4335866a 0x96412d8579035a)))) (q (q (q (w 0x108c1e385dc835b 0x1a0411080b502fa 0x144404e436d832a 0x9dc09f82e6813b) (w 0xb9e08b8423102a 0x2014422801d11cd 0x684173871b0f52 0x884111817d025e)) (q (w 0x27c13280cd0656 0x23c22883b3082a 0x1e9a00ec0dd0cee 0xd0c260409f843e) (w 0x5cc38c80cd80ce 0x4be11480390ec2 0x20043d281f50dfa 0x4bc0d642e79056))) (q (q (w 0x5c4418847f05ce 0x20ac3f588330ade 0x19dc41c87a51002 0x5f2097c08f14a2) (w 0x37409742e78442 0x5cc173412f803a 0xeec1e0829885cf 0x14641f084570142)) (q (w 0xc0448089510d2a 0x1c3c04986250c46 0x24e084840313c6 0x5cc47c84190e31) (w 0x27c3b086551066 0x8a411a80390a32 0x20c404980c104b6 0x200441587eb069e))))) (q (q (q (q (w 0x23c41388390f4a 0x12144b040a18ab6 0xa6622d84570dce 0xc063ff81091095) (w 0x4bc00e86770141 0x1fac04988308143 0x24e41388391056 0x1c4a195c08f02e1)) (q (w 0x534033871b0212 0x30404943bb82a2 0x4bc2ad801d0cee 0x2422049c08f069e) (w 0x20e43f587190826 0x9740e08451104e 0x37422882e70126 0x24e050812f003a))) (q (q (w 0x2860cb851704b1 0x24a097c4a508fd 0x298a049c0dd0946 0xcac37e43c1811e) (w 0x3dc1b243c783ea 0x5cc1694415881e 0x20ac3f580390ec2 0x19dc41c87a51002)) (q (w 0x30400e83c70452 0x11d604782f4878f 0x2922242c6e50479 0xc411285570a9e) (w 0x130604781f50cde 0x12142608021116d 0x23c4c4825b04ba 0x223401c87708043)))) (q (q (q (w 0x1ff441087c510d6 0x1fe42e388448a2f 0x116c373834300ce 0x146646d88b108ae) (w 0x20cc41784550c1d 0x220a291c8370712 0x148a2a7c8870c2a 0x8433b84510782)) (q (w 0x37400e8093078e 0x5cc3b043c181f2 0x3345168719081e 0x1fac41883891066) (w 0x1da2291c4511072 0x22022abc9231152 0x148a2afc7ff0396 0xf1c01080f90782))) (q (q (w 0x24c00e80dd0cee 0x10043cc88848043 0x2234444887710fe 0x65c4cf43c18ffa) (w 0x1c4c28189e6878f 0x1c9439387290e5a 0x239c4df81fe8a47 0x19144ee852300ce)) (q (w 0x179438188b911f2 0x15bc1e0851f11b2 0x114417386b70a32 0x3e40cc80dd0cee) (w 0x1640d181f5078e 0x6660108093032e 0x65c02c81c10825 0x37422880210332)))))) (q (q (q (q (q (w 0x87c19040218126 0x1e9a1e0c9890333 0x7437e821f0462 0x11d60fa802108ea) (w 0x8f2214c2310851 0x298c2f484290942 0xac416f8b0c8a33 0x1bf4118823d09a6)) (q (w 0x1ba4454885e8a47 0x8c415c83250e2e 0x1c9c33688a88ad7 0x25322c1c72b1172) (w 0x148c37e856b033a 0x63a2d2c8ad0dba 0x1bcc0f3826104c6 0x1efc43282b90a9e))) (q (q (w 0x10a444388851036 0x16942c188e7067e 0x236445688f90dba 0xd3c29188b3145a) (w 0x217a0f3c1f5011e 0xc9438b86e90c1e 0x79a19fc2310572 0x24c33b84750656)) (q (w 0x65c16a41e78042 0x19c11085828a9f 0x1b7445980c11306 0x2444e785a5915a) (w 0x79c07c86770656 0xe220f3c0930042 0x7d423a832b0a46 0x8404980dd08a2)))) (q (q (q (w 0x2441c4409383ce 0x114401081e70126 0xfac1ab402181ba 0x16243954093827a) (w 0xd5e45689a083cf 0x77a1f5c9d7047d 0x13ac3d341df8446 0x11d41b681ac88eb)) (q (w 0x209a0d6c47f15ba 0x11443f581ad0dea 0x1a021b6c08f0cee 0x236c1dd40bf817e) (w 0x1da42fd88408777 0x23c1a7836c88eb 0x3e400e80dd0182 0x22f21b6c32b0042))) (q (q (w 0x1fac41888270396 0x163c21544eb869e 0xd3c0d684ea8857 0x19dc228825b0452) (w 0x23c07c801d01ba 0x6b61b6832b0042 0xdb612c81bf0df9 0x25fc37e8007047d)) (q (w 0x16f42ce80590382 0x102c14a40078b7e 0x125c24a8761034a 0x206438c854102e6) (w 0x27744fd8343066e 0x22cc516846d067a 0x1fac4188703121a 0x20ac41a882f1066))))) (q (q (q (q (w 0x2dba0d2c08f069e 0xa5612d83eb14de 0x19a408280f30eb5 0x183c448888f06fe) (w 0x11d4240833d0966 0x5cc03582f111ae 0x1b741dd8a691306 0xc2448689fb115a)) (q (w 0x1fb2079c8b3145a 0x1c1c441058c9e 0x37422881a50752 0x19dc0d6832b03ea) (w 0x69607c8021003a 0x29bc2ee80930311 0x28940f682a10127 0xd3c29c847f03c6))) (q (q (w 0x8e446a8277009a 0x69404781f50bd2 0x88420641ad8042 0x9740df871685e3) (w 0x1bf219bc93704b6 0x159438c82290442 0x22cc23689a90686 0x20bc41988310e06)) (q (w 0x5c405f857b106a 0x7d40478677069e 0x19c1a180e086ff 0x253441987190bca) (w 0x19dc2df81c30dfa 0xea40fa8171126e 0x7407c81ad06fe 0xb84010808f034a)))) (q (q (q (w 0x6940d6834f0852 0x23c0fa802101f2 0x86531878a803b 0x6963c782ed0e15) (w 0x103c14189c108ad 0x5cc37e87550452 0x7d428181a505ce 0x1e5406e867708a2)) (q (w 0x7407c878f0ef6 0xd3c3c641a58656 0x109c00e808f034a 0x8d430341a5803a) (w 0xd3c1bd41ad8dfa 0x184449c82df09a6 0x2062173c3e908a2 0xd3c3c6839313ca))) (q (q (w 0x28b438183fd13ba 0x1e2c17380070752 0x19dc04781f50656 0x69400e877b01ba) (w 0x87c11181ac85cf 0x19dc13341ad83ea 0xf0c2e187870efa 0x6940d6878f0ab6)) (q (w 0xb9c3c9832b0f16 0x275c37e437b803a 0x7d4111821f0c0e 0x71c140808a86ff) (w 0x197c0b9818f0eaa 0x15fc2c0870b04c6 0x183c473833d06ae 0xc241bf878f0966)))))))) (q (q (q (q (q (q (q (w 0x1df428f8a2d07fa 0xf0c0d287870eea 0x1e4445686950bca 0x1e2c33b877b06f6) (w 0x7417387930656 0x96c0558240834b 0x8e44b6827704ea 0xd0c3c741c78efe)) (q (w 0x5cc118870b0412 0x103c3aa811704ee 0x1d7c516845b0f06 0xf02104c8d911f2) (w 0x70c29142418a9e 0xf0c3c985bf0482 0x71c19582090752 0x1e540d2867703ea))) (q (q (w 0x7c447a4209803a 0xd0c2ee8b150e16 0x1e3c51688b307fa 0xa0622881c703be) (w 0x12cc0c282f10e15 0x1e2433b82810f26 0x8240e381df0f1e 0x7d422880dd034a)) (q (w 0x109c00e832b0f16 0x7b4049401d803a 0x1aac46a8a2504ee 0x19c29340938472) (w 0x107c3b687270506 0x19dc44387f910f6 0x19c54988e681bb 0x1fdc3b5872501ee)))) (q (q (q (w 0x1c4c20a8708834b 0x239a0e3c50305da 0x1cb40e580670b2a 0x3740d281c70ffe) (w 0x37633b816f02ee 0x239a0e3c1cb0e19 0x89a104c0671286 0xe43b6428183e2)) (q (w 0x1fe440d87bf10ca 0x8a41c042e7910e 0x1c0c21f86eb13ba 0x1f1c1f142f1915a) (w 0xe438443098cee 0x16fc0758484867b 0x23743ad437b8986 0x191420787090ed6))) (q (q (w 0x18aa1bfc5e5145a 0x1cb41c0c0f700ce 0xdfe1bf87ff0ee6 0x23a2068c0d1144d) (w 0x240438243bb80ce 0x7c0c043c38c4a 0x260c0fe81c9012e 0x19c1a183bb029e)) (q (w 0x182c45686c1091e 0x7e2f2864511b2 0x221405b854b0e55 0x1c6c06687ec812f) (w 0x205c216884b1086 0x1faa0c0c4510d4a 0x1c644198839019a 0x23c1a741c99062))))) (q (q (q (q (w 0x262435b80588817 0x105625989cc881b 0x26da213c03112fd 0x1ff4395877100ce) (w 0x10b633b83090762 0x1d1439788e30071 0x16223ac73b0e66 0xf0a247c6fd0dda)) (q (w 0x11d6397847501ee 0x19141dd81730e0d 0x11d446c85e50c16 0x1ce43a9874b0396) (w 0xeee205801d0cee 0x21e443880cd0e45 0x1e82066c8730fea 0x1cb439287270a06))) (q (q (w 0x12560b783ba88eb 0x204c42e80390ed1 0x13ae3fa88790f6e 0x27204fc09f0391) (w 0x164405a82af086e 0x8ec2df85bd09a6 0x7241d480dc8393 0x114404f80f90302)) (q (w 0xeec2058677011e 0x12540fa86fd046a 0xe43b3409f8656 0x1f2423e87b1101a) (w 0x87c114855105fa 0x12540fa86fd046a 0xcf438940398656 0x2244447871f0e5a)))) (q (q (q (w 0xe417384b3082a 0x22b448686c113f6 0x13ac33b809f0a2e 0x12540fa86fd0452) (w 0x19c23a40398656 0x145c45689830d82 0x30407582290b7e 0x6fc066825d04b2)) (q (w 0xe404fc2230386 0xeec195840b0cee 0xe61dd8177092a 0x220c43d879f064d) (w 0x3762818660819b 0x21d4438857d04d9 0x9720c0c87310f2 0x16ec07582270982))) (q (q (w 0x123c128819b0b7a 0x19dc0fa809f0dfa 0xe41dd840b0656 0x10b41bf4039892a) (w 0x19dc01c88d90c16 0xeec0bb84950816 0xe400e891a8073 0xbd44d1878e813f)) (q (w 0x27c3aa840f0506 0x19dc04780a90f1a 0x2a601c877b0f2a 0x22b437585930201) (w 0xa0c33b837b0f1e 0x1243c941018f2a 0x1d5420782830202 0x23c0548791013e)))))) (q (q (q (q (q (w 0x1e5400e87310cee 0x1bf2024c0390ef6 0x10fc0468229099e 0x19dc0fa8781145a) (w 0x23c54e878d0ef6 0x1e4c1068a2c811b 0x4aa046c677011a 0x2343c788ad0d2a)) (q (w 0x27c3aa840f0506 0x1e5400e87310cee 0xe601c80490ef6 0x22b43a486c10829) (w 0x7e3a8873b003e 0x1d1c39e86770aea 0x3e43a687390e62 0xe40b781730e0e))) (q (q (w 0xd342df4049803a 0x8240fe83a90c76 0xd0c03380590346 0x1c1c4e58049003e) (w 0x1cc433b81f502e6 0x5bc07c874d0e72 0x27f4542401f803a 0x2360e5804994d2)) (q (w 0x8a413781cb065d 0x1794060860d04b6 0x3dc33b808f14d2 0x1ce4398801f0e5e) (w 0x10ac4f9409f803a 0x108418540a99272 0xf2c2b887c10542 0x163c05484c9093a)))) (q (q (q (w 0x122054c6111272 0x1dc407b834f0802 0x163429780a90ffa 0x27c00f867703ea) (w 0x12601c808f0bd2 0x3cc51683fd0729 0x4061d885ad01e7 0x107c07b875d04cd)) (q (w 0x5dc0d2412b9302 0x4ac54289bf0396 0x19dc45686dd0902 0x404060825b0452) (w 0x7c2e186770762 0xe4047855b013e 0x102c19580f90092 0x20c43e3808c8203))) (q (q (w 0x102c00f86770202 0x1fac1d88266811b 0x1fc43f387f90fea 0x156c2e18677011a) (w 0xcac07c80490072 0x1dc41c0872a8093 0x2361f481770ffa 0x40652189e30ec5)) (q (w 0x2ae2095c7bb1085 0x4040e581470182 0xd8c3f641c987ca 0x1fc43f3875b0ff6) (w 0x182c09581c90f36 0x4ae2f2860d11b2 0x16ac4f48b07000d 0x29a452180f10ee2))))) (q (q (q (q (w 0x7262c688d90c16 0x21fc0d283a9000d 0x7fa0d2c1f510f6 0x6940e5826f028e) (w 0x97411481a302ee 0x19140e480c104b6 0x23409585e50c1a 0x1a046c08f03ea)) (q (w 0x2343f487fd169a 0x7c047858d0256 0x27c024832b0cee 0x23620581f50072) (w 0xa520a3c1770611 0x28b407983fd0182 0x51c2d6808f0762 0x7c01c812b01f2))) (q (q (w 0x102c46c860b013e 0x124046832b0cee 0xfa405485e88093 0x1e3c1528266811b) (w 0x156c046879314a2 0xe42e18677011e 0x1e1c3be8789013e 0x2a6024832b0f16)) (q (w 0xff42028b4b0f05 0xea41e58b07145a 0x1e3bf8789000e 0x1c36084150f25) (w 0x3e43c5878f115a 0x5dc385832b0152 0x7c04f80490eaa 0x19dc04781f50072)))) (q (q (q (w 0x7e0488522800f 0xcac25180398482 0x1c00e81f50ea2 0x2462818a768093) (w 0x28204bc177012d 0x3ac2df809f869e 0x2be459d825b0382 0xcac04781f50472)) (q (w 0xe2054c0070092 0x3ce003803983ea 0x3cc0b78a51012d 0x12433b808f0152) (w 0x5cc04c40498656 0x24f40508366812f 0x1d3204cc2390852 0x1d3c2be8091056e))) (q (q (w 0x25c397840f0132 0x11440fa8a630e96 0x16b40038677011e 0x25e00e87530092) (w 0xd9a04cc3610215 0x71410f822311fe 0x53c0fd874d01e2 0x1b043058645082a)) (q (w 0x19c45688d90bca 0x1c33b81730e0e 0x1d2a054c01d0e92 0xadc3a6834f0122) (w 0x103c251874f0afa 0x23c22880a90e5e 0x25c3a980070cee 0x1d9a048c049003a))))))) (q (q (q (q (q (q (w 0x103c3564097881e 0x1a4c335869f0d7e 0x27c59d40a9920e 0x16b404781f50472) (w 0x27e003832b0092 0xe642a880970d59 0x25e2db87c90572 0x53c03384750e45)) (q (w 0x25340f5827901e2 0x1bac3058097033a 0x102c45688d90d82 0x7d437e823114a2) (w 0x1c048816f0cee 0x23c024832b013e 0x16941d882d2812f 0x1242d686770182))) (q (q (w 0x3e4195809f012e 0x2440bb8097139e 0x24647881fa8093 0x40a04bc7670e29) (w 0x28b445985830686 0x20e204fc8ad0dba 0x1c644198761088e 0x16b4228809f0762)) (q (w 0x40e0e982da81e7 0xea085c8b90a39 0x1ae42528ac1127a 0x17a411c8af911aa) (w 0x4f413c412b926e 0x89c14081eb0bba 0x4ae0be812b03be 0x19dc2df83a91165)))) (q (q (q (w 0x1d444628414828f 0xd0c1958749028e 0x4ac0e182230e9a 0x23c22881f50e0e) (w 0x1c024801d0cee 0x51e49b81988257 0xea4060802504b9 0x1ac2012ca2d14d2)) (q (w 0x3c401241998536 0x1764053827907fa 0xa0449e81eb0bba 0x7d41958147044e) (w 0x124095816f0cee 0xd3c1704025800e 0x65c19b80eb0b7e 0x6fc57c81c3032a))) (q (q (w 0x94111808f0256 0x4a2012c049000e 0x774531859f0ade 0xd9c13a82770852) (w 0x5dc10e8221129a 0x23c0fa802502e6 0x1240038937003a 0xbd41118320804b)) (q (w 0x87c3c4808f03ea 0x103c1ff8007004a 0x1e5433b816f0eaa 0x126012801d0e62) (w 0xbd4053c223028d 0xa0436f85dc8257 0x51e385878f0686 0x6962df80eb066d))))) (q (q (q (q (w 0x6943c984b313c1 0x1e2c0a381950386 0x124095878f0656 0x1c012873102ee) (w 0x23c0fa8677003a 0xa7c17c80e4800f 0x960b08006803b 0x1263a683b31065)) (q (w 0x51e38483430ed9 0x1d6c3fc840f0cf9 0xf43ff87130fee 0x1ce41d987ea8393) (w 0x22cc452814683a7 0x1cb4067888683bf 0x51a0efc1df019f 0x1d820ffc45315e6))) (q (q (w 0x2af4207872f0766 0x74c2de857b03fe 0x3e40ef83a90526 0xe240ef41ff804a) (w 0x9407c81ff08a2 0x3e4012840b0392 0x7264e5823c804b 0x23243968185110d)) (q (w 0x5a401241df910e 0x960038165000e 0x9220ffc2f50481 0x7cc31a42098626) (w 0xde21c803683e7 0x196203ec44f00f9 0xf4135420d8226 0x90601e826e8477)))) (q (q (q (w 0xa42124c03d04d1 0xf43d14267807a 0x9ae01e88ec84d3 0xb3a136c44b138d) (w 0x14f403f426f90be 0xa4601e88ac80ff 0xe8214ac0ad0519 0x65c0a542a58a6a)) (q (w 0xade2f789c48297 0x1062167c5f10f41 0x12244cd42db8876 0xc861f4854e85cf) (w 0x732197c5f10829 0xa3c36141cd8a7a 0xd3601e8a84867b 0x6121b1c48d08ed))) (q (q (w 0x5d402f41858bea 0xdee0bd805e86cf 0x25921bfc43b0bf5 0x10ec33c4381887a) (w 0xe864c488b6872b 0x9b2020c03d0081 0xf43dc426d8a6a 0xcf6221833c8777)) (q (w 0x57a0d7c197035d 0x17b4508415f8882 0xf9601e89d48797 0x13e413a848b0aa1) (w 0x54c13b43ff930e 0x245a20ac23904b6 0x3920a5c14b0a32 0x764f4801d0c5e)))))) (q (q (q (q (q (w 0xacc4d7814b003d 0x9407c841502ca 0x7d4228808f000e 0x25c28182b68833) (w 0xe6415c87c90dd2 0x36406b8188856f 0x221406688728573 0x1cac1a180ee819b)) (q (w 0xe661a1858281df 0x14742a484b310e1 0x10ae06680ef0732 0x1b1c44e82770452) (w 0x1a5434d86991186 0x77c22886a50532 0xcac205801d0533 0x105420c81650712))) (q (q (w 0x5840b48451011e 0x35c06c802501f2 0x1e40c5401d800e 0x57412d8029046e) (w 0x102c14c89e9003a 0x3e420a816902c2 0x10641c4808f004a 0xcac228800702ca)) (q (w 0x1b1c44e842a803b 0x1a5434d86991186 0xe841c4845703be 0x5a412d825d0452) (w 0x1a940a9841502ca 0x1c0b080250242 0x5c400e80f908a2 0x76047834f011e)))) (q (q (q (w 0x16c31884e90bd1 0x9e413b81eb0462 0x9d2012c01d011e 0x18c40f881e300b6) (w 0x9fc19b40d78852 0x940a9811d01ae 0x9600e800703ea 0x14435e83fb1355)) (q (w 0xaa4157824503ba 0x16fc4ef859b07aa 0x8dc0df81c30b76 0x9e413b89af0076) (w 0xfa40b28161126e 0xc5c4ff818a8077 0x171421982ab0626 0x97412d81f10bba))) (q (q (w 0x48408e8119066e 0xfa44e5803b02a6 0x23c22881f5004a 0x1c0b48161003a) (w 0x51c1a188cc804b 0x77e51688b311ae 0xbf213fc9cb05c1 0x1e9c2db80970d9e)) (q (w 0x94437e40978026 0x1ad43f642998bb2 0x1a5401e87eb0ff6 0x1daa154c457145a) (w 0x210a189c76f13d6 0x1014420884713ce 0xf438189dd0626 0x13642a682a9020a))))) (q (q (q (q (w 0x114404b82990a02 0xaa60fa827f05ea 0x168c01e892b0bb5 0x7d414c431385fa) (w 0xa642a685e88533 0x88c154813f0626 0x7d413f821f05ea 0xe240b48161011e)) (q (w 0x74228800702ca 0xbb4389413f804a 0x272c28742998ff2 0x4fc3028521044e) (w 0x9400e808f03ea 0x61209fc00702d2 0x1ff438981858966 0xf1c189c7f90fea))) (q (q (w 0x25e0ef8097007a 0x1fd43fe832f0e25 0x1a6c01e86c70ff2 0x102195c457145a) (w 0x1a5433d86871186 0x1ce43f6810504e6 0x1fd43fd879b0ffa 0xf43fb87eb0fce)) (q (w 0x642020c4510712 0xff4490823f14e2 0x25c195811f0236 0x25e0cb8195078e) (w 0x203c3f683ad04b9 0x1fec3ad83130b52 0x3c401e87eb0fd2 0xfac0b886fc820b)))) (q (q (q (w 0x77c516811b07fa 0x23c0fa8097020a 0x5a40b08025003a 0x54c22881650712) (w 0x88c04bc007027e 0x5a40b082a8820b 0x1c22881650712 0x940fa808f0a42)) (q (w 0x41400e8097043e 0xff449280088323 0xf412b8a2d12fe 0x12da0efc2fd047e) (w 0x67c21085db11c2 0x1fa43ce807d80fa 0x248403e8192847f 0x8fc01e8a2d07fa))) (q (q (w 0x47c08d82f503be 0x11440b283890322 0x23c003813f02a6 0x25c10f802503ea) (w 0x143a03ec105003a 0x5c42474097832e 0x23c0128097020b 0x7d40b489cb03ea)) (q (w 0x7403e83e9000e 0xdbc278812e804b 0x54c090811904be 0x1f611c88d504ee) (w 0x54c06c805301c9 0xaac18a831f02b2 0x17740df852504ba 0xcac1fe819513ee))))))))) (q (q (q (q (q (q (q (q (w 0xe240fa819503c2 0x1f40b4845102ca 0x74012808f0bd2 0x14e0478171000e) (w 0xff449283bf0aa1 0x5a40fa86fd0656 0x9404785e900fa 0x1c0b28389003a)) (q (w 0x23c0b8805308a2 0x25e135883080a7 0x7d407c89cb00a5 0x23c1a7800702d2) (w 0x1c2288165097e 0x214a012c01d004a 0x140c2a140538a06 0x16c437186c7059e))) (q (q (w 0x5c442c889910a2 0x215c42c885b0afa 0x940b2882906d6 0x5ac012885502d6) (w 0x16141318482811f 0x16d42a285490b0e 0x140c17840f98b62 0x214a08cc03d0506)) (q (w 0x3e444c811914c6 0x174448686c7113a 0x23c20a87ef007a 0x1c740b0876510aa) (w 0x1d0c42c880902d2 0x20a40b2836b0f5a 0x23e012816b10b6 0x1b42d884910ac5)))) (q (q (q (w 0x1bc433d88c3113a 0x23a07cc35d0dd6 0xbd40f7408f94a2 0x54c13c411b8452) (w 0x9fc0f884e9066e 0x17a40b489cb0c62 0x214c283818e823f 0x98c2bf834f0cbe)) (q (w 0x16c419d834104c2 0x20242a2854906ae 0x243444e884d0f5a 0x12a209fc7010d8e) (w 0x72c16181a30a72 0x2264531885308f6 0x1fbc01e813f0962 0x1c740fa8855023e))) (q (q (w 0xdac3a1885902d2 0x940b5885702ca 0x4fe11184de823f 0x21420acc51b0852) (w 0x294408f418f85ea 0x940b5808f1052 0x15ec28085d8823f 0x14e4428860f059e)) (q (w 0xf442c88ad0d82 0x64452888548323 0x47c2f4807d0fde 0x594414836b011e) (w 0xbfa047c02502d6 0x5dc08fc71d00ce 0x1a41b084dc8323 0x5441d183a500d6))))) (q (q (q (q (w 0x183c2d880c9097a 0x2164404836b0e86 0x231c45686dd0f5a 0x64448689270bca) (w 0x1c042f28641118e 0x1ae01288590afa 0x304324847302a1 0x8a4121825b0306)) (q (w 0x231c58e856506c2 0x60e48686d30bca 0x9940c1846d031d 0x215c41487ad1012) (w 0x8ac25c4183804a 0x1594284850b06b2 0x15f42368819163a 0x243436987010d92))) (q (q (w 0x16c40c187ef031e 0x214c45688af0dba 0x15f441487ad1012 0x2a74012885b10ae) (w 0x3041cd86908307 0x19c48689830da6 0x60c1c481770e3a 0x1ac42a88590afa)) (q (w 0x20a43c2885b10ae 0x1ae012808f0cee 0x3dc3a1816f0ec9 0x2a6c3a941838192) (w 0x1b44336857d00ce 0xe143c7418f8cee 0x64633b874d0e4e 0x6041ee81310d59)))) (q (q (q (w 0x23242ab878b10e2 0x2a6a098c1910cee 0x1c2439781df80ce 0x183c16e813083df) (w 0x231c0c785b10322 0x22b42f286dd0dd6 0x77c3a441318cee 0x84531822b8e46)) (q (w 0x63c46381910c1e 0x8609886770bca 0x1e4439481df0e9d 0x21a010c6770042) (w 0x30c130826300ae 0x185430980df018e 0x1c6403388ad05a6 0x20043b08781106a))) (q (q (w 0x1cfc41c87a51056 0x20da010c6770042 0x1e4c395875103be 0x8601080578cee) (w 0x3dc114827b02c5 0xf742b381c501e2 0x231c369839b03f6 0x179448689830c82)) (q (w 0x1c1c2be80670e02 0x1cbc398874f0ea6 0xf8a043c677076e 0x231c063833b0772) (w 0x19c2f282d301c2 0x1c6441983bd078a 0x20ac40087610f02 0x84043873f0f4a)))))) (q (q (q (q (q (w 0x5e4528867700ae 0x23c035817502f6 0x3dc51e87ee8043 0x15e3b28a6901e2) (w 0x15c03381730e39 0x19dc3a180c91306 0x8404787851052 0x3dc3f7406b804a)) (q (w 0x182c12d814f0472 0x19c4c188d90182 0x5dc0b7871d0eca 0x19dc012878500d6) (w 0x1e2a035c021011e 0x140c167808785ba 0x1b044088a510322 0x19dc46c88ad0c16))) (q (q (w 0x30e3c087930f2a 0x5440338a3d0e25 0x1572063c8d90c16 0x3dc06380c11196) (w 0x7bc30583dd01e2 0x5e4061867711b2 0x84035817502f6 0xedc3a940c7811e)) (q (w 0x304465830881bf 0x19dc46c89830c16 0x30c063871900ce 0x5ec0ba8021011e) (w 0x1392010c06b02f2 0x1dec0e5834d0ac2 0x3c4172804f01ae 0xd5420d83f507e6)))) (q (q (q (w 0x7d400183a30f06 0x236434180250f0a 0x1e443c687010d92 0x28643c1406b8cee) (w 0x15a42b2835d0af6 0x13840e282750452 0x30c1c980868187 0x7d421486310a02)) (q (w 0x8b2063c78d0f22 0xd740368b1d057e 0x194301867505d6 0x1f0c40c830503f6) (w 0x1e1c3be87750726 0x1e0439883b70e16 0x179432288d90d06 0x19dc3c887010d92))) (q (q (w 0x1dec043878d0396 0x1c04364817b018e 0x31433b890d0da6 0x1e4c1db806b0196) (w 0x1e140bc87310042 0x1960478781004a 0x1e3c3188501059d 0x23143c981f51396)) (q (w 0x19dc531878b153a 0x194012878502f6 0x78a032c08f0042 0x235413b804d127a) (w 0x106c3e0406b8472 0x14042bd84250bae 0x19dc3c782cf0c1e 0xedc23f878b035a))))) (q (q (q (q (w 0x1cc403288ad0d82 0x1e4c012878502f2 0x23c33b80210f02 0x23c012878505ba) (w 0x23c01287851532 0x1b621482e080cb 0x1d9407b87ef02b2 0x53c064874302de)) (q (w 0x21e46c860b1306 0x10a413c86bd0c61 0x3c43f785ab02b2 0x32451180f707b6) (w 0x5cc1c487430eca 0x21c033871d02ee 0x20a446c860b0d06 0x16a043c02503ea))) (q (q (w 0x18c413c827703da 0x277c3de846880b7 0x106c0918a1913a6 0xf8a062c42900b6) (w 0x3c446c860b07ba 0x7d4214805b018f 0x194043817902f6 0x16e04786770042)) (q (w 0x3dc2ae81870e25 0xc241ee81ef0197 0x16c06bc8d90c16 0x21c0ba817b02f2) (w 0x194010808f0cee 0x53c0e288d280b7 0x1b3432288c703f6 0x18c444c85010a8a)))) (q (q (q (w 0x19c09589cb10aa 0x19dc01281f50e3a 0x9b2043c021011e 0x1844bd83a5057a) (w 0x23644c18a690d06 0x5cc1c487430192 0x298c043806182ee 0x16c032808f0cee)) (q (w 0x53a043c0251052 0x236430589830306 0x19c030871c81c3 0x20a404387ef01c2) (w 0x1940478677004a 0xb3c1bc406180b6 0x3c413c81c503f6 0x1914360819107ba))) (q (q (w 0x1794456822b0c16 0x21e280867711b2 0x4ae50c8b4f0b45 0x7d44e580870c61) (w 0x1c640bf8826810f 0x272c09580870ec2 0x19dc0fa8a63153a 0x8402d8065011e)) (q (w 0x1840bc817b02ea 0x182c06583dc80b7 0x21e33b88d903de 0x5ec0bc805b01ad) (w 0x23c33b806102ea 0x32402b405b80ca 0x1c740bb81730e86 0x1ac3f780e100ce))))))) (q (q (q (q (q (q (w 0x194047867703ea 0xd3c012882900b6 0x24c097825e80af 0x106c09480150156) (w 0x1340f181ed0bba 0x5611c88d504ee 0x35a030c0ab04bd 0x17a433b81f5002a)) (q (w 0x5d40bd81791532 0x23c032805b00ae 0x7dc24b40218042 0x26ba02bc46d09c2) (w 0x52c122805b823a 0x21442f489890942 0x225c4cb88ad00ae 0x140c25885450d82))) (q (q (w 0x202c0ff88550392 0x214c0fa885710b6 0x22c2f24057804a 0x1fbc01e82830396) (w 0x5840b4876500ae 0x94429885b0042 0x1c04320811e80af 0x94032c8d90c16)) (q (w 0x8f42818b66811f 0x1fbc0ff842910aa 0x1d0c3b280c91486 0x182c047817702e6) (w 0x1e1438088d90d8e 0x7d442980570cee 0x9442d88290042 0xc5c01a4057869e)))) (q (q (q (w 0xc42ee82090866 0x48419b825d03e2 0xec0a981550c7e 0x2fc2cd826502c2) (w 0x1943c2403b87d2 0xf40e340658cee 0x19401d87ef00b2 0x15c1f489cb10a6)) (q (w 0xd3c01281f50042 0x1fbc4a682768077 0x1d944c480f101ee 0x1e143a180c914d2) (w 0x5a40bb81730cee 0x9441480210076 0x3ac20a84a28077 0x2be412d893d1262))) (q (q (w 0x46c42a40578472 0xa0c0fa8119087e 0x943f7885b0eca 0x19c070406582c2) (w 0xd3c42980650f0a 0x1fbc01e88290e3a 0x94010803b00ae 0x23e0648a4280cb)) (q (w 0x5cc3c287430eca 0x182c032816902ee 0x15c3f7803d11b2 0x94010803b1052) (w 0x15c04684be80af 0xee01089890076 0x1e542a2850305ad 0xe601c802080af))))) (q (q (q (q (w 0x1963c681cb0115 0x2a74046c9cb0819 0x1dec3aa828300ca 0xe404385e50f2a) (w 0x5e40bd817503ea 0xec0b586770042 0x14641d0403982e2 0x97412d848505ce)) (q (w 0x260c30580c10612 0x1e0438c806711b2 0x5d401081f50072 0xec0b5867702f6) (w 0x1e0c28085c08073 0x1b24369835d0186 0x15ec380890d163a 0x1e443c68393017e))) (q (q (w 0x1960b586771532 0x68c16181cb1021 0x1e2c03280590ef6 0x272c0b586770f02) (w 0xcda032c1f502f6 0x26bc0f182370fe6 0x7d4063827904ee 0x5e40bd8a990cee)) (q (w 0xe41f4806502d6 0x35a043c0210076 0x19404380c38cee 0xfa40b5817902ea) (w 0xe401d817b0042 0xe416e803a8073 0x72c141808a8073 0x1e543aa878d0ef6)))) (q (q (q (w 0xd3c33b85e50186 0xe4251817b02ea 0x19601d817902d6 0x19449c84630615) (w 0x8601d80210072 0x8f201cc46d02bd 0xb3a01dc1970386 0x3fc1b240658a06)) (q (w 0x20c41db874a810f 0xbc25587da8187 0x5ac11480db1176 0x96412e8179046e) (w 0x1f8c3ee857d0a06 0x1f7c00083cd0096 0x24cc0df81c30fc2 0x8423d8197042a))) (q (q (w 0xb3c44f88a8818f 0x1f4c15e83348197 0x1b1c1a383a50a92 0x22a436e86e30cf6) (w 0x1de41db84b30192 0x298c0b587370fb6 0x1f8c3e8857d02f2 0x24cc3f087df0096)) (q (w 0x31c0cb8021042a 0x95c1388948818f 0x35e10081d70572 0x6c40f440e18a1a) (w 0x14f404080e1041e 0x38402087ee81c3 0x1060b28161007a 0x214c1e5857d0811)))))) (q (q (q (q (q (w 0x27c256885b10aa 0x58435281690082 0x8402581650712 0x223407788848083) (w 0x1a941c4804110b2 0x1060b0816502d2 0x4c15b83b101f1 0x9bc3d386e90b6e)) (q (w 0x1c5c118884f0422 0x80412c409f8422 0x27c077c27501c3 0xe041a1864a813f) (w 0x2234442887f0e56 0x1fea07cc859106e 0x1d6c3f687eb0aee 0xf4019809f0fde))) (q (q (w 0x27e10c86a501f2 0x215442986eb0d59 0x3cc456885b10ae 0x86435280f9013e) (w 0x9641e4825a813f 0x15ac070c0e1079e 0xe2422b8699113a 0x219c086885e8233)) (q (w 0x1c5c365886f10d2 0x269c070810d8452 0x15f406541198232 0x215442988510a06) (w 0x38208dc85b10ae 0x46c08c811f867e 0x140c3fc41198712 0x4be14c87f70ffe)))) (q (q (q (w 0x1a5437388e71089 0x22b451680cf0ebe 0x46c08c812f007a 0xd2c39540cf8712) (w 0x2164446888510fe 0x27c0b78389019e 0x31c02082110432 0x35a020c0210096)) (q (w 0x4bc090865113d2 0x46c0be80f3007a 0x1c5c0868862813f 0x4bc08b8277019f) (w 0xf4c3a640d7807a 0xff41cc88330f1e 0x22b451688b30dba 0x46c04f816101ae))) (q (q (w 0x27e10c82110712 0x75c09180d50151 0x228c4c3827704ae 0x24bc44e82b70ad6) (w 0x5bc10886970d32 0x221c473872c8153 0x115c22d8147081e 0x5bc10c812f0152)) (q (w 0x103c1a186188153 0x1d8438c85030966 0x20e44198831105e 0x86405483b108aa) (w 0x18cc4a340a982de 0x9dc13a88a30246 0x213c26f87ef0e2e 0x2a602582110152))))) (q (q (q (q (w 0x214c42886c100c9 0x3cc456885b10aa 0x27c0b780a9007a 0x12c10c8041018e) (w 0x5bc1b540418042 0x3e428180b705da 0x2234442887f0e56 0x8640208859106e)) (q (w 0x229a020c0210096 0x10404fc1b30a76 0x8402580c708f6 0x14dc0ec83fe8083) (w 0x1c4c0c287ee8153 0x2de01e87f90fea 0x35e3f583b10fdd 0x8402580710081))) (q (q (w 0x140c1db80ca8083 0x1f6c39b80f38afa 0x1f8c3ee87e50fa2 0x4a207cc7e10fbe) (w 0x1acc167406180c2 0x1d4c086c46d0a06 0x20ba08bc7490e9e 0xedc41c8835021a)) (q (w 0xedc3a6410d822e 0x33c07041179066 0x33e01080f90422 0x261c499806504dd) (w 0x30c08b810d038a 0x1b040108211023e 0xedc3a44065915a 0x33c032410d905e)))) (q (q (q (w 0x5e40b580f9018e 0x382032c0210082 0x19443682110e2e 0x5e4063802101f2) (w 0x1fd2032c04102d6 0x1ffc3fd87f901e6 0x33e3fb87390fd6 0x1e543a980f71445)) (q (w 0xb3c307850308aa 0xa0c0c040e1807a 0x37444040f390f2 0x3cc167860f01c2) (w 0x20e206ec03d0aae 0x434167850301be 0x1e3a061c0dd0186 0x20cc3a6841f1446))) (q (q (w 0x1b74375860b0186 0xf445688d90d82 0xf417940c3819e 0x1ff43c987710192) (w 0x19406188370ea2 0x1040b5817902ea 0x89c29a810280cb 0x30c10880a88187)) (q (w 0x8403883cc8187 0x31c23c80650186 0x1060b8804102f6 0x15f42ff82630b65) (w 0x1f843eb87970faa 0x41338285050e 0x1cdc3ac857d0606 0x86c3f087e50faa)))))))) (q (q (q (q (q (w 0x86c0444065828a 0x1f8a044c16500e3 0x2240b0821b00ca 0x104044838900e2) (w 0x7541e640658042 0xa2c0ea800080e3 0x104032802102d6 0x19603d82a48083)) (q (w 0x12c0bc816b0945 0xf7c4518af88113 0x17a411c8089098a 0x2244a583cc8113) (w 0x20e2044c0410042 0x1bf2061c85b0762 0x17a411c85310142 0x2240108071153a))) (q (q (w 0x10604482f50082 0x1e4c3c584b300ad 0x10a41ef40578f1e 0x1b9a038c23908fe) (w 0x3dc11d40898686 0x101c04340a18506 0x1dec3c687550f06 0x943c240878f1e)) (q (w 0x1041a7806c818f 0xa8403e809280db 0xd3c23f81e3144a 0x8e446a8277009a) (w 0x29c020806d0bd2 0x8144c3404d8082 0x854054407d85c2 0x1f42f440938c0a)))) (q (q (q (w 0x10402684790126 0x235410582588083 0x86c02085e90472 0x841e64041809a) (w 0x1064a580410043 0x1e9c19283b109bd 0x177428080ca809b 0x35c3fe407d8af6)) (q (w 0x29e10c80b68127 0x104531806b00d9 0xbd4020864d0042 0x182c19e40218082) (w 0x1ae38b80ee8083 0x11d2036c2371239 0x21c2054c4b3139a 0x2a605488790216))) (q (q (w 0x2de13c81d10319 0x9e413b82370311 0x35e29e8332819f 0x18ba06ec05116b5) (w 0x33c13c8051001a 0x10e40b840cf93d2 0x3861b3812681bf 0x59c1f8812d13fd)) (q (w 0x2c21c857904be 0x37c02f856f08fe 0x15bc23f8573091a 0x9f407040f381be) (w 0xbc096803481c3 0x3cc0b383f1004e 0x258c0058239144a 0x48402f8a9908fe))))) (q (q (q (w 0x4da079c0df01c2 0x258c02f84390272 0xad4500801f01f3 0x237c2f4852f01e6) (w 0x10e4070812112c6 0xc3c06f805f0016 0x1e342228830803f 0x10e4177805481bf)) (q (w 0xd943b040e180be 0x11143e387eb1066 0x91c183813a81e7 0xeec271822f05d6) (w 0x18344cb86490ce6 0x1bac30085fd0c42 0x164c07d80fd0dee 0xa0c1b281cb0a06))) (q (q (w 0x1dd43aa877b0f1e 0x107448f80f30efa 0x4b407083fd0836 0x2c21c855b1426) (w 0x258c1ec805f0032 0x2361bd808c81c3 0x3ee02a832308d1 0xad450080f90119)) (q (w 0x11fc29780df01c2 0x7c005856f0bd2 0x17c4a5895f12c6 0x10e40b8827d0872) (w 0x1c3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,95663820357678),(1,12618090910408166268950),(3,711639116379045935),(4,1026919682631073927),(7,1026919682631073931),(9,981883686357368922),(10,5132051340824917123685576982380700),(11,810742502202146832),(14,1134977481351872559),(15,136899600638047),(16,136354341060702),(18,70375254507567),(20,1171591),(21,1071978771065159815),(25,10603716638),(26,114362766901390),(27,123160269013145),(28,284758551601751309691830812694),(29,138555177189545),(30,516155),(32,15827716275247633391633),(33,711652314142826630),(36,1080947480969617497),(37,1135039062526509102),(38,9150593965844059193433),(41,8634085101539662078048),(42,1013430877135913114),(43,7464550730885870877420292431413278),(44,133053390684326),(45,102815948333195),(46,586850075887736166076705276042),(47,1835103),(48,65893024957571940654211210),(49,1139547611298791576),(50,1058472371168862347),(53,1026923531123130536),(54,1026927380219191471),(55,76473708765688922161709228),(56,76171477315285565692141742),(57,71939794188743396533059756),(58,1139547609956262040),(59,136905372426419),(62,76473597986079859039592536),(63,96218677297287),(65,1058470170803429546),(67,4868357726708106529163214493966366),(68,76170370064718250629636177),(69,1950091627960066090),(70,623997044361407791257596837983),(71,86441664482177448642060313),(72,28412044368901199901179918),(73,1117015865373171770),(74,136354408104026),(75,11142887310116333674510),(76,156544844363359427010355186348799643697158),(78,549711876443407409131537268882),(79,9150666051479267565736),(80,11585118260681968443421),(82,75263934283211826116313222),(83,4868347825001181052084909194805311),(84,61149599567608199878102809868120236129),(89,16308936854),(90,134704335896755),(91,1026923530653221003),(95,139104597442794),(97,1135030259722166361),(98,5132063721132004342218542328275118),(99,8264852984138056458270),(101,4464634545524142039128),(102,7505115550093248009750285254524978),(103,8929224051201773092998),(104,12147957907),(107,999910181239644302),(110,1071978771064905867),(111,128653464518751),(112,1121516716221849695),(113,138555109933185),(114,106662426919046),(116,69290938346567771454956415572857290778),(119,12550815919),(121,4868238865723734196135961089663007),(122,40378910957826702094111176657683841050),(124,9335174016364524585055),(125,72241619756727340740837530),(128,86446239585475346231975958),(130,8929224033059361636520),(131,38689205319406831163392026),(135,14966735007),(136,36574286156395327020269648),(138,76171182144862937689718954),(147,837756402579759239),(149,76473708765686172778979508),(150,1026944424327389378),(153,131407277523112),(154,1117015864567865390),(156,139103053267039),(159,1085490667579605088),(164,16309305491),(175,34760233285634986286137366),(182,13651712129607257440306),(184,1892574),(197,873796743799586950),(201,873797843311214726),(204,9335174027361922982082),(208,316941969976580766388065656857),(210,9335174025160147959961),(211,284753715345052500267926495246),(212,139104059891867),(215,1139547610426065065),(219,123160268374106),(220,1135041810500378803),(221,130857454854339),(222,1117024664621293736),(230,11745353866),(231,1040456870798917782),(233,837753100084912186),(240,1053944579064430763),(242,1053944578930204810),(243,614061785242683180695385620511),(249,138554573168781),(260,128657693171867),(262,102815948316811),(285,1414163272303001626),(286,1135044011537268916),(288,1414162721943142426),(290,106663769268362),(292,1414163272303001642),(293,589328374629706489465985630350),(294,128108541304966),(308,11585118278274758623261),(310,129207314727054),(318,1302623),(320,1080994214375129232),(324,15503605935),(325,16174530623),(326,102816283811987),(328,227057741840443),(329,1134990677303369817),(330,12550594707),(331,104575551798932480008347677),(333,16711819465),(339,2353044267738901815593413902573582),(345,136904567423128),(346,133056008249549),(352,1071982067720773774),(353,4722789855322632962086),(354,1135039059170943022),(355,70428415494721391773728902),(356,936859786657513607),(358,569519823360473813782172385414),(359,1657391190910009447),(362,9298280542513910939817),(364,594283158688024219005331275946),(365,12987070839973862924305),(366,1892577),(368,9335169527061636006068),(372,139104530301109),(374,4169450602750737580049),(382,837768498281513018),(384,9298140900131283918875),(390,114852675792881974466011165),(391,1785951),(392,589328375662890811122643386510),(398,126458401448070),(400,136905439977641),(402,1116991675178483832),(403,13651113095330943262770),(406,123155503849561),(411,139100771680406),(412,810746350761476216),(420,1925215),(423,1925342),(424,1085496715900305582),(429,1914157943327957072),(431,120409073991837),(433,614092315121309640780722897090),(435,1286239),(438,15436497070),(440,133055135768722),(441,1013396787711590534),(443,14966661279),(446,12765561280205473407007),(447,316941969865886777400950497302),(449,119861331779735),(451,1135041812513841332),(452,136354475475033),(453,1121530462668038296),(456,9187573052621572128936),(457,8929278060856559296542),(458,316947410253454002462005059606),(463,71939720181062681064751242),(464,76171514204273412018692263),(467,999920078253801619),(469,9298275989428407902297),(471,999913478230827143),(474,16443154598),(477,11585037196439035723823),(480,9187564042673940971688),(481,86745039725285669549088794),(486,102266259095598),(487,12550750355),(488,136905574064281),(491,136349643186265),(493,103372086810108639601950742),(498,1292591920887226382),(499,1139547611231813862),(500,16980582641),(503,136901278662824),(508,9335169514413695025309),(512,9150639005139001606187),(520,127005338452110),(521,127558382452825),(527,8855274911783164182555),(528,9335079443522806939842),(531,1035937327380496551),(532,128655411290286),(535,9335079443521531822237),(538,1974367),(554,1135040155125456982),(558,72543814295618803889012880),(560,125356406571176),(563,8633778846316015902747),(567,1085496717980688557),(568,125903880405126),(572,16242229475),(573,16242262243),(575,15705358563),(578,1135044011537268886),(583,8929260061856380600488),(585,2535581007247903430780451551420442),(588,1139547611231805608),(589,35063091988392191936053318),(595,106665178710162),(602,1058442130840731787),(605,1914091971288039519),(611,12148064403),(614,873796744135131270),(617,1080992019110232232),(618,9298249016216605442267),(619,1117024664621220008),(620,15906717905),(621,15503581334),(623,1008905284121591904),(635,626469599635666149152424263874),(637,130857655943341),(638,1090000867967975594),(642,1135041811104358579),(646,13087662239),(648,120960977617035),(649,76473450479738993033724076),(650,2332702436106670082203650344820753),(657,623997044361407791257663946920),(658,1080994218401956012),(660,1135039063399170220),(661,8781708651457184252043),(665,711654509138894875),(673,123160201347168),(675,6862891406993494630427),(680,1026919683100868776),(682,8412589094907325833362),(684,73148498426724169733521542),(686,837756402310529047),(687,9298212957725321977899),(695,1925339),(709,9187451394953929654332),(710,1876088),(716,12765709898993713274909),(721,1117027414004367540),(727,1139547061408858291),(738,139104932831445),(741,70727990267133884027461647),(742,1089998668676251814),(743,1292567181070254094),(744,1909594969065898043),(753,6604510890821396422682),(754,237503102304318),(773,3514655),(774,3547451),(790,136905506881717),(791,599230082477696399194557923467),(792,1139547061408858292),(795,95668182712366),(797,3383599),(799,8264857502583775559738),(800,3481903),(803,9039913525041905909856),(811,9298240006267967594700),(812,102815948292235),(813,1135026963334570077),(814,9298280528218313679027),(818,711649014735487006),(819,126456924520550),(827,10603716655),(829,3383639),(832,1139544862251368620),(834,1058448728514674830),(835,3383643),(836,136905574195431),(838,3514715),(841,1080944184179867760),(849,1116972981198831736),(850,1135030266030686301),(851,8633787863964255625246),(860,133606099345582),(861,139104932823253),(866,3948013091778682150929),(867,3481969),(869,1135043461781430389),(872,9298275992726473170974),(873,3449203),(876,711616023278788623),(877,12148007059),(880,38689094629935189986885658),(882,136904768397462),(887,132506252296327),(890,38689094625415645897154582),(892,124806650757288),(893,122607224176686),(894,126455783997608),(895,139104933011692),(896,233105055793214),(907,1026923531391565992),(939,8412526040113757872262),(979,98967590600790),(983,1008886590141939808),(985,8265136760400524222620),(986,71939572769237477339783302),(996,1135006073687965820),(998,139104597450987),(1025,13087522911),(1039,1053945129088696492),(1086,2596388618048186549767325765558303),(1098,1071978770662498446),(1101,1080987064529297504),(1104,1121530463741403286),(1105,102816485335207),(1106,38690238350587407786033181),(1107,74962256325246109491724454),(1110,227057741840446),(1113,4722803383716452892734),(1114,86867861291024),(1119,129207382008018),(1123,3547423),(1125,16308986006),(1127,11745304711),(1128,8043694749677467713692),(1132,235304079048766),(1135,1843375),(1138,9298240007917838819515),(1141,10588949062300115591190),(1145,42041886293353041827052630464945422555),(1147,80273610948694),(1148,3514721),(1150,14631026783),(1152,3416379),(1153,2580767),(1154,810743601982406702),(1157,8412728729038447321282),(1158,230906032537662),(1159,9335079445721964413122),(1160,999920078253826202),(1162,8264857497636577525856),(1164,2028448957264014187361744988487686),(1167,138549069316191),(1171,3449175),(1174,2892119),(1176,1121529912374952103),(1179,2072805),(1181,8634085096041432768608),(1182,12550815917),(1183,12550815883),(1186,122605210910736),(1189,1818799),(1190,125356876390545),(1191,1949921),(1192,3416411),(1194,138546787516462),(1195,8227896424701978992655),(1196,1117015863494451230),(1197,136354475286641),(1198,842270998262898835),(1199,95668115595310),(1201,15369224287),(1203,102266259619903),(1204,96218677321867),(1205,127558852591791),(1206,16308985991),(1209,130857387450534),(1210,1026923530921771158),(1211,783706608773414958),(1212,136350046027871),(1214,3468199575932683599886),(1215,1035923583082487942),(1217,4722789855321559056398),(1218,136355549806721),(1219,12550840490),(1220,2040037),(1221,12550586515),(1223,1026923530921762951),(1226,1080987070167130256),(1228,309521584070648513799190675530),(1230,67707926414583520707149968),(1236,3416435),(1238,128654538793098),(1239,12550774938),(1240,125356406562984),(1241,14020628948305098670140),(1242,1071952929991278727),(1244,1053910490579599466),(1245,1139544862251368629),(1246,138554572284001),(1249,3121467),(1253,131953543463056),(1259,139102986346675),(1260,8264852992934283698191),(1263,134706416476306),(1265,1288079525166702614),(1266,16980344941),(1272,87420973473838),(1280,9187505493132019597506),(1282,126455515504774),(1292,139104597319899),(1297,10551929457416385806361),(1300,2842911),(1302,4722803383716721393726),(1310,16308986010),(1312,316941969755170284161674199062),(1313,10551960980964509982742),(1318,38689205310399632647012378),(1320,1974494),(1329,15772475614),(1332,4722789855321559089174),(1335,1728659),(1337,783713756471443502),(1344,1458311),(1350,1121527164602957993),(1355,1094473127419953215),(1356,1925345),(1365,136905573966035),(1374,4722803383716721328190),(1375,6420115518126182506542),(1379,136905506832565),(1385,9187577552375861838018),(1398,102815746990219),(1399,129205166907531),(1403,129205167038618),(1410,136905372786904),(1411,9187505488733100589209),(1416,139104932921525),(1417,139103993299117),(1422,38689906390261073732845630),(1428,139104932790453),(1440,131957033582792),(1441,8265136760399987286172),(1447,134705946779861),(1460,13577925168706454691948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1247297 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3ee02f843901f5 0x16fc15d84d10a45 0x280407c80fb082e 0x252c2978a3d056a) (w 0x17a413e896302e2 0x17c005843901c2 0x1b3200fc30f003e 0x247c02b82830116)) (q (w 0x176a02bc1cb0bbe 0xedc02b813900fa 0x7c4bc81790e62 0x1e2c21a878f0bd2) (w 0x5c406f895f088a 0x9f402f856f0872 0x9f4222877b0eaa 0x4e44f282ce80fb))) (q (q (w 0x124c31d88390d82 0x20cc06f8067012e 0x1c6204bc78101ee 0x1fac3b0809702f6) (w 0x5c41b3807d105e 0x7c4bc8439086a 0x9f402f856f12be 0x31203ec4391296)) (q (w 0x126a04bc05f0872 0x16c4062c397073a 0x1b4428184bb0dc6 0x1e441c98097123e) (w 0x1e2c25980df0bbe 0x1e3c4bc843902e2 0xd9c00a40e1888a 0x17a44a5801f00e2)))) (q (q (q (w 0x10e413e805f02e2 0x8a41b6401580fa 0x12cc25d86d5064e 0x20bc41a88330a06) (w 0x25c070891f08aa 0x10e44a58171002a 0x10d406f801f12f2 0x31200ac27d00fa)) (q (w 0x286432b401f8da2 0xb2c014826c80e3 0x2d3c1b4807108f2 0xd14485812d117e) (w 0xbdc29a86ef0056 0x10e413e8963002a 0x56187800b00be 0x5406d817900bd))) (q (q (w 0x1c613e847f0292 0x4b401a831d08d1 0x144402a8369008e 0x258c401805f0872) (w 0x270c124404785f2 0x140c0e58283061a 0x3cc3c7877b0eaa 0xff420d841d123e)) (q (w 0x96c114818b008e 0x177c4af88cb0292 0x237c401801500be 0x1c423f80df00be) (w 0x11e187834904fa 0x3cc3bd80570ea9 0x26643c74055923e 0x199202bc78b0f22))))) (q (q (q (q (w 0x152038c8f7088a 0x106c20e83fd019e 0x1c405580af07ea 0x37c47e84390bd2) (w 0x237c4af8015008e 0x11143c5405580be 0x11143c7407d905e 0x33c04640979066)) (q (w 0xfd420d804700aa 0x5403880ab015e 0x237c47e805f0872 0x12cc00f405580be) (w 0x1e043c8839300ae 0x247c04680f312f2 0xff420d841d05ca 0x262c05883f507f6))) (q (q (w 0x10e44af825b14de 0x1f447e805f008e 0x17c46f80df012e 0x7e00a807100aa) (w 0xbdc26a8139074d 0x5421c8071003e 0x7e47e804708f2 0x15600681250c5d)) (q (w 0x17c46f83730ab1 0xbe402a800d002a 0x10e402388fd003e 0xa7414f8328802b) (w 0x10d413e8014803f 0x15200ac43902e2 0x234427f404785f2 0x17c42f5888680ab)))) (q (q (q (w 0x17ac2f6888480af 0x5408483e080bf 0x82038c9e31452 0x54010407d81c6) (w 0xf42f180f48043 0x5403e408d802a 0xa0c07f808c80fb 0x25e353878e811b)) (q (w 0x2232057c015018d 0x14c42a405780ae 0x2c61578b4280a7 0x31643f85f110f5) (w 0x31e42485f11089 0x33e3c985f10f1d 0x216a02bc05f00ad 0x834007405f80a6))) (q (q (w 0x26f444d885a801f 0x38600a86e081bf 0x532079c2150aa1 0x540a840f5802a) (w 0x3ee00a845a81f3 0x53a07ec01508ad 0x541f04103802a 0x43600a84588217)) (q (w 0x260a08bc0150745 0x544be4119802a 0x47e00a8a2c8237 0x22b2091c0151485) (w 0x542f2412d802a 0x4c600a890c825f 0x1c0209bc01511b1 0x545344139802a)))))) (q (q (q (q (q (w 0x51e00a82908277 0xbb2000c0150001 0x544594149802a 0x53600a82968297) (w 0x4420a7c0151639 0x5455e4111802a 0x55600a83cc82a3 0x3a20acc0150ba1)) (q (w 0x5416140e9802a 0x59e00a887c82c7 0x682083c015020d 0x54048417f802a) (w 0x9600a80248123 0x1a00ec0150039 0x540804007802a 0x23e00a808e8203))) (q (q (w 0x1bd20c0c0151149 0x540534183802a 0x9e01389b4802b 0x17bc44183e91115) (w 0xc841e040a78bea 0x1bf4128848e830b 0x151a0c3cb050b7a 0x36a0c4c0f513c6)) (q (w 0x96c12c898f052a 0x87c19089890e2e 0x63e36c8718831b 0x12ba0c8c3b50b79) (w 0x6d41658a6308f6 0x173c07c41a18a72 0x1a220e3c067035b 0x13d423d41c9876a)))) (q (q (q (w 0x10a0e8c035095e 0x231c0974043800a 0x7562df8020825f 0xe3c12780ed0179) (w 0x9e413b80450286 0x5fa006c113001a 0x1d3a022c5f50cee 0x215c01b883502fe)) (q (w 0x2f60a287e10cee 0x3b6101820103a1 0x44e2f980a71111 0x36a0bfc23712b9) (w 0x14d410441d1804e 0x11940ecc331006a 0x3861ae80e083bf 0x78e06488eb1445))) (q (q (w 0x1c7442986c50f09 0x1403d87b483d3 0x21120f0c1e103ca 0x9020f2c83306ba) (w 0x14b40dd41ed8452 0x47405b41bb8986 0xfd4078813a83df 0x4040c487ec83ef)) (q (w 0x159436981308203 0xedc06481168313 0x236203808c83f7 0x17720ffc5e70581) (w 0x1aa102c1f108be 0x67c035c211042a 0x82e0bc8036833f 0x1a02086c3430219))))) (q (q (q (q (w 0x1c62106c19b0b3a 0xfc48c4227821a 0x5341be809b06ea 0x40c00d868d020e) (w 0x3dc09d81370c16 0x6e0a8811f05a2 0xecc07d892d0005 0x243c23182e28007)) (q (w 0x14f43ef403f88ca 0x5ec3c7872700ce 0x8444ba409b82d6 0xf3a07dc1ab10ce) (w 0x3ec12e41078402 0x219c40e855481f7 0x5fc13a823104ea 0x1b412c40fb81f6))) (q (q (w 0x1a4a036c81d10ce 0x75c03681b1020e 0x14c167406d81f6 0x3ee48180a080a7) (w 0x782083c5ed026d 0x1403282c703ae 0x66c040844f039a 0x2be08c80ae80cb)) (q (w 0x20e17d81db0105 0x24209bc9ad04f1 0x13c122414d80ce 0x14040a4404f84f2) (w 0x5fe033811a8293 0x36a0edc53509ed 0xb7c32e41e187a2 0x8e411e84d30562)))) (q (q (q (w 0xfa440e422b8462 0x942f785f5104a 0x62c4bb83730f5e 0x844079422d846e) (w 0x8dc2388231045a 0x8b60b5880a81e7 0x29cc11b818b004a 0x17d4116422f81e6)) (q (w 0x8dc0c580f3045e 0x20740dd8184845b 0x8e411b818b045a 0x8b40e680f2845b) (w 0xa411881fe81e7 0x2ba0ffc98901e6 0x1c9a057c02513b2 0x63c383871d008a))) (q (q (w 0x159a0c7c06712ae 0xf6c05385f503ca 0x7144d4892706be 0x3e40d686250c4e) (w 0x1e12053c3e9031e 0x2bc053878f0bea 0x29e0be83e90002 0x1f441a180030df5)) (q (w 0x1c4439b87df0fc2 0x29c2f086770faa 0x8842bd83a907d2 0x5f20d6c2df0b76) (w 0xfa44d782810352 0x240f2c94d0353 0xb7c11e81ad045b 0x36406082390452))))))) (q (q (q (q (q (q (w 0x3cc06a81ff1312 0x134411641ad8462 0x6b42de85bf0372 0xac40ff898901b2) (w 0x6b611880f301aa 0x6e426882050011 0x6b450085bd0b7e 0x2c11882af0562)) (q (w 0x26720d6c98901e6 0xf6a0dcc137129a 0x249c22480c1004a 0x3cc06c86770262) (w 0x24ec42842058472 0x15ec2b28025045b 0x1b4c10283a90b7a 0x19dc22482290262))) (q (q (w 0x81622580f301b2 0x177420981c30501 0x4a42bd813d014e 0x37c09b894d017e) (w 0x30411b8229031a 0x262407980d501b2 0x29e11c844903fe 0x8143c880bd108d)) (q (w 0x7fc11c844b014e 0x3cc06c86770892 0x1a404c8116814f 0x4c408c813b124e) (w 0x1aea034c5ef0302 0x212c04cc1db0b8a 0x262404c40bd9312 0x634443409988f2)))) (q (q (q (w 0x1e5441c8753008a 0x2c05e809910b6 0x29c23c80d5035a 0x3cc06c844b0472) (w 0x11bc00440458892 0xecc0344099899e 0x1d043c188271076 0x70c11540698cee)) (q (w 0x1142e1823d0132 0x11e44c48231014e 0xa022c23901e6 0x1f4c3ef894d157e) (w 0x1784225818d0133 0x1cdc3f080010fa2 0x30411c80450faa 0x3544c4844903fe))) (q (q (w 0x12a022c0f301b2 0x4a2053c98903ca 0x2c4c57b8421085e 0x45e282838a817b) (w 0x215c414815f1075 0x1ea4034884a827b 0x4f2034c847100a 0x8e406f8229004a)) (q (w 0x20a41ae814e82bf 0x16f42bd802510ae 0x994034815f0752 0x19dc00c80c10472) (w 0x37c06c80d5014e 0x1be426180bd0896 0x1734265846b08f6 0x6b42248045095e))))) (q (q (q (q (w 0x8e42f3898903fe 0x2c12a8231046e 0x66079802f01b2 0x1161c38aab06e1) (w 0x8e40c680df0049 0x1a607980d901aa 0xfdc4ef84e70bad 0x13cc1fd40bd87ea)) (q (w 0x2f42e2837104f2 0x17541f684fc817b 0x23cc2ed414f8716 0x2f4138814f0bba) (w 0x17a403480bd8372 0x35411b82391312 0x3cc06c81f50032 0x8dc11c80bc80d3))) (q (q (w 0x37c0fb40bd8bd2 0x63405e8117008a 0x19dc034884f0f0a 0x8c411b823903ea) (w 0x3cc06a80d90182 0x2f402540458032 0x6344c485e90a7a 0x3cc06a80d90472)) (q (w 0x5b2022c0450032 0x69c31283a91352 0x1c741ae806701f2 0x215c41487431076) (w 0x145439340698f0a 0x1d3442288330092 0x9408985f50f1e 0x8a4000894d00d2)))) (q (q (q (w 0x8e40c680450182 0x26242aa80d901aa 0x8dc11880f30016 0x1f8404c87d080d3) (w 0x178433b87d50e6e 0x6344c4855500d2 0x8c411b8239008a 0x35406c800b0182)) (q (w 0x70c01f404581e6 0x4dc27489b10bba 0x8aa01fc5e904f2 0x1492034c03b05ba) (w 0xfcc18a81f109ce 0x19c15340998bba 0x3640c68068817b 0x11411c80f301aa))) (q (q (w 0x106c4ef809880d3 0x8dc2f480691432 0x364022818d0032 0x1a607980d50472) (w 0xfc01d89af0011 0x15540ba80690252 0x2c11882370472 0x3cc017802301b2)) (q (w 0x2602289890032 0x1f4a00ccb0701b5 0x1f443ee87db0072 0x14402740238fc2) (w 0x215c116813c807f 0x211401c8872808b 0x44c2fa883310f6 0x8a40b58045004a)))))) (q (q (q (q (q (w 0xea411c80770182 0x14f40eb820e8073 0xa6c5a0404f80f2 0x1a401f803480d3) (w 0x93403b80790022 0x13c01180390b7e 0x8a411c80c104aa 0x7ba011c009000a)) (q (w 0xec11540358386 0x16fc4c480348073 0x12442a40358012 0x8c1d480348077) (w 0x122402d85508047 0x8c29c84a9151a 0x11ec00482550462 0xddc1a740238472))) (q (q (w 0x16b40118af70672 0x8e004811d0462 0x8c11c844d008d 0x10c400640238012) (w 0xd62fa8024801b 0x8ac06d820b02e1 0x1411c823d0386 0x2624011855500ee)) (q (w 0x8dc11880090022 0x16fc09985e8807f 0x1774075820b0162 0x2bb4140812502fa) (w 0x11e4c480b71362 0x69400c800d02f9 0x11c0ca81c30b7e 0xdcc4c48011000a)))) (q (q (q (w 0x8dc2aa803f129a 0x2400880050462 0x264c4802300ee 0x2532006c13b0f09) (w 0x6622480370566 0x9740be81c1001d 0x6422480370566 0x8e411e80090462)) (q (w 0x1044115400f8462 0x3c0eb807b12d2 0x84c4c4824a801f 0x44118807b042e) (w 0x4401b818c8023 0x179c11c8449001e 0x46004825c801f 0xb5412e81cf0741))) (q (q (w 0x2411882390aa2 0x4744c486590033 0x384414400f801e 0x26ba011c8571076) (w 0x743d7403f82ae 0x97405380df036a 0x2410f8523001e 0xdc0ca82370472)) (q (w 0x69c41d400f8422 0x1d0c414835f031e 0x740be878510ae 0x12c4d8894d0cee) (w 0x6740ca8231043e 0x8e410880370712 0x2007c00f01c6 0x18c2023c04b0516))))) (q (q (q (q (w 0x8e40f8894d0352 0xdc0ce81950462 0x55c00740498422 0xfc024400f935e) (w 0x32c3ed400f801e 0x2ba01fc7e30fbe 0x173401f80498cee 0xab4266802f0826)) (q (w 0x30401b857b0b46 0x4d41ca403f930a 0x1f543f087d30fa2 0xfc2ed83fd0092) (w 0x26141fc850115de 0x240be85af00de 0x6fc0e1894d0182 0xddc1118037066e))) (q (q (w 0x8e449b8551042a 0x46201fc00f0462 0x1e1412e80670182 0xddc0df871d0cee) (w 0x7442784df129a 0xfc071800f0462 0x12cc0268110803b 0x5c04f834310be)) (q (w 0x121c43686cb109e 0x1ac10c821500da 0x8c411c801d0096 0x241200bc03f001e) (w 0x88c10d84df004a 0x38c0078231002e 0x3244144017807e 0x16b42c68018803b)))) (q (q (q (w 0x3e007803f002e 0x5e0cf81ab08c1 0xa540c981bb11c9 0x25fc4c3842903ba) (w 0x163400b85e708c2 0x96c54081bf0b5a 0xfe0078259127a 0x1a4c3d7803512ed)) (q (w 0xfc1f4893f052a 0x24f412d8a81002e 0x3c2d682590b1a 0x1a8c2f98024807f) (w 0x24fc14a87af12ee 0x3c540825b007e 0x3c12c893d002e 0x9407787d88093))) (q (q (w 0x124436884f0be6 0x52007c03f001e 0x3c144803f8126 0x86c1288049807a) (w 0x3c01e821105fa 0x20ca025c5d9042a 0x4b41d88695044e 0x17cc10d8219023e)) (q (w 0x12e02585dd07fa 0x229c34a80150259 0x9c1c484ed01fa 0x8542f985e701aa) (w 0x86c12889bb04ba 0x275c1fe800f0096 0x1ec25a402784b2 0x26ec263802701ca)))))))) (q (q (q (q (q (q (q (w 0x9e12c821b04a2 0x13616781470d81 0x1fa44b98667103a 0x17cc2f380270016) (w 0x3c025821b0a02 0xa7c15582d88017 0x172013c5e70546 0x2ac05182530baa)) (q (w 0x1b6c068825b02fa 0xb32027c0e50466 0x6c41578319062a 0x80401382070366) (w 0x854230821b0016 0x20a02dc04b0916 0x176c2cb805d88f2 0x504073817c80d3))) (q (q (w 0x56c03485d504a6 0x8d402e406984b6 0x6cc02d852500d2 0x86c1008027009e) (w 0x118410c800b0362 0x844025848b042a 0x56c07a87928017 0x51c34a40278182)) (q (w 0x2614442872b021a 0x2c3fe821b0432 0x4bc013404b801e 0x12c1fe89d704b6) (w 0x86c4c287fd007a 0x3c1088215064a 0x5843b840278016 0x9c08480ff0f26)))) (q (q (q (w 0x12e005800f0ffa 0x108c1eb81490bb9 0x3dc013405b82de 0x11343c9805b0ee2) (w 0x2214395804b1092 0x2c3fe821b0432 0x59c41b400b801e 0x223404a8403007a)) (q (w 0x3c3fe800b01c6 0x9c2278792804f 0x47c1d887a6804f 0xbf43e4803d0806) (w 0x6c3b0404b842a 0x1e9401e87811056 0x9a43b7401b9002 0x3a202dc229046a))) (q (q (w 0x3d43aa87910506 0x183402d825b0182 0x1a8434b835d118e 0x6c1d880fd149a) (w 0x222a00dc533007a 0xdfc1ae80c10166 0x1e543b98839149a 0x594299801b0186)) (q (w 0x2c01380e302de 0xf408f401b807a 0x2c01380e3065a 0x38c013804b0036) (w 0x6e00781550016 0x22452080c91071 0xeac3ca89550212 0x5bc0b081730ea6))))) (q (q (q (q (w 0xf400d84030d4a 0x55400580e307b2 0x124083401b801e 0x7ec1ae87fb046a) (w 0x86c39c87f90fd6 0x19ec47c804b02de 0x1ffc20180fd0d2a 0x2c01380e30036)) (q (w 0x402024c00f02aa 0xa2410d80c1002a 0x56007823504b6 0x543fd835d0fd5) (w 0xf64024875b0b32 0x1a1c35088c70096 0x1ffc20180fd0d2a 0x2c01380e30036))) (q (q (w 0x1dea00ac00f02aa 0x3c00d8015089e 0x844007801b0126 0x3e200ac00f02aa) (w 0xf40c1401b8192 0xba406f4049836e 0x3040ad87850092 0x1e12025c23504b6)) (q (w 0x126060815b0092 0x1674128895b04b6 0x14c42c405b8bb2 0x96c10083a1022a) (w 0x564363804904ba 0x11e402d885b01be 0x12c42a85e710a2 0x14e4f181b68097)))) (q (q (q (w 0x42412081c503a1 0x1d940b7844b1076 0x14c31289010142 0x56c2ec878510b6) (w 0x131c11482510182 0x12c0d9828909b6 0x179c10a84df0436 0x12e00787ef0422)) (q (w 0x12d411a847b013d 0x16e0d982890322 0x12442c8b2901bd 0x1ec02d8851059e) (w 0x233c06880eb0f5e 0x85426f804b0a02 0x14c31486c70422 0x1fbc0ad87850182))) (q (q (w 0x50a02ec855001e 0x2ac29481f30636 0x5f406d804f0172 0x7b2027c15b0086) (w 0x6c403f8a81038a 0x12c02e804e80d3 0x240441d810900d2 0x1e1406080530c4a)) (q (w 0x202c10a84df02b6 0x86c00787ef0422 0x132027c2190896 0x2154450885912b6) (w 0x136c10d825110a2 0x85426f804f04b6 0x3c3f7804b0a02 0x2a4066404b8422)))))) (q (q (q (q (q (w 0x4e409886c70da6 0xfe01e803e809b 0x8641008115009a 0x11e40058027130a) (w 0x86c12882351142 0x97412d84db0452 0x12c108800f0bce 0xfe10d803e8017)) (q (w 0x12cc2a483431289 0x1342258844809b 0x2102026c1390d8e 0x261401f804d0896) (w 0x7d40078027002a 0x9e10c821b0096 0x74c209835b02b1 0xee06f82930076))) (q (q (w 0x1a1c0b785990eb5 0xb6c00186950e72 0x1dec3f5835d0686 0x1fec3ff87ed0e26) (w 0x5bc01d40038ff2 0x37c0a8814b0cb6 0x1c640b3870a8077 0xec1a180890e36)) (q (w 0x1c201dc03d01be 0x220c419835d0806 0xec4aa88450f1e 0x18b2001c0df0006) (w 0x3c0018ac70706 0x56c060804b03ea 0x112c00582190436 0x3ac0314003804e)))) (q (q (q (w 0x9c0018b290b3a 0x1ec02d40038016 0x65c46780eb0326 0x25cc10d84c70016) (w 0x9e00181b30bce 0xee26b81bd0591 0x13241ea899501d9 0x12bc27a803b0b7a)) (q (w 0xa4017839f12d6 0x3c06d804303a2 0x94410d84c7032e 0x56c0138289046a) (w 0x6cc2f382190016 0x8441f740038006 0x112c009400b8006 0x8440fa8015042a))) (q (q (w 0x2a001c0030096 0x1fba001c003042a 0x97406f80070092 0x5540df822306ee) (w 0x16342308003001e 0xf9c02c40078b5a 0x2e1f481af037e 0x16340078461000e)) (q (w 0x744f140078b5a 0x8ec32a860b0027 0x1e1200ac7430212 0x112c41d8015089e) (w 0x3c00187ef006e 0x15b42e48b68802b 0x96402c885b01be 0x7f41fe81a30bba))))) (q (q (q (q (w 0x2544363864106fa 0x13e4312862905ca 0x179c0f4801309f6 0x7c401e80370e86) (w 0x113c3c2806703d6 0xc0aa87ef10aa 0x1c10e871d001e 0x5fc38e4013836e)) (q (w 0xc0078155043a 0x96c06082590346 0x1c00980150452 0x740ad8784803b) (w 0x4c00a822904b6 0x1a009c007043e 0x1043214015843e 0x108c0d181fd108a))) (q (q (w 0x1c9c0be805900ce 0x7c410e86ff0bba 0x51400a80df0ff2 0x942f08035006e) (w 0x3c00181550026 0x113c3c74007800e 0x3c0018155006a 0x1e0098007002a)) (q (w 0xf407f808d0045 0x1fbc42d883b0eca 0x55407186a5004a 0x92009c00f0006) (w 0x60a00ac78512b2 0x20ec00ec8290192 0x1fbc4b3844b0047 0x113c00a80370e86)))) (q (q (q (w 0x5540038985004a 0x4fc013c00f0006 0x118201ac027043e 0x17cc436821f0446) (w 0x1c0138035004a 0x1e001800f02aa 0x1ff4424840103cd 0x9e0aa80250be6)) (q (w 0x9c3f781e91075 0x5541f48225002a 0x9e071801c802b 0xea411482350089) (w 0x9c34485bd0dfa 0x191c41d88290192 0xdc3f787430f0a 0x113c00a8967032e))) (q (q (w 0x9e0078003000e 0xf9403382250e59 0x1d4c41c83011446 0x17bc4dc87950ffe) (w 0x5401380250be6 0xdc0aa844f12ce 0x56007853f0006 0x11e412c849f06c5)) (q (w 0x1f342cb82510b42 0x1c0cd83e90a26 0x9e007800306a2 0x20e201ac1970721) (w 0x61c44583a903c6 0x212c3ca8301006a 0x942f780e30ea6 0x1c0cb803702aa))))))) (q (q (q (q (q (q (w 0xc4b38015004e 0x154c039403b801e 0xd434485bb08f2 0x1fba01ac19b0bce) (w 0xdc3a1800f003a 0x20ec3c289670006 0xec323803501c6 0x9c0078003000e)) (q (w 0x944087401d802a 0x740b08013006a 0xc0078015004e 0x37a009c44b000e) (w 0xc01b898500ea 0x762009c013000e 0xc409085dd0f66 0x9740ae81f1140a))) (q (q (w 0x242cd89f1066e 0xdb429a80bf046e 0x5840b885e907d2 0x1f2c22785e10042) (w 0x5631b8451007a 0x542278a510589 0x1a3408540158066 0x15a42ee86d707fa)) (q (w 0x8b4414835d03e2 0x20ec0c288570742 0x48411c81a1131e 0x5ac3f7863f069e) (w 0xf412d825d0452 0x178401085ad0b1a 0x1fba00ec15301e2 0x2413b402782d6)))) (q (q (q (w 0x1784010803d004e 0x8dc48a4027803a 0x5ac12d80290fde 0xf400e802702ba) (w 0x542f08025089e 0x5ac01940158066 0xc741c68310803b 0x136c03240278b76)) (q (w 0x752018c53d0dca 0x2042868065004e 0x73400289890a7a 0x1172002c44f0042) (w 0x3740c881c9112a 0x1420881b300a2 0x734160803101a6 0x178400e80211312))) (q (q (w 0x14f40198081089e 0x160198169002a 0x14f446f80030bd1 0x7612a8274802b) (w 0x8043e78295094d 0x141478255003a 0x842248006803b 0x1e2f080090462)) (q (w 0x1e003801d04b1 0x514003894b12cd 0x1124001401d800a 0x5140038967003a) (w 0x8242ee4007800a 0xbc1d780d709b2 0x75c128819304ee 0x14f4342820f1376))))) (q (q (q (q (w 0x7629e82c1052a 0x96c10881ab0e2d 0x1124007402784ba 0xc62f08021005f) (w 0x76418b829b06a5 0x281421385dd0052 0x26bc0df894d03e2 0x1f64023833702e2)) (q (w 0x77a019c25b04ba 0x281421385dd0052 0x6540b882790a46 0x65414089b1006b) (w 0xec19b80188077 0x8c4017803302f6 0xc412e825b152e 0xa2c14780150fb2))) (q (q (w 0x1e0028145000e 0x514003801512cd 0x3dc0064005800a 0x5ec45a87ef0eca) (w 0x1e042817302d2 0xdb2006c1cb02c5 0xc62f482550a72 0x1e0608025000d)) (q (w 0x2da2019c58f017d 0x22c36686f71366 0x1d9442d805f0506 0x72c0e3878502c2) (w 0x1fbc38e885510a6 0x118c2c5403b804a 0x25c3aa809d0506 0x48a01ec78f010e)))) (q (q (q (w 0x72c0e3403f81f6 0xf401f87090ed6 0x1dec0338118807b 0x1e5201fc03d0e26) (w 0x1062af872d038e 0x118c1c181271221 0x2d42de81e115a6 0x844c4803f0542)) (q (w 0x5d405682290182 0xec0b5804102d6 0x272c02c834f0066 0x1c01082590182) (w 0x7f2003c0010062 0x1e32018c1f90b96 0x24041dd823b08ce 0x46a01dc0310c7a))) (q (q (w 0x1c4c3bd80670aba 0x1d84033801a807f 0x6e3aa87090e5e 0x1d4c3ca808f1071) (w 0x182c00d803b0506 0x5ac01f80310c86 0x40bc817b02ea 0x96c114825d0346)) (q (w 0xcc082401b800e 0x1c12e89cb037e 0x2a640bd80210036 0x150c0d1800c8037) (w 0x6c3f7800704ba 0x1400a8001004a 0xe3c05180ba800f 0x362ce8b2904a6)))))) (q (q (q (q (q (w 0x34110821d0ead 0x5ec06f817302ee 0x262412c825b005a 0x5ec4c2400d800e) (w 0x134c531820c8037 0x37c5888b2905be 0x1544003801b02f6 0x6c006821d1312)) (q (w 0x2a006c221000e 0x5ac052400b832e 0x17b401e87f8805b 0x17a429a80df0082) (w 0x70c00085bb016a 0x140ba816b042a 0x96405682290182 0x1c06f81bf04ba))) (q (q (w 0x532005c00d0016 0xd3c4a580010802 0x5ac3b8879301ee 0x17c43fe872b02ea) (w 0x107c0484031930a 0x5ac067806702ea 0x252c06280010396 0xc43fc8727069e)) (q (w 0x140058031930a 0xc2005c00d000e 0xc60068007000a 0x1e3c20f83c30205) (w 0x5d40b5809b0eda 0xce3fc80df110e 0xcc4e583e7091d 0x14d429c800110f6)))) (q (q (q (w 0x1c00285e90a7a 0xce018800b001a 0x17a429c8499091d 0xc4005800d1396) (w 0x237c06f400b9296 0x2441a7855e8063 0x1dcc3ca80f700ce 0xc4000817502d6)) (q (w 0x2c06f87ff0e5a 0x1c00680330bda 0x1e12003ca51000a 0x1d0c227844b0046) (w 0x401b80250fde 0x1c22480030026 0x8b40c44003800a 0x2fc42b82290af6))) (q (q (w 0x5c429a86b906da 0xc00785e9004a 0x1e00280150002 0xa42ee819903b1) (w 0x109c4bf81f1135e 0x2412e8337037e 0x202c005c17106da 0x36001800f126e)) (q (w 0x342fa881d0015 0x24dc00a8007130a 0xe2003c003001e 0x1f40b8836d0d72) (w 0x2e0018007001e 0x64006c01704b1 0x1f44c4800b0422 0x1e001800f000e))))) (q (q (q (q (w 0x84401380090019 0x7412b400b9312 0xc9413a88a30406 0x84443682150e2e) (w 0x15c03685f11046 0x1124001800b0042 0x2f441b400b800e 0x3639587711112)) (q (w 0x1db444180bd1065 0x3600685f10e4e 0x119400f802b0315 0x8dc006857b0bb6) (w 0x14ac06780010452 0x4ac02a84ef018e 0x5d40b584790a6a 0x5c435c863105c2))) (q (q (w 0x2c00d89cb000a 0x1c224802100ae 0x18413b40018006 0x14ac14081bf0002) (w 0x18c423c85350256 0x5d40b586b905c2 0x15c00d89cb02e2 0x1c22480030042)) (q (w 0x253c00340018016 0x360088258800b 0x3e1d084a10909 0xcdc0f881eb0069) (w 0x2c2248009001e 0x40068005000e 0xd3c40f40058006 0x2c2248005127a)))) (q (w 0xb2002c003000e 0x24f412d8931051a 0x34002823912da 0x294400180070002) (w 0x3005e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h55 h59 h61 h80 h91 h92 h94 h96 h103 h107 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u95 := (R u127 (R u96 (R u91 Z1586 91) 96) 127)
  have u88 := (R (R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96) u128 128)
  have u24 := (R u88 Z1182 88)
  have good : Claims4 f s1247297 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4081 u107 107),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u88 Z1156 88),Z2331,Z3325⟩,⟨⟨(R u103 Z346 103),Z4161,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1508,(R u34 (R u18 Z2557 18) 34),Z3721⟩,⟨Z630,(R u34 Z1906 34),Z2753,Z3884⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2137 34),Z2969,(R Z3970 u107 107)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4099,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 (R u88 Z1225 88) 96),Z2363,Z3458⟩,⟨(R u1 Z426 1),(R u98 (R u65 Z1694 65) 98),Z2627,Z3764⟩,⟨Z660,(R u103 Z1986 103),Z2794,Z3911⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2191 u59 59),Z3010,Z3991⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4127,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1288,(R u63 Z2394 63),Z3540⟩,⟨Z512,Z1766,Z2673,Z3826⟩,⟨(R u80 Z710 80),Z2030,Z2871,Z3930⟩,⟨(R u82 Z1000 82),Z2241,(R (R Z3123 u92 92) u128 128),Z4010⟩⟩,⟨⟨⟨Z300,Z4143,Z300,Z300⟩,Z1410,(R u80 Z2468 80),Z3632⟩,⟨Z574,(R u98 Z1841 98),(R (R Z2722 u55 55) u61 61),Z3861⟩,⟨(R u96 (R u80 Z806 80) 96),Z2080,Z2932,(R Z3950 u107 107)⟩,⟨Z1071,(R Z2299 u61 61),(R u63 Z3236 63),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4085,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u88 Z1162 88),Z2341,Z3335⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4165,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R Z1521 u32 32),(R u98 (R u82 Z2583 82) 98),Z3735⟩,⟨Z634,(R u34 Z1916 34),Z2761,Z3896⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2152 98),Z2989,Z3974⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4115 u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1235,Z2369,Z3464⟩,⟨(R u65 Z441 65),(R u98 Z1730 98),(R Z2642 u123 123),Z3784⟩,⟨Z666,(R u103 Z2005 103),Z2805,Z3915⟩,⟨(R Z941 u27 27),Z2223,Z3016,Z3997⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4131,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1297 18),(R u127 (R u103 Z2416 103) 127),Z3560⟩,⟨Z519,(R u103 Z1779 103),Z2681,Z3830⟩,⟨Z736,(R u103 Z2042 103),(R (R Z2884 u24 24) u55 55),Z3934⟩,⟨Z1037,Z2262,Z3197,Z4016⟩⟩,⟨⟨⟨Z314,Z4148,Z314,Z314⟩,(R Z1469 u61 61),(R Z2482 u128 128),Z3641⟩,⟨Z595,Z1872,Z2730,Z3868⟩,⟨(R u96 (R u80 Z811 80) 96),Z2096,(R (R Z2938 u59 59) u61 61),Z3955⟩,⟨(R u18 Z1094 18),Z2306,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4090,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u96 (R u88 Z1210 88) 96),Z2348,Z3390⟩,⟨(R u88 (R u80 Z399 80) 88),(R (R Z1574 u27 27) u32 32),Z2597,Z3745⟩,⟨Z651,(R u98 Z1932 98),Z2776,Z3900⟩,⟨(R u82 Z901 82),(R u98 Z2160 98),Z2994,Z3978⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4119 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1262 91),Z2375,Z3493⟩,⟨(R u65 Z449 65),(R u98 Z1736 98),Z2647,Z3799⟩,⟨Z681,(R u103 Z2009 103),(R u127 Z2841 127),Z3919⟩,⟨(R u91 Z960 91),Z2229,(R Z3092 u59 59),Z4002⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4135,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1323 82),Z2435,Z3593⟩,⟨(R u91 Z541 91),(R u34 Z1810 34),Z2693,Z3835⟩,⟨(R Z749 u16 16),Z2051,Z2897,Z3938⟩,⟨Z1057,Z2268,(R Z3201 u61 61),(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R u103 Z333 103),Z4153,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1490,Z2512,Z3661⟩,⟨Z618,(R u103 Z1881 103),Z2739,Z3876⟩,⟨(R u80 Z816 80),(R Z2114 u107 107),(R (R Z2959 u123 123) u125 125),Z3959⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2320,(R u63 Z3269 63),Z4057⟩⟩⟩,⟨⟨⟨⟨Z88,Z4094,Z88,Z88⟩,(R u96 (R u88 Z1216 88) 96),Z2357,Z3439⟩,⟨(R u1 Z420 1),(R u34 (R u1 Z1668 1) 34),(R (R Z2619 u55 55) u59 59),Z3760⟩,⟨Z656,(R u98 Z1943 98),Z2787,(R Z3907 u107 107)⟩,⟨(R u82 Z909 82),Z2172,Z3001,Z3982⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4123 u107 107),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u91 Z1274 91),Z2382,Z3506⟩,⟨Z491,(R u98 Z1742 98),Z2655,Z3806⟩,⟨(R Z695 u16 16),Z2026,(R u127 (R u103 Z2849 103) 127),Z3924⟩,⟨(R u18 Z972 18),Z2235,(R (R Z3118 u123 123) u128 128),Z4006⟩⟩,⟨⟨⟨Z262,Z4139,Z262,Z262⟩,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R Z2459 u16 16),Z3602⟩,⟨(R u91 Z555 91),(R u98 Z1828 98),Z2700,Z3848⟩,⟨(R u80 Z755 80),Z2067,(R Z2906 u128 128),Z3943⟩,⟨Z1064,Z2276,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4027⟩⟩,⟨⟨⟨(R u103 Z341 103),Z4157,(R u103 Z341 103),(R u103 Z341 103)⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2538,Z3703⟩,⟨Z622,(R u103 Z1893 103),(R Z2748 u125 125),Z3880⟩,⟨(R u96 (R u80 Z822 80) 96),(R u34 Z2126 34),(R (R Z2964 u123 123) u125 125),Z3963⟩,⟨(R (R Z1151 u24 24) u55 55),(R Z2327 u125 125),Z3318,Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4082 u107 107),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u88 Z1158 88),Z2332,Z3327⟩,⟨⟨Z347,Z4162,Z347,Z347⟩,Z1510,(R u34 (R u18 Z2560 18) 34),Z3722⟩,⟨Z631,(R u34 Z1910 34),Z2755,Z3885⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2145 98),Z2971,Z3971⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4100,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 (R u88 Z1226 88) 96),Z2365,Z3460⟩,⟨(R u65 Z434 65),(R u98 (R u65 Z1695 65) 98),Z2630,Z3765⟩,⟨Z663,(R u103 Z1987 103),Z2799,Z3912⟩,⟨Z917,(R Z2193 u59 59),Z3012,Z3992⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4128,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1290 18),(R u63 Z2398 63),Z3542⟩,⟨Z513,(R Z1768 u39 39),Z2678,Z3827⟩,⟨(R Z722 u94 94),Z2031,(R Z2880 u55 55),Z3931⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2242,Z3177,Z4012⟩⟩,⟨⟨⟨Z302,Z4144,Z302,Z302⟩,Z1414,(R u80 Z2474 80),Z3633⟩,⟨(R Z587 u16 16),Z1850,(R (R Z2724 u55 55) u61 61),Z3862⟩,⟨(R u80 Z807 80),Z2083,(R (R Z2933 u59 59) u61 61),Z3951⟩,⟨Z1072,(R Z2300 u61 61),(R u63 Z3246 63),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4086,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1168,Z2342,Z3337⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4166,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R u63 Z1568 63),(R u98 (R u82 Z2586 82) 98),Z3737⟩,⟨Z643,(R u34 Z1918 34),Z2762,Z3897⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2154 98),Z2990,Z3975⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4116 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1242,Z2370,Z3465⟩,⟨(R u65 Z443 65),(R u98 Z1731 98),(R Z2644 u123 123),Z3786⟩,⟨Z667,(R u103 Z2006 103),(R u127 Z2834 127),Z3916⟩,⟨(R u91 Z948 91),Z2224,Z3017,Z3998⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4132,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1303 18),(R u127 (R u103 Z2422 103) 127),Z3561⟩,⟨Z521,(R u103 Z1791 103),Z2682,Z3831⟩,⟨(R Z746 u16 16),(R u103 Z2043 103),Z2888,Z3935⟩,⟨Z1038,Z2265,(R Z3198 u61 61),Z4018⟩⟩,⟨⟨⟨Z317,Z4149,Z317,Z317⟩,(R Z1470 u61 61),Z2488,Z3642⟩,⟨(R u80 Z598 80),(R Z1874 u39 39),Z2732,Z3873⟩,⟨(R u96 (R u80 Z813 80) 96),Z2100,Z2946,Z3956⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2309,(R u63 Z3265 63),(R Z4054 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4091,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u88 Z1212 88),Z2349,Z3392⟩,⟨(R u1 Z408 1),Z1659,Z2598,Z3756⟩,⟨Z652,(R u98 Z1936 98),Z2781,Z3902⟩,⟨(R u82 Z903 82),(R u98 Z2161 98),Z2995,Z3979⟩⟩,⟨⟨⟨Z158,(R Z4120 u107 107),Z158,Z158⟩,(R u91 Z1264 91),Z2377,Z3495⟩,⟨(R u65 Z450 65),(R u98 Z1737 98),Z2652,Z3801⟩,⟨Z690,(R u103 Z2010 103),(R u127 Z2843 127),Z3920⟩,⟨(R u91 Z961 91),Z2230,(R Z3094 u59 59),Z4003⟩⟩,⟨⟨⟨Z244,Z4136,Z244,Z244⟩,(R (R Z1337 u92 92) u94 94),Z2446,Z3594⟩,⟨(R u91 Z544 91),(R u34 Z1811 34),Z2696,Z3837⟩,⟨(R u80 Z751 80),Z2063,(R u88 Z2898 88),Z3939⟩,⟨Z1058,Z2269,(R Z3202 u61 61),Z4024⟩⟩,⟨⟨⟨(R u103 Z335 103),Z4154,(R u103 Z335 103),(R u103 Z335 103)⟩,(R (R Z1494 u94 94) u95 95),Z2513,Z3665⟩,⟨Z619,(R u103 Z1882 103),Z2742,Z3877⟩,⟨(R u96 (R u80 Z817 80) 96),Z2117,(R (R Z2960 u123 123) u125 125),Z3960⟩,⟨(R u82 Z1121 82),(R Z2323 u125 125),(R u63 Z3270 63),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4095,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u96 (R u88 Z1217 88) 96),Z2358,Z3445⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1669 1) 34),(R (R Z2620 u55 55) u59 59),Z3761⟩,⟨Z657,(R u98 Z1948 98),Z2788,Z3908⟩,⟨(R u82 Z910 82),Z2174,Z3003,Z3985⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4124,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u91 Z1277 91),(R u63 Z2385 63),Z3536⟩,⟨(R Z507 u66 66),(R u98 (R Z1745 u66 66) 98),Z2656,Z3809⟩,⟨(R Z697 u16 16),Z2027,(R u127 Z2850 127),Z3926⟩,⟨(R u18 Z974 18),Z2236,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4007⟩⟩,⟨⟨⟨Z275,Z4140,Z275,Z275⟩,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R Z2460 u16 16),Z3606⟩,⟨(R Z560 u107 107),(R u98 Z1836 98),Z2706,Z3854⟩,⟨(R u80 Z757 80),Z2074,Z2912,Z3945⟩,⟨Z1065,Z2281,(R (R (R Z3226 u94 94) u125 125) u128 128),Z4028⟩⟩,⟨⟨⟨(R u103 Z342 103),Z4158,(R u103 Z342 103),(R u103 Z342 103)⟩,(R (R Z1499 u95 95) u125 125),Z2539,Z3716⟩,⟨Z624,(R u103 Z1894 103),(R Z2750 u125 125),Z3881⟩,⟨(R u96 (R u80 Z823 80) 96),(R u34 Z2128 34),Z2965,Z3965⟩,⟨(R (R Z1153 u24 24) u55 55),(R Z2328 u125 125),Z3319,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4083,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u88 Z1159 88),Z2333,Z3328⟩,⟨⟨Z353,Z4163,Z353,Z353⟩,Z1519,(R u34 (R u18 Z2561 18) 34),Z3724⟩,⟨Z632,(R u34 Z1911 34),Z2756,Z3886⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2148 98),Z2977,Z3972⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4102,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 (R u88 Z1228 88) 96),Z2367,Z3462⟩,⟨(R u65 Z437 65),(R u34 Z1719 34),Z2633,Z3773⟩,⟨Z664,(R u103 Z1995 103),Z2802,Z3913⟩,⟨Z936,(R Z2195 u59 59),Z3013,(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4129,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1293 18),(R u63 Z2401 63),Z3543⟩,⟨Z516,(R Z1769 u39 39),Z2679,Z3828⟩,⟨Z724,(R u103 Z2039 103),(R (R Z2881 u24 24) u55 55),Z3932⟩,⟨Z1023,Z2243,Z3194,Z4013⟩⟩,⟨⟨⟨Z303,Z4145,Z303,Z303⟩,Z1447,(R u80 Z2476 80),Z3635⟩,⟨(R Z591 u16 16),Z1852,(R (R Z2726 u55 55) u61 61),Z3863⟩,⟨(R u96 (R u80 Z809 80) 96),Z2088,(R (R Z2934 u59 59) u61 61),Z3952⟩,⟨Z1074,(R Z2302 u61 61),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4088,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1174,Z2343,Z3339⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4167,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R u63 Z1569 63),(R u98 (R u82 Z2587 82) 98),Z3739⟩,⟨Z648,(R u34 Z1922 34),Z2767,Z3898⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2157 98),Z2991,Z3976⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4117 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1256 u27 27),Z2371,Z3467⟩,⟨(R u65 Z446 65),(R u98 Z1732 98),(R Z2645 u123 123),Z3787⟩,⟨Z668,(R u103 Z2007 103),(R u127 Z2837 127),Z3917⟩,⟨(R u91 Z951 91),Z2226,Z3071,Z3999⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4133,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1306 18),(R u127 Z2424 127),Z3589⟩,⟨Z525,(R Z1796 u107 107),Z2690,Z3832⟩,⟨(R Z747 u16 16),(R u103 Z2045 103),(R u88 Z2889 88),Z3936⟩,⟨Z1043,Z2266,(R Z3199 u61 61),Z4020⟩⟩,⟨⟨⟨(R Z323 u39 39),Z4150,(R Z323 u39 39),(R Z323 u39 39)⟩,(R Z1471 u61 61),Z2499,Z3644⟩,⟨(R u80 Z604 80),(R Z1875 u39 39),Z2733,Z3874⟩,⟨(R u80 Z814 80),Z2109,Z2947,Z3957⟩,⟨(R u82 Z1109 82),Z2311,(R u63 Z3266 63),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4092,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 (R u88 Z1213 88) 96),Z2354,Z3397⟩,⟨(R u1 Z414 1),(R u34 (R u1 Z1663 1) 34),(R (R Z2615 u55 55) u59 59),Z3758⟩,⟨Z653,(R u98 Z1937 98),Z2782,Z3904⟩,⟨(R u82 Z906 82),(R u98 Z2163 98),Z2997,Z3980⟩⟩,⟨⟨⟨Z159,(R Z4121 u107 107),Z159,Z159⟩,(R u91 Z1265 91),Z2380,Z3496⟩,⟨(R u65 Z452 65),(R u98 Z1739 98),Z2653,Z3803⟩,⟨Z691,Z2011,(R u127 (R u103 Z2846 103) 127),Z3921⟩,⟨(R u91 Z963 91),Z2231,(R Z3096 u59 59),Z4004⟩⟩,⟨⟨⟨Z249,Z4137,Z249,Z249⟩,(R u91 Z1381 91),Z2456,Z3595⟩,⟨(R u91 Z546 91),(R u98 Z1826 98),Z2697,Z3839⟩,⟨(R u80 Z752 80),Z2064,(R u88 Z2901 88),Z3940⟩,⟨Z1059,(R Z2271 u107 107),Z3220,Z4025⟩⟩,⟨⟨⟨(R u103 Z336 103),Z4155,(R u103 Z336 103),(R u103 Z336 103)⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2525,Z3670⟩,⟨Z620,Z1887,Z2745,Z3878⟩,⟨(R u96 (R u80 Z819 80) 96),(R u34 Z2119 34),(R (R Z2961 u123 123) u125 125),Z3961⟩,⟨Z1129,(R Z2325 u125 125),(R u63 Z3272 63),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4096,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u96 (R u88 Z1222 88) 96),Z2359,Z3452⟩,⟨(R u1 Z423 1),(R u98 (R u65 Z1689 65) 98),Z2621,Z3762⟩,⟨Z658,(R u98 Z1949 98),Z2789,Z3909⟩,⟨(R u82 Z912 82),Z2175,Z3004,Z3986⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4125,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1280,(R u63 Z2388 63),Z3538⟩,⟨(R Z509 u66 66),Z1746,Z2664,Z3816⟩,⟨(R u80 Z701 80),Z2028,(R u127 (R u103 Z2852 103) 127),Z3927⟩,⟨(R u18 Z985 18),Z2239,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4008⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4141,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R Z2461 u16 16),Z3613⟩,⟨Z565,(R u98 Z1837 98),Z2710,Z3858⟩,⟨(R Z776 u95 95),Z2076,Z2920,Z3947⟩,⟨Z1069,Z2283,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4029⟩⟩,⟨⟨⟨(R u103 Z344 103),Z4159,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1506,Z2541,Z3718⟩,⟨Z626,Z1903,(R Z2751 u125 125),Z3882⟩,⟨(R u80 Z825 80),(R u34 Z2131 34),Z2966,Z3967⟩,⟨(R (R Z1154 u24 24) u55 55),Z2329,Z3321,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4084,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u88 Z1161 88),Z2339,Z3331⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4164,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1520,(R u98 (R u82 Z2577 82) 98),Z3733⟩,⟨Z633,(R u34 Z1912 34),Z2757,Z3895⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2151 98),Z2978,Z3973⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4114 u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u88 Z1231 88),Z2368,Z3463⟩,⟨(R u65 Z440 65),(R u34 (R Z1729 u2 2) 34),(R Z2641 u123 123),Z3774⟩,⟨Z665,(R u103 Z2000 103),Z2804,Z3914⟩,⟨(R Z938 u27 27),(R Z2196 u59 59),Z3015,(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4130,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1296 18),(R u127 Z2411 127),Z3553⟩,⟨Z517,(R u103 Z1778 103),Z2680,Z3829⟩,⟨Z735,(R u103 Z2040 103),(R (R Z2883 u24 24) u55 55),Z3933⟩,⟨Z1025,Z2261,Z3196,Z4014⟩⟩,⟨⟨⟨Z308,Z4146,Z308,Z308⟩,Z1453,(R u80 Z2479 80),Z3639⟩,⟨(R u80 Z592 80),Z1860,Z2729,Z3866⟩,⟨(R u80 Z810 80),Z2089,(R (R Z2935 u59 59) u61 61),Z3954⟩,⟨Z1076,Z2303,(R u127 Z3260 127),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4089,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1181 u95 95),Z2345,Z3341⟩,⟨(R u88 (R u80 Z387 80) 88),(R u63 Z1573 63),Z2594,Z3741⟩,⟨Z650,(R u34 Z1924 34),Z2768,Z3899⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2158 98),Z2992,Z3977⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4118 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1259 u27 27),Z2374,Z3488⟩,⟨(R u65 Z447 65),(R u98 Z1735 98),(R Z2646 u123 123),Z3789⟩,⟨Z671,(R u103 Z2008 103),(R u127 (R u103 Z2840 103) 127),Z3918⟩,⟨(R u91 Z952 91),Z2228,Z3085,Z4000⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4134,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1322 82),(R u127 (R u103 Z2428 103) 127),Z3591⟩,⟨Z530,Z1799,Z2691,Z3833⟩,⟨(R Z748 u16 16),(R u103 Z2047 103),(R u88 Z2892 88),Z3937⟩,⟨Z1051,Z2267,(R Z3200 u61 61),Z4021⟩⟩,⟨⟨⟨(R u103 Z330 103),Z4152,(R u103 Z330 103),(R u103 Z330 103)⟩,(R Z1473 u61 61),Z2511,Z3651⟩,⟨(R Z615 u92 92),(R u103 Z1880 103),Z2736,Z3875⟩,⟨(R u96 (R u80 Z815 80) 96),(R Z2112 u107 107),Z2948,Z3958⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2317,(R u63 Z3267 63),Z4056⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4093,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u88 Z1215 88),Z2356,Z3399⟩,⟨(R u1 Z417 1),(R u34 (R u1 Z1666 1) 34),(R (R Z2616 u55 55) u59 59),Z3759⟩,⟨Z654,(R u98 Z1942 98),Z2783,Z3905⟩,⟨(R u82 Z907 82),Z2171,Z2998,Z3981⟩⟩,⟨⟨⟨Z194,(R Z4122 u107 107),Z194,Z194⟩,(R u91 Z1273 91),Z2381,Z3500⟩,⟨Z459,(R u98 Z1740 98),Z2654,Z3805⟩,⟨(R Z694 u16 16),Z2025,(R u127 Z2847 127),Z3922⟩,⟨Z966,Z2233,Z3111,Z4005⟩⟩,⟨⟨⟨Z261,Z4138,Z261,Z261⟩,(R (R (R u91 Z1388 91) u92 92) u95 95),(R Z2458 u16 16),Z3596⟩,⟨(R u91 Z550 91),(R u98 Z1827 98),Z2699,Z3840⟩,⟨(R u80 Z754 80),Z2065,(R u88 Z2904 88),Z3942⟩,⟨Z1063,(R Z2273 u107 107),(R (R Z3224 u125 125) u128 128),Z4026⟩⟩,⟨⟨⟨Z340,Z4156,Z340,Z340⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2537,Z3697⟩,⟨Z621,(R u103 Z1892 103),(R Z2747 u125 125),Z3879⟩,⟨(R u96 (R u80 Z820 80) 96),(R u34 Z2122 34),(R Z2962 u123 123),Z3962⟩,⟨Z1140,(R Z2326 u125 125),Z3317,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4098,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u96 (R u88 Z1223 88) 96),Z2361,Z3456⟩,⟨(R u1 Z424 1),(R u98 (R u65 Z1692 65) 98),Z2624,Z3763⟩,⟨Z659,(R u98 Z1950 98),Z2793,Z3910⟩,⟨(R u82 Z914 82),Z2185,Z3007,Z3990⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4126,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1286,(R u63 Z2392 63),Z3539⟩,⟨(R Z510 u66 66),Z1754,Z2665,Z3823⟩,⟨Z704,Z2029,Z2859,(R Z3929 u107 107)⟩,⟨(R u88 (R u82 Z997 82) 88),Z2240,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4009⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4142,(R Z299 u66 66),(R Z299 u66 66)⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),(R u80 Z2465 80),Z3620⟩,⟨Z573,(R u98 Z1839 98),(R (R Z2721 u55 55) u61 61),Z3860⟩,⟨(R u80 Z805 80),Z2077,Z2922,Z3948⟩,⟨Z1070,(R Z2297 u61 61),(R u63 Z3235 63),Z4030⟩⟩,⟨⟨⟨(R u103 Z345 103),Z4160,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1507,(R u34 (R u18 Z2551 18) 34),Z3719⟩,⟨Z628,Z1905,(R Z2752 u125 125),Z3883⟩,⟨Z830,(R u34 Z2134 34),Z2968,Z3968⟩,⟨(R Z1155 u55 55),Z2330,Z3323,Z4064⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
