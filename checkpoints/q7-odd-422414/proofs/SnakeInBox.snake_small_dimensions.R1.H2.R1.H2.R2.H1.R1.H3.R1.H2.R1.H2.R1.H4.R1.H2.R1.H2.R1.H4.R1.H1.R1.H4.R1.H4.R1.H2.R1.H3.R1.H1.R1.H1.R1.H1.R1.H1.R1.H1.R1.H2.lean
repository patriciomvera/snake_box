import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3441023) (lf 141838208024582) (lf 141838208024582)) (lf 123705863954585) (lf 15638077641) (lf 68727060930637)) (node (node (lf 25839664226311) (lf 131953610063926) (lf 25839664226311) (lf 25839664226311)) (lf 102816082665643) (lf 62127843434513) (lf 136905641320629)) (node (lf 86321931657363) (lf 11289920813158069854226) (lf 16711852185) (lf 3522845)) (node (lf 120407194820755) (lf 33539064487963) (lf 106390194929471084095471648) (lf 3244381))) (node (node (node (lf 11208351879) (lf 133050571571216) (lf 11208351879) (lf 11208351879)) (lf 56628003282983) (lf 129207314800843) (lf 1974507)) (node (node (lf 96216999387271) (lf 1982578) (lf 96216999387271) (lf 96216999387271)) (lf 12684992683) (lf 132506252353681) (lf 16712114361)) (node (lf 100615985504407) (lf 7852204085) (lf 120960977617098) (lf 3309867)) (node (lf 85837127663781805736280076) (lf 1548349) (lf 1892455) (lf 3408231))) (node (node (node (lf 1138699) (lf 123155772080156) (lf 1138699) (lf 1138699)) (lf 1035927981531660455) (lf 15906480331) (lf 13577380161132188794928)) (node (node (lf 44533509398543) (lf 128657893703776) (lf 44533509398543) (lf 44533509398543)) (lf 11142112669538808283150) (lf 16309182611) (lf 139104060407996)) (node (lf 10268893333) (lf 11437233557518980268054) (lf 105181121517887267174711324) (lf 3522871)) (node (lf 18144022421519) (lf 1135011022429913260) (lf 62129454243881) (lf 3285391))) (node (node (node (lf 7453250302387237781643) (lf 133051511095326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879653513) (lf 12322848423588720590862) (lf 133605898215603)) (node (lf 3422773267) (lf 132503030849705) (lf 1728711) (lf 3227907)) (node (lf 32437673615379) (lf 66524279021593) (lf 139103053652125) (lf 3359055)) (node (lf 1318945) (lf 56630151012359) (lf 59930565173323) (lf 3375481)))) (node (node (node (node (lf 9799024774) (lf 83572547584016) (lf 9799024774) (lf 9799024774)) (lf 123705863938193) (lf 1663051) (lf 13429788193594314162220)) (node (node (lf 43433863553039) (lf 113262180548666) (lf 43433863553039) (lf 43433863553039)) (lf 129205167055019) (lf 62128917192721) (lf 139104933028021)) (node (lf 954862087519273109) (lf 133602945179827) (lf 16711753881) (lf 3473695)) (node (lf 120409073868947) (lf 11584834534455804051482) (lf 123709890896033) (lf 3375457))) (node (node (node (lf 13356032135) (lf 1245208) (lf 13356032135) (lf 13356032135)) (lf 56628003266567) (lf 1053955576194228362) (lf 1925351)) (node (node (lf 96217938911371) (lf 123159127523406) (lf 96217938911371) (lf 96217938911371)) (lf 15906250925) (lf 8855446076609906933904) (lf 68727329366109)) (node (lf 12282175639) (lf 16443154611) (lf 120410617757850) (lf 3440943)) (node (lf 121506572230797) (lf 68723570860077) (lf 1612345848116297798) (lf 3309929))) (node (node (node (lf 2885902347) (lf 133051376877596) (lf 2885902347) (lf 2885902347)) (lf 1384489) (lf 14027432077) (lf 16175145169)) (node (node (lf 114910844559501) (lf 128658296356966) (lf 114910844559501) (lf 114910844559501)) (lf 11745452199) (lf 6241820755) (lf 1056831)) (node (lf 10805780629) (lf 101717107957911) (lf 123709890977949) (lf 3391803)) (node (lf 86441664369572614550798350) (lf 4228341807) (lf 66528037642281) (lf 3457393))) (node (node (node (lf 95117487743115) (lf 102266258800686) (lf 95117487743115) (lf 95117487743115)) (lf 15637749897) (lf 13893198023) (lf 133605831098546)) (node (lf 10403094675) (lf 1080961229026328744) (lf 14094483606) (lf 3350935)) (node (lf 50031738740763) (lf 101717107875993) (lf 9298167940976811278492) (lf 3490127)) (node (lf 18144022437905) (lf 13490512007) (lf 1630362445917470762) (lf 3473785)))) (node (node (node (node (lf 4764852231) (lf 100065222246416) (lf 4764852231) (lf 4764852231)) (lf 1008894837687255184) (lf 50033081278475) (lf 139104396091597)) (node (node (lf 25840603750407) (lf 128655343566906) (lf 25840603750407) (lf 25840603750407)) (lf 1053944579064422538) (lf 114912858284177) (lf 1135043461982617780)) (node (lf 30238650343447) (lf 133602945163411) (lf 50033349713947) (lf 3178789)) (node (lf 8043618172539944263826) (lf 103916399648923) (lf 63229100089443) (lf 3490145))) (node (node (node (lf 84122371432583) (lf 131951596797976) (lf 84122371432583) (lf 84122371432583)) (lf 96218610196615) (lf 5436448843) (lf 1892527)) (node (node (lf 113810124955783) (lf 138552290541646) (lf 113810124955783) (lf 113810124955783)) (lf 8707709976289488486540) (lf 63228026183699) (lf 14020102025498824769596)) (node (lf 100615985488007) (lf 12685058197) (lf 68725987057755) (lf 3244337)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 15638257891) (lf 3441003))) (node (node (node (lf 11476770955) (lf 102265185058846) (lf 11476770955) (lf 11476770955)) (lf 3825606697) (lf 8707854109071898132620) (lf 1990771)) (node (node (lf 7674638247921714299016) (lf 136355146301546) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 14832804051) (lf 8658067569)) (node (lf 12416393353) (lf 101167352135846) (lf 121510733389981) (lf 3350935)) (node (lf 88521357615247) (lf 4228243487) (lf 136905372803273) (lf 3359091))) (node (node (node (lf 112711552835723) (lf 138550143057966) (lf 112711552835723) (lf 112711552835723)) (lf 58827026571307) (lf 936862535504150670) (lf 66528306159669)) (node (lf 12013723795) (lf 63225610018867) (lf 1843401) (lf 3514795)) (node (lf 102815008792731) (lf 136901614182553) (lf 6510338079) (lf 3342675)) (node (lf 53328528777241) (lf 1035941177416278150) (lf 15772442795) (lf 3219847)))) (node (node (node (node (lf 9597689991) (lf 123154966773776) (lf 9597689991) (lf 9597689991)) (lf 1482925) (lf 113813212455051) (lf 1135039063399416012)) (node (node (lf 87420906365067) (lf 1835104) (lf 87420906365067) (lf 87420906365067)) (lf 7315267629) (lf 132505178579089) (lf 1693423836756607032)) (node (lf 87421443301523) (lf 1089973376486105234) (lf 12765570287405265141786) (lf 3309861)) (node (lf 1286173) (lf 103366643826858) (lf 133606435250403) (lf 3228003))) (node (node (node (lf 110511187435657) (lf 102265050841116) (lf 110511187435657) (lf 110511187435657)) (lf 100617059360903) (lf 7315628109) (lf 62129722695729)) (node (node (lf 7600842271574581174406) (lf 131956025983066) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 25841409253391) (lf 16309199059) (lf 139104127525053)) (node (lf 6715326495144419672198) (lf 31339772796951) (lf 68725987057741) (lf 3359031)) (node (lf 8117414155484147122316) (lf 139100906021021) (lf 1044962122311188646) (lf 3178861))) (node (node (node (lf 13624270987) (lf 123155906297886) (lf 13624270987) (lf 13624270987)) (lf 12416524455) (lf 52232104534087) (lf 1666395641519685682)) (node (node (lf 1204243) (lf 138555109113976) (lf 1204243) (lf 1204243)) (lf 62125695639569) (lf 1745045) (lf 8657969249)) (node (lf 50029859676187) (lf 1515577) (lf 139103322218701) (lf 3260741)) (node (lf 87971601793174) (lf 1745101) (lf 1080992019110232232) (lf 3506547))) (node (node (node (lf 774704907479523466) (lf 119858981978166) (lf 774704907479523466) (lf 774704907479523466)) (lf 58827026554891) (lf 53331750412361) (lf 68727597867061)) (node (lf 14161436819) (lf 63225878470707) (lf 1646745) (lf 3490065)) (node (lf 102814874558603) (lf 1116994424628641944) (lf 1843297) (lf 3473755)) (node (lf 88521357631641) (lf 7047094345) (lf 62129722712141) (lf 3441021))))) (node (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (lf 123705863954577) (lf 1908937) (lf 68727060930605)) (node (node (lf 43431850270727) (lf 136351656640566) (lf 43431850270727) (lf 43431850270727)) (lf 102815948431499) (lf 62128917192781) (lf 139104664576213)) (node (lf 99516339658901) (lf 11289920815357093109778) (lf 16711950537) (lf 3359007)) (node (lf 102815008776331) (lf 33539064422427) (lf 12987084341976450596896) (lf 3293533))) (node (node (node (lf 13355835527) (lf 138548129792016) (lf 13355835527) (lf 13355835527)) (lf 56628540153895) (lf 120410416439435) (lf 1974503)) (node (node (lf 113809185431687) (lf 2031736) (lf 113809185431687) (lf 113809185431687)) (lf 11611234445) (lf 8855446076609906966728) (lf 16712016057)) (node (lf 10671562903) (lf 12416622771) (lf 990912328639266970) (lf 3457325)) (node (lf 88521223397517) (lf 33539064504349) (lf 57731273482279) (lf 3424615))) (node (node (node (lf 1812062219) (lf 126454307012636) (lf 1812062219) (lf 1812062219)) (lf 1035923583082487942) (lf 13758980237) (lf 13577380161131920359472)) (node (node (lf 44533509529617) (lf 131956428636256) (lf 44533509529617) (lf 44533509529617)) (lf 11879702699) (lf 133605361344659) (lf 1139544861982818492)) (node (lf 101715631349911) (lf 11437260579666835849238) (lf 123709890978005) (lf 3211577)) (node (lf 17044242358287) (lf 1135011022429913244) (lf 66527500755017) (lf 3375473))) (node (node (node (lf 15944059559947) (lf 136350046027806) (lf 15944059559947) (lf 15944059559947)) (lf 15637815465) (lf 12322848423038629232654) (lf 134156727894226)) (node (lf 5570256915) (lf 132503030849681) (lf 1728663) (lf 3260675)) (node (lf 50029859659795) (lf 11511025036863824265240) (lf 9298167940976811344076) (lf 3408207)) (node (lf 18144022470681) (lf 1468216364308684806) (lf 59930565173291) (lf 3408249)))) (node (node (node (node (lf 1105927) (lf 85771570872336) (lf 1105927) (lf 1105927)) (lf 123705863905425) (lf 50033081294923) (lf 132507057873101)) (node (node (lf 25840603750411) (lf 119859250413626) (lf 25840603750411) (lf 25840603750411)) (lf 129205167022219) (lf 123709085573325) (lf 1135043461982863540)) (node (lf 1237015) (lf 133603213615283) (lf 1117015867118911640) (lf 3490079)) (node (lf 120409073868939) (lf 11584834534455803985946) (lf 15101206689) (lf 3408225))) (node (node (node (lf 7305658333200028598407) (lf 123155503644696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628540137479) (lf 1053962173263995018) (lf 1925327)) (node (node (lf 113810124955787) (lf 126457662455886) (lf 113810124955787) (lf 113810124955787)) (lf 12684992653) (lf 1728595) (lf 68727329366077)) (node (lf 100615985488019) (lf 12685090997) (lf 1810525) (lf 3457327)) (node (lf 121508719730843) (lf 68723570860061) (lf 1612345848116297766) (lf 3342697))) (node (node (node (lf 5033385995) (lf 138548935098396) (lf 5033385995) (lf 5033385995)) (lf 3288670247) (lf 15906611405) (lf 16175145137)) (node (node (lf 114910844690577) (lf 136354877866086) (lf 114910844690577) (lf 114910844690577)) (lf 11745452175) (lf 7852433491) (lf 778303)) (node (lf 10268876937) (lf 101717107859607) (lf 139103053766869) (lf 3473723)) (node (lf 86441664369572614550765582) (lf 4228341791) (lf 13282196226605859799080) (lf 3482023))) (node (node (node (lf 112709673787531) (lf 1425454) (lf 112709673787531) (lf 112709673787531)) (lf 8560118009301034123400) (lf 113813078204559) (lf 2007157)) (node (lf 12013707411) (lf 1080961228892078224) (lf 1843413) (lf 3416479)) (node (lf 85231410240267290920763402) (lf 136901614297257) (lf 9298167940976408625308) (lf 3539279)) (node (lf 53328528793625) (lf 15503843527) (lf 1630362445917274154) (lf 3506553)))) (node (node (node (node (lf 2617434119) (lf 102264245534736) (lf 2617434119) (lf 2617434119)) (lf 160532187676712) (lf 58829174300683) (lf 139104396091565)) (node (node (lf 43432789794823) (lf 131953878499386) (lf 43432789794823) (lf 43432789794823)) (lf 3288703019) (lf 123709085573265) (lf 2039929)) (node (lf 30238650327059) (lf 133603213598867) (lf 12765570287955625001034) (lf 3195173)) (node (lf 8043618172539944263818) (lf 103916399583387) (lf 194620672491619) (lf 3514795))) (node (node (node (lf 92918464454791) (lf 86871887822876) (lf 92918464454791) (lf 92918464454791)) (lf 100616656707719) (lf 6241755211) (lf 1695919)) (node (node (lf 113811198828687) (lf 123159932829786) (lf 113811198828687) (lf 113811198828687)) (lf 1433647) (lf 1522266157712302098) (lf 14020102025498287898684)) (node (lf 10671546503) (lf 16443220149) (lf 53332555816989) (lf 3162419)) (node (lf 8117288054694580748428) (lf 139100906021045) (lf 15504007367) (lf 3457387))) (node (node (node (lf 13624254603) (lf 1294366) (lf 13624254603) (lf 13624254603)) (lf 7046832169) (lf 1695823) (lf 64329148424243)) (node (node (lf 7674638256168252850316) (lf 138554169589866) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695688749) (lf 16443416787) (lf 8658067553)) (node (lf 6789122479188201341064) (lf 101167352135830) (lf 139103053766813) (lf 3547567)) (node (lf 88521357582479) (lf 178126521466952) (lf 136905372803241) (lf 3391859))) (node (node (node (lf 95118293082253) (lf 102266795671606) (lf 95118293082253) (lf 95118293082253)) (lf 58827831877675) (lf 1712209) (lf 68727329415253)) (node (lf 14161207443) (lf 63225878454323) (lf 2040033) (lf 3547567)) (node (lf 120407194837147) (lf 833265998702641304) (lf 6376087631) (lf 3359067)) (node (lf 53328528777233) (lf 1646665) (lf 1062978719843958954) (lf 3375485)))) (node (node (node (node (lf 10134560903) (lf 126453501706256) (lf 10134560903) (lf 10134560903)) (lf 12081004712) (lf 129207314784459) (lf 1135039063399415980)) (node (node (lf 96216999387275) (lf 1884262) (lf 96216999387275) (lf 96216999387275)) (lf 7315365933) (lf 132506252353737) (lf 1693419988130267192)) (node (lf 100615582834835) (lf 3825639475) (lf 121510733439179) (lf 3326245)) (node (lf 51131384569883) (lf 103366643826842) (lf 15705358563) (lf 3309923))) (node (node (node (lf 900803498022609030) (lf 1277980) (lf 900803498022609030) (lf 900803498022609030)) (lf 127005875364007) (lf 7315496973) (lf 62129454063665)) (node (node (lf 7600842271574514024582) (lf 133055537627226) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 11142112670088899674150) (lf 133605361361107) (lf 139104597410012)) (node (lf 1253401) (lf 31339772698647) (lf 68725987057693) (lf 3408183)) (node (lf 8117414157133615890572) (lf 139100905971869) (lf 1908841) (lf 3244397))) (node (node (node (lf 11476885643) (lf 126454441230366) (lf 11476885643) (lf 11476885643)) (lf 11342766217) (lf 43435743043599) (lf 1666395090623021106)) (node (lf 1812127763) (lf 11215841098488869093392) (lf 16443482325) (lf 3162371)) (node (lf 32437539397651) (lf 66524279136309) (lf 123709890863261) (lf 3293509)) (node (lf 87971601793166) (lf 14228750536) (lf 1117020816129196200) (lf 3539315))) (node (node (node (lf 918828891648401546) (lf 123157516910646) (lf 918828891648401546) (lf 918828891648401546)) (lf 58827831861259) (lf 62127843434569) (lf 13724936101522781667380)) (node (lf 7748434236364146507923) (lf 63225610002451) (lf 2039961) (lf 3522833)) (node (lf 120407060603019) (lf 1116994424494424216) (lf 53332555735073) (lf 3490139)) (node (lf 88521357631633) (lf 14027399367) (lf 62129722712109) (lf 3359103))))) (node (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (lf 88521223381137) (lf 1646729) (lf 13429734148749316948012)) (node (node (lf 25840603766799) (lf 138550679928886) (lf 25840603766799) (lf 25840603766799)) (lf 129205167038635) (lf 62127843418129) (lf 139104664576181)) (node (lf 117108525703317) (lf 102816619602099) (lf 15101141145) (lf 3408159)) (node (lf 120407194820747) (lf 32439015923739) (lf 12987084341976316379168) (lf 3342685))) (node (node (node (lf 11208417415) (lf 85772107743256) (lf 11208417415) (lf 11208417415)) (lf 30239724199943) (lf 129207314768011) (lf 1974479)) (node (node (lf 96217938927759) (lf 2064508) (lf 96217938927759) (lf 96217938927759)) (lf 15906218155) (lf 8265082710607389065360) (lf 136905574121656)) (node (lf 100615582834823) (lf 12685058227) (lf 120960977617050) (lf 3359023)) (node (lf 103914654638235) (lf 68723570860085) (lf 57731273252903) (lf 3457383))) (node (node (node (lf 2885804043) (lf 128653330300956) (lf 2885804043) (lf 2885804043)) (lf 1035927981128999046) (lf 14832771277) (lf 16175177961)) (node (node (lf 82209907429036952849072140) (lf 136354475212896) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879702671) (lf 1089990970819895442) (lf 1139544861982818492)) (node (lf 10268893321) (lf 11437260579116744491030) (lf 123709890977997) (lf 3277113)) (node (lf 86441664234464075638292494) (lf 1135011022027194524) (lf 66527500754985) (lf 3408241))) (node (node (node (lf 24740957921293) (lf 138549069316126) (lf 24740957921293) (lf 24740957921293)) (lf 12416524425) (lf 14027448519) (lf 134156727894194)) (node (lf 5570453523) (lf 132503030833297) (lf 1630359) (lf 3293443)) (node (lf 32437673615371) (lf 101717107974297) (lf 8265136760400524181660) (lf 3440975)) (node (lf 18144022470673) (lf 13893181639) (lf 59930564976683) (lf 3424633)))) (node (node (node (node (lf 1543626759) (lf 86871082516496) (lf 1543626759) (lf 1543626759)) (lf 725166411895472272) (lf 58829174317131) (lf 139104127639757)) (node (node (lf 43432789794827) (lf 123157785346106) (lf 43432789794827) (lf 43432789794827)) (lf 1053937981860438154) (lf 114912858316945) (lf 1117027414004367540)) (node (lf 17044108140563) (lf 102816619585683) (lf 1794139) (lf 3522847)) (node (lf 6862900449933387776138) (lf 11584834533905444192282) (lf 123709823778976) (lf 3440993))) (node (node (node (lf 13745036271623) (lf 126454038577176) (lf 13745036271623) (lf 13745036271623)) (lf 10847144912192706764806) (lf 1053962173398212746) (lf 1925295)) (node (node (lf 113811198697611) (lf 128656685744206) (lf 113811198697611) (lf 113811198697611)) (lf 15906349229) (lf 63228026200147) (lf 14020102025498824900700)) (node (lf 10671546515) (lf 12416622741) (lf 53332555817045) (lf 3506479)) (node (lf 121508719763613) (lf 68723570810909) (lf 1612345848116068390) (lf 3359083))) (node (node (node (lf 5033517067) (lf 95668115193886) (lf 5033517067) (lf 5033517067)) (lf 3825541159) (lf 14832738445) (lf 132507057856689)) (node (node (lf 6493974569610265067656) (lf 138553901154406) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11745419407) (lf 7852499029) (lf 210015311609918)) (node (lf 10805780617) (lf 100617327796375) (lf 121510733455517) (lf 3506491)) (node (lf 86441664369572064459407374) (lf 4228309039) (lf 136904835915977) (lf 3506545))) (node (node (node (lf 95118293049483) (lf 131953073193006) (lf 95118293049483) (lf 95118293049483)) (lf 1400875) (lf 13893197967) (lf 68727597867123)) (node (lf 14161191059) (lf 1466419) (lf 2040021) (lf 3449251)) (node (lf 87421711769747) (lf 136901614297241) (lf 6510338139) (lf 3277139)) (node (lf 53328528793617) (lf 13893165191) (lf 1630361895557480490) (lf 3539321)))) (node (node (node (node (lf 4764917767) (lf 1179664) (lf 4764917767) (lf 4764917767)) (lf 1417385) (lf 120410416455883) (lf 132507057627309)) (node (node (lf 43433863536647) (lf 1687630) (lf 43433863536647) (lf 43433863536647)) (lf 4094009387) (lf 132506252353741) (lf 1693423836756607080)) (node (lf 30238650327047) (lf 837769598330101906) (lf 12765570287955625000986) (lf 3227941)) (node (lf 8043618171440365453450) (lf 102816351084699) (lf 194621209362531) (lf 3539297))) (node (node (node (lf 92919001325703) (lf 95667980976156) (lf 92919001325703) (lf 92919001325703)) (lf 127005875314855) (lf 7315497035) (lf 1080992568866095278)) (node (node (lf 7600842263877932630150) (lf 126458467762266) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 26941189349391) (lf 1522279351851835410) (lf 139104664527037)) (node (lf 12282224791) (lf 1499191) (lf 68725718605853) (lf 3277107)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 15504007335) (lf 3506539))) (node (node (node (lf 10403045515) (lf 113260301500446) (lf 10403045515) (lf 10403045515)) (lf 7046897705) (lf 44535523139599) (lf 1666395641519816786)) (node (node (lf 7674638256168252850312) (lf 136355548954736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695688745) (lf 1810645) (lf 8658034801)) (node (lf 1269787) (lf 101167352037526) (lf 139103322218709) (lf 3178821)) (node (lf 720663361889681550) (lf 1679561) (lf 136904835670185) (lf 3424627))) (node (node (node (lf 112710479126669) (lf 1490998) (lf 112710479126669) (lf 112710479126669)) (lf 32438747488267) (lf 53331750412365) (lf 68727329415221)) (node (lf 12013756563) (lf 63225475784723) (lf 1843353) (lf 3383707)) (node (lf 102814874558611) (lf 1116994424628740264) (lf 6376087583) (lf 3391835)) (node (lf 53328528744465) (lf 5436416071) (lf 1941613) (lf 3391869)))) (node (node (node (node (lf 11208302727) (lf 128652524994576) (lf 11208302727) (lf 11208302727)) (lf 1368103) (lf 120410282221707) (lf 1080994218401956012)) (node (node (lf 113809185431691) (lf 1917034) (lf 113809185431691) (lf 113809185431691)) (lf 90673421238059478307651596) (lf 123709085524113) (lf 1693423836756508728)) (node (lf 10268893331) (lf 4094074931) (lf 121510733373595) (lf 3211559)) (node (lf 51131384602653) (lf 103366643761306) (lf 16242229475) (lf 3342691))) (node (node (node (lf 900812294652502150) (lf 113260167282716) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005338427527) (lf 14027432139) (lf 13577380161132188991568)) (node (node (lf 1187857) (lf 138553095848026) (lf 1187857) (lf 1187857)) (lf 11142112670088899674126) (lf 16309248211) (lf 139104597409980)) (node (lf 31338296188951) (lf 11437260579666835947558) (lf 68725718556701) (lf 3424567)) (node (lf 1302559) (lf 139100905906333) (lf 66528037642343) (lf 3309933))) (node (node (node (lf 13624369291) (lf 128653464518686) (lf 13624369291) (lf 13624369291)) (lf 15637749927) (lf 12322848423588720623686) (lf 134706483716307)) (node (lf 3422740499) (lf 97318524526737) (lf 14832803989) (lf 3187075)) (node (lf 32437539397643) (lf 66524279136297) (lf 139103322218653) (lf 3342661)) (node (lf 87971601760398) (lf 1630279) (lf 1117024664621220008) (lf 3309941))) (node (node (node (lf 918828892453732493) (lf 126456051843126) (lf 918828892453732493) (lf 918828892453732493)) (lf 10994520702001000833034) (lf 62128917192783) (lf 139104933028083)) (node (lf 15944596496403) (lf 63225878437907) (lf 16711950549) (lf 3211543)) (node (lf 120409073885339) (lf 1531963) (lf 12987084341976450695248) (lf 3539291)) (node (lf 123705863954589) (lf 1646791) (lf 68726792478797) (lf 3383707))))) (node (node (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (lf 123705863938201) (lf 15638012041) (lf 13429788191944845393964)) (node (node (lf 43432789811215) (lf 1523770) (lf 43432789811215) (lf 43432789811215)) (lf 102816082649227) (lf 62128917192777) (lf 139104933028053)) (node (lf 954862087250813074) (lf 100617462112403) (lf 16711950489) (lf 3440927)) (node (lf 120409073901723) (lf 11584834534455804051498) (lf 15101304993) (lf 3318163))) (node (node (node (lf 13355901063) (lf 86871619387416) (lf 13355901063) (lf 13355901063)) (lf 56628540203047) (lf 1053962173398221003) (lf 1974447)) (node (node (lf 113810124972175) (lf 119860592590926) (lf 113810124972175) (lf 113810124972175)) (lf 12685025453) (lf 8855378520966094717072) (lf 2072701)) (node (lf 10268893319) (lf 12148170901) (lf 120960977551514) (lf 3408175)) (node (lf 121506840682651) (lf 33539064438813) (lf 56631493189671) (lf 3178857))) (node (node (node (lf 5033287691) (lf 131951865233436) (lf 5033287691) (lf 5033287691)) (lf 1035927981531652230) (lf 15906513101) (lf 16175177905)) (node (node (lf 82209907429036952849072136) (lf 138553498501216) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 96218744414351) (lf 1744981) (lf 1056863)) (node (lf 101715631349909) (lf 101717107957927) (lf 139103322218715) (lf 3359035)) (node (lf 86441664369572614550798358) (lf 4228341815) (lf 66528037642313) (lf 3441009))) (node (node (node (lf 86321394720907) (lf 100067235512366) (lf 86321394720907) (lf 86321394720907)) (lf 15637881001) (lf 114912858267791) (lf 134156727763122)) (node (lf 10134659219) (lf 132503030800529) (lf 14161600663) (lf 3326211)) (node (lf 50029859659787) (lf 136901614297269) (lf 9298167940976811344028) (lf 3457359)) (node (lf 53328528793629) (lf 15503794375) (lf 1630362445917470794) (lf 3449251)))) (node (node (node (node (lf 2617368583) (lf 95667175669776) (lf 2617368583) (lf 2617368583)) (lf 1008894837821505688) (lf 58829979639883) (lf 139104127639725)) (node (node (lf 43433863536651) (lf 126456320278586) (lf 43433863536651) (lf 43433863536651)) (lf 1053944578930204810) (lf 123709085573321) (lf 1135041812513849524)) (node (lf 17044108140551) (lf 133603213631667) (lf 51133398212635) (lf 3293473)) (node (lf 8043492070650799079562) (lf 103916399648939) (lf 1859683) (lf 3473761))) (node (node (node (lf 40133852274697) (lf 128653061865496) (lf 40133852274697) (lf 40133852274697)) (lf 100617059377319) (lf 1679437) (lf 1892559)) (node (node (lf 96217938911367) (lf 131955220676686) (lf 96217938911367) (lf 96217938911367)) (lf 15906218125) (lf 63227623530515) (lf 14020102025498824900668)) (node (lf 12282159251) (lf 16443187381) (lf 53332555817037) (lf 3522863)) (node (lf 121508719730829) (lf 68723570745373) (lf 1612345298024710182) (lf 3391851))) (node (node (node (lf 10403029131) (lf 100066161770526) (lf 10403029131) (lf 10403029131)) (lf 7046766631) (lf 15906480269) (lf 1085497268139327664)) (node (node (lf 7674566190327676371080) (lf 131957099724906) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 792729753094504590) (lf 1745107) (lf 8658067577)) (node (lf 12416458905) (lf 828762948696850582) (lf 139103053766861) (lf 3522875)) (node (lf 88521357615255) (lf 4228309023) (lf 136904835915945) (lf 3539313))) (node (node (node (lf 112710479093899) (lf 133052584837166) (lf 112710479093899) (lf 112710479093899)) (lf 32438747504683) (lf 13893165199) (lf 66528306159701)) (node (lf 10403111059) (lf 32439284441139) (lf 1745049) (lf 3482023)) (node (lf 87421711769739) (lf 136901614280857) (lf 6510338127) (lf 3293523)) (node (lf 18143888220177) (lf 15503777927) (lf 130307900137643) (lf 3187075)))) (node (node (node (node (lf 4765048839) (lf 113259361976336) (lf 4765048839) (lf 4765048839)) (lf 1482921) (lf 129206509478091) (lf 139104127393965)) (node (node (lf 43433863667727) (lf 1785946) (lf 43433863667727) (lf 43433863667727)) (lf 7315234859) (lf 123709085556881) (lf 13872528070710125199416)) (node (lf 10256632912558071889926) (lf 1089971177462849682) (lf 12765570287955624935450) (lf 3260709)) (node (lf 8043618172539877081226) (lf 846779546229620890) (lf 194621209395299) (lf 3162467))) (node (node (node (lf 92919001391241) (lf 100066027552796) (lf 92919001391241) (lf 92919001391241)) (lf 127004935774343) (lf 7315529805) (lf 1974385)) (node (node (lf 7600842271574581174410) (lf 128657491050586) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 26941189316623) (lf 14698586323) (lf 139104664395965)) (node (lf 12282159239) (lf 34638441930803) (lf 68725987057749) (lf 3309875)) (node (lf 8117414157133615939724) (lf 139100906021037) (lf 15503777959) (lf 3539307))) (node (node (node (lf 11476787339) (lf 119857371365406) (lf 11476787339) (lf 11476787339)) (lf 11879653543) (lf 44535523106831) (lf 1666395641519816754)) (node (node (lf 7674638256168252833928) (lf 138554572243056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695688721) (lf 2007253) (lf 8658034785)) (node (lf 32437673631771) (lf 100617260679318) (lf 123709890928797) (lf 3227973)) (node (lf 720663361889681550) (lf 1745097) (lf 1117024664621465800) (lf 3473779))) (node (node (node (lf 112711552868493) (lf 113261912113206) (lf 112711552868493) (lf 112711552868493)) (lf 58827831894059) (lf 62127843434573) (lf 68727597867093)) (node (lf 14161240211) (lf 32439284424723) (lf 2040009) (lf 3375377)) (node (lf 120407060603027) (lf 1116994424628740248) (lf 6375989279) (lf 3440987)) (node (lf 10625473221738958618640) (lf 7047028807) (lf 68727060930667) (lf 3416479)))) (node (node (node (node (lf 10134610055) (lf 131951059927056) (lf 10134610055) (lf 10134610055)) (lf 30239724216359) (lf 129206375243915) (lf 1135037413930401964)) (node (node (lf 87420906365063) (lf 1966192) (lf 87420906365063) (lf 87420906365063)) (lf 11879686315) (lf 132505178546321) (lf 16712114409)) (node (lf 87421443301511) (lf 4094107701) (lf 120410684874907) (lf 3244331)) (node (lf 85837127663781805736280084) (lf 102816283967642) (lf 16242262243) (lf 3359079))) (node (node (node (lf 900812294652559497) (lf 119857237147676) (lf 900812294652559497) (lf 900812294652559497)) (lf 127005875298439) (lf 14832738507) (lf 13577380161132188991536)) (node (node (lf 44531361898509) (lf 126458870415456) (lf 44531361898509) (lf 44531361898509)) (lf 11142112670088899641358) (lf 14698569875) (lf 139104597278908)) (node (lf 84122774184073) (lf 11437260579666835947542) (lf 105180088500219139439820828) (lf 3473719)) (node (lf 18144022454295) (lf 851282596235411612) (lf 62129454243913) (lf 3342701))) (node (node (node (lf 13624500363) (lf 131951999451166) (lf 13624500363) (lf 13624500363)) (lf 12416589993) (lf 12322848423588720623630) (lf 134706483585203)) (node (lf 5570224147) (lf 97318524493969) (lf 16443416725) (lf 3195139)) (node (lf 50031738724379) (lf 66524279136281) (lf 139103053717661) (lf 3342663)) (node (lf 87421510402190) (lf 56630151028807) (lf 1925227) (lf 3252619))) (node (node (node (lf 1171471) (lf 128655075131446) (lf 1171471) (lf 1171471)) (lf 10994736881380184383498) (lf 53331750412305) (lf 136905641320661)) (node (lf 29139004497941) (lf 11289668611578937106450) (lf 15101239449) (lf 3244315)) (node (lf 102815008776339) (lf 33539064487979) (lf 12987084341976450695200) (lf 3178845)) (node (lf 88521357598865) (lf 1712329) (lf 68726792478765) (lf 3408255))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x236e40a82d710d5 0x237623e856f08b9 0x190a46fc3ff07b5 0x21415e48e191b6) (w 0x23963fe879e91c7 0x1ca2381c7fd0e05 0x1f92473c7a30fce 0x1f9c3e348e98fce)) (q (w 0xffc28548eb8fca 0x23be27c83da91db 0x1e32478c7fd0e49 0x160c479c7e50fce) (w 0x23de2de869491eb 0x72c47cc7030f11 0x1bd43fd86cc91f7 0x23fe3fe878891fb))) (q (q (w 0x1e24480c7fd0ff5 0x24162c189038d9a 0x1d1a483c8e50fc1 0x1e1c38c49098ffa) (w 0x242e1e982130eb6 0x16bc3d2c6ef0f49 0x243e12c8352921b 0x1b34480c9010fc1)) (q (w 0x244e21085209223 0x237a48ac4bd0a41 0x1ff43e14917887a 0xf6a48dc7fb1233) (w 0xf6a48ec48d0922 0x3d4334491f88a2 0x1c36379870c9243 0x181c3ab87df0f75)))) (q (q (q (w 0x1e4c37c492387a6 0x249611382ba8df3 0x1b32478c8f10f85 0x1c2c3788805900a) (w 0x1cac3e58708924f 0x12240fa85829253 0x24b61e4886a9257 0x21d4497c3cf10a5)) (q (w 0x24ce0b481c89263 0xaf2470c5bd11c1 0xc4c004493584ee 0x1cce3f78732926f) (w 0x1a4249cc13503bd 0xe94357493b865e 0x18fa49ec6cf0cf2 0xf249fc2d50b92))) (q (q (w 0x23ac31f4941803a 0x1b3c2fb85bd0d3a 0x251649481c89287 0x1af24a3c3230629) (w 0x22924a4c2a1054a 0x252e44b88990a8e 0x16344a6c4cf122d 0x1d5a4a7c5270a4a)) (q (w 0x14fc1e987810fbe 0x22941dc88868f03 0x1fd43fb878a92a3 0x25561dc839a92a7) (w 0x7724abc12303b1 0x8044ab49598246 0x25763c9879092b7 0x200c3b3c7cb0ecd))))) (q (q (q (q (w 0x1da63c9876892bf 0x1bb439e49618e5a 0x259647c858092c7 0x259e0bb817b0011) (w 0x1e243b9c7fd0ee5 0x1d36378874c92d3 0x1c144b5c7f70e91 0x1d363a6877a92db)) (q (w 0x25be0ba81790011 0x224b8c7730fe5 0x1b324b9c16d02de 0x25d637688019002) (w 0xf6c2ac848b0b19 0xf6a4bbc50509fe 0x22524bcc5590aaa 0x1054293497b8846))) (q (q (w 0x13bc477497d8a9e 0x25fe377872a91df 0x6460c980070321 0x22540c9c63310d5) (w 0x260e24583da9303 0x6140044985912a 0x1ce24c4c181130f 0x258c383498b8ffa)) (q (w 0x1f3e37987ce8e0f 0xf2c429498d8c86 0x1cac3e58802931f 0x264615f872b8d9a) (w 0xd5a4c9c6f30e5d 0x153c1ed49958476 0x26663fb87f4932f 0x1602385c6f10e15)))) (q (q (q (w 0x76a378c6f10f22 0xf4a4cdc1830156 0x1ba438d499d8eaa 0x108c29346e98426) (w 0x267e05481da8e37 0x241e6818310d6 0x7624d0c88710ea 0x26960bf89a38232)) (q (w 0xe7a4d0c8871342 0x61c0ef49a780ae 0x26ae05580089353 0x26b644b8895097e) (w 0x60c4d7c17f0011 0x77c0a181da9363 0x60c05481de9367 0x26ae4d58894936b))) (q (q (w 0x2cc4dbc3cd10d5 0x77a4dcc89510ea 0x254c2c249bb8166 0x26f633e86648b0b) (w 0x224dfc18103b1 0x1ff43b049c18302 0x11844e2c7891387 0x272624d8978938f)) (q (w 0x228a4e5c7f70ee9 0x1b5445149cd8d9e 0x25e424a858c939f 0x1c224e8c89f07b6) (w 0x1b3c46249d38ece 0x1b5c45149d58da6 0xf2c43449d79132 0xf244284869909a)))))) (q (q (q (q (q (w 0x1d92434c86907a2 0x108c29049d98fce 0x214c1e8886a93b7 0x277e2de85ac93bb) (w 0x21844f0c59110b9 0x27962a881b293c7 0xf4415f89290395 0x27a649381ca93cf)) (q (w 0x46c4f5c30d06a5 0x1f2637787c893db 0x210446385351165 0x27c63fe87ac93df) (w 0x23ac34e49f38fc2 0xe2a4fac63d11d7 0xdda4fbc3ab04ee 0x1f521bbc379042e))) (q (q (w 0x15c06643798fce 0x1ff43e849f980a2 0x1ff60fc81d88fa3 0x8641ba49fb8246) (w 0xfb401549fd842a 0x28064f887f293ff 0x1a72501c4b707b5 0x1bb43fc4a058fc2)) (q (w 0x223fcc7e50d62 0x28260998a07825a 0x1b1c2fb85bd13e9 0xc8c195839a93eb) (w 0x1f8e4cc87e29417 0x283e34b8a0d8d5a 0x1c44508c7ef0db5 0x9e4509c2130002)))) (q (q (q (w 0x19b44314a1584e2 0x28663fb87d2942f 0x195c50dc7d10fc1 0x287e13b82c0943b) (w 0x1e863e987f70f41 0x250bca1710c9 0x1f1236dc6dd0db6 0x19b432c46dd9332)) (q (w 0x28863fb87268f8b 0x61c2924a238e92 0x7c0778008944b 0x1bce379874e944f) (w 0x7723a7c2270b5d 0x23c415f4a298162 0x122416b86429457 0x28be2de869c945b))) (q (q (w 0x1aea3b0c9190ec1 0x23ac32149198cd6 0x152e2a5899691d7 0x3cc0ec49978a42) (w 0x28ce26b868c9463 0x24623e9ca210fa5 0x206248cc6550bea 0x6242924a35810a)) (q (w 0x28e63e587b2946f 0xccc35d4a3b8e96 0xccc3464a3d8d82 0x17aa51fc6c10d76) (w 0x28ec1c54a4184ee 0x1fdc3d74a3b8bd6 0x17b2522c73b1487 0x17d43604a478b22))))) (q (q (q (q (w 0x1f543f387b09493 0x292e32a85e70fab 0x293632a87d50bd9 0xaf2527c6f3070d) (w 0x28843d748f191e2 0x2946113833c9443 0x1a62529c4db0d81 0x1b1c5174a558cd6)) (q (w 0x295e2fb86b2945f 0x148429380f7130d 0x296e1af88a294b3 0xeac2fa86c11149) (w 0x29761c585eb0742 0x297e319862f048d 0x2986058802503bd 0x3ec19684d90211))) (q (q (w 0xcb627583da8213 0x12fc531c4e907ca 0x225c21184150012 0x29960ef88530aea) (w 0x242ba8423112d 0x299e09a812f10a6 0x2407b846909d1 0x299c2368a6500ba)) (q (w 0x29a61fe83f094cb 0x12fc11d8a6b89d2 0x1641018009016a 0x4d44c481df03b2) (w 0x15dc2b98853112e 0x11ac2744a6d912a 0x29965328a6c94df 0x240ef84bf14dd)))) (q (q (q (w 0x214c2118a671312 0x15bc2b88897112a 0x133c1ed4a678ada 0x2262536c4f114c6) (w 0xdea532ca6714ca 0xc3c1a98665065e 0x214c53081fd032a 0x225c262859b0aea)) (q (w 0xc20a84170b1a 0x245c119823f000a 0xf6c21f84f309ea 0xa427484cf09e2) (w 0x77a533ca65004a 0x214c44b8a6f8a3e 0x29ce2bb857314e3 0x225c429851f14c1))) (q (q (w 0x299c44c856d0ae2 0xa42748a73112a 0x29965328021004a 0x228c39787cf11c1) (w 0x84413b84fb0576 0x7740c38173110e 0x15c444b88530a4e 0x123444c88db0ada)) (q (w 0x22741ed8985088a 0x18ac23983ff113e 0x1b1c22984710c4a 0x84532821d0d96) (w 0x8e4435823f1136 0x9401484e9099e 0x17b422c85ae8f9f 0x1bac37687af0f46))))))) (q (q (q (q (q (q (w 0x9dc16087270e52 0x238222cc6cb0b22 0x227c24088db1456 0x22422c889d0c42) (w 0x205445188a1110e 0x80c27984bd030e 0x226444b81dd03be 0x15dc2b7857310a6)) (q (w 0x226c43587cf112a 0xa411f823909d2 0x1b2c3638021004a 0x161c52c4459843a) (w 0x14a23d7c98903b2 0x17dc32047cf897a 0x226409a87ae9457 0x11642bb88530ade))) (q (q (w 0x1ebe5328573112e 0x14a23f3c7e70f45 0x14344c481df135a 0x4d43d7845914ca) (w 0x13a423781de935b 0x299e09a87af112a 0x3d4487c90f0485 0x4d444a89ab0166)) (q (w 0xaec47385ac94e7 0x227446d85bd04ee 0x18cc3158981113e 0x29cc0ee82030c4a) (w 0x228c53389b1110e 0xf741f584f31136 0x116410e86cb09d2 0x226409a87af112a)))) (q (q (q (w 0x239e4d688970ada 0x9dc15d8a230719 0x18ac44f889d11b6 0x9641a982ed0c4a) (w 0x874365886b0486 0x26c44438155112a 0x3dc4d581dd0406 0x4d43d7845911ce)) (q (w 0x26b444b856d1132 0x288e18c8352935b 0x1ebc44a86331359 0x26b63d788950c5e) (w 0xd4c12c862f0485 0x77c4d580b301f2 0x116409a88e7135a 0x2612473c7af112a))) (q (q (w 0xf6a4d6c895091e 0x149c2a28a6789e2 0x13842384a73896e 0x26b4539805514eb) (w 0x225425f84b70012 0x29de1f283da94e7 0x276c02a854508e2 0x15141ed4a798a52)) (q (w 0x29f62a2852094f7 0x29e4004812f14c6 0x13ac4d64a7989d6 0x225c5398a7914ff) (w 0x214c2b885751132 0x11643d7889511ce 0xeac41d445994ca 0x239e02d81da8f5f))))) (q (q (q (q (w 0x29fa123c633048d 0xa42744a6588a6 0x13541ed4a73804a 0x29cc4c4852894f3) (w 0x15c4540c89710a6 0x2a0e53288990ada 0x2a163178459048d 0x2a1e010802908e1)) (q (w 0x2a02541ca83150a 0x2a0c44a85770ae6 0x225405889aa9503 0x18bc54382469357) (w 0x13ac22c8895135a 0xe8435f88a4848f 0x1a641c4866b0cda 0x1bd437587e10e92))) (q (q (w 0xbe419e87390e76 0x149c0aa8187110e 0x228c1ed835f0a8a 0x13d427984f11052) (w 0x21d410e86cb0d8e 0x15dc42984eb08b2 0x15cc44b84bd1142 0x196a123ca81048e)) (q (w 0x164413b82bb0fa6 0x226c44e848d11b6 0x18ac4c083db113e 0xffc31286330c5e) (w 0x12ac10e86cb150e 0xbe42b784b7112a 0x12f4450845910ea 0x91c44c856d112e)))) (q (q (q (w 0x61c53047399502 0x225c44a8739110e 0x15c4429856f0ada 0x225452f82471132) (w 0x116412388990ade 0x16dc2348a68848f 0xf6a2dbc029048e 0x226444a84eb082a)) (q (w 0x4b442985710aee 0x16dc12384bf09d2 0x1ce652f88948b6f 0x11642db88970ae6) (w 0x13c444c45b78012 0x2a060c081de94c3 0x297c44a856f14c1 0x16de22c85b714bf))) (q (q (w 0x225a52fc45914bd 0x25ee2b6856f12f6 0xcb2530c21905d5 0x297c2b98897083a) (w 0x91c2db897b1132 0x29ca196c4590e72 0x16de1968247129a 0x91c2b6857114e1)) (q (w 0xcb453980250042 0x16ac2f1863e8e73 0x1c943cf87c70576 0x1f942f1c6f50dda) (w 0x16f446d8a2f0fc2 0x20a445180d106be 0x29b427a84f30886 0x227412b87391132)))))) (q (q (q (q (q (w 0x18ac44d8241113e 0x18bc4c086330c4a 0x1b2c36384530b6e 0x91c22c8875043a) (w 0xcb400e80250042 0x91c5378a728483 0x214c19680250042 0x22542b988970aee)) (q (w 0x1eb452e42418482 0xf6a123c6cb0e8e 0x11661f2832d89ae 0x16de26b840507b5) (w 0xe8435f845909d1 0x1474377874b0716 0x10a421587b30a3e 0x1b2c2fa84410bd6))) (q (q (w 0x227402e81550812 0x65407b84e88e73 0x1eb428f84e88f5b 0x116435d494d80ba) (w 0x174214842b0a3a 0xa9c327889e88b3 0xefc44d88f70b76 0xfbc45187e10d2a)) (q (w 0x13cc37a866b0666 0x91c35d86c11312 0x15dc2b788531132 0x10f42348895085a) (w 0x1ce44a68459087e 0x55420486c7113a 0x116641d888700ba 0x106c44a8573112d)))) (q (q (q (w 0x13ac5334417882e 0x22542b788990e73 0x15b45368898929b 0x105c4a68421112e) (w 0x1743198428929b 0xa9c1df4a5d929a 0x1b0419982cf14bf 0x297421f84410d76)) (q (w 0x1164136827710d6 0x221c4a6889d0482 0xd7c1aa887488b3 0x12044fa4a5d86b2) (w 0xb042d185ec93eb 0x1f8439387b30d3a 0x1d2c37a86eb0dde 0x9dc1c582470e92))) (q (q (w 0x227c313886b0112 0x226c40a8a5d13ea 0xfbc10188291146 0x163427484f509e6) (w 0x147c42988991312 0x225421685770ade 0x102412086cb0d8e 0x253444e805d02aa)) (q (w 0x27d621e843f0756 0x27d420a84690f59 0x229441d888700ba 0x2624429445988b2) (w 0x226427483ed0ae2 0x10a4215851f14c6 0x11664a6805d08b2 0x259c234c3ed09d1))))) (q (q (q (q (w 0x7f42c647ad8a3e 0x10f444c885313eb 0x10ac2b68575087e 0x15dc44a4a67912e) (w 0x299c0b987ad10a6 0x214a3d6c94d00ba 0x22542168577030e 0x11a40044a6780ba)) (q (w 0x17428f818914db 0x1f9411385e294df 0x28bc46d88750fc2 0x226c44f83550b7a) (w 0x2604319862504ca 0x228c01f8a5d0c5e 0x13cc10189ff1052 0x214c2c689b109ea))) (q (q (w 0xf5421f843d1132 0x225c215856d0aea 0x1164533845314de 0x1b1c4a6889d0f5a) (w 0x116602e82410d96 0x15dc2f1c1df10a5 0x10144ff47ad88b2 0x12dc25f83db0012)) (q (w 0x178a4a6c4150846 0x253453188990ae2 0x225420a84590482 0x140c1ed47ad8f5a) (w 0x225c2ba85e2929b 0x11b422cc4590f5a 0x178e176835688db 0x225c42984bf1355)))) (q (q (q (w 0x23aa3d6c56d0ae2 0x227c2dd848111b6 0x90436386230b72 0x8541bd48eb902a) (w 0x1aec1aa83c514cf 0xe741928a33062e 0x9b413b8887073e 0x19b435d88a494df)) (q (w 0x29bc5268a718cd6 0x2974475889b0b22 0x167c435858d03fa 0x228c04f80af113a) (w 0x2422084171052 0x1ce427a84f31142 0x147c25f851b122e 0x13a425584cf097a))) (q (q (w 0x116402c84090482 0x15bc44c857710a6 0x11b444a8573112e 0x146e21f8524882f) (w 0x262400484bf0e72 0x116402c84170046 0x15bc44c857710a6 0x11b444a8573112e)) (q (w 0x15dc0ee8852882f 0x196222cc58b135a 0xbe433686991436 0xd5435f8875114a) (w 0x85c13283bf1466 0x2974443803f042a 0x149c52c81870056 0x228420b82410d8e)))))))) (q (q (q (q (q (q (q (w 0x7f410188a31052 0x163444a857710a6 0x12ac20b845908e2 0x744293445987aa) (w 0x9dc443446d882e 0x1c940be82bd11d7 0x28c37a820d11b6 0x15451780090fc2)) (q (w 0x149c52e889f113a 0x260431986250c56 0x15dc44a862f1136 0x1b2c2c6846d10a6) (w 0x228c41484bf0482 0x13d4279845900fe 0x12f425b8739082e 0x17cc314859c88db))) (q (q (w 0x9b413b889d1437 0x1f845388698949b 0x293415e87250dea 0x2974443886b11b6) (w 0x149c52c8187015e 0x105c12086cb0d8e 0x227c429807f1142 0x125422384970aee)) (q (w 0x12f422c846d135a 0x13cc45184f51052 0x116627484b70e72 0x27fc246814d0421) (w 0x29640ee83db02e6 0x26ac23883ff0a4e 0x12dc25f889510a6 0x2264274856f0ae2)))) (q (q (q (w 0x53620b824108b2 0x16aa22cca6508e1 0x89c2de8a2f120e 0x164441488a306be) (w 0x227427a84f310ea 0x18943158357113e 0x1304450862f1136 0x21ac4d5824101f2)) (q (w 0x15b444c84590166 0x214c2b98895082e 0x13a40a688970aea 0xffc26883da829b) (w 0xd7e0a6844509d2 0x250c42980a711b5 0x225c4528a5d0aea 0x15142ac88291146))) (q (q (w 0x226439c84f509e6 0x13a444f889d0f5a 0x226c31986250c56 0x22541af84710c5e) (w 0xd7e0a684170482 0x225c22cc5450e71 0xd7c2b785731132 0xff41ed414d829a)) (q (w 0x225c0a685430a8a 0xaec2d185e886bf 0x1f0c39387b30c7e 0x1d2c37a86eb0dde) (w 0x17dc1c587470e92 0x9dc36586c70756 0xd7c270852088db 0xd7e44b814d082e))))) (q (q (q (q (w 0x29ea375c4170a41 0x11bc0a646ef8a86 0x18fa392c573112a 0x91c3e385a90bc2) (w 0x1f9437a86ed0f3e 0x28bc46d82770fc2 0x227c44e88870b7a 0x189431581551362)) (q (w 0x228c52e872503be 0x80c279883b1052 0x1b1c2c681fd0402 0x5341f683dd0482) (w 0x15d4429863310d6 0x15cc44a862f1136 0x11bc44a424186be 0x91e0a6835f0ae6))) (q (q (w 0x221c41d88db08d9 0x69c101889f113a 0x189431581551362 0x229412381df03ba) (w 0x21ac44d824112f2 0x18cc31784f107da 0x15cc2ba889510a6 0x221a120c14d06be)) (q (w 0x11940a642478736 0x1baa1afc8950482 0x15cc44b814d09c2 0x119c0ee435f86be) (w 0x15cc2ba889510a6 0x16241ed8543112e 0x9041fd835f088a 0x1eb42944241829a)))) (q (q (q (w 0x214c1f6898903be 0x15b444b84170ae2 0x53444c856f112a 0x14a4271814d8482) (w 0x214c504897b030a 0x9060a688990ae2 0xd7e44d85911139 0x90220bc623113d)) (q (w 0x1054238446588b2 0x13c42758739130a 0x289c0778009004e 0x105439c4467912a) (w 0x15dc44a84670a46 0x9040a68a0910a6 0x1194292424188ca 0x119c02e852088cf))) (q (q (w 0x179a120c4650482 0x138c12044659232 0x10642384241829a 0x226444a84e50e72) (w 0x15cc4d58a090ada 0x225c2ba8853025a 0x15cc53f814d0482 0x90444b856d1132)) (q (w 0x90651c85ea829b 0x1cba233c48f1305 0x964121446d931a 0x150e4878356891f) (w 0xf4c0008a110ea9 0x18c4316859a8b13 0xbbc17b8a128bc3 0x1bae19986908d8f)))))) (q (q (q (q (q (w 0x126c1ed46ed8d6e 0x1c9604c81da8deb 0xe7a397c30f06ad 0xffc2c64747861e) (w 0x1d2e1d086c08e93 0x76a3aac4d70d75 0x22923cfc0990406 0xf642b447ad8da6)) (q (w 0x12242c145678ace 0x1ece25e85248ad3 0x86a3e3c7930f99 0x106c29347e584b2) (w 0x136c33149078a9e 0x250e10089a49233 0x13a24bdc5470d7d 0x1134068498387fa))) (q (q (w 0x4dc0044985888a 0x15fa4d6c12f131b 0x14a24ffc1c711f2 0xc3c334451b8a36) (w 0xc1e18383529423 0x1a62513c7f70e09 0x19b4480c6cd1202 0x2936481857e945f)) (q (w 0x144c52cc9cb0ffd 0x1b4c2988a658d9a 0x10442c44a6f8ada 0x174214440b8816) (w 0x196a208c5250a42 0x179a538c5ed070a 0x289c3ba4a7b8bee 0x141427f83da8eeb)))) (q (q (q (w 0x253627e894c944f 0x145a24ac4950de9 0xe6237ac40f02b2 0x160a53fc3290666) (w 0x23d434e48f991f2 0x6401e48f58b7a 0x13a200cc0d701a6 0x25a42bf43eb87d6)) (q (w 0x1e4c3ec4a838a2a 0x772542c77b0caa 0x1f1c3c84a8783fe 0x1f1e18786648f23) (w 0x2a262df84870c79 0xcfe19f89750e79 0x1cf604c81ff03a9 0x71a4bac927038d))) (q (q (w 0x11f431e48f991f2 0x2a362998a4c9517 0x1d1a547c06700c1 0x11e42c14a918516) (w 0x2a5612b82429527 0x293254bc7ff0d99 0x14c45264a998a76 0x1fd43fb87fe9537)) (q (w 0x1ab43fbc6cd0feb 0x1d763ae83d28fff 0x1aba54ec03102a5 0x2ac0ef4a9f8fe6) (w 0x1fec47f857c9543 0x1b343fa86b28ff7 0x23fe37988068feb 0x1d02551c6cd071a))))) (q (q (q (q (w 0xeac1c447418ea6 0x23743b0863c954b 0x1d041a248dd88fa 0xa40138354954f) (w 0xa648888f6804f 0xd4c488c0250485 0x5a45514aa986a2 0xf3c18788669557)) (q (w 0x85c488486790d2 0x1602434c35106a6 0x246c366491192d2 0x2ab62de85a89237) (w 0xd4a557c25f06a9 0x1d5c1e94ab181e6 0x2ace33e86ba8eaf 0xe3255ac6a106a5))) (q (q (w 0xc40674ab782d2 0x2aee0aa85169573 0x176253ec41b14f9 0x5a428b4abd84ba) (w 0x13a4094850a957f 0x1d6e3ad83d29583 0x1a42561c58f0cc5 0x2b1633186690652)) (q (w 0x1a52491c2991245 0x93c2e548f391e6 0x1b32127c5a90b5e 0x27142c047fb8ff6) (w 0x271c2c14ac788be 0x1dee3c9877a938f 0x1b323c9c18b0a51 0x219c42648ff91fe)))) (q (q (q (w 0x219e47f8388909b 0x1aea3d1c9d90f45 0x240c2c048ff8aaa 0x1b3452c85149207) (w 0x29664bc86ba93b3 0x2b260ec805503b9 0x7224afc95f0d99 0x96c4a04acb810e)) (q (w 0x1bb626d86ec9283 0x24aa47bc6d511ed 0x1b5449f492b8db2 0x15a636c8568927f) (w 0x24c246ec6d911b9 0x15b454d49a19342 0x23e62b888f89537 0x23d2541c56d1505))) (q (q (w 0x1b9400048f58dae 0x1b9e37380008dcb 0x236fc6df0001 0x1b8c00046e18dc2) (w 0x1b8e38882128003 0x84a388c7130425 0x1c5c10947138e2a 0x84e38c82128e2b)) (q (w 0xf4a14ec7230539 0x201c36643d38eb2 0x1b3640186cc8e2f 0x1bea14ec7cb0539) (w 0x1d4c38046fb8ea6 0x1c663f787968e03 0x1c4236fc7f10dbd 0x1f7c3cc47118fe2))))))) (q (q (q (q (q (q (w 0x1b863ef86e08e47 0x1d5a389c7df0e25 0x1f0400047538fbe 0x1c563e087148003) (w 0x1c3a1e9c7c107a5 0x1e1c3b7470f8f0e 0x1d663c387828eaf 0x1d6a372c7870dc9)) (q (w 0x1d44373475b8f0e 0x1d461e489f68dcf 0x2a6a3b7c6d511c1 0x272c3b147838da6) (w 0x1e5e0af8aa48f0f 0x2a5a3ccc02106ad 0x103c53247c19396 0x170c2e2890a8f97))) (q (q (w 0x1fbe02d828c8fbf 0x1fc600280f30a85 0xa32401c2a10789 0xe7c403c39b0542) (w 0x27de00380f711c3 0x1902532c3dd08e1 0xe0c2f54a9b9236 0x2b362718352954b)) (q (w 0x1a72567c6e50e6d 0x134448c4ad191d2 0x199426986689233 0x2b564e981c895a7) (w 0x2b5e35f82ad0c39 0x5c41cd48ff91fe 0x2b6e4b8851695b3 0xeac29a815f0d66)))) (q (q (q (w 0x4c4095800895bb 0x2b8629a86f495bf 0x19a2561c4ab1585 0xcc40834ae38b1e) (w 0x7640d981b701ce 0xcc64af845e81cf 0x125c4afc2090b19 0x15c1464ae58ab6)) (q (w 0x2ba6255866695cf 0x2b5422f4aeb85da 0x2bb6002819495ab 0x2b56043848115a9) (w 0x2b8e17684ab15c5 0x145a3fac5f70fe9 0x4ac1a947c18f82 0x17dc54d4aef8622))) (q (q (w 0x2bc61f780089537 0x1492579c25706a1 0x1d1a57ac1550956 0x13a2403c30f100e) (w 0xfbc2744af78982 0x2bee4cc86b095f3 0x145257ec4b10815 0x1f3257fc7d90ef6)) (q (w 0x2c0631e85130ef6 0x145257dcafb152d 0x194e35887970ca6 0x1a623cbc3b90d7d) (w 0x1d6c3d447f98ff2 0x18143ad87bc8f53 0x16400446058536 0x2c1604f81dc9607))))) (q (q (q (q (w 0x164447b89f314f5 0x8044ac49f38cda 0x2c2609881dc960f 0x2c2e30186011215) (w 0x18f2586c91b0c79 0x2b5c35d4b0f8bee 0x2c4634386ba95af 0x194e29a815f0ca5)) (q (w 0x1dda3f8c0f90fe1 0x2a142894b1386f2 0x2c5601184e8950b 0x86a58bc1fd13b9) (w 0x11f43fd4b19854e 0x2c76373875e9637 0x157e2af856107b5 0x1d523dfc6e90f7d))) (q (q (w 0xb9410d475589aa 0x1d5451f4b1f85ce 0x2c8e2fb86ac9643 0x1452592c0930dcd) (w 0x1db425a4b278956 0x12d43ab879a9653 0xc8433d44b58b2a 0x12e4331467b8d3a)) (q (w 0x1d5a595c4d70eaf 0x19ec34a47578d06 0x1a1634286648cf7 0x86a596c4410851) (w 0x49c2744b2f8776 0x2cce22180ce9663 0x2257cc13715f1 0x10e44914b35897e)))) (q (q (q (w 0x248e2de863d0c86 0x2cde21c84330bcd 0x15fa59cc6e90f55 0x2c8a59dc6b112a6) (w 0x8fc1ab4b238cda 0x2cfe0c381d8967b 0x2d061cf83b70519 0x2d0e33386b70735)) (q (w 0x21a6348893b10d1 0x2d161ce8325062d 0x25940e34b47873e 0x2d2e49b839e9693) (w 0xa2c5a6c1790739 0x49c08e8008969f 0x2d4e08080fa96a3 0x16325aac0f506a5))) (q (q (w 0x3e44fb4b57892a 0x1806300863c93ef 0x149a5acc4eb16ad 0xc3c1a84b5b8812) (w 0x274e4e9845e96bb 0xf6a3b7c4810edd 0x19025afc5510a9a 0x254c3594b618ec2)) (q (w 0x254e29d83ab0b02 0x11925b1c6110d75 0x149429384ab0812 0xd54191831888cb) (w 0x4c411f8b6586ae 0x13dc27683da96cf 0x142428083da96d3 0x135422288de8a03)))))) (q (q (q (q (q (w 0x237e12f821a8a13 0x2dae30783b70d81 0xe641ce80f5062d 0x20041bc865496db) (w 0x2dc6186835696df 0xccc3474b73825e 0x2dde1de86c096eb 0xdac10d4b798c1e)) (q (w 0xeec1de821a96f7 0x2bf62568afc96fb 0x145a5bfc30d0011 0x7625c0c57f12d2) (w 0x2ad43324b8382aa 0x2e16172864e956b 0x71a5c3c2ad0d7d 0x11042904b898222))) (q (q (w 0x153c5594b8b8896 0x2e3e4ae87b4971b 0x2e4625e8b8b16d1 0xe6a5c9c44507b5) (w 0x11f45874b95861e 0x1a041858666961f 0x2da45c88b8c972f 0x2e4630986bc971b)) (q (w 0x2e661ed86111565 0x17ca5cdc91b0c85 0xc3c5544b9d8b1e 0x194e1d58652973f) (w 0x16a25d0c2630bb1 0x225d1c3dd0b22 0xbec3734ba5813a 0x152c58883da974f)))) (q (q (q (w 0x12240f985809623 0x2eae199839a9753 0x149a5d6c7910c81 0xbc432b4baf96be) (w 0x183451f4bb18cea 0x4bc1f54bb387b6 0x2ede33686b0976b 0x15925dcc4ab09d1)) (q (w 0x88c2d54bbb87ae 0xf742d442238b8a 0x2efe21f8a78977b 0x19fe25c867f0cc5) (w 0x2f06187890f0e5d 0xbfa5e1c313073d 0x1d6c3ee47358e6a 0x18f43c885828fbb))) (q (q (w 0x2f1e13d85ec978b 0x1b025e4c4cf0989 0x3bc1f54bcb8882 0x23cc2c14bcd81ee) (w 0xf643088a3e91e7 0x2f461ec861c979f 0x15a43c8c7910c85 0x16f43214bd38912)) (q (w 0x2f5e49b839a97ab 0xe2a5ecc12b03b1 0x25e45d9474d8e9a 0x2f6e3088b689767) (w 0x25e25eec5090d75 0x1ce25efc58d0a06 0x1da43da4be18c22 0x2f96278897897c7))))) (q (q (q (q (w 0x25325f3c6f30715 0xaa435e4be98916 0x2fb6244895297d7 0x15a2347c4d70d1d) (w 0x1a925d6c489175a 0xcdc17f4bef8666 0x164c32a8657095e 0x1ba4371879d0e66)) (q (w 0x98c2ee42ff9616 0x19dc58543378806 0x171c17f45938cf2 0xebc1d683ab0b92) (w 0x1ab434c869511ee 0x1b2433686b11646 0x1e2c4cc87890fa2 0x145217fc78d11d2))) (q (q (w 0x4cc0ef43ad82be 0x171e29d8bb6875f 0x22399c2870739 0x11ac294478d82da) (w 0xe7a235c4bf09d2 0xa2c1cf4b0b8512 0x5840b286e697e3 0x58c0b386e497e7)) (q (w 0x156c2ab83da97eb 0xe74192839e97ef 0x2fee0be839c97f3 0x2a0a5fec4410e71) (w 0xee41ce4bff8a66 0x60408c81de9803 0x149c07b85209807 0x5c40fe81da980b)))) (q (q (q (w 0x15fc4b48512980f 0x302e4e2845e9813 0x19ea568c5bd15a1 0xc4c1cd467b8fba) (w 0x6dc07481ba8fbb 0x9a4203801881d3 0x1a04332401981ae 0x2b0c53d44078616)) (q (w 0xe7407a83988d03 0x30360af87509587 0x303e0ac85750391 0xfa608c0550011) (w 0x11c201fc15104ca 0x1492609c3ed0146 0x161452b4c158a96 0x17d42f445858912))) (q (q (w 0x3c400f8008982f 0x62c0c480089833 0x30764c982bc9837 0x23c2236c46d057d) (w 0x1292478ca2b04ee 0x4b45404c1f887a 0x308619283c49503 0xd341cf4c23854e)) (q (w 0x309e5e48468984b 0x2e4a614c0f10011 0x2e4e294852709a2 0x19a433183290629) (w 0x248626089209857 0x26fa616c5ff0d5d 0x12fc53549bf825a 0x190c16882ce985f))))))))) (q (q (q (q (q (q (q (q (w 0x19a2618c481043a 0xca43344c33897a 0x152a61ac4bd0cc6 0x19ac27486bf07d2) (w 0x164432d86570956 0x30d418a8668986f 0xa1c5a34c35897a 0x30ee11d83549873)) (q (w 0x150a61ec14f0421 0x13045a94c3f81ea 0x310e26784689883 0x17aa584c0b11611) (w 0x4b40ec4a219442 0x311e0c281da988b 0x90c10b82591445 0x8845094a2396ca))) (q (q (w 0x112c2b242218452 0xe44624c6bf0d7a 0xb5c4094c4b8cca 0x313620484709027) (w 0xaea627ca190cb1 0xbe419e4c519326 0x188c310859a98a7 0x2dd635b8b7498ab)) (q (w 0x315e274802314d1 0x30a25a0cb410735 0x31661aa83510262 0x22fa3f1c7e30d5d) (w 0x19b43fc4c5b844e 0xbbc1d283868ff3 0x9b45614c5d878e 0x318630b86c098bf)))) (q (q (q (w 0x8b636f871d0459 0x18e03180651425 0x1f1a032c5910cad 0xe3c18a471d8cfa) (w 0x1af421f83250be6 0x3e45b4860d0d76 0x318e33e86650cc6 0x319604480971019)) (q (w 0x319442a8085102d 0x319e240864298cb 0x2262395c72b0581 0x26dc43a4c6989e6) (w 0x1b6423e8bc4936f 0x31ae04b89e8978b 0x225a4c8c2271321 0x316c43d4c6d8f06))) (q (q (w 0x302e605858290f7 0x226442981ed1029 0x106c2a2852698b7 0x2946528886a98df) (w 0x762638c4bd0cc5 0x97c3524c7382e2 0x31de23e845e98eb 0x31e631e847d1129)) (q (w 0x1c5a545c6d91515 0x25c4294a4f949e 0x244428b4c7b912a 0x244636586c90a66) (w 0x9f613e86e50e41 0x47c63ec0af03b9 0x268e0c089a298ff 0x91616786310489))))) (q (q (q (q (w 0x1b2c28b878708bd 0x32064ae87d88f0f 0x2442641c40f0f0d 0x60c1ce4c85881e) (w 0x28ac3b0845e990f 0x1a32644c481081e 0x315a645c6bd09b6 0x2b6c52b4c8d81ee)) (q (w 0x2b6e36586c9081e 0x1a5a50eca1d0d2d 0xd5a3f1c6c90fc6 0x195c10e82ed0252) (w 0x86a647c5910b56 0xc3c1cc8c918502 0x18b444e8c8f1142 0x1a5c3f088e50fa2))) (q (q (w 0x226a647c6c90b7a 0xd64647cc8f0c62 0xd941b4836d1146 0x24c44c7888713ba) (w 0x1af430b88ee9927 0xda410d8c930cd6 0x227a649c93106ca 0xedc6498c958c4e)) (q (w 0x86c4ee898f110e 0x324e498836506d2 0x19b43138c8f113d 0xd641cc830f1142) (w 0x221c648836d1146 0xd941b489dd131e 0x323e64988a51262 0x322636586c91911)))) (q (q (q (w 0x1f8e2fb85bd0fc5 0x24ee3328ad31275 0x18b444e4c979142 0x19b43e388a09933) (w 0x226c44f87e30cd6 0x18c431385e1113a 0x229464783a10c5a 0xdb444388a31926)) (q (w 0xd644c789dd1262 0x324e0578008991f 0x7e443582cf1592 0x221c1e183110792) (w 0xf0e090872f06ae 0x8043f985c71131 0xe4432b81d90fa2 0xe84364835705da))) (q (q (w 0xed441d866d0242 0x189c43583c9110e 0x19b42c887e3113e 0x226c35383c31142) (w 0xa9c15088a30742 0x22464143c38436 0x226444b853b08fe 0x5540c3883b102a)) (q (w 0x77c1da81ff0402 0xf24010888703ba 0x189c44a886b0486 0x19b43f1889f0c4a) (w 0xf0c1a3893b1142 0xd641b481210436 0x166c44d86a7191e 0x228c19583a10bbe)))))) (q (q (q (q (q (w 0x7e463f89a08787 0x21d44fe83c7078a 0x1a9c64783c3136e 0x14c456d43c38656) (w 0x5540c38899112e 0x31fc0ef889f0402 0x2bc08f86271302 0x26922e3c2b30742)) (q (w 0x9140548009029e 0xa8415388870b8e 0x26dc43a821b078e 0xcac1e1836d06e2) (w 0x120448843c3991e 0x7fc10088151132 0x20ec2078c7f03c2 0x60c0b888970012))) (q (q (w 0xe7444f8155030e 0xacc31389811586 0x21d41e38887136e 0x221c4db8c910b8f) (w 0x77a4fec875078e 0x225a561c11902fe 0x226446e8c83881e 0x77c10083dd030e)) (q (w 0x2408f8c7f0056 0xb2c2fb85bd1586 0x26042e3889f050e 0xdc413288a30c4e) (w 0xacc1e1889b191e 0x21d41e38887136e 0x19b429a8a0e8b8f 0x17dc2de88971076)))) (q (q (q (w 0x227c0c381711142 0x1b24313839b1276 0x226c3538c8f06b2 0x228c1e185df0b36) (w 0x103c23f891091bb 0xc8c1b788dc941f 0x323c1e185c713fa 0x26dc43a83c7110e)) (q (w 0x324e0548c928b8f 0x195c3e887e10d31 0xc44450866d0b22 0x226c1ac86c905da) (w 0xd5c2e3836d1146 0x326e2e38c8f0242 0x77a64ec12106ad 0x11fc2c04c9f9926))) (q (q (w 0x20ec40a88990a76 0x7840fc81ff0402 0x25740ef89ab03b2 0x19b42c886570fb2) (w 0xf24443872f1142 0x1b2c3648c9f10d6 0x14d457f4ca18242 0x228444b883b0cb2)) (q (w 0x1b2c397818702e2 0x7e43d74aff82aa 0x324c44f81dd0fc6 0x1f8e1e4886b0c4e) (w 0x221c39780651141 0x1a643f087d10fc6 0x20523f1c1210d92 0x7e40ff883b17da))))) (q (q (q (q (w 0x227c0ee85f703c2 0xf2443586271926 0x19b4450872f110e 0x48436586c90fc6) (w 0x195c58985168fc7 0x19b42c8840f0a6a 0x5c445088971076 0xf24443872f030e)) (q (w 0x1b2c4d58c9310d6 0x53c0ee4bed82aa 0x323c652c1211947 0x7741008898994f) (w 0xbb46508bed0fc6 0x4844518c9b193a 0x323c1ac85c706da 0xd1c49d45c79136))) (q (q (w 0x19b445086930d4e 0x283e50788988fc7 0x1f8c1ba83231275 0x166c353866d1142) (w 0x1a4c2e382590bbe 0xc8c46e88868fc7 0x26dc43a8375078e 0x237634985c704b2)) (q (w 0x8045ac8a7b113d 0x14c43eb88991472 0x1b2c54286550a56 0x13a45398a68950b) (w 0x164454284ab14d3 0x325c20784531136 0xd1c64781210d26 0x166c3f185c711ba)))) (q (q (q (w 0x90a3f1c6a70bbe 0x7745148a858166 0x2a160108a8497db 0x1f8c44a814f17d9) (w 0x237412c8c8f0242 0x8e443547e38b8e 0x221c00483c917db 0x300c0ef8187030a)) (q (w 0x12fc07d4c038242 0x324c0c089a3028e 0x225c60180210486 0x237409083470fc6) (w 0x51e2e38259191e 0x228c1b6836f13f9 0xf0c2e38259028e 0xcac1234147991e))) (q (q (w 0xdd41e382478646 0xa841cd436f90ea 0x21ac1e48887073e 0xd941a3823b0436) (w 0x26821b7c25906de 0x26dc43a823d078e 0x26c41e488868787 0x171e11d823f10d6)) (q (w 0x8f41e389b1110d 0x8f62e389b710ea 0x225c1cf80f90a51 0x270c22f8409081e) (w 0x324c23f85810f12 0x14ec03f89b9058e 0x20ec40a889903be 0x7fc1008143110e))))))) (q (q (q (q (q (q (w 0xf0c1e381e103f2 0x1b2c36489b710ea 0x50e6478147047a 0x1b2423f840f158d) (w 0xdb41b743c38d96 0x51c647823d0286 0xdbe49688868287 0x21aa2e3c62f1129)) (q (w 0x100c2ee47e38c62 0x76246ec5b90c46 0x167c46e80231362 0x177c1b683690e5e) (w 0x323c0a38143029e 0x26dc05789a091bb 0x323c0a7888711ba 0xd5c07a8bd891bb))) (q (q (w 0x21d44358c93125b 0x53c46e83c70792 0x26da0a1cc8f0286 0x48408c88dd9926) (w 0x26da0a1cc8f0286 0x50c0ee81210c62 0x50e6478147029e 0xe7a0a3cca7136d)) (q (w 0x26861a380211362 0x26c457f80231771 0x7624d1c35705da 0x19b44d189fd829e) (w 0xdb4451872f1142 0xa1464781471342 0xd9410d8143113a 0xf2444389b706d2)))) (q (q (q (w 0x50c44e862d10d6 0x48431689b6828f 0x323c0a1889d028e 0x51e19583988287) (w 0xedc3078c8b16d5 0xa141db8399061e 0xdb41b488870436 0x21ac4db83c906ca)) (q (w 0x183e0a188a50c5a 0x16aa4d0c1ff1609 0xedc5b649a391ca 0x146c0598428958f) (w 0xb2c4db4aff8a52 0x1a325b5c30d1586 0x25241528a5394a6 0xc5c1b683690436))) (q (q (w 0x323c1ce839b16d6 0x15925b5c143114a 0x1af430b84d5144e 0xda410d8a330d7e) (w 0x50c452831706da 0x112c313861c8c2f 0x252435f86bd051a 0x1874313828c9293)) (q (w 0xf6426d86c1054a 0x32444db4c039292 0x300c346836d06e2 0x5c430b83991292) (w 0x2dac0c1818702fe 0x183c0a188a5191e 0xe640c1894886e3 0xdc4191832f0736))))) (q (q (q (q (w 0x183c0a188a5191e 0xe4c05782ce86e3 0x3e453546179362 0xc5c057811916d7) (w 0x18c4319839f059e 0x9641b489b70c2e 0x22941db821b04be 0x323c1b8832b0286)) (q (w 0x77c08f80089807 0x2b0e16582871586 0x9644db86171806 0xedc10d825f06d2) (w 0x229464783710656 0x15c0ef41438286 0x26dc090880706e3 0x324c4d946179586))) (q (q (w 0x185c5e18747136e 0x185e0a1860f191e 0x26040f08201141d 0x268440a82b318fe) (w 0x846514807823e 0x201c4db872f1367 0x5c408f88971076 0x185c0aa89b1030e)) (q (w 0x183c44e8c8f0286 0x183e5c386ba8287 0x2416680f506ad 0x53c5648c7f03ba) (w 0x21d409083c910d6 0x323c0a18887078e 0xf1c43a812113fa 0x50e6478143110e)))) (q (q (q (w 0x185e1cf828513ed 0x51a403c5330785 0x96416741478646 0x294c34549fd84be) (w 0x11fc24488ae8d17 0x14c4299884a941f 0x2b0e4d8888c94a7 0x315a5c3c20103b9)) (q (w 0x26cc1ab4bc395f2 0x16c0bf83950012 0x8f42a149b38242 0x2407a8357047b) (w 0x13cc1bd4c03826a 0x18cc1f84c8b8422 0x13a41fe8c030476 0x2407a835701ee))) (q (q (w 0x8ec05a4c03826a 0xfac5424c8f98ae 0x8f609a823c87d7 0x2b72542c5e10cc9) (w 0xcbc5424add881e 0x9640a182031916 0x1b245ff4c9b868e 0x327464d8898993b)) (q (w 0x12ac0f084cf098a 0x1c0aa88971076 0x1540ee818502de 0x8f411d8a6b1806) (w 0x8f43198135068e 0xb74645423d868e 0x326e4fe82cf0436 0x8f41ab832306de)))))) (q (q (q (q (q (w 0x15402d816f03ba 0x8f609a81431806 0x1b2c364847f138d 0x300e0528814938f) (w 0x315c07c82cd06ad 0x4d449c80b30c62 0x8f449c80a90012 0xc8c1ab423d86de)) (q (w 0x50c1b7837b0472 0xb3c316828e9943 0x97c12c836f015e 0x3282651c003042a) (w 0x329e11e8ca3026a 0x32a601584f7007d 0x10b415284a9123d 0x1784319867f051e))) (q (q (w 0x32ae16786270c5a 0x178433f842d123d 0xbac25482a90c5a 0x5cc0d183e91956) (w 0xc1088ca9034e 0x68e05781dd03be 0x68a175c6a10cc5 0x12f40ca81fd03f6)) (q (w 0x189c31985e105d6 0x2bc5b281df03ba 0x328c653836f0472 0x4d411e8003000a) (w 0xf1c43a41a38286 0x29aa1e3c887047b 0x20e21f4c6310c66 0x271a254c88d0a66)))) (q (q (q (w 0x117a33fc4e907ba 0x1e742ca48399386 0x103c22e491f8dd2 0x329e0b68c44938f) (w 0xf1a655c4c114d5 0x4cc4d841a38346 0x68c1e3c1dd03b6 0x31160bf8c44995b)) (q (w 0x68c6228c931959 0xc8c1958396995b 0xa1c1cbc9fd06e6 0x4cc09a81cf0012) (w 0x324c65681a30286 0x32c65e48a72995f 0x2442642c47d1909 0x80c207889908fa))) (q (q (w 0x20ec44a889d113e 0x189c0f08815112e 0x18cc0a38cb38512 0x77c0b8818702aa) (w 0x32b40d18c93195e 0x27f43198cb2996b 0x5540a18cb506e6 0x32bc0ef8171030e)) (q (w 0xdce65681a31926 0xd5c19183951935 0x5c41b980090472 0x324c65781df0306) (w 0xdce65681a30286 0x10a6294851b0851 0x5fc0968c0303bd 0x77a1b9c1a306e6))))) (q (q (q (q (w 0x2a02601c133015e 0x300c00484bf15fe 0x2a061448287030e 0x2409682cb03bd) (w 0x68c1438aff9806 0x32be11c83569937 0x26bc65784f306ed 0xdcc05e81430422)) (q (w 0x326c1ca81cf050e 0x101401f49af8346 0x281c0ef403f8056 0x26bc0b88afe940f) (w 0xf1a4d7c1a3050e 0x26bc1e3cc451926 0x24e41cb49af8346 0x322a1cbc1830152))) (q (q (w 0x300c0a389fd02e2 0xdcc05e8009015e 0x68c4d78cad072e 0x19fc44c4aff8286) (w 0x2dc233fc07f1372 0x19fa64dc005191e 0x2f464d837709e6 0x32b41cb81e106e6)) (q (w 0x5fc0ef80b3135e 0x50c57f812d0346 0xe5e07c839e86e7 0x26bc57f817f06e6) (w 0x2ffc41d43738346 0x78427988971132 0x8453981dd0956 0x61c0bf81710012)))) (q (q (q (w 0xe7c1bd81550306 0x1b2412c8347028e 0x26dc09a81430346 0x14c43fc467f86e6) (w 0x22644a888a11146 0xd643648211112e 0x1fe61d0837d0286 0x68c5b8872f1791)) (q (w 0x26be1b989b7026a 0x151c2938bfd147d 0x13cc1bd8215078a 0xe44191872f162e) (w 0x2bfe4db814306ae 0x2645ffc09f0011 0x26ac23f8c0a9937 0x1b2c36488151132))) (q (q (w 0x320432c4c0b80fe 0x149c2048c0a8cb3 0x12dc57f8211035a 0x326c0ec81e1135e) (w 0x2dc41ab839103be 0x26dc0d18143026a 0xed45bd49af86e6 0x26dc0a182110ff2)) (q (w 0x12045b084628ff3 0x21ac44f840f05ae 0x205444b889d1356 0x18a41e28a3f0bea) (w 0x161c6458623042a 0x1fe458b84eb09e6 0x164055879307e2 0xf741fe80230012)))))))) (q (q (q (q (q (q (q (w 0x1fc64d89af09d2 0x1b241c881d903be 0x68c5b8872f0d96 0x4d40a183570646) (w 0x2f0a3fcc373136e 0x26be00480b11792 0x19fc3fc81d10739 0x61c4d74aff8346)) (q (w 0x1cbc57f81d90306 0x26dc09a867f16e2 0x1a624d7c1a306e6 0x22943368535141a) (w 0x225c41d88a11146 0x1f243b74a0d8d92 0x1a6432787e9113e 0x2294506866d0bea))) (q (q (w 0x2254450889b1146 0x1afc12f8267102a 0x162c2c38c8b1466 0xfc1f683ef09e6) (w 0x80c0c181870012 0x26bc0ee8939180e 0x2dc439783590d92 0x50c1ab83230346)) (q (w 0x1fe41b989b7026a 0x2a2444f403f8cfe 0x22742f986210bea 0x145c204840f15fa) (w 0x1e243c787730f92 0x226c2998c9d0afe 0x226441d88951142 0x167436586c9112e)))) (q (q (q (w 0x2c4db8af908d2 0x1676310889e87db 0x5c40048bc907d9 0x7840aa8183030e) (w 0x2dc439781dd1272 0x26dc09a867f0346 0xe7201fc03f06e6 0x321c00443ed830e)) (q (w 0xfb45e484e90046 0x1cbc5b887f9007e 0x26dc09a81a30cfe 0x8c004403f86e6) (w 0x29cc1ab467f80ae 0x24e40c183950012 0x19fe09a84e90cfe 0x9641f581fb191d))) (q (q (w 0xc345b8810903be 0x14003817f188a 0x86a084c1350cfe 0xc3430b83eb9416) (w 0x5fc5b88259136e 0x26dc01f8109026a 0x185e0a181a306e6 0x13dc1518b5f0371)) (q (w 0x50c1bd821b1916 0x15fc33686588cff 0x226445088a51146 0x14ac2a986cb0d92) (w 0x142c1ea807b0372 0x1ce203dc1e103fa 0x1ec108865998de 0x19fc10a836b051a))))) (q (q (q (q (w 0x13141768323020e 0x133c39783570ff2 0x15c64d80090042 0x12ac09a81d903be) (w 0xdcc4db803f0212 0x1ee30b81430346 0xcbc14685f10cc9 0x19fe0a1837b0432)) (q (w 0x2ad410d82850b35 0x133c262867f06ce 0x241ab823f04b2 0x1ec0c18187072a) (w 0x4d401f81090c2e 0xdcc0d18143136e 0x1ee01181de807f 0x42661480b503bd))) (q (q (w 0x22f203dc13300f5 0x68e529883f0a76 0x60c0ed80570739 0x185e311859a86e7) (w 0x19fe0ed8c190735 0x21f23b7c67d0d79 0xdcc33f47f98b22 0x19fe02c87ce86e7)) (q (w 0x1f3423083f70c85 0x31c37b86f91386 0x120436586c9005e 0x1bde1618146805f) (w 0xe6237cc44b0c39 0x7cc40347cd8766 0xf1e1e389b6900f 0x10a241fc66b15d1)))) (q (q (q (w 0x27ba45ec0071462 0x17dc42e49af8346 0x1af437c86be93df 0x28360fa8bac8df3) (w 0x24c2518c09b0011 0x28416743c7878e 0x29ea529c2df0462 0x12741ed4ae99486)) (q (w 0x152c2b24497892e 0x136c2af844512f2 0x1a942018abc893b 0x2be60bd8526957b) (w 0x160257fc3d90949 0x16f431f4b1788fa 0x2eb61dc8bfa96c3 0x127635e849d0d81))) (q (q (w 0xcc62b9840f0661 0x176a5fdc05d0319 0x1af2603c64f0c46 0x193a605c6890766) (w 0x2f6c35d4c1984be 0x320631389dc98df 0xf6a647c40f0a2d 0x5f42924cad893e)) (q (w 0x1b442fb8b0c9967 0x32d613b85e8961b 0x1b0265bc53110ad 0x13043344cb98a56) (w 0x32f602e81969977 0x275446386d711b1 0x1eb63d6889893ab 0x32fe2af83bd0d89)))))) (q (q (q (q (q (w 0x24362c8890d0d99 0x1f061e4815f0f81 0xc62496c12b1259 0x197e194865f01f2) (w 0x22660c7c30c79 0x10742914cc3825e 0x3c418c4cc58a8a 0x1b12663c35506a2)) (q (w 0x33261ec85550c3a 0x289a665c12906a9 0x26c449c4ccd87aa 0x2e260f18b88999f) (w 0x26024f5c12b13d5 0xa1c6144cd18566 0x253a669c39b073a 0x25c43b494f8a92))) (q (q (w 0x2dd626d8b7499ab 0x2afa4dcc9b91261 0x1b445154abf8aea 0x2ede3678bb69457) (w 0x268252bc6d114ad 0x4dc65749a1823e 0x1bd62b986f4995f 0x2b82565c5771595)) (q (w 0x15d44994ae18ae6 0x2f162b78bc49267 0x2d9a58bc6d9162d 0x1b645874b67800a) (w 0x2f0e00f8bc2961f 0xa245ec1811179 0x1b3c51740298daa 0x2c6e36c8b1a945f)))) (q (q (q (w 0x31e256ac57715a9 0x1b642c24c798db2 0x23ce36b88f28b0b 0x322a506c6d71419) (w 0xc05c4c8b829e 0x237449840b7816e 0x237636c8a888173 0x31da1e5c3cb1265)) (q (w 0x15bc58b49338ade 0x2c5e36a8b229513 0x2c6a591c0071871 0x15cc3e54b1b8ade) (w 0x254e36989528f97 0x248a478c6d111e1 0xa9430e49238daa 0x17428e842a8c3b))) (q (q (w 0x2b4c34886648a3b 0x2c5600f8b148d23 0x63261cc23916c9 0x25ca0c6c003000a) (w 0x16442d549738266 0x2bb60018aec98ef 0x25742bf4cd783be 0x336e01f835299b3)) (q (w 0xdf466ec62706dd 0xd4c5b5800899bf 0x141214ce1807e 0x7c1aa4ce38632) (w 0x339e0b68bd899cb 0x17a2674c23b1579 0x198a675c8a50bee 0x197c1f44ced89c6))))) (q (q (q (q (w 0xfc1a983550472 0xdf41b7898f047a 0xfc674835499df 0x263c11e8cdf19de) (w 0x263c09a837d06de 0x328c6504ce9847a 0x2411c813118b2 0x263c11e81850302)) (q (w 0x1aea650c37d06de 0x17d42fb88a50b0e 0x20543e484810c7a 0x226428c82030ef2) (w 0x225c41d8c9d081e 0x7840b784ab0cbe 0x33841f481551942 0xb3411c81df03ba))) (q (q (w 0xfc09a835306aa 0x18cc44d889d0b7a 0x1b244c086310c5a 0x263c11e83c90d96) (w 0x8f6451837d06de 0x227a1e4c1f11075 0x8f66748cdf047a 0x1c46388874306c5)) (q (w 0x1d0e0958b5517b1 0x263e054816f03b5 0x76245fc47d117d 0x137c0834b558242) (w 0x32862da866489bf 0x328e62c82390011 0x22a25c0c5331701 0x2eda66fc8190902)))) (q (q (q (w 0x28ac4524ce18756 0x1f6226807c99d3 0x17b2677c40f0a31 0x1b245c04cf1881e) (w 0x2a449c4b818d96 0x71420789d299e7 0x33d6077839a93a7 0x140778243069d)) (q (w 0x33de0948352869f 0x1b0249dc30f1275 0x1a2c5c84cf98c26 0x156c39c4b918c26) (w 0x2e7c12b8b5c99f7 0x33f6182821a973f 0x166a67fc66d1105 0x16f434b4d018c62))) (q (q (w 0x17dc316887e9a07 0x3f407f80629a0b 0x1b9a031c1a1033e 0x5f429340fd821e) (w 0x1b2c3648ba881ff 0x6862128792833f 0x1b7652b86dd1455 0xe7c1ce83b519f9)) (q (w 0x341e17f857e9753 0xe62684c13706a9 0x4bc1a94d0b861e 0x2d7401283529a1b) (w 0x33f41a94d0f861e 0x1af2012c0250466 0x1b2450e468b8d16 0x1b2c364857e943b))))))) (q (q (q (q (q (q (w 0x13a41fe8a788d97 0x34462408a2a94f3 0x86a56dc53515b5 0x32bc6614d13876e) (w 0x2f443464d1586ae 0xcbc5e8c6f90d16 0x33960108ce49a2f 0x344a686c30d1a19)) (q (w 0x33940044d198766 0x347624086dc9a37 0x347e5e882a90d15 0x33f2690c4090a51) (w 0x348e1a98355046a 0x349636787f7176d 0x20fe28a883f0d61 0x201447e877b0fe6))) (q (q (w 0x1a3e34786a49a4f 0xe6a5bdc36716f5 0x2eac3e34d298766 0x20143b484629757) (w 0x16c02f87ce9a57 0x34be4fb86669a5b 0x34c604389270795 0x34ce455822710ed)) (q (w 0x8f413b8a211269 0x32d43ea86569443 0x34d617c87d58b22 0x1f4e32b87d30575) (w 0x28ea69bc67d0d49 0x22ca51dc23d04ee 0xcf269cc8a9081e 0x16441138cb5148a)))) (q (q (q (w 0x1ea2522c2f9079a 0x94c2e584350996 0x17b432d865707ee 0x291415d85ab0b5e) (w 0x1e944bf859104ee 0x1cec50c873f1472 0xf3411382f9067a 0x21cc13b887e8e77)) (q (w 0x1ea636b89028e7f 0x29160f981f11011 0x314a69dc6d71209 0x5a44194c53847a) (w 0x272c37a4d3d82be 0x7a40f588189a7f 0x350e09a81dc9a83 0x117a4f3c22713cd))) (q (q (w 0x1c5a4b0c2bd12c2 0x29e42924c5198a2 0x2efa6a2c4bd0a36 0x12f429287cf0806) (w 0x2a2404b88fa9a8f 0x8f436886cc9a93 0x2e260ab8b889a97 0x342a433c23d10cd)) (q (w 0x25c4544d4d850a 0x6c403a85629a9f 0xf444294d51836a 0x355646d889e9aa7) (w 0x24d443f82271191 0x97c17448c9857e 0x35662fb8cb49aaf 0x34c067826105d1))))) (q (q (q (q (w 0x357618786669ab7 0x357e2f085f10519 0x2a6a533c21914cd 0x145a6b0c6d10902) (w 0xaa4069474d8e9a 0x14ac0db42af855e 0x5a404281c89ac7 0x1d6e29b875a9acb)) (q (w 0x18021b9c37303b1 0x14dc3ae46018906 0x14e43ad4d678a72 0x1e6e3cd85948eb7) (w 0x35a61ae835b0dd1 0x35ae0b881fd06e5 0xe6a6b6c0670361 0x2940ed4d6f82ea))) (q (q (w 0x35ce51c85e89ae3 0x1cba6bac16f0e49 0x59436d4d778042 0x17dc6b98d4a9af3) (w 0x2f9e5f387169af7 0x35f635985e50a2d 0x20fe4cc89cb107d 0x289a6bfc1150db5)) (q (w 0x1dd437a4a278916 0x2c9e4e58b268deb 0x2d5a6c0c5330759 0x13640dd44fd89fa) (w 0x163427f84969b07 0x361e33e86be9b0b 0x23d26c4c3a70dc5 0x1b546814d8b88fa)))) (q (q (q (w 0x249e4938aca9a07 0x16ac2d783f70b95 0x363e00c864e9b1b 0x36461ae821f0679) (w 0x364e16081c30689 0x1b8c6bcc1611af1 0x364c1d48225043e 0x264c551838718ba)) (q (w 0x8f438b86f30e82 0x35fe0898d7e9b27 0x293e11e8277149d 0x156e2c6855b1299) (w 0x3656048808b0dc9 0x365e10184a10b19 0x3666314859f0b71 0x32b2494c9290579))) (q (q (w 0x9dc1c34cad8932 0x366e2958a4c870f 0x2e8669b84031741 0x18222ecc4030bb1) (w 0x8140db47bf8f7e 0x5542f1838c9b3b 0xaec03f821d03aa 0x1bcc13b823d126a)) (q (w 0x1eac6c641d59326 0xc9419583508bc7 0x16a61ef85a89b3f 0xf2a4afc54912bd) (w 0x103c5204da1812e 0x36161058d849483 0xf126d1cc6d1149 0x2b3c1814da5854e)))))) (q (q (q (q (q (w 0x23ee47d85828607 0x2d32567c28119f9 0x5e45d44b4d850e 0x36a615181b89b4f) (w 0x200e1cd8803073d 0x27a2181c0e10605 0x36ae429886b18f6 0x283c40b847d103d)) (q (w 0x27fe0ac89fe902f 0x67e29d82ff033d 0xbfe1ce82ad1841 0x2bea507c6d11185) (w 0x33544274afb8a62 0x296e52d882899ab 0x1bf26d6c0970395 0x1e2208bc1170dbe))) (q (q (w 0x2a3442246df9346 0x268e29989fe8dfb 0x2cb24ffc3b719f1 0x20522f7c05f0bde) (w 0x2a22596c8950112 0x21923c8c47d0f22 0x1b6c3dc4cb7996e 0x205423f87a899f3)) (q (w 0x1bd46074daf9146 0x36ce1ac8cf69b63 0x25d26dac70d181d 0xbb44334db782d2) (w 0x229c0af883c9b73 0x36f60b185889b77 0x18126dfc70b181d 0x181635686b1086e)))) (q (q (q (w 0x240c4e584310a2d 0x6da356c52f152e 0x140c74dc180e6 0x33f46944dc38006) (w 0x33643964dc58436 0xca6194821a8e5b 0x33660018005032d 0x32f26e0c3bd1b81)) (q (w 0x6ca65ec45101d2 0x15362a68dc7820a 0x35326e4c10302a5 0xc2467b4d4d876e) (w 0xc346b74dcb86ca 0x37360ba80089adf 0x6da6e7c067019d 0xbe44334cbd997a))) (q (q (w 0x1b8437f816a9ba3 0x42c19f416b81c6 0x103c42246ff85da 0x166c11f80089ba7) (w 0x375e23c857c9bab 0x2bf628b8afd0a29 0x22ba524ca490bd5 0x1b026ecc8ad0bee)) (q (w 0x14b43ae4ddb8aa6 0xf0415581b29bbb 0x37864a8883a9bbf 0xc3c44382771555) (w 0x79c41d4aab85da 0x2ade13b8ab69bc7 0x86a6f2c5331075 0x89c63b429f853e))))) (q (q (q (q (w 0x1446288865a9bcf 0x2b56207815915a9 0x224442e8d651039 0x1b6436988d69acb) (w 0x224c13b88ce9bd3 0x204e40988929bd7 0x33421e80390945 0x359445b4ded81a6)) (q (w 0x37be3f98a569acb 0x24126f8c1eb1051 0x17241164df388fa 0x172616b8643057e) (w 0x36aa6fac72f110d 0x7d44054df78216 0x41a405ca45104a 0x56441e40eb81d6))) (q (q (w 0x22c404b8c0e904b 0x7d44134a459096 0x7ac404482783da 0x1aca404c827101a) (w 0x323a413c8b11bb2 0x41a607c1c90eea 0x13760d881b709ba 0x1cba33dc4cd0cf5)) (q (w 0x29a41aa4df9803e 0x2cae5958ac494d3 0x35926fdc43f00c1 0xf642854d659aa6) (w 0x2ee61ee8bb89bfb 0x20e247dc47d11f5 0x281241cc78908fe 0x2fac37c4a0591fa)))) (q (q (q (w 0x33b633e8cec97d7 0xff627483fd0a15 0x28126ffc67d1579 0x12a44454e018b7a) (w 0x222e3c188568953 0x2c6c47e86a91981 0x1aa623e85bd0052 0x1f8424184870cf5)) (q (w 0x23f469d8a4d0052 0x95438844838b7a 0xc1e08d83068cf7 0x319a2e4c0130b91) (w 0x28b248dc2d71236 0x180c46e4a2d8b7a 0xd8c3a2871507a6 0x23dc50286770cf2))) (q (q (w 0x1f0c2de86010fc2 0x16f45cd436391fa 0x2aa46718cc687a7 0x5940b085c88c03) (w 0x12244f481c9057e 0x1c2c0f6808505ae 0x1f0c4c98a2d100a 0x2f4a0f6c8fd0e2e)) (q (w 0x164423245c985ae 0x180e13b8a4688cb 0x17dc3ff46778812 0x1c564a282bc8cf3) (w 0xc67281951271 0x29a41aa84bd0486 0x311a3a2caef026a 0x111c15749458132)))))))))) (q (q (q (q (w 0x2c12157c61b0c32 0x19b401446198262 0x2bbe64d8d42948f 0x225cdc1851a89) (w 0x311e02a80b5179a 0x2f62660c4bd1629 0x311c0ee4ce38302 0x1472623c13503b2)) (q (w 0x354c426451d887e 0x336e09a8cda909b 0x35526a1ccd1136d 0x8f41c44d558566) (w 0xe2e11e838a8713 0x24d21c6c23d0719 0x15cc4e34935847a 0x36062b68d80938f))) (q (q (w 0x33d26bac1fb1ae9 0xc145d54cf581e2 0xf3e1e78b889757 0x2d82549c56f1525) (w 0x1b5c6eb4b618daa 0x28b636a8a2c9713 0x2e422aac55511fd 0x8f447848ff8432)) (q (w 0xd3e07a834e91e3 0x34ba3a6c23d0e99 0xf344c84b918626 0x2b560f28ad49323) (w 0x2d22551c23d1545 0x8f446445718ae2 0x2d2636c8bd29193 0x2bea5e9c56f1a91)))) (q (q (w 0x15b44d14afb8da6 0x31ae2bb8c6a9347 0x194a5f3c23d17cd 0x15cc6954653847a) (w 0x15de2bb89269a57 0x18a493c6d31499 0x15b4546406383de 0x2a4e36b8a929a5f)) (w 0x2e226a4c3cd1b21 0x15cc647456f8ade 0xe1e11e83869713 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(12,70427603630808318149271692),(18,6899911046515666509959),(19,109413756493959),(20,4464634545523806421054),(23,2292107901804066561900119276527630),(31,12416442431),(49,5760432126539666074735619711574022),(50,13651113095330943262770),(61,109412078534791),(62,995390086119030925),(91,927837191354318991),(92,100065357193279),(115,544757696257681158551681302668),(116,8117414157133615882380),(117,954862089062776981),(126,15089576277628300705802),(127,990912328102273181),(132,510085402036187522577743298694),(139,1992356458997280227334),(161,12416393279),(163,102816753819818),(166,95),(181,25087350714439489479065606),(198,837756402579759239),(200,981886983952629915),(201,1695790),(207,309521584070648508298947698705),(208,1058466323049701515),(209,1135026963334570077),(234,8782736492798451267549151449448495),(246,174244678729109214138130013717215463071761),(265,222104838832168),(272,31131758528153741401669642),(273,13208413748962376736809),(278,30829600828698431366184966),(286,516155),(288,1914089222441615402),(290,55012618834602977764950150),(291,101716973535290),(295,891425031574052344718489616454),(318,17531121683048928624328710),(334,128452353101016640017219596),(335,98967926169768),(343,76171182140358783877128334),(373,1121529913046352057),(383,76171071234684124352708762),(385,34456525915544701768908806),(387,828762948898070675),(404,134702188298408),(406,16443343048),(408,38689574240771459292577806),(411,136355549880497),(415,38689094494807957900247062),(423,69520023853914703256576147),(431,128658296430691),(433,174245343505406000227911485029581171523608),(439,12483674175),(440,770202957790757003),(441,846779545021571226),(443,136351858475160),(444,3449203),(451,11585037196439035723823),(452,1414163272303001626),(453,1414163272302936090),(454,1414162721943142426),(459,950362337122140307),(470,104575551798932480008347677),(471,87421510336647),(481,2170458015767001613512579800506382),(483,102816552321087),(484,85768416796697),(485,10551947470165694996494),(487,86441664356074460052430873),(489,316949224232528776009104212016),(500,115460466196614),(501,842274846687953050),(502,986391685037899935),(510,9150593983438795243670),(515,1121529913046163637),(517,27506161805062804009533446),(520,8634067138824709456076),(523,1892464),(532,8634062630277010899082),(556,15101305051),(562,7505387898412236316570225952514151),(563,123709286916303),(564,115462613680263),(565,8080606234080112173199),(566,2596428235151315378489095767769102),(577,21270163250965454835942610633312682016),(583,1035929630799093894),(586,132506252378321),(587,123709286916241),(590,1139540462124204220),(596,8265123232005697019962),(602,4206317070399232958482),(622,465519862336850895076083253388),(623,1103480874954039442),(638,1121528813467697312),(640,16711778457),(644,1810641),(648,111829881506892948152139803),(653,120410617782426),(654,128657693171867),(673,8486326530506415587462),(677,139103053766856),(678,66196547657538609962229900),(682,76473561182725834091962572),(685,1121520016233332893),(687,139103053611165),(691,1135030266232520860),(692,12987016787982039646225),(695,12987052816778924777545),(696,2596388617443280787467614304813078),(699,38688541092472550863355921),(706,309519165923789313518227161105),(708,3099395317538511470598),(713,37783396502006285545832488),(718,1925232),(724,13208337187768711635017),(731,16443342985),(739,1892430),(740,316946806048821131824003809297),(748,131957033582760),(752,1859759),(753,1010267275345448851108805279782),(759,130305953980587),(768,599232499111769452597506064552),(769,109412029908202683451793455),(770,63140926257732844179407098236942032968),(775,139104597278893),(779,16175153379),(780,824246703410520199),(782,1080994218401956011),(809,63145348290971402350547985950191345693),(812,129207717552282),(815,134704335896755),(827,109415276571190654321254447),(828,316950433269073898224575283262),(829,3874072990348069928984),(831,1094495116310208651),(832,896342341883292443312474710090),(834,1139544311555596466),(837,9335169527061367193780),(839,9298280542513306992820),(840,9298276039463032750258),(852,2596457950851410630761258081181758),(854,316941969976580760890507526170),(867,17833685210871661313736710),(869,1585320401322893344),(870,233105055793214),(877,213856219643910),(878,37783101309053563100954672),(879,1589827849979445286),(880,218254266155014),(881,213308745809960),(882,222652312666118),(883,224851335921670),(884,224853617901608),(885,1135043461982617789),(886,136355885326525),(887,123709890977992),(888,129662016957052695708565536),(889,3547451),(890,86744375574962615928217629),(891,842274847292006575),(892,9335151511563211866284),(893,3547409),(894,4746470123236285292162032352084000),(895,54105001920977349363826743),(896,3547421),(897,3383583),(899,2547999),(901,3514655),(902,3547423),(903,3318049),(904,2103172047373022330904),(905,218256548134952),(906,1906700021816972425492386522808334),(907,237503102304318),(908,3187043),(909,990912328437547147),(910,9335174031210079281335),(913,3252579),(914,720663361889640587),(917,38689094494803009225408526),(918,11179303422752914636832),(919,1094477526070509718),(921,846779546028163211),(922,14757656497436332810258),(924,1843404),(925,2434173912501107104681488659439663),(926,5866758253904959512715),(927,8633913996085943459883),(928,3547447),(929,828762947488833683),(930,40379965836263177549065474364585271452),(931,1094477526070542490),(932,123709823721632),(933,139104060407869),(934,232760536037143348928926007322),(935,13208332681418425950255),(936,94905289007684416478355482),(937,218258695880776),(938,16980476117),(939,139104530219221),(940,3318109),(941,1824026575072108616),(942,224306009833544),(944,3023183),(947,3481935),(948,3514703),(951,1139547611231781052),(953,3383643),(954,2842911),(957,3514715),(960,29017651170518961222123548),(961,563003285842673696),(963,227808473242741080245412249614),(966,716158662817693830),(968,316946806048821130726639796256),(969,986403780672577675),(971,1139544860908806301),(972,824256598411174023),(973,222109000056931),(975,1013397337668722827),(976,3039591),(977,2941263),(978,3481959),(980,36573585135081780064796704),(982,16913268865),(983,85770296074299),(985,133605428519066),(991,37480832969660159670714408),(992,316941063208429071974319644701),(994,13651153631026661179442),(995,1099011914909311159),(996,3481969),(997,38689574245281106435366974),(998,1139513522210095274),(999,133605361270938),(1000,3383667),(1001,2353044269853599608671035514503206),(1002,287236849716500806075570077743),(1006,1094478076094660755),(1007,36573880323514957748928556),(1009,1892398),(1010,101716906573991),(1011,3449191),(1015,1053937981860438171),(1016,1035943925054292115),(1018,316950433158366405037593706556),(1019,209465555796030),(1020,8486321992267675230262),(1021,4722803383716721328190),(1022,716158662750707862),(1023,38690238436163497690366014),(1024,230906032537662),(1025,9298001285247925452954),(1026,235304079048766),(1027,264948488215860274008162443278),(1028,711652313672720417),(1029,702645114417979425),(1033,8855274904080005603375),(1035,1080977169931051089),(1042,7600761169943218872347),(1043,7707939643711617773674649356976188),(1052,106691282672723124969152526),(1055,69290938346567771454956415572857290778),(1062,1094473127419953215),(1075,4722789854223926706202),(1076,623996742240588306150480822446),(1085,8486511180284925698087),(1093,65892286903127866136068126),(1118,8634062628074900676755),(1119,8486511142352177471567),(1124,747786514375139103323181146126),(1133,95667176218673),(1134,13577312604388663763017),(1135,101716906614956),(1136,8633918497494601515146),(1137,91276186993368266130579473),(1138,3383655),(1139,770203507882049675),(1140,3449209),(1141,102261762416683),(1142,1117015867118985368),(1143,1671321),(1144,309519165923712734181814820878),(1145,36574286156395327020204064),(1146,299615645461932319830211756064),(1147,1693419988130340967),(1148,316941969459941297696354287638),(1149,21269940085032646898208340537189253134),(1150,227057741840446),(1151,9335169527061702738093),(1152,4722911482202540195896),(1153,38689205319407381120532512),(1154,4722803383715915874336),(1155,1139539913039519898),(1156,3383611),(1157,3099395317540793450536),(1158,316947410622438425180156444710),(1159,69519986937908557633470598),(1160,240187873635572358946872336410),(1161,1058466873409683663),(1162,133605428519114),(1163,14228791499),(1164,133605831188693),(1165,316946806048807612779791245329),(1166,116562259992721),(1167,4206317070397085155368),(1168,133605830647955),(1169,61147003124512628533347499552801423432),(1170,91277699689437103546294314),(1171,4612122919274463871008),(1172,10588710347877613125646),(1173,12987016787982039588881),(1174,824250002012627091),(1175,10603716663),(1176,12215107647),(1177,12322934001327489499150),(1178,11142315338119512449038),(1179,1094477525801844870),(1180,100615985512590),(1181,76171477315281164759933111),(1182,14020088512500382261301),(1183,13577348635934796931113),(1184,109962371203209),(1185,1013412731167121555),(1186,986376289995858059),(1187,837771247731761298),(1188,9335151508261589835914),(1189,121504357154906),(1190,16711950540),(1191,1013430323420307610),(1192,103914385932346),(1193,309517654397566396361548759069),(1194,1139513522008596634),(1195,87971601793177),(1196,87971601784974),(1197,123705729695897),(1198,3514721),(1199,1013430326641533073),(1200,1906744597028558015456429025345550),(1201,3449143),(1202,86745150360733360006496288),(1203,120407060603014),(1204,2892123),(1205,3416379),(1206,2580767),(1207,102814874558598),(1208,3121499),(1209,87421711769751),(1210,38689094494794762149904406),(1211,1139534414675706009),(1212,139103322218696),(1213,1139544861244612796),(1214,1139531116141191322),(1215,3481903),(1216,639022),(1217,14094508182),(1218,8154384215269987958920),(1219,986375739971616902),(1220,120407194820742),(1221,3383607),(1222,100615448576138),(1223,788217906391654539),(1224,38689426680315922522431502),(1225,3547439),(1226,1040432131183337622),(1227,1139531116342493384),(1228,3416445),(1229,932347937941610635),(1230,213310893555784),(1231,788217906391629963),(1232,87421443252359),(1233,316941969865769667317964447766),(1234,842261101920067731),(1235,842270997189091467),(1236,986391133402873998),(1237,87420973473870),(1238,12282159242),(1239,1135030266030686301),(1240,102815008776326),(1241,56524108186543937176166553),(1242,842269348257251467),(1243,12215238719),(1244,100065155334207),(1245,932341340804694166),(1246,1139547611231699122),(1247,120407261962387),(1248,986375739971551366),(1249,3383631),(1250,2892111),(1251,12322906976431257542726),(1252,1139543211977187537),(1253,3416411),(1254,16644055165),(1255,16644055153),(1256,9335065927774847107184),(1257,17780331215455261638169468966365478926),(1258,138555109933185),(1259,16644833409),(1260,38689094629935189986885658),(1261,990912328639307915),(1262,11678236735),(1263,13208413754460270542886),(1264,8633787858466026315806),(1265,8929278060856559296542),(1266,66196252509633430609363084),(1267,2089320938528008823977251939991566),(1268,38689094494794762149871630),(1269,842274297670262931),(1270,842274297670213779),(1271,8633787863964255625246),(1272,3383659),(1273,37783396492999086157127754),(1274,1013430876397363357),(1275,1053958323832209555),(1276,6494024117452704669832),(1277,87421711761561),(1278,833262149740863630),(1279,1139543211641364653),(1280,3121515),(1281,120410684883144),(1282,4722911475605470429240),(1283,716157012677836934),(1284,10671546506),(1285,102816753819802),(1286,299615645646399760565159534609),(1287,1080987064529297504),(1288,1094498968359362743),(1289,1918659564040838266886),(1290,32340684347767820887670790),(1291,9298275992726473170974),(1292,3416435),(1293,1090000867967975594),(1294,299616552599050415966396022834),(1295,91277847263391892178780174),(1296,32644945066125572801159182),(1297,599232499111764944048062873734),(1298,990912328639144095),(1299,123709085573273),(1300,932333094467453063),(1301,13577366650333239574576),(1302,111225640025575111036100625),(1303,4612231017210527072312),(1304,788210208870621318),(1305,136355885498548),(1306,8264789916147932979215),(1307,990912328639144083),(1308,3481963),(1309,32644945066126123295170586),(1310,139104060407989),(1311,9335169527061367455956),(1312,109411771653779054783848495),(1313,3416427),(1314,47525012526609311545001972842673471519),(1315,37783396492999085888618558),(1316,109417121718520516639801386),(1317,35063092006408789468790858),(1318,4722803383716721180704),(1319,38689574254271261716135983),(1320,93698170950976262201860146),(1321,788223404620783751),(1322,1693488158656634936),(1323,14020088508102268911676),(1324,1139544861982859464),(1325,136349642858551),(1326,747680009636225049),(1327,851282596235452572),(1328,1080963428250878096),(1329,1013425378772484246),(1330,936862535503691847),(1331,136351858401432),(1332,8486448143090188738710),(1333,1035943376841785478),(1334,945869731268804746),(1335,4612122917624525439038),(1336,7505387856700126030729720984199195),(1337,14094229639),(1338,950373884477653134),(1339,116562125750471),(1340,121510129402006),(1341,13356005721448725102666),(1342,1058469622188753101),(1343,134702725243050),(1344,986391134476787871),(1345,38689205310399632243949594),(1346,134156727500975),(1347,716156463458951310),(1348,12987016787981905813536),(1349,13577312604388730871887),(1350,38689205319406830156513309),(1351,61057026490673648194666635),(1352,8966176068551893532811),(1353,12987052816778052313120),(1354,1035925232752582790),(1355,228707009282110),(1356,38690238350587406040956957),(1357,316950433158366405036788400176),(1358,55616491349509745386070151),(1359,15200693646216236204092),(1360,932332544376094859),(1361,4722789853673566847002),(1362,109411771653769707727052827),(1363,15975159621249294188566),(1364,8486331036855090659496),(1365,40379012496145511533561148521234948127),(1366,13208413754460270772294),(1367,824256049930616982),(1368,950360688727310483),(1369,1139547611231781084),(1370,9187573047673904054422),(1371,777458686794480180998057615391),(1372,62870046267194771252543623),(1373,12765845008632473411658),(1374,9187577558973266985127),(1375,12765561280205473407007),(1376,74961665912330613857763511),(1377,8264857502583775559738),(1378,9298276039463033012434),(1379,76473487157030168680571050),(1380,87971601760395),(1381,86441110967250403264249873),(1382,116010826260658),(1383,6899906540717217243304),(1384,15532735037343783510072),(1385,133605831123122),(1386,279806791001833873330267201553),(1387,9335151511563212128460),(1388,846779546229530781),(1389,2535581007247460636867288379924506),(1390,2596457946922180315549132560752669),(1391,100615985488010),(1392,104576695564619044209549341),(1393,133597307232307),(1394,123708816728209),(1395,1053937981860438159),(1396,15385147569556775780426),(1397,134156726722611),(1398,981886983818403975),(1399,824246703410528401),(1400,127006948868234),(1401,828762948696940713),(1402,120960976576539),(1403,133603951558803),(1404,990912328102027403),(1405,37783211944483109334401084),(1406,7017998477485664975873325538689030),(1407,8265100726655300206736),(1408,21269940112270350630573205797030461514),(1409,111610229284998),(1410,720663361621205127),(1411,123705729687694),(1412,932345738918355079),(1413,1058448728716075162),(1414,37783101309060161110409278),(1415,111225787599529900205940815),(1416,9335174027361318961352),(1417,3039579),(1418,14094033031),(1419,114852565094406983399596124),(1420,103915929870504),(1421,508960090381475902),(1422,179771359182854),(1423,132503232192657),(1424,1139547061408858332),(1425,8929066404873044705419),(1426,15089792453708613804042),(1427,15385534868678362488858),(1428,1801502528748806162),(1429,1135043461848514770),(1430,113259361722383),(1431,1139514621117661341),(1432,115462009725063),(1433,62871706699349633019265160),(1434,120410684342406),(1435,1630361895557636173),(1436,198465338834984),(1437,316950433269001833483577294880),(1438,1040432131183132807),(1439,986391133470056598),(1440,76473192009122789901680778),(1441,76473524203656097062863002),(1442,73146911988722182323912850),(1443,8929066404872709161106),(1444,34155991763781449895116817),(1445,8965959886421984624774),(1446,846779546028187787),(1447,1058449279075721355),(1448,10268893322),(1449,63475173277808086433841299),(1450,824246703410593945),(1451,1085491220020101280),(1452,132506252443808),(1453,120960977158219),(1454,1094477526137757862),(1455,121510733349021),(1456,13577348635934797389872),(1457,1139544862318362829),(1458,8929061901822569136274),(1459,8929264565456209174663),(1460,2040012),(1461,8486430113845990285446),(1462,8929070911221921120426),(1463,38689906390261073732845630),(1464,842273746773524627),(1465,102816619479187),(1466,134706416558269),(1467,1139540462862180509),(1468,1139539913106366621),(1469,136901614297260),(1470,139100905865373),(1471,842273747645841542),(1472,29319808766377181814431770),(1473,87971601760283),(1474,8892393620597372199057),(1475,1013397337601654926),(1476,12765628834750780792858),(1477,130306826453197),(1478,139104933011675),(1479,2974049),(1480,9003105611335123452051),(1481,986403230916870298),(1482,1094478076094898330),(1483,1121529911972421813),(1484,76473745663681218024734920),(1485,1094495116645810315),(1486,1062978718233084003),(1487,73450729886136926427553966),(1488,76473745663680668939780273),(1489,13208765036330985783399),(1490,932325396946477190),(1491,15089954596491553226758),(1492,6899906535768945041562),(1493,8966135536155247419546),(1494,1139531114798727325),(1495,986399382491603098),(1496,13651153627726985224245),(1497,76473708765686172778922184),(1498,1040446976536535187),(1499,14020088512500852293692),(1500,10067009607),(1501,8265136760399987286172),(1502,1612398074985767010),(1503,14832722120),(1504,73450729886136376067539078),(1505,945869183727558791),(1506,4169450606599229530144),(1507,13355924648406880313355),(1508,133055538421906),(1509,1139531665762771132),(1510,127007485812883),(1511,9335169527061703000269),(1512,626472622208523650349258932396),(1513,2292152473388468837628504520777750),(1514,111225898316026437949849648),(1515,8965964399367460831366),(1516,824246703410593939),(1517,139104932995309),(1518,139104597410001),(1519,1139547610023592096),(1520,139104396091617),(1521,2974031),(1522,16980386013),(1523,4722789854223926640666),(1524,136904298864847),(1525,9335151511563211866289),(1526,100616522227758),(1527,1121523863249158325),(1528,1058448728715903115),(1529,1842004685268148230),(1530,1824007878944710662),(1531,123709890822301),(1532,102816485294234),(1533,7490215850328657715346),(1534,15906644171),(1535,716152614832693386),(1536,1139513521471725722),(1537,96217939001479),(1538,120960977551507),(1539,74962293209714411527602344),(1540,316941969976585272188058812448),(1541,1139547610761617589),(1542,94905289007702009469853725),(1543,17780331217934466262879278285306675214),(1544,85221950218374),(1545,936862535503716487),(1546,1139531116342476954),(1547,1630433364417462314),(1548,8892393620597372297385),(1549,120409073868934),(1550,15975159617400802197518),(1551,8265082710607321956496),(1552,1135011021960085660),(1553,1135011021960126620),(1554,6899906535768877908119),(1555,8929206030203710750855),(1556,98416425255046),(1557,8966135548799832473746),(1558,114852675792886373519163437),(1559,8486488675484553076870),(1560,61148037648729304142400375150719852561),(1561,133605831172274),(1562,8966135553747634798738),(1563,61481926796956645249568054461229490226),(1564,73146875099735434166681735),(1565,1040432681274695830),(1566,1008908032162365584),(1567,69519986919883712622649478),(1568,73448811289628777125167251),(1569,117111881121927),(1570,102815075917971),(1571,69822218374790119299350662),(1572,76473561110659443088392348),(1573,42041784876348427154792627861454028955),(1574,936862535235256395),(1575,1878064824006098994),(1576,38689094494803559316799526),(1577,11437499272096421175334),(1578,1974499),(1579,1035943376841785487),(1580,828762947891486858),(1581,123155906691105),(1582,11585118260682304167978),(1583,103366643572779),(1584,1139531665762648237),(1585,9335174031210683580598),(1586,927828394320977935),(1587,111225898279992691517685777),(1588,2039904),(1589,38688541092480797267714070),(1590,981853444753571872),(1591,1139547611298930908),(1592,134156727894235),(1593,842261101920100502),(1594,1121530463204548777),(1595,13208386729564038815782),(1596,13577731441903123890273),(1597,113260301246479),(1598,788217906391597191),(1599,788217906391621767),(1600,16174530623),(1601,119853948723275),(1602,2292177233700854618180047759187994),(1603,846779545692659851),(1604,2535581007247460636867287574519822),(1605,6826106047575243325584),(1606,8486430100651850752143),(1608,842272098110234792),(1609,96217938935951),(1610,1433712),(1611,9298276030114432434290),(1612,1433706),(1613,87420973490319),(1614,29319808802405978833395738),(1615,788217356300238994),(1616,1099011915244781735),(1617,6789226074074862731402),(1618,833266547049046158),(1619,87971601817747),(1620,616553988218233288327626342535),(1621,8966153560996902494342),(1622,132505379938449),(1623,100617260753031),(1624,1089990967799464071),(1625,990912328639144093),(1626,13355929156955920621615),(1627,9298140884736309698590),(1628,139104060145757),(1629,133605830836371),(1630,321263112565330333312722423503567937839244),(1631,9335151509361906786461),(1632,133605360787591),(1633,100615448510598),(1634,8302021236950171861131),(1635,8929061902373466046630),(1636,626471413208890032881357258924),(1637,101167352037529),(1638,15101141145),(1639,842273746303697030),(1640,1433678),(1641,6936818041062713122950),(1642,7600878300365559554063),(1643,65893320073950822701056135),(1644,981886983952621703),(1645,100617260621887),(1646,16174759999),(1647,8265069165717538734161),(1648,114852565094406981989916701),(1649,986388934446801043),(1650,101167351849095),(1651,824246703410618515),(1652,13577938607485915627568),(1653,13356577678601401155626),(1654,1139547611231699095),(1655,104576031423285595711594522),(1656,13355924648408021327914),(1657,824254949747802251),(1658,103366643605651),(1659,101167352135833),(1660,200662080110598),(1661,15101304989),(1662,842273747646120104),(1663,9150404784419448447030),(1664,15705333935),(1665,13872496542763753201720),(1666,6715403041492127555638),(1667,174245343505410955010383175603746983116829),(1668,101167352037511),(1669,1094478076094898346),(1670,102816686727315),(1671,1094477526137757831),(1672,111225787599529898527817745),(1673,1139514622124392616),(1674,824256600089084042),(1675,5132063722038993922395282962063532),(1676,139100906021032),(1677,828762946549178506),(1678,309519165923766788373264859153),(1679,626472622208523650349258932401),(1680,120410617364555),(1681,8523238036351483216022),(1682,37783396492988639789695036),(1683,40378910957826702094111176657683841050),(1684,1139513522210095258),(1685,38688983890914605919617038),(1686,133605361016971),(1687,4722803382065440227357),(1688,2596381189500776726809003671412753),(1689,8486430115490425069607),(1690,287236849716500806075570118703),(1691,1139547611231748280),(1692,8265123242997524987979),(1693,4464548966683982151712),(1694,711654509138894875),(1695,126034464712438064106168349),(1696,1008885483583037465),(1697,12214452287),(1698,133605360877718),(1699,133606300934298),(1700,11437526291494759424041),(1701,1909594969065898043),(1702,9335147005211651268781),(1703,8265069139324829949967),(1704,41875225666782005104206695762565955729),(1705,10603716655),(1706,131951059410991),(1707,1080965627274182828),(1708,109412398870107956040917039),(1709,594274089419844137426158207116),(1710,1099011913835569335),(1711,124806113878154),(1712,309519165923775795572653817873),(1713,6936696433977169379421),(1714,47524647472956074956047890093449797664),(1715,1837537373954220104),(1716,1842038771873669164),(1717,1013413282802032797),(1718,56825417187140972093513867),(1719,846779546565058707),(1720,788217906391629969),(1721,1914089222441812010),(1722,87421711687819),(1723,8965959893568541810823),(1724,1751932692720738310),(1725,37783101309056862575353898),(1726,517286689427102108695301729244003095109658),(1727,1751930493697449994),(1728,12765583798204147130397),(1729,8117526762517664342156),(1730,123709823328401),(1731,1139547611231649980),(1732,14314948153214964662301),(1733,299615645461932319830144647200),(1734,891425031574052344718489354278),(1735,596758433233548811791408177292),(1737,2596457942689168883803926728884255),(1738,1823983689688825871),(1739,1085491220019667089),(1740,1089998668676251814),(1741,8154037394664547926048),(1742,66497856761726133561598092),(1743,103916131229862),(1744,86441553765684210439553055),(1745,1135026959374860320),(1746,1135011022027235484),(1747,6899906535768945041547),(1748,66497856833793073716871316),(1749,510083890288477549353268150294),(1750,708130115142863273691581767702),(1751,614061784394146482247717863456),(1752,2170445636063934506370168323809294),(1753,100617260572729),(1754,130869577559945794463965198),(1755,316941063171404971189557518358),(1756,6604510890821396422682),(1757,8043708243427744768027),(1758,225330477396380492665574211590),(1759,129660651740331165289259022),(1760,76472675437228434505547921),(1761,981871590655615111),(1762,9334894775044209442970),(1763,66498779112442267255906444),(1764,55617266144289887205113992),(1765,133602945179801),(1766,842259452384067718),(1767,62870046285209169762017416),(1768,38689869402176441069002778),(1769,8633778838071021232156),(1770,8634098644228005576842),(1772,8855491110951476633678),(1773,1139540462795194525),(1774,15052980064444247277640),(1775,5111711970866114490478215791067284),(1776,103912170799132),(1777,85768416796703),(1778,85768417288283),(1779,108203104088588605979025455),(1780,138554572284001),(1781,8855491099955487432747),(1782,39881383643391349826185865690266845324),(1783,15200680128819680215100),(1784,83569393541151),(1785,38689795628729638152814624),(1786,1094475325906272314),(1787,510083890288581150838543073312),(1788,8965959893569615552647),(1789,66800715464475091397607563),(1790,1117015866649149592),(1791,76473745663680668939780263),(1792,38690090848697360352526392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e422aac6830aa9 0x8f455b47918db2 0x2f4e1e88bd2956f 0x2bea54dc6d11535) (w 0x79c4d1456d8ada 0x2bee1e88c6a9347 0x34c257ec57315f9 0x15d455545738ae6)) (q (w 0x2aae0f38d2e8aeb 0x2bfa635c47f08bd 0x17dc40e4aff87ae 0x32c46674c8f8c7e) (w 0x2c52658c1d1030e 0xa9410d4d2f9792 0x2d262de8b48854b 0x29aa698c5bd0b91))) (q (q (w 0x211266bcc5719ae 0x1d0c68d4d9182be 0x4d40ec81dd00aa 0x375e2fb88c09a37) (w 0x9dc6f582d71039 0x380e6ba80089bd7 0x360a702c7c916c1 0x78c42345578aae)) (q (w 0x12ac6594d8390be 0x13fe27f8b569967 0x247a703c5f716c1 0x17dc6ac893f127a) (w 0x23c624088f0923f 0x1cd2704c5470b19 0x120c46647358002 0x360e6c188309c17)))) (q (q (q (w 0x328c11c80a9199d 0x336c01f830d06aa 0x5644e94ca3826a 0x38361c8852693a7) (w 0x180666382570c01 0x234a3afc75f07c5 0x2bec42c4cc78b22 0xe2457583ac9c1f)) (q (w 0x1ce2575c9090ee6 0x18253ec4bd14fa 0x2b240ca4e118812 0xb5c4784e1383b2) (w 0xeac0ab838891e3 0x385e4c989349c2b 0x2ed2670c53519c1 0x9dc5514bb58982))) (q (q (w 0x2bce5798aa89c33 0x246a70dc07108a1 0x2d244064e1d8b7a 0x24d2431c86310b2) (w 0x14ec6834b498112 0x341e01f8d1a8a77 0xff24b6c96d1b41 0xc44097866709ae)) (q (w 0x37c44294e1f8982 0x227c69888149be3 0x38864358d319136 0x2294450853b1075) (w 0x27747108d75113e 0x76c04c88148a77 0x60c29d81e103ea 0x14ee004882913ba))))) (q (q (q (q (w 0x3540688067041d 0x96e12d82429c47 0x291e4528a471141 0x2f62712c1f51029) (w 0x291c44f4e2782fe 0x26c40ed4a479136 0x389c6f881e11926 0x29fa713c1e11be2)) (q (w 0x24ec3488b5d0592 0x38a618785e1150a 0x2a442cd8bab0d21 0x38ae0c18bab861e) (w 0x382a716c23d110d 0x7ec5ec4c6d98da 0x2f047158ade9c17 0x299256fcdf11c4e))) (q (q (w 0x123c4964a6588e6 0xc3429d4e2f8e86 0x260229dc9dd19b6 0x17dc7138e31978a) (w 0x227c452889d0b7a 0x14ec159862d1136 0xc3409785428a77 0x14ee29d8a469c67)) (q (w 0x4d4564cac90011 0x71c44588649c6b 0x68c2bf87950e1a 0x2eac0aa818b02f2) (w 0x42c09a89dd0012 0x2b7c7148e1f0a86 0x14ee2bc853b061e 0x291a445c66d0ad9)))) (q (q (q (w 0x1740044adf9c5a 0x12f470f85250a42 0x227c5268c6d0a56 0x2b7c71686510af2) (w 0x38bc71a4adf8a76 0x2b7e56f81e11be2 0x227c636cdf319a1 0x2cc6468c929c6b)) (q (w 0x37c409a81dd03b2 0x38b456f8e3503c2 0x67c437453b8a76 0x203c41a887110da) (w 0x76439e81f91a62 0x220cfc9dd0306 0x4840a1819f13d6 0x2694564419f93ba))) (q (q (w 0x2774090819f03c2 0x16f42fb8e30833f 0xacc44d88a5113a 0x14ec0cf889f0c5a) (w 0x48464981dc8e7b 0x19c708480f83c2 0xa1c0bc809b13e6 0x2284004889d1076)) (q (w 0x316c0f3889b114a 0x27b4316880f10a6 0x227c39e81430af2 0x2dc20cfc53b033e) (w 0x367239ec9ed091e 0x46c39e483580ce 0x21b60ff89a48e7b 0x291a407c9a5101d)))))) (q (q (q (q (q (w 0x784407419f833e 0x2eac0bc883a901f 0x21be429800903ce 0x67c71481291781) (w 0x294543419f8a76 0xd5c07c8b6490e3 0x17dc315889c93d7 0xd8c44a87c9127e)) (q (w 0x229444386a91a96 0x21ac19a813b1136 0x24fe29d819f1c5a 0x352c2fb82511c09) (w 0x221c44e83631c02 0x24fc316889b114a 0x67c716813b066a 0x295a0cfc89f0a76))) (q (q (w 0x243c5b843638a62 0x264004853b861a 0x388409a89dd03be 0x22487c9dd1362) (w 0x76c40a893f8132 0x243c0f081f51c5e 0x243e41489dd1362 0x2d540f081ff1a61)) (q (w 0x27744d8886b121e 0x23942d4875c921f 0x1e24190866f0dd2 0x23d447985f90bf6) (w 0x164423e8bc50b06 0x924319889d112a 0xe7c1db8cfd0c5a 0x16a614385bd19a6)))) (q (q (q (w 0x2e0444e840f1301 0x62c41d88970c5a 0xacc2d4815502f2 0x362c44a45a99986) (w 0x1ba6117863314ba 0x23ce1ce83b71b89 0x1e2427488e51779 0x227436584ab0b22)) (q (w 0x225c3168533193a 0x5540bc818b1076 0x16f414386e911e6 0xdec16481468d97) (w 0xc345b88353045e 0x20a42d486cb0012 0x1b7a2d4c89b1c4e 0x14cc44e857f0b22))) (q (q (w 0x62c41d88970c5a 0x87411788f302f2 0x22365c355050e 0x4a436586df9a1a) (w 0x22365c1431136 0x1ba61dc8b4d1ade 0x226c2de86cb0b51 0x203c0f388528d97)) (q (w 0x1ba441d85a90d96 0x29410845a99142 0x27b64078e268d97 0x86c11789fd16b9) (w 0xe7c1d983b700aa 0x27ce18782871a16 0x15e44f98e1f0011 0x291c0a18cf6948f))))) (q (q (q (q (w 0x67c48785a9061e 0x16a644f823d110e 0x139c2a5849108e1 0x27421185290a4e) (w 0x291e0858dab121f 0x14bc24380911b79 0x34ec4f489750cde 0x291c44b8029149a)) (q (w 0x21ac2de85c9102a 0x120c02088530216 0x268c44b4a478d4e 0x291c0bc818b1076) (w 0x4bc429810b0012 0x77a523c89b026a 0x388a543c9b10132 0x11cc54a825b013a))) (q (q (w 0x37cc69d8a5d112a 0x172440a85791c02 0x21ac414889b0b7a 0x20545238009150e) (w 0x21ac44d85bd0b92 0x20ec5558896948f 0x2a560bc818b14bb 0xdca523ce33148d)) (q (w 0x20ec4d88ac98772 0x291c0f081f11be2 0x172440a4a479052 0x16f44d88b5503fe) (w 0xee441a4adf9136 0x2aac526883b0a56 0x2e064be88ee906b 0x2e045decdf31129)))) (q (q (q (w 0x20540048835112e 0x38cc44d85bd0b92 0x20d64358adf10a6 0x240c4817514b9) (w 0x2b7c4298835152a 0xa0c6e2483590d6 0xa0c5e848f391e6 0xc141878009169e)) (q (w 0xee41ce839b061a 0x2d5442981e71076 0x25bc41d4a5d83c2 0x25be4d8885303ce) (w 0x67c523883514ba 0x2aac45a48358b52 0x842523c85b1086 0x76404c80571802))) (q (q (w 0x5c41b94a5d83be 0x2aae5bf839a952b 0x1c6a41ac835113d 0x23ea38dc8950a56) (w 0x225c487889518f6 0x16f42e488151b6e 0x42c44d888710a6 0x16a4435819f026a)) (q (w 0x387440a45c9906a 0x264435889b1356 0x377247dc00703be 0x160c2bf86e7090e) (w 0x37046ad4487821a 0x14cc41d820500ce 0x160c2bf84730a56 0x1fc04884871052))))))) (q (q (q (q (q (q (w 0x1e2438588150796 0x23f440281ed0d5a 0x214c44b81691b6e 0x7b6020886b110e) (w 0x3702487c6511445 0x356c01c8adf8abe 0xcd40f64b81819e 0x20d42e485a911f6)) (q (w 0x37cc38d41ed833e 0x7b62d481ed149a 0x12342af8dc707b5 0x19c04e8b810922) (w 0x15f429689228923 0x118449983df081e 0x124463d889508fa 0x37c442981e71076))) (q (q (w 0x1da451688150e4a 0x23f440287890f86 0x21ac353889b112e 0x389441445c983c2) (w 0x7845aa87250e37 0x11f416883d291f7 0x149c44a80591bda 0x20ec2a980670922)) (q (w 0x37c462d885303ce 0x7842bc889b11f6 0x16a40cf81ed0b92 0x382c6f2857e83db) (w 0x1e243e18a2d102a 0x4ac235449191fa 0x77c2488897177a 0x4ae004886b0256)))) (q (q (q (w 0x2440458487022d 0x1ab43c4870b0796 0x5a46db88fd100a 0x1084301889c822f) (w 0x120c29585270812 0x290c47e87890afe 0x45c44b8bbd152e 0x1a9c19a812b10a6)) (q (w 0x2406c888710d6 0x370459781b48257 0x11ae01b80390abe 0x86c03983bd0361) (w 0x11ac0a9836506d2 0x46c0f3883b0202 0x2f646f88c5b10a6 0x226c004812b03c2))) (q (q (w 0x20d42d4819f0af2 0x8140a9412b83da 0x2e8c44e41ed8202 0x11cc44a862b08e2) (w 0x16f469d84831be6 0x226c35388010fce 0x20ea243c05d00aa 0x45c299885302da)) (q (w 0x19dc44e411781b2 0x45c44b8913180a 0x120c6f9852b112a 0x290c07b86a7149a) (w 0xcd42438009152e 0x45e44d888710d6 0x20ec09081f11051 0x1540f0816f03ba))))) (q (q (q (q (w 0xe42af86c2890f 0x34c0678d5b054e 0xf4c5b084730bea 0x1c42248c8fd0f86) (w 0x19ac24882d505a6 0xcd450280290642 0x28b440a813b0b7a 0x226c43588fd0f86)) (q (w 0x214c0f3883b03c2 0x13c02a84871be2 0xdc1a74491822e 0x346c6f8819103da) (w 0x214a1a7c0ef03c2 0x6040bb85c99bc6 0x28b41a788148c07 0x23f450287c306b2))) (q (q (w 0x45c24880090c06 0x45e435889b0b7a 0xd3e07a80ef0a85 0x16a441a81170255) (w 0x199a08bc89f033e 0x16a4636412b8972 0xc341cf4491822e 0x19de6f288968c07)) (q (w 0x389c40786e90b91 0x1c946b685c88d5b 0xc64192832703c2 0x1b0e2a985248633) (w 0xd4c374c3591c01 0x2b7c10d43198632 0x784117880f89f2 0x37c42e4857918b6)))) (q (q (q (w 0x20d43748354906b 0x1ab409483191b96 0x7844cf8c5b1be2 0xc66004889b0af2) (w 0x46c183883506a9 0x1ba40f08bd91be2 0x16a40cf83191136 0x22520cfc491022e)) (q (w 0xc6644e889719de 0x18cc31686ad8956 0x8742d683dd09d2 0x37c4094835906aa) (w 0x20043bd87e71c02 0x5ec44d85bd100a 0x1ba60aa84870b92 0x3dc67380b319ad))) (q (q (w 0x4d400489c103ba 0x67c37481e113da 0x2ce2d481170922 0x226c6f88db31c01) (w 0x1ba4059800901ea 0x124408b85a9033e 0x45e01c80ce8167 0x19a2059c0b3113d)) (q (w 0x228a0cfc3110986 0x2f2462b40b38166 0x33cc09a80ab1782 0x124642980071272) (w 0x85c345826d182d 0x16a647983b9073a 0x103c2f385f51641 0x21242c88625107a)))))) (q (q (q (q (q (w 0x293429585330346 0x2a5c52386fd1486 0x188431381bd13ba 0x16a20d1c4910166) (w 0x228444e88a50b22 0x2a5c52187831136 0x68c24881bd13ba 0x68c31380b28347)) (q (w 0x25d20d1c0b30c42 0x18940858afb104a 0xa1c4ee886b1782 0x2eac1cd839f0772) (w 0x6f405981a3061e 0x220d1c8970922 0x68e0d184919c66 0x226c450890d1139))) (q (q (w 0x2cc31381a28b53 0x221c6db88528347 0x288c345c10b026a 0x2f2453546e9800e) (w 0x22742ba88528dfb 0xe842878a48904b 0x14ac13b8a4f1546 0x1a2c2a182ed113a)) (q (w 0x1e0c5268887114a 0xdbc4358a971486 0x26ac49c41a38346 0x189c0d1468b90a6) (w 0x188405941a38166 0x19a20d1c1a30f07 0x2441ac3110fe2 0x68e0d188969227)))) (q (q (q (w 0x2aaa491c6211139 0x14ac65947338e66 0x2a645268b6f1076 0x1f6429586f09383) (w 0x205432b852708fe 0x1a2c54382ed00b2 0x6f466d8939026a 0x189c4ee8e330922)) (q (w 0x2cc44e85911382 0x2cc31088a11136 0x2294450866d0346 0x1bc65bf8b408923) (w 0x2974293854f11dd 0x1bc449c813500b2 0x1bc631089dd0af2 0x290c232c4651139))) (q (q (w 0x2a5c310852b06f2 0x226c4508a4d1002 0x68c24886f10fb3 0x124605986270166) (w 0x164444e84251669 0x149429384ab16de 0x22943368a4d0a56 0x68c1b7889b1142)) (q (w 0x3e455846f18922 0x2cc31386f09383 0x1bc43ec81a28de3 0x1246248836f0166) (w 0x119644d84651141 0x124605986270921 0x1242378cbab0011 0x35723d9c1a30f66))))) (q (q (q (q (w 0x1bc41cd84c30dda 0x366c3d947d9861e 0x68c3ec8e2c93db 0x1ece24887b313da) (w 0x1d1c3108d2d1681 0xdbc4f647d9861e 0x12443d980b30fb2 0x68e05986270346)) (q (w 0x124644b8a8d1075 0x12423d9c6250df9 0x60c0bc84919902 0x1f660d180b30012) (w 0x1f640bf81750921 0x68c60d81a30166 0x2cc09a87b28923 0x2cc31386e88fb3))) (q (q (w 0x1f6471681a3032e 0x150a374c8970922 0x8742d447d98c4e 0x38b407a83dd06ae) (w 0x3dc07784e90922 0x2cc31081a30dd2 0x27b63138a228dd3 0x33743128df71445)) (q (w 0x68c1a786271312 0x2cc37486270922 0x284427187d8869f 0x166c1a780b3061e) (w 0x12a470c88448923 0x244c2a1816f05da 0x21ac2cd8155026a 0x37dc41285428953)))) (q (q (q (w 0x293429984a90c4a 0x2cc435836f0af2 0xd3c0d18491112e 0x1482248c0b30c4e) (w 0x24426805d1b36 0x248425e8c331312 0x68c1a7859b0922 0x68e3c180b30c4e)) (q (w 0x21521a7c8fb13b9 0x22248c85d1712 0x7844ee834f17b2 0x2f6447d8008869f) (w 0x4a43d944a983c2 0x2292374c4a91be2 0xe8445088971116 0x15e462d81e11aa2))) (q (q (w 0xda440747838b92 0x4a423581ed06ca 0x40427787830202 0x37c462d85c90dd2) (w 0x2cc2bc834f0952 0x22235c1a303c2 0x1ba62438135187e 0x27b23c1c46b0346)) (q (w 0x30fc6f8812912de 0x11ac3c18df10252 0x21ba235c1a30166 0x37c4187873d12aa) (w 0xe846b1473d8b92 0x9dc2558be70a2a 0x166c412889d0cd2 0x214c0b48a971396)))))))) (q (q (q (q (q (q (q (w 0x19c44388970c42 0x316c0f080b30012 0x68c25485c90af2 0xc4408d8c408f07) (w 0x37c42e4873d0f06 0x68c1a784a910d6 0x1ab4334434f88d6 0x225c2cd88250c4a)) (q (w 0x272c0aa80b30c42 0x1ba44ee886b152e 0xd3e0d1846b069e 0x338c25484870011) (w 0x10745d7446b83c2 0x2427c88ef090f 0xd3c23585c91be2 0x188423244a98346))) (q (q (w 0x96c1aa44658aa6 0x2294517835903da 0x2a5c1bc8a4308ca 0x15e462d88a11002) (w 0x17246f8811b13ba 0x68c1a784a908d6 0x166c562425b8166 0x14942948553084a)) (q (w 0x784033854d097a 0x17242bc8c5b1be2 0xc4408d8b5288cb 0x96c23280090986) (w 0xd3c23585c91be2 0x11ac2e489670346 0x33c20d1c1a3069e 0xd3e44a825b8b22)))) (q (q (q (w 0x11964508897113a 0x11ae41d81f31029 0x68e05986270345 0x15c49c44a99146) (w 0x145b244c387da 0x1ab60fe81dc8a9b 0x309a374c93b1a1d 0x14697473d800a)) (q (w 0xe544fe821a8f07 0x1ece6578a67060a 0xe7a3ecc1851541 0x1074293480f850e) (w 0x4ae341812a904b 0x13cc27584e31589 0x119c25c8a62909b 0xc4465d448b8916))) (q (q (w 0x222e20e852090df 0x2c0a47dc2770715 0x77c489c527097e 0x255609a898914d6) (w 0x30ba412c1851049 0x62c29349ed825e 0x26b457b4a23883a 0x10422cfc59f0012)) (q (w 0x60c4d3488b9116 0x2c824d3cccf061e 0x26b62798739088e 0x311a523c4b708cd) (w 0x304c0044a4995de 0x23c604488f094c7 0x2c12543c18706e5 0x29f45d94a8d8266))))) (q (q (q (q (w 0x2a041cf4a9989d6 0xf6425d84109557 0x2ac608f8a288977 0x10a256fcdbb0715) (w 0x1d444394af7897e 0x2e1a3a8c87f106e 0xffc377411f823e 0x3b60768106906f)) (q (w 0x77a581c4e303b1 0x2cbe0998b058162 0x21d259ac14d11f9 0x1b3c46b4b5394b6) (w 0x10fc2134b558daa 0x226c4f388749703 0x279e0a6885318f6 0x22942fb86d115b9))) (q (q (w 0x20ec44b889d112a 0x235256ec14d113e 0x21725c3c6cf0da2 0x2e8e42b88550f96) (w 0x2eae0a681690a29 0x22725d9c4ab0f95 0x350442c4bbd881e 0x2262404c8091056)) (q (w 0x78c429482b9be2 0x1d320f1c83b1052 0x103c0a6815f0756 0x2e241c18a5697b3) (w 0x28e43bd87f30bd6 0x8f46a5880511fa 0x103c0a685f70da2 0x30065c4889c91fb)))) (q (q (q (w 0x2e22602c08912c1 0x27c43b9840f154a 0x305e0998c28954b 0x53411e8db91a4d) (w 0x309e313886a9837 0x30be1ea83d70ac5 0xe1c2f68ae30a25 0x1dcc484840f04ee)) (q (w 0x1602571c14d13e2 0x53423f80891072 0x29be2558a6e9073 0x53444a8daf1131) (w 0x1dd63ba8b88987f 0x1cae0a682270e55 0x53423f89651595 0x2a5c4e58c0092cb))) (q (q (w 0x31060a6823d1803 0x23f644f88fd1139 0x306a620cc411129 0x306e41d83ab02be) (w 0x15f2623c16910a5 0x17dc552847d0f12 0x225444f889d1132 0x25c45c44aa5829a)) (q (w 0x1b4444f497194ae 0x7ac0888bd298db 0x27be4f7885e9903 0x240a5aacb5511b1) (w 0x273460d4903829a 0x33ec295889709e6 0x311e6238c409837 0x227a646cdd71185)))))) (q (q (q (q (q (w 0x2a9444e8ae31bde 0x188c44a88970fc6 0x306c3d6852b0c52 0x31040fc8b82954b) (w 0x138c44b87ad188e 0x2e0e285859b158a 0x226444f86a91135 0x311e0a687ad047a)) (q (w 0x8f446a8b1b1189 0x22542958621188e 0x30bc2b3852b1706 0x23165528c1b09aa) (w 0x1ac43358a6f0cc5 0x103c11e8ae30fe6 0x19a419380ea94df 0x55425588151aa2))) (q (q (w 0x31043e581e103ea 0x1eb444c823d124e 0xe840a6889d1052 0x21ac44c889d14de) (w 0x166c44a87ad0c4e 0x225426a856711fa 0x306c46284fb154a 0x227a075c8970a56)) (q (w 0x14ac31081f59636 0x3ac44a8899047a 0x2c9c58a40eb9836 0x23160a68009152e) (w 0x217a47ec5f71481 0x293458d883103d6 0x103c53d41eb829a 0x3ae07588a4924f)))) (q (q (q (w 0x234c2cd8bb31589 0x1f2c1d6884494df 0x2a5c4e5814d047a 0x1af2552c14d047a) (w 0x227a52fc64f14be 0xcfc43a49cf939e 0x2302593c14d16a6 0x20143e5895d0afe)) (q (w 0x1f2c44e4b83829a 0x229c6c0883c9767 0x172444c4c1b9152 0x30ac07886689883) (w 0x32762ae8898988f 0x16725ddc3d51775 0x26f2659c89508fa 0x32ee1c482ed1a02))) (q (q (w 0x2262661c6d9113d 0x9dc1c6471b8e36 0x1df438686f31aca 0x5341be8d3d0a2a) (w 0x12ac3118cd6999f 0x14ac4eb8895154a 0x13545dd850b0246 0x3104075837d17ca)) (q (w 0x22644eb823d149a 0x53429580eb17ca 0x3274552c621112e 0x311c53c4c9d81d6) (w 0x1f2c2f684ab0b1e 0x227413b8895081e 0x2a5c521852b06fa 0x2052623c14d047a))))) (q (q (q (q (w 0x4d457781d50186 0x15f4623889d1c3e 0x2014526895d03c2 0x23bc313886b0e2e) (w 0x534295823d13ae 0x30c6f88a4c8187 0x158411e852b11de 0x32740a6855d13ae)) (q (w 0x188444b8aa501d6 0x7560fa88948187 0x8f40fac52b1132 0x30e0758be50186) (w 0x9dc3798cbb10d5 0x57c5c4874d0efa 0x22a446088411a72 0x333a3a6c14d09e6))) (q (q (w 0x2504620820f01ae 0x189c43583550e8a 0xc5435185d3054e 0x138c2608a5f077e) (w 0x198c17683250956 0x14ac311859b137a 0x312427b84fb06fa 0x112c22280eb0cfa)) (q (w 0x13cc26a8565089a 0x2b8c56f46a38186 0x9dc3ca87890de6 0x225423e889e8e8b) (w 0x534661857d0efb 0x1d163a2889c8afb 0xeb42898dd31835 0x18c42cd86630956)))) (q (q (q (w 0x1e243b9874510d6 0xe843a686a30afa 0x13cc33e84d51892 0x53429580eb0186) (w 0x1a8e0af8aea875b 0x3ac2af83ad112d 0x1a8a1d6c0c309ee 0x15f43c4883b029a)) (q (w 0xe8433e8c690c42 0x19f426a8c49112e 0x13cc29580eb075a 0x30c27b855f0186) (w 0x2ecc44a40c381d6 0x273445240eb936e 0xdbe1b787ca875b 0x21a2351c4ab0c4e))) (q (q (w 0x3ac3a2c7c7061e 0x214c69f8a9681d7 0x53444a889d1076 0x166c3518ac48e9b) (w 0x14ac44488910c46 0x7643a646a3875a 0x2a5c4e5851502aa 0x189c2558745136e)) (q (w 0x188c2cd8ac5109a 0x14ac26a85870d46 0x5341d685670186 0x227c3fa889c8d47) (w 0x1fd60a683ad114a 0x234c43286f51489 0x25c237ac8b11096 0x227441d885302b2))))))) (q (q (q (q (q (q (w 0x1bd637a8895113e 0x103c1b989cb1575 0x225444e874d152e 0x14ac4db87f50742) (w 0x2cf2425c14d075a 0x25066228a49026a 0x241468a671a19 0x342c1cd8dc300b6)) (q (w 0x25044ee86f50742 0x18c4435884b061e 0x161c29580c3110e 0x300237ac5670d46) (w 0x1d340a6837302aa 0xeb44db87f50742 0xc3c4a081e28e9b 0x161c37a88950e9a))) (q (q (w 0x1a8c44385670c62 0x2c0237ac52b0186 0x103c2fb85bd0902 0x227c44e889b102a) (w 0x80c45288951146 0x1d360a683ad0a56 0x56441e87cb1089 0x2e8c54b89cb0a2a)) (q (w 0x1d12425c14d1262 0x55446249719c52 0x21344da81d903ba 0x1d3456284c1078e) (w 0x12ac4b8884b0c6a 0x159c37a859b158a 0x30c3518887075a 0x1fdc41346a38a56)))) (q (q (q (w 0x13d435146f5829a 0x19ac34046a38ace 0x2a5c33c87cb1486 0x13ac3514679881e) (w 0x30c44346818ace 0x1d362c385668d47 0x227c44d8b531c01 0x5341d683c71146)) (q (w 0x7746bb80088fef 0x13d43fb81351c56 0x150a413c567188a 0x199c3a384e31b86) (w 0xc3c3a288690be2 0x188441384f50fee 0x18a427586a30c5a 0x225c3a685670d02))) (q (q (w 0x19e60a686788d03 0x30123a6cb8716a9 0x227c40a840f0902 0x1fde0a68d55113a) (w 0x2042413c9a70011 0x21d2408c81b044e 0x354c63d889b0e56 0x159c27986809097)) (q (w 0x213605480608d03 0x324241cc40f1071 0x2d345eb48698616 0x10c041816a918b) (w 0x1dcc22f85131712 0x11fc2c087891386 0x2034041c14d081e 0x24c461f416b90ba))))) (q (q (q (q (w 0xe74434839a901b 0x7243ba881c90d3 0x20523bac14d12ca 0x20e644a889d1072) (w 0x23824b2c14d181d 0x1cc1464971926e 0x4dc39749cd80ce 0x16c6e64a45847e)) (q (w 0x2242524cd0b172a 0x189c075888906de 0x14ac1d68ac50956 0x188c2cd89190186) (w 0x76c6228bfe81d7 0x226441c81fb1aea 0x1eb4313852b10d6 0x1a8c340817109e6))) (q (q (w 0x35d438d436f81d6 0x4cc573839f1852 0x76c1b981d9076a 0x5c44fd836f03c2) (w 0x3ac35184f30c4e 0x293444c436f8d02 0x14ac0a689dd0f5a 0x189c1b780eb09e6)) (q (w 0x226427d8df09113 0x3ac279888914bf 0x138c55a40eb86de 0x22260b889fa86df) (w 0x249a075c0eb112d 0x2922552c7791472 0x2ad652287c70dda 0x227a406cc5b1019)))) (q (q (q (w 0x229444e86798cf2 0x2b7e44a8abb875a 0x18c42958ae3936e 0x20e444c4aeb81d6) (w 0x9944fc886b18b6 0x1d1c10d89411aae 0xed40d6859f16ba 0x16cc2da81ab0762)) (q (w 0x2bac1878a451492 0x33ec31883ad0a56 0x30c34080eb110e 0x2bae23e88ce9283) (w 0x18c44a08ab515c5 0x1a04061852b110e 0x280452b494181d6 0x231c46088c3124e))) (q (q (w 0x21360b8884c9403 0x23120b5c77502d5 0x22723bacb4d1b9a 0x15fc3c489f119e2) (w 0x137413681e11132 0x1eb40048179073a 0x1f72462c14d0b1e 0x2baa3eec8c502ea)) (q (w 0x5342318461081e 0x14ac3ee8894918b 0x113427d8b9709e6 0x5ac44c47dd96d2) (w 0x69c0678c5b18ca 0x1eb40cc852b02aa 0x2174493885e82d7 0x1c344f88dad10ca)))))) (q (q (q (q (q (w 0x22642bf87950f12 0x22540b584dd03c2 0x42c099801b10d6 0x291458a84e9136e) (w 0x11343ee800507de 0x2e5c27d8b690a12 0x18c42c788870f5a 0x3ac340894109e6)) (q (w 0x6e0a6852b0186 0x21fc4678c81105d 0x1f7664688c682d7 0x179c3ee8df10afd) (w 0x28e43c4889d081e 0x5c428a87790ee6 0xe6c0a687ad02aa 0x12ac33084fb112a))) (q (q (w 0x13cc2c788870036 0x30c07586811282 0x5ac248401b8a56 0x316c41c416b9712) (w 0x2dec11a83508923 0x205c3fd4515861e 0x53462280091aea 0x33c459d88d28ef3)) (q (w 0xe7c333826d0cd6 0x5342bf878913e2 0x1fc1ee88c48ff7 0xe3c09c806109d2) (w 0xe843fd8313126e 0x5342bf87891386 0x12ac5de8c088273 0x163c3bc8df10272)))) (q (q (q (w 0x13ec44a8a01029a 0x6ac1d087ad1702 0x14544db81ad035e 0x6c1da83b10436) (w 0x1a04279858f110e 0x250429580c301d6 0x76c24841398c62 0x198458a85091ab6)) (q (w 0xc44a88e11402 0xed40d6886b0272 0x6c1d081ab035e 0x30c295858f110e) (w 0x250427987ad01d6 0x292200dc6310d02 0x337c6024139948a 0x23044618819081e))) (q (q (w 0x9b43fb4491829a 0x5c41b981fb073a 0x4446d6437390d6 0x534440885f1062) (w 0x1fde0f588988ef3 0x13ec52489b7112a 0x29244db889506e6 0x25a40b543738f5a)) (q (w 0x5c444c8df10afe 0x5ae0a6889502aa 0x1fc248872d0579 0xe746aa81df04da) (w 0x5340f081fb0266 0x22540b584dd0fee 0x1452289b710d6 0x13cc3d6852b06e6))))) (q (q (q (q (w 0x5ae27d8407089a 0x1c9c4cc86b11149 0x19ac2dc821d057e 0x86c3318d550b9e) (w 0x1fc27284e31aea 0x1eb40ed81d912e2 0x22721b9c86b080e 0x2664452877914ae)) (q (w 0x15fc3ca878b0e1a 0x21ac1b988991be2 0x225427d87ad136e 0xdbc5084373829a) (w 0x8dc2dc436f861e 0xdcc1f7821b0b9e 0x6ac1da81ad06de 0x221c203816b0742))) (q (q (w 0x18c400d89190ac6 0x30c295894109e6 0x6e44b80eb0d02 0x22546b589311575) (w 0x221c29587750dd2 0x1a04075801b0b36 0x164c467416b8186 0x92435986b111a2)) (q (w 0x86c4cc87cb07e6 0x2a5c37a8a6f17ee 0x6b437687c7078e 0x14ac1d083b1076a) (w 0x246456284ab0e9a 0x2b7a1b9c14d0b36 0x35ac295816b13ba 0x3ac00d888706e6)))) (q (q (q (w 0x2ae20b5c6810186 0x222440682050142 0xebe0b883ae86e7 0x24c444c8df11705) (w 0x12460b88c0287e7 0x1ba41b9889507e6 0xf1c3fa43738b36 0xe840d581ad0de2)) (q (w 0x1d3429583730eea 0x2b1425588870982 0x1114061868101d6 0x24640b58563089a) (w 0x6c31a801b0b36 0x22920b5c89701d6 0xa1c004437398da 0x1376279816a87e7))) (q (q (w 0x222c9c2871099 0x164c0d686f1988a 0x19e22c9c4910eea 0x230233cc93106e6) (w 0x2c6c46341eb83d6 0x13ec0f5867911ae 0x2e042c9893106e6 0x24642b18895089a)) (q (w 0x30c44384dd0b36 0x1a04075801b02d6 0x3ac00d86350a56 0x6ac1f9839e82d7) (w 0x18d41878caf1492 0x221c0b5859b10de 0x6c061868101d6 0x3ae316801b912e))))))))) (q (q (q (q (q (q (q (q (w 0x1a020b5c6210035 0x17c434841eb99f6 0xdce1cd839f0762 0x16aa26ec8890a15) (w 0x16f4113826d173a 0x226c45188751096 0x275440087e7113e 0x135426e89b710d6)) (q (w 0x158c225843f029a 0x30bc351868109aa 0x7ac0b5801b0c52 0x6ac685416b81d6) (w 0x13543a283730be2 0xc3c00d86290d02 0x134426d8d5c86e7 0x3ac1b9816a89a3))) (q (q (w 0x2c6c44c40eb8d46 0x22544db852b113e 0x6c0f5862d0c42 0x37a450788c682d7) (w 0x342c0d5874683d7 0x5ac340836f0be2 0x6e351801b01d6 0x2272075c14d1001)) (q (w 0x6a0b5c83b1b62 0x1bfc0ec436f97ca 0x272c5c481551686 0x14ac3e584ab152e) (w 0x48c5dc4373829a 0x188c1b781f489b7 0x13760a68a4c83eb 0x158e0918c5703b9)))) (q (q (q (w 0x1f2c1b984ab14b6 0x22621b9c89d0a56 0xdca2c9c9d709ba 0x225c62081e113ae) (w 0x7d444a801b0b26 0x21d429586a306de 0x144c26d850a83eb 0x1e244e18773138e)) (q (w 0x534207847d1512 0x189c26a8d43113e 0x26dc49883c703c2 0x7d444e8899112e) (w 0x1a8c295836f1776 0x1204044846c83eb 0xdce44f88151aaa 0x165c30387230f75))) (q (q (w 0x23943e485ab1516 0x1e443c4878f05a6 0x89c44f85bd1512 0x1594435842f0c42) (w 0x194429584d50c5a 0x22542ef801b0d4e 0x11b644c88a31136 0x268426dc96f03b1)) (q (w 0x7cc41488150246 0x11b40f08c4103e2 0x1a8c41d88751132 0x7c61b781f50c52) (w 0x22644eb852b09b9 0x7ce00d81f10aba 0x78454a84f91be1 0xee444c855f03e6))))) (q (q (q (q (w 0x6c0f8855d0d46 0x24c4248877483e7 0x7c41dc81f3136e 0x27620f8c6a30036) (w 0x1b2c0ef41f3829a 0x97c5d041f583b2 0x206456a885888db 0x22cc42088c11186)) (q (w 0x1fc0b588968b27 0x165e6ff82cf02d7 0x2e8c2cb816b13f9 0x11b462085931986) (w 0x99469b416b912a 0x11b40b580d70032 0x138c10d81f5041e 0xe3c222844d09f6))) (q (q (w 0x31246258565076e 0x1d5c20386630956 0x189c318859b150a 0x13cc33e86a30a56) (w 0x8420b5c01b03e2 0x29740ec8009013e 0x198c62584e303be 0x1a8c33e8c5509aa)) (q (w 0x342203c01b03e2 0x34dc6ab82651936 0x2ffa068c5b10436 0x312c27181df14ba) (w 0xecc10880d10cc6 0x165e33e8c49076e 0x330c4058839112d 0x21ac06888990b63)))) (q (q (q (w 0x312c58140d18c6a 0x18d42cb80d10cc6 0x5ac2958b91080e 0x19f462483b70766) (w 0x13542b2844d088a 0x6c0f884f30d46 0x174c60c8d3681a3 0x16c42c944078436)) (q (w 0x9942cbc89501ae 0x21ac2e78d371aae 0x101c68c8635041e 0xedc222844d01a2) (w 0x31242b286b90766 0x19f4351852b09aa 0x5ac00d81f109e6 0x7d2068c1f109f6))) (q (q (w 0x166c27d8c4b19da 0x24c431884f309aa 0x19f435180d1136e 0x7c2068c01b03e2) (w 0x1e4444f416b89e6 0x22546aa88991016 0x74404f8b4a83eb 0x101e06b89850132)) (q (w 0x14ac2dd826903ea 0x18a2d8c44d088a 0x20ec41488150e02 0x2c44c857d0f2a) (w 0xe7c0aa81830012 0x18e1088c450492 0x21d444d874114a1 0xbb444c857d0f2a)))))) (q (q (q (q (q (w 0x101c1d089b700c6 0x16c469b835904ca 0x14ac310846d0be2 0x1134222862d10d6) (w 0xedc10d84fb0aca 0x18a426a8c490766 0x34463186a302d6 0x18e0f8801b0cfa)) (q (w 0x7d62dd801903e9 0x225c41d8db510a5 0x319444c857d0f2a 0x7d469b826501ae) (w 0x3104107862108da 0x113410d84fb00c6 0x15941d983b7088a 0x21ac0b584d51892))) (q (q (w 0x1a8c295862d136e 0x7c406886290cfa 0x15845b440638036 0x18e00d81f100c6) (w 0x63c68789b314cd 0x342c02d8009051a 0x21bc3e386ed172a 0x342a068c62718aa)) (q (w 0x165a02dcb9500b6 0x97c1328369041e 0xedc650821b16ba 0x21ac02d86b70766) (w 0x2914413800913ba 0xc3c00d852b0c62 0x13442b2844d088a 0x18c351836f01a2)))) (q (q (q (w 0x1bb402d800882d7 0x166c31a87c7195e 0x1a8c068830f02d6 0x16cc53540d180c6) (w 0x130408d886f0b3e 0x34400280071c3e 0x299a068c06306de 0x32bc687828d11de)) (q (w 0xee45248d0b00b6 0x1a8c18780d10ac2 0x86a068c0630036 0x142c6e58cf706d2) (w 0x1344187836f1776 0x1a8c068801b1a9a 0x218c42f411b80c6 0x31946aa871510b6))) (q (q (w 0x7401080cd18b6 0x2774435872f1aae 0x6a409b8d0f04da 0x342c0aa8171034e) (w 0x18b409c8b951492 0x188408d855d0772 0x18c06886a31a9a 0x86a00ec14d0036)) (q (w 0x16c1d983b70a2a 0x35742608a450012 0x2dec56640d18cfa 0x3574068859b1a9a) (w 0x1a8c33e871d061e 0x6e00d8063003a 0x72a00ec14d038d 0x5342c14063829a))))) (q (q (q (q (w 0x46e0a6857e81a3 0x71209cc14d0391 0x5340e6416b829a 0x69e0a6892a831f) (w 0x144a0d4c14d0a2d 0x5342c041c5829a 0x7260a68518838f 0x11820e5c14d08bd)) (q (w 0x53422e41cd829a 0x7d60a6846283e3 0x15a21b7c14d13d1 0x5345174407829a) (w 0x11760a688f4889b 0x240219fc14d067d 0x53438b445f829a 0x118e0a68a9688c3))) (q (q (w 0x1b32236c14d1009 0x53455144d1829a 0x14560a689748a27 0x254a28bc14d0ca5) (w 0x5344824519829a 0x15f60a687c08ad3 0x24322bfc14d1619 0x5345b74581829a)) (q (w 0x165e0a68a0c8b07 0x2582014c14d0051 0x5343ff459f829a 0x16ce0a68d248b63) (w 0xf3a2f8c14d10cd 0x5346b043cf829a 0x194e0a68d3a8c0f 0x35ea33cc14d0f51)))) (q (q (q (w 0x5346be4681829a 0x1ade0a68a4e8d47 0x20fa365c14d1535 0x5346c946cd829a) (w 0x1bfe0a68c508deb 0x36aa380c14d1321 0x5345f34717829a 0x1cb60a68dd08e47)) (q (w 0x1c52241c14d0905 0x5347004715829a 0x1aa60a686a88e8b 0x274a3a6c14d1235) (w 0x5346354773829a 0x1de60a68a048eeb 0x16a20d1c14d0345 0x53418c45a9829a))) (q (q (w 0x2ce0a680b28633 0xf4a3c5c14d1be5 0x5346db43d3829a 0x1e560a68dac8f1f) (w 0x11b20a6c14d0951 0x7f441d44a99b7e 0x1f062078a208f53 0x20ec44383ab070d)) (q (w 0x6ca3e3c8a5113a 0x9dc2cf47f580ce 0xdac56747f7881e 0x32bc1aa8b65059e) (w 0x1fee00281370472 0x386a3ffc0970399 0x14bc0e348018c2a 0x3094167480588ea))))))) (q (q (q (q (q (q (w 0x295a405c2870316 0x55c09c480d8a56 0x20660be8ba8902f 0x214413c92900c5) (w 0x1c0c3c480d0905f 0x20fe3ca847d1063 0x210626480e30b11 0x29aa426c9c5038d)) (q (w 0x29723f8c0050fe2 0x7ec0ec48638306 0x1d4477486782e2 0x46608c800890df) (w 0x35a440c5090365 0x3240dd48c58a12 0x231e38684608193 0x60c5f848d3831e))) (q (q (w 0x23962238a1a91af 0x1d40d9814b01ad 0xc9c0a4810691eb 0x1440dc81b709b2) (w 0x5e4003839d0736 0x240613b8512864f 0x6f46a982d711c5 0x24160fe8c7291c7)) (q (w 0x150a486c1870a4d 0x343c65847998f32 0x91e11e82469237 0x8bc1238c91073d) (w 0x8e40048d0d061a 0x8f4443893113ba 0x91c07b83e8848f 0x277449882390012)))) (q (q (q (w 0x24a63e8865a848f 0xe7a495c7890b22 0x2062077c30d01de 0x120440a49419922) (w 0x1e863d08aac92a7 0x16224b0c62d13b9 0x10ec01680e30996 0x31c32d86570c82)) (q (w 0x28643e1816b018a 0x1d8c4e1870d0df6 0xb60f486c90ed6 0x1ccc03081af00f9) (w 0x103c44b818b0a4e 0xbc01681cb0812 0x2054043848103d2 0x214c16882c505be))) (q (q (w 0x18cc44a8041042a 0x221c1438627113e 0x226c2c88931047a 0x1e4a016c9dd0c62) (w 0x16444b802f89c6 0x2274143802d059e 0x24094882912c2 0xd44176810b1a1a)) (q (w 0x8f44438b5d1142 0x27741178355026e 0x2ba44a8407d9262 0x1dcc0e5883b0ec6) (w 0x12040f4807d081e 0x15404d8733102a 0x164401682cf00fe 0x258444e86311136))))) (q (q (q (q (w 0x18cc3138895113e 0x4a40048829050e 0xd54176810b026e 0x2d744508d0d06a2) (w 0x214c11e8887045e 0x227a016c93113ba 0x56403ec62715b6 0x1ccc452883b0742)) (q (w 0x24c442988f31752 0x8f444382870006 0x1f44ee40c593ba 0x1f468c88a480fb) (w 0x1f611e88870742 0x205404384810ee5 0xb3c31382dd113e 0x1f41cc834d19fa))) (q (q (w 0x1540bc883b03c6 0x24c442980c502aa 0x277411e8887050e 0x164017407d8216) (w 0xd3461182cf018b 0x20641cf88f30e66 0x4a403e88970316 0xa1c001802d1262)) (q (w 0x31e4ee823d110e 0x8f44438d190731 0x27740638c9881c7 0x5ae5528ae0818f) (w 0x7220d7c4ab14d1 0x103c0d7865b1626 0x225c316889d0b22 0x226c22981550316)))) (q (q (q (w 0x31c1a982ed1876 0x277411e88871142 0xb341aa42c59262 0x1ccc67e82ab00c2) (w 0x24c414383530006 0x277411e8887005a 0x102453d8c94859b 0x22943eb8a39059a)) (q (w 0x23cc316889d0b22 0x226c11e8887005a 0x228449889dd1876 0xb340d7865a859b) (w 0xb14316889d0b22 0xbb461d889b08a6 0x277445080c706a6 0x4a403e40c79262))) (q (q (w 0xc3c1cf818b112e 0x221c4ee82871262 0xc3c1a98c99047a 0x277411e8887018e) (w 0x1b7a016c02d1262 0x277411e88870472 0x2632063c02d1262 0x24c411e88871a1a)) (q (w 0x31c1aa402d805a 0x2032016c931005a 0xb44c040c78742 0x91c1ab402d9aa6) (w 0x16f464a41af9262 0xd644ee86c90d3a 0x24a43f04239805a 0x228c44e82390b22)))))) (q (q (q (q (q (w 0x25041b582398c5a 0xbb43c18b150956 0x24318889b1142 0x6bc1878305061a) (w 0x221c4ee8931005a 0xf743d04247847a 0x12ac01588a30cb6 0x2504214826506d6)) (q (w 0x227c31982ed02fa 0x18b444e85910c4e 0x24318889b048e 0xb41828347061a) (w 0x6bc18788a113ba 0x99611e88871262 0x2524162c66d1149 0x16f44fe8a1d071e))) (q (q (w 0xd644518a3306f6 0x1644313889f05da 0x18c444d862d113a 0x27740168143060a) (w 0x24c40d7830f1142 0x2292166c23d110e 0x120464487871972 0x2ea440a8155010e)) (q (w 0xb4415382a905ba 0xdac3fd821b1922 0x99444b840f059a 0x189c4c0889d113e) (w 0x354c42982470c5a 0xb4182830f13ba 0x24c40d7830d0012 0x33a2123c23d110e)))) (q (q (q (w 0x270c50c87c3186e 0x12041ee81cd0ec6 0x20546548dc3010e 0xb4415382dd073a) (w 0x1fec44f821b1922 0x189c4c0889d06d6 0x354c429862d059a 0x18c444d88a105da)) (q (w 0xc141a3830d0012 0x24c401681af061e 0x91c11e888713ba 0x227c49581a6848f) (w 0x18b43138899113a 0x50c41489dd09e6 0x12ac11c81a7805a 0x91c0508b15102a))) (q (q (w 0x2445086311136 0x6bc176830f061a 0x24c44ee823d110e 0x151c2a483c4835f) (w 0x1bf42938a0b0e66 0x1b2431881a31132 0xc498823d110e 0x2b402c8055000e)) (q (w 0x299c45181af13ba 0x69a11cc02d0286 0x5ac44b85290956 0x227c44e889b0b22) (w 0x20ec313862d0c62 0x214c1cf8ba905da 0x2054056889500b2 0x23cc45288a10136))))) (q (q (q (q (w 0xa1c3a3823906d6 0x154498802d13ba 0x2b611e8887035e 0x1ccc1a38c23059d) (w 0x62c4a088f3073e 0x2b44fe80031262 0x27740d78287028e 0x51e11e8887005a)) (q (w 0x1c00187470df9 0x6bc14389310c62 0x2774319823d110e 0xc3c37e416b828e) (w 0x24c431880070006 0x18cc11e8887035e 0x2b6a0d3c14713ba 0x38c1cc88a50742))) (q (q (w 0x5540bc883b034e 0x227c0a3889702d6 0x27f46a986271302 0x6bc143802d015a) (w 0x32644ee823d110e 0x30441cf40ad93ba 0xd2411e888701de 0x38e0168931015a)) (q (w 0x62c4fe807d112d 0x24143839f01c6 0x8f44438b73026e 0x2b41a4834b0286) (w 0x354c4c0802d1262 0xb64ee862d113a 0x14c444c85350f51 0x28ac3b081ca80fb)))) (q (q (q (w 0x20546aa8b2d0902 0x1dd2056c89f112a 0x1b2423f81c7138a 0x7f417f8a1a81c7) (w 0x240ec805900ae 0xb411e88871362 0x1f42998de08287 0x1f920a3c02d047a)) (q (w 0x2e541a982a10656 0x5ae187872f0e8e 0x14720d3c23d110e 0xd520d7c4710c56) (w 0x18cc4db82399236 0x2254099817f007e 0x8f444389b1048f 0x2b443bb4265805a))) (q (q (w 0x18c431683191136 0x13a431384ab113e 0x1b2427988a316a6 0x114c100818702aa) (w 0x221c4d8813304ca 0xb364db802d047a 0x8e6099817f0471 0xb401f89b1059a)) (q (w 0x271a166c23d110e 0x32542408aad0f46 0x22842c884f31146 0x226c1ee8203102a) (w 0xb34316889d07de 0xfc4d88239136e 0x221c0168187112e 0x295217fc265047a)))))))) (q (q (q (q (q (q (w 0x13cc33188a316a6 0x272c47483190956 0x12044e387630eca 0x5543648627113e) (w 0x20541008187112e 0xf7413284530406 0x26dc316859b113a 0xb341f7803f0472)) (q (w 0xb411e88871362 0x341c1e3423985fe 0x1ce42c5880084cb 0x21ac20780ad0b0e) (w 0x23cc4528d2300b2 0xd540d386fd046a 0x328c67280b5026a 0xfc686868b08a6))) (q (q (w 0x8e449c8203037a 0x8f44438265112e 0x50c44e40ad805a 0x1bf411a88f3015a) (w 0x4d40d3835519b6 0x114c6518ce5016a 0x6f401f8d0d0d16 0x99411c89390406)) (q (w 0x2b6016823d110e 0x16405685870a4d 0x24e42298ce5016a 0x6f46518d0d0d16) (w 0x99411c8203007e 0x2b611e8887005a 0xe7a0a1ca090059 0xb413282390596)))) (q (q (q (w 0x2b411e8887136e 0xb4132823903be 0x50a0d3c23d110e 0x8e40d38143901e) (w 0x2b44db802d04ca 0x315a0d3c23d110e 0x8e40ef89bb0c62 0x8f4443802d04ca)) (q (w 0x912166c0ad136e 0x9166108c23042a 0x1d043e48c310681 0x16f434b87ed0fd2) (w 0x91433e88a316a6 0x178444d86630cd6 0x2c8c44f8d430c62 0x305c143862719a6))) (q (q (w 0xb34085813303a6 0x8e410081fd0d92 0x221c1328203102a 0x26dc43a802d047a) (w 0xb360d382ed015a 0x2e417fc4e303bd 0x2b40d382cd01f2 0x221c01682650472)) (q (w 0x2d4c22e40ad847a 0x221c13281e11146 0x18c444d8123047a 0x26dc313889f08fa) (w 0x4d46a180ad1132 0x1f444b41a7805a 0x78427185850a4a 0x334c1d080ad1132))))) (q (q (q (q (w 0x73c09a89b70266 0x8f4443802d04ca 0x9140fd81ad102a 0x22740d38ced114a) (w 0x189c2f0862d113e 0x73c0998cd31646 0x305c143826503a6 0x4d44db823d110e)) (q (w 0x2e3c493407d805a 0x350c44f85911512 0x18b4313889b113a 0xb413281e10c62) (w 0x14c44db823d110e 0x32620d3c0ad1132 0x78444b85310786 0x8f4443802d04ca))) (q (q (w 0x38a0e7c0ad1132 0x28dc294852b0812 0x29407c8815039e 0x1fc05c81d11372) (w 0x2b444c826503c2 0xb411e8887136e 0x61c0d38896839f 0xb445081cf03be)) (q (w 0x229403e823d110e 0x2274642889e834f 0x9940f0862d0c4e 0x226411e8887005a) (w 0x5540c38897015a 0x124444a81df1076 0xc4c49b86330172 0xb44db89b5034e)))) (q (q (q (w 0x69e03e823d110e 0x1f443e284fb1145 0x6b40e382110f12 0x14a429384ab0a56) (w 0xbb40f086c907da 0x16402b88a1114a 0x328c2298ce50212 0x77c64d881508fe)) (q (w 0x1f41aa8cb10d16 0xfc686830f04ca 0xb40de823d110e 0x73e0568899034e) (w 0x1bf429886291071 0x326c22981cf112e 0x32c40ef868b19ca 0x3434187886b06aa))) (q (q (w 0x1b2445281a71946 0x9940f0803f037a 0x226411e8887005a 0x5320d3c07d015a) (w 0x218c479823509f6 0x339464d84530212 0xd5465881df0d16 0x1b246518d0d061e)) (q (w 0xb4132803f037a 0x2b444c823d110e 0x2ef201fc1a700fa 0x102429488970c5a) (w 0x2e44db89b901f2 0xfc016807d03be 0x51c62f84648213 0x289452188970c5a)))))) (q (q (q (w 0x38c0e5852b0ec6 0x11fc318889b0212 0x29418980f9102a 0x26ec03f80b91372) (w 0x226413281e103be 0x1f401f89b7015a 0x1f6016823d110e 0x103c488847d1929)) (q (w 0x2b444c80b983c2 0x9940aa803f136e 0x61c44b81711076 0x8f4443802d00fa) (w 0x91c01f89b71932 0xb4132807d1362 0x350a01fc23d110e 0x1f6016803f19b6))) (q (w 0x1b2404181470735 0x2b444c81e1037a 0x26dc585889d00fa 0x20540cc803f19b6) (w 0x8f4443826503f6 0x83805a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(12,70427603630808318149271692),(13,133605495619790),(14,10551816850933027127318),(18,6899911046515666509959),(19,109413756493959),(20,544999334170386494),(22,1294399),(23,986399381619138699),(31,1466431),(45,1094478076094898315),(49,10551816850933027094542),(50,13651113095330943262770),(61,109412078534791),(62,639039),(65,86321998291007),(86,1843263),(89,74962256289190918019350625),(91,927837191354318991),(92,3549820329674036969551917597564954),(97,1094496220117319739),(98,986391132865945739),(99,14020520895449146466411),(100,544756790596415182150296567953),(104,1585337444088807456),(115,544757696257681158551681302668),(116,8117414157133615882380),(117,28186771518),(118,954879131560116373),(119,842273747041968275),(126,15089576277628300705802),(127,990912328102273181),(139,62871558931738411075223692),(140,716156463526002822),(141,1585337444088905760),(143,1013397337601589383),(149,139104530112690),(156,10551816850933027127310),(161,6899884020518647685183),(166,9150620989088540393569),(181,1094477526070411414),(198,837756402579759239),(199,10551816850382935736334),(200,981886983952629915),(201,1695790),(207,1094498968963309715),(208,1058466323049701515),(209,74961887142613322904313953),(212,1558296054712582170),(215,8154397743114857177230),(226,1558296054712647754),(227,12987084341976316379168),(228,1558295504352788506),(229,1504246261309063182),(230,1504246261309030414),(234,1080977166776893502),(241,86871888822305),(245,138554573062273),(246,55616380669045303061651592),(248,1504246261309063238),(249,4722780864068645797914),(250,1504245711217672206),(265,222104838832168),(272,31131758528153741401669642),(273,13208413748962376736809),(278,30829600828698431366184966),(286,516155),(288,1914089222441615402),(290,5111635216467800335646038409986182),(295,891425031574052344718489616454),(301,109412029908202684592807978),(306,102815075917887),(318,17531121683048928624328710),(334,128452353101016640017219596),(335,98967926169768),(338,130304208887976),(343,76171182140358783877128334),(354,138546586230899),(373,1121529913046352057),(383,116009148301454),(385,34456525915544701768908806),(387,828762948898070675),(396,12766200861180406939674),(403,990895284665163915),(404,134702188298408),(406,16443343048),(408,38689574240771459292577806),(411,136355549880497),(415,4722645736836559159318),(423,109415387251655096578826282),(431,128658296430691),(433,114852565058373787260248124),(439,4722645723640808783886),(440,770202957790757003),(441,594254744909323559267631226918),(443,136351858475160),(444,3449203),(451,11585037196439035723823),(452,1414163272303001626),(453,1414163272302936090),(454,1414162721943142426),(459,950362337122140307),(470,16913465473),(471,842260552029945991),(484,85768416796697),(485,10551947470165694996494),(487,10551803352778528759833),(489,38690090848697359413002288),(500,115460466196614),(501,842274846687953050),(502,986391685037899935),(505,842269349062525062),(510,9150593983438795243670),(515,1585329197751205905),(517,27506161805062804009533446),(520,8634067138824709456076),(523,1892464),(532,8634062630277010899082),(550,563016481592819768),(556,15101305051),(558,36574175471427284195803168),(559,576527280542040120),(560,28992077886),(561,27918336062),(562,109416715953217789131284522),(563,123709286916303),(564,115462613680263),(565,85771571437601),(566,28723642430),(577,2596455474971368998528150711812128),(579,8080597252170094690443),(581,1094498418536603798),(583,1035929630799093894),(584,842269348257308807),(586,132506252378321),(587,123709286916241),(590,1139540462124204220),(596,38688983814330319892619278),(602,4206317070399232958482),(605,8966171583096624423118),(609,66195625441946408410366091),(616,28455206974),(621,56523185741242314091405345),(622,576514084791894048),(623,1103480874954039442),(638,1121528813467697312),(639,1085491220019675289),(640,16711778457),(644,1810641),(648,111829881506892948152139803),(649,576493191252230170),(650,4722645723640808816662),(651,7708172398800220013494626989596701),(652,37782916796570231252451357),(653,120410617782426),(669,69520134534379144305860742),(673,8486326530506415587462),(677,139103053766856),(678,8929061901822569136263),(682,76473524289237686672859340),(683,8301994203254759858316),(685,1121520016233332893),(687,139103053611165),(689,8486448143088577929369),(691,1135030266232520860),(692,576514083986587680),(694,4612208489316584243260),(695,12987052816778924777545),(696,2596388617443280787467614304813078),(697,316940156034318402448647249937),(698,4929078673845887638372512424124447),(699,38688541092472550863355921),(702,38689020838445948128845853),(703,4612194984016132833342),(704,38689869460746876463071270),(705,4722888963654916128830),(708,3099395317538511470598),(713,39881586512057760564886543915408810046),(715,36574175493945280184918033),(718,1925232),(719,198094285300995605387404460046),(724,73148646198809848877400102),(728,4722929496601989447742),(729,4612231017210392854588),(731,16443342985),(739,1892430),(740,86871888371745),(748,131957033582760),(752,1859759),(753,1010267275345448851108805279782),(759,130305953980587),(760,576493741612089370),(768,599232499111769452597506089134),(769,842273747041992851),(770,63140926257732844179407098236942032968),(771,37783101309046415067316241),(775,139104597278893),(779,16175153379),(780,824246703410520199),(782,1080994218401956011),(809,544988886594994208),(812,129207717552282),(815,134704335896755),(827,119857237205085),(828,4464548965584470523936),(829,3874072990348069928984),(831,1094495116310208651),(832,4612194984015730008106),(834,1139544311555596466),(839,9298280542513306992820),(840,9298276039463032750258),(849,63145347830456800377835441619514777626),(852,316950433453541336762848763966),(854,1013397337870090382),(859,4722848401019082522671),(865,1139531116342124698),(867,17833685210871661313736710),(869,4612194984014522073136),(870,8458366497383761163934009743867930),(877,213856219643910),(878,37783101309053563100954672),(880,218254266155014),(881,213308745809960),(882,222652312666118),(883,224851335921670),(884,76171477315281164759916679),(885,1135043461982617789),(886,136355885326525),(887,123709890977992),(888,842261101919944838),(889,3547451),(890,316950431165883833704062992415),(891,842274847292006575),(892,9335151511563211866284),(894,73148498570856949995421830),(895,4722645732437975711782),(896,4722830383871055749134),(897,3383583),(899,2547999),(901,3514655),(902,3547423),(903,3318049),(904,2103172047373022330904),(905,218256548134952),(906,153519073715405641344901922830),(907,62266099888730167451058198),(908,3187043),(909,123155504037921),(910,9335174031210079281335),(913,576493741612023834),(914,720663361889640587),(917,38689426536200734379425806),(918,4722884429816101527578),(919,1094477526070509718),(921,6936818045462168944774),(922,17531416866987303042629638),(924,1843404),(925,2434173912501107104681488659439663),(926,1089990970483851399),(927,8633913996085943459883),(928,3547447),(929,828762947488833683),(930,4722911480553876734008),(931,1094477526070542490),(932,123709823721632),(933,139104060407869),(934,38689795660246588066226193),(935,13208332681418425950255),(936,6369256027706776000641441565368346),(937,218258695880776),(938,16980476117),(939,139104530219221),(940,3318109),(941,1824026575072108616),(942,224306009833544),(943,1837511533753065478),(947,3481935),(948,3514703),(951,1139547611231781052),(954,12322861933837510909966),(956,576527279736733752),(957,3514715),(958,131955220553809),(960,29017651170518961222123548),(961,133055537864839),(965,4722875442959154135072),(966,716158662817693830),(967,38688983814345163366719510),(968,34155991763780352463994912),(969,986403780672577675),(970,86441110967258649668608022),(971,1139544860908806301),(972,8486326530506415587471),(973,222109000056931),(975,1013397337668722827),(978,3481959),(980,123705863954460),(982,16913268865),(983,85770296074299),(985,5030500627199878451084464760144007),(991,37480832969660159670714408),(992,267427390608980068933149515790),(994,13651153631026661179442),(995,94909975052706117683920943),(996,3481969),(997,38689574245281106435366974),(998,1139513522210095274),(999,133605361270938),(1001,2353044269853599608671035514503206),(1002,287236849716500806075570077743),(1004,986402128519151755),(1006,9298240005718076661856),(1007,36573880323514957748928556),(1009,1892398),(1011,3449191),(1015,1053937981860438171),(1016,8486430116046624178323),(1018,66496823744058005491163275),(1019,2170443156859309931684232843091982),(1020,8486321992267675230262),(1022,716158662750707862),(1023,12322785372643577421855),(1025,9298001285247925452954),(1026,106390194929469433955590176),(1027,264948488215860274008162443278),(1028,1008893188151312417),(1029,542274261241364605049249054859),(1032,8486322008206566809616),(1033,8855274904080005603375),(1035,86440483764441098257408014),(1036,8080516178031825715357),(1042,990912328303370379),(1043,153519073715405641344901890062),(1045,123155906756641),(1047,153519073715405641344901890065),(1048,1292603468309725216),(1050,8966153571994233585811),(1051,123709890978001),(1055,2596428233035658300674796530425878),(1056,28110587807869520008265734),(1061,69520835506141548071215146),(1062,12359895043470191624224),(1075,842260552030011537),(1076,8965964399368870363290),(1078,842260551761551505),(1079,86321931624589),(1080,788217356233130129),(1085,8486511180284925698087),(1088,7711459685072970612876),(1092,102815008792729),(1093,8634067138824709456011),(1118,8634062628074900676755),(1119,8486511142352177471567),(1122,8154253602084701175944),(1123,19261292606),(1124,747786514375139103323181146126),(1129,4722645723090717425678),(1131,1058448728715944075),(1133,95667176218673),(1134,13577312604388663763017),(1135,101716906614956),(1136,8633918497494601515146),(1137,11142342353119804121105),(1138,8929282592500579123370),(1139,770203507882049675),(1141,102261762416683),(1142,1117015867118985368),(1143,1671321),(1144,37783101309046414865981457),(1145,9334894775043940892811),(1146,4462645157823652441288706662539409),(1147,1693419988130340967),(1148,316941969459941297696354287638),(1149,11585037196439035699226),(1150,896306371543924372040243961903),(1151,9335169527061702738093),(1152,4722848400468722704410),(1153,4722803382616404246560),(1154,1013412731167154326),(1155,1139539913039519898),(1156,3383611),(1157,3099395317540793450536),(1158,990912328102273183),(1159,569508639874179046496250413171),(1161,8117553796759409516678),(1162,133605428519114),(1163,14228791499),(1164,133605831188693),(1166,116562259992721),(1167,4237642543515028428393852329292736487647207468),(1168,133605830647955),(1169,1974378),(1170,91277699689437103546294314),(1171,109412398870107956041179215),(1174,824250002012627091),(1175,10603716663),(1177,12322934001327489499150),(1178,11142315338119512449038),(1179,1094477525801844870),(1180,100615985512590),(1181,76171477315281164759933111),(1182,14020088512500382261301),(1183,716152614832693382),(1185,1013412731167121555),(1186,986376289995858059),(1187,837771247731761298),(1188,9335151508261589835914),(1189,121504357154906),(1190,16711950540),(1191,1013430323420307610),(1192,103914385932346),(1193,79172421165135),(1194,69521352181635190122340486),(1195,87971601793177),(1196,87971601784974),(1197,123705729695897),(1198,3514721),(1199,1013430326641533073),(1201,3449143),(1202,2170445636063934506370168323784718),(1203,120407060603014),(1205,3416379),(1206,95206265957890271956172831),(1209,87421711769751),(1211,1139534414675706009),(1212,139103322218696),(1213,1139544861244612796),(1214,1139531116141191322),(1215,3481903),(1216,639022),(1217,14094508182),(1219,986375739971616902),(1220,120407194820742),(1221,3383607),(1223,788217906391654539),(1225,3547439),(1226,1040432131183337622),(1227,1139531116342493384),(1228,3416445),(1229,932347937941610635),(1230,213310893555784),(1231,788217906391629963),(1232,87421443252359),(1233,38689205305880086275399702),(1234,842261101920067731),(1235,8965959893569145757830),(1236,986391133402873998),(1237,87420973473870),(1238,1139543761732993233),(1239,1135030266030686301),(1240,102815008776326),(1241,56524108186543937176166553),(1242,842269348257251467),(1243,12215238719),(1245,932341340804694166),(1246,1139547611231699122),(1247,120407261962387),(1248,116010826260627),(1251,12322906976431257542726),(1252,1139543211977187537),(1253,3416411),(1254,8633859946850014077069),(1255,16644964481),(1256,9335065927774847107184),(1259,16644833409),(1261,990912328639307915),(1263,13208413754460270542886),(1264,8633787858466026315806),(1265,8929278060856559296542),(1266,66196252509633430609363084),(1267,569514684466311517818929283094),(1269,8929174493463661822102),(1270,8486488675486767669382),(1271,8855491084563197567006),(1273,9335146978823103701131),(1274,1013430876397363357),(1275,1053958323832209555),(1276,6494024117452704669832),(1277,87421711761561),(1278,833262149740863630),(1279,1139543211641364653),(1281,120410684883144),(1283,716157012677836934),(1284,10671546506),(1288,1094498968359362743),(1289,1918659564040838266886),(1290,32340684347767820887670790),(1291,9298275992726473170974),(1292,3416435),(1293,1090000867967975594),(1295,91277847263391892178780174),(1297,990912328303599755),(1299,123709085573273),(1300,932333094467453063),(1301,13577366650333239574576),(1302,111225640025575111036100625),(1304,788210208870621318),(1305,136355885498548),(1306,8264789916147932979215),(1308,3481963),(1309,32644945066126123295170586),(1310,139104060407989),(1311,9335169527061367455956),(1312,109411771653779054783848495),(1313,3416427),(1315,1013430326843285711),(1317,35063092006408789468790858),(1320,93698170950976262201860146),(1321,788223404620783751),(1324,1139544861982859464),(1325,136349642858551),(1327,136904231338017),(1328,1080963428250878096),(1329,7674777890846512652426),(1330,932356183070220359),(1331,136351858401432),(1332,8486448143090188738710),(1333,1035943376841785478),(1334,945869731268804746),(1336,7505387856700126030729720984199195),(1337,14094229639),(1338,950373884477653134),(1339,116562125750471),(1340,121510129402006),(1341,13356005721448725102666),(1342,133606435201243),(1343,134702725243050),(1344,986391134476787871),(1345,38689205310399632243949594),(1346,134156727500975),(1347,986391685037818015),(1348,12987016787981905813536),(1349,13577312604388730871887),(1350,87971601719431),(1351,61057026490673648194666635),(1352,8966176068551893532811),(1353,12987052816778052313120),(1356,9335169523212338553032),(1358,55616491349509745386070151),(1359,15200693646216236204092),(1360,932332544376094859),(1363,15975159621249294188566),(1364,8486331036855090659496),(1365,8080516175283382116506),(1366,13208413754460270772294),(1367,824256049930616982),(1368,932333094467477639),(1369,1139547611231781084),(1371,94904624852840169098043423),(1374,9187577558973266985127),(1375,12765561280205473407007),(1376,74961665912330613857763511),(1377,8264857502583775559738),(1378,9298276039463033012434),(1379,76473487157030168680571050),(1380,9334894762398953218202),(1381,86441110967250403264249873),(1385,133605831123122),(1386,279806791001833873330267201553),(1387,9335151511563212128460),(1388,846779546229530781),(1390,76171182126839191989092411),(1394,123708816728209),(1395,1053937981860438159),(1398,981886983818403975),(1399,824246703410528401),(1400,127006948868234),(1401,8486331036855090684078),(1402,120960976576539),(1403,8634062628074497925258),(1404,990912328102027403),(1405,4722722293080878473238),(1406,856689267197407851383156326406),(1407,1008923428546789520),(1410,932332544376094855),(1411,123705729687694),(1412,932345738918355079),(1413,1058448728716075162),(1415,111225787599529900205940815),(1416,9335174027361318961352),(1418,14094033031),(1419,114852565094406983399596124),(1420,103915929870504),(1421,508960090381475902),(1422,179771359182854),(1423,132503232192657),(1424,1139547061408858332),(1425,8929066404873044705419),(1426,15089792453708613804042),(1427,74960116115567355374223382),(1428,1801502528748806162),(1429,1135043461848514770),(1430,113259361722383),(1431,113810125045895),(1432,115462009725063),(1433,62871706699349633019265160),(1434,27717009470),(1435,1630361895557636173),(1436,198465338834984),(1439,986391133470056598),(1440,76473192009122789901680778),(1442,73146911988722182323912850),(1443,8929066404872709161106),(1444,91277847339953085911261201),(1446,846779546028187787),(1447,1058449279075721355),(1448,10268893322),(1449,136351656902713),(1451,1085491220020101280),(1452,132506252443808),(1453,120960977158219),(1454,1094477526137757862),(1455,121510733349021),(1456,13577348635934797389872),(1457,1139544862318362829),(1458,8929061901822569136274),(1459,8929264565456209174663),(1460,2040012),(1461,8486430113845990285446),(1462,8929070911221921120426),(1464,842273746773524627),(1465,102816619479187),(1466,134706416558269),(1467,1139540462862180509),(1468,1139539913106366621),(1469,136901614297260),(1470,139100905865373),(1471,842273747645841542),(1474,8892393620597372199057),(1476,12765628834750780792858),(1477,130306826453197),(1478,139104933011675),(1480,9003105611335123452051),(1481,986403230916870298),(1482,1094478076094898330),(1484,76473745663681218024734920),(1485,1094495116645810315),(1487,73450729886136926427553966),(1490,932325396946477190),(1491,15089954596491553226758),(1492,6899906535768945041562),(1493,12765561280206010277919),(1494,1139531114798727325),(1495,986399382491603098),(1496,13651153627726985224245),(1498,1094501716937072787),(1499,14020088512500852293692),(1501,1008927827197239452),(1502,128648968003659),(1503,14832722120),(1504,73450729886136376067539078),(1505,945869183727558791),(1506,4169450606599229530144),(1507,13355924648406880313355),(1508,133055538421906),(1509,1139531665762771132),(1510,127007485812883),(1511,9335169527061703000269),(1512,626472622208523650349258932396),(1513,279803768724178316658479456278),(1514,111225898316026437949849648),(1516,309517351981630540618521722909),(1517,139104932995309),(1518,139104597410001),(1519,1139547610023592096),(1520,139104396091617),(1521,2974031),(1522,16980386013),(1524,136904298864847),(1525,9335151511563211866289),(1526,100616522227758),(1527,1121523863249158325),(1528,1058448728715903115),(1529,1842004685268148230),(1530,1824007878944710662),(1531,123709890822301),(1532,102816485294234),(1533,7490215850328657715346),(1534,15906644171),(1537,96217939001479),(1539,74962293209714411527602344),(1541,1139547610761617589),(1542,94905289007702009469853725),(1545,936862535503716487),(1546,1139531116342476954),(1550,15975159617400802197518),(1551,8265082710607321956496),(1552,1135011021960085660),(1555,1974318),(1557,8966135548799832473746),(1558,114852675792886373519163437),(1561,133605831172274),(1562,8966135553747634798738),(1564,73146875099735434166681735),(1566,1008908032162365584),(1568,123155906789409),(1569,117111881121927),(1570,102815075917971),(1572,76473561110659443088392348),(1574,936862535235256395),(1575,1878064824006098994),(1577,11437499272096421175334),(1578,1974499),(1579,1035943376841785487),(1580,828762947891486858),(1581,123155906691105),(1582,11585118260682304167978),(1584,1139531665762648237),(1586,927828394320977935),(1587,111225898279992691517685777),(1588,2039904),(1591,1139547611298930908),(1592,134156727894235),(1594,1121530463204548777),(1595,13208386729564038815782),(1596,13577731441903123890273),(1597,113260301246479),(1598,788217906391597191),(1599,788217906391621767),(1601,119853948723275),(1603,846779545692659851),(1605,6826106047575243325584),(1607,7464506133608252709602844006023184),(1609,96217938935951),(1611,9298276030114432434290),(1612,1433706),(1613,87420973490319),(1615,788217356300238994),(1616,1099011915244781735),(1618,833266547049046158),(1619,87971601817747),(1621,8966153560996902494342),(1622,132505379938449),(1623,100617260753031),(1625,129206441484369),(1626,13355929156955920621615),(1627,9298140884736309698590),(1628,139104060145757),(1630,321263112565330333312722423503567937839244),(1631,9335151509361906786461),(1632,133605360787591),(1633,16107184225),(1634,8302021236950171861131),(1635,9298212923639857995875),(1636,626471413208890032881357258924),(1637,101167352037529),(1638,15101141145),(1640,1433678),(1642,7600878300365559554063),(1644,981886983952621703),(1645,100617260621887),(1648,114852565094406981922807837),(1649,986388934446801043),(1650,101167351849095),(1651,824246703410618515),(1653,13356577678601401155626),(1654,1139547611231699095),(1656,13355924648408021327914),(1657,824254949747802251),(1658,103366643605651),(1660,200662080110598),(1661,15101304989),(1662,842273747646120104),(1663,9150404784419448447030),(1665,13872496542763753201720),(1666,6715403041492127555638),(1668,101167352037511),(1669,1094478076094898346),(1670,102816686727315),(1672,111225787599529898527817745),(1673,1139514622124392616),(1674,824256600089084042),(1675,5132063722038993922395282962063532),(1677,101167351988383),(1678,309519165923766788373264859153),(1679,626472622208523650349258932401),(1680,120410617364555),(1681,8523238036351483216022),(1684,1139513522210095258),(1685,38688983890914605919617038),(1689,8486430115490425069607),(1690,287236849716500806075570118703),(1691,1139547611231748280),(1698,133605360877718),(1699,133606300934298),(1700,11437526291494759424041),(1703,8265069139324829949967),(1705,10603716655),(1706,131951059410991),(1708,109412398870107956040917039),(1709,594274089419844137426158207116),(1711,124806113878154),(1713,6936696433977169379421),(1715,1837537373954220104),(1716,1842038771873669164),(1720,788217906391629969),(1721,1914089222441812010),(1722,87421711687819),(1724,1751932692720738310),(1727,1751930493697449994),(1729,8855148809893817745441),(1730,123709823328401),(1731,1139547611231649980),(1732,14314948153214964662301),(1734,891425031574052344718489354278),(1735,596758433233548811791408177292),(1736,8633778846318163615771),(1738,1823983689688825871),(1739,1085491220019667089),(1740,1089998668676251814),(1743,103916131229862),(1744,86441553765684210439553055),(1745,1135026959374860320),(1746,1135011022027235484),(1747,6899906535768945041547),(1748,66497856833793073716871316),(1760,76472675437228434505547921),(1761,981871590655615111),(1764,55617266144289887205113992),(1767,62870046285209169762017416),(1770,8634098644228005576842),(1772,8855491110951476633678),(1773,1139540462795194525),(1775,5111711970866114490478215791067284),(1776,103912170799132),(1779,108203104088588605979025455),(1781,594281947880267333963476230187),(1786,1094475325906272314),(1788,8965959893569615552647),(1789,66800715464475091397607563),(1790,1117015866649149592),(1793,716158662213771398),(1795,111225787635561995961163824),(1796,1139534415481405600),(1797,6752224489640446550161),(1798,8117553791813956362419),(1799,554644894892524012874945003542),(1801,65893320078456071998587026),(1802,11585118260681968443421),(1803,15975362285431414972430),(1809,4543774787472882811956385713053832),(1810,79171347030041),(1815,69519986919886462005698694),(1817,8486344547653704114310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc05288071029 0x227403e80ad1132 0x225c041883b1616 0xfc66d89b71556) (w 0x20e11e8887005a 0x221c041814303bd 0xfc66d89b7047a 0x2e44db4083805a)) (q (w 0x55403e803f19b6 0x225c0b8883b04ca 0x221c0168083030e 0x32640568899047a) (w 0xb401f8cdb136e 0x5a40ac8de0805b 0x1f604381ca807f 0x20e15382ab01ad))) (q (q (w 0x1822043c59111a1 0x13cc1d640a599f2 0xafc43540ad8f5a 0x1dac38681388173) (w 0x426661889881c7 0x2274450873b10e9 0x344c35e41439136 0x4220a3c0ad1816)) (q (w 0x273a0d3c4f30c4a 0x51a0d3c1a70c4a 0x4e442941cf8ba6 0x2dec0a141d198b6) (w 0x5a43d488528287 0xe1c6c841d382be 0x13cc4e74239916e 0x9963bd8b88848f)))) (q (q (q (w 0x2254232815f0f6a 0x2da406185611076 0x225c4eb81a7015a 0x30e44e82770a56) (w 0x292166c1a71129 0x251a052c27b04e6 0xc8c07c821b06d6 0x275c05689bd0cc6)) (q (w 0x1a4c35283590286 0x1884311863713ae 0x424313886b18aa 0x31d40a34143910e) (w 0xa9c0a1414793ae 0xd0627b89d684f7 0x1aec30786450285 0x50e08480ad0a96))) (q (q (w 0x50c5b480c316c5 0x188c44d89d7015a 0x424313886b0c42 0x2bcc43a4143910e) (w 0x34d43ea864f05da 0x1a841ed88a10c22 0x19ac343867d0d3e 0x275c05688870286)) (q (w 0x188444e86231136 0xd04084862710d6 0x2541ef85888287 0xaec15f85af04f2) (w 0x1ec425689930fce 0x103c2f38a4b0f6e 0x28521a5c5910d92 0x2412487150016))))) (q (q (q (q (w 0x86c4298c4118f6 0xee40aa81870312 0x288c36088e1054e 0x69c1a588970a96) (w 0x2274311889b059a 0x1b24313886b0c42 0x2b40848611085e 0x89c17d82f105a2)) (q (w 0x189c43586231136 0x116c2f3434b8212 0x1e9451c82bf0b5e 0x195c3ed87d71326) (w 0x2bcc43a82270696 0x1b24313886b059a 0x2274311889b0b22 0xd2e16881090c42))) (q (q (w 0x225c2a58e0d0d81 0x28e42f38409081e 0xd2c17686570fae 0x228430885910c9e) (w 0x19f434f86a107b6 0x2b433586890d0e 0x188c44d82cd13ae 0xd040848621113a)) (q (w 0x191c0a343418286 0x193a0a3c1090c96 0x73e08489d7039e 0x50c1a0814717b6) (w 0x50e08489d7015a 0xf6c2a780c3110d 0x1a7c20186bb039e 0x188c44d89d70c9e)))) (q (q (q (w 0x424313886b0c42 0x2b40a185f50eaa 0x51c13d86bc8187 0x51e084864b015a) (w 0x1b2411382f90fa5 0x73c3008874839f 0xb44435888704ee 0x73e44d88a10b22)) (q (w 0x1f6c4c98b2d0579 0x1b241768b1f0cae 0x9ee1688109034e 0x225c25584f7132d) (w 0x17b467886550812 0xaec3938a431432 0x9ec5798875044e 0x1b24313886b059a))) (q (q (w 0x1a84344866b05a2 0x51c33e88a10b22 0x2b40a185f50186 0x2274311889b13ae) (w 0x2da213dc1090c42 0x195c17887bf085e 0x22842c886370d4e 0x21d443582711136)) (q (w 0x9b4563821b0492 0x19f435081cf04f6 0x189c310889d0cd6 0x51c34481090c46) (w 0x275c0a185f50186 0x2cb415f42bb815a 0xb9c15d87db1326 0x21d456382270436)))))) (q (q (q (q (q (w 0x1b24435889b034e 0x19f435081cf05a2 0x19ac05689d70d12 0x30c0a185f5028e) (w 0x188c3138621113a 0x73e13d826d0212 0x1e5213dc1a71659 0x42c09a885318b6)) (q (w 0x9ec15f821d06aa 0x195c3ed89930e1a 0x73c57982ed163e 0x19f435088a10b22) (w 0xb440a3866b0d12 0x21ac0a185f50186 0x1884313889b113a 0x275c05686c90c46))) (q (q (w 0x32b2061c2cd0212 0x4244eb814389da 0x1b240e841478186 0x243447d8886839f) (w 0x1f6c38686f3039e 0xe8433585910caa 0x1aec44e84ab02aa 0x18842908b93093a)) (q (w 0x22842528447183e 0x4240d38aff1732 0x17b20e8c9d7015a 0x103c13b81cb17c6) (w 0x221c310889d0b22 0x73a15dc2cd0212 0xbc40aa88751a36 0x9c43df82ed073e)))) (q (q (q (w 0x17b42f3865704da 0x1d8c3868a431432 0x164420781cb0ed6 0x1a841248621113a) (w 0x1aec10d82110cd6 0xaec1d983b70772 0x74444b84fb0d82 0x111c45086231136)) (q (w 0x2bfc2528b99085e 0x69c05686a7028e 0xb34084863713ae 0x30c1ff850908e6) (w 0x51c0a1827a828f 0x309c061810913ae 0x42627580c38212 0x18dc24d89d10159))) (q (q (w 0x51e08480c30b16 0x73e14d82970715 0x2f3a0e8c7390185 0x2b40e8827b8ab2) (w 0x74606184f30186 0x27d41c5896d10a5 0x221c1df81d304ee 0x16340f081a7112a)) (q (w 0x1a6c45141d38742 0x29444c587e10577 0x1b2405686bb0cd6 0x30c279887516a6) (w 0x14402f8450859b 0x7240aa88e1073e 0xb3417686690956 0x166c1ed85bb0ef6))))) (q (q (q (q (w 0x2d740d38895081e 0x21ac0e9825d04ce 0x176c10a81090c4e 0x227451e84030b42) (w 0x1b04061814709e6 0xaea028c0ad03a2 0x2d745a980510fd6 0x19ac51e889d03a6)) (q (w 0x8542dd86c10d76 0x21ac2ed825d04ce 0x100c0a385a10c4e 0x2b406181d109e6) (w 0xe440d283be80a3 0x14444b8c331a8e 0x1b0451e81470b1a 0x176c10a859b015a))) (q (q (w 0x30c0e884f30b42 0x14606184f50806 0x144084c6231135 0x69627a80c280a3) (w 0x5544708371073d 0x12ac44b831903a6 0x4443348c3310a6 0x29441a182ed0216)) (q (w 0x1c9c39489cb12c6 0x2d4c43a8227057e 0x2cb444d8c55113a 0x69441482e7034e) (w 0x28f436082a70436 0x1b24313886b015a 0x144311864f05a2 0x30c0e884f3028e)))) (q (q (q (w 0x9dc4138852834b 0xd54443810b026a 0x16340f081a5173e 0x95c1688623113a) (w 0xb9c0d38b2d04be 0x30c36082a70436 0x193c05681d1147a 0x51c028862710d6)) (q (w 0x30c0568be10d92 0x30c0568be50c42 0x2b624b858c80a3 0x14412341478406) (w 0x18a444e40518186 0x696316886a8187 0x10420d3c01b1141 0x38c0e541d18c42))) (q (q (w 0x74e3098b7681c7 0x2562123c8c9110d 0xaee55880090156 0xb3632b837901d5) (w 0x71a1a0c6251129 0x1f24268434b8a56 0xe1e29a86cc86e3 0x63a1d6cc4f08c5)) (q (w 0x7942bb43bf812e 0x90612084d08787 0x35a1e3c40f0ee9 0x2fba217c0750932) (w 0x864174443b8656 0x28e426842e9842e 0x1b4459a8a9e88cb 0x8044bb44a58bee))))))) (q (q (q (q (q (q (w 0x147607c831689db 0x16166c2850512f1 0x6a22d7c47d01a1 0x1a2437c45db8a66) (w 0x103c12046018432 0xe6c3f783988483 0xed41d8821a8c8f 0x1a2620781c88d0f)) (q (w 0xafc1608deb1025 0x1a6e556889a8d17 0x11400682731425 0x1c2c28a81390716) (w 0x8f4231896b08da 0x1b265f28b20808b 0x11de23d84770eb9 0x16c223dc15f0bb5))) (q (q (w 0x13c454c45b18cda 0x1b362a385268bb7 0x1b7e2908bfb0a49 0x118a37dc02d0b65) (w 0x286438ac051005a 0x11942f647278cae 0x235c1458b4488cb 0x1ca655384608bdb)) (q (w 0x2cca39dc2f90a25 0x27dc2144755887a 0x23ba3b0c0070312 0x7f43a4476587aa) (w 0x1dce1dc8dda8ed7 0x2b623bac1750361 0xa2c64347778772 0x117623e845c8f0f)))) (q (q (q (w 0x7d2064c0cb0191 0x2f1442c40cb812e 0xdbc4f788550f43 0x28c401686d118b6) (w 0x7c03f810b09e6 0x227c31685bb026a 0x1a3c12e83550ba6 0xd241868633114a)) (q (w 0x1a3a12ec30f060a 0x1b46182830f0bb2 0x97431886270692 0xb362c882cc84bb) (w 0x18fa3d1cae51299 0x1ea642f886513de 0x1eb62ac83b718c1 0x23923d8c03f112d))) (q (q (w 0x4dc5bf47d1887a 0x141e28381e28fa7 0x14428a87d59882 0x23cc0aa8179005a) (w 0x1441b747d7842a 0x316c24a8bde8fb7 0xb3440d47e583c2 0x1f6c042881d1042)) (q (w 0xb402882e70fca 0x184424c864e8fcb 0x10140a285b70076 0x1f94435403b84d6) (w 0x135c335803b05c2 0x1f5c10d85d30d4a 0x42c182830f05da 0xd243e98003069a))))) (q (q (q (q (w 0xee310862310a6 0x83c00c8c6506dd 0xb443580510216 0x214c1da81291882) (w 0x174c10d807109e6 0x2da432586490c4a 0xec34787d30c4e 0x661828349061e)) (q (w 0x192c00c86150561 0x86c1418b6900e2 0xc3c01d868f0ba6 0x663e983050692) (w 0xee45d8065116d 0x56442480651089 0x56445a403b8076 0x145450c803b1086))) (q (q (w 0xee01680510e2a 0x11b200cc1350031 0x1f4a032c051005a 0x2dd45114071818a) (w 0x86c13186a516d2 0x1ccc038880b054e 0xc182830f0316 0x164a038c3490fa6)) (q (w 0xb402880c58f16 0xb7c34783b9112a 0x227c153821b04c6 0xc141a48019061e) (w 0x1f4c14382cf026a 0xec42a42e1869a 0x1a9433580c50077 0xb4028826305be)))) (q (q (q (w 0xec0ea8592818b 0x2fac360866b0a56 0x86c36882a905ba 0xb41708b4d018a) (w 0xc141768631059e 0xd2409a834d0216 0x1c43e98287113e 0x240a01dc019061e)) (q (w 0x20cc42b847d0a66 0xee41b7885510b2 0x974028802d0e66 0x42c01d807f00aa) (w 0x227c09a87d30006 0x18b441580710032 0x4a443584f3026a 0xb3c13186d08077))) (q (q (w 0xc3c347825d0c62 0x641a68349060a 0x78a038c7d3050e 0x113c30e40c58252) (w 0x5e436081b7073a 0x1f4c2838b4f0aba 0x7560f081350032 0x2fdc0db806f16d1)) (q (w 0x1754283825d82f2 0x97406242e183c2 0x1a3c17086d10b9a 0x1f4c182830f03aa) (w 0xd240f08019026a 0x314094882a818b 0x158419340c5826a 0xa2c50d41d596d2)))))) (q (q (q (q (q (w 0x312434f8d990c6a 0xf642a7843f0896 0x18346cc863484bb 0x97435f86c10d3e) (w 0x22e212ecb6909ca 0xb8642f88cf12ca 0x216446089651165 0x2162170c2e10f22)) (q (w 0xb8404b885f0f22 0x75412e42e19aa6 0xacc3e9834d061e 0x383a0eac0190076) (w 0x9760f58d5309ba 0x22a2193c2830561 0x42c295825d09ba 0x31401d81351aa6))) (q (q (w 0x9760ea801903d6 0x6dc0a484d9020d 0x526182830d0372 0xec15985cf0c69) (w 0xc141a4868f0032 0x31e21a6c30f03aa 0x746ec87090f92 0x215445788b11152)) (q (w 0xabc6aa44d79aa6 0xb841688327041e 0x62c02789af09ae 0x4a41ce815500aa) (w 0x1a3c14185bb0216 0x5e40368148855f 0x9741a6821b055e 0x643e98305061e)))) (q (q (q (w 0x31401d8349026a 0x1e8442f406d83aa 0x286c2fa88950a2a 0xa2c1ce815500ba) (w 0x1a3c0f585bb00da 0x42c182830f03aa 0x4d46a983490fa6 0x13cc06280190076)) (q (w 0x369c017856680db 0x286c31a85cf11e6 0x2da4279843f0896 0x2da2017cb750d4a) (w 0x107c50d41499446 0x211c4d188b883ab 0x20fc44c425d9186 0x268c45342af80a2))) (q (q (w 0x974157883d1152 0x42c620885300a2 0xe3c01781491aa6 0xec159806d0722) (w 0xd243e98019026a 0x2f4c44a425d861e 0xb8657d88ae855f 0xaba193c05115f5)) (q (w 0x22c445388a90a62 0x14442982e1064e 0x18d43e884a2855f 0x78462d806701ae) (w 0x173c1348263055e 0xee45d4868f0baa 0x42c182814904ba 0x1b41c78391005e))))) (q (q (q (q (w 0x6409a803b0566 0x13cc18783490fa6 0xee65b8858805f 0x310462d81790fe9) (w 0x98c066406d83c2 0x5e45d4806704d2 0x5260f08c4118b6 0x9760f080cd18b5)) (q (w 0xabe0c58179135d 0xb403f836f10a5 0x316c04e814885c3 0xc14187868f09e6) (w 0xbc09a87d30692 0x1f520a4c0c5071e 0x31409a81490772 0x216c4f18726818b))) (q (q (w 0x111c24e414990c2 0xf5420c84e508e2 0xd363e9802f16d2 0x1394030844908e1) (w 0xe3c1c88b690832 0xb843e9802f069a 0x4d402880c50216 0xdbc3e187a885c3)) (q (w 0x2746aa834d966a 0x3143e9810b00fe 0xd2434785bb00a2 0x4d4016886b060a) (w 0x1c4017862b061e 0x388a1b7c01905c2 0x4a42798b69091a 0x208c647881e887f)))) (q (q (q (w 0x35541a687a9010a 0x9a459a87c3087e 0x1f4c08586d104c6 0x1a3c2dd8051018a) (w 0xb443583050692 0xbc315830f026a 0xdbc00c82e100e2 0xf2a00cc02f0c5e)) (q (w 0x80c577402f918e 0x31624081cc80e3 0x234a131c25907d5 0xd52134c1bd125e) (w 0x846fc40198032 0x3bc1508cf485c3 0x4e41c387048543 0x214c41d8897114a))) (q (q (w 0x33d4004434980a2 0xa846af8a10869b 0x3be00380ef01e6 0x24842f085b51781) (w 0x14077835702d6 0x18ac44a40ef861e 0x16d4150c59b01e7 0x1ba21b7c30f06ae)) (q (w 0xcbc10d83b70d42 0xd5c1a982590cca 0x15846e14387861e 0x1a4447789b30d82) (w 0xa9425e86a106f6 0x9640b583871a16 0x19941978a1106ae 0x2f0212cc30f06a6)))))))) (q (q (q (q (q (q (q (w 0x33441b782590b8e 0x214c2b88a34854b 0x11cc48e8467055e 0x154273834908e2) (w 0x4dc004818b00ba 0x2b4c49d836d03c6 0x21ac2cd8aa91422 0x2254319862b0c5e)) (q (w 0x42c0778051005a 0x200c0aa82150742 0x8641db830f076a 0x328412142af826a) (w 0x85c1998d9f150a 0xdbe09a82a48693 0x18d423884671131 0x1ad405989f30be6))) (q (q (w 0x2844332871d09ce 0x1541e2812b0542 0xabc028817900ba 0xe4c18783490682) (w 0x4ae0778009054a 0x2024429882f1029 0x11c448e84671aaa 0x2b4c094810b09ce)) (q (w 0x166c43586351422 0x15c02f8a91050e 0x4ac3a3826d0012 0xd0415280ef005a) (w 0x4dc2e3830f06de 0x4dc1a640ef854a 0x16e15280ef00b6 0x227444d82cd1141)))) (q (q (q (w 0x30f467240ef80a2 0x6600c83508257 0xa9611982a186d6 0x3102157c9ad1c11) (w 0x79440a42cd8d86 0x198a1a4c83b10a6 0xf642aa434d8cfa 0xc1e1b2830686df)) (q (w 0x1e521c3c0051c65 0x153c5e743c587a2 0xfae2a2882487a3 0x27b20b6c16d1c15) (w 0xf34492443f800a 0x119e11e88168897 0x68a24ec6d90b5d 0x1429d41a38dae))) (q (q (w 0x135e4ed888a8947 0x2f6226cc003134d 0xb42d444e78a6a 0x14ce0028e2e8a0f) (w 0x1fda29dc23d0f1d 0x1440a6423d847a 0xf4e36a83d2829b 0x23d2261c1830985)) (q (w 0x1c2f64555840a 0x3be01680ee8acf 0x1aa22b8c02d0e2d 0x14459345938db2) (w 0xdce01683728b53 0x7722bac02d0ae9 0x29c238820309ca 0x1a4c0d144e58926))))) (q (q (q (q (w 0x16be36a87448347 0x1caa283c0510a0d 0x1b3c2d845b5879a 0x16de36c878a8b63) (w 0x1fc22e6c4f30bb5 0x1442b8412f825e 0x173e028884a8ae3 0x15d22d4c02d0b51)) (q (w 0x5cc3fe457580a2 0x13a40c08af08ba7 0x60625e8b9b1a8a 0x149a2eac3a91859) (w 0x176e2a386c917fa 0xaae15582ad1b1d 0x7240e281551ac5 0x14662fb8518838b))) (q (q (w 0x109a2f6c65f1579 0x1c2c0324427887a 0x64402781ba8c2b 0x377c0da404f832e) (w 0x19260b486888323 0xc4e26083130cd1 0x65a325c257155d 0x164216465f80aa)) (q (w 0x1a3e46381388d13 0x22a446087dd0481 0xc0a0f5c1eb1166 0xab410d43038636) (w 0x3102348cd871566 0x227a354c1e1036e 0x225444d88a308ba 0xab4559445d9132)))) (q (q (q (w 0x2f8c0e546b59b0e 0x20c409c46c98bce 0x7b608e81ec8d9f 0x225440a8573110d) (w 0xb44298051112e 0x1b466a788588ae7 0x6d207dc11d01f5 0x7ec30c404f809e)) (q (w 0x11c41ee85ac8dab 0x112c113807f0c76 0x22622d6c4730b6a 0x11e46b3446b88d6) (w 0x86a068c11b01a2 0x1e0231dc2dd05be 0x4043ba46d78872 0x15743a4832c8db3))) (q (q (w 0x1ba65728738865b 0x13045da859b0cd1 0x2f5445143118622 0x1204028889f1136) (w 0x1c1644f8815112a 0x1c8a384c40f0395 0x16bc44d471784ee 0x28e42f3471d913e)) (q (w 0x225c44e840f09a2 0x1eb439c472780a2 0x20546aa8d108e57 0x146554733913e) (w 0x10c421b85e68e8b 0x95412685aa8863 0x9562cc8920849b 0xf2641483c91131)))))) (q (q (q (q (q (w 0x112a21bc7f910fd 0x1734452459984ee 0x2fdc4fa47499132 0x1e063d585ca8eeb) (w 0x3e4274846f14d5 0x77c2868783073e 0x2a8437e40f98ca2 0x19443c180f90012)) (q (w 0x2d1a07cc1df0a1a 0x2a2420b446f800e 0x2cd444c86770f12 0x225405a820310ce) (w 0x7840ef802d00a2 0x11bc20bc62f03b2 0x1434328878301f2 0x18c45b540f983be))) (q (q (w 0x3e44dd8c93073e 0x77c28686510f06 0x16d420b889a81f3 0x9b402b82cb10d6) (w 0x14443a878301f2 0x77c03f850d0ca2 0x98e142826281f3 0x2dcc1638417091d)) (q (w 0x1e0c02b80091a1a 0x77c286865101f2 0x13a41ee8d2a81f3 0x14444b840f1792) (w 0x3472163c89d005a 0xe84311889f1aaa 0xb1c48684c30a56 0x8544798243114a)))) (q (q (q (w 0x227409a816b00fe 0x26ac010800900b2 0x326c40a8c9310d6 0x252a121c9390c06) (w 0x152c69184f7029a 0x6b461083470d4e 0x143448684c3073e 0x164010813503b2)) (q (w 0x90c16381ad9272 0x8430180091356 0x24e403f813502d6 0x227c24083308487) (w 0x225c3c186fd0c46 0x227403f813500a2 0x20544d58453005a 0x176c10842c79936))) (q (q (w 0xedc67e836b06d2 0x105e1be88a512a2 0xb41b5844d1145 0x2064645446f86b2) (w 0xfb420b846f091f 0xd5464d8305058e 0x24e41218b7106ae 0x4d40b588a103b2)) (q (w 0x33f4142848e8487 0x11bc1aa4285860a 0x17d43b942c7826a 0x1d242bc85970422) (w 0x2294491889f1aaa 0xda44518829058e 0x22840ec828506d6 0xd541ab85df02d6))))) (q (q (q (q (w 0x326c40a8c9310d6 0xa1649c813516e2 0xa143c186290df9 0x24e45b889ab08a6) (w 0x348a142c13502d6 0x16437e8a1b055a 0xd1c4d5800908a6 0x3e41cf839d061a)) (q (w 0x4d40b588a1112e 0xb1e49c82850042 0x6b43c382ad1435 0x5ac49c805700b2) (w 0x6b61638285026a 0x34341868263073d 0xa1401081ad0012 0x15440dc41ad9272))) (q (q (w 0x133c533810716d2 0x2c54672814f1916 0x8541518c9b0012 0x2b9c1868305071e) (w 0x3e444b8a8111c2 0x22840d6824300ae 0x4d449c816b03b2 0x19fc5048d4481f3)) (q (w 0x6b625e8b151312 0x1fc38086211aa9 0x21ac314889b00a2 0x2c6a121c09f015e) (w 0x228c27988990a62 0x225c310889f0e3a 0xdac3484263805a 0x2294491871d1146)))) (q (q (q (w 0x3164184835904c6 0x6c12188750f32 0x7c001802d0bbe 0x2bc0d680210c52) (w 0x6b600289ab0162 0x5a4121c72104fd 0x9a4149816717ea 0x37d2131c5b50e02)) (q (w 0x98c0c7887502d2 0xb402884610e1a 0x1440888262850b 0x1c72131c829112e) (w 0x78409e852b16ae 0x5a4017828503e6 0x98c43a872f110e 0x177c03f862d10d6))) (q (q (w 0x226c005802d00a2 0x133c44b81ad10a6 0x13d44148b150956 0x18a400f84f31146) (w 0x6fc142413d8042 0x20ec01683b91b46 0x1aa20dfc89702b2 0x1172131c82b10de)) (q (w 0x188447782a396a6 0x18b40d680b700ea 0x1172163c629027a 0x6dc1028b530c42) (w 0x98c6d18d87058e 0x5540ac883b037e 0x214c00585df00fe 0x4f444c801f112e))))))) (q (q (q (q (q (q (w 0x6b405b802d10d6 0x226c170801b0c5a 0x1b3a0acc0210c52 0x14403f81bf9966) (w 0x4f444c81ad10a6 0x1b02163c159005a 0x7ca184c3b90c1a 0x23bc18488a50a62)) (q (w 0x5641638c411056 0x2c54255889700a2 0x6b4016813d1132 0xf7c20541598036) (w 0x15ec29681c9039a 0x7cc06e89cb0ed2 0x17c4231846d050a 0x14462082630742))) (q (q (w 0x5a444c889b005a 0x33640b481bf10a6 0x2dc00d8159110e 0x1442ef807f112a) (w 0x225c0d688530016 0x226458a84ab003e 0x21ac0108629027a 0x2de315802d0c5a)) (q (w 0x1414377413d9982 0x1241f0858882b3 0xfd425884ad19e2 0x16445c481f50862) (w 0x1d9c20787090f96 0x11b43bd84d11472 0x6fe3c681d8835b 0x27ea131c5bd1bcd)))) (q (q (q (w 0x2c24415428582de 0xbb448042c783c2 0x4c4582835702aa 0x227c6aa8a2a8613) (w 0x214c10e8308868f 0x227c6aa88e30dfe 0x25fc13b88150c4a 0xc26028802d09a2)) (q (w 0x30e21b4c3710c85 0x17b41a94371800a 0x18bc09b846906aa 0xb423043f58c4a) (w 0x32fc33b440b80a2 0x1054220821b1b46 0x304c1b3836b0d42 0x1374184847307ea))) (q (q (w 0x21ac02888870ad2 0x13cc44c8633005a 0x18ac44e8b6909ee 0x122460988148613) (w 0x1cf42b4841508e6 0x18ac2cd830904b2 0x189444f802d00a2 0x4dc31784f31132)) (q (w 0x13ec163425996d2 0x372212cc4f304b2 0x101c44f42c786ca 0x11a2184c899102a) (w 0x13d40f14365826e 0x4c40c6436b9882 0x85e10b8a60831b 0x1632092c12506e1))))) (q (q (q (q (w 0x36543cd43f5944e 0x105613b89350896 0x1c646ca85b50b29 0xb4c16a86e30426) (w 0x105613b8d59082a 0x105e24080890e11 0x146c099812d130d 0x339a225c4bd0302)) (q (w 0x80c6b8446983fa 0x1b4c298890288df 0x155c0398cc8891f 0x16345728497065a) (w 0x5cc4fd432d8aba 0x333437784fe8963 0x13fe2a980fe899f 0x15a429684790eb9))) (q (q (w 0x11b44ae880509ba 0x145406f81c88aaf 0x165e236877b02c6 0x1024295884d0395) (w 0x14822f6c5290a4a 0x1c0c20487890696 0x17b40aa813901c6 0xd2e2f786c081c7)) (q (w 0x11b228ac0510a29 0x144391446d80a2 0x144e02885128bdb 0x33f45e8822f0541) (w 0xa8637c839914fe 0x1342301c26d059d 0x271c3b3864380a2 0x1a464d880f88cff)))) (q (q (q (w 0x24d2367c15f1075 0x1c6659686d39aaa 0xe7238ec40914e1 0x10241368527018e) (w 0x31e2fb8a7b0bd2 0x1d4c17a84af0cb5 0x1efc3dc87bb0db6 0xa6412986390c12)) (q (w 0x1bfc1fb80470022 0x11844c98c770582 0x118c50c84d10f4a 0xa662c88465086a) (w 0x16ca014c02d0051 0x19b425242f58756 0x16ce0288b34895f 0x6a391c591124d))) (q (q (w 0x15ec0d44749906e 0x14bc4ce41f183e2 0x5c4564452d8a5a 0x15ee13b86f48a5f) (w 0xbe417782f70829 0x13442bd89931472 0x15445b442ef88c2 0x134661988a0882b)) (q (w 0xbe439d8af50759 0x1bd668b86f88af7 0x20a23a9cbe516b1 0x315c0ef47738222) (w 0x1e2e30f864e8f0f 0x22823c6c5470a49 0xbcc1c446698cd2 0x6c559478f8746)))))) (q (q (q (q (q (w 0x199633288a08037 0xf0a3c8c185133d 0x1d1445043c380a2 0x2274257889e8e8b) (w 0x25c3474795914a 0x1441b4468f80a2 0x1a6e34d889e86d3 0x1ca23cdc09b151d)) (q (w 0xf3439d82f90572 0x22469943cd80a2 0x12f445040899022 0xc2e18588a0897b) (w 0x2282331c6631141 0x194434646678cce 0x1ca649b88a08d1b 0x2282330c6611141))) (q (q (w 0x194418b465d8cba 0x131632884c4862f 0x228208dc0510235 0x1a0c450467d8cfa) (w 0x1a6602886988d07 0x1a5234ec0510d39 0x14434b469580a2 0x12e625c88a08d2f)) (q (w 0x1902260c4c11141 0x14431e464180a2 0x1ace02886b28c7b 0x1aba31fc0510c7d) (w 0x1440e346af80a2 0x1ac602886b0838f 0x2282187c30f1141 0x1944519473b8f9e)))) (q (q (q (w 0x137602884dc8f43 0x22823d4cac51141 0x14419f47ab9522 0x1eb655988a0867f) (w 0x23e2397c72f1141 0x14454147b980a2 0xdbe1b788a08f77 0x22823e5c651147d)) (q (w 0x14422f47578eae 0x1186028846088bf 0x118a075c05101d5 0x2464450446380a2) (w 0x1f4e56988a08f9f 0x2d9a28bc0510a2d 0x2e3445047d58ca2 0x1f7661a88a08faf))) (q (q (w 0x15a23f2c65116c9 0x1944591456980a2 0xbae17588a08fd3 0xcc22bec0510af9) (w 0x1442c0433180a2 0x160e02885828b03 0x22823f5c05118cd 0x31c445047ed937a)) (q (w 0x1fc602889028fdf 0x22823fbc65111fd 0x1a14450476f8ede 0x1fe63288bd08d0b) (w 0x22823fdc6511a3d 0x30ac45047fd9a6e 0x17c602885f09003 0x2282401cd451141))))) (q (q (q (q (w 0x14469548059722 0x1a8e02886a2900f 0x15da35bc0510d6d 0x14437f457780a2) (w 0x1c0602887008dff 0x2282302c0510c09 0x14439645758aea 0x120e02884828e5b)) (q (w 0x22823a6c0510e99 0x33b4450480994fa 0x1de602887789017 0x141a406cb9b1141) (w 0x20d445045078ca2 0x2ce02880b2901f 0x14ea0cfc19f1141 0x19441e8453b80a2))) (q (q (w 0x1e0e328878287a3 0x1cf2409c65113d5 0x122c450473d8ca2 0x1bf632886fc8917) (w 0x22822a6c6510a99 0x1364450481793e6 0x206e49088a089b3 0x22822dac0510b69)) (q (w 0x245445044bb8976 0xdce0288372903b 0x7ca410c8691141 0x194413d41f380a2) (w 0x208e3288d9884f7 0x2db23a3c7471141 0xd3445048258ca2 0x1160288044869b)))) (q (q (q (w 0x1192254c0510951 0x2e54450446580a2 0x9060288240904f 0x9a22b3c6510acd) (w 0x16c450426980a2 0x20be3288bc880b7 0x176a077c65101dd 0x5ac45045db8ca2)) (q (w 0x1f4632887d082d7 0x2d1a0eac65103a9 0x194415748318ca2 0x6060c088a0855f) (w 0xeb20a4c6510291 0xb8445043ad80a2 0x175602885d485c3 0x16b235ac6b51141))) (q (q (w 0x14448045ad80a2 0xbe028802e9067 0x2282068c05101a1 0xc4c45043118622) (w 0x1c5e02887168627 0x6b212ac2551141 0x2dc45041ad80a2 0x155e0288556816f)) (q (w 0x4921b8c65106e1 0x194428e41258ca2 0x20d659588a08a3b 0x2282225c44b1141) (w 0x3304450413d827a 0x38e02880e2906f 0xa822cbc0510b2d 0x14414c42a18ca2))))))))) (q (q (q (q (q (q (q (q (w 0x1d263a488a08533 0x15ea177c05105dd 0x194437a405180a2 0x6e00d88a08af7) (w 0x361205cc8db0171 0x8144f2415982b2 0x221c55b889c8ca3 0x225a37ac89710a6)) (q (w 0x1dec18c47bb8f76 0x20f6016846d1073 0x18cc0aa8a730956 0x20fe60181870c5a) (w 0x226c44f85af1145 0x189c2798b53005a 0x210e0578b070c62 0x1cac1c883950541))) (q (q (w 0x300c421872f195e 0x20fc31686270266 0xe544fe8c8a8543 0x300c1aa8caf0646) (w 0x774101883f0922 0x2092421c0af0266 0x85e16782171b4a 0x161c2c584510e71)) (q (w 0x85c14080790c36 0x18cc21686270922 0x80c41f862d0006 0x2bc09981dd1086) (w 0x1e660181870542 0x20d423684ab1071 0xa8403c84f3005a 0x18b431985e102aa)))) (q (q (q (w 0xc2203ccc03030e 0xb42d987890c4e 0x4cc0ee821783c2 0xd52150c079015e) (w 0xcc13545878f66 0x7842c382a28b17 0x300c31986310c4e 0xa844388079107e)) (q (w 0xa8e057813303ba 0x1be434f86a104d5 0xb426e81ea8b0f 0x18cc3168627135e) (w 0x86c019858683d7 0xa041c981eb0c02 0x18b4313826d0586 0x176421d821a8067))) (q (q (w 0xb3c1cc8a5305ba 0x300c0c384910066 0x20fc318862703c2 0xa8c05781dd00f2) (w 0x1a92019c1330542 0x1764194821b0dee 0xe541678a5305ba 0x18c43138c030066)) (q (w 0xa8c05782a1107e 0x226c1a788968067 0x7ae33b8b8880f3 0xb429a826508d9) (w 0xa864e5846284cb 0x60c151c0330011 0xe5c1f442dd82fe 0xa8c09681df0596))))) (q (q (q (q (w 0x85a151c03305ba 0x2a41228d7503fa 0xa1c1ce839f133e 0xcc16e82a319e6) (w 0x178440585a88067 0xbb43f481230216 0xcc67989b5073e 0xce16e82a3050e)) (q (w 0x14d41d586a30715 0x11fc3f840a982be 0x14ac3a54217912a 0xa8e1208876848b) (w 0xb2e32185911ae5 0x227444a84e71075 0xa8e151887e85bb 0x3a60748197036d))) (q (q (w 0x21ca194c5bd18ed 0xd3e448888f1bce 0x21d41c9c2f901dd 0xeae5468e02872f) (w 0x226c44e8de710e9 0x10ee17c883287d3 0x63a1d5cca70755 0x15bc57e418f8126)) (q (w 0x118e236877b12ba 0x1aba248c3d51bf9 0x139e3368bb70dae 0x15be1ed844901cd) (w 0xf022c3c14b019d 0xcac1ba45d9854e 0x17860b7895686eb 0x253a34fc1e10b19)))) (q (q (q (w 0x25cc0ed46a182e6 0x1a82351c1fd03ba 0x14145fb46a183fa 0x3fa1fac20707ea) (w 0xfb44f3441b8836 0xb44172829f08d6 0x189c376880110d6 0x42c078864f0c4a)) (q (w 0xffc3f784d10c46 0x315425e8a790806 0x85410c83350a96 0x153c2a385530c26) (w 0x200440d8524853f 0xcd44ff8c55097a 0x2f74327429f853e 0x153c1538b110ba2))) (q (q (w 0xa7c35a867d0ede 0xb9440a429f8c26 0x1fc4239847f0c9e 0xd041f6c8990ba2) (w 0x184c29585470a96 0x127c5c2454f805a 0x127c235854e893f 0x151c309854b0ba2)) (q (w 0xe4c443454f8aa6 0x183c311866b0c42 0xe4e14f854f13fe 0x221c17c86b71139) (w 0xe84313862110d6 0xa7c1c987f7076e 0xe4e03f8700853f 0x15945dd8499180d)))))) (q (q (q (q (q (w 0x20c01c8c068a9f 0x20e15382150556 0x20c24c88ef0791 0xef40f0861308d6) (w 0x69a041c1e10ea6 0x1fdc155c6c10c4a 0x20e14f80830c26 0x26403488e70561)) (q (w 0x8e2034c61305ca 0xbe439686210d6e 0x118437988870036 0x184c312862710d6) (w 0xef41d0802d053e 0x2f7a00dc083076e 0x8e60f084fd1392 0x12664d289a10011))) (q (q (w 0xa44158807711dd 0x78431380690932 0xb9431083c91882 0x1a6309801b08d6) (w 0x74a148c5d1093d 0xa4630982910abe 0x1402158cc7f10d5 0xa4471288290ac2)) (q (w 0xe5a24cc08300d2 0x1b145bc866b0c46 0x1dbc19a88870932 0xa4462d852f0c26) (w 0x784041801b00d2 0x6e04182391132 0xef4309855d0d81 0xd0430983ec80d3)))) (q (q (q (w 0x1a4016801b0abe 0x1fda034c1d30a56 0x1c02034c069077a 0x205444d8853010a) (w 0x74e14f82aa8107 0x1a630983bd00d2 0xb444c82171029 0xa46016833e8473)) (q (w 0x2274678826d1049 0x22741db85910682 0xcd43108897110e 0xb43218a390432) (w 0xe5a155c89b053e 0xe8431086bd0cd6 0xcd444b815f0e5a 0x20ec155829f0c26))) (q (q (w 0x1b3c44b415f80d2 0x57e311815e8557 0xcfe35a852b09b9 0xfb6034829f0555) (w 0x189c43587171245 0xb942a743ed87da 0xedc36088150f9e 0x221c44c8677042e)) (q (w 0x31543128613042a 0xb4034801b053e 0x2232034c3ed02be 0x1a43b783b7067e) (w 0xb400d861307da 0x1e240e3401b82be 0x71e4ff888680d3 0xedc35e866b08bd))))) (q (q (q (q (w 0x184c01683ed110e 0x85c2828a5a842f 0x13cc1f681c712f2 0x6c27988a30036) (w 0x6c1d081d28037 0x35a00dc15f0c26 0x20aa0afc2e500e6 0xf3413441c789f2)) (q (w 0x85e20280ce83a7 0x20a444c83ab1c49 0x87c16a82be853f 0xb960e08d7f0dc6) (w 0x3142d288231135 0x264c3b485bb0172 0xb4230846d06d2 0x120443586371aaa))) (q (q (w 0x61c3c1433f902a 0x7c010872f01f2 0x20dc1988896803f 0x1fc016813d113a) (w 0x26ac04f88150902 0xda42dd882281f3 0x21d4380889b01f2 0x84011807f005a)) (q (w 0x324c43586371aaa 0x26ac04f88150902 0x1794061401f803e 0x1da415e86410396) (w 0x16cc23689930f86 0x18dc6aa802d08c2 0x26440a848110d6 0x26ac649801f0012)))) (q (q (q (w 0x1c0444d40f980fe 0x1a4443a80f9027b 0x7c00480991aaa 0x1fc31b8c9310d6) (w 0x3e63c682cc803f 0x134440d80f11005 0xb400e40f18fba 0xcc61ee80c4859b)) (q (w 0x22921dbc7951145 0xcc43543cd8f5e 0xfb62fb82ca8067 0xdc224cc6190011) (w 0x4dc39e4371826e 0x127e27a8772826f 0x11c227ecba518b5 0x2262238c09d123a))) (q (q (w 0xb43ed45018166 0x14c02e81b28a0b 0x14be10287f480bb 0x31021e6c3cd110d) (w 0xf6a02ec1e100ba 0x11c420c8053022e 0x2292029c91d013a 0x227444f88870a32)) (q (w 0x69a08bc83b1132 0x37ec0db4419898a 0x154420c44c580de 0x22460e451987b2) (w 0x2d5a044c6ff08c2 0x153e1ec83d517ee 0x1adc36d83a31b11 0x10ec17c815d02b6))))))) (q (q (q (q (q (q (w 0x622a8c21f044a 0x9610c8367004a 0xd9e20385b30f11 0x31ba2b0c10b1005) (w 0x1da403245658cfa 0x94152821a8ba3 0x6e410384de804b 0x59c09c44df836e)) (q (w 0x43407e4167811a 0x1f6c0b18b2481fb 0x155c0b380fd003a 0x214c44c88291056) (w 0x7601684610e1a 0x119207ec5750cd1 0x58e2ef802d06be 0xa8418c84ab01f9))) (q (q (w 0xb442985cf02d2 0x177c2cd850d08a6 0x3f6207827702c6 0x380a0fdc1fb0755) (w 0x91438b42a18daa 0x143441d82ab0afa 0x7d42d38a1e848b 0x9141508575965a)) (q (w 0x9043b489930bea 0xb4032846108ca 0x166c407889b08a6 0x58c15980fd0bbe) (w 0x15922bec40f04ee 0x5b41504565834e 0x1da44c9857502db 0xb74032846108ca)))) (q (q (q (w 0x114c016857d114a 0x103c13b889b0bbe 0x7ec16e42a181fa 0x114c59680fd0bbe) (w 0xa8443a82770b6a 0x7ec07e44619136 0x21d42da8453165a 0x91413b889b0542)) (q (w 0x9042fa8461114a 0x3f613b840f005a 0xb74452840f0489 0x91622985df04ee) (w 0x214c0a386230e31 0x6743338da10d06 0xbb444c84ab0a56 0xe3423d83190352))) (q (q (w 0x264c38686f30ef6 0x290451d87b70f6a 0x3f420782450bea 0x229428682ab1076) (w 0x114c2ef827705ba 0x12dc26a8524833b 0xa8604f81de848b 0x214a16ec4d507f9)) (q (w 0x7a6414881503d2 0x23e04a808f0db5 0x3c204ac5c30d29 0x17bc3e543fd8b36) (w 0xbb4335866488c3 0x59c6bf852c88f7 0x15a426e870b08f2 0x1f32236c02d08da))))) (q (q (q (q (w 0x1ffa26ac21b19fa 0xacc2a145758ba2 0x230c0ac881e8a87 0x217c6c181e703ca) (w 0x47453c41e5908e 0x11cc16880d683cf 0x169e01685b28afb 0x329a26ec02d09b9)) (q (w 0x1a141bd45b383c2 0x15642c645c38fda 0xb428a45598e72 0x174626080fa8a2b) (w 0xaf215fc02d057d 0xb416042bd805a 0x18e01680628583 0xd0a09cc02d0271))) (q (q (w 0xb419e4343805a 0xd160168344867b 0x1ee2226c02d0899 0xb422f45ef805a) (w 0x183e0168b1a88bf 0x190a075c02d01d5 0xb45654613805a 0x15a601685688c33)) (q (w 0x16022bfc02d0afd 0xb42c14581805a 0x190e01687f08b07 0x181a2cfc02d0b3d) (w 0xb44034607805a 0x194e01686528d07 0x1b2a33cc02d0cf1 0xb42bb4685805a)))) (q (q (q (w 0x1a9601686fe8aef 0x2b522b6c02d0ad9 0xb424146b5805a 0x16be01685ae8907) (w 0x1d322c9c02d0b25 0xb43bc46bd805a 0x16de01685b68d97 0x368a1e9c02d07a5)) (q (w 0xb40f946cf805a 0x1a2e016868a83e7 0x16c21e1c02d0785 0xb425445b1805a) (w 0x129601684a48953 0x902232c02d08c9 0xb41d64241805a 0x1b5e0168726875b))) (q (q (w 0x6b2017c02d005d 0xb42ab41ad805a 0xda601683688aaf 0x165a071c02d01c5) (w 0xb41774597805a 0xa66016829885df 0x142347c02d0d1d 0xb433f4051805a)) (q (w 0x2e601680b88cff 0x12ba376c02d0f29 0xb404444af805a 0xfb601683ec8113) (w 0x123a17ac02d05e9 0xb41df448f805a 0x63e016818e877f 0xb2a231c02d08c5)))))) (q (q (q (q (q (w 0xb450f42cb805a 0xa8e01682a28def 0xeda172c02d05c9 0xb41b343b7805a) (w 0xb6016816686cf 0x15320b3c3651785 0x138c294418d831a 0x108c0c2854d8fb2)) (q (w 0x20541b388988dff 0x119e30a846686cf 0x1ce238cc4230e75 0x20cc446472787aa) (w 0x15ac1a680b31182 0x21ac33482ed0e4e 0x189431786330b36 0xc1ea83d70c56))) (q (q (w 0x1c0bd86df02aa 0x114c02d8719097a 0x1ac4452456b8dfe 0x221c1c489090fe6) (w 0x198c334866b05da 0x14ac0aa862b0b36 0xf3437f80070dbe 0x12f4211856b132e)) (q (w 0x1c640bd845300b6 0x87428343898c5e 0x1ac6317889a8ad7 0x119e44384671075) (w 0x227413b83ed0d61 0x21ac44f8887114a 0x18ac31283890c66 0x1b7e271890e8d63)))) (q (q (q (w 0x108c00380030a52 0x1a2a38cc62f0712 0x227a345c07f013a 0x11c21b3cc5b06ce) (w 0x1bfc312836709c2 0x149c3c98459096e 0xd9e358818b0846 0x151c3128b690a01)) (q (w 0x62c4be85270c5e 0x14061b384230006 0xffc0d746b18e32 0x14820d7c54b07ca) (w 0xc31781af0dbe 0xd9c1c48423000e 0x18cc35880550a02 0xe26396887486cf))) (q (q (w 0x1c1c1a24501910e 0x108c22c85268a43 0x18bc04188748d63 0x18cc4358d5506ce) (w 0x20e31284230a9a 0x29d22a6c4230a51 0x1536211854d1726 0x15341eb83e508e1)) (q (w 0x13f2041c0830846 0x20c05580070006 0xf962a4834887af 0xf942918a470b19) (w 0x27421181e107ae 0x21ea04ec0830156 0x1894418868b09ba 0x102c4c98057000e))))) (q (q (q (q (w 0x149c295862f0c56 0x20c319886b06ce 0x108c39d86b1013a 0x1a638180688107) (w 0x20c0c5862b07f9 0x6bc360409d86ce 0xe2c44285f50742 0x1cfc3a88873196a)) (q (w 0x5ec0aa843710fe 0x290c20586f300aa 0xd9c041818b0e2a 0x156319886b0c56) (w 0x1b9c2df875f0b01 0x224c447834f044e 0x44c44e80ab8876 0x1f9c09c800d00aa))) (q (q (w 0x19407585150e16 0x5540208453013a 0x18ac312863310d6 0x1561b380830316) (w 0x2174428843b01e1 0xd120d7c59b109e 0x24411380ab05f6 0x74c134888f1122)) (q (w 0x3ac3f3840b0e82 0xb4c3c782e483a7 0x2ac1238891108a 0x74c08981150382) (w 0x3ac4c986f30fce 0x21d40f2809d0816 0x18ac31281af00aa 0x21ac1b3804108a6)))) (q (q (q (w 0x62c0bd81550c66 0x1563178083030a 0x1d52041c4bd0a49 0xa5c13e409d8062) (w 0x2ae2078cf10bce 0x61663b87a50c25 0x18fa0d7c1e103b9 0x169c35287c30b46)) (q (w 0x74e10084ce8383 0x2f1a0f2cc9706a1 0x23ac44e42e58826 0x6fe63f81be869f) (w 0x172431d83bb0191 0x38e23e80e28193 0xb2a1a8c10b0689 0x1a41e543678532))) (q (q (w 0x1d0420540698a62 0x72c21986428717 0x72e032876908ea 0x99e11a82671045) (w 0x7d21e5c10d0dc9 0x221a1ebc09307c2 0x14b21f2c89702d2 0x14c42d844138db6)) (q (w 0xcbc19186668847 0x11d63928008865f 0x2a341be8c451586 0x13ac67d80e6899f) (w 0x207c0f7884681cf 0x15366bf82688a5b 0xeb22e4c1271539 0x35e42a6466785f2)))))))) (q (q (q (q (q (q (q (w 0x9bc10f82250dc6 0x264c15e82bf04ea 0x385c20542258816 0xc62137c8c1111a) (w 0x1e0c58a84ab016e 0x11ac2e980650ef6 0x554058809f09ea 0x2c60f0813303b2)) (q (w 0x33213ac82f09d1 0x7722a6c0d50892 0x2c609981e10162 0x16ec5a986cb1145) (w 0x8438d882309e6 0xfbc05881af013e 0xe4454341af8266 0x8fc3ea81d906ae))) (q (q (w 0x140f08275035e 0x14b20d7c3ef0266 0x5c44148b59003e 0x7740ec871b034e) (w 0x140f08a8d1452 0x8f2296c0b10266 0x227c44b889d0902 0x1fc4d58887102a)) (q (w 0x2bc5ac886b1aaa 0x28a40ee871b034e 0x4cc00281e1151a 0x18a4296c52d0162) (w 0x4cc1f784e9097a 0x15143c141af835e 0x1f442c645458e72 0x2d646aa82bd04da)))) (q (q (q (w 0x78420589930a8a 0x151638d873900fe 0x4cc123881302cd 0x2bc435802100fe) (w 0x1bbc5ac8d55167e 0x102c4c984f10266 0x784057886b0a8a 0x6bc058809f0e36)) (q (w 0x7bc41d409f8f06 0x27c0ee40af902a 0x2a3204fc13303c2 0x2cb409e416783c2) (w 0x9b42f9413d90ea 0x2c5415e86610a5a 0x4f40ee879900fe 0x111c0d7840b1326))) (q (q (w 0xffc253843d103a 0x1d245ac886b1aaa 0x1c6c04f81330916 0x4f60b381e10162) (w 0x27c0ee80b70a59 0x1ea205bc1e10266 0x202427984eb0b36 0x4f42ac80b7097a)) (q (w 0x27c0b3871b18fa 0x78409980b1035e 0x1ce457281e8813f 0x2de1b584f50163) (w 0x274477413d813e 0x207409e882b18b6 0x27641b809f03c2 0x33ec0b3c1c716bd))))) (q (q (q (q (w 0x27604f836b013a 0x31040d7c76516bd 0x71e22c809f1056 0x2d8445f443d8d3e) (w 0x147c22885f50c82 0x8c0108b151046 0x91c163821a8917 0x122c44f862105ce)) (q (w 0x8c01081271046 0x114415485a70f86 0x102c4c98b150a3e 0x13ec45180a3112a) (w 0x284435817d013a 0x71c067807f05a2 0x3104477807501ae 0x316c415803103c2))) (q (q (w 0xcda123c09f087a 0x147c22882470c9a 0x35c27d81c7162a 0x31044778075019e) (w 0x316c415803103c2 0x1bb2123c09f087a 0x27c620841b0772 0x24cc44f441b8742)) (q (w 0x1da45d7826f0812 0x106c2ec8065120e 0x40c153821b05ce 0x22541238651036e) (w 0x28405182d110d6 0x1d406780d700fe 0x13ec27c88ef1146 0x31040e3809d03c2)))) (q (q (q (w 0x10f44158c5b0062 0x97c58c409d813e 0x6ea0e3c0d7036e 0x40c16385c906ea) (w 0x49c0af82e70436 0x78401880d709f6 0x316c62088ef00ea 0x33920afc09f09ea)) (q (w 0xc1708197038e 0x28406b82e9000a 0x310403a81e1019e 0x1e5c44341c798b6) (w 0x264c154861b126a 0x10b4205865d08a2 0x226c31485b9113a 0xcdc0e388750726))) (q (q (w 0x2c543c1851902be 0x13ec04e80050006 0xb44011802100fe 0x28c050886b01ae) (w 0x1d40f08031019e 0x13d462d8c4111de 0x2c40f1409d813e 0x27c04e80a19056)) (q (w 0x28e27a8c5a813b 0x71e04f815f83d2 0x20ac123c4eb092d 0x27404f81c70062) (w 0x21ac63d87008063 0x21d4081821b05be 0x20ac0f0802702a6 0x226c1688c5b1882)))))) (q (q (q (q (q (w 0x9c19588de804f 0x8c1f7854d054e 0x23bc093803103c2 0x316c41584ef123a) (w 0x9e04f809d027a 0x27c09e8b311055 0x71e2c9889882a7 0x225427d88a3114a)) (q (w 0x13bc656889f123a 0x27409e8c5b1056 0x320c364426f813e 0x842ee85b90b1e) (w 0xf042a6821500fe 0x227408185f70bb2 0x7840cb86290366 0xffc620803108e6))) (q (q (w 0x247444a844909f6 0x316c2778cad113e 0x9bc44d8003114a 0x27428484470d76) (w 0x20ac4778027000a 0x30a013c09f027a 0x226c013881d095e 0x142435d88a504de)) (q (w 0x111c48b84fb1146 0x13bc656889f11de 0x4f404e8c5b1056 0x1a52013c3a1013e) (w 0x16e42dd85a70fc2 0x20ac27d88a3046e 0x13a432e809f027a 0x86c014889b07de)))) (q (q (q (w 0xccc375868d077a 0x49c62080270cd6 0x32b444f84fb1146 0x4f462d882b09de) (w 0x225a013c09f013a 0x1fc03287690e12 0x18a411b889d0056 0x11cc0e3889b07de)) (q (w 0x227c27d88a30062 0x316c48e8895195a 0x13bc48b850901fe 0x49c1dc88a5013a) (w 0xec41da821b1056 0x27c09e8c41004e 0x1943bd81c4804f 0x12ac314889d081e))) (q (q (w 0x71c44d83ef09d2 0x1b0407f88a5112e 0x245c27d88a3024e 0x2254656889f088e) (w 0x9c62d84ef123a 0x23bc22481e10a12 0x4f44158c41013a 0x199c443402b813e)) (q (w 0x54c11f84ab10ea 0x226c2dd83ef1046 0x1f8433681c70d2a 0x1e8436285a7114a) (w 0x40c01580e9103a 0x225444f80270376 0x247448b8449088e 0x13bc47788a3195a))))) (q (q (q (q (w 0x310462d850909f6 0x27c04e813d1056 0x148a013c1e10006 0x22015c4bf02ee) (w 0x3104013802b15f2 0xc6061889a8057 0xae62081670055 0x12fc0bb80f91149)) (q (w 0x208c31a409d9882 0x10041fd863b04ae 0xe406780cd195a 0x4146e083db0436) (w 0x16420e80830206 0x17402a817b084a 0x2294004855300ce 0x20ac01381e1013a))) (q (q (w 0x2760158c5b1882 0x14bc0db81030bb1 0x1074477409f80ce 0xc940c840cd9056) (w 0x12fc07d81af036a 0x78406680090202 0x1a9c620882b004e 0x3104015809d12ce)) (q (w 0x9c004402b804e 0x2c427a802a813b 0x5641a440b18056 0xae01580b103c6) (w 0x9c39c8cc50011 0x9c4c481e1137e 0x33601389888163 0x20a40f789451029)))) (q (q (q (w 0x9c41d800912ae 0x1dd2074c1e1137e 0x255c2a4876b0ade 0x2c425b80cd01d2) (w 0x26fc04e40b183c2 0x1c6a04ec02b03c2 0x27425881e1128a 0x75a04ec02b0162)) (q (w 0xf242358123127e 0x7844df8027013a 0xac4c4802b0162 0x248c3be402b804e) (w 0x1da427483dd039a 0x554091843b00ca 0x21ac015819501ee 0x7342be82be813b))) (q (q (w 0x19420587691326 0xf7410d80770163 0x2b0410e823502a2 0xc1c49687430a66) (w 0x221c0f0809d10ea 0x1fc091887110d6 0x23bc27784fb112a 0x65407b80a709f2)) (q (w 0x1de1e4846b0056 0x1943b48bbd03e9 0x1d1412a84e907ba 0x1fc053889500ee) (w 0x3dc1e4812308d6 0x1de0158897032a 0x1cb204ec19d1139 0x1dc0ee40cd879a))))))) (q (q (q (w 0x22641e4812303c2 0xf2409181e103b2 0x1dc04c81dc80ef 0x7841e4846b0246) (w 0x1dc0f083aa80ef 0x34c130803c8133 0x260c1ed403d819e 0x9c2d9800881d3)) (q (w 0x26438d81e10bc2 0x2bc414407780ee 0x5bc03780e68133 0x784653800909ea) (w 0x13d404c406f804e 0x2bc0378738815f 0x69c2c6406f80ee 0xbd445240af83c2))) (w 0x33ec443883b1146 0x7842ac869f0a56 0x57c0af09e6 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(12,1121499123901980838),(13,139104395567159),(14,1008893188150878287),(15,842260551291756657),(18,1121499123834781831),(19,1105953),(20,66528239034471),(21,14698364961),(22,10551947481160811274251),(23,409860003831472142),(24,868454),(25,12550660142),(29,9298167939323516395550),(30,515043508537341656271311437958),(31,851248505401106459),(34,2170366398229017461856369264246802),(39,4462669911486872350414054800654482),(40,66499000275189672045895722),(41,64080706283422559432220811),(42,14698537099),(45,102816619053134),(46,67707963380129261694312481),(49,1288047087694561294),(50,428),(52,309514329630138465305336471566),(54,67707963308071667656384545),(55,102265252872225),(56,1013410532143808657),(59,123157785862177),(60,109416273159295822887477290),(61,109412078534791),(62,12322785372643845726225),(65,120960977158258),(67,9150638968851158327395),(68,69520835506133846121111594),(71,1751943688910684175),(74,1693419988130259017),(76,85772108693537),(78,70727916345067194701799471),(79,41875144457904848849307853798786605195),(80,10604445729),(81,86871687430177),(82,2515296122368783587787465577086982),(84,940939013525403961419945697309),(85,60149737269758787654810196241998233606),(86,1013430876665806993),(87,8302016732251100233761),(88,3245544581513081584834207688212494),(89,9150666050926625734753),(91,15100788769),(92,11142617126028152455182),(97,1892458),(98,12322933991431280402446),(99,7708211984171665776226566818062434),(100,42041298014323205693955144838523133985),(101,12322780866295170981919),(102,76169189527141825707958298),(104,15054128499941815476256),(113,542281209981927381692559122446),(116,116562327077014),(117,420),(118,954879131560116373),(119,1053968764427460658),(120,1017933924792713330),(121,1925198),(126,8485984209099603533871),(132,1974374),(139,623994323983093671377293148192),(140,716156463526002822),(141,193520556802080),(143,1013397337601589383),(146,6863013050369298194547),(149,67706598131915523057901703),(151,1035941176275222675),(155,981898530502271091),(156,1288047087694594062),(161,136905372606609),(163,1013430876665798801),(164,70730646661362233630933022),(166,1117019163707097185),(175,10604380193),(177,1035891143395065898),(181,842273745968218226),(182,100615985537169),(192,1040451921117364338),(194,517972787999858726),(198,56221802868094544773177459),(199,10551893411576601034759),(201,1695790),(206,47152313304554536801099823),(207,1017933924591100018),(208,1058466323049701515),(209,1035928528602734689),(210,1925166),(211,121510666289266),(212,1558296054712582170),(214,34760565381073707878440974),(223,52896408282402276133486730),(224,34156139364758386114945066),(227,8264704361503338061903),(228,1558295504352788506),(229,436892599731879950),(231,1414190210337841178),(232,8892321555856643178700),(233,1085491219952558233),(234,8707921661414691922035),(241,86871888822305),(242,76171477238696330990502002),(243,995410980061257875),(244,86871620321313),(245,856720399398518237010145697818),(246,6789108968389117878408),(248,7018540696129529389610611375349786),(249,50583642456090),(253,10671595665),(265,222104838832168),(267,7674750846158937112716),(272,31131758528153741401669642),(273,13208413748962376736809),(274,17833685215377460434296846),(278,30829600828698431366184966),(284,1008919575893082144),(286,264946674421302480245042307086),(288,486447589735653418),(289,14905446625006609326090),(290,14698586266),(291,15101206673),(294,1612345298024603689),(295,891425031574052344718489616454),(298,1058472916428152946),(300,136903090692231),(301,109412029908202684592807978),(302,67706339863979995392180257),(305,886401642377635721902182293551),(306,4612167953620597448730),(307,8523287576497140080755),(308,247715023680618510),(314,981893580485443699),(317,9335169526510873321587),(318,17531121683048928624328710),(322,87421711753355),(328,30790016974870),(332,2515303550009019421672902249234470),(334,128452353101016640017219596),(335,8264862008383970148385),(336,716157013214765191),(337,70729761325728686972256298),(338,1121499123834757255),(341,119857236893723),(343,9335065932174168686707),(344,720663361822449710),(349,932333094467477650),(350,1360113478899417102),(351,1360113478899384334),(352,1360112928808026126),(354,138546586230899),(357,517973337956999210),(358,1288047087694594070),(366,9150593988386597568662),(368,842273745229897842),(370,13355924648407215857675),(373,1121520566123569266),(375,37783101309035419481268255),(383,116009148301454),(385,34456525938062699905761286),(388,1585399025263312928),(389,102816485367922),(391,102816619585650),(392,1053956124540297330),(393,124257364500594),(395,819754100241612915),(396,12766200861180406939674),(403,355810211233259542),(404,108203325485551235583762470),(406,626470204061668936626499461265),(407,115461137539186),(408,12323321319691535917070),(414,1396146674501828646),(415,490276849955131439276567945230),(416,1974350),(417,1396146674501730326),(418,1396146124410372118),(419,111230030490288337657135151),(420,86871888756769),(421,9335043406478376927403),(422,1139547610090717298),(423,128655343083563),(424,1396198901304148006),(431,128658296430691),(433,114852565058373787260248124),(434,115462613950599),(435,307043890308155370335036063782),(436,62129386946608),(437,10604478497),(439,9335133493865563725938),(440,837770147750010995),(441,8855085730906832756774),(443,136351858475160),(444,3449203),(451,1035930730914758803),(452,819718358127042586),(453,311),(454,1414162721943142426),(459,8634112154473709068347),(470,63779392602162),(471,842260552029945991),(475,9298276037814301646908),(479,10551893420373029634070),(481,355801414938869777),(482,10551893420373096783894),(483,100949253977952506867752974),(484,123155772538913),(485,14942002325038624227334),(486,138550948626493),(487,10551803352778528759833),(488,9335169526510470668403),(489,544997684231667760),(491,12322888955435275247623),(498,119859249930267),(500,108207494967663784778072111),(501,1013430326440222859),(502,4612203994514123972650),(505,842269349062525062),(506,123708950945945),(510,8634112174819372351602),(515,1585329197751205905),(517,432),(520,8634067138824709456076),(521,29319882629919617180581894),(522,136904030511261),(523,100949475383917387656323089),(524,8154442781860782784658),(529,4612231017211466883163),(531,1053962173599563979),(532,8634062630277010899082),(535,72845344589573134576918664),(536,1630361895557537869),(539,8634112154473641828406),(541,4243233054552609906714),(543,1035948324644380819),(549,1040451924204445810),(550,68727597850680),(556,15101305051),(558,74962256289213462838968352),(559,8121122872),(560,626472621396740794924316057715),(561,299616249703458678612812840966),(562,58830449360938),(563,837755294745616398),(564,1013410532143898771),(565,123155772473377),(566,29319808788890781904789527),(567,1013406134097363089),(568,7822351843439678726283),(570,5903674260600002846854),(571,1837530776011939919),(573,124252666609715),(577,37481165033591828967596064),(579,8080597252170094690443),(583,563003285842821152),(584,136354475909272),(586,132506252378321),(588,6752228994339048661130),(590,1585329197751590944),(591,123698749366295),(593,8486344547653704138899),(594,563013732679901244),(596,409845160357371918),(599,4612231017211802509372),(602,4206317070399232958482),(604,14295916658),(605,8634067138824910782578),(606,14698569842),(608,14161174642),(609,8080520683831348682891),(610,507612241893141447603477659787),(615,8264983606123799126112),(616,124259512238194),(618,9334894775044209459368),(619,1053963273782313099),(620,842273746303672434),(621,56523185741242314091405345),(622,6510313504),(623,4969747492410194540301355496652940),(626,1013423729169129617),(627,63140865400600210088290008187105935388),(630,1139534414675697817),(638,67707483562114764608946209),(639,1139531115805499549),(640,837769593967050778),(642,17594266599438),(643,1053968764359983142),(644,1810641),(648,111829881506892948152139803),(649,32438948806682),(650,17594266632214),(651,940939013525403965817992208413),(653,120410617782426),(654,950359589014364275),(656,1292563332980850710),(663,66496713050082214595928203),(665,8486326528306452881555),(669,409860003831472150),(673,8486326530504804843567),(677,139103053766856),(679,1085491219013042333),(680,34760565182894980355907613),(682,544756488992145071750031548561),(683,1837521980388663328),(684,139103322112160),(685,1121520016233332893),(687,139103053611165),(688,120406858940439),(689,8486448143088577929369),(690,9335174030110030938226),(691,71031291804385585078034547),(692,6510215200),(693,1053968767850012742),(694,563013731606028348),(696,927837191353401366),(697,8043708259925788590112),(698,360331405596942367),(699,355801964828901393),(701,626472622134709627167687671923),(703,563012083009781840),(704,517972787932479526),(705,63779392733266),(706,139103321661585),(707,62870046267196970477142156),(708,3099395317538511470598),(709,70124486732194071538966663),(715,409868250168680467),(716,91277847448039477437923375),(718,1925232),(719,24181431311148993462222862),(723,413),(724,1116992773346967574),(726,59489078611643519304379446552884011050),(727,66528037625912),(728,563016481593196636),(730,463901001343385614),(731,62128917176352),(737,76472896852210410891444338),(739,1892430),(742,139103993340123),(743,8486430115495793778730),(744,6567734528705788272754),(746,14020088509751536082989),(749,9335169517714377228403),(753,1010267275345448851108805279782),(758,32989308600346),(759,3579028655864109285398),(760,32989308665882),(768,9335174029561348718773),(769,792729752825872427),(770,7707625169460437423097580949741640),(771,4612194984014454849553),(775,62128917282895),(777,424),(778,287),(779,16175153379),(780,10551893412126692425745),(782,1080994218401956011),(797,98967926202513),(798,1657386792527921232),(799,1657386792527921200),(800,1657386792527724592),(801,53332488618016),(803,8633923006042299809964),(804,104576031409769848825667615),(805,100617193595030),(809,66526963695648),(812,129207717552282),(815,8043618172539877081231),(817,134155586912370),(818,134155586650226),(820,124258908258418),(827,119857237205085),(828,544988887400448032),(829,3874072990348069928984),(830,139104933027954),(831,481935193277063238),(832,4612194984015730008106),(833,409871001766641678),(834,563012083009585200),(835,103916399558813),(836,1053962173398212751),(838,1117027411990839411),(839,355810211233259546),(840,102816619421830),(842,206716307144808),(843,1693419988130267192),(844,206716307144760),(845,13208949747138566045766),(846,206716307046456),(848,123709756268701),(849,123705729720462),(852,67707963312575267686416417),(854,1013397337870090382),(855,1711436585663037500),(857,1711436585126035516),(858,34156102417216046910119953),(859,481918149437308975),(862,508963937799495697),(865,1139531116342124698),(867,17833685210871661313736710),(870,1139534415481356442),(871,138553095626784),(872,8265069173412978876431),(873,91282754466637057448337422),(874,824246153520488583),(875,1053962166820683855),(876,56826413324833400894414988),(877,213856219643910),(878,37783101309053563100954672),(880,218254266155014),(881,213308745809960),(882,222652312666118),(883,224851335921670),(884,15100780689),(885,1135043461982617789),(887,123709890977992),(888,842261101919944838),(889,3547451),(890,94909310897861870236352559),(891,11142315338119445266446),(892,9335151511563211866284),(893,563016481593065532),(894,69521278336081311319507059),(896,463901001410535438),(898,111230326070596812242288688),(900,12322906976431257542670),(901,3514655),(902,3547423),(903,3318049),(904,2103172047373022330904),(905,218256548134952),(906,416),(907,481918149437284378),(910,7505387883296789250697935456788507),(913,896306371617738378730550288463),(916,842271545871089778),(917,139103321940141),(918,517946946456313882),(919,842273746773524594),(921,111230030490288337657126959),(922,17531416866987303042629638),(924,1843404),(925,120410080493682),(926,981898528287678579),(928,3547447),(930,1035941174060408946),(931,842273747041992818),(935,13208332681418425950255),(937,139104395993248),(939,139103389261938),(940,3318109),(941,1824026575072108616),(942,224306009833544),(944,8634062628076712738963),(946,1646745),(947,3481935),(948,3514703),(951,1139547610761625714),(953,83566574952471),(955,1139513522008613021),(957,3514715),(958,131955220553809),(960,15053083657681976754216),(961,119856365101171),(963,8486448143088510779542),(965,623994626214584615929455706284),(966,1139534415481421978),(968,986384536400289931),(973,61057211016662830317445259),(975,1013397337668722827),(977,136904298438801),(978,3481959),(981,8670811988389457387634),(982,1139547610761887858),(984,981888630937346075),(989,8043217315884257509402),(991,37480832969660159670714408),(992,267427390608980068933149515790),(994,13651153631026661179442),(995,94909975052706117683920943),(996,3481969),(997,9335169523761758765171),(1001,124259109585010),(1003,139104932814962),(1007,36573880323514957748928556),(1009,1892398),(1010,6863013045421294633075),(1011,3449191),(1012,6899902034917157068915),(1013,13577312602188029493265),(1014,1139547610090455154),(1020,626472622134709627167352127603),(1021,626472622134709627167352168563),(1022,1139547610493157490),(1025,120406859235442),(1026,9003065053099081228402),(1028,129207717552242),(1030,986375739636015218),(1032,8486322008206566809616),(1035,9334894775044410531954),(1036,8080516178031825715357),(1037,124255217016946),(1040,6936818041063652671602),(1041,1044962120431878259),(1043,846779546565034098),(1045,123155906756641),(1048,6899902032168378056819),(1049,481917599077490714),(1050,1135043460707532914),(1054,1053962173397221402),(1056,28110587807869520008265734),(1078,842260551761551505),(1079,86321931624589),(1085,8486511180284925698087),(1088,7711459685072970612876),(1092,102815008792729),(1118,8634062628074900676755),(1122,8154253602084701175944),(1134,13577312604388663763017),(1136,8633918497494601515146),(1142,1117015867118985368),(1143,1671321),(1144,37783101309046414865981457),(1145,9334894775043940892811),(1147,1693419988130340967),(1150,896306371543924372040243961903),(1154,1013412731167154326),(1157,3099395317540793450536),(1159,569508639874179046496250413171),(1161,8117553796759409516678),(1166,116562259992721),(1167,4237642543515028428393852329292736487647207468),(1169,1974378),(1178,11142315338119512449038),(1180,100615985512590),(1182,14020088512500382261301),(1185,1013412731167121555),(1186,986376289995858059),(1188,9335151508261589835914),(1189,121504357154906),(1193,79172421165135),(1194,69521352181635190122340486),(1197,123705729695897),(1198,3514721),(1199,1013430326641533073),(1201,3449143),(1205,3416379),(1212,139103322218696),(1213,1139544861244612796),(1215,3481903),(1216,639022),(1217,14094508182),(1220,120407194820742),(1223,788217906391654539),(1225,3547439),(1226,1040432131183337622),(1227,1139531116342493384),(1228,3416445),(1229,932347937941610635),(1230,213310893555784),(1232,87421443252359),(1236,986391133402873998),(1237,87420973473870),(1240,102815008776326),(1248,116010826260627),(1254,8633859946850014077069),(1263,13208413754460270542886),(1264,8633787858466026315806),(1271,8855491084563197567006),(1275,1053958323832209555),(1276,6494024117452704669832),(1277,87421711761561),(1278,833262149740863630),(1281,120410684883144),(1283,716157012677836934),(1284,10671546506),(1289,1918659564040838266886),(1290,32340684347767820887670790),(1291,9298275992726473170974),(1292,3416435),(1297,990912328303599755),(1301,13577366650333239574576),(1302,111225640025575111036100625),(1308,3481963),(1309,32644945066126123295170586),(1312,109411771653779054783848495),(1313,3416427),(1324,1139544861982859464),(1327,136904231338017),(1329,7674777890846512652426),(1330,932356183070220359),(1331,136351858401432),(1332,8486448143090188738710),(1333,1035943376841785478),(1334,945869731268804746),(1337,14094229639),(1339,116562125750471),(1341,13356005721448725102666),(1348,12987016787981905813536),(1349,13577312604388730871887),(1350,87971601719431),(1353,12987052816778052313120),(1360,932332544376094859),(1366,13208413754460270772294),(1375,12765561280205473407007),(1376,74961665912330613857763511),(1387,9335151511563212128460),(1390,76171182126839191989092411),(1398,981886983818403975),(1399,824246703410528401),(1403,8634062628074497925258),(1410,932332544376094855),(1415,111225787599529900205940815),(1419,114852565094406983399596124),(1422,179771359182854),(1423,132503232192657),(1428,1801502528748806162),(1430,113259361722383),(1431,113810125045895),(1435,1630361895557636173),(1436,198465338834984),(1440,76473192009122789901680778),(1444,91277847339953085911261201),(1448,10268893322),(1449,136351656902713),(1452,132506252443808),(1453,120960977158219),(1455,121510733349021),(1456,13577348635934797389872),(1460,2040012),(1470,139100905865373),(1471,842273747645841542),(1476,12765628834750780792858),(1477,130306826453197),(1491,15089954596491553226758),(1493,12765561280206010277919),(1494,1139531114798727325),(1496,13651153627726985224245),(1499,14020088512500852293692),(1503,14832722120),(1509,1139531665762771132),(1510,127007485812883),(1524,136904298864847),(1526,100616522227758),(1528,1058448728715903115),(1529,1842004685268148230),(1532,102816485294234),(1542,94905289007702009469853725),(1546,1139531116342476954),(1552,1135011021960085660),(1555,1974318),(1568,123155906789409),(1569,117111881121927),(1570,102815075917971),(1572,76473561110659443088392348),(1574,936862535235256395),(1577,11437499272096421175334),(1578,1974499),(1579,1035943376841785487),(1581,123155906691105),(1582,11585118260682304167978),(1586,927828394320977935),(1588,2039904),(1596,13577731441903123890273),(1597,113260301246479),(1601,119853948723275),(1609,96217938935951),(1611,9298276030114432434290),(1615,788217356300238994),(1618,833266547049046158),(1622,132505379938449),(1623,100617260753031),(1626,13355929156955920621615),(1628,139104060145757),(1630,321263112565330333312722423503567937839244),(1635,9298212923639857995875),(1637,101167352037529),(1642,7600878300365559554063),(1648,114852565094406981922807837),(1649,986388934446801043),(1650,101167351849095),(1653,13356577678601401155626),(1662,842273747646120104),(1663,9150404784419448447030),(1665,13872496542763753201720),(1666,6715403041492127555638),(1668,101167352037511),(1674,824256600089084042),(1680,120410617364555),(1681,8523238036351483216022),(1684,1139513522210095258),(1700,11437526291494759424041),(1706,131951059410991),(1708,109412398870107956040917039),(1709,594274089419844137426158207116),(1716,1842038771873669164),(1724,1751932692720738310),(1727,1751930493697449994),(1734,891425031574052344718489354278),(1738,1823983689688825871),(1739,1085491220019667089),(1748,66497856833793073716871316),(1767,62870046285209169762017416),(1770,8634098644228005576842),(1779,108203104088588605979025455),(1795,111225787635561995961163824),(1801,65893320078456071998587026),(1802,11585118260681968443421)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c439c84430079 0x29c272802703c2 0xac12384f5015e 0x78a037c06f00ee) (w 0x1ba41b540778dd2 0x13d40f440af80de 0x2272057c06f015e 0xb3c43540e78cfe)) (q (w 0xfc42ba87e281f3 0x2254239802707ba 0x2bc41584f910a6 0x6cc07b84e900de) (w 0x40447785090892 0x310441581e1023a 0xc207dc06f015e 0x21ac63d83d3047a))) (q (q (w 0x197c12e82d10c76 0x13c35481030296 0x225c443882b03c2 0x316c6208067112a) (w 0x13e314883c8063 0x1c2c149818f0d8d 0x17b41b482510672 0x16bc43a80650be2)) (q (w 0x228c44d80b30b7a 0x2294064825c81ff 0x9a4298886b00fe 0x5140a0860f0e2e) (w 0x2b0427488750216 0x18a4027889d0956 0x11cc01883a101fe 0xf9444c8897110e)))) (q (q (q (w 0x32b444f88530056 0x240338041112a 0x316c620802701f6 0x13ec451850909f2) (w 0xc603780af1056 0x225444b862901cd 0x13e401883dd07e2 0x2bc015882b08e6)) (q (w 0x20ac277802700de 0x23ba018c06f015e 0xc44158c5b091a 0xfd41a4404f80de) (w 0xc4027849303d2 0x874665403180de 0x198c6f3832910ea 0x16bc47b83590cd6))) (q (q (w 0x227c3f087e70b7a 0x3ac44e859b10d6 0x18ac31986250b4e 0x285a027c8a31136) (w 0x14ac2af877b1756 0x16440d980650b06 0x227408084c101ee 0x1384029862b0012)) (q (w 0xf6c03a804f0956 0x310444388971136 0x78427a84ef09f2 0x1bc0af802b004e) (w 0x13c03b882a809f 0x282027c06f02be 0x108c44c407780de 0x19b4014889a8193))))) (q (q (q (q (w 0x39e452859d1146 0x195c1bf856d1131 0x290c44e859104b6 0x228c33687151432) (w 0x225444d88a501ce 0x221c0158897009e 0x31e444c40e7815e 0x18ec06940fb8b7a)) (q (w 0x32f422883bb0d12 0x179c13b85f510d6 0x22742c8840f04b6 0x225444b888703c2) (w 0x3fe6208c5b00ea 0x157c07f860d0f95 0x39c27784f911de 0x310444d87151486))) (q (q (w 0xc4037802b015e 0x1d12057c077009e 0x71c44f40e7823a 0x1144306860b114a) (w 0x214a07fc8a3083e 0x23bc07f889d0c92 0x19c44d80650ef6 0xc453584ab18b6)) (q (w 0xac44b8887034e 0x1dc0738009112a 0x2bc1b58027009e 0x1c0443540ff80de) (w 0x33c168863b00fe 0x19c081813f01ae 0x197c0a280ce824f 0x4a443a81270366)))) (q (q (q (w 0x226c004806701fe 0xc401381e118b6 0xac0d3806f06d6 0x13c03b80af01ce) (w 0x297a027c07709ea 0x13e027806f09e6 0x31ec34a82250cf5 0xa6c1d287e110a6)) (q (w 0x16c437d85a705a2 0x21ac05d80d3089a 0x13ec451866d0c62 0x229403a862f034e) (w 0x7842af83db110e 0xc4037802b004e 0x13c27780070276 0x132425a40778a56))) (q (q (w 0x290c0d481c90bce 0x17d403287150ef6 0x2274216840f08a2 0x36400385a104aa) (w 0x2be44a889702aa 0x2ec45286111ab5 0x1cb443a89950192 0x9c0f085f5055a)) (q (w 0x7c436840bb8742 0x19434187690ef6 0x21ac4ca838881ff 0x2ec228840901fe) (w 0x13a444a83dd015e 0xe8444388971146 0x55407b80f5179a 0x6cc0dd84f509f6)))))) (q (q (q (q (q (w 0x13e41ed807700ea 0xc4037802b03c2 0x13c277811d000e 0xdac03780a30202) (w 0xb8c435407780de 0x197c2c340a39476 0x31040f086a90376 0x11e430240af98b6)) (q (w 0x214c44c857508fa 0x7cc2078999095a 0x55443580ff0e2a 0x13a40d8863107ba) (w 0x14ac0f081450296 0x2294336862f112a 0x228c62084f90abe 0x2c205dc4f509f6))) (q (q (w 0xf941df84630026 0x1c2c1ee88531132 0x6c40a0806509d2 0x1fc04d865f10d6) (w 0x69c20c80bb019e 0x2bc295862f112a 0x13bc027803103c2 0x13ec451802b112e)) (q (w 0x9c03b800900ce 0x1bc27a8c5b1882 0x157c5db88a4815f 0x227205dcc410a56) (w 0x27c2fa860d1482 0x266405d84510aaa 0x221c0f087151486 0x27e62d8c4100ce)))) (q (q (q (w 0x22742fa82d10f81 0x69c31484510aaa 0x197c44a886b013e 0x1fc27e80590136) (w 0x225c443804f0062 0x13bc27c83db0056 0x2403384fb1146 0x316c620802700ee)) (q (w 0x2bc1d0806f09ea 0x17d4051861a8137 0x22740aa8451081e 0x69c314852f00ba) (w 0x316c6208067112e 0x17d406440a3912a 0x19c02e84508177 0x21aa02ecc5b1882))) (q (q (w 0x2efc0d58631013e 0x229405180bb00ba 0xdc0a582a716fa 0x18bc06780d3112a) (w 0x19c05783a10136 0x225c00483db1146 0x13ec6208c5b110e 0x1dc27a84ef09f2)) (q (w 0x1bc015802703c2 0x1bc050804f0062 0xffc02c8dce8057 0x79c5af80090072) (w 0x12f4041873b0a36 0x20ac01381e102fa 0xc60158c5b1882 0x18ac03381a7036d))))) (q (q (q (q (w 0xe601581e102f2 0x1ca40ba81010ba1 0x20ac01580270012 0x5e45f8404f9882) (w 0x1760158c41009e 0x1b84387811303ed 0x1d0438f8721068a 0x102c149827f07c2)) (q (w 0x89c38085b50162 0x18a4435807f1136 0x4ec0f0879b00c2 0x10405e81991056) (w 0x177c62d8c4100ce 0x1bc20f88ee80df 0x86c01b805d05da 0x18ac1da83b1112a))) (q (q (w 0xc4415837d0072 0x1eac43a828b18b6 0xac620804f02f2 0x69c22888ee8073) (w 0x1c013806109fa 0x13c03381790062 0x316c415802b1882 0x26641b1889880bb)) (q (w 0x17423987090ec6 0x227444b889f0c36 0xe8444a807f0072 0x1aa41dc88a5076a) (w 0x9c03084fd034e 0x19c0bc8031000e 0x31040158c5b009e 0x32b417380d680bb)))) (q (q (q (w 0x41410d803700ba 0x1aa403683b50762 0x78403084fd034e 0x1c018882b004e) (w 0x13c033802b02f2 0x6c202ecc5b1882 0x2292030c1030762 0xe841dc803b0dba)) (q (w 0x103c2cf86a9012e 0x41448e8895034e 0xb9c239889f1102 0xdc4fc80cf05a2) (w 0xa1c02b886b0436 0xc444b826d0506 0x19c0308039113a 0x3104027817918b6))) (q (q (w 0xee0f0802b1056 0x109c48e81051101 0x14a036c037019e 0x13140d3810514ee) (w 0x86c1da81b70362 0xec02e805900da 0x5e4033803900c2 0xac0f08031009e)) (q (w 0xc662d8c411056 0x240bc82830739 0x78403983b50db2 0x3104415802b004e) (w 0xe74015403998b6 0x13e173842e8077 0x121c0ea80bb112d 0x13c44f84af113a))))))) (q (q (q (q (q (q (w 0x13e427d88ef1146 0xdc0bc803103c2 0x316c41580390436 0xac1dc88a50742) (w 0x5e4030803b1882 0x784015882b1882 0xee434288a48063 0xffc1ed84450d52)) (q (w 0x11cc440889f020a 0x227406782d105ce 0xc4145805713f2 0x5e4030821b006e) (w 0x3104415802b03c2 0x2312018c03918b6 0x86c01b81ed04be 0x5d408080610366))) (q (q (w 0x9c0f080310012 0x316c620882b0056 0x310462d886f0072 0x227a018c0b71056) (w 0x31140c181db003e 0xde015803103c2 0x78401586f10061 0xde01b8039804e)) (q (w 0x26401dc54f0e71 0x60c3cf81d90246 0xac01880370072 0x136c267403783c2) (w 0x7841e4846b0246 0xdc0158031004e 0x9c444829e804f 0x7840158031006e)))) (q (q (q (w 0xae04786e2804f 0x2252018c60d0f59 0x85c01e40378b6e 0xf60498bf28073) (w 0x1602027c4bd1069 0x1192007c00f0022 0x21aa025c0490096 0x62c47940538502)) (q (w 0x2054198833e80b3 0x8740328769113e 0x264c4358d55057e 0x11540d4405d8816) (w 0x165c36d40618c86 0xb443f899d081e 0x2ca2036c0650e16 0x1cda037c4c90002))) (q (q (w 0x1f8a039c3011b2a 0x35fc37140778d1e 0xf9403b8894811f 0x2b2049c0270c5e) (w 0x8b204cc36f0aba 0x24d437b824b0026 0x31ec193816502c2 0x6f419a87e300ee)) (q (w 0x102c4c988950b42 0x188c2db889e8027 0x18bc01388951132 0x26e0aa808280ef) (w 0x17a404fc58f0cc9 0x9cc2ea85ff0cd6 0x141401e85148143 0x45408986e6807b))))) (q (q (q (q (w 0x4c44e40a3807a 0xaba009c629110e 0x9c00940ad8a8e 0x1dcc2d440138c5e) (w 0x20a41058814815f 0x2c60ab83cf0c32 0x20ea05bc0af10e9 0xb6a058c0b1040e)) (q (w 0x14fc320843300fa 0x1c4c3c284770e62 0x1324226835d1ad2 0x38543e283a50752) (w 0xedc17785f7162e 0x2dc05880ad114a 0x15e4049850d05f2 0x2274451888700ee))) (q (q (w 0x1fcc3e18875112a 0x1943b4870b0b4e 0x102c37980eb06f2 0x188c44f80130c52) (w 0x2b62c2881480fb 0x55c1e783c31052 0x26610480988163 0x26440a809b0aed)) (q (w 0x221c2a380b11076 0x1654340409990ea 0x145401e83850f3a 0x13d443a8773016e) (w 0x227c03e8099114a 0x2254032870b0c46 0x24c2d08887113a 0x18bc00980770c52)))) (q (q (q (w 0xdc40d14013804e 0x14203ec86b007b 0x165c05240518cd6 0xbc00684650bce) (w 0x179c55f84390a76 0x266301886a8127 0x16ba04dc4ab0e39 0x1bf44e080b186b2)) (q (w 0x17a205dc37114d6 0x1ce205ec2730bfe 0x82419640c987a2 0x10c42fc863c819f) (w 0x193c2dd869481af 0x1f665a807c81ef 0x2cdc03e829b0f7d 0x228c4438b5309ba))) (q (q (w 0x1f9c12687151486 0xc7c009889b01d6 0x1454047871080fb 0xb2c0268383052a) (w 0x3ac3f3824d0bce 0x10e433c40ff863e 0x3fc14d87bf0862 0x221c18f807d0276)) (q (w 0x93438a8a431146 0x4c44d80eb0fce 0x5545ad83e480fb 0x9dc38b810182c6) (w 0x1374295803d10d6 0x228c443801316a6 0x149c1f24103913a 0x4940d1410582aa)))))) (q (q (q (q (q (w 0x137429581050a02 0x32d42f3886b0812 0xd7c38a8a43110e 0x4040e7411d913a) (w 0x3ba080c887052e 0x4043df867105e6 0x47426e852b166e 0x2274126807d0206)) (q (w 0x228c443862106be 0x3ac3f386371136 0x1c54521840b0de6 0x43c1e5407d8026) (w 0xe0c14a85150426 0x179c16580ff009a 0xc7c07587e7049a 0x40e4a586c081ff))) (q (q (w 0x1efc21c8435157e 0xc7c07f85f50536 0x1943bd88a50742 0x1f9c12687151486) (w 0x151c082411d81d6 0xbcc022412587ca 0x49e28a85f101ba 0xf94092809b0f19)) (q (w 0x474093812982aa 0x18841af889d049a 0x226c443807d1132 0xde43f38637114a) (w 0x4c38a8a4301d6 0x84c2e2869c80fb 0x3433880df0dca 0x145409c80ef0cb6)))) (q (q (q (w 0x1341c1829506fe 0x226c44385e70596 0x19438585a70fc2 0x1c5452180eb06f2) (w 0x1372026c89d06be 0xe8402685f51972 0xf4280404d914a 0x102426e852b020a)) (q (w 0x221c65a85e710d6 0x22741af87151486 0x55c2a9883a807b 0x221c0e7810107ca) (w 0x150426387ca8203 0x2294443816902ae 0xbf4052411d8a56 0x17b42f88139001a))) (q (q (w 0x1ef43ac811d0a2a 0x40426e8b370c12 0x221c026803d0bea 0x19438586371146) (w 0x1c54521840b0de6 0x2274009835f00fa 0x225201ec8a50c42 0x19ac312897b0dae)) (q (w 0x226c165837f01de 0x1361d0889d06be 0x1e203ec1031149 0x143404985e50c4a) (w 0xe8402685f500fa 0x1943bd8637110e 0x4c1af87151486 0x22644528621113a))))) (q (q (q (q (w 0x4a4443404d807a 0x1c5452180eb06f2 0x24c38b8c268127 0x227401e8899009a) (w 0x4c443862106be 0x16dc079403d914a 0x13601e889f1132 0x156440a820908cd)) (q (w 0x18ac44a848108ae 0x13401e889f114a 0xadc0d2409388e6 0x296032870b0272) (w 0x10844af89531129 0xf940ab81251076 0x11cc04989df014a 0x16f44438b610c7a))) (q (q (w 0x1f0c44d88a3113e 0xf407587e70b4e 0x24e452804d0026 0x151c35d84d30f95) (w 0x2960aa83e50f1a 0x3ce3168c7b10d5 0x17d405281390c56 0x22940de804d0126)) (q (w 0x2602026c0650e16 0x24e44f8cb51516 0x154c361809b0209 0x5541f281571076) (w 0x290c0758379110e 0x8844c0409b8e2a 0x144c02382fd05e6 0x296229889b02c6)))) (q (q (q (w 0x29605282770325 0x221c04985fb006e 0x169c3e187151486 0x226c44f85bd0b56) (w 0x26c09c80eb0fce 0x1c2c452835f113a 0xb4404c409380ca 0x2665b08cb50596)) (q (w 0x132405d877300d9 0xf7c5c4886b0b0a 0x225463d85730632 0x1c5452180d70ef6) (w 0x5c2d387c3037a 0x1f9c44d85bd0b56 0x194385813901d6 0x227404d85150216))) (q (q (w 0x17ec052889706be 0x26c09c807f0132 0x16ac10e80650e16 0xd7c07587e70b7a) (w 0x169c3e187151486 0x5e44e88871136 0x19ac093824d0d2d 0x151c03e86bb0742)) (q (w 0x2642fa80170a1a 0x4e403f80931132 0x1a6c2d5821d0136 0x290c026835f113a) (w 0x1f0c3f0870b0fce 0x19407587150b7a 0x229401e889f0b4e 0x4c44d88a3110e)))))))) (q (q (q (q (q (q (q (w 0xea43ef8694802f 0x1abc49e85390a6e 0x1f8433688870b62 0x227a01ec5a70fe6) (w 0x19b444d86210052 0x13600988a3002e 0x46c34a85370fbd 0x1e2444d803d0bfa)) (q (w 0x1fcc33685d50fc2 0xf644382f30b4e 0xe0437d84c909cd 0x309a036c16902ae) (w 0x189409c81bd18f6 0x25444e803d00da 0xd7c2c1889b0fc2 0x1fcc336804d01de))) (q (q (w 0x221c45180170b4e 0xf600980650e16 0xedc68185f701fd 0xd7c44e803d113e) (w 0x1c543f08a43009a 0x4c44d88870b4e 0x228c00b866d0d4e 0xf625e878c802f)) (q (w 0x2b5a026c5530105 0x2c4534406d8882 0xd94004407d897a 0x24e0cf8055097a) (w 0x68c068800b0dcd 0x225434781a48133 0x1943bd8060814b 0x292030c895005e)))) (q (q (q (w 0x104a052c62b07ca 0x1840468a9301be 0xbc00688950632 0x169c3c488970a76) (w 0x29431280650ef6 0x18644388a307ca 0x184058c483113d 0x228c00b86cf0d4e)) (q (w 0x1ba030c0131136 0xc645c4808d01be 0x3444e83e5112a 0x221c44b853b005e) (w 0x112006c0650ef6 0xd8408686bf0742 0x16bc414866b0642 0x13c44bc84f50052))) (q (q (w 0x298a022c887113a 0x19c43a842b0622 0x13d4069877300ea 0xb4406088150412) (w 0x15fc41d8b6108e6 0x11445280a90bee 0x34312889f0b7a 0x1dec37980611132)) (q (w 0x102c03f87c30fe6 0x14ec01785a700ca 0x225c1f280a5113a 0x226c4518887002e) (w 0x28c43a402f8026 0x11645280d10132 0x6f425e80f301c5 0x225444f8017005e))))) (q (q (q (q (w 0x18631588990c42 0x18401780171011 0x20ec026804480c3 0x5540ab816502c2) (w 0x1162d38789110e 0x13c35386270161 0x228c022868f10d6 0x166c00b802f1136)) (q (w 0x3c2022c01300c2 0x11444a804d8126 0x4c2cd8017005e 0x152441d404580c2) (w 0x19e0aa81570a4a 0x21ac313807d113d 0x19c28a868f0216 0x226c44384bd01e2))) (q (q (w 0x11444c804d112a 0x228c01780610b36 0x4e0138013002e 0x1aea00bc03116d1) (w 0x19ac2558ad71716 0x2d6a017c6570cb6 0xf741f380cb0a96 0x16ec1ee88228063)) (q (w 0xafc3f580c5043a 0x1fb42608314808b 0x132c259404d869a 0x277a030c65b0cae) (w 0x45411585050022 0x4e2008c0eb0fce 0x1c2c06e831d00e6 0x19441987170a2a)))) (q (q (q (w 0x44c58e83e280cf 0xbc450a406f822a 0x14141a2809105f6 0xd0a039c0eb12c6) (w 0x89c04883450606 0x1b9412140438086 0x16d438080490526 0x12608981150386)) (q (w 0x1d04166804300c5 0xa643a740438e1a 0x166406085b480c7 0x2fc14e407584ee) (w 0x1f648f89350752 0x1bda031c0631969 0xe8c1d3815b0056 0xbe435b843b0aa2))) (q (q (w 0x158a015c40b1326 0x14ac08d408d897a 0x12f42cd844b0822 0x185c078409981e2) (w 0x12ac6908464814b 0x2a607583790cb6 0x21aa05fc22f10d5 0x8c443540c18512)) (q (w 0x2d615980b481a7 0x21aa06bc2b30519 0x8ec43540e3850e 0x3fe159863481e7) (w 0x21aa080c2c910d5 0xacc4fb41038586 0x436159890e820b 0x2d0208dc7e910d5)))))) (q (q (q (q (q (w 0x324c435411d8566 0x49e4fe886a824b 0x21aa094ccaf10d5 0xacc402413b9a0a) (w 0x4fe1598570827b 0x14ca0a0c2b3070d 0xacc25141458566 0x546410886a8297)) (q (w 0x27320a9c2b311c1 0x345443541598566 0x4be159812e82b7 0x1d820afc2b30c8d) (w 0x263c43541618566 0x5a6237886a82cf 0x2e20b7c81710d5 0xfcc43540b98566))) (q (q (w 0x5de64f886a82eb 0x1720bdc1bf10d5 0x2ec435405d8566 0x5f61b8886a8177) (w 0x1ada0c7c79110d5 0x2861d480a105da 0x16da0c8c1a716b1 0x4c4294197804e)) (q (w 0x227c0cb88948333 0x18ac0d4c899032f 0xea0d7c6210357 0x11ec19e41b183fa) (w 0x1f846818c530367 0x163c20587410b4e 0x1f9c2de82270b56 0xdcc44a41b581d6)))) (q (q (q (w 0x6d45a984ed0b0a 0x226c44f82270b7a 0x4640bd41bb866a 0x13d45a941198562) (w 0xcd4443889b036a 0x5ee2ce81a5035e 0x228a0dac1bb110d 0x1f5c0d3417b82f6)) (q (w 0xdc44f4017802e 0x13cc0d541bb9132 0x2fa42ad417b82f6 0x16fc48541ab83fa) (w 0x71624e8894837f 0x22943be848f112d 0x7260fd8814838f 0x18840bd41cd9076))) (q (q (w 0x7e408c417b8c52 0x7ec1844119850a 0x75633b84dc839f 0x102c22f87410365) (w 0x75e0e388988367 0x6ea0eec0f1112d 0x5cc06641e18326 0x9c0f040cd82aa)) (q (w 0x151c1af802e83c3 0x7840bd80eb06f2 0x15fa017c88705f2 0x28c3ae84770b7e) (w 0x29ec1728673081a 0x214c44e835f072e 0x226c452889f112a 0x5ec38a8a43066a))))) (q (q (q (q (w 0x28e0c9802f110e 0x10342bf82d9037d 0x19d433984810c0e 0xe5c40a80bd14f6) (w 0x227c44a889d06be 0x1c54521889b114a 0x64c05180cd02d2 0x5ec19a8887005e)) (q (w 0xf7c485402f83c2 0x228c55682230ce2 0x17ec2fc84cb09e6 0xd7c1cb86d70cb6) (w 0x226c44f8895113a 0xde417c87e7066a 0x91c2ac40a381d6 0x5ec05140bd8406))) (q (q (w 0x64c443802f03c2 0x225c391889c805f 0x226c452889f112a 0xbe013802e8147) (w 0xfa42cc86391969 0x226c44f889d06be 0x102c4c98887066a 0x1c5452180eb0fce)) (q (w 0x1f8c017c02f02f6 0x154c02886be819b 0x1bd445283a11076 0x9dc21d86b702ae) (w 0x227442982f905de 0x102c3798887113e 0x7120b4c17b019a 0x1e2401788990c5e)))) (q (q (q (w 0x25ea0dfc89f0b4e 0x2052028c54700a2 0x225c1558417019e 0x6fc317889500a2) (w 0x9dc21d86b70742 0x1da4017889f113a 0xbe40bd80cd00ca 0x148c44b402f910e)) (q (w 0x1f14295850f0956 0x1462048155162e 0x6ac3d187331129 0x17ac0df80511146) (w 0x1f1c13b843b0bee 0x1f0c44f889d114a 0x102c37985a70fe6 0x1c5452180eb06f2))) (q (q (w 0xbe40b4817b019a 0xbe013802f110e 0x1fb402683250c01 0x146017817b066a) (w 0x226c44c84831145 0x9c44f802f0d4e 0x60402a8a08819b 0xcd40e781d50132)) (q (w 0x25740cc80cd005e 0x26644c817b00ca 0x262066c2d71691 0x18bc2cd4099804e) (w 0x6ec0bd809900a2 0x2c3c44a4099804e 0x226445181930b7a 0x227c44e889b114a))))))) (q (q (q (q (q (q (w 0x5ec04c85a70f86 0x10242d640cf8fc6 0x17dc2bf80fb0bd6 0x226c45288a30b7a) (w 0x1f9c20589930f86 0x227c38a8a4301d6 0x2642d3889d04ee 0x3ee067888702f6)) (q (w 0x229445180a1123d 0x227c44e80fb0b42 0x1c543e187f31486 0x221c01780cf0b4e) (w 0x75a050c17b0132 0xcd42cd819301e2 0x1f8c04c817b005e 0x20a408885ee819f))) (q (q (w 0x105404184fb02aa 0x33e01380ce81f7 0xb4c109875b09b9 0x70446e8c5d05aa) (w 0x102c34087c30de6 0x17dc44c889b0b4e 0x9dc44f8099114a 0x5ec44e8887019e)) (q (w 0x3ec034889682d3 0x18bc3be8c7b022e 0x22640678169037a 0x5ec04c80a1114a) (w 0x45a034c02f110e 0x22543be88f10392 0x5a403488530c5e 0x5ec44e889f110e)))) (q (q (q (w 0x33c44c8099114a 0x39c7094069804e 0x464100808d0246 0x4c42987e309da) (w 0x2665a985ae811b 0x228c3f1889b011a 0x1a4017889f066a 0x22046c06909e6)) (q (w 0x64c56e818f117a 0x5ec10081190562 0x226c04c8069110e 0x4c42988a3113e) (w 0x13cc04687e3066a 0x13cc034408d80d2 0x6744a540998332 0x33440a86e9028e))) (q (q (w 0x228c0da862f112a 0x15e4443889f113a 0xdbc3538099011a 0x264c034817b005e) (w 0x2d8403e40a18816 0x9dc6aa8815068e 0x23f40ee407d8bee 0x102403e84e5112a)) (q (w 0x35642fb858f0bd6 0x1a401788a3114a 0x1fcc3e186130132 0x1c54521840b1326) (w 0x169c44e8277113e 0x221c19a817b0142 0x32d444e407d811a 0x163c2818a590bea))))) (q (q (q (q (w 0xbc44380510cfa 0x1f438a8a4300d2 0x1622028c17b011a 0xfe4242808102ba) (w 0xbdc29e89350c7e 0xd1c40a87170d66 0xf343e3883b1aaa 0x26403481ab09ca)) (q (w 0x264c2d387f30f86 0x17ac204840b0de6 0x22942fb888704ee 0x290c44f889d00a2) (w 0x5ec046807d0e2a 0x1f1c23d84a48103 0x225439987a3079a 0x22946ac858f0102))) (q (q (w 0x1a4443889f113a 0x1bcc2d387c3005e 0x1f438a8a430816 0xbe028817b011a) (w 0xba028c2010ea5 0x18940174069984e 0xac4fd883a80fb 0x4c429807d112a)) (q (w 0x228c20587411a92 0x221c17c843b02aa 0xae0bd889d00d2 0x2d4c62982270211) (w 0x1d0444383350056 0xae01780690816 0x225c44e80fd0681 0x225459683c68103)))) (q (q (q (w 0x225c40a80810c5e 0x221c19a80a503f6 0x1943b4801310a6 0xbc034817b113a) (w 0x2252046c8990056 0x225c040862f033a 0x221c0178335014a 0xac0bd889d00d2)) (q (w 0x89c0d9402b811a 0x188c046c59b1136 0x6c42a8883a8133 0x286205874118a6) (w 0x2d4c05080a50101 0x1a4015833500a2 0x5ec44e801310a6 0xba009c02f110e))) (q (q (w 0xff2009c0130c46 0xbb404f402b866a 0xe842fa86b7196a 0x172a028c6bf0d76) (w 0x1f5c2b240819672 0x9dc1138062813f 0x1f9c44e889b06be 0x18e07587151486)) (q (w 0x1a444386a702f6 0x1dbc32287fc8143 0x1fb402683250646 0x5ec19a859b0142) (w 0xbc3118013005e 0x228c16280ee8027 0x1adc3558cb4809b 0x2274077835f00c6)))))) (q (q (q (q (q (w 0x221c17c87151486 0x32031c17b00d2 0xcd4429807d01e2 0x36031817b0b36) (w 0xae0bd80630055 0x123c60680750399 0x1bcc4c9802b112e 0x3403488870816)) (q (w 0x229444d817b113a 0x352009c8990026 0x80c44b86ef080a 0x2cb407e84a11b2e) (w 0x4c312807f112a 0x9dc2cc85b505a2 0x264c017889d1136 0x1a4443817b0816))) (q (q (w 0xbc3118027001a 0x29ea009c875001b 0xae44e88a506be 0x1b3c44c402f913e) (w 0x1540cf800880c7 0xa8436a8aec80d3 0x2cc40a80758262 0x226c4518899145a)) (q (w 0x3d4086407d913e 0x64c09a89390a86 0x29635681948143 0x28600980a10331) (w 0x29c6aa834f0579 0x66431580a100fe 0x2860c9840b1326 0xca40b9821d0319)))) (q (q (q (w 0x227444d88a3026e 0x3ac3f3862b113e 0x2840098131160a 0xbb441940a18332) (w 0x4d449c854302aa 0x22744438199019f 0x35600981930c56 0x39e03f80a70da5)) (q (w 0x2c1404980a500f9 0x35400180050262 0x102c3e1899301ce 0x64c443889d0b4e) (w 0x4c0cc862b0b36 0x1f631786250142 0x1454176810b0a85 0x22944b5809b071a))) (q (q (w 0xd3c1af83ed0e2a 0x221c44d8853113a 0x96444f81930c56 0x1a2049c01300fa) (w 0x1a62cd807d04b2 0x221c44e83e500cd 0x4c0348193001a 0x18bc42980930c56)) (q (w 0x33a033c625004e 0x964033889d01ce 0x1f40c9840b1326 0x18bc443862b0026) (w 0x226401b80678c4a 0x26240bb4037913e 0x3cc37e8135087e 0x19c0be81350fca))))) (q (q (q (q (w 0x152c4898c1480d3 0xdec147812680fb 0x10fc034409394ce 0x1a60cc801300ce) (w 0x19c44d80bb1145 0x1a40cc8013026a 0x13cc01b4069913e 0x13cc0cc406980d2)) (q (w 0x24a050c0370137 0x315c404880d065e 0x12f409a84f514d2 0xdc033800d10ea) (w 0xdc27980a100d2 0x2409886ac801b 0x7f42348167024a 0x198c33580288127))) (q (q (w 0x24c15583190956 0x221c44f889b1146 0x19c032877b0b36 0x2840068013034a) (w 0xdc279803700d2 0x2e42d280c4801b 0x338c4a284988053 0xa435e40698406)) (q (w 0x2292014c815165a 0x29628b8093817a 0x284101814515dd 0x2ee01b800d0026) (w 0x227c44a80291135 0x25fc3b380bb00ce 0x1f8c006c00d0c26 0x225c67080928053)))) (q (q (q (w 0x221c0b680691076 0x2cb402240939146 0x24c022cd55102a 0x340cc8013006e) (w 0x1f240328769112a 0x1c544cc861312fe 0x272049c0670052 0x5b403488970c52)) (q (w 0x205406680c2813b 0x184c4bf8093013a 0xa40cc8013006e 0x19c44a8887001a) (w 0x29444b4093913e 0x221c3d180691076 0x340098037008a 0x1f24032877b0ed2))) (q (q (w 0x26644b5861312fe 0x28401480930e2a 0x225a022c067112a 0x20543d18069033a) (w 0x114314889d019a 0xdc0068887112a 0xa4049861312fe 0x227c00980a100ce)) (q (w 0x13ec0cc400d804e 0xde613800c8053 0x1334310835f0ca9 0x3442a084791082) (w 0x200c3bf856909ba 0xf946bc8bf31432 0x43c0aa816502ae 0x1c540e5895d0216))))))))) (q (q (q (q (q (q (q (q (w 0x19409f868f003a 0x226444a8887001a 0xa4414806718f6 0xa6429809b006e) (w 0xa4022c6230019 0x18840064029804e 0x87437b89228127 0x221c00681350fca)) (q (w 0x1f9422d856a8137 0x225409a812f0136 0xd3c44e816300ce 0x4c049840b1326) (w 0x1160228029006e 0x329416e849103a1 0x4d425e8a6918ae 0x19c0148013001a))) (q (q (w 0x11fc3294093808a 0x22640d18075102a 0x4c04988951146 0x32d203ac0670052) (w 0x3dc34a85f50b46 0x12ec02884950cd6 0x3402280670a8e 0x1f1c17681e480a3)) (q (w 0xaf410e82d100a2 0x2cb41a7889d0582 0x1a8403388871136 0x1bcc2d387e118aa) (w 0x264c45186131472 0xa431080690816 0x4c022800d184e 0x3f4613405180ea)))) (q (q (q (w 0x221c44a8897113a 0x144006862100ce 0x146013800d0c46 0x4d425e82eb14d1) (w 0x34033862318aa 0xa4009804500a2 0x225c31180fc8027 0x225444e80370026)) (q (w 0x343108067110e 0x2362009c37d001b 0xa646a88cb07da 0xe7c08d851d0851) (w 0x233201bc00d17f2 0xc1400640458b22 0x19e185800c80a3 0x32034c3b30019))) (q (q (w 0x62c00640758182 0x26e0c4800c8127 0x3204ec1870019 0xe5400640a18306) (w 0x2ee1c8800c814b 0x32060c1790019 0x5fc00640c382e2 0x3361cc800c818b)) (q (w 0x32067c39d0019 0xee400640d18736 0x39e1cf800c81ab 0x32078c30f0019) (w 0x38c006405380a6 0x3ce186800c81c7 0x3207ac38f0019 0x26c400640f78506))))) (q (q (q (q (w 0x3f64a1800c81f7 0x32086c72f0019 0x46c0064105820a 0x45e08e800c821f) (w 0x3208cc01304f9 0x3114006411b975a 0x49667e800c823b 0x32093c1a10019)) (q (w 0x34a400641459a46 0x4f609e800c828f 0x320a0c1410019 0x52c006415791e6) (w 0x576436800c8297 0x320b1ca230019 0x5440064165875e 0x59e444800c82a3))) (q (q (w 0x320a9c1530019 0x206400641698e8e 0x5c6343800c82db 0x320afc15f0019) (w 0x5840064173904e 0x5de2b3800c82c3 0x3202dc05b0019 0x640064179854a)) (q (w 0x5ae0b5800c8033 0x320bdc8310019 0xb84006417d8eee 0x606395800c82ff) (w 0x1cd20c1c3130019 0x136400641878026 0x62e348800c8313 0x32063c0c70019)))) (q (q (q (w 0x5bc006418d97f2 0x63e261800c82df 0x320bac1750019 0x266c00640338066) (w 0x666482800c832b 0x3200fc01f0019 0x94006419d96fe 0x67e4d4800c804b)) (q (w 0x320d0c4ff0019 0x4c05541a389aa 0x3602c800c8157 0x10a024c0130091) (w 0x154c1a540138026 0x196a021c0d50342 0x44c06e80df086e 0x3762db889880b3))) (q (q (w 0x3a42a58bcb132d 0x1fec07c40df9306 0x1fc09c885281d3 0x132089c40b0e1a) (w 0x3422074c11301d2 0x4a4004411386b2 0x6ae61381e08343 0x10dc4428cff0ca9)) (q (w 0x21e04388ca8363 0x21c3368cc71199 0x184c51c80a2810f 0x6d633b8a888367) (w 0x93a0dec18302e9 0x6fe6bf806f0f4e 0x2aa0dcc55f0371 0x2ae207859107ae)))))) (q (q (q (q (q (w 0x10c08d41c1805a 0x1d457b81748087 0x46c0d280368237 0x149a01bc193021e) (w 0x1120bac54708c2 0x34417680a90f8a 0x227401483b70742 0x5d461380eb06f2)) (q (w 0x1d421484ab096e 0xdc002817b04da 0xa60d5810f0326 0xde0d584590105) (w 0x309c35d806d0a4d 0xa401b40458a8e 0x1b607a87f88053 0x28e4041c0791139))) (q (q (w 0x69413680a98c26 0x2272087c0290326 0x225c44d88530382 0x43c0bd80d9112a) (w 0x28e403287690e16 0x64c01481a50c26 0x43e09d82a281b3 0xc62033c067028d)) (q (w 0x19a444b84ab007e 0x1943bd86a701ea 0xddc2c5820c8277 0x13d42eb855909be) (w 0x18741ea8447089e 0x69c09d89490d82 0x64c07180050b36 0x1d42cd81bd01a6)))) (q (q (q (w 0x19c10d81ab0052 0x214c081805301b2 0x21e4087888480cf 0x43e37586648207) (w 0x127c28240f581ea 0xa440e183188277 0xd42eb826b06b2 0x2bc032877b0eca)) (q (w 0x34c03a81ab0276 0x54406882ed0206 0x20d425584b901ea 0x64c0de826d113e) (w 0x36403a859b00ce 0x27bc12040358052 0x2174432885510ae 0x226c70388a4815f))) (q (q (w 0x169c3e1889f1146 0x2bc01a82d1113a 0x9b401480670326 0x2b201acc2700ea) (w 0x225441d80b70d6a 0x214c44f8897113a 0xa4c08c406781aa 0x103c1208b610b2e)) (q (w 0x225401680110bee 0x225c44d88a5113a 0x19438585a70f86 0x214c0c98875113e) (w 0xa40d581a500ce 0x33c07382ed1146 0x4661380350326 0x21d2014c10f0199))))) (q (q (q (q (w 0x5540d58515093e 0x13cc01388530022 0x99445240118356 0x227444a88971076) (w 0x460198010806b 0xbb432d80870759 0x5d421481290956 0x9140d580e30236)) (q (w 0x4401b80eb06f2 0xbb4022804c80cf 0x19c0c680e70d1a 0x64c0d58037048a) (w 0x1b40784037834a 0x2fc0ad404580a2 0x4402281470436 0x1160718053034a))) (q (q (w 0xdc0d281930151 0x1f4c07a404d84da 0x4402680f102e6 0x11602281a50b36) (w 0x42c42987b10a29 0x1e0c07c404d804e 0x2fc02686fd0c96 0x33c07380f3024a)) (q (w 0xdc0d586a70302 0x64c008804502d2 0x1340d98168809b 0x6940c98037008a) (w 0xde0d584f30022 0x103c01685970155 0x226c44e8895112e 0x28e403287690e16)))) (q (q (q (w 0xda016c8530c26 0x4040ad4037984e 0xdc05280e30022 0x26c0d08010808b) (w 0x1fe2026c0370126 0x134029c0510176 0x69401b81ab0302 0x9c01640678022)) (q (w 0xb60d280670326 0x3c440d816f0341 0x4401b859b005a 0x64c051402d834a) (w 0x184c51c802d009a 0x285c0a4404d834a 0x1b65f680e880cf 0x1b40ce80930df9))) (q (q (w 0x1140aa85150216 0xdc05d80f300a2 0x13417680670326 0x9c00881a5005a) (w 0x3c43e98028806f 0x166c008802d006e 0x86a008c045034a 0x309c008402980d2)) (q (w 0x4601981ab09e6 0x42016cceb1139 0x55401a40118fc6 0x4431585ce8067) (w 0x12409c403784da 0x31ec44d8875008b 0x214c2ef862b027e 0x44024c0650e16))))))) (q (q (q (q (q (q (w 0x1160228504809b 0x2272033c62b18f5 0x226c451887504c6 0x227c30987a500db) (w 0x1d60138011009a 0x21e08884fb1051 0x141c2e0836700e6 0x89c026889d07d2)) (q (w 0x1d4429889b10ea 0x4430987a50d4e 0x1dc4030404d913e 0x2854373872305e2) (w 0x1cc02c811500de 0x16042df85c104f2 0xfa41af822707da 0x1e9444d88a5113a))) (q (q (w 0x290c43a80758c26 0x12442987151432 0x9c008804d113e 0x3ba026c6210093) (w 0x45450a82f10ce2 0x16041b3807300b2 0x22741f482270b8a 0x214c44d88a310ea)) (q (w 0x3ac1bc86130f4a 0x44353804d0127 0x36346bf87a68147 0xd9c124807304f2) (w 0x89c00d874f0436 0x226c43a889d06be 0x1e94353863710a6 0x28c34986210c26)))) (q (q (q (w 0x11200dc0490022 0xcf2022c0650e16 0x84a039c2f106b6 0x9c42c886e50446) (w 0x11402c811504f2 0x184c3d285050b6a 0x258c113807306f2 0x1b9c2f1407381d6)) (q (w 0x16408a825304f2 0xde428287010b6a 0x1e9411385ab01d6 0x189463d40598c26) (w 0x226c45180730147 0x11c50940738022 0xb2c232800f0bfe 0x1cc429400f8b6a))) (q (q (w 0x1abc21c8840808f 0x3940c3831d0df6 0x8a400a858080e7 0x141409c804b00e6) (w 0x195c3f980650e16 0x1f8404a80eb06f2 0x189466a40738b4e 0x220c67f887f00e6)) (q (w 0x213c0d88885086e 0x3ac1bc804710fa 0x6c0248011009a 0x25c31288aa812b) (w 0x1142c88058814b 0x93450a800e80b3 0xd0c1a280e10636 0x16041fb81bf0a2a))))) (q (q (q (q (w 0x22b445885911bce 0x24404b808b0c4a 0x1a4c31b822700b2 0x3ac4b186130f4a) (w 0x16ec1f4400f8022 0x44427d882c8123 0x3c052800f0a0a 0x9c4040400f8022)) (q (w 0x20638085b504a6 0x179c2fa81430c9d 0x319442a8b1f08b6 0xfdc5d880810c4a) (w 0x27846f3874f0b76 0x3c42d885d10ca 0x3ac3d28a3906f2 0x18dc008804d0c26))) (q (q (w 0x12404a86930036 0x94c3738780801f 0x61415f801507ee 0x3c43a40158b02) (w 0xdc0c6400f804e 0xfdc037401b801e 0x1a43008092806f 0x28e403a40498d4e)) (q (w 0x227c30980eb06f2 0x1192024c8530092 0xae41ee8473189a 0x1e941948aad07a6) (w 0x21d2026c07f0c26 0x3c008801b0092 0x184c4bf82bc801f 0x126310800e8037)))) (q (q (q (w 0x9c413c821f011d 0x25fc00d82bf0a0a 0x28c02c406f8c26 0x11c34988530c6e) (w 0x4444d8049001e 0x4e2007c02710ea 0x1c2c007815500ce 0x11e429801100ca)) (q (w 0xde6f380370b01 0x2272024c3670b01 0x89c30987a5006e 0x1a3c09c808b1136) (w 0x102c38681550a2a 0x11c00788530022 0x25c44a400f90ea 0x44007862f006f))) (q (q (w 0x1662c280dc808f 0x35540888829113e 0xafc44a85050022 0x19e008840b1326) (w 0x13ec45186710d31 0x20a42d387e100de 0x3552037c5050222 0x20a444f806f00b2)) (q (w 0xcec0088111112a 0x2274317850500ce 0xc464180ca80b3 0x162018c01107ba) (w 0x214c00780470c46 0x11e007862910ea 0x141202cc629001d 0x19e0088c7b010e)))))) (q (q (q (q (q (w 0x1be0db8159019d 0x14ac0cd883b040a 0x1ccc1db8b170742 0x228c44e889f1052) (w 0x1fcc3e188a502aa 0x4e428281110b4e 0x225400880650e16 0x1640238067006e)) (q (w 0x214c00786230022 0x3e43a800f0c5e 0x17425486e91075 0x4444a8c7b112e) (w 0x23da01bc1bb0b9a 0x227c45288a30cda 0xdc2d387e11136 0x214c31481bb09e6))) (q (q (w 0x494014815e806f 0x13cc0dd40298302 0x135c0b18a02808f 0x99c0a240598dde) (w 0x6ec0c080290062 0x554193810b113a 0x1943b488950d1e 0xa601b8011001e)) (q (w 0x66c41d820900dd 0xedc58b83a10a56 0x5543f98029114a 0x228c347805d0b4e) (w 0x4444a8c7b113a 0x3fc02381bb006e 0x160a014c0370022 0xa444f403180e6)))) (q (q (q (w 0xde03486008053 0x188c014c02910a5 0x1db400e8060808f 0xd5c000836d05da) (w 0x5410e82290032 0xde408580db0096 0x3ac193868f1326 0x227444d835f0816)) (q (w 0x18dc349889518f6 0x4402384f30c42 0x3ba000c029001e 0x1b6c176899d0cde) (w 0x2a4c001800b022e 0x2574451814d0396 0xfc067400b80ca 0x32403c889704da))) (q (q (w 0x36c521800b1132 0x1a3c38a804b02aa 0x188444e835f064e 0x2e44a8011114a) (w 0x188444e835f0061 0x226c451800b0cda 0xa4007833518f6 0x600080470022)) (q (w 0x2e15a82b70091 0x18ac000c00110a5 0x19ac01f86f8802b 0x55c0778897042a) (w 0x150c00482ed00aa 0x4e408581550296 0x19438582590a0a 0x6631786250d4e))))) (q (q (q (q (w 0x83c06a80c10371 0x24083806b0072 0x50427b83d9091a 0x96400884fb16d2) (w 0xdc000800f0c5e 0x21440a807f0c4a 0x4400080150032 0x54a00cc4f3001e)) (q (w 0x154004819d0136 0x144444b401d8022 0x5542a180c705da 0x1c2c28281390216) (w 0xde42d387f300ca 0xa638a8a4301d6 0xad42838a651455 0xfb4014807f0572))) (q (q (w 0xbc44d835f0812 0x964008889f0c5e 0x1c5452185a70f86 0x54312889d114a) (w 0x5600c800f0002 0xd5200cc62f0001 0x4e4085803f0af6 0x1a9c032870b0a0a)) (q (w 0xbc005804c805f 0xca410e86a70302 0x1f9c44f889d1146 0xae4014400b81d6) (w 0x2c452802b005a 0x225c1af88990652 0x228c44e889b113e 0x1c5452180eb0fce)))) (q (q (q (w 0x18ac00e80110166 0x3c00080150032 0x16bc10e81128017 0x227444d889f0652) (w 0x1f9c315800b1146 0x3c000801901d6 0x214c0008625002a 0x3ec23a4001804e)) (q (w 0x22540da88988017 0x3e44f806512ba 0x6a00ac3ef04e9 0x86406b4019965a) (w 0x6e0a9817b062e 0x5dc00880b5140d 0x7c44f401d8002 0xa631781a8803f))) (q (q (w 0x226c43a835f0e9d 0xf64108847107ba 0x2a840088b690246 0x1f9c0d48001032a) (w 0xc5c0be802901d6 0x240bd803700be 0xae0d480010c56 0x226400480550d9d)) (q (w 0x2042015c02b0352 0x264c05c887b080e 0x29c032840b12ba 0x227c09681df00fe) (w 0xac01481a90022 0x6a40008b2f0002 0xae099873c8053 0xa407d809d0352)))))))) (q (q (q (q (q (w 0x18bc0a040298002 0x4409a8aa10012 0x6a40008259005b 0xa412c80fb0052) (w 0xa601380010352 0x18ac017c62f00d9 0xa400880eb0fce 0x3ea014c89f0376)) (q (w 0x62c000402b8056 0x77a01bc0290063 0xdc0028131003e 0x3a01bc0290002) (w 0x401b809d0186 0x2740628009026e 0x401480370142 0xbfc294400f804e))) (q (q (w 0x5ec004805f00ae 0x2e9c2ab40298002 0x89c3a7834507c2 0x1d043f3889b06be) (w 0x225444b840b01d6 0x1bf4085889910ea 0x2402081770c46 0xa400780010022)) (q (w 0x1e1c31081048053 0x44014812d0c46 0x22014c00f0002 0x3a01bc00102ee) (w 0x1ec13a40398c42 0x1060028133007f 0xc00880390035 0xfa014c029000a)))) (q (q (q (w 0x193a01fc0050262 0x192c35c83ff0806 0x4d449c895500fa 0x240c7800d0c46) (w 0x36000801102c2 0xa840ef812b03b1 0x3c021800d0262 0x3600080390052)) (q (w 0x10540b88da902d9 0x1e2a012c179004a 0xdec53384030c96 0x9424888ed0a16) (w 0x33940a7821101da 0x77c0ec84b700a2 0x4c4150842902a6 0x44006818b0006))) (q (q (w 0xe4014800f0002 0x9609a86fc801b 0x3401f80310051 0x3a006c0010052) (w 0x33a006c00d0c4a 0x27400a402981ae 0x227200ac133018a 0x226444a889703d6)) (q (w 0x27406180650ef6 0x4006803902aa 0x36013800f0c4a 0xdc00e82030239) (w 0x32007c00d0002 0x18a4012401d8cb2 0x76410180b5000e 0x440078939026a))))) (q (q (q (w 0x3e00e800d0002 0x3a00ec0b503bd 0x188c041400f8c56 0x1c5452180191aaa) (w 0x5ec136805f0d9a 0x3c0008009017a 0x2200cc00d0022 0x9600680010f3e)) (q (w 0x227444a87331149 0xb44048864e8063 0x3dc24d80890c3e 0x188c1f5805904da) (w 0x1f9c000801b02f6 0xde006801101d6 0x225c29a81ad0211 0x20ec4528b2d113a))) (q (q (w 0x1f0c0188037112a 0x4400780250b4e 0xec00f40198032 0x400c81fd0d46) (w 0x80c00e4019801a 0x64003811d025a 0x62c008800d0002 0x13cc00640078002)) (q (w 0xbc312889e8033 0x4407587e709e6 0x3e0068007001e 0x1c007802d0001) (w 0x6c32c8040800f 0x400280110006 0x7c007001a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1294451),(3,10335862899),(5,720663361352769670),(6,1835123),(7,12215074931),(8,46),(9,1072090532207275337998464704534),(10,1040418935499972723),(11,1139547610694664306),(12,2039923),(15,131952066838671),(19,33),(20,8633922997794351693871),(21,981898528891822195),(25,9298212975323011842203),(26,9298212975323011842074),(30,1139534415480963186),(34,32040334496790677473714190),(39,1135043460707606642),(41,5132063720527541243236400736985203),(42,14698537099),(45,12281856078),(49,138553499271200),(50,428),(56,1013410532143808657),(59,1892576),(70,70730646494727943947214895),(76,72846414253006134679363631),(78,14698143899),(79,1139547611097317490),(80,10671579275),(88,72540124514406264438792224),(93,12685041819),(94,139103321710737),(97,10671595675),(98,10671579283),(107,1053936882281431087),(111,9335038906177754202262),(117,420),(120,12282388594),(125,10671579270),(126,123705729687699),(134,100616455241842),(142,10738720915),(143,1013397337601589383),(147,129207314825355),(151,1035941176275001391),(156,1288047087694594062),(158,1099006961804787759),(159,927828387811295254),(174,87421443268753),(178,87421711663239),(179,10671595673),(181,100615649935474),(191,100614911615090),(192,16980385965),(193,15167807602),(196,100615985389682),(197,12282224774),(200,8892344073304755404914),(203,16107815009),(204,123705729720470),(207,120407194779790),(209,1139511322582794408),(212,16107962574),(215,1925344),(227,9298239996920775581728),(233,1085491219952558233),(284,1008919575893082144),(314,981893580485443699),(317,9335169526510873321587),(349,932333094467477650),(422,1139547610090717298),(424,1396198901304148006),(441,8855085730906832756774),(453,311),(482,10551893420373096783894),(489,544997684231667760),(517,432),(523,100949475383917387656323089),(558,74962256289213462838968352),(566,29319808788890781904789527),(606,14698569842),(616,124259512238194),(656,1292563332980850710),(688,120406858940439),(723,413),(727,66528037625912),(731,62128917176352),(737,76472896852210410891444338),(739,1892430),(749,9335169517714377228403),(778,287),(812,129207717552282),(827,119857237205085),(830,139104933027954),(871,138553095626784),(896,463901001410535438),(898,111230326070596812242288688),(901,3514655),(921,111230030490288337657126959),(924,1843404),(928,3547447),(939,139103389261938),(948,3514703),(953,83566574952471),(989,8043217315884257509402),(1014,1139547610090455154),(1025,120406859235442),(1197,123705729695897),(1201,3449143),(1232,87421443252359),(1237,87420973473870),(1284,10671546506),(1331,136351858401432),(1334,945869731268804746),(1337,14094229639),(1350,87971601719431),(1430,113259361722383),(1448,10268893322),(1449,136351656902713),(1552,1135011021960085660),(1569,117111881121927),(1572,76473561110659443088392348),(1588,2039904),(1597,113260301246479),(1611,9298276030114432434290),(1618,833266547049046158),(1668,101167352037511),(1706,131951059410991),(1770,8634098644228005576842)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x14006865904e9 0x3c09881df0046 0xa200dc001000e 0xd5c2ed8a671842) (w 0x1400182751a12 0x77c01080230332 0x3c279801b0262 0x340008011000e)) (q (w 0xe006800112b6 0x2a34003c00101f6 0x3e000800d0406 0x2cb438080151135) (w 0x1c1200acd5510ea 0x18846aa85a70f86 0x6400780110c52 0x30c04e8032801f))) (q (q (w 0x405e800c8037 0x3c00080030036 0x9ec39c800c8037 0x4407d8015003b) (w 0x4001801b0032 0x14c1ab4015801a 0x68c119801d0302 0x60406b80070262)) (q (w 0x3c050800d002a 0x400180190022 0x2740aa800f006a 0x1e00080030186) (w 0x4001809d0055 0x18a422e4001800e 0x42c0aa816a8007 0x16c00883c50272)))) (q (q (q (w 0x16c00880970002 0x4c20540078002 0x1dcc09f400d8222 0x214c013801110ea) (w 0x1c2c0038852801f 0x1854003401380ca 0x214c0078027000f 0x200c0938a08801f)) (q (w 0x5c0e3809d097a 0x5601380010c42 0x134440182ed06a1 0x1d043678017813a) (w 0x166c44d82270816 0x540cb809f0c46 0x5601380110002 0xe01386210005))) (q (q (w 0x228c00180990351 0x3c000801516a6 0xe44c88750022 0x3ec0ed401589e6) (w 0x4745468019803e 0x16f41b9801b8406 0x44314889b044e 0x21d444a800f113e)) (q (w 0x188400a88a30006 0x8604e803c803b 0x225c0328769082d 0x4405e88150042) (w 0x1cca010c89d0002 0x22942d387c30036 0x227c44e80110042 0x740018895001e))))) (q (q (q (q (w 0x21d404680108007 0xc00086231146 0xe00a8b53003a 0x27425586770f75) (w 0x5fc539816502aa 0x4d40c5810d02d6 0x4001800f004e 0x170c64b40159132)) (q (w 0xd4c00282331baa 0x62409a818b021a 0x8741b9400581e2 0x4d4097810d00e2) (w 0x226c2de88950022 0x4310889f0c52 0x13cc00284f31146 0x3c0008003002a))) (q (q (w 0x226a002c62b0007 0x214c4148875001a 0xc229805b0022 0x18bc001400d8002) (w 0x36013800d001f 0x2ec2798c431891 0x77c0cf80c301f6 0xd3409e84e31356)) (q (w 0x114c008867d0fda 0x3200ac59b0002 0x114c02d8875002e 0x31a200dc0010006) (w 0x6a00ac0150d9e 0x226c00a82270716 0x44229805b10ea 0x3400780050b36)))) (q (q (q (w 0x227a002c0010006 0x114c02d8b530b5e 0x1445180010006 0xc312800f1136) (w 0x31ec0224003804e 0x4431588751136 0x4c42986290bbe 0x13ec0014005804e)) (q (w 0x22642db85c6801b 0x11b409f400f913e 0x188c0074013912a 0x5629083c4801f) (w 0x42c2b080bb01bd 0x425e8011002a 0x2d44536401585da 0x89c00a889500aa))) (q (q (w 0x12f400180111136 0x1d5c0c184d10002 0x3c002859b0002 0x166c000804f10ea) (w 0x16006800f000a 0x225c00986250161 0x444c88a31136 0x14006800f0022)) (q (w 0x1403188750d4e 0x9c429800710a6 0x1427a8002800b 0x26840ae800a800b) (w 0x1e002800303fe 0x227c40a848907a5 0x355444c889b1146 0x1dc008800d000e)))))) (q (q (q (w 0x89c00b86768017 0x21d444c889b0472 0x166c0758963000e 0x440008005035e) (w 0x14001816700ee 0x1e013800b0c4a 0x3f400c801f023d 0x1400380030402)) (q (w 0x2c0e981908017 0x1400382010002 0x80407e82bb0006 0x1e0018005000e) (w 0x314004817f1949 0x4840b583530142 0x4002800701e2 0x6))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h95 h96 h107 h108 h111 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3883,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z810,(R u98 Z1837 98),Z2767⟩,⟨⟨Z306,Z4046,Z306,Z306⟩,Z1051,Z2021,Z2995⟩,⟨Z486,(R Z1259 u17 17),(R u108 Z2265 108),Z3458⟩,⟨Z657,Z1453,Z2459,Z3745⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3915,(R u65 Z126 65),(R u65 Z126 65)⟩,Z924,Z1892,(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z332,(R (R Z4076 u32 32) u96 96),Z332,Z332⟩,(R u82 Z1107 82),Z2057,(R u108 Z3113 108)⟩,⟨Z544,(R u18 Z1303 18),(R (R Z2323 u111 111) u125 125),Z3524⟩,⟨Z695,Z1500,Z2594,Z3786⟩⟩,⟨⟨⟨Z194,Z3952,Z194,Z194⟩,(R Z965 u81 81),(R u98 Z1937 98),(R Z2883 u55 55)⟩,⟨⟨Z363,Z4136,Z363,Z363⟩,(R Z1155 u55 55),(R u107 Z2106 107),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u108 Z595 108),(R Z1365 u59 59),Z2354,Z3579⟩,⟨Z729,(R Z1548 u96 96),Z2654,Z3823⟩⟩,⟨⟨⟨Z244,Z3978,Z244,Z244⟩,(R u82 Z1008 82),(R Z1983 u55 55),Z2958⟩,⟨(R u1 Z423 1),Z1215,(R u108 (R u107 Z2198 107) 108),Z3321⟩,⟨Z630,Z1414,Z2375,Z3680⟩,⟨Z777,Z1765,Z2706,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3895,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z818,Z1852,(R Z2779 u50 50)⟩,⟨⟨Z310,Z4053,Z310,Z310⟩,Z1064,Z2031,Z3004⟩,⟨(R Z511 u66 66),Z1265,(R u108 Z2269 108),Z3464⟩,⟨Z663,(R Z1470 u61 61),Z2476,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3925 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,Z936,(R Z1901 u97 97),(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨Z340,Z4105,Z340,Z340⟩,(R u82 Z1115 82),Z2062,Z3194⟩,⟨(R u107 Z548 107),(R u82 Z1323 82),(R (R Z2328 u111 111) u125 125),Z3539⟩,⟨Z706,Z1509,(R (R Z2615 u55 55) u59 59),Z3799⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3958,(R u1 Z211 1),(R u1 Z211 1)⟩,Z970,(R u98 Z1944 98),(R u119 Z2891 119)⟩,⟨⟨Z395,Z4153,Z395,Z395⟩,(R u119 Z1168 119),(R u34 Z2122 34),(R u63 Z3236 63)⟩,⟨(R u108 Z604 108),Z1370,Z2359,Z3591⟩,⟨Z748,(R u63 Z1568 63),Z2665,Z3829⟩⟩,⟨⟨⟨Z276,Z4018,Z276,Z276⟩,(R u82 Z1012 82),(R u119 Z1996 119),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u65 Z437 65),(R Z1230 u96 96),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3328⟩,⟨Z634,Z1428,Z2379,Z3686⟩,⟨Z782,(R u107 Z1781 107),(R (R Z2722 u55 55) u61 61),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3901,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z829 u96 96),Z1867,Z2793⟩,⟨⟨Z317,Z4060,Z317,Z317⟩,(R Z1075 u81 81),Z2044,(R Z3017 u114 114)⟩,⟨Z518,Z1277,Z2294,Z3488⟩,⟨Z667,Z1479,Z2499,Z3762⟩⟩,⟨⟨⟨Z172,Z3936,Z172,Z172⟩,Z949,(R u34 Z1906 34),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z344,Z4113,Z344,Z344⟩,Z1126,Z2083,(R Z3200 u61 61)⟩,⟨Z555,(R u82 Z1331 82),Z2332,Z3547⟩,⟨Z718,Z1532,(R u119 Z2621 119),Z3805⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3965,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z981 18),Z1955,Z2912⟩,⟨⟨Z402,Z4160,Z402,Z402⟩,Z1182,(R u98 Z2148 98),(R u63 Z3266 63)⟩,⟨(R u108 Z611 108),(R (R Z1389 u95 95) u123 123),Z2364,Z3613⟩,⟨Z752,(R u63 Z1573 63),Z2690,Z3833⟩⟩,⟨⟨⟨Z283,Z4033,Z283,Z283⟩,Z1027,(R Z2006 u111 111),Z2969⟩,⟨(R u65 Z446 65),Z1239,(R u108 (R u107 Z2254 107) 108),Z3337⟩,⟨Z647,Z1440,(R u63 Z2392 63),Z3706⟩,⟨Z790,(R Z1795 u97 97),(R u119 Z2739 119),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3909,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z910 82),Z1882,(R Z2800 u114 114)⟩,⟨⟨Z328,(R (R Z4070 u32 32) u96 96),Z328,Z328⟩,(R u18 Z1089 18),Z2053,(R (R Z3094 u44 44) u59 59)⟩,⟨Z539,(R Z1286 u81 81),(R Z2302 u61 61),Z3495⟩,⟨Z671,(R (R Z1495 u95 95) u125 125),Z2525,Z3769⟩⟩,⟨⟨⟨Z185,Z3945,Z185,Z185⟩,Z960,(R u34 Z1922 34),Z2872⟩,⟨⟨Z351,Z4129,Z351,Z351⟩,Z1141,(R u107 Z2093 107),Z3223⟩,⟨Z559,Z1344,Z2343,Z3572⟩,⟨Z722,Z1536,(R Z2644 u123 123),Z3810⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3972,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z998 82),Z1969,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z406,Z4167,Z406,Z406⟩,Z1201,(R u108 (R u98 Z2158 98) 108),(R u63 Z3272 63)⟩,⟨Z622,Z1394,Z2369,Z3637⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1739 98),(R Z2696 u114 114),Z3840⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4040,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1039,Z2016,Z2978⟩,⟨(R u65 Z452 65),Z1248,(R u108 (R u107 Z2258 107) 108),Z3397⟩,⟨Z652,(R Z1445 u96 96),Z2435,Z3738⟩,⟨Z804,(R u34 Z1811 34),Z2756,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,Z812,(R u108 (R u98 Z1839 98) 108),Z2768⟩,⟨⟨Z307,Z4048,Z307,Z307⟩,Z1057,Z2025,Z2997⟩,⟨Z497,(R Z1260 u17 17),(R u108 Z2266 108),Z3460⟩,⟨Z658,Z1455,(R Z2460 u44 44),Z3747⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3917,(R u65 Z127 65),(R u65 Z127 65)⟩,Z926,Z1893,(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨Z333,(R (R Z4077 u32 32) u96 96),Z333,Z333⟩,(R u82 Z1108 82),Z2058,(R u108 Z3117 108)⟩,⟨(R u107 Z545 107),(R u82 Z1316 82),(R Z2324 u111 111),Z3531⟩,⟨Z699,Z1506,Z2598,Z3787⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3955,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z966 u81 81),(R u98 Z1938 98),(R Z2884 u55 55)⟩,⟨⟨Z373,Z4137,Z373,Z373⟩,(R u119 Z1159 119),Z2109,(R Z3228 u125 125)⟩,⟨Z597,(R Z1366 u59 59),Z2356,Z3582⟩,⟨Z735,(R Z1549 u96 96),Z2655,Z3826⟩⟩,⟨⟨⟨Z249,Z3979,Z249,Z249⟩,(R u82 Z1009 82),(R Z1984 u55 55),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u1 Z424 1),Z1218,(R u108 (R u107 Z2200 107) 108),Z3323⟩,⟨Z631,(R Z1415 u32 32),Z2376,Z3682⟩,⟨Z778,(R (R Z1768 u33 33) u43 43),Z2707,Z3859⟩⟩⟩,⟨⟨⟨⟨Z88,Z3896,Z88,Z88⟩,Z821,Z1854,Z2782⟩,⟨⟨Z314,Z4055,Z314,Z314⟩,Z1069,Z2039,(R Z3013 u114 114)⟩,⟨Z512,Z1268,(R u108 Z2275 108),Z3465⟩,⟨Z664,(R Z1471 u61 61),(R u108 Z2479 108),Z3759⟩⟩,⟨⟨⟨Z139,Z3931,Z139,Z139⟩,Z937,(R Z1903 u97 97),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z341,Z4108,Z341,Z341⟩,(R u82 Z1119 82),Z2064,Z3195⟩,⟨Z550,(R u82 Z1325 82),Z2329,Z3540⟩,⟨Z707,Z1510,(R (R Z2616 u55 55) u59 59),Z3800⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3960,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z971 18),(R u98 Z1948 98),(R u119 Z2892 119)⟩,⟨⟨Z399,Z4156,Z399,Z399⟩,(R u119 Z1171 119),(R u34 Z2125 34),(R u63 Z3246 63)⟩,⟨(R u108 Z606 108),Z1375,Z2361,Z3594⟩,⟨Z749,(R u63 Z1569 63),(R Z2673 u50 50),Z3830⟩⟩,⟨⟨⟨Z277,(R (R Z4019 u32 32) u96 96),Z277,Z277⟩,Z1021,Z1997,Z2965⟩,⟨(R u65 Z440 65),(R Z1234 u96 96),(R u108 (R u107 Z2250 107) 108),Z3331⟩,⟨Z639,Z1429,Z2381,Z3688⟩,⟨Z784,(R u107 Z1789 107),(R (R Z2724 u55 55) u61 61),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3902,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1868,Z2794⟩,⟨⟨Z318,Z4061,Z318,Z318⟩,(R u18 Z1077 18),Z2046,Z3071⟩,⟨Z524,Z1280,(R Z2297 u61 61),Z3489⟩,⟨Z668,Z1481,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3763⟩⟩,⟨⟨⟨Z173,Z3940,Z173,Z173⟩,Z951,(R u34 Z1910 34),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z346,Z4124,Z346,Z346⟩,Z1129,(R (R Z2086 u33 33) u43 43),(R Z3201 u61 61)⟩,⟨(R u107 Z556 107),(R u82 Z1332 82),Z2333,Z3553⟩,⟨Z719,Z1533,(R u119 Z2632 119),Z3806⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z3966 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z983 18),Z1958,Z2922⟩,⟨⟨Z403,Z4161,Z403,Z403⟩,Z1186,(R u98 Z2151 98),(R u63 Z3267 63)⟩,⟨Z612,(R (R Z1390 u95 95) u123 123),Z2365,Z3620⟩,⟨Z755,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2691,Z3835⟩⟩,⟨⟨⟨Z287,Z4034,Z287,Z287⟩,Z1032,Z2011,Z2971⟩,⟨(R u65 Z447 65),Z1242,(R u108 (R u107 Z2255 107) 108),Z3339⟩,⟨Z648,(R Z1441 u96 96),(R u63 Z2396 63),Z3733⟩,⟨Z792,Z1799,(R Z2751 u125 125),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3912,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1886,(R Z2801 u114 114)⟩,⟨⟨Z329,(R (R Z4073 u32 32) u96 96),Z329,Z329⟩,(R u18 Z1094 18),Z2054,(R (R Z3095 u44 44) u59 59)⟩,⟨Z541,(R u18 Z1290 18),Z2307,Z3496⟩,⟨Z681,(R (R Z1496 u95 95) u125 125),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3773⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z3946 u32 32) u96 96),(R Z189 u66 66),(R Z189 u66 66)⟩,Z961,(R u34 Z1924 34),Z2878⟩,⟨⟨Z352,Z4130,Z352,Z352⟩,(R Z1151 u55 55),Z2096,(R (R Z3224 u125 125) u128 128)⟩,⟨Z565,Z1349,Z2345,Z3574⟩,⟨Z723,Z1545,Z2647,Z3813⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3975,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z999 82),Z1971,(R (R Z2938 u59 59) u61 61)⟩,⟨(R u1 Z417 1),(R Z1203 u32 32),(R u98 Z2160 98),Z3317⟩,⟨Z624,Z1398,Z2370,Z3639⟩,⟨(R (R Z774 u95 95) u111 111),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2697 u114 114),Z3841⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4041,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1043,Z2017,(R Z2990 u50 50)⟩,⟨Z455,Z1251,(R u108 (R u107 Z2259 107) 108),Z3399⟩,⟨Z653,(R Z1446 u96 96),Z2450,Z3739⟩,⟨Z805,(R u98 Z1826 98),Z2757,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,Z814,(R u108 (R u98 Z1840 98) 108),(R Z2776 u50 50)⟩,⟨⟨Z308,Z4049,Z308,Z308⟩,Z1058,Z2027,Z2998⟩,⟨Z498,Z1262,(R u108 Z2267 108),Z3462⟩,⟨Z659,Z1464,(R Z2461 u44 44),Z3749⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3918,(R u65 Z128 65),(R u65 Z128 65)⟩,Z934,Z1898,(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z334,(R (R Z4078 u32 32) u96 96),Z334,Z334⟩,(R u82 Z1109 82),Z2059,(R (R Z3119 u123 123) u128 128)⟩,⟨Z546,(R u82 Z1319 82),(R (R Z2325 u111 111) u125 125),Z3536⟩,⟨Z700,Z1507,Z2604,Z3789⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3956,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z967 u81 81),(R u98 Z1942 98),(R u119 Z2886 119)⟩,⟨⟨Z377,Z4139,Z377,Z377⟩,(R u119 Z1165 119),(R Z2115 u97 97),(R Z3229 u128 128)⟩,⟨(R u108 Z600 108),(R Z1367 u59 59),Z2357,Z3585⟩,⟨Z746,(R Z1552 u96 96),Z2656,Z3827⟩⟩,⟨⟨⟨Z261,Z3980,Z261,Z261⟩,(R u82 Z1010 82),(R u119 Z1990 119),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u1 Z426 1),Z1224,(R u108 (R u107 Z2205 107) 108),Z3325⟩,⟨Z632,Z1423,Z2377,Z3683⟩,⟨Z779,(R u107 Z1777 107),Z2710,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3897,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z824 u96 96),Z1855,Z2787⟩,⟨⟨Z315,Z4056,Z315,Z315⟩,(R Z1072 u81 81),Z2041,(R Z3015 u114 114)⟩,⟨Z513,Z1273,Z2276,Z3467⟩,⟨Z665,(R Z1473 u61 61),(R (R Z2485 u111 111) u128 128),Z3760⟩⟩,⟨⟨⟨Z146,Z3934,Z146,Z146⟩,(R Z941 u17 17),(R Z1904 u97 97),(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z342,Z4109,Z342,Z342⟩,(R u82 Z1120 82),Z2070,(R Z3198 u61 61)⟩,⟨(R u107 Z551 107),(R u82 Z1328 82),Z2330,Z3542⟩,⟨Z713,Z1519,(R (R Z2619 u55 55) u59 59),Z3801⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3963,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z972 18),(R u98 Z1949 98),Z2898⟩,⟨⟨Z400,Z4157,Z400,Z400⟩,(R u119 Z1174 119),(R u34 Z2134 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u108 Z609 108),Z1381,Z2362,Z3595⟩,⟨Z750,(R u63 Z1571 63),Z2681,Z3831⟩⟩,⟨⟨⟨Z281,Z4030,Z281,Z281⟩,Z1023,(R u119 Z2000 119),Z2966⟩,⟨(R u65 Z441 65),Z1235,(R u108 (R u107 Z2252 107) 108),Z3333⟩,⟨Z645,Z1430,(R u63 Z2385 63),Z3703⟩,⟨Z786,(R u107 Z1790 107),(R (R Z2726 u55 55) u61 61),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z3903 u32 32) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z906 82),Z1880,Z2795⟩,⟨⟨Z319,(R (R Z4067 u32 32) u96 96),Z319,Z319⟩,(R u18 Z1081 18),Z2051,(R (R Z3092 u44 44) u59 59)⟩,⟨Z529,(R Z1282 u81 81),(R Z2299 u61 61),Z3491⟩,⟨Z669,Z1490,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3764⟩⟩,⟨⟨⟨Z175,Z3943,Z175,Z175⟩,Z952,(R u34 Z1911 34),(R u119 Z2855 119)⟩,⟨⟨Z349,Z4127,Z349,Z349⟩,Z1132,(R (R Z2088 u33 33) u43 43),Z3221⟩,⟨(R u107 Z557 107),Z1341,Z2339,Z3559⟩,⟨Z720,Z1534,(R u119 Z2633 119),Z3808⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3969,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z985 18),Z1962,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z404,Z4163,Z404,Z404⟩,Z1189,(R u108 (R u98 Z2154 98) 108),(R u63 Z3269 63)⟩,⟨Z618,(R (R Z1392 u95 95) u123 123),Z2367,Z3632⟩,⟨(R Z771 u95 95),(R u98 Z1735 98),Z2693,Z3837⟩⟩,⟨⟨⟨Z288,(R (R Z4035 u32 32) u96 96),Z288,Z288⟩,Z1037,Z2013,Z2972⟩,⟨(R u65 Z449 65),Z1245,(R u108 (R u107 Z2256 107) 108),Z3341⟩,⟨Z650,(R Z1442 u96 96),(R u63 Z2398 63),Z3735⟩,⟨Z795,(R u34 Z1800 34),Z2753,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3913,(R u65 Z117 65),(R u65 Z117 65)⟩,Z917,Z1887,(R Z2802 u114 114)⟩,⟨⟨Z330,(R (R Z4074 u32 32) u96 96),Z330,Z330⟩,Z1100,Z2055,(R (R Z3096 u44 44) u59 59)⟩,⟨(R u107 Z542 107),(R u18 Z1293 18),Z2311,Z3500⟩,⟨Z687,(R (R Z1497 u95 95) u125 125),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3774⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3949,(R Z191 u66 66),(R Z191 u66 66)⟩,Z962,(R u98 Z1932 98),(R Z2880 u55 55)⟩,⟨⟨Z353,Z4132,Z353,Z353⟩,(R Z1153 u55 55),(R u107 Z2102 107),(R (R Z3225 u125 125) u128 128)⟩,⟨Z571,(R Z1363 u59 59),Z2348,Z3575⟩,⟨Z724,Z1546,Z2652,Z3816⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3976,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1000 82),(R Z1979 u55 55),Z2946⟩,⟨(R u1 Z420 1),Z1211,(R u98 Z2161 98),Z3318⟩,⟨Z626,Z1403,Z2371,Z3641⟩,⟨(R (R Z775 u95 95) u111 111),Z1746,(R Z2699 u114 114),Z3848⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4044,(R Z299 u66 66),(R Z299 u66 66)⟩,(R Z1044 u17 17),Z2019,Z2992⟩,⟨Z460,Z1254,(R u108 Z2261 108),Z3424⟩,⟨Z654,Z1447,(R Z2456 u44 44),Z3741⟩,⟨Z807,(R u108 (R u98 Z1827 98) 108),Z2761,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,Z816,(R u98 Z1841 98),(R Z2778 u50 50)⟩,⟨⟨Z309,(R (R Z4050 u32 32) u96 96),Z309,Z309⟩,Z1063,Z2028,Z3003⟩,⟨(R Z509 u66 66),Z1264,(R u108 Z2268 108),Z3463⟩,⟨Z660,(R Z1469 u61 61),(R u108 Z2474 108),Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3919,(R u65 Z129 65),(R u65 Z129 65)⟩,Z935,(R Z1899 u97 97),(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z335,Z4104,Z335,Z335⟩,(R u82 Z1113 82),Z2060,Z3177⟩,⟨(R u107 Z547 107),(R u82 Z1322 82),(R (R Z2326 u111 111) u125 125),Z3538⟩,⟨Z701,Z1508,Z2610,Z3793⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3957,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z969 u81 81),(R u98 Z1943 98),(R u119 Z2889 119)⟩,⟨⟨Z378,Z4140,Z378,Z378⟩,Z1167,Z2117,(R u63 Z3235 63)⟩,⟨Z603,Z1369,Z2358,Z3589⟩,⟨Z747,(R u63 Z1566 63),Z2664,Z3828⟩⟩,⟨⟨⟨Z275,Z4017,Z275,Z275⟩,(R u82 Z1011 82),Z1991,(R (R Z2961 u123 123) u125 125)⟩,⟨(R u65 Z434 65),Z1227,(R u107 Z2211 107),Z3327⟩,⟨Z633,Z1424,Z2378,Z3684⟩,⟨Z781,(R u107 Z1780 107),(R (R Z2721 u55 55) u61 61),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3900,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z826 u96 96),Z1866,Z2788⟩,⟨⟨Z316,Z4059,Z316,Z316⟩,(R Z1074 u81 81),Z2042,(R Z3016 u114 114)⟩,⟨Z517,Z1274,Z2285,Z3473⟩,⟨Z666,Z1478,Z2488,Z3761⟩⟩,⟨⟨⟨Z159,Z3935,Z159,Z159⟩,Z948,Z1905,(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z343,Z4110,Z343,Z343⟩,(R u82 Z1121 82),Z2074,(R Z3199 u61 61)⟩,⟨(R u107 Z554 107),(R u82 Z1329 82),Z2331,Z3543⟩,⟨Z717,Z1520,(R (R Z2620 u55 55) u59 59),Z3803⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3964,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z974 18),(R u98 Z1950 98),(R Z2911 u128 128)⟩,⟨⟨Z401,Z4158,Z401,Z401⟩,(R Z1176 u95 95),(R u108 (R u98 Z2145 98) 108),(R u63 Z3265 63)⟩,⟨(R u108 Z610 108),(R Z1388 u95 95),Z2363,Z3596⟩,⟨Z751,(R u63 Z1572 63),Z2682,Z3832⟩⟩,⟨⟨⟨Z282,Z4031,Z282,Z282⟩,Z1025,(R u119 Z2003 119),Z2968⟩,⟨(R u65 Z443 65),Z1236,(R u108 (R u107 Z2253 107) 108),Z3335⟩,⟨Z646,Z1436,(R u63 Z2390 63),Z3704⟩,⟨Z788,(R u107 Z1792 107),Z2736,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3906,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z907 82),Z1881,Z2799⟩,⟨⟨Z320,(R (R Z4069 u32 32) u96 96),Z320,Z320⟩,(R u18 Z1083 18),Z2052,(R Z3093 u59 59)⟩,⟨(R Z536 u43 43),(R Z1285 u81 81),(R Z2300 u61 61),Z3493⟩,⟨Z670,(R Z1494 u95 95),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3765⟩⟩,⟨⟨⟨Z184,Z3944,Z184,Z184⟩,Z953,(R u34 Z1917 34),Z2859⟩,⟨⟨Z350,Z4128,Z350,Z350⟩,Z1135,(R u107 Z2091 107),Z3222⟩,⟨(R u107 Z558 107),Z1342,Z2341,Z3560⟩,⟨Z721,Z1535,(R u119 Z2639 119),Z3809⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3971,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z997 82),Z1965,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z405,Z4164,Z405,Z405⟩,Z1192,(R u108 (R u98 Z2157 98) 108),(R u63 Z3270 63)⟩,⟨Z621,(R (R Z1393 u95 95) u123 123),Z2368,Z3635⟩,⟨(R Z772 u111 111),(R u98 Z1736 98),(R Z2694 u114 114),Z3839⟩⟩,⟨⟨⟨Z289,Z4038,Z289,Z289⟩,Z1038,Z2014,Z2977⟩,⟨(R u65 Z450 65),Z1247,(R u108 (R u107 Z2257 107) 108),Z3392⟩,⟨Z651,(R Z1443 u96 96),(R u63 Z2402 63),Z3737⟩,⟨(R Z798 u32 32),(R u34 Z1802 34),Z2755,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3914,(R u65 Z125 65),(R u65 Z125 65)⟩,Z922,Z1888,(R Z2804 u114 114)⟩,⟨⟨Z331,(R (R Z4075 u32 32) u96 96),Z331,Z331⟩,(R u82 Z1103 82),Z2056,(R u108 Z3111 108)⟩,⟨Z543,(R u18 Z1299 18),Z2320,Z3521⟩,⟨Z694,(R (R Z1499 u95 95) u125 125),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3784⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3951,(R Z193 u66 66),(R Z193 u66 66)⟩,Z963,(R u98 Z1936 98),(R Z2881 u55 55)⟩,⟨⟨Z357,Z4135,Z357,Z357⟩,(R Z1154 u55 55),(R u107 Z2103 107),(R (R Z3226 u125 125) u128 128)⟩,⟨Z593,(R Z1364 u59 59),Z2351,Z3577⟩,⟨Z725,(R Z1547 u96 96),Z2653,Z3817⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3977,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1007 82),(R Z1982 u55 55),Z2948⟩,⟨(R u1 Z421 1),Z1214,(R u98 Z2163 98),Z3319⟩,⟨Z628,Z1404,Z2374,Z3651⟩,⟨(R (R Z776 u95 95) u111 111),Z1752,Z2700,Z3854⟩⟩,⟨⟨⟨Z300,Z4045,Z300,Z300⟩,(R Z1048 u17 17),Z2020,Z2994⟩,⟨Z471,(R Z1256 u17 17),(R u108 Z2262 108),Z3445⟩,⟨Z656,Z1452,(R Z2458 u44 44),Z3742⟩,⟨Z808,(R u108 (R u98 Z1836 98) 108),Z2762,Z3882⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
