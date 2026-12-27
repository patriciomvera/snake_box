import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2574520 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 16711622839) (lf 1859683) (lf 3408255)) (node (lf 954862087250813074) (lf 113812943986823) (lf 132507057873069) (lf 123159127523406)) (node (lf 30239724199943) (lf 62128917192781) (lf 13872528070709319761976) (lf 30239724199943)) (node (lf 96768768688270) (lf 1117012018828214424) (lf 3227973) (lf 96768768688270))) (node (node (lf 11208417415) (lf 102816351084699) (lf 15638257831) (lf 1982578)) (node (lf 828746454143238280) (lf 50033081294923) (lf 132507057660081) (lf 131956428636256)) (node (lf 12416589993) (lf 7718264915) (lf 139104597410012) (lf 12416589993)) (node (lf 32439284424723) (lf 1810525) (lf 3178841) (lf 32439284424723))) (node (node (lf 11476885643) (lf 139100906021037) (lf 132506789404841) (lf 102265050841116)) (node (lf 12550627475) (lf 5436448843) (lf 16309182643) (lf 136355683172466)) (node (lf 102816082649227) (lf 16443416787) (lf 3187075) (lf 102816082649227)) (node (lf 12685058227) (lf 139103053766869) (lf 3424615) (lf 12685058227))) (node (node (lf 5570224147) (lf 1540280) (lf 129207851638955) (lf 119858981978166)) (node (lf 990895282651873428) (lf 12322848423588720623686) (lf 1135043461982863540) (lf 990895282651873428)) (node (lf 12685025453) (lf 8120967257) (lf 3457327) (lf 12685025453)) (node (lf 12416639155) (lf 6510338127) (lf 3424627) (lf 12416639155)))) (node (node (node (lf 9799024774) (lf 16711622825) (lf 194621209395299) (lf 3539327)) (node (lf 3691175955) (lf 1646665) (lf 139104396091565) (lf 133054732320846)) (node (lf 127005338443943) (lf 123709085573321) (lf 16711884985) (lf 127005338443943)) (node (lf 62125695688749) (lf 12765570287955625000986) (lf 3293511) (lf 62125695688749))) (node (node (lf 110511187370119) (lf 103366643761306) (lf 1044962122311188646) (lf 100065759117336)) (node (lf 972878684850651272) (lf 58829174300683) (lf 132506990543024) (lf 128658296356966)) (node (lf 15637881001) (lf 133605361361107) (lf 1139544861982818492) (lf 15637881001)) (node (lf 102816619602099) (lf 53332555816989) (lf 3490139) (lf 102816619602099))) (node (node (lf 1171471) (lf 12684992669) (lf 1117020816129196200) (lf 126454307012636)) (node (lf 14698373275) (lf 7315529805) (lf 66528306159669) (lf 14698373275)) (node (lf 837765199746654346) (lf 16443482325) (lf 3449251) (lf 837765199746654346)) (node (lf 16443187381) (lf 123709890928797) (lf 3391851) (lf 16443187381))) (node (node (lf 12013707411) (lf 178126521466952) (lf 129758144315562) (lf 131953610063926)) (node (lf 1261710) (lf 114912858300615) (lf 2040051) (lf 1261710)) (node (lf 15906349229) (lf 66526963769429) (lf 3391797) (lf 15906349229)) (node (lf 828762948696850582) (lf 1843297) (lf 3375481) (lf 828762948696850582)))) (node (node (node (lf 4764852231) (lf 33539064422427) (lf 16242262243) (lf 1490998)) (node (lf 10268893319) (lf 14027399367) (lf 1135039063399170220) (lf 126458467762266)) (node (lf 819750800968704134) (lf 132506252353737) (lf 68727329235005) (lf 819750800968704134)) (node (lf 132503030849705) (lf 121510733439131) (lf 3457359) (lf 132503030849705))) (node (node (lf 1812062219) (lf 68723570860077) (lf 66527500755017) (lf 123155503644696)) (node (lf 50031738707987) (lf 129207314784459) (lf 1666395641519816786) (lf 138553901154406)) (node (lf 58827831877675) (lf 133055135768722) (lf 210015311609918) (lf 58827831877675)) (node (lf 837769598330101906) (lf 68725987057741) (lf 3440993) (lf 837769598330101906))) (node (node (lf 13892706443) (lf 139100905906333) (lf 59930564976683) (lf 136349911810076)) (node (lf 51129505521691) (lf 15906480331) (lf 68727597867061) (lf 51129505521691)) (node (lf 4094009387) (lf 1540282755513466950) (lf 3383707) (lf 4094009387)) (node (lf 1499191) (lf 139103053717661) (lf 3285391) (lf 1499191))) (node (node (lf 14161207443) (lf 14228750536) (lf 62129722712141) (lf 123157785346106)) (node (lf 160532187676712) (lf 936862535504150670) (lf 1990839) (lf 160532187676712)) (node (lf 11142112670088899674150) (lf 136904298930389) (lf 3391803) (lf 11142112670088899674150)) (node (lf 31339772715033) (lf 106390194929471084095537232) (lf 3473785) (lf 31339772715033)))) (node (node (node (lf 11208302727) (lf 11584834534455803985946) (lf 1612345848116297798) (lf 1835104)) (node (lf 12282159239) (lf 14027399305) (lf 13577380161132188991536) (lf 136354072559706)) (node (lf 7046897705) (lf 1728595) (lf 14020102025498824769596) (lf 7046897705)) (node (lf 1080961229026328744) (lf 990912328639266970) (lf 3359063) (lf 1080961229026328744))) (node (node (lf 10403029131) (lf 12685107381) (lf 62129453998121) (lf 133051108442136)) (node (lf 12550643867) (lf 129207314768011) (lf 16443662563) (lf 138554169589866)) (node (lf 58827831861259) (lf 6241853525) (lf 8658034801) (lf 58827831861259)) (node (lf 1089973376620322962) (lf 123709890978005) (lf 3260771) (lf 1089973376620322962))) (node (node (lf 113811198697607) (lf 4228309039) (lf 1630362445917274154) (lf 123156980039726)) (node (lf 121508719730843) (lf 15906611405) (lf 139104664576213) (lf 121508719730843)) (node (lf 7315365933) (lf 1777753) (lf 3326245) (lf 7315365933)) (node (lf 11437260579666835947558) (lf 9298154428528259072156) (lf 3457393) (lf 11437260579666835947558))) (node (node (lf 29139004497941) (lf 6912860231) (lf 13429734148749316948012) (lf 133053390143546)) (node (lf 12081004712) (lf 1712209) (lf 66528306077753) (lf 12081004712)) (node (lf 97318524510375) (lf 123709622395033) (lf 3522875) (lf 97318524510375)) (node (lf 66524279021593) (lf 123709823844560) (lf 3416479) (lf 66524279021593))))) (node (node (node (node (lf 1138823) (lf 12416622745) (lf 63229100089443) (lf 3441023)) (node (lf 954862087519248530) (lf 127007486173319) (lf 139104127639757) (lf 126457662455886)) (node (lf 56628540203047) (lf 62128917192777) (lf 16712114361) (lf 56628540203047)) (node (lf 96768768655502) (lf 1794139) (lf 3293509) (lf 96768768655502))) (node (node (lf 13355901063) (lf 846779546229620890) (lf 15504007367) (lf 2031736)) (node (lf 972861642219094152) (lf 58829174317131) (lf 132506789224625) (lf 133055940280416)) (node (lf 11879653513) (lf 6107586579) (lf 139104597409980) (lf 11879653513)) (node (lf 63225878470707) (lf 53332555817045) (lf 3359067) (lf 63225878470707))) (node (node (lf 13624369291) (lf 139100906021021) (lf 136905372803273) (lf 113260167282716)) (node (lf 14698111123) (lf 6241755211) (lf 1099011914909499570) (lf 138554706460786)) (node (lf 129205167055019) (lf 14832836821) (lf 3293443) (lf 129205167055019)) (node (lf 16443154611) (lf 139103053766861) (lf 3457383) (lf 16443154611))) (node (node (lf 5570453523) (lf 1540272) (lf 129758144512202) (lf 123157516910646)) (node (lf 990895282651873420) (lf 12322848423588720623630) (lf 1117027414004367540) (lf 990895282651873420)) (node (lf 11879686285) (lf 6510288921) (lf 3522863) (lf 11879686285)) (node (lf 12416639143) (lf 778331) (lf 3277173) (lf 12416639143)))) (node (node (node (lf 1105927) (lf 16711622809) (lf 133606435250403) (lf 1245208)) (node (lf 3691175943) (lf 5436416071) (lf 139104127393965) (lf 136353267253326)) (node (lf 100616656707719) (lf 132505178595529) (lf 1121530463204868280) (lf 100616656707719)) (node (lf 11879702701) (lf 12765570287955624935450) (lf 3162443) (lf 11879702701))) (node (node (lf 110512261243017) (lf 102816283967642) (lf 1908841) (lf 102264782405656)) (node (lf 1269787) (lf 12175328519691929477130) (lf 132506722107568) (lf 131956831289446)) (node (lf 1400875) (lf 120410819158163) (lf 1139544861982818492) (lf 1400875)) (node (lf 133603213615283) (lf 68725718605901) (lf 3318163) (lf 133603213615283))) (node (node (lf 43433863536651) (lf 16980091053) (lf 1117024664621220008) (lf 128653330300956)) (node (lf 120409073868947) (lf 7315628109) (lf 68727329415253) (lf 120409073868947)) (node (lf 1053937981860438154) (lf 14832803989) (lf 3482023) (lf 1053937981860438154)) (node (lf 12685058197) (lf 139103322218701) (lf 3457387) (lf 12685058197))) (node (node (lf 14161191059) (lf 1679561) (lf 129207784521898) (lf 138550679928886)) (node (lf 1228942) (lf 114912858300559) (lf 2040039) (lf 1228942)) (node (lf 1433647) (lf 66526963769417) (lf 3408183) (lf 1433647)) (node (lf 1515577) (lf 53332555800657) (lf 3408249) (lf 1515577)))) (node (node (node (lf 4764917767) (lf 32439015923739) (lf 1892455) (lf 1523770)) (node (lf 12282175639) (lf 14564270279) (lf 1974385) (lf 128657491050586)) (node (lf 1035923583082487942) (lf 1008921229322191048) (lf 68726792364093) (lf 1035923583082487942)) (node (lf 16174686383) (lf 121510733373595) (lf 3490127) (lf 16174686383))) (node (node (lf 5033287691) (lf 68723570860061) (lf 66527500754985) (lf 126454038577176)) (node (lf 50031738707979) (lf 129207314800843) (lf 1666395641519816754) (lf 131957099724906)) (node (lf 32438747488267) (lf 1744981) (lf 8658067577) (lf 32438747488267)) (node (lf 1089973376620331187) (lf 68725987057693) (lf 3490145) (lf 1089973376620331187))) (node (node (lf 113811198697611) (lf 9298010295745849426076) (lf 58830516477995) (lf 138548935098396)) (node (lf 51131384602653) (lf 14832771277) (lf 13724918087124272185396) (lf 51131384602653)) (node (lf 7315234859) (lf 1540282755513466902) (lf 3178789) (lf 7315234859)) (node (lf 34638441930803) (lf 139103053652125) (lf 3375473) (lf 34638441930803))) (node (node (lf 12013756563) (lf 1630279) (lf 68726792478765) (lf 126456320278586)) (node (lf 1417385) (lf 114363102478478) (lf 1892535) (lf 1417385)) (node (lf 11142112670088899674126) (lf 123709622493337) (lf 3440955) (lf 11142112670088899674126)) (node (lf 66524279136297) (lf 106390194929471084095537184) (lf 3187075) (lf 66524279136297)))) (node (node (node (lf 10134610055) (lf 11584834533905444192282) (lf 1612345848116297766) (lf 1884262)) (node (lf 819738705199775878) (lf 15638143177) (lf 13577380161132188794928) (lf 138553095848026)) (node (lf 11879653543) (lf 6107603027) (lf 14020102025498287898684) (lf 11879653543)) (node (lf 1466419) (lf 120960977617050) (lf 3408215) (lf 1466419))) (node (node (lf 10403045515) (lf 12685107373) (lf 13282196222757367775272) (lf 136349643374616)) (node (lf 14698127515) (lf 981897982156300426) (lf 16443662547) (lf 133057014022256)) (node (lf 102816082665643) (lf 7852499029) (lf 8658034785) (lf 102816082665643)) (node (lf 7852204085) (lf 123709890977997) (lf 3309923) (lf 7852204085))) (node (node (lf 13892968591) (lf 12685090993) (lf 1630361895557480490) (lf 136351119769646)) (node (lf 121508719730837) (lf 14832738445) (lf 139104664576181) (lf 121508719730837)) (node (lf 11879686315) (lf 6510288981) (lf 3162407) (lf 11879686315)) (node (lf 11437260579666835947542) (lf 9298167940976408625308) (lf 3482023) (lf 11437260579666835947542))) (node (node (lf 99516071190675) (lf 5302181895) (lf 13429788191944845393964) (lf 136351925076026)) (node (lf 1368103) (lf 53331750412365) (lf 13872528070710125199448) (lf 1368103)) (node (lf 97318524510351) (lf 136904298930329) (lf 3350935) (lf 97318524510351)) (node (lf 12416639157) (lf 15101296856) (lf 3441021) (lf 12416639157))))) (node (node (node (node (lf 1204359) (lf 16711622837) (lf 194620672491619) (lf 3473791)) (node (lf 1237015) (lf 113263121064070) (lf 139104127639725) (lf 128656685744206)) (node (lf 56628540137479) (lf 123709085573325) (lf 16712016089) (lf 56628540137479)) (node (lf 96218677297294) (lf 51133398278171) (lf 3342661) (lf 96218677297294))) (node (node (lf 13356032135) (lf 103366643826858) (lf 15504007335) (lf 2064508)) (node (lf 972878684850667668) (lf 58829979639883) (lf 132506990739664) (lf 136354475212896)) (node (lf 15637815465) (lf 7718199315) (lf 139104597278908) (lf 15637815465)) (node (lf 63225610002451) (lf 53332555817037) (lf 3391835) (lf 63225610002451))) (node (node (lf 13624500363) (lf 12685058205) (lf 132506789159081) (lf 119857237147676)) (node (lf 12550627467) (lf 7315497035) (lf 2007157) (lf 138555109113976)) (node (lf 129204361715851) (lf 16443449557) (lf 3326211) (lf 129204361715851)) (node (lf 12685090997) (lf 139103053766813) (lf 3309929) (lf 12685090997))) (node (node (lf 10134659219) (lf 1507504) (lf 129758144512170) (lf 126456051843126)) (node (lf 990895282651824268) (lf 12322848423588720590862) (lf 1135041812513849524) (lf 990895282651824268)) (node (lf 15906250925) (lf 8120901705) (lf 3162419) (lf 15906250925)) (node (lf 12416639127) (lf 6376087631) (lf 3309941) (lf 12416639127)))) (node (node (node (lf 1543626759) (lf 9150418326558640242840) (lf 15705358563) (lf 1277980)) (node (lf 10268893331) (lf 7047028807) (lf 1080994218401956012) (lf 138552290541646)) (node (lf 127005875364007) (lf 132506252353743) (lf 2072701) (lf 127005875364007)) (node (lf 132503030849709) (lf 12765570287405265141786) (lf 3359055) (lf 132503030849709))) (node (node (lf 109962438189190) (lf 1548349) (lf 66528037642343) (lf 113259898847256)) (node (lf 32437539397643) (lf 120410416455883) (lf 1990771) (lf 133056342933606)) (node (lf 32438747504683) (lf 133605361344659) (lf 1056831) (lf 32438747504683)) (node (lf 133603213631667) (lf 68725718605853) (lf 3375457) (lf 133603213631667))) (node (node (lf 43433863536647) (lf 16980091037) (lf 1925227) (lf 131951865233436)) (node (lf 120409073868939) (lf 14027432139) (lf 68727329415221) (lf 120409073868939)) (node (lf 1053944578930204810) (lf 5973270551) (lf 3514795) (lf 1053944578930204810)) (node (lf 16443220149) (lf 123709890863261) (lf 3244397) (lf 16443220149))) (node (node (lf 10403111059) (lf 1745097) (lf 1941613) (lf 113262180548666)) (node (lf 10335993998) (lf 113813078204559) (lf 2039991) (lf 10335993998)) (node (lf 34637770743847) (lf 66526963769369) (lf 3424567) (lf 34637770743847)) (node (lf 31339772813337) (lf 53332555800609) (lf 3424633) (lf 31339772813337)))) (node (node (node (lf 9597689991) (lf 11584834534455804051498) (lf 57731273482311) (lf 1687630)) (node (lf 100615582834823) (lf 14564335817) (lf 70926084153393) (lf 131956025983066)) (node (lf 1035927981128999046) (lf 1080978823360118984) (lf 14020102025498824900700) (lf 1035927981128999046)) (node (lf 16174686381) (lf 120410684874907) (lf 3162451) (lf 16174686381))) (node (node (lf 2885902347) (lf 68723570810909) (lf 66528037642313) (lf 128653061865496)) (node (lf 10537361555) (lf 120410416439435) (lf 1666395641519685682) (lf 133056611369066)) (node (lf 58827831894059) (lf 6241820755) (lf 8658067569) (lf 58827831894059)) (node (lf 1089971177462849682) (lf 68725718556701) (lf 3514795) (lf 1089971177462849682))) (node (node (lf 11745222791) (lf 4228341815) (lf 1630362445917470794) (lf 113261375242286)) (node (lf 103914386186389) (lf 15906513101) (lf 13724936101522781667380) (lf 103914386186389)) (node (lf 4094042157) (lf 1540282755513368598) (lf 3260709) (lf 4094042157)) (node (lf 31339772796951) (lf 9298167940976811344076) (lf 3408241) (lf 31339772796951))) (node (node (lf 14161240211) (lf 5302198343) (lf 68727060930637) (lf 128655343566906)) (node (lf 1482921) (lf 114363102445710) (lf 136355684073654) (lf 1482921)) (node (lf 11142112670088899641358) (lf 136903762026649) (lf 3473723) (lf 11142112670088899641358)) (node (lf 66524279136281) (lf 106390194929471084095471648) (lf 3375485) (lf 66524279136281)))) (node (node (node (lf 11208351879) (lf 103916399648923) (lf 1612345848116068390) (lf 1917034)) (node (lf 1253401) (lf 14564270217) (lf 13577380161131920359472) (lf 126458870415456)) (node (lf 12416524455) (lf 7718215763) (lf 139104664395965) (lf 12416524455)) (node (lf 32439284441139) (lf 120960977551514) (lf 3424599) (lf 32439284441139))) (node (node (lf 11476787339) (lf 12685107357) (lf 136905372803303) (lf 138548666662936)) (node (lf 102814874558611) (lf 1053955576194228362) (lf 134706483716307) (lf 136355548954736)) (node (lf 129204361732267) (lf 14564368595) (lf 8657969249) (lf 129204361732267)) (node (lf 93091568025198314593337364) (lf 139103322218715) (lf 3342691) (lf 93091568025198314593337364))) (node (node (lf 927837190347636870) (lf 12617973936) (lf 130307900334283) (lf 102266795671606)) (node (lf 846763051944411276) (lf 15906480269) (lf 139104933028021) (lf 846763051944411276)) (node (lf 12684992683) (lf 8120901717) (lf 3408175) (lf 12684992683)) (node (lf 11437260579666835849238) (lf 6510338139) (lf 3359091) (lf 11437260579666835849238))) (node (node (lf 99516339626131) (lf 6912794631) (lf 139104396091627) (lf 138550948364346)) (node (lf 30239724216359) (lf 53331750412361) (lf 13872528070710125199416) (lf 30239724216359)) (node (lf 97318524477583) (lf 136903761928345) (lf 3547567) (lf 97318524477583)) (node (lf 12416639145) (lf 15101296848) (lf 3359103) (lf 12416639145))))) (node (node (node (node (lf 1204363) (lf 12416524441) (lf 194621209362531) (lf 3506559)) (node (lf 3691192343) (lf 126457260597382) (lf 139104396091597) (lf 131955220676686)) (node (lf 10847144912192706764806) (lf 132505178595533) (lf 16712016057) (lf 10847144912192706764806)) (node (lf 1450033) (lf 12765570287955625001034) (lf 3162439) (lf 1450033))) (node (node (lf 92919001325703) (lf 103366643826842) (lf 15503777959) (lf 85772107743256)) (node (lf 972878684850667656) (lf 50033081278475) (lf 132506990739632) (lf 138553498501216)) (node (lf 12416524425) (lf 12470512453668838203410) (lf 139104060407996) (lf 12416524425)) (node (lf 11289668611578937106450) (lf 68725987057755) (lf 3440987) (lf 11289668611578937106450))) (node (node (lf 112161729912970) (lf 16980091061) (lf 1080992019110232232) (lf 123155772080156)) (node (lf 14698111115) (lf 6241787981) (lf 68727597867123) (lf 14698111115)) (node (lf 129205167022219) (lf 14564368533) (lf 3350935) (lf 129205167022219)) (node (lf 12416622741) (lf 139103322218709) (lf 3359083) (lf 12416622741))) (node (node (lf 10403094675) (lf 630857) (lf 1062978719843958954) (lf 128655075131446)) (node (lf 1261718) (lf 12322848423038629232654) (lf 1135043461982617780) (lf 1261718)) (node (lf 12684992653) (lf 8120901657) (lf 3277107) (lf 12684992653)) (node (lf 12282290327) (lf 778319) (lf 3252619) (lf 12282290327)))) (node (node (node (lf 2617368583) (lf 1531963) (lf 16242229475) (lf 1425454)) (node (lf 100615582834835) (lf 5973352521) (lf 1135037413930401964) (lf 123159932829786)) (node (lf 127005338427527) (lf 132506252353741) (lf 68727329366109) (lf 127005338427527)) (node (lf 11879702697) (lf 121510733439179) (lf 3440975) (lf 11879702697))) (node (node (lf 1138699) (lf 33539064504349) (lf 62129454243913) (lf 119856968712216)) (node (lf 50031738724379) (lf 129206509478091) (lf 64329148424243) (lf 136354877866086)) (node (lf 58827026571307) (lf 119860996235410) (lf 778303) (lf 58827026571307)) (node (lf 133603213598867) (lf 68725987057749) (lf 3408225) (lf 133603213598867))) (node (node (lf 11745222795) (lf 139100905971869) (lf 59930565173323) (lf 133051376877596)) (node (lf 8043618171440365453450) (lf 14832738507) (lf 68727597867093) (lf 8043618171440365453450)) (node (lf 1417261) (lf 5570617367) (lf 3547567) (lf 1417261)) (node (lf 9002857885867424759956) (lf 139103322218653) (lf 3309933) (lf 9002857885867424759956))) (node (node (lf 12013723795) (lf 1745101) (lf 68727060930667) (lf 119859250413626)) (node (lf 53328528777241) (lf 114363102478534) (lf 1990887) (lf 53328528777241)) (node (lf 25841409253391) (lf 103972048137830297449857048) (lf 3522871) (lf 25841409253391)) (node (lf 66524279136309) (lf 53332555735073) (lf 3449251) (lf 66524279136309)))) (node (node (node (lf 10134560903) (lf 11584834534455804051482) (lf 57731273252903) (lf 1785946)) (node (lf 12282159251) (lf 15638077641) (lf 13577380161132188991568) (lf 133055537627226)) (node (lf 7046832169) (lf 1080987069898653896) (lf 14020102025498824900668) (lf 7046832169)) (node (lf 16174686377) (lf 120960977617098) (lf 3293523) (lf 16174686377))) (node (node (lf 9597722763) (lf 68723570745373) (lf 66528037642281) (lf 131951596797976)) (node (lf 10537361547) (lf 129206509461643) (lf 1666395090623021106) (lf 136355146301546)) (node (lf 58827026554891) (lf 7852433491) (lf 8658067553) (lf 58827026554891)) (node (lf 1089973376486105234) (lf 68725718491165) (lf 3162467) (lf 1089973376486105234))) (node (node (lf 13892706439) (lf 4228341807) (lf 1630362445917470762) (lf 119858445107246)) (node (lf 121506572230805) (lf 14027432077) (lf 139104933028083) (lf 121506572230805)) (node (lf 7315267629) (lf 1540282755110715414) (lf 3309861) (lf 7315267629)) (node (lf 31339772698647) (lf 8265136760400524181660) (lf 3441009) (lf 31339772698647))) (node (node (lf 14161436819) (lf 6912811079) (lf 68727060930605) (lf 131953878499386)) (node (lf 1482925) (lf 113813011087502) (lf 2039929) (lf 1482925)) (node (lf 11142112669538808283150) (lf 136904298930377) (lf 3506491) (lf 11142112669538808283150)) (node (lf 66524279119897) (lf 106390194929471083827036192) (lf 3391869) (lf 66524279119897)))) (node (node (node (lf 13355835527) (lf 103916399583387) (lf 1612345298024710182) (lf 1966192)) (node (lf 48932092911641) (lf 1663051) (lf 132507057856689) (lf 128657893703776)) (node (lf 15637749927) (lf 63227623530515) (lf 139104127525053) (lf 15637749927)) (node (lf 63225610018867) (lf 120410617757850) (lf 3490135) (lf 63225610018867))) (node (node (lf 13624270987) (lf 16980091067) (lf 132506789404873) (lf 100066027552796)) (node (lf 120407060603027) (lf 1053962173263995018) (lf 134706483716275) (lf 138554572243056)) (node (lf 129205167038635) (lf 14832804051) (lf 3162371) (lf 129205167038635)) (node (lf 12416622771) (lf 123709890977949) (lf 3359079) (lf 12416622771))) (node (node (lf 1204243) (lf 12617973936) (lf 130307900137643) (lf 113261912113206)) (node (lf 990878240020267148) (lf 1695823) (lf 139104664330421) (lf 990878240020267148)) (node (lf 15906218155) (lf 6510288969) (lf 3440943) (lf 15906218155)) (node (lf 11437260579116744491030) (lf 794719) (lf 3391859) (lf 11437260579116744491030))) (node (node (lf 954848893111279762) (lf 12027736546106405347334) (lf 132507057873101) (lf 119860592590926)) (node (lf 56628540153895) (lf 62128917192783) (lf 13872528070710125068344) (lf 56628540153895)) (node (lf 96768768688294) (lf 1117015867454554312) (lf 3178821) (lf 96768768688294)) (node (lf 12416639129) (lf 15101264080) (lf 3383707) (lf 12416639129))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b1e17f83e105c1 0xbca364c29504e1 0x16fa365c2f70522 0x17bc2af45bf8bfe) (w 0xdb430546cd8b82 0x1b462f785ec8d9f 0x175a367c6cf0c45 0x16c2369c5ed0bde)) (q (w 0x1b5e2f686d58bde 0x2236cc42d09f5 0x1b7603786db8036 0x15462a885fd0a61) (w 0x17b427f46df8bd2 0x17fc2d645ed8a92 0x16b42ff85fc8dc3 0x1b961fb86e38a62))) (q (q (w 0x107c2e1c54b0b85 0x1ba636f86d88dcf 0x112a375c2b3072d 0xb3436446ed852e) (w 0x174a378c2f50ddf 0x1732379c5fd0bfe 0x9a423d85810bce 0x16060a1818488f7)) (q (w 0x19322e6c10302e1 0x13fa2f3c6950752 0x181c29846df8dbe 0x61408d81148deb) (w 0x24407546f78302 0x1bc637882f68df3 0x2237dc13502e5 0x17cc2b246fd835e)))) (q (q (q (w 0x1bfe0e484e68acb 0x10b428086d30931 0x6c2369c53308de 0x57c2914701837e) (w 0x11f4252470382ba 0xff419e86ee8e0b 0x1c1e1ce839b07f6 0xffa384c20301f1)) (q (w 0x17e42d7470b86f2 0xc341ff470d8bee 0x1c4602d80e88e1f 0x1642389c5b50b65) (w 0x65c13245918bb6 0x1c5e18883fe8e2b 0x3e22c9c5b50b25 0x5840cb8719848e))) (q (q (w 0x1c7613282610e37 0x168a2b6c5490ad9 0x1c7e2d685a38bfe 0x15c22bbc54d0aed) (w 0x15dc2d445718bf2 0x1c862d185f48aef 0x1c8e05a80b70011 0x1612392c16104a5)) (q (w 0x1c9e2ac82690a8e 0xf1c394c30904e1 0x1cae1fd83ff0796 0x14c2396c3bb0e51) (w 0xc141fe46038c06 0xde41b982710796 0xf1c138472f8e56 0x59413147318796))))) (q (q (q (q (w 0x1cd612585270e67 0xe72384c2070e11 0x5fa39bc3c3055a 0x16c33f410d821a) (w 0x152c2b046578cae 0x1cee02880088e73 0x2239ec30504e1 0x1d06061873f818e)) (q (w 0xef41fe86ef072d 0x1d162f7859c8e87 0x17a42ccc5ff0b31 0x138c16a85208e8f) (w 0x176c302474984e2 0x5d42b0c5310ac2 0x7fc04980a08e97 0x158e2a785628e9b))) (q (q (w 0x98a2c7c7450b1d 0x1d46125874f8316 0x17da3a9c3c304e1 0x16cc1fa47558bf2) (w 0x63c07c454d8a9a 0x1d5e02880e88b67 0x62c07c4759818a 0x1d7602d81808eb7)) (q (w 0x3e23afc57f04d1 0x92c1314761840e 0x3c42a385588ec7 0x156615a839c8a8f) (w 0x39a3b2c04f01d1 0x1da60608767811a 0x223b5c18f0eb5 0x304004476d8282)))) (q (q (q (w 0x16c076476f818a 0x1dce0c9825e8ee3 0x16323bac2b50011 0x16922c6c5ad0bfe) (w 0x166e2cd87778bf2 0x170420e47798712 0x14f435245498a92 0x1dac3b1477b8a72)) (q (w 0xb3c1fe476381f2 0x1df602d830505e6 0x92c3bfc19504c5 0xd2c06d80828f03) (w 0x1e0e03280db8396 0x1e1605480a707f6 0x72c03380d50105 0x1d343c280e7068e))) (q (q (w 0x3560ff82610126 0x10723c2c3210d21 0x35c0414787885a 0x1a7a06bc0670696) (w 0xa5c22447898806 0x181a3c5c4a9094e 0x14ec35e46078b6a 0x8923bdc77b0d42)) (q (w 0x12aa3c6c2390352 0x17623c7c2950536 0xeb4347454b8a96 0x11a22ecc6470d4e) (w 0x12423c8c15d02d2 0x484131479385aa 0x1e560e48503041a 0x1cfa2e3c5ff0b8d)))))) (q (q (q (q (q (w 0x18623cbc091011a 0xa0c17a479987be 0x8cc09a82188f37 0x3cc07b820c8f3b) (w 0x8a403981b48f3f 0x17bc2f047a1844a 0xbdc16682be8bc3 0x17723d2c2f50f47)) (q (w 0xb5424745dd8bfe 0x4a42ffc4ab094e 0xb5422484aa8f4f 0x1e9c3c5848f04d6) (w 0xe7c16782bc8f53 0xf407447ab8736 0x198408186908f5b 0x15ae2fc856a8f5f))) (q (q (w 0x94a39dc0570e75 0x17a428047b1838a 0x6fc0e282268f67 0x1ede3aa85ea8f6b) (w 0x52a3dcc15b01f1 0x1eee113822b02ba 0x154c3dec5f30a7d 0x4dc3dfc0f10002)) (q (w 0xdb427f412f825e 0x1f0603780e6826f 0x5da2efc5f90bbd 0x25c07347c3826a) (w 0x20a3e3c0c30f8b 0x29c11c87c9868e 0xb23e5c2610142 0x6c073429d853a)))) (q (q (q (w 0x150429f80008f9b 0x150614882868a7f 0x26c17b82f309e6 0x1f3e0018007056a) (w 0x2643e8c0970011 0x17b62f685fa8fa7 0x17523eac0bb01d1 0x1f3c07645d58eaa)) (q (w 0x1f5e01182f48f9f 0x12d23e7c0c70f9d 0x150417947d9898e 0x56c0a6454185ee) (w 0x1f762fc855c8fb7 0x1f6e0c287db0305 0x97a1edc33f07b5 0x3cc07a819704a6))) (q (q (w 0x19ec09a865a8fbf 0x1f860e081b48cb7 0x15e23f1c30b04e1 0x131c28c454f8a9e) (w 0x1f9604280e68af3 0x2402a80570ca9 0x7d409b46558186 0x1f9e03880e6826f)) (q (w 0xbdc3f4c02301d5 0x40c20f47eb80ae 0x1fbe02b80ea8fdb 0x1fc6020804308d5) (w 0xc4a3f9c2b305ed 0x1fd625384a9052e 0x1fde01e803f08d5 0x6023fcc47d08c9))))) (q (q (q (q (w 0x8b429247fb8286 0x11f429047fd898a 0x200608d81128fff 0x1eb2401c0550011) (w 0x13a420748058082 0x13cc207480789d6 0x1dbc0a4480989e2 0x3ac020805700b6)) (q (w 0xf043a9480b81ce 0x20361a284e28ea7 0x172a0e1c1c30a49 0x5840c045cb8bb6) (w 0x46c0c045db82ba 0x20460208184901f 0x73427148138fb6 0x85a40ac5270a42))) (q (q (w 0x4d422c48178346 0x206e2fc85c89033 0x123240ec1c10361 0x234004481f8942) (w 0x1722411c0911043 0xd2429345c98fba 0x15fc2f985948fbb 0x209602d860e8b2b)) (q (w 0x3e22c5c5f30b15 0xee439648278496 0x20a61fd83ff0e5b 0x39c01d86550cad) (w 0x15c37c465581d6 0x20ae1f186168caf 0x126a416c46f0a35 0x17bc2e0482f88de)))) (q (q (q (w 0x17be1dd82708b83 0xbca418c34304e1 0x494224483380b6 0x12a2224c4a50952) (w 0xddc1384835861a 0x20e61498270906f 0x17ba2b5c56b0b49 0xd9c27f45a58772)) (q (w 0x20ee0a281848bdf 0x123241ec5cb08b1 0x2106292883f82d2 0xc2439e48438a42) (w 0x1e4c0b487328e7b 0x1e4e02d82f68e67 0x98a422c30d05dd 0x664423c265038a))) (q (q (w 0x15fa424c0f501ee 0x15fe13480010f7a 0x1c040d881c104c1 0x6740d087be8e03) (w 0x14740e684e68f7b 0x984090820c89cf 0xc44138484b84c6 0xffc16983fa909b)) (q (w 0x9ac1378381109f 0x214e03680ea90a3 0xf9c30a485581d2 0x1c9e39380f090af) (w 0x21661fe829507f5 0x99242dc3450a41 0xa5c1ff485d8ed6 0x2186149828490bf))))))) (q (q (q (q (q (q (w 0x218e01d801d0011 0x1492432c2b305dd 0x7ec3b54867877a 0x21ae26386de90d3) (w 0x1802371c6e307e5 0x14c41c3886d8eee 0xf7429b83a710df 0xe242b581da90e3)) (q (w 0x15ae12a83210346 0x21ce15082a70afd 0xe6c1cb80430579 0x21de16c848e90eb) (w 0x197443cc0c9044d 0x65c253487b84ae 0xb8c2c683f090fb 0x11bc22a458d85fe))) (q (q (w 0xc8c18d857e90ff 0xde41b982708647 0x20de1b888369103 0x21da426c30f1099) (w 0x21de25584a502ca 0x612441c3a70715 0xec179480f901e 0x49c01648858086)) (q (w 0x221e2418462824f 0x3e2444c48101f1 0x1b541f9488b8412 0xbf41fb459d8b3a) (w 0x22361b683f28dab 0x167a447c24d04c1 0x14c2303c5310c0e 0x57c0a448918c02)))) (q (q (q (w 0x22561d986e29127 0x180244bc3a70dc5 0x17de29885f70bf2 0x1e4407c46018a2a) (w 0x16162c282688f23 0x145a44cc1fd01f1 0x57c235489b8bea 0x1b841f8489d8922)) (q (w 0x16d42cf45fd8bfa 0x1b862a786088b3f 0x15ba10dc5310436 0x76c304856f8afa) (w 0x21c0fa857d8a62 0xbcc00f82ee913f 0x22861198216803f 0x992451c1eb04c9))) (q (q (w 0x65c25588a58252 0x3ac00a80a2914f 0x7c14348a98122 0x1c7c1fa48ab85de) (w 0x1bce37985308e3f 0x3e2456c42d0831 0x135c29048af837e 0xabe15788aa9163)) (q (w 0xe5a459c2710e7a 0xaaa45ac2b10776 0x160c13442ab8066 0x55e0ab847a8b07) (w 0x112223dc5fd0a61 0x165413445fd861e 0x16562da85a884d3 0x14c2066c0cd073d))))) (q (q (q (q (w 0x9bc18a45a98dc2 0x1b861e085208b6b 0x119423180450575 0x16a62d48216916f) (w 0x136445cc3c70a41 0x22f60ca80f89177 0x21b6298886d0711 0x22fe1fe834307fd)) (q (w 0x89a460c3b90dd5 0x129a461c0b9047a 0x1cc429048c58856 0x232613c82e0918f) (w 0x22363c2790d8d 0x10f425248cb80de 0x139e1a484e6919b 0x4da36cc5390db1))) (q (q (w 0x13c41d41378a76 0x220e1ee88829077 0x16323e7c0510f9d 0xf7444b458d8a7a) (w 0x150e2a18000912f 0x3c2000c5450001 0x155407845458aa6 0x3c62ab80f08aa7)) (q (w 0x14c20dec5690379 0x181429845558c12 0x6f62fc81bc8a63 0x161a2abc5f30b6d) (w 0x17cc2ad45698be6 0x161e2e885b88ab7 0x16222a9c5d10aa5 0x16ac2cb45898b56)))) (q (q (q (w 0x150e2d585428b2f 0x22c1c5ab0b05 0xb5440f40018af6 0x16ae12b879c8af7) (w 0x21ea2c6c3e10b19 0x14dc44b45b784b2 0x15ae1f1856a8b73 0xd761b2835d0b05)) (q (w 0xbba1b2c1cf01f1 0x57407c45d184e6 0x17e615288c88be7 0x1c9a302c0af1141) (w 0x26a219c4310866 0x1040a546098036 0x1c03a87ba8f3b 0x21ee379849a903f))) (q (q (w 0xd4a44bc19701f1 0x225a3a3c4ff0e8e 0xab445548a1832a 0x163e2c782e69193) (w 0xafa467c4870891 0x234617a82ef007e 0x12942558165091d 0x210642088b891a7)) (q (w 0x22e607480c50011 0x235613d82750afd 0x2dc074803701bd 0x23663bb889091af) (w 0x20246dc071065d 0x37c07180650396 0x42de48dd81ce 0x238601e814a91bf)))))) (q (q (q (q (q (w 0x98c10382031179 0x1406748e384c2 0x66407a825291cb 0x21ee237887a91cf) (w 0x23a60c3822d04c5 0xd5a390c7210711 0x21c3a348eb810a 0x23b60f582608e8f)) (q (w 0x228a445c2051115 0x1c8428c48a3830e 0x1452390c233015e 0x1d541c384b1089e) (w 0x17a42f585a30bba 0xc14382f4889f 0xe22477c2bf007e 0x23c628c8605095e))) (q (q (w 0x1cea479c70904c1 0x57c248473b812e 0x23de44e846291eb 0x21ca3a3c1f50e8d) (w 0x171247cc27b04ea 0x11f445b45c58b06 0x11e42c185ce91f7 0x10122e7c15908f3)) (q (w 0x7c00448fd91be 0xff200fc395110a 0x494452439585f2 0x23fe3eb80ea910b) (w 0x3e2390c3ad0e41 0x11d43934901848a 0x61c24e447788ee 0x1c9e0f584f904ca)))) (q (q (q (w 0x99413081610331 0x17a439385009207 0x1c9e2f484fb0ba6 0x98a482c22d04c1) (w 0x24260ca89078476 0x125a379c6f3092d 0xacc47b490b88de 0xeb405788f091ef)) (q (w 0x24360e6852691e3 0x98413181210331 0x5840918198921f 0x3540ff826104ca) (w 0x244e16784629223 0x235248ac27b0afd 0xa9443748d58162 0xf441e9827090df))) (q (q (w 0xf4e3b0826487a3 0x205442dc34310b5 0x24662378514922f 0x129a48dc4050965) (w 0xb9a48ec4a9052e 0x9ee13d8355001a 0x135248fc40b08c5 0x6ee27d85010376)) (q (w 0x135616382c305c1 0xb84019800d0001 0x184193400d85ca 0x2052019c35106aa) (w 0x22030c5210682 0x1cd407c432780e2 0x24862dd84048683 0x248e23f82b108c5))))) (q (q (q (q (w 0xaae17282ab05c1 0x125c24e82cb02ad 0x1c341f94157885a 0x131c48c470d8a32) (w 0x249615c839c9233 0x8a2493c23f0451 0x24a611587e18fc2 0x24ae14a829b0e09)) (q (w 0x24b61ce80750661 0x9bc1dd82b1116a 0x24c642683fc925f 0x207a499c27906a1) (w 0x56c3ce481f80ee 0x1e0c0544935844e 0x8a23c1c261014e 0x125a49bc23b027e))) (q (q (w 0x10fc469493988ea 0x24ac38b443f84d6 0xaf615e839c91a7 0x21d4198800700ea) (w 0x2a403280829277 0x6c193493d814e 0x39c18c88ea927f 0xb6447a48eb8736)) (q (w 0x1d7a47ac46308d6 0x1bd2155c2ab0b16 0x171421d454d8a9a 0xdf41ba82708877) (w 0xdf6105826486eb 0x162e1a182d30d91 0xe5a2e2c47f0949 0x2fc1cd46c9925a)))) (q (q (q (w 0x221e1588886817f 0x24b624282410a4d 0x250630185e10961 0x149a272c1cd09c9) (w 0x3e2128c48504a2 0x2134382494389ba 0x25160d480f88e0b 0x251e13a808910e5)) (q (w 0x1712499c3211265 0x181c49945c5909a 0xb6416883969293 0x253612489009297) (w 0x242a4a7c2d304e1 0x1224291490b85fe 0x254e11d825e92a3 0x23c22e8c29f0ba1))) (q (q (w 0x17441c348f18466 0x168e2cc85a306a2 0x23dc47a826f0d91 0xbbc14988aa8ba3) (w 0x255e19e86ea92ab 0x17424acc4850a45 0x4c13f45d18566 0x2052009c35306a2)) (q (w 0x255a13fc2710906 0x1d400f48158686 0x7e15986eb073a 0x1c6236bc6d707e5) (w 0x9b41eb46eb8496 0x168e19085a28e33 0xe2a4abc20104c1 0xbca4adc6f50b2a)))))))) (q (q (q (q (q (q (q (w 0xc1c3f1495d856e 0xabe13582ae860f 0x11f4495885b04e1 0xbdc02180e88fc7) (w 0x2586220887c92bf 0xe6a2f2c5830bc9 0x4e422d432b8656 0x2fe19680be92c7)) (q (w 0x442196c1390f7d 0xb5441f47bf8236 0x123241fc5250a42 0xa0417a496584de) (w 0x3840b380468503 0xc841a9416781be 0x25a6190835092cf 0x1b222bbc5770431))) (q (q (w 0x9fa4b5c8370776 0xa4c468427f8e62 0xa4c49588d092db 0x1bac291492b84d6) (w 0xff41bb873092df 0x136c292497187fe 0x25d626d852292e7 0x12924bbc54f0431)) (q (w 0x15aa4bcc27105b2 0x1224445456b810e 0x25f6182883692f7 0x148a4bfc1c904c1) (w 0x8e407c498182ca 0x1c361d9870c9307 0x261607a80f70331 0x12cc18f81d3034d)))) (q (q (q (w 0x16f42b284050962 0x74e23b85470a8a 0x14b426385ed0a31 0xa6c092844a863f) (w 0x134426784768acb 0x10dc21a81d28bdb 0x1b6411b82350466 0x246428a84ff09f6)) (q (w 0x177429684c70a32 0x1b442d787550b5a 0x48c48141d38b62 0x2bc1c44987814e) (w 0x262e11d888a9313 0x11a20b1c1630331 0x50c115498d828a 0x2646119851a931f))) (q (q (w 0x10d621a843708ed 0x9c24c9c1470455 0xe7a4cac3cd0792 0x70411549978192) (w 0xf1c29349998452 0x740be87be9337 0x26760c9817e8f7f 0x108621084a30305)) (q (w 0xcba4cfc05305ed 0xc843bc49a1867a 0x1d41cb477992d2 0x171441b49a3873a) (w 0xcf41cd49a586e2 0x16c17a49a78686 0x236e19e88da9353 0x103620684c309e9))))) (q (q (q (q (w 0x24ca3d1c7a31351 0x8922c7c2790b1e 0xb4415d49ab8356 0x6ea4d6c46b08ca) (w 0x81c13241bb8bca 0x26be10182608bcb 0xb3c41c49b1848a 0x98241cc2f305ea)) (q (w 0x8c04d49b3848a 0x247c205889c936b 0x2276084817e8817 0x89248fc23b1305) (w 0x16aa4c1c22900e6 0x6343c545ab815e 0xb34189418d81e6 0xe7419f894e936f))) (q (q (w 0x57c07c494f873e 0x26ee0a089289373 0x10224afc05112bd 0x224c23148df91be) (w 0x172422c489388d6 0xbcc148894e937b 0x68c25a49bf85ee 0xa7c23684689383)) (q (w 0x271616983169387 0x5c225ac5df0969 0x68c0ec49c78ac6 0x139628e84e483b3) (w 0xe7228ec331073d 0x3360668331067e 0x272600180070135 0xcc23dbc7b70a2d)))) (q (q (q (w 0x40c34e49cb867e 0x273e0488008939b 0xfec1ff83c90e79 0x274e02b879a93a3) (w 0x1cc2245c48b0a4d 0xff24eac58b12da 0x1e641fd89d792fa 0x276e0e081b693b3)) (q (w 0x12324eec293050d 0x1494112815f0796 0x110c25249df8a46 0x1194168846a8887) (w 0x278e13c82e493c3 0x198a2b0c56102ed 0x96430849cd939a 0x279e1d983f293cb))) (q (q (w 0xe2a4f4c2ff05c5 0x14bc29683a90e3e 0x27ae064822a8e3f 0x2444f6c05501d5) (w 0x27c6061876693df 0x184a4f9c1ff0c21 0x5fa4f9c9f304aa 0x3e2431c18110c6)) (q (w 0x241e1038203120e 0x200a4fac23b01f1 0x241c4f94803809e 0x1c7e152871e920f) (w 0x241c10382030eb5 0x241e4f2860e8eb7 0x218a3adc1ff0eb6 0x4ec4c1c2291306)))))) (q (q (q (q (q (w 0x148c1a484e293cb 0x23406080ec93e7 0x1b5e36b84fe93ef 0x3ac3f7805b0225) (w 0x1c86190872093f3 0x5fa4fdc1c50449 0x24b24fec121023a 0x24b6120848513e6)) (q (w 0xcba4f9c2410f41 0x1f7427149ff867e 0x4ec2ed82288fbb 0xb740234a0181f2) (w 0x27ee0df89fa85bb 0x194a270c7dd09c1 0x19c2329c3a70752 0x4ec30747dd8ede))) (q (q (w 0x28160fd80f89407 0x281e31580ef0c81 0x3e2504c2570c1d 0x9543084a0b8492) (w 0x19c41d4864084ab 0x283e23e84a6941b 0x5fc02a811d0229 0x16f42034a118302)) (q (w 0xa9417044078a8e 0x112c2b2885e9427 0x8340e282630326 0xbfc38f485f8252) (w 0x285606482288e3f 0x1a6a502c1fd1409 0x194e32986450766 0x188250bc4c70d69)))) (q (q (q (w 0x1b5a50cc625098e 0x8a236bc52f0a5a 0x286e06280e9007a 0x28761fd884f07b1) (w 0x1b7607486dd044d 0x148a50fc1210f71 0x16744b34a2189ae 0x288e20186648b3b)) (q (w 0x28236eca1b0db9 0x24401380a70f92 0x1f264f7860a804f 0x1daa512c23904c1) (w 0x1f244834a278472 0x28a616c848c8f93 0x28ae29285230286 0x3a2516c1c913f6))) (q (q (w 0x1dbc0744a2f818a 0x22e64fb88b89463 0x1da4519c803120d 0x1f263e4860b1172) (w 0x37407082db008d 0x2e440180e885b7 0x50c4d648b9920e 0x28ce51980e8946b)) (q (w 0x160451bc02101d5 0x103251cc00900aa 0x28e430e4a3b89de 0x28e651980c5120e) (w 0x28f6208842909e9 0xffc50e826d0629 0x28ea4efc9df10a2 0x217c4ef8a3d11b6))))) (q (q (q (q (w 0x241c0c987c9013a 0x3bc38f485f84c2 0x183430c86150c3e 0x843d1861710be) (w 0x22e43e480eb0046 0x28cc06480c50156 0x64c02a8a39089a 0x7240df818b1116)) (q (w 0x241c3b5823904c2 0x218c10f82628e3f 0x244838a330e3e 0x3a238fca33018a) (w 0x1eaa42fc71f0182 0xf6245cc0070fce 0x98a46dc26b04da 0x8fc49389df82f6))) (q (q (w 0x3044ef8228924f 0x176632985d8943b 0x163409485ff0c3d 0x185415280f906c6) (w 0x21622c6c6170c3a 0xc5445f48db91b6 0x123c25388db04e2 0x82430c848f90a2)) (q (w 0x2742c680f90252 0x8ec49380490f92 0x22e450e8239047a 0x1c7c060805b0286) (w 0x241c42f817b04ca 0x4a4104848e8b1b 0x9942c685d901f2 0x2740a1817b1172)))) (q (q (q (w 0x304493805b0f92 0x287411c823d0476 0x276483871f10be 0x30404e87c10455) (w 0x824132409d8e3e 0x148c514852482f7 0xe841ac83fa891f 0x8e451682608b1b)) (q (w 0x130c1c889fe8e3f 0x217e08781828f93 0x249e00d80210305 0xb4c398875307ad) (w 0x27921e8c34907a2 0xffa4f2c16902ca 0x9bc18949ff85f2 0x28a617f83f4943b))) (q (q (w 0x28b60c1803d0299 0x48408e80f313fa 0x28ce216849893fb 0x10fa51cc23f04bd) (w 0x1ffa21fc26d109a 0x149a486c47d121a 0x129a1e8c52307a2 0x11f4291443d887a)) (q (w 0x28fe152838a947b 0x1bce29a846f0de5 0x112a127c24f0a49 0xae4004444b8536) (w 0x1d1e1b387469483 0x1b9e20186e70a61 0x256e12b80af12b5 0x290e33d83670c55))))))) (q (q (q (q (q (q (w 0x3e2522c3211311 0xc52523c94d0e9e 0x5a43c54a4980b6 0x293604c80089497) (w 0x18c2527c7d301d5 0x1a92528c36106ce 0x2946528863b06c6 0x18b22dac26d0b69)) (q (w 0x92c12f4a5386c6 0xa640164a558316 0x9ac440871694af 0x49408f818294b3) (w 0x9ac15f86ca94b7 0x297e105826094bb 0x29861d0839b0bb1 0x1c1a531c2750875))) (q (q (w 0xe40234a65877e 0x15ea01cc0e101ca 0xd2427240e182ca 0x139626c86e08693) (w 0x110a2bdc535105d 0x14cc2bc430b8616 0x15e629a882c8887 0x17e2370c3e312cd)) (q (w 0xf9449945f987ca 0x24ae14a892a905f 0x24b2499c53d1451 0x14f4485492d81ee) (w 0x25261f289489217 0x1c7a41cc3431071 0x3d4013471f81ee 0x22e606188b8804f)))) (q (q (q (w 0x1ba2514c27914c5 0x14cc43546e98a72 0x9ee1f3827a90d7 0x25aa464c26b1191) (w 0x14e4393496b86e2 0x25a61f189688e4f 0x24ca4f4c3e113d1 0x14e448c493387c2)) (q (w 0x26ee00389ba9233 0x21ba013c005004d 0xf8c3bc486f87ca 0x163e1f3858e8ef3) (w 0x168a3d1c05b0f45 0x14e40ab45a387c6 0x298e1d6844282af 0x91403e80b505b5))) (q (q (w 0xe841cd407d800e 0x299e201841a85b7 0x97a472c00311c9 0x57c0a64a698f3e) (w 0x1072535c45f008a 0xa942c7441d84f2 0x98c1248a048b1f 0x13cc0894a6d84ca)) (q (w 0x4340c6411381ea 0x276a537c16902ba 0x1400d81e909e2 0x14bc296870c93b7) (w 0x29c605a87c48e1b 0x2812539ca5d050d 0x5fc132826302ba 0xe841ca4a7584aa))))) (q (q (q (q (w 0x1ac421686c4872b 0x29e605b80e894ef 0x95453a81e304c9 0xff441883fe83c7) (w 0xea430b483190a2 0x95c0f1860e94eb 0x7e17c801e83c7 0x119423180450291)) (q (w 0x29ee12d852284af 0x3ac07481e71021 0x79e5048255009e 0x3e403981fb03d1) (w 0x5f400480970f8a 0x79c12a8a4f00aa 0x78c504818f0316 0x78e02c87d682fb))) (q (q (w 0x12420f3c2330885 0x1b0212ac46513c2 0x1ada408c6ad085a 0x1502504c6a9085a) (w 0x1a3a527c003056e 0x116a53ec6a30dc2 0xbe42fc4a7f854a 0x2a0e0be86129503)) (q (w 0x3dc3c6879d044d 0x13844a8478d8472 0xecc36b49518912 0xe5424e436d86da) (w 0x98c11d8a04872b 0x131c35d4a8584ca 0xeb434c4a878d7e 0x42c0f44a898ca2)))) (q (q (q (w 0x15ea546c1991517 0x2a3e2bc85d58baa 0x88a0d6c1ad0449 0x148a05ec23d017a) (w 0x14b4446422389c2 0x6b4496452f8a5e 0x1b82446c23b027e 0x2594271492d86ce)) (q (w 0x88a4b2c48f0446 0x1192548c96502ca 0xb6a549c25502ca 0x166449642db8632) (w 0x14cc2fb8442952b 0x2a660c7889c952f 0x9941fd81230f05 0x2a760a18a989537))) (q (q (w 0x97a0edc1a303b5 0x4d43094a9f832e 0x2a8e081861a9543 0x1fc1b24aa58c22) (w 0x26f437d407f8372 0x17240ba41b9826a 0x100c1b2c10308aa 0x6e433c865d0ce6)) (q (w 0x3b430e829f0092 0x73c0358065073e 0xd92032c0c30b6e 0x1974339840304b2) (w 0x5f40dc406b8cf2 0x1874024829f00d6 0x1bc03b80ed073e 0x1fc07c80c300ca)))))) (q (q (q (q (q (w 0x1472032c3430c1e 0x3240a58007008a 0xd0c1eb8065142a 0xdd441b8525111e) (w 0x142c27584e909da 0x11b423e8487093e 0x61c54f87730a46 0x2a7c4a1825f032a)) (q (w 0x116375825f032a 0x19e4339858f0cdd 0x4d430e40658cea 0x1de0cb817a80d7) (w 0x1fe4bd8045808a 0x140c03f8a7b094d 0x892022c0450a0e 0x8fc291407f847e))) (q (q (w 0x3ec095817e8373 0xd96077860a839f 0x7621ebc53b0dc9 0x91c13041d982fa) (w 0x127e4e3855488ab 0x141e0be85350a61 0x183a28ec17d0b51 0x6840ef458f8206)) (q (w 0x16a619089c08343 0xb8c13c82a50d51 0x40c35445b785ca 0x5d437d86670b93) (w 0x250e1e688808ee7 0xa024bdc3450701 0xe2a140c73d00ae 0xebc2c145778aee)))) (q (q (q (w 0x1b7636e80e6937b 0x11aa49cc3011271 0xdac36a49c18572 0x26f61d889bc8dab) (w 0x101e26384d1080d 0x5c40b9800f020d 0x7cc0f78546820f 0x126427c851689a3)) (q (w 0x2d605a876689f3 0x41e2a2855b020d 0x11bc28385cb08ad 0x156e4bb85548a8f) (w 0x114628d84510715 0x23224bbc84701f1 0xc1444048c9860a 0x28400c829c938f))) (q (q (w 0x660e281cb014a 0x154214ec91d0ea5 0xdc41fd4a1582fa 0x294436f4a7b9262) (w 0xd1c0724a9f8f32 0x205e0be8816954f 0xbce36589c505e5 0x1b2e0948a0f13f9)) (q (w 0x27160be83a90a99 0x9c2554c17b104d 0x1e3e254878f05b2 0x20da48dc4c51235) (w 0x3f43de4aab8776 0x1ef609681330202 0xffa556c20504c1 0xf3439e8aaf906e))))) (q (q (q (q (w 0xf3441b4ab18792 0x1721e6c3fd07fe 0x13242594ab38036 0x2ad62dd80f1080a) (w 0x12a255bc1eb111d 0xd0c3c74ab988fa 0x130c03a87c88f1f 0x2aee39883fa8f93)) (q (w 0x11a2083c135020d 0x85255ec15b02ca 0x100c2a34abf826a 0x2b060e285228a8f) (w 0x2b02365c1910d95 0x100c25b4ac18392 0x2b1614f82f09587 0x2062222c44504e1))) (q (q (w 0x2aac1ff4819854a 0x640f44aab87fa 0x1f6200cc1c101ea 0xe9c34c4ac78642) (w 0x16e430b4ac98d8a 0x2b3602c81829597 0x217a567c1430c1d 0x163c30d485f80b2)) (q (w 0x2b461d386168b1f 0x1fb2569c17f0c1d 0x58421e47ed84f2 0x1640c2443d82d2) (w 0x2b5e1b0862295ab 0xecc3124ad987e6 0x2b6656c8adb8c1a 0x2b7630a82ff0c3d)))) (q (q (q (w 0x188256fc76b0c1d 0x1db43074ae18356 0x2b8e29a86a08edb 0x1d2a572c3630c15) (w 0x2b74372474b8206 0x2ba6520846a95cf 0x69a568cad10c49 0x2b441f9406380c6)) (q (w 0x19fc0578642834f 0x146416485ce95d7 0xb041c542c98a2a 0xe94448854d0eee) (w 0x196e32d86b68b9f 0x1472576c4350939 0x40c20e4aef8346 0xd0c1a580a2883b))) (q (q (w 0x1a14237868695e3 0x68c19084b695e7 0x2bde274862095eb 0x2be625381690bfd) (w 0x2c605880b30a85 0x1ee257dc31d0afd 0x40c53347b9824a 0x8fc44b896494cf)) (q (w 0x1a1441786a892cb 0x25461258950905f 0x209c57ec8bd04c5 0x2c06216841c95ff) (w 0x123a035c06b0c25 0x1a62581c0f7048e 0x1adc36286510b56 0x225430645ab8cf6))))))))) (q (q (q (q (q (q (q (q (w 0x14dc35f48958c4a 0x225c1e94b058a7a 0x2c1e12389ae87a7 0x3e2584c9b11415) (w 0x92444b4b0b9212 0x11f44b04b0d84ca 0x2c3e13c86aa92c3 0x1832588c6cf07e5)) (q (w 0x8fc3094a7594ea 0xd961b2860c9627 0x1a3258ac3b30ca1 0x193258bc6430766) (w 0x18f258cc6bf0766 0x2c543624b1b86c6 0x2b2e5658624962b 0x1c5258ec94d15f9))) (q (q (w 0xd8c319471583fa 0x18b40778642963f 0x2b74568847a9643 0x1a5a23dc3e914a2) (w 0x191434d869503a6 0xd2c04041d38d32 0x6ea040c0dd01c6 0xc0c16386d10676)) (q (w 0x1b8c301842d0dd2 0x3dc4a840e387ae 0xf5e23e82568377 0x13cc0ddc1bb081e) (w 0x2c8e3fb8a4e92a3 0x2c42592c2ff0dc9 0x21ac35d4b1195a2 0x151c35e4b278d7e)))) (q (q (q (w 0x1b0435786b70cb6 0x1e322a3c67b0d8a 0x2c9c35e41a98352 0x187c50c86d88f1b) (w 0x17a4593c6230c36 0x15443d94b298aa2 0x70e12381c28f67 0x25624c0c981091d)) (q (w 0x10b43d949598496 0x70e0e181b69657 0x92c24284e112b1 0x2566506866e89c3) (w 0x126a596c1650331 0x16b456c4aed95da 0x11bc50b4b2f8aa2 0x13dc1b08b28942f))) (q (q (w 0x254c09f8a929663 0xe741ed839e827f 0xac447a86c887b7 0x2c3413042b184de) (w 0xd9459748f59366 0x654236825692a7 0x8b43aa825f0a2a 0x131c297870d0b5e)) (q (w 0x190433c867b0766 0x254c0be862b0cfa 0x13b452888f506ca 0x13cc20783e902d6) (w 0x159c031451589e2 0x17742a984b30962 0x16b40fc81f7046e 0x131c29786d70e1a))))) (q (q (q (q (w 0x19e433d84030766 0x19f433a86730c82 0xd944a9817d0c56 0x14542768a5111ea) (w 0xfa40e884f109e6 0x7e605b875680c7 0x2ca20a4c8050291 0x18c27984ed0d9e)) (q (w 0x2002031ca8309e2 0x9940db81e9003a 0x3ac53884f31362 0x6439245158126) (w 0x13c428a826104ca 0x18e0b580630126 0xfcc2d68a830aa1 0x14be54189528a2b))) (q (q (w 0xdb22a9c17d0f65 0x19e433d8641098e 0xdb60be862b0cfa 0x2c722b3c2490efd) (w 0x202367c1fd03f6 0x2dc07480371416 0x18a01bca710012 0x7fc100852f0d9e)) (q (w 0x2ec23d452f80c6 0xdc04c87ef01ce 0x14bc309817d12a6 0x7f410081ff03f6) (w 0x281c1b6403780c6 0x5452b406382fa 0x85e0be821686db 0x85210cc17d0431)))) (q (q (q (w 0x5f4302421582fa 0x14be0be86fa88f7 0x284a1f3c3e713c5 0x3dc270460587ca) (w 0x1b3e00e89da89c3 0x2a6a03ec0f700f9 0x14d449c46d7840e 0xf861f086d48df7)) (q (w 0x210236ac5391465 0x5f42bb470d878e 0x660e280188aef 0x86a392c2590e95) (w 0x5f43b9421b82fa 0xf8e1f185b68e97 0x16722adc17d0ab5 0x5f447843dd87ba))) (q (q (w 0xa0613682808b3b 0x2bb21efc3df15b1 0x5f40ed45b78a66 0xf8629d83e083b7) (w 0x2afa1f2c3e5147d 0x1364386477382fa 0x1dfe29a887a8e1b 0x332158c9230561)) (q (w 0x9b450e40cd807e 0x99411c88969003 0x2424502890904c2 0x2a1a420c037100b) (w 0x188c28c851b142e 0x16c43688b2690f7 0xcfc13782bc8b63 0xfca15ec7ab0662)))))) (q (q (q (q (q (w 0x97a478ca510b62 0x87c1108009151a 0x13cc207813f04aa 0xfa42ec88f0827f) (w 0x1af454385ee8443 0x259c36145ef8c6e 0x16643aa822d10f6 0x16b42d781d31436)) (q (w 0x294444a81a70fa2 0x39c00d80850126 0x22561f485d901d2 0x88642084f30441) (w 0x2104312890510f5 0x17640d385af0eaa 0x54004487b87d2 0x3ac43d8359014e))) (q (q (w 0x31406082210126 0x8864208037112a 0x974114815b11c1 0x97605c823d01d2) (w 0x1f1400d80cd0011 0x33606480e901ce 0x31400480150f95 0x24c3b480e701d6)) (q (w 0x974066822106ca 0x886276803702d6 0x11b41ee851b0d85 0x2cbc234822d03a6) (w 0x51c01f8a1b0eaa 0x29441f987d10b5e 0x39c00d80850126 0x74e1f485d901d2)))) (q (q (q (w 0x5ac3b78099027d 0x8840e980c1018a 0x240a09fc0371082 0x8f436e41d3804e) (w 0x74c00442218172 0x24c3b480e7018a 0x13b409f41d386ca 0x2104110816b03a6)) (q (w 0x4fe2788037019a 0xd940d384f30b61 0x98a0d3c3e914a2 0x8f4538808102c6) (w 0x7fc0fd81fd0172 0x804420816b034e 0xdc066813f03fe 0x6b40ad82628103))) (q (q (w 0x4fc0408a050476 0x5944b24037806e 0x20611f81a90446 0x3e209fca750dc5) (w 0x2040fe81fb111a 0x8fc130826312ae 0x2a42040c03702d6 0x2a0c09f4163930a)) (q (w 0x1cdc2468060834f 0x184c0be86e515ba 0x69c28a83a10736 0x6a60be86e280c3) (w 0xe841ce82b315cd 0x184c0be813f0352 0x6a601b816b12a2 0x30c0db8a8b0011))))) (q (q (q (q (w 0x6b607a81a7018e 0x6dc0f4810b15d1 0x69a085c0f51012 0x69e01b888f0102) (w 0x29401d8067019d 0x294404980e701d6 0x2041f481a706b2 0x6b20d3c037111e)) (q (w 0x18406380c3149a 0x984125888f0102 0x5ac4818037034e 0x2944049898680c3) (w 0x70a0d3c26506b2 0x39c0f4806701ae 0x48c1b2874d0126 0x91c132888f0236))) (q (q (w 0x18407c806784c2 0x984123824b034e 0x5ac040803707d2 0x1b8c1d0834080c3) (w 0x6b61f48a511506 0xd94126816304c5 0x7f40fd81ff035a 0x20401b816b00c2)) (q (w 0x290404c810a80c3 0x5f409f88930186 0x20240d486130fe2 0x240c01b888f02d6) (w 0x20403084e10292 0xdc0b583e9034e 0x42c03389028217 0x281401b808102d6)))) (q (q (q (w 0x18601b806109c2 0x1c740fe81fb15fd 0xde276803700c2 0x3e2030c1fb08a9) (w 0x2063c080678e2a 0x3e201bc4f1006d 0x11bc34f410b80c2 0x13ec21a8516827f)) (q (w 0x7dc3688755076a 0x21ac3018891152e 0x58e263817d0466 0x69e27d84150961) (w 0x1de42d386d10bc2 0x25a20d4c3210712 0x16642ee86d1034e 0x69e19085f50bf6))) (q (q (w 0x18ba0d6c0370c31 0x5b420d41c38e42 0x171c2a8840308ae 0x11bc36a85d30b7e) (w 0x192c531869282db 0x10b42f5816d0eaa 0x110a0e9c4c70db2 0x193434a83ad034e)) (q (w 0x69e30d84c703a6 0x18d40b6c42d02d9 0xd9c319863703a7 0xbe445f41a7834e) (w 0x2a2435b8271151e 0x202a0fbc1a70d7a 0x22dc0a382018fa6 0x8b420781f704aa))))))) (q (q (q (q (q (q (w 0x8020fbc8db0922 0x2a3c35a8a931646 0xeb445f82f9062a 0x193c35d869704e2) (w 0x8b4428840f03ee 0x189406688db030e 0x984132823b047a 0xbe42d140cd835a)) (q (w 0x1274349882f0a26 0x166421686d30daa 0x1a441d6891883ef 0x152c0fb86490d52) (w 0x17a42f585f10eaa 0x18ca0fbc4c709fe 0x74e0fb836703a6 0x17bc19083ad089d))) (q (q (w 0x74c359864d0d2a 0x8920d3c4c7034e 0x98c0cc815b03c2 0x3340fd81fd13ea) (w 0x5ac48884f302d6 0xc5441840cd835a 0x2a5433741d390a2 0x110c0be85f50c56)) (q (w 0x235c00441e1952e 0xfec42c8381068e 0x24b40be860683ef 0x80631e867d0d36) (w 0x1ce4297425d83c2 0x1b0c35d86b50a0e 0xefc12e43418cf2 0x36407480490682)))) (q (q (q (w 0x21404c81f70742 0x6dc12b81e90a8e 0x46c248825314e2 0x8b40c38161130a) (w 0x214413082651206 0x103c06681ad1222 0x175448c40d982d6 0x1a4c1b381a8836f)) (q (w 0x131c0db86a90c6a 0x175c2bd86748353 0x21ac27f86d102fa 0x6a41d083fb06b2) (w 0x69c2a341a9898e 0x163443541a782d6 0x98c0be822d152e 0x19b20dbc1870c26))) (q (q (w 0xd64435817d00ca 0x3ac3f783ff0092 0x240d4809905f2 0x17bc50a85e880cb) (w 0x2dc03241a98cee 0x39a032ca710156 0x6dc0d3806503ca 0x244406c81eb0352)) (q (w 0x3340b58547035a 0x29dc1b3855280cb 0x1940d3c63d0cfa 0x3640f581a90a8e) (w 0x5ac0d68911019a 0x6640ad8a9280cb 0x1ec40ae846483cb 0x20c439981e504c6))))) (q (q (q (q (w 0x7960fe891111b6 0x664596815b08c9 0x1940f2894d04c6 0x5ac20780cd035a) (w 0x19d2032c0d903fa 0x15ea0b6c67302da 0xd641b3863513fe 0x5f428386df0a96)) (q (w 0x5b60d384c702da 0x151c0b681b70c49 0x1b6a0b6c16b0352 0xae407480e70f8a) (w 0x2cb40ad84690726 0x290c18f41a78332 0x11920d4ca9702fa 0x98c3d8815d02d2))) (q (q (w 0x74c42c83bf034e 0x2444032816d0ba2 0x103c066816b035a 0x19606c81fd03d6) (w 0xd9c0be88110f65 0x18e436086790d76 0x244406c81eb00ca 0x196066816b035a)) (q (w 0xd9c52181c30c4d 0x5f446c40cd898e 0x196279806481b3 0x5b633783ad0c81) (w 0x19ec19080d91311 0xb206cc6991512 0x296406a80eb002a 0x22f206ac7150126)))) (q (q (q (w 0x1c54130826303f6 0xec02e41a780ca 0x9940b08066836f 0x19fc192891480cf) (w 0xd54017828d0596 0x13ec28b86e106a6 0x17a42fa87450012 0xe042a886030666)) (q (w 0xe840b683fb02fa 0x131c042809703c2 0x44c0f44097819a 0x25c10041138382) (w 0x1b1204bc08511b6 0x44a06cc65101b2 0x25e06c822d012e 0x44e04c86cf01d5))) (q (q (w 0x20c4186816b012d 0x35403389b311b6 0x19440281a70226 0x5b2033c621035a) (w 0x3340d486df02fa 0x23143d94097898e 0x19f41b3817d019b 0x5a406c80970c7a)) (q (w 0x25e11680f90ace 0xd9c0be81690199 0x18e4360867901f2 0x7ac0fd825b012e) (w 0x19440280d50e2a 0x19e03381a7035a 0x31c074803f073d 0x25e45f83310012)))))) (q (q (q (q (q (w 0xfec01f833d0731 0x213406383b901d2 0xfc1cc40cd8012 0xcf400480c701d2) (w 0x25a06ac3fb0702 0x1f1c1308113019a 0x5a4279878a812f 0x7ec07c819504c6)) (q (w 0x1c544028067012e 0x29da032c1ad00ca 0xfea033c7b310d6 0x183204bc3c9154e) (w 0x1bbc36440cd875a 0x22041ff40d987fa 0x3cc4048256834f 0xfec1b989308353))) (q (q (w 0x7861d089308387 0x245a032c4ed00c9 0x21520f2c48d13aa 0x147c00483fd05d6) (w 0x7940d4846b1646 0x44c40484f30e56 0x984125823f0292 0x7a6589826083cb)) (q (w 0x7de33f8a450c85 0xd5437082790d21 0x18cc540862e8403 0xd641b383ff0c6a) (w 0x3ac0db80e684af 0x80412b8622836f 0x6a40fb81b7010a 0x74c42c83a10a3e)))) (q (q (q (w 0x13cc126816b03ca 0x98411f811310a2 0x1f1c39f87068353 0x1ddc2c881a9077a) (w 0x180c44885310e8a 0x6b408981e902fa 0x18840328261047e 0x1cc43a483fc8353)) (q (w 0x6a436b837906e6 0x1bac0328061035a 0x1fa0d4c06504c2 0x2a4424289b9128a) (w 0x10b408341ad8446 0x1a7c2648739086e 0x138454f85310f66 0x3e4528817d029e))) (q (q (w 0x1a9435186a10ce2 0xfec4068524820f 0xf1c2718980829f 0x41c0a780f909c2) (w 0xdc0f581ff030e 0x7f413181ad03a2 0x1bac03280610352 0x20403281a903fa)) (q (w 0xde276806500c2 0x21441ff896d1061 0xde278803680cb 0x1a42040c16904a9) (w 0xff2083c649015e 0x63c307414f877a 0x6b63db86d88353 0x20420f2c3610ce1))))) (q (q (q (q (w 0x18ca033c7b300ce 0x286437441e986ce 0x18e40f3863c83ef 0xe840f3c3670c4e) (w 0x17d424e82f907f2 0x5f421685510ba6 0x58c338425786b2 0x1a8c35086310c8e)) (q (w 0x247c5418b310d4e 0x131c0d6425b94a2 0x19dc339846f1486 0x6b633a867d0cf2) (w 0x18e0be80630ce1 0x63c48f886904c1 0x97601b860f150a 0x21a4130825b0c45))) (q (q (w 0x24c00c425b831e 0x96c0ff826104a6 0x20b2049c18b09e6 0x1a9436286b7162a) (w 0x15443c685f500ce 0x5a4116840f08ca 0x434528806302ba 0x94c0f581ff02ba)) (q (w 0x24c423826304ca 0x21a4480826080c7 0x29b40c5818f00c6 0xdc307825d00c6) (w 0x24e01b860e80c7 0x1aec35f83a10885 0x4361ac825707f6 0x1d542a583950885)))) (q (q (q (w 0x10b436c85eb0be2 0x19dc3398a43098e 0x95e0be867d0cf2 0x1a5442c87c701a9) (w 0x19dc221859d0742 0x7dc35d86bf0c9a 0x22442fa85710eee 0x61c11682570aa2)) (q (w 0x13cc43482610226 0x97403180370c1e 0x19240b1867281ab 0x1ac435686ab0c66) (w 0x35612e84f301aa 0x7a42fb810d1485 0x61c031825701aa 0x13cc4348261045a))) (q (q (w 0x188c01b825d0c1e 0x63c4348261129a 0x15fa06ac0370c1e 0xc9413e8277076e) (w 0xd4c1aa8443063a 0x17a42f585990eaa 0x24263802f0db2 0x19f433c86770c82)) (q (w 0x5f40fb861e805f 0x295c054402f805e 0xbc30d40a987fe 0x23c04a80a906b2) (w 0x94c0e58019010a 0x984116818b031e 0x63c0318b0903fe 0xdc12e860f09e6)))))))) (q (q (q (q (q (q (q (w 0x188c06a81ff04c2 0x5f423281ac8033 0x19c3c6402f881e 0x17dc0f38a4280cf) (w 0x19c1ac83fb0742 0x8b40b4815d005e 0x29242ed402f84a6 0xe8442883fd10b2)) (q (w 0x17d423286b70af2 0x1af433d817d0aa2 0x9240ae802f0d8a 0x18c207889902d2) (w 0x211c01b825d0c1e 0x7fc0f58263045a 0x66279801904ca 0x1c54307819312ed))) (q (q (w 0x98c537860e805f 0xdc00c802f032a 0xd84353401989e2 0x63c0c58900805f) (w 0x1d3a01bc26504c2 0x291c30740638492 0x23e0b088e680cf 0x24c00c806110b9)) (q (w 0x8b4095821480c3 0x7ec0fe8762812b 0x66049801900c2 0x1a82030ca2d02fd) (w 0x19ea049c6bd06c2 0x63c13240a983ca 0x4361d4869881ab 0xff413180e10a4d)))) (q (q (q (w 0xf9a089c3cf049a 0x13c517416385fe 0x72e0a289c0835b 0x9c20f3c3211585) (w 0x12040c641f7919e 0x1fe40ae83d6831b 0x7f628f829c83f7 0xee021803b0a81)) (q (w 0x21920ffc32515f5 0x215a12bc2b3129e 0x231a12dc0990fde 0xcc212ec26b0906) (w 0x1e641cf839d0772 0x9f6061832a84ef 0x9da146c0c70ab1 0x1f1c00480c7056a))) (q (q (w 0x20ac42b84f104b6 0x9de028895c84b7 0xa7604281eb03b5 0xc34182870d0e79) (w 0xc7e1ff87988597 0xff2195c3670c59 0xd063cc882b0b4a 0xe56004805711fd)) (q (w 0x221ccc0c71249 0x1bfc13043b58cae 0x39c465840d09ce 0x21941c7839300ae) (w 0x255437887cf077a 0xc7c38588590526 0x9b412d879909de 0xe3e42b882b0682))))) (q (q (q (q (w 0x1efc088811d04c9 0x15c20884f50852 0xa4c37888651352 0x9b412d831f0536) (w 0xe3c42b882b0682 0x44641587991556 0x1bda18fc3fb0f31 0x26c07541418282)) (q (w 0x1e7c3d8434190aa 0x215a1c7c26504c6 0x1e6441583b90e52 0x1c021c9c11105a6) (w 0xcf41a2840d04fa 0x96c18f84ef0702 0x4443cc88570612 0x221dbc3931056))) (q (q (w 0xca41cb82eb0df2 0xa34088873d04fa 0xe4c41583b70f32 0x8421443b790ae) (w 0xe3c07585650136 0xe5c05d82eb05d2 0xe0419e89a704fa 0x20ac12d831f09ea)) (q (w 0x215c184830d0726 0xedc20881110f32 0x1cf413e83b484b7 0x20ac3cc828d0222) (w 0x96e12d88570726 0x3241ce82eb01d1 0x215c1c9882b04b6 0xd141fd425b8222)))) (q (q (q (w 0xc3412d88430e7a 0x1e641c98857060a 0x1cb44ec425b8222 0x4443cc825b1056) (w 0x6740de425b90ae 0x1fdc074407980f2 0x22cc19488c0837b 0x96c41582b30816)) (q (w 0x215c184830d060a 0x3b213ec1110f32 0xa0c3f940ed80ae 0xa344d1800900ae) (w 0xacc47b840f0b4a 0xc1412d827d1056 0x1e6442b8309061a 0x71c041427d8222))) (q (q (w 0xfea053c0a3014e 0x20ac1de873d102a 0x44412d827d10ae 0x96e2a881118f32) (w 0x15e213ec1f50c69 0x8cc2bb428d91d2 0xba61528111015e 0x11641f282110af1)) (q (w 0x15442e585950bea 0x14d40be85070dea 0x134a108c11108de 0x8144d943058bc6) (w 0xa36146857a8613 0xc7e135826d07a9 0xca608881030ac1 0x11221c0c5370c31)))))) (q (q (q (q (q (w 0x129a169c2d305b2 0xa941084393914a 0xede0ae81488423 0x1a821dcc1111429) (w 0x27bc004413f827e 0xf760c7817a87ab 0x11bc40c440b81f2 0x19fc17f8694881b)) (q (w 0x35610380d4882b 0x26c4031843781f2 0x113e23e891c8887 0x188a22ac26b0e31) (w 0x187a235c61f0a72 0x1bf43dd44818a6a 0x1a145798456891b 0x4fc35344b18d1a))) (q (q (w 0x2c1457186a6827f 0x134e08886028993 0x21b2273c8491095 0x4441a844ff8222) (w 0xfde08883f686a3 0xe2a1f9c11107e5 0x4441c4438b8222 0xe1e08883868713)) (q (w 0xfc21fac11107e9 0x4441aa43f18222 0xd5e088835686ab 0xe321a9c11106a5) (w 0x444171438d8222 0xb9608882e485c7 0xb9a170c11105c1 0x44437142e78222)))) (q (q (q (w 0x144e088886a8a0f 0x227a28ac1110af9 0x44436f45178222 0x151e08885548a83) (w 0x1bd22a5c1111121 0x44429845518222 0x154e08887468a63 0x86a006c1110019)) (q (w 0x444019421b8222 0x1556088859c8067 0x23aa26ac11109a9 0x44415545598222) (w 0x4e08880128557 0x256a2b0c1110dc9 0x4444c445658222 0x15e608886f28aef))) (q (q (w 0x25022bec1110dcd 0x4442a6457f8222 0x166608886008a9b 0x14722cec111152d) (w 0x444228451d8222 0x168e088877e88a3 0x127a2d3c1111389 0x444392449f8222)) (q (w 0x16c608885ce8b5f 0x2bba2adc1110ab5 0x44407145bf8222 0x171e0888b2a81c7) (w 0x279a100c1110401 0x44458845cb8222 0x174608887b28b9f 0x2c9200cc1110031))))) (q (q (q (q (w 0x167c1aa41118222 0x175e0b484a88bab 0x19ca2eec1930c1d 0x29ea2f1c6490466) (w 0x128c28545eb8b4a 0x99453d83ff0692 0x17be57b84ad04c2 0x17ae2f783770bd5)) (q (w 0x169200ec01d0229 0x17ac2848a7b0e2e 0x14261f38690822b 0xffa240c4810c49) (w 0x4a407c45eb8f1e 0x154438983f08bdf 0x28a2f8c53b06c2 0x264a2fbc3fb01ae))) (q (q (w 0x4d410d45fb818a 0xa5414988648c03 0x32c03887aa8527 0x181e19084fe8c07) (w 0xc3c2e2844103ed 0x1c120fbc26b04de 0xc841c64441888a 0x17160e28524888b)) (q (w 0xaea09cc1390645 0x233415742bb859e 0xc1e185830704e2 0x19da185c9fb0f41) (w 0x218c30746398346 0x193e0c2860e8c9b 0x19e626188091475 0x54e0ac81530431)))) (q (q (q (w 0x142a0acc3bd1275 0x20c0514697852e 0x1a8e1e783fa8147 0x21d2356c7171575) (w 0x14fa35ac48708fa 0x13ac30d40318062 0x19cc2d7865c8a7f 0xc841c446bb8e96)) (q (w 0x1b0619083568713 0x22da361c47d07a1 0xd5a231c463059a 0x12d42a546cf8b3e) (w 0x1b4614f838a896b 0x14c2369c2b3073d 0x81c01346d5907a 0x29644ca81c28db3))) (q (q (w 0x1b8e1d383f28dbf 0x28e13682950145 0x4ec11d818b1305 0x14d412d889a84db) (w 0x740bf429588de 0x57c111401d8302 0x288418546e58616 0x2b52373c15b02ca)) (q (w 0x164c2a846e9821e 0x1ed423e879c8de3 0x1b52379cac113f6 0x1e7411246d5854a) (w 0x1d419746f5844e 0x23ba03ac33f0722 0xbba1c8c8ab059e 0x1ac0bb42ef859e))))))) (q (q (q (q (q (q (w 0x1bfe56a860e82ef 0x1c161ad835f0b09 0x9822fcc6f10bf1 0x10a238cc263143e) (w 0x1bb238ec4ef0822 0x13ac21484a314b6 0x1bdc21381848e43 0x1e3c1fe442780b6)) (q (w 0x9e42ea85508e4b 0xff416b80de8bab 0x131c2cc472982ce 0xc8e19183508e5b) (w 0x8d611a82370a89 0x51e2fd81470fc1 0x86a11bc04901d1 0x11fc183421b8346))) (q (q (w 0x32c40f87aa860f 0x1ed438c40cb800e 0x2e41218229111e 0x60408d85808487) (w 0xde413f411b8286 0x162c3c7427f86e6 0x17ee56e86188a8b 0x1a0a2d1c2ff0b45)) (q (w 0x19fc344868503ce 0x1cde3c4869c8d13 0x1d1428382db06a5 0x9e436042db89a6) (w 0x1cac4be89708d83 0xf2c120848a8e7f 0x806100867e8917 0xd523a3c14308c9)))) (q (q (q (w 0x1d2e1b18749810e 0x7460e8809d1505 0x1d3602d88530e21 0x623a7c0250f49) (w 0x744308852d09da 0xee001803a83a3 0xbd21e8c0e107a1 0x2602166c2f7059a)) (q (w 0x2ac06f42f589ae 0xe061c0862481bf 0x135e31285330c45 0x14ee311853b0c31) (w 0x53c1fe892b0e61 0x27ca3bcc30d0e56 0xd841f9477f81ee 0xfec1a280d88f13))) (q (q (w 0xd16137870c81b3 0xff22e5c5370b95 0x9642e6470d879e 0x1b8e29b86e28b9b) (w 0x180a174c3ad05d1 0x27943a34603800e 0xac644382b08e8f 0xb4a03cc22f00f1)) (q (w 0x3dc379422f84d6 0x28e14c80a285a7 0x9fa0b0c1610dcd 0x1c0a3427f86f6) (w 0x1b9e0c38264828f 0x2772120c2410dc9 0x14e42e346e58046 0x96612c83288a73))))) (q (q (q (q (w 0x1cb203cc1ed00f1 0x14f408843298a66 0x90607b82408223 0x191a168c2d10a4d) (w 0x1f8c43a4533815e 0x53c498830f067a 0x13c62788620861f 0x25ca1f1c3e30a11)) (q (w 0x42c26b4509848e 0x1e0426b410b8e2a 0x98a085c46b0216 0x622e3c18b0bb6) (w 0x175c13140198216 0x2a24362410b832a 0x6627680188baf 0x141a29ec53d0c31))) (q (q (w 0xe9c31745db95b6 0xfdc1fa83631636 0x124624888b68de7 0x12920c0ca930301) (w 0x11fc23184a90f72 0x7d42a044a593c2 0x4f609e801c8953 0x1a0434f813f0da9)) (q (w 0x23ea09fc4c90d1e 0x44435e44a5894a 0x1a3236ac68b0d4a 0x136c1274715874e) (w 0x1c5638a867e849f 0xe7a1a8c27906a1 0x129a396c39d1396 0x16c3fd875d14d6)))) (q (q (q (w 0x11840bc8720894f 0x614212846482f3 0x1e4c25384a102f2 0x5e602d89a90842) (w 0x193a210cb0f0d0d 0x24f2250c0fb0206 0x162c4bc402b8056 0x21c31943438686)) (q (w 0x129e1a883530cca 0xaaa2c5c2ff0ced 0xc842a942ab8586 0x220401587308587) (w 0xf1c1e780f5040e 0x128c223402b8796 0xc3d24297852e 0xa5e14b83fe8797))) (q (q (w 0x111e13c84031159 0x16a22a9c1350ab5 0x177c2b888170ffa 0x1e3600c86108ebb) (w 0x1e3e00c824d1095 0x110623e88bb0881 0x1aaa3c9c11b0c1d 0x1e6634a86b303ce)) (q (w 0x1a6434984470d21 0x112c37683fe888f 0x17160e485c48897 0xc84370859b0aed) (w 0x8a40d587188b37 0x12c12c41ab844e 0x2240d0404b8266 0x89e13783068343)))))) (q (q (q (q (q (w 0x8a633a84030ce5 0x1582183ca230ccd 0x941e5479d86c2 0x9602d81850dee) (w 0x9c21e5c1350b99 0xb9a149c8150526 0x17043f647ab8b26 0xb9c12c84d308a6)) (q (w 0x183a229c2790de2 0x1bf44c747b380b2 0x11f448988fa8f6b 0x17441a681dc8f6f) (w 0x106c20485bd09a2 0x151c2b785310b86 0x16f611c89aa89a3 0x156e28e87bd0ab5))) (q (q (w 0x17c23dcc2b7133d 0x1f343ea47bf874e 0x2b1c31247c58176 0xfea3e3c6170c46) (w 0x1f2e1e68ab112fa 0xd4a3e6c0230f49 0x6c3eb47cf8b3e 0x1f4e15b898c8fa3)) (q (w 0x1b4e038806d0da5 0x14e00180530281 0x183a0a0c2790f0d 0x20423247d7924e) (w 0x1d1e3a382548103 0x1f861fe89c707f5 0x103a3fbcb1f0d39 0x64c3b581810b7a)))) (q (q (q (w 0x17ba0c0c1430ff6 0x17be13288471212 0x14de29b83a70a99 0x172a3a3c1430e8d) (w 0x2ab438c47fb86c2 0x20161bd86d68ffb 0x1454404c22d11d9 0x5cc0ba87bd0ab6)) (q (w 0x7723dec5470ac6 0x99411681eb0ab6 0x15bc3de818704c6 0x26c41e947bd8a8e) (w 0x29642d281c287a7 0x1c96392870e9017 0x220a2f5c5eb07f9 0x1184390480d853e))) (q (q (w 0x43c374879b05ee 0x16602c885f0506 0x160205bc0b70ec9 0x772374c0210036) (w 0xd9c3a4472183ea 0x7f60fe87fe8e93 0x1b0a3cdc83907fd 0x47c03046c3889e)) (q (w 0x1354382406181e6 0xb92006c34d001a 0x47e08882ff069a 0x26521a6c6c31571) (w 0x16722a2c5450e2e 0x131c14a46c38466 0x2be453485fe852b 0x18122ffc0190326))))) (q (q (q (q (w 0x1ba430746058de2 0x14d4119851c8de3 0x7640e782148a6b 0x1c162778620839f) (w 0xe961d183a50ebd 0x28aa38bc23f04c5 0x62c07c85bd09b6 0x8fc38b8193031e)) (q (w 0x63c38f80f88e2f 0x1c7e11f82630326 0x1c5c38f813b0efd 0x14f430f413b8032) (w 0x88c28187028a7b 0x56c12f80f702be 0x57e11f80190efe 0x98413181611095))) (q (q (w 0x58607b823f0032 0x1bf439880910145 0x58411281a70182 0x1cd450d81ab0e32) (w 0x3dc11f848b0486 0x22a437e40a382be 0x148c22a84d906fe 0x59406b80c9044a)) (q (w 0x286c0d587190416 0x90c39a826104c6 0x28c0af80f7047e 0x2cb451c40a382c2) (w 0x89206bc0f5037e 0x1e8207ac23f0ffa 0x8fc00c815f8e32 0x1140dc80f501ae)))) (q (q (q (w 0x35c26e815e81af 0x13a409d823f0032 0x3d600c84e681af 0xc8431783670d31) (w 0x29f20afc35506ae 0x3d20b0c631010e 0x64425813b05a6 0x23cc11f826101ae)) (q (w 0xf32051c23f0146 0x1ab206bc3c9109a 0x5961de8779061e 0x39c07489c91565) (w 0x1b404d41ab8032 0x640d588e5036e 0x1ae051806a836f 0x8e4130820509ad))) (q (q (w 0x82458584808373 0x88e03581b909ae 0x1ac0dc88a10901 0x142a035c22304ca) (w 0x9841328349052e 0x18740358aa08373 0x88e022838080d7 0x90e2e686cd14cd)) (q (w 0x100c25b834f083d 0x77c2e0855d0bbe 0x14b42e6855f0ada 0x22bc130425f8206) (w 0x120414bc197032a 0xbd44c281b285a7 0xa5c0b5846b0032 0xa5e16980a305a6)))))))))) (q (q (q (q (q (q (w 0x11aa169c0450a75 0xa5c131430f89d2 0x70418781b2852f 0x120400c8297047e) (w 0x6cc03b891e861f 0x70400c8af7095a 0x1e2a1a7c30f052e 0x8ec0b481b309de)) (q (w 0xa5c0e0801901f2 0x1ca21a7c34f061e 0x1c03980690a8a 0x70400c881d04a6) (w 0x1824074406981e6 0x6bc2f2825381ce 0xa5c00c8069043a 0x1f02034c30f069e))) (q (q (w 0x1a40d981b5043a 0x228414b81c10032 0x1a618782970382 0x2074037807301cd) (w 0xa5c00c8069047e 0x1a4169838080d3 0x8fc27481b280e7 0x70400c877b0992)) (q (w 0x1a614b806900e6 0x15b42e688a303b1 0x8542ba85730e72 0x3e2039c1030346) (w 0x17941be88471496 0x1e7c3d341b38826 0x197a0e0c019041a 0x18fc33082e9106a)))) (q (q (q (w 0x19ac4a6811502d2 0x82430e807301f2 0x1ac00c81c115ee 0x184c0e2822d0702) (w 0x992039c2650366 0x14fc26b80731316 0x5a6186872480e7 0x1ce131807309ad)) (q (w 0x6ce00c84eb1549 0xa9413988450cbd 0x116c20f8661053e 0x199c3328307022a) (w 0x29ea0e0caf70032 0x73428583770686 0x10ac07c820504c2 0x187430d8af70486))) (q (q (w 0x157c40d85c10382 0x13ac0d981710aba 0x61c0ca81970a5a 0x135c03580730702) (w 0x5c630a877900e7 0x5c40d9c2d300e5 0x706190838682e3 0x1f9a0e6c97515f9)) (q (w 0xf1c33c832f00ea 0x1a426d850910ce 0x3e403981b3008a 0x1d603981cd0912) (w 0xb7c38689af036d 0x1a437a80f901c2 0x6cc131848902d6 0x562070c07302e2))))) (q (q (q (q (w 0x3e4070886709be 0xb7c0398489090e 0x38603a81b302e2 0x148c2718ac104c1) (w 0x1cc0d980451336 0x1cc375807501c2 0x65c2f281b680eb 0x1d40b882df02d6)) (q (w 0x594039824d047e 0x2a92039c0730366 0x65c13140e18032 0x1fa039c07500e6) (w 0x1cc2354075926a 0x186c0d1825e80ff 0x61c03581598c26 0x13ac03480750c42))) (q (q (w 0x98c0b5807305ea 0x186a034c78d0c3a 0x187c0ac849514ce 0x8542ba85c309d6) (w 0x8b4039806b0346 0x13a4310878d047e 0x2c4c034406b80d2 0x1a4035861c80d3)) (q (w 0x136c581406980fe 0x1cc034848080d7 0x215406780e880d3 0xfec28f890e80e7) (w 0x118c2428483106e 0x103c0b589710e7e 0x120403484eb09d2 0x16d4377896a80eb)))) (q (q (q (w 0xef40a7873f07f6 0x1d603a848109d2 0x6e445b82051111 0x45403b870f109e) (w 0x2bdc25684eb081e 0x1fc28289a480ff 0x1d6034807514f6 0x1fe13188470be5)) (q (w 0x11aa0acc07509ad 0x1d41238069069a 0x2434469873082e3 0x5ac4c2815900d2) (w 0x11aa0b8c15902e2 0x92c1a641b380ea 0x1a40d980f9032a 0x5c603a84d702e2))) (q (q (w 0x11aa0cac3a10eb9 0x1a40b8815912c2 0x8fc0dd41b780ea 0x65c0fb834d0882) (w 0x5c40ac81b70366 0x1a6034816b00ea 0x29203ac1970bc9 0xb4002801701b6)) (q (w 0xfec1ff87830532 0x82c1bd8a5f0dae 0x88c034853c802f 0x1a6034853b00d2) (w 0x183c131819308d5 0x1d44130888b00d2 0x188206dc0690c1e 0x1b2c13241598972)))))) (q (q (q (q (q (w 0x91c12580f9047e 0x11ac034860f01b6 0x36c1238aa882e3 0x63c375417182e2) (w 0x36c034860f02e2 0x2be20b8c4d701b7 0x12020d9c2630bde 0x36c034860f0326)) (q (w 0x36e06d8480836f 0x1dc445843d0039 0x5c400c826504c6 0x1a430780db036e) (w 0x98c0ae888a836f 0x64c0db817104ca 0x1a606d80690c1e 0x1f3206dc0c70ec9))) (q (q (w 0xd0407580c50dd2 0x236c0e9805b0e22 0x3e410281bf10f2 0x63c0c58a2704c2) (w 0x46c50041718032 0x183a08dc1431332 0xb5c01c418f931e 0xe60e381c501ca)) (q (w 0x1aca0afc27302bd 0x131c2bf41b79412 0x16620dcc0690642 0x6ee03483ab08ea) (w 0x2c820dfc8f905c5 0x5ac0cc41c58612 0x7361028a248333 0x138a0fbc4c30c41)))) (q (q (q (w 0x1bf43104209895a 0x88e2568410843b 0x1882121c4bf0c41 0x12b40da425f897a) (w 0xa5e03483f6836b 0x1402169c06907e5 0x1a427d42e380d2 0xbd603484fc85d3)) (q (w 0x1882183c4ad0661 0x1a424d430f8982 0xd0e03484968663 0x12621a7c0690a35) (w 0x1a41fa435780d2 0xe0603483f086ff 0x13d21e6c0690a31 0x12ec31043f1895a))) (q (q (w 0x6be0d7862087e7 0x103a1fac0690939 0x1a428343f7895a 0x10460348514881f) (w 0x145a20fc8b10c41 0x22ec310443d80d2 0xd161a286208883 0x150212dc06904b5)) (q (w 0x1a42a3445580d2 0x11ae03484d288b7 0x154223ac0690a95 0x1a4298448180d2) (w 0x1226034886e890f 0x1552245c4e50c41 0x12b4364449580d2 0x1266256892e892f))))) (q (q (q (q (w 0xee224dc0691291 0x2fc31043b980d2 0x12760348560817f 0x26ea25cc4ad1251) (w 0x12b41a444bb895a 0x12f63e486208693 0x15f225fc0690ac9 0x1a42bf44c180d2)) (q (w 0x1326034854c8987 0x1142269c0690a39 0x1a42d3445180d2 0x127e034849e89af) (w 0xb2226cc0690b5d 0x1a42d842c980d2 0xf7e03483de89b7 0x38a26ec0690b7d))) (q (q (w 0x12b427040e380d2 0x138603485ce89bf 0x2642271c0690ba1 0x12b415844e580d2) (w 0x96603482588563 0x1882273c06909fd 0x1a4303448d891a 0xaf625682bc89d3)) (q (w 0x1e82185c4ad0615 0x1a435d44ef895a 0x13ee33c862089eb 0x90210dc0690435) (w 0x1a42ea4241895a 0x51e256814689fb 0x1e2227fc0690bf1 0x1a416d450180d2)))) (q (w 0x140e03486f285b7 0x362282c4ad0d11 0x12b413f40d9895a 0x141e03485da84ff) (w 0x1cb225ac0690969 0x1424310450b895a 0x93e12786208a13 0x28ac0690c01))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(6,826973266125254940452681080850),(9,103375185313602399072010312),(11,16711950489),(12,183),(14,8486322025807343861928),(15,1058466873409658961),(18,70730646931628243549544618),(19,828755250638954631),(21,1139534415615303833),(23,1135030259722166361),(24,1751915099662180358),(25,103375628089504463544025158),(27,12349464733),(28,8117508746471296827549),(29,126457729998987),(34,16980582641),(37,38689426612764127604891659),(41,8486434621845811880075),(44,1058472919918043271),(48,8634125667475641458857),(49,11745468573),(50,74962034905763281788067992),(51,98967322075182),(52,129),(53,1139544312495554741),(57,981886983818297482),(58,16174620825),(59,16712081577),(60,126034796605192810220724249),(62,12147990675),(63,11812561064),(64,9298240006267967348906),(71,76171181924159614625366172),(73,1117024664016519257),(74,1414234198319259698),(75,1013427026764472460),(78,12550848575),(81,2072763),(83,65289816381322892860866696),(84,1117015865373171770),(88,1824007880823758854),(90,10537345171),(91,11745337483),(94,842270998262947987),(95,990912325082046578),(101,8634062628076712738963),(102,85770296336475),(106,11745435801),(107,1121528813467705501),(108,1103505618529640563),(109,14698274955),(111,990878239617548315),(112,15435423783),(113,2515318406800869481697668424515616),(118,113809789468807),(120,222104838832168),(122,1117024661601108120),(131,8486484144393913065499),(133,16174940333),(134,9150566911255912357917),(136,4169401058206027333664),(137,139103926231197),(138,136905372737755),(141,1058448728514576526),(143,826978101976062305664023846926),(147,109963579039878),(151,32340684347767820887670790),(155,13872496542762679066649),(156,264946674531969441035981250566),(157,16980074671),(158,71032878224385271357874344),(159,5111761502069503500065462410526762),(160,13208413754460270616614),(163,8670811987839701573747),(164,102266259734699),(167,139103322202320),(169,1414190210337841178),(171,61147003124512628533347499552801423432),(172,16443531378),(175,103372308144005484750200854),(176,846824135148410006406043467831),(177,12322934004627232382990),(178,139104395993307),(179,8117486213078185050250),(180,132506252337328),(182,8043618171438351753274),(184,623994323650885639917781876888),(187,91282533294834617466273806),(188,8892389116447922110639),(189,16711549097),(190,516155),(192,9298217485518434066574),(198,9150670557278186627245),(199,1058448728715903022),(202,1032518461565267796311451033626),(204,1080961228892078127),(208,11437260581316103290899),(211,123709018439833),(212,11879653422),(213,113261375864984),(214,12550791307),(215,102816350888050),(217,1135039612953518256),(218,819754100241612915),(219,9150666053128802877545),(220,4612231017210795745342),(221,4612208498112677388350),(222,129207784128651),(223,826971452404443592235208032270),(224,1558308699163549770),(225,132506252443801),(226,75263233144804136408694817),(229,1058470171944280203),(230,16711639221),(231,52178486817342868605389232924977979442),(232,63),(233,9150666048179390709912),(236,11437499272096421175334),(237,11437499272096421175318),(240,132506252378205),(241,936862533691826311),(242,1008908579233275962),(243,13651108587333000847410),(244,1035911485299933273),(251,1099002567986659442),(252,13892821131),(253,76473450479738993235148974),(254,76473561187229983072297136),(255,4243124977508542398470),(256,846820508149536170097108516886),(260,1117027411990839411),(264,37783101309053563839307835),(266,1414163272303001642),(267,1414163272303001626),(268,1414163272302936090),(269,517946396431958042),(270,842271545871089778),(272,1532061),(273,15705333875),(275,1121528814138679501),(276,8634112156672665083962),(279,1117025214175879373),(282,1747465378990456861),(283,1261583),(288,76473708517960702596849779),(289,134705409581170),(295,1139531664151781490),(296,1139539913106366621),(297,100065894138002),(298,9298240006267967209642),(299,8670956116774760267930),(300,463901001343385614),(301,3383358),(302,1139544861915750605),(303,134705409843314),(308,186372858675272),(310,12550791341),(315,129206576603275),(317,12619077197076688879623),(318,8633760840166997958711),(319,9335110970919087186035),(320,123708951306375),(326,114861530230040104836759632),(329,1058466323519627468),(330,37783396492999086156791868),(331,1585320401054597152),(334,11437814574651831443511),(341,55497418989722276008234279252146061382),(343,1058472370229600461),(344,1058470171944525939),(349,995415378242396298),(350,70730241049186286936604787),(353,38690090862214756103020569),(356,7707625169460437423097580949741640),(357,9335147004664445804751),(358,113813212414094),(360,1139531665762771132),(361,1585320401323098144),(365,66194370657973196384632854),(366,130303671771274),(368,1504246261309063238),(369,1693419987324829752),(370,1504246261309030414),(371,1504245711217672206),(372,1693419988130267224),(375,995409880751382726),(377,8855446083207043825806),(378,1693419988130267192),(386,14757935755252007075892),(387,116562393710707),(388,16711590045),(389,6936818046562150465651),(391,14161436786),(399,1135030266232520905),(401,846778493180565610976403079174),(403,116008611299462),(404,4612231017211466842174),(405,927825094242934862),(406,264937001981570260300321669126),(408,1657386792527724592),(416,100065759838342),(417,1657386792527921232),(418,9335133493865563725938),(420,134705007009907),(422,1139543212648005808),(423,1711436585126035516),(424,1540287703315791951),(425,188022394601494),(426,188022394503190),(427,1657386792527921200),(430,222659225526348),(434,85772108308513),(438,114910240563337),(442,136903761952921),(446,16711549081),(447,1585320401323032608),(448,1585320401323098192),(451,1558296054712647754),(452,1558308699163549722),(453,1558296054712582170),(454,1558295504352788506),(455,76171477058551796005568664),(456,70730646945145091490701512),(457,132506990280873),(458,114363102019722),(460,129207382007947),(466,1747449987975569480),(474,113809722327178),(475,103916332499115),(476,3383355),(485,91277847448039477437923375),(486,1711436585662906428),(488,9335106458522226229425),(489,132502695157913),(490,96217536282762),(491,76473450479738993033724076),(493,76170591763467142023053466),(494,16711540905),(495,12987642871347533324320),(496,12987052816778052313120),(497,100953940049995798590119950),(498,12765628834750780792858),(499,1504258905759932430),(504,136354878374003),(505,16443400306),(506,1657386792259289136),(507,15436898419),(515,37783396502000237560561704),(517,136901278687404),(518,896306371543924372040243961903),(519,436899747295903776),(520,279253966913945622),(522,8855419053355559501905),(526,13208337187767436369967),(527,1139547610761887858),(528,1080990368231456839),(531,7637848362908904669318),(537,36573880323514957748928556),(538,37783396483989687744757812),(539,98967791960217),(541,36271648864107700828045352),(542,544969643463688217),(543,9298244509318174744777),(544,1139540463198052466),(545,11745337497),(546,1558308699096301594),(547,7261716727097430491967127309467727),(548,9150670557827942711496),(549,1117024664621424808),(551,1139543212648112304),(552,7708172341677700124820318760296474),(553,316944992623117139347880927246),(554,544999332492329016),(557,3539006),(561,8707921672962785812686),(565,3440702),(570,3407934),(571,37783101318056363772248104),(572,33853944816845430664527916),(573,11585118278274758623261),(576,3506238),(579,3473470),(580,3948017612972844769342),(581,1139540462795399282),(582,70729060313450380912541810),(583,9335151511563211866284),(584,623994324019996184319509495980),(586,940939013525403965817992208413),(587,990912328773484659),(588,1058469622188712051),(589,4243215057748501323838),(590,436897547735777312),(591,279249568330498086),(592,765690008891220007),(594,76473450479738995181469876),(595,103371643899063401802514511),(596,38690090862199910749888537),(600,896344759624742151614636867626),(602,522480784197009458),(604,6899902032168378056819),(605,6899902034917157068915),(606,9003029042994028437618),(607,3394610777814538248221),(608,4243233078742872473638),(609,522480785270915134),(612,436899746759032864),(616,174244678749413909686316057084322130526246),(617,32989308665882),(618,1504253408134668358),(619,3579078221850168524829),(620,463901001410535438),(621,3579078220201102409754),(622,517946946456313882),(623,1139547060938580083),(624,106394770402113081544810528),(625,544992735422562360),(626,14020088505352482938909),(627,414381199000584218),(628,517964540789899290),(631,6936818044912748806259),(632,1499250),(634,747786514375157185341655736334),(636,63145794043468081231188187460934246448),(637,9150684067525970772082),(638,463919145432891414),(639,3948067152568611627070),(640,1585333595798208544),(641,106394770266968805148852256),(642,916146359718113031114648567858),(643,9297861628023703846944),(644,139102986346610),(645,986399379404505203),(649,4612231017210124419128),(650,481917599077490714),(663,11142315338119512449038),(665,8264843959346414444571),(666,4612194957624229470234),(667,4612122917624391122976),(668,4464621029226359275576),(673,222652312666118),(676,1896072624640409638),(679,3547451),(681,4722848401019082498074),(683,3187043),(684,1540352033537867846),(685,38687840102699596475850778),(689,3547439),(691,16174653597),(692,3187015),(693,284754017687061764280986845209),(694,3449143),(695,3547447),(696,3416379),(699,12765561280206010277917),(700,4612194984016132833342),(701,13577366650333239574576),(704,1058448728514674830),(705,222656742391880),(706,224306009833544),(707,3285347),(708,3318087),(709,8855274878243026100282),(710,15100256345),(711,126455514587175),(712,3481935),(713,3514703),(714,3514715),(715,3318099),(717,34760011924706099892297750),(718,4612231017210392854588),(719,3514711),(721,37783101309056311812931632),(722,123709890977992),(724,13651113095329869160503),(725,6369300612288459218998474782474287),(729,98967926202540),(730,131955691233486),(731,911161652310523858267926855728),(732,4612122917624927993888),(734,133603213615274),(736,3449191),(738,139102986379445),(739,11745468558),(740,8634112112688173015079),(741,12987070831177165439005),(747,9298276025714439290973),(748,1135030266030686301),(750,16174686254),(751,3416435),(752,3449203),(753,8486340029207381065789),(754,11812544665),(755,8855419025868775497821),(757,132506252345520),(758,37783396502006285545832488),(760,544988887400448062),(763,68010047157495888950247560),(765,131956429406289),(766,74962293209726507833467080),(767,76171477306278366571520152),(769,8634062628076712550547),(770,38689574240771459292643390),(796,8855274888140710928435),(806,792727003308638254),(807,93469629595694),(809,1135026963334570077),(810,82469412519982),(811,13892788359),(813,9150639005139001606187),(843,9187577545777718304952),(849,139103322177693),(854,139104395993304),(858,76473450488742895968469198),(864,12618090917005437296662),(865,37783396492987538264776733),(867,12322934004627232383050),(871,235850747658262),(872,1558357077675171866),(873,1058466322848080019),(874,614090803299794646622169186336),(875,123709555024025),(876,92919202783367),(877,83022926962826),(878,12617998490),(879,132506251927705),(880,1540294300586934294),(881,12987070831177367224352),(882,126458401448087),(883,1507377),(884,1058448728514551943),(885,16980091048),(886,1117024664621293736),(887,119311240405195),(888,1058448726903808046),(891,8486322025257252274310),(892,10268819591),(893,13577366650333038387277),(895,932338592495231022),(896,102266796662930),(898,1892466),(899,123709823869082),(900,12416549017),(901,123709018415257),(903,132506252411087),(904,13892968602),(905,3514721),(906,9298140911124588765262),(908,12617941163),(909,139104395698353),(910,1053969871657287846),(912,93696215411453014768295958),(913,10537361542),(915,15200662114420969373776),(916,8302025711409318494346),(917,139103322177743),(919,139103322103961),(920,139103322218696),(921,138554573168849),(922,16980345005),(923,8634112177563386011744),(924,3481903),(925,113811735634063),(926,123709286916303),(927,139104932864207),(928,14698111110),(929,9335065931624279081170),(930,3449175),(931,9298240006267967332527),(932,1540297597712261145),(933,1540284403572727833),(934,13892968595),(935,70730204160208885702017159),(936,16979976365),(937,139103053766856),(938,3416445),(939,13892796555),(940,13893066891),(941,12416393279),(942,1032518465439183130982259023898),(943,213310893555784),(944,101716906573977),(945,139100301942952),(946,11745312907),(947,10336018579),(948,12550611091),(949,12081045679),(950,842267148361449518),(951,12550627462),(952,113811198787734),(953,11585037196439035723823),(954,986402131471908998),(955,3416411),(956,139104395993295),(958,123708951339183),(960,16980517037),(961,995414277253963912),(962,1035947768780996691),(963,13208413754460270542886),(966,54),(967,1139547057247461528),(968,1058456975791521960),(969,1058448728111824942),(970,1103485275215413400),(971,120406926368919),(972,916148173254470455440685531186),(973,1013431426153570446),(974,4722911471756240207904),(975,1116994424628682904),(977,8634058125027579388042),(978,8634058125027579117706),(979,76171219020309195453202601),(980,623996742093032377855052742828),(981,1932087675817869326),(982,11476877451),(983,8486484158686758821927),(984,9298010295746184970396),(985,113809051148334),(986,73450914353572713774268550),(987,76473450479738995382894798),(988,1058459725174530187),(989,8633918497494601515146),(990,316931390584224901643884478478),(991,4612231007314721243198),(992,12013748371),(993,91277847263391892178780174),(994,14698127495),(995,13651725658005238079538),(997,136904298848413),(998,70730204160200089608994951),(999,235851150409750),(1000,114363102060679),(1001,1062978718568669323),(1002,14698127502),(1003,96767157788718),(1004,13651153631026661179442),(1005,8633913992245169733770),(1006,1008891537675518010),(1007,9298244482926741102748),(1008,123709823770777),(1009,1139543212648243404),(1010,1261591),(1012,13355827335),(1013,13893189767),(1014,13208332681419029930031),(1015,13892763783),(1016,129207784136843),(1017,1058466322848465038),(1018,8892393616199191724208),(1019,1035951069798907993),(1020,1139543212648317098),(1021,12987070844371908952093),(1022,16711647403),(1023,1139544862318485724),(1024,123159598211278),(1025,11745247375),(1026,136904298537113),(1027,2040035),(1028,499769),(1029,132506252435609),(1030,12766061198457352970266),(1031,96218677321870),(1033,8633913992245169840270),(1035,11585073225236054728730),(1036,109411771653779054783848495),(1037,3416427),(1039,1053958323832209555),(1040,84122774093958),(1041,10268893322),(1042,13892706350),(1043,139100905963688),(1044,123709756735695),(1048,1117016416606290072),(1049,114363102478511),(1051,136904298930380),(1052,995414828620832910),(1053,129204361674891),(1055,9335151511563212128465),(1057,9335151511563212128460),(1059,1482928),(1061,1116996073896181912),(1062,132506252378321),(1063,15101264077),(1064,136354543018136),(1066,1204366),(1068,15101296841),(1069,139104060383445),(1071,1040445325188653191),(1072,119310837670022),(1080,4612122917624525439038),(1081,27506161805062804009533446),(1082,8634067138824709456076),(1083,9298244509318241820880),(1084,120409141239986),(1086,132506990739625),(1087,13356005721448725102666),(1088,123709622419609),(1089,12765709902292852490266),(1090,1908905),(1091,1139539913509396685),(1093,16711622828),(1095,16980050077),(1097,8670987639222433071242),(1099,132503232192684),(1102,1040428282691272873),(1107,16174940329),(1113,8671005666267071373512),(1114,1058469622188753101),(1116,128657558978707),(1119,15101239504),(1121,12550815901),(1124,1035951624051876045),(1125,98416425255046),(1128,8634058125577939419334),(1129,1139543212648308937),(1130,225330477507078993498721181706),(1131,120956816359563),(1133,1135030815786868892),(1134,8117522241875204046988),(1135,4206335084793312657414),(1136,1053937981860438159),(1137,16174776473),(1138,981886983818403975),(1145,12617875609),(1150,3911169165215450349574),(1155,12215238719),(1156,16174768301),(1157,111225787599529900205940815),(1158,1139543212648267957),(1165,111838699712602522761609266),(1168,222108463186019),(1171,96768768532615),(1174,12618117945200270843926),(1177,12987016787981905813536),(1179,129205167038618),(1183,116008611340426),(1185,1013431426757140633),(1187,225330477507074489898825342982),(1189,130306826453197),(1194,1035947225267167434),(1196,8265123232005697019962),(1199,13893157003),(1200,1139543212648358057),(1201,13355924648406880313355),(1204,1540294300586934342),(1207,139104597409960),(1208,139104932864208),(1210,1139544312226742453),(1211,11812569256),(1213,1117027412326547608),(1215,16443211957),(1216,9335151511563211866289),(1226,123709890822301),(1227,120410617757883),(1230,132502896591014),(1231,932356186829086859),(1232,119861331779730),(1238,8670987648019868237962),(1239,12617949337),(1240,12147990681),(1241,12349513885),(1242,896316391606640786),(1243,1008921229322182856),(1246,1824026575072108616),(1247,986402131404865678),(1249,129204025663563),(1252,100065759912075),(1254,8486511180284925698087),(1255,84122774159498),(1256,123709555335325),(1257,127007553347719),(1259,1121520017039106255),(1263,103365838463119),(1268,12322934001327489499150),(1269,120409074057386),(1270,11745280135),(1271,11745304711),(1272,14698094739),(1275,102814606057614),(1276,1035941725024346262),(1278,1053944579802652841),(1281,102815948431406),(1286,8264979100320718872634),(1287,1139543212648366256),(1288,8486335539904828006570),(1295,101716906614955),(1300,36271648783040158756298792),(1304,12550520966),(1306,71032730812578761746538634),(1307,11208343687),(1310,1139544862318485692),(1312,1058466322579603590),(1313,1116994972370542650),(1315,98967791927453),(1319,1058472370161959051),(1320,136354475475033),(1321,927825092632322126),(1322,139100570378413),(1326,8634058125027780444298),(1328,9298167934925336166493),(1330,123709756252314),(1331,108203104088588605979025455),(1337,579425459663898580501503492230),(1340,10537255051),(1341,136905372737756),(1343,13355924648408021327914),(1345,1523775),(1353,9298240006267967250602),(1356,127005338452137),(1358,1058472918575866025),(1361,126447528566823),(1362,126456051392551),(1367,136904298856652),(1370,8195009592078595304595239553302568),(1371,16979828793),(1372,1139543212648169648),(1374,129206173704365),(1378,936862535235256395),(1380,9298276025712023183453),(1381,9298140851200600817696),(1382,932341891634348167),(1383,129205167022126),(1384,138553095626845),(1385,96768433111086),(1387,16643792985),(1390,131955220553809),(1391,12081045550),(1392,102816485367922),(1394,10201342041),(1397,8043708243427744768027),(1400,995412625906122888),(1402,13651108582384392953911),(1403,2039922),(1407,139104395624616),(1408,108203325476538536891441199),(1411,16980025497),(1418,9298275991627162722397),(1419,9298086840441269624910),(1420,9298239962829606887517),(1425,1058472371437559947)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574520,get4 s2574520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0a254c0690951 0x1a402542c380d2 0x145e2de86208097 0x156a28cc0690aa5) (w 0x1a4229451b80d2 0x14763da862088a7 0x1882291c0690f79 0x1a426842cb8596)) (q (w 0x14b6034879c89a3 0x13e2298c0690c09 0x12b40b0406980d2 0x12b64ba862082c3) (w 0x11aa035c06b0c41 0x43435244f98ada 0x6ce0c981b2821b 0x86229dc0f30f4d))) (q (q (w 0x2bc1d6823308a2 0x13c0a286f68433 0xd8434c404f8006 0x130433941458d1e) (w 0x49403044518cea 0x19cc533865c80c3 0x2564207453d8cea 0x444336453f8ce2)) (q (w 0x10422a0c6770ce2 0x80c05045458346 0x68c28a4547805a 0x13ec26284548a97) (w 0x13ee05784e888ab 0x125a1d9c3b30d85 0x183a24bc397067a 0xb5c46e454d80aa)))) (q (q (q (w 0x27240b342d784e2 0x39c16b826f068e 0x2ec1df885907fa 0x1b843a2846a82cf) (w 0xb41b686f885af 0x82c1ff87830532 0x2992016c80506f6 0x120c44042998176)) (q (w 0xfec089884b0a4e 0x13721b6c3cf049a 0xc8425a437b8156 0x19ec0f2853e8aa3) (w 0x14b4086865083cb 0x14cc347410d8992 0x194405786988a67 0x2940938af08a7f))) (q (q (w 0x64c1a640a58696 0xd2e38d8a3c824f 0x1640044553941e 0xb5c0d1866e8aab) (w 0xd8c338455b8822 0x15bc55b855b03b6 0x18440438a8308b6 0xf1430580190146)) (q (w 0x27c2cd455b879e 0x184c05780870ad6 0xe8400c86110146 0xb5a2aec3bd0c2e) (w 0x68c0438411013e 0x1574051864102fa 0xef430b80190c22 0x186204fc60b0ab6))))) (q (q (q (q (w 0x156c04f855d86ca 0x3a401f89ce813f 0x156e4f8850b01ce 0x28c33880ab0a66) (w 0x137c11688f28abf 0x152c1ba869f09a6 0x2440148659014e 0x27c42ad874113de)) (q (w 0x68c1e087530786 0xdd62af80a30ce2 0x5f41ba84fb0d1d 0x27c1d080a30ce2) (w 0x5f632380190c22 0xdd605584dd0c25 0x17ec1c087130901 0x3a4046800900a2))) (q (q (w 0x1e0c1ac837501ce 0x3540918197120e 0x8fc12380f9004e 0x984132822d0496) (w 0x64308809f0742 0x404097412382fa 0x67c0d2867501fa 0x10440ed81dd02e6)) (q (w 0x39c07480850092 0x4be22d856f0ac6 0x184c0d185150c39 0x183c0c3812f0156) (w 0x1d4426f824104c6 0x80c3ad80f90496 0x48c0f582070416 0x48e04f80190c22)))) (q (q (q (w 0x92c26f898104c5 0xac04f412f8f02 0x2c1c104812f01f2 0x27c091802d078e) (w 0x48e21b860e8057 0x4be18e833b0985 0x144a009c3210025 0xb5c34d869903ea)) (q (w 0x75425a417d810e 0xc8416b84c70a26 0x18a4317863d0c76 0x67c0be8610833f) (w 0x2c1c06a8762833f 0x80e3a8860e834b 0x16ca104c08703b5 0x82e1308265048e))) (q (q (w 0x140a0e7c1a3039d 0x31425d424185f2 0x15408781848497 0x194c3ae863e863b) (w 0x13a41d08a0d0752 0x2b9430c433b88ea 0x1c4c169816086eb 0x2b2435243c18b3e)) (q (w 0x128c09286ec8787 0x43c4e982830852 0x88c3a6800910be 0x496279824b09d6) (w 0x109c21281790e8d 0x16c0a18581063a 0x1202092c12509e6 0x29441c041438d9e)))))) (q (q (q (q (q (w 0x13ac09f85fb0bb2 0x27bc2d6812b02e2 0x64c3b7825b063a 0x32405c8019013a) (w 0x1ba43b7413f81d2 0x49407480eb027e 0x43c518413f8146 0x1c72087c13f0306)) (q (w 0x4a43a2860302be 0x99423580850136 0x87c2f2809d01ce 0x13ac54e8109113a) (w 0x49407c80550032 0x43c11c85b30472 0xc2c130409d8146 0x2744ef81258032))) (q (q (w 0x2204ec60f021e 0xeb41c4410f816a 0x13a428884b4827f 0x57e0d1832109ba) (w 0x5c60f5822d039d 0x50a0bcc0510db5 0x9cc18c814383a2 0xbc36241cf810a)) (q (w 0x92e56884c8805f 0x1cf419e833f07f5 0xff42d289a08507 0x1c404d870b07fe) (w 0x13c2185c2830fa2 0x1c41fc833f060e 0x1cec178433f8616 0xc1c38286e50eea)))) (q (q (q (w 0x1c419f89a1067a 0x266141830b0132 0x183a141c2b5137d 0xab419742b58dee) (w 0xdd41a9426f84de 0x2140e884810b3e 0x1dd204cc0990632 0xadc41142ad80e2)) (q (w 0x10c3ab42b78132 0xadc038826f057e 0x26604c8091055a 0xbda137c1a30fb1) (w 0x2640e7807102f2 0x266552849e80e3 0x186a0bcc1f90011 0x11fc43e41cf84b2))) (q (q (w 0xab609481970a76 0x220cfc1d1033d 0x21c39042b780fa 0xc1e055851885e3) (w 0x27f407c430b845a 0x159c197c84704ca 0xeb614f8832867f 0x1a2105ca550415)) (q (w 0x9941308187045a 0x8fc0d9406983d6 0xb920d9c19304c6 0x26c421b41bf837e) (w 0xf1e031832e85cb 0x1f520c8c1910305 0x1cf423143f98092 0x4260848190884b))))) (q (q (q (q (w 0x2b2a079c0f30279 0xbe4562413d86ea 0x45414c838e8323 0x243223fc1930032) (w 0x10b417144a38f6e 0xe3401885a085c7 0xc6439836f05ce 0x141a173c1d109f1)) (q (w 0x1a2a1b7c1d106ea 0x12021c6c1d10a5a 0x74422d448183a2 0x12760e8849c88b7) (w 0x2482261c35b10e5 0x1292278caf50162 0x8b410a44a38946 0x74408182f0894b))) (q (q (w 0x13e63ca81f689e7 0x141e4e889430fc1 0x5ca0bac1d102e9 0x7440ee417383a2) (w 0x77e0e881de83bb 0x21c2207c1d1081d 0x744289451183a2 0x14560e885b88a27)) (q (w 0x10f2208c1d10821 0x74412d443d83a2 0x11ae0e8846a84b7 0x121a23ac1d108e9) (w 0x744244448783a2 0x126e0e8849a8913 0x13022adc1d10af1 0x74426444c183a2)))) (q (q (q (w 0x157e0e8859c8993 0x136a24fc1d1093d 0x74407144db83a2 0x14e60e8853881c7) (w 0x442271c1d109c5 0x744273411183a2 0x13a60e884e889cf 0x5da2b0c1d10be1)) (q (w 0x744194417783a2 0x13f60e884fc8653 0xb6a27fc1d109fd 0x74425a42db83a2) (w 0x15960e886d4896b 0x682254c1d10951 0x74422941a183a2 0x15ae0e887be88a7))) (q (q (w 0x1342291c1d10a45 0x7442d144d183a2 0x6ee0e881ba8ae7 0x6e2298c1d10a61) (w 0x74408f41b983a2 0x14b60e8852c823f 0x43214ac1d10529 0x74404c410d83a2)) (q (w 0xece0e883b28133 0xcea2bac1d10d85 0x7442a2433b83a2 0xb5e0e882d68a8b) (w 0x14da2a0c1d10a81 0x74427d453783a2 0x11560e8845489f7 0x11422bcc1d10f85))))))) (q (q (q (q (q (q (w 0x7440f2445183a2 0x5f60e8817c83cb 0x4ba0afc1d102bd 0x744178412f83a2) (w 0x92e0e8824a85e3 0x4f22bec1d11595 0x7442a8413d83a2 0x154600c870083a3)) (q (w 0x12e22bfc0191095 0x3dc01c45818032 0xd0600c83408073 0xe3a06bc0d714f5) (w 0x167c240438f8032 0xa0e02882828b33 0xa0a29dc53b0fbd 0x2240064283818e))) (q (q (w 0x464238843a801b 0x1f3a08cc3f50662 0x12a42088481095e 0x2221dc1f5010e) (w 0x2a4c0bf447193e2 0x166e1548962895f 0xd610a8035042d 0x54e1188153069d)) (q (w 0x2402a845d05e5 0x7e402380dd097a 0xc7c18b839481bb 0x1a2c0fa862c8463) (w 0x12ac094820c85e7 0x4a60c98265108e 0x1552106ca370011 0x1eac24043178e9a)))) (q (q (q (w 0x22c191439584f2 0x3a411689de8647 0x86c0d180ab042a 0x10843a444ab8256) (w 0xef428444218c6e 0x155631c8668897b 0x14aa2cec369081d 0x72446b80e505ba)) (q (w 0x9343c7879f038e 0x39600c809f111e 0x68c26e88090821 0xb762e2878e8393) (w 0x2a8c0bb452b911e 0x168e0fa85388b43 0x23e07a808f071d 0x183a066c0cd0abd))) (q (q (w 0xedc38c455f9006 0x60c50f8184876f 0xefc0b383fa830b 0x107e241841e82cf) (w 0x1346268854908d5 0x3c41f78155069d 0x17b42c1834306ae 0xd0a078c4cf0df6)) (q (w 0x3c418185610a1e 0x17a40f981ef05d2 0x96c27187550ba6 0x2bfa078c36108ea) (w 0x183a0aac075160e 0x1c407541f38e9a 0x13021a1c05b00e3 0x183a007c00f0022))))) (q (q (q (q (w 0x126c332401184da 0x183a136c65f0cc2 0x4a4307411b8236 0xea4295862686af) (w 0x15a41d243a98742 0x167c4b4828b0026 0xa2e240840f093a 0xebc17e82690065)) (q (w 0x12743a2859109aa 0x9a62358487081e 0x8021d2c5fb0939 0x11ac043874505ae) (w 0x62c079420184da 0x2c426d40f38032 0x2bd420285bb0b06 0xdea136c4750bbe))) (q (q (w 0xd7c155437b845a 0x9e449982ff06b6 0x19b42a082ab8d8e 0x14521d7c6770ce6) (w 0x15543cc44c186c2 0x1272267c4750bbe 0x10bc2c243038606 0x136e0548540885f)) (q (w 0x103a0ffc1ff0285 0xd84071450f86c2 0x3c621680f08a93 0x1abc35b82ff09fd) (w 0x13fe34586990d7a 0x155649985010d15 0x1b8a177c2ef11a1 0xdfa2b4c6710152)))) (q (q (q (w 0x2217dc2fb0762 0x155435e40bf817e 0x84c0ef437f8a02 0x36441f814e8427) (w 0x53a06cc3bd02ca 0xda416443b18596 0xe9c29b851507c2 0x19f4337866d098e)) (q (w 0x96c2fa85ad0cf6 0x4c423984568593 0x192436f86328263 0x97c0fd43e18d3a) (w 0xe5c23e87ff0a4e 0x2ae43a9884d136e 0x113e23e848b089e 0x115e1c589c3069d))) (q (q (w 0x55e13382c702ad 0x22d412e825f110d 0x92e2fd824a84bf 0x99e33785370cf9) (w 0xd32245c58b0cd9 0x7ec3fc83d702b6 0x11f444387f482b7 0x210c4a5852083f7)) (q (w 0x12cc25b84c50632 0x1a1410c8642869b 0xa5c371841487af 0x149e1bc85a4852f) (w 0x1a2a13ec27d0d6d 0x934479432b8656 0x1a6c26386988a6f 0x1b7c03245558966)))))) (q (q (q (q (q (w 0x15c41eb4585861a 0xb5a1ebc7550eee 0x275a2b8c66f0152 0x18aa2c5c8290b4a) (w 0x216418a45a78876 0x15ec30f45af87fa 0x16c60f584108af7 0x55e18081570991)) (q (w 0x962180c36b0605 0x49a109c1030426 0x5640fd4303849a 0x49e0c9812703fa) (w 0x55e12d85d302ad 0xb8a0fbc45d03ed 0x1a0c34582f30656 0x93c1b641fb8d0e))) (q (q (w 0x19b20fec019079e 0x93e339866f0d82 0x232414942e38b32 0xbc433d42f39052) (w 0x21da195c1030c56 0x5941fe88310536 0xc344058829022a 0x18ac2d1867a8537)) (q (w 0x1a321b5c6730cee 0x25521ebc67f07ae 0xff4177879b05da 0x2bd2176c30d0e1e) (w 0x1176209808b11fa 0x86a2ccc3a10991 0x22422e45a38266 0x1c14275857088bb)))) (q (q (q (w 0x208c178862e8ae3 0x39a2d9c6990f5e 0x1fca2dcc0c30da6 0x195c3f78057136a) (w 0xa0c00c85b90012 0x1d3410688128b7b 0x1152106c71100b6 0x12403886af06c2)) (q (w 0x61c0f5852f0796 0x1464116826304c2 0x183c22d85630c26 0x2ac14185bd041a) (w 0x1c638280c30aa2 0x8b4073829d04c1 0x68c2a587730156 0x15bc1e5c613053b))) (q (q (w 0x14be30e845b0a9e 0xa0c2de820d0c1e 0x96423887f68a97 0x214024805705b6) (w 0x96614180e701d2 0x4d412c8af700e1 0x834307861d0c26 0x152c2de87050506)) (q (w 0x8141f840718c32 0x33c493876b111e 0x642b8804f0012 0xeb44414205810a) (w 0x19bc133867d05f2 0x10c213899e84b3 0x81410680030082 0x2140e4867104b2))))) (q (q (q (q (w 0x16c3a680ab01d6 0x12042ca80190e22 0x81600c83f08087 0x2140248213020d) (w 0x149407380e9049a 0xe1c26280ab0742 0x185c19085a9088a 0xfdc5918893053e)) (q (w 0x116c2b784810b2a 0x966307846b0bc2 0x13ac30b8ad70515 0xb7c30982590826) (w 0x39a12cc6190086 0x7ac042826106f6 0x7660d181d903be 0x116c2b780e181c2))) (q (q (w 0xeb618480f883bf 0x183c0efc1df0c25 0x15c632b810e8a97 0x4dc2d4c1f90c5e) (w 0x1a6c28784c70ca6 0x4de12d85e90d32 0xb7c1d3802f0515 0xd6c136450f8826)) (q (w 0x143c20784c9051e 0x4042758413026e 0x15bc2a5861303b2 0x1134021860f08b6) (w 0x57a09bc07104b2 0x764081810109e2 0x4dc338868f0d4e 0x116c2b7844d04b2)))) (q (q (q (w 0x10c307846b0bc2 0xf2c30e413780e2 0x15bc021860f026e 0x10e038845b0a9e) (w 0x12b40e382cd01b9 0x93418187950a56 0x249c3b58023111e 0x154400480cf13de)) (q (w 0x1d34079804f01d6 0x1c1400c871100b6 0x9443b040dd95ee 0xe84528888f0a12) (w 0x4de264849d021a 0xea42f382510a6d 0x140427980e30742 0x15bc240871306c2))) (q (q (w 0x186c311850d08b6 0x25ba0e3c7050c2e 0x229c0ad847d02b2 0x2bdc09b82f9038e) (w 0x1c406e86190c1e 0x2b5c2be40dd8086 0x19bc2b4867c826f 0x13cc2d48652838f)) (q (w 0x94634886990a02 0x18f412cc1f90ae1 0x140427985150ca6 0x15bc240871306c2) (w 0x1454358426d88b6 0x944311836104da 0xe4166823084a3 0x1dac01180370326)))))))) (q (q (q (q (q (q (q (w 0x2406781e3124e 0x16c3a6804f01d6 0x10ca01bc0190e22 0xb14268831b033a) (w 0x139c0a984e508f6 0x176432385330716 0x2734279863104b2 0x1a7435280370c1e)) (q (w 0x71c09b868f0d4e 0x11343828af701ba 0x120438985950032 0x17d422d854f0ade) (w 0xde021807104b6 0xe6388803b0419 0x33a06ec0490b41 0x21403681dd156e))) (q (q (w 0x12407480eb0076 0x15bc2b18aa302ee 0x1c401c860f08b6 0x33e0218705006e) (w 0x1c4401280410419 0x12043898250826f 0x4dc307845b0ade 0x71e30c8af70032)) (q (w 0x98a0f1c2b701f1 0x1240c380e90616 0x116c2b18579093e 0x1c140e34231826a) (w 0x33c0388043006e 0x1d340278008806f 0x154c44286ea8087 0x10da038c159147a)))) (q (q (q (w 0x109c3dc40cf960e 0x1c4418b80590082 0x9dc39987d28083 0x1663a680590012) (w 0x10c0c9892701d5 0x25da0e3c01900b6 0x16c0c985c70212 0x9463e280be8213)) (q (w 0xeba01bc0370f19 0x9b624087130b26 0xade00489f114a5 0xe0c32a8a530122) (w 0xb364f883d4858b 0xb1430f82ab0c66 0xe940b5838306c6 0x164c1fb844d0396))) (q (q (w 0x163c01b84810e26 0x116c2b7826d03b2 0x72e01b8383089a 0x21407389ed0e81) (w 0x183c10581eb0822 0x116c2b781d9139a 0x640e586710346 0x1ff40d184a48417)) (q (w 0xe642fd859884db 0x4ac25287fc858b 0x273430784af07e2 0xfdc00c81d901f6) (w 0x68c22d854f0ade 0x72e10581cb0ce2 0x992105c0c70379 0xc0e07981931116))))) (q (q (q (q (w 0x152a185caa503b1 0x72c00c83f10606 0xedc07b81488397 0x6f63f881bc8293) (w 0xc2a1d2c48b04cd 0x641d2845b0ade 0x1ff4123840a8617 0x643a889ad07e2)) (q (w 0x1ebc0ec424787ee 0x116c2b780190cde 0x223c39a888a874b 0x2ac1c4833b0742) (w 0xe9424085950032 0xe260a489ac8677 0xfdc0de83f7048e 0x140c22186528753))) (q (q (w 0x120438985fb0992 0x183c01b81cb0752 0xdc0e583a90616 0x5c4164430b8c32) (w 0x64c181826504c6 0xfdc2518493089a 0x5c622d854f0ade 0x130a1d4c103020d)) (q (w 0x1454288808b0112 0x99c33e824f05fa 0xc84240859f0cda 0x15bc30783a501c2) (w 0xfdc251845b02e2 0x50c05587e481c3 0x1a9c190827902be 0x19c4347869d0d02)))) (q (q (q (w 0x72c18584a301c2 0x2942070c3f7006e 0x57e2fd849d059a 0x150c29285bb1235) (w 0x85c0448133045a 0x116c2a781c90436 0x5c60d1846b0bc2 0x39c074893f0735)) (q (w 0x183c08081710156 0xe8426d81d902be 0x116c389856f06fe 0x104c22682c50902) (w 0x72e01b80e109d6 0x72458c811f162d 0x3ac05580bb0092 0x47e240859301ce))) (q (q (w 0xa7c15b89e90125 0xe7416d80490036 0x2140e480ab01d2 0xdfc1d08593023e) (w 0x136c16284810e26 0xdc07084eb0396 0x11b45208468823f 0x17ec4478331004e)) (q (w 0x35410381490dce 0x18c44f88b0701f2 0x1a9435084df087a 0xee42e981a309d6) (w 0x2b429a40278ce2 0x2c3e285430c8e 0xc9431889f10012 0x101410585bb087a)))))) (q (q (q (q (q (w 0x131c3ec84b30802 0x11ac2f080270d4e 0x19c435086a50346 0x104c2268037023e) (w 0x28f2056c0e109d6 0x258437580f912fe 0x254131411f8f02 0x294204ac193133a)) (q (w 0x21416d41cb88e2 0x72c00480c301ce 0x85e3e283de8417 0x1c06382b90a15) (w 0x1c4c10b820a818f 0x254307420b8902 0x13ac063820a84cf 0x82e07080ad023e))) (q (q (w 0x150c32382330069 0x242dd800b0f8a 0xc9425989f1080a 0x12d42a785e10c62) (w 0x131c22d846b087a 0x1a9406382b78346 0x47c10586a70ce2 0x104c22684eb015a)) (q (w 0x2cc46a40ad81c2 0xe8c145875d12d2 0x11d420a82c707d6 0x2ce1d084810b3e) (w 0x43400685b1111d 0xdfc059838d093a 0x68c24085930e26 0x2ce275841309b6)))) (q (q (q (w 0x354105c1bd0711 0x2c1c57a80f90802 0x10f423586310bc2 0x68c059868f0d4a) (w 0x2ce27584df09b6 0xd8414b81110d7d 0xa2e1bf87150786 0x38405680b30495)) (q (w 0x131c0e840b3806e 0x2cc30c42978346 0x68c57a85548167 0xb1e0de89ac8573) (w 0xae420080950415 0x2560d181d901f6 0xb242b7854f0bc2 0x124c226845b08d6))) (q (q (w 0x2cc0568037023e 0xa5c352420b81c2 0x82c338868f0d4e 0x2b4059811f09d6) (w 0xdec15e40ad81c2 0x36c3a8848f1172 0x4c4266832c8167 0xc94059868d0962)) (q (w 0x183c25984b7098a 0x100c07f81050a0a 0x1a0c0d1829d03b2 0x116c2a7856f0cda) (w 0x11d440d846b0bc2 0xaa400781fe8167 0x24cc1af800d09aa 0x122c13c86c702c6))))) (q (q (q (q (w 0x164c33986770a82 0x462007c4810e26 0x3a40c3804907ce 0x7240f580ab04ca) (w 0xce41af800d03b6 0x164c08882ff1266 0x116c2b784810e26 0x187c006c25b0ba6)) (q (w 0x81427b80b3001e 0x186405680370c3a 0x14b40068092801f 0x136c2fd838d093a) (w 0x17ec1c6400d8c3a 0x2b401b800c81c3 0x3630c800f09d6 0x183c007c193065d))) (q (q (w 0x64c508826481ff 0x64c03f81118032 0x98c0ae817e80ff 0x183c07d8193001e) (w 0x153c309829d03b2 0x2b430e845b0ade 0x5641a5400d801a 0x4662868548815b)) (q (w 0x64027803702bd 0x1a0c00681190496 0x46601b868b0d0e 0x38c1b481570ebd) (w 0x16742c140e38602 0x155c07186fb137a 0x40c20d84090b76 0xc0421681190c1e)))) (q (q (q (w 0xdc34186870d16 0x96c2e9844d001a 0x14b2071c46b0b82 0x4c601b81198bf6) (w 0x55e44782070a55 0x164c22684d70555 0x120438982ff0cf6 0x1cd40ab80f882bf)) (q (w 0xb1412841578a12 0x57c32881570786 0x1abc35e89330742 0xdc07181310aca) (w 0x18642408713001a 0x34382800d15ee 0x113c056815a81c7 0x65c1c940ad824e))) (q (q (w 0x128c0ac8a3d0dd6 0x2fa056c47d015a 0xe8458b80bf8732 0x18f2093c68b0a02) (w 0x1fc0e5807504d2 0x2bdc3828019009e 0xcd401941318706 0x72c2cb840f06a2)) (q (w 0x100420481bd0b76 0x1d2c098860f0fda 0xe0c57b844d04f2 0x11ac2e084810b3e) (w 0xe8405f86488067 0x1ac435785010ff6 0x1c4c10b81270066 0x2b457b87050902))))))) (q (q (q (q (q (q (w 0xce01b800d01c6 0x237c0de800b0011 0x12c3f681a10802 0x27c403f860f0206) (w 0x17043a4863100ea 0x11ac13c859f0ade 0x1a04352848108b6 0x113401986710d3a)) (q (w 0x340718af70e0a 0x1c542804033806e 0x100416340bf8d16 0x49e30781490fda) (w 0x4c603a8241114d 0x1ac435784c10d21 0x2fc098807f024e 0x11ac2e084810e26))) (q (q (w 0x1d2403a8630817f 0x1a94093827900fe 0x170405f869d0d02 0xcc240846b0b3e) (w 0x38c3828af7015a 0x262019c00d006e 0x183c32d80bf830e 0x294400c80d50bca)) (q (w 0x1ac08c856501f2 0x1c4c1bf83a10e6a 0xdc57b87050902 0x38e30c800d0066) (w 0x1562070c03701c1 0xbec05d81171452 0xbc58a890b0ae6 0x1274296809306b6)))) (q (q (q (w 0x174c24087130b3e 0xdfc2fd83a104b6 0x1874240871301c2 0x2bdc01980e3006e) (w 0x38c01b824b001a 0x13cc30740938c32 0x3e403a81290c5a 0x140417c83a10a12)) (q (w 0x1c4c3458683071a 0x6422d856f0902 0x38602287050f02 0x1122071c1030461) (w 0xe8435a887504d6 0x1274207831905f2 0x3840aa8a51094e 0x11400c84810b3e))) (q (q (w 0xea428c40e18e0a 0x15fc0f2822d0462 0x4a4284852b0c1e 0x127420782f90742) (w 0x64070815514a2 0x38638280450c3a 0x2ec07383d30135 0x85c1ef80190ace)) (q (w 0x22e4240871315ee 0xcc049861901c2 0x138208bc037001a 0x19b208cc56707a6) (w 0x1c4c08c412987ae 0x194208cc6190902 0xbc1b081450432 0x103c2ca854f0bea))))) (q (q (q (q (w 0x120422d825b03ca 0x38430e81190ca6 0x24c08b8af70c32 0x184400680370066) (w 0x7d4104400d8032 0x183a019c6990c5e 0x7c2ec40379066 0x1c4c169849d0742)) (q (w 0x86430b401f8902 0x72049c6250c1a 0x183c0c980190a76 0x138a00ec12b026a) (w 0xf3c16e40e1882e 0xd9c21d4117911e 0x25541d086d08233 0x2bc39382f907fa))) (q (q (w 0x18dc313862f085a 0x12042ca825b06b2 0xbc40fa80e08263 0x167c1ac81310e92) (w 0x38622d856f0902 0x12402d85230c1d 0xd54139895f00e6 0x38431d853f010e)) (q (w 0xd64240836b0b3e 0x10c472871080b7 0x124527807281c3 0x18cc08380870a46) (w 0x384307805b0ce6 0x16f439581fd0e5e 0xe5a02dc2050032 0x25ec42d833d03ee)))) (q (q (q (w 0x97c0d8888104e2 0xfec42c87070186 0x30e00c83bd097a 0x1b5c3b181270c29) (w 0x5642314131960e 0x1cc412e848307fa 0x170409883791102 0x814061805b08d6)) (q (w 0x13f20abc61b0263 0xa241ff83590646 0x74c17c82c1054e 0x1241f38617072a) (w 0x9e400c804f00e6 0x1e1c210415983f6 0x237c026852282bf 0x14fc02581a1010e))) (q (q (w 0x1fb40af867b0c76 0x9e40ac860f0206 0x15bc2f485c103f6 0x96c23585930b3e) (w 0x566226848108b6 0x7620afc0d90761 0x153c2b7829d0b92 0xd64395417f88b6)) (q (w 0x183c397817f06d6 0x6c600c815f026e 0x6c439782cb00c9 0x5fc30941b182be) (w 0x76e0d2860f0397 0x14f20f2c3e50d51 0x19dc339867b085a 0x11ac2e0801902fe)))))) (q (q (q (q (q (w 0x13ec244864a83ef 0x290c1fd86a30742 0x111c19084a706b2 0x3640ed84cf03f6) (w 0x96c2f484810b3e 0x6c400c846b0b82 0xb541f9852083b7 0xfec42c874304e2)) (q (w 0x53e1a283bd029e 0x2a940ffc2310c39 0x640d2860f0c26 0x82e521836a8413) (w 0x9e430587490c45 0x1a4408381e4842f 0x21641d0821703cb 0x21440fd820b04e2))) (q (q (w 0x65427442098412 0x16bc24c841e832b 0x120c2124241877a 0x1ff2125c5b50b5e) (w 0x13c23189ad0a3e 0x2ac27442518032 0x183c12ec1ab074a 0xfdc12583a104a2)) (q (w 0x5c4b8873f0482 0x68c1a6424195ee 0x18bc057875c8497 0xd6410086270c56) (w 0x93a128c01907f6 0x792127c62b010e 0x44c12883a10942 0x15bc0ec859508ea)))) (q (q (q (w 0x183c22d854f0956 0x14141f180490396 0x167c00b824f0346 0x2bdc06c846b0bc2) (w 0x164c4b882f90e7e 0x11920e5c2410902 0x2c0433642418e66 0x94633b86730cf6)) (q (w 0x183c12fc0db07a9 0xb32153c9f104d3 0x85c0fd42a981b6 0x12042cf82a9042f) (w 0xaa62de825b0bd2 0x1704216841d0c29 0xaae30f862308d6 0x186c2de82a90c1e))) (q (q (w 0xb060ec86128553 0x91404b42c58206 0x249c3b5804704e2 0x1df407082810fde) (w 0x6402180f3009e 0x116c2b782c4812f 0xdcc41080a48503 0x236c14388b312be)) (q (w 0x29632b85070fc2 0x188c279842d0c6d 0x116c2b781030836 0xffa143c46b0b82) (w 0x138c17c82c786b2 0x174c21681f507ea 0x125434c42c984b6 0x1ac2165c67b0d8a))))) (q (q (q (q (w 0x19cc357878504de 0x3e403d854684df 0xb9400488db011a 0x13c07980d513de) (w 0x10b4210407b8032 0xb3613c84190c46 0x18d2169c5270fc1 0x8c435b86b30592)) (q (w 0xc1c07442c98206 0x12435486b10bc6 0xe3c0c384f50592 0x20a430782d30416) (w 0x116c2b180390532 0xec03940398032 0x158c28380dd01d2 0x6409b860f08b6))) (q (q (w 0x6dc0c484d08077 0x8c416486b70d66 0xec105861b0206 0xe409b860f03ee) (w 0x7dc13440398032 0x40c0ff403b93e2 0x97c307825100e7 0x3764f8846b0b82)) (q (w 0x85a0c4c0390c36 0x96c2f484810b3e 0x178a0dbc1890072 0x129a0fbc29502ce) (w 0x7a42a884550632 0x18cc0fa81f71172 0x1abc34186a90d62 0x167c0c481b70d56)))) (q (q (q (w 0x62600c80390902 0x1a417c82c70a71 0x10b4312846f0ab6 0x188c12d85f50ba6) (w 0x183a034c61d0c3e 0x86420686490886 0x1a4434186a90d62 0x165403486730d56)) (q (w 0x17d422d854f0902 0xe423a881b04b6 0xc541ff41b78312 0x9d409c41f7909e) (w 0x129c1d5845904f6 0x844152846f0e92 0x1aa4358863303d2 0x1a435586af0d22))) (q (q (w 0x6240db820b03f6 0x12042cf85930072 0x11d440d825b0bd2 0x125432440398032) (w 0x17d414086730d62 0x116c12d85950a9e 0x38430783a50902 0x643e582f315ee)) (q (w 0x1ec41a4869680d3 0x16bc3fe8315077e 0x126412a8837155e 0x183a09cc3f701e6) (w 0x15bc09c8189858a 0x186c57b806908b6 0xb6416784668273 0x12ac1208aaf07fa))))))))) (q (q (q (q (q (q (q (q (w 0x12042cf8017049e 0x4e4034845b0a9e 0x116c2b7818907ee 0x162a034c61b15ee) (w 0x59a09cc82906ee 0x2cc34241678032 0xdc437784968167 0x1f6a0c4c3fb07fa)) (q (w 0x2abc17c83e70092 0x36c05981890776 0x5fc0ec860f01f6 0x116c2b784810b26) (w 0x186c03481390c26 0x644146418995ee 0x5b4139804910fe 0x19dc33e86750452))) (q (q (w 0x2bdc0ec845102ee 0x174c22d856f0ac6 0x11d440d825b0bea 0x5b600c81370c1e) (w 0x1aa435882190c91 0x5b408187af0ce6 0x643e581370c1e 0x116c2a784810b2a)) (q (w 0x624034825b0bea 0xf741848a4682db 0x192c23d869282ef 0x23941a041918d72) (w 0x24c30e41b781d2 0x1cc307817703d3 0x153c24085950c26 0x1a412d85f508b6)))) (q (q (q (w 0x5dc30740738312 0x1ac410c840d0c92 0x1aac34886830d52 0x6240b680730ce6) (w 0x116c2a784810b2a 0x11d440d825b0bea 0x17f43f1407380d2 0x5b623e86ad11a6)) (q (w 0x13f40aa80870c55 0x13cc31a41778cda 0x38c0aa81898d6e 0x183c22d856f02ee) (w 0x7820bbc781001e 0x7f423681e50882 0x1a0c354817f1032 0x183c0bb86730d22))) (q (q (w 0x11d42ca881b001e 0x78a007c3590902 0x20e40cb83d900ae 0x9dc45f83fd055e) (w 0xc3438781690216 0x13cc305410b8b7a 0x116c311856f02ef 0x786405847f0c1e)) (q (w 0xfec39183470e51 0x1ec40c1899500aa 0x98c188884d023a 0x3cc02785eb04ca) (w 0x15600c819300fe 0x49c34584f30c59 0x8cc22b41838c1e 0x19fc57586430327))))) (q (q (q (q (w 0xe8430981270d1a 0x17040c181c30dbe 0x11ac2ca856f0bea 0x784240845b04b6) (w 0x186c02a81490216 0x60e14d82ec824f 0x9f40fa801d0c55 0x5bc075808503ba)) (q (w 0x26427a865b0092 0x59c307838f030e 0x15bc2b1880b08fe 0x8da00ec01908b6) (w 0x19d41f284530156 0xc6c23c40998cde 0x15dc27281530542 0x192c34980af097e))) (q (q (w 0x10c404c82310d72 0x183c2d58103083a 0x1b7c1d0807f0252 0x11d424981c300ea) (w 0x116c2a784810b2a 0x11ac2e0825b0bea 0x6220a9c01d0306 0x15bc081832b0462)) (q (w 0x1842ff416f88b6 0x54c0b7860f00fe 0xc341138aae80c3 0xe84016825d02a7) (w 0x29ec08a8af70c1e 0x19ca016c04500aa 0xc6c18240558132 0x15dc0ce8587079a)))) (q (q (q (w 0x1a4c0c884090466 0x5fc3f686b90c96 0x4a402a81e501c6 0x183c2a785f50b82) (w 0x96c23584750b2a 0xe84240807f08b6 0x29ec0c1811500ee 0x11427b802d01ae)) (q (w 0x1562d3867a805b 0xcc01a845d0dc1 0x153c2f080550346 0x116c235859f0ade) (w 0x10407a822d0902 0x64397872b06b2 0x10638285bd089a 0x4c17484390469))) (q (q (w 0x16241ae860d019a 0x18ac2dd85570a0e 0x6e416181bb080a 0x19f433d866f098e) (w 0x12042cf82df0cee 0x1a6a009c25b0bd2 0x183416584fb0aea 0x2663f085070742)) (q (w 0xcc11680b109b9 0x10142dd809901ea 0x4c0ec82b90202 0x15bc2a785f50bc2) (w 0x116c12d846b0b2a 0x10402c860f0902 0x1c1422684130b7a 0x4c1de85ae8027)))))) (q (q (q (q (q (w 0x152020c7050932 0xa405340599486 0x16d418a87c50122 0x27c444081a70012) (w 0xe8405587068053 0x18dc31e85750a6a 0x11da04cc1a3087a 0xf3427282890996)) (q (w 0x7c40f683a10b4a 0x21c05584110e0e 0x1b1431d85350466 0x184c0d180990d7a) (w 0x59c306825b0bea 0x10424c80c70052 0x3e2014c0130e0a 0x10613f8b070dae))) (q (q (w 0x14fc057843d0c4d 0x1640d18033032a 0xce22d84750ade 0x1c1426f8041022e) (w 0x75437040418052 0x10142dd835d0a26 0x131c0dc81bb03a2 0x19dc33e867b0cde)) (q (w 0x52204cc4810b3e 0x6f44d680a78956 0x178404c82b90802 0x104c22d846b0a9e) (w 0x1c140148013089a 0x5ac02e40298082 0x1760b5814a8083 0x183a04cc18b0c1d)))) (q (q (q (w 0x203c30740cd9076 0x4560b5881e81af 0x183a08bc16b1125 0x12ec30741298f46) (w 0x5be4f7860e8297 0x183a0bfca350c1d 0x18c30741898ee2 0x62e0b588e080c7)) (q (w 0x56a0c8c7650c1d 0x634307415b82d6 0x6560b587ba831b 0x183a0d3c16b0919) (w 0x1c4430740d581aa 0x32e0b580ca8373 0x183a012c0250c1d 0x14c30741bb8a3a))) (q (q (w 0x2de05b860e80a7 0x183a0c0c1810c1d 0x5ac07a41bd959a 0x6ae0b581aa81eb) (w 0x183a027c04f0c1d 0x6b430741c3863a 0x78619f860e835b 0x183a09dc13b0c1d)) (q (w 0xf1c30741b38366 0x7b623f860e83cb 0x183a0c2c1850c1d 0x27b430741f19532) (w 0x84618b860e83ff 0x183a079c0f30c1d 0x33c30742178686 0x426084860e819f))))) (q (q (q (q (w 0x183a0a4c16b0291 0x83430741118222 0x10e021860e841b 0x183a113c2470c1d) (w 0x4dc30742298606 0x71e0e3860e826f 0x183a03fc07f0c1d 0x38430740db81b6)) (q (w 0x6960d2860e81c3 0x183a04bc0970c1d 0x5ac047407b80f6 0x5ae1ee860e811f) (w 0x15444d983f109f1 0x38423082450032 0x193c56f87f305ee 0x195c01087d70046))) (q (q (w 0x7cc10b804301d6 0x5e2010c019104a 0x17944134179816a 0x3aa0f9cb0704c6) (w 0x13640248a4f1042 0x85e32b81f3030e 0x85c07a824d06c9 0x85e00680210c32)) (q (w 0x186a028c051149d 0x40c1374217842e 0x17943c8423383b2 0x61c14f8263108e) (w 0x12405584d90716 0x176404680eb01ce 0x5e632b81790012 0x3d40408401050d)))) (q (q (q (w 0x524028861702f2 0x16f410b84750eee 0x2942010c61b0042 0x1b400484fd0122) (w 0x12407480eb010a 0x164c2fd861b07ce 0xf14295406d8902 0x185210bc55d02f3)) (q (w 0x8400c804f00da 0x1b401082aa80db 0x3bc0bc86488043 0x8430d406d8c66) (w 0x39c193839a8043 0x134109852281df 0x12c3f688df0116 0x40c0d0846b0b82))) (q (q (w 0x8cc025c45b0ade 0x11ac2f0845b0ade 0x71c038815a809b 0x8400c83f1015a) (w 0x158408785d880e3 0x18340578192815b 0x189430b8009016a 0x188a057c3ef0c26)) (q (w 0x2be32b80af015a 0x14405781770c45 0x15bc12d85f50292 0x71c23a877708b6) (w 0x3403880210b7a 0x191c2998192815f 0x13cc31882590bb2 0x19c4352868f0d4e))))))) (q (q (q (q (q (q (w 0x17d42b78777015e 0x52412d845b08ea 0x1c401085bd038e 0xc9c1cf40af8c36) (w 0x2ec3e2845f01ce 0x98c15687b10fea 0x13c088807f04ca 0x43e00c85dd031a)) (q (w 0x43c30a804b0c25 0x84226801907e2 0x2372025c0af00e2 0xc4c4008723063e) (w 0x6141ab80470a9a 0x1ec406a811d055a 0x1fc1328263108e 0x642ee818d009e))) (q (q (w 0x1854026861281ab 0x84226804b01aa 0x8630d80af00e2 0x3cc0b583ad01c1) (w 0xb5a025c5bd0032 0xe1c07383ed010a 0x1864190829f0676 0x1ddc02583a5022e)) (q (w 0x16f457b880708ea 0x12e010800d00a2 0x5ac07c80cf0389 0x3e4583836480e3) (w 0x1c41f380490faa 0x3cc30c861b02d6 0x2bda022c0450bf6 0x164c02280af83be)))) (q (q (q (w 0x84006804b0902 0x13c1138af6808b 0x12c02280af0032 0x4ac13640458042) (w 0x116c12a86130a9e 0x3cc1148af7100e 0x18aa022c021008a 0x1d2c07480eb0f2e)) (q (w 0x19b40b182790092 0x2bda025c6710cee 0x116c2b781030582 0x8630d8021008a) (w 0x832022c82301cd 0x92a057c1370506 0x1b4105809f0806 0xee23585e10076))) (q (q (w 0x85a025c04b0ce5 0x3fc01d806b0246 0x8430c861d0406 0x78429d403b801a) (w 0xd92036c5dd00fe 0x164c06e83e707f2 0x5bc004409f8902 0x17ec04f861a819f)) (q (w 0x186401d806d0c2a 0x3400c8021015e 0x27e06783648077 0x187c1518001085d) (w 0x10641708337064a 0x4142cd84b3096e 0x17842e0840304f2 0x164c23a881b08d6))))) (q (q (q (q (w 0x2cc0ec81a30902 0x64057845b0ade 0x12c2fd861b15ee 0x120403f87450b26) (w 0x187401d816b08d6 0x60108019015e 0xe840d2852b06c9 0x186427f85fb0ac2)) (q (w 0x3fc0008019015e 0xee010800d0406 0x2ac04281c905c5 0xf8c02480e901d6) (w 0x2bdc03884cf05fe 0x186410180ff0076 0x2bc00084810b26 0xee0108019001a))) (q (q (w 0x15ac34880f10d29 0x186427f86250bf6 0x1b400c80af0002 0x600680210076) (w 0x12e1be81870af5 0x12c1b2830900cd 0x40b586250bf6 0x174c30c861d00da)) (q (w 0x8400c80af04b6 0x184a000c03b001a 0x1874000861b01c6 0x55402c40018042) (w 0x69407283648043 0xe84077403b8e0a 0xd941c080bb0f8a 0x99c15385fb14a2)))) (q (q (q (w 0x68c01d87c7019a 0x17842a7825b0b5a 0x3ec066821108d6 0x1c1422d856f03b2) (w 0x12e00680010c26 0x14cc323813f0d4d 0x27c405a81a50d1e 0x10f4318816f0012)) (q (w 0x3ec066804b0d4a 0x11d42b7877703b2 0x1c1430981a308b6 0x12e00084eb0002) (w 0x22e404f80bb0579 0x19e06d8705041a 0x5340d481c303c5 0x17d4049806303ca))) (q (q (w 0x1ddc22d854f04b6 0x184c01d806708ea 0x34025861d0c32 0x2dc04940638002) (w 0x17d430e803b00c6 0x1ddc22d854f04b6 0x1864309806708ea 0x13ac00680010096)) (q (w 0x344269403b8002 0x1f14020404b81a6 0x1b6400440638faa 0xd940f989f10332) (w 0x137c08f802700c6 0x1c1406385bd0076 0x188a013c00d0002 0x12c56e80678ac2)))))) (q (q (q (q (q (w 0x238a025c1a30c1a 0x39c0558817045a 0xd944f880090122 0x18c22d854f0096) (w 0x1a9a025c5bd018e 0x184c02586a5056e 0x31c226803b0826 0x9c00680010e0a)) (q (w 0x98c0908198804f 0xd4a025c88f049a 0x150c192853306c2 0x39c0968085156a) (w 0x2ac29f8215006a 0xac1308171045a 0xcc58380f9040e 0x76408080fd0096))) (q (q (w 0x137c08f86130346 0x15bc226803b0826 0x17843a2845b0a9e 0x9c000870508d6) (w 0x7540e8400d801a 0x19bc26385130dc2 0x1d14054867b0cfa 0x2a4c131402b88d6)) (q (w 0x2ac2d140358102 0x21404480e70a86 0x9944d988968097 0xd42b3854503d6) (w 0xecc32240638e0a 0x1a64347869b00c6 0x16ec02581c90162 0xae40808401080a)))) (q (q (q (w 0x1784006802b03b2 0x104c22d846b0ade 0x9c226803b0292 0x2006c0010e0a) (w 0xec297800d09d6 0x343828000801b 0x1ada000c0190c22 0xd64169827d0a26)) (q (w 0x3635c88290272 0x19ec37081d70a25 0x12042cf867d0cde 0x150c1928352804f) (w 0x4cc20285bb0096 0x5cc08080270572 0x61c41c804902ea 0x5a408483fd06b2))) (q (q (w 0x29e40db40278e1e 0x37a015c825041a 0xf2428c8047068e 0x8b412481f913a2) (w 0x1cf401580f5011e 0x5d201dc06510a2 0x124271835503ae 0xd640c3842b04e6)) (q (w 0x21dc177879b0b56 0xa402d404787fa 0x16e000873f0ef2 0x146c1c28435069d) (w 0xd4c0ce84e3066e 0x10f40fa84a905e2 0x1a443558633010e 0x100414386af0d62))))) (q (q (q (q (w 0x274401a822d06b2 0x294105808f01ea 0x167c12d85f50216 0x16c22d856f0902) (w 0x42de80970292 0xd40168068806b 0x9a01ac05b0002 0x167c2268013061a)) (q (w 0x178422d85630902 0x104c2de805b08d6 0x13ac00080350e0a 0x10ec31a4013806a) (w 0x15414e86b7004f 0xac0d883590e0a 0x1cfc39787790e56 0x116c2a7856f02be))) (q (q (w 0xe2015c0010026 0xd6000818300e6 0x1c14106829d0019 0x116c2a7856f0506) (w 0x4c01580350002 0x17d42838092801b 0x153c240859504b6 0x184c006861d08b6)) (q (w 0xec00080130056 0xac309800d0c3a 0x11a006c0010026 0x42438781690b0a) (w 0x167c006829b061a 0x116c2a785630902 0x4c01580350002 0x4e40f48612801b)))) (q (q (q (w 0x17d4015800d0f96 0x153c240859504b6 0x36000801308b6 0x433981310415) (w 0x6940ac861a8027 0x81406181fd001a 0x55c000402b8002 0x1240438522806b)) (q (w 0x5640db81070c66 0x7f40068013006a 0xac00082050186 0x94403d820a8027) (w 0xaac30d402b8002 0x4c154800100f6 0xb3430d4035801a 0x167c07984910802))) (q (q (w 0x7ec00088510902 0x170412d85e9001a 0x13430d403b88d6 0xac01a81fb0076) (w 0x11ac2f485c10552 0x4c226800d04b6 0x4c0b681268027 0x2ad431d40138002)) (q (w 0x3f40a880870096 0x137410d81c90202 0x16405581a303b2 0x3440581ed0356) (w 0x116c2b78413089a 0xa408f846b0bc2 0xae00980010e0a 0x184a01ac5dd15a5)))))))) (q (q (q (q (q (q (w 0x153c2f0802b012a 0x47c22d846b0ade 0x3400980290e0a 0x72c03440138002) (w 0x4c2758001005a 0x53c1b682088027 0x340ed806b068a 0x16542cf825b0bd2)) (q (w 0x400c80130902 0x59400786ac8053 0x4c00680290f02 0x101c254400f8002) (w 0x3f41f0847306ce 0x8c410c881914fe 0x1a0c34886b1026a 0x1b433986af0d52))) (q (q (w 0xfa401c801d00c2 0x165412d85f5001a 0x206c22d854f0902 0x3c000801308ea) (w 0x3c06c8704801f 0xca00ec0010026 0x44c14282910e16 0x7c40e1844b0e3a)) (q (w 0x4c000800f001a 0xae14e861c8053 0x76405380fb0052 0x4c22d854f0ade) (w 0x3c382801d0c26 0x3c0108704803b 0x5540134021803a 0xd64010829d0d6e)))) (q (q (q (w 0x1e0407f87050d5a 0x116c2a7856f003a 0x7600780010026 0x86194858d0a25) (w 0xac06d81c30011 0x116c2b7854f13e2 0x218414883fe804f 0x70c2258429050a)) (q (w 0x1e421a402983e2 0x15d4010833505ea 0x59c306863504fa 0x96c2f48475004e) (w 0x17840d187d90d66 0x1adc35c84c708d6 0x76407d8029053a 0x116c2b7854f0446))) (q (q (w 0x8414b86928043 0xa414e86b70d72 0x88c05381d901f6 0x116c2a7856f001a) (w 0x4009800f003a 0x3600787050c26 0x76414e80fb0069 0x116c2a7856f014e)) (q (w 0x202c36f81e88043 0x12042ca825b0bea 0x4006845b0a9e 0x9e3098013003a) (w 0x1adc35c827d0a25 0x1c141fd802106b2 0x4006843f0b4a 0x184c0078013003a))))) (q (q (q (q (w 0xa5c3824027804e 0x9c35b86930d72 0x4c00e800f0c26 0x4c01087048027) (w 0x36007800d0c26 0x3400084eb0395 0x3c2758072801f 0xb2007c001001a)) (q (w 0x34000800f09d6 0xa4c1ec40018f1a 0x1c3c1fe88bf045e 0xacc285400d861a) (w 0x1a740f3868e801f 0x7653987a48027 0x18b431786c10c65 0x9e10780008043))) (q (q (w 0x2014c0a30001 0x8e4000402b95c2 0xce5678000805b 0x201ac21d0001) (w 0x31400040398192 0x11e05c80008077 0x2025c0c10001 0x894000404d847a)) (q (w 0x166115800080ab 0x202dca030001 0x8ec0004061847e 0x1960d7800080c7) (w 0x2034c21f0001 0x1dbc000406b8ed2 0x1c6461800080db 0x2039c9090001)))) (q (q (q (w 0x24dc0004079822a 0x1fe2c0800080f7 0x2047c14b0001 0x9c3ee40938dba) (w 0x2564fb8000804f 0x204bc17f0001 0x88400040a3817a 0x29e0ca8000814b)) (q (w 0x2054c1a70001 0x63c00040af89de 0x2ce3c980008163 0x205ac0cb0001) (w 0x51c00040118022 0x2e64cb8000816f 0x205dc4b90001 0x145c00040bd90f2))) (q (q (w 0x30e0dd80008183 0x2029c0530001 0x1bc400040c58302 0x3260e68000818f) (w 0x2065c9eb0001 0x6b400040cd8eda 0x27604e8000819f 0x2068c7590001)) (q (w 0x4ec00040d3824a 0x3660d9800081ab 0x103a000c11b0001 0x1d3c0de40db86ea) (w 0x1fc404b40dd8f66 0x37c047809681bf 0x13a430b408f87ee 0x4a43f4801c812f)))))) (q (q (q (q (q (w 0x2070c82500a6 0x602780c30a9a 0x3a4061c8b90abd 0xfc401c80010372) (w 0x1bfc06389f881c7 0xcc41282b501ae 0x2af415d852881af 0xac12180f9090a)) (q (w 0x2cc06286eb00aa 0x35c06f80090a9a 0x13c000804b0c9a 0xae07183f10066) (w 0xdc1c882d1057d 0x29741e8882514ba 0x13e412801d01ba 0x514017880d006d))) (q (q (w 0x120420782f90b2a 0x11c05585d9021a 0x8c0c48069009e 0x940948825003a) (w 0x1864071802b00a6 0x16b406c828a803b 0xac00e80d504b6 0x1b200ec61901c6)) (q (w 0x2b41b2402582de 0xd406c80710bf6 0x3a40c886230a9a 0x38c1f880010372) (w 0x10a017c01d01aa 0x27a01bc0e1018e 0xbc023803b0096 0xdc075401d803a)))) (q (q (q (w 0x644004402f904a 0x18c4035816f004e 0x120413c859f0e92 0x1a74352802f0d02) (w 0x640718611003a 0x2c43e080ba803b 0x601c80330002 0x84013c3630401)) (q (w 0x7fc04280910043 0xa3c09780308067 0x165404580870112 0x50c29884890b26) (w 0x126c34f84810e6e 0x1a3c331808f0642 0xc634e868104f2 0x6e407480010185))) (q (q (w 0x26407c40018072 0x841be80c902d6 0x13dc01880e7010a 0xde01784810b3e) (w 0x167c01b803300d9 0xbc27b80310902 0x13b400e800115ee 0xb44d74001803a)) (q (w 0xbe071802e803b 0xd403580cd00b1 0x29446d854d03a6 0x406a80cf01d2) (w 0xc601780e307e2 0xc6018802b01b1 0x9406a88db03a5 0x11c01780e30002))))) (q (q (q (w 0x601580d90062 0x5ac012c01101f1 0x600c80010192 0x40f880c10049) (w 0x16c04e8704804b 0x4404e402b8002 0x6000802b004a 0x5ca008c36f0c31)) (q (w 0x2ba012c4870e72 0x24b431e402b8102 0x982017c69b0d8a 0x6c0204031805a) (w 0x4019c0e901ce 0x3dc02e4035816e 0xde05380bb036a 0x252021c0b70011))) (q (w 0xe1a003c0070082 0x126c19083a70986 0x18bc31e808b05fa 0x140c314862d0c66) (w 0x16542cf80270042 0x10c4810e26 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,46),(3,927825645743947823),(6,623996742093036881457364721820),(7,8670956116771672834163),(8,1135030261869903904),(9,916145150570932437572643455026),(11,16711950489),(12,183),(14,1482905),(15,623992812456807693926334660640),(16,41875347361237813404102836727207690258),(18,26391433527310),(19,69521278336098901424873497),(20,253),(21,623994324019996164526555086963),(22,1548469),(23,846827158348402758518917980182),(24,1507509),(25,113260033556527),(26,1058459174344802419),(27,70728875755933253222948911),(28,1794203),(29,1269899),(33,8670789454447865020531),(34,10336018570),(35,1286299),(37,1269907),(38,1548445),(40,129208052998283),(44,11946770586),(46,1053936882281431087),(48,2072765),(49,1548461),(50,12013690994),(51,136345952157776),(52,12684976283),(53,1253523),(54,1269894),(57,1974445),(58,16174620825),(59,16712081577),(60,128657021624367),(61,15772000410),(62,12147990675),(63,93468824322163),(73,1540250),(75,119854485700634),(81,97867944665235),(82,157),(83,1053940179675463727),(84,8633769856713981050927),(90,1053962723153567791),(92,14698561738),(93,819748601005752435),(94,14698381490),(95,1035927981731995690),(96,12148097138),(100,2039989),(101,14698299562),(104,1695883),(105,12617859187),(109,1008889885925015584),(118,113809789468807),(122,1117024661600927791),(140,66528171450393),(158,9298167939323113775136),(159,12765709912188456771610),(160,13208413754460270616614),(169,1121528814138826959),(176,846818694760563553773871104055),(189,16711549097),(190,76171477202630144535486489),(197,1053936882281472047),(207,76171477202666982470475864),(213,113260033671215),(223,100948663623589305692340238),(224,1558308699163549770),(231,1035858154019438606),(233,9150666048179390709912),(238,1396146674501730326),(251,1080987620124246216),(256,69521278336098901424799769),(297,100065894138002),(299,8670956116774760267930),(301,413),(321,14698537099),(344,1058470171944525939),(363,63228026224662),(371,311),(374,8892384612299747049679),(377,1058472371370549455),(391,14161436786),(439,9298167905238253314080),(442,15033630809),(453,1558296054712582170),(474,113809722327178),(480,8701708382996231959396763923046432),(493,76170591763467142023053466),(507,15436898419),(546,1558308699096301594),(565,420),(570,416),(576,428),(579,424),(580,481935743771099215),(612,53332488618016),(628,63228093358106),(633,11437526317883374034969),(686,123155772538913),(694,3449143),(703,136352059785368),(712,3481935),(714,3514715),(719,3514711),(729,51512615443765506933026548494153211951),(731,911161652310523858267926855728),(732,129207314800787),(736,3449191),(741,12987070831177165439005),(747,9298276025714439290973),(748,1135030266030686301),(752,3449203),(763,68010047157495888950247560),(765,131956429406289),(811,13892788359),(898,1892466),(900,12416549017),(908,12617941163),(921,138554573168849),(927,139104932864207),(947,10336018579),(955,3416411),(956,139104395993295),(966,54),(980,623996742093032377855052742828),(982,11476877451),(998,70730204160200089608994951),(1000,114363102060679),(1013,13893189767),(1015,13892763783),(1022,16711647403),(1027,2040035),(1040,84122774093958),(1048,1117016416606290072),(1064,136354543018136),(1066,1204366),(1125,98416425255046),(1133,1135030815786868892),(1174,12618117945200270843926),(1187,225330477507074489898825342982),(1204,1540294300586934342),(1242,896316391606640786),(1252,100065759912075),(1320,136354475475033),(1328,9298167934925336166493),(1362,126456051392551),(1403,2039922)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574520 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0xca020c7ad0011 0x29440cf40038006 0xa0c46580a68067 0x1bc053404f8002) (w 0x26068800880a7 0x2ea02ac005006d 0x294008405b807a 0x402180070052)) (q (w 0x4ac05f40118032 0x106020807e80e3 0x1224052807914c1 0x1874340868f0642) (w 0x1e600080b50052 0xcc03c84eb0041 0x10402f8007016a 0x6400080110052))) (q (q (w 0x1a3a001c0010006 0x1e2fd84e90992 0x1cc07c87090061 0x1e003801180ea) (w 0x13a434780270c5d 0x1764003803309d6 0x2ac01c80470052 0xfda001c0190006)) (q (w 0x9ac15882570846 0x1e01482b307b6 0x120400f83c10cc5 0x1c3b383750bb2) (w 0xc00c80290086 0x7043474007814a 0xa7c24084c90b2a 0x1f442ec82f705f2)))) (q (q (q (w 0x15c076800f0046 0xc0528007000a 0x2400140058052 0x1402780e6800f) (w 0x13ac52840098006 0xa409e866302c2 0x1d9c00c84810b3e 0x4a007c009000e)) (q (w 0x29c2ec819b01b6 0xc0688029014a 0x178400480070ece 0x14000861d08d6) (w 0x140688055001e 0x1600180190002 0xd8c2e5400780da 0x1a3c34d86450c5e))) (q (q (w 0x195c12d84e90b5a 0xe402385d9000e 0xc01480050156 0x1600c80348007) (w 0x234003c05b006d 0x6400080050356 0x28a002c0e701d2 0x1574026807d0e32)) (q (w 0x232c410801904a6 0x3a400d800501a2 0x25a001c00301ce 0xe402385d90156) (w 0x1b2001c0030052 0x2a940ee40058cae 0x18bc08c86988013 0x61c012400f8cc2))))) (q (q (q (q (w 0x188a009c00102f6 0x12042cf860b125a 0x6ac2dc8013001e 0xb402c80f90256) (w 0x1ec021809300de 0x12404280190002 0x4e07380e90036 0x4c04d89c900a5)) (q (w 0x3a400d80190002 0x64003401381ce 0x6c009806b0086 0x400c80e701d2) (w 0x18f2009c06d000f 0x804306862f027e 0x236c00c81f706b2 0x3e200fc4810b2a))) (q (q (w 0x8e03b802180e6 0x11c05584eb003d 0xc00380390052 0xba00fc0c90046) (w 0x251c3164023827e 0x18440be82d712d2 0x13a41d083fb06b2 0x167c2ca800f088a)) (q (w 0x9c419980190902 0x2ac009800b10a2 0xe4001802911b6 0x2e00f8007008e) (w 0x1c24031871901a5 0x17dc1b980830142 0x1b404880eb002a 0x11c001800b003a)))) (q (q (q (w 0x3d2005c0070096 0x4030873f0ef2 0x1ff200ac00b0006 0x201c015401f80d2) (w 0x15c3e687ee804b 0x2c01d80250026 0x7c06480190072 0x54c176401f800e)) (q (w 0xe4001801f09d6 0xe00a800b000e 0x16540428023001d 0x4c24087ef0b3e) (w 0x5400180190c1a 0x1c01c80470156 0x1c00580050016 0x1c12002caf70007))) (q (q (w 0x5740c540078006 0xe406580bd01d2 0x3e17384f28017 0xe4005806504a5) (w 0xbcc0d5400b8002 0xc38280010072 0x1a7400786a48027 0x2941b7400f8c62)) (q (w 0x14003800f0052 0x6c054400f8002 0x407380e91392 0x74a00ac0190006) (w 0x1c4060401b800a 0xc000857f04c6 0x214004401f8032 0x18ba004c46b0ada)))))) (q (q (q (q (w 0x21c044862d037e 0x3ac0248aa503ba 0x65c13281eb0012 0x1cc00f802d01f2) (w 0x121c2b685910036 0x1c00c800108d6 0x9c4199883105f2 0xa4052801311b6)) (q (w 0x73a00fc00510a2 0x12417584690256 0x16dc31b40238002 0x175c0fa81ef0c7a) (w 0xe2c0f58265030e 0x16cc17b829f0012 0x3a407589b50156 0x15b43bb802310aa))) (q (q (w 0x96c23584750ba6 0x7c028800d0e66 0x20c413882f90666 0x294000801311b6) (w 0x1c42880190052 0x1ea41324009800a 0x17406080f9032e 0x1c000801b00e6)) (q (w 0x5401c88db0076 0xa400180a50012 0x1fac036400d800a 0xe415f800d0027) (w 0x214400480150076 0x3e3c6800f000a 0x3e00780a50ab9 0x2600c86110012)))) (q (q (q (w 0x2400c80030015 0x34415f80128017 0x14006801510a2 0x1844004800b001e) (w 0x3441da40098032 0x18540a0861a8017 0x112006c61f154a 0x2e2007c0090072)) (q (w 0xf401f80cb061e 0xc01c800f01d2 0x186400280668007 0xa400185d90bf6) (w 0xe0048011014a 0x24068806b0769 0x1d401040038006 0x17040068622800b))) (q (w 0x5c00c800108d6 0x1400380090006 0x1ac0058009003a 0x12) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h8 h32 h55 h59 h61 h72 h79 h80 h95 h107 h123 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u96 := (R (R (R Z3903 u8 8) u32 32) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u43 := (R (R (R Z3907 u8 8) u72 72) u107 107)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2574520 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u96 Z1427 96),Z2488,Z3882⟩,⟨(R Z509 u66 66),Z1779,Z2783,Z4105⟩,⟨Z934,Z2025,(R Z3096 u59 59),Z934⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2273 u107 107),Z3635,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z128 65),Z1490,(R u123 Z2629 123),(R (R Z3915 u8 8) u72 72)⟩,⟨(R Z612 u80 80),Z1854,Z2901,Z4137⟩,⟨(R u82 Z1007 82),(R u43 Z2076 43),(R (R Z3224 u125 125) u128 128),(R u82 Z1007 82)⟩,⟨Z1247,Z2329,Z3725,Z1247⟩⟩,⟨⟨(R u65 Z237 65),Z1535,Z2680,Z3945⟩,⟨(R u79 Z656 79),(R u34 Z1906 34),(R u123 Z2954 123),Z4165⟩,⟨Z1063,(R u98 Z2151 98),Z3318,Z1063⟩,⟨(R u82 Z1319 82),Z2361,Z3787,(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z421 1),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2745,Z4040⟩,⟨(R Z720 u80 80),(R Z1979 u55 55),(R Z3013 u114 114),(R Z720 u80 80)⟩,⟨(R u82 Z1113 82),(R u43 Z2229 43),Z3540,(R u82 Z1113 82)⟩,⟨(R u123 Z1371 123),(R u63 Z2390 63),Z3837,(R u123 Z1371 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u96 Z1438 96),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3886⟩,⟨(R u43 Z528 43),Z1799,Z2794,Z4111⟩,⟨Z950,Z2042,(R u123 Z3107 123),Z950⟩,⟨Z1186,(R Z2299 u61 61),Z3649,Z1186⟩⟩,⟨⟨Z176,(R (R Z1497 u95 95) u125 125),(R Z2643 u119 119),Z3923⟩,⟨(R Z617 u80 80),Z1868,(R (R Z2909 u119 119) u128 128),Z4153⟩,⟨(R u82 Z1011 82),Z2096,(R Z3228 u125 125),(R u82 Z1011 82)⟩,⟨Z1262,Z2333,Z3739,Z1262⟩⟩,⟨⟨Z300,(R u96 Z1540 96),(R Z2697 u114 114),Z3955⟩,⟨(R u79 Z660 79),(R u34 Z1917 34),Z2969,(R u79 Z660 79)⟩,⟨(R Z1070 u81 81),(R u98 Z2160 98),Z3333,(R Z1070 u81 81)⟩,⟨(R u82 Z1329 82),Z2368,Z3803,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z440 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2750 u119 119) u125 125),Z4046⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1985,(R u127 (R u123 Z3045 123) 127),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1120 82),Z2235,Z3564,(R u82 Z1120 82)⟩,⟨(R Z1388 u95 95),Z2435,Z3858,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1455,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3901 u8 8) u72 72)⟩,⟨(R u79 Z543 79),(R u98 Z1826 98),(R Z2805 u114 114),Z4127⟩,⟨(R Z964 u81 81),Z2054,Z3196,(R Z964 u81 81)⟩,⟨Z1215,Z2309,Z3684,Z1215⟩⟩,⟨⟨(R u1 Z205 1),Z1509,Z2655,Z3931⟩,⟨Z637,Z1886,(R (R Z2933 u59 59) u61 61),Z4157⟩,⟨Z1032,(R (R Z2114 u97 97) u107 107),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z1032⟩,⟨(R Z1282 u81 81),Z2343,Z3760,(R Z1282 u81 81)⟩⟩,⟨⟨(R u79 Z341 79),Z1546,Z2710,Z3959⟩,⟨Z675,(R u98 Z1937 98),Z2978,Z675⟩,⟨(R u18 Z1081 18),(R (R u43 Z2191 43) u59 59),Z3341,(R u18 Z1081 18)⟩,⟨Z1341,Z2374,Z3823,Z1341⟩⟩,⟨⟨(R u65 Z447 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2756,Z4056⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2006 u111 111),(R u127 (R u123 Z3057 123) 127),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1151 u55 55),Z2261,Z3591,(R Z1151 u55 55)⟩,⟨Z1402,Z2456,Z3862,Z1402⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1471 u61 61),(R (R Z2615 u55 55) u59 59),(R (R Z3909 u8 8) u72 72)⟩,⟨(R u79 Z555 79),(R u98 Z1838 98),(R Z2881 u55 55),Z4131⟩,⟨(R u18 Z985 18),Z2064,(R Z3200 u61 61),(R u18 Z985 18)⟩,⟨(R Z1231 u72 72),(R Z2324 u111 111),Z3716,(R Z1231 u72 72)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1527 96),Z2666,Z3937⟩,⟨(R u79 Z647 79),Z1898,(R u123 Z2940 123),Z4161⟩,⟨Z1043,(R u34 Z2128 34),(R u63 Z3269 63),Z1043⟩,⟨(R Z1287 u81 81),Z2356,Z3771,(R Z1287 u81 81)⟩⟩,⟨⟨Z345,(R u63 Z1571 63),(R (R Z2724 u55 55) u61 61),Z4025⟩,⟨Z707,(R u98 Z1948 98),Z2997,Z707⟩,⟨(R u18 Z1094 18),Z2223,Z3496,(R u18 Z1094 18)⟩,⟨(R Z1363 u59 59),Z2380,Z3829,(R Z1363 u59 59)⟩⟩,⟨⟨Z471,(R u43 Z1763 43),(R Z2776 u50 50),Z4062⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2011,Z3086,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1156,Z2267,Z3596,Z1156⟩,⟨Z1414,(R (R Z2482 u111 111) u128 128),Z3875,Z1414⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z1432 96),Z2499,Z3883⟩,⟨(R Z510 u66 66),Z1791,Z2787,Z4108⟩,⟨Z935,Z2028,(R u123 Z3101 123),Z935⟩,⟨(R (R Z1180 u95 95) u119 119),Z2276,Z3639,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1494 u95 95),(R u123 Z2634 123),(R (R Z3916 u8 8) u72 72)⟩,⟨(R Z613 u80 80),Z1855,Z2904,Z4138⟩,⟨(R u82 Z1008 82),(R u43 Z2077 43),(R (R Z3225 u125 125) u128 128),(R u82 Z1008 82)⟩,⟨Z1248,Z2330,Z3733,Z1248⟩⟩,⟨⟨(R u65 Z238 65),Z1536,Z2690,Z3949⟩,⟨(R u79 Z657 79),(R u34 Z1910 34),(R Z2963 u125 125),Z4166⟩,⟨Z1064,(R u98 Z2154 98),Z3325,Z1064⟩,⟨(R u82 Z1323 82),Z2363,Z3789,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z426 1),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R Z2747 u119 119) u125 125),Z4041⟩,⟨(R Z721 u80 80),(R Z1982 u55 55),(R Z3015 u114 114),(R Z721 u80 80)⟩,⟨(R u82 Z1114 82),(R u43 Z2230 43),Z3543,(R u82 Z1114 82)⟩,⟨(R u123 Z1376 123),(R u63 (R u43 Z2394 43) 63),Z3847,(R u123 Z1376 123)⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1439 96),Z2525,(R (R Z3895 u8 8) u72 72)⟩,⟨(R u43 Z532 43),(R u34 Z1800 34),Z2799,Z4112⟩,⟨Z951,Z2043,(R Z3123 u128 128),Z951⟩,⟨(R u96 Z1210 96),(R Z2300 u61 61),Z3661,(R u96 Z1210 96)⟩⟩,⟨⟨Z187,(R (R Z1499 u95 95) u125 125),Z2647,Z3924⟩,⟨Z618,(R Z1877 u33 33),(R (R Z2910 u119 119) u128 128),Z4154⟩,⟨Z1023,Z2097,(R Z3229 u128 128),Z1023⟩,⟨Z1268,Z2337,Z3756,Z1268⟩⟩,⟨⟨Z316,(R u96 Z1541 96),(R Z2699 u114 114),Z3956⟩,⟨Z663,(R u34 Z1922 34),Z2971,Z663⟩,⟨(R Z1072 u81 81),(R u98 Z2161 98),Z3335,(R Z1072 u81 81)⟩,⟨(R u82 Z1331 82),Z2369,Z3806,(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),Z4049⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1988,(R u127 (R u123 Z3049 123) 127),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨Z1129,Z2240,Z3574,Z1129⟩,⟨Z1394,Z2446,Z3859,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1464,Z2594,(R (R Z3902 u8 8) u72 72)⟩,⟨(R u79 Z544 79),(R u98 Z1827 98),Z2859,Z4128⟩,⟨(R Z966 u81 81),(R Z2059 u72 72),Z3197,(R Z966 u81 81)⟩,⟨(R u96 Z1217 96),Z2311,Z3686,(R u96 Z1217 96)⟩⟩,⟨⟨(R u1 Z207 1),Z1510,Z2656,Z3934⟩,⟨Z638,Z1892,(R (R Z2934 u59 59) u61 61),Z4158⟩,⟨Z1037,Z2117,(R u63 Z3265 63),Z1037⟩,⟨(R Z1283 u81 81),Z2345,Z3762,(R Z1283 u81 81)⟩⟩,⟨⟨Z342,Z1551,Z2719,Z3960⟩,⟨Z687,(R u98 Z1942 98),(R Z2989 u50 50),Z687⟩,⟨(R u18 Z1083 18),(R (R u43 Z2193 43) u59 59),Z3488,(R u18 Z1083 18)⟩,⟨Z1342,Z2375,Z3826,Z1342⟩⟩,⟨⟨(R u65 Z449 65),Z1746,Z2762,Z4059⟩,⟨(R u82 Z906 82),(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3062 123) 127),(R u82 Z906 82)⟩,⟨(R Z1153 u55 55),Z2262,Z3593,(R Z1153 u55 55)⟩,⟨Z1403,Z2458,Z3866,Z1403⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1473 u61 61),(R (R Z2616 u55 55) u59 59),(R (R Z3912 u8 8) u72 72)⟩,⟨(R Z562 u107 107),(R u98 Z1839 98),(R Z2883 u55 55),Z4132⟩,⟨(R u82 Z997 82),(R u43 Z2065 43),(R Z3201 u61 61),(R u82 Z997 82)⟩,⟨Z1235,(R (R Z2325 u111 111) u125 125),Z3718,Z1235⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1528 96),(R Z2671 u50 50),Z3938⟩,⟨(R u79 Z648 79),(R Z1900 u97 97),(R u123 Z2941 123),Z4162⟩,⟨Z1051,(R u34 Z2134 34),(R u63 Z3270 63),Z1051⟩,⟨(R u18 Z1303 18),Z2357,Z3773,(R u18 Z1303 18)⟩⟩,⟨⟨(R u79 Z346 79),(R u96 Z1643 96),(R (R Z2726 u55 55) u61 61),Z4032⟩,⟨Z716,(R u98 Z1949 98),Z2998,Z716⟩,⟨(R u82 Z1103 82),(R u43 Z2224 43),Z3498,(R u82 Z1103 82)⟩,⟨(R Z1364 u59 59),Z2381,Z3830,(R Z1364 u59 59)⟩⟩,⟨⟨Z488,(R u43 Z1764 43),(R Z2778 u50 50),Z4063⟩,⟨Z917,Z2013,(R Z3092 u59 59),Z917⟩,⟨Z1158,Z2268,Z3613,Z1158⟩,⟨(R u96 Z1421 96),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3876,(R u96 Z1421 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1433 96),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3884⟩,⟨Z512,(R (R Z1794 u97 97) u107 107),Z2788,Z4109⟩,⟨Z937,Z2039,(R u123 Z3105 123),Z937⟩,⟨(R (R Z1181 u95 95) u119 119),Z2283,Z3641,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1495 u95 95) u125 125),(R u123 Z2635 123),(R (R Z3917 u8 8) u72 72)⟩,⟨(R Z614 u80 80),Z1866,(R (R Z2906 u119 119) u128 128),Z4139⟩,⟨(R u82 Z1009 82),(R u43 Z2080 43),(R (R Z3226 u125 125) u128 128),(R u82 Z1009 82)⟩,⟨Z1251,Z2331,Z3735,Z1251⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1538 96),Z2692,Z3951⟩,⟨(R u79 Z658 79),(R u34 Z1911 34),Z2965,Z4167⟩,⟨Z1065,(R u98 Z2157 98),Z3327,Z1065⟩,⟨(R u82 Z1325 82),Z2365,Z3799,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z434 65),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z2748 u119 119) u125 125),Z4044⟩,⟨(R Z723 u80 80),(R Z1983 u55 55),(R Z3016 u114 114),(R Z723 u80 80)⟩,⟨(R u82 Z1115 82),(R u43 Z2231 43),Z3553,(R u82 Z1115 82)⟩,⟨(R u123 Z1377 123),(R u63 Z2396 63),Z3848,(R u123 Z1377 123)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1444,(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3896 u8 8) u72 72)⟩,⟨(R u79 Z539 79),(R u34 Z1802 34),(R Z2802 u114 114),Z4113⟩,⟨Z961,Z2045,Z3177,Z961⟩,⟨Z1212,(R Z2302 u61 61),Z3680,Z1212⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1500,Z2652,Z3928⟩,⟨Z626,Z1880,Z2912,Z4155⟩,⟨Z1025,Z2109,(R u63 Z3236 63),Z1025⟩,⟨Z1274,Z2339,Z3758,Z1274⟩⟩,⟨⟨Z319,(R u96 Z1542 96),Z2700,Z3957⟩,⟨Z664,(R u98 Z1932 98),Z2972,Z664⟩,⟨(R Z1074 u81 81),(R u43 Z2179 43),Z3337,(R Z1074 u81 81)⟩,⟨(R u82 Z1332 82),Z2370,Z3813,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1736 98),Z2753,Z4053⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1997,(R u127 (R u123 Z3051 123) 127),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1140,Z2242,Z3575,Z1140⟩,⟨Z1397,Z2448,Z3860,Z1397⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1469 u61 61),Z2597,(R (R Z3906 u8 8) u72 72)⟩,⟨Z546,(R u98 Z1836 98),Z2877,Z4129⟩,⟨(R Z967 u81 81),(R Z2060 u72 72),(R Z3198 u61 61),(R Z967 u81 81)⟩,⟨(R u96 Z1223 96),Z2320,Z3697,(R u96 Z1223 96)⟩⟩,⟨⟨(R u1 Z211 1),Z1519,Z2664,Z3935⟩,⟨(R u79 Z645 79),Z1893,(R (R Z2935 u59 59) u61 61),Z4159⟩,⟨Z1038,(R u34 Z2122 34),(R u63 Z3266 63),Z1038⟩,⟨(R Z1285 u81 81),Z2348,Z3763,(R Z1285 u81 81)⟩⟩,⟨⟨(R u79 Z343 79),(R u63 Z1566 63),(R (R Z2721 u55 55) u61 61),Z4022⟩,⟨Z703,(R u98 Z1943 98),(R Z2990 u50 50),Z703⟩,⟨(R u18 Z1087 18),(R (R u43 Z2195 43) u59 59),Z3493,(R u18 Z1087 18)⟩,⟨Z1344,Z2376,Z3827,Z1344⟩⟩,⟨⟨(R u65 Z450 65),(R u43 Z1751 43),Z2767,Z4060⟩,⟨(R u82 Z907 82),(R (R Z2009 u111 111) u119 119),(R u123 (R Z3068 u107 107) 123),(R u82 Z907 82)⟩,⟨(R Z1154 u55 55),Z2265,Z3594,(R Z1154 u55 55)⟩,⟨Z1404,Z2459,Z3873,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1479,(R (R Z2619 u55 55) u59 59),(R (R Z3913 u8 8) u72 72)⟩,⟨Z565,(R u98 Z1840 98),(R Z2884 u55 55),Z4135⟩,⟨(R u82 Z998 82),(R u43 Z2067 43),Z3222,(R u82 Z998 82)⟩,⟨Z1236,(R (R Z2326 u111 111) u125 125),Z3719,Z1236⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1529 96),Z2678,Z3939⟩,⟨Z650,(R Z1901 u97 97),Z2946,Z4163⟩,⟨Z1053,(R u98 Z2145 98),(R u63 Z3272 63),Z1053⟩,⟨Z1311,Z2358,Z3774,Z1311⟩⟩,⟨⟨(R Z349 u72 72),(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2732,Z4034⟩,⟨(R Z718 u80 80),(R u98 Z1950 98),Z3004,(R Z718 u80 80)⟩,⟨(R u82 Z1107 82),(R u43 Z2226 43),Z3538,(R u82 Z1107 82)⟩,⟨(R Z1366 u59 59),(R u63 Z2385 63),Z3833,(R Z1366 u59 59)⟩⟩,⟨⟨Z491,(R u43 Z1766 43),Z2781,Z4064⟩,⟨Z922,Z2016,(R Z3093 u59 59),Z922⟩,⟨Z1161,Z2269,Z3620,Z1161⟩,⟨(R u96 Z1425 96),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3880,(R u96 Z1425 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u96 Z1437 96),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3885⟩,⟨(R u43 Z522 43),(R (R Z1796 u97 97) u107 107),Z2793,Z4110⟩,⟨(R Z941 u17 17),Z2040,(R u123 Z3106 123),(R Z941 u17 17)⟩,⟨Z1182,(R Z2297 u61 61),Z3642,Z1182⟩⟩,⟨⟨Z175,(R (R Z1496 u95 95) u125 125),(R u123 Z2640 123),Z3918⟩,⟨(R Z616 u80 80),Z1867,(R (R Z2907 u119 119) u128 128),Z4140⟩,⟨(R u82 Z1010 82),(R Z2089 u33 33),(R (R Z3227 u125 125) u128 128),(R u82 Z1010 82)⟩,⟨(R Z1256 u17 17),Z2332,Z3737,(R Z1256 u17 17)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u96 Z1539 96),(R Z2696 u114 114),Z3952⟩,⟨(R u79 Z659 79),(R u34 Z1916 34),Z2966,(R u79 Z659 79)⟩,⟨Z1069,(R u98 Z2158 98),Z3328,Z1069⟩,⟨(R u82 Z1328 82),Z2367,Z3801,(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z437 65),(R u34 Z1719 34),(R Z2749 u119 119),Z4045⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R Z1984 u55 55),(R Z3017 u114 114),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1119 82),(R u43 Z2233 43),Z3559,(R u82 Z1119 82)⟩,⟨(R u123 Z1387 123),(R u63 (R u43 Z2399 43) 63),Z3854,(R u123 Z1387 123)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1447,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z3900 u8 8) u72 72)⟩,⟨Z541,(R u34 Z1810 34),(R Z2804 u114 114),Z4124⟩,⟨Z962,Z2051,Z3194,Z962⟩,⟨(R u96 Z1213 96),Z2307,Z3683,(R u96 Z1213 96)⟩⟩,⟨⟨Z194,Z1506,Z2653,Z3930⟩,⟨Z628,Z1881,Z2922,Z4156⟩,⟨Z1027,(R (R Z2112 u97 97) u107 107),(R u63 Z3246 63),Z1027⟩,⟨Z1280,Z2341,Z3759,Z1280⟩⟩,⟨⟨(R u79 Z340 79),Z1545,Z2706,Z3958⟩,⟨Z669,(R u98 Z1936 98),Z2977,Z669⟩,⟨Z1076,(R u43 Z2185 43),Z3339,Z1076⟩,⟨Z1337,Z2371,Z3816,Z1337⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1739 98),Z2755,Z4055⟩,⟨Z790,(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3055 123) 127),Z790⟩,⟨Z1141,Z2249,Z3579,Z1141⟩,⟨Z1398,Z2450,Z3861,Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1470 u61 61),Z2604,(R (R Z3908 u8 8) u72 72)⟩,⟨(R u79 Z550 79),(R u98 Z1837 98),(R Z2880 u55 55),Z4130⟩,⟨(R u18 Z983 18),(R Z2063 u72 72),(R Z3199 u61 61),(R u18 Z983 18)⟩,⟨(R u96 Z1226 96),(R (R Z2323 u111 111) u125 125),Z3704,(R u96 Z1226 96)⟩⟩,⟨⟨(R u65 Z221 65),Z1520,Z2665,Z3936⟩,⟨(R u79 Z646 79),Z1894,(R (R Z2938 u59 59) u61 61),Z4160⟩,⟨Z1039,(R u34 Z2125 34),(R u63 Z3267 63),Z1039⟩,⟨(R Z1286 u81 81),Z2349,Z3765,(R Z1286 u81 81)⟩⟩,⟨⟨(R u79 Z344 79),(R u63 Z1568 63),(R (R Z2722 u55 55) u61 61),Z4024⟩,⟨Z704,(R u98 Z1944 98),Z2992,Z704⟩,⟨(R u18 Z1089 18),(R (R u43 Z2196 43) u59 59),Z3495,(R u18 Z1089 18)⟩,⟨Z1349,Z2377,Z3828,Z1349⟩⟩,⟨⟨(R u65 Z452 65),(R u43 Z1754 43),Z2768,Z4061⟩,⟨(R u82 Z910 82),(R (R Z2010 u111 111) u119 119),Z3071,(R u82 Z910 82)⟩,⟨(R Z1155 u55 55),Z2266,Z3595,(R Z1155 u55 55)⟩,⟨Z1410,Z2460,Z3874,Z1410⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1481,(R (R Z2620 u55 55) u59 59),(R (R Z3914 u8 8) u72 72)⟩,⟨Z584,Z1852,Z2898,Z4136⟩,⟨(R u82 Z1000 82),Z2074,Z3223,(R u82 Z1000 82)⟩,⟨Z1239,(R (R Z2328 u111 111) u125 125),Z3722,Z1239⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1530 96),Z2679,Z3944⟩,⟨Z651,(R Z1903 u97 97),Z2947,Z4164⟩,⟨Z1058,(R u98 Z2148 98),Z3317,Z1058⟩,⟨(R u82 Z1316 82),Z2359,Z3784,(R u82 Z1316 82)⟩⟩,⟨⟨Z406,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2736,Z4038⟩,⟨(R Z719 u80 80),Z1958,Z3010,(R Z719 u80 80)⟩,⟨(R u82 Z1109 82),(R u43 Z2228 43),Z3539,(R u82 Z1109 82)⟩,⟨(R Z1367 u59 59),(R u63 (R u43 Z2388 43) 63),Z3835,(R Z1367 u59 59)⟩⟩,⟨⟨(R Z507 u66 66),(R Z1769 u33 33),Z2782,Z4104⟩,⟨Z926,Z2019,(R Z3094 u59 59),Z926⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2270 u107 107),Z3632,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u96 Z1426 96),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3881,(R u96 Z1426 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
