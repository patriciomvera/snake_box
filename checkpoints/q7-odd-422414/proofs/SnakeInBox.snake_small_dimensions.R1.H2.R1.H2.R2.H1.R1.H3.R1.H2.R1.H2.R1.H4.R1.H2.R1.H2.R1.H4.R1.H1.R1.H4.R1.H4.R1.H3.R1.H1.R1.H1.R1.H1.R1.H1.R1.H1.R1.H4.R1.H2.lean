import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2577927 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1515577) (lf 4722911483303528562744) (lf 9518817198302440800262)) (node (lf 14161207443) (lf 869298094524989600) (lf 1335320) (lf 14161207443)) (node (lf 1368103) (lf 63228026200147) (lf 100067235512366) (lf 1368103)) (node (lf 96768768688270) (lf 15772442827) (lf 16107044954) (lf 96768768688270))) (node (node (lf 11208417415) (lf 105565532881064) (lf 1056831) (lf 11208417415)) (node (lf 50031738724379) (lf 15503843527) (lf 95667980976156) (lf 50031738724379)) (node (lf 15637749927) (lf 6376087631) (lf 12214550582) (lf 15637749927)) (node (lf 132503030849705) (lf 131957301805228) (lf 16107143280) (lf 132503030849705))) (node (node (lf 7453250302387237781643) (lf 68723570860077) (lf 3227941) (lf 7453250302387237781643)) (node (lf 3468267126628559306766) (lf 14832738507) (lf 12482723870) (lf 3468267126628559306766)) (node (lf 129205167055019) (lf 893029) (lf 133053390143546) (lf 129205167055019)) (node (lf 100617462112403) (lf 132507057856721) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 113811198713999) (lf 4362592287) (lf 10939924496) (lf 113811198713999)) (node (lf 12953329809) (lf 113813011087502) (lf 12483584058) (lf 12953329809)) (node (lf 12684992653) (lf 66528037642343) (lf 15705071722) (lf 12684992653)) (node (lf 9002857885867424759956) (lf 2007157) (lf 9002857885867424759956) (lf 9002857885867424759956)))) (node (node (node (lf 1597575) (lf 35737953542169) (lf 1990891) (lf 1597575)) (node (lf 1220629) (lf 106115221553312) (lf 12885426200) (lf 1220629)) (node (lf 127005338443943) (lf 1630359) (lf 113261375242286) (lf 127005338443943)) (node (lf 62125695688745) (lf 1941613) (lf 983141) (lf 62125695688745))) (node (node (lf 1138699) (lf 279256166205571098) (lf 909407) (lf 1138699)) (node (lf 85772310036618) (lf 1663051) (lf 13087506460) (lf 85772310036618)) (node (lf 15637881001) (lf 1810593) (lf 133053121708086) (lf 15637881001)) (node (lf 106114751766673) (lf 7584210991) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 918828892453732493) (lf 106115557187765) (lf 3350935) (lf 918828892453732493)) (node (lf 18144022470681) (lf 14027432077) (lf 13825064990) (lf 18144022470681)) (node (lf 8633859947400709554314) (lf 4353927054535982596134) (lf 113262583201856) (lf 8633859947400709554314)) (node (lf 102816619585683) (lf 132506990739632) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 927820697673220230) (lf 4228309039) (lf 105562780467216) (lf 927820697673220230)) (node (lf 811043) (lf 62127843418129) (lf 1335386) (lf 811043)) (node (lf 1433647) (lf 66528037642281) (lf 983107) (lf 1433647)) (node (lf 4353710855362368028694) (lf 68727597867093) (lf 4353710855362368028694) (lf 4353710855362368028694)))) (node (node (node (lf 1335443) (lf 66524816023593) (lf 68727329366109) (lf 1335443)) (node (lf 1237015) (lf 1663171) (lf 15435874328) (lf 1237015)) (node (lf 127005875364007) (lf 423388948615282714) (lf 131953073193006) (lf 127005875364007)) (node (lf 35737416605713) (lf 68727060930605) (lf 15436021862) (lf 35737416605713))) (node (node (lf 10403029131) (lf 12685107355) (lf 8658067577) (lf 10403029131)) (node (lf 3394471143134332141588) (lf 113813212455051) (lf 128653330300956) (lf 3394471143134332141588)) (node (lf 90067113590792198824411146) (lf 1859683) (lf 12482797626) (lf 90067113590792198824411146)) (node (lf 132503030800529) (lf 7449927759) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 43433863553039) (lf 103916399599773) (lf 3342667) (lf 43433863553039)) (node (lf 35736342749209) (lf 1695823) (lf 15704342558) (lf 35736342749209)) (node (lf 3288703019) (lf 128108608643239) (lf 131954281152576) (lf 3288703019)) (node (lf 8929043885775664726162) (lf 1990771) (lf 8929043885775664726162) (lf 8929043885775664726162))) (node (node (lf 6493974569610265067656) (lf 4722659250934311747632) (lf 126453501706256) (lf 6493974569610265067656)) (node (lf 1859747) (lf 114912858316945) (lf 15704809578) (lf 1859747)) (node (lf 4058562945784431820814) (lf 1925227) (lf 126457662455886) (lf 4058562945784431820814)) (node (lf 101717107859607) (lf 8121147507) (lf 101717107859607) (lf 101717107859607)))) (node (node (node (lf 11208302727) (lf 864792845495992488) (lf 576529479028670524) (lf 11208302727)) (node (lf 100065692762246) (lf 1679555) (lf 983064) (lf 100065692762246)) (node (lf 8486285992611741450374) (lf 68725718605853) (lf 102266795671606) (lf 8486285992611741450374)) (node (lf 97318524526737) (lf 132507057627309) (lf 15704457322) (lf 97318524526737))) (node (node (lf 13624270987) (lf 1548349) (lf 8658034753) (lf 13624270987)) (node (lf 8117414155484147122316) (lf 6241755211) (lf 10469998620) (lf 8117414155484147122316)) (node (lf 129204361732267) (lf 1053968771877191842) (lf 12483076154) (lf 129204361732267)) (node (lf 8855301943827363070096) (lf 4722875450107926216784) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 96216999387275) (lf 851282596235411612) (lf 3252619) (lf 96216999387275)) (node (lf 35736342700049) (lf 114912858267791) (lf 1015838) (lf 35736342700049)) (node (lf 15906218155) (lf 1044962122311188646) (lf 13826023502) (lf 15906218155)) (node (lf 12148170901) (lf 16309313747) (lf 12148170901) (lf 12148170901))) (node (node (lf 5570224147) (lf 106115557171377) (lf 9664659472) (lf 5570224147)) (node (lf 1417385) (lf 16174948557) (lf 16241680498) (lf 1417385)) (node (lf 97318524477583) (lf 495454789460115498) (lf 13825409102) (lf 97318524477583)) (node (lf 101167352135830) (lf 7986896951) (lf 101167352135830) (lf 101167352135830))))) (node (node (node (node (lf 1138823) (lf 35737953558553) (lf 576527280676700216) (lf 1138823)) (node (lf 14161240211) (lf 106115490054320) (lf 11677319192) (lf 14161240211)) (node (lf 56628540203047) (lf 16309182611) (lf 102266258800686) (lf 56628540203047)) (node (lf 96768768655502) (lf 15772442795) (lf 16241279066) (lf 96768768655502))) (node (node (lf 13356032135) (lf 1531963) (lf 974959) (lf 13356032135)) (node (lf 50031738740763) (lf 13893165191) (lf 100066027552796) (lf 50031738740763)) (node (lf 12416589993) (lf 6376087583) (lf 126456051843126) (lf 12416589993)) (node (lf 106114751783057) (lf 7584211051) (lf 16241328242) (lf 106114751783057))) (node (node (lf 86321394720907) (lf 68723570860061) (lf 3309861) (lf 86321394720907)) (node (lf 3468267126628559273998) (lf 15906480331) (lf 12885426206) (lf 3468267126628559273998)) (node (lf 129204361715851) (lf 958565) (lf 12483231802) (lf 129204361715851)) (node (lf 133602945179827) (lf 132507057856689) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 113811198697611) (lf 4228341815) (lf 95667175669776) (lf 113811198697611)) (node (lf 105563922071696) (lf 1712209) (lf 12886237248) (lf 105563922071696)) (node (lf 15906349229) (lf 62129454243913) (lf 16107724912) (lf 15906349229)) (node (lf 1499191) (lf 68727597867123) (lf 1499191) (lf 1499191)))) (node (node (node (lf 1204363) (lf 66524816023605) (lf 1990843) (lf 1204363)) (node (lf 99516339626131) (lf 614467) (lf 1597464) (lf 99516339626131)) (node (lf 100616656707719) (lf 14094483606) (lf 11677679662) (lf 100616656707719)) (node (lf 35737416622097) (lf 68727060930667) (lf 128658296356966) (lf 35737416622097))) (node (node (lf 2885902347) (lf 103916399648939) (lf 909375) (lf 2885902347)) (node (lf 102265051635858) (lf 58829979639883) (lf 113260167282716) (lf 102265051635858)) (node (lf 15637749897) (lf 14832771233) (lf 12214796342) (lf 15637749897)) (node (lf 132504104607917) (lf 7449960551) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 1171471) (lf 106115557187757) (lf 3227973) (lf 1171471)) (node (lf 18144022470673) (lf 15906611405) (lf 737310) (lf 18144022470673)) (node (lf 8633913990596238000266) (lf 4353927054535982366758) (lf 12885639232) (lf 8633913990596238000266)) (node (lf 133603213631667) (lf 132506990543024) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 1187857) (lf 4228309023) (lf 13087408144) (lf 1187857)) (node (lf 1368227) (lf 62127843385361) (lf 15435874339) (lf 1368227)) (node (lf 61026184060943) (lf 132506789404841) (lf 1597560) (lf 61026184060943)) (node (lf 4353710854812276670486) (lf 68727597867061) (lf 4353710854812276670486) (lf 4353710854812276670486)))) (node (node (node (lf 1597587) (lf 66524816023577) (lf 576529479565672540) (lf 1597587)) (node (lf 30238650343447) (lf 1728707) (lf 15704342552) (lf 30238650343447)) (node (lf 127005338427527) (lf 423388948615217178) (lf 133052584837166) (lf 127005338427527)) (node (lf 62125695639569) (lf 110016382146554406048989228) (lf 15436054630) (lf 62125695639569))) (node (node (lf 11476770955) (lf 12550824107) (lf 8658067569) (lf 11476770955)) (node (lf 6936696433977169445004) (lf 129206509461643) (lf 131951865233436) (lf 6936696433977169445004)) (node (lf 90068884478223274941366282) (lf 63229100089443) (lf 13087752250) (lf 90068884478223274941366282)) (node (lf 132504104607889) (lf 7449927727) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 25840603750411) (lf 106115557138589) (lf 3318163) (lf 25840603750411)) (node (lf 35736342749201) (lf 4058707078566841499662) (lf 16107044894) (lf 35736342749201)) (node (lf 7315267629) (lf 128108608413863) (lf 133053792796736) (lf 7315267629)) (node (lf 8929061900174174208146) (lf 64329148424243) (lf 8929061900174174208146) (lf 8929061900174174208146))) (node (node (lf 7674566190327676371080) (lf 4722659250934311747616) (lf 128652524994576) (lf 7674566190327676371080)) (node (lf 10773348927599370633250) (lf 16174948559) (lf 16107044899) (lf 10773348927599370633250)) (node (lf 4058562945234340462606) (lf 495455339820105802) (lf 128656685744206) (lf 4058562945234340462606)) (node (lf 100617327796375) (lf 8121147495) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 10134610055) (lf 105565532897460) (lf 1056887) (lf 10134610055)) (node (lf 1269787) (lf 1671362) (lf 1015832) (lf 1269787)) (node (lf 8486322021408760414342) (lf 68725718556701) (lf 105565330604086) (lf 8486322021408760414342)) (node (lf 132503030849709) (lf 131957302051020) (lf 15704490090) (lf 132503030849709))) (node (node (lf 11476885643) (lf 35738222026781) (lf 8657969217) (lf 11476885643)) (node (lf 8117414157133615890572) (lf 7315497035) (lf 1335326) (lf 8117414157133615890572)) (node (lf 102815948431499) (lf 1089997568896155810) (lf 126456320278586) (lf 102815948431499)) (node (lf 1466419) (lf 4722875450107926216752) (lf 1466419) (lf 1466419))) (node (node (lf 113809185431691) (lf 4362592315) (lf 9663873040) (lf 113809185431691)) (node (lf 106113677893777) (lf 114363102478534) (lf 11678277678) (lf 106113677893777)) (node (lf 12685025453) (lf 127558852591782) (lf 1597530) (lf 12685025453)) (node (lf 12685090997) (lf 16309313715) (lf 12685090997) (lf 12685090997))) (node (node (lf 10403094675) (lf 106115557171361) (lf 9664692240) (lf 10403094675)) (node (lf 1482921) (lf 14027432081) (lf 983075) (lf 1482921)) (node (lf 96218744414351) (lf 15906726115) (lf 13825441870) (lf 96218744414351)) (node (lf 828762948696850582) (lf 7986798647) (lf 828762948696850582) (lf 828762948696850582))))) (node (node (node (node (lf 1204359) (lf 66524816023607) (lf 576527280676601912) (lf 1204359)) (node (lf 14161436819) (lf 106115490054304) (lf 12214255640) (lf 14161436819)) (node (lf 100617059377319) (lf 133055068520594) (lf 105564793733166) (lf 100617059377319)) (node (lf 96218677297294) (lf 129207851638955) (lf 983130) (lf 96218677297294))) (node (node (lf 7305658333200028598407) (lf 279256166205636650) (lf 974943) (lf 7305658333200028598407)) (node (lf 102814874558611) (lf 15503777927) (lf 102265050841116) (lf 102814874558611)) (node (lf 15637815465) (lf 6375989279) (lf 128655075131446) (lf 15637815465)) (node (lf 132504104607919) (lf 7584211047) (lf 16241361010) (lf 132504104607919))) (node (node (lf 918820095555379338) (lf 68723839311901) (lf 3326245) (lf 918820095555379338)) (node (lf 3468267126078467915790) (lf 14832771277) (lf 548894) (lf 3468267126078467915790)) (node (lf 129205167022219) (lf 1892455) (lf 12483264570) (lf 129205167022219)) (node (lf 102816485367955) (lf 132506789224625) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 113811198697607) (lf 4228341807) (lf 100065222246416) (lf 113811198697607)) (node (lf 352291) (lf 44535523123217) (lf 1597603) (lf 352291)) (node (lf 15906218125) (lf 62129454243881) (lf 16241279043) (lf 15906218125)) (node (lf 31339772698647) (lf 68727329415253) (lf 31339772698647) (lf 31339772698647)))) (node (node (node (lf 1335435) (lf 66524279119897) (lf 1925307) (lf 1335435)) (node (lf 10470203538) (lf 811075) (lf 13825064984) (lf 10470203538)) (node (lf 127005875314855) (lf 51133398278219) (lf 126455514972206) (lf 127005875314855)) (node (lf 62126769446959) (lf 68726792478765) (lf 131956831289446) (lf 62126769446959))) (node (node (lf 5033517067) (lf 12685107379) (lf 778303) (lf 5033517067)) (node (lf 102265051635850) (lf 99740291179273090748661770) (lf 10469720092) (lf 102265051635850)) (node (lf 1400875) (lf 1712289) (lf 12214829110) (lf 1400875)) (node (lf 106114751733905) (lf 7449960527) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 25840603766799) (lf 106115557187741) (lf 3293509) (lf 25840603766799)) (node (lf 35736342749213) (lf 14832738445) (lf 827422) (lf 35736342749213)) (node (lf 8633913991695749628042) (lf 4353927053985891008550) (lf 126456722931776) (lf 8633913991695749628042)) (node (lf 133602945163411) (lf 132506722107568) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 97317584773263) (lf 4228243487) (lf 113259361976336) (lf 97317584773263)) (node (lf 1400995) (lf 14027448525) (lf 15436374118) (lf 1400995)) (node (lf 4058562945784431853606) (lf 15638249640) (lf 1597564) (lf 4058562945784431853606)) (node (lf 101717107957927) (lf 2007282) (lf 101717107957927) (lf 101717107957927)))) (node (node (node (lf 873787397950750854) (lf 106115288719541) (lf 576529479565672508) (lf 873787397950750854)) (node (lf 12282159251) (lf 1859779) (lf 16107044888) (lf 12282159251)) (node (lf 127005875298439) (lf 423388398255423514) (lf 11677925422) (lf 127005875298439)) (node (lf 62126769446929) (lf 132507057873101) (lf 131957099724906) (lf 62126769446929))) (node (node (lf 10403045515) (lf 12550758555) (lf 8658067521) (lf 10403045515)) (node (lf 8117414157133615939732) (lf 1053954476615417994) (lf 133051376877596) (lf 8117414157133615939732)) (node (lf 102816082665643) (lf 106994141352965631956762658) (lf 113262180548666) (lf 102816082665643)) (node (lf 7084346957107568115856) (lf 7449731119) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 25840603750407) (lf 106115557073053) (lf 3342691) (lf 25840603750407)) (node (lf 18143888220177) (lf 4058707078566841466894) (lf 16241279006) (lf 18143888220177)) (node (lf 11879686315) (lf 127558852821190) (lf 12885884992) (lf 11879686315)) (node (lf 12416622771) (lf 531488535422451794) (lf 12416622771) (lf 12416622771))) (node (node (lf 7674638256168252850316) (lf 4722659250934311682080) (lf 131951059927056) (lf 7674638256168252850316)) (node (lf 1417379) (lf 14027448465) (lf 16107462768) (lf 1417379)) (node (lf 97318524510375) (lf 495455339820105770) (lf 131955220676686) (lf 97318524510375)) (node (lf 828762948696850582) (lf 8121147447) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 11208351879) (lf 101717040857256) (lf 1056879) (lf 11208351879)) (node (lf 32437673631771) (lf 1630279) (lf 10469228572) (lf 32437673631771)) (node (lf 11879653543) (lf 14832738461) (lf 13087719478) (lf 11879653543)) (node (lf 106114751783081) (lf 131957302050988) (lf 133057014022256) (lf 106114751783081))) (node (node (lf 13624369291) (lf 68723839311931) (lf 3326211) (lf 13624369291)) (node (lf 3468132018089646800910) (lf 7315628109) (lf 11677319198) (lf 3468132018089646800910)) (node (lf 129205167038635) (lf 1089999767919411362) (lf 128655343566906) (lf 129205167038635)) (node (lf 63225878470707) (lf 4722875450107926020144) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 96216999387271) (lf 4362592311) (lf 85771570872336) (lf 96216999387271)) (node (lf 10805813393) (lf 114363102478478) (lf 12215148598) (lf 10805813393)) (node (lf 11879686285) (lf 127008761233574) (lf 15436636262) (lf 11879686285)) (node (lf 12416622741) (lf 133605898215603) (lf 12416622741) (lf 12416622741))) (node (node (lf 10403111059) (lf 106115557105825) (lf 10469212184) (lf 10403111059)) (node (lf 1482925) (lf 16174948497) (lf 1335416) (lf 1482925)) (node (lf 792729753094504590) (lf 15906726091) (lf 15435874394) (lf 792729753094504590)) (node (lf 101167352037526) (lf 66528440393833) (lf 101167352037526) (lf 101167352037526))))) (node (node (node (node (lf 1335431) (lf 66524279136281) (lf 576527280542384184) (lf 1335431)) (node (lf 7748434236364146507923) (lf 106115489988768) (lf 12482723864) (lf 7748434236364146507923)) (node (lf 96218610196615) (lf 1728711) (lf 13087653934) (lf 96218610196615)) (node (lf 1450033) (lf 1062978719843958954) (lf 1015898) (lf 1450033))) (node (node (lf 11275411590) (lf 279256166205636634) (lf 974911) (lf 11275411590)) (node (lf 102814874558603) (lf 1035941177349128326) (lf 105563585773596) (lf 102814874558603)) (node (lf 12416524425) (lf 1810641) (lf 131953610063926) (lf 12416524425)) (node (lf 132503030849681) (lf 7584211023) (lf 1015928) (lf 132503030849681))) (node (node (lf 918828891648401546) (lf 68723570810909) (lf 3244331) (lf 918828891648401546)) (node (lf 1318945) (lf 15906513101) (lf 1597470) (lf 1318945)) (node (lf 8633913991695816810658) (lf 65427989127267) (lf 13087801408) (lf 8633913991695816810658)) (node (lf 133603213615283) (lf 132506990739664) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 783705509597364358) (lf 4228341791) (lf 102264245534736) (lf 783705509597364358)) (node (lf 417827) (lf 62127843434513) (lf 13825761358) (lf 417827)) (node (lf 8707709976289488486540) (lf 66527500755017) (lf 16241942642) (lf 8707709976289488486540)) (node (lf 4353710855362368126998) (lf 68727329415221) (lf 4353710855362368126998) (lf 4353710855362368126998)))) (node (node (node (lf 1597579) (lf 35737953443865) (lf 16242262202) (lf 1597579)) (node (lf 12080816274) (lf 1630403) (lf 737304) (lf 12080816274)) (node (lf 100617059360903) (lf 423388948615282762) (lf 128654538260526) (lf 100617059360903)) (node (lf 62125695688721) (lf 68727060930637) (lf 133056342933606) (lf 62125695688721))) (node (node (lf 9597722763) (lf 12685107371) (lf 576525630872207422) (lf 9597722763)) (node (lf 102264984453258) (lf 129206509478091) (lf 126454307012636) (lf 102264984453258)) (node (lf 58827831894059) (lf 14765654176) (lf 105565599039546) (lf 58827831894059)) (node (lf 132504104607913) (lf 7449960495) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 43432789811215) (lf 103916399665309) (lf 3342661) (lf 43432789811215)) (node (lf 18144022437905) (lf 15906480269) (lf 15435874334) (lf 18144022437905)) (node (lf 1417261) (lf 128108608643271) (lf 128655746220096) (lf 1417261)) (node (lf 6863008549520194945170) (lf 1085497268139327664) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 114909770817679) (lf 1581121) (lf 9664413712) (lf 114909770817679)) (node (lf 1466531) (lf 132505178595533) (lf 15704342563) (lf 1466531)) (node (lf 4058562945784431853582) (lf 16108036264) (lf 13825163342) (lf 4058562945784431853582)) (node (lf 101717107957911) (lf 2007220) (lf 101717107957911) (lf 101717107957911)))) (node (node (node (lf 9597689991) (lf 106115288719529) (lf 576529479565541436) (lf 9597689991)) (node (lf 12282159239) (lf 11953940565911115726914) (lf 16241279000) (lf 12282159239)) (node (lf 6715398561535624495238) (lf 1810525) (lf 11677958190) (lf 6715398561535624495238)) (node (lf 106114751783085) (lf 132507057873069) (lf 133056611369066) (lf 106114751783085))) (node (node (lf 11476787339) (lf 846779546229620890) (lf 8658034801) (lf 11476787339)) (node (lf 8117414157133615939724) (lf 1679437) (lf 10469965852) (lf 8117414157133615939724)) (node (lf 96218878664843) (lf 133606435250403) (lf 12482986042) (lf 96218878664843)) (node (lf 8855234388183685070992) (lf 1974385) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 43433863667727) (lf 864795044787683500) (lf 3244397) (lf 43433863667727)) (node (lf 35736342732825) (lf 4058707078016750108686) (lf 983070) (lf 35736342732825)) (node (lf 12684992683) (lf 127558852821158) (lf 12885917760) (lf 12684992683)) (node (lf 12685058227) (lf 531488535422451762) (lf 12685058227) (lf 12685058227))) (node (node (lf 7674638256168252833928) (lf 4722659250934043246624) (lf 133050571571216) (lf 7674638256168252833928)) (node (lf 1482915) (lf 132505178595473) (lf 16241279011) (lf 1482915)) (node (lf 97318524510351) (lf 495455339819909162) (lf 133054732320846) (lf 97318524510351)) (node (lf 101167352135846) (lf 7986896999) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 13355835527) (lf 105565532897448) (lf 1056863) (lf 13355835527)) (node (lf 50029859676187) (lf 56630151028807) (lf 10940022812) (lf 50029859676187)) (node (lf 12416524455) (lf 14832730268) (lf 113261912113206) (lf 12416524455)) (node (lf 97318524493969) (lf 130307833036972) (lf 16107110512) (lf 97318524493969))) (node (node (lf 13624500363) (lf 68723570860085) (lf 3350935) (lf 13624500363)) (node (lf 3468267126628559306774) (lf 14027432139) (lf 12214255646) (lf 3468267126628559306774)) (node (lf 102816082649227) (lf 827491) (lf 131953878499386) (lf 102816082649227)) (node (lf 102816619602099) (lf 4722875450107657584688) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 113809185431687) (lf 4362592303) (lf 9663922192) (lf 113809185431687)) (node (lf 12953329821) (lf 114363102445710) (lf 12482723875) (lf 12953329821)) (node (lf 15906250925) (lf 1908841) (lf 15704342595) (lf 15906250925)) (node (lf 16443187381) (lf 1099011914909499570) (lf 16443187381) (lf 16443187381))) (node (node (lf 12013723795) (lf 106115288670369) (lf 245784) (lf 12013723795)) (node (lf 98967590600866) (lf 1728595) (lf 1335420) (lf 98967590600866)) (node (lf 96768768688294) (lf 15906726059) (lf 15704342618) (lf 96768768688294)) (node (lf 100617260679318) (lf 576527280676700264) (lf 100617260679318) (lf 100617260679318))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a61d283a70ae1 0x16ae2c683a90a19 0x16ac1d283b30a21 0x16b6026816e8b57) (w 0xffa2d7c18b04ed 0x30a2d8c36107e6 0x47c0fc45b384c2 0x16de1d2842e8b6b)) (q (w 0x8040fc45b987e6 0x16f6090836e8b77 0xb7c2dfc2bf0535 0xbc6178829a8b83) (w 0x5b22e1c1410309 0x63413b416d8206 0x12f40a084c08b8b 0x17261af83fe8b8f))) (q (q (w 0x172e28d826b0985 0x17361d183ab0b19 0xb822e7c0a30181 0xfd429145c18b82) (w 0xfec2c845d187e6 0x5ba2e8c5d10a56 0xa842be45d3825e 0x175e1a9836c8bab)) (q (w 0x9c22ecc2b105b5 0x77c1f745db847a 0xfac11f841483bf 0xda41dd423f8862) (w 0xd841a541898312 0xda61f983ab0697 0x10c42eec3610809 0x24c06145df87e6)))) (q (q (q (w 0x178e0ea81ce8bc3 0xd5a2f2c23d04e5 0x98413a45e78222 0x17ae12d82748bd3) (w 0x13022f6c1af0511 0x13a400a426384c6 0x15b400a44e98ab6 0x138c00a45ef89fe)) (q (w 0x138400a44e38a8e 0x56c12c44e18a66 0x113a2f8c2850512 0x113e2228297087e) (w 0x2aa2f9c2a105b5 0xa6a055c0ad0016 0xfd428f40ad85da 0x99c26145f58af2))) (q (q (w 0x137400a45f784b6 0x65c14344dd8a3a 0x17ee08881fe8bf3 0x145c2fec19701fd) (w 0x67428b45ff89fe 0x13fc07f45ff8bfe 0x18061fa84d689ff 0xe9c2644603897e)) (q (w 0x10fc222460589a6 0x97425f443f81e6 0x17f60ce85fc888b 0x181e07580ef03fd) (w 0xc2a304c14102fd 0x154a305c28f0526 0x1552306c55507e2 0xa0a307c51b07ea))))) (q (q (q (q (w 0x10c426c4611834a 0x10d421885548c27 0x185e15082de8c2b 0x18662bd82f30b41) (w 0x186e21b843b0aa9 0x7da30ec1ab050d 0x19a30fc0eb01de 0x188616f82db0072)) (q (w 0x188e14882c10535 0x189e197862585b6 0x189a314c1d703ed 0x2ac020462b85da) (w 0x99c281462d8582 0x994260462f897a 0x17f2318c62f04da 0x187e30f81110c52))) (q (q (w 0x18a628483250979 0x18ce26983a309a1 0x61231ac11106b5 0xec426446378222) (w 0xeb42684639899e 0x8ec25c463b8992 0x9142cd463d847a 0xed42a4463f8962)) (q (w 0x97c25e46418a0a 0x9b428246438986 0xd72321c64304c2 0x5fa322c28f052a) (w 0xbcc0cd83cb02b2 0x135c19185848c8f 0x136c28380148c93 0x182c303801489b7)))) (q (q (q (w 0x156427380148c0f 0x135419984d089cf 0x193609f81808c97 0x9b40b8464f80c6) (w 0x46607581188ca3 0x1652329c36d0791 0x60a32ac3ab074a 0x12ba32bc105033a)) (q (w 0x196629d84cf013a 0x196e2ca83af0a21 0x196c1d483a30a1d 0xe8616383a08cb7) (w 0x9ca32ec3e30805 0x4bc114465f848a 0x3ec10d46618486 0x3f410e421b843e))) (q (q (w 0x6f4113421f81f2 0x19961c583748cc7 0xf341e482c7073d 0xee2334c1290ccf) (w 0xa8c012466b86c2 0x19b61c58412804b 0x962337c1bd07ad 0x90c114467183b6)) (q (w 0x19d612184188ce7 0x10b4214812f02e5 0x19de1af84008853 0x5c233cc3e309ad) (w 0x136233dc283030e 0x90c20b46798cf2 0x92c0aa82828cfb 0x106233fc14d0292)))))) (q (q (q (q (q (w 0xb8c1de46818716 0x60409682288d07 0x1a1e0aa814a8d0b 0x1792344c18704e9) (w 0x9da345c42d083e 0x81424c468d830e 0x964141468f8406 0x3e407d8691835e)) (q (w 0x1a5610384028d27 0x9da19dc0f10675 0x8ec1394697840a 0x1a6e0a081808d33) (w 0x5c234ec2050985 0x24c0f3469f8206 0x134a351c2070d43 0x40c21446a5834a))) (q (q (w 0x55c0ad81808853 0x1aa608e81808d4f 0x1012355c2170505 0x107c2ee46ad86be) (w 0x6ec0fc46af884a 0x1ace10385548d63 0x1ad626183230a95 0x46235bc38b0779)) (q (w 0xa8417045b58b6a 0x1aee12184a68d73 0xdb235ec3610801 0x1afe1e383cb024a) (w 0xc2a339c42d0ce5 0xbcc1e546c18546 0x1b1607c82208d87 0x19ca363c3890825)))) (q (q (q (w 0xf8c2004673825e 0x1b2e028816e8d93 0xb6a366c3610775 0x16d40ff46cf85e6) (w 0x122c24080148b6b 0xa240ed82868903 0x1b4e0e581fe8da3 0x3ca36ac361077d)) (q (w 0x56c142444f889e 0xc6420c46d78512 0x1b6e10a85fc8db3 0x17f436d81c103f1) (w 0x38417d832e8bfb 0x1b761f8842e8db7 0x9ca32fc4350cbd 0xb2c1cf46df8872))) (q (q (w 0xe8c1c583728dc3 0x1b9613380be8dc7 0x28c18946e78146 0x1bae17c829a8dd3) (w 0x1bb6155809f0625 0xf341e3815f0dc1 0x1bc615583788ddf 0x2fa379c04f0181)) (q (w 0x11f237ac267013a 0x9a37bc45b0196 0x5e03b8075002e 0x61237cc2a10615) (w 0x7431046a98d52 0xd416e46fb85be 0x112422846fd807a 0x600082ad087a))))) (q (q (q (q (w 0x30a156c3f3085d 0x13c2d9443d809e 0x114621885168893 0x1bfe086836b06ad) (w 0x1052380c631085d 0x9ac28047038472 0x16c62d885108e0b 0x1282350c26b0d41)) (q (w 0x16c428647078632 0xb7400f82da8b63 0x1c2e10082888e13 0x462383c7070dd1) (w 0x1c360fb81f90042 0x7da387c12303f9 0x2040fc4711842e 0x1c4e08683568103))) (q (q (w 0xd72225c44b052d 0x2fa2dec3550b7a 0x16ac21747158126 0xa5e22682968e2f) (w 0xd841f9843707fd 0x1c6602782d2889b 0x12f238dc0a10625 0x8e414147058e0a)) (q (w 0x1c7e07086428e3b 0xcea390c433085d 0x3c419c433b852a 0x74e07781d28673) (w 0xcf208bc0eb022d 0x3bc0e8433d81e2 0xc16149830483a3 0x52a0a3c0ed028d)))) (q (q (q (w 0x3b40a4414b81da 0x46e075811a8293 0x73a153c28f054d 0x3b40a641cf81de) (w 0xad614882b4829b 0x178a2dfc2910b7d 0x3b434345e381de 0x4ce07281328d0f)) (q (w 0x4c21c9c3410725 0x3a419a413181ca 0x1b9e19186e6866b 0x176a0c4c4370311) (w 0x3b433f425b84b6 0x9e613c861e8bb7 0x22fec0110bf9 0xc7431640018516))) (q (q (w 0x187e305829a8517 0x1bca316c26b0d45 0xe941dc467f864a 0x110622080f28d47) (w 0x1102079c44301e5 0x1164225444188b2 0xa5e22982968887 0x52075c0eb0029)) (q (w 0x3c400a40f781ee 0x3b6076801481e3 0x52077c0ef0029 0x12ec00a40f581ea) (w 0x114e27680148897 0x5222cc4f90029 0x127c00a44bb89ea 0x13b627e8014893f))))))) (q (q (q (q (q (q (w 0x52278c4f10029 0x1c07f401588c2 0x3600680fe800f 0x3fa008c01101fd) (w 0xa3419a40ff89ca 0xa5419c428d867e 0xce609085d6866b 0x112a078c29501e1)) (q (w 0x1574229444b898e 0x11662b3845888a7 0x127a230c5630975 0x15ac276449f8952) (w 0x13962b084f08977 0x62200ac46b0029 0x10d412d41898752 0x996132866084b7))) (q (q (w 0xa2a276c3230dd1 0xeac217428b859a 0x13d6204850f09e3 0x3e427cc36d0799) (w 0x175e1cf84fd82be 0x7bc2f146618d7e 0x1ba6283829a8bc7 0x3ba379c40b0c61)) (q (w 0x13d2391c00d000e 0xc8c25e44f587e6 0x1bcc28584f50e4b 0x1c9428544f58a1a) (w 0x13d627a85148e4b 0x1452393c2cb0795 0x13d627a845188a2 0x10ba2f5c23d0bd5)))) (q (q (q (w 0xe415a4729875a 0x1cb616f82db0e57 0xf1c1e6815f073d 0x1cc610982728e5f) (w 0x1b62371c3310dc5 0x95414346d98486 0x1bb618c86ec8e67 0x1cd623187190979)) (q (w 0x1cde17682c10be5 0xcba38cc2e70e31 0x1ce618e82fb01ba 0x142239dc0370291) (w 0x1cf615482ab0be6 0x10ba39fc68d0795 0x1c26d474187ea 0x1cd226dc00d0022))) (q (q (w 0xbb432d85090556 0x143c17182fb05f2 0x142239ac6e90812 0xc5c18982ab0e6e) (w 0x13d418e84a10142 0x140c204850f0dd2 0x1cf428747378816 0x13d639a84f50812)) (q (w 0x1c1e06f87070979 0x1c1c282823d0e61 0xcbc06384f50906 0x145437987370e6a) (w 0x13d620585030a2e 0x16ea379c38b0db1 0x13d428545bb8376 0x1c1e181830a89eb))))) (q (q (q (q (w 0x13d239ac2a50615 0x10c428a44f58e4a 0x114622884f48e6f 0xa1a27ac33307a9) (w 0x140a39ec1870472 0x103428147438cfa 0x104c121838b0a1e 0xf8c3a14503882e)) (q (w 0x1d1605083108e87 0x10ba3a3c3a70771 0xf8c2d84749874e 0x1d3600e80ea8e97) (w 0x197610983f10cb9 0x1284027809f0181 0x1d3e06380df097a 0x1d0a3a8c3f10e91))) (q (q (w 0x1d0e20685170632 0x140a05ec09f0179 0x2281c3e30632 0xc6433e40018576) (w 0xe441c7844e8577 0xa140ad81b6871f 0xd8435143918512 0x1d24288444f8716)) (q (w 0x6ac12582868cfb 0x1d261fb842e8d47 0xc4604f83190621 0x12f437687430a1d) (w 0x23a25ec31d0942 0x1ba23a1c0b700f6 0x144c2858509097a 0x144a25ec51508a2)))) (q (q (q (w 0x140e28885150a06 0xa1403d81dd011d 0x18c412680bb016e 0x7c185407b8c86) (w 0x140c03d84a0816f 0x12f419782c905f2 0x145c28586e908a2 0x12f62e483c680f7)) (q (w 0xb1436e83a70a22 0x140e1f183f10596 0xcbc17c87510a21 0x144c37485090a06) (w 0xe5425e450388a2 0x14522e4c3e307e2 0x1ee03d85170a06 0xe4a281c0df0c85))) (q (q (w 0x6cc143439388ae 0x1d460d983cc88af 0xdca39ac0970e69 0x19b215cc2bd0572) (w 0x804139466d87c6 0x1d56375832e8ea7 0x84c28783950e7d 0xa6c36e8483075a)) (q (w 0x141c3aa80c7065a 0xfc4282867d0a2a 0x1ea3abc5150a26 0x1d5c168807b8652) (w 0x1d3c285475788a2 0x141c3aa86db08c6 0xb4403d87570dd2 0x145428983f10cfa)))))) (q (q (q (q (q (w 0x72c0fb407b88a2 0x110422381328cfb 0xd5401181168267 0x7540e9474f86ae) (w 0xa6a3abc1ff03fa 0xe541e34759858a 0x1d7604e82288eb7 0x19fa3afc1c903fd)) (q (w 0x1bac3ad47618146 0x1d8e12582828eb7 0x1be23b2c2a106a9 0xf8c20b4767812a) (w 0x1dae00e81168ed3 0xf1a3b6c04b05b9 0xabc16d476f8586 0x1dce177829a8ee3))) (q (q (w 0xa842f9872b05bd 0x175e16185d68e57 0xf2c3bac163050d 0x1dbc39747778356) (w 0x175e2eb86be8e5f 0xd6a3b7c3e307fd 0x1f437c4779823a 0x47408b477b8106)) (q (w 0x1dfe39c829a8efb 0x14523c0c4510a25 0x120c06f85050cba 0x1e0428380ad065e) (w 0x120e28b807b0a12 0x120e241831d0dd1 0x16f416d82af0679 0x145435f874a8cbb)))) (q (q (q (w 0x1ec28480ad0542 0x18ac165874b8a0e 0x1424056832f063e 0x120c28b850700f6) (w 0x16c4150865c8f07 0x141c03d8509015a 0x1b437d45b18a2a 0x175c19e83cb06ba)) (q (w 0xb7c16d82af0586 0x1974363874a8cbb 0xa6c28a83e30b62 0x141c03d8509015a) (w 0x145c285831907a2 0x1ee3c184830942 0x142c241c319082d 0x1cdc03d87808b63))) (q (q (w 0x27c33f407b8a2e 0xa6c16583c68cbb 0x1cde12686308d8f 0x147a3a5c12506dd) (w 0x17423c0c525075a 0x84c29547838542 0x1e1e15185c08f0b 0x60235bc3a30d6d)) (q (w 0x63413a46898d12 0x1e2e18e829a8f13 0x1e36008800d09b9 0x1df600e81790ef9) (w 0xf2c3c7c2c30e59 0x147419e835d0efa 0xeac29183a30a4e 0xeb428f82df05b6))))) (q (q (q (q (w 0x10742f547918a4a 0x146406983cb030e 0x69428d840b0a5a 0x1e4414d82c30796) (w 0xb7c03084bf08ca 0xebc280851d05b6 0xeb428f83a30a4e 0x1c3c645018a4a)) (q (w 0x1e461ca829a8f1b 0x12f23c9c5010a3a 0x108c20e879307c6 0x1024295852d0a52) (w 0xabc14d44bd8a02 0xe9c28f82db0f27 0x140428e84bd0a4e 0x140602e8182897b))) (q (q (w 0xe9c29382f90979 0x6023cac51d0536 0x2b425e4797834e 0x12f63ca851f0a3a) (w 0x12f23cac19b0301 0x6123ccc5230542 0x148a3cdc6a90236 0xe5435f479d8542)) (q (w 0xd1428e829b05e6 0x1e663cc83a50a4e 0x1a1e0c186870309 0x1e723cfc14b02fd) (w 0x12f43cc85250756 0x1e660d38182897b 0x17223cec37f0795 0x149c295841d05f2)))) (q (q (q (w 0x1024294852d074e 0x12f428f83ad0a4a 0xad225ec51d0536 0xbd419742bf857e) (w 0x1cce0d487328b93 0xa123d0c0a50169 0x22c3d047a384a6 0x1dc09580168f43)) (q (w 0x4ae090811a80ef 0x1e323d2c10902fd 0x9923d3c24b0492 0xaac18947a98142) (w 0x27c19180c08f57 0x1ebe09783748f5b 0xb7a3d8c66509b1 0x5c23d9c2a300be))) (q (q (w 0x6c07747b58202 0x66c32947b780fe 0x1fc07747b981f2 0xafe15f82de8f77) (w 0xb7a3dec3330699 0xa9c18545bf8b7e 0x1efe0ca85ea854f 0x7aa3e0c11103f9)) (q (w 0x3ac0c247c38202 0x48408b47c581da 0xde208bc35506ba 0xa841ae47c78552) (w 0x1f2e15081168f93 0x119a3e6c3050615 0x16fc35c47cf831e 0xc1c2e045bf8542)))))))) (q (q (q (q (q (q (q (w 0x1f460d58762860f 0x17aa3e9c3330691 0x7c1ae47d5830e 0xc0c19e47d7803a) (w 0x1f6615086f906ba 0x10943edc33307ad 0x14402b845e8fbb 0x1324026846c8fbf)) (q (w 0x18a403d47df8fbe 0x1f8617383be8c53 0x1f8e1368269097d 0x12aa3f2c0570185) (w 0x1f9e29a84c9013a 0x14fc269809d0965 0x1fae21983b88fd3 0x1fb6006800708b1))) (q (q (w 0x1fbe0ce8197000d 0x1fc60ce81970e45 0x1fce0bf81570295 0x1fd6006800709c1) (w 0x1fde006800709d1 0xc4a131c263097d 0xf8c15d47f9885a 0x1fe615587f88577)) (q (w 0x1c07680eb02fd 0x112a3fdc0ff001a 0x1ff60088007001a 0x1d323c6c78d04d6) (w 0x1d360c0817f006a 0x1ffe13582670a31 0x98a3fac0110fe9 0x1f8c38242638ffe)))) (q (q (q (w 0x8dc20581d08e0b 0x1f8e00887fa83a3 0x11162e582610889 0xd222e5c2e70d6d) (w 0x109c206840b0c96 0x19e420047fb8856 0x72c401c4d51003 0x201626b84270842)) (q (w 0x1af2403c01109c5 0x201a404c4270842 0x1d32403c007001a 0xc64209480b8336) (w 0x203e21085ca901b 0x20460bf81ed046d 0x1542409c22f02fd 0xaac2a54815901e))) (q (q (w 0x48c08f817e902f 0x61409c86869033 0x20761f188089037 0x207e091811f02f9) (w 0xf32410c3970ca5 0x115414648238dd6 0xb2405d428d887e 0xa9a164c31d065e)) (q (w 0x43c0ff443f8606 0x8dc04281d088ab 0x160a412c23703aa 0x1084201482787c6) (w 0x102c3e64829884e 0x20ae20681488f9b 0x20b611b807f03a1 0x10b421582e505a9))))) (q (q (q (q (w 0x20be124828485cb 0x2062418c68109a1 0x9ac2254833845e 0x9ac269483589ba) (w 0xa1c22248378a4e 0x20ee18c85209073 0x1e3438288330511 0x111441c824b0492)) (q (w 0xe2c21084149073 0x20361c5880c907b 0x108419783170cd9 0x14a41c586838d06) (w 0x1084206840b0a4a 0x20dc0c3852b0856 0x14b43828445034a 0x1114124828704d6))) (q (q (w 0x5fc0a08666907f 0x65c0ce878c9083 0x1114382883f1072 0x10ac21086828f1b) (w 0x134420584d50716 0x69441b84d709b2 0x1e340c38705088a 0x44c0c14683881a)) (q (w 0xc6426548398fae 0x10840a084d10d02 0x47c0bf84d90472 0x47c0948841106e) (w 0x93412487fd093a 0x1a0c14382890496 0x1a0e38284450f1a 0x1034205833d06ad)))) (q (q (q (w 0xbee17d829a907f 0x210e00d80210305 0x7f40fb88458f76 0x6840cd87fc908f) (w 0xe1c204833a9093 0x212e0ba81f68677 0x213602d805f0895 0x20640c180370295)) (q (w 0x213e091811f01f2 0x6fc0ea86110e09 0x18c03287ba90a3 0x214e0c181f703fa) (w 0x10ba42ac40d09a1 0x64c1dd48578752 0xbd403082dc90b3 0x2176111826290b7))) (q (q (w 0xa2242fc1630ca5 0xaac2cd4861842e 0x219604a844a90c7 0x74a433c03702fd) (w 0x21a60fe81f700fe 0x108426a84091061 0x20c6121831904ce 0x58c0bf81110ca5)) (q (w 0x1ff2435c0f902ae 0x60a436c25504a6 0x6ac3fe486790ce 0xbf43ef486f835e) (w 0x102426a487185e6 0x7da43ac3f110e7 0x98a43bc869045a 0x21e643b87051026)))))) (q (q (q (q (q (w 0x21ee09281210305 0x13421dec1950779 0x32438a487d84d6 0x1f8c09a88108e2b) (w 0x20461418217042a 0x89a43fc0ad065d 0x782440c243013a 0x105c04481bb07c2)) (q (w 0x22612180b1044e 0x174a058c3af085d 0xa5419e43e1875e 0x174e3c687fe867b) (w 0x1ada2f5c4350bd5 0x93c3d046b78866 0x1c8e00887228f1b 0x1a023b4c4310ed1))) (q (q (w 0x25c22a46818866 0xc46191831088ab 0x173a3d0c3210dd9 0xe9c3f045cf8646) (w 0x1efe21d87be8fc3 0x2082183c293060d 0x10c436e47ff81f2 0x1c6619287189043)) (q (w 0xe3a441c435082d 0x97c0b7438f8682 0x1f6600987d8910b 0xb923c3c0090f0d) (w 0x97c2e2429f853e 0x221e218842e85cb 0x1c8a39fc4390e7d 0x99c2e7472381fe)))) (q (q (q (w 0x1ebe1d787ae9113 0x2142336c4370cd9 0xeb4378485183ae 0x1ca619087288de3) (w 0x13c238cc3a70e31 0x10ec17244f187ee 0x57c10f876285cb 0x2de00d80b69117)) (q (w 0x98c446c10f0ead 0x208e0d38822911f 0xa0a448c2451105 0xd4c0954893843e) (w 0x5640a548958046 0xa0a44bc17f10ce 0x4c4234899842a 0x8543f1489b8896))) (q (q (w 0x4c271489d842e 0x90c3b4489f801e 0x228e0eb81f89143 0x229644e87e30506) (w 0x195c0c081590ca5 0x136a453c1830222 0x462454c217042a 0xf2a08cc1d3000a)) (q (w 0x564034828700de 0x4440bf886702ae 0xcf416c835c9157 0x4e40ac81cd0796) (w 0x22b6088817f03fe 0x22b41b687730799 0x22be031844b0c16 0xa6a458c0e10bed))))) (q (q (q (q (w 0xa1c4588069001e 0x22bc32981630732 0x18c410b889d114e 0x88c133885d0bee) (w 0x229c10b88af1156 0x88c3188267113a 0xf22455c85d0bee 0x22be0bf81590d5a)) (q (w 0x109c21088ab021e 0x99c44e820109ae 0x88c42e85f70c62 0x22ac0f888ae9157) (w 0x109c2108201113a 0x88c31885f710ba 0x194a455c26709ae 0x214a457c111020a))) (q (q (w 0x60c22580690026 0x6c0fe485390ce 0x60c03788531163 0x1a2429c3cb115e) (w 0x19e420a48b385e6 0x22c444d48b589aa 0x22ac44dc18310ce 0x88c133885d0c62)) (q (w 0xb1c204839e916f 0x41408884f89173 0x21741118631116e 0x22dc45c88b4916f) (w 0x21ac429838909b2 0x22ac14482830472 0x99c2fb885d0842 0x112a429c2230c62)))) (q (q (q (w 0x7f40fb88b100fe 0x201c09b80f49157 0x3d644f81c3039a 0x3aa09bc2230c61) (w 0xcf244fc00d01fe 0xdbc1ab48b58706 0x18d435684d6916f 0xcf40e680ed003e)) (q (w 0x85c45b889d0272 0x10840fe81ff0402 0x17dc4298267084e 0x219c0bf885d0c8a) (w 0x1ec426846ad8306 0x1ff445b81390662 0x7dc10b821509a6 0x4b4356801b0f76))) (q (q (w 0x19140c1817f10ce 0x214c42e82670856 0x1edc0fb46ad8bee 0x1ede45581828f63) (w 0x134c26b85dd099d 0x214c13384270842 0x1ab4133889b0402 0x10842ee46ad90ba)) (q (w 0x38422f489b884e 0x226c26b48ab85ce 0x444267885309a6 0x1c2c133885d0d5a) (w 0xd842d3470b8bee 0x109c1a5489b8b26 0x20c4265434b8856 0x136406f849d0cf2))))))) (q (q (q (q (q (q (w 0x99c385885309a6 0x133c26b844d0bee 0x214c26986ad0222 0x88c318826710ba) (w 0x1ab64548284889b 0x112a385c3170ed1 0x187a418c06500c6 0x43c22582dd0562)) (q (w 0x8540fe85fd02f2 0x17f60ce81970ffa 0x254418830905bd 0x117c17384c90bfa) (w 0x99c17185f70346 0x17f609b844d10ba 0x70c26a867907ad 0x22dc0fb83310376))) (q (q (w 0x1ff410a84270222 0xedc42e8267032e 0x17dc2268137033a 0x214c36a84ce90a7) (w 0x17f40c3842b0842 0x17f613384d7089a 0x1b562c783610b45 0x114a3e2c0110f89)) (q (w 0x65c3f7800d0022 0x4425d47ef833a 0x854429c007001a 0x22e6091819710bb) (w 0x4dc2fe86a50bed 0x22ca09bc267089a 0x1fec1af83cd00de 0xd40808111099e)))) (q (q (q (w 0x229c408817f003a 0x69444e827b026a 0x7d2133c1370982 0x1f8c082817f0456) (w 0x99c30887630492 0x113609b84c1034a 0x4dc26088130c21 0x103433345f7834a)) (q (w 0x1f8c2fb85fd8242 0x69430887630492 0x7422fbc1370982 0x1407e81351016) (w 0x102c40146a58012 0x4dc26084270842 0x804333835f09ae 0x113410f8803881a))) (q (q (w 0x17dc0d281370982 0x17de1558376889b 0x1a0c14486a31139 0x1f4054480b834a) (w 0x13040d28802914f 0x1f404c4803826e 0x3f409a86a5105a 0x113413d82671006)) (q (w 0x99e09b84c11016 0x113611785fd02fd 0x6943b182490ffa 0x4dc26082670c22) (w 0x5fc11581f684cf 0x4140fb45fd820a 0x202e09c817e9007 0x1e9a416c2c3073d))))) (q (q (q (q (w 0x6943088763089a 0x14b4364852a889b 0x1134100840b0a52 0x109c21083cd06be) (w 0x98c133826b034a 0x13c05e85208d93 0x119436482f30a3e 0x99c135842d01c2)) (q (w 0x128c04a80c70122 0x37c04a826704d6 0x174c435889c8d93 0x174e0d28289050e) (w 0x5fc433813509c1 0x210c09b889d03e2 0x69443548bb834a 0x174c36488bb0c22))) (q (q (w 0xcb427c48bd84ce 0x138443381050222 0x174c36481a51086 0x1f8a27cc13704ce) (w 0x22f427c82490bfa 0x1b240d288bb0c22 0x1b2404c82670ba6 0x99c2e981a51086)) (q (w 0x148404f87f889f3 0x20ec135851f0a4a 0x504126852d0946 0x9ac0d2826302fe) (w 0x4a442045fd84ce 0x60c03285fd0c22 0x98c0d280f9020e 0x7c00287cc820f)))) (q (q (q (w 0x98c0d284f90306 0x1b261b686668bfb 0x740c08141034a 0x69435285fd0226) (w 0x9ac13181070f4e 0xce416f410784ce 0x5ec3ec45fd8306 0xbcc1e6836d0bfa)) (q (w 0x4fc41a81a509f2 0x11322fec263020e 0x17f417983cd0252 0x98c133826b034a) (w 0x14b43d08520889b 0x99c135851f04d6 0x17f6133826b0946 0x99c135844d0a4a))) (q (q (w 0x113613385d301be 0xd40e88851046d 0x1be20e8c2630016 0x20d403480a5104a) (w 0x184440c811b03a2 0x13e42e9824d01b6 0x5fc083826704c6 0x20b2083c1a50302)) (q (w 0xf2c44a86cf1116 0x7460d282f3079a 0x17f2352c1210ccd 0x11340bf810703a2) (w 0x99c13581a50a4a 0x41e131840d04c6 0x746088810506d9 0x43c40880351165)))))) (q (q (q (q (q (w 0x5fc0c081d1079a 0x1f8a0e8c1a5020e 0x13f2226c24b0492 0x18440e8889d00de) (w 0x41408888af089a 0x174c0d2817f0302 0x7d20e8c10704ce 0x1844115844d020a)) (q (w 0x6940e88135113a 0x22920e8c10709f2 0x41c08284f9034a 0x41c0d2861110d6) (w 0xf3419c872c89fb 0x1e8429b45fd85e6 0x151425285fd0a6a 0xe6406f81370a7a))) (q (q (w 0x13f444e87b9072e 0x99c2e981a50222 0x1ee227ec1d1020e 0x69444e88ad02b2) (w 0x4dc03284e103fa 0x694433818302fe 0x41c27e81fc8bfb 0xf6c3eb47a789f2)) (q (w 0x1a4002888f0fb3 0x7fc1e5865300de 0x1e9c44e821702b2 0x13e413385d30bfa) (w 0x60c0bf81d1020e 0x41e0d284fd10ce 0x746437826d09b5 0x2c03e882b046d)))) (q (q (q (w 0x13e6206833c84cf 0x23227ec40d0c61 0x99c1f681e10a06 0x1c140fc863101fa) (w 0x1c1410a82850816 0x41c31888510492 0x99e0d786aa811b 0x41c0d581af03a1)) (q (w 0x41c27e41d1811a 0x174e18c876889fb 0x17f6265849d09aa 0x1ff2355c4d909ae) (w 0x1fe645487a784da 0x18c414486a3042e 0x74404681070e0a 0x41c3fc8704904b))) (q (q (w 0xe6437447f9811a 0x9b428386eb0796 0x141e3fc81d1020e 0xf2426a835f1001) (w 0x18c421384210816 0x104a374c4d70402 0x108420584d50cf2 0xe2426c831909b2)) (q (w 0x18c406f849d0dd2 0x132c083882503a2 0x1e9c26d45078a0e 0x41c31885070ec6) (w 0x21e2283c1d1011a 0x3e420586670242 0x13f428382170506 0x23408387050c62))))) (q (q (q (q (w 0x9b428b408d83a2 0x2034285410789b2 0x144a0e8c40d0a1e 0xd843f044fd8816) (w 0x19f633e88768a0f 0x41c11c84210b61 0x80414187370942 0x19f22d8c5151052)) (q (w 0x56c12484db023a 0x1ada33ec7050c62 0x74425046e985ce 0x108433e828501be) (w 0x16c404685110c62 0x41c28a88290402 0x16c61c583ba83a3 0x74427e83e30a29))) (q (q (w 0x1fb2083c631020e 0x4425d85ef07c6 0x59a0e8c007001a 0xadc022c39b008a) (w 0xd941b180f3052e 0x4442c883330692 0x10340bf85990202 0x4d40a7842b084e)) (q (w 0x59e2b484fb0b3e 0xd2612581971021 0xd8e007800b0e99 0xd96215842110b1) (w 0x3cc14b82eb0771 0xfac1f4838b06ca 0x168c36a84770b2e 0x10842ce856509ee)))) (q (q (q (w 0x59a1b2c3430856 0xd941f183e507ce 0x4442068045056e 0x53c1a1808d02fe) (w 0xd8c14380e101be 0x65c12581350692 0x85410b840b03a2 0x1f4c2cd4045820e)) (q (w 0x44444d8593081a 0x10ac213817f0202 0x4d402285a10b4a 0x85404681d1032e) (w 0x116083840b042e 0x16742d186d50801 0x16620b3c4270842 0xa7441485910f7a))) (q (q (w 0x2a404181670616 0x40408881f1081a 0xa1c1b180df02fe 0x65c12581350692) (w 0x804046842b084e 0x59e02281070816 0x12ec229880908c1 0x234003800d0022)) (q (w 0x11410b82150402 0x44078404582ce 0x22da0e8c007001a 0x23402282b78222) (w 0x85c0b381d1020e 0x6fc3914045842a 0x59e00880ea820f 0x16721a1c1970ec5))))))))) (q (q (q (q (q (q (q (q (w 0x16521a4c5a107c6 0x16042ba84b30f42 0x16121b1c4d30b42 0xa0a1b2c4b70632) (w 0x21f4292439b82ea 0xf9e21387da87cb 0x37c24e826b0945 0xfae1318683088a)) (q (w 0xc64265826b0a41 0xf8c29543eb87d6 0x19e426a44f78a52 0x108420984f704d6) (w 0xf941c5840b07d6 0x23441b8263081a 0xd7c3a343e5888a 0x10ac210866a87d7))) (q (q (w 0x13ee18c868089ef 0x92c12481ad0ff9 0x1a0227ec2850512 0x6fc11b4565848a) (w 0x29411b4569849e 0x2540fc45ef849a 0x19f620684c08cd7 0x111c0984681826e)) (q (w 0x23442486428263 0x10ac3258374888f 0x1a0e26c84d10716 0x130236ac0950ebd) (w 0x134a382c1370816 0x206432145dd8bba 0x19e42014737842e 0x109c210840b09aa)))) (q (q (q (w 0x4dc26084d70402 0xdd619983748e8f 0x13623afc45510c9 0x3c225476387ca) (w 0x7445847a78012 0x1fe608781848f7b 0x15a2400c84902fd 0x7243354569814e)) (q (w 0x7243a3866a9013 0x203609b84c10ec6 0x72411b807d03f1 0x20962e984ca9023) (w 0x134a414c3e709a1 0xf8c11c808d107a 0x20d61f1883c905b 0x1d8c0fb81010ff5))) (q (q (w 0x1fee09b84c10e8e 0xe34221813106f1 0x1da420a82b9061a 0xf8c09b842b0842) (w 0x134426684c50602 0x97c26a84d90996 0x1304206840b0c96 0x1fec1b383d5026e)) (q (w 0x190c08884cf0c96 0x112c014882d0986 0x136426a802107c6 0x8b40fb81f909a2) (w 0x109c11c840d0816 0x1d8c3a381370982 0x7d2010c80d09ae 0x20040c281bf0036))))) (q (q (q (q (w 0x1d1c09b84c1021e 0xa604686430ec6 0x15a424e82451049 0x1d8c20584d509ae) (w 0x23426181370982 0xa640680290896 0xd340f9829d0f99 0x20043a68101046e)) (q (w 0x130421584271092 0x843d38763026e 0x4c6406808d0c86 0xd84269802909b1) (w 0x192c098402989ae 0xd842698029081a 0x4dc260840b09ae 0x135420688288053))) (q (q (w 0x6ec09b84c10816 0x117a014c0290ff6 0xe2c26c4131831e 0xae618c866c83eb) (w 0x190c1428503093a 0x102c26a84d70e8e 0x130426c84cb0042 0x22da010c4d1026e)) (q (w 0x4442f3817f024a 0xa426783b70042 0x13043b1840b067a 0x6fc0fb4021826e) (w 0x23432181111002 0x1d8c3a381370982 0x134c20680208603 0x130401484cf0602)))) (q (q (q (w 0x102c26a8679026e 0x41a010c1370982 0x43c3de81f710f6 0x7243af81f88053) (w 0x1d1c014844b0603 0x190c09f81350ec6 0xa601081370982 0x4fc3b187470601)) (q (w 0xc0601081370982 0x135c1b082131009 0x60c0df844709a6 0x112c08787bd03ee) (w 0xa42f384cf0602 0x130c3b1874708fe 0x190c0a0833d027e 0xa601081370982))) (q (q (w 0x112a180c11103ed 0x102c014430d8cd6 0x20aa014c1370982 0x1304141815502ea) (w 0xa40108747026e 0x1ff4085830c86cf 0x13041b381570492 0x843b18747026e)) (q (w 0x1c7c0db430d8052 0x1d1c18681f686cf 0x10342ed430d8ec6 0xa43a38107026a) (w 0x13043b1830d0042 0x1fc43db4379826e 0x1e9c0df80290e8e 0x72422583790216)))))) (q (q (q (q (q (w 0x4dc2608763061a 0x3e434081488217 0x42e1bc810b0042 0x134c17382dd0991) (w 0xdc01f8029011a 0xc3617180210216 0xde601b803f05b9 0xe3617180210216)) (q (w 0x7e40fe810d020d 0x130445584fc87ab 0x2342698747026e 0xc36186845f0052) (w 0x1362221c683099d 0x1ae4267838d089e 0xa404684d30842 0x5142688037007e))) (q (q (w 0x8409b84c10216 0x1d8c0868442871b 0xa404684d3025a 0x4dc260810b028a) (w 0x134a221c7050042 0xc34014808d09ee 0xd5a223c38d0992 0x110c22384cf07d6)) (q (w 0x134c210810703ea 0x134409d8029011a 0xe34264830d0ec6 0x42c0a28705067a) (w 0x51601081370982 0x110c14183670509 0x1d1c0a281f7045e 0x4fc014808d0ec6)))) (q (q (q (w 0x1304010810b0276 0x1b0a010c4d7026e 0x1da426b4029835e 0x4ee20484d08217) (w 0x51623f8323091d 0x22420fac2390ed1 0x1c272430d87c6 0x22221b3c011001a)) (q (w 0x1c076438d809e 0x1c27343eb8022 0x8a2221c011001a 0xebc2c54229826e) (w 0x18bc03d44478766 0x131604e84ac889f 0xf82266c0c11112 0x13432844f7826e))) (q (q (w 0x4bc1d7837689fb 0x131605184c48a07 0x79a2edc2ab09d9 0x11a317c1bd07f2) (w 0xc605d80b50062 0x11e05080a30939 0x2ee19083230991 0x5ba325c09f0949)) (q (w 0x3400a416f826e 0x4400384528cdb 0x443f64681801a 0x1c1602687ac8d07) (w 0x5ba1f0c04d07c1 0x1c7e1d7812f009a 0xbdc1e6474789ae 0x1e9e19282d68ebf))))) (q (q (q (q (w 0x89a3dbc1370e41 0x15c3284227826e 0x98401047cd876a 0x1fee13680208fdb) (w 0x20061da83af0ae5 0xa1a3d7c38b0f5d 0x6a414348058346 0x1b1607e86c4901b)) (q (w 0x28c412c04d0181 0x20b602588889053 0x13b21a3c3470775 0xff420a44ed8552) (w 0x50c0c048378776 0x20f61d187b69077 0x602326c0590c99 0x194343484980c6))) (q (q (w 0x21660c385ea90a3 0x96a432c3a50f6d 0x4dc139486b830e 0xe4a437c23d086a) (w 0xbf41e543938882 0x199621186648883 0x21ba43cc137085d 0x4dc342487b840a)) (q (w 0x21f609682288d0b 0x220227dc24309f5 0x7543084881826e 0x74095488b83ae) (w 0x224621d8276911f 0x1c52331c1370cc5 0x1d4a44ec09d026e 0x229611e8435026e)))) (q (q (q (w 0x140a454c0571109 0x22ae1c585038556 0x22b61e582cb0535 0x8923aec1370eb9) (w 0x4dc0584225826e 0x22c617186b68163 0x1722459c05702e5 0xbcc1e645c981c2)) (q (w 0x44442c81829177 0x219c42248bd905a 0x211608887c103ee 0x211a3a4c1370e91) (w 0x22fe082884790ce 0x5fa3cfc8670f3d 0x4a4389468d8d1a 0x75c0ed81f68e27))) (q (q (w 0x1a2e109868a9183 0x2222461c23d0451 0x41443448c580ae 0x23260288884918f) (w 0x232e25a83e30971 0x17362e686550b15 0x19562cb83ad0aed 0x22123afc36b0ebd)) (q (w 0x102431948858316 0x1aa603186a8919b 0x12aa467c0330171 0x102431d48d1848a) (w 0x2356032818491a7 0x15d246bc3a30b01 0x14b246cc3ad0746 0x1d8e1f2876304d6))))))) (q (q (q (q (q (q (w 0x236e1da83b30ae1 0x121246ec1230305 0x12223c2c68f0f0a 0x60a347c68f0d66) (w 0xfaa359c1050e1e 0x10ba1f5c0ff001a 0xecc34f48df888e 0x171610285c48d3f)) (q (w 0x15d2464c18b1191 0x7da470c3b50752 0x15c3d648e381d6 0x239e3d684a691cb) (w 0x23a625982450b41 0x23ae259809f0b01 0x23b625b87ad0b09 0x302477c6f50955))) (q (q (w 0x43443448f1813a 0x23d6026888891e7 0x10bc444816b0bd5 0x128c1fa84b682d7) (w 0x1c008866c91ef 0x23e605185188cdb 0x238a47dc18b0e3d 0xfc42bb48e381de)) (q (w 0x23fe11e857a91fb 0x1d7a2e2c4390b89 0x10d40b541b18362 0xaac258416b84c2) (w 0x45407842618956 0xfe4439475f866a 0x94412787fc9203 0x15cc1c585749207)))) (q (q (q (w 0x147c1028578920b 0x1c008849e920f 0xfcc267449f801a 0x44230490989ae) (w 0x199a485c00d000e 0x9c21e4c3c902c6 0x183c2174271830e 0x24360aa83ea8c1f)) (q (w 0x243e26a83f9097d 0x24461fc83f70a45 0x11b2489c2ab0e31 0x150a414c4c91052) (w 0x1af629d853f0d7a 0x14823aec12f0eb9 0x134a48ac58507ea 0x1ea42c241318262))) (q (q (w 0x150c2cc85a7096e 0x151444484d8922f 0x14b41fa85a69233 0x3ec07e81b69237) (w 0x14d402b84c0923b 0x136435b84d2923f 0x1f3e3e7853e8d6f 0x11b2490c3f70b15)) (q (w 0x12fa491c575031e 0x245421749019202 0x14641fa8542924b 0x12e43ae84d8924f) (w 0x9923aec5450b36 0x1344260849d008e 0x92c40649298996 0x13406587ac901b))))) (q (q (q (q (w 0x24ae1fa859e8f5b 0x6b442e492d8a4e 0x217614382850352 0x14d2008c0110fed) (w 0x6cc48547f791de 0x23942bd48ef8352 0x85c2f648e58972 0x24be41086828bdb)) (q (w 0x2ca498c8c110d1 0x6a41404933811e 0x1fec217493581b6 0x24e600d86d2926f) (w 0x30c05f80570fcd 0x246648c85869277 0x161a49ac2551269 0xf2a49ec5450146))) (q (q (w 0x24fe39585f30586 0x227a4a0c2f70366 0x24d406d828504a6 0x36e06d8732913f) (w 0x1be415083d90b79 0x14ec1f985428e67 0x25404b80f0926b 0x251612988989287)) (q (w 0x214a4a3c05b0d71 0x163a497c4ff125e 0x24ea4a4c3f107e6 0x36c497493b8ff6) (w 0x25361fb85a29297 0x11e24a7c3f71079 0x15ba4a8c47707e2 0x20a63fd85351052)))) (q (q (q (w 0x12da4a9c0850df1 0x16724aac5a71102 0x166a4abc5a11042 0x16f24acc545025e) (w 0x253c2cf495b8542 0x169c2d185910b32 0x3ec479494f8a86 0x25244a6859091e7)) (q (w 0x25364ab859e9293 0x21da4abc949085d 0x6bc14180fb021a 0x48443b495d842e) (w 0x25861f8859e92bf 0x23f42bc49638b3a 0x15c41fb857691fb 0x1c8c00385b492cb))) (q (q (w 0x3fc003816692cf 0x4741414167801a 0x199a4b4c1f70e1a 0x3e40d7896b86d6) (w 0x25be36e84d492db 0x14fc2ca83e108e9 0xea436e43e18ff6 0x25ce36e85a492e3)) (q (w 0x11e425b87ad0b09 0x1c3408c886892eb 0x16541a487da8233 0x1b9c25647db8b3a) (w 0x4941ab49778dea 0x24da4bdc10d12f3 0x3e4348497d9292 0xa4415988e28d23)))))) (q (q (q (q (q (w 0x25fe1ed897a91c7 0x12b425885030955 0x9e01380708a07 0x2082038c87909c1) (w 0x95430e4981826e 0x11e402885788c3b 0x23be0d688ee9307 0x1b3238ac26b0e29)) (q (w 0x97c2d746cd886e 0x1163fd8044930b 0x1332451c1db1145 0xd041c944cd826e) (w 0xe4e134869e8683 0x171234fc3b51191 0x10c420045c584d2 0x97612e86969193))) (q (q (w 0x101234bc3250fc9 0xfcc3ed440587e6 0x22609b80888fb7 0x18ba3adc2990eb5) (w 0xe94366462f826e 0xc8619087aa8d9b 0x1a5a12ec43904b9 0xb141e7469784da)) (q (w 0x1f6c2c643cf8596 0xc1405b47ab8b3e 0x1f960ac83ea8fb7 0x21824c3c18f09ed) (w 0xe041ae4861835a 0x1ea426543818df6 0x1ba23d4c40b0982 0x1344c34989831e)))) (q (q (q (w 0x262e1c586cc930f 0x14fa417c215105d 0x26043e7498d90f2 0x263e43c85449303) (w 0x174a4c8c8f30721 0xc6425249938486 0x7242f749958a6e 0x265e206865a8bdf)) (q (w 0x132c23780cf091d 0x1176067845c9333 0x11dc2c187ad0969 0x11fa3d6c7fb09aa) (w 0x32425c46f78dee 0x324259499b89b2 0x924429499d89a6 0x924341499f8496))) (q (q (w 0x94c42949a18496 0x11724d2c0db1347 0x14d222ec6f70192 0xcfc14649a78dd2) (w 0xe2c3d78189047e 0x4744bf87108313 0x143c41a8516847f 0x144c288807b0a2a)) (q (w 0xcfe0828608851b 0x150a304c1c901dd 0xec42ba47118e92 0x14ea2d4c5a90b1a) (w 0x14f42a2853f1316 0x92c26d497f90f2 0x211226dc44f0492 0x163a4d4c1110c8a))))) (q (q (q (q (w 0x164a4d5c5970756 0x15ea4d6c59b0756 0xce41e649af8762 0x1a415a82f30d9e) (w 0x7b41cc8237006a 0x60420688af021e 0x22643f1813502fe 0x69407082670c22)) (q (w 0x105418c88ca915f 0x209e20a88270832 0x9e4465c2150509 0x65c0ce82b703a2) (w 0x10344c583669363 0x67448581870fde 0x25fa4d9c15b0492 0x136c356497f8b9a))) (q (q (w 0x69436887e28d5b 0xa5a356c5ed0d5a 0x65c4d1429785d6 0xbae1448285033a) (w 0x6740cb82531215 0x17e24d1c289050a 0x219c3f945f984aa 0x1fce4d88111050e)) (q (w 0x1844349885f0d91 0x2342174693834a 0x1b24090879e90bf 0xeac29d479f8cce) (w 0xeac2bf49b58a7a 0x1f640ff49b78afa 0x69408881831086 0x1a4c12a879e8fb3)))) (q (q (q (w 0x102c22781a50c22 0xd842d846938812 0x145428b850d0a1e 0x267424a450d8a22) (w 0x210e4cd849a8b63 0x14344bec99712f9 0xa32286c997030e 0x25f403d80450e3a)) (q (w 0x33c23c428d8a1a 0x1c7618d87688a1b 0xa321c7c38f0fd5 0x12ba146c40b081a) (w 0xda42c785d50572 0xd2c2c542b9853a 0xae6170829d0572 0x1b342b8880f08e1))) (q (q (w 0x141c239434b8716 0xd2c1b4c58b0ae6 0x226c3e942b98572 0xae42d2859b0b26) (w 0x1bb42ba42b99292 0xccc1a6829d05c2 0x16542c684b30b02 0xf415c859d0b42)) (q (w 0x5e40ba82370152 0x41c33581f70202 0x61c01085cd1292 0xae645882dc8153) (w 0xf415c880f0af1 0x12ec0bc8175046e 0x41c22a866b03ee 0x169c2cf859908f2)))))))) (q (q (q (q (q (q (q (w 0x61c0ce827d0152 0x37c070828d0686 0x139441a84588153 0x193c11684550cd6) (w 0xe2c41343338472 0xd3611c83690697 0x4141b388350d05 0x1002283c1f706d3)) (q (w 0xb9c0c9838f041a 0xf8c1b0829f0e3a 0x124c2b984b108e6 0x165c277855f0b16) (w 0xda40be804b0696 0xccc283822b069a 0x83611c85cd1292 0x13fc14fc10510ed))) (q (q (w 0x6ec3d5420d841a 0x834485810503ee 0x83414f899e841b 0x37c05482830492) (w 0x2a6146834301c2 0x6742ff89b3133d 0x2a414282890492 0x2a6022828d02d2)) (q (w 0x1fbc1b3898b1215 0x8360cb819d030e 0x25242e680a9085d 0x462054c40d0816) (w 0x17fa146c869023a 0x25fa106c169041a 0xa7e05481871292 0xcce2d187110b21)))) (q (q (q (w 0xa7e05485cd053e 0x150429f88350a79 0x25242e6842f026e 0x17344c743438472) (w 0xd0c199434b9292 0x2a42e682830696 0x207429d429f853e 0x4dc2a285410a7e)) (q (w 0x252405485cd085e 0x2a44a7829f0402 0xcce29988be853f 0x9541a1c9950831) (w 0x8e419987f50697 0x14f41c5820d0506 0x2a431881370a8a 0xe2c0c386cc8667))) (q (q (w 0x8e41298342869b 0xe2c199834d0506 0x2a409b85450a7a 0x14ea199c5cd085e) (w 0x173419985930f6e 0x37c25743338152 0x8e41218285069b 0xda61f983fd082a)) (q (w 0xe3e33a83190af9 0xfcc29d83690775 0xfcc2c581870716 0xd361c7834c86d3) (w 0x162c1b482890716 0xccc1f985930a76 0x2632199c0a90b9a 0xccc1b4c58d07e6))))) (q (q (q (q (w 0x1c02199c0a90b9a 0x85405485cd041a 0x9040c4420d8666 0xfcc41b84eb07a2) (w 0x162c3f7844f0716 0x8341f985930a76 0xa7c05485cd030e 0x104a0c4c333042a)) (q (w 0xa5a106c3e90636 0x91c07983b905d2 0x137c29885390716 0x8341a1898b0326) (w 0x38406f8467094a 0x1fd40a7838b06c2 0xd2a079c217042a 0x173407982870472))) (q (q (w 0x8543fa838b0312 0x1edc0548333042e 0x21e429e40f38b9a 0x263c05485cd01e6) (w 0x14ea079c0a90b9a 0x2a42e680f310f2 0x53e1f9834c81e7 0x14ea0c9c38f095d)) (q (w 0x53e1c583f3029e 0xa1c34082550325 0x14ec2c5838b029e 0x62407983f30b26) (w 0xccc10b82150152 0x53e1f9887881e7 0x2a42e680f306d1 0x12dc1b2867481e7)))) (q (q (q (w 0x167c3db85428313 0x6242a141938b4e 0x169c2cf85990716 0x113c1a387ae8313) (w 0x37c14482eb030e 0x169c2cf838b0a86 0x90602684d6841b 0x61c45c8747089d)) (q (w 0x36c23c80df050e 0x85410b885304aa 0x16640c98189041a 0x173407985910a86) (w 0x7d414140f38152 0xcec0bb82dc8313 0x1f8417185350f26 0x14ec1d28533077e))) (q (q (w 0x14ec1b08389030e 0x64e1f184130a7e 0x119c38089950312 0x15044a480f301c2) (w 0x2a429d853f074a 0x119c4ca81928313 0x9640eb870d0346 0xa24498815b023a)) (q (w 0x3cc2a08189050a 0x4dc4ab41898152 0xaec2be41938312 0xe942c781f5895e) (w 0x16020c9c1890326 0x83625982430906 0x10240c481930692 0x16e42c9418981e6)))))) (q (q (q (q (q (w 0x6242a281370b42 0xf8c35e41898152 0x2a44a482010a82 0x26344a487b70312) (w 0x14ea0c4c0a91292 0x14fa0c9c58f03ea 0x64c1d28349041a 0x1d220c4c0a90312)) (q (w 0x164c2a285a5074a 0x2a40c481938b42 0x231a0c4c0f30812 0x219434041f581f6) (w 0x94c146819d0fea 0x2524142828904aa 0x836054818901be 0x1fd42fc86310b71))) (q (q (w 0x37c4a488790a76 0x85c10a80a90312 0x17e43404247841a 0x85c12385ab074a) (w 0x62406f820d042a 0x268c129828c841b 0x2a406f82850512 0x37c2fc8716848f)) (q (w 0x91c10a82171216 0x624106853f026e 0x2a40c980a91292 0xc743a182c88313) (w 0x10240c441938536 0xe944ab418981e6 0x150c09b859f0b22 0x3cc20481890152)))) (q (q (q (w 0x117c37484c88153 0x1f7c06184d10262 0x62636e868281e7 0x7f4080822d0cf5) (w 0x1f7c079809103f2 0x256c06387fb01c2 0x265c054840d067a 0x61c381828281e7)) (q (w 0x118c1f1838b101e 0x1ec289850901c2 0xcf44ad80f30a1e 0x24da079c0a9081a) (w 0x3cc2d2851707e2 0x26242cb40f3932e 0x10bc1f8895111fa 0xcf44ad87fb01c2))) (q (q (w 0x116022807a841b 0x1143fd820d12e5 0x265c054840d01e6 0x258c49b851081e7) (w 0x2112079c99701e6 0xadc322821712f6 0x103419e80f30222 0xfc43d640f38152)) (q (w 0x113c1d48701041b 0x215a123c0f301c2 0x85c479428d841a 0x15041f183d6852f) (w 0xa7e09b84270a8a 0x21d42a086f50969 0xaee19e842f07e2 0xaec1d387f70c09))))) (q (q (q (q (w 0x1eec0dd8063053e 0x1f040fb87bd0122 0xe0c31b817f04fe 0x191415b8331067a) (w 0xa5c06382470222 0x11d2123c0a901e6 0x3843f484d3104a 0x14fc09b80c7089e)) (q (w 0x2840448868853f 0x160413c827f0632 0xadc19e838302fe 0x14fc259829f0222) (w 0x3cc14b82470b42 0x1ada044c0c70152 0x4c422f84c905ce 0x269c23340a189a2))) (q (q (w 0x119c382853681e7 0xcb43104131894a 0x91e1508733012e 0x4c412387df0999) (w 0x18c406380e11252 0x224204840b089e 0x63c2d642478152 0x256426c80e108f6)) (q (w 0x196c31882470b42 0x224205844f0812 0xf6c0ce88b6848f 0x44432281f7108a) (w 0xf6c4a181fe84f3 0x85c13f82b710ce 0x224123811104f2 0xc241ac40898152)))) (q (q (q (w 0xe44086812507aa 0x91e142828902b6 0x1fec12388610311 0x9244cb828902b6) (w 0x103419e8089050a 0x6b412341898152 0x624144828509b6 0x224054840d067a)) (q (w 0x24dc3e688fc8313 0x125c06484b4835b 0x256c0d6896e848f 0xa7e227833d0cb6) (w 0x256c47189471285 0x6b42fe84d88577 0x19ac14f82bb11c2 0x40408a81d71146))) (q (q (w 0x113c318893104b2 0x61c0ad81891322 0x2a414282890472 0x28426941898112) (w 0x23f437485968143 0x61c21783f112a2 0xa1c125892e835b 0x244c2c341ad835a)) (q (w 0x166c0ebc57b08f6 0x854050894d035a 0x1143fd8997042e 0x103419e895b0312) (w 0x24ba0d6c0a90112 0x1143fd81ad101a 0x85c10a8089132e 0x15c27b41ad8312))))))) (q (q (q (q (q (q (w 0xd9c22187f5053f 0xba60c381a90577 0xa6a175c60b05f5 0xa844ad862b052a) (w 0xa36146894c85f7 0x4218dc2fb11c1 0x127c34187f51326 0x7c4184835a8667)) (q (w 0xa1c0b0801705d6 0x85c10a83330352 0xc6c146836f12e6 0x85c0d6844f0c62) (w 0x62604480a90312 0xa842e4862b063d 0x6b63e685348353 0x324249829f0919))) (q (q (w 0x12ca0d6c1ad1276 0x129425885030716 0x6a43ae8929035a 0x24740fc81010122) (w 0x56c12c81c31182 0xa141448239030e 0x1cca0d6c44f0812 0x966150835b03e2)) (q (w 0xf8426680f30a79 0x1f3a079c9290fbe 0x24a422e80f3099a 0x75c26c40f38fbe) (w 0x3ce07985a10b36 0x121c29b80c90179 0x131406240bd894a 0x25c013804b017a)))) (q (q (q (w 0x58400b82eb0122 0x24a417482870ce2 0x113c3188217042a 0x161c4cd88e4804f) (w 0x3cc01384d90936 0x85c318836f04b2 0x1024205844f035a 0x2f604480a90312)) (q (w 0x5fc11781570ce1 0x4444d88289050e 0x2260548089017a 0x139c27286e908c1) (w 0x561828735002a 0x126c23d80cf0cfd 0x26c05380150af6 0x5740aa85ef1266))) (q (q (w 0x85c10a81b70142 0x1143fd8287030e 0x93420680df050a 0x85c02287fb1296) (w 0x256c06f8285042a 0x102c4cb824d067a 0x5604480a9081a 0x11da022c0df0111)) (q (w 0x64a05ec981031e 0x74412a828702ba 0x5c2079c8b70c8a 0x8540798101017a) (w 0x113c14b87fb1322 0x1f7c47087fb129a 0x54022844f05f6 0x1d8205ec0a90112))))) (q (q (q (q (w 0x126c23d8587019e 0x2f42a284d90af6 0x2a402287fb05f6 0x1ff205ec015089e) (w 0x1a0a079c86d1196 0xa2412988ef12e2 0x62606d8297050a 0x85434189711215)) (q (w 0x1fec05e80db0312 0x113c04480a9052e 0x5ba05ec045002a 0xe420b7c54512b2) (w 0x9620c4c289047e 0x172c29a41d186de 0xd9a0ebc53d08ce 0xa6a11fc25509ee))) (q (q (w 0x191404782598592 0x64a146c1f1012a 0x6dc0ae828d0c16 0x8540eb823f050e) (w 0x62410b81d10fbe 0x57622780a90812 0x63c23988ab08dd 0x7440ae87cf1246)) (q (w 0x2a42048189042e 0x63c0b7415d889e 0x1f7c32d815d08f6 0x10240c4821703a2) (w 0x1c7a0aec44f0152 0x11d412a8287030e 0x57429f85951216 0x85410b81d10142)))) (q (q (q (w 0x2a4204844f0312 0x227c39181f68143 0xa1404b809504a6 0x36c43081d10e66) (w 0x94c0c382ba82bb 0x5be06d82850512 0x420c4c73d09ed 0x13fc1b384431156)) (q (w 0x5bc10a87f51216 0x218406d80f302ba 0x11405e84090142 0x2240548015089e) (w 0x85c0ce8844802b 0x5fc06f89b0808b 0xadc044833d0706 0x2a40888645008a))) (q (q (w 0x219c4a14089802a 0x9e40ff87f304fe 0x28619b83db0816 0x191402282b70112) (w 0x5605480150222 0x384044c98908f1 0x2242cc40bd8af2 0x15e428a859f081a)) (q (w 0x2174430899e8113 0x16644ad80bd0112 0x14542cf840d067a 0x27412080c08113) (w 0x38425b84d708f2 0x150c09b80c701be 0x2a42d385150112 0x33c06040bd802a)))))) (q (q (q (q (q (w 0x90424c84d70146 0x2242a1813708f2 0x2a428a85850b4e 0x4dc06040db802a) (w 0x32424c415d8146 0x6a42bc805702ba 0x135c2c28543096e 0x21744d280150152)) (q (w 0x22414b80bd01b6 0x5428a85a70152 0x2f60c787468113 0x21840d681d1004d) (w 0x150c05e847901c2 0x169c2cf84090b32 0x22420580150a2a 0x217443089a50152))) (q (q (w 0x150c05e847901c2 0x224204840b0b32 0x9e00a859f0a2a 0x26c4063888909ad) (w 0x5fc2a185850096 0xcf445a840d0c6e 0x15ac0228111116e 0x2840548027002a)) (q (w 0x9c0888045116e 0x5605480150ad6 0x6bc133895f0799 0x237c03d402781f6) (w 0x542068949011a 0x544a4885e8113 0x15f447a853a8143 0x2841d98471099e)))) (q (q (q (w 0x22422780e1018e 0x2f610a87a28153 0x1364121870b0ea9 0x130424e84c709aa) (w 0xdb43ad831e81b7 0xed42b882f3065e 0x17b405084470766 0x22422780a9002a)) (q (w 0xa14129811882bb 0x1a041d980a08233 0x57430e8119042a 0x22422780a90bda) (w 0x232c4294089802a 0x2862f686a3133e 0x12c43886170fbd 0x384106842e8153))) (q (q (w 0x1bea08cc015011a 0x57615087c905e6 0x22408c88011282 0x37c00a840d067a) (w 0x46600a808d00f6 0x12d42a088f109a9 0xcf40ae880082df 0xbcc1c086ce831f)) (q (w 0x63c41481938542 0x5bc1f8885f076a 0x22404680e10152 0x46422780c7002a) (w 0x2a4476411981be 0x37c070808d09ae 0x22406381190a2a 0xfc442f4119802a))))) (q (q (q (q (w 0x1a8c41786830353 0x20bc1b383af12ba 0x6b64ae840d0d46 0x2a422e86dd02dd) (w 0x36e04681ad01b6 0x5c1e581650ce1 0x115c0d982fd0512 0x1f9c22e80c0802f)) (q (w 0xed40c781930992 0x6b400b80a901b6 0x22408c808d12ba 0x6cc45640db802a) (w 0x59643880a9065e 0x110c15082f30c4d 0x2f434181a9076a 0x4644ae80db0c3a))) (q (q (w 0x25d206dc0150112 0x28600a80a1002e 0x28430e80bd10a5 0x23403d80db09ae) (w 0x54044895d0232 0x3ec10b86908113 0x5404688de8143 0x12bc32c826481b7)) (q (w 0xfcc2c9858b0a76 0x102c227840901b6 0x46606f80db8112 0x102408c80df122d) (w 0x466044840b089e 0xa241e581630ce1 0x25d422b81b305fa 0x113c04680db09ae)))) (q (q (w 0x5408c80890816 0x214c0a7868081b7 0x36c30e80bd0fea 0x113c22381190bda) (w 0x5404484090816 0x13643d484d081b7 0x13340984119893a 0x38405481190263)) (q (w 0x102404680c7089e 0x1174098414f81be 0x25b400b80a90232 0x2340a7844f0812) (w 0x2f 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,269902967976462551764787347462),(3,98967590600839),(6,98967590600843),(8,98967590600794),(10,1080970025722970206),(11,601711705396591654056905375838),(16,516126),(18,7637699726526800527495),(19,73148904354183430788276393),(20,1085497266461483177),(24,544755279439118145865691332752),(34,8523269566496677159081),(35,85768014356507),(56,460557825498482313297918804062),(59,8597119583838905966732),(61,95663820357678),(64,950360688727310483),(68,8929093427020497420382),(70,16174817343),(80,8892199940522950074524),(84,1085494513453359119),(85,12483526811),(86,14027448514),(88,4722897966455855734831),(91,14094033031),(93,13825204315),(94,869295345544462493),(109,8486371569251468181598),(117,873790146729820294),(118,873792345753075846),(119,873796743799586950),(120,124804368777350),(121,58337423079448340998627358),(122,4929100957977402469016370397888576),(123,873797843311214726),(127,107214464712872),(131,842273747646120104),(133,563013181514416158),(139,8523413684433464967302),(140,1094503362780848158),(141,1035927981128999046),(149,1049465169229701254),(153,2150183021712667094620374800023562),(155,516155),(157,16308322334),(162,778264),(163,1053944579064430763),(164,1053937981860438154),(165,1053944578930204810),(166,1053944579064422538),(167,601711705396591654056905416798),(174,8892371099300633362576),(178,72846303901347902908653583),(179,98967590600871),(181,2535593382718844513869897874538527),(182,33249260347934903160397866),(196,58336574236428143929188366),(216,1085494517682217105),(231,837769598330101906),(233,1089973376486105234),(239,2007225),(250,8929061902373466005673),(269,12886417590),(271,12416630957),(274,32989308665898),(275,32989308665882),(276,32989308600346),(291,1089956879381307423),(300,873801692541591700),(301,562985691509096496),(302,544971292731113504),(304,8634004053787322966044),(305,12483739711),(307,1085473625686335657),(312,6530723898583773839416),(325,8154384220769223819403),(339,1035943376841785478),(342,4722911478904609554494),(346,128656552321162),(347,8855477611151603654824),(348,62569364289242712597422128),(351,8634008583232654786698),(356,923341288442667156),(370,508942495779250208),(376,114912858226833),(384,1040432681274720431),(386,16242073746),(387,14161666190),(390,4612231017210392879133),(392,562999986703556637),(400,481935743771074586),(410,15705358563),(412,15637995687),(413,1062978720112394410),(414,16242262243),(415,8670811988390934077609),(416,277331515939561726010775109666),(433,1080992567255072880),(435,1053941280395296874),(442,4243246592293017018410),(444,114363102224523),(454,3357663238223441420305),(457,463901001410535438),(461,7121289990348647784615),(464,131957301846188),(478,38689795687284129957158929),(484,1085496168627544240),(487,1085495068377850032),(498,12214837311),(499,4280162597888548397106),(501,98967590625448),(514,576527279737069624),(532,32342566131844918475612174),(542,28412671625748202878320657),(543,8966153560996902494342),(544,132506990280849),(546,12886392895),(547,128658296397871),(548,28412671639259001760432145),(549,80273610948638),(550,7121294495597609738408),(551,102266259095598),(552,16308879406),(553,1035908187906162790),(554,100617260753031),(555,1085473625686147217),(556,1089951383434608754),(558,85771570913311),(560,1080944184179867760),(576,80273610948632),(591,810742502202245148),(605,80273610948728),(606,12214722614),(610,85765866643483),(614,5755807521800093687822),(622,819735405792378934),(624,837749804301860922),(625,864771402066083904),(626,1053922586415644778),(627,927821796849270862),(628,80273610948698),(630,914281307998478367),(632,4722884455657577889854),(634,4353954082181329248338),(635,481917598943272974),(636,16242204859),(637,4612194984015260246045),(638,4058499894839288782865),(639,98967590600828),(640,792729752825897095),(646,648584319253864473),(690,4612194984015327404061),(692,6899906541816393212043),(724,131956832059503),(725,131956831797359),(727,38688024583651682209234961),(728,131951865233441),(729,3468280637427441385486),(730,8486326530506415587462),(731,4722897969754994884670),(733,100615380738099),(734,131956899332294),(735,15503843470),(736,113812742619278),(737,1058448728514674830),(738,4464621008333423632416),(739,1058439924568932382),(740,120960172171409),(742,131957100691567),(743,3357586677029776121870),(744,15436529783),(745,4612231017210325729309),(747,1085496168493482187),(748,936862535705477259),(749,3948017612972643278879),(750,72540272088361053138124830),(751,563016481458937912),(752,28412044404924499361996814),(753,837771247530205330),(754,38690238206454625577926688),(755,1044962122311065775),(756,4722659249833994616863),(757,562985691509030944),(758,1085473625350676640),(760,7121280983149728497820),(761,127007553347786),(762,113261912449102),(763,4058770143805837008938),(764,869290946961080477),(765,1040432131183337622),(768,7986405406),(769,12214788126),(770,131955220668446),(771,824241204979908742),(772,7158178974346951868550),(773,1597590),(774,133053792837696),(775,58035154532866262414393406),(776,1085473625686343855),(777,8658034718),(778,12885958781),(780,114907287519310),(781,12885958769),(782,1085473624679514269),(783,1671318),(784,7674777888649368436870),(785,1810635),(786,121509995208902),(787,114363102445728),(788,113261375111214),(790,4464643520833666670617),(791,517946396499173398),(793,131957099716638),(794,1044962120432017583),(795,1040432130981970062),(796,126457662529566),(797,128656685785118),(798,85766269542459),(799,1053928081825734717),(800,927847088032440384),(801,12886327359),(802,15503745190),(803,1085481321395232934),(804,983135),(805,6862891406993494630427),(806,842269899086766219),(807,932347939015483531),(808,4058499894839288782862),(809,1085497268004847784),(810,1089999766509469807),(811,869295345141883022),(813,131957100232815),(814,27505977261037230997348369),(815,4611978786491785805853),(816,1085496168493482188),(817,517946946456313882),(818,4612222008912633413674),(819,1085496168627437740),(820,8892384587557446713513),(821,101167352135827),(822,810742502202146832),(823,4353954082180724908087),(824,851282596570955932),(825,37782879894063338901184538),(826,4722929492202868924445),(827,8596759265629327753272),(828,7852679198),(830,15771058206),(831,2914864804417272758289),(833,1089970077414260850),(834,6494042121949904592922),(835,8633913992245169733770),(836,433330398336668531378723717152),(837,37783396402900702108844057),(838,433330399222112246916782161952),(839,12885368887),(841,73451135908166279883374638),(842,4722911483303528161305),(843,355810211233259542),(844,38688024583653332080656413),(845,1058448728581857422),(846,864757652734271518),(847,355820107844632593),(848,4353683833214512390169),(849,1085473625619144864),(850,8892384582609375928487),(851,103915594293390),(852,932341341543014539),(853,133051376435230),(854,72844901899247160209948718),(855,544997684231790648),(856,101167351906355),(857,824254950418858126),(858,12885680192),(860,127007486197902),(861,7084252354570109820987),(863,132506990723280),(864,115462613680263),(865,132506990534832),(866,12886417581),(867,1085495068377874626),(868,8892384612296458338472),(869,33248374904215516744073233),(871,132505044336838),(872,106115020226720),(873,1094477526070509718),(874,102816619479187),(875,106115221528736),(876,4722929492202801815581),(877,120960037953681),(878,4722911481653858385982),(879,4464404833902378024992),(880,130307833176236),(881,1022385842474016842),(882,3468253615829677195286),(883,409860003831472150),(885,16174948546),(887,1085496168627806416),(888,481939042305957930),(889,38690238422652148850843677),(890,3468253615829677219862),(891,85771570913304),(892,127007687565462),(893,7674777888649368625296),(894,114363102093451),(895,1085494518957400233),(899,133603951558803),(900,114363102478471),(903,824256049930616982),(905,1040455771153162409),(906,3468235600881277681689),(908,508950193568473105),(909,3468402267055859392541),(912,4612217505313207337022),(913,98968060395688),(914,11677720622),(915,1085489020191482032),(916,4722897966455654572094),(917,1053969320358043852),(918,1053956675907190982),(919,1085496168627699915),(920,38690090632502035968426009),(922,127007687368839),(923,833266547787374655),(924,13758603409),(925,1053937981860438159),(927,596758433233301061579059953696),(928,4722911478904005312567),(930,3468402267056396263453),(933,16108036273),(934,7158129430352400441490),(935,8560329705972183711912),(936,1085495067505336465),(937,6825871803763126665248),(938,132505916686496),(939,8929061901822569136274),(940,14832771266),(941,132506923630797),(943,8634098644228005576842),(945,1491007),(946,127558852821199),(947,1040446976536535187),(949,819750800968704143),(950,114363102478351),(951,4722929499351439794280),(952,1058460275534569670),(953,132505178595522),(954,1067459226371465376),(955,1085481872359006368),(956,1044962120431968425),(957,127007485812883),(958,100067437764751),(959,13020405905),(960,1053955574717079606),(961,113812809629815),(962,12214345785),(963,13892698247),(964,38689795484596856615723040),(965,14832648349),(966,8117409665079062012051),(967,8744810647614234648774),(968,132507057873090),(969,129206509461698),(970,1085463729074946190),(971,1085463728873414798),(972,1085463728604979342),(973,8486322025257252274310),(974,1085496716772638891),(975,72846414743938084535394476),(976,4612167953620597465117),(978,1040428282691272873),(979,4058639521273291726862),(984,58639691477378641496760458),(985,114363102011527),(986,6161707950666083065870),(988,1085497268004839597),(989,873796744135131270),(990,101167351849095),(991,4612194960923368357905),(992,1040432681274695830),(993,6161743979463571816470),(994,480375143361745342276480090246),(995,914291204677189674),(996,127008761307302),(997,8523413689381267292294),(1000,1085473625619234989),(1002,6530723931569323991072),(1003,127008760782983),(1004,73451135912669879444299911),(1005,133050706026631),(1006,4280162597888548659250),(1008,4722875446807444717585),(1009,810744701695393960),(1010,130304208887976),(1014,532543),(1016,58640023505268317957251218),(1018,837768498281513018),(1020,824254950485901447),(1022,98967590600734),(1023,1085496718249033901),(1024,128656685785135),(1025,828762948696924329),(1026,869298093920878737),(1027,864790096045736000),(1028,102816686727315),(1029,1058442681200779430),(1030,869297544030847121),(1032,6936818046012461760659),(1033,851283145722814630),(1034,4868253711634366309781396288569361),(1035,864749957629435968),(1036,101716571013289),(1037,6862977020473640075402),(1039,833262149740863630),(1040,4612231017211601076286),(1041,1085495066565664913),(1045,842268799374024842),(1046,644064778452729887),(1048,932341339932188702),(1049,851283146326794409),(1050,37783396492999086156800060),(1052,1040455770549117063),(1053,1058442681200525451),(1054,4612217505313006010427),(1055,1044962120163614886),(1056,72846340763301508094984358),(1057,10469998625),(1058,8523269561548874842287),(1059,7158165463547868733606),(1060,932341891634380939),(1061,6789226075725338370219),(1062,932325396946477086),(1063,1053944579802652841),(1064,70729798237268071574225031),(1065,98967590600824),(1066,12550225950),(1068,797205857883873312),(1069,113813010899089),(1072,869295344739156113),(1073,1053910488633172043),(1075,96768768655499),(1076,8929061902373466046630),(1077,797205857883873336),(1078,869298643206905886),(1079,562985691509096480),(1081,15771516958),(1083,8929075413172348158118),(1084,576525630872207419),(1085,4612230989720387510304),(1086,94012271190042),(1087,120960172179616),(1088,562982392370028573),(1089,563013731270271036),(1090,4058576456033222402062),(1091,4612231018860868517950),(1092,409860003831472142),(1093,1085473625216540847),(1094,73146875099735434166681735),(1095,1049465169229701263),(1096,4169256928722756698144),(1097,869298094390771885),(1098,128106460790951),(1099,8744810635517526139046),(1100,869298094457921712),(1102,3468253628474060939289),(1104,4612231017210392829981),(1106,833234654902837280),(1107,85772310077578),(1108,33248374917726315626184735),(1110,1085489020191391920),(1111,72844901921773406228177057),(1113,33248374904214966652682271),(1114,16242204843),(1115,1080990919329906854),(1117,132506722099376),(1118,4685689757393031021134186086137887),(1120,103916131229862),(1121,562985691508981786),(1122,3357663238224448061471),(1124,4612231018861271253048),(1125,869298094457921696),(1126,133606769811486),(1127,66497856824778177679360139),(1128,7600761188634916823101),(1129,133604488110110),(1130,932341341542989959),(1131,131948845293658),(1132,131955220668523),(1133,126457662529583),(1134,833262149673730190),(1136,131955220668463),(1139,475416126550146681977375547406),(1140,1080949679992610877),(1141,1080949679992332315),(1145,8929264565456276480169),(1147,100066028085276),(1148,6863008500583537827867),(1149,3947895998188370518033),(1150,133054732361806),(1151,927784408554381371),(1152,129204831051806),(1153,851283145185796126),(1154,8855491110951476633678),(1155,927841584031473721),(1156,15436013598),(1157,1080962878159519856),(1158,98967926169768),(1159,133053121749022),(1160,126456051982451),(1162,12214788186),(1164,102262903144462),(1165,12214829175),(1167,927843781712404495),(1168,1053968764628787306),(1170,6715191364062028709950),(1171,102266796171322),(1172,8633913981797057028126),(1173,131949382205495),(1174,131953610121328),(1178,126456320417850),(1180,8965959893569615552647),(1182,102262903136283),(1183,8892384612848361922736),(1185,124806851911818),(1186,869295345544593565),(1188,16242229367),(1190,8929305057166025801790),(1192,133050571612176),(1193,1040445325389774995),(1194,702627516527296543),(1197,131956899332303),(1200,131949382230128),(1201,133057014063216),(1202,1089997567486255182),(1203,69519986946915757223903382),(1204,69520355917831526730317998),(1205,8892384612846214152361),(1206,1085496168560468137),(1211,5755807521800093687830),(1212,1040455770616176806),(1213,1040455771018895529),(1217,927820696128970767),(1218,4722659247634904252433),(1219,4169446078257234698257),(1220,4612194984014454841361),(1225,4612231017210325721117),(1226,837755300987248698),(1228,9664413729),(1231,869298644482064504),(1232,8929093430319905046642),(1236,1040432681274704047),(1237,1089999768120082543),(1238,128658296504431),(1239,113258020069479),(1242,1053968769125048378),(1243,128658296397914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577927,get4 s2577927 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577927 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28c09781890451 0xd9c07f801102ca 0x187405e87f501e6 0x25b4227814f002e) (w 0x22420480db0816 0xeb42b84011802a 0x11341168802802f 0x440d288af04f6)) (q (w 0x1a8c3564089802a 0x440b480150112 0x36e4d785928113 0x8e404880c30d55) (w 0x85444c804b03f2 0xdfc3f181811116 0x194c046840f0ffe 0x5400881a50142))) (q (q (w 0x7d2046c0c70112 0x25143f140f3842e 0x194c046840f072e 0x440d2808901e6) (w 0x1dd4356408d802a 0x2240798653011a 0x5400881a502d2 0x225c0f8861e8113)) (q (w 0x1a4c3cf87b90732 0x5a404484090816 0x22600a8011034a 0x22d43e487d700d1) (w 0x3ce1818766811b 0x2343ec80ed00d2 0x55c1e5828700de 0x211410a87e30fca)))) (q (q (q (w 0x19140c18867008a 0x694044811102fe 0xb82008c0150022 0xa3c007829100ce) (w 0x35422f40158012 0x11622e86f7093a 0x22629f83a50a75 0x1642046c13507d5)) (q (w 0x219a06ac59f074a 0x7343354131820a 0x58e02c883a829f 0x16d20b7c251046d) (w 0xe820c4c1c9012a 0x60419d82dd02be 0x57e0a182b300c6 0x63e23083a508a5))) (q (q (w 0x64e0ff80850ead 0x8820d4c40b1291 0x7fc043810503ba 0x2540e68303029e) (w 0x1261778048835b 0x6de2a683ab0a9d 0x13920e8c0590f2d 0xa9a0ebc4530756)) (q (w 0x684098420d860a 0xb6c16186be8263 0x4140bf423f8e5a 0xec429a42418342) (w 0x21404042658a76 0x5e00b858a8103 0x5c1d583b10ae5 0x133c1d584d0802f))))) (q (q (q (q (w 0x9cc2dd822684f3 0x132c192856e84f7 0x43c42840bb8176 0x109420f85dc851b) (w 0x614091808c852f 0x954164408d8306 0x37c05e8967011e 0x240568708817b)) (q (w 0xace004829a853f 0x12b42c384c50ce5 0xa5c191857f0a6e 0x15f419184ce8577) (w 0x85c05e82ba85d3 0x192400281fd0402 0x25c159845105d2 0x161c19184d8817b))) (q (q (w 0xbee00e830685d7 0x2f604b86c1017a 0xc8c2c0899905c9 0x49c012805f052e) (w 0x7f40e182010442 0x25c228864903fe 0xba405e82fb0d6a 0xc1a012c0970d82)) (q (w 0x25c360802500ca 0x1436083050816 0x161a012c0970176 0x1b0202fc5810bbe) (w 0x1f6a05ec005060a 0xabc14f4127800a 0x9601282b30176 0x8fa05ec0bd0175)))) (q (q (q (w 0xacc17c80bb0546 0x25c05e8409004a 0xc141ec835c804b 0x9408a8735054a) (w 0xc8c2744025800a 0xc8c26940bd8896 0x261c23741158b02 0xc8c2bf850b0a6e)) (q (w 0xc2405682da853f 0x38414f89288547 0xa6a14fc72501be 0x2f400783090bb2) (w 0x2b405d8025012a 0x25405d80bd001e 0x8042f842b3804a 0xa7c197831d0576))) (q (q (w 0xa7e1758725022a 0x53e0a781df07bd 0xa5a15dc1cd0606 0x1ad4109805f0646) (w 0x18c2da81c3053e 0xac4324814505ba 0xcd415d80bd0c3e 0xba4056840b0812)) (q (w 0x2ec159860b004a 0x15fc19184d080bf 0x160c19184d4852f 0xa3c14882da853f) (w 0x3c00980bc8567 0x107c3b782ea85f7 0xba41b0829f084a 0x17e324811500be)))))) (q (q (q (q (q (w 0xc1635f82cb0cc1 0x102c0e180a112cd 0x9e10b8026860f 0x16d4183840f020e) (w 0x1b2415d8026860f 0xc1c03181a5017a 0xe5419a839901be 0xa8c16e82cb065e)) (q (w 0xa6c17986bf0586 0x9e01282fb00be 0x16c15dc0b901c5 0x2f412b808f0dfa) (w 0x9420581cd0386 0xf8c3ee408f865e 0xbac0dd808f053e 0x4140bc86c8811f))) (q (q (w 0x9c04785b503fe 0xb3c14b82dd0546 0xe541cc82cb0586 0xbcc14d86490d7e) (w 0x9417d82e900be 0x1b6429a40278176 0x1c1a02fc56f0956 0x23e19e80f11286)) (q (w 0x2f649f806d02b9 0x16f43aa87c90222 0xa6c3118771011e 0xa8416f82910072) (w 0x9e01380250be6 0x2ea01cc90500bd 0xbec14d4027804e 0x9c05d82ed004a)))) (q (q (q (w 0x9e38988f2804b 0x18ba02fc1a50f3d 0x1df41e5408f8126 0x1f242df872b0586) (w 0xc8c290415d8be6 0x51212bc025097e 0x95c212841f0d2a 0xa7e14f864907c6)) (q (w 0x1e42151c2910f25 0x17cc36786bf051e 0xa8c2f943078546 0x14dc19184c08547) (w 0xa7e14f82ea8637 0x188217dc00905f5 0x1cfc03686b5034a 0xb0c1ec80b70796))) (q (q (w 0x17cc150815d0b7e 0xa7c05d8025085a 0x51410382fb0536 0xcbc06382570c92) (w 0xa5c2148724804b 0xc6c02f804b04ae 0x1a2c35a405f85d2 0x175c1cc82dd00be)) (q (w 0xa6c05d80250d7e 0x31c324814505f6 0xbac205831b065e 0xaa43714025853e) (w 0x17e2f982a10b7a 0x17c05bc6af05d1 0x2ec1758025022a 0x19240a28207052e))))) (q (q (q (q (w 0xbec05d80ad04ae 0x17cc10380b6804b 0xa7c204802480bf 0x2de2b5829a804b) (w 0x5762f982c10e55 0x2ec01282f3060a 0xb2c2f986be852f 0x17c0a242e98582)) (q (w 0x192412b80bb0c46 0xc9c0128297022a 0x102414f4025804a 0x12c27b4025804a) (w 0x2ee09f879a80bf 0xa24143821f0ce1 0x5161fa8524822b 0x10ba12bc0250e81))) (q (q (w 0x1a3c28d4297804a 0x10dc21885a0853f 0x15ec190858685d7 0xe9c2ca42fb8b36) (w 0x225c1e5430591b2 0x15143d084a48637 0x130429b85350a7a 0xc9601289768647)) (q (w 0x134424e84fb09a5 0x9426683338996 0x139c2ed84e88677 0xd0e04b844b09ca) (w 0x167a1a3c0470641 0x441a4c4310866 0x10cc2ba434b804a 0x1bcc24740398072)))) (q (q (q (w 0xccc06485b10926 0xd66027847a869b 0x152a1b2c0250c1d 0x4dc2f243678bd6) (w 0x10d42bc848d0426 0x161a1b4c57b0a92 0x153a1b3c18706ce 0xd9c1a3859b0bd6)) (q (w 0xc9c456878b030e 0xd9e2048369062e 0x1e2c30d863d0e61 0x16842ab85a70936) (w 0xe2c33a84ac8703 0x161c2c0878b0c2a 0x1e2c2ed8332871f 0xe3c09b8381062e))) (q (q (w 0x643034381862e 0x614039828b035a 0x11cc09680910a4a 0x8a44bb889d089e) (w 0x12c40258057009e 0x8f419d82cd0156 0x124c14d878b098a 0xe04268859b0a9e)) (q (w 0x102c20483270652 0x661b48367004a 0x1e2c24680d70955 0x33425640738a92) (w 0x130a055c3470996 0x6b625384890192 0x2ac26880cd0961 0x1cc18b878b035a))))))) (q (q (q (q (q (q (w 0x2ae068847c80e7 0x6620480730031 0x15ea039c0250e35 0x4dc49240398072) (w 0x462145c0250692 0xdb43148165099a 0x22b43c581af034a 0x102419383290dde)) (q (w 0x4660128019026e 0xd2c26283210515 0x13620b2c3050666 0xa2e0b285870bb6) (w 0xd241a587410a49 0xc14145859b0b32 0x1e2c01281370072 0x102c2048119062e))) (q (q (w 0x6cc02241198032 0xa2e19388ad0f16 0xd240b2834d0961 0xc5c3c580391086) (w 0x102400c81190516 0x5142cc40198816 0x643c583228073 0x151a00cc40b0812)) (q (w 0x3c1a1411981a2 0xfd403841458026 0xeb4218814509ba 0x15843058533016e) (w 0x4c14c85590ada 0x102c00c8009001e 0x6601283170812 0x1b9a038c02510f1)))) (q (q (q (w 0x21641e541458126 0x15241d6854e82cb 0x15fc1d6856e8517 0x69c088831a8643) (w 0xc9e09788a88647 0x1532194c2c50e4d 0x15f2199c5490762 0x153219dc56f0762)) (q (w 0x15ca1a1c55507e6 0x11e2182c8d9060a 0x1fc2f143478cfe 0xb14166807680ff) (w 0xb161c6847a80ef 0x2aa166c2eb0b4d 0xfec14b40ab819a 0x88c462844e85d7))) (q (q (w 0x1d4c3e0434b804a 0x2fe01280be869b 0x9437243678122 0x169c21c855686d3) (w 0x35c24e43818c2a 0x2ae0d680ab08fe 0x134a06bc8d10af5 0x97c3c441ad8aca)) (q (w 0xb361a482cc84bf 0x135c295809f0e29 0xd260128499096e 0x25aa1c7c7a10985) (w 0x44c280439181f2 0x294076874c8733 0x9406043a1814e 0xc3e012830e8183))))) (q (q (q (q (w 0xa96152811306b9 0x19fa1dcc13f01d9 0x13c23343bb81a6 0xf560128448877f) (w 0x168a1ecc0250bc1 0x14aa1f0c3f507f2 0xfa61f0852907e2 0xff62bc83ad0b31)) (q (w 0x107e2bd83ad0b35 0x7fc22a809501d9 0x30e01280c2884b 0xc4a062c0250189) (w 0x9418a4313804a 0xb4e01282d2862b 0xb5a16ac02505a9 0x942d942d7804a))) (q (q (w 0x10b601288208853 0x221a217c0250de9 0x9436e4439804a 0x1ee012807a8887) (w 0x13c2224c0250e89 0x94266444f804a 0x1176012889c88a3 0x2c2231c0251079)) (q (w 0x9439040b1804a 0x10f6012843c88e3 0xab20b5c02502d5 0x942db42ad804a) (w 0x120e012894c88e7 0x42266c0250d59 0x6c3fc4011804a 0x136e1d58296804b)))) (q (q (q (w 0x135226fc2a90625 0x2740604247848e 0x1ce18c807289d7 0x24406144ef8556) (w 0x46e00e811a89e3 0x13de0bf888f0301 0x140605f86e70c95 0x1692281c04d0185)) (q (w 0x10f42ba45078866 0x142e14e82d48a13 0x13c287c0cf0185 0x61c422807a8a23) (w 0x12c06145158402 0x97c28a82728a2f 0x12c214425f84ea 0x197c25a45158c6e))) (q (q (w 0x2441ea45318b4a 0x157e06c89848a73 0xcf22b2c0d30b5d 0x41c0918713067e) (w 0x4443e081ff0d8a 0x116409f85148ae3 0x15c40488097012a 0x125c109856500f6)) (q (w 0x34c4a485a3084e 0x14a420d80110aa6 0x11664a884d507c2 0x1be4110806911b9) (w 0x64c0ea80050016 0x4443e081ff0eae 0x64c4c285128327 0x84c26a80d31292)))))) (q (q (q (q (q (w 0x106c0088553092e 0x25442d183e10a52 0x24437385828327 0x34c22c85410326) (w 0x106c008855312a2 0x64e26a83e10a52 0x34421387390a61 0x442a9821309aa)) (q (w 0xf8429485a30836 0x125c0c985670536 0x16e02d82de8327 0x1ae21f0c0910851) (w 0x222426a4459807e 0x7d609181f48a2b 0xa5a298c3a9052d 0xed414b45658326))) (q (q (w 0x3122d6c5770b17 0x22b419740c58146 0x16ce2b3877e8b5f 0x16cc23b80cf09a9) (w 0xa5a123c247092e 0x16ce0c98577074e 0x13522dbc0a30b05 0x15c3d345b981a2)) (q (w 0x172e2f484d48b77 0x13d22eac04f0985 0x154c17f854f07c6 0x15542058087081a) (w 0x11140e4842703ba 0x155c11081370a5e 0x2024088854d020a 0x151c321810f01d6)))) (q (q (q (w 0x21e09b852f088a 0xba441180e30ea9 0x15442a3829b015a 0xdb4153840506c2) (w 0x294088854d0842 0x155404380830402 0x43c0758809020a 0x14bc22285470c86)) (q (w 0x33c2444087826e 0xafe15f82e081c7 0x14ba16ac2e705a9 0xb4a174c137081a) (w 0x11a41b0c2e7102e 0x11a40278360880b 0x1524261842b033e 0x4fc12085510d52))) (q (q (w 0x190c22281370a5e 0x12c02c840486c3 0xba42a7836102fa 0x1aa412085490aa2) (w 0x7f404b84e3027e 0x14bc21581051012 0x5f62228643026e 0xd86253838f0aad)) (q (w 0x29c1c7c7a1094d 0x101609b852f0986 0x1a9c403856906c1 0x11140c281f3046e) (w 0x190c09b852f027e 0x61c0cd881486c3 0x94411b81f302fe 0x1e842538569100e))))) (q (q (q (q (w 0x10141b0805908d2 0x111426185570a96 0x4dc297813f02fa 0x5bc40343618c86) (w 0x4dc2978569014e 0x1016206854e82df 0xd8609b852f06c2 0x11141b087c10419)) (q (w 0x190c005800305a2 0xd8609b852f0816 0x14bc087880909c5 0xd842228643026e) (w 0x15a604b84e289eb 0x111409b852f1012 0x7f21b0c3610bb3 0xd86222836109ea))) (q (q (w 0x155227ac17b057d 0x155c2a98551106a 0xf411b45db8472 0x14bc2a885db0572) (w 0x1bf22edc557026e 0x153c20585db05e6 0x61422281f3081a 0x4fc031864f030e)) (q (w 0x176432181370a5e 0x1022eec3610a92 0x177426f82dd0092 0xc642ed81d10336) (w 0x153c205854b013e 0x5bc2ab84a7081a 0x18c0c3818503e6 0x14bc2ec813f0c9e)))) (q (q (q (w 0x111432184c3026e 0x1061b0854902fa 0x155c2aa83e307cd 0x7e40dd840d0a9e) (w 0x1f042a6840b0aa6 0x4dc29784450082 0x174c25340418c86 0x21c0ff40498a96)) (q (w 0x7b40464087888a 0x11140208087037e 0x49c09b852f0c86 0x21c0e581c901de) (w 0x111409b852f0a8e 0x14bc2b8820c810f 0x2c0018445026e 0x102c043864300c6))) (q (q (w 0x1522077c1370a5e 0x8dc01e87a10572 0x130c3ca86a70aa2 0x5bc2538181030e) (w 0x11140c281ed0aae 0x4fc02080ef103e 0x190c09b852f010e 0x1bf41798550824f)) (q (w 0x8dc01e820d0572 0x49c00681db0816 0x18dc00580030a96 0x7b42ab8181030e) (w 0x3bc40f8445030a 0x14bc043813f0082 0x14bc2028643026e 0x56c403403d826e)))))))) (q (q (q (q (q (q (q (w 0x129c3d08548810f 0x190c261816f00c6 0x111401e81ef0aae 0x76c04340ef8082) (w 0x3bc271807d046e 0x1cdc0c2817f0a96 0x190c09b852f004a 0x111401e81ef03e2)) (q (w 0x21e174854f0082 0x21c077c13f0849 0x190c09b852f0a8e 0x111401e81ef03e2) (w 0xcc4378403d8082 0x21e088835c8083 0x1f12093c023057d 0xa7a003c00d000e))) (q (q (w 0x1fb401e416f8f0a 0x74602680c082fb 0x14da0f6c381052d 0x15220f9c3250a02) (w 0x5f414b41f9920e 0xdac1e6420d8702 0xae6285835a853f 0xba608489790f49)) (q (w 0x46e0c0811b02fd 0x11c2192c11311a9 0xeb414b43618746 0xf9e10286de86d7) (w 0xa5a202c77d05bd 0xecc0b64445875e 0x137e30984d682db 0x7b2091c1231219)))) (q (q (q (w 0x188c16e450184de 0xb74311832e8a17 0x174e36b83808ae3 0x1a622ecc0c109a5) (w 0xa5a2edc7ed019a 0x113c2ca45dd8b9a 0x29405384608b2b 0x103416685948bbf)) (q (w 0x102c088859d0b1a 0xe6e1cd88108b1b 0x1656210801102f9 0x7f60fe858d8b1a) (w 0x5fc40c815b1215 0x34c13b45e183b6 0x61c3f884750aa2 0x158c0c2817f00b2))) (q (q (w 0x6fc26982010016 0x163409f81fd03fe 0x422f1c595059a 0x165434645e5859a) (w 0x134c06982010702 0x1634046805d08ea 0x72423081fd037e 0x17a62f285510bc6)) (q (w 0x17a40a08305052d 0x6fc2ca808d00ca 0xe042f181c908c2 0x1b4c4b181fd0bca) (w 0x1f5c31b41fd8b1a 0x16340fe81fe8bc7 0x24428b808c83fb 0x125426980d102fa))))) (q (q (q (q (w 0x7f40f882170aa2 0x1640dc45179216 0x163609f8867030a 0x7c42b184250309) (w 0x11822f4c1fd03de 0x16342f4801b0daa 0x85407d81fd03e2 0xd445345178a2e)) (q (w 0x178401282370bbe 0x7f40f781f1011a 0x23628b813501fa 0x18dc0f7c5cd0419) (w 0x5f4069843c83e3 0x1642ba847509a6 0x204423081f100c6 0x7f4012808d0122))) (q (q (w 0x4440f740258aa2 0x258c012822d03ee 0x102c20682cd0022 0xc042ee4025811a) (w 0xe041158141011a 0x1a0f8c02502fa 0x158c0f882490cae 0x942058963026a)) (q (w 0x5ec0bb884683e3 0x94046856303e2 0x2340bd87b083e3 0x7f60fe8563027e) (w 0x41c3f8897b03dd 0x60c0fb81c9037e 0xcf44b18563026a 0x7f40a0808d0816)))) (q (q (q (w 0xe6c10641ef804a 0x44408785cd08c2 0x258c09f81f103de 0x940a0808d0816) (w 0x25404b8460804b 0x166c18c84b0811b 0x150c102852e83df 0x7f6319829683e3)) (q (w 0x8362c080a30a7d 0x8ae22d820708f1 0x1e921cdc43308e5 0xbfc18a44618342) (w 0x16360c9858a8a2f 0x168a2eec655052d 0x9ac01045df8862 0x17863ac88ac84d7))) (q (q (w 0x1c8a2f4c26d0185 0x9040bf85ef8336 0x17f609f85f1837e 0x17fe2a888e904e9) (w 0x1362307c0bf09ad 0x184e2a284b909d6 0xa2230ac2b30ab1 0x1d8a30bc0e10346)) (q (w 0x186e14b85958b2a 0x18a6147829105c1 0x13aa309c04d0c25 0x150c23c84b7009a) (w 0x37c07080c70862 0x184c23d462b89be 0x38406f84df0c56 0x23041424613818e)))))) (q (q (q (q (q (w 0x10c427f462b842a 0x18ac317c85309ff 0x184c19788ad0356 0x17942ca82f30c2a) (w 0xdf439746138022 0xf1c0b8804b05ba 0x61c0d986fb0672 0xbcc20e810100f6)) (q (w 0xdf439646318022 0xf2c19c82db0586 0x184c17986311176 0xb6e2f2859500f6) (w 0x17b21bec5df0b49 0x179416d80a101be 0x177e218857885b7 0xb6c309c57b0022))) (q (q (w 0x4441cb823e85b7 0x22ec32383cb0672 0x85410b87e305e6 0xdb445d4339834a) (w 0xa244d480df0142 0xb6c0d286130672 0x13fc4cf40a18bca 0x2a432842db8492)) (q (w 0x61c0fb89690202 0xb6c3178283037e 0x4426f87d1083a 0x6bc35288768153) (w 0x103405480fb04ce 0x1f44070859500f6 0x902054c5e50142 0x2a430882db045e)))) (q (q (q (w 0x442f280a10fa2 0xe5c49f836c8153 0x9fc17988bb0d86 0x4410b82150c5e) (w 0x2a62f280a90c26 0x1a8c31782db1195 0x28400880a90bda 0x286050840b0bca)) (q (w 0x1882054c01d1271 0x140c4405b80b6 0x5b6134816c81f7 0x13aa0c4c3b50b75) (w 0xe9c16a4217826e 0x9a6179830684cf 0x1a136c26d0a05 0x394099400781fe))) (q (q (w 0x16e001805a81cb 0x17fa07fc43b04bd 0xe041b241338702 0x9fe01e88e684bf) (w 0xd3213dc13704f5 0xb6c1c042d5826e 0xc1e06983d485b7 0x12fa12fc03d04bd)) (q (w 0xbc43d943398d3a 0x8540d5862e85e3 0x8561668285050e 0x16121a6c4df0021) (w 0x169c25b85990f42 0x11e432e858486cb 0x197423d443b896e 0x10ec21885870972))))) (q (q (q (q (w 0x38406f80c70142 0xd360088421069a 0x10ee2c284310b0d 0x13ae23d843108f1) (w 0x201416686a70999 0x15c027807b09d6 0x1084025834d0142 0x1b440b087fc89ff)) (q (w 0xbf40d9845700ea 0x1d61a682cd10c2 0x284266805109d5 0xd3402584ff00ea) (w 0x55c3ca807a82c3 0x584275821500a2 0x10841a680a10bda 0xb3402584ff00ea))) (q (q (w 0x10c42a240758022 0xbe418f41578a86 0x5861a6861d0eee 0x1ddc17c8431016d) (w 0x1d5210ac34d0022 0xd340b082150ada 0x18ac0c387b482c3 0x44210862f0da2)) (q (w 0x13341da85ed00ea 0x1794050834d02c2 0x1d61ac84d88023 0x152a050c35f0fc1) (w 0x2d4055416184fe 0x15c2e740b5818e 0x15ec26c85870a8a 0x121c1098542842b)))) (q (q (q (w 0x15bc051853484ff 0x47438742f98992 0x2be01a80ae823b 0xc7e002800b00d1) (w 0x1a5a1a6c8630b0d 0x63419343598126 0xc9e19c84d6831b 0x98a0f8c1f10a31)) (q (w 0x14ea131c17d0022 0x14ba19cc51907f6 0x152c2a48469071a 0x15c2ba43fb8986) (w 0x9142a244cd89a6 0x2e227fc63d094a 0x17ba017c02f015e 0xec42c840af8342))) (q (q (w 0xe942a645bb8af2 0xe942c9454d8aa2 0x1d6436345cf8b42 0xac0a880e48bcb) (w 0x135a015c227044a 0x1ff20a8c47f0426 0x1342112c199033e 0x135a113c02106c2)) (q (w 0x18ec1b0c021085a 0x135439c82b510b6 0x2c40280ab0816 0x89c26c42b5818e) (w 0x89e26980110c06 0x210411385c71031 0x185c3fe811f0252 0x5a4124824b0346))))))) (q (q (q (q (q (q (w 0x18e414b42278446 0x240403087a50497 0x5a434d85c7067e 0xbaa19fc2230042) (w 0x42425f84cf04f2 0x89419f8021020a 0x89c1c08903049e 0x2ac12782251026)) (q (w 0xd8426c4105844e 0x9e420584d5044f 0xad615a84d885d7 0xbac1cc864d0896) (w 0x41415a42eb820a 0x8dc0ec80b2856b 0x10e053813f0086 0x6fc0e3890f052d))) (q (q (w 0xe040d386330042 0x2ce17582250346 0x8414b8455121d 0x10c22580b30816) (w 0x8943198381056a 0x31c17581a70346 0x2aa021c40d020a 0x31c0828043100a)) (q (w 0x135418b810a8087 0x117c09788848167 0x84418884d00f6 0x53a082c4c30096) (w 0x73418180f3066a 0x1ec1d781048217 0x130413780211062 0x44205810b0986)))) (q (q (q (w 0x416204860309a2 0x2424150875905bd 0x41600c8105098e 0x8424e80ab0cbd) (w 0xc5c0d6414f8986 0x131c3c5849d09b2 0x84c23f41ad8986 0x53c00884d70986)) (q (w 0x131c3c584d90022 0x10d41388328829f 0x9bc24e8245035a 0x84263878b09b2) (w 0x4ec13783270536 0x1cb20d6c4c7029e 0x694194831b112a 0x8446983af00f6))) (q (q (w 0xa5c46982f30dde 0x8426f86030816 0x130c204813b029e 0x414238413b835a) (w 0x8409d84d3119a 0x840fe410589b2 0x10cc0a78105121e 0x19f209dc4d909a6)) (q (w 0x127426584d71326 0x136408284d50f16 0x2ca09dc13b098e 0x11fa059c4d9020a) (w 0x6b626b84bf040e 0x1ec14b83af10a9 0x8414381bf834a 0x76633b83cc838f))))) (q (q (q (q (w 0x130c0e3832b037e 0x6b40598239048a 0x137c33c89930982 0x1354487813b09ae) (w 0x132c010814f020a 0x131c3c5849d09b2 0x137c010824a8167 0x4160b7873e8043)) (q (w 0x4ee29f83a30a79 0x14dc04f80470949 0x98c0f94047898a 0x53e0d7829e813f) (w 0x14820d6c01103d9 0x33425941bf91f2 0xa8431a40cd89a6 0xe941d484af00f6))) (q (q (w 0x7b621f8948838f 0xa5a0f9c0c70ea9 0x38c23441fd8516 0x344069845a844b) (w 0x38c0614225844a 0x92e002888c81c7 0x2ea131c0030519 0x12ba05dc00300c6)) (q (w 0xea41d2807b0222 0xa3642c886684e3 0x22da14fc3f108e1 0x12da15ac3570252) (w 0x1d2c0bf429f853e 0x128413881c7116a 0x12ac1db895b0752 0x71e1d284af074e)))) (q (q (q (w 0x128c206866f0949 0xf444ad8331038e 0xe9c25584b707e2 0x12c41d284af076e) (w 0x12dc1f1829f0746 0xfd42b581f2838f 0x1f241e2840484e3 0xd1a14fc2a10eca)) (q (w 0x135c48a80a3084e 0xd92175c1e307ea 0x10241fa856b0efe 0xfd426b83f90326) (w 0xfd42bc827105d6 0x1f2c3b5878685d7 0xbcc16f43278f92 0x78c48a882d0542))) (q (q (w 0xbac13883f509ae 0xbae179893e84e3 0xca600c82a10c49 0x9c4195c0190ee6) (w 0xfe40c983f50ad6 0x1742138c1e30ba2 0xa842e0433f83c6 0x9f613e844c868f)) (q (w 0xd863e482a109e9 0x1b4435181290fc5 0x4442c844058512 0x2242219c3ab02fe) (w 0xe0413d443581a6 0x2fc04880110aaa 0x10fe008817d09ae 0x442aa823d0b4d)))))) (q (q (q (q (q (w 0x11c60518584889b 0x135c238844d087d 0xcbc206815c887f 0xd3c3c88386889b) (w 0x103c31386230bca 0x163c22682f3065e 0xcbc285804b0726 0x14a40c3856705e6)) (q (w 0x441358528869f 0xe4e2b2838782fa 0xe4a238c09304d9 0x141c289859d0752) (w 0xdf41c944a18b3a 0x26840708286895f 0xe4c1d9858f0362 0x1341ec41b18366))) (q (q (w 0xe1c06384d5098b 0x11dc24b80110a52 0x6c628984a10362 0x142c1a7840d0e75) (w 0x159c179832f0bc2 0x6c435180110a26 0xe1c0c985ad0942 0x11142cb41b18a26)) (q (w 0x6c21a7c3870326 0x91c44441b186fa 0x11dc2c184d5009a 0x111628981b10a82) (w 0x145223bc3870b19 0x1724123850b0096 0x111423b857705ea 0x160c0d885410a26)))) (q (q (q (w 0x5ac2a041b186fa 0x64c2c1840d0b4a 0x154c24b85b90a26 0x144c1a784d50362) (w 0x154a0d8c1b10702 0x5d4333427584ea 0xd3e1c385b282eb 0x27412186850361)) (q (w 0x15042d284b509aa 0x9d60d28274813b 0xe1c2c783a50b3a 0x31c0c382430362) (w 0x16941be84b50726 0x61c12185ca888b 0xe9c2df857688ef 0x11dc2a981a50b3a))) (q (q (w 0x6c404e8393088a 0x12d41be85a5018e 0x12c10b409d8a82 0x12d406384d5013a) (w 0x61c13a409d8a82 0x27606f809c84eb 0x774164878b0061 0x65c0ce86830063)) (q (w 0xa1c1428805096a 0x27411482390486 0x27611181b10ace 0x154a164c2f30ae1) (w 0x9d204ec09d1186 0x150213ac1b1070e 0x6c40968141013a 0xe4e0ea85fa813b))))) (q (q (q (q (w 0xb86170803f057d 0x11160c1889505bd 0x16dc26a4477879a 0x168c10984968943) (w 0x6941c0855304ee 0x61c12381b1070e 0x12d60928778892f 0x167226ac2ed0ee1)) (q (w 0xd3e24b837d069e 0x16fc0bc874b06b5 0x125c0d8834f0542 0xb0c2f985dc869f) (w 0xa6c19683cb072a 0xd3c1c381930ace 0x17842b3875506fa 0x1dc21a7c34f0ace))) (q (q (w 0x15dc2cb82a1015a 0xa6c25783a70746 0xd3e2b3834f0b3a 0x159c0d287910795) (w 0x15dc17989ab0362 0x12bc1d2859d0762 0x2721bec34f0b1e 0x16941a789ab0942)) (q (w 0x9d41e5409d8a82 0x15dc179841d048e 0x12bc1d2859d0762 0x13da13ac34f0b1e) (w 0x1f541e644978786 0xbcc0d881e3092e 0xe942ce83b10aee 0x9d420e834f0b1e)))) (q (q (q (w 0x154c2d2823d013a 0x91c2a084af06fa 0xd3c25789ab081a 0x64c239859c813b) (w 0xe041a7858f070e 0x6c604e85290022 0x26ac1d882690aed 0xe1c0c981b1052e)) (q (w 0x441c0834f0b1e 0x152a04ec09d0a52 0x14bc01e84c3018a 0x18dc0258091081a) (w 0x1092062c0110bf6 0x4442a380c50286 0x4a407a40c58022 0x444d4817f1072))) (q (q (w 0x143c23440f58222 0x2443dd80590912 0x7543ab87bd0986 0x151c01e87230382) (w 0x103420480c50222 0x1a20c9c04b0022 0x1400580850df2 0x66443481d300fe)) (q (w 0x44431b819301fa 0x103420481f5018a 0x7042b4875680ff 0x7d403f8143121a) (w 0x31420681110022 0xe0c389407f8812 0x5fc0ea81390e46 0x444062807f1352))))))))) (q (q (q (q (q (q (q (q (w 0xf2a03fc0110a0a 0x44415a808705b2 0xf41c081fd1352 0x44282807f067a) (w 0x152440b82d6818b 0x21c14e807f0a9e 0x108c3e480110a0a 0x12c0bb8897018a)) (q (w 0x141403f833d0222 0xb740fe40c58022 0x22dc30683c50273 0x3140c18687007e) (w 0x44401e8381004e 0x141403f833d0bce 0x3ba062c2330022 0x52a077c0110a8e))) (q (q (w 0x4e20a1c0110d8a 0x219c01f83c5006e 0xe0415a860d0286 0xc0407785e7007a) (w 0x44403f833d018a 0x10f201bc0110a0a 0x18c2a484c3044a 0x11a40488637007a)) (q (w 0xcf417488b7034e 0x44401b817f00fe 0x3da062c0110a0a 0x66c40380c5012a) (w 0x4440bf8547116e 0x1fc19e85e305d2 0x3160088505006e 0x11a413387c90a91)))) (q (q (q (w 0x201c05781990aa2 0x3143e085fb03aa 0x18dc0bf82e90096 0xcf4043829d006e) (w 0x4403f85050222 0x17ec04880e2806f 0x18c26184e3039a 0x44282803d00ca)) (q (w 0xbc1c7403d806e 0x77400c85570a96 0x66c205800d1182 0x130c18f806910ce) (w 0x316008801b0a92 0x75405783db01e9 0x153c09480c50bf6 0xdc234803d00fe))) (q (q (w 0x31600885050222 0x33c00c802f02c1 0x3446081dd0912 0x4c4433819b0816) (w 0x31431a801f00d2 0x44401b831f0986 0x44234803d0a0a 0x26a40e180ae803f)) (q (w 0x141400f802f8602 0x118a00fc011006e 0xcc429785570cca 0x4b427188390152) (w 0x1414088817f10ce 0x154401b807f0a9e 0xe0405040a98022 0x99a050c4690aa2))))) (q (q (q (q (w 0x28431a80af853a 0x7c2a88505030e 0x44234803d0a92 0xf400f831f0152) (w 0x152200fc01108d2 0x49431a80af0542 0x55423485510372 0x44400f81830c6e)) (q (w 0x1d5201ec0110a0a 0x442a380190576 0x230401d803308b2 0x684403802f03ba) (w 0x60c31b8155007a 0x141401b8111003e 0x201c0e184250022 0x60c0aa803d0342))) (q (q (w 0x4442a3801f0c6e 0x7e00880370a0a 0x130c150804f0a91 0x60c00881250c6a) (w 0x1522019c1110096 0x70c21284590baa 0x60c0aa8033100e 0x11a400f804b0c6e)) (q (w 0x4428281110a8e 0x1bc42a4401f806e 0x4b401f86b90a96 0x153c4a180590c6e) (w 0xad419885fb00fe 0xdc0e183010222 0x69c0cc819f100e 0xce00f80110a0a)))) (q (q (q (w 0xe6427181cd0849 0x7c019817f10ce 0x151c2828111006e 0x33c281401f8022) (w 0xea400f854c8067 0x5e403d403d876e 0xcf424987c9075e 0x122c15083470ee2)) (q (w 0x17cc1568490807f 0x10dc245829b055e 0x1fe24685950932 0xeac2ca84390935) (w 0x126424883f30926 0x2a6216849a8143 0x24fc3be803f0359 0xfc419e895b0f92))) (q (q (w 0x16fc2ca849907a2 0xa6c24680ad0142 0x23ec22d403f8916 0x98c178807b08fe) (w 0x3cc24484870902 0x165424580110816 0x126a057c48d0926 0x1222062c4990862)) (q (w 0x1d540d280c7020a 0xe8c03d8495127e 0xfd4062861b075e 0xfc04e80af090a) (w 0x17cc15882c10586 0x126414d84930142 0x122c24680ad0b2a 0x12541d2807e807f)))))) (q (q (q (q (q (w 0xabc2f9849104d2 0xa6c24680ad007e 0x10c41ff403f8916 0x2741f8849b07c6) (w 0x1d6c1af84990812 0x27203fc48b0536 0x12541d38499085a 0x126c204803f00fe)) (q (w 0x4dc206848680ff 0x2a404e407f80fe 0x124c1d684990816 0x2a62ca803f00fe) (w 0x11fc1c6877f08b5 0x1d54063807308fa 0x123c15580a9090e 0x126c03f8493007e))) (q (q (w 0x228404e40af8916 0xc5c3c5832908fa 0x126424586eb015e 0x2be24d80a9090e) (w 0x7a071c43106d5 0x38c1fa8485077a 0x1dfc22d898905ce 0x12541c586d908fa)) (q (w 0x123c24d8431015e 0x126424580a9090e 0xfc03f8493075a 0x1fe03f80a10b2a) (w 0x6941e488930ccd 0x102404e40a18022 0x1194027851e8153 0x11e40278578815f)))) (q (q (q (w 0x166c218859881c7 0x15b4218856a81df 0x15e43d080b281eb 0x113417d8431096e) (w 0x75411b86bf0136 0x6bc31782db050a 0xb2c18b843b0796 0xa6c3758755063a)) (q (w 0xe0416686a301ea 0x15ea07bc0ef025a 0xf4420741058bbe 0x4bc07b8156826f) (w 0x102c04e40f781de 0x50e21085028273 0x50a0aac09300fd 0x13aa0a1c0f7018e))) (q (q (w 0x3dc1c0814301c2 0x14ac218852c81ef 0x5861c080110287 0x137c0b0815501ed) (w 0x9b4049814281ef 0x31c06284df09d6 0x50a0c9c3810022 0x106c26f80c50d42)) (q (w 0x19a20a1c3810022 0xe04008821d043e 0xe040ccc28903b6 0x10c42c8419f8326) (w 0xbcc2d741ad8b26 0x13406582168363 0x67c0708198809b 0x3840c940cb8702))))) (q (q (q (q (w 0x32e0658381050e 0x4120ccc2f305b9 0x108420e83270d96 0x6cc0c384eb0022) (w 0x6bc205833d01ee 0x67e0b483810196 0x3dc0cf816d0359 0x5b60b080cb030e)) (q (w 0x61c210841d0d95 0x32c0d984eb01ee 0x17c28540f78702 0x3dc08282f3065e) (w 0x64c077816d02ae 0xe0406581870366 0xa44367855880bf 0x87414140cb851e))) (q (q (w 0xe04070845681df 0x119402684a281ef 0x5b60678358809b 0xb320c9c0cf08e1) (w 0x64c275405f80be 0x58416683810366 0x18bc10e85d28327 0x4120cfc3810022)) (q (w 0x5c402580510592 0x1b440c381b309d6 0xb341c08421083a 0x13ac26284de80a3) (w 0x31402880c701c2 0x1461c0842102c2 0xf2c26f816d0c31 0x3140b08431076e)))) (q (q (q (w 0x137a07bc0f709d6 0x3de07b80c50326 0x5b61c081b30881 0x9240ab81bd0285) (w 0x274062820701ee 0x17c1c081610812 0x6cc17e85ae81ef 0xf041e185ae82e3)) (q (w 0xe5407a829a8327 0x137a07bc05f01ee 0x10ec0c980c7028a 0x10341bd874f02ae) (w 0x3d40b483810022 0x40c0d680c500be 0x10ba0dcc05102c2 0x50c25b84df03ca))) (q (q (w 0x5841c080c701be 0xa041e2832e8383 0x12dc10082530f16 0xe0420d845d0d42) (w 0x58426f81bd01ea 0x55c0de81c1018a 0x584204809d081a 0x107415c41c180be)) (q (w 0x58408181ad0202 0xbcc4c1810505c6 0x5b402881c1078e 0x14616680f70372) (w 0xa04063835909bd 0x4410e80c502c2 0x6ac1e582f3020a 0x14431783970702))))))) (q (q (q (q (q (q (w 0x255207bc2cd00be 0x6f40a184df040e 0x3dc12a8409013a 0x31431787d102ae) (w 0x14410e82cd02c2 0x14602f83810022 0xe0417e80e10b5d 0x137c049803280bf)) (q (w 0x13ac06281610842 0x1441c081af00be 0x30a019c0f5059a 0x17e027805182aa) (w 0x3de14384050791 0x137c02580c700a1 0x22ec01484450326 0x58407a801105e6))) (q (q (w 0xcc03d82cd034a 0x137a014c3810842 0x185c06384eb00be 0xb340d281610512) (w 0xe04210803300f6 0x1442028c029020a 0xbf427584df02aa 0x4140288129079a)) (q (w 0x6940b080c50052 0xcc03d82cd0702 0x1b440cf40298842 0xcc03d82cd034a) (w 0xa601483810842 0x13c08282f308ed 0xb340d280110096 0xe04210803300f6)))) (q (q (q (w 0x31c07084eb0186 0xe040b081550052 0xa5c014c4df0842 0x103426d85988067) (w 0x6a4028c0290b2a 0x1dec2c8405f868a 0x10342cc405f80be 0x135a07ac44f018b)) (q (w 0x40e2ca804b0186 0x155411c85950d11 0x4160818029133e 0x18dc2c883ab0189) (w 0x3160148595052e 0x12ec02f81c9046d 0x414062806300ca 0x40c3e18184818b))) (q (q (w 0x6ec062852b0b2a 0x2352062c105046e 0x183a081c065024e 0x316062809b0b2a) (w 0x167c2ca84730b21 0x20fc014817f0342 0x4162b5817f024a 0x41408480f50b21)) (q (w 0xa42ca840b013a 0x416014861a81eb 0x49620682a1057d 0x34c06280930931) (w 0x14ac092806108f2 0x267c11685550602 0x1442c8800b01ea 0x8dc3dd8952818b))))) (q (q (q (q (w 0x15ac0288591018a 0x14602f800b000a 0x8640cb86f90235 0x1eec04281c510a6) (w 0x2c002856b0392 0x56c2198104810b 0x267c0ed88530432 0x3d40288085046e)) (q (w 0x135c206859900be 0x17e08184ba80a3 0xa42ca844f0b21 0xb7c1e2836e810b) (w 0xcf442482a106aa 0x17c031808501ea 0x274206859900a2 0x18dc4a440518816))) (q (q (w 0x102c1f4405f8816 0x144031805f010b 0x3d60428050818b 0x19408886d50975) (w 0x3d4205805f1292 0xd92028c051018a 0x15e431b83e90812 0x135c053803500a2)) (q (w 0x2540f640358352 0x25240e584550976 0x10d42cf40a78ba2 0x135c10085f108f2) (w 0x12ec3de845500ba 0x7c0bf81870daa 0x109c0b486370222 0x2140288035014e)))) (q (q (q (w 0x12ec27c82a4806b 0x21420581110daa 0x22da062c051014e 0x13c4088811d09f2) (w 0x34c02581110bfa 0x7c26b805908f2 0x20cc11040f582d2 0x3d411b83011182)) (q (w 0x102c02f811102fe 0x31401a84270022 0xa5c01ac1a9010a 0xa402885bb0b2a) (w 0x5f4008852a80bf 0x16425d408584d6 0x104152405980ba 0x4b409f80ed014e))) (q (q (w 0x16642c2856b006a 0x1ac18f8579081a 0x10341fe80850066 0x102c36a83e88083) (w 0x16401a805d82f6 0x21414b804108f2 0xd6014840d07fa 0x19425d805d00a1)) (q (w 0x1642020c03500c6 0x2142cc87c909b6 0x10401a805102f6 0xa4206840b067a) (w 0x106014858a806b 0x15ec2b7816b0a69 0x34422d40598082 0x34c23f405d88be)))))) (q (q (q (q (q (w 0x198a02ec05d01b2 0x165433f406b847a 0x29e0cd880a810b 0x1562038c02900e1) (w 0x95a062c4c700ae 0x70c04e40d98052 0x40e1ef809c81eb 0xfb208ec3370139)) (q (w 0xf4419e412587a2 0x4a61ee809c824f 0x100a0a1c02904ed 0xa41ff41578052) (w 0x586014840082b7 0x2720b6c029080d 0xa4209417d8606 0x65e01484188327))) (q (q (w 0x9ca0cfc0290829 0xa420b41a98052 0x6b61e8860c8357 0x110a0dcc0290e51) (w 0xf443ab41c18052 0x72e1e888b48387 0xab2058c0290161 0xf4424141cd8052)) (q (w 0x7961e8894883a7 0x23f20f6c3d112c9 0xa413d41f587a2 0x9e1e8802683fb) (w 0xfa210bc02905a9 0x6404e421987a2 0x87e014855e8033 0x272112c0290bb5)))) (q (q (q (w 0xa40ec40f381e6 0x42e085809c83b3 0x14c2116c32b0139 0xf4412540298052) (w 0xde1e88036848f 0xca017c02f0139 0x69407b409d87ee 0x9261fc803281ef)) (q (w 0xca125c3ad0209 0xeb429e42579222 0x86401942678a6a 0x9ce0dc851e84db) (w 0x41213ac03b119d 0x7b60f68277802e 0xe242fb83750af9 0x4ac333427b825a))) (q (q (w 0xc00881a510ce 0x7b400b827a8257 0x248408241ed86fe 0x165406c427b802e) (w 0xdfc0f6827a81b3 0x149406c859883db 0x134405a869681b3 0x7fc0fb809103ba)) (q (w 0x134205ac0110ae6 0x1f9405a81011166 0x1ec40080d90dfe 0x16541178233027e) (w 0xec09b86e1073a 0x7b40938159025a 0x109201dc37f0ae6 0x22c05c40b58222))))) (q (q (q (q (w 0x153c10288c88173 0x60c1f180690db6 0xd7c1e185991072 0xe74370812706ae) (w 0x14941fc839f0b36 0x5240a58233016a 0x7b42b0803b02b2 0x7bc0c940d986fe)) (q (w 0x1f942cc83e30172 0x364084811301d6 0x1b841cf859b059e 0x52c0a48235045e) (w 0x5641c4857f0076 0xee1bf856103da 0x4da05cc17506ad 0xebc03d40d986fe))) (q (q (w 0x165403d40eb8856 0x44e07581048213 0xfc40fa85f70b09 0x36409f80eb0226) (w 0x36601d812d0712 0xa6411980b504d9 0x52c1cf81ed0292 0x44e0ac837f01b2)) (q (w 0xff41f181f91191 0xec089841f075a 0xd7c11980b50432 0x49c0a480b90532) (w 0x52c1cf839d03da 0xee0ac837f01b2 0x107c1fe83e303b1 0xec14182010066)))) (q (q (q (w 0x8cc05a8219058e 0x52405c82990786 0xe7c1ce81ed024e 0xdfc06c814b045e) (w 0x17da01dc59502b2 0x2d629e853504ce 0x44400f886b112d 0x17ac1fd40b982d2)) (q (w 0x1b240c381a70156 0x9d405a839d0172 0x1f940ed86e103ba 0x5640a58147109e) (w 0x4b41bf803b0272 0x13bc25340d98712 0x6e2089c54f0a92 0xc640f784ab11ee))) (q (q (w 0x13fc0c9c19702eb 0x9d405a80d90226 0x1f940ed86e103ba 0x52c0a38595109e) (w 0xdfc01d813902b2 0xc3a06cc389025a 0x40c17f844904c2 0x2840ba886706a2)) (q (w 0x364008812b034a 0xe740968389016a 0x9d40ea81df0b2a 0x76c0a586e103ba) (w 0x5640a3884f0fca 0x28601d813906fe 0x166c2bd834d06ed 0x4b41c480a1083e)))))))) (q (q (q (q (q (q (w 0x7342be40a186fe 0x161c19085950172 0x5640a380a10a6e 0x2d601d813906fe) (w 0x2d405cc9150065 0x16541bf80a10642 0x1b2407a884a816b 0x52c098802f0fca)) (q (w 0xdfc1ce8139028e 0xc8405c40d982b2 0x2d406c859506fe 0x9cc29240b98076) (w 0xe42fb85f48227 0x96c14541318846 0x12320bac187034a 0x4040f4863b0126))) (q (q (w 0x7640ba889683b3 0x5641ce81470372 0x107c09c82670b2a 0x51a0ecc37f0076) (w 0x99c0ac839d02ea 0xdfc01d841f0272 0x18ec049849282eb 0x5d4433810103d2)) (q (w 0x4c4019811303b2 0x52c0a3812d0712 0x4e42ca815906fe 0x2e401d80b501b2) (w 0x7e40dc854e8127 0x107c1298192816b 0x4ac0a781050fca 0x81405a86110472)))) (q (q (q (w 0xe740a383890226 0x5641cf82c70296 0x36409c859506fe 0x4c401d80930402) (w 0x3641bf812d0712 0x2d601d80930402 0xc8429b891500e1 0x24c10080d9016a)) (q (w 0x24e1bf803b0272 0x14ac06c82010141 0x150c2c281b904e2 0xe7404985790b32) (w 0x4e42ca815906fe 0xf6425e403b8076 0x7cc01f803304f2 0xb442ca84251222))) (q (q (w 0xa640bd804b0dc2 0xb740a582330272 0xbbc1bc81490586 0x5641bf803b073e) (w 0x52409c812706c2 0xe7c17783790296 0xe7401d815906fe 0x15fa01dc37f02b2)) (q (w 0xe8c293409391ae 0xe240cf40a18a4a 0xf9425e842c816b 0x121205cc52d0a56) (w 0x36625f84a30192 0x364089c51d0efd 0x119406784be81b3 0x21fa06cc48501b2))))) (q (q (q (q (w 0x5b2095c78b01be 0x14b418783730822 0x1f5c1ad833106be 0xbfc0be84dd003a) (w 0x741f0830a803b 0x12fc15482b10a42 0x1dc402585f30a4a 0x5bc14d85bf05da)) (q (w 0x8643c1812b0a36 0x147425e81050ba2 0x2ba00ec52b01b2 0x12fc06c88890226) (w 0x4e4290801d0a32 0x9c449340af8172 0x4c61d980328227 0x3e607c81350235))) (q (q (w 0x14fa08dc26b0491 0xe9c2934147874e 0x53e1af81608293 0x155a024c0490aad) (w 0x4c20acc4ff0d76 0x13fc29741318b2a 0xe942be415982b2 0x75c01941618b02)) (q (w 0x5d61d5803282db 0x49a0bec4d50535 0x130a0c9c139081a 0x1742448469019e) (w 0x131c08c848a80bb 0x165404480328233 0x76636d829a8067 0x95a0efc28b0209)))) (q (q (q (w 0x16540f341e98b2a 0x7b62ca85d883cf 0xc4418980790001 0x2fc18c81970632) (w 0x1ec02b805500a6 0x12c09981870d36 0x13cc2d088e903da 0x12cc269837104de)) (q (w 0x74a000c5950b02 0x80c04740538b2a 0x1e62e6810480ab 0x42a047c0a90cb5) (w 0x24ac082410b8152 0x65e2ca83e68267 0x17220e9c0a90609 0x154423a82f50a16))) (q (q (w 0x12540a280d1019e 0x4e429f81d30b02 0x143a0f9c4d30266 0x18423a849502aa) (w 0x74c04781f30096 0x4ce2ca84d30266 0x4c3c5801310fd 0x1dfc1dd847483e7)) (q (w 0x7cc2ba8139041a 0x442a884d30026 0x4ce2ca81330a4e 0x16041c6810b0ae9) (w 0x31c29f847509a6 0x42e09c813301ba 0x149c09c81450a7d 0x4cc06384950216)))))) (q (q (q (q (q (w 0x7f2085c4d30b02 0x14fc11e84d3041a 0x8341b380110aa2 0x882099c59509a6) (w 0x87c23a41f38f1a 0x80424a81f301ba 0x16d4404810d0f16 0x9403d808d0daa)) (q (w 0x4c00281330392 0x165400885510016 0x34424a410d8b42 0x442a884d3021a) (w 0xcbc1768508821b 0x1654067829b0f16 0x43429381550026 0x1dfc269849508ea))) (q (q (w 0x6f40f341338026 0xc120e4c3f90a7e 0x103402985cd12b6 0x154410181c90326) (w 0x554099849501be 0x134c085810d0a4e 0x14c47580be80a7 0x14c2d8859509a6)) (q (w 0xd8a085c4d302aa 0x407d812712b6 0x33426988eb004a 0x7b2000c0110aa2) (w 0xbb409b82af0eda 0x33426988eb0c3e 0x2c04680110aa2 0x14c08585270002)))) (q (q (q (w 0x80404082a6804b 0x133403d886f042e 0x134c475800503da 0x442a888e9019a) (w 0x1654005808d0b42 0x14c000853f004a 0x2fa000c10b0a4e 0x16540b940058b2a)) (q (w 0x962ca81428017 0x302029c5950185 0x16540d4407b8b2a 0x2362ca81ea8103) (w 0x197a05fc5950dbd 0x165421640c18b2a 0x3362ca81b88187 0x70207dc5950e7d))) (q (q (w 0x16540e6410b8b2a 0x3fe2ca80fe821b 0x742099c5950a01 0x16541cd41438b2a) (w 0x6a62ca821482e7 0x71a014c5950051 0x165402c41b98b2a 0x1062ca804080b3)) (q (w 0x5b204ec5950139 0x16540ba416d8b2a 0x7062ca826c82eb 0xf20e3c3050209) (w 0x78c089403d8022 0x2c61fc80b08227 0x5b208ac0110229 0x111c082416d867e))))) (q (q (q (q (w 0x7360f281048393 0x16620e8c3a30961 0x14942a7853d10f6 0x4a439a41e38b36) (w 0x4e42a24129866a 0x7b6100808083d7 0x16820f5c22303d5 0x26b408241f3874e)) (q (w 0x7e6025807a83ef 0x155c0d480d10935 0x42426c81eb0022 0x2a40f582fd0646) (w 0x1d4069807a8353 0x442ab81a908f6 0x15ec26c81eb127a 0x34e1d8810480eb))) (q (q (w 0x1a0d4c2650209 0x1acc12381ff01ea 0x200408240079036 0x6c206824681eb) (w 0xc003401b8152 0x25c087801b0b86 0x1e048808c8007 0x6e2bc82070919)) (q (w 0x23612a82530cd9 0x40a087c141022d 0x52c07e81cf07de 0x3b414980f10152) (w 0x404003860a81fb 0x3c41fc81bd06ba 0x1e07684e1051e 0x112c04881190dcd)))) (q (q (q (w 0x13a4081c0110c0e 0x138407680070a3a 0x21c054814c800f 0xa3c078800701fa) (w 0x32c2b1400781da 0x24408c85e881fb 0xa4c35c86f90096 0x21c08480110522)) (q (w 0x404005414b851e 0x112c0a580c50c8a 0x4b409e84e501d6 0xa3c0438109000e) (w 0x21c41580f101da 0x1c076828f01e2 0xe8c1d680fc8017 0xafc06684e6818b))) (q (q (w 0x45c1ae84e502f6 0xa3c07883f9021e 0x2c26e800701da 0x264305400b89d2) (w 0x1c00581388133 0x2e0988108800f 0x1c419f81030a39 0x1c27084e9019b)) (q (w 0x75a07ec13901da 0x3f600380fd0152 0xa4414786cf031d 0x40e0768559000e) (w 0x1c229809d01f9 0x114c069809d8206 0xfd800e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,131951261278320),(1,129204898619527),(2,17594266632214),(3,1040425531965784198),(5,11677909095),(6,98967590600843),(8,1581239),(10,113812541128848),(11,128658297176175),(12,14832746610),(13,113254932619319),(14,113811668574262),(15,127005874454574),(16,126457662586910),(18,35737886392352),(19,8523413677836462268531),(20,7919771695),(21,2150183024130998385228195511517224),(23,8892371076209278574706),(24,480377561582359987605898240144),(25,1080990366889328698),(26,102816082419832),(27,1040432126954569774),(28,128655075237994),(29,1941675),(30,100612898152512),(31,639000),(32,7919493167),(33,842269347316768798),(34,10470162465),(35,102265050619931),(36,7084252352374509142076),(38,55011880825167410387869727),(40,932347938948333688),(41,17594266599438),(42,4243043903368260214809),(44,62266542430409315762569247),(45,936862535235518603),(46,12886081569),(47,1035930730377855096),(53,4612203968122623287322),(56,7919747131),(57,562999986166915101),(58,8892371088303906062450),(59,8597178146578054250641),(60,131957100691574),(61,17594266632206),(63,24),(64,35738154893344),(66,355801964828901393),(67,1040455772025577647),(68,1080990366889271354),(70,7121294485150973952016),(71,131953073209455),(73,131957099716698),(76,107214598717574),(78,770195809891303502),(79,837755294745616406),(80,1080992565644091446),(83,1085496714558021798),(84,1925234),(85,12886179873),(86,14027448514),(87,12215099446),(88,517972784979566639),(89,1810462),(90,130300517449788),(91,1671288),(92,12214755382),(93,8486434621845811880075),(94,4888640140242243078068625531478159),(95,544971293066723360),(96,562985691307573277),(97,68727597850734),(98,13087137899),(101,16174833742),(102,569511358592051979572292051003),(105,7919689807),(106,131956831354991),(107,927827290380312637),(108,12214255649),(109,126457662636143),(113,927820696128839695),(114,262473513392659557448776220682),(117,11677851755),(118,873792345753075846),(119,7121289989249471742120),(120,124804368777350),(121,1040445325658185842),(122,128656685842479),(123,8892384591956231446688),(124,8486344547104082747565),(125,72846488431799445993488416),(126,770195809891303542),(127,69822624243666292723646496),(130,966766),(131,842273747646120104),(132,1425454),(133,8121114734),(134,8121073767),(137,132503634370615),(138,869296994476359836),(140,13087801377),(141,7718420535),(142,129208120270962),(145,101716906614955),(146,2007155),(147,15705333875),(148,8634098644228810793074),(149,113812474175645),(153,7919747137),(155,15704998003),(156,1532018),(157,1080992565912526906),(161,211686776753045521),(162,3357573164031870754841),(163,1080966172600033338),(164,1080963973576777782),(167,1049405241550602296),(168,4362543134),(170,3691241495),(171,66528373276728),(172,105565599793213),(173,66528373276776),(174,1053969321230467279),(175,8855495627750747005067),(176,131956831281242),(177,1058442681200550027),(178,72846488431801645016768544),(179,98967590600871),(181,309520676490623888115099762719),(182,8634112134683976319031),(183,12886392889),(184,1085474175777505425),(185,68727396507751),(186,7919722599),(190,129206509420738),(196,355825057190502431),(198,279807698286494396312000520223),(199,8855473063568490938479),(201,1859771),(203,544971293066715168),(204,132505044336782),(207,68727262249020),(212,1035941176476090426),(213,68727262117948),(214,105561103163456),(216,1085481322670325920),(219,1053968769527701568),(220,702630269064978460),(223,837769589873172507),(224,12214755438),(225,6863013045421294633075),(227,131957100494966),(228,128658296455215),(229,15235113075),(230,15435980910),(232,1053928082295873564),(233,131955220693103),(236,120959299756177),(239,1053955575388225600),(241,8633941019891321356320),(242,15436013683),(243,531455546046693398),(244,126456051949678),(246,101709188136992),(247,1053928081825964123),(248,864793395250806841),(249,131949717741647),(250,113257684557902),(251,128658296504438),(252,78617229123610),(254,55313890563358362695893018),(267,571983612963129057768741756960),(268,12214788211),(269,12886417590),(271,292764765258981393),(274,292766415130451997),(275,7718420510),(276,32989308600346),(277,79168662855696),(278,1085494518621945970),(287,8892384612298606108870),(288,1085468127255675049),(293,7919722575),(300,873801692541591700),(302,544971292731113504),(303,105565330980928),(305,8634008573885799587975),(306,1035941176476033082),(307,1053955574985515066),(308,16175161551),(315,128658297176182),(316,128658296397854),(318,7121294495597542572193),(319,102258943934521),(326,52896629553241570008326176),(335,8892371099300633428145),(337,129208120115407),(338,127008761045127),(345,13960339651),(346,1080990919330046118),(347,8855477611151603654824),(351,1053956125546889354),(354,43525904708527931017920543),(356,132505043992718),(361,495439944778072078),(368,1053956125547126926),(370,508942495779250208),(373,1085496168560582832),(380,113262180548635),(384,1040432681274720431),(387,355820106770726929),(390,4612231017210392879133),(394,50033282596890),(397,72846414644858892733243558),(399,113259563843727),(400,128656685785178),(402,1040445325121503367),(403,8523413689381267292328),(409,1035941176878686272),(412,1035930181091385402),(413,126457662529626),(415,15436013623),(416,277331515939561726010775109666),(417,126456723071040),(420,100066028093531),(421,6419876808651683659807),(436,265729972281491478),(456,1085496168560328873),(457,8523229028602338467990),(464,58639802126322834567553158),(476,7158178969948368552070),(479,6862837357200896417807),(487,1085495068377850032),(490,2914878315216154837009),(496,680079280008585230),(501,98967590625448),(510,128656685858927),(527,128656685891695),(530,58639654561377445085495434),(532,292751570045681678),(535,265729972281516054),(543,100613367488544),(547,128658296397871),(552,702593979610554382),(553,1035908187906162790),(554,100617260753031),(558,265742616665235481),(560,1085494515534741673),(571,72845455409661261185933454),(591,810742502202245148),(602,127006882013353),(606,12214722614),(618,129206509478086),(624,837749804301860922),(628,80273610948698),(630,914281307998478367),(635,8597218666330316988586),(637,4612194984015260246045),(638,4058499894839288782865),(646,648584319253864473),(651,116004584243226),(668,5571272530367122497553),(678,1080990367291924544),(724,131956832059503),(725,131956831797359),(727,1085481872426139808),(728,131951865233441),(733,126457662603375),(734,131956899332294),(735,15503843470),(738,4464621008333423632416),(742,131957100691567),(743,131956831387759),(744,15436529783),(747,1085496168493482187),(752,132505983795376),(754,132506722214082),(757,562985691509030944),(760,72844680538322124993282214),(761,127007553347786),(762,113261912449102),(764,869290946961080477),(768,7986405406),(770,131955220668446),(772,7158178974346951868550),(776,1085473625686343855),(778,13960241230),(779,106115221545105),(783,1671318),(785,1810635),(787,114363102445728),(788,13893132430),(790,4464643520833666670617),(793,131957099716638),(795,1040432130981970062),(797,128656685785118),(799,1053928081825734717),(800,927847088032440384),(813,131957100232815),(817,517946946456313882),(819,1085496168627437740),(822,810742502202146832),(828,7852679198),(847,355820107844632593),(856,101167351906355),(866,12886417581),(871,132505044336838),(877,120960037953681),(883,409860003831472150),(893,7674777888649368625296),(895,1085494518957400233),(908,508950193568473105),(913,98968060395688),(934,7158129430352400441490),(936,1085495067505336465),(938,132505916686496),(943,8634098644228005576842),(946,127558852821199),(959,13020405905),(960,1053955574717079606),(963,13892698247),(965,14832648349),(967,8744810647614234648774),(972,1085463728604979342),(973,8486322025257252274310),(974,1085496716772638891),(976,4612167953620597465117),(991,4612194960923368357905),(992,1040432681274695830),(995,914291204677189674),(996,127008761307302),(1022,98967590600734),(1024,128656685785135),(1026,869298093920878737),(1030,869297544030847121),(1036,101716571013289),(1046,644064778452729887),(1049,851283146326794409),(1063,1053944579802652841),(1069,113813010899089),(1075,96768768655499),(1078,869298643206905886),(1079,562985691509096480),(1081,15771516958),(1085,4612230989720387510304),(1086,94012271190042),(1088,562982392370028573),(1089,563013731270271036),(1092,409860003831472142),(1093,1085473625216540847),(1098,128106460790951),(1106,833234654902837280),(1117,132506722099376),(1118,4685689757393031021134186086137887),(1122,3357663238224448061471),(1133,126457662529583),(1136,131955220668463),(1147,100066028085276),(1151,927784408554381371),(1160,126456051982451),(1162,12214788186),(1164,102262903144462),(1165,12214829175),(1167,927843781712404495),(1171,102266796171322),(1174,131953610121328),(1178,126456320417850),(1183,8892384612848361922736),(1185,124806851911818),(1197,131956899332303),(1200,131949382230128),(1213,1040455771018895529),(1225,4612231017210325721117),(1226,837755300987248698),(1236,1040432681274704047),(1238,128658296504431),(1242,1053968769125048378),(1243,128658296397914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577927 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x114c07e83f70271 0x33427040fd800e 0x114c04e83b101fa 0x1e07684e9000e) (w 0x27621284550026 0x3362b783a70b01 0x18b2076c3930f81 0x8f405f40fd837a)) (q (w 0x1260cb8048817f 0x422081c1f50209 0xa4084410f9352 0x45e47081048053) (w 0xdb2098c6010209 0x179431181af0be6 0x4f617987550b5e 0xb4409e82f30c29))) (q (q (w 0x52e14c80b6827b 0x4520a6c9930371 0x127a08ac77f0346 0x10c40680c91066) (w 0x20140ed807f022a 0x10e3bf8617018e 0x4c00388190439 0x76c0218009001e)) (q (w 0x440638617100a 0x131c067846a800f 0x8a4051846e8087 0x119c11c817f025a) (w 0x674144811f049a 0x77412c408d811a 0xa1c142819d0cda 0x31c2fc80cf011a)))) (q (q (q (w 0x1c022807f0086 0x67401887fc811b 0xc62fc8287050a 0x41430285e10ea9) (w 0xc4436819d0c02 0x114021812b011a 0x4406c80c7000e 0x4c04c400780fe)) (q (w 0xc6008877f0012 0x131c14d80b30db5 0x23dc0038028811b 0x1fc04680c90022) (w 0x1dc1e740298062 0xa42d881b30536 0x23406484a903b2 0xa603f80c70062))) (q (q (w 0x11403f80430f15 0x143426b40318052 0x1dc1fa811680ef 0x10c09580310eaa) (w 0x1c0848029008a 0x4406c80c700fe 0x12e40dc84b2800f 0xc649a81048053)) (q (w 0x172021c33f0209 0x612022c0ab0efe 0x42a03bc1830246 0x184084408d874e) (w 0x11608c80448133 0x112055c1a70211 0x2c42494007800e 0x66c0844045890e))))) (q (q (q (q (w 0x2ce09a81088163 0x1362064c3bf00a5 0x412067c63b0186 0x16432040d98f02) (w 0xada02cc4230212 0x66c07c4027804e 0x4561ea846681f3 0x264c33180af0945)) (q (w 0x24c0824117847a 0x149c1d285228233 0x48e09d8104823f 0x12ca096c23b01fd) (w 0x2440fe413583a2 0x1de03b87c0832f 0x1da0c0c1810211 0x38a03bc11101da))) (q (q (w 0xba0cdc04b0f32 0x150a0cec23d03da 0x66c1f041a38216 0x8f41a58111042e) (w 0xfc40d682190b4e 0x1ac2d3419b85a2 0x1c20d7c5550a56 0x66e00381a30336)) (q (w 0x884233853901d9 0x213c29785330efe 0x6cc06084a48367 0x306297802f0402) (w 0x121c13f821f08cd 0x4243d084a50efe 0x14f449385450182 0x66c05485330a5e)))) (q (q (q (w 0xbc45280748183 0x23da017c169003e 0xe405782ab00e6 0x2a4168802f1236) (w 0x66c08980c10696 0x123a017c007020a 0x674039c54b01a2 0x161408589150b0e)) (q (w 0x1d6017854b0a6e 0x1a7c060c77f08dd 0x42402b812f08a2 0x152c29b855b00ea) (w 0x42c054857f00e6 0xbe082802f0b0a 0x72c0ea86ff0e45 0x58c4d4817f013a))) (q (q (w 0x15e08880a7034e 0x15c18f4075822a 0x44404880770386 0x1d629e82d100ea) (w 0x60c433805700d1 0x69c16240578222 0x4dc00188bd00ae 0xeb4168803700ea)) (q (w 0xde01783b50212 0x14cc0aa877f0191 0x12944ca830c80af 0x150c28c854500ae) (w 0x6ba02bc0370a5e 0x45c29640758146 0x202053c0a3040a 0x5540f3408182b2)))))) (q (q (q (q (q (w 0x2bc068c1bd0193 0x1d421180a70102 0x146c07e84888103 0x15c03a8081014f) (w 0x1c0178423006e 0x99c45e841e806f 0x15e084801f0152 0xb4402b80a903c5)) (q (w 0xdc01783b5075a 0x84c437402f800e 0x161429b8587091e 0xbc2a58073006f) (w 0xbcc05e85be805f 0x1ce017810280af 0x1cc040c2f30545 0x15c0ae875480e7))) (q (q (w 0x1cc09b405785e6 0x147c43d857a80e7 0x2f62a485350af2 0x8f445e86630a3d) (w 0x14d417c857b00b2 0x22f408440598a92 0x15542d380fd82d6 0x16404081368207)) (q (w 0x5202cc02f00e6 0x89200ac2b305ee 0x1dfc255807f0426 0x22f4084814308da) (w 0x15242bd85790ab2 0xbc29a82f9017a 0x18c1708636805f 0x18e131808701e2)))) (q (q (q (w 0x250c362812903f5 0x12d403681b500ce 0x1d5449f805b0ebe 0x2a417985bf00ae) (w 0x18c11680f30542 0xbc05482a101e6 0x21c00a405780b2 0xbc02b8295051e)) (q (w 0x1b3c16180fa80af 0x150c0f882f30536 0x7e42df40598a5e 0xa8402c805b8146) (w 0x18a202bc057005e 0xbc02b8533105a 0x8f405a8164805f 0x3cc031405787c6))) (q (q (w 0xdc2a540598542 0x14fa017c007005e 0xde29a8543011a 0x8642cf83a700e1) (w 0x147c035857a80c7 0x1ce017803680cf 0x12da03fc0e31111 0x1fc3bf856b025a)) (q (w 0x41203fc56b0b3e 0x1fc1f880fd03e6 0x7d407e857a80ff 0x1ce017807300fe) (w 0x28c293806b0b41 0x2340178073006e 0xbc039803700c6 0x1cc01b80a300ce))))) (q (q (q (q (w 0x42c2c24037805e 0xde0178037019a 0x18409383850c6d 0x92013c85b004e) (w 0x9c233819504fe 0x14fc0d183a90212 0x1612031c037005e 0x18c01b83f100b6)) (q (w 0x1ae07e85a080cf 0x1aa033c0670209 0x1354093406b92c2 0xfc4150895b016e) (w 0x94109849a80e7 0x9c081847b032a 0x3f403383a90212 0xdc039806300d6))) (q (q (w 0x1efc2c34067805e 0xea4084802708de 0x1cc0338581020a 0x9e01b802f00c6) (w 0xbc031c05b0a7d 0x6540124067806e 0x1fe0b780c880d7 0x5f203ac0750a85)) (q (w 0x1842df40818542 0x424035846700c3 0x1d428c81f10b8a 0x19e01b802700ce) (w 0x1d603a82050171 0x86403a80d10171 0x1602033c02700ce 0x184237406b80d6)))) (q (q (q (w 0x8142e2810900d6 0x19c2c285810a42 0x1c0178037004e 0x29c01e8070804f) (w 0x15540d685510a5e 0x1682013c02f004e 0x24b44628109117a 0x14fc2c081d3020a)) (q (w 0xde013802f0aea 0x1401ec77f008d 0x186299830708ce 0x1f04076884f0441) (w 0xc2c01e851680cf 0x624173829d08ce 0x19c084891f05a6 0x14f415580610122))) (q (q (w 0xbc0e980370a66 0x1da01ec0270152 0x1b9c084804b0122 0xf601e88c51112) (w 0x156429a88ff01fd 0x13a201ec037007a 0x25404b8587051a 0x2a429b811100ce)) (q (w 0x1840c6810880c3 0xf42b785370afe 0x2a401781d3006e 0x51424c403d804e) (w 0x13ec29640618a56 0x1841fa80af0946 0x41401c8915124e 0xdc05481d3007a))))))) (q (q (q (q (q (q (w 0x2a201bc027005e 0x9fc172403d804e 0x16c05480590212 0xdc013802f00c6) (w 0x2b43e385f280c3 0x15fc02c8109025e 0xa842de8331023a 0x108c030855b0a6e)) (q (w 0x16601b8027005e 0x16401380a90231 0x249a02cc02f00c2 0x16401b891500b6) (w 0x164017812280b3 0xf601b805b007a 0x4ca030c11d12b5 0x16401e80610126))) (q (q (w 0x9e013802f006e 0x14bc2a588c5003d 0x15442a483a704be 0x152a017c02f004e) (w 0xbc013852f00b6 0x52428f4027800e 0xde01381cc805f 0x187a019c1e50065)) (q (w 0x12c0488199055e 0x15142c389190dce 0x9c0f2810501b6 0xf601381e503ee) (w 0x9c01e85cf006d 0x220404886b0807b 0xc5202cc4b7085e 0x67c07283d3005a)))) (q (q (q (w 0x11e40c8802b0452 0x6c41e580dd0712 0x161405185eb030e 0x804104820f00b2) (w 0x8f42b5858906e2 0x126402a852b05e6 0x16ec2a1803d10de 0xdc01385910766)) (q (w 0xb60a788ba8057 0xf8c13f8025030e 0xdc01381e504ca 0xf5a012c03d0056) (w 0x54c1a080e701d2 0x17ac0cf81ab057a 0xf8c1b883b703ca 0x9c01e8025047a))) (q (q (w 0x2fc01582110416 0x9601e802b004a 0x7942c881750b31 0x412015c025004e) (w 0x15a02ac1e5136a 0x15401b801705e6 0xf401380250056 0x16440b9859e804b)) (q (w 0xe94248402b83ca 0xc0af818f0002 0xac1028213023e 0x2fc2e685ab0b52) (w 0x940158033006e 0x6da000c027007a 0x9c2a6833304d2 0xc2000c001006e))))) (q (q (q (q (w 0x4342be4003804e 0xae00080a8804b 0x10fc019c5d10209 0x164a001c003004e) (w 0xe0138003021a 0xde11e81970dcd 0x150c2c280a30006 0x9201ec0270066)) (q (w 0x15f2012c0310146 0xc408283f3006e 0x9c001803d004a 0x662001c0270066) (w 0x26d2012c2f30bae 0xc600180270056 0x26b201ec0a9002d 0x9c00080030152))) (q (q (w 0x4013803c80ab 0x20b401240018006 0xc4000802b136e 0x47a000c0270006) (w 0x28c01b403d90f6 0x40b080d5007a 0x1540188003004e 0xac0db80708003)) (q (w 0x9c00083430a5e 0x6fc0424001800e 0xf2a001c4650a3e 0xce408240278076) (w 0xc600881c08057 0x15ac38c81d908f1 0x17d449689150556 0x414089803907ea)))) (q (q (q (w 0xc405480110032 0x128c3d0852c8033 0x148428f80af0a4a 0x4401880a90032) (w 0xc600880b88033 0x642df81bf03f1 0x4ac1a440378022 0x4141fa89150ad6)) (q (w 0x6600c80370022 0x1d5201bc1470a69 0x20201cc78b01be 0x4241d4865b0ac6) (w 0x4425e403d8032 0x6f4316804480ab 0x424211853d0b32 0x54040404581d6))) (q (q (w 0x6401e8055008a 0x17cc0f784ec807b 0x14f42bf82f30256 0x3ac01e808f002a) (w 0x5601e80a90032 0x7425189930a59 0x4428c852b0a42 0xf6093895a803b)) (q (w 0xf44ad82950101 0xbcc040893e807b 0xda202ac55b008b 0x15402bc0a302aa) (w 0x5401e81a5003a 0x742998044803b 0x7600a803d034a 0x16f201ec0a90141)))))) (q (q (q (q (q (w 0xfa022c295051e 0x474095813508ba 0x4401e82d112b6 0xf600c801d008a) (w 0x6401e80a90275 0x1e3c367403d803a 0x22ec18d83cb06a6 0xf40d280a905e6)) (q (w 0x6a00ac015003a 0x5540f3822b010a 0x10ba00dc1bd0efe 0x11400d802902aa) (w 0xbc06684230146 0xdc00c80150022 0x30200dc0150032 0x10bc02984ad009e))) (q (q (w 0x15c2ad856f02aa 0x27a00ec0150062 0x14cc28c81550072 0x6e008801b003a) (w 0xc8413380570f01 0x4400a801b0152 0x7a200ac0070032 0x244403840198022)) (q (w 0x5400c401b8022 0x7600a80428033 0x22400880150055 0x47c0824029802a) (w 0x54008891102aa 0x11c2ad812a8057 0xac1b4802f8146 0xa2015c0a90052)))) (q (q (q (w 0x5401585a90036 0x1e7427b401b8152 0xbcc00881a51176 0x6c29d800b0053) (w 0x2e00a80111222 0x90c45d887d09ed 0xecc084852d034a 0x4ac29184a3020a)) (q (w 0x444888155005e 0xb44065800b002a 0x1844084401b8036 0xbc00d80048057) (w 0x6a2002c0a90016 0x1400a80111222 0x148c069851e8017 0x64373833a8037))) (q (q (w 0x2c00d801502aa 0x1400a80111222 0x13da002c0070152 0xc6c45d847702f6) (w 0x1400a8011034a 0x44019400b85e6 0x6600280150b9a 0x2bc19f812b04ed)) (q (w 0x6e0088005002a 0x10a017c1710031 0x1400c813d002e 0x440178003002a) (w 0xbe0038019027a 0x111c00e804d0a31 0x1400a800b0212 0x38400d80190022))))) (q (q (q (q (w 0x74001400b805e 0x31c070800b002e 0x1400a8011005e 0x4c0b6851c8007) (w 0x140018009001e 0x4c4001c011002a 0x12744c984ca800b 0xc13c81048013)) (q (w 0x133c1d280428017 0x2a007c00309a6 0xa4084400b867e 0x130419f80710766) (w 0xc0108003099e 0x2e007800b067e 0x46c0a6812b0c09 0x134c26084d90996))) (q (q (w 0x3e001887309ae 0x422009c1410211 0x5fc084401580ca 0x6e0d081088033) (w 0x42200ec1a50211 0x4fc0844021830a 0xbe08881088053 0x422018c17b0211)) (q (w 0x5dc084403782f2 0xf60b486fa8073 0x42201fc79b0211 0x18dc08440438e9a) (w 0x1364458108808f 0x422027c2b70211 0xe8408440538482 0x15e18d810880ab)))) (q (q (q (w 0x42202cc2a50211 0x13dc084405b813a 0x18e230810880c3 0x422032c3250211) (w 0x17c408440678602 0x1c60b4832680d7 0x42203ac27d0211 0x17c08440778176)) (q (w 0xd601a810880bf 0x422028c0510211 0x3e408440858772 0x22607b8108810f) (w 0x14001800f0c65 0xa241008156801f 0x20426483b5003a 0xc00780050846))) (q (q (w 0x20406f80088103 0x130426c86790016 0xa6a004c00309ae 0x15c44a86cf0586) (w 0xbcc00e83cb079a 0x44268863b075e 0x1600780050006 0xc002800910e5)) (q (w 0xc25f8003098e 0x3142b040038022 0xbf405585ae800b 0x130443784d88013) (w 0xc00084c302a2 0x244403c4001800e 0x2e0e280008007 0x2007c24f0001)))))))) (q (q (q (q (q (q (w 0x4c0004057881a 0x20611880008027 0x2046c2350001 0x8dc000408f814a) (w 0x24e09c80008123 0x204ac22f0001 0xa400040978166 0x27612880008053)) (q (w 0x204fc1070001 0x15400040a18326 0x1ae035800080ab 0x203ac0750001) (w 0x17c000407780ee 0xd601a800080bf 0x2028c0510001 0x21c0004085810a))) (q (q (w 0x2260448000810f 0x1e1a000c6090001 0x7340494015802a 0x21c03086668147) (w 0x174402b807880c3 0x9401c8026810f 0x9dc02b808705e6 0x182013c0570ba2)) (q (w 0x9742ab40a5803a 0x55421440a78186 0x2e40538279036e 0x61c13b80250096) (w 0x17c04380a500c2 0x24c2e88057004e 0xafc0118020804f 0x1e2011c077007e)))) (q (q (q (w 0x15c06385d10112 0xe4164403f804e 0x31c00182f30b5e 0x172001c02700ae) (w 0xfc00180230132 0xe0498057004e 0x26063800900b9 0x15c00180170065)) (q (w 0x15c2e680a28007 0x16c01880248047 0xc00a80290002 0xdc18481fe8003) (w 0xf34058809f004a 0x8fc000805306da 0x15c01182f30006 0x400b81cc8003))) (q (q (w 0x256c000c09300ae 0x3c0b34003824e 0x15c0014015813a 0xe10c8057038e) (w 0xcb41e540178126 0x5c044801d0076 0xc417040238026 0x49c00982a10f92)) (q (w 0xe42012c0010026 0xff4082401b8036 0x86c09281e0804f 0x6c1f580950116) (w 0x49c02c8085012e 0x4c0118001002e 0x35c1d681c08063 0xc40ef80490c7e))))) (q (q (q (q (w 0x8640098023004a 0x9410c80d9004e 0x92c06b40238026 0x212012c0490c7e) (w 0x6c1f5800b00b2 0x25c00b80010046 0x2e0038013024e 0x49c00dc29f05d5)) (q (w 0x1d404440238002 0x3403480208063 0x27400a800f0efe 0x3402480d8801b) (w 0x49c00080590472 0xc410c8023004e 0x220a006c00100c6 0x136433c849d0632))) (q (q (w 0x242007c4c30996 0x15c0058017001a 0xc402680ee801b 0x400b8063003a) (w 0x2005c0570016 0x1fc05740158036 0x33c26b401b8432 0x2c00a81bb0036)) (q (w 0x5c02b8127001a 0x36401280268037 0x86400a801b03be 0x15c006800b024e) (w 0x914007400b802e 0x3626184d9093a 0x2e04980070015 0x20c185400f811a)))) (q (q (q (w 0x19e4016401580fa 0x864015820100f6 0x5c03d800c802f 0x60402a804b0102) (w 0x14400080650136 0xa7c005800f0006 0x15c09380010006 0x2240378750801b)) (q (w 0x5c01281de802f 0x60400c801506a6 0x3640008043011e 0x6040218035063e) (w 0xc10c800f0016 0x9a005c00d00ae 0x86406c81df04ba 0x340058187003a))) (q (q (w 0x24c003800300ae 0xad44bd810e8007 0xc050802f009e 0x27c02d40078002) (w 0x25c01481270dfe 0xc003802f0026 0xf0c07d400b8002 0x8040508357078a)) (q (w 0x1ac01a80670012 0x4400580470032 0xc003802f003e 0x722000c0930002) (w 0xe488800100ae 0x15c1fc80f50001 0x1d940908070800f 0x402b81270f92)))))) (q (q (q (q (w 0xe05c8003000e 0x77a003c0410001 0xc02b8011035a 0xd7408084fc8007) (w 0x11e40c58189053a 0xaac3d084b70efe 0xfc42d385990b0a 0x15c0938003000e)) (q (w 0x42a001c001076a 0x15e400080571002 0x236c0e640038006 0x89a001c0010006) (w 0x400184c9076a 0xc03981048007 0x1b401e4007839a 0xbcc2df893f0c4e))) (q (q (w 0x15c09382a10f92 0x73400180070002 0xf8c1af815a800f 0x111c2cc859b0eca) (w 0x108c0018057024e 0x24c0008007075e 0x24a001c0450003 0x92c2b0400787ee)) (q (w 0x26000855900ae 0x52c00483f10125 0x406582d10002 0x15c00280008013) (w 0x15740038104800b 0x2400280010006 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h79 h95 h107 h108 h109 h112 h114 h119 h123 h126 h128 h136
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u106 := (R u112 (R u108 (R u107 Z2250 107) 108) 112)
  have u100 := (R u112 (R u108 (R u107 Z2254 107) 108) 112)
  have u124 := (R u112 (R u108 (R u107 Z2255 107) 108) 112)
  have u76 := (R u112 (R u108 (R u107 Z2256 107) 108) 112)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u61 := (R u125 Z3124 125)
  have good : Claims4 f s2577927 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1394,(R Z3093 u188 188),(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z447 65),(R Z1653 u95 95),(R Z3921 u76 76),(R u65 Z447 65)⟩,⟨Z917,Z2070,Z4017,Z917⟩,⟨(R (R Z1179 u95 95) u119 119),(R u125 Z2743 125),(R Z4129 u109 109),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1446 u76 76) u124 124),(R u63 Z3236 63),(R u65 Z128 65)⟩,⟨Z628,(R u107 Z1789 107),Z3943,Z628⟩,⟨(R u82 Z1000 82),(R u63 Z2396 63),(R Z4040 u109 109),(R u82 Z1000 82)⟩,⟨Z1215,(R (R Z2805 u114 114) u126 126),(R Z4164 u126 126),Z1215⟩⟩,⟨⟨Z244,Z1509,Z3491,Z244⟩,⟨(R Z748 u143 143),(R u98 Z1936 98),(R Z3965 u79 79),(R Z748 u143 143)⟩,⟨Z1064,(R u34 (R u18 Z2560 18) 34),Z4062,Z1064⟩,⟨Z1264,Z2897,Z1264,Z1264⟩⟩,⟨⟨Z336,(R u63 Z1563 63),Z3899,Z336⟩,⟨(R u112 Z823 112),(R (R Z2010 u111 111) u119 119),Z3986,(R u112 Z823 112)⟩,⟨(R u82 Z1119 82),Z2652,Z4094,(R u82 Z1119 82)⟩,⟨Z1337,Z2965,Z1337,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1406,(R u127 (R u125 Z3161 125) 127),(R u65 Z27 65)⟩,⟨Z459,(R (R Z1657 u95 95) u128 128),(R Z3925 u76 76),Z459⟩,⟨Z950,(R u108 (R u107 Z2205 107) 108),Z4022,Z950⟩,⟨Z1189,Z2753,(R Z4149 u124 124),Z1189⟩⟩,⟨⟨Z194,(R (R Z1471 u61 61) u157 157),(R u63 Z3244 63),Z194⟩,⟨(R (R Z666 u79 79) u109 109),Z1852,Z3948,(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z1011 82),(R u112 (R u108 Z2474 108) 112),Z4047,(R u82 Z1011 82)⟩,⟨Z1222,(R u63 Z2815 63),Z1222,Z1222⟩⟩,⟨⟨(R Z299 u66 66),Z1527,Z3613,(R Z299 u66 66)⟩,⟨Z778,(R u98 Z1944 98),(R Z3969 u79 79),Z778⟩,⟨Z1072,(R Z2616 u179 179),Z4067,Z1072⟩,⟨Z1273,(R (R Z2907 u119 119) u128 128),Z1273,Z1273⟩⟩,⟨⟨(R Z348 u79 79),(R u63 Z1571 63),Z3903,(R Z348 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2027,(R Z3998 u109 109),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1129,Z2665,(R Z4099 u124 124),Z1129⟩,⟨(R Z1366 u155 155),Z2977,(R Z1366 u155 155),(R Z1366 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1412,Z3194,(R u65 Z31 65)⟩,⟨Z512,(R u98 (R u65 Z1692 65) 98),(R Z3934 u76 76),Z512⟩,⟨Z961,(R (R Z2299 u61 61) u173 173),Z4030,Z961⟩,⟨Z1196,Z2768,(R Z4156 u124 124),Z1196⟩⟩,⟨⟨(R u65 Z225 65),(R u125 Z1483 125),(R u63 Z3265 63),(R u65 Z225 65)⟩,⟨(R Z694 u142 142),Z1882,Z3956,(R Z694 u142 142)⟩,⟨Z1044,Z2488,Z4051,Z1044⟩,⟨Z1227,(R u63 Z2823 63),Z1227,Z1227⟩⟩,⟨⟨Z310,Z1534,Z3670,Z310⟩,⟨Z783,Z1958,(R Z3976 u79 79),Z783⟩,⟨(R u18 Z1077 18),Z2624,Z4075,(R u18 Z1077 18)⟩,⟨Z1285,Z2912,Z1285,Z1285⟩⟩,⟨⟨Z400,(R Z1628 u160 160),Z3912,Z400⟩,⟨(R u82 (R u65 Z866 65) 82),Z2041,Z4008,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1154 u151 151),Z2700,Z4108,(R Z1154 u151 151)⟩,⟨Z1375,(R u63 Z3019 63),Z1375,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1442 u124 124),(R (R Z3201 u61 61) u190 190),(R u65 Z117 65)⟩,⟨(R (R Z559 u76 76) u79 79),(R u98 Z1731 98),(R (R Z3938 u76 76) u124 124),(R (R Z559 u76 76) u79 79)⟩,⟨Z966,Z2339,Z4034,Z966⟩,⟨Z1211,Z2795,(R Z4160 u124 124),Z1211⟩⟩,⟨⟨(R u65 Z233 65),Z1500,(R u63 Z3271 63),(R u65 Z233 65)⟩,⟨Z722,(R u34 Z1910 34),(R Z3960 u126 126),Z722⟩,⟨Z1053,(R Z2537 u114 114),Z4057,Z1053⟩,⟨Z1234,(R Z2880 u184 184),Z1234,Z1234⟩⟩,⟨⟨Z329,(R Z1551 u126 126),Z3854,Z329⟩,⟨Z794,Z1991,(R (R Z3980 u79 79) u126 126),Z794⟩,⟨(R u82 Z1109 82),(R Z2644 u123 123),Z4080,(R u82 Z1109 82)⟩,⟨(R u82 Z1322 82),(R u125 Z2955 125),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1643,(R Z3916 u124 124),(R u1 Z421 1)⟩,⟨(R u82 Z906 82),(R u112 Z2051 112),Z4012,(R u82 Z906 82)⟩,⟨Z1161,(R (R Z2726 u61 61) u181 181),(R Z4112 u124 124),Z1161⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3031 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1400,(R (R Z3094 u44 44) u188 188),(R u65 Z24 65)⟩,⟨(R u65 Z450 65),(R (R Z1654 u95 95) u128 128),(R Z3922 u76 76),(R u65 Z450 65)⟩,⟨Z935,(R u107 Z2106 107),Z4018,Z935⟩,⟨(R (R Z1180 u95 95) u119 119),(R u125 Z2744 125),(R Z4130 u109 109),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z130 65),Z1447,(R u63 Z3241 63),(R u65 Z130 65)⟩,⟨Z634,(R u107 Z1790 107),Z3944,Z634⟩,⟨(R u82 Z1007 82),(R u63 Z2398 63),Z4044,(R u82 Z1007 82)⟩,⟨Z1216,(R u63 Z2808 63),(R Z4165 u124 124),Z1216⟩⟩,⟨⟨Z275,Z1510,Z3495,Z275⟩,⟨(R Z749 u143 143),(R u98 Z1937 98),(R Z3966 u79 79),(R Z749 u143 143)⟩,⟨Z1065,(R u34 (R u18 Z2561 18) 34),(R Z4063 u124 124),Z1065⟩,⟨Z1265,Z2898,Z1265,Z1265⟩⟩,⟨⟨Z342,(R u63 Z1566 63),Z3900,Z342⟩,⟨(R (R Z824 u76 76) u79 79),Z2011,Z3988,(R (R Z824 u76 76) u79 79)⟩,⟨(R u82 Z1120 82),Z2653,Z4096,(R u82 Z1120 82)⟩,⟨Z1341,Z2966,Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1407,(R u127 (R u125 Z3163 125) 127),(R u65 Z28 65)⟩,⟨Z491,(R u34 (R u1 Z1666 1) 34),(R Z3927 u76 76),Z491⟩,⟨Z951,(R (R (R u107 Z2222 107) u111 111) u123 123),(R Z4024 u109 109),Z951⟩,⟨Z1190,Z2755,Z4153,Z1190⟩⟩,⟨⟨(R u1 Z211 1),Z1478,(R u63 Z3245 63),(R u1 Z211 1)⟩,⟨(R (R Z667 u79 79) u109 109),Z1866,Z3949,(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 Z1012 82),(R u112 Z2476 112),(R Z4048 u124 124),(R u82 Z1012 82)⟩,⟨Z1223,(R u63 Z2817 63),Z1223,Z1223⟩⟩,⟨⟨Z300,Z1528,Z3635,Z300⟩,⟨Z779,(R u98 Z1948 98),(R (R Z3971 u79 79) u109 109),Z779⟩,⟨Z1074,(R Z2619 u179 179),(R Z4069 u109 109),Z1074⟩,⟨Z1274,(R (R Z2909 u119 119) u128 128),Z1274,Z1274⟩⟩,⟨⟨Z353,(R u63 Z1572 63),Z3905,Z353⟩,⟨(R u82 (R u65 Z859 65) 82),Z2030,Z4005,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1139,Z2680,(R Z4100 u124 124),Z1139⟩,⟨(R Z1367 u155 155),Z2978,(R Z1367 u155 155),(R Z1367 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1413,(R (R Z3198 u61 61) u190 190),(R u65 Z32 65)⟩,⟨Z518,(R u98 (R u65 Z1694 65) 98),(R Z3935 u76 76),Z518⟩,⟨Z962,(R (R Z2300 u61 61) u173 173),Z4031,Z962⟩,⟨Z1201,Z2776,(R Z4157 u126 126),Z1201⟩⟩,⟨⟨(R u65 Z226 65),(R u125 Z1491 125),(R u63 Z3266 63),(R u65 Z226 65)⟩,⟨Z718,Z1894,Z3957,Z718⟩,⟨Z1046,Z2499,Z4052,Z1046⟩,⟨Z1228,(R u63 Z2824 63),Z1228,Z1228⟩⟩,⟨⟨Z314,Z1538,Z3756,Z314⟩,⟨Z785,(R Z1982 u167 167),(R Z3977 u79 79),Z785⟩,⟨(R u18 Z1089 18),Z2630,Z4076,(R u18 Z1089 18)⟩,⟨Z1286,Z2922,Z1286,Z1286⟩⟩,⟨⟨Z401,(R Z1629 u160 160),Z3913,Z401⟩,⟨(R u18 (R Z900 u2 2) 18),(R u112 Z2045 112),Z4009,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1155 u151 151),(R (R Z2721 u61 61) u181 181),Z4109,(R Z1155 u151 151)⟩,⟨Z1381,(R u63 Z3023 63),Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1443 u76 76) u124 124),(R u63 Z3233 63),(R u65 Z125 65)⟩,⟨Z618,(R (R (R (R u98 (R Z1745 u66 66) 98) u100 100) u106 106) u114 114),(R (R Z3939 u76 76) u126 126),Z618⟩,⟨Z967,Z2348,Z4035,Z967⟩,⟨Z1212,(R (R Z2800 u114 114) u126 126),(R Z4161 u126 126),Z1212⟩⟩,⟨⟨(R u65 Z237 65),Z1503,(R u63 Z3273 63),(R u65 Z237 65)⟩,⟨Z723,(R u34 Z1911 34),(R Z3962 u79 79),Z723⟩,⟨Z1057,(R Z2538 u114 114),Z4059,Z1057⟩,⟨Z1235,(R Z2881 u184 184),Z1235,Z1235⟩⟩,⟨⟨Z330,(R u63 Z1557 63),(R Z3895 u76 76),Z330⟩,⟨Z817,(R (R Z2005 u111 111) u119 119),Z3982,Z817⟩,⟨(R u82 Z1113 82),(R (R Z2645 u119 119) u123 123),(R Z4084 u109 109),(R u82 Z1113 82)⟩,⟨(R u82 Z1325 82),(R u125 Z2956 125),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z437 65),Z1644,(R Z3917 u126 126),(R u65 Z437 65)⟩,⟨(R u82 Z907 82),(R u112 Z2052 112),(R Z4013 u124 124),(R u82 Z907 82)⟩,⟨Z1167,(R u125 Z2731 125),(R Z4113 u126 126),Z1167⟩,⟨(R Z1391 u123 123),(R u63 Z3036 63),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1401,(R (R Z3096 u44 44) u188 188),(R u65 Z25 65)⟩,⟨(R u65 Z452 65),(R (R Z1655 u95 95) u128 128),(R Z3923 u76 76),(R u65 Z452 65)⟩,⟨Z948,(R (R Z2115 u106 106) u109 109),Z4019,Z948⟩,⟨(R (R Z1181 u95 95) u119 119),Z2745,(R (R Z4131 u109 109) u124 124),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z139,(R (R Z1469 u61 61) u157 157),(R u63 Z3242 63),Z139⟩,⟨Z650,(R u107 Z1792 107),Z3945,Z650⟩,⟨(R u82 Z1009 82),(R u63 Z2402 63),Z4045,(R u82 Z1009 82)⟩,⟨Z1217,(R u63 Z2811 63),(R Z4166 u126 126),Z1217⟩⟩,⟨⟨(R Z295 u66 66),Z1516,Z3496,(R Z295 u66 66)⟩,⟨(R Z750 u143 143),(R u98 Z1942 98),(R Z3967 u79 79),(R Z750 u143 143)⟩,⟨Z1069,Z2594,(R Z4064 u126 126),Z1069⟩,⟨Z1267,Z2904,Z1267,Z1267⟩⟩,⟨⟨Z345,(R u63 Z1568 63),Z3901,Z345⟩,⟨(R u18 (R u1 Z836 1) 18),Z2018,Z3992,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1121 82),Z2654,Z4097,(R u82 Z1121 82)⟩,⟨Z1349,Z2971,Z1349,Z1349⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1410,(R u127 (R u125 Z3165 125) 127),(R u65 Z29 65)⟩,⟨(R (R (R Z507 u66 66) u76 76) u106 106),(R u34 (R u1 Z1669 1) 34),(R Z3928 u76 76),(R (R (R Z507 u66 66) u76 76) u106 106)⟩,⟨Z952,Z2281,Z4028,Z952⟩,⟨Z1191,Z2762,Z4154,Z1191⟩⟩,⟨⟨(R u1 Z213 1),(R u125 Z1480 125),(R u63 Z3246 63),(R u1 Z213 1)⟩,⟨(R (R Z668 u79 79) u109 109),Z1875,(R Z3951 u109 109),(R (R Z668 u79 79) u109 109)⟩,⟨Z1023,(R u112 (R u108 Z2479 108) 112),(R Z4049 u126 126),Z1023⟩,⟨Z1225,(R u63 Z2820 63),Z1225,Z1225⟩⟩,⟨⟨Z308,Z1529,Z3639,Z308⟩,⟨Z780,(R u98 Z1949 98),(R Z3973 u79 79),Z780⟩,⟨Z1075,(R Z2620 u179 179),Z4073,Z1075⟩,⟨Z1277,(R (R Z2910 u119 119) u128 128),Z1277,Z1277⟩⟩,⟨⟨Z387,(R u63 Z1573 63),Z3906,Z387⟩,⟨(R u82 (R u65 Z862 65) 82),(R u112 Z2039 112),Z4006,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1151 u151 151),(R (R (R Z2697 u100 100) u114 114) u124 124),(R Z4102 u126 126),(R Z1151 u151 151)⟩,⟨Z1369,(R (R (R (R Z3012 u106 106) u114 114) u124 124) u126 126),Z1369,Z1369⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1421,(R (R Z3199 u61 61) u190 190),(R (R u65 Z34 65) u66 66)⟩,⟨(R u107 Z554 107),(R u98 (R u65 Z1695 65) 98),(R Z3936 u76 76),(R u107 Z554 107)⟩,⟨Z963,(R (R Z2302 u61 61) u173 173),(R Z4032 u124 124),Z963⟩,⟨Z1202,Z2782,Z4158,Z1202⟩⟩,⟨⟨(R u65 Z231 65),(R u125 Z1493 125),(R u63 Z3268 63),(R u65 Z231 65)⟩,⟨Z720,(R Z1903 u109 109),Z3958,Z720⟩,⟨Z1051,Z2512,Z4053,Z1051⟩,⟨Z1229,(R u63 Z2826 63),Z1229,Z1229⟩⟩,⟨⟨Z317,Z1540,Z3774,Z317⟩,⟨Z788,(R Z1983 u167 167),(R Z3978 u79 79),Z788⟩,⟨(R u82 Z1103 82),(R (R Z2641 u119 119) u123 123),(R Z4077 u124 124),(R u82 Z1103 82)⟩,⟨(R u82 Z1316 82),(R (R Z2933 u61 61) u185 185),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z403,(R Z1630 u160 160),Z3914,Z403⟩,⟨(R u82 Z902 82),(R u112 Z2046 112),Z4010,(R u82 Z902 82)⟩,⟨Z1156,(R (R Z2722 u61 61) u181 181),Z4110,Z1156⟩,⟨(R Z1388 u95 95),(R u63 Z3025 63),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1444 u76 76) u124 124),(R u63 Z3234 63),(R u65 Z126 65)⟩,⟨Z621,Z1746,(R Z3940 u79 79),Z621⟩,⟨(R u82 Z997 82),(R u112 Z2370 112),Z4037,(R u82 Z997 82)⟩,⟨Z1213,(R (R Z2801 u114 114) u126 126),Z4162,Z1213⟩⟩,⟨⟨(R u65 Z238 65),Z1504,Z3327,(R u65 Z238 65)⟩,⟨(R Z746 u143 143),(R u34 Z1922 34),(R Z3963 u79 79),(R Z746 u143 143)⟩,⟨Z1058,(R Z2539 u114 114),Z4060,Z1058⟩,⟨Z1248,(R Z2883 u184 184),Z1248,Z1248⟩⟩,⟨⟨Z332,(R u63 Z1560 63),Z3896,Z332⟩,⟨(R u112 Z818 112),(R (R Z2008 u111 111) u119 119),Z3984,(R u112 Z818 112)⟩,⟨(R u82 Z1114 82),(R (R Z2646 u119 119) u123 123),Z4092,(R u82 Z1114 82)⟩,⟨(R u82 Z1328 82),Z2958,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z443 65),Z1646,(R Z3918 u76 76),(R u65 Z443 65)⟩,⟨(R u82 Z910 82),(R u112 Z2057 112),(R Z4014 u124 124),(R u82 Z910 82)⟩,⟨(R Z1176 u95 95),(R u125 Z2734 125),(R Z4127 u109 109),(R Z1176 u95 95)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3073,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1404,(R (R Z3097 u44 44) u188 188),(R u65 Z26 65)⟩,⟨Z455,(R (R Z1656 u95 95) u128 128),(R Z3924 u76 76),Z455⟩,⟨Z949,(R u108 (R u107 Z2198 107) 108),Z4021,Z949⟩,⟨Z1182,(R Z2749 u119 119),(R (R Z4132 u109 109) u126 126),Z1182⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),(R (R Z1470 u61 61) u157 157),(R u63 Z3243 63),(R (R (R Z191 u66 66) u76 76) u100 100)⟩,⟨Z652,(R Z1795 u100 100),Z3946,Z652⟩,⟨(R u82 Z1010 82),(R u112 (R u108 Z2472 108) 112),Z4046,(R u82 Z1010 82)⟩,⟨Z1218,(R u63 Z2814 63),(R (R Z4167 u124 124) u126 126),Z1218⟩⟩,⟨⟨(R Z296 u66 66),Z1519,Z3521,(R Z296 u66 66)⟩,⟨Z777,(R u98 Z1943 98),(R Z3968 u79 79),Z777⟩,⟨Z1071,Z2596,Z4066,Z1071⟩,⟨Z1268,(R (R Z2906 u119 119) u128 128),Z1268,Z1268⟩⟩,⟨⟨(R Z347 u79 79),(R u63 Z1569 63),Z3902,(R Z347 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2021,Z3994,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1126,Z2655,Z4098,Z1126⟩,⟨(R Z1364 u155 155),Z2972,(R Z1364 u155 155),(R Z1364 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1411,(R (R u125 (R Z3175 u109 109) 125) u126 126),(R u65 Z30 65)⟩,⟨(R (R (R Z509 u66 66) u76 76) u106 106),(R u98 (R u65 Z1689 65) 98),(R (R Z3930 u76 76) u109 109),(R (R (R Z509 u66 66) u76 76) u106 106)⟩,⟨Z960,(R (R Z2297 u61 61) u173 173),Z4029,Z960⟩,⟨Z1192,Z2767,Z4155,Z1192⟩⟩,⟨⟨(R u65 Z221 65),(R u125 Z1482 125),(R (R u63 (R Z3247 u61 61) 63) u191 191),(R u65 Z221 65)⟩,⟨(R (R Z670 u79 79) u109 109),Z1881,Z3955,(R (R Z670 u79 79) u109 109)⟩,⟨Z1038,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z4050,Z1038⟩,⟨Z1226,(R u63 Z2821 63),Z1226,Z1226⟩⟩,⟨⟨Z309,Z1532,Z3641,Z309⟩,⟨Z782,(R u98 Z1950 98),(R Z3975 u79 79),Z782⟩,⟨Z1076,Z2623,Z4074,Z1076⟩,⟨Z1282,(R Z2911 u128 128),Z1282,Z1282⟩⟩,⟨⟨Z388,Z1606,(R Z3908 u109 109),Z388⟩,⟨(R u82 (R u65 Z864 65) 82),Z2040,Z4007,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1153 u151 151),(R (R (R Z2699 u100 100) u114 114) u124 124),(R Z4104 u109 109),(R Z1153 u151 151)⟩,⟨Z1370,(R (R (R (R Z3017 u106 106) u114 114) u124 124) u126 126),Z1370,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1425,(R (R Z3200 u61 61) u190 190),(R u65 Z115 65)⟩,⟨(R u107 Z558 107),(R u34 (R Z1729 u2 2) 34),(R Z3937 u76 76),(R u107 Z558 107)⟩,⟨Z964,Z2329,(R Z4033 u126 126),Z964⟩,⟨Z1210,Z2783,Z4159,Z1210⟩⟩,⟨⟨(R u65 Z232 65),(R Z1494 u95 95),(R u63 Z3269 63),(R u65 Z232 65)⟩,⟨Z721,Z1905,(R Z3959 u124 124),Z721⟩,⟨Z1052,Z2525,(R Z4055 u109 109),Z1052⟩,⟨Z1231,Z2859,Z1231,Z1231⟩⟩,⟨⟨Z320,(R Z1548 u126 126),Z3813,Z320⟩,⟨Z789,(R Z1984 u167 167),(R (R Z3979 u79 79) u124 124),Z789⟩,⟨(R u82 Z1107 82),(R (R Z2642 u119 119) u123 123),(R Z4078 u126 126),(R u82 Z1107 82)⟩,⟨(R u82 Z1319 82),(R (R Z2934 u61 61) u185 185),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z405,(R Z1631 u160 160),Z3915,Z405⟩,⟨(R u82 Z903 82),Z2047,Z4011,(R u82 Z903 82)⟩,⟨Z1158,(R (R Z2724 u61 61) u181 181),Z4111,Z1158⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3029 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1445 u76 76) u124 124),(R u63 Z3235 63),(R u65 Z127 65)⟩,⟨Z622,Z1752,Z3942,Z622⟩,⟨(R u82 Z998 82),(R (R (R Z2380 u106 106) u109 109) u126 126),Z4038,(R u82 Z998 82)⟩,⟨Z1214,(R (R Z2804 u114 114) u126 126),(R Z4163 u124 124),Z1214⟩⟩,⟨⟨(R u65 Z239 65),Z1507,Z3328,(R u65 Z239 65)⟩,⟨(R Z747 u143 143),(R u98 Z1932 98),(R Z3964 u79 79),(R Z747 u143 143)⟩,⟨Z1063,(R u34 (R u18 Z2551 18) 34),Z4061,Z1063⟩,⟨Z1262,(R Z2884 u184 184),Z1262,Z1262⟩⟩,⟨⟨Z333,(R u63 Z1562 63),(R Z3897 u79 79),Z333⟩,⟨(R u112 Z819 112),(R (R Z2009 u111 111) u119 119),Z3985,(R u112 Z819 112)⟩,⟨(R u82 Z1115 82),Z2647,Z4093,(R u82 Z1115 82)⟩,⟨(R u82 Z1329 82),(R Z2962 u123 123),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z446 65),Z1649,(R (R Z3919 u76 76) u79 79),(R u65 Z446 65)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2064,(R Z4016 u126 126),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u125 Z2735 125),(R Z4128 u109 109),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z3092 u44 44) u188 188),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
