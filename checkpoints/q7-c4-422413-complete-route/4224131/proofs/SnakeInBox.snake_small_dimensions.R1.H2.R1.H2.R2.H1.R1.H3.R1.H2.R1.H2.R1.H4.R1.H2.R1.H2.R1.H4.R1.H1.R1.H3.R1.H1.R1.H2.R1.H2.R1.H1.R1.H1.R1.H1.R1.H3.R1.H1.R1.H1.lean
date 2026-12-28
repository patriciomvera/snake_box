import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2084432 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138554572243056) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 133603213631667) (lf 53332555702301) (lf 3490145)) (node (lf 116558434312338) (lf 35738221977629) (lf 13282160193960349040680) (lf 123155772080156)) (node (lf 120409073868947) (lf 50033081294923) (lf 134156727894226) (lf 123156980039726)) (node (lf 56628540203047) (lf 1540279456911474758) (lf 3490077) (lf 15705071722))) (node (node (lf 13355835527) (lf 101717107957911) (lf 9298167940976811344076) (lf 3342709)) (node (lf 87421443301523) (lf 1135011022429847708) (lf 129758144512202) (lf 117658348077086)) (node (lf 8117414157133615939732) (lf 15906480331) (lf 1135041812513980628) (lf 123157516910646)) (node (lf 129204361732267) (lf 66526426882073) (lf 3326259) (lf 16912449614))) (node (node (lf 11476885643) (lf 66524816023593) (lf 15101272225) (lf 85772107743256)) (node (lf 10330573028832560988180) (lf 1597507) (lf 132507057627309) (lf 1597475)) (node (lf 10671546511) (lf 63228026216531) (lf 68727329235005) (lf 15369453626)) (node (lf 12684992683) (lf 136904298930377) (lf 3522881) (lf 131956025983066))) (node (node (lf 10134659219) (lf 1414163272302936090) (lf 2007269) (lf 128653061865496)) (node (lf 50031738724379) (lf 1745101) (lf 925801) (lf 15704809578)) (node (lf 1335331) (lf 6241853525) (lf 3293443) (lf 133053792796736)) (node (lf 96768768655502) (lf 14832853147) (lf 3408215) (lf 16241279077)))) (node (node (node (lf 1597575) (lf 1089973376620322978) (lf 123709890977997) (lf 3309923)) (node (lf 17044108140551) (lf 68723839311901) (lf 136905372803273) (lf 128653330300956)) (node (lf 8043618172539944263818) (lf 99740291179273090748661770) (lf 2007157) (lf 128654538260526)) (node (lf 127005338427527) (lf 14564384979) (lf 3440927) (lf 16644595832))) (node (node (lf 335897) (lf 101167352135830) (lf 1843419) (lf 3424633)) (node (lf 100615985504407) (lf 175926223011896) (lf 129207784521898) (lf 126454441230366)) (node (lf 1302559) (lf 1062970472097464460) (lf 1693419988130267192) (lf 128655075131446)) (node (lf 102816082649227) (lf 123709622509781) (lf 3506487) (lf 15369683030))) (node (node (lf 96217938911371) (lf 136902151184567) (lf 106993846205060452603936802) (lf 95667712540696)) (node (lf 119307817394325) (lf 811075) (lf 9298240007367613317292) (lf 1335374)) (node (lf 123705863954589) (lf 102158438020455122562727954) (lf 1711436585126035516) (lf 133053390143546)) (node (lf 11879686285) (lf 9150593986187843240136) (lf 3227973) (lf 15033213024))) (node (node (lf 10403111059) (lf 103916399583387) (lf 57731273252903) (lf 138548666662936)) (node (lf 50031738740763) (lf 1630279) (lf 16175169712) (lf 16643981347)) (node (lf 811043) (lf 14564368595) (lf 3514795) (lf 1597518)) (node (lf 132504104607919) (lf 14698504347) (lf 3293529) (lf 16912449637)))) (node (node (node (lf 1335443) (lf 7852204085) (lf 139103053766813) (lf 3309933)) (node (lf 47832447000599) (lf 103916399599773) (lf 1925227) (lf 138548935098396)) (node (lf 10478164998020038606868) (lf 981896882577490058) (lf 112434528969722038816768052) (lf 138550143057966)) (node (lf 1035927981061849222) (lf 14430036119) (lf 3326245) (lf 15033172046))) (node (node (lf 5033385995) (lf 35737953558581) (lf 1794207) (lf 3187075)) (node (lf 100615985488019) (lf 106115557171377) (lf 139104396091627) (lf 136350046027806)) (node (lf 19193389082) (lf 7584096335) (lf 136905641238713) (lf 138550679928886)) (node (lf 6862972516324592599178) (lf 136904298930391) (lf 3440955) (lf 133055269191766))) (node (node (lf 95668115988614) (lf 136352328261814) (lf 8929278099347788546210) (lf 10201096216)) (node (lf 7969822190145161576596) (lf 1859779) (lf 925743) (lf 14631067738)) (node (lf 106113677893785) (lf 133605361377491) (lf 139104597410012) (lf 12885540928)) (node (lf 1433647) (lf 9150593986187708924056) (lf 3162439) (lf 131956428636256))) (node (node (lf 14161240211) (lf 103366643761306) (lf 128108608643239) (lf 95667980976156)) (node (lf 102815008792731) (lf 127007083520135) (lf 64329148424243) (lf 100067235512366)) (node (lf 1859747) (lf 14832836821) (lf 3178773) (lf 14631329882)) (node (lf 131954281685166) (lf 53332555817037) (lf 3490139) (lf 136354877866086)))) (node (node (node (lf 2617434119) (lf 1396146674501828630) (lf 123709890863261) (lf 3424627)) (node (lf 30238650327047) (lf 139101174472877) (lf 7181262891) (lf 102265185058846)) (node (lf 121506840682651) (lf 6241755211) (lf 139104664576213) (lf 13087719478)) (node (lf 58827831894059) (lf 66526426882133) (lf 3326251) (lf 15704342606))) (node (node (lf 13624254603) (lf 66524279136281) (lf 6510321753) (lf 3416479)) (node (lf 6715326495144419672198) (lf 106115490054320) (lf 139104127639725) (lf 12215148598)) (node (lf 10805829783) (lf 925793) (lf 136905573990584) (lf 117660227125306)) (node (lf 1417261) (lf 136903762043033) (lf 3375425) (lf 14630559834))) (node (node (lf 1812127763) (lf 33539064487979) (lf 958565) (lf 119856968712216)) (node (lf 1269787) (lf 1745091) (lf 843855) (lf 1335397)) (node (lf 1008894837821505688) (lf 8043744303020015894674) (lf 3162371) (lf 15369502784)) (node (lf 97318524477583) (lf 1558296054712582170) (lf 3342667) (lf 15436914790))) (node (node (lf 10182981059645284720658) (lf 35738222026797) (lf 127558852821158) (lf 13087506460)) (node (lf 120407060603019) (lf 14564270279) (lf 1666395090623021106) (lf 13087653934)) (node (lf 1876141) (lf 14832803989) (lf 3522841) (lf 1597541)) (node (lf 92484965266054652776169490) (lf 68725718605853) (lf 3318163) (lf 136355146301546))))) (node (node (node (node (node (lf 1138823) (lf 136355683172466) (lf 1138823) (lf 1138823)) (lf 133602945163411) (lf 68725987057693) (lf 3514795)) (node (lf 116558702747794) (lf 68723839311925) (lf 136905372803303) (lf 10469810204)) (node (lf 120409073868939) (lf 58829979623499) (lf 134156727894194) (lf 11677769774)) (node (lf 88859811084653856798556166) (lf 1540279456911474710) (lf 3522845) (lf 16107044931))) (node (node (lf 11208417415) (lf 101717107859607) (lf 8265136760400524181660) (lf 3252619)) (node (lf 100615582834835) (lf 1135012671898615964) (lf 129758144512170) (lf 119857371365406)) (node (lf 8117414157133615939724) (lf 13758980237) (lf 1135043461982748884) (lf 12214640694)) (node (lf 102815948431499) (lf 66526963769429) (lf 3359031) (lf 119861129461846))) (node (node (lf 13624369291) (lf 66524816023577) (lf 123709823844512) (lf 86871619387416)) (node (lf 101715631349911) (lf 581699) (lf 139104127393965) (lf 1335363)) (node (lf 720663361889681550) (lf 50033618214931) (lf 1711436585663037532) (lf 126456320278586)) (node (lf 11611234445) (lf 123709622395033) (lf 3547567) (lf 133055537627226))) (node (node (lf 10403094675) (lf 1414162721943142426) (lf 1892455) (lf 131951596797976)) (node (lf 32437673615379) (lf 1876173) (lf 132507057856689) (lf 16107044899)) (node (lf 319523) (lf 5973385237) (lf 3326211) (lf 136352327729216)) (node (lf 96218677297294) (lf 121510733439179) (lf 3424599) (lf 16242221170)))) (node (node (node (lf 1204363) (lf 1089971177395601554) (lf 139103322218715) (lf 3342691)) (node (lf 30238650343447) (lf 106115557187757) (lf 1080992019110461640) (lf 131951865233436)) (node (lf 8043618171440365453450) (lf 129207314784459) (lf 68727597867123) (lf 131953073193006)) (node (lf 127005875298439) (lf 14564384967) (lf 3490079) (lf 16913031292))) (node (node (lf 145138219417606) (lf 101167352037526) (lf 1843415) (lf 3449251)) (node (lf 100615582834823) (lf 175926223011896) (lf 1941613) (lf 128653464518686)) (node (lf 157232243359766) (lf 647243) (lf 1693419988130136120) (lf 131953610063926)) (node (lf 129205167055019) (lf 136903762043093) (lf 3522871) (lf 126458199326806))) (node (node (lf 96217938911367) (lf 136901614297241) (lf 133606435250403) (lf 100065759117336)) (node (lf 119309428072601) (lf 1630403) (lf 925803) (lf 14362001443)) (node (lf 106113677910169) (lf 133605092925651) (lf 139104664527069) (lf 136351925076026)) (node (lf 15906250925) (lf 8265118743802991411352) (lf 3260741) (lf 15369764960))) (node (node (lf 12013723795) (lf 102816351084699) (lf 6913024071) (lf 86871887822876)) (node (lf 85232590957988797898440714) (lf 56630687948871) (lf 16175136944) (lf 16644333688)) (node (lf 1368227) (lf 14832804051) (lf 3547567) (lf 14362001475)) (node (lf 132504104607917) (lf 990912328639266970) (lf 3359067) (lf 16913309820)))) (node (node (node (lf 1597587) (lf 7852171285) (lf 139103322218709) (lf 3285391)) (node (lf 30238650327059) (lf 139100906021037) (lf 7315742795) (lf 10940039198)) (node (lf 1279072875734867994) (lf 1053954476615417994) (lf 112434676543674628493180980) (lf 102266795671606)) (node (lf 3825541159) (lf 972895731106496662) (lf 3162407) (lf 827470))) (node (node (lf 5033517067) (lf 35737953558569) (lf 1761439) (lf 3219847)) (node (lf 118209782145171) (lf 106115557171361) (lf 132507057873101) (lf 138549069316126)) (node (lf 19193389078) (lf 794703) (lf 136905641107641) (lf 105565599039546)) (node (lf 8633859947400709554314) (lf 123709622509721) (lf 3506491) (lf 136353804124246))) (node (node (lf 1543675923) (lf 136351858475160) (lf 827491) (lf 13087473688)) (node (lf 972878684850667668) (lf 1459221260487196738) (lf 876647) (lf 15033172003)) (node (lf 123705863938201) (lf 133605092909203) (lf 139104597409980) (lf 117660629778496)) (node (lf 166029410254886) (lf 1794139) (lf 3211591) (lf 133055940280416))) (node (node (lf 14161436819) (lf 102816283967642) (lf 128108608413863) (lf 100066027552796)) (node (lf 102814874558611) (lf 127008023044231) (lf 1666395641519816786) (lf 102266258800686)) (node (lf 368681) (lf 16443449557) (lf 3277077) (lf 15033172035)) (node (lf 131954281685164) (lf 68725987057755) (lf 3539291) (lf 138553901154406)))) (node (node (node (lf 4764917767) (lf 1396146674501730326) (lf 139103322218653) (lf 3506547)) (node (lf 47830836371463) (lf 139101174472861) (lf 130307900334283) (lf 105563719991326)) (node (lf 121506572230805) (lf 761933) (lf 139104933028053) (lf 12214452278)) (node (lf 90068884478223274941366282) (lf 48934106603545) (lf 3522863) (lf 16107044942))) (node (node (lf 10403045515) (lf 35737953542169) (lf 193520556802136) (lf 3441021)) (node (lf 7895918115861830975622) (lf 106115490054304) (lf 130307900154029) (lf 12482723875)) (node (lf 10805829775) (lf 1728595) (lf 136904768684216) (lf 119859250413626)) (node (lf 4094009387) (lf 136904298930389) (lf 3408193) (lf 15369715802))) (node (node (lf 3422740499) (lf 33539064487963) (lf 1876195) (lf 123155503644696)) (node (lf 17044376608779) (lf 1679561) (lf 843823) (lf 1876131)) (node (lf 1008911880453079196) (lf 8929188018558074372242) (lf 3187075) (lf 126456722931776)) (node (lf 96218744414351) (lf 1558295504352788506) (lf 3162451) (lf 15705350250))) (node (node (lf 10182981059645553156114) (lf 35738222026781) (lf 127558852591782) (lf 10469621788)) (node (lf 120409073885339) (lf 15638012103) (lf 134706483716275) (lf 11677581358)) (node (lf 15302230178) (lf 16443416725) (lf 3244315) (lf 1876163)) (node (lf 92487031301390908245950482) (lf 68725987057749) (lf 3375457) (lf 138554169589866))))) (node (node (node (node (node (lf 1204359) (lf 138555109113976) (lf 1204359) (lf 1204359)) (lf 133603213598867) (lf 105181121531399715324264476) (lf 3539297)) (node (lf 1237015) (lf 35738221912093) (lf 132506789404873) (lf 15369207836)) (node (lf 8043492070650799079562) (lf 58829979639883) (lf 134156727763122) (lf 15369355310)) (node (lf 100617059360903) (lf 1540279456911376406) (lf 3359007) (lf 16107724912))) (node (node (lf 13355901063) (lf 100617327796375) (lf 9298167940976811344028) (lf 3375481)) (node (lf 118207768879251) (lf 1581121) (lf 129758144315562) (lf 123155906297886)) (node (lf 8117414155484147122316) (lf 15906611405) (lf 2039929) (lf 15369420854)) (node (lf 129205167038635) (lf 66526963769369) (lf 3408183) (lf 123159664394326))) (node (node (lf 13624500363) (lf 66524279021593) (lf 1859683) (lf 10200834072)) (node (lf 119307817394327) (lf 614467) (lf 8855504637150434525356) (lf 1597603)) (node (lf 88521357631641) (lf 63228026183699) (lf 1711436585663037500) (lf 128655343566906)) (node (lf 15906218155) (lf 136904298930329) (lf 3178821) (lf 136354072559706))) (node (node (lf 12013707411) (lf 103916399648939) (lf 7047274567) (lf 133051108442136)) (node (lf 32437673615371) (lf 1876181) (lf 16175169768) (lf 16107462768)) (node (lf 352291) (lf 6241820693) (lf 3350935) (lf 138551351017536)) (node (lf 106114751783085) (lf 14698569931) (lf 3490135) (lf 16643981413)))) (node (node (node (lf 1335435) (lf 1089973376418857106) (lf 139103053766869) (lf 3178857)) (node (lf 47830836387863) (lf 106115557187741) (lf 1117020816129425608) (lf 133051376877596)) (node (lf 8043618172539877081226) (lf 129206375243915) (lf 68727329415253) (lf 133052584837166)) (node (lf 819750800901554310) (lf 14430134471) (lf 3522847) (lf 14362001486))) (node (node (lf 1138699) (lf 100617260679318) (lf 1843359) (lf 3506553)) (node (lf 118207768879239) (lf 21475369020) (lf 68727060930667) (lf 131951999451166)) (node (lf 157232243359766) (lf 647239) (lf 1693419987324829752) (lf 133053121708086)) (node (lf 129204361715851) (lf 119311441764505) (lf 3359035) (lf 128657222615126))) (node (node (lf 86871016292486) (lf 136902151184537) (lf 8634112179769926238370) (lf 102264782405656)) (node (lf 828750302635278484) (lf 1663171) (lf 925799) (lf 14362632278)) (node (lf 123705863954585) (lf 133605361361107) (lf 139104664395965) (lf 138550948364346)) (node (lf 15906349229) (lf 9150593986187843240088) (lf 3293509) (lf 126458870415456))) (node (node (lf 14161207443) (lf 103366643826858) (lf 6912794663) (lf 10469269532)) (node (lf 87421711769747) (lf 12027736546106338197510) (lf 132506990739632) (lf 16912449571)) (node (lf 1400995) (lf 16443416787) (lf 3383707) (lf 14362894422)) (node (lf 105564995961004) (lf 1810525) (lf 3391835) (lf 128658296356966)))) (node (node (node (lf 873787397950750854) (lf 1499191) (lf 123709890928797) (lf 3359091)) (node (lf 47830836371475) (lf 139100906021021) (lf 7315742763) (lf 95668115193886)) (node (lf 88521223397525) (lf 1679437) (lf 139104933028083) (lf 105565330604086)) (node (lf 860201) (lf 1777753) (lf 3309863) (lf 1876046))) (node (node (lf 10403029131) (lf 35737953558553) (lf 123159933796510) (lf 3375485)) (node (lf 100615985488007) (lf 106115557105825) (lf 132507057873069) (lf 11677319203)) (node (lf 157232243359766) (lf 925775) (lf 136905574121688) (lf 13087752250)) (node (lf 8633913990596238000266) (lf 136903762043081) (lf 3522875) (lf 138552827412566))) (node (node (lf 1812111379) (lf 136352328261784) (lf 860261) (lf 10201186328)) (node (lf 972878685320454294) (lf 1646787) (lf 876623) (lf 15033720928)) (node (lf 123708011454621) (lf 133605361344659) (lf 139104597278908) (lf 119859653066816)) (node (lf 97318524510375) (lf 1558296054712647754) (lf 3342663) (lf 136354475212896))) (node (node (lf 7748434236364146507923) (lf 1548349) (lf 127008828350631) (lf 102265050841116)) (node (lf 120407060603027) (lf 963880284776317062) (lf 1666395641519816754) (lf 105564793733166)) (node (lf 10773348927599370633250) (lf 14564368533) (lf 3375385) (lf 15033983072)) (node (lf 1466419) (lf 53332555816989) (lf 3178845) (lf 131957099724906)))) (node (node (node (lf 10134610055) (lf 1396146124410372118) (lf 139103053717661) (lf 3539315)) (node (lf 47832447049751) (lf 139100905906333) (lf 130307900334251) (lf 13087522846)) (node (lf 121508719763613) (lf 893005) (lf 1135043461982863588) (lf 117659958689846)) (node (lf 102816082665643) (lf 66526963769431) (lf 3162419) (lf 16241279054))) (node (node (lf 11476787339) (lf 66524816023605) (lf 15101305049) (lf 3539325)) (node (lf 7896026205551422750854) (lf 106115489988768) (lf 139104396091597) (lf 12483584058)) (node (lf 10671579287) (lf 50033618231379) (lf 1121530463204868280) (lf 123157785346106)) (node (lf 7315365933) (lf 123709622493337) (lf 3440961) (lf 126458467762266))) (node (node (lf 5570224147) (lf 1414163272303001642) (lf 1908965) (lf 15369175064)) (node (lf 32437673631771) (lf 1745097) (lf 647215) (lf 15435874339)) (node (lf 1008911880453079192) (lf 8929206032956583854226) (lf 3227907) (lf 128655746220096)) (node (lf 96768768688294) (lf 14832853203) (lf 3277139) (lf 16107044965))) (node (node (lf 86321931657363) (lf 68723839311931) (lf 127008761233574) (lf 117658213859356)) (node (lf 102815008776339) (lf 15638143177) (lf 134706483585203) (lf 117659421818926)) (node (lf 1368103) (lf 1761367) (lf 3375389) (lf 15436636262)) (node (lf 92487031319405306755432466) (lf 53332555767837) (lf 3408225) (lf 133057014022256))))) (node (node (node (node (lf 1335431) (lf 837769598262853778) (lf 123709890978005) (lf 3162467)) (node (lf 47830433718291) (lf 68723839311917) (lf 136904835915977) (lf 126454307012636)) (node (lf 8043618172539944263826) (lf 50033081278475) (lf 133605831098546) (lf 126455514972206)) (node (lf 127005875364007) (lf 1540278906820018198) (lf 3408159) (lf 16241942642))) (node (node (lf 13356032135) (lf 101167352135846) (lf 9298167940976811278492) (lf 3408249)) (node (lf 87421443301511) (lf 175926223011896) (lf 1062978719843958954) (lf 15369224222)) (node (lf 8117414157133615890572) (lf 15906480269) (lf 1693419988130267224) (lf 126456051843126)) (node (lf 129204227498123) (lf 12691900403601495457816) (lf 3424567) (lf 14362124374))) (node (node (lf 112161729912970) (lf 106115288719513) (lf 63229100089443) (lf 10939990040)) (node (lf 101715631349909) (lf 680003) (lf 9298226494919463764140) (lf 639011)) (node (lf 106113677910173) (lf 102158438002440724053245970) (lf 1711436585662906428) (lf 131953878499386)) (node (lf 12685025453) (lf 136903761928345) (lf 3195205) (lf 138553095848026))) (node (node (lf 14161191059) (lf 103916399648923) (lf 7047274535) (lf 136349643374616)) (node (lf 50029859659787) (lf 1026937276964864194) (lf 132506990739632) (lf 16241680498)) (node (lf 417827) (lf 7852433429) (lf 3449251) (lf 639043)) (node (lf 132503030849709) (lf 14698569883) (lf 3539287) (lf 16644874360)))) (node (node (node (lf 1597579) (lf 7852171315) (lf 139103053766861) (lf 3309929)) (node (lf 47830433718279) (lf 139101174472891) (lf 1117024664621449416) (lf 136349911810076)) (node (lf 1286173) (lf 129207314768011) (lf 68727329415221) (lf 136351119769646)) (node (lf 1035923583015338118) (lf 14430134423) (lf 3309861) (lf 14630469710))) (node (node (lf 2885902347) (lf 1515577) (lf 1794263) (lf 3539321)) (node (lf 118209782161559) (lf 21475369016) (lf 110016382146554406048989228) (lf 133051511095326)) (node (lf 157232243359766) (lf 5302214727) (lf 136905641238745) (lf 136351656640566)) (node (lf 129205167022219) (lf 123709622509769) (lf 3391803) (lf 131955757547606))) (node (node (lf 95668115988618) (lf 105565532897432) (lf 8929260084949279064226) (lf 105563317338136)) (node (lf 972865490711134356) (lf 1728707) (lf 925775) (lf 14630469667)) (node (lf 123708011454623) (lf 133604958691475) (lf 139104127525053) (lf 13087801408)) (node (lf 15906218125) (lf 9150593986187843141784) (lf 3342661) (lf 128657893703776))) (node (node (lf 12013756563) (lf 103366643826842) (lf 128108608643271) (lf 10940022812)) (node (lf 87421711769739) (lf 127008023060679) (lf 1990771) (lf 16912769148)) (node (lf 1466531) (lf 14295916693) (lf 3293449) (lf 14630469699)) (node (lf 131953275027628) (lf 53332555817045) (lf 3440987) (lf 131956831289446)))) (node (node (node (lf 319495) (lf 1396146674501828646) (lf 139103322218701) (lf 3391859)) (node (lf 47832446984211) (lf 106115557073053) (lf 7181459531) (lf 100066161770526)) (node (lf 103914654638235) (lf 630859) (lf 136905641320661) (lf 12214362166)) (node (lf 1400875) (lf 53332287348821) (lf 3309867) (lf 15435874382))) (node (node (lf 11476770955) (lf 66524816023607) (lf 1843297) (lf 3391869)) (node (lf 118209782145159) (lf 106115288670369) (lf 139104127639757) (lf 11678277678)) (node (lf 10805829787) (lf 794701) (lf 136905574121656) (lf 12482887738)) (node (lf 8633913991695749628042) (lf 119311441666201) (lf 3350935) (lf 123159932829786))) (node (node (lf 3422724115) (lf 1531963) (lf 893029) (lf 117657945423896)) (node (lf 972878685320454292) (lf 1679555) (lf 876591) (lf 1876003)) (node (lf 123708011454617) (lf 8929206034056162730178) (lf 139104060407996) (lf 123158187999296)) (node (lf 97318524510351) (lf 1558296054712647706) (lf 3162443) (lf 138553498501216))) (node (node (lf 1220629) (lf 35738222026805) (lf 127558852821190) (lf 105563585773596)) (node (lf 102814874558603) (lf 1035937878814244998) (lf 1666395641519685682) (lf 11677491246)) (node (lf 1417379) (lf 16443482325) (lf 3424537) (lf 1876035)) (node (lf 63225878470707) (lf 68725718605909) (lf 3244381) (lf 133056611369066)))) (node (node (node (lf 11208351879) (lf 101717107957927) (lf 139103053652125) (lf 3309941)) (node (lf 47832446984199) (lf 864795044787617948) (lf 130307900137643) (lf 10603839518)) (node (lf 8117288054694580748428) (lf 14832738507) (lf 1117027414004498644) (lf 119858981978166)) (node (lf 96218878664843) (lf 53332287348761) (lf 3277107) (lf 16643981390))) (node (node (lf 13624270987) (lf 35737953443865) (lf 15101304993) (lf 3383707)) (node (lf 1253401) (lf 106115221553312) (lf 139104396091565) (lf 12886237248)) (node (lf 10671579279) (lf 63228026200147) (lf 2072701) (lf 12483076154)) (node (lf 11879686315) (lf 136903762026649) (lf 3506497) (lf 128657491050586))) (node (node (lf 5570453523) (lf 1414163272303001626) (lf 1941733) (lf 126454038577176)) (node (lf 50029859676187) (lf 1876169) (lf 1974385) (lf 15436374118)) (node (lf 1008911880453062808) (lf 1744981) (lf 3260675) (lf 131954281152576)) (node (lf 96768768688270) (lf 14832853195) (lf 3359063) (lf 16108003440))) (node (node (lf 117108525703317) (lf 68723570860061) (lf 1908841) (lf 119857237147676)) (node (lf 102815008776331) (lf 1663051) (lf 133605898215603) (lf 119858445107246)) (node (lf 30239724199943) (lf 48934106587159) (lf 3391773) (lf 15704342595)) (node (lf 102816619585683) (lf 68725987057741) (lf 3440993) (lf 136355548954736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ffc3ea83310f3d 0x13342678796900f 0x1fbc26887069013 0x133426d870a9017) (w 0x18fc2c2480b9016 0x4bc406c5b90b0b 0x204631f85b8901f 0x198a409c80d0559)) (q (w 0x20563ff87d1074a 0x1d2c40bc0e9025d 0x170240cc7c50d62 0x206e15785c18ad6) (w 0x162c15785690b7d 0x207e06c826e903b 0x16f4410c62b0c51 0xabc412c5291047))) (q (q (w 0x20a62258476904f 0x17fa1dbc3b705cd 0x20b6314882b8c56 0x4cc417c5850bf5) (w 0x20ce31f86249063 0x16b241ac63f0bf5 0xce435645ad8c7e 0x20e62de82ae906f)) (q (w 0x20ee29586290ace 0x168a41ec62b0b79 0xb4425048339066 0x8bc114483f859a) (w 0x210e2b4862c9083 0x78a2c6c56b0b19 0x61411548458356 0x80413648478156)))) (q (q (q (w 0x1f041fa868a9093 0x213604e88169097 0x213e34a81ab0d31 0x1cf4428c3390e8d) (w 0x132c26987ee90a7 0x215e074813090ab 0x21660b782050029 0x85a2cec6310b39)) (q (w 0x9f4154485b846e 0x9c177818e90bb 0x77c01f84a490bf 0x207e13a881e90c3) (w 0x154a431c08b0265 0x16e2432c1c1038a 0x162409948678b5a 0x1d5c205876490d3))) (q (q (w 0x12c4272486b8eaa 0x21be0c3847890db 0x1412438c3b90a75 0x12c425048738a2a) (w 0xab4406813290eb 0x15cc30985ca90ef 0x18dc31c85fc90f3 0x21f614a826e90f7)) (q (w 0x21fe3b686cd0029 0x18d2440c22f01ad 0x180c30048838ada 0x169a442c5bf0c03) (w 0x18e42dd45678ace 0x222615688878c6e 0x3d607a80f90029 0x17ec07cc63f0bd5))))) (q (q (q (q (w 0x22362b485b29117 0x161c2d7c6390b5d 0x223644685f0911f 0x224639e82950fad) (w 0x1cd435e80f50e75 0x1dc4368801481eb 0x3ec07980f70da3 0x3e431a40f581ea)) (q (w 0x1bbc3c580149127 0x1d3c35f8014912b 0x1b543ba80148d7f 0x1cd435e80148dab) (w 0xb4c43c80788d7b 0xb4c2b285ce80f3 0x104c17348798b22 0x72c15e4897882e))) (q (q (w 0xeda44cc2990aae 0x61c0ee43ad875a 0x4240058106876f 0x42636d8014820f) (w 0x86a36dc63f0b45 0x210c295489b9066 0x2276411852a9087 0x97a44fc6db0b71)) (q (w 0x15a42d448a183ea 0x22962c5821b1147 0x229e22f84610aa1 0x1624454c62b0bc5) (w 0x177a456c3851157 0x22c631288af8c7e 0x52459c5670b11 0x166a45ac7190d72)))) (q (q (q (w 0x210c2f2459b8ad6 0x22de0f282bc9087 0x8dc3d948b98532 0x8b245dc7530e3a) (w 0x103c17348bd830e 0x1c741ce872e917f 0x22bc2fd48c18e42 0x231631c86369187)) (q (w 0x177a2b4c5690b15 0x8dc3ea458b9022 0x5ea2efc7210eae 0x5ea366c7a90d9a) (w 0x5ea377c7eb0dde 0x1ae639286b90516 0xb4a096c8ad0259 0x5bc13648118b8a))) (q (q (w 0x11842a948c782da 0x231c0bd88c988be 0x1ab4267869e918f 0x1d7c26787509197) (w 0x5d42b28590919b 0x164601d81e28acb 0x9b2467c5150a71 0x234614582b9037e)) (q (w 0x5ac29c846102f5 0x2356230850291a7 0x235e137804104d9 0x1b5246cc8850559) (w 0x77246dc7010352 0x6ac25248dd8356 0x23860f482b891bf 0x128a471c5150a05)))))) (q (q (q (q (q (w 0x18e42f648e58896 0x141a474c5e111cf 0x22cc09548eb8896 0x23be2c6812a91db) (w 0x23c638881e91001 0x1eaa479c5150a69 0x21a247ac7af0906 0x1c2a2d3c5a70c56)) (q (w 0xaf2434c7070906 0x23e614c88f783d6 0x1e1247dc8ad0265 0x1aaa47ec77d099a) (w 0x11ea47fc6ad0996 0x61c0f14901830e 0x1aa426c869e9207 0x1a7c26a86aa920b))) (q (q (w 0x9f413d8690920f 0x1a3413d87489213 0x19c414487109217 0x1a2414487fa921b) (w 0x1bd426e8750921f 0xb2c168847c9223 0x245640e81329227 0x245e48284831195)) (q (w 0x16460d4859104e1 0x246635b86f90029 0x18c1bc811b0105 0x1e3426c87aa86f3) (w 0x1da436480149237 0x1a0406f87b68d93 0x116c2308500923b 0x24860d481de923f)))) (q (q (q (w 0x1fd20c7c16b031d 0x14da491c4d3099a 0x8a2492c45d08c2 0x24a6051892783fe) (w 0x1c2a495c2fd09d5 0x1c22496c7f509ae 0x24b649684d10996 0x3c02184a508a1)) (q (w 0x1bf41ce870e925f 0x24ce26b87ce9263 0xfe43db49358e02 0x129249bc6810fae) (w 0x13aa49cc1c1039a 0x16e4157493b88fe 0x18ac30c493d8ada 0x24fe31f86148c33))) (q (q (w 0x25062a388870555 0x250e30b86390b49 0x18524a2c1f504d9 0xce43d746159106) (w 0x251e22f84c69107 0xaaa313c8c50c4d 0x219c12f49498b72 0x6ca4a6c2ab1297)) (q (w 0x253e13782730382 0x14aa4a8c6310ab1 0x142c3584953874a 0x255e13a826e92ab) (w 0x189230bc6390c2d 0x250c10c4959927e 0x257625584e492b7 0xab2095c5690255))))) (q (q (q (q (w 0x2586144895f8b72 0x258e3fc82370eb9 0x24aac9550d65 0x220a2acc55b0ab2) (w 0x168c10c455b83d2 0x7a4275456d8ada 0x259628584f69107 0x20ce10d88330a59)) (q (w 0x6d24b3c8670559 0x9f41564969837e 0x25b6444854692d7 0x25a60f1896903c1) (w 0x24f610c893d0b45 0x25a40b5816d03c5 0x8d411b866692d3 0x219e433826092df))) (q (q (w 0x6663a581990e1d 0x25c637882370de9 0x25ce3e888e10e01 0x151a2b5c56b0b69) (w 0x8e44a945b58a16 0x5c422d844e92a7 0x25d62d68634889f 0x25de02080430951)) (q (w 0x177c11c814b0cb5 0x1f424bcc7d5042a 0xfc254497b866a 0x8dc157497d807a) (w 0x260619c879a92ff 0x128a4c1c82d0a59 0x6ac0ef49858962 0x142413a8554930f)))) (q (q (q (w 0x262e25885509313 0x22fa4c6c2370d35 0x26043c848bf881a 0x26464768218931f) (w 0x1ab24c9c2390116 0x15524cac33903d2 0x77a4cbc3ed0a12 0x97a4ccc1c1038e)) (q (w 0xdb41ad499b83ee 0x267624284e486b7 0x155a41ec83d0555 0x18c42ed499f86ee) (w 0x18c42eb45db8b8a 0x268628587a08baf 0x253a4d1c47f0a59 0x1d8a4a7c27302da))) (q (q (w 0xcd43af49a58472 0x102620482e6934f 0x14a24d4c27f0ced 0x1234272489b9136) (w 0xea41d782e69357 0x26b61e082e6875f 0x142c295895909ed 0x26c61b582e6935f)) (q (w 0x10224d9c5210a69 0xe842954409880e 0x14d24dbc50b136b 0x6b40f149b98916) (w 0x26f60c7822c9377 0x191e32986470029 0xb4c00089510b89 0x15362a685228b8b))))))) (q (q (q (q (q (q (w 0x26ca4a8c2530575 0x1f024dfc53508c2 0x80413949c1866a 0x271614582709387) (w 0x1eba43cc87902e9 0x9d42ab49c7866a 0x272e1b985509393 0xbd2226c45b0899)) (q (w 0x236421d49cd85f2 0x1094170842691b3 0x109e100822c884b 0x80413981a502f5) (w 0x274619a870a939f 0xddc28049d38df6 0x252e4a582ac93ab 0x4bc417c82f0875))) (q (q (w 0x2766046812e93af 0x161a4edc2010a0d 0x223c09849dd8c72 0xc1c2e249df84be) (w 0x223c13049e18602 0x8624f1c0dd13b2 0x7340bd45a78b4e 0xa2415549e58aa2)) (q (w 0x27a627e851e93cf 0x131a44ec89d0555 0xd0438e44c7864a 0x27ae21884330e3e) (w 0xaea4f6c48309d5 0x27742f649ef82a2 0x3a41ec881713bb 0xd0c19e85c493e3)))) (q (q (q (w 0xf0c1de82e68687 0x27d612182ae93e7 0xf624d6c3bb1359 0x131a4fbc30501be) (w 0x27e627584e50396 0x62400a819f02f5 0x27f606e812e93f7 0x2764046839f1159)) (q (w 0x27fe1f983d8915b 0xf5c445c88b0875 0x280e10085029403 0x14ec502c4b90a45) (w 0x141c0c6821f02f6 0xbec1ac84790a02 0x128c17a89cd05ba 0x12d42474a078896))) (q (q (w 0x282e28b817b1413 0x87c0bd85391411 0x282c280850306d2 0xcc43804a0985ce) (w 0x1be41ac842b141b 0x1404502817a941f 0x1214243870b141e 0x11f40c68a0905ba)) (q (w 0x1be438286b708ee 0x25c41554a058896 0x9c414682750dea 0x37c3798671139e) (w 0x16ec2f589ff01d2 0x18dc31a86390c7e 0x1c3c38883f30a86 0xb9c28485170a32))))) (q (q (q (q (w 0xbbc34a85010e02 0x281c219838d0856 0x12ac37d86ff140a 0xbfc187830d0086) (w 0x1c1435b84a90946 0x17ae005844b0df2 0x179231fc1f50a09 0x25c610c88a39146)) (q (w 0x1c0231fc5090c7d 0x7d410c49cf8666 0x281e4598218940b 0x10ea504c4d90e0d) (w 0x1bea2f1c5e31056 0x22ac099482b9412 0x4b2508c383141f 0x6bc4e14a13813a))) (q (q (w 0x17ac0d3817a942b 0xb4a50bc7050d6e 0x285c41545cf8b9e 0x286619986fa942f) (w 0x10ea50dc44b1055 0x18de31b86390bfa 0x12a442c81c50361 0x1be450b8a1b0a0e)) (q (w 0x282c23b4a1b8d6e 0xc44415842f05ea 0x285c50d849b0a02 0xb8437c87050d6e) (w 0x285e14689ee8937 0x11dc50dc02708f1 0x20ac22585011416 0x126e38286b70936)))) (q (q (q (w 0x15222d1c8350b45 0x21ec2a14835910e 0x287619c870a9417 0x21622f2c6030bc9) (w 0x17044f34a1f835e 0x170c2d54a218c0a 0x288e12585388b57 0xaea506ca0d0df5)) (q (w 0x20f43144a2582ae 0x63a41ec52d0c53 0x289e11382290046 0x5ea514c4291419) (w 0x126c25dc2e70976 0x126e37c87050d6e 0x4ba506ca0d0e15 0x17e430f4a2b813a))) (q (q (w 0x28b616985130b9a 0x8b2517c8a90705 0x12ea518c47d004a 0x27942aa44bb86da) (w 0x12dc28a82e706d6 0x17262e482d293cb 0xf52519c5fb0875 0x12ec2814a359116)) (q (w 0x17aa25dc44b00e6 0x71425483110006 0x12ec1ac82e10992 0xf4c50e87010856) (w 0x126c4f2882b0896 0x12ee35b87050df2 0x1c2c25d8a290dfd 0x11e401382f48977)))))) (q (q (q (q (q (w 0x279623f85eb88ee 0x126a514c48f08ed 0x123c2f5449b871a 0x12ec51486f90936) (w 0x126e382882b0896 0x14d225dc4290dfd 0x12d40bd4a378906 0x126e38286b70936)) (q (w 0xf6251cc5150aa1 0x17341694a3b81d2 0x28f629185008b9b 0xb4a51fc1bf09d1) (w 0x11fc27245db8bb6 0x17c630185f09483 0x1542521c09d0431 0x288421d440d881a))) (q (q (w 0x128402283109443 0x9d415c4a458946 0x2926146826e948f 0x6c2525c47f09cd) (w 0xc42526c2650382 0xb8402286f90852 0x9f44b38262949f 0xae437986f501d2)) (q (w 0x14c40bd81bf034a 0x10ac21685eb0d2a 0x1bfc2ab8711147a 0x293c173830b063e) (w 0x7d40cb86f90e0a 0x12840228a4d0a02 0x20ac472844b0a0e 0x5ea379c6b70936)))) (q (q (q (w 0x287435b8705147e 0x20ac24d88e50e02 0x120c27246b78de6 0x18e42c381308de7) (w 0x37c1eb85ed8bda 0x37c0984a1d8ce2 0x8a40118226949b 0x29461248538949f)) (q (w 0x20a227c2d1089d 0x5c42264a5380ca 0x8360b7820c889b 0xd620c6c16b0319) (w 0x118428f4359859e 0x148623085208a3f 0xbd2228c17108a1 0x5bc10542f58596))) (q (q (w 0xd76167835c8417 0x6d20d8c16d0361 0x5b40d941b582da 0xc4616683108367) (w 0x6421abc2cf06ad 0xb2c17b419182d6 0x1476230851c85ef 0x81a104c16f0411)) (q (w 0x1184291420782de 0x6de0b681b68a47 0xc4a262c45f0989 0x11742454313859a) (w 0x123e22e848e94ab 0x1232264c45f0991 0xb3c1ad448d88ba 0x273616589cc86b7))))) (q (q (q (q (w 0x15324f4c46113d1 0x5940cd454d86ee 0x66e0b5885e82cb 0x144a240c4550901) (w 0xb14184451388b2 0x144622c85108613 0x7ea0fec16703f9 0x59c0fc41fb82ce)) (q (w 0x7e622b84ae82cf 0xd1a1a4c2c70691 0x58c0c14347858e 0xbb616182ec8307) (w 0x26ea0b4c1690891 0x5b44fd44498092 0x217e0b8892e895f 0xd0a497c2c513c1))) (q (q (w 0x1c0bd4343858e 0x15862b08000800f 0x22b1c5630001 0x157c000455d8aba) (w 0x5d62c781748003 0xb4a2afc5c705a5 0x18e42bf42d38b96 0x15de31585768aff)) (q (w 0x15e22c0c6030b01 0x170c2c145798b86 0x163e31886068b07 0x164a2e1c6310ba1) (w 0x18cc2af45938c62 0x1576311855c8abf 0x22e3c6230b91 0x184c16940018c26)))) (q (q (q (w 0x15be2fc856e85a7 0x15822e4c5f90bd1 0x17e42e645618bf2 0x16662db85988b97) (w 0x158a2d0c5b70b41 0x5ac00a45638b6e 0x5c60b8801482d7 0x520b0c1610029)) (q (w 0x5bc00a416d82da 0x5de0bb801482df 0x522dbc6c30029 0x1a4c00a45cd8db2) (w 0x17a636f80148ba3 0x522fcc6e70029 0x19bc00a46038dca 0x184e37580148c0f))) (q (q (w 0x5ea00ac6e10029 0x440bd400d801a 0x5ee362817a8023 0x5a622982c902d1) (w 0x1132084c77b0211 0x116c22842c985a2 0x11461b689e8889b 0x5c2229c4610a99)) (q (w 0x1b040b0417185a2 0xb0616085b682c3 0x5ea2a6c7790b99 0x1a742e8417b8ef6) (w 0x17363be85e88b6f 0x180a2e8c7870bf1 0x19e430345e98f0a 0x180e3c486128bf3)))))))) (q (q (q (q (q (q (q (w 0x231a00ac7810029 0x10442f4607851e 0x188e22f80068c27 0x81a315c5c10559) (w 0xbcc1ac46318316 0x42319c07302de 0x14c429185570382 0x140c23e818d0452)) (q (w 0x14036807305ea 0xc44170831f06b2 0x11421584290bd6 0x20ac22588e50942) (w 0x1c1437c849b0d6e 0x18e62d7825e8937 0x140a337c221040d 0x1c0b7469380e6))) (q (q (w 0x1a4c1ac46c1801a 0x3a44ec46938a02 0x1b1613d82aa8d87 0x169a36cc32509d1) (w 0x10408246df8116 0x1c44a746e184de 0x22c41c146e58016 0x23409946e78a56)) (q (w 0x18e631c85868dd7 0x1de62c488210a59 0x26aa3c3c0df1455 0xdac4ea485f897a) (w 0x140c1b68506918f 0x26ee04e85a686db 0x251a4eac4d50e11 0x278627284eb0396)))) (q (q (q (w 0x4cc04d80950ac5 0xd0e04d834293d3 0x3842a4889307b1 0x28da4fdc27f07f2) (w 0x2c40b84a578a2e 0x135437d4a59816a 0x17ca24dc49b0e12 0x22242a4462b8c56)) (q (w 0x279622289e49113 0x296e27281cb03d9 0x182a52ec48313da 0x16140984a5f8ac6) (w 0x298e1558a618b72 0x208e15788230a59 0x2172532c4e508fe 0x1c48c4a678b72))) (q (q (w 0x7ac48cc00d0022 0x1412534c705057a 0x29b60fa8a6b8676 0x42a537c2550451) (w 0x37c4ec410b800a 0x554324867114e3 0x17b41ec4a7382ae 0x29de24189f894eb)) (q (w 0x2222420c1f51081 0x222624184e50956 0x28ba53cc4ad0e15 0x155a517c5890742) (w 0x8bc5234a7b851e 0x29f604e8914948f 0x24ba53fc3bb14ad 0x23a41c14345868a))))) (q (q (q (q (w 0xd041d0808d07ae 0x11142558a449503 0x186431a84f30a86 0x2a0e1eb85ef01f2) (w 0x2752373c0910dcd 0x1a541a080df1506 0x10ac21686fd0df6 0x1c441f6870f0a16)) (q (w 0x1bfc20a86710826 0x1be438282e7080e 0x20aa203c49b0e1a 0xddc1b889d3146e) (w 0x101c37c870505ce 0x20ae3828918880f 0x37c4ec89dd07ad 0x53c0ab86950c92))) (q (q (w 0x2a1625a84e89507 0xe0c2c5c58b055d 0x1a541d08243011a 0x54c0a486f50c92) (w 0x7dc4c8414982aa 0xfe4144896c950f 0xa542aa496d8a16 0x12a40e284c89513)) (q (w 0x2a3620384429517 0xd04539808d145d 0x55c324814f0d2a 0x29ce0488382945f) (w 0x1b9a547c01f02d5 0x23450846e78472 0x185c2794a918742 0x13cc4f285269527)))) (q (q (q (w 0x142c4c5871093cb 0x1354383870913ca 0x22bc30b862509b2 0x1a5404683830bc2) (w 0xe5437c842d0df6 0x126c38686fd0682 0xea41de83730c92 0x1be438282e7151a)) (q (w 0xea64e9870f080e 0xe1c04d8095125d 0x239c45483db065e 0x37c09885870b12) (w 0x5340a986950ce2 0x1ad438183a10c92 0xf6c1978380877b 0x161c2c488e71152))) (q (q (w 0x1a5433880df0262 0x27961de814d02a6 0x1a5454ac08d0705 0x14ac312842d115e) (w 0x14aa54bc2430a16 0x170431282ab1312 0x1a5254cc5e7115e 0x2a641c1808d085a)) (q (w 0x19241218a970e22 0x28bc37a83bd13ca 0x18421dec6fb0682 0x5a24f2c1f90b96) (w 0x10ac37e4a2f94be 0x1c14173835f077a 0x126c38684070df2 0xea625d870f0752)))))) (q (q (q (q (q (w 0xef610c84f10a55 0x161425dc5b913e9 0x297e06e813093eb 0x2a5e0f5828b0579) (w 0xb9c1d483bb1519 0x2462546c6f90e0a 0x1c1428d85510972 0x19c41fc8a829233)) (q (w 0x29743834a8382aa 0xd044e98a8309b2 0x2464388842b0dfa 0x1c1417383a9080e) (w 0x1c3437f8a8d0df2 0x1bec4ea86fb0936 0x158c2ea82ec8753 0x175628d8550880f))) (q (q (w 0x139a1d4c4290751 0x29a453c4919896a 0x243425086f50e12 0x150c2a3844504ea) (w 0x3e430c863509e6 0x37c28583d70bde 0x106444b86710e22 0x1be41f68325063e)) (q (w 0x1c341a083a90e0a 0xfe41eb490d8936 0x24342214a5d81be 0x10ac21686fd0d2a) (w 0x2a44324490d8e1e 0xfe450e4a6982a6 0x147c4c546718ce2 0x133c26a870b0e12)))) (q (q (q (w 0xd0453486710e22 0x10ac21686fd0d2a 0x1bec1d482e1087e 0x243424d870d0e1e) (w 0x7d4137490d8dfe 0x29a630c85ee943b 0x29e6146824713dd 0x17bc4108a410a4d)) (q (w 0x18241fb85ca9483 0x13cc197816907aa 0x1894457893f0702 0x26ac23f84630a4e) (w 0x12442598a4109ca 0xc561a0850b062a 0x10ac37e89d313aa 0xea437b87030e0a))) (q (q (w 0x126c38683950df6 0x12f449643f78e1e 0x1542304c3a9096e 0xb8430489d38a3e) (w 0x1c441d484170936 0xfde48686ff07ee 0xd1a304c31f0941 0xcb41c043478bb6)) (q (w 0xf522edc5ef1152 0x176e1a085db0656 0x243620e841f05cd 0x13a4520c1c70aad) (w 0x272e1b889ca9507 0x150c2a381bd03f1 0x7e62428476837b 0x11fc4ae4a8d85de))))) (q (q (q (q (w 0x2a6e293854312bb 0x11da54ec33b07ad 0x112c5464a9f85de 0x2a8617d84e4951b) (w 0x28f2551c28702e9 0x112c2504aa58896 0x14b41088512954f 0x14641a585008a27)) (q (w 0x144e28985269553 0xe041c2805d0691 0xc4e190831280bb 0xd26259830b0941) (w 0x151a555c48510d9 0x221421d4aad8c6e 0xb7435b4aaf8556 0x6f235bc705154a))) (q (q (w 0x11e20dec5cb0c22 0x9c2308c47d05f6 0x2740994ab1851e 0x2ad613d88d89567) (w 0x140255bc4030875 0xc7c5224ab98a96 0x9ca55dc44b154e 0xbf44364abd8416)) (q (w 0x2b0607b8270957f 0x11dc3834ac3835e 0xd6425a8010958b 0x1be422586b7148a) (w 0x1ade16e82db0e0a 0x2b1e188800b06b1 0x2b121fbc42907ed 0x185c27984d9088a)))) (q (q (q (w 0x192404683830bc2 0xe541e182f905fa 0x1c3c0a48670958b 0x1bf41a083330e02) (w 0x16c04d892e8293 0xcbc1c083870732 0x3e449f83d509ee 0x12ac2a18635115e)) (q (w 0x1364383848509ca 0x2b140a4844307da 0x1a5437f834107ee 0x1c34285842d0852) (w 0x1c4438786b50e06 0x52619987010dfa 0x282424286b713c1 0x52424d82db0852))) (q (q (w 0x1b920a4c3330e02 0x5244e8439980e6 0x12840d284c88293 0x69413846718952) (w 0xb6c24289e08d6b 0x23144108a9a8d6f 0x1c0421581488dcb 0x121422741498666)) (q (w 0x1bfe258886d148a 0xfdc16d86f913aa 0xccc38084290292 0x80411343f793a2) (w 0x1c1c55587088e07 0x126c383c4d909aa 0x524199870107ee 0x35c03080828293))))))) (q (q (q (q (q (q (w 0x5244e8406181aa 0x133c383870a81af 0xfde2588a648293 0xae2383c4b10de5) (w 0x9c0c647098492 0x8b2387c47908ee 0x2d40c58a45841a 0x2aae1ca85389537)) (q (w 0xb9a562c22f055d 0xeac1734ac98912 0x121c54f43ab876a 0x11dc17c85ea953f) (w 0xf1c1df82e69597 0x2b3e12682be959b 0x120c51b83771365 0xb7424489b295a3))) (q (q (w 0x2b5625984e495a7 0x24e42ab4ad78756 0x14ea56dc4b915b3 0xa4c2ab4add849a) (w 0x1bc1054adf8972 0x2b8e1368ae184e2 0x20aa572c47f08ed 0x8b2573c4e5096a)) (q (w 0xa742ab4ae983fe 0x120c5044aeb8972 0x2b4c1d482e11366 0x274406b89cf0e0a) (w 0x136426788688753 0x35c38389d090d3 0xea64ea8a090752 0x23621a2c33f0689)))) (q (q (q (w 0x21a406b49b384fa 0x26b456a89d09413 0x35c4e786f90e0a 0xea64ea8a090752) (w 0x22224e8c3550a0d 0x7342aa49d584fa 0x2bb640d86049413 0x9ba577c08b025d)) (q (w 0xa0c1554af18402 0x154c14a842295e7 0x154a57ac5151472 0xa2c15c4af7897e) (w 0x2a7e2258a9e95f3 0x1c2c2448ae713c1 0xea424d82db066a 0x17ca385c0d7139e))) (q (q (w 0x21a429a49e19036 0xea424d83c10a2a 0x35e38589cf01ae 0x6c0188059080d) (w 0xe0c1c083d507ae 0x101e0e281b08753 0xc2224dc58510c5 0x154a2ebc8110bae)) (q (w 0xe7c539470b8972 0x14ec125870e939f 0x22fc2ea82e694e7 0x4c406d89e88bab) (w 0xb9c25b89d281b7 0xea61a083a893a7 0x10ec2fe86e50bfd 0x150c18e81bc8dcb))))) (q (q (q (q (w 0x20b6416843a837b 0x9b2573c2dd0845 0x3640984afb851e 0x2bfe12482ba95fb) (w 0x2c062e5861f0a21 0x140250ac1031429 0x14bc3494b038a2e 0x2afc4e582e6960b)) (q (w 0xbf41e44b078962 0x152424a825c9613 0x73415e449584fa 0x9ca585c1eb09d2) (w 0x277409a4205840a 0x26c618f89b0826b 0x17ec45780f90751 0x167c0b343a98876))) (q (q (w 0x112c2418a728b3f 0x2c3e2e5861e961b 0xab2588c5e50c35 0xd041c14b1384f6) (w 0xe061a08380962b 0x9ba58bc50b1139 0xd045084b1990b2 0x27d40994a11811a)) (q (w 0x20ea58ec08d1637 0x2234130483b8486 0x274e44b89d2963f 0x27c206bc0d70df5) (w 0x2a4c2f04b218116 0xb9c19284e49527 0x2c960e585529647 0x14dc593c3730a41)))) (q (q (q (w 0x2cae07083d69653 0x5aa596c44b1451 0x1c6a036c02300da 0x2cc63908b2f8666) (w 0x2cce39484d50e35 0x2ad24d9c3f31365 0x6a41384ab587ea 0x2cde19a872a966b)) (q (w 0x1c8259cc3350e35 0x100c5104b3b8666 0xa2420188d89443 0x2cfe121872e967b) (w 0x12a25a0c1ab04e5 0x9fc2a44b438896 0x2d1e0d78272968b 0x2abe1d28243155d))) (q (q (w 0x158a5a4c8130261 0x2bca071c0e301ca 0x8442a3423d847a 0x25aa108c2830556) (w 0xb9a2b1c27d10ce 0xaaa433c419082a 0x257a11dc2770476 0x3445a4af384f6)) (q (w 0x9c25a5c7250022 0xf0459d4b4d81f6 0xf0c41d864a969f 0x7a438a83330e42) (w 0x142c26e86f1072a 0x21b43988b4f0e5e 0x20a439684cf0e56 0x136439384d50e52)))))) (q (q (q (q (q (w 0x1cac27582fd05f2 0x9c21e1c2fd099e 0xf0c38d4b4f95fa 0x2d460f481dc8787) (w 0x1b9628583f30dc9 0x2d2a5a9c3f51401 0x11145724b4b800e 0x185c31284f30a4e)) (q (w 0x2341c185e1115e 0xc5439389f30c96 0x1c6c34b834109b2 0x1c84215842d0e3a) (w 0x1c64397850b0dca 0xe5439187170e4a 0x1c9a18acb330786 0x1c6c56a84d90906))) (q (q (w 0x1b963928719135a 0x1c9c38e848315ad 0x1c9438c84d90bb6 0x1c841f9871b072a) (w 0x1cb459983150dca 0x1c6c2148b3a862b 0x2cc218ac3150e3e 0x1c6439283c313a6)) (q (w 0x262a372c4b11396 0x120c297844f0c12 0x21b42588b070dca 0x1c9438c83150e62) (w 0x136438d43159666 0xdcc1b485008a5f 0x14be29787268dcb 0x1c6c0ea84dd0de1)))) (q (q (q (w 0xb9c25984e911ca 0x14bc225847d0dca 0xf0c3928719062a 0x2ce439543159666) (w 0x6ac1384315862a 0x272e22586e49317 0xd624e9c1e703bd 0x6440f1436986d2)) (q (w 0x2b961f9843a95af 0x26b247dc08d11f5 0x120c59d8ad595aa 0x135439487250e32) (w 0x133c39584d90e4e 0x79c0034b398e36 0x1c941c582f509d2 0x137437883150786))) (q (q (w 0xe2e38d84cf0e56 0x7840f4883b0e29 0x1cb401080270a16 0x1cc44e582f50c96) (w 0x12c417383af13e6 0x2cbc390838b0966 0x1cac3788b390e5e 0x133c26e87290e4e)) (q (w 0xc5438d84d509b2 0xe5439287190786 0x128c1908310862b 0xb741e7438b8952) (w 0x2c3c28943af879a 0xf363928b4a8787 0x18c09343cf852e 0x72c2ab40638246))))) (q (q (q (q (w 0x112c5454513838e 0x21644e84725954e 0x9b241dc719116a 0x13a2545c27100de) (w 0x7a42744b0f838e 0x2cee09585b29673 0x86a5a5c1f709e9 0x142411784f31286)) (q (w 0x20ca5aac5350a76 0x11dc23e847f02fa 0x2d660f384e896af 0x5ba5adc1c70545) (w 0x81c2834b5d80d6 0x2d8619a879096bf 0xd442834b638fa2 0x2d9e0d48abc96cb))) (q (q (w 0x8aa5b4c4831105 0x5ac0f14b6b830e 0x7a40af4b6d82da 0x6360c6847c82bf) (w 0x12825b7c1cf008d 0x1cda203c4a9080e 0x2dc60fa81f704e6 0x44a5b9c4110cf5)) (q (w 0x2dd612f85b30b02 0x15542a983250845 0x2de60fb84f696ef 0x85a5bdc9250fcd) (w 0x13943ef4b7d83ee 0x14e4159824e96ff 0x2e0e0e684c89703 0x2e1600f802108f9)))) (q (q (q (w 0x8ac11380b516b9 0x189e3138544816b 0x155a5c3c48308f1 0x11cc0c744c38986) (w 0x296e52d84ea9713 0x13925c5c5151405 0x9941034b8d8912 0x15442a9831f094e)) (q (w 0x9942534b8f896e 0x129e2a8855307c6 0x12a413283dd0aa9 0xeac349820707ca) (w 0x14040398b8f059e 0xf7637285150a06 0x1a4c57a83b3049d 0x81c2a984a7051e))) (q (q (w 0x1b941ee845f16f6 0x14040398b8f0a4a 0x154a1eec5150a06 0x117436084b90526) (w 0x1cc1ee8535040e 0x14542818501059e 0x128c19084a887bb 0x2bd619a8736894f)) (q (w 0x2e3e3cd83330fa1 0xe0a5c8c09d10ed 0xcc43904b93813a 0x19ea5cac71b0e56) (w 0x2e5e39b869f01ba 0x12a40d2845f0d81 0x1a4c1f282070942 0x1cc16786e50712))))))))) (q (q (q (q (q (q (q (q (w 0x128a372c5030a02 0x10c1884b99896a 0x7342548b9b84e2 0x129c173834d0946) (w 0x1cc10386c1034a 0x14d422e82cf0a06 0x1a925cec5010dca 0xf943494b9f8662)) (q (w 0xd445cd4ba18a02 0x7345ce82dd1742 0x69425384a90946 0x14d422e86c1040e) (w 0x140416780730dca 0x26ec35243518a06 0x128c5c182708dcb 0x1c2e84b83894e))) (q (q (w 0x1a2e8c7e3001a 0x7943604b9b83ca 0x7740e081b4973b 0x3400386bc9743) (w 0x5ac0ee4ba38e82 0x5ec006800702da 0x77401d8a8e974b 0xd045004a8f83be)) (q (w 0x2ea61998736974f 0x1f2a5d1c0111745 0x5ec0b64bab8672 0x2ebe5458a8e975b) (w 0x9c25d2c0111749 0x2ec60ce8baf975e 0x2ece34e86a7174a 0x1a9c003800d0b6d)))) (q (q (q (w 0x147a5dac6a70022 0x155c5dbc55306ee 0x189e31385289773 0x1c5ddc0110d7d) (w 0x2ef63ac819d0352 0x1d64003800d1775 0x2efe0f38a8e9777 0x2f060c280ab0459)) (q (w 0x2f0e281836d0a45 0x5b25e2c1c509d1 0x7740f0819f0096 0xccc3a84bc783ce) (w 0x14aa5e5c7571793 0x704137482d905a 0x184417a4bcd84e6 0x2f46225847c979f))) (q (q (w 0x2b7a5e9c44b08f1 0x2ede14984b9176e 0x2b8a5eac2e908f9 0xdac1ac4bd78526) (w 0x267e4cf851e97b3 0x1cf22a8ca090aa1 0x6844b44a099752 0xce43ef4bdb83c6)) (q (w 0x2f7e19987a097bb 0x2d625f0c3350ffd 0x12e42514be3897e 0x1cf25f3c1a117cb) (w 0x26641384be98666 0x267c28e4beb833a 0x260619989808a3b 0x1a461f983f50d21))))) (q (q (q (q (w 0x17a24cfc3330d91 0xcc433d4bed866a 0x1f025f8c68b17df 0xe9432c4bf38662) (w 0x2bd43a34bf58f8a 0x1cf41fa867495eb 0x774025819097ef 0xccc3e74bf983be)) (q (w 0xccc3db4bfb8f32 0x2ffe5ef87d697fb 0x25ea600c1850459 0x13b24c7c98f1302) (w 0xccc3c74c038a62 0x301e0d18270980b 0x30261d283310ca9 0x3024605c3330f3d))) (q (q (w 0x303620187c69813 0x19fa40acc091029 0x1e72604c691181a 0x14542a94c0d9342) (w 0x178e2f18b14981f 0x1952262c3250989 0x332608c65b0666 0x2840a14c1380ca)) (q (w 0xccc32d4c1581fa 0x306603e80cc982f 0x6ac1c54c1b8142 0x307e0d584a8983b) (w 0x1a2a535c50914d5 0xccc3c64c21866a 0x309660287b69847 0x309e3e083350f1d)))) (q (q (q (w 0x24da614c42d131d 0x21645e149379812 0x30ae0058013000a 0x13162a984c50aa9) (w 0x30b6214842b06b1 0x30be5c2818903c1 0x30c600e802303c1 0x2d72619c1c51769)) (q (w 0x8ac1138b5d9862 0x30d60f38bb49863 0x30de0e681cb1765 0x61435484db0d29) (w 0x6845cc4c398316 0x14e417e848a9877 0x122c29d4c3d8a6e 0x30f4290837305ba))) (q (q (w 0x7140e581dc8917 0x78401e81b4987b 0x2d3614a8b4c987f 0x13b2620c28f0571) (w 0x120c2734c438912 0x311e199869e988b 0x44a624c4d30d55 0x12c42a94c4b8afe)) (q (w 0x313e18283d8989b 0x1a8a1b4c3ab06d1 0x137434f4c5187e6 0xbf417c882898a7) (w 0x2a9c61984a898ab 0x19aa62cc44b18af 0x27ec0e781cd024a 0x27ee35984ab0992)))))) (q (q (q (q (q (w 0x68462dc4dd0d29 0xd6262ec69f176a 0x16da62fc2f5000a 0x317a630c2f306a6) (w 0x16da631c2e70616 0x2b1e5638355061e 0x28f4632c4b11195 0xb7417782f1158e)) (q (w 0x317425384a30d4e 0x10bc17a4c678896 0x2e642474c69800a 0x16dc17986230bd6) (w 0x319c251830f18d2 0x31a6225869d18ba 0x1a6461b82010e1d 0x2ed45cc848f13f6))) (q (q (w 0xb9c1b688c70946 0x112c34e86a7094e 0xd2c554850106f6 0xc44001804305ea) (w 0x319c1738c690d46 0x1a7417f8c5d094e 0x316662c844b0d4e 0x316a633c3350d59)) (q (w 0x1b9a62dc69f035a 0x30cc55346e78742 0xbc45638c569867 0x316428b844b05b6) (w 0x318c61984a698af 0x1a746308c5705ce 0x316428b844b0d4e 0x9c10185b698af)))) (q (q (q (w 0x2e7a634c4790e1e 0x2e7e34f82f50856 0x94635c22b040d 0x11cc2988b9f000a) (w 0x2ed40d281a118d2 0x30cc19086f30d5a 0x1a9c34e82e7094e 0x112c2838c590a2e)) (q (w 0x31a461d88ca8643 0xc842438bb50896 0x31642258c570a0e 0x2e7e17083108643) (w 0x2f6c2038c6307ca 0xd42619c44b0a02 0x9c5da8c330402 0x1cc2db82f1170a))) (q (q (w 0xc84280850318c2 0x316422586a70d3a 0xe3424382f485e3 0x1a7428083690a6a) (w 0x129c00580030d4e 0xbc40d384a9061e 0x14ea190c44b18b2 0xda62438611043e)) (q (w 0xc8428b82e705f2 0x1a745da81a7094e 0x112c62c82f10d4e 0x1c3c61b8bb4834f) (w 0x128c25382e7090e 0x1a7428b8207143e 0x2c001844b0d4e 0xd440d38c5905e2))))) (q (q (q (q (w 0x69e62c844b034e 0x129c17382ef158d 0xc353869d0952 0x69c1b6850705e2) (w 0x69e1788c5b0896 0xbc6259848505cd 0x1a5217cc4d10d29 0x18c42db432198a6)) (q (w 0x14101818c8c63 0x128a318c47d0c62 0x2b1e2258c5d18ca 0x30ce0c38c37040d) (w 0xb74291850305f2 0x69c414847d091e 0x2b1c25384c90d5a 0xbe62258c5d0946))) (q (q (w 0x121c173851706a1 0x317425381a71052 0x30de34e86a70896 0x1a64318804313f5) (w 0xdbc3518c370402 0xdb42808c33069a 0x121c1738517118e 0x1a9c34e84c905f2)) (q (w 0x128c0d3847d1052 0x317425482ff094e 0x2ed217ccac70896 0x317417c834d9732) (w 0x31741a642f98896 0x145c596434d8896 0x121c173463185ba 0x2ed425c8631147a)))) (q (q (q (w 0x1a9c34e80730a02 0x129c25181a71052 0xd3417c844b18ba 0x2ed425c852285f3) (w 0x140c1b682e7090e 0x317425184a705f2 0x1a7422581a71052 0x10c08641a78d4e)) (q (w 0xd361248af885f3 0x1c02318c249044d 0xe8432649319262 0xd0459549fb8e96) (w 0x30ce0e684e8958f 0x196a61bc2490a75 0x1f5262bc39d0742 0x315e62b8667073e))) (q (q (w 0x31663d283a50cad 0x316e27e80730419 0x315e62b8c590f65 0x1e3262ccc0b0fa9) (w 0x2e3a62ec655073e 0x1512630cc5d0662 0xe7c3304c638c2a 0xcc43314c658f9e)) (q (w 0x2d8c1cf8c5d18d3 0x31b44c087a498db 0x79414c82b898db 0x31c601e81dc98df) (w 0x832639c1e51769 0x31d6115822700d6 0x218263bcc330541 0x31c40f04861835a))))))) (q (q (q (q (q (q (w 0x31e60f58bb498e3 0xd0458a8b1109f1 0x31ee1268a249623 0x2482493c0b1124d) (w 0x75413849218092 0x11741e5853498fb 0xf2e16f846105ca 0x11322ccc5990bb1)) (q (w 0xb3c036444d85a2 0x131e22f84c680db 0x26c22ecc4dd10d1 0x14642064869859e) (w 0x52626e8148881b 0x3002360c0110d81 0x116c30949b1816e 0x18ce16786328c27))) (q (q (w 0xbc2569c2df15a5 0x247c51e42f188be 0xd1e1638346947b 0x2c0254dc0051535) (w 0xb142eb4b0188b2 0x1bfe16a86fe8baf 0x13e027800300a1 0x128425180450621)) (q (w 0x1b060bd86c080a3 0x1bfa5b3c00b16cd 0x1d045d146ff85b6 0x2e8e0c28a448e83) (w 0x210a600c2891281 0xbd2421c3810a16 0x286e414844b1436 0x2e9e1fa80e1174d)))) (q (q (q (w 0xae2085c0030215 0x2e944154c7f84a6 0x13ac274845d039a 0x320e199867a9903) (w 0x77463881c50369 0x251e16d8946836b 0xb8c642c45f00a1 0x268a644c45b190f)) (q (w 0x140c749a39042 0x117c273418f841a 0x6d42744c8b88ba 0x12364a3848c991b) (w 0x251e05882030459 0x123a647c041151d 0x50a648c4790c22 0x324e02481df0082))) (q (q (w 0x128c25080450361 0x325e1bd8080992b 0x5aa64cc4830a6d 0x132205ac0b5030a) (w 0x21aa64dc4a3094e 0x2db264ec3ed158e 0x2e6c0068c9f8022 0x180a650c1e502f6)) (q (w 0x1f9c003800d0022 0x2f3e5e7847c9947 0x3296004843310fd 0x1f4c3db8b150f49) (w 0x32a618283da994f 0x32ae3d8850b0f69 0x772656c4bf09d1 0x224c2a34caf8342))))) (q (q (q (q (w 0x4640ac489394ba 0x32060e88c809963 0xd32659c28b1749 0x1a4137434d83d6) (w 0x32de62386a4996b 0x13a265cc0af0451 0x8045e14cbb8962 0x32fe25f8556997b)) (q (w 0x330625f851d15ed 0x2a02661c1c504d9 0x1faa540c0df07f2 0x33163f387e30a16) (w 0x180c44a850b0ba1 0x3314003800d0022 0x1ff419a879c998b 0x340088170998f))) (q (q (w 0x5aa664c45b000e 0x5ec0068ccb8022 0x333e0f28af8999b 0x1ff2668c61509ed) (w 0x412669c8010a16 0x10e54582710086 0x2eba66ac08d1629 0xb5c3384cd78356)) (q (w 0x128a66cc2d1059a 0xa443604cdb889e 0x337e139827119bb 0x80438180230451) (w 0x338e19986a499c3 0x2ed2672c3a11629 0x741154ce78526 0x8042904ce9803e)))) (q (q (q (w 0x9cc01d899899d7 0x33be0c281e299db 0x31c2676cced04d9 0x1a41394cf1838e) (w 0x33d60ff822919e7 0x33de64d81cb0945 0x8a2246c48d09d5 0x61c1134cf98166)) (q (w 0x33f6360822899f7 0x151a30ac6150b69 0x16d2535c3d714d6 0x30da43dc43b10f6) (w 0x13343544b299652 0x33fe1458bb4986f 0x14ea680c101151d 0x20ca681c537164e))) (q (q (w 0x20ce11c83a10122 0x13d2682c1f70431 0x93c29c4c6398c6 0xab444385b49a0f) (w 0x340088646910f 0x191e32e80070cba 0x4400680070029 0x1c0b64d098fb6)) (q (w 0x34360bd8d0b8022 0x1e3a687ccc91785 0x1c3644d11885e 0x344e3ca8011001a) (w 0x1be425884d70f01 0x345e4cf86d49a2b 0x1fb268acd150aa5 0x19fa68cc4db09ae)))))) (q (q (q (q (q (w 0x4c442b8d1b81ba 0x347e26b8d089a3b 0x2fea690ca110c99 0x14f44d680d709ae) (w 0x117c25884bd09c6 0xae44708d150aa6 0x2fee241870e8a7b 0x20ac0b689851a3d)) (q (w 0x5ec008800d000e 0x238429e84611992 0x20aa29ec2b903d6 0x34245a8c4d716a2) (w 0x5ac664816d130a 0x2dec008800d000e 0x14f414c817b0a4a 0x117422f84e48a7b))) (q (q (w 0x347e28a85369a2b 0x348e3c883050f6d 0x2d4268dc0e91a35 0x34240bd816b02da) (w 0x12fc0068011000e 0x27c25a8c45f0962 0x136c2e649f1860a 0x349e14785529a4b)) (q (w 0x1c694c4db0fb1 0x34a40064d259a4a 0x34a40084d259a4a 0x9240e88bfb1a4a) (w 0x2e92692c53d1992 0x34ae0f48d299916 0x34966928d2d9056 0x34be0be819703b9)))) (q (q (q (w 0x34c632b86df0e39 0x34ce04e808b0cad 0x7ac29e8c030aa5 0x14f65a88d250532) (w 0x3400880070da9 0x384074866a96a3 0x349606f86749807 0x193434c808d0e71)) (q (w 0x192c046871c9a6b 0x1f2c5a84d379a66 0x4400385cc96a3 0x174269cc7d9001a) (w 0xe845084d3b8022 0x3c009810c9a7b 0x350604e821a9a7f 0x2f926a1c0dd15dd))) (q (q (w 0x6944244be5834a 0x351e0e381dc9a8b 0x97412f802f02c9 0x352e19384c89a93) (w 0x1c046a6c4dd0f21 0x354625588e49a9f 0x29726a9c4dd0e01 0x24740978d5593ba)) (q (w 0x27be3db89ef0d02 0x25ca5bcc34116f1 0x1f424b9c4cd09b6 0x1f3c49a84cb11c2) (w 0x14442d086209aaf 0x2aaa0fdc20f03f6 0x16862a3843b0a12 0x2aae230845d0a69))))) (q (q (q (q (w 0x1e6241ac83510b9 0x356e26e8d5989ae 0x7726aec00b040d 0x28f26afc26d043e) (w 0x28f616882cf05b2 0x224e14483f91125 0x2d26b0c2010a09 0xf6205ac921124e)) (q (w 0x20744ec4921963e 0x1eb426587ae924f 0x358e0c38c3c963f 0x172a6b2c58510ad) (w 0xfec2e74d6787f6 0xc3c2544d6987fe 0x359e1ff8d669ad7 0x8aa6b6c31d0a85))) (q (q (w 0x31d26b7c18b0156 0x5cc0c14d7189de 0x7dc5be80191a92 0x5ce2d686db1a0a) (w 0x2d2a676c1a919d9 0x1a826a4c7b11956 0x164c0c14d738262 0x164e0d088e48307)) (q (w 0x35d64be81ad03bd 0x1a826bbcb85179d 0x74a6bcc7a301d2 0x13543c641d382fa) (w 0x35f61e285389af7 0x35ec3d681a10d99 0x360626987aa9aff 0x2d626c1c1e70d99)))) (q (q (q (w 0x271c3c64d85896a 0x239436684b51b0f 0x182a6c4c7ad1236 0x352400c816901c6) (w 0x24fc42d8d0504be 0x1b2c3b586db0b5a 0x1ec40fb827d0a7e 0x1d4c3d988bb14ce)) (q (w 0x165c0b9460b8e3a 0xbe01785610b2a 0x97412f80190126 0x1b6c2d682171a0a) (w 0x1b2c3b5894903ee 0x246c23187b104fa 0x12cc18584a482e7 0x14ec1f98acd0f46))) (q (q (w 0x1db43d484831112 0x1656267878c8ac3 0x158613e85611b0d 0xf1429d859511e9) (w 0x8d432b85610f4a 0x118c3058173045e 0x1c743d687531236 0x5ce0e88d890d42)) (q (w 0x5ca2b0c4ab0de5 0x5ce39c8d7f1af6 0x165e13e8d6512bd 0x97c2d9856910ad) (w 0x2502533c0e90c17 0x1e8c28487a507e6 0x112c2188503085a 0x14ea6a4c27d1236)))))))) (q (q (q (q (q (q (q (w 0x133c22588f51596 0x22ec3c6891b09b2 0x1d4c3b68d49045e 0x16400c802e9a93) (w 0x34145be825f04ba 0xaac2dc86db0b5a 0x22243d7401983ee 0x1e8c3d284cf07e6)) (q (w 0x22ec218842d0f1a 0x1c74365876b0032 0x246c231875304fa 0x7443d68d490f62) (w 0x3b40a140199af6 0xdb41ac402f8142 0xccc3d240598a0e 0x8726bfc78d1a93))) (q (q (w 0x6439c4d8982fa 0x22246c3401982e6 0x9f43d183f31236 0xdb417884ea9b17) (w 0x1ebc22588e503d2 0x1e3426a84cf0f5a 0x161c2d78261032e 0x246c074876d10ae)) (q (w 0x12a26c6c6a10f46 0xd541f2887f035a 0x112c0f48507185e 0x135426787ad0f5e) (w 0x1ce46c6878d1236 0x7a415e4d8d8032 0x10d426781550f5e 0x12bc2544d8f8f1a)))) (q (q (q (w 0x30bc1aa83e5179e 0x1ebc22581e90a0e 0x246c26a84cf0f5a 0x9fc33e8d8f0f1a) (w 0x1db43d48d8d04ea 0x29aa1aac0190e72 0x1b32257c8c511ce 0x54415e8a6b852e)) (q (w 0x363e2c681309b1b 0xcac18b833f0bad 0x27fc1eb80330932 0x161c2d788e704c6) (w 0x7dc3d383f310ae 0x182a6c8c0e90e3a 0x1ce4074871d03ee 0x364e0f286cc8c17))) (q (q (w 0x19f40aa8d95857a 0x1e94305827504fe 0x1e2305c7391b22 0x1434287831d00a6) (w 0x151c2a48111025e 0x16cc31e85810ad2 0x374201825f1b1e 0x1dac05f8d8d0cfa)) (q (w 0x34bc10e40798f4e 0x16242d7856704ba 0x195c69b88630b0e 0x1e638e81f700f2) (w 0x364c03c84290f49 0x1ec430587a30e72 0xc762ad87a480f3 0xae46c6822f1a61))))) (q (q (q (q (w 0x1ce438e87b103ee 0x1434214831c8a1b 0x1e413a827f0cfa 0x1ec439c860b0f46) (w 0x14366c98d8c80f3 0x641aa80790d41 0xd5659d826080f3 0x143e07484290f45)) (q (w 0xaf22adcd930031 0x1ebc0a58d8d18ee 0x134c47a460b8b2a 0x23843d684e704a6) (w 0x1b340e081a1038a 0x4ec0ef876b8f5e 0x2fe259dc60b0b2a 0x1dac12981cd188a))) (q (q (w 0xaf415f87af0d9a 0x14fc2ca860b1676 0x662ad80790032 0x1e342678d830f5d) (w 0x156e06e894a80f3 0x1eb2305c0990ab1 0x12542a481971aa2 0x16ec2d688c504ba)) (q (w 0x246c45d82ab0b72 0xfcc3a9827d1b16 0x1e9224ac4310f46 0x1ce40fa8495085a) (w 0x6410481730032 0x3742018b7482e7 0x29ac15c449584fe 0x1c7418e85a7045e)))) (q (q (q (w 0x19f42868d37086e 0x640fa86a1092a 0x4ba18ec1730e72 0x365413a850f0c72) (w 0x1ce428681551a6e 0x1a840b9801903ea 0x277a0b9c31d0f4a 0x19f413f86a101ba)) (q (w 0x640fa873902e6 0x5ce2168d7e8033 0xab43a940198032 0x14366bd87ac863b) (w 0x12e42c9450f8962 0x132c26687ad0f56 0x1e43668cad0f5e 0x110a2c9c0190f6a))) (q (q (w 0x9ec5a4476b93e6 0x15fc06e81129297 0x3744a549df8b76 0x27de4ee89f694d7) (w 0xa9a0c8c01f0321 0xfd459542a7901e 0x2cee6258586901f 0x2c7a5fcc3c50885)) (q (w 0x1ed436681e715d6 0x361c65686cc9897 0x6462580190f6a 0x7dc2ad86a09897) (w 0x1d4c13d871d0f62 0x1ce42c98c4b0cfa 0x312e0a984428ab7 0x1ce40fb85930f61)))))) (q (q (q (q (q (w 0x299c3d145938e3a 0xc72533c6a10822 0x1a84533867d13be 0x3a4530431d87da) (w 0x10ec19f83a693bf 0x161447385fb07ae 0x233c3d888570b0e 0x8cc1e381750b92)) (q (w 0x1e9c11788bb046e 0x3a405f871d0d96 0x1e944ef82af0ea6 0x1044486841b0f46) (w 0x9e413d82770cfa 0x1d4c3b687a9063a 0xaba13bc3ed0d42 0x8d420887a313be))) (q (q (w 0x37431c8d4284f3 0x195c13c867d04f6 0x1ce42c9855b04ee 0x1d4c00c87b50e3a) (w 0x70414f42778d42 0xc7628a855484f3 0x1b320b9c17304ed 0x143c4e342778532)) (q (w 0x1e3413b8557067f 0xe9e0b980190f6a 0x35fc21f82770579 0x643da83a71b26) (w 0x13743c6401982e6 0x6413bc6fd02e7 0x24ac19282e68033 0x24c30543a789d2)))) (q (q (q (w 0x156e0f58a848a1f 0x81a1eec44b07b9 0x14642aa407380e6 0x172640d861c8b27) (w 0xe9a305cd370d41 0x65c2b143a786e2 0x271e2258bce8e3b 0x12924efc1a10949)) (q (w 0x2b22533c1bf0396 0x2b2627484eb0982 0x2d7263bc08510ed 0x61c5b5822718e2) (w 0x30c66388c3096bb 0x34a698c44709f1 0x12fc3794d51810a 0x121c1e3853a9b0f))) (q (q (w 0x10a46bc4d8b8496 0x16142168d73085a 0x1d4c39c896b0b72 0x1e8a6b9c7b51afe) (w 0x80c4e84d659aca 0x257c6b2873893a3 0x10a421686a10ea6 0xcfc3c64d659afe)) (q (w 0x9ec33e841b0aae 0x35cc6bf87530e72 0x299a19fcd6504ea 0x2cf43d04d65807e) (w 0x35c48884dd0cf6 0x1fe426a879e9ae7 0x215449187ec9af3 0x248e11b82aa90ab))))) (q (q (q (q (w 0x36363fb84d50f39 0x363e3a884d50eb9 0x2cf415782370ce5 0x10ec30285c11b1e) (w 0x1d944bf87309b23 0x9c40d58d791b22 0x18142e08beb0546 0x302a6c8cd730876)) (q (w 0x24dc6c88d93873a 0x5ec05a4d918862 0x13743d040b597d6 0x24c426e879e9b2b) (w 0x24c61be8d73073a 0x2fac05a82a318f9 0x4e46c8822b1262 0x2d60ad813b026e))) (q (q (w 0x24c640283f30f89 0x10d263ecab30d35 0x11fc3bc4d9786fa 0x36661f9882e8ef3) (w 0x311a6cdc0fb0869 0x36762dc85851566 0x2cbc6ce897f1791 0x368611b8a7c9b3f)) (q (w 0x13da6cfcd9f1815 0x16345594da38682 0x8dc6ce82ae9b4b 0x2d40a28d9e9b3b) (w 0x36a60ce86c09b4f 0x8ac0c2810919be 0x4cc06c80850452 0x74a084c9290262)))) (q (q (q (w 0x214138822b032e 0x4c4099827501b2 0x17042cd858d055a 0x6c26d82ec83a7) (w 0x142c2a0805d10ee 0x11fc2ee85d30a4e 0x5200dc2d30abe 0x157e2e6805d89a6)) (q (w 0x15ec36b87770ab9 0xb40d480eb19be 0x4cc084809b012a 0xf4c08782570262) (w 0x6a436440eb81f6 0x1da4618818519be 0x3ec49483330f2a 0x1e4c3b3801a8213))) (q (q (w 0xfec199898109d6 0x1814317843b07fe 0x42406b81d30bce 0x2f246cb8c4707a6) (w 0x614618401b9816 0x6c5ef41098012 0xfee0d48ac08037 0x1e6c1ffc1e71a25)) (q (w 0x34622aec3390666 0x62c0df81cb19b6 0x3384055822b03da 0x904551457b81ae) (w 0x16e415782ad047a 0x1b4401689e90b0a 0x1f146b48d670af6 0x24a43dc876f0d9e))))))) (q (q (q (q (q (q (w 0x6fc66f402d87e6 0x3ec3ca857b83da 0x181421d8333005a 0x157462380d703a6) (w 0x6e5e48bdf0036 0x6a016c0310bad 0x15760a28da71b26 0x150421d40b5816a)) (q (w 0x16e42fd852b0556 0x15062c485851042 0x4ec0a281371b21 0x30ac3f1459b9b3e) (w 0x2c5c0bd8cc916da 0xccc68945d39a1a 0x17760ee819d0baf 0xa440ed81a90ba5))) (q (q (w 0x614137827304ea 0x174e11785dd043e 0x1506117854115fa 0x109c2e881e70ff9) (w 0x3d413945dd95d2 0x177410f818503aa 0x10ec19c850b07e6 0x16fc41086010a56)) (q (w 0x8bc12b82af0b7a 0x150408b8bb28bbb 0x1e6a2a0c5dd0ba6 0xce423f833314b6) (w 0xabc2de88210a5a 0x15060ad822f0a82 0x2e940ce82911abd 0x340b5822c8ba7)))) (q (q (q (w 0x1b040bd8011000e 0x79c19c88008bbb 0x13aa2e9c7eb0ba6 0x36423f88010af6) (w 0x2084098852d0672 0xabc2dc85bd0b0a 0x1fac35985dd0ba6 0x56c117839d0a82)) (q (w 0x6746cd8cde8a83 0x1b5e0e181248ba7 0x4c406c876f99be 0xa4415785b90b0a) (w 0x15043f386b11946 0x1dba3bbc15b045e 0x36643aa476f8522 0x1dbc06c80fb0262))) (q (q (w 0x1d943b18bbb073a 0x56c3bb87590d36 0x1fae6c9843a8eef 0xabc3b1839d1ae5) (w 0x2fac3f586050b82 0x10c409b89370bae 0x8bc3bb813b028a 0x2d42cd80c70186)) (q (w 0x9cc0e082a2816b 0xcec6b0459b84de 0x27a60e282708eef 0x16145594a5b839a) (w 0x9d41558aa38b72 0x1b940fa86a504de 0x207640e8a2a8dcb 0x1c842ef86e501b2))))) (q (q (q (q (w 0x2d42372c7570d4a 0x35a560c26f0522 0x1edc3c884dd01d6 0x3ae49f84f70682) (w 0x15bc099809b0055 0x2d42015c28702ea 0x15be3e580c70ede 0x2fc120802b12bd)) (q (w 0x16e411e86d30f92 0x8043e9850b01d6 0x16e41578ac103ea 0x1f4c28581f501d6) (w 0x2f3a015cac10402 0x1f3442380eb830e 0x1e4426e84d901ae 0x161c30b84f5088a))) (q (q (w 0x1f4c285856f0056 0xdf456081f50402 0x1d5c0a286a50faa 0x13dc0e9861c8057) (w 0x1f4c380850b0682 0x8a4670884703ea 0x2984157423d8156 0x8f42b7c22f0483)) (q (w 0x3cc07d86d50f6e 0x1b9401580d901ee 0x1f543ab81450d4a 0x2392015c0b50fae) (w 0x1f343e784ab0356 0x136426a854901ae 0x142c46287d309ba 0x177c4f389410b76)))) (q (q (q (w 0x8f63ab82890faa 0x142c1a08cd10b69 0x166c0fa82010fa6 0x1e4449b87b7047a) (w 0x56c1448431026e 0x1f543ab802b0d02 0xf32015c0b50fae 0x23142d040b59566)) (q (w 0x8f62c285fb0b0e 0xb0e16182c7070d 0xa4405ac8130169 0x3462163c26f04ea) (w 0x13ec2d0c92d17f6 0x1fc29c85210dcb 0x70c06b81250192 0xa44138819d034a))) (q (q (w 0x2d601582c7016a 0x1b023e4c3951465 0x29860158a33924a 0x1f429c86e50415) (w 0x70c06b81250192 0xb1c530819d034a 0x2d413a82710056 0x35c26b8728816b)) (q (w 0x10ea163c19d034a 0x1c07a46e59ad2 0x162530c92504ae 0xf5c1a085d11992) (w 0x3641be8a6107e6 0x34622e8c0fb01e6 0x69406b892d188a 0x17440ce81c5037e)))))) (q (q (q (q (q (w 0x28ac2c388e704da 0x35b42e745d181b2 0xe5c28883971ad2 0x1ee42b286210dca) (w 0x150c22b88788c43 0x10ec18b83971602 0xa1c31083f313fe 0x58c0c98231055a)) (q (w 0x82c10e821909de 0x3cc29285d103ea 0x161c46288e701f6 0x16142fd85b90ace) (w 0x28ac2c488a90586 0x58e08b809d01b2 0x150c19e849313c9 0x239c46289ff07ae))) (q (q (w 0x4bc2c383370672 0xa1c11e419387e6 0x64e1f9812f0326 0xc5429c85091aa2) (w 0x58c39187170e3e 0x2d406c80fb022a 0x136c06b40b58056 0x1ab40d38c3682c7)) (q (w 0x135c355423191fe 0x6740d280d7050f 0x115e26b80d68587 0x14dc29d81a7164d) (w 0xac4838917120a 0x28aa05ac145016a 0x10ea2e8c09d140e 0x4bc310c3d706fe)))) (q (q (q (w 0x16fc2c280f90c02 0x1c7c1f982af0b72 0x1c5e06c81f50ba2 0x2074163c2c70799) (w 0x45c06c871704da 0x2742b6471781f6 0xa4415583cd0b72 0xb8c023456d84ea)) (q (w 0x4940e180370d82 0x15b60fa856d04e2 0xa441558aa30799 0x1c5c2b6826f04ea) (w 0x180431082188adb 0x16e42df86db01f2 0xb0c13681f5055e 0x36407d86a307e6))) (q (q (w 0x1b5c13846218522 0x1a5c5da82910c42 0x2d411780c70ada 0x135c3fd40b5828a) (w 0x9d45c840c781ae 0x188613a88768adb 0x1ef205ac0b517bd 0x8ac06b818b09b6)) (q (w 0x24a436880ab108e 0x1f8458081928daf 0xcf41a0837f066e 0x27fc1eb843b058a) (w 0x8f447385fb0506 0xfcc29285870b0a 0x80406c824b0dae 0x14240c9437f95fa))))) (q (q (q (q (w 0x14e407a82c10a9a 0x8a404280c50156 0x36407b80fb06fe 0x3d6125892904ae) (w 0x35c0d2818b1a31 0x211c003822b19be 0x1dbc36041938156 0x92c49285390192)) (q (w 0xdfe3b780068193 0xde13880370249 0xda2a6c3f30a8d 0xdfc0b786d799ba) (w 0x32467582d900fe 0x1c5e1258929124a 0xa44055800d1759 0x1c5c139826f0452))) (q (q (w 0x92c494892501ea 0x8aa07ac0b50056 0x3dc2db80ab1872 0xa445da47179252) (w 0xdfc2db80370edf 0x5140648ceb00fe 0xde1258929124a 0x1c5c01b876f04dd)) (q (w 0x2d4125814501ea 0x136c3f940378056 0x8ac06b818b01eb 0x3dc44a80ab108e) (w 0x225238bc24b1252 0x33ac03f837f0dae 0x92c49489250192 0x9bc14886ee8193)))) (q (q (q (w 0x2d401b87170192 0x112c25340378056 0x326144867a816b 0x13543f9844b0ff5) (w 0x6ac388437f89b2 0x1b5e26a84dd0ff6 0x1c4648381a71209 0xdc38bc13702b5)) (q (w 0x6ac15182708edf 0x13f427f83508fc3 0x20760fa89ba89ff 0x21e601b812902b5) (w 0x35c48bcbeb0d81 0x19ec26e859b13cb 0x281e492866b0276 0x1e6a530cbeb1a25))) (q (q (w 0x136c26887971112 0xa2453080d71583 0x279626e89e494c3 0x24940ad813b14c2) (w 0x2b02503ca070b36 0x10c433f4a6189ba 0x10c46024ac18cd6 0xdc503802a95fb)) (q (w 0x19ea503c8790ede 0x1b024f2c68513ca 0x35c29a8beb08ba 0xa244a08a610a12) (w 0x166c0ad813b13ca 0xac503822f0196 0x2b023b7c76f006e 0x1dbc348c6910806)))))))))) (q (q (q (q (q (w 0x311201bc03710f2 0x2f7a3b7c1cd038e 0xa246414037806e 0x245c53080d690f3) (w 0x56c094813b0d22 0x1c5c43c859b124a 0x115c3ae47178496 0x279611789ba90f3)) (q (w 0x362201bc0371791 0x132c3e74a078ace 0x78c01089cc9603 0x6ac0be853b08f6) (w 0x1f443e7821d0906 0x13542b380d70f9a 0x8bc26e84d9099e 0x1e4455985a70b12))) (q (q (w 0x1a9404e837d03ea 0x188413749cd8e42 0x2744e6843501f6 0xac1be86a502b6) (w 0x188601b87210eae 0x2fac26a87e10f9d 0x4dc3c884dd01ae 0xdc310813b028a)) (q (w 0x29741a087d28c43 0x1e1c2c388e7095e 0x1f5c49b87b7123a 0x3dc66f491d8d02) (w 0x35c42386d511b6 0x24a401b87cb1a9a 0xae310802b0496 0x1e442cd89171aa5)))) (q (q (q (w 0xac0ad813b026e 0x2b72015c0370f96 0x2acc24185850f92 0x1c6c3cb879b0806) (w 0x137426d84d10cf6 0x162201bc0d71b2a 0x132c3e04621940e 0x211e47089808f93)) (q (w 0xdc1268ccf1465 0x9940ee48db82a2 0x20de63c8836922f 0x236e0a588db188d) (w 0x10ea4e6cda50c09 0x132c3cd4a07873a 0x2f7a615c4d5175b 0x30c63f58c830806))) (q (q (w 0x273661889cd165d 0x52c62388db02a2 0x8f413a884691b7 0x120c395423d97be) (w 0x2acc59748478e4e 0x2e9211ec24d047a 0x133c3458c3783d2 0x30e62928b7b0cf6)) (q (w 0x1b5c4788cb304d9 0x30e420187a1099e 0x54401b81d1047a 0x934468852516f6) (w 0xde0a58c4711b6 0x54401b89cd188d 0xd3436040378296 0x2be40df89c4847b))))) (q (q (q (w 0x236e11e89808daf 0x236a478c6d70d81 0x5aa46dc247124a 0x2344055800d02f6) (w 0x24a446d8229044e 0xac01b8247124a 0x137426d879691b7 0x23c261cc0d7139b)) (q (w 0x1f62478c13101b2 0x1dec3ca85eb09b2 0x334622d82df08ba 0x30c4302858d11e2) (w 0x20c461848f186fa 0x275a418c229010a 0x23c441849d781be 0xdc123815111b6))) (q (q (w 0x20dc15c48db8056 0x52c46d883799fe 0x236e0158037048e 0x1f440f4891711c1) (w 0x5f426e84cf01ae 0x2acc2c48567043a 0x1a94390809d0f22 0x1a940fa89e503ea)) (w 0x9178e42 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,15302230151),(6,15302230155),(8,15302230163),(10,1053922586415644778),(12,117660227911766),(13,23021416385291244785303500919986120449855201149015),(21,623989487763162264158742978647),(22,32040223946947669793529883),(23,5903674262249740066958),(27,623980117370530091627346403415),(33,65893947393870761792094364),(39,11678236815),(40,1062978719844090060),(44,8966135553199758000274),(46,1053922586415644775),(48,7969948304129337295001),(49,8117414157133615882380),(54,116009685147786),(57,116010960470195),(60,117659623874646),(90,1094503917571121322),(99,138554169999484),(100,702630266581557309),(107,1425454),(109,123623216985055448724135965),(113,123615100291544634567647238),(117,8523413693229625106566),(122,138553901154351),(124,3383643),(131,981886983952629915),(132,828762948562706567),(133,981886983818403975),(149,235847324745750),(150,3247018808625449877526),(154,190767348006934),(164,139101711220815),(175,72846045570359781772984472),(176,80273610948643),(177,1425511),(178,10994736874783114616842),(179,11289668611578937106450),(180,194620672491619),(181,873790146729820294),(182,873792345753075846),(183,873796743799586950),(184,124804368777350),(185,14362001455),(186,14905419600110310195234),(187,873793445264703622),(189,1597612),(193,14352026281799475060742),(198,8523413684433464967302),(199,8929260061856313491623),(200,126456052375695),(201,564557181985426453446840754311),(204,9150422825756194070571),(205,968384434159337639),(211,1094503917570736158),(216,837765199746654346),(217,1053937981860438154),(218,8744810635517526139046),(219,1053944579064422538),(222,7707625169460437423101979533148226),(233,130873119884330116646821919),(252,1085494518957547718),(253,36272091640008663909163026),(254,11289920815357093109778),(258,1094477525197996179),(259,102266796662930),(260,133053390700723),(261,133053122240658),(262,133053390676114),(264,14020966716625669070901),(280,133606770196510),(285,1441187618846318617),(286,75264524628581024592748723),(288,35737886253082),(315,14362722390),(316,864795044787609756),(323,128653464035358),(339,2398346976348290105366),(352,80273610948675),(353,842268249550995486),(355,102816552411190),(356,15705358563),(361,1805998431794724930),(374,1468229558850871302),(376,72846525446946367144100034),(378,117661167575174),(379,126457260597382),(380,8043694749126906568850),(388,12175328513094859710474),(392,119860459298954),(393,130307833028746),(394,14564114486),(398,1139547611231649980),(400,11678236702),(415,117660630597718),(417,2028466291749516060031442563031050),(418,284756435538809092576119111686),(419,34458075595187426402336786),(420,1085496717980950733),(422,9187564022332975931565),(424,9187577560622870315190),(426,2213875024314985824278),(427,1089990970954121427),(428,981902380739747986),(429,1103514963975757970),(430,1089990970819895442),(436,75264155684704996470218931),(438,133605831123122),(444,14832328853),(447,1135040711994867791),(448,12618090910408166268998),(453,1058470171877130378),(460,1053958323832209555),(467,8892357585753643434160),(468,19109721485375914416294164928947306530),(469,9187505488733838868674),(470,8412692696941886718105),(471,1117015867454570648),(475,1040432131049119914),(478,7626953570371634206016490371997718),(481,62476231120297846563905720427876024386),(485,1121522216330772632),(486,12215222326),(487,869298644146430006),(494,9335174031210683621558),(507,76473450479681262095704120),(509,846779546028187787),(511,132503030849614),(515,8670987639222433071242),(516,8412728729038447247554),(518,1139544312226996437),(530,1135030266232520860),(531,1094477526070509718),(548,1058442130840871051),(550,16242262243),(551,16242229475),(552,136355885244595),(553,136355885326525),(555,1425515),(576,1621357445551800360),(581,76171514204273412019093688),(582,623996742093045890855978008748),(583,136355549880520),(586,4612122900030191558685),(589,227052842377241),(595,129207784546474),(599,1032515441575152628765896966170),(605,226507516026905),(609,1139531665762648237),(610,9335151511563211866284),(611,1135037413930541228),(612,1135039063399170220),(639,9187573052623585460403),(646,15705227350),(647,117570471175457090184601610),(648,13724918087124272185396),(649,139102986313901),(654,1117027414004564156),(655,136355885498580),(656,138554908754132),(657,138555110105300),(663,15436529718),(670,139104932995265),(672,188591443028305877281226561947036681640339270225551425),(678,14020088509750865256508),(680,139104597278893),(684,14351864145614343323654),(685,132506923311277),(686,343045836467910480280272577268737569988695),(687,1053968766440915078),(688,136905372786797),(689,562985691508981786),(690,15089887040847405711394),(691,3449143),(692,3514655),(693,3547451),(694,851228162691358751),(695,101709187899418),(699,3449113),(700,3547417),(701,68915856110028616201642138),(703,3416349),(704,3514653),(705,3547421),(706,3383583),(709,23018872888),(710,3547423),(711,3187043),(712,846779546028261515),(713,1139544311153205436),(714,14362222678),(715,562999985562935327),(716,2711851),(717,9298023807094353002650),(718,3186995),(719,14757656497436332810258),(720,9187532515277190578223),(721,2892087),(723,252231819058208790),(725,3547447),(726,3383611),(727,3416379),(730,14020088512500852293692),(731,711649014735487006),(736,3547457),(737,3187015),(738,247613398103490317664657686534),(739,1787984033285242946),(740,24897921080),(741,1824012830304206914),(742,1035908187906162790),(743,1837523629186318402),(744,3209985700644520189978),(745,564568365656080557484669124765),(746,626472924218563573681246240962),(747,1409121),(748,136904835448911),(749,4243165518152600313935),(750,125356607897750),(751,9150593972441799458873),(753,34760196396652087829258262),(754,3514711),(756,1080944184179867760),(757,8560329705974331408578),(758,23287029786),(760,3514715),(764,702641815480746012),(768,3514721),(769,1116972981198831736),(771,139101174456492),(772,1062978719844114637),(773,7896026205551489368087),(776,127008761258150),(777,1090000867430719627),(778,13688047119174080364604),(779,3416435),(780,3449203),(784,1292624905967648790),(785,15906209927),(787,37783396497499936803749944),(788,207262304403512),(789,23287308348),(792,1121502422369714342),(793,69823509818040105039192202),(795,209463475404888),(796,1292566082363998234),(799,133604756594739),(803,11543969816),(823,837771247530205330),(824,76171182131347189529133243),(840,9297861643417470869534),(841,9003105606939157643476),(858,1058449279075852442),(859,1135039612953878729),(860,869298644482179126),(862,837749804301860922),(863,864771402066083904),(864,15302287532),(865,10551947485560669724697),(866,1441187618846343197),(868,80273610948686),(870,14362706006),(872,981864992377716826),(874,1008886590141939808),(875,869297544769151130),(876,132505983885488),(877,3383607),(879,252231819058208793),(880,539798683541831705747122258066),(882,123323420671525002857349186),(883,4464634531228745654297),(885,157236001497113),(887,16912842876),(889,136905372827879),(895,9335142504913780293833),(897,1094477526137757862),(899,1139547611097555175),(900,1121502422705299632),(901,1139544861915447469),(903,1044962122311057582),(904,16308748318),(907,2810232853474590338209544575024520645378318401),(910,770184260119650330),(914,76171292834334579537576138),(928,12483657786),(949,68917073743771113484451993),(951,1121528813870096557),(955,1099011912292032595),(956,1292661194280861752),(963,10551947485560401289245),(996,131956025942106),(1008,623992811276126011666770133146),(1013,1585403414786572375),(1027,136355549806712),(1028,1884273),(1029,16108011694),(1030,2629919),(1031,12765583798204147130397),(1032,1747451636638908482),(1033,19260776508),(1034,9150666047626010173529),(1035,1288079525166702614),(1036,86447346669393529881427990),(1037,29058670648),(1038,806192165813674015),(1039,102816283074587),(1040,3449209),(1041,544992735422586936),(1042,1445722008624889912),(1043,544999333566095416),(1044,1094503917638443206),(1045,11678351406),(1046,4464634536726975152184),(1047,157786428899416),(1048,5111781293997046507781479111254047),(1049,4464580488031405129753),(1050,37782916774043986845720632),(1051,7121285486747878957086),(1052,28186255416),(1053,601707171482019217629267410998),(1054,4464580488581832212536),(1055,15839617219),(1056,100615380738099),(1057,309521584070549424160954171448),(1058,1058448728514674830),(1059,9187527987483609186358),(1060,1094478076094898346),(1061,8855419025868775497821),(1062,10551947485560669921311),(1063,8670739917045080899614),(1064,131953878376506),(1065,131956429242426),(1066,16108044518),(1067,157236270161951),(1068,8965991420966902775942),(1069,11437526296992653131814),(1070,1441220604597854264),(1071,76473708761179824573751496),(1072,1062978716488294539),(1073,157233854013465),(1074,139104596893867),(1075,8412728729037172129949),(1076,1026942225236975816),(1077,8154325639884241059904),(1078,139104396075240),(1079,1044962122311065775),(1080,1121523864993988761),(1081,1139547611231568050),(1082,1139543212648317130),(1083,35738154688534),(1084,128655746777152),(1085,37783396492990289057349692),(1086,1139513522008596634),(1087,963850593868234838),(1088,972865490711117881),(1089,132506721984687),(1090,2892097),(1091,4612231017210392879164),(1092,75264524642054433703206972),(1093,190771777732696),(1094,2842939),(1095,2580767),(1096,8264992611671437213754),(1097,37783211917454912755327005),(1098,1134987379708313724),(1099,9335079445721964413122),(1100,1139531664957218976),(1101,36574286156372784414244886),(1102,4464634531777360658488),(1103,2629943),(1104,1414228693312036890),(1105,2810167),(1106,1292563883072208918),(1107,16980418780),(1108,3449175),(1109,2810143),(1110,3579060201952221806617),(1111,3383639),(1112,3088727),(1113,2547999),(1114,819735405792378934),(1115,869298093920985248),(1116,1139516820342284448),(1117,9150548936445525671993),(1118,1040432131183337622),(1119,9335079443522806939842),(1120,9150593984536427307062),(1121,2892119),(1122,3416445),(1123,133605831188693),(1124,16980418748),(1125,16107421726),(1126,16107700288),(1127,1139547611231617208),(1128,869297544769192109),(1129,1121515066820493479),(1130,133606032556210),(1131,103366643826827),(1132,436899747295928380),(1133,623989487763139731866417635415),(1134,1058448728581857446),(1135,1062978718233223343),(1136,1085473625686343855),(1137,1139547611231699122),(1138,1094504467595583658),(1139,3416411),(1140,2842967),(1141,1094503917571162290),(1142,170976138706966),(1143,238046348001302),(1144,41875712382707934846166880568960802847),(1145,1139547611231748312),(1146,9187528005075795230806),(1147,1085473625686253728),(1148,1139543209829310624),(1149,396364600662286361),(1150,16108011715),(1151,131957100101662),(1152,1044962120432017583),(1153,1040432130981970062),(1154,15436333086),(1155,15704768542),(1156,1134992872366907451),(1157,8929061886975671803965),(1158,9335079443521531822237),(1159,9298212941231439749181),(1160,12886327360),(1161,15503745190),(1162,35737886253078),(1163,554655475170548806128935632983),(1164,1085496718383251629),(1165,15436791894),(1166,41875225666771728053860081831801970719),(1167,16309330130),(1168,27808651491857247890653210),(1169,1441218405574606903),(1170,16711983288),(1171,3210026233589647228953),(1172,842274297670213779),(1173,132505715417264),(1174,16108044462),(1175,247615514018881117781284241414),(1176,9298276025712023183453),(1177,128657893621807),(1178,128657894260832),(1179,1135030266030686301),(1180,129206173802669),(1181,16174678121),(1182,292764765796057110),(1183,3383667),(1184,4612208486566060326968),(1185,3039543),(1186,103366643761203),(1187,1094475325906346131),(1188,226503757889592),(1189,292766413452714010),(1190,2398346977999235465242),(1191,8633918497494601515146),(1192,9150454358654328242328),(1193,13872496542762679066649),(1194,9298275992726473170974),(1195,102816283836477),(1196,3088755),(1197,1670866251771428886),(1198,16174129257),(1199,27649384508),(1200,226507784462365),(1201,9150639008432972570679),(1202,13651153631026661179442),(1203,21139824700),(1204,8633913992245169733770),(1205,175930249584699),(1206,4612231017210325770269),(1207,1116976274834137143),(1208,1544765462205054998),(1209,8265010643116403515488),(1210,3121467),(1211,129207784136843),(1212,74961665682618988334882871),(1213,131956428505167),(1214,129207784038539),(1215,175929981149239),(1216,1966177),(1217,1589837195895308344),(1218,1139543212648317098),(1219,1058448728581857422),(1220,139102985822269),(1221,1058449279075868826),(1222,7084261359569871495198),(1223,1966304),(1224,2066283061724846440470),(1225,4464359791307088150553),(1226,7121240445803802927134),(1227,139100838338653),(1228,103915594293390),(1229,11585073225236054728730),(1230,132506990731465),(1231,80273610948705),(1232,1134973634403524686),(1233,1896143544348508216),(1234,9150449786876590481433),(1235,131954280882240),(1236,7084252354570109820987),(1237,9150670557827942875336),(1238,9187505493132019597506),(1239,37783396492985340583673906),(1240,968374537145409671),(1241,4612122917624928018491),(1242,13872496542762007986201),(1243,113643639274792352479641625),(1244,75264635363109006095352008),(1245,391843957598208031),(1246,8486326530506415587462),(1247,9298280542513307254996),(1248,131956025802831),(1249,1094477526070542490),(1250,869297544030929050),(1251,8966176092743229816966),(1252,139104060407869),(1253,1094503917571219669),(1254,1884207),(1255,12618009843415447429145),(1256,1094498968963309715),(1257,1085463729074946190),(1258,75264524642054433703206971),(1259,29319845736440266727071766),(1260,1288077324264357913),(1261,1094498968359362743),(1262,2842911),(1263,1062978718233125037),(1264,23287308344),(1265,26296350451642499535708185),(1267,1441220604597829661),(1268,1067456478330593434),(1269,819742551074037814),(1270,136905372786864),(1271,304929226139016576796496940768671167668246),(1272,32342160285471893740576790),(1273,8412728726838417309849),(1274,157788039290905),(1275,86744375574962615928217629),(1276,9298244509318241878237),(1277,9150422813659485626426),(1278,1288061931101593622),(1279,12765709902292852490266),(1280,3579082731499056414746),(1281,1099011914909311159),(1282,1396214294534086678),(1283,1585333595798208599),(1284,15033909306),(1285,1589839395724034140),(1286,131956429144110),(1287,23018594326),(1288,4243161012903637934105),(1289,3247018808627060531226),(1290,8966176086144348250251),(1291,869297544769020057),(1292,11677737006),(1293,8966176093294126874824),(1294,103366643630131),(1295,73450914385104509913620614),(1296,4612122915974116999197),(1297,1121530462130856089),(1298,1013416031648415897),(1299,1035929081647349934),(1300,74962256293719262832951494),(1301,1288077325875011610),(1302,307044495029306091031446962228),(1303,262474119589653374185372729350),(1304,8523413676186859257991),(1305,136901547155628),(1306,3579082731499056414794),(1307,1121530463808970968),(1308,1139547611231781084),(1309,12765561280205473407007),(1310,138555110088899),(1311,132506990256299),(1312,1139540462862213293),(1313,11437373169657520209951),(1314,8929061901822569136274),(1315,106114683740217),(1316,869297544366366874),(1317,132506990280809),(1318,157236269932573),(1319,101167352135815),(1320,1121530462130938039),(1321,116560246309013),(1322,131957033582792),(1323,9187573055923462799573),(1324,1022417731398590602),(1325,130304678666394),(1326,12765709898993713274909),(1327,157234122448925),(1328,9187041549242675462191),(1329,292766964886265882),(1330,8892393559566422908984),(1331,129206173704365),(1332,3039579),(1333,35738087579677),(1334,134156726722611),(1335,9150449852305653301398),(1336,10551947485558790660121),(1337,75264192600716640590872729),(1338,414381198463459354),(1339,76171514199766513923948765),(1340,869297544701911193),(1341,1139540462862344379),(1342,391848905467682847),(1343,9187573055923462873301),(1344,309521584070549423607439925273),(1345,1139543212715376813),(1346,132506923172013),(1347,34758794281953104282992662),(1348,1139544860908806301),(1349,103366643761299),(1350,8966203116541158547657),(1351,7158129430352400441490),(1352,544983389170819097),(1353,1544798451580813394),(1354,12617969311018800898073),(1355,1085473625619144864),(1356,103674724075314193145274424),(1357,8929264565456209174663),(1358,1558361475721682970),(1359,9187573052624927908041),(1360,132506990485703),(1361,176477455179807),(1362,623996742166823858302160109778),(1363,1094504467595583690),(1364,1139544311555875029),(1365,16711983320),(1366,4612208489316651565116),(1367,4464548965583463874585),(1368,1139516821147566234),(1369,157236001693727),(1370,3579078226248617910301),(1371,1585335794821431325),(1372,9335147006313780453586),(1373,73450951463264434129682626),(1374,8929066404872709161106),(1375,1139543212648243401),(1376,85767947010076),(1377,1058449279075721355),(1378,21476352065),(1379,104576326562183576145059869),(1380,75264524628591470422917293),(1381,8560329705974532849858),(1382,9187505488733100589209),(1383,1121502421899804825),(1384,623997044361412295409798979800),(1385,9298280542513911234761),(1386,616566986015765833424005963970),(1387,8486322025257252274310),(1388,9335115480016474423469),(1389,1139539913106604205),(1390,1121523865061171353),(1391,1139539913106481325),(1392,8929070911221921112234),(1393,1089974476467519658),(1394,1585335794821455960),(1395,8265136760399987286172),(1396,842273746773524627),(1397,1139539913106366621),(1398,23689961528),(1399,1288059732078313497),(1400,1094478076094898330),(1401,226503757881373),(1402,16107651130),(1403,1139544862318100653),(1404,869297544769175725),(1405,1139516821147631786),(1406,10671104090),(1407,1121502422705299616),(1408,128657893761120),(1409,1121529913046376658),(1410,616567590404861637347895853268),(1411,76473450479740094625972418),(1412,9150634522432981614804),(1413,132504104575136),(1414,616567590700050082070653157529),(1415,132506990387373),(1416,34760233285634986286137366),(1417,175926223003677),(1418,12618090910408166268950),(1419,37783396492985339442855992),(1420,73449401725068866288173190),(1421,544971291120312342),(1422,544983388029968409),(1423,131957100560470),(1424,27808651491856697866313753),(1425,72846340947973834312057026),(1426,1139544858761240749),(1427,138554908754137),(1428,76171514204269011489194167),(1429,12765561280206010277917),(1430,614091710584585833374241325254),(1431,12214607926),(1432,15033876534),(1433,15704965174),(1434,846779546028163211),(1435,131953609793590),(1436,132506990420143),(1437,1292583674616979482),(1438,563003285641371677),(1439,9150404751430072582169),(1440,1058448728716075162),(1441,1094503917571096746),(1442,14020088505352482938909),(1443,1058448728715903115),(1444,35738154688538),(1445,13651113095330338922551),(1446,1139531114798727325),(1447,1288132860071723039),(1448,15033794656),(1449,3579078226249758515226),(1450,5050894460773731803735194545209366),(1451,571996609764109550677930729494),(1452,132506990272685),(1453,1135012671898656924),(1454,8523269561548874842287),(1455,8966135548799832473746),(1456,15033311328),(1457,16107962464),(1458,1094498968963571890),(1459,8929066404873044705419),(1460,1121528813870129327),(1461,1040432681274695830),(1462,7158124910807975280774),(1463,130305819254922),(1464,6272586602631016144947),(1465,1139532216457084956),(1466,3394471157979148427290),(1467,76473561110659443088392348),(1468,111829918476942290041921591),(1469,15369437304),(1470,11437499272096421175334),(1471,129757943210096),(1472,75264635255000071962632344),(1473,76171182131347188388020378),(1474,127008760782983),(1475,1121528813870399654),(1476,1049448126262599814),(1477,9335174031210079281335),(1478,136905372827849),(1479,16107962480),(1480,391848905736118303),(1481,12617969311018801094687),(1482,131956429209654),(1483,837756402579128347),(1484,1085496717980573866),(1485,1026926829792256135),(1486,68915929924027608517173394),(1487,119861063278730),(1488,70729134154481968390389898),(1489,73146875099735434166681735),(1490,125356138160300),(1491,34760196392146838867107869),(1492,12483043386),(1493,15369764977),(1494,16107003982),(1495,7158183480145401471146),(1496,7158183480145401471149),(1497,6936818041613878280222),(1498,11544018974),(1499,9335169527061300076717),(1500,1139547061408858300),(1501,12886310976),(1502,864793944537784384),(1503,72844938756707061037490322),(1504,824256600088977543),(1505,1135043461848514738),(1506,132502963724459),(1507,72844938756707060769087634),(1508,12885696576),(1509,15033958464),(1510,102816283992218),(1511,1040455773099180166),(1512,1094503917571063974),(1513,1094503917638443174),(1514,127008760971335),(1515,9335142475223409205418),(1516,995415378779332754),(1517,6862977020473640075402),(1518,16108003425),(1519,16912449633),(1520,136355548954703),(1521,139104395583661),(1522,1139539913509134509),(1523,1139539913509036205),(1524,123157785206842),(1525,842269349196808334),(1526,1080944184179867727),(1527,85769491062812),(1528,131951865110556),(1529,1080983763846643791),(1530,9150566928848098377817),(1531,8264979100320718872634),(1532,1121520017038639257),(1533,9187564043226314096814),(1534,123159932780623),(1535,16913268860),(1536,4612208486566060294173),(1537,711654509138894875),(1538,14630527066),(1539,846779545893945483),(1540,1135026963334570077),(1541,16643981409),(1542,1135040155125456974),(1543,1139547611231781052),(1544,15033630744),(1545,6789208051429613420691),(1546,6899802946929194852494),(1547,123155503505432),(1548,6789122481387425939603),(1549,6789122482487206027411),(1550,8670987648018593210506),(1551,1058470170803527855),(1552,131951864963100),(1553,14362091606),(1554,15034171482),(1555,16107913306),(1556,1966239),(1557,1966187),(1558,123709286932626),(1559,1040455770549117063),(1560,12987642871347533324375),(1561,132503836164269),(1562,1085464828720693278),(1563,1085492867475300524),(1564,1884334),(1565,1085496717980590253),(1566,130303873360038),(1567,70729023428980979902275750),(1568,1139516821147680944),(1569,1121528814205739184),(1570,1121528814205984944),(1571,10603995166),(1572,128653464494110),(1573,1013430876934217881),(1574,1139544862318485692),(1575,12765628834750780792858),(1576,8043492053604476100638),(1577,10603585566),(1578,1094503917571219657),(1579,1117015867252736089),(1580,16644833400),(1581,134704335896755),(1582,963853889651286094),(1583,8043744303020015943879),(1584,8855446079355061280857),(1585,37783212025555599678210098),(1586,8634085116382599127127),(1587,131951999180830),(1588,1080947479962837016),(1589,6863017556168821358738),(1590,1080987070233772121),(1591,1139516820946280621),(1592,96768768655499),(1593,869292046606909470),(1594,1089973376754573478),(1595,83017490464799),(1596,1085473624947933214),(1597,1121520015226929305),(1598,10552402388157576249399),(1599,9150454358654328373400),(1600,132503836164271),(1601,10469777436),(1602,1058471821681836236),(1603,129207986045146),(1604,15772459226),(1605,16175112368),(1606,8892384588107202551974),(1607,7158129430351393734795),(1608,1117024664487215270),(1609,6494042131852153766027),(1610,8707921672960638042284),(1611,134700376170642),(1612,1121530463808970936),(1613,9298240006267967209642),(1614,57493593705626474551430957115814404125),(1615,68915929842958964584693894),(1616,1026926829792256142),(1617,16644407416),(1618,878289348310679638),(1619,846824135148410040490903928854),(1620,12765628834200420999194),(1621,9298249001915302977622),(1622,139104395591853),(1623,1058442681200779430),(1624,8265136729060818509976),(1625,8412584596256037666991),(1626,846779546229465235),(1627,15033679902),(1628,968375087236792473),(1629,139104396075184),(1630,9298276039463032807607),(1631,1139543211641372845),(1632,9335169527061702738093),(1633,1067456478330634413),(1634,1135043461780963445),(1635,16242311282),(1636,1859756),(1637,8412589090508473712774),(1638,125355869659270),(1639,869297544769167533),(1640,1876182),(1641,9298249016208954138736),(1642,103367400738063698075312153),(1643,8670843516337842946223),(1644,1135039063264878779),(1647,1026923530787463322),(1648,1094477526137757831),(1649,123155906158622),(1650,103367622207080622914215958),(1651,1139514622124212254),(1652,101167351849095),(1653,9298262511619103187123),(1654,842270998598623371),(1655,824254950485901447),(1656,851276548451647627),(1657,842270998262898835),(1658,842274297670353043),(1659,9298240006267967250602),(1660,968375087236792467),(1661,1040432681274720431),(1662,1026921882392559766),(1663,869298644481982494),(1664,66195846802871445708161179),(1665,1135044011537268920),(1666,11437499272096421175318),(1667,9187577545776577298584),(1668,15704883306),(1669,1026927379212492938),(1671,1135043461848121516),(1672,14429143118),(1673,1409102),(1674,1974501),(1675,123155101335686),(1676,15705358383),(1677,981870484633411611),(1678,1288149350664855583),(1679,1139547611231748280),(1680,460559638038467831074751201311),(1681,1008926170479853643),(1682,6862891406993494630427),(1683,1139544861982597307),(1684,132502963740844),(1685,132504104591532),(1686,132504104566830),(1687,96768767647783),(1688,13651108587333000773682),(1689,963853886832238615),(1690,7896044219949998620695),(1691,963870386016215063),(1692,15436447846),(1693,133056209191026),(1694,4464630029828476887065),(1695,981891933634019483),(1696,11437373169657520111647),(1697,10551803352778528759833),(1698,8966176069101918019757),(1699,851276548451680422),(1700,123159664312399),(1701,1135039063398908045),(1702,15033172015),(1703,15033811040),(1706,10588994098295986184221),(1707,8634085138928091201632),(1708,15704113199),(1709,1916975),(1710,102266796662923),(1711,56826413437437686773571754),(1712,1099011913835569335),(1713,1067480117562171565),(1714,1058443230822129803),(1717,1058470171944239243),(1719,1040432681274515591),(1720,837770698042949747),(1722,1058470169058599051),(1723,1040455773099180175),(1724,16644915320),(1725,14362173526),(1726,1121530462734844057),(1727,15034138710),(1728,126458199367766),(1729,1085485169820164182),(1730,132506923163821),(1731,1139547611097522349),(1733,1121523314298642585),(1734,16242262130),(1735,15705047104),(1737,136345952133207),(1738,16912449583),(1739,123159933337687),(1742,5829716116179283091511),(1743,9150449851754554859607),(1744,544983388030165023),(1745,13651113095329869389874),(1746,238050106335263),(1748,1026923531391590571)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084432,get4 s2084432 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084432 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd043e688eb0fa5 0x355c4f789730676 0x1f5c3db891d04ea 0x340413947d3813a) (w 0x1f3c3e881ab03d2 0x137426a84cf01ae 0x1c843e987910eea 0x52c46d89170d4a)) (q (w 0x24d23e9c02b02a2 0x23ae5a8819d034a 0x245c3e982b304da 0xace015814b11b6) (w 0x35c3e88ccf186d 0x1e443e584dd099e 0x236c15987d3848e 0x13ec64c402b8056))) (q (q (w 0x11342d0892d1a32 0x6740d280d70b42 0x47408c82711466 0xace6cf802b02b6) (w 0x31122d0c3370b89 0x131c26986a9186a 0x35c42786ab11fe 0x9c412b82c318a6)) (q (w 0x1092263c11d0232 0x9ba427c1450862 0x56c46dc11d0232 0xac42782b3123b) (w 0x9c440e82c68567 0x213c0ad811d0232 0xace159822f0056 0x236c2cd83e10849)))) (q (q (q (w 0x25fa159c02b0566 0x2ed2163c6050b82 0x47408c82710586 0xac42782b302b6) (w 0xb0e1bb8cea8567 0x181426b81d30eb9 0x6740d280d70876 0x2dec29c83950d82)) (q (w 0xb0c1f685250496 0x46408e82710566 0x213c00d49738056 0x1fe24f2c2b30056) (w 0x174c0d280d709ae 0x15041be87e71946 0x46408e8271109e 0x25cc2ae80c30056))) (q (q (w 0x69443c40c38566 0x9c40618bbb177a 0x56c0158119023a 0x213c48e802b109e) (w 0x131c38b40c38056 0x213c159869b0d66 0x19aa263c0c30056 0x14ac144822f13ca)) (q (w 0x17fc46288210b6a 0x25541ce843b0bfa 0x80435784c70d62 0x1a6c35982b307da) (w 0x2474015884f0186 0x33f2061c02b109e 0x91c29c8925018a 0xacc47888368567))))) (q (q (q (q (w 0xf8436b884f0586 0x91c0158151084a 0x20c2159c0c3006e 0x9bc0628cff11a6) (w 0x1b5c1598229044e 0xdc212824707c2 0xac42780c302a2 0x4644758270806f)) (q (w 0x30e0158037023a 0x30c015884f02b5 0xace3e989168187 0xacc137828b16a1) (w 0x30c0a8842507c2 0xae015884f006e 0xde21d83f31809 0x35a061c33318b9))) (q (q (w 0xfcc2f142b39ab6 0x1374268879a8587 0x150619887f4898f 0x15764b78b3f0c95) (w 0x174e4b789a50c9d 0xdf469b80910c85 0x1b5e26a86608bff 0x33aa38bc1a51731)) (q (w 0x120c64c853b06e6 0x5ec0068d0a86e7 0x49425b80468fa7 0x714005807d0366) (w 0x11e18e85570416 0x12de3c383f5105d 0x20be008800d0209 0x20c646b82930019)))) (q (q (q (w 0x243417384bd0aad 0x14ec28d8489106f 0x13ec387484f8a72 0x23d464c853b164e) (w 0x10ea475c7af0f56 0x2084300852b132e 0x8dc4bf85bd0b7e 0x2b140e948f1873a)) (q (w 0x12c43fc41d38b82 0x12c435549178ffe 0x247626884d70d5a 0x275a4b7c2931985) (w 0x12c43e8497387ea 0x8045dc893509a2 0x7145a8499781ae 0x265c46d826d0aae))) (q (q (w 0x224629f82571122 0x10ec07383a30b41 0x24c2c286010262 0x24542dc85bf0132) (w 0x11c137409992fe 0x2d34208829501f6 0x22ac559404782b6 0x25fe0e28ae08b43)) (q (w 0x128a3f1c7e31a75 0x1ad24cbccc90fa6 0x11c21a46b58526 0x27a2023c02b06fa) (w 0x117c36049a58526 0x1344258879a93af 0x275a4f2c4dd1ab6 0x13a44c049d7934a)))))) (q (q (q (q (q (w 0xa4c13881bf13d3 0xdf466886c093df 0x1f4a4ebc9d713de 0x9cc149837d19a2) (w 0x4dc01589d704de 0x11e06b8d4d008e 0x2bdc0df851b1591 0x32fa4ebc29304e2)) (q (w 0xfd464149ef8526 0x1e3c1638a338fd6 0xb1e199871b0f3e 0x10d40a28d4d1792) (w 0x2b8602380d706fa 0xfac022849f0365 0x9bc2ab8451134a 0x104414a80fb0aaa))) (q (q (w 0x2acc35641b3969a 0x2cfe0d9815a88a3 0xac0238ae10862 0x11424f8312808f) (w 0xc742ab835b07d6 0x104414a80fb0aaa 0xc3c2524313969a 0x340b5822686b7)) (q (w 0xc4c0ad4ae1800e 0x24a4015837d086a 0x26025a6c0470496 0x146c21182d713ae) (w 0x1b044d288650aae 0x146e125892504e2 0x249428d82930d81 0x8a406b8d4d0496)))) (q (q (q (w 0x51421881370272 0x11c015824b169a 0x8044d28bb88a37 0x2696464826f0d82) (w 0xb8c1728423114d 0x177414989a493af 0x51409b813913ae 0x11c015837d086a)) (q (w 0x146c59f40478a36 0xae02384310056 0x11e21a83b901a5 0x10d402380ad1a2d) (w 0x3ec07b80f3022a 0x1f42023c13702b6 0x136c3e68b610906 0x35c21a887113d2))) (q (q (w 0x136c19888ea822b 0x45421787a50f1a 0x9c413781bf038a 0x35c01581450522) (w 0x10cc6bf4047808e 0x11c09cc15b022b 0x15842a140478056 0x1e5c51b88c50a12)) (q (w 0xabc26d879b0b76 0x1e843a883f30672 0x3144359451b9a22 0x10d4199851a8ac3) (w 0x10bc61148eb81ae 0x5146a688eb134b 0x32c11780d70056 0x11e0158139008e))))) (q (q (q (q (w 0x32e34582891001 0x1f02475c03b0209 0x9ca59fc68b01be 0x9ca5a6c6c10fa6) (w 0x1b043e9826d022e 0x11c21a83b91556 0x353401589a5028a 0x11e015813901ae)) (q (w 0x26208bc2f70725 0x1e4c1f98099846e 0x1d443cf87670d8e 0x34443d0869f0e36) (w 0x35fc6a683330866 0x11e06b802b008e 0x7b209cc02b1845 0x155c62281190d6a))) (q (q (w 0x136c4f284c70f2e 0xccc06b82951ab6 0x11c09c843302b6 0xfb44f285568273) (w 0x1d9c36387930132 0x1a7c38d87510f3e 0x10d419980999a22 0x56c06b82950366)) (q (w 0x26942198c22934b 0x3534023802b0272 0x27dc526404781ae 0x9ca4d2c3f50273) (w 0x173a4fbc7d3105e 0x34a1fec40107fa 0x92c05783b900fe 0x33ac427898081a7)))) (q (q (q (w 0x14e4360829101a6 0x10cc65c83b902b6 0xac3c687910ed2 0x1006023824b124a) (w 0x56c29c80d319d5 0x35242198cb90772 0x1004023824b0056 0x11cc4278a54977b)) (q (w 0xd741c982cb0336 0x80411580d3052a 0xee4057887102b6 0x3524219842f1972) (w 0x24a40158401177a 0x34e023824b124a 0x2f0a015c02b1afd 0x59a0cdc2010896))) (q (q (w 0x13d4279828300be 0x66c3ce850b110e 0x136c26b879702d2 0x1e7c10a82571ab6) (w 0x20442c7859d0f42 0x187401b83a3066e 0x1e841f981d30c0a 0x1d9c3c98d110d3e)) (q (w 0xccc219842f0f3e 0x17e06b8d4d01ae 0x1e5c2ab8abb1771 0x1da46ad84db13ca) (w 0xccc06b842f02cf 0x11c02f8891052a 0xac219815b01a6 0x25b43ce402b9796))))))) (q (q (q (q (q (q (w 0x356c26d87970336 0x1e7c688867b0f42 0x17e13e8b90808f 0x34e3eb87210e7a) (w 0x247435686f30d51 0x1e820b4c4d109b6 0xccc38d873700be 0x1cda02fc33f01a6)) (q (w 0x1a444ea40d389ba 0x1a7c3d08797028a 0x66e26e84db098e 0xa0e02f80d31a9a) (w 0x279438d856d0aad 0x56c1aec41109ba 0x1bcc3cb4401886a 0x137426d89e5098e))) (q (q (w 0xac06b828308e7 0x19ec2018a608507 0x17a2b6c4dd0f42 0x100619f81290802) (w 0x163e3588d9d0d49 0x51421882c71a99 0x2ad438f42c78b1e 0x23040a284310ce6)) (q (w 0xb1c39087130d2e 0xac19f80d70802 0x2ea2141cbcb0506 0x120c3de42c78056) (w 0xc2c56c86c08803 0x8a4290840f097a 0x286c06283bf159a 0x362c2418c990a76)))) (q (q (q (w 0x136c26387690f2e 0x92c49284dd1ab6 0xa0c06b8129086a 0xa0e5c6890c818b) (w 0x32fa0cdc4730335 0x38433d44bd853a 0x3140cd458f8f1e 0x3166a780d7058e)) (q (w 0x66e5dc829d132d 0x180409880e30dc9 0x16e42df809b0b0a 0x9f4071c96b10ee) (w 0x10445758d12858f 0x10d40ad82c70f42 0x1d9c6ad8ba90252 0x1e7c1ce87930d8e))) (q (q (w 0xcfc06280d709ba 0x115429346918056 0x1a446a6445588b2 0x2ad43c7445981ae) (w 0xe740a284310cf6 0xccc3cf869f0e6e 0xac19f80c508b2 0x3165e580d71a9a)) (q (w 0x11662588aeb132d 0x14243ce86171695 0x28dc58684450b0e 0x34443cb8bfb10ae) (w 0x356c26d84c70e36 0x2e22293c3b909ba 0x8ac62d8393004e 0x92c65c88710a72))))) (q (q (q (q (w 0x35c1dc8527015e 0x155c55d819a8a4f 0x204c3d0827513ca 0x34443cb859710ae) (w 0x356c26d87950ed2 0x149c0cdc42f09ba 0x56c01580d71752 0x35c6a680c50866)) (q (w 0x9ec1fa81128057 0x10bc688858f0cf6 0x163e13d881282b7 0x34742c3857f02b5) (w 0x10cc623415b885e 0x10cc0158cb68aff 0x255a015cbcb018a 0x16e410e82ad03ea))) (q (q (w 0x3162c485850ace 0x2222348c4830a75 0x35bc2f446e587e6 0x24a4405892d1586) (w 0x1fb456185cc909f 0x213c13783730326 0x35c26b84db09a2 0x64e12589251252)) (q (w 0x213e3d1809d0e3d 0x120c6ad849d08f1 0x1e7c3cb89810de6 0x8dc0be818104e2) (w 0x21dc48a80c504ea 0x31638d809d1566 0x64c0c0c2911a25 0x92c494831301f6)))) (q (q (q (w 0x14b42bd893a8327 0x6c19c822f0f36 0x64c3cf81b3073a 0x3ec06281d30c5e) (w 0x4a421a878d0f2a 0x1614526401b81ae 0x172c1cb843a818b 0x15940ba833707fa)) (q (w 0x17ec14082850466 0x2742c28877122a 0x1e4c33d871b1566 0x6c3c687670d8e) (w 0x286c4368b2682eb 0x362c2418c990a76 0x356c26d84c70f2e 0x27220c9c0d70496))) (q (q (w 0x16142dc82ad13ca 0x30c41f683fd01b6 0x74c30281930fd6 0x1d9c36387930cf6) (w 0x35c00d81750f1a 0x9b44b787d28037 0x36c4bf86c081b7 0xb2c23b40db9192)) (q (w 0x227c6a0417585a2 0x265c0d28ae28327 0xaba06dc3dd01b6 0x286c59341938326) (w 0x120c64c853b078e 0x15b414487a08367 0x1408241d38cf6 0x69425142338006)))))) (q (q (q (q (q (w 0xdd4529428194b6 0x27da142c0d5019a 0xa4460343138d82 0x6e199801a8673) (w 0x293a1fec2931699 0x1732142c0ab050a 0x44664800d17f6 0x6c02f456d800e)) (q (w 0x35c094843506ba 0xbe202fc01b067e 0x13a2031c32900c6 0x120c4e642f983da) (w 0xb1c1ca84c70a76 0x1e4c363876701ae 0x6c19f87a10e6e 0x130a163c05f0496))) (q (q (w 0x2b82194c29d083e 0x11646ad435d8d82 0x10d42088925098e 0x92c06b8129058e) (w 0x17e06b84dd00be 0x1cdc5cb894b0cf5 0x17c06b812909ba 0x6643fc405f8036)) (q (w 0x9f41ce80e28333 0x9ec5b9855681c7 0x2bac17c42c784ea 0x23645a483ed172e) (w 0x13742638d5b0252 0x279416380d713ca 0x1e7c1ce80e30f42 0x1cdc3b386c70f26)))) (q (q (q (w 0x10d419f80d709ba 0x6e094801b00be 0x139c28d81c701b5 0x8bc1258d13096a) (w 0x356c1dc848310e2 0x136c3cb8795098e 0xb202fc0d709ba 0xcec1ea83d7062e)) (q (w 0x142c3ce844b0a02 0x10ec1d181bd0a12 0x3e43c9876707e6 0x18042dd88c50b72) (w 0x293433d402d8b7e 0x1e8404c80db852a 0x4a42dc8585005a 0x34446ad84d709a2))) (q (q (w 0x13743cf84db0f2e 0x1e7c38d8237055e 0x35bc364409989ba 0xb4157822f1252) (w 0x59c02387a11586 0x356c26b84d1085e 0x1e7c26d87971a22 0x1e82023c0d709ba)) (q (w 0x16e4016858501b6 0x13440238275055a 0x1e5c6888d5b09ae 0x35c26e879f09b6) (w 0x6c06b805f0132 0xe4c00182f6805b 0xa4c6a240478622 0x1cdc293879e80bf))))) (q (q (q (q (w 0x6c01680d709ba 0x36e06980d68133 0x35c292819b02b5 0xb404c80db0666) (w 0x137406b401b8036 0x35c00d8d4c805b 0x2662228bd48037 0x129206dcceb0a71)) (q (w 0xca40d284b90622 0x18c09140e3885e 0x56e55d855680c7 0x59e34f84310f1d) (w 0x6f600d819b8666 0x2b0c0a180a70d91 0x74c163cc1501e2 0x74e26e8d5b0e6e))) (q (q (w 0xb1c1ce8b3d0cf5 0x356c3c687a10f3e 0xf4c21a42c789ba 0x356c0d28d1285ef) (w 0x74c09f827109ba 0x112c5c28a1e83a7 0x1e741a089ae85f3 0x1e7c1ce823705f2)) (q (w 0x1e343b4871b0f2e 0x7d426e84db1ab6 0xb1c09f826f04e2 0xac50c82f703a6) (w 0x28640698bdf037a 0x74e26e8166837b 0xbde34b84310e3d 0x1e5a17cc4731431)))) (q (q (q (w 0x136c4f2876902b6 0x23c43cf415b89ba 0x286417c84dd0f1a 0x1a820dec1bd165e) (w 0xf4c0e943179b2e 0xdcc3cb41d3862e 0xdce26e84db098e 0xa1614281710715)) (q (w 0x74c05483730451 0x69436041d38496 0xc5c07d826f04e2 0xe7459e866b050e) (w 0x1a8435386b30d62 0x4fc163431783a6 0xdce26e8d12858f 0xb1c1d1c271034a))) (q (q (w 0x74e0e983171ab6 0x2ac051c0a30b6d 0x21246a281af0bba 0xb1c48e8bb8858f) (w 0x74c464828702d2 0xa1e6ad8a1882d3 0xb1e164818b02e1 0x3c407f826b0509)) (q (w 0x2a411489290862 0x28640b4824b0746 0xa16143802b0036 0xdca18bcd450bb9) (w 0xa1c1428317176e 0x74c46481690152 0x34c015801b1432 0x314a015ca19037a)))))))) (q (q (q (q (q (q (q (w 0xd141eb40d38866 0x34c015416987b2 0x2862015c01b1432 0x1732069c01b18a6) (w 0x1e6a0dec00f0026 0xe2a0e9c799095a 0x131c50c42859992 0x1e3c3728796850f)) (q (w 0x10c413a84dd09b6 0x71c61943459b2a 0x1f4c00682848747 0xd1450c42858862) (w 0x8dc3cf4287850e 0xe7446c43458e36 0x1e343c7879f07e6 0x365413a843109ba))) (q (q (w 0x34c0158a19050e 0x11665f98166850f 0x34003801100b9 0x275c149856d050a) (w 0xa541498bb50862 0x1804519819a80bb 0xa5413a82ad0b7e 0x2864263805d02e6)) (q (w 0x442fc405d8036 0x2ea2261c00d000e 0x176143802b00ba 0x17602e801b0afd) (w 0xa8a143c29106e5 0x286414384c70746 0x275c2ee42878056 0xa4c67384310152)))) (q (q (q (w 0xac00d8287052a 0x1d02015cba900ba 0x1fc068405d853a 0xfcc4ea40d1877e) (w 0x131c3c787a10f2e 0xa1e21884dd09b6 0xdce069802b1432 0x3400380110bd1)) (q (w 0x20f44ae88348747 0xd141ce827d07e6 0x131c3c787a10f3e 0xd0427c43bf89ba) (w 0xdcc1df451b83ee 0x95c19f80d30862 0xbe41b9ca190056 0x14ac4ac8b7885f3))) (q (q (w 0x56c1ce85090f3a 0x1c6c3cf83450aa6 0x13744f28d5b0f1e 0x34c218837305f2) (w 0xac12b833f1432 0x131c0d9879685f3 0x92c26e84db1ab6 0x26ca0d9c2f91432)) (q (w 0x59c3cf87a1073a 0x28640d982f989ba 0xac12b833f0036 0x56c379851c8367) (w 0x356c26387970aa6 0x10c426e84db13ca 0x6ce50c81b301a6 0x1efa143c28705f1))))) (q (q (q (q (w 0xcfa17cc7fb07e6 0x34c50c8257050e 0x32b2069c02b0036 0xa746894287838e) (w 0x2ad433d437389ba 0x11cc3cf839d06e6 0x95c19f84dd02ce 0x128c0e08c9486e7)) (q (w 0x14040398502877f 0x6cc1b980d280e7 0x15fc015801b1432 0x13ec2a9401b8036) (w 0x734251402b84da 0x2f2c00d8d4e81a7 0x6ce0fa821c8037 0x155a1b9c17d17a9))) (q (q (w 0x6fc3e9447387be 0x149e14c8cc08a3b 0x15b63c8853d12f5 0x15ee360801100b1) (w 0x33222bfc8570d55 0x1b0402c46e58532 0x10c4219857a8fd7 0x1b0468748359992)) (q (w 0xc4c21786cc907b 0x5ec008835c90e3 0x13742ad8d1286bb 0x263c00d82b301ae) (w 0x156e19a88008037 0x54415e48878f42 0xa146648c869113 0x321c3e948918862)))) (q (q (q (w 0x18e2478ccc90716 0x18e613f813301ba 0x41248ec4d10fa1 0xae246bc26f11ae) (w 0x161c42b492983d6 0x4466487ea9277 0x3400386d08fd7 0x1f7c1d1494b8022)) (q (w 0x255e0f58cac8747 0x256632a83a50f3d 0x1eec4a5495d8666 0x25764ae843a9297) (w 0x232436087d315f5 0x25fe174847a92df 0x26be5a181c5154d 0x20124d9c3f30f41))) (q (q (w 0x1e324e4c669074a 0x2a146ad49f79a22 0xccc689898103d6 0x19545cb89d8943f) (w 0x28de04689fc9467 0x1e82530c6eb0c81 0x2f7a56cc67b0806 0x2722570c43b07e6)) (q (w 0x2c36570895d07e6 0x1e3a4d1c9a309d5 0x205421d4b3d89ba 0xcc46894815886e) (w 0xe7c32f4b4b8746 0x2dce41e8d3a969b 0x2f2252dca5b09d1 0x3644ec4b89943e)))))) (q (q (q (q (q (w 0x2ede5bd86c09723 0x238a375c58d0dd5 0x22ac40b48e38d82 0xa2c6a24bbd962a) (w 0x2f5600e84269793 0x2c343e38bf5006d 0x2cc05b8170806f 0x2f7e26d87f0961b)) (q (w 0x26f2494c2991251 0x332a5fac6c1000e 0x2fee006817b000e 0x1c2a262cb250989) (w 0x2fdc39d470b8532 0x7be0e581ee964b 0x122a603c2970575 0x63c63a448b924a))) (q (q (w 0x205c33f418f944e 0x1a142614c1593fa 0x198c1cf87ae8987 0x308e63287ac8d0b) (w 0x352a47bc29711ed 0x8542ff4c37839e 0xce607b83388bff 0x329202ec29500b9)) (q (w 0x5140174c47801e 0x149e29e8526805f 0x38a628c06b1969 0x56c6ad40e38672) (w 0x2b260bc8ac882b7 0xf0a594c2491651 0x112c28043c388aa 0x311e0098c4698b7)))) (q (q (q (w 0x1f021d3cc8b074d 0x7143e94c65899a 0x2d4e0708b5298eb 0x2fd614788c917e9) (w 0x24ca643c4cd0f99 0x3ec5244c95943e 0x329620586929493 0x14024f1c27f13c5)) (q (w 0x287c48e4cb5859e 0x1d3436187c6923b 0x18c2361c6b30cd2 0x1c006801102d6) (w 0x2494292817b176e 0x32fe0e38cb98492 0x2f3a661c1cd1935 0x1c006801102d6))) (q (q (w 0x1982665ccc902f6 0x25ba66dc7ad0742 0xa3c42482bd037e 0x1a1c07087bc92df) (w 0xb9465288a699bb 0x7fc0b742e588c2 0x33ae0c38c90994b 0x1ce639c839d0e79)) (q (w 0x20243f784d90f35 0x6ac66c8bae8fdf 0x6000859e99b3 0x198c3568a370d15) (w 0x61c4898b5c8b3f 0x1fec26987f296bb 0x342e6c087ac99fb 0x2d12246c48d09d1))))) (q (q (q (q (w 0x13643c84b45918a 0x13643d04d0d8f9a 0x33246754d0f8fe6 0x167c3a34d1783ca) (w 0xa5c45b459f8f5e 0xaf46388ba0916f 0x1d0a5d0cd17030e 0x1efa68bc74509a6)) (q (w 0x323269dc7bd09a6 0x111c6314d49830e 0xfcc3de4c638a16 0x1d0c26687469a97) (w 0x97c5368b2a899b 0xae2536c5ad01f2 0x35a14bc29703ca 0xfe42574d5189a2))) (q (q (w 0x355e06e825e9aa7 0x2fb43644d6784fe 0x35a668c80d697db 0x35b639d8a4d0ce9) (w 0x140a6b9c4d50f2d 0x332422f8d7f8d82 0x9726c0c70b0aa6 0x7726c4c275032e)) (q (w 0x28cc34f4c3f987e 0x1ebc1ce87d09b17 0x1ce43a54d918ffe 0x366663786c09b2f) (w 0x366e6018d1b0d45 0x9b26cec1ff19f1 0x1f4a6cfc22703aa 0x1b046cf4da7833a)))) (q (q (q (w 0x33e61018cf89b3f 0x18de1f986370a99 0x20ba6d5c3f50bc5 0x212413982930206) (w 0x5b2417c2010352 0x36b6138826f03fe 0x17e2051c0a90145 0x35aa6d7c0fd01e2)) (q (w 0xd2c2824d6b835a 0x6ac0ff82729b63 0x208e27088229b67 0x180e07e80ff0c05) (w 0x1e3a6dacb990545 0x36e63de8db789b2 0x1e62698c3411a61 0x1fb26ddc4d309b2))) (q (q (w 0xb9a6b9cdbb1ae6 0xc7c188485f90be 0x36f64fa88569b77 0x1d4259acb351b59) (w 0x1cda6d6c75b09b2 0x19ea6dfc74309b2 0x1aa26e0c68709b2 0x1c42834c499892)) (q (w 0x313c34f4dc380de 0x231c2104dc58d56 0x372626c879e9b8f 0x97a6e5c5ed189d) (w 0x16fc2d982ab1082 0x1fc66e487f09083 0x9ca6e4cda703c5 0x14646d84dcd8352))))))) (q (q (q (q (q (q (w 0x80c1a985069b63 0x19ec6b387369b9f 0x7dc4c94dd18d3e 0x17fe2ff860a9327) (w 0x12a2305c1eb0fa5 0x142c4a040438086 0x2e0418e4dd38512 0x94c15f4b818a2a)) (q (w 0x1f7c3c282e69bab 0xb3c0098b5e9baf 0x20c0674dd985a2 0x376e25880508107) (w 0x1fd22e9c5d30e29 0x1b423facc2b099e 0x16dc00a86c913e2 0xf5a4f8c085016e))) (q (q (w 0x205c4ee8ddd81d2 0x348c59086a49bbf 0x2c8639087cf0cb6 0x18142c684d50afd) (w 0x1efa2bfcb2112ba 0x1eda2bfc57f09aa 0x9fc490495d9302 0x8e45ab4b2181c2)) (q (w 0x215c4ee8a3a9a47 0x321622d8c849bc3 0x1082450c8a1095d 0x2d426f1c2db05ba) (w 0x2ffa6f2cd130666 0x13543c74de78856 0xc946e34de98f7e 0x22826e3cabb0896)))) (q (q (q (w 0x25ac2dc85bb0b5a 0x9f41f68cb701d2 0x2f2a450c42b0866 0x3092450c8a10856) (w 0x22864508deb8856 0x35660f48d5901ad 0x34b26f6c3251355 0x287c6f7c0d71b0a)) (q (w 0xc7c53386d89be3 0x5446a482529be7 0x231c66488f7052e 0x322c36c8a770842) (w 0x356c6b980d703d2 0x1ac08b4df5884a 0x37c46864117800a 0x10ac4508df51b8e))) (q (q (w 0x1e62450cde704ae 0x241a615cc2b0fea 0x22846154de79bba 0x37d66e387ee9be3) (w 0x37d26fbc353040d 0x22864508df10856 0x19ba6f8c303068d 0x2aac4dc466f80d6)) (q (w 0x14d423785009373 0x14046fb85029beb 0x22dc6644a5194a2 0x222c51d4df782a2) (w 0x116c22e870e9117 0x1e4426a87ce9bf3 0x14c1b183469bf7 0x18040888c150876))))) (q (q (q (q (w 0x9842d985810ad2 0x379c1ec84990606 0x1e6413d862b1806 0x37ec19987930cf6) (w 0x13bc1f68d8f0e22 0x14e219842b06fa 0x358c4328d470aa5 0x33ac664822d09f6)) (q (w 0x10ac00d80af030e 0xd1e452812e8607 0xe4c19d89e11bb9 0xd1438d8347010a) (w 0x24040be869f01d2 0x1214615434788f6 0xacc21982ef068e 0x1e543a8890d1ae6))) (q (q (w 0xccc02988a107da 0x11da1a3c42b1bf6 0x116c22e891f071a 0x1f405280ce86c7) (w 0xd1e1a38dea814b 0x112c1928aa90845 0x228468684859576 0x1e44546897a8b03)) (q (w 0x1f2c2c0890d1a1a 0x16061a388a10856 0x26aa315c2db15cd 0x26ae31588a58962) (w 0x10dc24287ef086e 0x22844eb8ae79142 0x152c6bf4d47886e 0x321455d844b0972)))) (q (q (q (w 0xd1c2c08d47083e 0x36146644d7f9142 0x1444e680d71bcf 0x351c20f87ef0962) (w 0x35fc45083470b02 0x9ec5368948868f 0x2434244898e8b03 0x300c2c049498836)) (q (w 0x16063db87570d02 0xe3e1c7866f10e5 0x1602337cdf50725 0x14d41f684831302) (w 0x10ac467822f0a2a 0x71c36c45818866 0x140c2118b770d82 0x160416489b91552))) (q (q (w 0x10ac28a8aab0c56 0x13140ee892c8b03 0x87c360829d10ca 0x121c164850300e6) (w 0x95c2c0890d0912 0x145429a88cf1556 0x11a2c0c8a1068e 0x265c49c831f10d2)) (q (w 0x12144dc84b1181e 0x10ac28a8aab0c56 0x14d41c785811292 0xd1c28a88cf1556) (w 0x3602023c8a104ae 0x131c06b434788c2 0x11d40da84e68b03 0x81c035839308de)))))) (q (q (q (q (q (w 0x1b6421188c71b62 0x95c159842b03d2 0x2d7c08b8506836b 0x18ac12b81b50592) (w 0x6c2bf41178856 0x108c36c8d5903d2 0x11c1f6811706d6 0x45e21588a10866)) (q (w 0x45c0dac4851149 0x10ac31588a113ae 0x275c5738b62822f 0x22842158c2b0aff) (w 0x32b45d24117822e 0x11c434c1e91916 0x152c28248739142 0x30ac43982b2914b))) (q (q (w 0x1440f58cc890e7 0x2ae24a4c4b11976 0x377455d844b0676 0x17ec07c87110fde) (w 0x22841f68b63102a 0x1442a58072932f 0x10ac12b89971bee 0x228420f89490866)) (q (w 0x228420f89490b02 0x107c439894912ba 0x10ac02388a1022e 0x231c6a482c8822f) (w 0x10ac0f486d90846 0x21cc64a80d690e7 0x97a439c42b04ae 0x6d443949499806)))) (q (q (q (w 0x10ac31588a113ae 0x3e468e8dc4836b 0x205430285fb0b1a 0x10ac2198c0316c6) (w 0x3664114481587da 0x3092439c0af048e 0x10ac4eb8873102a 0x35c5c48932902b)) (q (w 0x15fc21582a5102a 0x10ac0238117036a 0x56c06b41179142 0x45c14d886902b7) (w 0x10ac4c788a1008e 0xdac1c78392822f 0xc94243846f05ce 0x1b943858c0f0592))) (q (q (w 0x2aac29a8a511992 0x11c08b8515119e 0x37b2023c8a104ae 0x37ea08bc62b090a) (w 0x13543ed41b58836 0x3214583438f8f2a 0x15fe62a87ee88df 0x45c3f746e587a2)) (q (w 0x247c4508053090a 0x10f41b884230712 0x1402029cdeb008e 0x13942a581cb1992) (w 0x243417e8c2b074e 0x11c1c4891f00a6 0x2afc37243a79142 0x243421e8371074e))))) (q (q (q (q (w 0x2284029841f075a 0x14e0238389123e 0xf4436c81e90035 0xdc421e862b0846) (w 0x6d41c4c053008e 0x45a0dacc2b1142 0x1e444bd8b07083e 0x11c0da842b0f96)) (q (w 0xe2461541179142 0x7a40a48d58836b 0xa6c464890d1256 0x11c0da88a100a6) (w 0x351c08b41499856 0x15fc48641178292 0x107c14d846f068e 0x11c4508149022e))) (q (q (w 0x384536405380a6 0x52646c8754822f 0x257a0dac53d17e5 0x1a043ab80e114da) (w 0xd1e13a85150762 0x17ec08b88d90ced 0x14541ca83470876 0x26042b6411784ea)) (q (w 0x45e1d881170a7a 0x1edc13a83950291 0x14541b88b77022e 0x14c1d883ed1142) (w 0x1e3c3db81b5008e 0xdc41f68b77022e 0x14c45085150762 0x23643ac4117808e)))) (q (q (q (w 0x1f2c46482750536 0xec41da8117121a 0x2284023839500a6 0x10ac211404787da) (w 0x1082029c2d705b2 0x45e16b82d90856 0x27c41c983951115 0x4c00782cb059e)) (q (w 0x1dd41be8c470d3a 0x1da43b88781060a 0x45c2a5841b0942 0xb346ec850100a6) (w 0x95c02382d1059e 0xab43a8404787da 0x1d14265874680a7 0x32606487a08293))) (q (q (w 0x2bba0dac42b0849 0x297434f434781be 0x345417343898cf6 0xe9e20a84190d6e) (w 0xf4421082e314ed 0x9c2171cde306e2 0x46408e88db1b52 0xe9c08ecd151412)) (q (w 0xec61fd8b18875b 0xeb60da80470759 0x5721dacaab14ed 0x10cc0da83a70036) (w 0x10ac5f443a7875a 0x260a1d6c0470e6e 0xde3cf803712b2 0x46c36480ad019d))))))))) (q (q (q (q (q (q (q (q (w 0x9ba056c0f701e6 0x60408dc2711b52 0x27e423f8037015a 0xde1c781b5068a) (w 0xdc1ca8aed15c1 0x363c6fd8333068a 0xde21583a7075a 0x8b438180af04a9)) (q (w 0xeb401b8201030e 0xdc68a8a76806f 0xde159842b184a 0x109a056c859129d) (w 0x5b20c0c18b016e 0x2124578804101e6 0xed41dc82e2871f 0xde01b8d7285c7))) (q (q (w 0x295c41e811d116d 0x108446383710592 0x7a42158c8b0db2 0x13543a2411d808e) (w 0xed602383a78e6e 0x2be408c8af104a5 0xd8c41e81eb11ee 0x35cc146842b0036)) (q (w 0x6d401b811d076a 0x35cc21582e2806f 0x3cc0b84037806e 0xde01b8c2a823b) (w 0x6d6179818908f9 0x2164079816d04d9 0x472171c3fb0762 0x3cc364411d81ee)))) (q (q (q (w 0x6041c740f781ee 0xce619c800c85e7 0x36fa1b1c15104a5 0x11c01b842b1b8e) (w 0xc9418f88de808f 0x1fbc6c286c08763 0x32141b583770a0a 0x10ac6e383b10842)) (q (w 0x371c61c8047006e 0x358201bc0370856 0x341a023c36b06ee 0x4e43ae442186ee) (w 0xffc36c41398cee 0xf640498df087ff 0x161407c812f07ae 0x108c1af82af0b72))) (q (q (w 0x37c6ad86fb07fe 0x19ec3cc83450d3e 0xdf43c9878f0ea2 0x10ac21983ed09de) (w 0x10ac1998dfa8127 0x1a5a049cc2b0126 0x1c843398433134a 0x24c38d87290e3e)) (q (w 0x10ac24240938856 0x275c4d5435f806e 0x24c1af87ef006e 0x30f401540938856) (w 0x6240da8007033a 0xacc14a88c905c6 0xdc04983ad1ae6 0x6ac360826c8057))))) (q (q (q (q (w 0xac071815b052a 0x24c1d682951192 0x1b8457d402b806e 0xd4c27e8093851e) (w 0xa3c0ac895082b7 0x10ac01b83ad0056 0x2ec430342e38866 0xd7c0f2887086bf)) (q (w 0x23241be82e30036 0xdc1d6802b051e 0x3102171c4330856 0x464558860b04a6) (w 0xa3c46482e312a2 0x30ac01b83ad0056 0x6c45b860687ff 0xeb417183ff02a2))) (q (q (w 0xffe21580370056 0x23240d586c115f5 0x236c4a84425851e 0xa3c46486c1051e) (w 0xac1ff82e301c6 0x109400d8037075a 0x10ac1ff82e301c6 0xae01583ad006e)) (q (w 0x238a071c3710841 0xa4c43842e39992 0x14541be80e316ee 0x38e21589d70866) (w 0x67460781cb175d 0x38c00d83130526 0xeb4215843313ae 0x2e2071c0370056)))) (q (q (q (w 0xdac33784330466 0x10ac3158b771372 0x93463a8ab11516 0x232419283ab119e) (w 0x38c29e828f1a4e 0xdc0158515075a 0x122420d898e8173 0x145420f83ab0a6a)) (q (w 0x2e414a88c9121a 0xae01b83ad0056 0x2e63a889150d3d 0x38e57880411091) (w 0x5da119c1e710e1 0x21c4418825519f2 0x217c0c082330036 0x11c100837d0db2))) (q (q (w 0x28a2119c4330856 0x20bc2138391161a 0x20c2192c433030e 0x804537436b8402) (w 0xe4405981048723 0xc0c192836b015a 0x18ac4eb84330302 0x38c08240ad8856)) (q (w 0x373c501845315e2 0x108c11980ad0592 0x10ac21989d70c56 0xac1da8047006e) (w 0x338400d8254815b 0x106c14a838f1362 0xdc1da8201015a 0x275c43840ad8056)))))) (q (q (q (q (q (w 0xdc015805f06fa 0xc5a119c4330856 0xa54642838f016e 0x2b41d68233083e) (w 0x2ce2056c02b006e 0xf441c943038962 0x2ba412382c908ea 0x56c6ce80b31b9e)) (q (w 0x8045bb862b0126 0x25ba023c28f008e 0x10ac219804711b6 0xeb41008037015a) (w 0x2dc5fa40478056 0x6ac11982f3071e 0xa3c57d80471792 0xdc05683ad0402))) (q (q (w 0xa4c66440478056 0x6040b880e30127 0x14546b083531716 0xb2402f8cc8815b) (w 0x11c1d68b8b015a 0x1e02015c0370056 0xb4416684d50942 0x1da408b85010a96)) (q (w 0xae01582d1059e 0x1fea01bcc0d0f3d 0x29d2023c7a109aa 0x2cc0b6405f8656) (w 0x2532056c22d1362 0x2dac116822f03ea 0x740f140b3830e 0x2de0ff822502de)))) (q (q (q (w 0x164208bc01d19dd 0xf1456e415b99e2 0x8ce1688cb48303 0xbce69b85ff0d2d) (w 0x2c8218bc1e901ad 0x1634099432587f2 0xdae45583868657 0x1e3438d89bb0d3d)) (q (w 0xe4e0aa88f68723 0x1a7c32a89e30e6d 0x14e21d5c7a10cf6 0x6440ef43ad8882) (w 0xd041c4419183ba 0xe263c687a10f1e 0xed609788171a49 0x369a1e8c28f15c5))) (q (q (w 0xf4614783d11192 0x1ff2021c1ab0085 0x79465743ff866a 0x10860e78124883f) (w 0x2ea212c0fb19bd 0x1712229c0030016 0x27b202ac36500aa 0x31121b2c6f30396)) (q (w 0x1244e9446f896a 0x121607f8b4688eb 0xa7a27ec00b191d 0xc422b6c557161e) (w 0x237c1d8861307c2 0x12e456f8be50d6a 0x299c0e384728763 0x91c51243e18972))))) (q (q (q (q (w 0x15fe0ff8cf288e7 0x16460ad821f19d9 0x339428588b11369 0x17fe5f5800c8b8b) (w 0x11f2305c5090eed 0x2e243ab4613830e 0x3f408084348c57 0x30741fd80428cdf)) (q (w 0x28c2021c429085a 0xdcc1c343fb8316 0xdce2b388a9043a 0xba4175847b0f99) (w 0x1b8626987cc8db3 0x1b960fb80dd0ba1 0xe1a3bbc34107b5 0x27741ed45a18b42))) (q (q (w 0x20be17488fa902b 0x20c60068007193d 0x20f65bc8a691655 0x217e06f88150f0d) (w 0x174a434c48302e9 0x29a45bc45d38aba 0x20fc3c04873993a 0x13dc53483d6907f)) (q (w 0x17aa27bc1f501b2 0x2286241888b82ea 0xf5a455c3651a25 0x1b1434048d98682) (w 0x1cea46dc7570e7a 0x1bea1dacc15076a 0x237e6b989cd1876 0x155a471c1e71761)))) (q (q (q (w 0x12fc4c28df30382 0x303c1438cc8921b 0x22ac6b984b1089e 0x247c46f8d12923f) (w 0xd140c948ab9156 0x5f43f781870e36 0x1c6c1a28d408327 0x1c6a48fc17d030e)) (q (w 0x24ce0be81871a82 0x2aec209854b0d25 0x152e225842b0852 0x14e13a828f00a5) (w 0x2a524a6c3450ea1 0x2664006494f8742 0x2d0c1c58043007e 0x10e0d584290896))) (q (q (w 0x8bc5618ce90099 0x1d4443b80b904ea 0x25124aec69f14f2 0x16e41c484f900a6) (w 0x161c2c288e70c2e 0x257433d80df025e 0x1e3c3c683410d3e 0x172427c495d8356)) (q (w 0x79411781f50ea2 0x2142ee8b6b045a 0x35dc0ee844512ba 0x6ac3ca8903030e) (w 0x17263c7878d0682 0xd1433d8a170ea1 0x4bc52180df045e 0x13e430e858d0b56))))))) (q (q (q (q (q (q (w 0xd1638d809d0682 0x16e42798053006d 0x4bc2c385850c2e 0x7d45b8826d01b2) (w 0x21146bb8445068a 0x1e7469e86550682 0x1c6c04e879f0356 0x64c3a840538f1a)) (q (w 0x1e543b48baf1966 0x131c37d8c2b0356 0x7644cc8d128327 0x2b8c26386fb0326) (w 0x34f432a85c900a6 0x1e540d580430f3a 0x1a7c3c684290f1e 0x30ac215879f085a))) (q (q (w 0x14e26386fb0fde 0x78a095c0e90255 0x5f40cb84451aee 0x186c10e826309f2) (w 0x7dc09585a90b66 0x10a43c780e90682 0x1a7c215878d013a 0x7541c54193885a)) (q (w 0x1640ab800b057e 0x8bc11c81f50caa 0x247c499821d0ea2 0x1e3404e879f0852) (w 0x112c216869f0856 0x112c64888ed02fa 0x1c6c04e81930f3a 0x1fbc615842b0f1a)))) (q (q (q (w 0x1cdc07484c70df6 0x1e3c216869f00a6 0x2b6c68943458852 0x37741ed83ed05fe) (w 0x13cc01b813501d2 0x1a7c074812b0c36 0x1e741a08445085a 0x1e3c215878d0896)) (q (w 0x1345ed412b8852 0x2914002800b0d82 0x112c0958085045a 0x1cdc1a281871922) (w 0x30ac3f786fb00a6 0x14e2168795098e 0xc64184859902c9 0x37741ed81bb0066))) (q (q (w 0x15ac2f8826304be 0x3a427c861d0c36 0x78c08b804c8067 0x332412581a108a6) (w 0x4ae226822d19f6 0x4ac0b2c1f70e35 0x1134248803303ea 0x1e741a0869f088a)) (q (w 0x1c6a095c1d10f1a 0x140128a450326 0x10b4095847d179e 0x1cdc21480530f1e) (w 0x872095c42b0f3a 0x1c6c04e81f711da 0x3a4095817d030e 0x1e74216869f0e6e))))) (q (q (q (q (w 0x10a43c7842b0f1a 0x4ae2c0879b1012 0xa6438584c50579 0x112c3f741938a2a) (w 0x128c61541bb9856 0x1602184c1cd0382 0xc2415e434583ca 0x354a184c3450376)) (q (w 0x161c0fa87a104fe 0x28ac2e88b810cf6 0xc2421f844102aa 0x1e34124824d0e36) (w 0x1cdc07480530856 0x10a43c7842d0d3e 0x1e82184c12b045e 0x217413a8453863a))) (q (q (w 0x92c32a44c58556 0x166651589d90e36 0x9ec3d0841b0cf5 0x16e4155885d098a) (w 0x131611785990b0a 0x1bec0d08c3d11c9 0x131c61587ef02fa 0x16662c485671a82)) (q (w 0x1e3418484c50ea1 0x1cdc07480530856 0x10a43c7842d0d3e 0x64a184cd130256) (w 0x301a0c9c515075a 0x96425743ad82aa 0x3a42d78dd103ea 0x19ec1fc869f0e6e)))) (q (q (q (w 0x9642c38a3284b3 0x64c3d083ad0756 0x1e343c780bf1a26 0x14c216869f0856) (w 0x64e184812b0852 0x31ec15f81c71a25 0x64c32a425982ae 0x64e184805304b2)) (q (w 0x276212cc8090f35 0x23940e943ab9026 0x2d461541d38956 0x54c03140b5832e) (w 0xfe40e081c30cf6 0x151c25581d307da 0x9842d686350a8a 0x9f41d58655016a))) (q (q (w 0x145428b87a105ce 0x1e343ca87690a12 0x1a7c39b80e90856 0x4ac214878f085a) (w 0x121c68981930ea2 0x114a031c05304b2 0x19541d5827504fa 0x18c29c8d7d087a)) (q (w 0x3a4029842b0f1a 0x1e3c216869f0e6e 0x1d44184812b0852 0x9f41d540638326) (w 0x347c1e287a10caa 0x64c3a880630a76 0x1cdc074812b0612 0x10ac3c684290f1e)))))) (q (q (q (q (q (w 0x18e029842d0d3e 0xa3415e83451a25 0x1e3c538867b02aa 0x1a7c215878d0852) (w 0x195205ac063085a 0x2d602980b50302 0xf1458a808d0ca9 0x5f45aa412b872a)) (q (w 0x60623b847b088a 0x13cc0be844508f1 0x17842d586171a82 0x60417483870bce) (w 0x14d438d8509013a 0x10b434f83c50496 0x1e343ce8341045e 0x606214878f0856))) (q (q (w 0x344c2908be51855 0x64e3b485eb05ba 0x1bec1c3893312fd 0x186c26385ab0bca) (w 0x64c22284f30c3a 0x1e343ce822f0a12 0x1bec5c88b408327 0x13e40e1c4c703ea)) (q (w 0x1114226858d0c2e 0x4ac56585e70bc2 0x195404681930a6a 0x1da43ce83410302) (w 0x10ac3c684290f1e 0x18c029842d0d3e 0x286c615418184b2 0x96421583c10327)))) (q (q (q (w 0x27620e9c18100a6 0x17042c682ab103e 0x9642258c2a8613 0x30aa1d5c181068b) (w 0x18c3ca8a730086 0xeac0e9818100a6 0x2d412741d384b2 0x10ac3c682150b32)) (q (w 0x344c117842d0d3e 0xe6205ac1d30302 0x276c02c80710502 0x2d438d820110de) (w 0x10a40c083ab1a26 0x2d612c80630856 0x6061a08a930255 0x11140c081930f39))) (q (q (w 0x14dc1e08acb0a12 0x1da412c80b50a76 0x10ac3c684290f1e 0x2d6029842d0d3e) (w 0x10ac21483bb1609 0x10a40d2857a8303 0xe2a0c9c42b0f2a 0x10a40c98b8312ee)) (q (w 0xd140c088cf00c6 0x6066158053016a 0x16020c9cbe51a25 0x30ac25181d38356) (w 0x74c253425980c6 0xa020e9c0631856 0x19c4264831112ee 0x30ac0c9825903a6))))) (q (q (q (q (w 0x2c420c9c0630852 0x179c046858d0386 0x35f41ca812b0caa 0x14c216869f0a72) (w 0x1e74214878f00c6 0x30ac215878d0302 0x299a095c193088a 0x14846898339173e)) (q (w 0x1bec1c481ab03ba 0x13cc30d84c70be2 0x1e54216812b0a12 0x1e343ce834100c6) (w 0x30ac214878f0856 0x6042278471088a 0x344a095c193016a 0x121c095889715be))) (q (q (w 0x6046158193089e 0x18c02987950ed2 0x23405c40b5816a 0x1a7c124824b0caa) (w 0xbfc42f40b9845e 0x2b8c14889390cf6 0x1e741a080b90e36 0x131c3f786fb0086)) (q (w 0x1e3c3ca8d13034a 0x1a7c215878d0852 0x14c05a8063085a 0x15a409840539856) (w 0x2d60d080d280c7 0x34e6678d9f0571 0x132095c4cf0745 0x7720c0c0050016)))) (q (q (q (w 0x2464366419388e2 0x6ac6c181dd08e2 0x74e409812e8387 0x128a12cc2910d99) (w 0x1eb425a819d0386 0x137426a87af01ae 0xce63c684cf1236 0x2eba1a2cd8313d9)) (q (w 0xe260ce828b03ca 0x1b321ccca0b15c9 0x93c29d43ab8516 0xeee3b788e2875b) (w 0x33621e0c1570035 0x114e0e68be50396 0x6fc0e58c0f15c5 0x14340d58984898b))) (q (q (w 0x148600c85950f5e 0x1a421a2c3450f65 0xd143d74537964e 0x22ec31343458b2a) (w 0x138c5d782750756 0x1ebc3b6801908fe 0x14e625585250b2a 0x19f44bb80fb1839)) (q (w 0x151413a82891316 0x22ec15785bb118a 0x12ac29281e90ea6 0x1ebc00c81ab0946) (w 0x14e427545458b2a 0x640d584a30a8a 0x1ed428685950f5e 0x22ec41289e68a73)))))))) (q (q (q (q (q (q (q (w 0x14e22a2c5250ea6 0xd1629083451956 0x246a290c1ab1a15 0x70c2274345868a) (w 0x1ebc00c8345089a 0x11fc41341c38b2a 0x13943d988bb068b 0xd161a284e48a73)) (q (w 0x32620e1c1c304ed 0x135c37e42778a6e 0x16544ab87ae8a6f 0x142429c45998d9a) (w 0xa4c25f8af7181e 0x70c2ca87af0d9a 0x14e62cc87530032 0x112c28182651b69))) (q (q (w 0x135c3d684db0f56 0x1ebc29c81c304b2 0x641d580190b2a 0x148629081908b33) (w 0xf622e4c3ab0031 0x6422f5c5490926 0x6ac2e4853916b6 0x166406b8d7b0f5a)) (q (w 0xa8a313c01904b2 0x964313844b016a 0x166406b85390386 0x35ec3d685c90032) (w 0x9642a2867c8b33 0x6447a87b30756 0x11fc29c87b50b2a 0x136c12cc5990a12)))) (q (q (q (w 0x35c6c185208757 0x642ca87af0756 0x1c5a12cc25908c6 0x135c3d587ad0896) (w 0x1ebc0e186cd09b6 0x14321d5c0190b2a 0xeac06b8baf0356 0x6612c80190eda)) (q (w 0x641d58d8301ad 0x14da00cc5950f5e 0x1c3a12cc7ad00f2 0x640e187ab0896) (w 0x1bf426d825900f2 0x13ac3d741c380f2 0x660e180190b2a 0x32a20e1c2911749))) (q (q (w 0x1c7c38d87290682 0x136439342598e5a 0x12c414f85568757 0x14de38e81e28a43) (w 0x1fba29cc44b0715 0x2dac3f74545830e 0x7740e383a28b2b 0x17260d485450b33)) (q (w 0x1e140f1803b1669 0x15140d485c90006 0x2e741c48ba48b93 0x189e3c287df03fe) (w 0xabc2dc8585169d 0x12c356822f0b32 0x1f7c2ca85451b92 0x1d7c2e481ff0bd2))))) (q (q (q (q (w 0x6ac61545958c4e 0x16562a2822d0b2a 0x9b22e4c1f318e1 0x8841d1819d0b32) (w 0x17a2313c5950446 0x16540f181170076 0x1e144cc88308c6b 0x6142f4803b0fbe)) (q (w 0x16542bf82730c6a 0x1d7c43b86ac8bd3 0x77405b8b9d0092 0x9d42f4822503c6) (w 0x15fc04287df0f0a 0xec05b45e98b2a 0x9b4138822503c6 0x2de2ca87850bd2))) (q (q (w 0x61c03682c913b5 0x1b60d481ab0e06 0x6743ef86c1044d 0x2152164c0b70c4e) (w 0x2dc0d582c9030e 0x1fec1fc8688816f 0x1d2c11b87328593 0x17a606f86888b2b)) (q (w 0x19ac33f8a3b0ce9 0x1f0407487468c4f 0x19c637087ce8c6b 0x92457f8cbf057d) (w 0x1b866aa83468d9b 0x7dc6a1888f1acd 0x6741458d5e8df7 0x341237ecccf03ca)))) (q (q (q (w 0x1c0e04883851146 0x1c2e682889f10b9 0x23aa38ec36f0249 0x8d436f47df80de) (w 0x204e45789ce9013 0x36a2d0c09d0b41 0x340c52a82dd05fa 0x79c36040db8402)) (q (w 0x1b02412c1dd103f 0x894110892502b6 0x134c258883e904f 0x134e2e688fd0abe) (w 0x157c26d8c1f0df1 0x157e166817108c6 0x8942af89130379 0x45a0dec1ff02de))) (q (q (w 0x24940de81090a3a 0x2f946b441098442 0x11ec681844f000e 0x94112820105fa) (w 0x6f41108109124a 0x1224243880a85fb 0x88408482fd0a76 0x2b7c4f78c2a85fb)) (q (w 0x2444b86c10913 0x14a2afc221124a 0x113c13b86f989ba 0x35c00381a50716) (w 0xbf42af8429124a 0x88410081bd0212 0x113423e8d7285fb 0x94112820105fa)))))) (q (q (q (q (q (w 0x42461c42fd837a 0x120c2638a0c8abf 0x42417e855f08f6 0x4260de8025044a) (w 0x35a40dec1a91049 0x8940848221124a 0x894100844d170e 0xc34583869085fb)) (q (w 0x261425884a5089e 0x3c10082fd035e 0x6be11089250212 0x68c2278b991ad1) (w 0x8040d782770d82 0x4241108925037a 0x1a143e841a3844a 0x35c4138108835f))) (q (q (w 0x1d7c06582ac8213 0x68c26381088197 0x68e2b086a48213 0x345436083651399) (w 0x79c52d41bd81ae 0x6a468a85dd177e 0x3c08481ff037a 0x16440c3848a837b)) (q (w 0x87c2e4415b82b6 0x177422e89251652 0x1604084820102b6 0x287c6a6415b837a) (w 0x89637e81bd81ae 0x89414788c90d81 0x34c5d580b684ef 0x20aa069c91d141a)))) (q (q (q (w 0x7a417ecb51143e 0x34e11282b901a6 0xc360de81e91901 0x1f6468484ad18c5) (w 0x33245db8ceb1936 0x7d436086ef0fc6 0x2832256c201016e 0xc34256855f923a)) (q (w 0x894069827504ca 0x6ac25140d384ee 0x13d422387db04cb 0x20ac2958625127e) (w 0x11e450f83a50fb2 0x3314323845d08be 0x1f8c6648b511946 0x8bc10f82470d82))) (q (q (w 0x89410081f501a6 0x9245db40d384ee 0x34e11280d30a4a 0x92406988d11971) (w 0x34c468835c844b 0x7542468854848f 0x1a60348cf51b66 0x9cc27e81e917b9)) (q (w 0x89c034816b0352 0x23443bd8a4f0452 0x33ec230845f1a4e 0x91c3e58a1f0e0a) (w 0x322a034c22501a6 0x287c4158bdd03d2 0x9b2112c1790f96 0x1bf45d287d30562))))) (q (q (q (q (w 0x69450f8934848f 0x91c17e828b04da 0x35c03480d3044a 0x34c0348225048e) (w 0x34e2f187c080d3 0x17a112c4330f19 0x358c274424781d2 0x7946b189e884ef)) (q (w 0xbf66c287ee8563 0xac6158830d9ae6 0x7040ee8c330a89 0x2c02223c1e50e12) (w 0x321c0c381dd0342 0x123615881e50fa2 0x12b624681e509d1 0x12b46b184b50ce1))) (q (q (w 0xc92158c2b1091a 0x128c250819705fe 0x12361588b50864b 0x12b61a083f31bbd) (w 0xac40e88d2d1695 0xadc5d242b1891a 0xac40de42b786ba 0xac6158855e837b)) (q (w 0x14ea1aec3650e8d 0x2f6a246c24b078a 0x61c5e78003170a 0x13f6434878489eb) (w 0xe7c2a2c0910709 0x15864d6853a8abf 0x16461148ccf0d81 0x377a342c08d1bbd)))) (q (q (q (w 0x21431c47058682 0x924318822b03ea 0x3774278854c8c73 0x16bc47388c504be) (w 0xfcc42b80e90b0e 0x15365a2858684bf 0x12ac0e684731466 0x1a7c3d083f909d2)) (q (w 0x10a43c78737085a 0xe4c33d842b0f1a 0x11ce6898cad037a 0x11ce23981eb1a25) (w 0x11cc3bdc0530561 0x92406d8a2688e7 0x89c0c28ccc81b7 0x249466785910212))) (q (q (w 0x42411545918492 0x8ae12486310213 0x924469844100d1 0x1dec1a6822b0d9a) (w 0x149c689422b88e6 0x2a0432a434d8ef6 0x2a5c1c983c10cf6 0x10ac3c6877b0dfa)) (q (w 0x1a7c115879f0f3a 0x1e84214878f085a 0x344c2398069069a 0xa2c5e2884880d3) (w 0x1a43bd8d1303d6 0x7c5ea406988e6 0x15fc0e08c508457 0x1f4c66488d4869b))))))) (q (q (q (w 0xe4e10089c30382 0x1a8c3358d530d65 0x16e42dd85850262 0x4c46a985868883) (w 0x1a6c33b87550eca 0x276a220c4410556 0x11ce0b68171059e 0x2bc22bfc84918a2)) (q (w 0x9a468043938726 0x18c60c4861084d3 0x15fa084c109044d 0x117c63a40e381c6) (w 0x28e05580a2844f 0x14022bfc0ff1b5d 0x67c23a477b8a2a 0x134e00484d288eb))) (q (w 0x1fba172c45b05c9 0x114c13247cb91be 0xeee43483ba88a7 0x13123ecc17b1061) (w 0x3fc2ff44c5838e 0x134e00784d28bff 0x229c71708a5 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,15302230151),(6,15302230155),(8,15302230163),(10,1053922586415644778),(12,14362787926),(13,15033811097),(21,133605495619799),(22,1425487),(23,716158662683549838),(25,19109802617489906538005272892369387551),(27,1135043461780512846),(33,73450914551760239201837231),(35,16913350780),(39,11678236815),(40,1062978719844090060),(41,16107970638),(42,2028471240184499819158772492877830),(44,8966135553199758000274),(46,139100905775162),(47,414381198799003674),(48,7969948304129337295001),(49,28789956634),(52,12953509966),(54,73449143452635238231269527),(57,1099011914909302966),(60,117659623874646),(65,65289816399338940839149714),(73,139103456174267),(76,127004733890631),(81,824242854582894622),(82,7969961801733878522003),(86,532372856547274895651708911754),(89,571983612963129057768741756954),(90,1058470169931014317),(91,1080966727188471920),(92,9187311815254338101326),(97,117657945514073),(98,227055258296349),(99,138554169999484),(100,1134992873239355453),(101,11807051246234491912304),(104,75263491412736369298186390),(105,4868318081494279149040043335278614),(107,1425454),(109,623997044287575758625586995374),(113,8965964399369407094918),(117,8523413693229625106566),(122,138553901154351),(123,842259452384034894),(124,3383643),(131,981886983952629915),(132,1121499123901980838),(133,981886983818403975),(138,15033688150),(139,824254950485975175),(141,1026924081684275354),(142,1022419930287661190),(149,16107536463),(150,3247018808625449877526),(154,190767348006934),(156,579413972580698003049355411487),(164,131957100331066),(173,9298280512273448853643),(175,72846045570359781772984472),(176,80273610948643),(177,1425511),(178,819718359335002163),(179,6040436766),(180,7017998479299053705295266750611462),(181,873790146729820294),(182,873792345753075846),(183,873796743799586950),(184,124804368777350),(185,14362001455),(186,15571148995),(187,873793445264703622),(189,1597612),(192,10604404879),(193,14352026281799475060742),(198,8523413684433464967302),(199,8929260061856649109678),(200,1035927981665935530),(201,8597223194668955984042),(204,9150639005139001606187),(205,6510297118),(209,9298167939323516395550),(211,1094503917570736158),(215,8855446079355061403737),(216,837765199746654346),(217,1396214294466838550),(218,1040455773166362759),(219,1053944579064422538),(221,16309420259),(222,15033966775),(225,8412566580757278351517),(233,292766963208503318),(247,131957301584046),(252,1085494518957547718),(253,36272091640008663909163026),(254,11289920815357093109778),(258,1094477525197996179),(259,102266796662930),(260,133053390700723),(261,133053122240658),(262,133053390676114),(264,14020966716625669070901),(274,10671013966),(275,1941675),(277,1094477526070321287),(280,133606770196510),(281,16376553667),(285,1441187618846318617),(286,75264524628581024592748723),(288,35737886253082),(291,414381198799233055),(300,856727655831627946571497652250),(303,37783175050993310567456799),(306,1062978719843836079),(308,66195846811884692344004763),(315,8892371075659052998829),(316,864795044787609756),(320,1058470169796780186),(321,626472924403067048164303847581),(322,129207918493855),(323,139104395698349),(331,869295894897729693),(339,2398346976348290105366),(344,131956429299895),(345,1917102),(347,8412584592956697444513),(352,80273610948675),(353,37783175050993312446734358),(355,8634098644228005576842),(356,9298212941231439978587),(361,1805998431794724930),(369,1139547611231715500),(370,1139544311757283542),(374,1468229558850871302),(376,72846525446946367144100034),(377,963870386419859479),(378,117661167575174),(379,100061598367774),(380,9298212975316300472413),(382,129208052736173),(385,1139543212648046767),(388,1072112597870639041122626953241),(390,15436472493),(392,119860459298954),(393,8412697185146203521180),(394,14564114486),(395,132504104607790),(398,1139547611231649980),(400,11678236702),(402,71335294344860006166781981),(404,139101979648157),(405,29058392086),(412,117660294946902),(415,117660630597718),(417,2028466291749516060031442563031050),(418,8892393559568301957176),(419,10551947467966604615705),(420,1085496717980950733),(422,842273747243294867),(424,9187577560622870315190),(426,2213875024314985824278),(427,1089990970954121427),(428,981902380739747986),(429,1062978719373934731),(430,9187518982487471423546),(431,76471716296623989332508847),(433,9150454357005060808861),(434,136905372786861),(436,75264155684704996470218931),(437,1292580927314640918),(438,133605831123122),(441,1042415336882693115867868577814),(444,14832328853),(447,1135040711994867791),(448,12618090910408166268998),(452,873804443132747949),(453,1058470171877130378),(455,73449401725068868234485894),(456,7896026205546523066418),(457,133603213631642),(460,37783211994024354570264664),(465,16107536496),(467,15704997946),(468,19109721485375914416294164928947306530),(469,126456051654710),(470,9187523502581048852632),(471,1117015867454570648),(472,9335142501612023832749),(474,10552519497145680912406),(475,1040432131049119914),(477,9187564043223696793773),(478,7626953570371634206016490371997718),(479,8707921672960839467182),(480,106114550341785),(481,7626493056676983223126425174900802),(485,1121522216330772632),(486,12215222326),(487,869298644146430006),(488,9335142478522279706799),(494,9335174031210683621558),(496,1139539913039290541),(507,76473450479681262095704120),(509,1040455771018903687),(510,1139536062735409306),(511,133057014022223),(512,9187564044325288198234),(515,8670987639222433071242),(516,8412728729038447247554),(518,1139544312226996437),(527,1058452027049615526),(528,71636972226331059042861204),(530,1026941124114464925),(531,1094477526070509718),(544,41875611032558429487902788384956284954),(547,1121502422369689773),(548,1058442130840871051),(550,16242262243),(551,16242229475),(552,10552618560941367943223),(553,1058470169796796589),(554,206716307021912),(555,1425515),(556,1080983763846643742),(567,9187564045425672847533),(569,73449143448125039587704966),(570,1085463729074856075),(576,1621357445551800360),(578,1058448728715944075),(580,139102986395821),(581,9298280542513844240568),(582,1121523865665069209),(583,136355549880520),(586,4612122900030191558685),(589,227052842377241),(595,129207784546474),(598,309519770017737215012013072406),(599,1032515441575152628765896966170),(603,29319808829440772280672285),(605,226507516026905),(606,1139543211641249949),(609,11544002588),(610,9335174000420800831661),(611,1966127),(612,1135039063399170220),(614,131956831895610),(617,139103657549970),(634,69823804974938738677637293),(635,54105149440898290397438034),(638,136904701403248),(639,9187573052623585460403),(646,15705227350),(647,117570471175457090184601610),(648,13724918087124272185396),(649,139102986313901),(653,111829881506892948957519927),(654,15302271147),(655,136355885498580),(656,626470506329994812633843597468),(657,138555110105300),(659,1139543762806513837),(663,15436529718),(667,52896629566752368890437658),(668,8966176092743498285194),(670,139104932995265),(672,1080992560543703119),(674,12617969311017995788313),(677,76473524266718039268630722),(678,10588994107642506338333),(680,139104597278893),(684,14351864145614343323654),(685,138554572243023),(686,1116992773347090489),(687,12618009843414642122777),(688,75264192587205291147804856),(689,562985691508981786),(690,15089887040847405711394),(691,3449143),(692,3514655),(693,3547451),(694,76473450484239294528962716),(695,101709187899418),(699,3449113),(700,3547417),(701,8966144564797327982764),(703,842260551895662620),(704,1966254),(705,3547421),(706,3383583),(709,23018872888),(710,3547423),(711,157784281145373),(712,1121502422638190767),(713,1139544311153205436),(714,9150449853946866901047),(715,562999985562935327),(716,8855288431928835096688),(717,9298023807094353002650),(718,3186995),(719,708174245916458614943049252976),(720,391858252256043039),(721,2892087),(723,252231819058208790),(725,3547447),(726,3383611),(727,3416379),(730,14020088512500852293692),(731,711649014735487006),(736,3547457),(737,3187015),(738,309521584070549423609117614102),(739,1787984033285242946),(740,8855301942727851425931),(741,1824012830304206914),(742,1035908187906162790),(743,1837523629186318402),(744,3209985700644520189978),(745,1116998272919207993),(746,626472924218563573681246240962),(747,1409121),(748,136904835448911),(749,4243165518152600313935),(750,125356607897750),(751,9150593972441799458873),(753,34760196396652087829258262),(754,3514711),(756,8633778846318163386395),(757,940939006552453628518105317402),(758,23287029786),(760,3514715),(764,702641815480746012),(767,8412557566959812722827),(768,3514721),(769,9150427321111833264248),(771,139101174456492),(772,1062978719844114637),(773,1094477526070108243),(776,127008761258150),(777,1040455772025577647),(778,13688047119174080364604),(779,3416435),(780,3449203),(784,1292624905967648790),(785,15906209927),(787,856720400505552597449374777372),(788,207262304403512),(789,123158187737135),(792,1040455772226838663),(793,69823509818040105039192202),(794,8855419042361449373723),(795,4612208489316584456252),(796,616552476987171779996719243293),(799,133604756594739),(803,11543969816),(823,1008923976825790611),(824,128658297323616),(834,27808651550416137674285081),(840,1121528813870317752),(841,9003105606939157643476),(858,1139539910891774106),(859,1135039612953878729),(860,869298644482179126),(862,837749804301860922),(863,864771402066083904),(864,15302287532),(865,708177872841491411419981119575),(866,1441187618846343197),(868,80273610948686),(870,136902151168160),(872,981864992377716826),(874,1008886590141939808),(875,128653061644312),(876,70125962426643834552836167),(877,3383607),(879,252231819058208793),(880,37782289539703984942719001),(882,34759827313132582266462237),(883,4464634531228745654297),(885,238050106138649),(887,16912842876),(889,136905372827879),(892,16107970607),(893,37783174879836731571675161),(894,869297544702058669),(895,9335142504913780293833),(897,284752808613717738307371589657),(898,34760011924705550136500246),(899,1139547611097555175),(900,1121502422705299632),(901,37783174906860530037088278),(903,1044962122311057582),(904,16308748318),(907,1085496717980688557),(910,66498779342142890883367052),(914,76171292834334579537576138),(924,8265105217604838694970),(928,12483657786),(949,68917073743771113484451993),(951,1121528813870096557),(955,12765664862997775466522),(956,1292661194280861752),(957,1139547611231699154),(963,10551947485560401289245),(996,131956025942106),(997,126459005214798),(1001,15302230187),(1004,125356071026830),(1007,8043586647342552670351),(1008,623992811276126011666770133146),(1009,16241754226),(1013,1094500068408082604),(1015,1966310),(1016,16644882552),(1018,16108044367),(1027,136355549806712),(1028,292764215704543257),(1030,2629919),(1031,12765583798204147130397),(1032,1747451636638908482),(1033,15237447501882203758617),(1034,1292583126337929242),(1035,1288079525166702614),(1036,86447346669393529881427990),(1037,29058670648),(1038,806192165813674015),(1039,1085492866535792815),(1040,3449209),(1041,544997683224911928),(1042,8892357562661080481958),(1044,1094503917638443206),(1046,4464634536726975152184),(1047,896264710197075993),(1049,4464580488031405129753),(1050,133605965004959),(1051,626470506071704371203474423965),(1052,28186255416),(1053,601707171482019217629267410998),(1054,2353044268041280957057245622231069),(1056,129361814882671981649944602),(1057,309521584070549424160954171448),(1058,1058448728514674830),(1059,9187527987483609186358),(1060,1094478076094898346),(1061,8855419025868775497821),(1062,10551947485560669921311),(1063,8043744286519219970071),(1064,131953878376506),(1065,131956429242426),(1067,157236270161951),(1068,8965991420966902775942),(1069,11437526296992653131814),(1070,1441220604597854264),(1071,27506272499037494252396573),(1072,1062978716488294539),(1073,157233854013465),(1074,139104596893867),(1075,8412728729037172129949),(1076,136905372786883),(1077,8154325639884241059904),(1078,139104396075240),(1080,8412557565310478286934),(1081,2464493701900816116815082977611822957934862365),(1082,1139543212648317130),(1084,128655746777152),(1085,37783396492990289057349692),(1086,1139513522008596634),(1087,963850593868234838),(1088,972865490711117881),(1089,132506721984687),(1090,2892097),(1091,16913399932),(1092,869298093987963033),(1093,1044962122311319752),(1094,2842939),(1095,2580767),(1096,15771992223),(1097,37783211917454912755327005),(1098,1134987379708313724),(1099,9335079445721964413122),(1100,1139531664957218976),(1101,36574286156372784414244886),(1102,4464634531777360658488),(1104,9187564043226314358984),(1105,2810167),(1106,9335147006313444819122),(1107,16980418780),(1108,3449175),(1109,139104932995150),(1110,3579060201952221806617),(1111,3383639),(1112,3088727),(1113,2547999),(1114,819735405792378934),(1115,869290946961080477),(1116,1139516820342284448),(1118,1040432131183337622),(1119,9335079443522806939842),(1120,9150593984536427307062),(1121,2892119),(1122,3416445),(1123,133605831188693),(1124,16980418748),(1125,16107421726),(1126,16107700288),(1131,65893393987040002270527634),(1132,12765664863547799822362),(1133,96722330575308749361905720),(1134,1058448728581857446),(1136,1085473625686343855),(1137,8892204445222357557421),(1138,1094504467595583658),(1139,3416411),(1140,2842967),(1143,238046348001302),(1144,129207247405194),(1145,1139547611231748312),(1147,1085473624679514269),(1148,1139543209829310624),(1149,396364600662286361),(1151,131957100101662),(1152,1044962120432017583),(1153,1040432130981970062),(1154,15436333086),(1155,15704768542),(1156,1134992872366907451),(1157,8929061886975671803965),(1158,9335137998015013953709),(1159,9298212941231439749181),(1160,12886327360),(1161,15503745190),(1162,35737886253078),(1163,9335169524304802873450),(1165,15436791894),(1168,27808651491857247890653210),(1169,1441218405574606903),(1171,3210026233589647228953),(1172,1139543209829400749),(1173,132505715417264),(1174,16108044462),(1175,247615514018881117781284241414),(1176,9298276025712023183453),(1178,128657894260832),(1179,1135030266030686301),(1180,129206173802669),(1181,228704525967391),(1182,292764765796057110),(1183,3383667),(1184,4612208486566060326968),(1185,3039543),(1186,103366643761203),(1187,1094475325906346131),(1188,94906506713487256108621874),(1189,14631141466),(1190,1116998272918601785),(1191,12618117929806504124441),(1192,9150454358654328242328),(1193,13872496542762679066649),(1194,9298275992726473170974),(1195,139104395731117),(1196,1116976276981882958),(1197,1670866251771428886),(1199,27649384508),(1200,226507784462365),(1201,9150639008432972570679),(1202,13651153631026661179442),(1203,21139824700),(1204,8633913992245169733770),(1205,175930249584699),(1206,4612231017210325770269),(1208,1544765462205054998),(1209,3579078226246335963158),(1210,3121467),(1211,129207784136843),(1212,74961665682618988334882871),(1214,129207784038539),(1216,1966177),(1217,1589837195895308344),(1218,1139543212648317098),(1219,1058448728581857422),(1220,139102985822269),(1221,1058449279075868826),(1222,7084261359569871495198),(1223,1966304),(1224,2066283061724846440470),(1225,36574249060222102396944409),(1226,7121240445803802927134),(1228,103915594293390),(1229,11585073225236054728730),(1230,132506990731465),(1231,80273610948705),(1232,1134973634403524686),(1233,15533243974338782887992),(1235,131954280882240),(1236,7084252354570109820987),(1239,1094503917571096749),(1240,968374537145409671),(1241,1134960438653182030),(1242,13872496542762007986201),(1243,113643639274792352479641625),(1245,391843957598208031),(1246,8486326530506415587462),(1247,9298280542513307254996),(1248,131956025802831),(1249,1094477526070542490),(1250,869297544030929050),(1251,8966176092743229816966),(1252,9298275989428407902297),(1253,1094503917571219669),(1254,1884207),(1255,12618009843415447429145),(1256,1094498968963309715),(1257,1085463729074946190),(1258,75264524642054433703206971),(1259,1139536614840287388),(1260,1288077324264357913),(1261,1094498968359362743),(1262,2842911),(1263,1062978718233125037),(1264,23287308344),(1266,16980484143),(1267,1441220604597829661),(1269,819742551074037814),(1270,136905372786864),(1271,1139543211641364653),(1273,8412728726838417309849),(1274,157788039290905),(1275,6040502350),(1277,9150422813659485626426),(1278,1288061931101593622),(1279,12765709902292852490266),(1280,3579082731499056414746),(1281,1099011914909311159),(1282,1396214294534086678),(1283,1585333595798208599),(1284,15033909306),(1287,23018594326),(1288,4243161012903637934105),(1289,3247018808627060531226),(1290,8966176086144348250251),(1292,11677737006),(1293,8966176093294126874824),(1294,103366643630131),(1296,4612122915974116999197),(1297,1121530462130856089),(1299,1035929081647349934),(1301,1288077325875011610),(1302,307044495029306091031446962228),(1303,262474119589653374185372729350),(1306,3579082731499056414794),(1307,10551929455767118389273),(1308,1139547611231781084),(1309,12765561280205473407007),(1310,138555110088899),(1311,132506990256299),(1312,1139540462862213293),(1313,11437373169657520209951),(1314,8929061901822569136274),(1315,106114683740217),(1316,986394433817034909),(1317,132506990280809),(1318,157236269932573),(1321,116560246309013),(1324,1022417731398590602),(1326,12765709898993713274909),(1327,157234122448925),(1328,10552240255272455757852),(1329,292766964886265882),(1330,8892393559566422908984),(1331,129206173704365),(1332,3039579),(1333,35738087579677),(1336,10551947485558790660121),(1341,1139540462862344379),(1342,391848905467682847),(1343,9187573055923462873301),(1345,1139543212715376813),(1346,132506923172013),(1347,34758794281953104282992662),(1348,1139544860908806301),(1349,103366643761299),(1350,8966203116541158547657),(1351,7158129430352400441490),(1352,544983389170819097),(1355,1085473625619144864),(1356,103674724075314193145274424),(1357,8929264565456209174663),(1358,1558361475721682970),(1359,9187573052624927908041),(1360,132506990485703),(1361,176477455179807),(1362,623996742166823858302160109778),(1363,1094504467595583690),(1365,16711983320),(1366,4612208489316651565116),(1367,4464548965583463874585),(1369,157236001693727),(1370,3579078226248617910301),(1371,1585335794821431325),(1374,8929066404872709161106),(1376,85767947010076),(1378,21476352065),(1379,104576326562183576145059869),(1380,9187564032778806100141),(1382,9187505488733100589209),(1383,1121502421899804825),(1384,623997044361412295409798979800),(1385,9298280542513911234761),(1386,616566986015765833424005963970),(1387,8486322025257252274310),(1388,1134992874514653262),(1389,1139539913106604205),(1393,1089974476467519658),(1394,1585335794821455960),(1397,1139539913106366621),(1399,1288059732078313497),(1400,1094478076094898330),(1401,226503757881373),(1402,16107651130),(1403,1139544862318100653),(1406,10671104090),(1409,1121529913046376658),(1412,9150634522432981614804),(1413,132504104575136),(1417,175926223003677),(1418,12618090910408166268950),(1419,37783396492985339442855992),(1421,544971291120312342),(1422,544983388029968409),(1423,131957100560470),(1425,72846340947973834312057026),(1426,8265123232005697019962),(1429,12765561280206010277917),(1430,614091710584585833374241325254),(1431,12214607926),(1432,15033876534),(1433,15704965174),(1435,131953609793590),(1437,1292583674616979482),(1438,14630469679),(1439,8855419025868774957083),(1440,1058448728716075162),(1441,1094503917571096746),(1444,35738154688538),(1446,8486186877131357364311),(1448,15033794656),(1449,3579078226249758760989),(1451,571996609764109550677930729494),(1452,132506990272685),(1453,1135012671898656924),(1454,1040432681274704047),(1455,8966135548799832473746),(1456,15033311328),(1457,16107962464),(1458,1094498968963571890),(1459,8929066404873044705419),(1460,1121528813870129327),(1461,1040432681274695830),(1462,7158124910807975280774),(1463,130305819254922),(1464,6272586602631016144947),(1465,1135043460841439346),(1466,3394471157979148427290),(1468,111829918476942290041921591),(1469,15369437304),(1470,11437499272096421175334),(1471,129757943210096),(1474,127008760782983),(1475,1121528813870399654),(1476,6510084143),(1478,136905372827849),(1479,16107962480),(1481,12617969311018801094687),(1482,131956429209654),(1483,837756402579128347),(1484,1085496717980573866),(1485,1026926829792256135),(1488,5030631863655154960185725377962144),(1489,73146875099735434166681735),(1490,125356138160300),(1491,34760196392146838867107869),(1492,12483043386),(1494,16107003982),(1496,7158183480145401471149),(1497,6936818041613878280222),(1498,11544018974),(1500,1139547061408858300),(1501,12886310976),(1502,34759975017706603835285526),(1504,824256600088977543),(1505,1135043461848514738),(1507,72844938756707060769087634),(1509,15033958464),(1510,102816283992218),(1511,1040455773099180166),(1512,1094503917571063974),(1513,1094503917638443174),(1515,9335142475223409205418),(1516,995415378779332754),(1517,6862977020473640075402),(1519,136354877866031),(1520,136355548954703),(1521,139104395583661),(1522,1139539913509134509),(1523,1139539913509036205),(1525,842269349196808334),(1526,131951194357894),(1527,85769491062812),(1528,131951865110556),(1531,8264979100320718872634),(1532,1121520017038639257),(1533,15302230183),(1534,123159932780623),(1535,16913268860),(1536,4612208486566060294173),(1537,711654509138894875),(1538,14630527066),(1540,1135026963334570077),(1541,16643981409),(1543,1139547611231781052),(1544,15033630744),(1545,6789208051429613420691),(1546,10552519480646496935958),(1547,123155503505432),(1548,6789122481387425939603),(1549,6789122482487206027411),(1550,8670987648018593210506),(1551,1058470170803527855),(1552,131951864963100),(1553,8634085150470546735193),(1555,16107913306),(1556,1966239),(1557,1966314),(1558,123709286932626),(1559,1040455770549117063),(1560,12987642871347533324375),(1561,132503836164269),(1562,1085464828720693278),(1563,138554573168781),(1564,1884334),(1565,1085496717980590253),(1566,130303873360038),(1567,8633913992795529773222),(1569,1121528814205739184),(1570,1121528814205984944),(1572,128658296782878),(1573,1013430876934217881),(1574,1139544862318485692),(1575,12765628834750780792858),(1576,103366643605651),(1577,10603585566),(1578,1094503917571219657),(1579,1117015867252736089),(1580,16644833400),(1581,1099011915513651410),(1582,963853889651286094),(1583,8043744303020015943879),(1584,8855446079355061280857),(1586,131956025909338),(1587,131951999180830),(1588,1080947479962837016),(1589,6863017556168821358738),(1590,1080987070233772121),(1591,1139516820946280621),(1593,869292046606909470),(1595,83017490464799),(1596,1085473624947933214),(1598,10552402388157576249399),(1599,9150454358654328373400),(1601,10469777436),(1604,15772459226),(1605,16175112368),(1606,8892384588107202551974),(1608,1117024664487215270),(1609,6494042131852153766027),(1611,134700376170642),(1616,1026926829792256142),(1617,16644407416),(1618,7158178974346951868550),(1619,846824135148410040490903928854),(1620,12765628834200420999194),(1622,139104395591853),(1623,1058442681200779430),(1624,8265136729060818509976),(1625,8412584596256037666991),(1627,15033679902),(1629,139104396075184),(1630,9298276039463032807607),(1632,9335169527061702738093),(1633,76171182140359338062487722),(1635,16242311282),(1636,1859756),(1637,127008895582380),(1639,869297544769167533),(1640,1876182),(1641,9298249016208954138736),(1642,103367400738063698075312153),(1643,8670843516337842946223),(1644,76171182131326297667141807),(1645,8634040080387332194393),(1646,8486484144393913065499),(1647,1026923530787463322),(1648,1094477526137757831),(1649,123155906158622),(1650,103367622207080622914215958),(1651,1139514622124212254),(1653,9150666051479267631279),(1659,9298240006267967250602),(1661,1040432681274720431),(1662,138554170458236),(1663,869298644481982494),(1664,66195846802871445708161179),(1665,1135044011537268920),(1666,11437499272096421175318),(1668,15704883306),(1670,15436873824),(1671,16913318012),(1672,14429143118),(1673,1409102),(1674,1974501),(1675,128658297012282),(1676,15705358383),(1677,981870484633411611),(1678,1288149350664855583),(1680,460559638038467831074751201311),(1681,571996609764109550677863374870),(1684,132502963740844),(1685,132504104591532),(1686,132504104566830),(1687,96768767647783),(1688,111829881547431942942285874),(1689,963853886832238615),(1690,7896044219949998620695),(1691,963870386016215063),(1692,15436447846),(1693,128658297274458),(1695,981891933634019483),(1698,8966176069101918019757),(1700,72846414748441684632535215),(1701,8486484127351483146333),(1702,15033172015),(1703,15033811040),(1704,1425521),(1707,11584825526706189361181),(1709,1916975),(1710,102266796662923),(1712,1099011913835569335),(1713,1067480117562171565),(1714,1058443230822129803),(1716,15705358510),(1717,1058470171944280203),(1718,10552519497145681133599),(1719,1040432681274515591),(1720,837770698042949747),(1721,1917158),(1722,1058470169058599051),(1723,1040455773099180175),(1724,16644915320),(1729,1085485169820164182),(1730,132506923163821),(1731,1139547611097522349),(1732,1414234198319259698),(1733,86445059002895919177457742),(1734,16242262130),(1735,15705047104),(1736,9150666047630171045977),(1737,136345952133207),(1738,16912449583),(1739,9150593984536695742522),(1741,981871590654828571),(1744,544983388030165023),(1745,13651113095329869389874),(1746,238050106335263),(1749,34760196392146838866862102),(1750,15436611648),(1755,14630576218),(1756,15436824666),(1757,121510666264714),(1758,4464521929141889785881),(1759,15436562490),(1760,15436316700),(1761,133605830647955),(1762,104580717184511244448808986),(1764,1026923531123081358),(1765,3948017612972643049498),(1766,842270998598467723),(1769,37783396492987538466078749),(1770,9150454355355390705816),(1771,1080980472493310064),(1772,133603750527158),(1773,9335137998015014060236),(1774,12765561280206010277919),(1775,3394610782212584628246),(1776,414381198463688735),(1778,1835180),(1779,132506923589807),(1780,15705260122),(1783,132506923311150),(1785,1085496717645291693),(1787,1022423230030520473),(1788,127008962429102),(1789,15705309280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084432 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0a2ffc0490bfd 0xe7441647db9532 0x209e0818dcc9017 0x281a415c98d0d2d) (w 0x11a41764831910a 0x11a6070868085db 0x20fe03481e90059 0x6840ee818705f9)) (q (w 0x334415b485583ca 0x1a426e80d70856 0x35243f642b7837a 0x79437e88550fea) (w 0x136426e80d7056e 0xaf215bc06909aa 0x2c2a37ec1e51332 0x13746964855856e))) (q (q (w 0x3242ac06910aa 0x1a2437c8f11912 0xb243bc8550256 0x1a414582bd03ca) (w 0x1a244fc877056e 0x107c09548bb89ba 0x35c3f78ba1030e 0x227c15b80691176)) (q (w 0x107e36682b790aa 0x18e4366c1870059 0x1a2c3a388010d5a 0x5540a782b700d2) (w 0x1a419a87ef083e 0x18e436681088c73 0x1b3603482b70492 0x18e415b859101b5)))) (q (q (q (w 0xb403440db8d9a 0x1a4637887680d3 0x36e06d82b70492 0xac20bdc1e502f5) (w 0xac641f80db81b6 0x8f2223c447056d 0x36c124852516f6 0x111c034423d856e)) (q (w 0x14f40aa823d0542 0x6f420f82b10e12 0x289a034c2b701b6 0x1a44f68877088e) (w 0xadc12480db0562 0x1a2c5f7868080d3 0x10cc2158cb681b7 0x17c26a85e8837b))) (q (q (w 0x37c02f423d9bd2 0x21bc0d084a68493 0x13f454f844b05ce 0xa8628b842f1912) (w 0x23940ef81cb0d81 0x6d40b781ad12fa 0x316c22583530a06 0x5be119842f1912)) (q (w 0x13643f78d851a71 0x21ba0dac4dd01ae 0x35745e142b19876 0x6842298be70a72) (w 0x112c158886f19d6 0x35c21781b5056f 0xa840b741b589ba 0xa866c2886e82df))))) (q (q (q (q (w 0x6d40b787ef085e 0x5be26784dd01ae 0x3a43a282911761 0x1e046f4805f047a) (w 0x137406b81e709aa 0x32b417c41b59856 0x137406b81e7036a 0x6d66fd84d51856)) (q (w 0x10bc26a816f1a12 0x5be21987110856 0x344a11ec98315c9 0x18fc2a142f982de) (w 0xcec24c849304c6 0x239c4628ddd1476 0xfcc074893b0b5e 0x1da46198bb086a7))) (q (q (w 0xd4c39b441f83ce 0xbe45f18047083e 0x30ac6ad879901ae 0x10bc3c784330e22) (w 0xbe6215816f0f22 0x1421a9c42f0542 0x6843e9441f8992 0x5bc3ca842f0a72)) (q (w 0x111e17c83530fde 0x12664be8cf703bd 0x1fbc2258447035a 0x21ba223c2f906a6) (w 0x112c217844717ce 0xd4e17c83530fde 0xbc42538a3f1a25 0xe341a5882905ce)))) (q (q (q (w 0x112c0b787950ed2 0x131c17c89cd151a 0x13a21a5c35301ae 0xe3625384b30a3a) (w 0x145c1f989590731 0x376c17384ab0f42 0x1404284838d00a2 0x131c2258a8d0696)) (q (w 0xd4c00d80d7139a 0x1e3c3c8879505f2 0x10ac217816f0ed2 0xe2c4bb827082df) (w 0x19a44a9873085f3 0x49a1a5c7d7100a 0xd60868107006a 0x41e32682430e95))) (q (q (w 0x218a1a9c151116d 0x3a439b43998ad2 0x32a2223c69f0f1e 0x57409344b381d2) (w 0x13260d0853882bb 0x1282281c1a10321 0x35b2191c3270646 0x25dc08643279a3a)) (q (w 0x126624c838a821b 0x1ac229cc1e71919 0x165438945919056 0x1d7c11b87fe8b2b) (w 0xe346ed45e98e56 0x206040815c871b 0x57618e81cd1471 0x1276274849d0321)))))) (q (q (q (q (q (w 0x1d3231cc0d91539 0x18fe48486750512 0x1e3a01ac0350241 0x170c30646cd9366) (w 0x128411384a88b87 0x128418f80508953 0x2234131431f8886 0x18361a081f707b6)) (q (w 0x1c2610e88a3070d 0x113c27c81f51179 0x2c8a415c4ef088a 0x1a400c437186e2) (w 0x112c254433f867e 0x190c12186b0907f 0x19ac13d894890ab 0x8c41b28bb490c7))) (q (q (w 0x120c1b88ad08463 0x225c11888cb06e3 0x1a6a118c6a70d3a 0x1ac4351806912da) (w 0x1aba43bc6b30cd6 0x8c443b889f8e22 0x1a7443388970812 0x69c48342318d4e)) (q (w 0x2cac446899a834f 0x2236215801890ef 0x1a6c23f88830641 0x17044aa82a90a52) (w 0x16d431d88210c7a 0xdc435883ed0d5e 0x225c35988cb034e 0xafa190c6a70d3a)))) (q (q (q (w 0x8e4321815718f2 0x1ac434b822f0b22 0x164663c82bc857f 0x22342dac3410dcd) (w 0x1a6c2c881570c86 0xafc19082750512 0x232c1b886b112aa 0x8c434b81a70d5e)) (q (w 0x225c35984090d46 0x1a9c34e88670cd6 0x277453841a7920a 0x35c6f38dda8463) (w 0x102c20b89cd1ae6 0x132c3c042bf8fde 0x1bcc6eb817905ce 0x144c20984170396))) (q (q (w 0xc8628982bf090e 0x19ec38d83411079 0xafa1b8c78f0e6e 0x12941668897090e) (w 0x72c0df81790642 0xafc28943218a26 0x10243798cc68813 0x10260e381cb181e)) (q (w 0x2440fb895b16f1 0x1646320867f0ce6 0x17bc30c8b79166d 0xdc44e083411656) (w 0x95c29a85090b22 0x106c1f6822f049a 0x1a419085130816 0x1b9435145918a7a))))) (q (q (q (q (w 0x164429d463b8e3e 0x1caa2c8c4090642 0xdc426787c116f2 0x16e449f82bf0de6) (w 0xfb4030822f0552 0x144c20584130836 0x18ea353c2570396 0x3e429d822f158e)) (q (w 0x1a9c0a682ad0b72 0x144c20583ed04f6 0x21cc435414d8642 0x14fc21b814d0e2a) (w 0xc841d685530a12 0x53628981c70396 0x1bcc34584cf06e1 0x106c1f6814d057e))) (q (q (w 0x154c28485130816 0x53612b81c70396 0x10b432086850cd5 0x106c1f6867f0682) (w 0x53424685130816 0x133c05c43718642 0x163421686f30b3e 0xd0459585f3057e)) (q (w 0x123412b841b07da 0x28dc351459f8a76 0x1b142dc8585085a 0xdc42cf86590eaa) (w 0x534246853b045e 0x72c20483210b22 0x1a8a0a6c5130816 0x3642168755124e)))) (q (q (q (w 0x6fc39d865904e2 0x12340e385130816 0xc8429d822f00d2 0x37c138869886e3) (w 0x2514399448d81b2 0x170430c82af1b46 0x12341eb85f30bde 0x6fc1b88341085a)) (q (w 0x144c2a9850907da 0x8bc03481c70396 0x13da1b8c3210a76 0x19fc138826d0682) (w 0xfb40df83710cea 0x154c284840b0836 0xdc60e381cb0a26 0xf5a246cbd70ce9))) (q (q (w 0x1a6227bc0df13c2 0x13de1f684f7085a 0x14f40f28d510e8d 0xd0426284f70e66) (w 0x106c0e58c0f091a 0xdc40e381bf0a26 0x1234117853a891b 0x2f5c39d448d8642)) (q (w 0x10240a68371091a 0x71c0e58c0f037e 0x2c7a0a6c5130816 0x12943d68c4f1156) (w 0x16e407c83d905fe 0x640348753055e 0x9c429d80d9045e 0x6fc0a6833f0f46))))))) (q (q (q (q (q (q (w 0x71c190840b07da 0x53621585130396 0x2262190c2370689 0xdc4564440982ae) (w 0xff42ee87c31982 0x21442780d90726 0xc9c68e81330262 0x1a8c21e84130836)) (q (w 0x1eec21587a3085a 0x182193c4290ee2 0x1d541b8c2af045e 0x1f0419385850b72) (w 0x10f421f8413066a 0xc9e214841b0f1e 0x1abc0cb88a50949 0x371413081f505fe))) (q (q (w 0x218c1ec833b0682 0x1a6c59580e104f6 0x16b41f6866b0d32 0xd0c09743d981f2) (w 0x377460183070602 0x19b433d86750c4e 0xfb4214842d0d06 0xcfc07c85850836)) (q (w 0x1bfc34543438856 0x19e433d8897099e 0x10ac668841b0852 0x13de26a8688891b) (w 0x106c062867b091a 0x1844248250891b 0x144e0a681c7037e 0x9b22c8cc5111ad)))) (q (q (q (w 0x36ea2cfc2710fbe 0x34540f945ad807e 0x376c0f845ef82f2 0x372c39a8781183e) (w 0xb343a7876914d6 0xdc2313c0df05a2 0x29342c283718b72 0x10f421f84130c77)) (q (w 0x14c4d383270836 0x1bfc2a582be8cf3 0xfb421487510272 0x18ec09cc8970836) (w 0xfb421486270cf2 0x10f421f84170826 0x105e2f7841b064e 0x12341a185130625))) (q (q (w 0x10f421f84130852 0x106c2f7842d064e 0x104c20b867706e2 0xd0e20d843d087e) (w 0x19ac34c83d915e5 0x131412843718d36 0x339c2c88221176a 0x20c28e8a8a882f)) (q (w 0xdc40308ce7082e 0x10b42f783430d42 0x104c20d84290856 0xd0e193843d087e) (w 0x33c529837904dd 0x88449e8696819f 0x33c042859103ea 0x33e030822f0d36))))) (q (q (q (q (w 0x33c2a784e918cd 0x1dc44040cf8d3e 0x16e42be81110556 0x1a641ec80e104f6) (w 0x1a84335869b019e 0x104c1f684290856 0x10b4193843d087e 0x18203bc3430836)) (q (w 0x106c21e843f0826 0x4462748c2a819f 0x77c5fd81c50342 0x131a110c8c903c2) (w 0x8821b8c9e509d2 0xdc406b81df04f2 0x4e44d342218836 0x4e63a787590ea2))) (q (q (w 0x19ca110c3430441 0x27406c848d0726 0x293409981310cfa 0x4e456285b90b0a) (w 0x10f4030841b0856 0x88420d8413087e 0x344a030c32700ee 0x1de4378d0909aa)) (q (w 0x7740f38a671855 0xf4067822300ee 0x20c00e80bd009a 0x18402781810b5a) (w 0x104c20d84290856 0xf6216843d087e 0x18606f8c030ce9 0x20a067c42b19a1)))) (q (q (q (w 0x1a40088007017a 0x22e447c85808107 0x106c215842d0106 0x10fc01e843d0826) (w 0x346c030873a807b 0xf6067803c8107 0xa6415e814d12a1 0x4d41eb40bd80d2)) (q (w 0x2f417287ea819f 0x10a421f843d007a 0x1c143a041358856 0x252c09a86070fc6) (w 0x6417980bd176a 0x10a4215842d00d2 0xf421e843f07da 0x1d8448582ac817b))) (q (q (w 0x239c2dc83d70682 0x1841da85870b0a 0x2f41f6842b067e 0x186214841b085a) (w 0x137406b83b11b19 0x1a2205ec79d0fc6 0x19ec26184d50d6a 0xd0406780d901be)) (q (w 0xce443840bd817a 0x10ac03080bd0f52 0x18620d842d07da 0x37c04485ed02d1) (w 0x1b2c3c687b10cae 0xfb4215867d0f4e 0x226030841b007a 0x198426786ff0cc5)))))) (q (q (q (q (q (w 0x194c32a889709aa 0x184044808d0cba 0x232a01ec429007a 0xf40d389070dfe) (w 0x1f0201ec42d0852 0x225c6f484cf0dfe 0xf43c787bb0ee2 0x79c159403d8852)) (q (w 0x1fac25f806189d2 0x10a4215803d05ca 0x2f624388968113 0xafa044c0891855) (w 0x22425c831f0896 0xb943f5843d087e 0xf6214842b007a 0x1a3a044c4f70cf5))) (q (q (w 0x16142dc81071626 0x90c041833f13b2 0xcfc2c789d8826b 0x57414f831c8273) (w 0x5a601e8749029b 0x5a409c814d0d19 0x10a409a8083007a 0x1d2a09ac42d0856)) (q (w 0x14244da868f0d8a 0x9d44858555063a 0x208401e81350556 0x27642c285b90b12) (w 0x10a4041842b067e 0x22ac3cf4135885a 0xf6c1c3832f00a6 0x1cea09cc34119ca)))) (q (q (q (w 0x4d409c867f1626 0x22a42c388e7011a 0x27642c285b90b12 0x10a4041842b067e) (w 0x23409c4135885a 0x1624454858711ce 0x536215833f13b2 0x133c225838d0ebd)) (q (w 0x5343b08dad1b1e 0x229c09a87550ea2 0x10b42148083007a 0x5366c28520826b) (w 0x133c06b86610cc6 0x4d432a84dd09aa 0x12c46844135807a 0x155c26a84cf0746))) (q (q (w 0x1d420b4cd13007a 0x30aa0d3c67b04f6 0x155c0b484b9097e 0x31433d4169807a) (w 0x113c1c642218f1e 0x257a111c8a71ae6 0xa7a110c4290442 0xdcc2d842799b0a)) (q (w 0xaae04e899b03ee 0x61c05980ab179d 0x36341a082ab0e52 0x88c13c844d1bd2) (w 0x1662059c275067e 0x88e0c3829f0342 0x1cac4cd888f0f0d 0x1a2c3e087fd0446))))) (q (q (q (q (w 0x35c0598c2b0fde 0x88426e84d5099e 0x20c215833f007a 0x9d409a842d0852) (w 0x9e43a340b382d2 0x135426780d70e8a 0x5a4059873709ba 0x269c13c89108167)) (q (w 0x5a405987511b1e 0x112c5f3829e8167 0x2cc26e87ef01ae 0x30aa09acc2b00a6) (w 0xf409a85570972 0x229c21584290fd6 0x1faa09ac0b3007a 0x10ac01e88a7097e))) (q (q (w 0x15b409a80b30852 0x241a059c03d026a 0xf421688cb029a 0x2cc62986950166) (w 0x149c43740b3885a 0x10a438888cb120e 0x31fa09ac0b3085a 0x155c03484090396)) (q (w 0x10a445387eb007a 0x2cc2158515007a 0x53414c87ea829b 0x2cc214842b114e) (w 0x15443f5414d807a 0xf44538429029a 0x8e43cf414d8856 0x1c6c32a853d0dca)))) (q (q (q (w 0x19ec02987370f3a 0x2cc034842b067e 0x266a0b4c14d026a 0x161c2d78d05148e) (w 0x12ca110c5890ace 0x7dc1a08d3114d2 0x252c6848bcf0b9a 0x4400383cd0e82)) (q (w 0x3324689886f001a 0x229c20487e317f6 0x1a4215833f007a 0x10a40a681350166) (w 0x88c26a81688447 0xe1c17587ec84f3 0xd042c488a906e6 0x1fdc3df8aef03ee))) (q (q (w 0x4d404182790cc2 0x1a4179833f0852 0x5a4215842d0166 0x9e60a6844d0446) (w 0x1c7c339823104b1 0x10ac19f82790c96 0x4d404180b300d2 0x88c0a6842d0852)) (q (w 0xbfc56d886e8463 0xd042c388e707b6 0x1cb438f867314e2 0x26245bc42598c96) (w 0x9e630b85af1336 0xa7e2ab84b107fd 0x9e414f82990fc5 0x12e443742798b0e)))))))) (q (q (q (q (q (q (q (w 0x1f0c4cd82750aae 0xf4118825904f2 0x16bc0a68083067e 0xbcc0b483b50b0e) (w 0x4d4111842b00d2 0x8c621684290166 0xc143a08adb0e89 0x1c4c1a0885f05fe)) (q (w 0x8c439d87490cea 0x53409a833f007a 0x10ac05980690852 0x37a2059c22302d2) (w 0xcfc2148d8d0272 0x22a42c388e70856 0x4e44a541358b12 0x10ac19f84290fc6))) (q (q (w 0x1624454858711ce 0x4d4059803d15d6 0x37a4575894a826b 0x2cc01e813501d2) (w 0x196209ac1330852 0xcbc1c34139902e 0x239c45483db029b 0xd0409c85870b12)) (q (w 0x195432c866501d2 0x10ac19f8429026a 0x35c415838c826b 0x135426e86630cc2) (w 0x1954453861b099e 0x5a619783808273 0x15642fa840506c2 0xf6c6ee8301060e)))) (q (q (q (w 0xd0409c85e50be2 0x1914328866501d2 0x23404a86550cb2 0x4d404282f30136) (w 0x10b401e84370a7e 0xcfc21480b3021e 0x12f443740958856 0x10a404a88cb120e)) (q (w 0x256059842d007a 0x26e034829b12a1 0x1fac25e8aeb1855 0x229c214842b012a) (w 0x110a04ac0b3007a 0x55415d85550a66 0x1d5209ac03d0536 0x1d1a09cc659046a))) (q (q (w 0x135426787450e0e 0x88e04a87371b7e 0x13743a282b701ad 0x1d0c39b842909aa) (w 0x2c541c2874905d6 0x27ec3a581071532 0xcfc01e87330446 0x34d439b84290e76)) (q (w 0x256216842b012a 0x2540aa81350135 0x2c5b740958166 0xb8403f8035024e) (w 0x34fc3b540358a3e 0x10a419481cf0246 0x2540a9842d114e 0x1fac01e85570166))))) (q (q (q (q (w 0x54c2ab8555006a 0xf445380b3012a 0xd6215842d0852 0x21bc04dc4d51a11) (w 0xa742148076820f 0x47a01ac0b3006a 0x1be106806f00ca 0x54c01e8bf90069)) (q (w 0x9b201ac0b3012a 0xc4c36087d300ba 0xbe202ec257114e 0xe4204ac26d09f6) (w 0x10b402e40b3929a 0x122401a803d0852 0x190a01ac03d006a 0x35ba01ec6b10742))) (q (q (w 0xcb41c2405d8496 0x2caa08fc5891152 0x49e1a08b1511d2 0x2b4a09ac31713d9) (w 0x15a452f41cf89de 0x1d5c535873c841b 0xb8a111c6810d4a 0x10742c942319556)) (q (w 0x9e60c8801a84b3 0x8c20f6c1ed1975 0x18246ed423182ba 0x142c5bc429f8962) (w 0x272c62a82e68557 0xb96182892085c7 0x1eb435589d90cc1 0x199c66a86b085d7)))) (q (q (q (w 0xbe63d988030f8a 0xc0642e880d102d 0xe4a182c0051745 0x8044ed805900e2) (w 0xc4e0c48c9080e3 0xc5e33d83330d01 0x1872182c0ab0609 0x330c251431f91de)) (q (w 0x1fe40cc82e4864f 0x221442e41998e96 0x2fec6648b8685cb 0xd0e04588168653) (w 0x1f321b0c483131d 0xe7c51a4371969a 0x29c085814286e7 0xad4659410b8096))) (q (q (w 0xde665982bc856b 0x674145859f13a5 0x322c1bc81510296 0x94c1c8cd2907a6) (w 0xe8e14688e100d2 0x56211ec3a50479 0x46a1c8c3910746 0x322c1c882b5026e)) (q (w 0x6440ce8ba48723 0x322c03483910906 0x2a5c5d2439189d6 0xe461c883a39916) (w 0x33621d8c4dd0f39 0xed60d5832719ee 0x12021d8c3b10e19 0x8f40bf82ed0b86)))))) (q (q (q (q (q (w 0x8e4014855f0436 0x22bc30285ab0122 0xa61f98a070bf6 0x12c465d8a4103d9) (w 0x57e0af81e082ff 0x21120f6c1e90721 0x86a176c023003a 0xe842a243918472)) (q (w 0xf6e125822887b3 0xec61d881e7198d 0x36342678a850ff9 0x4ca1d8c3b10f3a) (w 0xec43f1411f823e 0x4b6196812c8763 0x335a1ffc0a916d5 0xdec2104409852a))) (q (q (w 0x104e0e38cc886f7 0x2eea20bc2351229 0x61c0ee806903ce 0x774209826c8837) (w 0x106c4664413830e 0x2eea20dc0690356 0x61c0ee806914ce 0x1a435f8903007e)) (q (w 0x2c058804c883b 0x2c645e8903083a 0x2b40d08cc9179d 0x2c43a781ad030e) (w 0x332423e40b180d2 0xc012801d17b6 0x106c0c388bd0162 0x106e19688fa8163)))) (q (q (q (w 0x1a405887590d81 0x10740f388cc883b 0x684360441d80d2 0x1d64058841d03ba) (w 0x2c603486f5030e 0xca220ec0691b1e 0x207c5ae443d86ca 0x38433b443f99f6)) (q (w 0x12360aa86408913 0x23ca259c4dd0c91 0x42205ec231017a 0x2f441d84231830e) (w 0xfbc1f888108987 0x144e5b283b089f7 0x1a721afc28f06bd 0x52c06c81f50ba2))) (q (q (w 0x674129811b04da 0x181c0348719045e 0xd7c16882cf0ef6 0x1a400c82b9057a) (w 0x181a1afc28f1192 0x307a1afc35f03ca 0xf4228fc2d1059a 0x24b21afc06906be)) (q (w 0x1a42938bd7034a 0x145463f43d186be 0xa3c0348865037e 0xaf426289508a43) (w 0x31fa262c28f00d2 0x1a453d831d03de 0xd7c00d41ef851e 0x4dc0ac4533806a))))) (q (q (q (q (w 0xd7c49481ef0232 0x14844e284c5006a 0x271208cc3d10a66 0x94c18e8cb1026e) (w 0x131408c8035138a 0xa3c1e885330a42 0x1caa08cc60700d2 0x329a09bc6630122)) (q (w 0x34a0f7c65b0122 0x34e3e881371096 0xec2147c4610d81 0xd8c47c431d8a0e) (w 0xd7e29e80691252 0x169a1b1c221025d 0x5d43be43d183ee 0x38413f887682eb))) (q (q (w 0x141e1f68dde898b 0x274074831f0a35 0x14862158d32863f 0x2f82299c22709d1) (w 0x11c42764545904a 0x133c6bc87ff04ca 0x9c40e381cd03ba 0x6ac3f88ca30f3e)) (q (w 0x1e7c3f3854484cb 0x99c66b81d90356 0x1d8a133c2650f12 0x6045478b9b1692) (w 0x1e243f386b1009a 0x9d4132803b01b2 0xee0d5826704da 0x99401d804b0c05)))) (q (q (q (w 0xec2133cd790077 0x10c4884205840a 0x1532276cd8f1b5a 0x14438a884d0956) (w 0x13b422580b10e66 0x1d4c3ac8dad09ba 0x1d541fc875102de 0x363c01a87650852)) (q (w 0x151633b8bcb0d36 0x286c3af82f10649 0x36b426787330896 0x1d643a7816f09da) (w 0x1d9421487550ea2 0xb845e58d8f006a 0xc9633b854505b6 0x37c59d8a4d0d11))) (q (q (w 0x1354344890f0592 0x239c46285ea8593 0x1c6c0428b6a8a8b 0x279c3c3812f045e) (w 0x37c2a285bb0b0e 0x32433d879907f2 0x37a406b850d0592 0x5bc6b98d5b008e)) (q (w 0x1c4401a8429064a 0x31606289608593 0x3143de84291b6d 0x37043888429064a) (w 0x15165a080d6818b 0x31601a80c51a1d 0xd4192863f1691 0x31422580710106))))))) (q (q (q (q (q (q (w 0x1c44214816f0592 0x1e3c2cb87368a97 0x1422a6c4dd0f42 0xd6418982e109c6) (w 0x1645af8bd309fe 0x5bc0028c2f0312 0x68424c43138896 0xd44241828f0a9f)) (q (w 0x12622a8c44b056e 0xb6c02882b1044e 0x5bc22585511436 0x2c264857a8aa3) (w 0x153406b855100b2 0x10a4644803502de 0x1c5c3f545518896 0x15b6225816f0aab))) (q (q (w 0x10a464480430b01 0x32240b785510aaa 0x3142a5844b0852 0x31619282c90e22) (w 0x35dc2a5c6211565 0x5ec1c44551813a 0x30aa0bdc17906f2 0x3121bccd7316d2)) (q (w 0x25421682910516 0x332a04ac429034a 0x12d422645558856 0x19ea2bec8a1188a) (w 0x195438d87370df6 0x41a2c8c69f0f42 0x1b8434541078852 0x200433187c10e56)))) (q (q (q (w 0x5343bb45938d5a 0x161c2c488e71152 0xe8e0f483a2829b 0x18bc4a7860b1369) (w 0xec410083090bce 0xc2604682430b8a 0x47a2ccc41d1b59 0x32ba2cfc08d073e)) (q (w 0xccc68645a783ce 0x174647283b08b87 0x17ae01b86cd1059 0x20b22f6c5091899) (w 0xec22f7c03715b2 0x14141d845018a02 0x112e22583b08a0b 0x11322fac8590761))) (q (q (w 0x13bc105444d89de 0x145628a83b08417 0xec228cc5190761 0x13bc1ab434f869e) (w 0x80610083b086af 0xec2104c4ef0411 0x80c1d845178a2e 0x113e277844e8407)) (q (w 0xec2301c4ef137d 0x109c1d8460793b6 0x182655283b0884f 0xec2305ca7f0761) (w 0x231c1d846219052 0xdb61b683b08c4f 0x2b42206c40d0761 0x2a9c1d8463b89de))))) (q (q (q (q (w 0x19162778a9a8c83 0xec2324c6930761 0x13bc5224651965a 0xd461a883b08cbb) (w 0x2d9a332c7250761 0x20ec1d8467789de 0x19f665e83b08cf3 0xec2341cbc30761)) (q (w 0x13bc66046859436 0x1a4e2778cd28d1b 0xec234acce10761 0x21241d846a19406) (w 0x1aae60783b08d4f 0x2ee2357ca3d0761 0x35841d846b589de 0x1b2e5af83b08d7f))) (q (q (w 0xec2370cd450761 0x12bc1d8405980b2 0xf761ee83b0895f 0xec2373cb430761) (w 0x13bc571437f86fe 0x1ce03983b08de7 0xec237ac9af0761 0x13bc24546fb906a)) (q (w 0x63e277818e8917 0xec2293c4ef0a4d 0x370c1d846ff93a2 0xae01583b08e0b) (w 0xec21c7c38f0761 0x13fc1d847079bb2 0xde277803689ff 0xec2386c9c30761)))) (q (q (q (w 0x15ec1d847118fd6 0x8ce11983b08af7 0xec2392c8f30761 0x1b41d840438086) (w 0x1cb657883b080db 0xec239ac4ef1a05 0xe4c1d8447388e6 0x38e07183b08727)) (q (w 0xec23a4c4ef1579 0x8ac1d844418882 0x1d662778bd68457 0xec23b0cb030761) (w 0x13241d8415d82ba 0x1dae41f83b08993 0xec215bc2b70761 0x13bc037416f82de))) (q (q (w 0x96612c83b080df 0xbe2171c2e30761 0x13bc18242f989de 0x1dee50a83b0860b) (w 0xec2038c0710761 0x271c1d84781928e 0x2f605e83b08f0f 0xec20f7c4ef03dd)) (q (w 0xc941d844ed89da 0xb2616483b0864b 0xec2189c3130761 0x3141d8456d8ada) (w 0x25604a83b0818b 0xec22bec4ef0af9 0x13bc2f541bb8376 0x13be27785ee8763)))))) (q (q (q (q (q (w 0x1b04664845d08f1 0x17ae267805288f3 0xb84247824b0102 0x24042d6831105b6) (w 0x12c01083e9020a 0x19740b8898b016e 0x17442d38b6b00d2 0x7740e481c70946)) (q (w 0x78c61e84a5007e 0x602010c1870342 0x6840f180211852 0x37a2010c1870b4e) (w 0x27243eb403f83da 0x5426a86c88103 0x169e11b8dd2820b 0x16b661584831ae5))) (q (q (w 0xc02481ad15ad 0x198c198865a8bdf 0x6b42268bce8f3b 0x281c46183808f47) (w 0x1efa3d3c3f5073a 0x132c39547a98f92 0x6743ac47ad8e52 0x1f0e07381308f63)) (q (w 0x1bc43e4c4290541 0x135426e872b0e52 0x2452378c71b099e 0xed438747cd845e) (w 0xed622583b48fbf 0x2266f483f50111 0x1d72030c29f00c1 0x261426b87f90642)))) (q (q (q (w 0x7ac0f3851d01ae 0x1454230850909d2 0xa7e18e84610d82 0x118640583331299) (w 0x11843ab85df0689 0x10bc00c8c5908c3 0x7ac0e385530a12 0xfb425f821509d2)) (q (w 0x102e25f8a830816 0x8cc0e38c430ba9 0x57428a86ab081e 0x57625f81790816) (w 0x134a119c01309a5 0x102e26f801309fa 0x5e42058b8d117d 0x26146b9440b897e))) (q (q (w 0x155c3b781c1089e 0x102e0ae840b097e 0x102c207c2870d19 0xa4c35a440b82ba) (w 0xd94119828289a7 0x8ce25f8179097a 0x1a320fccaa103f1 0x35a2141c233053a)) (q (w 0x267441b44d797c6 0xb44167829e8a2b 0x12fc14e82830aa6 0x9640bc84d70a2a) (w 0x96625f829d0506 0x174426d83210eb5 0x147406b85d117be 0x5e412c8cbb03ce))))) (q (q (q (q (w 0xa0c2a985090466 0x8ce1af84bf053a 0x1cf439c84b70d31 0x85400c86750e76) (w 0x18bc2968d7884b3 0xa765ac80d68507 0x64214fc1e708ad 0x24346ed4321833a)) (q (w 0x346447180d686bf 0x1d0c3be8be50526 0x30ec1908d1689af 0x135c26d80d703ce) (w 0xa7226bc44f042a 0x266a14ec4bf09b6 0x1d6c26dc27b12ce 0x8cc14e8cdd0d0e))) (q (q (w 0xa7626b840b12ae 0x1d5226bc5df11b5 0x11a43db44898912 0x145607087c488d3) (w 0x1d44294c6290a51 0x103a2eac94d0f3e 0x14a214ec29d1b0e 0x1454347440f846e)) (q (w 0xa1c3554515881e 0x2cf423081988a53 0x11fc06b82570baa 0xfb44ab81e709ca) (w 0x1aac01580191be6 0x154c1bb8423053a 0x32b40e385570816 0x66610a8233097e)))) (q (q (q (w 0x11fc0cc85150911 0xa74355895709ca 0x32b40e382330816 0x292c2074199897e) (w 0x27bc2ab874b038e 0xa7c5254461897e 0xa7e3a58745081e 0x11fc22b840f0ff1)) (q (w 0x108c16b88e309ca 0xa7c149855306ee 0x1184119840b097e 0xa1c626429f8332) (w 0xa7c6f984230a32 0xa74119840b08c2 0x37cc43c429f8332 0x238c2a983770846))) (q (q (w 0x1d3c39982930aae 0x8cc20584bf053e 0x12fc294819912ae 0xa1c57b4199853a) (w 0xafa0ccc1990a12 0x662143c897133a 0xb440304199806a 0x66413a85570816)) (q (w 0x155c0bc8287097e 0x18625f819904ea 0x37cc4ab845712c5 0xddc21184e903ce) (w 0x155c20580610aa6 0x66413a86ab0466 0x1fe20bcc29d097e 0x6449a84571016))))))))) (q (q (q (q (q (q (q (q (w 0x5e41f682150056 0x108c6f984e903ce 0x1aac284837700c2 0x66413a85570aa6) (w 0x12fc2058233053a 0x38413d8b748057 0x19c18e406183ee 0x5e622583aa80cf)) (q (w 0x12c420681f905cd 0x1e620ccc44b0692 0xbfc24b84450952 0x239c30b83d50a36) (w 0x7e6218878f0682 0x8ce16f845d1115 0x1e3c36387670751 0xa7e06984cf050f))) (q (q (w 0x1da143c4dd050d 0x10b4218898f0a4e 0x1e3c5d38790857f 0x34c42984cf0cf6) (w 0x180461881ee85af 0x291c12e42df8bca 0xb7c2d485b316fa 0x1a400c8a0903ee)) (q (w 0x1c845a9867284bb 0x97438982f713d6 0x57c0ef817d032e 0x10c409482d703d2) (w 0x10cc0348019085a 0x57e09d814b028e 0x192c1b9832f0f4d 0x1c6c390872f0ce6)))) (q (q (q (w 0x6409482f713d6 0x10c421689370866 0x7a44c3803e84bb 0xfe49b8069053e) (w 0x25e432d89b70fa9 0xb7c316803f0fae 0x10c4231815f04ba 0x10cc0348019085a)) (q (w 0xafc09d814b028e 0x6846228c2a807f 0x32843ec81df038a 0x10b4219803f0796) (w 0x263a01fc13b0296 0x32840ef8227188a 0xfc1ca8c571556 0x10b409d814b0866))) (q (q (w 0x73c0f5857c807f 0x10f4614415f8652 0x73e034803f1bf2 0x19543d080290f3d) (w 0x1374268878f0f22 0x35c0e7825d0053 0x51c0a582bf007e 0x64216843108c6)) (q (w 0x375201fc43300d2 0x7ae03481cf83d2 0x7ac069829f16c1 0x315c12e802901ae) (w 0x10cc034801908c6 0x10c42168937007e 0x1cf41d187d08053 0x1edc49b8127099e))))) (q (q (q (q (w 0x196c04886810f22 0x34e03487210032 0x34c1ca815f131d 0x57c63440d38796) (w 0x641ca839f18ba 0x36145d2412780d2 0xde414f815f83d2 0x6423180d3024e)) (q (w 0x34e1e5893700d2 0x24dc06182870031 0x34c06b8d4d01ae 0x10cc03484630052) (w 0xa6218842d007e 0x30e00c8c61053d 0x1da069c4ef0f3d 0x131439b412782f6))) (q (q (w 0x135433d871b0f42 0x2ff40b3417b8682 0x1ca4262874483d7 0xd040bd87fb0d12) (w 0x6c093812903d6 0xfc21689370052 0x10c421980690032 0x2ffc13f811282f7)) (q (w 0x2cac07085f30b06 0x57c00d41138682 0x57e2188c89085a 0x214422c811317e1) (w 0x49c0bd815f16c6 0x4a449b80290036 0xfc2198019085a 0x37ea014c43100d2)))) (q (q (q (w 0xa445b85d7085a 0xa445b886f007e 0x16d20afc431007e 0x13743c7879f006e) (w 0x131c47b807682f7 0xa40af80d703d7 0x196a014c03f0862 0x226400d83ed0186)) (q (w 0x35a061c0691172 0x7ac0afc0771172 0x149c06141eb8862 0x10b423181eb00ee) (w 0x10cc014803f0862 0x14f4263815e8187 0x2fc218806904a6 0x30e01f80290186))) (q (q (w 0x30c15d829900ed 0xa6014803f0862 0xcc43a38d850e81 0x6c26a8745007f) (w 0x10b439b873d0c9a 0x25c04f892e8187 0x1b6c07c8d0507aa 0x21743f285b90682)) (q (w 0xe741cb88c10dd2 0x57e21684330bb6 0x57c3b1839d0bb5 0x36145a8415f8052) (w 0x1f3c26781eb8fa2 0x11e4010844c84bb 0x2a40c388bd179e 0x10b400d84330c8a)))))) (q (q (q (q (q (w 0x6c0af825c8043 0x30820afc4d5085a 0x4fc09d8dbb0246 0x129408981c70392) (w 0x112461e81dd03c6 0x10c46c281a1085a 0x2df44a1851a8227 0x1114089817d166e)) (q (w 0x21bc0d08d850932 0x44e219833f0862 0x44c68483650a81 0x840af825d09aa) (w 0x1354216801b045e 0x37ea089c433067e 0xfcc0afc4cf03d6 0x44e216801b0226))) (q (q (w 0x133c4008d850ddd 0x6c08981eb808e 0x36141424113885a 0x1eec2678de90f82) (w 0x10b400d84310226 0x97630a82aa8227 0x9743cf89d51301 0x1c6c3d086cd04fa)) (q (w 0x44c3c787910ea2 0xa421684310042 0x198a010c433067e 0x176c2678c5713aa) (w 0x196c32a865907e6 0x10b4010864f0cd2 0x10cc19f80290862 0xa8433140218186)))) (q (q (q (w 0x135426780d70cc2 0x684226411389ba 0x9760f081dd1aee 0x79c1948cc90465) (w 0x44c00d8c2913da 0xa1621684330862 0x11e46b181c70d69 0x9440548187117a)) (q (w 0xa1e216801b0052 0xa660c3825d1749 0x61c45e825d08f1 0xa421982510152) (w 0xa1c14fc42d0036 0x8421882850226 0xa161ce83a88227 0x10c43c7846307da))) (q (q (w 0x10b43c887670d8e 0x22f40a2806e850f 0x94433d81c90152 0xa1c14f8ab51a26) (w 0x10cc19f879f073a 0x1d443c884310f1e 0x1be216801b0052 0x16ec57583ed03f1)) (q (w 0xa43a882af1856 0xfd403040a9853a 0x92c38d80a90cf6 0x1d4432a806f1a26) (w 0x84089878f0f22 0x10b4219833f0186 0x8611780290862 0x9c449c83651855))))) (q (q (q (q (w 0x281c06c82ff0f3e 0x3e430083d707aa 0x67415785b90b7e 0x1e443c782930d9a) (w 0x4fc48140618ea2 0x67403086f304e2 0xd04014842d1a26 0x6c11284310f1e)) (q (w 0x84117842d0caa 0x22f4135890280c3 0x6740d5809a80df 0x77c5ad86f28137) (w 0x1ec43ec409b8136 0x4fc037809b13ae 0xa421880f1027a 0xff2037c42d0036))) (q (q (w 0xeec4c7409b93ae 0x9c4218809b0546 0x10b400d802904a2 0x8cc008409b80de) (w 0x82c04d82911992 0x1bc13882730866 0xedc0e384788023 0x9cc1388011030e)) (q (w 0x46037842d0036 0x67466482330fa5 0x10b4219801b0022 0x9541b28c688023) (w 0x184008865b0c8e 0x46014842d0042 0xa443348c0910f5 0x12ca010c2750526)))) (q (q (q (w 0x315c333802111c6 0x10b432d879d06ca 0x10cc32984310caa 0x1861f985da8043) (w 0x5a2010c0210c8d 0x10ec51a85fb115e 0x6245e3406f8682 0x26e0028009000e)) (q (w 0x5045e68c130e91 0x6744e9813f0276 0x8cc04d8bcf17f6 0x10b400d83ff089a) (w 0x6c21882a10866 0x84216898f085a 0x25c51740218022 0x18641c3851b013e))) (q (q (w 0x16c4183832f0bca 0xd04131860d0b66 0x2bf43db409783ee 0x1f0204fc42d0862) (w 0x2a62678de90542 0x11a4061c4d5012d 0x1dcc3c8873d0e42 0x9ec38a41138da6)) (q (w 0x15ac131826103ee 0x386070880f0be6 0x133c34482a10d15 0x1d020b4c67b09aa) (w 0x5a407083a70342 0x44c0cb833f0682 0xffc2188463032e 0xa4008842d0036))))))) (q (q (q (q (q (q (w 0x2fc010833f013e 0x7e60a281698866 0x30ac2388be70931 0x7ce348853b03e6) (w 0x2d4c51a832f0e6d 0xfd41a087a7073a 0x2d4c03787368417 0x82c60581f3072a)) (q (w 0x320c1fa81df0682 0xa400884310417 0x10cc05f8021067e 0x7e40f18145013e) (w 0x7e6216801b0276 0x1c84340846909b5 0x5140fc87570e7a 0xffc01080290862))) (q (q (w 0x2fc008842d0036 0x8960af879083f3 0x10b43c8815f0035 0x2c541ca81f284c3) (w 0x21410e85a90bca 0x267c077814303e7 0x78c017817d0312 0x44216801b0862)) (q (w 0x2fc010833f0052 0x9840fc809f0866 0x1d4068835684d7 0x10cc21880a100fa) (w 0x7640b88bce80eb 0x346219804b0092 0x78c0a1817d03e5 0xcfc218807501a2)))) (q (q (q (w 0x8240fc809f0866 0x84216801b07fe 0x1d601480bf0022 0x1d603a813f04d5) (w 0xcfc218820b03c5 0x84008801b0866 0x10b4130809f017e 0x203c64141f38052)) (q (w 0x111428d861b0be2 0x42c0f981d9179e 0xd04216801b0862 0x2fc010833f013e) (w 0x42e13081f90866 0x6c0a08c1901a1 0x3bc4cf40d1885a 0x245c271841e81df))) (q (q (w 0x128c25384cf0396 0x35e43cf84770922 0x2c5428d839d088a 0x169417485e50c2e) (w 0x21410e87090b52 0x5f40c480ef0286 0x1d406881e3005e 0x6c21881f70216)) (q (w 0x27c1a08011085a 0x10cc05f8021067e 0xffc597826103f2 0x2fc008842d0036) (w 0x841308ba904c2 0x1e8c5b6402f817e 0x8450440759226 0x13e2068c42d017e))))) (q (q (q (q (w 0x179c30e83810132 0xc540fb82630ad6 0x36406a8341072a 0xcfc00883ff0286) (w 0x27c21980bf0042 0x6c0eb81d5032e 0x29c03a4099885a 0x75c06880990142)) (q (w 0x6c219802f03aa 0x32017c1f9085a 0x12a4088400d833e 0x5ac0b882cd044e) (w 0x78405380a1001a 0x10b400d802f0282 0x1d622d8232801b 0x2666fd839d1af1))) (q (q (w 0x3621980750019 0x2fc00881f901a9 0xbc0f040a1801a 0x30a053c04b0312) (w 0x1af436481610582 0x19ec33680c281a3 0xd0430680e1058a 0x30c5928a008187)) (q (w 0x10406880ed0226 0x1060cb834101b2 0x1ba061c1451831 0x1be39b873d164a) (w 0x5a464980c302e1 0xbc0a181db1aee 0x10c4231804103f2 0x10cc010833f0052)))) (q (q (q (w 0xc541ca800d013e 0x10b400d83ff0142 0x6c05380bf0022 0x6240f1400d885a) (w 0xbc0ef40418096 0x286216801b001a 0xe2c06a85ad1611 0x1fc0bb817102ea)) (q (w 0x10cc2188ba500fa 0x4ec0a080cd0092 0x2d8a024c42d0036 0xf22053c0db16a6) (w 0x29c49580c393da 0xd041ca837500de 0x33402480d5067e 0x28409d8141005e))) (q (q (w 0x8404f800d0082 0x118c05f801b0022 0x10cc03a8431085a 0x464f68c56801b) (w 0x1c840f782350b15 0x1e42010c0190eae 0x18ac20e402f98ba 0x315c4f68c6c8083)) (q (w 0x1be03a82988093 0x45204fc9ed131d 0x32ec36640a1885a 0x1e3c36387670752) (w 0x118c26384dd1ab6 0x1ba024c0491a9a 0x1c02037ca190866 0x10b4037879102be)))))) (q (q (q (q (q (w 0x10c421980a10092 0x35da024c42d001a 0x7740f081ab089a 0x341b083ac80df) (w 0x29e0148049085a 0x1f6a068c01118c1 0x24414283b107da 0x195438d879f0682)) (q (w 0x1e3c36387670ea2 0x34405385d30666 0x10b4006843108c6 0xa402484330032) (w 0x86010865a814f 0x840088335035d 0x3421880a70f22 0x10cc024842d0052))) (q (q (w 0x4404f83ae8023 0x46216800d0866 0xea41f6817f0d99 0x13746ad86c70ece) (w 0x35340cd81d108c6 0x8426e802e8043 0x4a40e881f10142 0xa400684310866)) (q (w 0xca2006c011085a 0x10c403b402183ce 0x3406b8c2903ce 0x24c43ea400d8022) (w 0xa603a8cca8023 0x335a024c4cb035d 0x121c30140758a3e 0x26a43b2409f85ba)))) (q (q (q (w 0xfe446c40a18c7e 0x35e409a8c2a814f 0x133c3ca40d19ab6 0x36e22f845d16fe) (w 0x2aba070c8311245 0x22c429640ed84fa 0x3a440a40ef8706 0x18fc399410b902e)) (q (w 0x4e448a40a18142 0x2f62088c71f0eaa 0xd4c5d2411387c6 0x36c173411581b6) (w 0x4e606d89f2826b 0x1a0a1c0db0c11 0x36c31d400781b6 0x5a606d8acc82c3))) (q (q (w 0x19420bac0db15a9 0x36c360417f81b6 0x75e06d8ba4833f 0x32ca0ecc0db19bd) (w 0x36c3e941db81b6 0x7ce06d8b7283e3 0x17720fcc0db0df5 0x36c6e4420981b6)) (q (w 0x46e06d811a8417 0x1f62119c0db10cd 0x36c388426181b6 0x9c606d857a84d7) (w 0x1092139c0db0bfd 0x36c0e1428581b6 0x10e06d80428387 0x2fea143c0db0a39))))) (q (q (q (q (w 0x36c412429381b6 0xa7606d85608533 0xe3214fc0db103d 0x36c17142a381b6) (w 0xafe06d83288577 0x2f215ac0db0569 0x36c2b640bd81b6 0xb1606d85548583)) (q (w 0x10f216bc0db087d 0x36c27642df81b6 0x66606d819885c7 0x8204dc0db0135) (w 0x2441c8402181b6 0x51c47b81d681b7 0x9d45518922828f 0x9be52181f504de))) (q (q (w 0x15618d80550181 0x1a92173c3531769 0x338c0b342f7932a 0xc6e26a8766860f) (w 0xa5a08ac1e90229 0xccc3b3429784a6 0xd260e180748653 0x1bda194c3290ee5)) (q (w 0x10a43b384dd0542 0xc6e18d877f0652 0x12ea194c1db00e9 0xcd43b34357915e) (w 0x2f941498c90866b 0xd8622583b507ba 0xc6e18d83350f05 0x19f219ac4b513bd)))) (q (q (q (w 0x9ec6ab43739992 0x1f5c08c875686ef 0xa3c04a820686f3 0xc441608406840f) (w 0x192416e82e102fe 0x112c0b78059040e 0x1426181890316 0x81c02c417f8006)) (q (w 0x112c0bf83510856 0x5fe261818b000a 0x1b2c02c84ff056d 0x132443742078896) (w 0x5bc02182070016 0x10e0bf844b031a 0x80c38280670249 0x127c0b68323077e))) (q (q (w 0xe2c16683111b76 0x19e0b78071080e 0x44e61681130e39 0x48c0928153192d) (w 0x8cc24385228247 0x44c28081230c4e 0xe40228b99064e 0x2c4bb84a90526)) (q (w 0xd40628067001e 0x1884225816f085a 0x10c0c3806902fe 0x12e40a140398986) (w 0x174410f828f053a 0x112c25381350c22 0x50c16f87de8087 0xd6402186cb006a)))))))) (q (q (q (q (q (q (w 0xc44324800b00b2 0x1b9c09a82fb05de 0xe4165844b094e 0x43409280c48087) (w 0x1a8461b8069085a 0xc9c1a784ff06de 0x182c3b08517017a 0xb2c25382bb0ba2)) (q (w 0x10c313836d0072 0x123c34240678896 0x188c0b782f4817b 0xb7401c85d11732) (w 0x2f2086c44b0086 0x10c16e810d02de 0x14c4635404380ce 0xc740028027004a))) (q (q (w 0x317c17a8685012a 0x112c215826b0c92 0x18cc34140678072 0x14416d80670286) (w 0x11401a80390896 0x142022c0430c82 0x116225804505c2 0x138c16081e1080d)) (q (w 0x1a140018b85004e 0xb7401c816f05ea 0x127c01a82e10cca 0x9e2258043008a) (w 0x19c0a1816f18bd 0x14601380350072 0x164038800b0361 0x19240ea828f0e1e)))) (q (q (q (w 0xbec177866509d6 0xe422582db0c22 0x1140e2849f006a 0x2e02880270086) (w 0x7ea013cab3113d 0x30044fe805b072e 0x19cc24a8ab70806 0x9c39887130e42)) (q (w 0x16fc2c28601113e 0x28419282a90b72 0x6240264027867e 0x1b9c0ee81df061e) (w 0x6c0f281a10322 0x1a4218842904a6 0x10e0208dac8073 0x162022c16f0869))) (q (q (w 0x3ec079811d02de 0x1a9c14880070402 0x16605b874680a3 0x7c202dcbeb04c1) (w 0x7a415e81910382 0x642033c06916d2 0x37413f8355032e 0x22c0f48b6900d2)) (q (w 0x28615a8074812b 0x197c34380951b7e 0x136468789050e4e 0x7a45b4853d00d2) (w 0x2860f480a0812b 0x10a424e84b504e1 0x2842c884e90856 0x14f45b481e9012a))))) (q (q (q (q (w 0x5540ab814f00d2 0x1cac04e8362812b 0x232c00c84cf0c6a 0x10b421580530016) (w 0x1fbc12b80690852 0xae46c481dc8143 0x341410e822f02fa 0x161c2c485af0ace)) (q (w 0x133c39581f70266 0x212c02f40bd80d2 0x2b3c31a87c102a2 0x22c19f8663085e) (w 0x1a4267872b013a 0x5f40d9831c821b 0x30bc254878707ca 0x6ec022816f0ace))) (q (q (w 0x43409980bd0b12 0x1a426787d10e56 0x232c05087ef04ae 0x77c0fa85508143) (w 0x641f281a1063a 0x1140b784a91a26 0x2f638d87ef0376 0x27dc086c54b04b9)) (q (w 0xd8c68980e91a22 0x28438d80bd03ee 0x5aa050c0690fde 0x6ac025813f040a) (w 0x12e28f898711ba 0xc6c1f883ef1459 0x5bc229826a817b 0x47610980bc8227)))) (q (q (q (w 0x2041a5843b0182 0x149405f87e90fae 0x2fe11a8a7c8103 0x13aa091c29f131d) (w 0x4fe2d68c2b0042 0x112c158854f03f1 0x57a0a1c43107ba 0x34320a7c333085a)) (q (w 0x53c0164151801a 0x57e22787ca829f 0x3c408d417f801a 0x9d4064827d0e6e) (w 0x1e8436689410f42 0x8bc689817f0e4a 0x10c429a853b0a12 0x10b400d87910ea2))) (q (q (w 0x120c5d6879882ff 0x6c689830d0286 0x5fe3cf817f085a 0x64622787cb1a25) (w 0x1e441ce817f001a 0x10b41ca814f005e 0x9a0a7c4330032 0x8bc03284a30842)) (q (w 0x17d40bb81a1016a 0x121c318828f0a76 0xfa428b8135063a 0xb3418583df07ca) (w 0x112c3b583511ad6 0x9aa013c16f07ba 0x1960b7838f0522 0xa2434480f105d5)))))) (q (q (q (q (q (w 0x3644ff84af0926 0x16342fe83f302de 0x5fe2fd80f90c0a 0x115c16b822f1035) (w 0x1afa0a4c1490e8a 0x14240a4872d0c72 0x15242a1827504fa 0x23142fd80f90c0a)) (q (w 0x33ec15941b38bfa 0x1cb413a82a9045e 0x18142e0820102fe 0x10dc03480410366) (w 0x25ac0a4417f87e6 0x10dc034804102fe 0x1220a4c6050b82 0x10ec6118c5705be))) (q (q (w 0xfcc21b816f0292 0x5261b887aa8093 0x34343e88b690445 0x1e44218801b099e) (w 0x2d45a8417f8852 0x27447082210896 0xcfc5ae872109ae 0x1a94340873d01ba)) (q (w 0x1f442c285b90862 0x10bc6868791099e 0xe20d9c4291bf6 0x2c43908b510dca) (w 0xcfc11786c511b6 0x1cf421886a503a2 0x10bc686801b0d02 0x88a01cc4291bf6)))) (q (q (q (w 0x1f4401c81b303d2 0x16142dc801b099e 0x1a0439e80dd0262 0x10a43c884310d4a) (w 0x10a44c7403982fe 0x5fe19980388163 0x1d440d3820d1081 0x21404e871b00d2)) (q (w 0xf4c0b3842f067e 0x10c45cb867b0e6e 0x30c45f18d128367 0x6cc09785850bf6) (w 0x59c05884290036 0x5fc2188b9707a6 0x2c6217833f0072 0x1a40fa83770ea1))) (q (q (w 0x28ac042871b07b6 0x6ce2c6856b13fa 0x83c51181650a21 0x9fc2a384950a12) (w 0x22ac2e58bff0c3e 0x14941ca83970872 0x59618d83370f26 0x59455b88ab0f41)) (q (w 0x181431e898f0cf6 0x1cdc33d8b970366 0x10bc19f83d302ce 0x2c401c84290862) (w 0x2984560403982fe 0x4cc52f8d348163 0x2c66c580b119c6 0xe4217833f07a6))))) (q (q (q (w 0x1f420b2c4310852 0x137426780d716d2 0x1cf42c787571a1a 0x5fe21481650666) (w 0x1e842c7853d0ea1 0x317439b8981156e 0x10a4217817f0f22 0x5942c285fb0072)) (q (w 0x4b20b2c429062e 0x1e4439e868101ba 0x344a096c33f011a 0x362c2c7875111f2) (w 0xccc6188c830e6e 0xf4c183898f025a 0x315c2188159067e 0x10bc214803902ca))) (q (w 0x18142c680b0825b 0xe4218833f07a6 0x3042058c42f0852 0xe421480b1025a) (w 0x30744bb86768163 0x13746b980d7025b 0x159889e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1409159),(5,1058472921126355058),(6,15503450227),(8,9298276029017134923869),(10,1053922586415644778),(12,14362787926),(13,15033811097),(16,1121528813869998255),(19,2776762681027970443600542586973325955267756146),(20,15503900844),(21,139104395567159),(22,1425487),(23,1008923974476439630),(25,19109802617489906538005272892369387551),(26,2072801),(27,1135043453391888462),(28,120409006768281),(29,9150643509288452087928),(30,9150296712869919252510),(31,8670807480387957809210),(32,1040454672111296576),(33,123158188712000),(34,123159933337714),(35,16913350780),(36,579425760603833660335813566555),(37,71031291777372783742369906),(39,11678236815),(40,6899906535768206827634),(41,16107970638),(42,3122240456195116081670165679162816794684637190),(44,1080964527627829306),(45,102816082509966),(46,1121523313090437255),(47,414381198799003674),(48,37783175050993312446734415),(49,28789956634),(50,65893615347971635496927346),(51,1121528811319845024),(52,1581239),(54,56524071293057989585592434),(55,69823362131478281614311539),(56,8338910223695779127410),(57,1099002566376079474),(58,1058449279075877039),(59,1786028),(60,117659623874646),(64,34349213789589286144488206657663754283497449267222),(65,8043618172539943247899),(68,1053962170041901149),(73,139103456174267),(74,75264524660123814572974241),(75,1282437145588588169503867508872468180469301274),(76,1117021365481447511),(77,1085494515534651527),(79,9298280536464919437427),(80,338961119060049169418615461741212018663446),(81,824242854582894622),(82,7969961801733878522003),(83,104576695600647841765367834),(84,119858512216143),(86,532372856547274895651708911754),(88,14698365084),(89,74961296887361751136976946),(90,1058470169931014317),(91,1080966727188471920),(92,9187311815254338101326),(94,307044495029306098179413598260),(95,391848905400377369),(97,596756922666754781139208569008),(98,1013415479879106674),(99,138554169999484),(100,1134992873239355453),(101,11807051246234491912304),(103,3394610782210705539094),(104,128658364178552),(105,623996738956549883844738269240),(107,1425454),(109,11437526309087280939033),(112,36573585126071831024336951),(113,6936818045460558168178),(117,8523413693229625106566),(118,37783396411922745173434393),(119,36573843362474465589395478),(122,138553901154351),(123,842259452384034894),(124,3383643),(130,128652659474566),(131,15100903503),(132,1121499123901980838),(133,3357676757270472679446),(134,314456467453971808286487033129819756027926),(136,65893541538460295594500118),(137,8670987648018593210482),(138,1085473624813707417),(139,824254950485975175),(140,139102583791803),(141,103366643802266),(142,307044495029306098179413598229),(143,396364601266266134),(145,123157316247727),(147,981890834189639840),(149,16107536463),(150,71032730812568316050530419),(154,116561924391106),(155,8855256894083166822423),(156,1013429226861772953),(159,136904903024815),(161,75264303281156890840785010),(163,8892199935024854982813),(164,8486511197880870289497),(166,710612342524821478048868286486),(167,105565331382361),(168,123155973562464),(172,8486484161441712463951),(173,9298280512273448853643),(174,9335137989215363416119),(175,126455447969870),(176,76171514199764863985320051),(177,1425511),(179,6040436766),(180,1121515617918664857),(181,873790146729820294),(182,873792345753075846),(183,1761394),(184,124804368777350),(185,14362001455),(186,75264524660127665011499202),(187,873793445264703622),(188,8670992131822111547446),(189,623996741243946143484949684249),(192,10604404879),(193,14352026281799475060742),(198,8523413684433464967302),(199,8486340044604436758643),(200,15435980878),(201,8597223194668955984042),(204,76473450479741744027549810),(205,6510297118),(207,1466540),(209,9298167939323516395550),(211,864776895597092923),(215,8855446079355061403737),(216,837765199746654346),(218,8634085152670979055647),(219,1053944579064422538),(221,16107987058),(222,1761310),(225,851283145722814621),(231,74962293016045332221657240),(233,292766963208503318),(235,11812593836),(236,102815746990234),(237,869298644482130095),(245,138550210166863),(246,8892339555959957741659),(247,56829040619362911808916063675453464631),(248,1409195),(249,138555109507186),(252,11544027250),(254,11289920815357093109778),(256,102816619585650),(260,12282331286),(261,102816082608270),(264,14020966716625669070901),(274,15033819232),(275,1941675),(277,842273745229897842),(280,9187518983037966016687),(281,1013431425616593053),(285,1441187618846318617),(286,37783396443450693088903193),(288,35737886253082),(291,414381198799233055),(292,414381198799003677),(300,4543799557759496850596632258363447),(303,37783175050993310567456799),(304,11745460366),(306,9150643509288452178040),(307,1116995523670302840),(308,66195846811884692344004763),(309,119861130133618),(311,6288010013254819122724426576486431),(313,102816082550923),(315,8892371075659052998829),(316,8486511180290295414937),(320,1058470169796780186),(321,15939103901042480971832),(322,120409073991837),(323,1450155),(329,1409191),(331,74960522079070811778687128),(332,1085465928232419494),(335,132503165083823),(336,132506923516079),(337,1139543212648317146),(339,2398346976348290105366),(341,916113412467674390415538610231),(344,1085496717980942511),(345,1917102),(346,869298644482121889),(347,9150643533480593842290),(349,8671010165468115255410),(351,136905372786860),(353,37783175050993312446734358),(354,15503990956),(355,8634098644228005576842),(356,8634089641975949262962),(361,1805998431794724930),(363,1085494516138827951),(367,16712081639),(369,1013415481824919616),(370,1589839392301080632),(371,7121231429258632699934),(374,1058448728514551943),(376,72846525446946367144100034),(377,963870386419859479),(379,8265010637068486033438),(380,6937198168602709920719459677266008),(382,129208052736173),(384,37782289463144991978414102),(385,1139543212648046767),(386,6863013050369298194547),(388,3793263719720637203357147699863577),(393,581901641973829659772786368626),(394,14564114486),(397,67),(398,124258908258418),(399,34760233285634434651316255),(400,8486344547104082747565),(404,1058452027854946479),(405,29058392086),(410,1085496716369977517),(412,117660294946902),(415,14362820694),(417,10551947470167238500377),(418,8892393559568301957176),(419,10551947467966604615705),(420,1058448728581857437),(422,842273747243294867),(425,869290946961055897),(427,188574364868633),(429,1062978719373934731),(430,9187518982487471423546),(431,9335137998015014060205),(432,72544220187026724446658674),(433,477898052143236709364611104790),(434,136905372786861),(436,75264155684704996470218931),(437,1292580927314640918),(441,9298276008673821425778),(443,11584848044704326213661),(444,8265105218154795892800),(445,606662256222175263997708968090),(447,1135031908989550671),(448,12618090910408166268998),(452,873804443132747949),(453,1058470171877130378),(457,102816619380850),(460,235848935399449),(465,1085473625619161248),(467,15704997946),(472,5111781304270628294481474390442040),(475,1040432131049119914),(477,9187564043223696793773),(478,7626953570371634206016490371997718),(480,106114550341785),(481,7626493056676983223126425174900802),(486,12215222326),(487,869298644146430006),(488,4243016880121228550166),(492,12618117929805699014681),(496,1139539913039290541),(507,76473450479681262095704120),(509,1040455771018903687),(512,9187564044325288198234),(515,8670987639222433071242),(516,76473228934141082649092253),(521,69823841746828046554751146),(523,292764214429425686),(525,396364601266266137),(526,127005874454574),(531,842273746773524594),(544,41875103907941224175054970969427214362),(547,981886983951990811),(549,129208120270962),(550,15705333875),(551,15436898419),(552,10552618560941367943223),(553,1058470169796796589),(554,206716307021912),(555,1425515),(567,9187564045425672847533),(569,56524034345510701504708722),(570,1085463729074856075),(576,1621357445551800360),(578,1058448728715944075),(581,9298280541413661147251),(582,8301904116418267545624),(588,76171182131347190468436138),(589,227052842377241),(596,15772434634),(598,309519770017737215012013072406),(603,29319808829440772280672285),(605,226507516026905),(606,1139543211641249949),(611,1966127),(614,131956831895610),(617,9335169523759543853171),(634,69823804974938738677637293),(635,128653330079772),(637,14315123814493904920642),(638,136904701403248),(641,8671005642625155195053),(642,134154512908402),(643,8153870753229648945174),(646,15705227350),(647,117570471175457090184601610),(649,1017933926738837618),(655,129205704024239),(656,1013393482733314071),(657,138555110105300),(663,15436529718),(665,16174678187),(667,52896629566752368890437658),(668,8892384588107135426726),(674,1058448728715903022),(678,9298140900127324626975),(684,14351864145614343323654),(685,138554572243023),(686,1116992773347090489),(687,12618009843414642122777),(689,562985691508981786),(690,15089887040847405711394),(691,3449143),(692,3514655),(695,101709187899418),(699,3449113),(700,3547417),(703,842260551895662620),(704,1966254),(706,3383583),(710,3547423),(713,5111761497232250424861292434948178),(714,9150449853955188408377),(715,562999985562935327),(716,105565397712942),(717,9298023807094353002650),(718,3186995),(719,436896997912600601),(720,391858252256043039),(721,2892087),(723,37783396492987538466070557),(725,3547447),(726,16712024297),(727,3416379),(731,711649014735487006),(736,3547457),(737,15436873807),(738,309521584070549423609117614102),(739,1787984033285242946),(740,8855301942727851425931),(741,1824012830304206914),(742,1035908187906162790),(743,1837523629186318402),(744,1062978720179241074),(745,1116998272919207993),(746,74960485185550224135405628),(748,136904835448911),(749,4243165518152600313935),(751,9150593972441799458873),(753,34760196396652087829258262),(756,9150666030035837517881),(757,16107970673),(758,1139543212648005749),(759,8671005642625087955083),(760,3514715),(762,7158178972145177116786),(764,702641815480746012),(768,3514721),(771,1017928977057505394),(777,1040455772025577647),(779,3416435),(794,8855419042361449373723),(795,4612208489316584456252),(814,6863013045421294633075),(823,1008923976825790611),(824,128658297323616),(828,559615093345517799776568885302),(830,9298276030114566692978),(833,1135043460707270770),(840,1121528813870317752),(841,9298239943588489093232),(842,842274297670066290),(855,138555109695602),(859,1135039612953878729),(860,869298644482179126),(862,837749804301860922),(865,708177872841491411419981119575),(866,1441187618846343197),(868,80273610948686),(870,1135026959375114318),(872,981864992377716826),(874,1008886590141939808),(875,128653061644312),(876,70125962426643834552836167),(877,3383607),(879,252231819058208793),(880,8670816494190054449266),(885,238050106138649),(887,16912842876),(888,15100985398),(889,846779546498056307),(890,1058472919582482546),(892,16107970607),(894,869290946961080462),(895,1017933924591100018),(897,284752808613717738307371589657),(899,107214867447922),(901,37783174906860530037088278),(902,842273747041992818),(907,1085496717980688557),(922,1135044010865786995),(932,6899902032168378056819),(940,9334894774494520754291),(944,1121520566325100658),(955,12765664862997775466522),(956,1292661194280861752),(957,8670956105778502656114),(960,824250001945419890),(963,8671010163816297185394),(980,131957100593242),(982,131957100298294),(993,157236269932555),(996,132506923573423),(998,101709187899414),(1008,623992811276126011666770133146),(1015,1966310),(1016,16644882552),(1018,16108044367),(1027,136355549806712),(1028,292764215704543257),(1029,4464634536726975143992),(1031,12765583798204147130397),(1033,15237447501882203758617),(1035,1288079525166702614),(1036,86447346669393529881427990),(1037,29058670648),(1038,806192165813674015),(1040,3449209),(1041,544997683224911928),(1043,986391134678147211),(1045,111834013960417611940257874),(1046,4464634536726975152184),(1047,896264710197075993),(1049,4464580488031405129753),(1052,28186255416),(1056,129361814882671981649944602),(1057,309521584070549424160954171448),(1058,1058448728514674830),(1059,9187527987483609186358),(1061,8855419025868775497821),(1062,10551947485560669921311),(1063,8043744286519219970071),(1065,131956429242426),(1066,9150296712868308394014),(1067,157236270161951),(1069,11437526296992653131814),(1070,1441220604597854264),(1072,1062978716488294539),(1076,136905372786883),(1078,139104396075240),(1079,15772369068),(1082,1139543212648317130),(1086,1139513522008596634),(1087,963850593868234838),(1089,132506721984687),(1091,16913399932),(1092,869298093987963033),(1093,1044962122311319752),(1095,2580767),(1096,15771992223),(1097,37783211917454912755327005),(1098,1134987379708313724),(1101,36574286156372784414244886),(1102,4464634531777360658488),(1103,10604134430),(1104,9187564043226314358984),(1108,3449175),(1110,3579060201952221806617),(1111,3383639),(1113,2547999),(1114,819735405792378934),(1118,1040432131183337622),(1120,9150593984536427307062),(1122,3416445),(1125,16107421726),(1132,12765664863547799822362),(1134,1058448728581857446),(1136,1085473625686343855),(1139,3416411),(1149,396364600662286361),(1151,131957100101662),(1153,1040432130981970062),(1154,15436333086),(1155,15704768542),(1160,12886327360),(1161,15503745190),(1162,35737886253078),(1165,15436791894),(1173,132505715417264),(1179,1135030266030686301),(1183,3383667),(1189,14631141466),(1190,1116998272918601785),(1193,13872496542762679066649),(1196,1116976276981882958),(1202,13651153631026661179442),(1204,8633913992245169733770),(1208,1544765462205054998),(1209,3579078226246335963158),(1210,3121467),(1216,1966177),(1219,1058448728581857422),(1223,1966304),(1224,2066283061724846440470),(1225,36574249060222102396944409),(1229,11585073225236054728730),(1232,1134973634403524686),(1233,15533243974338782887992),(1240,968374537145409671),(1242,13872496542762007986201),(1243,113643639274792352479641625),(1245,391843957598208031),(1246,8486326530506415587462),(1254,1884207),(1255,12618009843415447429145),(1257,1085463729074946190),(1260,1288077324264357913),(1266,16980484143),(1270,136905372786864),(1274,157788039290905),(1275,6040502350),(1277,9150422813659485626426),(1278,1288061931101593622),(1279,12765709902292852490266),(1280,3579082731499056414746),(1282,1396214294534086678),(1283,1585333595798208599),(1287,23018594326),(1288,4243161012903637934105),(1289,3247018808627060531226),(1294,103366643630131),(1296,4612122915974116999197),(1301,1288077325875011610),(1306,3579082731499056414794),(1316,986394433817034909),(1324,1022417731398590602),(1326,12765709898993713274909),(1329,292766964886265882),(1330,8892393559566422908984),(1331,129206173704365),(1347,34758794281953104282992662),(1348,1139544860908806301),(1352,544983389170819097),(1366,4612208489316651565116),(1367,4464548965583463874585),(1369,157236001693727),(1388,1134992874514653262),(1394,1585335794821455960),(1397,1139539913106366621),(1402,16107651130),(1413,132504104575136),(1418,12618090910408166268950),(1419,37783396492985339442855992),(1421,544971291120312342),(1422,544983388029968409),(1431,12214607926),(1432,15033876534),(1433,15704965174),(1438,14630469679),(1439,8855419025868774957083),(1440,1058448728716075162),(1444,35738154688538),(1451,571996609764109550677930729494),(1454,1040432681274704047),(1460,1121528813870129327),(1461,1040432681274695830),(1464,6272586602631016144947),(1470,11437499272096421175334),(1476,6510084143),(1479,16107962480),(1481,12617969311018801094687),(1482,131956429209654),(1492,12483043386),(1496,7158183480145401471149),(1497,6936818041613878280222),(1498,11544018974),(1502,34759975017706603835285526),(1504,824256600088977543),(1507,72844938756707060769087634),(1510,102816283992218),(1511,1040455773099180166),(1517,6862977020473640075402),(1523,1139539913509036205),(1526,131951194357894),(1531,8264979100320718872634),(1535,16913268860),(1538,14630527066),(1540,1135026963334570077),(1544,15033630744),(1546,10552519480646496935958),(1547,123155503505432),(1549,6789122482487206027411),(1550,8670987648018593210506),(1551,1058470170803527855),(1552,131951864963100),(1553,8634085150470546735193),(1555,16107913306),(1556,1966239),(1557,1966314),(1562,1085464828720693278),(1564,1884334),(1565,1085496717980590253),(1567,8633913992795529773222),(1572,128658296782878),(1573,1013430876934217881),(1579,1117015867252736089),(1586,131956025909338),(1593,869292046606909470),(1595,83017490464799),(1598,10552402388157576249399),(1606,8892384588107202551974),(1618,7158178974346951868550),(1622,139104395591853),(1627,15033679902),(1629,139104396075184),(1636,1859756),(1639,869297544769167533),(1643,8670843516337842946223),(1645,8634040080387332194393),(1646,8486484144393913065499),(1661,1040432681274720431),(1662,138554170458236),(1663,869298644481982494),(1664,66195846802871445708161179),(1666,11437499272096421175318),(1670,15436873824),(1671,16913318012),(1673,1409102),(1675,128658297012282),(1680,460559638038467831074751201311),(1681,571996609764109550677863374870),(1684,132502963740844),(1685,132504104591532),(1687,96768767647783),(1691,963870386016215063),(1693,128658297274458),(1701,8486484127351483146333),(1703,15033811040),(1709,1916975),(1713,1067480117562171565),(1714,1058443230822129803),(1719,1040432681274515591),(1720,837770698042949747),(1721,1917158),(1722,1058470169058599051),(1723,1040455773099180175),(1724,16644915320),(1729,1085485169820164182),(1730,132506923163821),(1735,15705047104),(1736,9150666047630171045977),(1737,136345952133207),(1738,16912449583),(1739,9150593984536695742522),(1741,981871590654828571),(1744,544983388030165023),(1745,13651113095329869389874),(1746,238050106335263),(1749,34760196392146838866862102),(1750,15436611648),(1756,15436824666),(1758,4464521929141889785881),(1759,15436562490),(1775,3394610782212584628246),(1776,414381198463688735),(1778,1835180),(1780,15705260122),(1783,132506923311150),(1787,1022423230030520473),(1789,15705309280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2084432 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176c0a48115029d 0xe2c0cb809719ba 0x1b7421985ef0f56 0x35c26a84370e4e) (w 0xfcc0ac874309ba 0x35cc3f782a31a1e 0x25e18d87bd089e 0xfcc04b82470d51)) (q (w 0x5643a182a31a1e 0x1ef42278d730fde 0x144c37f887e812f 0x1bca0a7c5f50cf2) (w 0x32a0b2c291034a 0xa9409885850b72 0x22f406b40cb8d5a 0x5fe2148b8e8263))) (q (q (w 0x1f443d7859f0cc5 0x1fd426e85448367 0x71634987fe8383 0x4c63f784c70261) (w 0x6ce35681b30f35 0x77e4fe888f06ed 0x30aa0fdc1870f01 0x26043e882038016)) (q (w 0x1f42102c7ef02fe 0x1fba103c981085a 0x8360bf82038406 0x198a109c2430481) (w 0x14840aa875f082e 0x1f044268746843f 0x81c2cb86ac8443 0x1d7c3a3817f0f82)))) (q (q (q (w 0x704029422380d2 0x70611180f303fe 0x7040ffc0351001 0xa342f4852a8383) (w 0x3cc01a81210d26 0x22bc2c686250442 0x10641a08b930bce 0xf1409c87af0ffe)) (q (w 0x1f0400983950766 0x1cac10386ad02fe 0x54c03e820d0382 0x60402d80d680fb) (w 0x14c090c20709ba 0xd0428340f381e6 0x1cac04e87c1041a 0x1ab407987470382))) (q (q (w 0x54c221817f040e 0x2943d740f380fa 0x1f60a9807d01e6 0x1d1c06c81210f35) (w 0x14841f68ddf019e 0x1ab403e81c10e56 0x10ac3d78341040e 0x2960bf87c1041a)) (q (w 0x29422183951421 0x5fc3e0842b0f5e 0x1ab403e8663041a 0x1f410f40a5840e) (w 0x1ab405281c10e56 0x18d4543407d840e 0x29c0ff40a58e8e 0x161c473868b0f82))))) (q (q (q (q (w 0x5fc03e8b3f025e 0x1eba053c2070d5a 0x29e05380f38856 0x1ab4053809d01e5) (w 0x2cfc06540a7840e 0x1d7c0bf80cb8d5a 0x29c395820700d2 0x1f6106803500fa)) (q (w 0x10ec572820f0179 0x161441085fb0a56 0x29e09789910b12 0xb4a05ec31b0b8d) (w 0xc6c2e540f38636 0x4be18d85ce8243 0xf0a0e0c31b0ab1 0xc6c28741ff8636))) (q (q (w 0x618d8000840f 0x152106c31b09f5 0x14438640558636 0x1fbc1b08c2a80a3) (w 0x88612b833e843f 0x1ae2111c069079d 0xce419f424780d2 0x20e094808284a7)) (q (w 0x102062c42d0189 0x340a1404180d2 0x7be0f787a48287 0x1972054c0a90f1d) (w 0x2d24359425d8316 0xdac51542718eca 0x10a45ff427f813a 0x15611c80548513)))) (q (q (q (w 0x1bbc370827514c5 0x36411780690eca 0x58a146c74d0726 0x121407e8895030a) (w 0x112c3f9828d0d66 0xe4c213867d0402 0x112c07a428d8e9a 0x3d63a680470cfa)) (q (w 0x71c13480d90881 0x2d04028837304ea 0x3d406b81ab04da 0x804034878b0252) (w 0x146023822f0e9a 0x1acc2428a590519 0x80433e804700a2 0x174468740518e9a))) (q (q (w 0x3d60d286e1039a 0xa442cd80d904e1 0x9d409480690402 0x38c11441a58dde) (w 0x31a071c2010d2a 0x31e0d286ef0dc2 0x9d438680d903a5 0x8a4071808500da)) (q (w 0x31c03487650402 0x2340b787b480db 0x1c3413a80d9054e 0x1bbc334819d04da) (w 0x1b411780510496 0x1a43b2820104ae 0xb1c2134051818e 0x3d407f80fd027a)))))) (q (q (q (q (q (w 0xa240388cc9179a 0x144359820102de 0x1b611b83bc80a3 0x11a063c02113d9) (w 0x10a410140e38016 0x1400e801f0cba 0x3d429c804e81eb 0x13a07ac01f085a)) (q (w 0x10a407a800b05fa 0x7400f865d085a 0x7432e826b000a 0x10ac2148005003e) (w 0x2ac5488668803b 0x2014071825d0682 0x10a401a80050d66 0x13e215833f085a))) (q (q (w 0x62c06b85370839 0x3d62a6891081c7 0x1a407480e303a2 0x38e00e8429006a) (w 0x28c01e88551139 0x227c13e850b04ba 0x13c071869b0d62 0x10b4002800300d2)) (q (w 0x348201ec42b067e 0x2c06b830513f6 0xcfc21483a709ba 0xf434c87370856) (w 0x10a459e403d885a 0x2c63b825c809f 0x9f402780d712d2 0x1f1c39d87550d46)))) (q (q (q (w 0xc034818b007a 0x10b42148035000a 0x13e4e6803d803a 0x65c6d685631a1d) (w 0x13c06b818503c6 0x10a40348db901d2 0x241401e801d006a 0xf46df803d085a)) (q (w 0x13e5ed8260807b 0x356a051c003030a 0x35c61c825d0016 0x7421480050146) (w 0x120c2ec8052800b 0x14011802508f6 0x74001804f007a 0x1a01ec0050046))) (q (q (w 0x8c00e800317b6 0x16002803d1872 0x1d4400ec4dd0839 0x12d41a2402380d2) (w 0x1e7c02989a11ab6 0x35bc117803509ba 0x8c02e80ab0412 0x1e7c1b28006807b)) (q (w 0x14c34f86550612 0xd401e8d9509ba 0x5cc0118005085a 0x8e2148b3d0856) (w 0x143412982ed0411 0xbb4226847c807b 0x162012c18b004a 0x8b414f8053099e))))) (q (q (q (q (w 0x8c06b806f004a 0x62c00282570856 0x62c115820a8047 0x2c1598023000a) (w 0x2734011c4290046 0x13e0118d72804b 0x3074422844f0455 0x9406b8185009e)) (q (w 0xc21480050046 0x206c31789b68007 0xfc42788a00800b 0x70407981fd01ce) (w 0x1ec2b885730b3a 0x30400b805706ce 0x126c2ba4023841e 0x16a44a9821b0046))) (q (q (w 0x22c36f83990c5a 0x8e432a4023874a 0x111418f40258f3e 0x3324254404f8896) (w 0x1760d5818c80af 0x1da203dc70702d9 0x5600a816d09aa 0x150a051c2cb08f9)) (q (w 0x58444a87890a16 0x2fb406183ed0822 0x1dc42fc842907d6 0x98c06c80e901ba) (w 0x8742d285af118a 0x16dc250809d0956 0x5f40ea800d002a 0xb540b881970146)))) (q (q (q (w 0x5b416682d9059e 0x1af445a807b03ee 0x6da051c21506fa 0x25d413140ab880e) (w 0x12ac1f980e90a86 0x128436886d50b6e 0x142c217842b0866 0x21a443a8789112a)) (q (w 0x28c19f801517da 0x5c40cb81f70156 0x560b686bd059a 0x5438c86130155) (w 0x5b416682cb02e2 0x6dc37a81b0802b 0x5c400a807b0c26 0x560b682cd0596))) (q (q (w 0x184c06b84dd0d91 0x1ee0b681710596 0xb2c0b8805d0209 0x17603d801502da) (w 0x173426c876902d9 0x6b41ad405d80ba 0xdc26781c480f7 0x26c4009805c8147)) (q (w 0x361406b405d815a 0x1a7c48388cb09ba 0x11429f87348157 0x2b62158433085e) (w 0x9f4074805f0ea1 0x9d415c807515ea 0x38e26380d71856 0x39e096847111b9))))))) (q (q (q (q (q (q (w 0x38c073825f15e9 0x131c06b8b5d015a 0x10bc02289ed1856 0x2b60de842b0866) (w 0x1fbc071c2a101ad 0x10bc0568d73139a 0x1f044f687bc815b 0x2b43c784cf09b2)) (q (w 0x102431a40ad885e 0x92402f88010d16 0x102433d40e7899e 0x19541a1834715ea) (w 0xc5421d86050b1a 0x30ac0de83950772 0x10bc61384c701ae 0x6840c98be681e7))) (q (q (w 0x1e84079853b1a26 0x30ac05681bd01ce 0x309c26380d716ba 0xe2a073c42f13da) (w 0x3c009851f002a 0x35c07382d10012 0x10bc4f68c2b098e 0x343c15187ee8013)) (q (w 0x2b40048d73089e 0x10ac219842f008a 0x35c6c281d68013 0x3e6b989cd0fde) (w 0x10bc03b401393da 0x1d646f08af4802b 0x221c25c84a505fe 0x3c00a81a1076e)))) (q (q (q (w 0x10ac2198045037a 0x35c2178c271856 0x18d2056c013098e 0x92402f868b0692) (w 0x37c12040e7899e 0x5941c4867b0ea2 0x215c4598b7c81e7 0x39c38d80f315ea)) (q (w 0xedc24c817d05a2 0x309c61581a103ba 0x1dc29f84c701ae 0x8bc0078013015a) (w 0x10cc21780450012 0x352a004c1bd0856 0x3e3668d0f09b2 0x4e26389ed1399))) (q (q (w 0x36140da8cad0d99 0x1b32009c01301ae 0x2b661383f30ab6 0x2b45758c210cf5) (w 0x4c6158c2707ea 0x10bc00483ed002a 0x1da004c1bd0856 0x56217801383ce)) (q (w 0x1da004c9810012 0x2406b89cd06ca 0x35a004c981085e 0x13743e880f3818e) (w 0x243c88d0d099e 0x137407140098856 0x133c3e8842f1bf6 0x260407fc42b0f22))))) (q (q (q (q (w 0x84a00ac015020b 0x4f612b84dd088e 0x4f402089930e35 0x273432a879f088e) (w 0x5406b801b09ba 0x10ac219842f008a 0x5612b8009037a 0x19543cf813d1711)) (q (w 0x4f606b801b09ba 0x1d443cf8dbd0ca9 0x6840cf416180d2 0x1fbc6158131076e) (w 0x1e8465680768263 0x215c2b4884104fa 0x1d440b080af0262 0x3fc00a813d13ee))) (q (q (w 0x10bc21581bd0012 0x2be034837d0866 0x35cc0da8187187d 0xa8c007805e8263) (w 0x136422787ef0f7a 0x2d742b7804082c3 0x114057813102c2 0x3fc00a813d04ae)) (q (w 0x10bc21581bd0012 0x7c41db40af8866 0x309c26c8d850f7a 0x2bc07484471bd2) (w 0x3fc00a813d04ae 0x10bc21581bd0012 0x3a405440af8866 0x212c14d88888263)))) (q (q (q (w 0x2b63af8663015a 0x363c34481150cc1 0x1da056c0ad0542 0x10ac2178161836a) (w 0x5be103820c82db 0x1bb43f485690f86 0x34bc131417387e6 0x62e2d485b310b6)) (q (w 0x32ec3ee86e302dd 0x62c2b481730f86 0x2b411b899102da 0x135426781f71326) (w 0x4c4054805f07ea 0x6f40048015027a 0x10bc2158433008a 0x36141e640ad81fe))) (q (q (w 0x5be395872902db 0x2b46bc82a10ffd 0x2bc26784d502de 0x6f400480ff027a) (w 0x2b6219842f0856 0x1e7c3a880630315 0x85a0b7c71b03ee 0xae40ee822f02fa)) (q (w 0x266c1318275032e 0x5ce0fb85a90b66 0x2b438d816f00c6 0x5409e80af0262) (w 0x10ac219842f008a 0x5607f8009037a 0x1d42031c0630379 0x1da41c4894d055e)))))) (q (q (q (q (q (w 0x2403185bf00ee 0x85421780150e6e 0x70c5d8807680c7 0x27dc3b480df0cf6) (w 0x172056c42f06fa 0x61c0ce81a9033e 0x35d460e405d876e 0x174057cd73089e)) (q (w 0x11405680630e36 0x6f42158433085e 0x1d42031c0150e6e 0x8bc12182750572) (w 0x1e8401b83b10c6e 0x131c32a89591976 0x18c06b801b1ab6 0x1141be89f70f3e))) (q (q (w 0x242158433085e 0x36143f0406381fe 0xd2402f80e701b2 0x137406b807503b6) (w 0x1d542d387c680bf 0x24dc02f871f0cfe 0xd2409681db0126 0x35c03a89870076)) (q (w 0x6f402e816109ba 0x18c26e80d70012 0x10bc2158433008a 0x10cc2178045015e) (w 0x18c26e80d70856 0x2bd415083a68077 0x18c26e80d70076 0x3fa01dc015085e)))) (q (q (q (w 0x4c01d405d8666 0x17b41d84013885e 0x2abc121882d04ea 0x6c6ad865512b2) (w 0x10bc022801301ae 0x1e7c07f842b0866 0x17403487510012 0x41202fc0ff1302)) (q (w 0x25cc01140138026 0x19544ac80250116 0x17c38d80130036 0x1743c986c70f3e) (w 0x3fc00481bd0856 0x10bc07f8c05002a 0x35c0f3894a8013 0x4e3c78c2709ba))) (q (q (w 0x155c012c1cb1a25 0x174366867b052a 0x241f6801307ea 0x3fc00a803b1752) (w 0x89c0ec4009885e 0x1fc09a401389d2 0x78414381e2802b 0x133c03e8bec8077)) (q (w 0x17e1c481d680bb 0x14242d58a050a09 0x18e21d880b0c0a 0x5f421d85a301b5) (w 0xac0a38c3f0112 0x60a03ac1e90232 0x5c0ca820d08ce 0x189406d8a070a5a))))) (q (q (q (q (w 0x179c45785ab0bf6 0x2d0203ec23907b2 0x287203fc281033e 0x1cdc33d89bb01f6) (w 0x1e4411a870b1442 0x243c6808d0852 0x139401284ea8117 0x1adc445402580a6)) (q (w 0xd4004844d1ae6 0x2be0ad8ca4815b 0x101206fc38901ad 0x17dc11f885d0d8a) (w 0x4bc05e823b0aca 0x377c2c283190b72 0x2f6046810b102e 0x308c010846f03ad))) (q (q (w 0x13540d780d70292 0xbc26784dd09b2 0x9fa010c00918ae 0xd04074810b065e) (w 0x1da017c7c50f3e 0x39e214800904a6 0x35c07fcd85020d 0x1e7c26784dd0ffe)) (q (w 0x3fc66d41059af2 0x137426a866301ae 0x4141d08655099e 0x3fe01080e70012) (w 0x21ba082c0e70041 0x18d41d38dbf06ca 0x5344ec410b81d2 0xd0404684cf0216)))) (q (q (q (w 0x2f40dc80768217 0x1e4c36387370ea2 0x10a421b83410216 0x21bc1b287bc817b) (w 0x309c3c78de909b2 0x2f60348429017a 0x41e05581070d3d 0x16b4056412f885a)) (q (w 0x137406b80b71b0a 0x120c0af40b7899e 0x1dc05b8053004a 0x84214812f017a) (w 0x2f6082839b01fe 0x3a431a84831b7d 0x4f647387768263 0x276413f8587065e))) (q (q (w 0x4c626783410262 0x211c0988401184d 0xca098c4cf09b2 0x27343cb827f08d6) (w 0x1c6c241834103ee 0x111c029878f0e6e 0x10b42d684910262 0x2a406b40338852)) (q (w 0x9426e810b0263 0x2412019c4290066 0x2ae46580ab057e 0x120c43781650b25) (w 0x10b401a84290b5a 0x93c1c48cc88217 0xd04085853b1116 0x35c05484fd013e)))))))) (q (q (q (q (q (q (q (w 0x2426784dd02b2 0x10a421680ab0066 0xd407f8105017a 0x1da019c3950042) (w 0x14c012848302be 0x8421480ff0066 0x35c063865e8067 0x133c26e84d90cc6)) (q (w 0xce07f80330caa 0x1fc205ec4df0bd5 0x246a07fcd790016 0x9aa082c50d0016) (w 0x27346b980d71b0a 0xe8407f82df0217 0x2421481050406 0x197c0058660820b))) (q (q (w 0x41432a84d909aa 0x8601980210852 0xce004800d1235 0xcc082c0090869) (w 0xa642098bce8067 0x35c0c3803d0356 0x27dc286891b09ba 0x208c3d7803307a6)) (q (w 0x1ecc19f87530486 0x1fc2019c0690012 0x14246d1403d801a 0x1a3c43e8a8903ea) (w 0x206406c83ed0022 0x276430b85e31b56 0x179c2f0808d0b1a 0x1f1401e82f90d62)))) (q (q (q (w 0x8401980090faa 0x3c0768d0e828f 0x36fc6d682a30293 0x342278d730fde) (w 0x51e0a38069020a 0x35c60e819f0909 0x27346b987ef0e2e 0x51c082800d089e)) (q (w 0x54450886a4828f 0x8401981470f6e 0x1e7c2cf86b0828f 0x35cc1748612829b) (w 0x12c41c280d7089a 0x12ec53288af13ca 0x566218814d0486 0x5640adc0050511))) (q (q (w 0x566218814d0486 0x137406b8d851769 0x5640468167120e 0x2412188230366) (w 0x51c218814d07a6 0x10a0acc0210066 0x11fc36c404380d2 0x179c31783850a5a)) (q (w 0x137406b81871036 0x1e44686808d0486 0x10c0ac86a50faa 0x8401981470862) (w 0x7d42e986de8067 0x3643a5887d0232 0x1a3c0088a2b102e 0x179c25b85e30b1a))))) (q (q (q (q (w 0xf417c86b10122 0x6401087c50e5e 0x25a01ec0090066 0xa8c11c83b109b2) (w 0x113c6b987ef0a5e 0x8401e8105001a 0x283c0f7403d8066 0x544352872105e6)) (q (w 0x240198021007a 0x1ac420d879e807b 0x37419688ac812f 0x88c12386730e26) (w 0x2e5426e80d711c2 0x8e42e9871b0d2e 0xf42188097045e 0x8400480330032))) (q (q (w 0x51e20d873681bb 0xbcc0a383d1165d 0xcc00c803d0862 0x51e06e80210012) (w 0x56617483570abd 0x11340ac8d231ae5 0x9d4045415f87ee 0x1c6c0af8289162e)) (q (w 0xbcc411859f0366 0x6401e8431012e 0x37401080090066 0x7a415a8cd68117) (w 0x135406b87290746 0x1c645ca871509ba 0x2074524415f8e36 0x106c3a8811901a6)))) (q (q (q (w 0x840a3808b02be 0xf400480330032 0xcb4381408b81ba 0x51e1fb815a81a7) (w 0x1a6c67f81e919ad 0x35c0698699028e 0x1a7c465890709ba 0x37404586970d3a)) (q (w 0x10c400c8021012e 0x22e0198009007a 0x16e44db82af06f1 0x2acc2c485851042) (w 0x1c8411c83d10e7a 0xbcc04586a50faa 0xcc00c803d0862 0xb9457240338012))) (q (q (w 0x112c15880d6807b 0x35e4403808b89ba 0xfda069c7f10f3e 0xcc02240dd8486) (w 0x208c06e8204828f 0x95416b40dd8486 0x30ac6ad8d7301ae 0x376034802101ba)) (q (w 0x1cdc3d086cd01d9 0x5260a48dbe81db 0xadc6f48049008d 0x3b426e80d70292) (w 0x6142bf415b81ba 0x2734213839301ae 0x804242844b14b2 0x35cc0248de882bf)))))) (q (q (q (q (q (w 0x3740288a2102be 0x10c121815b00e2 0x8400480d3028e 0x36140f940498066) (w 0x112c1fd814e80a3 0x1dec100876d042a 0x1eca069c009067e 0x34c48d40dd829a)) (q (w 0x37458e80090a1a 0x1242188043113e 0x353a021c0330012 0xcc6868dfb056e) (w 0x66402840498086 0x133c26e87d101ae 0x1246fd87911a1a 0x10e01980430eea))) (q (q (w 0xa8a024c44b16ad 0x35e440387f10896 0x1f143a5803d100a 0x10c2ae80330042) (w 0x1a64087802280a3 0x1c4c35d873f04b2 0x348c174807c8047 0x112c069c4dd00fb)) (q (w 0x1cfc6df87370122 0x37600480190e26 0x43e38d81790545 0x1f7403e414d972a) (w 0xfdc3f781bb098e 0x208c0048019029a 0x244087813680fb 0x208c004801900fa)))) (q (q (q (w 0x244069407d8042 0x3b40a4837f0fd2 0x37401e807d0e62 0x34e00480190042) (w 0x1ef422581591a45 0x1e3c38f84d90122 0x64019802101a6 0x144021855d0012)) (q (w 0x17ec19d881280a3 0x9aa031c43b00c6 0xf40238b330056 0x1446f48c2b074e) (w 0x10c01980210aba 0x22c3f8402b8012 0x120201ec79f100e 0x7fc30784e108ca))) (q (q (w 0x2b9419e83f10242 0x22a42fd83830876 0x16242c288ad1042 0x1c4c34b881701d2) (w 0x8e412287230e3e 0x29c410845480a3 0x22e40b80e90b12 0x29e232846d1065)) (q (w 0x86c21d801700a9 0x3942bc85ab0bf6 0x157c50985e7115e 0x13740b680d6802f) (w 0x8e402acb950e36 0x4744da40d38086 0x30421d8ae508aa 0x22bc2bc85fb0c4a))))) (q (q (q (q (w 0x306048855f0bce 0x8642a4825b13fd 0x3e446284ab065e 0x17f427387970b56) (w 0x11fc23286050bf6 0x343c007823d15ca 0x36b406b81e90606 0xba402489cd0fde)) (q (w 0x6404880dd0182 0x137409840dd8012 0x15406e80e58f1e 0xcc010803d01a6) (w 0xa4a01ec02b0086 0x13a46468011097e 0x7a42c285fb0876 0x132c22b88170ffe))) (q (q (w 0x1d8c3a587f90d62 0x7a44d140118f8a 0x1eb440b84570b12 0x1c4c38a86970e52) (w 0x12f466440d38e3e 0x31240d1866b16ae 0x22c1fa82e911fe 0x14406980230182)) (q (w 0x8e1f680090032 0x2d5c44184711919 0x5c22b82e903d2 0x1cec3d487bf1a76) (w 0x1b3c3dc86a30eaa 0x14406980630046 0xcc01082f30022 0xac00480430032)))) (q (q (q (w 0xfcc0234011807a 0x24411c806300ea 0x356c5998d8f01ae 0x446f48d791856) (w 0xcc010802b007a 0x4600480430032 0x15dc3008ae50101 0x5e2de85bf1042)) (q (w 0x1374225811301ad 0xae3cf87f10047 0x1c9c01ec44b0225 0x1c6c26e84d901ae) (w 0x1f400b82ae80a3 0x244015855d0042 0x64019801100a2 0x1ef200bc0090086))) (q (q (w 0x137426c80d7007a 0x4401980170f1e 0x11c049811a802f 0x2241f98b5701e2) (w 0x35c048806305d2 0x35cc6ad8b330182 0x5c0a38de91af2 0x6401980210aba)) (q (w 0x5e00880090086 0xba40fa89710abd 0x24422580490d06 0x10c02a403d8472) (w 0x7a42f7804a80a3 0x27343f78dad01ae 0x3041748049008a 0xac02880910472))))))) (q (q (q (q (q (q (w 0x10c00c80330042 0xae00b80110012 0x1ca43d681ed08ad 0x7b43ff40458e2a) (w 0x1d8c3fc84cb08ae 0x363c08c80468097 0x12c11c806307e6 0x8401580450122)) (q (w 0x2402180190066 0x36e2015c0170022 0x640198021007a 0x464021871f0f8a) (w 0xac3aa8de90012 0x1e1a008c011002e 0x35c06d831302fa 0x1e442f384dd0b56))) (q (q (w 0x343402482e907b2 0x8e400480190122 0x1e4200bcdfb0e42 0x5c6fd8d0d0046) (w 0xcc01080110faa 0x20bc02440118086 0x5f42b380da802f 0x7a455981dd0b12)) (q (w 0x167c38d40238356 0x10c444f80090032 0x12405387968057 0x2aca01ec23905d2) (w 0x5740eb404593ea 0xa5c61f404983d2 0x1244418ad908e2 0x30ac0228d8f03d2)))) (q (q (q (w 0x35c1748d7316ae 0x23ec01e80631ab6 0x25c11c889f0836 0x4421882f30056) (w 0xcc00480430032 0x57468940458042 0x3324148811a8093 0x1140248ad901f6)) (q (w 0x356c0318b5701ae 0xba401e8d731856 0xac20d823911f6 0xcc010889f012e) (w 0x4421882f30032 0x3432015c0430012 0x1a9411c8dfb002e 0xbcc01587d50e42))) (q (q (w 0xcc01080110862 0x4600480430032 0xbe435886eb0bcd 0x1d4400e8dac802f) (w 0x1f1a00ec2430ba6 0x179c3178b15136e 0xce2e2873a8057 0x10b426e81330d3d)) (q (w 0xf41578598807b 0x7401585c10b1a 0x10b40738017006a 0x2401080110852) (w 0x2154002403d80d2 0xf404686b30d36 0x2400b86f100d2 0x39c21680350852))))) (q (q (q (q (w 0x227a002c0210022 0x1a46d6803d9636 0x10a4005842d0a5e 0x10c046889e8087) (w 0x10a4002800b0fe2 0x1600880e7085a 0x10e11c82af18f9 0x2372019c0330d85)) (q (w 0x10c019845103d2 0x16ac68280db02fa 0x8e401585c10b1a 0x5ec00b80bd01ae) (w 0x10b401a84290012 0x4407380050122 0x10b401e40178042 0x1de460a402b8122))) (q (q (w 0x7a46df815509d6 0x273406b8023039e 0xac6d68203113e 0x5c00587f10472) (w 0x39c00282150122 0x4421684290042 0x5e00e85c4800b 0x35c49f882b0c25)) (q (w 0x8e26e862505d2 0x11a015c0090a19 0x5e6bc8de9002e 0x5c019c08d120d) (w 0x11c11c85c4802f 0x1a417986f11bd2 0x10a40048d79002e 0x14015842d006a)))) (q (q (q (w 0x10a407f40178022 0xe9a01ec0170022 0x11c6c780650602 0xd40018de9120e) (w 0x10e21682c90852 0x1b6c1d380d904dd 0x27d425d830113b2 0x37a4023889f1b1e)) (q (w 0x10a400e80430de2 0xac01e80350d5e 0x14008842d002e 0x10b4002802b0066) (w 0xcac141401d8022 0x356c06b888308fe 0x10a459982390406 0x84002803d002e))) (q (q (w 0x2400e806905e6 0x144838011085a 0x1572002c011085a 0x14ac0fa822f19f6) (w 0x35c30b862512ca 0x142c26e85e1115e 0x197c0058341162a 0x4632c866709b2)) (q (w 0x14aa00bcb6b0059 0x5c11788430046 0xd0426c850b0cbe 0x2432b86670042) (w 0x197a00bc0050cd2 0xbcc00b800b09b2 0x19a432a8011010a 0x8432c8105006a)))))) (q (q (q (q (q (w 0x1432780090cae 0x5e2148c108023 0x159c454806d0705 0x5c008401d9042) (w 0x3432f4011800a 0x197a00bc65509b2 0x137426c80d7056e 0x4400b84310caa)) (q (w 0xd460b4011800a 0x5e0028655000a 0x239c0e78a5d0919 0x13742f0866301ae) (w 0x2c1a08b15017a 0xbcc21a84d90cbe 0x2432b80210c86 0x1964334801100d2))) (q (q (w 0x198a00bc005002e 0x196c19884dd1bde 0x140088017085a 0x442148c168023) (w 0x1b5c0028655000a 0x160028655000a 0x4d2008c0090051 0xd94002401786d2)) (q (w 0x2ec0df81168047 0x2dac5ae8cfb00d6 0xb0c3a640298012 0x12b467e402b8e76) (w 0xf609481048067 0x1efa021c0f501ad 0x116263848310da 0x13440228bbd06b9)))) (q (q (q (w 0x8401480d708ae 0xcfc0468129000a 0x2ef468b40458012 0x113c0c78be71a76) (w 0xcfc0468021008a 0x120c2c040458012 0x11439a81290052 0x19c2014c00500ee)) (q (w 0x30ec69d8d170066 0xa4227848b031e 0xcfc0468005008a 0x102014c0770012) (w 0x2419f808d122a 0xd7c0154033845e 0xae2278d17099a 0x34ec3de8c3b18c9))) (q (q (w 0xae015873c808b 0x2ef43de804502c5 0xa4019844f0056 0x2419f808d0042) (w 0x2ef402c402980ee 0x1401080a906ca 0x35cc61d87ee8057 0x2f4021802b089e)) (q (w 0x23403b8029006a 0x35ca014c009067e 0x10c1b2802b9b0a 0x9ac01e80350406) (w 0x1400480290067 0x1cec11a83d08053 0x23450887550e3e 0x2419f80290066))))) (q (q (q (q (w 0x2ea014c0050042 0x26f2019c009069a 0x2bc2d68d8506ca 0xcc3b4802500a6) (w 0xd40018077016e 0xa40948005007a 0x8450881108053 0x240148d370032)) (q (w 0x16b40568c2a8053 0x11616f82028067 0xa401e82030216 0x1d42014c0050012) (w 0x214c26781f71012 0x12609481b3172a 0x1040c387cd1ae1 0x14601182be8097))) (q (q (w 0x10a4002804b0092 0x2419f808d0052 0x35c02884c68093 0x12600280490097) (w 0x42202ac3bb057d 0x1c6a02cc1870172 0x1e343a88059017e 0x2402a81b3099e)) (q (w 0x1242148129000a 0x126002804b0052 0x10a4686859f0321 0xa402480091236) (w 0x1fc1f48c1e8093 0xc7400b80268097 0xc2c1f282bb0ec2 0x149422584a9059a)))) (q (q (q (w 0x14461540178852 0x5e0948005002e 0x137426380231a25 0x124014801701ae) (w 0x35cc6c28d12802f 0x167c4e680d70fde 0x10a400b891b1a1a 0x2ed200bc0090052)) (q (w 0x137406b8c3508de 0x1434f89071196 0x1ef2013c017001a 0xab2014c4d900c2) (w 0xc427c800104b6 0x273c043808f08d6 0x2c541c08a3511b2 0x1b1c0b387970682))) (q (q (w 0x24fc46282110052 0x17f42e088af01f2 0x343c21d86050bf6 0x10c40a882a3001e) (w 0x35cc6d687ef085a 0x5c01089051236 0x60048027089e 0x1c427a83650b01)) (q (w 0x6ea007c0110012 0x10c4008800f06ca 0x35a007c005113e 0x9e61584c70286) (w 0x10c400780770046 0x400b8005113e 0x35c6c281f8801f 0x24146b987ef139a))))))))) (q (q (q (q (q (q (q (w 0x60008017001e 0x2aa007c1e70a05 0xd940134017885a 0x1a4002810500ee) (w 0xafc09540238002 0x17c39b40279a26 0x133c0f287690142 0x232c26381b301ae)) (q (w 0x1401383651856 0x24011843105e6 0x75a011c00100d2 0x273406b81e90a06) (w 0x1a40118d730fde 0x5d434840238002 0x284461340298906 0x1a400c80210052))) (q (q (w 0x5c01980090002 0x8c21480bd09fa 0x37c0524021800a 0xb141b284c70e56) (w 0x13f400b8021045e 0xbcc05e8429000a 0x1a40048023085a 0x25403340178002)) (q (w 0x1fbc010c9cd01ae 0x40028033002e 0x2c06840178046 0xa40108d728053) (w 0x8c21480170406 0x600080050a4a 0x304200bc36503f1 0x3cc33140218002)))) (q (q (q (w 0x197c00280bd09ba 0x4010865509b2 0x40c0c4816a8003 0x99c13288450202) (w 0xfc39b40058a3e 0x86000801b074e 0x1e342678d831b21 0x8e000801b0012)) (q (w 0x1604c839d0009 0x8e000801b0046 0x134a014c00900f1 0x32455640319ac6) (w 0x28c142828915b2 0x344c0f3819d0062 0xa40118041023e 0x400d818700de))) (q (q (w 0x3400484350042 0x21409188bc8047 0x24010806f0046 0x86000801b030e) (w 0xec6b1807b0099 0xc145e7844d1992 0x34000800904ae 0xa642094023830e)) (q (w 0x21140d587d11aee 0x1e446fd873d099e 0x6c0c380230042 0x3400484350002) (w 0x16c0c087488043 0xc60108b308053 0x2746cb811f0e6d 0x253400e88388077))))) (q (q (q (q (w 0x6404e811f0f3e 0x47c3a8401d8012 0x400d8005003a 0xc404e800d086a) (w 0x7600480210032 0x240108d930031 0x27408f80b2807f 0xec01f81f70032)) (q (w 0x64018800d003a 0x245200ec0090042 0x27400e87570bbe 0x2401080190062) (w 0x61c0848d70803b 0x1d1a010c0010496 0xc639b84cf018e 0xee26780c702fd))) (q (q (w 0x71c6808b710219 0x640d580270de6 0xec38d87690012 0x2284615403f827e) (w 0xec38d4041889a 0xec04e803e8077 0x2401080190062 0x4011801a8043)) (q (w 0x8e0068009086a 0xf7c04f80150249 0x299c1f083e90616 0x9c08681c70392) (w 0x7dc0ef867b0ed2 0x40048221013a 0xcd46894015827e 0x1da40b4830b0036)))) (q (q (q (w 0x10d400a898f0002 0x400d800d0012 0x1c6c00a83c70082 0x8401183330ea2) (w 0x2421a80010036 0x1f4200ac01d001a 0x543c884cf018e 0x32dc000801b003a)) (q (w 0x92c1184015801a 0x307c1f48028803b 0x170c68940218356 0x113c000801b1876) (w 0x35ca011c98f002a 0xc8200ac023002a 0x8cc221402383ce 0xd400083c5013e))) (q (q (w 0xa60738014804f 0x1e8426e81eb01ad 0x52018c015006a 0xa1c009403b8f92) (w 0x224c33d80f703b2 0x13740128483006e 0xec06b89110086 0xa41a080350852)) (q (w 0x4e00a80030062 0x240c1db8d650b91 0x17406b81ad030e 0xc0098053098e) (w 0x36409e4013802a 0x16841328587065e 0x35c1a0874b0266 0x187201dc09d09ba)))))) (q (q (q (q (q (w 0x142c279803f9b4a 0x1114378804f0076 0xc40148341002a 0xbc3a5403b8026) (w 0x165448a402f813a 0xbc01f82ab0e66 0xec09686f1013a 0xc401480150852)) (q (w 0x31c26e80d70026 0x312a017c4dd01ae 0xbc41ca80c9082a 0x1e7c1a280ef0baa) (w 0x120c04e894d006e 0x1d44012871b08fe 0xd4000802f0ed2 0x4c0148341002a))) (q (q (w 0x27448a875e804b 0xa400a80bd0e56 0x32c0a98026805f 0x1e143af802f0bd2) (w 0x10a40008013004a 0x5405e842d006a 0x2400180ea8027 0x138c0be806e804b)) (q (w 0x1c2c1a2889b074e 0x94599809d046e 0x35c056850b08fe 0x11c6c78c2b1af2) (w 0x4c22680331ab6 0xa400a80350012 0x35cc4e680e28027 0x5400987ef0852)))) (q (q (q (w 0x5421480e48027 0x5421681070026 0x32ec6048a008027 0x641a087211182) (w 0x56004801300d2 0x2741b18bf7019d 0x1a400c8341002a 0x5604180090026)) (q (w 0x1c7c42783630e75 0xca401c8083002a 0x2408a8b6903d2 0x5600980690002) (w 0x1e0038293179d 0x400483531bee 0x5600a898e804b 0x55c0f48b0b03ad))) (q (q (w 0x218402e40278002 0x77415e801f039a 0xb140d081e50dfa 0x9c029800102ae) (w 0x1bca00ac0150026 0x4c034828b033a 0x4c01280b0803f 0xa400f8d288053)) (q (w 0x1a00fc01303d2 0x7c4c740078012 0x9c615401f807a 0x560098015003e) (w 0x4c1e08b0b0589 0x1be400080150036 0x400a801b01ae 0x1a42998278802b))))) (q (q (q (q (w 0x7e000801b03d2 0xf405883531bc9 0xa6000801b0026 0x113c03480211ae5) (w 0xa401e80010036 0x860098129002a 0x4c00a80270fdd 0x5600a8c390042)) (q (w 0x203c2f88c7302e5 0x1a6433583411b36 0x1a94351869705ce 0x4c0348019001a) (w 0x400d80150012 0x3400f8012801b 0xb9c01c400d931e 0x54009800d0862))) (q (q (w 0x49a006c0010036 0x34000801b0296 0x2eca00fc1050026 0x7c2188cff05ee) (w 0x4c000801b001a 0x9c465400d802a 0x54009800d085a 0x10b400a869f005a)) (q (w 0x79c13b400d801a 0x244c5e3826a8027 0x34004818703f6 0x69c13d84f6802b) (w 0xe9c6bc808901c2 0x2419f8d8f1666 0x6c08282a1002a 0x400d82250002)))) (q (q (q (w 0x11d460d8176803f 0x5140fc82510136 0x3400a8707003e 0x263c08280010036) (w 0x6c6c28890803f 0x7c6b981050002 0x2c2c614401f931e 0x7c0a5800d03f2)) (q (w 0x41200fc001020a 0x263c006801f002e 0x4015801a802f 0x3408281f9002e) (w 0xdd40614017931e 0x50406a80cd1256 0x6740f389d30276 0x34004825104d6))) (q (q (w 0x400d8015002e 0x87a00ac98f020a 0x74006826b0776 0x400b801b002a) (w 0x3f40b840158012 0x1c41008bc10e1a 0x7600680010012 0x9cc00e8023043d)) (q (w 0x24135819d020a 0x5c000801b001a 0x9343574015802a 0x340008ccf0712) (w 0x9ac00ec0090232 0x340048017002a 0x2c400ac0010036 0x35e46d08b32802f))))))) (q (q (q (q (q (w 0xcfc006889f1b1e 0x7e00a84310012 0xfa41ef837b0a45 0x1cc05a8be70946) (w 0x112c25481a109ea 0x400d800d0012 0x6a010c0150022 0x444c780010026)) (q (w 0x4e00b8021003e 0x4c0088365131d 0x15c1f2831c8023 0x4e0068cc9033e) (w 0x6c0098d85131d 0x4a00fc0150002 0x400a801b001e 0x4e00f8d72801f))) (q (q (w 0xf9c38640118022 0x340b884730c0e 0x7c3378392803f 0x2410088271782) (w 0x54000801b001a 0x363c225804a803f 0x54000801b001a 0x114c00340218022)) (q (w 0x400d800d0896 0x13ac14f8504800f 0x14ac23f833b0a12 0x179c31782830706) (w 0x35e404e82371036 0x1410f80211666 0x54000801b001a 0x1c00f80090032)))) (q (q (q (w 0x541e9819b0022 0x1600880071bf6 0x6c0068055043d 0x44002801f0002) (w 0x7c00787ee800b 0x146b980050022 0x74695821e800b 0x6c012800d002e)) (q (w 0x4c00280690002 0x32340f382c4800b 0x14214800b0406 0x12003c187001a) (w 0x8dc180400f825e 0x37a46c78d79008e 0x1bc4007809d074e 0x2419f8035000e))) (q (q (w 0x3400284290016 0x14214800b0566 0x342148045001a 0xa841014007800a) (w 0x10c00680050852 0x227c00280350852 0x35cc0068005085a 0x2c4e64007800e)) (q (w 0x80c01380d71ab6 0x3e0028429001a 0xb440324007800e 0x10a4004800300e2) (w 0x9aa001c00d000a 0x10a400680090046 0x13041354011800a 0x110c1ca813914ca))))) (q (q (w 0x1abc6bc8233046e 0xd400586b7008a 0x40a982e30406 0x1c06280030de2) (w 0x340028429001e 0x4406b40018012 0x3140018001139a 0x10a40068203001e)) (w 0x7000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h55 h59 h61 h84 h90 h95 h103 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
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
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2084432 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4164,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1274,Z2344,Z3762⟩,⟨(R (R Z509 u66 66) u90 90),Z1512,(R Z2670 u36 36),Z3952⟩,⟨Z663,Z1854,(R (R Z2959 u123 123) u125 125),Z4025⟩,⟨Z935,(R (R Z2191 u47 47) u59 59),Z3456,Z4094⟩⟩,⟨⟨(R u65 Z127 65),Z1370,Z2376,Z3849⟩,⟨Z539,(R Z1551 u90 90),(R (R Z2747 u119 119) u125 125),Z3970⟩,⟨Z720,(R u98 Z1937 98),(R Z3016 u90 90),Z4041⟩,⟨Z1053,Z2233,Z3561,(R Z4113 u103 103)⟩⟩,⟨⟨(R u65 Z237 65),Z1412,(R u111 Z2468 111),Z3918⟩,⟨(R Z588 u16 16),Z1659,Z2795,Z3990⟩,⟨(R u111 Z768 111),Z2076,Z3196,Z4058⟩,⟨(R u82 Z1107 82),Z2266,Z3619,Z4129⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3935⟩,⟨Z628,(R u98 Z1739 98),(R u55 (R u40 Z2865 40) 55),Z4008⟩,⟨Z830,(R u34 Z2128 34),Z3325,Z4076⟩,⟨(R (R Z1180 u95 95) u119 119),(R u111 Z2306 111),Z3718,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1283 u90 90),Z2357,Z3773⟩,⟨Z517,Z1516,Z2690,Z3956⟩,⟨Z668,Z1875,Z2965,Z4029⟩,⟨Z962,(R u111 Z2197 111),Z3463,Z4100⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),(R (R Z1390 u95 95) u123 123),(R u127 (R u111 Z2411 111) 127),Z3860⟩,⟨Z544,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R Z2752 u119 119) u125 125),Z3975⟩,⟨Z724,(R Z1955 u104 104),(R (R Z3093 u59 59) u64 64),Z4045⟩,⟨Z1063,Z2250,Z3578,Z4117⟩⟩,⟨⟨Z340,Z1427,Z2511,Z3922⟩,⟨Z604,(R u34 (R u1 Z1669 1) 34),Z2805,(R Z3994 u103 103)⟩,⟨Z807,Z2089,(R (R Z3201 u61 61) u64 64),Z4062⟩,⟨(R u82 Z1114 82),Z2270,Z3635,Z4133⟩⟩,⟨⟨(R u65 Z443 65),Z1481,Z2604,Z3939⟩,⟨Z634,Z1746,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4013⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2145 98),Z3337,(R Z4080 u103 103)⟩,⟨Z1217,(R u111 Z2317 111),Z3730,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1303 18),Z2365,Z3816⟩,⟨Z522,Z1534,Z2700,Z3960⟩,⟨(R Z694 u16 16),(R Z1900 u103 103),Z2989,Z4033⟩,⟨(R Z967 u84 84),(R u111 Z2214 111),Z3496,(R Z4105 u103 103)⟩⟩,⟨⟨(R u1 Z212 1),Z1395,(R u127 (R u111 Z2424 111) 127),Z3866⟩,⟨Z550,Z1643,Z2781,Z3979⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u40 Z2019 40),Z3112,Z4049⟩,⟨Z1070,Z2255,Z3593,Z4121⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z1442 u84 84) u90 90),Z2539,Z3926⟩,⟨Z614,(R u98 (R u65 Z1695 65) 98),(R u63 (R u55 Z2815 55) 63),Z3998⟩,⟨Z815,Z2102,(R (R Z3224 u125 125) u128 128),(R Z4067 u103 103)⟩,⟨Z1129,Z2275,Z3642,Z4137⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1497 u95 95) u125 125),Z2624,Z3943⟩,⟨Z647,Z1782,Z2922,Z4017⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2154 98),Z3412,Z4084⟩,⟨(R (R Z1233 u72 72) u84 84),Z2331,Z3739,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1364 u31 31) u59 59),Z2370,Z3837⟩,⟨Z529,Z1541,(R u55 Z2716 55),Z3965⟩,⟨Z701,(R u34 Z1910 34),Z2997,Z4037⟩,⟨Z1038,Z2226,Z3525,(R Z4109 u103 103)⟩⟩,⟨⟨(R u65 Z227 65),Z1404,(R u40 Z2446 40),Z3875⟩,⟨Z559,(R (R Z1654 u95 95) u128 128),Z2788,Z3984⟩,⟨(R u111 Z757 111),(R u40 (R u8 Z2031 8) 40),(R (R Z3120 u123 123) u128 128),Z4054⟩,⟨Z1076,Z2259,Z3614,Z4125⟩⟩,⟨⟨(R u1 Z417 1),Z1452,(R u34 (R u18 Z2561 18) 34),Z3930⟩,⟨Z618,(R u98 Z1732 98),(R u63 (R u55 Z2823 55) 63),Z4003⟩,⟨(R Z825 u72 72),Z2112,Z3317,Z4072⟩,⟨Z1161,(R (R Z2300 u47 47) u61 61),Z3670,Z4142⟩⟩,⟨⟨(R Z483 u2 2),Z1502,(R (R Z2642 u119 119) u123 123),Z3948⟩,⟨Z653,(R u98 Z1827 98),(R (R Z2938 u59 59) u61 61),Z4021⟩,⟨(R u82 Z912 82),(R u98 Z2161 98),Z3439,Z4089⟩,⟨Z1256,Z2339,Z3756,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4165,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1277,Z2345,Z3763⟩,⟨(R (R Z510 u66 66) u90 90),Z1513,Z2678,Z3953⟩,⟨Z664,Z1860,(R (R Z2960 u123 123) u125 125),Z4026⟩,⟨Z940,(R (R Z2193 u47 47) u59 59),Z3458,Z4095⟩⟩,⟨⟨(R u65 Z128 65),Z1375,Z2377,Z3854⟩,⟨Z541,(R Z1552 u90 90),(R (R Z2748 u119 119) u125 125),Z3971⟩,⟨Z721,(R u98 Z1938 98),(R Z3017 u90 90),Z4042⟩,⟨Z1057,Z2235,Z3572,Z4114⟩⟩,⟨⟨(R u65 Z238 65),Z1413,(R (R Z2487 u104 104) u128 128),Z3919⟩,⟨Z597,(R u34 (R u1 Z1663 1) 34),Z2799,Z3991⟩,⟨(R Z771 u95 95),Z2077,(R (R Z3198 u61 61) u64 64),Z4059⟩,⟨(R u82 Z1108 82),Z2267,Z3620,Z4130⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1473 u31 31) u61 61),Z2594,Z3936⟩,⟨Z630,(R u98 Z1740 98),Z2898,Z4009⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2132 34),Z3327,Z4077⟩,⟨(R (R Z1181 u95 95) u119 119),Z2307,Z3719,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1285 u90 90),Z2358,Z3774⟩,⟨Z518,Z1528,(R Z2696 u84 84),Z3957⟩,⟨Z669,Z1886,Z2966,Z4030⟩,⟨Z963,(R u111 Z2201 111),Z3465,Z4102⟩⟩,⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),(R (R Z1392 u95 95) u123 123),(R u127 (R u111 Z2414 111) 127),Z3861⟩,⟨Z546,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2753,Z3976⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u55 (R u40 Z1961 40) 55),(R (R Z3094 u59 59) u64 64),Z4046⟩,⟨Z1064,Z2252,Z3579,Z4118⟩⟩,⟨⟨Z343,Z1430,Z2525,Z3923⟩,⟨Z610,(R u98 (R u65 Z1689 65) 98),(R u63 (R u55 Z2808 55) 63),Z3995⟩,⟨Z809,Z2093,Z3220,Z4063⟩,⟨(R u82 Z1115 82),Z2271,Z3637,Z4134⟩⟩,⟨⟨(R u65 Z446 65),Z1490,(R u55 Z2606 55),Z3940⟩,⟨Z643,Z1763,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4014⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2148 98),Z3339,Z4081⟩,⟨Z1223,(R Z2327 u125 125),Z3733,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u18 Z1308 18),Z2367,Z3823⟩,⟨Z524,Z1535,(R u55 Z2703 55),Z3962⟩,⟨(R (R Z695 u6 6) u16 16),(R Z1901 u103 103),Z2990,Z4034⟩,⟨(R u18 Z972 18),(R Z2220 u123 123),Z3498,(R Z4106 u103 103)⟩⟩,⟨⟨(R u1 Z213 1),Z1399,(R u127 (R u111 Z2427 111) 127),Z3868⟩,⟨Z554,Z1644,Z2782,Z3980⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u40 (R u8 Z2020 8) 40),Z3113,Z4050⟩,⟨Z1072,Z2256,Z3595,Z4122⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1444 u84 84) u90 90),(R u34 (R u18 Z2551 18) 34),Z3927⟩,⟨(R Z615 u68 68),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u63 (R u55 Z2817 55) 63),Z3999⟩,⟨Z816,Z2106,(R (R Z3225 u125 125) u128 128),Z4068⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),Z2276,Z3644,Z4138⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1499 u95 95) u125 125),Z2630,Z3944⟩,⟨Z650,Z1792,(R (R Z2933 u59 59) u61 61),Z4018⟩,⟨(R u18 Z890 18),(R u98 Z2157 98),Z3417,Z4085⟩,⟨(R (R Z1234 u72 72) u84 84),Z2332,Z3741,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1366 u31 31) u59 59),Z2371,Z3840⟩,⟨Z530,Z1542,Z2732,Z3966⟩,⟨Z704,(R u40 (R u34 Z1916 34) 40),Z3003,(R Z4038 u103 103)⟩,⟨Z1046,Z2227,Z3543,(R Z4110 u103 103)⟩⟩,⟨⟨(R u65 Z231 65),Z1406,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3876⟩,⟨Z560,(R (R Z1655 u95 95) u128 128),Z2789,Z3985⟩,⟨(R u111 Z759 111),Z2064,(R (R Z3122 u123 123) u128 128),Z4055⟩,⟨(R u18 Z1081 18),Z2261,Z3615,Z4126⟩⟩,⟨⟨(R u1 Z420 1),Z1453,(R u98 (R u82 Z2577 82) 98),Z3931⟩,⟨Z620,(R u98 Z1735 98),(R u63 (R u55 Z2824 55) 63),Z4004⟩,⟨(R Z827 u72 72),Z2114,Z3318,Z4073⟩,⟨Z1167,(R (R Z2302 u47 47) u61 61),Z3697,Z4144⟩⟩,⟨⟨(R Z484 u2 2),Z1503,(R (R Z2645 u119 119) u123 123),(R Z3949 u103 103)⟩,⟨Z654,(R u98 Z1828 98),Z2947,(R Z4022 u103 103)⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),(R u98 Z2163 98),Z3445,Z4090⟩,⟨Z1259,Z2341,Z3758,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4167,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1280,Z2355,Z3764⟩,⟨Z512,Z1514,Z2679,Z3954⟩,⟨Z666,Z1866,(R (R Z2961 u123 123) u125 125),Z4027⟩,⟨Z960,(R (R Z2195 u47 47) u59 59),Z3460,Z4096⟩⟩,⟨⟨(R u65 Z129 65),Z1381,Z2378,Z3858⟩,⟨Z542,Z1606,(R (R Z2750 u119 119) u125 125),Z3972⟩,⟨Z722,(R u98 Z1948 98),Z3071,Z4043⟩,⟨Z1058,Z2242,Z3574,Z4115⟩⟩,⟨⟨(R u65 Z239 65),Z1414,Z2488,Z3920⟩,⟨Z598,(R u34 (R u1 Z1666 1) 34),Z2802,Z3992⟩,⟨Z804,Z2083,(R (R Z3199 u61 61) u64 64),Z4060⟩,⟨(R u82 Z1109 82),Z2268,Z3632,Z4131⟩⟩,⟨⟨(R u65 Z440 65),Z1478,(R u55 Z2600 55),Z3937⟩,⟨Z632,(R u98 Z1742 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4010⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2135 34),Z3328,Z4078⟩,⟨Z1210,(R u111 Z2313 111),Z3722,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1286 u90 90),Z2361,Z3793⟩,⟨Z519,Z1529,(R Z2697 u84 84),Z3958⟩,⟨Z670,Z1888,Z2971,Z4031⟩,⟨(R Z964 u84 84),(R u111 Z2207 111),Z3467,(R Z4103 u103 103)⟩⟩,⟨⟨Z194,(R (R Z1393 u95 95) u123 123),(R u127 (R u111 Z2418 111) 127),Z3863⟩,⟨Z547,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z2755,Z3977⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u55 (R u40 Z1964 40) 55),(R (R Z3096 u59 59) u64 64),Z4047⟩,⟨Z1065,Z2253,Z3589,Z4119⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z1439,Z2537,Z3924⟩,⟨(R Z612 u68 68),(R u98 (R u65 Z1692 65) 98),(R u63 (R u55 Z2811 55) 63),Z3996⟩,⟨Z810,Z2096,Z3222,Z4064⟩,⟨(R u82 Z1120 82),Z2272,Z3639,Z4135⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1495 u95 95) u125 125),(R u55 Z2613 55),Z3941⟩,⟨Z645,(R Z1769 u36 36),(R (R Z2911 u104 104) u128 128),Z4015⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2151 98),Z3341,Z4082⟩,⟨(R (R Z1229 u72 72) u84 84),Z2329,Z3735,Z4153⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1341,Z2368,Z3833⟩,⟨Z525,Z1536,(R u55 Z2704 55),Z3963⟩,⟨Z698,Z1905,Z2992,Z4035⟩,⟨(R u18 (R u4 Z986 4) 18),Z2223,Z3505,(R Z4107 u103 103)⟩⟩,⟨⟨(R u65 Z225 65),Z1400,(R u111 (R Z2430 u103 103) 111),Z3873⟩,⟨Z555,Z1646,Z2783,Z3981⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R u40 (R u8 Z2021 8) 40),(R (R Z3118 u123 123) u128 128),Z4052⟩,⟨Z1074,Z2257,Z3596,Z4123⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1446 u84 84) u90 90),(R u34 (R u18 Z2557 18) 34),(R Z3928 u103 103)⟩,⟨(R Z616 u68 68),(R u98 Z1730 98),(R u63 (R u55 Z2820 55) 63),Z4000⟩,⟨Z819,Z2109,(R (R Z3226 u125 125) u128 128),Z4069⟩,⟨Z1156,(R (R Z2297 u47 47) u61 61),Z3651,Z4139⟩⟩,⟨⟨Z455,Z1500,Z2636,Z3945⟩,⟨Z651,(R Z1794 u103 103),(R (R Z2934 u59 59) u61 61),Z4019⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2158 98),Z3432,Z4086⟩,⟨Z1235,Z2333,Z3742,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1367 u31 31) u59 59),Z2374,Z3841⟩,⟨Z531,Z1546,Z2733,Z3968⟩,⟨Z713,(R u40 (R u34 Z1917 34) 40),(R Z3013 u90 90),Z4039⟩,⟨Z1051,Z2229,Z3553,(R Z4111 u103 103)⟩⟩,⟨⟨(R u65 Z232 65),Z1407,(R u111 Z2462 111),Z3879⟩,⟨Z564,(R (R Z1656 u95 95) u128 128),Z2793,Z3986⟩,⟨(R u111 Z763 111),Z2065,(R Z3123 u128 128),Z4056⟩,⟨(R u18 Z1094 18),Z2262,Z3616,Z4127⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3933⟩,⟨Z621,(R u98 Z1736 98),(R u63 (R u55 Z2826 55) 63),Z4005⟩,⟨(R Z828 u72 72),Z2115,Z3321,Z4074⟩,⟨(R (R Z1177 u95 95) u119 119),(R u111 Z2303 111),Z3703,Z4145⟩⟩,⟨⟨Z486,Z1504,(R (R Z2646 u119 119) u123 123),Z3950⟩,⟨Z656,(R u98 Z1839 98),Z2948,Z4023⟩,⟨Z917,Z2170,Z3451,Z4092⟩,⟨Z1260,Z2342,Z3759,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1282 u90 90),Z2356,Z3765⟩,⟨Z516,Z1515,Z2681,Z3955⟩,⟨Z667,Z1867,(R (R Z2964 u123 123) u125 125),Z4028⟩,⟨Z961,(R (R Z2196 u47 47) u59 59),Z3462,Z4098⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1389 u95 95) u123 123),Z2379,Z3859⟩,⟨Z543,(R (R (R Z1627 u16 16) u24 24) u31 31),(R Z2751 u125 125),Z3974⟩,⟨Z723,(R u98 Z1950 98),(R (R Z3092 u59 59) u64 64),Z4044⟩,⟨Z1059,(R Z2247 u36 36),Z3575,Z4116⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1426,Z2499,Z3921⟩,⟨Z603,(R u34 (R u1 Z1668 1) 34),Z2804,(R Z3993 u103 103)⟩,⟨Z806,Z2088,(R (R Z3200 u61 61) u64 64),Z4061⟩,⟨(R u82 Z1113 82),Z2269,Z3633,Z4132⟩⟩,⟨⟨(R u65 Z441 65),Z1479,(R u55 Z2601 55),Z3938⟩,⟨Z633,(R u98 (R Z1745 u66 66) 98),(R (R Z2907 u119 119) u128 128),Z4012⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2137 34),Z3333,(R Z4079 u103 103)⟩,⟨Z1212,(R u111 Z2315 111),Z3724,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z1297 18),Z2363,Z3799⟩,⟨Z521,Z1530,(R Z2699 u84 84),Z3959⟩,⟨Z671,Z1898,Z2972,Z4032⟩,⟨(R Z966 u84 84),(R u111 Z2209 111),Z3495,(R Z4104 u103 103)⟩⟩,⟨⟨(R u1 Z211 1),Z1394,(R u127 (R u111 Z2420 111) 127),Z3864⟩,⟨Z548,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z2776,Z3978⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u55 Z1970 55),Z3111,Z4048⟩,⟨Z1069,Z2254,Z3591,Z4120⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z1441 u84 84) u90 90),Z2538,Z3925⟩,⟨(R Z613 u68 68),(R u98 (R u65 Z1694 65) 98),(R u63 (R u55 Z2814 55) 63),Z3997⟩,⟨Z813,Z2100,Z3223,Z4066⟩,⟨(R u82 Z1121 82),Z2274,Z3641,Z4136⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1496 u95 95) u125 125),Z2623,Z3942⟩,⟨Z646,Z1780,Z2912,Z4016⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2152 98),Z3357,Z4083⟩,⟨(R (R Z1231 u72 72) u84 84),Z2330,Z3737,Z4154⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z1363 u31 31) u59 59),Z2369,Z3835⟩,⟨Z528,Z1540,(R u55 Z2712 55),Z3964⟩,⟨Z700,(R u40 (R u34 Z1906 34) 40),Z2994,Z4036⟩,⟨Z1023,Z2224,Z3524,(R Z4108 u103 103)⟩⟩,⟨⟨(R u65 Z226 65),Z1401,Z2435,Z3874⟩,⟨Z558,Z1649,Z2787,Z3982⟩,⟨(R u111 Z754 111),(R u40 (R u8 Z2026 8) 40),(R (R Z3119 u123 123) u128 128),(R Z4053 u103 103)⟩,⟨Z1075,Z2258,Z3613,Z4124⟩⟩,⟨⟨(R u1 Z414 1),Z1447,(R u34 (R u18 Z2560 18) 34),Z3929⟩,⟨(R Z617 u68 68),(R u98 Z1731 98),(R u63 (R u55 Z2821 55) 63),Z4002⟩,⟨Z822,Z2111,(R (R Z3227 u125 125) u128 128),Z4070⟩,⟨Z1158,(R (R Z2299 u47 47) u61 61),Z3661,Z4140⟩⟩,⟨⟨Z459,Z1501,(R (R Z2641 u119 119) u123 123),Z3946⟩,⟨Z652,(R Z1795 u103 103),(R (R Z2935 u59 59) u61 61),Z4020⟩,⟨(R u82 Z902 82),(R u98 Z2160 98),Z3434,Z4088⟩,⟨Z1248,Z2335,Z3745,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1369,Z2375,Z3848⟩,⟨Z532,(R Z1547 u90 90),Z2736,(R Z3969 u103 103)⟩,⟨Z719,(R u98 Z1936 98),(R Z3015 u90 90),Z4040⟩,⟨Z1052,Z2230,Z3559,(R Z4112 u103 103)⟩⟩,⟨⟨(R u65 Z233 65),Z1411,(R u111 Z2465 111),Z3881⟩,⟨Z565,(R (R Z1657 u95 95) u128 128),Z2794,Z3988⟩,⟨(R u111 Z765 111),Z2070,Z3177,Z4057⟩,⟨(R u82 Z1103 82),Z2265,Z3618,Z4128⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3934⟩,⟨Z622,(R u98 Z1737 98),Z2859,Z4006⟩,⟨(R Z829 u72 72),Z2117,Z3323,Z4075⟩,⟨(R (R Z1179 u95 95) u119 119),(R u111 Z2304 111),Z3716,Z4146⟩⟩,⟨⟨Z498,Z1510,Z2647,Z3951⟩,⟨Z658,Z1852,Z2958,Z4024⟩,⟨Z934,Z2174,Z3452,Z4093⟩,⟨Z1273,Z2343,Z3760,Z4163⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
