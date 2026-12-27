import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1868745 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 139100906021037) (lf 1693419988130136120) (lf 138553901154406)) (node (lf 14429642899) (lf 120410416439435) (lf 3359083) (lf 14429642899)) (node (lf 1026919682631073954) (lf 1117012018828214424) (lf 12886237248) (lf 1026919682631073954)) (node (lf 102816619585683) (lf 15906726059) (lf 113262583201856) (lf 102816619585683))) (node (node (lf 13355901063) (lf 1581121) (lf 139104664527037) (lf 13355901063)) (node (lf 1269787) (lf 794701) (lf 3408249) (lf 1269787)) (node (lf 15637749927) (lf 68725718605853) (lf 100067235512366) (lf 15637749927)) (node (lf 3825655859) (lf 9298226494919463764140) (lf 1597536) (lf 3825655859))) (node (node (lf 11745222795) (lf 1663171) (lf 3326245) (lf 11745222795)) (node (lf 121506840682651) (lf 14832804051) (lf 102264782405656) (lf 121506840682651)) (node (lf 11879686315) (lf 958565) (lf 102266795671606) (lf 11879686315)) (node (lf 101717107875993) (lf 1990771) (lf 136353267253326) (lf 101717107875993))) (node (node (lf 7748434236364146507923) (lf 56630687883271) (lf 3391835) (lf 7748434236364146507923)) (node (lf 12953329817) (lf 119311441649815) (lf 105563585773596) (lf 12953329817)) (node (lf 11745452199) (lf 1908841) (lf 12482797626) (lf 11745452199)) (node (lf 846779546229620890) (lf 68727597867061) (lf 1876064) (lf 846779546229620890)))) (node (node (node (lf 1597575) (lf 106115557073053) (lf 136905641107641) (lf 136355548954736)) (node (lf 14429905047) (lf 8634058123378647646346) (lf 3375473) (lf 14429905047)) (node (lf 127005875314855) (lf 1558296054712647706) (lf 14362632278) (lf 127005875314855)) (node (lf 8929043885775664726162) (lf 1941613) (lf 12885729344) (lf 8929043885775664726162))) (node (node (lf 1138699) (lf 106115557105825) (lf 139104597278908) (lf 1138699)) (node (lf 12550643867) (lf 63227623530515) (lf 3506553) (lf 12550643867)) (node (lf 1044936280432255142) (lf 139103053766861) (lf 113261375242286) (lf 1044936280432255142)) (node (lf 828762948696850582) (lf 1974447) (lf 16107044931) (lf 828762948696850582))) (node (node (lf 13892968591) (lf 1646787) (lf 3522881) (lf 13892968591)) (node (lf 8117414157133615939724) (lf 16443449557) (lf 117657945423896) (lf 8117414157133615939724)) (node (lf 12685025453) (lf 2007269) (lf 113261912113206) (lf 12685025453)) (node (lf 136902151184565) (lf 1666395090623021106) (lf 131955757547606) (lf 136902151184565))) (node (node (lf 954862087250813074) (lf 127008023044231) (lf 3318163) (lf 954862087250813074)) (node (lf 811043) (lf 118211594469526) (lf 10469769244) (lf 811043)) (node (lf 106114751783085) (lf 136905372803303) (lf 119859250413626) (lf 106114751783085)) (node (lf 102816283967642) (lf 136905641320629) (lf 16241279072) (lf 102816283967642)))) (node (node (node (lf 1335443) (lf 9298010295745849426076) (lf 136905573990584) (lf 1335443)) (node (lf 101715631349911) (lf 1062970472097464460) (lf 3482023) (lf 101715631349911)) (node (lf 127005875298439) (lf 121510733373595) (lf 1876131) (lf 127005875298439)) (node (lf 12685058227) (lf 68726792478797) (lf 131954281152576) (lf 12685058227))) (node (node (lf 10403045515) (lf 106115490054304) (lf 3350935) (lf 10403045515)) (node (lf 14698111123) (lf 133605092925651) (lf 3416479) (lf 14698111123)) (node (lf 129205167038635) (lf 1135028616360984732) (lf 11677769774) (lf 129205167038635)) (node (lf 100617260679318) (lf 1892559) (lf 16913031292) (lf 100617260679318))) (node (node (lf 82814444134824463330082835) (lf 1745097) (lf 3440975) (lf 82814444134824463330082835)) (node (lf 10805764239) (lf 16443416725) (lf 126454038577176) (lf 10805764239)) (node (lf 1433647) (lf 1612345298024710182) (lf 12214640694) (lf 1433647)) (node (lf 136901614182553) (lf 134156727894226) (lf 14630518874) (lf 136901614182553))) (node (node (lf 47832447000599) (lf 14564270279) (lf 3490145) (lf 47832447000599)) (node (lf 1859747) (lf 53332287348761) (lf 138548935098396) (lf 1859747)) (node (lf 132504104607913) (lf 136904835670185) (lf 126456320278586) (lf 132504104607913)) (node (lf 68723570810909) (lf 139104933028021) (lf 15705350250) (lf 68723570810909)))) (node (node (node (lf 10134610055) (lf 532527) (lf 1711436585663037532) (lf 10134610055)) (node (lf 828750302635278484) (lf 113813011087502) (lf 3506547) (lf 828750302635278484)) (node (lf 8486322021408760414342) (lf 1810525) (lf 16107462768) (lf 8486322021408760414342)) (node (lf 12685058197) (lf 139104396091565) (lf 13826023502) (lf 12685058197))) (node (node (lf 13624369291) (lf 614467) (lf 3522835) (lf 13624369291)) (node (lf 120409073868947) (lf 8043744303020015894674) (lf 85772107743256) (lf 120409073868947)) (node (lf 8633859947400709554314) (lf 8634112179769926238370) (lf 131953073193006) (lf 8633859947400709554314)) (node (lf 136901614297269) (lf 202317723697256) (lf 15369617486) (lf 136901614297269))) (node (node (lf 14161207443) (lf 1876181) (lf 3424599) (lf 14161207443)) (node (lf 10738647182) (lf 1540279456911376406) (lf 10940022812) (lf 10738647182)) (node (lf 97318524510351) (lf 15504007367) (lf 133053121708086) (lf 97318524510351)) (node (lf 1531963) (lf 133605831098546) (lf 131956025983066) (lf 1531963))) (node (node (lf 12282175639) (lf 50033081294923) (lf 3359079) (lf 12282175639)) (node (lf 1417385) (lf 136903762043081) (lf 12215148598) (lf 1417385)) (node (lf 63225475784723) (lf 1925227) (lf 136351925076026) (lf 63225475784723)) (node (lf 106115557187741) (lf 9298276040562678857908) (lf 16913309820) (lf 106115557187741))))) (node (node (node (node (lf 1138823) (lf 139100906021021) (lf 1693419987324829752) (lf 131957099724906)) (node (lf 118209782145171) (lf 129207314768011) (lf 3441003) (lf 118209782145171)) (node (lf 1368103) (lf 1794139) (lf 1597603) (lf 1368103)) (node (lf 133603213631667) (lf 15772442795) (lf 117660629778496) (lf 133603213631667))) (node (node (lf 13356032135) (lf 175926223011896) (lf 139104664395965) (lf 13356032135)) (node (lf 50031738724379) (lf 925793) (lf 3424633) (lf 50031738724379)) (node (lf 12416589993) (lf 68725987057693) (lf 102266258800686) (lf 12416589993)) (node (lf 101717107957927) (lf 1974507) (lf 1876163) (lf 101717107957927))) (node (node (lf 13892706443) (lf 1728707) (lf 3522863) (lf 13892706443)) (node (lf 121508719730843) (lf 16443416787) (lf 105563317338136) (lf 121508719730843)) (node (lf 12684992683) (lf 1876195) (lf 105565330604086) (lf 12684992683)) (node (lf 136901614297257) (lf 1666395641519816786) (lf 138552290541646) (lf 136901614297257))) (node (node (lf 15944596496403) (lf 118210990497927) (lf 3440987) (lf 15944596496403)) (node (lf 106113677893785) (lf 118761685926086) (lf 13087506460) (lf 106113677893785)) (node (lf 11745452175) (lf 66528037642343) (lf 13087752250) (lf 11745452175)) (node (lf 103366643826858) (lf 112434528969722038816768052) (lf 15435874400) (lf 103366643826858)))) (node (node (node (lf 1204363) (lf 139101174472877) (lf 136904835801273) (lf 138554572243056)) (node (lf 118209782145159) (lf 8634058124478159274122) (lf 3408241) (lf 118209782145159)) (node (lf 100617059360903) (lf 1558296054712582170) (lf 14630469667) (lf 100617059360903)) (node (lf 8929061900174174208146) (lf 68727060930667) (lf 15369502784) (lf 8929061900174174208146))) (node (node (lf 5033385995) (lf 106115288670369) (lf 139104060407996) (lf 5033385995)) (node (lf 14698127515) (lf 63228026216531) (lf 3187075) (lf 14698127515)) (node (lf 1400875) (lf 121510733389981) (lf 117659421818926) (lf 1400875)) (node (lf 101167352135846) (lf 1925351) (lf 16107724912) (lf 101167352135846))) (node (node (lf 927837190347636870) (lf 1679555) (lf 3547567) (lf 927837190347636870)) (node (lf 8117414155484147122316) (lf 14564368533) (lf 119856968712216) (lf 8117414155484147122316)) (node (lf 15906250925) (lf 57731273482279) (lf 117659958689846) (lf 15906250925)) (node (lf 106115288604825) (lf 134706483716275) (lf 133055269191766) (lf 106115288604825))) (node (node (lf 954862087519248530) (lf 7896134315035445444742) (lf 3375457) (lf 954862087519248530)) (node (lf 1368227) (lf 1777753) (lf 15369207836) (lf 1368227)) (node (lf 106114751783081) (lf 136904835915977) (lf 12483035194) (lf 106114751783081)) (node (lf 1548349) (lf 139104664576213) (lf 16643981408) (lf 1548349)))) (node (node (node (lf 1597587) (lf 9298023808193998979228) (lf 1121530463204868280) (lf 1597587)) (node (lf 119307817394327) (lf 1695823) (lf 3359091) (lf 119307817394327)) (node (lf 6715398561535624495238) (lf 120960977617050) (lf 15436374118) (lf 6715398561535624495238)) (node (lf 16443154611) (lf 68727060930637) (lf 133053792796736) (lf 16443154611))) (node (node (lf 11476787339) (lf 106115489988768) (lf 3449251) (lf 11476787339)) (node (lf 12550627467) (lf 133605361377491) (lf 3441021) (lf 12550627467)) (node (lf 102816082649227) (lf 193520556802136) (lf 15369355310) (lf 102816082649227)) (node (lf 1515577) (lf 1892527) (lf 117661569302606) (lf 1515577))) (node (node (lf 10403094675) (lf 1876169) (lf 3457359) (lf 10403094675)) (node (lf 87971266216078) (lf 1761367) (lf 131951596797976) (lf 87971266216078)) (node (lf 3154468903) (lf 15638257891) (lf 15369420854) (lf 3154468903)) (node (lf 9150449853405433594024) (lf 134156727894194) (lf 14630559834) (lf 9150449853405433594024))) (node (node (lf 10268893331) (lf 15638012103) (lf 3514795) (lf 10268893331)) (node (lf 10773348927599370633250) (lf 66526426882073) (lf 11677319203) (lf 10773348927599370633250)) (node (lf 1080961229026328744) (lf 8855486620552901755048) (lf 128655343566906) (lf 1080961229026328744)) (node (lf 68723570745373) (lf 9298276040563618513076) (lf 16108003440) (lf 68723570745373)))) (node (node (node (lf 11208351879) (lf 483383) (lf 1711436585663037500) (lf 11208351879)) (node (lf 972865490711134356) (lf 7584096335) (lf 3539315) (lf 972865490711134356)) (node (lf 1384489) (lf 68725987057755) (lf 16241680498) (lf 1384489)) (node (lf 16443220149) (lf 139104127393965) (lf 14362894422) (lf 16443220149))) (node (node (lf 13624500363) (lf 680003) (lf 3522841) (lf 13624500363)) (node (lf 120409073868939) (lf 8929188018558074372242) (lf 10939990040) (lf 120409073868939)) (node (lf 8633913990596238000266) (lf 8929260084949279064226) (lf 133052584837166) (lf 8633913990596238000266)) (node (lf 106115288719529) (lf 16175177905) (lf 128656685744206) (lf 106115288719529))) (node (node (lf 12013756563) (lf 1026937276964864194) (lf 3473751) (lf 12013756563)) (node (lf 10335993998) (lf 1540278906820018198) (lf 95667980976156) (lf 10335993998)) (node (lf 11879702699) (lf 15504007335) (lf 136351656640566) (lf 11879702699)) (node (lf 103916399648939) (lf 2007157) (lf 133055537627226) (lf 103916399648939))) (node (node (lf 14429659287) (lf 58829979623499) (lf 3408231) (lf 14429659287)) (node (lf 1482921) (lf 136903762043033) (lf 12482723875) (lf 1482921)) (node (lf 92484965266054652776169490) (lf 1630362445917470762) (lf 138550948364346) (lf 92484965266054652776169490)) (node (lf 139101174472891) (lf 2039929) (lf 131956831289446) (lf 139101174472891))))) (node (node (node (node (lf 1204359) (lf 106115557138589) (lf 136905641238745) (lf 133056611369066)) (node (lf 12282159239) (lf 8043708269824413548682) (lf 3457387) (lf 12282159239)) (node (lf 100617059377319) (lf 51133398212635) (lf 13825064995) (lf 100617059377319)) (node (lf 133602945163411) (lf 129207851638955) (lf 119859653066816) (lf 133602945163411))) (node (node (lf 891803995751956615) (lf 106115557171377) (lf 139104597410012) (lf 891803995751956615)) (node (lf 10537361555) (lf 1728595) (lf 3449251) (lf 10537361555)) (node (lf 15637815465) (lf 139103053766869) (lf 105564793733166) (lf 15637815465)) (node (lf 101717107957911) (lf 1974503) (lf 15436636262) (lf 101717107957911))) (node (node (lf 11745222791) (lf 1859779) (lf 3162419) (lf 11745222791)) (node (lf 121508719763613) (lf 14295916693) (lf 13087473688) (lf 121508719763613)) (node (lf 11611234445) (lf 1908965) (lf 12214362166) (lf 11611234445)) (node (lf 136901614297241) (lf 1666395641519816754) (lf 14362083414) (lf 136901614297241))) (node (node (lf 29139004497941) (lf 127008023109831) (lf 3473755) (lf 29139004497941)) (node (lf 105563922071704) (lf 118761685926038) (lf 113260167282716) (lf 105563922071704)) (node (lf 11745419407) (lf 66527500754985) (lf 113262180548666) (lf 11745419407)) (node (lf 103366643826842) (lf 139104933028083) (lf 15704342624) (lf 103366643826842)))) (node (node (node (lf 1335435) (lf 139101174472861) (lf 136905574121688) (lf 138554706460786)) (node (lf 7896026202252887867526) (lf 14832738507) (lf 3441009) (lf 7896026202252887867526)) (node (lf 127005875364007) (lf 1558295504352788506) (lf 14631067738) (lf 127005875364007)) (node (lf 7852171315) (lf 62129722712141) (lf 126456722931776) (lf 7852171315))) (node (node (lf 9597722763) (lf 869298094524989600) (lf 3162371) (lf 9597722763)) (node (lf 120409073885339) (lf 50033618214931) (lf 3375485) (lf 120409073885339)) (node (lf 102816082665643) (lf 139103053766813) (lf 119858445107246) (lf 102816082665643)) (node (lf 101167352135830) (lf 1925327) (lf 16241942642) (lf 101167352135830))) (node (node (lf 1812127763) (lf 1745091) (lf 3178821) (lf 1812127763)) (node (lf 10805797015) (lf 16443482325) (lf 10201333784) (lf 10805797015)) (node (lf 15906349229) (lf 1612345848116297766) (lf 119858981978166) (lf 15906349229)) (node (lf 136902151184553) (lf 134706483585203) (lf 136353804124246) (lf 136902151184553))) (node (node (lf 1237015) (lf 8486430125394151096454) (lf 3408225) (lf 1237015)) (node (lf 1400995) (lf 48934106603545) (lf 131951865233436) (lf 1400995)) (node (lf 132504104607919) (lf 136904835915945) (lf 12483076154) (lf 132504104607919)) (node (lf 68723570860061) (lf 139104664576181) (lf 16912449632) (lf 68723570860061)))) (node (node (node (lf 873787397950750854) (lf 532539) (lf 136904768684216) (lf 873787397950750854)) (node (lf 101715631349909) (lf 183623744045126) (lf 3391859) (lf 101715631349909)) (node (lf 8486322024707362447522) (lf 120960977551514) (lf 15704809578) (lf 8486322024707362447522)) (node (lf 12685090997) (lf 68727060930605) (lf 136352327729216) (lf 12685090997))) (node (node (lf 13624270987) (lf 106115221553312) (lf 3482023) (lf 13624270987)) (node (lf 14698111115) (lf 120410953375891) (lf 3539325) (lf 14698111115)) (node (lf 129205167055019) (lf 63229100089443) (lf 126455514972206) (lf 129205167055019)) (node (lf 106115288719541) (lf 1695919) (lf 119860592590926) (lf 106115288719541))) (node (node (lf 10403111059) (lf 1745101) (lf 3359063) (lf 10403111059)) (node (lf 10738679958) (lf 1540279456911474758) (lf 136349643374616) (lf 10738679958)) (node (lf 166029410254886) (lf 15638257863) (lf 128655075131446) (lf 166029410254886)) (node (lf 9150418326558640242840) (lf 134156727763122) (lf 15369715802) (lf 9150418326558640242840))) (node (node (lf 100615582834835) (lf 15638143177) (lf 3539297) (lf 100615582834835)) (node (lf 1384611) (lf 66526963769429) (lf 11678277678) (lf 1384611)) (node (lf 1080969475564863656) (lf 9150634525732254580904) (lf 131953878499386) (lf 1080969475564863656)) (node (lf 106115557187765) (lf 9150688575524852891828) (lf 16242221170) (lf 106115557187765)))) (node (node (node (lf 13355835527) (lf 483375) (lf 1711436585662906428) (lf 13355835527)) (node (lf 972878684850667668) (lf 794703) (lf 3277173) (lf 972878684850667668)) (node (lf 11879653543) (lf 53332555816989) (lf 16644333688) (lf 11879653543)) (node (lf 16443154581) (lf 9298240007368016167116) (lf 14630469699) (lf 16443154581))) (node (node (lf 112160656171146) (lf 811075) (lf 3178789) (lf 112160656171146)) (node (lf 8043618171440365453450) (lf 8929206032956583854226) (lf 95667712540696) (lf 8043618171440365453450)) (node (lf 8633913991695749628042) (lf 8929278099347788546210) (lf 136351119769646) (lf 8633913991695749628042)) (node (lf 106115288719513) (lf 16175145137) (lf 131955220676686) (lf 106115288719513))) (node (node (lf 14161240211) (lf 1630279) (lf 3490135) (lf 14161240211)) (node (lf 10805813401) (lf 119311441748167) (lf 100066027552796) (lf 10805813401)) (node (lf 97318524477583) (lf 15503777959) (lf 138550679928886) (lf 97318524477583)) (node (lf 103916399648923) (lf 68727597867123) (lf 136354072559706) (lf 103916399648923))) (node (node (lf 100615582834823) (lf 58829979639883) (lf 3424615) (lf 100615582834823)) (node (lf 1482925) (lf 136903762026649) (lf 12483584058) (lf 1482925)) (node (lf 102816619602099) (lf 1630361895557480490) (lf 12885450816) (lf 102816619602099)) (node (lf 139100906021045) (lf 1693419988130267224) (lf 133056342933606) (lf 139100906021045))))) (node (node (node (node (lf 1335431) (lf 139101174472885) (lf 136905641238713) (lf 133057014022256)) (node (lf 14429642887) (lf 8634004080183119200394) (lf 3285391) (lf 14429642887)) (node (lf 100616656707719) (lf 1558296054712647754) (lf 13825761358) (lf 100616656707719)) (node (lf 133603213598867) (lf 1062978719843958954) (lf 12885688384) (lf 133603213598867))) (node (node (lf 335897) (lf 106115557171361) (lf 139104597409980) (lf 335897)) (node (lf 10537361547) (lf 50033618231379) (lf 3473785) (lf 10537361547)) (node (lf 15637881001) (lf 121510733455517) (lf 13087653934) (lf 15637881001)) (node (lf 100617327796375) (lf 1974479) (lf 15705071722) (lf 100617327796375))) (node (node (lf 13892706439) (lf 1459221260487196738) (lf 3309875) (lf 13892706439)) (node (lf 6936696433977169445004) (lf 14832836821) (lf 113259898847256) (lf 6936696433977169445004)) (node (lf 15906218155) (lf 1941733) (lf 13087719478) (lf 15906218155)) (node (lf 106115288703129) (lf 1666395641519685682) (lf 15369683030) (lf 106115288703129))) (node (node (lf 46731190542357) (lf 118211393151111) (lf 3490139) (lf 46731190542357)) (node (lf 417827) (lf 118761685827734) (lf 119857237147676) (lf 417827)) (node (lf 792729753094504590) (lf 66528037642281) (lf 117660227125306) (lf 792729753094504590)) (node (lf 103366643761306) (lf 136905641320661) (lf 16107044960) (lf 103366643761306)))) (node (node (node (lf 1597579) (lf 9298023808194401697948) (lf 136905574121656) (lf 138555109113976)) (node (lf 10330573028832560988180) (lf 15906611405) (lf 3457393) (lf 10330573028832560988180)) (node (lf 127005338427527) (lf 121510733439131) (lf 1335392) (lf 127005338427527)) (node (lf 12416622771) (lf 62129722712109) (lf 128655746220096) (lf 12416622771))) (node (node (lf 10403029131) (lf 106115490054320) (lf 3293443) (lf 10403029131)) (node (lf 12550627475) (lf 120410953392339) (lf 3391869) (lf 12550627475)) (node (lf 102815948431499) (lf 995415378645057692) (lf 11677728814) (lf 102815948431499)) (node (lf 101167352037526) (lf 1925295) (lf 16644595832) (lf 101167352037526))) (node (node (lf 3422773267) (lf 1679561) (lf 3342661) (lf 3422773267)) (node (lf 10805797007) (lf 14832803989) (lf 15369175064) (lf 10805797007)) (node (lf 8707709976289488486540) (lf 1612345848116068390) (lf 12214599734) (lf 8707709976289488486540)) (node (lf 136902151184537) (lf 133605898215603) (lf 138552827412566) (lf 136902151184537))) (node (node (lf 47830433718279) (lf 8486466154191170060422) (lf 3440993) (lf 47830433718279)) (node (lf 1466531) (lf 66526963769431) (lf 136349911810076) (lf 1466531)) (node (lf 132504104607917) (lf 136905372803241) (lf 15369453626) (lf 132504104607917)) (node (lf 68723839311901) (lf 139104933028053) (lf 15436914790) (lf 68723839311901)))) (node (node (node (lf 1105927) (lf 532535) (lf 2072701) (lf 1105927)) (node (lf 119309428072601) (lf 13893165199) (lf 3424627) (lf 119309428072601)) (node (lf 8486285992611741450374) (lf 120410617757850) (lf 16107044899) (lf 8486285992611741450374)) (node (lf 16443187381) (lf 139104127639725) (lf 138551351017536) (lf 16443187381))) (node (node (lf 11476885643) (lf 581699) (lf 3547567) (lf 11476885643)) (node (lf 14698373275) (lf 133605092909203) (lf 3383707) (lf 14698373275)) (node (lf 129205167022219) (lf 106993846205060452603936802) (lf 128654538260526) (lf 129205167022219)) (node (lf 101717107974297) (lf 1080992568866095278) (lf 13825212494) (lf 101717107974297))) (node (node (lf 12013723795) (lf 1876173) (lf 3408215) (lf 12013723795)) (node (lf 10738679950) (lf 1540279456911474710) (lf 138548666662936) (lf 10738679950)) (node (lf 97318524510375) (lf 15638257831) (lf 131953610063926) (lf 97318524510375)) (node (lf 9150449853405299277976) (lf 1099011914909499570) (lf 126458467762266) (lf 9150449853405299277976))) (node (node (lf 10268893319) (lf 1663051) (lf 3342691) (lf 10268893319)) (node (lf 1417379) (lf 66526963769369) (lf 12214255651) (lf 1417379)) (node (lf 1466419) (lf 9150666052578913616040) (lf 133053390143546) (lf 1466419)) (node (lf 106115557187757) (lf 9298262528114529304756) (lf 16644874360) (lf 106115557187757)))) (node (node (node (lf 11208417415) (lf 450607) (lf 1711436585126035516) (lf 11208417415)) (node (lf 972878685320454294) (lf 925775) (lf 3375481) (lf 972878685320454294)) (node (lf 12416524455) (lf 51133398294557) (lf 16912769148) (lf 12416524455)) (node (lf 1499191) (lf 8855504637150434525356) (lf 14631329882) (lf 1499191))) (node (node (lf 112161729912970) (lf 1630403) (lf 3260709) (lf 112161729912970)) (node (lf 88521223397517) (lf 14564368595) (lf 100065759117336) (lf 88521223397517)) (node (lf 1417261) (lf 827491) (lf 138550143057966) (lf 1417261)) (node (lf 136902151184567) (lf 132506990739632) (lf 133054732320846) (lf 136902151184567))) (node (node (lf 14161436819) (lf 56630687948871) (lf 3359067) (lf 14161436819)) (node (lf 12953329821) (lf 119311441748119) (lf 102265050841116) (lf 12953329821)) (node (lf 96218744414351) (lf 1044962122311188646) (lf 105565599039546) (lf 96218744414351)) (node (lf 102816351084699) (lf 68727597867093) (lf 138553095848026) (lf 102816351084699))) (node (node (lf 12282159251) (lf 50033081278475) (lf 3457383) (lf 12282159251)) (node (lf 1876141) (lf 977398781112287384) (lf 12885426211) (lf 1876141)) (node (lf 133602945179827) (lf 15906726115) (lf 13087801408) (lf 133602945179827)) (node (lf 103916399599773) (lf 1693419988130267192) (lf 136354877866086) (lf 103916399599773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1702308c2b305c5 0x12dc23c46138536 0x178c1b185ea88f3 0x134617b84d08c2b) (w 0x18242f382f709a5 0x112621b84488c2f 0x13462ff84d10bc5 0x12322ffc4a50945)) (q (w 0x15aa246c4a3094a 0x86410a852f026a 0x86410b8520826b 0x186e252846e8c33) (w 0xd8c1fe461d8946 0x11fe21a847e8c3f 0x96a310c11f0359 0xa8c30142918522))) (q (q (w 0x182415185ea8c47 0x189e0c181e28c4b 0x15ac314c2a30ae9 0x18b615185908c57) (w 0x148a317c21d0a49 0x1112318c219042a 0x22406d44458956 0x18d60cb83f88c67)) (q (w 0x18de201848d0771 0x109a31cc38b06c6 0x15ea31dc143028e 0x40231ec59703f2) (w 0x80c2af463f838e 0x5231ec63d041a 0x15222cdc59b0a12 0x52320c5210092)))) (q (q (q (w 0x14842a384f90082 0x11c623984708c87 0x8d2229c49108a5 0x12dc22f464582e2) (w 0x52323c46b08bf 0x12b2286c59f0a1a 0x16c400a464988be 0x140400a464b8a3e)) (q (w 0x168400a45018afe 0x13f400a450f8a1e 0x10c422745638ac6 0x18fa326c441048e) (w 0x10c2db463f8396 0xed4292464f8a1e 0x144400a46518b02 0xd1c1a484248a23))) (q (q (w 0x195625284588ca7 0x127c32bc4b708a9 0x151c27c80148cb3 0x10de21b84428a8f) (w 0x12ba194c32904b5 0x48408044438962 0x7d40b581008cb7 0x159c2e385090a56)) (q (w 0x5a4080465d8292 0x197e2fc851f0a7e 0x154c27c81f70c7d 0x5a429144f98a82) (w 0x15bc2a0863f043e 0x5ac29f44fd89fa 0x1424080463f8cbe 0xd2421345098b8e))))) (q (q (q (q (w 0x147c08045c7868e 0x87c31f451f8bf2 0x10c4220465f8aba 0x115416c443181e6) (w 0x115602080d68883 0x140410f80b30a4a 0x352330c55f0a86 0x1996057866380e6)) (q (w 0x1042330c55f0cc2 0x5040f1466787ca 0x196a334c1f7045e 0x104420a834907d2) (w 0x4cc28743e981d6 0x10c280465b8a5e 0x3ac07781b08cd7 0x2cc057850c8cdb))) (q (q (w 0x24406b466f816e 0x19ac2c0467181b6 0x8fc12182e88cd7 0x19d610f85248ce7) (w 0x19de2c085430092 0x19dc10c82170c81 0x2cc05780148cef 0x161c10b854e8cf3)) (q (w 0x19f602480da8cf7 0x118233fc3e507a5 0x8ca230c4570962 0x9ba340c20b02de) (w 0xaac2eb426f847e 0x149c00a45d78bfa 0x19b400a44f589ea 0x52336c6730bfb)))) (q (q (q (w 0x1792283c5990a0e 0xd241e84683866a 0x3ac08b46858686 0x7d40be81e2822f) (w 0xd141a4840e8d0f 0x1d40c081ac8d13 0x10d621a848e80eb 0x123e29582ef0a79)) (q (w 0x13a42f683210ba1 0x120625b84808d17 0x1a3607c80fd03a9 0x124a24bc4a5092d) (w 0x3f40e94493896e 0x6040f2468f81f2 0x45608f81148d23 0x128c20e84330965))) (q (q (w 0xe861a383a08867 0x128e0c7819503c9 0x1064250c4430941 0x4e234ac3ff0d27) (w 0x1a5e0f281e90286 0x19e602180470cf2 0x792216c4ab0859 0x12c424a44ab83d6)) (q (w 0x1a6e249849e8d33 0x60433c469d878a 0x1254258847a8cf3 0xb2e165806a88f7) (w 0x4e40fb8141045d 0x110c245413d827a 0x125605b83128917 0xcea34fc3dd0839)))))) (q (q (q (q (q (w 0x36219dc0f10686 0xc8c20c46a1808e 0x1a9614f85e68d47 0xca22dec2a30b79) (w 0x16f42db4325864a 0x1a9e16483f48653 0xaea354c0b90625 0x6ec11746ab8586)) (q (w 0x1abe166842a8d5b 0x1ac61208243062d 0x170a359c3db0801 0x12427a46b587ba) (w 0x3b434b46b7808e 0x107a35cc1e90d2f 0xa7c2c846bb8716 0x11f235fc3a30d7b))) (q (q (w 0x188408b447d894a 0x1b060f684e08c43 0x1b0e00f802305d1 0xa62362c2c704b5) (w 0x19aa363c01b0046 0x1af2335c581008e 0x99c17446c98752 0x1b3614683128d97)) (q (w 0x1a6e200869b078d 0x6c2367c2f30801 0x12ec00a46218c42 0x65411944bb898a) (w 0x10b422644c5846a 0xce2216c2470002 0xfe2226c3b3075e 0x52368c4230336)))) (q (q (q (w 0x48c0ea40f581ea 0x6c2369c2330462 0x60c0f446d58306 0x1b660dd82308daf) (w 0x3ca36dc1f703cd 0x66c109464d8c9a 0xd0c19c46dd8846 0x9ae138826a8673)) (q (w 0x1b7e294829f0a71 0x1b8620681270821 0xc5a371c4290a7d 0x60c1ec46cd8d9a) (w 0x9e413f842c8dcb 0x64c1e683f484f3 0xc5c1c281e884ff 0x38c1184385816e))) (q (q (w 0x1214248846481c7 0xba2242c37d060e 0x191c199426584ca 0x11cc24c44918612) (w 0xf4a323c4670786 0x114414a46e78306 0x14ba252c459094a 0x186c19946e9853a)) (q (w 0x4dc36b445988b2 0x91e22782468c37 0x14a2227c2f70665 0x47408b46eb853a) (w 0x12c423683328ddb 0x80c26d44af895e 0x12c618d831d0a7e 0x14a2220c4b70881))))) (q (q (q (q (w 0xa8c29c44b78dd2 0x1176239845c8ddf 0xb92378c4ad0831 0x8ba379c2e30042) (w 0xeb436f46f582e2 0x6b400f81168def 0xa7c29446f98356 0x14e4151852e8df7)) (q (w 0x148a37fc3a30dfb 0xeb437d4701816e 0x11bc32a82d68e07 0x1c1e0dd81aa8e0b) (w 0x1092384c19b03c9 0x86c380470b87ca 0x1c3620481ac8e03 0xfe2387c12106e5))) (q (q (w 0x1c461e883d90326 0xc5a233c47308cd 0x86c29144738176 0x1c5605b86308e27) (w 0x36238bc1eb045d 0xb5238cc0d50062 0x91419d46598cb2 0xce607883388677)) (q (w 0x44a0c5c0ef0315 0x90c15c411381d6 0xfd61a483f48573 0xcf21fbc34907ed) (w 0x3bc0c4433d81e2 0xaf612182bc8313 0x4e209dc0ed0275 0x904142413981da)))) (q (q (q (w 0xaee12182ba850b 0x9b208cc0eb0231 0xd241f9426d847e 0x18d61a4863487e7) (w 0xa221fcc34907f1 0xd1c1cf42898482 0xa1e1208286873f 0xdca145c2410515)) (q (w 0xd141bb4373868a 0xe761a3839c86ef 0x1ada1bac34506e9 0x3ac08a46b78086) (w 0x1aae12186aa822b 0x1132353c3490d4d 0x8fc135444d81e2 0x9fe1a4827e84d7))) (q (q (w 0x1c02368c2cd0da1 0xd041f14701843e 0x39e073817a8683 0x13e2074c0e9066d) (w 0x6f427e417b837a 0x4f6076813c866f 0x19e211cc23904f1 0x10bc00042798022)) (q (w 0x14621c80508003 0x3ca1f1c43d01e5 0x112c21d40f3887e 0x1462258050885f) (w 0x2079c48701e5 0x3ac00a400188d2 0x3c6078801481d7 0x52076c0ed0029))))))) (q (q (q (q (q (q (w 0x3dc00a40ef81de 0x10e6289801481ef 0x5221dc51b0029 0x136400a443d8a32) (w 0x112e28e8014887f 0x40200ac5150029 0x340804007800e 0x460088100801b)) (q (w 0x3a2080c5030201 0x1442074c33f047a 0x91419c423d8b46 0xcf61a1833c867f) (w 0x9fa226c3430899 0xd24368427f8586 0x3c612280f088d3 0x10e2080c5a30201))) (q (q (w 0x16b421d44398b4a 0x10f62d5843c8877 0x112a21fc4e3087d 0x169c00a444b8b5e) (w 0x9e60248278802b 0x1482243c6590c3d 0x136610d8525037e 0x6c2271c05f07a5)) (q (w 0x1c07744f98036 0x138c15c44fd801a 0xd9432644e387a2 0x6ac04286ec8a07) (w 0xdc09c4511835a 0x1402c86208a27 0x2c02e86b88a2b 0x600084468a33)))) (q (q (q (w 0x111e1e982c307b1 0x107c28dc6490615 0x14760f683210146 0xae22d1c2090465) (w 0xcc09c45a580b2 0x7940f481f70b4f 0x122c20d464981ae 0x4400384f48917)) (q (w 0x71c0b78659801a 0x14cc11882330396 0x61403f81ac8cf3 0x14761c5851c8d73) (w 0x1b5a368c1fb0855 0xba234bc1830d2e 0x118416b46ed84d2 0x119c18444618612))) (q (q (w 0x196238ec4990e37 0x1c7e29981c9039a 0x1366291863109b1 0x88e25a84490445) (w 0x7bc219c4330801 0xf0a224c3dd0642 0xe4c32644b58d32 0x5240b94393872a)) (q (w 0x8c21cac2350462 0x7dc119452383d6 0x6ec0b9469982de 0x145602f85148e43) (w 0x38a323c647060d 0x741744723837a 0x14ce29986588e4b 0xb9232cc27d060d))))) (q (q (q (q (w 0xe2c20c407b80f6 0xfac15883d08e4f 0xfb61f683d287d7 0x1072045c08b0dd9) (w 0xf7439344af895e 0x1c9e0fd81e68ddb 0xcca382c7050665 0x9a417347298646)) (q (w 0x1cb602d81ac8e57 0x1462397c25f05a9 0x4c40f3451980be 0xa1c18a473183ee) (w 0x1cd60c181aa8e67 0x96e195832704b5 0x62a193c1bf045d 0xcae0d881af031e))) (q (q (w 0x8d239bc0850222 0xfdc20841cf839e 0xe5c100842a8e73 0x1cf61d5833a8e77) (w 0x105239fc1810361 0x1d0e1b687418386 0x1cba3a2c277070d 0x1c341e9472f8556)) (q (w 0x5360a684288e1b 0x79a3a3c18303c9 0xe642134749816e 0x1d360fb822e8e97) (w 0xdca3a7c1830df1 0xda408b4751824a 0xe5c213475386de 0x1bbe1d386ee8eab)))) (q (q (q (w 0x14bc374c6e90a52 0x187630e83328eaf 0x8c23acc1fb03c5 0xf9c1e8475b837e) (w 0x61c0f4475d8562 0x1d7e15f82bc830f 0x15602e805504c9 0x44a3b0c45d0931)) (q (w 0x9541cf4113823a 0xb5e15582d68ec7 0x115a3b2c07f01a9 0x4941ca4457896a) (w 0xb241fb44b5846a 0x12ba3b4c40f0ecf 0x3f40b944af8646 0x684073476b81f6))) (q (q (w 0x3a41e183c50552 0x10c41f18477088a 0x7c40f683670726 0x6861ee843281d3) (w 0xff430f81f301d1 0x107437684190802 0x110c235849307ba 0x3a623785ff08da)) (q (w 0x7ce26c81f70e3d 0xaa600f805901d5 0x15221b3c3230d3d 0x11de2a78393853a) (w 0x153a26cc26705cd 0x4cc0f3469f8546 0x1dbe14f85568edb 0x155a3b8c29f0a91)))))) (q (q (q (q (q (w 0xa6c2ab47738d3e 0x1dde14e86408eeb 0x151a3bcc0b7062d 0x1dee2a98011001a) (w 0x44e00d815d0225 0x1dea0aec31d0921 0xafc1e8477b800e 0xf741fe477d8592)) (q (w 0x2c403980da8eff 0x169615f85a48f03 0x1cba3c1c4290ab9 0x1e0a252c25f094a) (w 0x151a397c3190642 0x1dea3c1c0b3015e 0x17fc30f45538aa6 0x155c1d383928ef7))) (q (q (w 0x154a1c9c54f0d3e 0x78a3c2c1f703ea 0x154a3c3c1e700b6 0xf0a3c4c1c70396) (w 0xb9a1a8c35108f6 0x7a223dc2e30552 0x1d7c173478b834e 0x1e3e02b80ee8f1b)) (q (w 0x9b23c8c22b01c9 0xba4172879384e2 0x1e5e14f85b68f2b 0xa5c17447998bce) (w 0x1b2c15f82e68f37 0x6d40c5479d84ce 0x3523cfc1b1035e 0x62c0d647a18102)))) (q (q (q (w 0xcac08b80fb023e 0xf6c24583b88f47 0x122e20a841106c2 0x1d323d2c6890bed) (w 0x9cc17347a782de 0xe8c19f427384ea 0x743c947a9874a 0xcaa3d5c2e905ca)) (q (w 0x109a3d1c7a30036 0x79c0f2838104fe 0x1ebe18082e48f5b 0x1ec6042807f0b35) (w 0x11cc15d82c10629 0xc005808c88e7 0x6ac042878e8f67 0x128420d47b5835e))) (q (q (w 0xf7417b84328943 0x9be138826e8f6f 0x15923dcc3350789 0x19d42a147bb853e) (w 0x87c3b946758c32 0x1ef61d786ff0ee7 0x14e23dfc21f0df9 0x87c29447c1843e)) (q (w 0x1efc3b785488f87 0x1ef61d187bc8edf 0x1efe2c882a30b0d 0x17d400680070875) (w 0x5ac0b480068f8b 0x5ac0b484fc8f8f 0x3400385628f93 0x86c2b147cb8ade))))) (q (q (q (q (w 0x1dc02086430f9b 0x1f3e0a880d501ae 0x1f4603b804501b1 0x15323e6c7cd0a8d) (w 0x1f323e9c5690436 0x1f563e787d1016a 0x1c4a3ebc0b10cc5 0x8742904713843e)) (q (w 0x1f660de871302f6 0x4660b383b30231 0x15542ab827d0a39 0x157432083af0752) (w 0x82c104817b09ba 0x50c3e8811902a2 0x7dc3ec81bd0396 0x10408c417b8466))) (q (q (w 0x3843e8451d8266 0x141c14d843c8c83 0x143c08c80490752 0x190428e810101da) (w 0x147407086648a3b 0x190623884988a3b 0x1522332c2ef0921 0x1dd61da83a90eea)) (q (w 0x7dc3edc0e10465 0x72c0e381bd0a3a 0x7dc10f85328a3b 0x38411987858f0a) (w 0x72c0e381bd0a3a 0x14743ec87da8a3b 0x143bb81188fb3 0x50c3e7854f02a2)))) (q (q (q (w 0x5ec3ea87d28fb7 0x14743ec80e10f12 0x5ec3e947d5837a 0x1e243ed87d50162) (w 0x38411987d90396 0x15920bdc1bd0a3a 0x46402487d3853a 0xc408c47d5800a)) (q (w 0x1f363ea87d10f9a 0x50c3e686630f9d 0x1f2a331c0e10466 0x15ac33187cd8022) (w 0x1f640bd821b0ade 0x72c0e381bd0a3a 0x1e240b4852082f7 0x14760de821b043a))) (q (q (w 0x2bc06981590f0d 0x3bc0f040d380e6 0x1f4406b81590082 0x78a0acc0d30202) (w 0x1f4405980ed01de 0x5a408080d302b2 0x89411581cb038e 0x34e0bd851d066e)) (q (w 0x1dc20acc6790df9 0x79c3c180770d42 0x1e240a086990aae 0xcdc0698159043e) (w 0x5ec11582250a3a 0x2cc0f340d3837a 0xc3c16082bc82b3 0xc8411186ba82f7)))))))) (q (q (q (q (q (q (q (w 0xb341fa41c783de 0x7be21581cb884e 0x88e13e851b0d75 0xffa187c69d07fd) (w 0x4428043378942 0x4b409980070943 0x34250451b8b16 0x6c2250c58b000e)) (q (w 0xcda28ec10b00fa 0x18d219bc38b06c6 0x164c331c3d3088e 0x1a7602285008cf3) (w 0x37429281670e32 0x157c1078185043a 0x83e03c86d50362 0x124c25683670b0d))) (q (q (w 0x7ac0d88177078a 0x7fc27083dd00f2 0xea4292821d0abe 0xf7419a83370b22) (w 0x163420b820f0b26 0x5240a1859503d6 0xa742c3420f8942 0xe9c35dc58106cf)) (q (w 0x164c1ee83370b22 0x70410781a30cc6 0xcfc2c684170366 0x16540ca81eb06f2) (w 0x1f44330420f81a6 0x1a3c10d821301ba 0x105c10786750a86 0x88a107c0d3032a)))) (q (q (q (w 0x2dc2c385850636 0x194406d85910142 0x7ac02280770752 0x1b2433b422382a2) (w 0x5242af82230232 0x150c250821b0286 0x83c0e281d10cea 0x194208cc0d3032a)) (q (w 0x83e0a883a90d7a 0x2bc06d42238cea 0x34c111466180e6 0xf7419086948cef) (w 0xe2c1b1858509c2 0x164405b80a90b26 0x6cc1d481e50cc6 0xde419f858d082e))) (q (q (w 0x1a3e06985950232 0xffc1b183a90b21 0xcd41e28493093e 0x5dc0c2859307ba) (w 0x7142ca858d0366 0x14940d880d30cee 0x464348855f043a 0x616069867700f2)) (q (w 0x1e40c2805b0361 0x10434e41858cee 0x1a7603c81b08d2b 0x19aa35ec29d0b01) (w 0x1e406d871986ce 0xf1c190871c8f9f 0x2a42c9858509c2 0x1c7605086d5016e))))) (q (q (q (q (w 0x164422f838b0de1 0x16141d4831b0612 0xcac10e82b30a4a 0x1ec152871d0abe) (w 0x1e417582ef0b06 0x37436046f18142 0x1a542c880d9066e 0xcde10e85250752)) (q (w 0x157c36a87b90b25 0x100424f8493066e 0xcde3e780790de2 0x87429283a90c59) (w 0xf742c986d50abe 0x36219bc079066e 0x1bc603d86c1812e 0x1a740bb83370b0d))) (q (q (w 0x19dc0e28595030a 0x616069858d0366 0xfec20b81a30cc5 0xcde06983dd0b26) (w 0xcdc0e9818f0cc5 0x34c20b83dd0b26 0x61408f8379067e 0x1a3c2af433787f6)) (q (w 0x150c0e9821b031e 0x61408f80d30cea 0xaac1a841d387f6 0xc6c2c3435184be) (w 0x1ea323c6470cef 0xa9417486c30f26 0xcd41a885830c8e 0x9f414981030b1a)))) (q (q (q (w 0x68c03c83fb0cf2 0xcfc19b818503a6 0xd4620b80d306f2 0xbbc1bcc61d0801) (w 0x161c03d83210b06 0x6cc06e809709c2 0x12408b441781a6 0x191e06c86a10c3b)) (q (w 0x193230ec01b0c39 0x10741b282a103e2 0xbd42ff84ad07fe 0xc24248846308be) (w 0xc8430e80db0142 0x105c2708587054a 0xd442c0864701ba 0x13fc2c4857d0366))) (q (q (w 0x6dc250813f00f2 0xcdc0c281d3023e 0x14920f8c0d30b1a 0x157c280821d0216) (w 0x1e0406d80b7016a 0xbbc2c142a180f2 0x1840f682b5095e 0x2542af84e10b0e)) (q (w 0x2c43eb81e101ba 0x6c08b815f0d2a 0x68c0f885850542 0x34c19b81d300f2) (w 0x1860c2811f0232 0x1842ca81c50445 0x2cc280406181a6 0x50c0f24095815e)))))) (q (q (q (q (q (w 0x8742af411983d2 0x4340888525012a 0x86c04a855e830b 0x61433a8543021e) (w 0x616317855e821f 0x161c14e83b10b01 0x18603080d303a7 0x7b60d8805b0ec9)) (q (w 0x163c0f8c3a30f7d 0x78a030c0d300c2 0x72c39d42a1832a 0x60c0e5c201072e) (w 0x1284098820103c6 0x6dc0e281c10abe 0xebc2928675043a 0xbd606980610b2e))) (q (q (w 0x199219bc5ff0d65 0x58c33a43518556 0xfd21b2c1810cc2 0x18ec0a384178d5e) (w 0x6240e281c10942 0x165c0f381e506ca 0x16321b2c0d300c2 0x9f41b185810762)) (q (w 0x119c24f830d07fe 0xf1c2c884990926 0x160c21582ab0732 0xfd4353807b059a) (w 0x5dc2c983db04fe 0xd442c143ff8b2a 0xc64163807b0b0e 0x109c0bd839b065e)))) (q (q (q (w 0x165425083ff0852 0x6cc0c481c50382 0xbd42c780610b2e 0x34c2c280a10b26) (w 0xa3c1d4839e80f7 0x18ec21484270272 0xe7c1d481388737 0x954166842b028e)) (q (w 0x146c33a43ff8736 0xffc1fa81c503a2 0x2a403d81e30736 0xd9405980b7015e) (w 0xbd406980610b2e 0x78c059839a80f7 0x1ec0c7819703ca 0xbd406980610b2e))) (q (q (w 0x12840e0822280f7 0x65403085970402 0x1402030c0d300f6 0x4cc33080db00ee) (w 0xcc06d407b82c6 0x1ec33a80790d2e 0x19d434a867080f7 0x34c03d81870dae)) (q (w 0x194203dc06105ea 0xb9c15c41d186ce 0x3643728447012e 0x43c011801b067e) (w 0x83c33a81830daa 0x25405b80af00ee 0x34c17a806100f6 0x1ee0a6842480c3))))) (q (q (q (q (w 0x1842af821d03a1 0x1f4c2b5406181a6 0x18c410a80db0092 0x6c40c0809780c2) (w 0x7a40988518829b 0x18c408c853283a3 0x7040db80610432 0x198208cc14d0346)) (q (w 0x170a17ac1e902be 0xbd404b4365853a 0x25e0a681a30232 0x141c08cc29d0a1d) (w 0x11402086b7029b 0x25c030821901b6 0x25c35b84b685eb 0x36c17a80610432))) (q (q (w 0x8643bb80da812f 0x153c0308217012e 0x25e0308217012e 0x1cc048864301ad) (w 0x86404b807900ee 0xa82039c061042e 0x1dd433d4091831e 0x18410b80d30c32)) (q (w 0xa8620b83f2812f 0x13c217ac29d0b79 0x17421f9c31b063a 0x179c2f284e9038e) (w 0xa8421382f50bda 0x18ac03c80b70daa 0x5240a587d101ba 0xea40b383af076a)))) (q (q (q (w 0x18410a81b30216 0x25c0e281b700e6 0x105e05987d2838f 0x141a274c0af0fa5) (w 0x105e20b84e9053a 0x15ac05980af0a1d 0x13c61da841709d3 0x1cc0308215038e)) (q (w 0xd8c1d48574838f 0xa54228847d069e 0x15c43d5856704be 0x15e403c8103021a) (w 0x1242b28097038a 0x9f40d88061042a 0x15942b483af0ae6 0x2bc02d80b100ba))) (q (q (w 0x71c04b80790092 0x2c6030821500e6 0x109c1cc829f0879 0xbac22485b10402) (w 0xfd421f809b0b5a 0x19bc05486e500d6 0x158c2838243049a 0x2c407880f70896)) (q (w 0x11402080cf0092 0x18410a81b3038e 0x1e40e281b700e6 0x22c3d5409b812e) (w 0x71e02384b68163 0x18c405780b309ea 0x26c030821900e6 0x114603c86f08893))))))) (q (q (q (q (q (q (w 0x11bc0c1833707a9 0x123c15583330a76 0x6cc15284510a56 0x14b418e81c50a7a) (w 0x136c04b852f0e2a 0x86403986310152 0x1364294433780c2 0x124414e82eb091e)) (q (w 0x1124297831d066e 0x2bc05484f509b6 0x1c54318852d0166 0x28403082190136) (w 0x25c03c81c500e6 0x59c1d481748137 0x1f2c059866d0216 0x7040db845100ba))) (q (q (w 0x15bc008444980f2 0x114336447d815e 0x1f2c05980790892 0x11260db81c108fa) (w 0x17542fa831d06a1 0x1b542fb84eb0bc2 0x14cc03c810b000e 0x117c18644d98432)) (q (w 0x142426c85fc861b 0x2cc05b80a90892 0x404299847d0f96 0x86410a80d30136) (w 0x6dc03980a100c2 0x25c03c81c1038a 0x2dc05484d88137 0x11f428480ed0f96)))) (q (q (q (w 0xdc05082150202 0xc74247849081a7 0x14b405083370a5e 0x86405484db016e) (w 0x70404d80d3025a 0x1cc04b81b7038a 0x86409681c700c2 0x7140e0809b01a6)) (q (w 0x1840398097036e 0xcde1d4862a838f 0x18410a81c70c62 0x71c2788630838f) (w 0x856030821500e6 0x854057812d09e9 0x18410c80d3038e 0x25c0e081c5036e))) (q (q (w 0x34e039809b006e 0x8c00d86c108f5 0x2bc0ef80ed0362 0x70603c8673006e) (w 0x37422882b30179 0x14743e880450316 0x114206ec1b7000a 0x16c02e81b102be)) (q (w 0x70431880dd0cda 0x1e404d803701a6 0x1860308073012e 0x6c408683b504d9) (w 0xba4172827100b6 0x1ce044866d00ba 0x25e297821d09d1 0x1cc04dc35d0c41))))) (q (q (q (q (w 0x174174805b0362 0x12a039c0890cda 0x1872069c7ab021a 0x34e08f80d304ca) (w 0x39206ec44d07a5 0xc406c80a700c2 0x13920dbc08900e6 0x17620e0c4ed0536)) (q (w 0x7040ae85b50536 0x9f4186849e8383 0x17ac2e885e50802 0x3741ed81c10b6e) (w 0x37605083a9075e 0x874296815d09b5 0xaf406e8097082e 0xbac16e82bf0532))) (q (q (w 0x2c05086730366 0xa940d180b5014e 0x70604480310072 0xb9a0e2c2f702b9) (w 0x184a0e3c0890136 0x119423f834f06c6 0xbdc25c42158612 0xc7410a430d89de)) (q (w 0x177417b84ca842b 0x1e5c1868215069f 0xaf406e84d10c2e 0xed41d4826d04a2) (w 0xb9c12e81c7021a 0x1840d982a50382 0x29c00580a10ce6 0x6fc0d18103016a)))) (q (q (q (w 0x3760448073036e 0x22408683b50f29 0x68c06e82e90136 0x874375409b8112) (w 0x61206ec097082e 0x71425e41038c62 0x61629e852d09b6 0x9ec1ef83e10a05)) (q (w 0xc2c20084030af6 0x15d422f85ff0732 0xccc151846b08de 0xbdc18e813f029e) (w 0x15c42bc87cb0ae6 0x13ec26084df0ad2 0x1840d985610ada 0x6dc10e86ee836f))) (q (q (w 0x25c06e83b1075a 0x6fc0dd822b044e 0x29c01b80a10206 0xc406c80b5005e) (w 0x6c40c780730016 0x59a017c0890136 0x36404d802f0f22 0x1cc0188037014e)) (q (w 0x6c2017c08900c2 0x1243d5805f02ca 0x18cc04480410cda 0x9cc1ba4049805e) (w 0x1261d9804880e7 0x14bc17b80a302b9 0x14f429684db097a 0xad41528097843a)))))) (q (q (q (q (q (w 0x26e10e86b704ca 0x1e6a051c21d096d 0x1adc04d862100be 0x224030821d0146) (w 0xe9c3e9409b837e 0x15ac15185750147 0x40c06f809b014f 0xbc31980d50092)) (q (w 0xe941bb402f8112 0xf3c1af812704e6 0x44404582690362 0x12600280890e6e) (w 0x75c085818f0361 0x4ea045c0610206 0x40c0228167075e 0x3e40dd8123023e))) (q (q (w 0x98c180409b8006 0xf4417282e90592 0x36c05e844d0566 0x140018673008a) (w 0xa941598096816b 0x25c36586ea812f 0x37c10e80b50a5e 0x22c3cf8061014e)) (q (w 0xbc00280890136 0x94c2d18006812f 0xeda05ac0610602 0x5040a5816f070e) (w 0x93c1298285000e 0xac405e80b50602 0x2c417383cf0566 0x36406a8045003a)))) (q (q (q (w 0x6c43cf80970d42 0x124002800300c2 0xbc04d808b036a 0x8743ab40498112) (w 0xbc024810b014e 0x3fc0a382908093 0xed43ae813b0516 0x22e0b383af089a)) (q (w 0x11343ae828b0521 0x5d407f814b075e 0x2ac05f82630116 0x19cc07280250182) (w 0x11406c80db0006 0x42c19583a9076a 0x26c02481bf0206 0x184044802f000a))) (q (q (w 0x15ac18e84de805f 0x14843ba854e8093 0x22e017821b043a 0x15d404bc3b50f75) (w 0x150419b87128137 0x1e82017c08b005e 0x8c3c6408b815e 0x1b3414340a78d86)) (q (w 0xf741bc40ab862e 0x131c2e080b585ee 0x1840d9831b053a 0x306044866c817f) (w 0xed419482f50d49 0x190a081c3a901bb 0x5440228695042e 0x59605480e48277))))) (q (q (q (q (w 0x5d625082190a65 0x14b429784b10921 0x161c0ae84e0836f 0xbac0db82190b0a) (w 0x1b0c01182a505ce 0x2dc05780a90cda 0x7a40f180a10166 0x19d4044802f0346)) (q (w 0x7fc07241b78206 0x19d403081c302ea 0xbdc25881a08383 0x14fc296853b0a5e) (w 0x1840d9853d097a 0xc6c3db41c583d6 0x161c31e85930b2a 0x71410c84c30b0a))) (q (q (w 0x1840d980e50406 0x1b540e081eb03b2 0xbc0ee80d5031e 0x40c33a80890362) (w 0x71614e866a8383 0x12da0e3c641078d 0x19b402387190432 0x3940628315006a)) (q (w 0x77406d80d50382 0x184044873f0362 0x7060818675005e 0x11c00e878d0161) (w 0x2c605980b70cda 0xbc06c81650c65 0x40c33a808900c2 0x35406580e482cb)))) (q (q (q (w 0x7433680b3005a 0xafc16282c105ce 0x19b20ffc2bd0112 0x7fc174801d02b2) (w 0x1cfc0e081650e92 0x18401781b70daa 0x56608186750112 0x596019801d0cd9)) (q (w 0x77c33686c30361 0xba40b286330166 0x34c06d41b78112 0x1400580af0e7e) (w 0x5d2069c089036e 0x19d40c081d10946 0x224057873f023e 0x40c33a815901a6))) (q (q (w 0x96c06541b7805e 0x39417c80ff028a 0x3fe03081d702ea 0x51619983dd038d) (w 0x161c2c985970b2a 0x14fc0a2853c838f 0x71c10c81350a76 0xfc0658319065a)) (q (w 0x4e41758301049e 0x3fc07c81c301ca 0xaf40bb818f00d2 0xafc36a81b10382) (w 0x59433682e70036 0x19cc06a80db0066 0x56406982a50112 0x18401781030cea))))))))) (q (q (q (q (q (q (q (q (w 0xe0c1e9403f836e 0x75c07e81970272 0x4c419f40cb80c2 0x32c0dc870d02ea) (w 0x8c17382bf057a 0x19b40d88111023e 0xfc05980b703be 0x2240ac80d3036e)) (q (w 0xfe081802f0cea 0x6fc2a9821f0e3d 0x3ba065c1cd0392 0x78c05980cf004a) (w 0x45409887310f0e 0x3fe11381bf0756 0x4541d883a50edd 0x2bc06780f7004a))) (q (q (w 0x90c16f82dd037e 0xbc081803f0196 0x12da012c02f0166 0x11c08ac477043e) (w 0x47e019824301da 0x47a09ac7730df9 0x9406d81e70a32 0xbc16f82dd01fe)) (q (w 0x89c08180cb037e 0x36a012c243007e 0x21c17380ff803a 0x4c4097851901da) (w 0xefa08fc24303ce 0x99c08a4145880e 0x2cc05782e701ee 0xbc012811f019a)))) (q (q (q (w 0x89c08180cb037e 0x792012c243007e 0x1e3c06d411f8312 0x56611f8267052e) (w 0x5963c7804b01b5 0x59407fc08701fd 0xf420acc23f02b2 0x21c204818901e2)) (q (w 0x56417482e30102 0xbc0f381e5025e 0x40c06581c9037e 0x566012803f044e) (w 0x19cc07b86cb0229 0x56406680b3015e 0x32c0df802f004a 0xeda012c103007e))) (q (q (w 0x78c1e787bd06be 0xb9c15f840b057a 0x364089801d05d2 0x1d2404580870d42) (w 0x1e0c10f84f48227 0x5040f380b30226 0x6fc34c808b0466 0xbc08180cb03ee)) (q (w 0x1eba012c025007e 0x44e1278255057a 0xa742df80bf0b85 0x56614e85b4817f) (w 0x4bc0f340bf817e 0x1a34044866d0166 0x89c012802f00c2 0x128c08f4189807e))))) (q (q (q (q (w 0x15320dbc2b3023f 0x3b20dcc52d043e 0x1ac418b87490076 0x6ec0da800c8383) (w 0x71e28685d50372 0x3b40198633036d 0x71c35887490382 0xfc081802f0cde)) (q (w 0xb9436b82bc836f 0x96431983010066 0x19b400680b304a6 0x70604481bb036a) (w 0x1ba40e3c21f0725 0x9418181c10206 0x89c0c481b700c2 0x151a0e8c02f007e))) (q (q (w 0x153a0ebc4f5043e 0x7440ffc52f043e 0x6240db83030382 0x94081802f00c2) (w 0x1bf20c4c03f044e 0x2bc34841b7874e 0x7040e381b68383 0x2bc04080db0096)) (q (w 0x40c01781890016 0x6e2040c03f044e 0xa9415981830cb2 0x14dc19f83d107a6) (w 0xe941d383a30a52 0x10041ed83dd0a76 0x11ac237845f0bfe 0x1bf419182f70666)))) (q (q (q (w 0x12f426d853f0a7a 0x40c01780610366 0x62601f80df004a 0x4440e0c383067d) (w 0x60c36a81e30cc6 0x85614e85c083a3 0xfcc27383230bbd 0x21c0e880be8437)) (q (w 0x2040128189038e 0x2fe017803f044e 0x1c18a8731050d 0xc0412782530662) (w 0x2dc15780ff05ce 0x21c0018061017e 0x71c0da81bb0102 0xbc01280df0312))) (q (q (w 0x1ad42df40bf807e 0x8fe10a8401053a 0x8fa12dc2a30c11 0x86c199846f0bfe) (w 0x1bcc06982eb0e92 0x71c0e881b3017e 0x20404380df0312 0xbc012803f044e)) (q (w 0x8fe1ee8604817f 0x1e7431980b70579 0x74405f86cb008e 0x940178189038e) (w 0x21c002803f044e 0xbac34d40bf8102 0x34c1738177054a 0x2dc3a480ff03ca)))))) (q (q (q (q (q (w 0x7442f483dd0366 0x204043810303fe 0x942f5802f044e 0x62601f80bf0bda) (w 0x5dc2318497078d 0x8c05081b10612 0xaf415f82e701fe 0x9760438005054a)) (q (w 0x53c20083890d25 0x97437980d305d6 0x44c2e8868b007a 0x1c2f483dd0312) (w 0x7fc0dd81b503a2 0x2fc2f085eb0bda 0x40c01780610366 0x89c11580df004a))) (q (q (w 0x21c0028003007e 0xb1c21440bf8102 0x1b5413886a70602 0x34e36186f305d2) (w 0xcbc00381470da1 0x60c127825303c6 0x1415f82bd0602 0x5ec13f84288313)) (q (w 0x3fc01186d50362 0x6d4069818905ce 0x34e04380050376 0x2840f387ad0271) (w 0xcba0c2c2a5030a 0x10a4379828f058e 0xde41ed8185084e 0x136c29e82f7063a)))) (q (q (q (w 0x7fc0dc81c7097a 0x1840d980d30d1a 0x89c06f80250206 0x2fc0408003007e) (w 0x9fc1cd40d3805e 0x3fc0f282e90f5a 0x2fc06980b70e92 0x89c0408003010e)) (q (w 0x206012803f005e 0x5cc0cb83bb084d 0xaf436a868d03aa 0x2dc17482e7057e) (w 0x36406a801d0036 0x2fe091808b010e 0x79a060c0c103ad 0x34e05980d70066))) (q (q (w 0x50409c83a302e5 0x2fc06040ff8246 0x1840fd823301a6 0x22c012803f0206) (w 0x1d7a05fc02f0102 0x1b4c17482e703a2 0x9401f80610122 0x36400e80bf0116)) (q (w 0x20404380d5016e 0x3fc1194091805e 0xc01f81030122 0x1ea409a403f8102) (w 0xafc31a82bd07a6 0x24617482e70362 0x14f429d83210341 0x24207fc4db0a7e))))) (q (q (q (q (w 0x6c05b803f03ba 0x21c06c80d5003a 0x20404580250206 0x452012c0bf005e) (w 0x35404480d70086 0x9404580c10166 0x9601780810206 0xf5c29d821f0ab1)) (q (w 0x155a017c2a50556 0x87c295403f8f82 0xf5429d40818a96 0x6e404082a50556) (w 0xc6419086e28123 0x14f4179809108c2 0x6e404084bd09b6 0x11841c1802e8123))) (q (q (w 0x13742ad82f30e5e 0x4e4048821f097e 0x2843d9806d0102 0x78c05b81b90152) (w 0x63c0cb81c90946 0x94030867501fa 0x14cc34c86fc805f 0xbc33a82330246)) (q (w 0x2fe1f284268123 0x4d2060c2f103fd 0x8cc09185530d32 0x19d40178091043e) (w 0xd041c88418805f 0x3cc218849d048e 0x23c0328067004e 0x11d4236842f0886)))) (q (q (q (w 0x157417883230666 0x13dc25f84dd0aaa 0x1840d985450aa2 0x11ac12f8440804f) (w 0xc8c19985350a52 0x14fc17883a5074e 0x87c25e86fd09b6 0x51c39880bf004e)) (q (w 0x1841fd80cb027e 0xf040f381ff0cea 0x4e40e386fe804f 0x15c08f80270d1a) (w 0x1b404081e503ce 0xb5a013c0610f66 0x334013406588b2 0x9433a802f01be))) (q (q (w 0xbe0db8528804f 0x11ac22f830b0472 0x118419982ad054e 0x1c4279853105e2) (w 0x940408061097a 0x5c38081b90142 0xe4c10f80b309ea 0x7fa00bc1ff015e)) (q (w 0x6e426d8017063a 0xe4c10f87010152 0x19241c183d6802f 0x3fc219818707b6) (w 0x14fc02c82f30642 0x2343c7853d09b6 0x7ac0f981f903f6 0x35c3d980270032))))))) (q (q (q (q (q (q (w 0x2040d9867501aa 0x87c25e8527004a 0x19e00b80610726 0x11a40d083d70a75) (w 0xbcc35483850632 0x14f429f80590c92 0x7cc0fd808d0f1e 0x1ecc013801903d6)) (q (w 0x19c29680d501ae 0x87c29384bd002e 0x18401280810726 0x1e1200bc6750366) (w 0x12a013c67503ea 0x1e3c33a8649075a 0x35c06a81d70026 0x35400c80d680b3))) (q (q (w 0x1c63b8803e80cf 0x9c0b880d70086 0x16433a8017046a 0x87c37d408d80ce) (w 0x35c021808d011f 0x5c11a8171007e 0x9c33a806700b2 0x16600b86750462)) (q (w 0xfc350808f00e1 0x5c414f803e80cf 0x19d40138017046a 0x2363e1854880e3) (w 0xeb41ec83b10671 0x1c404681dd0012 0x11841558559054a 0x30432f84dd0642)))) (q (q (q (w 0x21c04086fd043e 0x2840fa806700da 0x2bc0eb80b70372 0x5c402c80a90166) (w 0x7ec0138017046a 0x1bf410f84bf0cea 0x8d40b8806700ee 0x2cc05781d7002e)) (q (w 0x9e01380590cea 0x1dc04f82cb0131 0x5c013823080b3 0x7d411840178cea) (w 0x19e147839e804f 0x5a038c16303d1 0xa742d940178206 0x20610d868a80ef))) (q (q (w 0x19e21380670851 0x103c20882750e1d 0x9443878414810f 0x23604383f70592) (w 0x8ba047c3630771 0x2fe0b8809183f6 0xdda060c27d0615 0x32e205812704ea)) (q (w 0x1d32079c44507c5 0x6fc0d540ff837e 0x15e417984c0822b 0x49e0df8414823f) (w 0x133209ac0eb0f69 0x17aa09fc2ef05e6 0x4fe09f84d505e2 0x58e2e282f70991))))) (q (q (q (q (w 0x7b20c2c2f10b0d 0x58c2e6418780fe 0x19b42cd4163827e 0x6ac02b818a8313) (w 0x1e404f4057835e 0xb5c3b083c8831f 0x2bc0c441978556 0x68604486330166)) (q (w 0x13a41da81d9082d 0x15220dcc1d901b6 0xbfc20641c7842e 0x94c1a48259068a) (w 0x19441da81c683a3 0x4cc3c741c782a2 0x8c20eac1e503ce 0x91419e41d783f2))) (q (q (w 0x7ce122844c83db 0x169210bc2430551 0x1740bd421b85be 0x5ee04487b080bb) (w 0x13f211cc1bd0f11 0x4ec33a42478022 0x72e07e81ca8277 0x1c4212ec01304f1)) (q (w 0x1439b42638d0a 0x21e344808684cb 0x91a02cc0fb00b1 0x1402c42478202) (w 0x9b60a3839e80b3 0x634073802b0001 0xc24183804d00de 0xaac16b83c90786)))) (q (q (q (w 0xc441444001866a 0x15bc3e6402b8072 0x111c1fc83d28073 0x1be00c8724809b) (w 0x12da0aec2ab02b9 0x874139c3a9074e 0x9fe14e84e484f3 0x6b2142c1b5045d)) (q (w 0x1408b42878322 0x97c300428b8316 0x640d742918b86 0x2960528764852f) (w 0x9e410e80dd0df9 0x87603f80ec81bb 0x9e603f872d0ec9 0x12ba153c3b505e9))) (q (q (w 0x47402b42a987ba 0x1ed408580ea855b 0x3400884388563 0xad60b581690f8e) (w 0xb162f7858d036a 0x1c00680110895 0x6d40df82cb8bee 0x6ba16ec12302d2)) (q (w 0x5ec33942df819a 0x1712171c0090b36 0xb9e2f485d105ae 0xbe62e583dd0b9d) (w 0xde2186c0250359 0xb0c172431185ee 0x3fe0b780fe863b 0x3f4343851303c9)))))) (q (q (q (q (q (w 0x5c4356432183ea 0xcb60c186628657 0xcde0268109067d 0xce61cc82a10e95) (w 0xde219ec361077d 0x1cd21a0c2f70646 0x17e21aec74f023a 0xdd62fb85f507ba)) (q (w 0x112c32583dd0f89 0xdd4003800d0022 0xe7401e814e86eb 0x59c0d181e2807b) (w 0x3400880f0829f 0x91a078c343000e 0x44075434382fa 0xe16080800d06f3))) (q (q (w 0xfda1c8c1690e99 0xf7430342c38586 0x55c11743938c16 0xf421cdc1f50d0e) (w 0x1cf41c3439d8566 0x1cd400f81ac870f 0xd0c0d6439f8306 0x1b1200fc01f020e)) (q (w 0xb94174867304e2 0x4c431381ca8777 0xbcc16b41cb83ee 0x7bc3b183f4878f) (w 0xb1c208406780ce 0x6c14b43cf87de 0x60c0be83f6852f 0xf5e0c081e287ab)))) (q (q (q (w 0xf7e033814b03dd 0xd0a041c0830359 0xf860d681af0212 0x49a1f1c1db045d) (w 0xfde1b783f38ed2 0xfe620787670829 0x792203c1cd06da 0x1c2437341fd83fa)) (q (w 0x1fc04284ba8813 0x3400884ba8817 0x10362678007099e 0x4400680070029) (w 0x1c07644198be2 0x3c4026442f8022 0x141a218c1bf0376 0x16e4008800d000e))) (q (q (w 0x110604482fe8867 0x3400381190865 0x1e9420783f10022 0x8bc0b783bd074e) (w 0xe208cc3fb0dea 0x82c0fd803981ba 0xefa1dec119040e 0x4641b7840f0842)) (q (w 0x103a08cc3bd02e2 0x9f42e843bd87ca 0xea4299427d8b6e 0x7340e4839907e3) (w 0xe642a9821f0232 0x4640e681bf0392 0x6fc10f85528843 0xfc408c81c9039a))))) (q (q (q (q (w 0x72608c81cd0392 0x5bc08c8145084d 0x51621081c90416 0x3400880070a1d) (w 0x1c21c41c98bc2 0x7362f7800d0022 0x1f121f8c2070461 0x4c431344218022)) (q (w 0x90c12682628263 0x4bc3134245848a 0xa8c2e2424d83ee 0x3cc07342638b92) (w 0x3ce1a181aa81cf 0xae2222c369081d 0x26215cc3d9088e 0x10a204cc1950332))) (q (q (w 0x7b41af419987ca 0x64c04644498756 0x9d43a8408d810e 0xfb20c9c667077a) (w 0x5b437c417f82fe 0x10ca0b6c1bf06d2 0xa8c3054433853a 0x8dc11d82da889b)) (q (w 0x9fc1918364846f 0x1d340a086da84ff 0xf5222cc34308a3 0xbc426142cd859a) (w 0xccc18d815888c3 0xb1c13a82fe82b3 0x192163c411081e 0x3421744658636)))) (q (q (q (w 0x17d4210442f8202 0x13d410c85008843 0x14c168806a88d3 0x182c18d85d880a7) (w 0xb460bb84aa80d7 0x1be223bc3690829 0xd0c0fe447d8686 0xf54208447f801a)) (q (w 0x1704177877e87ab 0x4421f448f8b7e 0x10f224ec00d000e 0x12ae00680070022) (w 0x10aa1e5c3cb081d 0x5c412344b1865e 0x12de0fd85c700ce 0x12e6105820701e1))) (q (q (w 0x6ba04cc0790131 0x49404844bf8126 0x132e0b7822e8993 0x1702255c5f30955) (w 0xccc14e84c705ee 0x133e2178758899b 0x183a268c5c70686 0xd9217bc4d705ee)) (q (w 0x13b226ac3330636 0x1aa26bc60b0646 0xc6c17b406b8546 0xfca17bc4d5099a) (w 0x3ec08e81250e6a 0x6ec322431b8376 0x16d40ae85be899b 0x176a26ac5b309ca)))))))) (q (q (q (q (q (q (q (w 0x177c28585d901d2 0x3a62ce85dd09ce 0x173c2e682f90839 0x324167806889b3) (w 0x1e941234069818e 0x12e4123867e818f 0xf940cc807b040e 0x1df41b882fe80f7)) (q (w 0x1df2064c3bd0cce 0x9d40cc82ff0972 0xf941de8667058e 0x1d3c3d4832c8333) (w 0x7dc09842cf874a 0x1764232860686e3 0x5cc14244658c16 0xba401187948973))) (q (q (w 0xd6c1ec44db835e 0xf2a272c11509bb 0xd5430843cb86a6 0xb841af4355824e) (w 0xe741aa8405034e 0xd5615984e50796 0x5621e5c4dd0355 0x56617b85df069e)) (q (w 0xf4c07e819b0971 0xe940d5835b009a 0x6d4123843085ef 0x1ae0358332869f) (w 0xcde07d83370e0d 0xcfa1e9c1b50861 0x6fc196835b86b6 0x10160c181ad0daa)))) (q (q (q (w 0xe8c218c3ad05e9 0x1a2407f847c8973 0xc0423d44dd837e 0x94c12c80030046) (w 0xd0c0808509022e 0x1be43d381af02fa 0x5f419044e589ba 0x139c1ab83f289cf)) (q (w 0xbd2277c3ab037e 0x32c1af44f18762 0x4bc0c482690e56 0x7940f381810346) (w 0x94413a87388197 0x1be40be83f306e6 0x187c2f74189837e 0x12ac165834306ea))) (q (q (w 0x3ec1fb426982fa 0x82c26543f78376 0xe640b783be8997 0x91c003862089e7) (w 0x1ea40bf84f309eb 0x1ce1d2814500e6 0x34080800706f1 0x2fe0dd80be86f3)) (q (w 0x6bc1e883550435 0xdb41ab83530332 0x86e1f283bd0cce 0x9c41ac83eb0601) (w 0x1d52172c2e505d2 0xf9404342e98416 0x93c14486c686ab 0xc133847b0602))))) (q (q (q (q (w 0xe5c15082e884cf 0x1242b442898416 0x1a9c18e83f48093 0x6ec1cf80ec8543) (w 0x1b9421782430a2a 0xedc1b8838302fe 0x60c0f280370b8e 0xd0a0bfc1fb0c4e)) (q (w 0x2440d681af023a 0x13d2174c1fb0b8e 0xfdc26e43018376 0x4c419f832c863b) (w 0x44075811486b3 0x84170826a8023 0x5ce0a581728043 0x49a170c2a30955))) (q (q (w 0x66c19343f586d2 0xa2c02b43278ed6 0xe4c3dc428b8df2 0x8fa23dc6070c06) (w 0x12fc0e7423f8716 0x6f4333819306aa 0x90c192807a8327 0xbf417d83d109c6)) (q (w 0x64c1b6836b06a6 0x6f41de866707ca 0x85a03dc1bd0232 0x19a427383cb001a) (w 0x60c0d683ab0f4a 0xbda08cc7350212 0x64e1d58183066e 0x3ac026824d01e1)))) (q (q (q (w 0x1cd412283370642 0x1bb20e7c1830756 0x10ec21f80150646 0x127210bc64b087a) (w 0xa8c26b42f789d6 0x98e177826285f7 0x17ba17ec2ef095d 0x1e9c23e43218f72)) (q (w 0xe2191c1fb0b8e 0x374051432582e2 0x90414081348147 0xdae06e862886a7) (w 0xef626982f10b91 0x103a1e5c0a306d5 0xef2193c3f3064e 0x10c17a43bd8546))) (q (q (w 0x4d408887b487a3 0x11f602383b6887b 0xc402580550cd9 0x1408b818680ab) (w 0x91407b834e822f 0x61e11e81bb037e 0x15e426f83dd0681 0x374260857b0aee)) (q (w 0x45c3d180d8847b 0xe841df434f8112 0xfa417f824f093b 0x3fc08a835d06de) (w 0x22403c81bf09ba 0x1ea4202804d088e 0x60c1d283a309ce 0xc761d2831c822b)))))) (q (q (q (q (q (w 0x10ec0bd80650a19 0xc42223c07f00da 0xc4620682cb06ea 0x12ec22580b50c95) (w 0xa7424740b58876 0xd0c0d3812906c2 0x1d240f482590452 0xc4c366803b0662)) (q (w 0xb6414882a5062e 0x17fc23586570e0a 0xf2c13f833308de 0x58c06f806d019a) (w 0x5c438b412981c2 0x110c094850909b2 0x4d413f833308da 0xe9c1d186b109ce))) (q (q (w 0xc740b183a501be 0x1fc04287a701c2 0x5441e58115019a 0x141400085b48253) (w 0x97c2dd85bf098e 0x1c1416c82370bae 0x124c22f865700ee 0xaa03bc33308d6)) (q (w 0x674029402b851a 0x676044830c80a7 0x102a0e3c1c70ce9 0x3c171423780f2) (w 0xad62f782b48523 0xa220d0c2d30341 0x3ec203428981fa 0xc360be840885c7)))) (q (q (q (w 0xfda0b6c36f02d9 0x6541434313828a 0x3f607e8338832b 0x105a143c1bf07e5) (w 0x1a24046433981ba 0x3a62e980e8811b 0xa42000c0dd0001 0x6d41cd40138026)) (q (w 0xe9c04080768523 0x7640cf83a30252 0xc740b180df074a 0x3840a883cb022a) (w 0xaa4325407780da 0x4a621d843f0896 0x1dc11381a503c9 0x17ba03bc3cb019a))) (q (q (w 0xf140aa83fd0696 0x10841658375085e 0x5c40bb817d0256 0x1e9c11781e503ce) (w 0x11ac2498475086e 0xd920aac46f0bfe 0x123c2e142a9883e 0xbe61fe829d05f2)) (q (w 0x11ca13fc27f0665 0xa5c077434b806a 0x169c0f481810696 0x2dc06d86b10746) (w 0x1e9c03b8151022a 0xe2419e43658796 0x17fc10a82a905f2 0xccc236844308de))))) (q (q (q (q (w 0x10c09442a98102 0x7a40c082a9008e 0x7ac11483a30b4e 0x1dc1d280db02aa) (w 0xd9404083330f4e 0x45418e816301be 0x10e07081510796 0x106421083750641)) (q (w 0x78c0b88177048e 0x6b2094c7a7045e 0x139c09c812903ba 0x124c02180b30746) (w 0xd94040833308d6 0x58c06f83a50f4e 0x5441e58115063a 0x100a021c07701c2))) (q (q (w 0x11bc2ff8215067a 0xe9c2d3827f028e 0x37c06d81e70746 0xf2c08a831d02c6) (w 0x6cc03b80e102a2 0x10e02182270456 0x2dc1d3829d09a9 0x58c06f80430142)) (q (w 0x5441e58115063a 0xa3c1df404381c2 0x1de15783150662 0xd403b81130939) (w 0x48419c81a101ea 0x139426d810702e2 0x940c087a7035e 0xc741d283a7033a)))) (q (q (q (w 0x4c04480e101be 0xe8c0a8811505a6 0x1422021c3cb0086 0xb2c1ba82f705fa) (w 0x7e40fa81710a3e 0x1a64118823503d6 0x41e39482f681eb 0x69401680ed03c1)) (q (w 0x35c06a80690032 0x41c05481f9014a 0x58c20084a908e2 0x40428f82cb06ea) (w 0x6cc0dd81b50472 0x45418e819f01ea 0xf2c021869902a2 0x35405880d8805b))) (q (q (w 0xb404480698116 0xf2c0a881150086 0xec14c83b6805b 0x92413881350c36) (w 0x46404383e705fe 0x1cd41cf83fb07d2 0x60c0f281f703d2 0x64c0e0804c8087)) (q (w 0x7940f481f50086 0x6b435c80d1019a 0x1012021c18301c2 0x89c09881e5019a) (w 0x10e0c1804307a6 0x21e17184ef01e5 0x1ac41a984730269 0xa8c23285c88117))))))) (q (q (q (q (q (w 0x10c41db808b077a 0x6bc036808500fe 0x114404381890242 0x10c07081d1064e) (w 0x2960a883cb005a 0xdd417b838b0d45 0x2c620c84ab0a3e 0x13c2079c02d05e9)) (q (w 0xeb407940f5805a 0x44e042821c820f 0xe4a094c04705e9 0x96c20e841f047e) (w 0x182423d85fa8263 0x7940bb81558546 0x124c221813103d6 0x204035846b08da))) (q (q (w 0x22c0794189889a 0x58c07a81070312 0x54402180a501c2 0x2141e5802d01be) (w 0x954399408b80fe 0x3ce05582bb0582 0x4f40f480ef008e 0x12a09ec6b10696)) (q (w 0x4f4002800b04ba 0x41c0c4808b01b6 0xf2c016804301be 0x384052816302a2) (w 0x124c0aa404b81ea 0x2340b1833308d6 0x3840d681af02ee 0x2dc04080cd0086)))) (q (q (q (w 0x54401680df0796 0x22e01684f10096 0x117c0b987450615 0x58c23580e9023a) (w 0x77c0468159045e 0x6b40d783ad03ba 0xeac19d80810142 0x33405b808b014b)) (q (w 0x10c07080df0096 0x12e0a883cb005a 0x17242fd80010c05 0x134c2d4808b8a2e) (w 0x117c24982a30c0e 0xccc23580e90cae 0x2d207ac08102c6 0xdda05ac0810252))) (q (q (w 0x2ac1af82bb04a2 0x3dc023801d076e 0x169c01980b50d62 0x6040d181a501b6) (w 0x6cc06f81e503ce 0x6fc07082270376 0xf2c016804303da 0x134a00ec04b02a2)) (q (w 0x58c15186070116 0x11ac249845f0cae 0x135406086228117 0x124411d808b0762) (w 0x1ac23580e908be 0x67c05080b70102 0x38406f801d02c6 0x5441e5802d0086))))) (q (q (q (q (w 0xb4218804b037e 0x17241c986ce803b 0x1832025c4d30c12 0x7ac09884d905ae) (w 0x3a406986570886 0x1ac223846b08da 0x64036807902c6 0x22e04080d701aa)) (q (w 0x10f400482170b5d 0x1ac236844301ea 0x26016819f02c6 0xb422685230261) (w 0xb4035846d0886 0xbac04f40b58102 0x2bc0048079016a 0xb41e5808b0166))) (q (q (w 0x5042d34009803a 0x7e406b822d03ce 0x1d9409e408b8152 0x22c00480b701ae) (w 0x2600e83cb02a2 0x24045c4b5064d 0x2600e802d02a2 0xe24032841f0c19)) (q (w 0xe1c0f584d901d2 0x4dc01a80d30886 0x58c199844708da 0x35400c806d00f2) (w 0x10ea032c08101ae 0x19bc225859b06a2 0x27e05780b30142 0x54404f80850149)))) (w 0x7400480650102 0x52c3cb005a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,276898478962457506218146157910980581873304172648218649),(3,1026919682631073927),(4,5111766453829291594103008342581295),(6,1026919682631073931),(8,338959124386399942990484963506260068614278),(9,13087727702),(10,1053922586415644778),(11,12550848672),(14,76170222711480529896349743),(15,68915671629080378624761991),(16,119310837670039),(18,1761465),(19,869297544769216672),(21,128657693171867),(22,9298244486774964101167),(23,11677581358),(28,102266662387880),(30,41875550224947326936498484848213852298),(31,131953610571888),(33,5111768931522758894287151170961569),(36,981886983817895994),(37,7626810007715158032282968411471928),(38,9298276039463032750258),(40,130869245464505973024653331),(41,134700644655253),(42,571993284664942015856612860038),(43,8929061902373466046630),(44,6789163015433541066887),(46,133055739748507),(48,1515673),(50,23021416409799551545225630052783231502559216877665),(51,626472622208523650349258932396),(52,8929192508411927068822),(53,12987642866953647562840),(55,118211594018951),(56,842270998598467727),(57,42041764588987667476736490867946487958),(58,842274297670213779),(59,41875570502409704899132764465868800154),(61,76473745663674069386977433),(64,138553096110173),(65,968375087236792467),(67,343046002986589897975372827088824305041580),(69,5111783787408652459347948177047712),(70,623997044361407791257462661287),(71,1657391190910009447),(72,1139516821147680944),(74,864793943195304000),(75,102266326360122),(76,851280947034980505),(77,131953879015482),(79,614091407393684023314186248284),(81,16174760033),(82,2810231495336413054473231663622077081616916527),(83,73148055835466941607329927),(85,8634062630277010899082),(88,517271073432330506543137326257404762095713),(95,9335137974922652344489),(99,6789212565475876470904),(100,626472924476808980763803721880),(101,2676403882285761788635163749018296844914180182),(105,103366643679371),(110,59),(113,869298094524833945),(115,2028384577732141402395546015252498),(117,873790146729820294),(118,873792345753075846),(119,873796743799586950),(120,124806650757288),(121,599233709255209296722970951818),(126,9335169527061702738093),(127,9187564022332975931565),(128,107214464712872),(129,175),(135,1040437078247301184),(137,873798944500670602),(138,76171292838815086467801262),(139,8486326528306989760659),(140,601708681680063045185370964088),(143,9150422813659485626426),(147,1121523865061171383),(154,7158165463545855164550),(156,1053937981860438154),(157,105565331275919),(159,136349643120727),(162,139104932995265),(166,113259496685702),(167,465521978879489530049099808910),(174,34760196392146838866862106),(177,136353804386393),(178,62266837853094002950226054),(182,75264524651099022461124785),(185,1080994214576505000),(186,864790096179986600),(189,100615448510550),(191,5132051341127000919071551087108270),(194,864740062561566745),(195,623995229164649726269585440902),(197,1089973376486105234),(199,972878686864015513),(201,5111781311830473302099378235170990),(202,103916131229846),(203,34760233285634986286137366),(204,626472924476754926023403176088),(206,14429905074),(208,968376736503939206),(219,13892960302),(220,842269347653206150),(226,864771402401325120),(227,12886392910),(228,98967590600800),(229,76473708734137883092770989),(230,1035926881885814886),(231,343045836853372823886218088468649985851526),(233,15503720512),(234,58639839069350577686372486),(235,869297544769044637),(246,16242262243),(247,9335169527061367193780),(248,15772155968),(249,1859759),(254,1139513522210095258),(255,12215238752),(263,12886335552),(267,517271073310631095344803587554097895514209),(269,626472924476831487217068597400),(273,12886392896),(283,100615448510488),(286,623996742129709652536212594744),(290,138555110088899),(291,1026919683100868776),(294,8965986917367544127627),(305,1080981566434058329),(306,1089998115900416135),(307,41210814492986491264479147739202125959),(308,4192883143160590263317100872639711135124488280),(309,977398780709625990),(310,1080994218401956011),(311,1035947225669755014),(313,1974318),(316,101167351988371),(318,981897975645864011),(322,869298094457921712),(323,76171514204269011489185972),(324,9335169527061300125869),(325,599232499111769452597506064552),(328,7121285486199667286183),(331,101167351849095),(336,9150688575523980214422),(339,16107561057),(342,73146875104243433854083241),(344,7158165463547801387146),(346,8486371567602402451558),(348,8966135553199758000274),(349,1089988771796639890),(350,1089990970819895442),(353,1135041812513841332),(354,69520060747404500412448832),(355,9187577548526832779416),(357,1116991675178483832),(358,9298262516566905512115),(359,623996742166850855707648311464),(360,102814672461875),(363,12618090910408166268950),(366,7121276479000144109688),(367,828762947891503259),(368,1080962878159519841),(370,626472622245376595656147402902),(371,103372086783084842814472214),(372,76471679376112044857458838),(379,810742502202245148),(381,1135039057962475613),(384,4665518767835295246884051543752854),(390,8966135536155247419546),(391,36574286205938771480215602),(392,41875712504023942633178422344065712184),(393,9187568552321285021865),(397,76171513983567890065268905),(398,623997044361412274516326277294),(401,5132046386343164083879083056152744),(402,8892199940522748813484),(403,5111783787408652634993281514004654),(404,16107814990),(405,1085473625686335657),(406,76171477315281164759933111),(411,623996742166819333808791634089),(415,15705358563),(416,37783396497493886268317721),(417,8412557571359201657000),(421,599229175598796675348692066443),(423,599232500181689616071512096928),(426,76473745663680668939780263),(428,5111781311830436386093232746324141),(429,15705333927),(430,73450729886136926427553966),(435,12885549120),(437,16107651169),(440,8966176071850697089197),(441,1080992019110232232),(442,76171477310752275358351477),(444,1026919682631073959),(450,8412526040113757872262),(451,1090000867967975594),(456,869297544769167533),(458,8855306451275415355552),(462,1099011914909573335),(463,1094477526137757831),(464,1135037413930401964),(477,8412710711340798935190),(483,103367622207080622914215958),(485,1523809),(487,1139547609755197624),(488,131950993039457),(489,76171292622637906039029932),(490,623997043402050974995499638963),(491,846779546565165203),(495,626472622208523650349258932401),(496,69823878640316744065187990),(497,7121285486749288890539),(501,1139544311555875029),(502,1139544311555596466),(504,1139516820946329760),(506,9187564043225643098295),(508,9298280542513306992820),(511,9335106460720444039306),(518,810742502202212376),(524,1053941280395296874),(534,247613398103490317664657686534),(535,1026919682631098536),(536,16108052577),(537,927840490828922977),(538,3481969),(540,1035908187906162790),(541,1089951383434608754),(542,8523269561548874596490),(544,8006841801074392891543),(545,3416445),(546,1121530463808970936),(548,1089998668676251814),(551,1585333595798208537),(552,869297544769151130),(553,3481935),(554,96218006110347),(555,1544798451580813394),(556,564558995484840857727816499354),(558,3514711),(559,3383643),(560,7084234324780115484736),(563,3514715),(564,864786795765776518),(569,599229175598864247485581377675),(571,1121528813870317752),(572,3383655),(574,8855491124148904779911),(575,626466575550026989830371754123),(576,3383659),(578,32342381650910976496189482),(579,299616552525258930575983132742),(581,75263602093181567148851260),(582,3088753),(585,3383667),(586,120960977617083),(587,3449203),(592,864790096045736000),(593,102816753819802),(594,34760417753075723381891146),(597,1080962878159519856),(599,4612208489316382900253),(600,76473265935729366899589276),(603,42041866003513378390705030607846908076),(604,1925217),(610,106115020226720),(612,9335101946125633388713),(613,1139543209829400749),(614,1085473625350676640),(615,626466575771405937512113602728),(616,626455997486016870419141066920),(621,69521167673662056447795350),(622,616566985831122729758635704488),(626,328070420931631593806844224384463459762262),(627,8633945524040772264110),(628,85221144526906),(636,824256598411174023),(640,864771402066083904),(643,927821796849270862),(644,963869287847886934),(646,981864992377716826),(647,80273610948704),(648,8486331036855090684078),(650,1035943925054292115),(652,1053958323832209555),(655,1135006073687965820),(723,1053937981860438159),(739,16980418748),(767,3449209),(778,1117019159009239136),(781,8966176068551893532811),(783,13872496542763753201752),(784,8486326530506415587462),(786,16644964472),(787,1094478076094898346),(788,131953878376506),(789,16107651130),(790,131954281029696),(793,118209782169742),(795,4464621031976212299832),(796,37783396483988588098945080),(798,851266649557827642),(799,9298028306845622304814),(806,247613398103490327562007412770),(807,657604169670852686),(809,16980418780),(810,3449175),(811,3383639),(813,6899852479376994861102),(814,64684652643872754857623598),(821,864771402401169472),(822,7932924192900087103622),(823,102814740168794),(826,12886393006),(827,864759854173741120),(830,113811198787734),(832,1139543209829310624),(833,1053905541636317280),(835,869297544702107818),(836,16711983288),(844,1085473625619144864),(847,12214738998),(848,113810192121991),(853,1103514963975757970),(856,14698438810),(860,133603012305043),(861,13825998912),(862,113262583357504),(863,129205501812800),(867,113813010833543),(868,105564860964928),(869,968389382498336903),(872,1139540462862344379),(874,1094477526070509718),(875,1094477526070542490),(876,869298094457823392),(878,9039899997201130422428),(879,131955221184558),(880,136905573990569),(883,1099011914909311159),(885,113261375397934),(891,131957167341614),(892,8486331036855090659496),(893,113261375529006),(894,16107552814),(897,129204294131758),(899,869295345343209638),(901,1139547611231781084),(909,1932094823784398874),(912,72542670453356750626472108),(913,869298094457725081),(915,1139516821147566234),(922,1094477526137757862),(927,842273746773524627),(928,1121523865061089449),(929,1121523315305275561),(931,1094478076094898330),(932,120409141239978),(934,869297544769175725),(935,73450729886136926427529384),(937,9187564044322335940742),(939,1425454),(940,1139516821147631786),(941,1121502422705299616),(944,3039575),(946,100616052621459),(947,1135041812513890484),(949,131953543487662),(950,846779546028163211),(956,120410617757883),(957,15532703509397612847192),(965,6899906535768877908119),(971,13825351776),(972,16107815008),(973,968389382498336911),(974,968391031765778567),(977,599232499111764944048062873743),(978,15369437304),(979,1085473625619234989),(986,873799495061913738),(989,113262180835386),(996,564559297937638673671957897362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1868745,get4 s1868745 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1868745 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x29404f80590729 0xf2c0a8808100ca 0x26004801d005a 0xd2c08980ef03d1) (w 0x35c06a87650032 0x2200cc0b70d62 0xb40eb81510116 0x261e5801d0032)) (q (w 0x1d3c059861b066d 0x60c12281cf026a 0x8d202cc6b9073e 0x1641fd811906ba) (w 0x741e581510012 0x17fc151804a8013 0x58c0d9806b08de 0x240de81bf005a))) (q (q (w 0x12e1e5801d0032 0x7dc31381410465 0x24025818307a6 0x3aa004c3cb003a) (w 0x6b40c0829707a2 0xb4c0098089035e 0x29c0d0401d8c66 0x12e04480cf016e)) (q (w 0x6bc0d68181003a 0x11f4336401d8112 0x169c01981810196 0x22416981e703ca) (w 0x9400e40658c66 0x1a4004802d0796 0x7600480890796 0x79408880af030d)))) (q (q (q (w 0x6fc0fb824d06b2 0x60c36a81ad07a6 0xf2c0048089003a 0x12dc1c081ee8013) (w 0x1c9c0f2814102fa 0x78a00ec00903f6 0x7bc0a58139096e 0xba2016c1fb09ce)) (q (w 0x334059802d0396 0x240488151003a 0x9b418b84b0803b 0x93c3da81370076) (w 0x1aac1f782ff0492 0x474092840f082a 0x794228842f0302 0x37c0fd85c70e4e))) (q (q (w 0x1a60a2809101c2 0x10f41c386c7076d 0xcbc125828d01de 0x52c0a0842b079e) (w 0x2bc17481af035a 0x1a406680b70166 0x24400e81450ed6 0x37c00481fb02a2)) (q (w 0x1ae0a3842e803b 0x17642e4815d09d9 0x2841cc82a30c0e 0x78c3a481e70686) (w 0x6fc0f7816300d6 0x38400e81bb036a 0x240fd85c701be 0x72c12384ce803b))))) (q (q (q (q (w 0x1d6c01681bb036a 0x7406982310466 0x240a881fb0b8e 0xb63b583de803b) (w 0x195c22f84930001 0x15a4024844f08d6 0x15dc27d85790982 0x15cc2b385610ae2)) (q (w 0xf2a000c16301ba 0xcd421c401d803a 0xbac0c781628093 0x27e0da80388117) (w 0x132c11a82070649 0x6ec01c40a58462 0x81c3b58284814f 0xae41c1835a816b))) (q (q (w 0x33405b80af0362 0x7ec0c1862703ca 0x2400e836b0183 0x7406080a28197) (w 0xcfa065c0cb0012 0xb1c064870b06fe 0x32610d83e50332 0x8cc06981410271)) (q (w 0xdac069c1fb0c4e 0x544004801d0196 0x58c0de808a81d3 0x3ae0da83f08117) (w 0x3ac05281bb0865 0x32c06983a70d02 0x3a4004801d02a2 0x1741dd401d8972)))) (q (q (q (w 0x10a4117828f00ca 0xa8401681ef03da 0x7ec2e380b50112 0x44413383b680bb) (w 0xffc05b80af0cda 0x1b5431381e5006e 0x2240fd805d0306 0x19607082d30026)) (q (w 0x544004801d06d6 0x32e18082e8814b 0x3a60fd85c70396 0x32a052c4310149) (w 0x3f2065c1fb0b8e 0xe9406580f900e6 0xe8c0fd85c709ce 0x22405280a30197))) (q (q (w 0x28e0a88009003a 0xba40c0804b08a1 0x29604481af035a 0x17c319879b02c9) (w 0x62c002800b00b6 0x6b41698013014a 0x51405a8089037e 0x16c10d835480b7)) (q (w 0x28c0df8145035e 0x224004815101c2 0x52c390405b803a 0x7ec0f782310466) (w 0x6ec13c40a381d6 0x22406c834f0f46 0x3d4132805481eb 0x22406a80d90146)))))) (q (q (q (q (q (w 0x34c1d580e880ab 0x19b2051c0eb0112 0x3640188279052e 0x8ca069c08901aa) (w 0xf34106842702e6 0x6c15981b1017a 0x364018866d00de 0x34c0dd808901aa)) (q (w 0xadc17281168037 0x22402a80a30036 0x6e06981bd0376 0x34c0dd83a5069d) (w 0x109c061832e8063 0x95c1a38653073a 0xc403983eb0692 0x6c34080cb01e2))) (q (q (w 0x6ec04480d501d6 0x16c06981bf01a6 0x260a88009003a 0xeb400dc38b0bc9) (w 0xa7c21a85b7011e 0x18542f183fd094e 0xc61d88796803b 0xf74018801d0bd5)) (q (w 0x17a400ec5eb0bda 0x2407085c5027e 0x15aa02ac0090bce 0x154021805b81ba) (w 0x9f202ac00902a2 0x114c14a827708e6 0x16dc12f82d908b6 0x1fc28785c5074e)))) (q (q (q (w 0x179403680cd010a 0x9f4252406f8746 0xb52039c5b70ba2 0x2c1a540a388ae) (w 0x36c05182a50156 0x16dc12f8073016e 0x179419a85c5074e 0x178c1d1806f0bd2)) (q (w 0x17a41ee805b0012 0x17ac1d280090bda 0x242e280e1027e 0x45402d406f80aa) (w 0x240a8805500de 0xba406681e680ab 0x244016814b0702 0xb605a81fb03de))) (q (q (w 0x6cc31b80310c29 0x7ec0f78389005a 0x2d4070813f0bd6 0x240a8805b0bce) (w 0x1be0dd8090805b 0x3f427380bf0391 0xb41d1805b03f6 0x2402a85c502a2)) (q (w 0x1ce1d68796805b 0x15401680c100b5 0x12dc037402d8012 0x1c9c0f2806b028e) (w 0x1560fd81ef0b8e 0xe8c037c3ad0f31 0xdec0a9834c8147 0x2cc22840bd866a))))) (q (q (q (q (w 0x1a241ab80870f6a 0x120405e85e3037e 0xd841dc848908f2 0xc742f383270716) (w 0x17a42f685a1037e 0x16c00485e502a2 0x28a043c009005a 0xa62043c0870012)) (q (w 0x8c1db86d10056 0xba40d7843d0296 0x33c27480af0166 0x7642d08069019a) (w 0x16c0a281bf0122 0xb40438145016a 0x179c039800902a2 0x240168087028a))) (q (q (w 0xae08a80428047 0xac021c00900b5 0x322015c1510046 0x1a24011802b00f6) (w 0x2f2011c02d037e 0x23c24484790902 0x1a84274402b8716 0x16dc173806d01aa)) (q (w 0x121c24f825f0cae 0x17142e882ab0c3e 0x76400c808b0bd2 0xf7402d85e70bd6) (w 0x662f585e90bda 0x76004801d0bcd 0x72016c2790879 0x2cc016401d82c6)))) (q (q (q (w 0x7403c81bd01aa 0x642f185e90b42 0x2402d80090046 0x760da80268033) (w 0x16c26686990392 0x6601180190012 0xb2a013c335032d 0x42016c1f703ea)) (q (w 0x4040638007001a 0x1a241fd81f50636 0xa1a003c149037e 0xe52008c0fb024a) (w 0x6fc11a801102a2 0x103a034c0190046 0x6fc0c8819b02da 0xa1c1b4828a80e7))) (q (q (w 0x1c008806900e6 0x640df875b046a 0x72200cc02302a2 0x82c11a8009055a) (w 0x64075823103f6 0xd0c3ac40698046 0x7bc1ef839700d6 0x8cc02180738b8e)) (q (w 0x8c07580690376 0x82c0e4407b8032 0x2403481bb00f6 0x1a6011801901d6) (w 0x1a434084cd0391 0x8c00c80eb0012 0x15c08e837880d3 0x1d6c11a81fb0416))))))) (q (q (q (q (q (q (w 0x3ac03481bf0d12 0x1b6200cc0230032 0x5041e940698046 0x1eea03dc1830c4e) (w 0x15cc31c85710762 0x159c08f85750af2 0xeb43dd408781ba 0x3742bd8575010e)) (q (w 0x8c40d981bd00f6 0x1ee00c80230466 0x8cc0da816f0071 0x1a403d82cf0462) (w 0x1a600c802302a2 0x894021819306b9 0x1ee0a8801900d2 0x10c0c181f707a5))) (q (q (w 0x1a4011807b046a 0x3742ba40438032 0x1ee004856a80d3 0x6ec11881fb00b5) (w 0x21e00480230086 0x189c119814109a1 0x16c045c0eb03f6 0x10c0048019010e)) (q (w 0x243cc40198046 0x5ac37e4023875a 0x76c06881668087 0x41402b81ab035e) (w 0x10c11780fb0dfa 0x187a021c1bb0032 0x78202bc08f091a 0xb7c0f34087834e)))) (q (q (q (w 0x6e40668086811f 0x532043c08f0216 0xf5c0438041008a 0x21e11583b502b6) (w 0x21c000c0010ad5 0x38406f819f01ba 0x92c0c080ee810f 0x33c022803d03c2)) (q (w 0xf6096814f0082 0x1160d983110391 0x11401e80dd0001 0x67c0438285045e) (w 0x20400c86fd0086 0x15a000c0e101be 0x17942f1838b07ba 0x1162f685e90bce))) (q (q (w 0x1ac40ab81330f69 0x37431480b70e92 0x85a022c163008a 0x6a409980b900fa) (w 0x9a4148868703ca 0x11bc22185ff0162 0x38c117816908da 0x15c17d833280af)) (q (w 0x15e13180e30c52 0x2e432d807d0351 0xd0c0f281e30522 0x15c2f081c90ad6) (w 0x37437e822f02d2 0x8bc0008043008a 0x11631280190dfa 0x6cc11e803d05c1))))) (q (q (q (q (w 0x79c09682e0807b 0xf406e8629015a 0x10341a082f6807b 0xf202bc3750a3e) (w 0xf60de822b036a 0x15ac0bb812d03c5 0x185419a80dd061e 0x179c2f285e307ba)) (q (w 0xf40e485ed0bd2 0x11431281b50366 0x6437e80430002 0x600c86fd0766) (w 0x201ec0dd0c55 0x600c86fd075e 0xbdc1ba84af0a3d 0x7ac0fa81f70392))) (q (q (w 0x384022c03d02c6 0x6000804301be 0x12cc2ff861f0399 0x10341c582f30836) (w 0x14241ba851f0956 0x7ac0fa81f70832 0x6413980008087 0x37411e856a8003)) (q (w 0xb7402b81c880fb 0x5ac11881b3036a 0x10c016408782d2 0xb60b58087075e) (w 0x6ec0e480570595 0x8cc11a81f70366 0x1dea016c02d098a 0xdd415a84b305de)))) (q (q (q (w 0x12ac0e480b10596 0x5ac0fa83af0cba 0x6f411a82310722 0xb60ec86fd005a) (w 0xebc25586390831 0x5a416281630c7e 0x6cc0da812305ba 0x7e411882330e46)) (q (w 0x411083b3005a 0x27a016c0190dfa 0x8c2021c16902d6 0x1160b58043008a) (w 0x6f411880990421 0x1f2022c169008a 0x11411a81b3037a 0x8c41028038808b))) (q (q (w 0x5a40b580450086 0x8d410480a68073 0x11401c84c50466 0x400c86fd005a) (w 0x1cd2000c01904e6 0x7cc196804d0522 0x26a016c1830dfa 0x64016875701ba)) (q (w 0xcdc37c40018002 0xcfc0c1832d0752 0x64139402d8746 0x185401540018002) (w 0x178c2f585ed0bca 0x1d5c00485e90bce 0x1b7c004806f0057 0x132015c02b075a)))))) (q (q (q (q (q (w 0xe60c1833f09ce 0xe41b883d300b1 0x682015c02b0306 0x6bc158810b0082) (w 0x2240ce80250302 0xac00082d30026 0x37403d87568057 0xe406e80968073)) (q (w 0x242f340438056 0x10c03440458eae 0x8c3ab402b8056 0xac00480308047) (w 0x11401583b10df6 0xe9c015c02b0766 0x174413e83068063 0x126403b84670102))) (q (q (w 0x68427483c3006a 0x484152851901de 0x136c0d6801f02e2 0x7643d381af09ca) (w 0x178416980130112 0x178c1d185e5066a 0x17a41ee8031004a 0x384000802b0012)) (q (w 0x242f640138eae 0x4e06f80130a7e 0x4c018c02501a5 0x17aa000c0390002) (w 0xe94000853d0012 0xb401c40018056 0xac1d280010056 0x18da000c02b0752)))) (q (q (q (w 0x6cc0de84bd05e6 0x7bc1ef874d0712 0xd8c0fd84e700ce 0x14ac37b853d0a72) (w 0x6429a80010032 0x4c11580a48027 0x6ec268402b8002 0xa240158091050a)) (q (w 0x40fd801300ba 0x8c40dd80728027 0x7ec0098233003a 0x19406040138002) (w 0xeb409c80f90116 0x189c0bf81e5006e 0x40fd80130306 0x13440da83228027))) (q (q (w 0xae0fd832b01fa 0x3b404280cb0181 0xf6401b82430a2a 0x189c045833f03ca) (w 0xcac01583a30306 0x4e00081fb0026 0x15403580cf029d 0x24414281bb03de)) (q (w 0x6a2015c1fb0b8e 0xd0c0fe8291019a 0x8ac0b4816b07be 0x40fd85c70056) (w 0x741ef402b8026 0xebc0fd802b0466 0x134200ec0010026 0xfb40b0812d0e0e))))) (q (q (q (q (w 0xebc0c18627067e 0x7ec00983a9003a 0x7601c80138002 0x72009c0130079) (w 0x1d5a009c0130752 0x4c1d580650032 0x22a00cc0390002 0x8cc11883df0376)) (q (w 0x6401c80eb03f6 0xecc00080130756 0x600983a50026 0x18b2009c1810105) (w 0xa9c00086fd0432 0xa0c14083b68033 0xae42118314803b 0x7a419f803b0dce))) (q (q (w 0x11fa015c61b03ca 0xaa016c1e70402 0x4bc23f402b8306 0x2c015402d805a) (w 0x7940c080ec8057 0xe9c35e403583ce 0xe610c86ea806f 0xe201ec3a70031)) (q (w 0x401b803d0752 0x19ac31940198032 0xec0058472806f 0xe63588749006a) (w 0xda01ac76d0069 0xa0c2394037853a 0xaf4365403d8016 0xcfa021c0050f3a)))) (q (q (q (w 0x2ec2394045875a 0x136140800b8016 0x179a02ac36f0e81 0xdbc26e401b8036) (w 0x6c2f64057824e 0x1d0c135835e8037 0x1e2c0b3405986da 0x104202ec1330176)) (q (w 0x574175809d00a6 0x364050804b0b06 0x1d40d7866b01b6 0x18427080dd0abe) (w 0x6040e2405380f2 0x19627c862080c3 0xc52033c07f0445 0xac15c8213018a))) (q (q (w 0xae3a38183067e 0x1614034c185032d 0x140403682d3009a 0x164c03c84c300ce) (w 0x2540f481770dae 0x88c06e855f010a 0x164c2c683350d76 0x163c04280950dae)) (q (w 0x3742af822303e2 0x6600c858680d7 0xaa035c1d300d5 0x107a015c33f061a) (w 0x125c25683c905a2 0xdec33b84830902 0x1be06e855f0716 0x165417583db0dc1)))))))) (q (q (q (q (q (q (q (w 0x125c1e382d70786 0x1e4261806d0caa 0xaac0378597005a 0x163419a800b0b0a) (w 0x4bc1d8802b0b26 0xe9c2c882d30076 0x1ac095803301ae 0x19c28081f10b1e)) (q (w 0x88c04280950b16 0x39a039c0dd0abe 0x3741e483c3031a 0xbb4130842c80eb) (w 0x126422e82d705b6 0x1a203ac2ab00ea 0x9ec1848075009e 0x15f427f8589090a))) (q (q (w 0x1e4261819f00da 0x165c016811b0052 0x2c2c282ab00de 0xdec1c784630b16) (w 0x164c19a80730906 0x4bc01980d70056 0x21404a85010076 0xec42c682d300ce)) (q (w 0xe9c2c8806b0256 0x157c11181f10b1e 0x5e4326404f81ba 0x126c031831f00a2) (w 0xf6c31e83c309c2 0xc1403a84250856 0x13c1be838d0632 0x120c1bd8389071e)))) (q (q (q (w 0x165c016811b00e6 0xcd42c282ab00de 0x163401585930016 0x162c1d383b10b22) (w 0xb4c2be84ff0b12 0x1e4261819f00da 0x4ac01481f10b1e 0xcc06b812f0076)) (q (w 0x254033850100d6 0x3742af8223010a 0x50c0ba40298d76 0x1d1c0868109032a) (w 0x3ca015c6d50dae 0xd2c14980338756 0x1284084873f0cd6 0xb4c2c583e10946))) (q (q (w 0xa405b80db0056 0xca027c0dd0abe 0x2dc0018005008e 0x6041a580ee8067) (w 0x14601c814303d2 0x15fc015804f0066 0x157c05b80db05a6 0x142019c02901ba)) (q (w 0x1afc079404f816e 0x14023c0470cd6 0xb4c2bf804f0006 0x157c05b802901b6) (w 0x11c06d404f81ba 0x157c05b80030052 0x16169800501ba 0x6b2023c34b0a01))))) (q (q (q (q (w 0x65425080190386 0x1401c80470302 0xa406d82d3009e 0x1606e855f016e) (w 0x1b5436b815f00c9 0x36c01980050306 0xa406e855f016e 0x140388674800b)) (q (w 0x3742af80b701b6 0xebc05540338052 0x10409d803300be 0x1433a867d01b6) (w 0x3742af80b70052 0x6433a40058b0a 0xfec1b38581076a 0x36c03080648033))) (q (q (w 0x161c01480dd0abe 0x1182019c1d30cea 0x13840ae836700a6 0x19d401980a10152) (w 0x141e080dd0abe 0xed42c040338b0e 0x16541078032808f 0x42402c40198032)) (q (w 0x194087802a8067 0x157c33a86d50306 0xcfc15c402b81ba 0x36c057810f03e2) (w 0x19d40c186d50056 0x14181802905a6 0x164c36480dd0abe 0x1460e3804f8032)))) (q (q (q (w 0x1b5415c810f0089 0xb4c05780510306 0x3742af80050606 0x642c9804f0b02) (w 0xac06d40058052 0x13c2c080050cfa 0x1601480190b26 0x88a00bc031002d)) (q (w 0x6600285830112 0x640d7804b006d 0x940098183002e 0x142c180dd0abe) (w 0x19d2009c5870446 0x160c009819d008e 0xb6a002c367000a 0x2cc01640138ec2))) (q (q (w 0x11143b38476802f 0x340fa82848033 0x3740ff856b0212 0x1c11a400d8bc2) (w 0x79a003c1bf0eb6 0xf52012c2030152 0xfe41b9825104ea 0x1682014c17d0306)) (q (w 0x52015c19705e2 0xb61d783b30092 0x604077829b0b41 0xde18984dc8063) (w 0xc42d583a508d2 0xc60c1818101de 0xae07781770055 0xac2cf866f062d)))))) (q (q (q (q (q (w 0xeb421c8015066a 0x1b401885990762 0x90412181830876 0x5ec11b818101de) (w 0xaac00983c8802b 0x10e412f87790a1a 0x1b40bb83b3005a 0x5ec07782410486)) (q (w 0x60421d83b50a0e 0x178a009c0150306 0xb3416340158d06 0x17140cb85d08057) (w 0xafc208402d8bd2 0x59a018c2c30576 0x4a022c7c907c6 0x8641394013810a))) (q (q (w 0x641d48037000a 0x660c181a502fa 0x14dc29a80270a59 0x12013c53b0a56) (w 0x12601380478432 0x8422483a3092a 0x79c01286dd074e 0xbac0a2808900da)) (q (w 0xe9401c80488043 0x1aac01081db026e 0xdbc02a840f05d6 0x6400b814501f2) (w 0x1a241d480890166 0x1b40c0818302ee 0x4c00181a7034a 0x8601d82988033)))) (q (q (q (w 0x242f480150059 0x1b41da8027008e 0x9e04481770306 0x122a016c4c9002d) (w 0x179c2f6801b03d6 0xa40088009045e 0x60c0938689005a 0x11c00c8013034a)) (q (w 0x14ba008c02705d6 0x4425e852b05e2 0xed403c8089004e 0x69422c40118762) (w 0xeda00dc0130166 0x60400380d1008a 0x3c0d381a502fa 0xc00d80330032))) (q (q (w 0x2240c181ed0026 0x7ec0ea83b6804f 0x2cc00c800f004e 0x4c001801b0066) (w 0x6e044818303da 0x4400d80470dbd 0x9407240278032 0x524123812507f2)) (q (w 0x11540b38035004b 0x6c01381330082 0x69c0d2817d0306 0x2cc03c800f0006) (w 0x104a007c0110026 0xd2412c834505fe 0x2240d2800f04a6 0x11c29c400f80f2))))) (q (q (q (q (w 0x1410c87028023 0x3c1d780230022 0x1a2400d40058032 0x134059803d034a) (w 0x4c00281830112 0xc40158494801f 0x1a2400e8059002e 0x69c0d2817d0302)) (q (w 0x7b403c80190006 0x13400580b3007a 0x4c00281830112 0x2c012805c8017) (w 0xd2c06b800f0d12 0x2cc002803903b6 0x6040c1808900f2 0x4c00181a502fa))) (q (q (w 0x70c1b783f88007 0x6bc1f0808c800b 0x60c12381c3000a 0xca2002c00302fa) (w 0x3e1da800b8752 0x87c294821f036d 0xc6438d400f801e 0x52c1e4842b0932)) (q (w 0x23400a85c50556 0x174411780370bd2 0x60c1d88043003e 0x13a41d680b703ba) (w 0x6bc0bb85b70ad6 0xfec3d280dd035a 0x460508001037e 0x374008808509d1)))) (q (q (q (w 0x1d6c0fd80068023 0x1b5c1378020800f 0x72409083f9082a 0x7ec0fb81f5001a) (w 0x400381bf0452 0x3442db850f03ca 0x15ac00181ab000e 0x374042807f0112)) (q (w 0x360088001037e 0xa5c2b581810c9d 0x4400680db035a 0x2406e8001037e) (w 0xe9c01f4009808e 0xbc00485490d3e 0x361da8009801e 0x26006800b0011))) (q (q (w 0x6b41c881050685 0xa441c2400b835e 0xc0d581050216 0x6fc34483910016) (w 0x6ac00181ae8017 0x3614e80088007 0x15a007c29f0011 0x342f3401187ea)) (q (w 0x14441df400f801e 0x6fc12783a50742 0x4e000800f028a 0x1102005c00b0001) (w 0x24c20780130592 0x6b400580110ea6 0x1c00f83a3000a 0xfec3d2800301fe))))))) (q (w 0x3c0008145037e 0x1d5a000c00d00b6 0xa740ff4003808e 0x608180010012) (w 0x81030005 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h31 h55 h59 h61 h79 h95 h111 h112 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s1868745 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1535,(R (R Z3094 u59 59) u64 64),Z4157⟩,⟨(R u79 Z551 79),Z1893,Z3801,(R u79 Z551 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2275 u112 112),Z3988,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1273,(R u119 Z2730 119),Z4067,Z1273⟩⟩,⟨⟨(R u65 Z129 65),Z1606,Z3221,(R u65 Z129 65)⟩,⟨Z618,(R u40 (R u8 Z2026 8) 40),Z3859,Z618⟩,⟨(R u82 Z1000 82),Z2339,Z4017,(R u82 Z1000 82)⟩,⟨(R u31 Z1342 31),Z2804,(R Z4086 u112 112),(R u31 Z1342 31)⟩⟩,⟨⟨(R u79 Z340 79),(R u98 (R u65 Z1692 65) 98),Z3496,(R u79 Z340 79)⟩,⟨Z701,(R u98 Z2148 98),Z3924,Z701⟩,⟨(R u82 Z1103 82),(R u34 (R u18 Z2561 18) 34),Z4034,(R u82 Z1103 82)⟩,⟨Z1428,Z2912,Z4112,Z1428⟩⟩,⟨⟨Z455,Z1766,Z3735,Z455⟩,⟨(R u79 Z809 79),Z2205,Z3946,(R u79 Z809 79)⟩,⟨(R u119 Z1168 119),Z2647,Z4051,(R u119 Z1168 119)⟩,⟨(R Z1494 u95 95),Z2978,(R Z4134 u112 112),(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1540,Z3113,Z4163⟩,⟨(R u79 Z557 79),Z1903,Z3826,(R u79 Z557 79)⟩,⟨Z952,(R (R Z2299 u47 47) u61 61),Z3996,Z952⟩,⟨Z1285,Z2753,Z4071,Z1285⟩⟩,⟨⟨Z194,Z1646,(R (R Z3226 u125 125) u128 128),Z194⟩,⟨(R u79 Z647 79),Z2074,Z3863,(R u79 Z647 79)⟩,⟨(R Z1021 u68 68),Z2363,Z4022,(R Z1021 u68 68)⟩,⟨(R Z1388 u95 95),(R u127 (R u119 Z2841 119) 127),Z4095,(R Z1388 u95 95)⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1730 98),Z3619,(R u79 Z346 79)⟩,⟨Z721,(R u98 Z2157 98),Z3929,Z721⟩,⟨(R u82 Z1113 82),(R u98 (R u82 Z2587 82) 98),Z4038,(R u82 Z1113 82)⟩,⟨Z1433,(R (R Z2938 u59 59) u61 61),Z4120,Z1433⟩⟩,⟨⟨(R Z509 u66 66),Z1792,Z3756,(R Z509 u66 66)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2222 u111 111) u123 123),(R Z3952 u112 112),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1210,Z2678,Z4055,Z1210⟩,⟨(R (R Z1499 u95 95) u125 125),Z2995,(R Z4138 u112 112),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1551,(R (R Z3120 u123 123) u128 128),(R u65 Z31 65)⟩,⟨Z597,(R Z1955 u104 104),Z3830,Z597⟩,⟨Z963,Z2311,Z4004,Z963⟩,⟨(R u82 Z1319 82),Z2761,Z4075,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1655 u95 95) u128 128),Z3328,(R u65 Z231 65)⟩,⟨(R u79 Z657 79),Z2093,Z3875,(R u79 Z657 79)⟩,⟨Z1058,(R Z2381 u112 112),Z4026,Z1058⟩,⟨(R (R Z1393 u95 95) u123 123),(R u127 (R u119 Z2849 119) 127),Z4102,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z429,(R u98 Z1736 98),Z3683,Z429⟩,⟨(R u79 Z755 79),(R u98 Z2163 98),Z3934,(R u79 Z755 79)⟩,⟨Z1129,(R (R Z2620 u55 55) u59 59),Z4042,Z1129⟩,⟨Z1440,(R (R Z2959 u123 123) u125 125),(R Z4124 u112 112),Z1440⟩⟩,⟨⟨Z522,(R u98 Z1827 98),Z3762,Z522⟩,⟨(R u82 (R u65 Z866 65) 82),Z2230,Z3960,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1226,Z2693,Z4059,Z1226⟩,⟨Z1519,Z3004,Z4144,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u63 (R u31 Z1562 31) 63),(R (R Z3198 u61 61) u64 64),(R u65 Z125 65)⟩,⟨(R Z612 u68 68),(R (R Z2006 u104 104) u111 111),Z3840,(R Z612 u68 68)⟩,⟨Z967,Z2329,Z4010,Z967⟩,⟨(R u82 Z1331 82),Z2794,Z4080,(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1666 1) 34),Z3410,(R u65 Z238 65)⟩,⟨Z663,Z2112,Z3918,Z663⟩,⟨Z1072,Z2537,Z4030,Z1072⟩,⟨Z1424,(R (R (R Z2881 u24 24) u55 55) u64 64),Z4107,Z1424⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1742 98),Z3719,(R u65 Z447 65)⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R (R Z2195 u47 47) u59 59),Z3942,(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨Z1158,(R u119 Z2632 119),Z4047,Z1158⟩,⟨Z1447,(R (R Z2964 u123 123) u125 125),Z4129,Z1447⟩⟩,⟨⟨(R u79 Z544 79),Z1854,Z3784,(R u79 Z544 79)⟩,⟨(R u82 Z906 82),Z2257,Z3984,(R u82 Z906 82)⟩,⟨Z1245,Z2700,Z4063,Z1245⟩,⟨Z1529,Z3017,Z4152,Z1529⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1536,(R (R Z3096 u59 59) u64 64),Z4158⟩,⟨Z554,Z1898,Z3805,Z554⟩,⟨Z917,Z2276,Z3992,Z917⟩,⟨Z1274,(R u119 Z2739 119),Z4068,Z1274⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1632 u16 16) u24 24) u64 64),Z3222,(R u65 Z130 65)⟩,⟨Z628,(R u40 (R u8 Z2031 8) 40),Z3860,Z628⟩,⟨(R u82 Z1007 82),Z2345,Z4018,(R u82 Z1007 82)⟩,⟨Z1369,(R u127 (R u119 Z2834 119) 127),Z4090,Z1369⟩⟩,⟨⟨(R u79 Z341 79),(R u98 (R u65 Z1694 65) 98),Z3543,(R u79 Z341 79)⟩,⟨Z707,(R u98 Z2151 98),Z3925,Z707⟩,⟨(R u82 Z1107 82),(R u98 (R u82 Z2577 82) 98),Z4035,(R u82 Z1107 82)⟩,⟨Z1429,(R (R Z2933 u59 59) u61 61),Z4113,Z1429⟩⟩,⟨⟨Z460,Z1781,Z3737,Z460⟩,⟨Z815,(R (R Z2217 u111 111) u123 123),Z3948,Z815⟩,⟨(R u119 Z1171 119),Z2652,Z4052,(R u119 Z1171 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2989,(R Z4135 u112 112),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1541,Z3117,Z4164⟩,⟨Z558,Z1904,Z3827,Z558⟩,⟨Z960,(R (R Z2300 u47 47) u61 61),Z3997,Z960⟩,⟨Z1286,Z2755,Z4072,Z1286⟩⟩,⟨⟨(R u1 Z212 1),Z1649,(R (R Z3227 u125 125) u128 128),(R u1 Z212 1)⟩,⟨(R u79 Z648 79),Z2076,Z3866,(R u79 Z648 79)⟩,⟨Z1023,Z2364,Z4023,Z1023⟩,⟨(R (R Z1389 u95 95) u123 123),(R u127 (R u119 Z2843 119) 127),Z4096,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z349 u72 72),(R u98 Z1731 98),Z3620,(R Z349 u72 72)⟩,⟨Z722,(R u98 Z2158 98),Z3930,Z722⟩,⟨(R u82 Z1115 82),Z2598,Z4039,(R u82 Z1115 82)⟩,⟨Z1437,Z2947,Z4121,Z1437⟩⟩,⟨⟨(R Z510 u66 66),Z1794,Z3758,(R Z510 u66 66)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2223,Z3954,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1213,Z2681,(R Z4056 u112 112),Z1213⟩,⟨Z1500,Z2997,(R Z4139 u112 112),Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1552,(R Z3121 u123 123),(R u65 Z32 65)⟩,⟨Z598,Z1958,Z3833,Z598⟩,⟨Z964,(R (R Z2325 u111 111) u125 125),Z4006,Z964⟩,⟨(R u82 Z1323 82),Z2767,Z4076,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1656 u95 95) u128 128),Z3333,(R u65 Z232 65)⟩,⟨(R u79 Z658 79),Z2102,Z3876,(R u79 Z658 79)⟩,⟨Z1063,(R (R (R Z2458 u16 16) u47 47) u64 64),Z4027,Z1063⟩,⟨Z1394,(R u127 (R u119 Z2850 119) 127),Z4103,Z1394⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1737 98),Z3684,(R u65 Z437 65)⟩,⟨(R (R u79 Z771 79) u95 95),Z2170,Z3936,(R (R u79 Z771 79) u95 95)⟩,⟨(R u31 Z1140 31),(R u119 Z2621 119),Z4043,(R u31 Z1140 31)⟩,⟨Z1442,(R (R Z2960 u123 123) u125 125),Z4125,Z1442⟩⟩,⟨⟨(R u79 Z539 79),(R u98 Z1828 98),Z3763,(R u79 Z539 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2233,Z3981,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1231 u72 72),Z2696,Z4060,(R Z1231 u72 72)⟩,⟨Z1520,Z3013,Z4146,Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u63 (R u31 Z1566 31) 63),(R (R Z3199 u61 61) u64 64),(R u65 Z126 65)⟩,⟨(R Z613 u68 68),(R u40 Z2019 40),Z3841,(R Z613 u68 68)⟩,⟨Z970,Z2332,Z4012,Z970⟩,⟨(R u82 Z1332 82),Z2799,Z4082,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1668 1) 34),Z3439,(R u65 Z239 65)⟩,⟨Z664,Z2114,Z3921,Z664⟩,⟨Z1074,Z2538,Z4031,Z1074⟩,⟨Z1425,(R u119 Z2889 119),Z4109,Z1425⟩⟩,⟨⟨(R u65 Z449 65),(R u98 (R Z1745 u66 66) 98),Z3721,(R u65 Z449 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z2196 u47 47) u59 59),Z3943,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u119 Z1159 119),(R u119 Z2633 119),Z4048,(R u119 Z1159 119)⟩,⟨Z1478,Z2965,Z4130,Z1478⟩⟩,⟨⟨(R u79 Z545 79),Z1860,Z3786,(R u79 Z545 79)⟩,⟨(R u82 Z907 82),Z2259,Z3985,(R u82 Z907 82)⟩,⟨Z1256,(R (R Z2722 u55 55) u61 61),Z4064,Z1256⟩,⟨Z1530,Z3071,Z4154,Z1530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1538,Z3111,Z4159⟩,⟨(R u79 Z555 79),Z1900,Z3806,(R u79 Z555 79)⟩,⟨Z948,Z2285,Z3993,Z948⟩,⟨Z1277,Z2745,Z4069,Z1277⟩⟩,⟨⟨(R Z139 u68 68),Z1643,(R (R Z3224 u125 125) u128 128),(R Z139 u68 68)⟩,⟨(R u79 Z645 79),Z2064,Z3861,(R u79 Z645 79)⟩,⟨(R u82 Z1009 82),Z2361,Z4019,(R u82 Z1009 82)⟩,⟨Z1370,(R u127 (R u119 Z2837 119) 127),Z4092,Z1370⟩⟩,⟨⟨(R u79 Z343 79),(R u98 (R u65 Z1695 65) 98),Z3553,(R u79 Z343 79)⟩,⟨Z713,(R u98 Z2152 98),Z3927,Z713⟩,⟨(R u82 Z1108 82),(R u98 (R u82 Z2583 82) 98),Z4036,(R u82 Z1108 82)⟩,⟨Z1430,(R (R Z2934 u59 59) u61 61),(R Z4115 u112 112),Z1430⟩⟩,⟨⟨Z471,Z1789,Z3738,Z471⟩,⟨(R (R Z829 u72 72) u112 112),(R (R Z2219 u111 111) u123 123),Z3949,(R (R Z829 u72 72) u112 112)⟩,⟨(R u119 Z1174 119),Z2656,Z4053,(R u119 Z1174 119)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2992,(R Z4136 u112 112),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1542,(R (R Z3118 u123 123) u128 128),Z4166⟩,⟨Z562,(R u98 Z1936 98),Z3828,Z562⟩,⟨Z961,(R (R Z2302 u47 47) u61 61),Z3998,Z961⟩,⟨(R u18 Z1297 18),Z2756,Z4073,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1653 u95 95),Z3317,(R u65 Z221 65)⟩,⟨Z654,Z2077,Z3873,Z654⟩,⟨Z1051,Z2365,Z4024,Z1051⟩,⟨(R (R Z1390 u95 95) u123 123),(R u127 (R u119 Z2846 119) 127),Z4098,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1732 98),Z3632,(R u1 Z417 1)⟩,⟨(R u79 Z751 79),(R u98 Z2160 98),(R Z3931 u112 112),(R u79 Z751 79)⟩,⟨(R u82 Z1120 82),(R (R Z2616 u55 55) u59 59),Z4040,(R u82 Z1120 82)⟩,⟨Z1438,Z2948,Z4122,Z1438⟩⟩,⟨⟨Z512,Z1795,Z3759,Z512⟩,⟨(R u82 (R u65 Z862 65) 82),Z2227,Z3957,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1217,Z2682,Z4057,Z1217⟩,⟨Z1510,Z2998,(R Z4140 u112 112),Z1510⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u63 (R u31 Z1557 31) 63),(R (R Z3122 u123 123) u128 128),(R (R u65 Z34 65) u66 66)⟩,⟨Z603,(R (R (R Z1984 u7 7) u47 47) u55 55),Z3835,Z603⟩,⟨Z965,(R (R Z2326 u111 111) u125 125),Z4008,Z965⟩,⟨(R u82 Z1325 82),Z2768,Z4077,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1657 u95 95) u128 128),Z3335,(R u65 Z233 65)⟩,⟨(R u79 Z659 79),Z2103,Z3879,(R u79 Z659 79)⟩,⟨Z1064,Z2499,Z4028,Z1064⟩,⟨Z1421,(R u127 (R u119 Z2852 119) 127),Z4104,Z1421⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1739 98),Z3716,(R u65 Z443 65)⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R (R Z2191 u47 47) u59 59),Z3938,(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨(R (R (R Z1152 u7 7) u24 24) u55 55),(R u119 Z2626 119),Z4045,(R (R (R Z1152 u7 7) u24 24) u55 55)⟩,⟨Z1444,(R (R Z2961 u123 123) u125 125),Z4126,Z1444⟩⟩,⟨⟨Z541,(R u98 Z1839 98),Z3764,Z541⟩,⟨(R u82 Z901 82),Z2235,Z3982,(R u82 Z901 82)⟩,⟨(R Z1234 u72 72),Z2697,Z4061,(R Z1234 u72 72)⟩,⟨Z1527,Z3015,Z4148,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u63 (R u31 Z1568 31) 63),(R (R Z3200 u61 61) u64 64),(R u65 Z127 65)⟩,⟨(R Z615 u68 68),(R u40 (R u8 Z2020 8) 40),Z3847,(R Z615 u68 68)⟩,⟨(R u82 Z997 82),Z2333,Z4014,(R u82 Z997 82)⟩,⟨(R u82 Z1334 82),Z2800,Z4083,(R u82 Z1334 82)⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),(R u34 (R u1 Z1669 1) 34),Z3488,(R (R Z295 u66 66) u72 72)⟩,⟨Z669,Z2115,Z3922,Z669⟩,⟨Z1075,Z2539,Z4032,Z1075⟩,⟨Z1426,(R u119 Z2892 119),Z4110,Z1426⟩⟩,⟨⟨(R u65 Z450 65),Z1746,Z3722,(R u65 Z450 65)⟩,⟨(R u79 Z804 79),Z2198,Z3944,(R u79 Z804 79)⟩,⟨Z1161,(R u119 Z2639 119),Z4049,Z1161⟩,⟨Z1479,Z2966,Z4131,Z1479⟩⟩,⟨⟨Z546,Z1866,Z3787,Z546⟩,⟨(R u82 Z910 82),Z2265,Z3986,(R u82 Z910 82)⟩,⟨Z1262,(R (R Z2726 u55 55) u61 61),Z4065,Z1262⟩,⟨Z1533,(R (R Z3092 u59 59) u64 64),Z4155,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1539,Z3112,Z4162⟩,⟨(R u79 Z556 79),Z1901,Z3823,(R u79 Z556 79)⟩,⟨Z951,(R (R Z2297 u47 47) u61 61),Z3994,Z951⟩,⟨Z1280,(R Z2751 u125 125),(R Z4070 u112 112),Z1280⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),Z1644,(R (R Z3225 u125 125) u128 128),(R u8 (R u4 Z158 4) 8)⟩,⟨(R u79 Z646 79),Z2065,Z3862,(R u79 Z646 79)⟩,⟨(R u82 Z1011 82),Z2362,Z4021,(R u82 Z1011 82)⟩,⟨Z1381,(R u127 (R u119 Z2840 119) 127),Z4094,Z1381⟩⟩,⟨⟨(R u79 Z344 79),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3560,(R u79 Z344 79)⟩,⟨Z718,(R u98 Z2154 98),Z3928,Z718⟩,⟨(R u82 Z1109 82),(R u98 (R u82 Z2586 82) 98),Z4037,(R u82 Z1109 82)⟩,⟨Z1432,(R (R Z2935 u59 59) u61 61),Z4117,Z1432⟩⟩,⟨⟨Z472,Z1790,Z3739,Z472⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2221 u111 111) u123 123),Z3951,(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1176 u95 95),Z2665,Z4054,(R Z1176 u95 95)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2994,(R Z4137 u112 112),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1549,(R (R Z3119 u123 123) u128 128),Z4167⟩,⟨(R Z588 u16 16),(R u98 Z1948 98),Z3829,(R Z588 u16 16)⟩,⟨Z962,Z2309,(R Z4000 u112 112),Z962⟩,⟨(R u82 Z1316 82),Z2757,Z4074,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1654 u95 95) u128 128),Z3325,(R u65 Z225 65)⟩,⟨(R u79 Z656 79),Z2091,Z3874,(R u79 Z656 79)⟩,⟨Z1057,(R Z2377 u112 112),(R Z4025 u112 112),Z1057⟩,⟨(R (R Z1392 u95 95) u123 123),(R u127 (R u119 Z2847 119) 127),Z4100,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1735 98),Z3641,(R u1 Z423 1)⟩,⟨(R u79 Z752 79),(R u98 Z2161 98),Z3933,(R u79 Z752 79)⟩,⟨Z1126,(R (R Z2619 u55 55) u59 59),(R Z4041 u112 112),Z1126⟩,⟨Z1439,Z2958,Z4123,Z1439⟩⟩,⟨⟨Z521,Z1796,Z3760,Z521⟩,⟨(R u82 (R u65 Z864 65) 82),Z2229,Z3959,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1223,Z2691,Z4058,Z1223⟩,⟨Z1516,Z3003,Z4142,Z1516⟩⟩⟩,⟨⟨⟨Z88,(R u63 (R u31 Z1560 31) 63),Z3177,Z88⟩,⟨Z610,(R u119 Z2003 119),Z3837,Z610⟩,⟨Z966,(R (R Z2328 u111 111) u125 125),Z4009,Z966⟩,⟨(R u82 Z1329 82),Z2788,Z4078,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 (R u1 Z1663 1) 34),Z3339,(R u65 Z237 65)⟩,⟨(R u79 Z660 79),Z2106,Z3881,(R u79 Z660 79)⟩,⟨Z1069,Z2511,Z4029,Z1069⟩,⟨Z1423,(R u119 Z2855 119),(R Z4105 u112 112),Z1423⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1740 98),Z3718,(R u65 Z446 65)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R (R Z2193 u47 47) u59 59),Z3939,(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨Z1156,(R u119 Z2627 119),Z4046,Z1156⟩,⟨Z1446,(R Z2963 u125 125),Z4127,Z1446⟩⟩,⟨⟨(R u79 Z543 79),Z1852,Z3774,(R u79 Z543 79)⟩,⟨(R u82 Z902 82),Z2242,Z3983,(R u82 Z902 82)⟩,⟨Z1235,Z2699,Z4062,Z1235⟩,⟨Z1528,Z3016,Z4150,Z1528⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u63 (R u31 Z1571 31) 63),(R (R Z3201 u61 61) u64 64),(R u65 Z128 65)⟩,⟨(R Z616 u68 68),(R u40 (R u8 Z2021 8) 40),Z3858,(R Z616 u68 68)⟩,⟨(R u82 Z998 82),Z2336,Z4016,(R u82 Z998 82)⟩,⟨Z1341,Z2802,Z4084,Z1341⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u98 (R u65 Z1689 65) 98),Z3493,(R (R Z296 u66 66) u72 72)⟩,⟨Z699,(R u98 Z2145 98),Z3923,Z699⟩,⟨Z1076,(R u34 (R u18 Z2551 18) 34),Z4033,Z1076⟩,⟨Z1427,(R (R Z2911 u104 104) u128 128),Z4111,Z1427⟩⟩,⟨⟨(R u65 Z452 65),Z1763,Z3733,(R u65 Z452 65)⟩,⟨(R u79 Z806 79),Z2200,Z3945,(R u79 Z806 79)⟩,⟨Z1167,(R Z2644 u123 123),Z4050,Z1167⟩,⟨Z1490,Z2977,Z4132,Z1490⟩⟩,⟨⟨(R u79 Z550 79),Z1867,Z3789,(R u79 Z550 79)⟩,⟨(R u82 Z912 82),(R Z2271 u112 112),Z3987,(R u82 Z912 82)⟩,⟨Z1265,(R u119 Z2727 119),Z4066,Z1265⟩,⟨Z1534,(R (R Z3093 u59 59) u64 64),Z4156,Z1534⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
