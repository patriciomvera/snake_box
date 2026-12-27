import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2570227 : Store4 := (node (node (node (node (node (lf 90119) (lf 1400875) (lf 1663051) (lf 3309861)) (node (lf 3154239495) (lf 97318524526737) (lf 7852499029) (lf 126456051843126)) (node (lf 963870385950048390) (lf 30790016876566) (lf 121510733389981) (lf 963870385950048390)) (node (lf 1812127759) (lf 4362575925) (lf 16175145137) (lf 1812127759))) (node (node (lf 13355835527) (lf 1417261) (lf 13758980237) (lf 3293509)) (node (lf 7674638247921714299016) (lf 1466419) (lf 47834259308566) (lf 131956025983066)) (node (lf 7969822186296669536392) (lf 66524816023607) (lf 128108608643271) (lf 7969822186296669536392)) (node (lf 106113677893777) (lf 35737953509409) (lf 66528306159669) (lf 106113677893777))) (node (node (lf 2885804043) (lf 15906218125) (lf 7583965257) (lf 3309929)) (node (lf 12013756563) (lf 102816619585683) (lf 12691900403601361141784) (lf 12013756563)) (node (lf 120407060603027) (lf 136901614297241) (lf 132506789404873) (lf 120407060603027)) (node (lf 10847144912192706764806) (lf 1745101) (lf 66528238829624) (lf 10847144912192706764806))) (node (node (lf 95117487743115) (lf 96768768655502) (lf 12470512453668838203410) (lf 119856968712216)) (node (lf 5838675991) (lf 12148170901) (lf 50583642390554) (lf 5838675991)) (node (lf 121506572230805) (lf 32989308600346) (lf 1941613) (lf 121506572230805)) (node (lf 1384489) (lf 5973286983) (lf 3162371) (lf 1384489)))) (node (node (node (lf 1204363) (lf 1342104577746755594) (lf 14698520779) (lf 3309863)) (node (lf 96216999387275) (lf 132503030849705) (lf 14295916693) (lf 1523770)) (node (lf 101715094462613) (lf 100617327796375) (lf 121510263619740) (lf 101715094462613)) (node (lf 1745010702) (lf 106115557187757) (lf 63228563054643) (lf 1745010702))) (node (node (lf 7305658333200028598407) (lf 4094042157) (lf 15906611405) (lf 3162451)) (node (lf 1812127763) (lf 32439284424723) (lf 118211661586583) (lf 1982578)) (node (lf 1946378259) (lf 66524279119897) (lf 127558852821190) (lf 1946378259)) (node (lf 1482921) (lf 35737886392352) (lf 8121131061) (lf 1482921))) (node (node (lf 9597722763) (lf 26941189349391) (lf 132505178579089) (lf 3252619)) (node (lf 1220629) (lf 837769598330101906) (lf 119311441666201) (lf 1220629)) (node (lf 120409073868947) (lf 136902151184553) (lf 136904835670185) (lf 120409073868947)) (node (lf 100616656707719) (lf 56630687899719) (lf 16712016057) (lf 100616656707719))) (node (node (lf 112710479126669) (lf 62125695688749) (lf 133605361361107) (lf 100066027552796)) (node (lf 3691175943) (lf 16443187381) (lf 120960977617098) (lf 3691175943)) (node (lf 121506572181645) (lf 103366643826842) (lf 16175177933) (lf 121506572181645)) (node (lf 7046897705) (lf 7047159881) (lf 3260675) (lf 7046897705)))) (node (node (node (lf 4764852231) (lf 102815948431499) (lf 119860459298954) (lf 3244337)) (node (lf 95667176464518) (lf 106114751766673) (lf 16443482325) (lf 1572928)) (node (lf 119309428007063) (lf 828762948696850582) (lf 16309346531) (lf 119309428007063)) (node (lf 4362346525) (lf 106115557138589) (lf 63228495937586) (lf 4362346525))) (node (node (lf 92919001391241) (lf 12684992683) (lf 5436432399) (lf 3244381)) (node (lf 5570453523) (lf 11289668611578937106450) (lf 118761685827734) (lf 136355548954736)) (node (lf 50031738724379) (lf 94298575369917379513745432) (lf 1908841) (lf 50031738724379)) (node (lf 30239724216359) (lf 12953526449) (lf 136355885498580) (lf 30239724216359))) (node (node (lf 10403045515) (lf 26391433527310) (lf 131955422724240) (lf 102264245534736)) (node (lf 99516339658901) (lf 1482805) (lf 1117012018962530504) (lf 99516339658901)) (node (lf 981886983818403986) (lf 1531963) (lf 1117024664621220008) (lf 981886983818403986)) (node (lf 127005875364007) (lf 56630687883271) (lf 7785513052) (lf 127005875364007))) (node (node (lf 918828892453707914) (lf 62126769446959) (lf 133605361344659) (lf 136349911810076)) (node (lf 118207768879251) (lf 9002857885867424759956) (lf 120410617757850) (lf 118207768879251)) (node (lf 8117288054694580748428) (lf 1548349) (lf 1974385) (lf 8117288054694580748428)) (node (lf 15637749927) (lf 13490512009) (lf 3350935) (lf 15637749927)))) (node (node (node (lf 11208302727) (lf 12550791339) (lf 7315628109) (lf 3350935)) (node (lf 97316510998665) (lf 132504104607889) (lf 48934106587159) (lf 119861129461846)) (node (lf 119309428007049) (lf 35737953558581) (lf 57181517660230) (lf 119309428007049)) (node (lf 35736342700049) (lf 864795044384964764) (lf 134156727763122) (lf 35736342700049))) (node (node (lf 900812294115631238) (lf 11879686285) (lf 5369282574) (lf 3309923)) (node (lf 14161191059) (lf 100617462112403) (lf 66526426882121) (lf 14161191059)) (node (lf 6107127819) (lf 106115288719529) (lf 66528037642313) (lf 6107127819)) (node (lf 56628540203047) (lf 696397) (lf 66528306077753) (lf 56628540203047))) (node (node (lf 13624369291) (lf 792729753094504590) (lf 63228026216531) (lf 131951059927056)) (node (lf 1237015) (lf 7852204085) (lf 51133398278171) (lf 1237015)) (node (lf 33537319477275) (lf 32439015923739) (lf 15839543466) (lf 33537319477275)) (node (lf 1035927981531660455) (lf 127008023044231) (lf 2040049) (lf 1035927981531660455))) (node (node (lf 3154255887) (lf 62126769446953) (lf 5973385299) (lf 105565330604086)) (node (lf 118209782145171) (lf 31339772698647) (lf 6241869853) (lf 118209782145171)) (node (lf 8117414157133615890572) (lf 4362575931) (lf 62129655382064) (lf 8117414157133615890572)) (node (lf 12416524425) (lf 15638143177) (lf 3178789) (lf 12416524425))))) (node (node (node (node (lf 141838208024582) (lf 32438747504683) (lf 6107537483) (lf 3326245)) (node (lf 122887) (lf 132503030849709) (lf 14564368595) (lf 131953610063926)) (node (lf 1253401) (lf 30239925518358) (lf 121510666338508) (lf 1253401)) (node (lf 2147696662) (lf 4362575917) (lf 1085497268139327664) (lf 2147696662))) (node (node (lf 11208417415) (lf 3288703019) (lf 14832771277) (lf 3342661)) (node (lf 7674638256168252850316) (lf 32439284441139) (lf 119311441748167) (lf 136354072559706)) (node (lf 7969822190145161576584) (lf 66524279136297) (lf 128108608643239) (lf 7969822190145161576584)) (node (lf 106113677861009) (lf 35738154893360) (lf 7852679253) (lf 106113677861009))) (node (node (lf 2885902347) (lf 8707709976289488486540) (lf 7583965201) (lf 3342697)) (node (lf 14161240211) (lf 133603213631667) (lf 136903762043093) (lf 14161240211)) (node (lf 102814874558603) (lf 106115288703129) (lf 132506789404841) (lf 102814874558603)) (node (lf 100617059377319) (lf 14228750536) (lf 66527433523256) (lf 100617059377319))) (node (node (lf 95118293049483) (lf 96218677297294) (lf 120410953392339) (lf 1245208)) (node (lf 47832447000599) (lf 16443154611) (lf 50033282596890) (lf 47832447000599)) (node (lf 121508719730843) (lf 32438948806682) (lf 7584194637) (lf 121508719730843)) (node (lf 3825541159) (lf 7047028807) (lf 3187075) (lf 3825541159)))) (node (node (node (lf 9799024774) (lf 102816082665643) (lf 120410282221707) (lf 3162411)) (node (lf 96216999387271) (lf 106114751783057) (lf 14832836821) (lf 126456320278586)) (node (lf 119307280507029) (lf 828762948696850582) (lf 1859683) (lf 119307280507029)) (node (lf 1318945) (lf 106115557187741) (lf 63779392733266) (lf 1318945))) (node (node (lf 84122371432583) (lf 7315267629) (lf 14832738445) (lf 3293523)) (node (lf 3422740499) (lf 63225878470707) (lf 118761685926086) (lf 2031736)) (node (lf 1946378251) (lf 66524816023593) (lf 127558852821158) (lf 1946378251)) (node (lf 1482925) (lf 12953559225) (lf 136905641320661) (lf 1482925))) (node (node (lf 10403029131) (lf 26941189316623) (lf 132505178546321) (lf 3187075)) (node (lf 86321931657363) (lf 1089971177462849682) (lf 136903762043033) (lf 86321931657363)) (node (lf 120409073868939) (lf 136902151184537) (lf 1117024664621465800) (lf 120409073868939)) (node (lf 127005875314855) (lf 6912925767) (lf 1121530463204868280) (lf 127005875314855))) (node (node (lf 112711552868493) (lf 35737416622121) (lf 133605361377491) (lf 102265050841116)) (node (lf 5838659591) (lf 12685058197) (lf 990912328639266970) (lf 5838659591)) (node (lf 121508719730837) (lf 103366643761306) (lf 16175177901) (lf 121508719730837)) (node (lf 11879653543) (lf 14027399367) (lf 3285391) (lf 11879653543)))) (node (node (node (lf 2617434119) (lf 12550774955) (lf 5436448843) (lf 3162419)) (node (lf 95667109314694) (lf 132503030833297) (lf 14832803989) (lf 126456722931776)) (node (lf 101715094446217) (lf 101167352037526) (lf 16242229475) (lf 101715094446217)) (node (lf 2214797329) (lf 106115557073053) (lf 133605898215603) (lf 2214797329))) (node (node (lf 110511187435657) (lf 11611234445) (lf 5033746447) (lf 3318163)) (node (lf 10134659219) (lf 11289920813158069854226) (lf 118211594469526) (lf 10134659219)) (node (lf 3959644179) (lf 106115288719541) (lf 66528037642343) (lf 3959644179)) (node (lf 56628003282983) (lf 12953526433) (lf 134706416484532) (lf 56628003282983))) (node (node (lf 11476787339) (lf 26391433494542) (lf 1728595) (lf 105562780467216)) (node (lf 117108525703317) (lf 3825639475) (lf 1117012018828214424) (lf 117108525703317)) (node (lf 981886983818403978) (lf 33539064487979) (lf 15906660523) (lf 981886983818403978)) (node (lf 127005338427527) (lf 127008023060679) (lf 7785513020) (lf 127005338427527))) (node (node (lf 1171471) (lf 62125695688721) (lf 981902380739747986) (lf 105564793733166)) (node (lf 100615582834823) (lf 1499191) (lf 1810525) (lf 100615582834823)) (node (lf 8117414157133615939732) (lf 35738222026805) (lf 62129454063665) (lf 8117414157133615939732)) (node (lf 12416589993) (lf 14564335817) (lf 3244315) (lf 12416589993)))) (node (node (node (lf 13355786375) (lf 11745452171) (lf 14027432139) (lf 3178821)) (node (lf 114910844559497) (lf 8855301943827497320616) (lf 48384350765126) (lf 1753174)) (node (lf 6789122479188201341064) (lf 66524279136309) (lf 57181517660198) (lf 6789122479188201341064)) (node (lf 10625612834976674545680) (lf 1581121) (lf 133605831098546) (lf 10625612834976674545680))) (node (node (lf 900812294652502150) (lf 15906250925) (lf 4966629390) (lf 3342691)) (node (lf 10403111059) (lf 133602945179827) (lf 66526426882073) (lf 10403111059)) (node (lf 6107389979) (lf 106115288719513) (lf 66528037642281) (lf 6107389979)) (node (lf 56628003266567) (lf 178126521466952) (lf 66528305946681) (lf 56628003266567))) (node (node (lf 13624500363) (lf 96768768688294) (lf 50033618214931) (lf 100065759117336)) (node (lf 1677910035) (lf 4279914871868140961812) (lf 50033349713947) (lf 1677910035)) (node (lf 51129505521691) (lf 270248416591036442) (lf 15839346858) (lf 51129505521691)) (node (lf 1035923583082487942) (lf 117661167575174) (lf 2040001) (lf 1035923583082487942))) (node (node (lf 3154239499) (lf 62126769446929) (lf 6241820755) (lf 117659958689846)) (node (lf 118209782145159) (lf 30239992635415) (lf 6241820701) (lf 118209782145159)) (node (lf 2214813719) (lf 4094124085) (lf 62129386946608) (lf 2214813719)) (node (lf 15637881001) (lf 14564270217) (lf 3195173) (lf 15637881001))))) (node (node (node (node (lf 1138823) (lf 32438747488267) (lf 6107521035) (lf 3162407)) (node (lf 3154239495) (lf 106114751783081) (lf 14832804051) (lf 136351656640566)) (node (lf 48930482233367) (lf 101717107957927) (lf 121510666338460) (lf 48930482233367)) (node (lf 2147696654) (lf 4362575901) (lf 1990771) (lf 2147696654))) (node (node (lf 13355901063) (lf 4094009387) (lf 15906513101) (lf 3244363)) (node (lf 7674638256168252850312) (lf 63225610018867) (lf 119311441748119) (lf 1884262)) (node (lf 7969822190145161560200) (lf 66524279136281) (lf 128108608413863) (lf 7969822190145161560200)) (node (lf 160532187676712) (lf 35738154893344) (lf 7852679221) (lf 160532187676712))) (node (node (lf 5033385995) (lf 1433647) (lf 62127843385361) (lf 3244397)) (node (lf 14161436819) (lf 133602945163411) (lf 119311441764505) (lf 14161436819)) (node (lf 120407060603019) (lf 136901614280857) (lf 136904835915945) (lf 120407060603019)) (node (lf 96218610196615) (lf 1630279) (lf 16712114393) (lf 96218610196615))) (node (node (lf 112710479093899) (lf 1450033) (lf 133605092925651) (lf 126454038577176)) (node (lf 3691175955) (lf 12685090997) (lf 121510733439179) (lf 3691175955)) (node (lf 121508719763613) (lf 103916399583387) (lf 7584194605) (lf 121508719763613)) (node (lf 3825606697) (lf 5973352521) (lf 3195139) (lf 3825606697)))) (node (node (node (lf 1543626759) (lf 96218878664843) (lf 13758980235) (lf 3244331)) (node (lf 79174434898054) (lf 132504104607919) (lf 16443449557) (lf 131953878499386)) (node (lf 101715094462601) (lf 101167352135846) (lf 23757373539) (lf 101715094462601)) (node (lf 2214830105) (lf 103916399665309) (lf 63779392733234) (lf 2214830105))) (node (node (lf 92919001325703) (lf 7315365933) (lf 15906480269) (lf 3342675)) (node (lf 3422773267) (lf 63225610002451) (lf 972895731106496662) (lf 131956831289446)) (node (lf 3959660571) (lf 66524816023577) (lf 127558852591782) (lf 3959660571)) (node (lf 12081004712) (lf 12953559217) (lf 136905641320629) (lf 12081004712))) (node (node (lf 11476770955) (lf 25841409253391) (lf 131955422757064) (lf 3219847)) (node (lf 99516071190675) (lf 1089973376486105234) (lf 136903762026649) (lf 99516071190675)) (node (lf 837755303000948874) (lf 9150449853405433594024) (lf 1117024664621465768) (lf 837755303000948874)) (node (lf 127004935774343) (lf 5839052807) (lf 7852630109) (lf 127004935774343))) (node (node (lf 112711552966797) (lf 62125695688745) (lf 120410953375891) (lf 119857237147676)) (node (lf 5838921751) (lf 16443220149) (lf 120960977617050) (lf 5838921751)) (node (lf 121508719730829) (lf 846779546229620890) (lf 15906480301) (lf 121508719730829)) (node (lf 12416524455) (lf 14564270279) (lf 3293443) (lf 12416524455)))) (node (node (node (lf 4765048839) (lf 11611234443) (lf 6241755211) (lf 3277107)) (node (lf 1187857) (lf 106114751733905) (lf 16443416725) (lf 131954281152576)) (node (lf 119307280490633) (lf 100617260679318) (lf 1892455) (lf 119307280490633)) (node (lf 4362346521) (lf 864795044787683500) (lf 134156727894226) (lf 4362346521))) (node (node (lf 110512261177481) (lf 15906218155) (lf 5369315398) (lf 3162467)) (node (lf 10403094675) (lf 11289920815357093109778) (lf 1777753) (lf 10403094675)) (node (lf 6107127827) (lf 101717107974297) (lf 62129454243913) (lf 6107127827)) (node (lf 56628540153895) (lf 12953460897) (lf 136355885252788) (lf 56628540153895))) (node (node (lf 13624270987) (lf 25841342136334) (lf 50033618231379) (lf 119856431841296)) (node (lf 954862087250813074) (lf 4094074931) (lf 1794139) (lf 954862087250813074)) (node (lf 981886983751221386) (lf 33539064487963) (lf 15235375275) (lf 981886983751221386)) (node (lf 127005875298439) (lf 118210990497927) (lf 7785381948) (lf 127005875298439))) (node (node (lf 3154255887) (lf 62126769446957) (lf 1089988771796639890) (lf 1425454)) (node (lf 118207768879239) (lf 31339772796967) (lf 6241869909) (lf 118207768879239)) (node (lf 8117414157133615939724) (lf 35738222026797) (lf 62129655578704) (lf 8117414157133615939724)) (node (lf 11879653513) (lf 15638077641) (lf 3178785) (lf 11879653513)))) (node (node (node (lf 10134610055) (lf 12550758539) (lf 14832738507) (lf 3195205)) (node (lf 6493974569610265067656) (lf 8855234388183685070992) (lf 48384350765078) (lf 1785946)) (node (lf 7969714099905612644488) (lf 35737953558569) (lf 57181517430822) (lf 7969714099905612644488)) (node (lf 88521223381137) (lf 35738222010417) (lf 2007157) (lf 88521223381137))) (node (node (lf 1138699) (lf 12684992653) (lf 1712209) (lf 3178857)) (node (lf 12013723795) (lf 102816485367955) (lf 66526426865689) (lf 12013723795)) (node (lf 85232590957988797898440714) (lf 101717107875993) (lf 13282160193960348811304) (lf 85232590957988797898440714)) (node (lf 56628540137479) (lf 1679561) (lf 66528238960728) (lf 56628540137479))) (node (node (lf 7453250302387237781643) (lf 792729753094504590) (lf 63227757748243) (lf 105563317338136)) (node (lf 1677910023) (lf 12416622771) (lf 50583642456138) (lf 1677910023)) (node (lf 121506840682651) (lf 32989308665898) (lf 129757540335786) (lf 121506840682651)) (node (lf 1035927981128999046) (lf 126457260597382) (lf 1974465) (lf 1035927981128999046))) (node (node (lf 122891) (lf 91882494649641645356941328) (lf 7852433491) (lf 119858981978166)) (node (lf 819738705199775878) (lf 30790016974886) (lf 12839352759550854397980) (lf 819738705199775878)) (node (lf 2214813711) (lf 4094124077) (lf 132507057856689) (lf 2214813711)) (node (lf 15637749897) (lf 15638012041) (lf 3227941) (lf 15637749897))))) (node (node (node (node (lf 1204359) (lf 1342097980676988938) (lf 1486237360156401674) (lf 3211559)) (node (lf 385039) (lf 97318524493969) (lf 16443416787) (lf 119859250413626)) (node (lf 84122774184073) (lf 101717107957911) (lf 121510666272924) (lf 84122774184073)) (node (lf 2147663886) (lf 106115557187765) (lf 64329148424243) (lf 2147663886))) (node (node (lf 13356032135) (lf 7315234859) (lf 14027432077) (lf 3211601)) (node (lf 7674638256168252833928) (lf 63225878454323) (lf 119311441649815) (lf 1966192)) (node (lf 1269787) (lf 66524816023605) (lf 127008828350631) (lf 1269787)) (node (lf 1417385) (lf 35738154827808) (lf 8121131093) (lf 1417385))) (node (node (lf 5033517067) (lf 26941189349415) (lf 12396716465226405969936) (lf 3285391)) (node (lf 7748434236364146507923) (lf 133603213598867) (lf 136903762043081) (lf 7748434236364146507923)) (node (lf 120409073885339) (lf 106115288604825) (lf 128108608430249) (lf 120409073885339)) (node (lf 127005338443943) (lf 5839069255) (lf 16712016089) (lf 127005338443943))) (node (node (lf 95118293082253) (lf 35737416622125) (lf 118211795902611) (lf 136349643374616)) (node (lf 5838659603) (lf 12416622741) (lf 120410684874907) (lf 5838659603)) (node (lf 103914386137229) (lf 103366643826858) (lf 1639371844329504812) (lf 103914386137229)) (node (lf 7046832169) (lf 7047094345) (lf 3227907) (lf 7046832169)))) (node (node (node (lf 2617368583) (lf 11745468587) (lf 14698504331) (lf 3309867)) (node (lf 95667176464522) (lf 132503030849681) (lf 14564368533) (lf 136351925076026)) (node (lf 119307280507017) (lf 101167352135830) (lf 23757471843) (lf 119307280507017)) (node (lf 2214830097) (lf 103916399599773) (lf 63779392602162) (lf 2214830097))) (node (node (lf 110511187370119) (lf 11879686315) (lf 8707854109071898132620) (lf 3342681)) (node (lf 5570256915) (lf 63225878437907) (lf 118761685926038) (lf 136354877866086)) (node (lf 6107144219) (lf 66524279021593) (lf 127008761233574) (lf 6107144219)) (node (lf 1368103) (lf 12953559201) (lf 134706483601589) (lf 1368103))) (node (node (lf 13624254603) (lf 26391433527334) (lf 131955422757008) (lf 95667175669776)) (node (lf 117108257235091) (lf 1089973376620322962) (lf 136903761928345) (lf 117108257235091)) (node (lf 981870491076804746) (lf 9150418326558640242840) (lf 1080992019110232232) (lf 981870491076804746)) (node (lf 100617059360903) (lf 6912794631) (lf 7852499005) (lf 100617059360903))) (node (node (lf 918828891648401546) (lf 35737416622097) (lf 133605092909203) (lf 1277980)) (node (lf 100615582834835) (lf 16443154581) (lf 120960977551514) (lf 100615582834835)) (node (lf 6936696433977169445004) (lf 102816283967642) (lf 131957301805228) (lf 6936696433977169445004)) (node (lf 11342766217) (lf 15638012103) (lf 3326211) (lf 11342766217)))) (node (node (node (lf 9597689991) (lf 102816082649227) (lf 6241787981) (lf 3211577)) (node (lf 44532435656719) (lf 132503030800529) (lf 48934106587207) (lf 136352327729216)) (node (lf 119309428007061) (lf 1515577) (lf 56631493189671) (lf 119309428007061)) (node (lf 4362346513) (lf 851282596235411612) (lf 134156727894194) (lf 4362346513))) (node (node (lf 110512261243017) (lf 12685025453) (lf 5369315342) (lf 3228003)) (node (lf 12013707411) (lf 102816619602099) (lf 66526426882133) (lf 12013707411)) (node (lf 3959644171) (lf 136901614297269) (lf 66527500754985) (lf 3959644171)) (node (lf 30239724199943) (lf 869298094524989600) (lf 2039929) (lf 30239724199943))) (node (node (lf 11476885643) (lf 96218744414351) (lf 63227757764691) (lf 1179664)) (node (lf 954862087519248530) (lf 4094107701) (lf 51133398278219) (lf 954862087519248530)) (node (lf 1286173) (lf 33539064422427) (lf 15839543498) (lf 1286173)) (node (lf 819750800968704134) (lf 127007083520135) (lf 7248511036) (lf 819750800968704134))) (node (node (lf 139279) (lf 62125695672337) (lf 1089990970819895442) (lf 131953073193006)) (node (lf 118209782161559) (lf 31339772796951) (lf 6241869901) (lf 118209782161559)) (node (lf 8117414155484147122316) (lf 35738222026781) (lf 62129655578672) (lf 8117414155484147122316)) (node (lf 15637815465) (lf 14027399305) (lf 3277089) (lf 15637815465)))) (node (node (node (lf 11208351879) (lf 837765199746654346) (lf 15906480331) (lf 3227973)) (node (lf 7674566190327676371080) (lf 8855301943827363070096) (lf 48384350666774) (lf 126458467762266)) (node (lf 7969822190145161576596) (lf 35737953558553) (lf 56631426072614) (lf 7969822190145161576596)) (node (lf 106113677893785) (lf 35738222010401) (lf 8121131123) (lf 106113677893785))) (node (node (lf 1812062219) (lf 15906349229) (lf 7583965261) (lf 3211625)) (node (lf 14161207443) (lf 133603213615283) (lf 66526426767385) (lf 14161207443)) (node (lf 102814874558611) (lf 136901614297257) (lf 13282196226605859799080) (lf 102814874558611)) (node (lf 10847144907794660253702) (lf 1745097) (lf 66528238960696) (lf 10847144907794660253702))) (node (node (lf 86321394720907) (lf 96768768688270) (lf 12470404365078758055954) (lf 117657945423896)) (node (lf 3691192343) (lf 12685058227) (lf 50583642456090) (lf 3691192343)) (node (lf 103914386186389) (lf 32989308665882) (lf 15168258218) (lf 103914386186389)) (node (lf 1035927981531652230) (lf 1646665) (lf 16644964544) (lf 1035927981531652230))) (node (node (lf 3154239499) (lf 106114751783085) (lf 6241853525) (lf 1490998)) (node (lf 963853893275631750) (lf 30790016974870) (lf 121510733455517) (lf 963853893275631750)) (node (lf 2214780943) (lf 4094124061) (lf 16175177905) (lf 2214780943)) (node (lf 8560118009301034123400) (lf 8560262142083443769480) (lf 3260709) (lf 8560118009301034123400))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ace32b82730ce9 0x9ee139827b0ce5 0x9ec32782710ca5 0x193e1f983c284f7) (w 0x194e35285330d55 0x1a22339c13b0305 0x144429446b58276 0x1ae626483c28d6f)) (q (w 0x1a2a35dc5330b79 0x1542345c69f0276 0x10bc1e146bd83e2 0x3bc162830e8d7f) (w 0x1b0e10c82628d83 0xc3a362c1b9049d 0x73c18946c78586 0x36418746c981e6))) (q (q (w 0x147c0d783148d97 0x1b3e07a84b08d9b 0x195a368c13b0309 0x74c29646d3832e) (w 0x1b5e163800a8dab 0x17e4309c64b0c25 0xbf236cc1a50566 0xde41d146db8642)) (q (w 0x1b7e17485b48dbb 0x1b861f583f30961 0x97c371c0550ab5 0x1b9e16e82c88dcb) (w 0xeec31886490c3d 0x74429544fd89fa 0x18c61ac83028c3f 0x1ba60a081450015)))) (q (q (q (w 0x180c1dd85f10c45 0x1ae626286b88dd7 0x542376c46b0955 0x97a0a8c1530012) (w 0x74418a4153841a 0x1a4419086aa841b 0x17ac30a46ef8cfe 0x180a15ac5ff056a)) (q (w 0xd9a2f5c1a50be2 0x156a2f8c36900ae 0x30400546038432 0x1bce28885588de3) (w 0x35a37ac5110b35 0xbae175849302d6 0x147237bc1d104c5 0xb8406b46f98a66))) (q (q (w 0x1bf628081708df7 0x1bfe337812f0d39 0x1314380c467095d 0xe1c15b83668e07) (w 0x3bc160830e8e0b 0x1c2602c855a8e0f 0x1c2e33784f90d39 0x156a386c54107fd)) (q (w 0x15ba387c231047e 0x6ac1a74711884a 0x114c278434f834e 0x134029809c8e27) (w 0x69c0d5834c8e2b 0x19f40dc869e8e2f 0x1c660fd83fe8d3f 0x1c6e16e82e506d1))))) (q (q (q (q (w 0x17e438ec64b0bc1 0x147a38fc1a50006 0x123c06b4721835e 0x1c8e1fd8038891f) (w 0x17862f185e10005 0x199a2f1c59f0b1d 0x157a392c31f0642 0x1ca602b872780b2)) (q (w 0x1cae02980550abd 0x1cb60a4846d09e1 0x12b635c80f10959 0x97a397c14909d9) (w 0xd7a398c231046e 0x6e417e47338556 0x18a632586288e6b 0x9c433b826f0cb1))) (q (q (w 0xc9434b4659848a 0x1cde23584f08cef 0x1ce601180270965 0x12bc39dc48b0785) (w 0xa7a39ec4230dc2 0x15842ad473f8356 0x1d0e24283c28e83 0x1d1618781ed03b5)) (q (w 0x1c7430d4747862a 0x1c7a30dc3bb0006 0x16d238ec2a30552 0xe4c0b7474985da) (w 0xb0c18a474b80c6 0x1d3e161836e8e9b 0x6923a8c38906d5 0xd41e146eb8dd6)))) (q (q (q (w 0x1d4e1f683da806b 0x141628283c10a0d 0x1b3a283c46b095d 0x12442ca46cf8d72) (w 0x1d5e23484ed0eab 0x1d6625983ed095d 0x13b215ac2b50349 0x60a3adc4f1083a)) (q (w 0xb0c2cd475d81c2 0x1d8629385128ebf 0x17023b1c2b9061d 0x101430d47658b3e) (w 0x14442ca47678806 0x1d76096875c8ed3 0x1dae00d83f10075 0x115430d41f983f2))) (q (q (w 0xbb41b3476d88b6 0x4b40c1476f85c6 0x28c00b803a8ee3 0xb0c2cb4773814e) (w 0x1dde02f805c8eeb 0xc4a3bcc21d0e9d 0xeea3bdc1c9067a 0xac08d46238c46)) (q (w 0x1dfe076849e8efb 0xd7a3c0c3dd0955 0x94257478386fe 0x1e063c087858956) (w 0x1e1e01380250625 0xc34187802303b5 0x1e2e07681828f13 0xc4a3c6c5330a31)))))) (q (q (q (q (q (w 0xce4186478f83e6 0x1e4e05f830e8f23 0x15143cac1cb0a55 0x16b415d85968f2f) (w 0x14ac01383da8f33 0x14ba3cec5290f37 0x153a35ec5290d7a 0x4ec270454f83e2)) (q (w 0x188631083ba8f3f 0x16d23d0c40909d1 0x1e8e2ca859b05c6 0x10423d2c14b09e1) (w 0x3b417f47a7800a 0x155c02d84108f53 0xe2c1b447ab8ab2 0x1ebe0d7851a8f5b))) (q (q (w 0x1bea3d8c0770309 0x12443a446fb816e 0x1c0e07887028f67 0xa3bdc0f30ef5) (w 0x17bc00145ed8bda 0x17962f280028bdf 0xa2f3c5e70005 0x17e40d240038bd2)) (q (w 0x17e62fd81a48bd3 0x6922fdc5fd0349 0x18040d245fd8bfe 0xeee30e83ba834b) (w 0x18122ffc64b0c69 0x192c30546018c96 0x179632685e48c0b 0xeea2fcc64d0bf1)))) (q (q (q (w 0x192431b43bb8c9a 0x179e32485e68c17 0xa2fdc6490bf5 0x191c2fe40038c8e) (w 0x1876319862a8bfb 0x18822f6c6330bd9 0x18642f746218c66 0x186602b87088bdf)) (q (w 0x1e0a315c18d0eb9 0xc1c37346338262 0x174c1ce85be8c6b 0x640ed46378aee) (w 0x19261bb83a48c8f 0x1d521f2c3e50dd5 0x121c2cd464b890a 0xe0c2f5464d8b2e))) (q (q (w 0xf341e3861a8707 0x1c262f7862c8dcf 0x12ca3aac4530b31 0x161c26f475d87b2) (w 0x15ba3c1c5d50c66 0x7c00547b5846a 0x1b2e15086ca8f6f 0xf341e3c3c70ecd)) (q (w 0x17e431f853c8f73 0x15942b186ea8c7f 0x13e409887828f77 0x4bc27c84de8f07) (w 0x1efe01084b28f7b 0x12c425580bf08ed 0x1f0e32285668f83 0x15061e985410a51))))) (q (q (q (q (w 0x15023e2c50b0b19 0x14443d145418a22 0x1f2628885568f8f 0x10d23e5c0f70961) (w 0x1f123e6c417082a 0x10242ab47cf8542 0xe440d647d18ad2 0x1f56210809e8fa7)) (q (w 0x13ba3aec0fb0eb9 0x7fa3ebc14b081e 0xfbc29547d98062 0x10743d547db8a5e) (w 0x12c23eec5110f92 0xb7c16547df87b2 0x1cda3f0c36f06d6 0x50c1b547e3881e))) (q (q (w 0xde41d347e5843a 0x1fa607587668fcf 0xe8a24dc3cb0935 0x169c3dd832b04f2) (w 0x1fae2eb85d50b52 0x1fb61c4821306d5 0x1fbe21f85630ae9 0x1fc61df83d30f81)) (q (w 0xc323f9c40109dd 0x2cc06b47f58586 0xd72059c123024a 0x13fc1e147f78402) (w 0x10a43da47f98a02 0x81a3dac5570abe 0x75a3fdc5fb0c1a 0x1ff62958529004e)))) (q (q (q (w 0xc5418982dd0599 0x117407384a08fff 0x131c26183c29003 0x200e07d87de898f) (w 0x201629483ed0f39 0x193e24584230c9d 0x13b2403c3790749 0x30416548098282)) (q (w 0x16ca405c36706d6 0xc4091480d85da 0x2046200855c901f 0xd9a409c4590935) (w 0x166a40ac2c30426 0x37c0c1481788e2 0x10a420f84e89033 0x207621183c29037))) (q (q (w 0x166240fc2c306d1 0x272410c5ad057e 0xb0c3c4482380ce 0x1e0e1bf8782904b) (w 0x13ba413c235043d 0xa942c648298ff2 0x33c06345a58b4a 0x20ae2cf85d4819f)) (q (w 0x14de29b81b50a35 0x61a2c3c58705fd 0xb4c36c482d81da 0x20be20e873a85a7) (w 0x20c623780f9095d 0x1342419c46f095d 0xb22268c3bd0782 0x10743a1483585be))))))) (q (q (q (q (q (q (w 0x202623888088e87 0x127241bc48308ed 0xa84186483988b2 0x20f6285851a9077) (w 0x20fe1fc81f70aa1 0x21062d485a70f75 0x1af2210c42100dd 0x2fc00548438a22)) (q (w 0x15fc12f48458046 0x85c1b548478ab6 0x212e19686849093 0x157a426c21906dd) (w 0xa2c130484f8a22 0x14e429d87ba90a3 0x215610d825e90a7 0x4dc2f748578112))) (q (q (w 0xe041d248598266 0x9ac2f4485b864e 0x4e42f6485d84ce 0x9ac0d2485f826a) (w 0xb7c1b7486184ce 0x51c1b5486386d6 0x1234241859490cb 0x21a6045826090cf)) (q (w 0x219a435c21906d5 0x16143b0486d8a22 0x21be15f83668ec3 0x21c62ac841f0821) (w 0xb1c1b448738abe 0x28c0fa876a90eb 0xe4c3e9476b813e 0x5d405a817890ef)))) (q (q (q (w 0x20141fc83c2816b 0x165a402c51110da 0x12c243cc2bf0b5a 0x71c12d487b8042) (w 0xdac060836690fb 0xd0c1a381ac90ff 0x1bbc26586629103 0x6bc129431f863e)) (q (w 0x12ac42284b09107 0xf0c24584ec910b 0x222616f8398910f 0x20dc258488b846e) (w 0x223e05e800a911b 0x13c427784851039 0x165417182c8903b 0xfb41ee48918b36))) (q (q (w 0x11b4449c4b3095e 0x225e235859a912b 0x11ac2ca82e30b35 0x226e112871e9133) (w 0x11ac44c82c90b35 0x227610b87e09133 0xc4a443c75b110d 0x7c40eb489f83a2)) (q (w 0x272294c5290a5e 0xc7c33f48a18762 0xdbc1c382ca863f 0x10a42b748a386d6) (w 0x157c4138556914b 0x229e1e2851e904f 0x6ee0dd81b30e3d 0x1d02328c2730ca1))))) (q (q (q (q (w 0xaac17e47418802 0xfe41f784b09153 0x22b6123835c9157 0x102427784290ab9) (w 0x22be11f856e8abb 0x22c600f80210a5d 0x221a459c59f0b7d 0x221e25984af07a6)) (q (w 0x152a45ac3d30961 0x9429748ab9156 0x11d424284ee916f 0x6bc41d48b98f4a) (w 0x11d241dc24f06ba 0x6e43524475890a 0x22f605f85989177 0x22fe151837b06b9))) (q (q (w 0x23062ac841f0abd 0x15ea461c3cb0871 0x21c0c348c58886 0x22ee45d867e918f) (w 0x29a464c0ed0939 0x15ac2ac48cb80d2 0x1564457836a919b 0xde41ae48af9182)) (q (w 0x234610d8262919f 0x234e142827f0359 0x1eda46ac0510119 0x1ede12f825b00a2) (w 0x156246bc36b10fe 0x193436f48d98476 0x31427848db8b2e 0x237e3ed83da91bb)))) (q (q (q (w 0x14aa470c5110a5d 0xb941b348e38a22 0x7cc0f6825a91cb 0x23a61e2852e91cf) (w 0x472475c48508e5 0x1cc41b5402f805e 0xb7447247318416 0x224e237889291cb)) (q (w 0xdba476c1cf0629 0x109c03848ef8596 0x1cda478c09d014a 0x100c3b648f380aa) (w 0x86443948f5880a 0x1d562ce875490e7 0x982434c1c510d1 0xf9247bc01d0046))) (q (q (w 0x8a40f282d7082e 0x15dc2e985d10aea 0x103c0a284ee8453 0x156402d855687cb) (w 0x113c1de845091f3 0x114602b8368889f 0x1dbe17182ed0ede 0x47247dc5330aed)) (q (w 0x23fe0d188fd8066 0xf0a0a6c0590299 0x1c1ee444b8896 0x1542480c4770f82) (w 0xfb435b490387f2 0x1724189490587f2 0x241e02c81548b93 0xc4c186808b111d)))))) (q (q (q (q (q (w 0xfd42a8490984c2 0x12ee25d86629217 0x96a486c69b0d56 0x2f4166490f80a6) (w 0x48a488c313061a 0x1b92489c02d01ea 0x243c13046e58436 0x7dc0f88260921f)) (q (w 0x245e1f88038922b 0x17ba48cc0d10249 0x203248dc62300f6 0x13c210480d8922) (w 0x1b4e36986908843 0x23b225dc4bb0d35 0xe6c18f48ed81f6 0x23c0028090863f))) (q (q (w 0x246004889c811f 0x227632685b50b2d 0x1ffa3dfc01d0f7d 0x14443cd491d839e) (w 0xccc0d6479b8d6e 0x18ec287491f8672 0xb3400381da9243 0x243c046826083b7)) (q (w 0x249600e83129247 0x249e29587db0aa1 0xcc2494c20f04b5 0x144a198c5f90c2e) (w 0x16c10f45f98b26 0x87a30bc5590aae 0x1bcc3e4805b045e 0x24b622186569257)))) (q (q (q (w 0x15ba497c2bb0619 0x14ba498c5591182 0x20e434d48df91be 0x24d635489338d3a) (w 0x53a49bc21911ad 0xe1c0d649398176 0x2ec1b4493b8712 0x1bae19786ea927b)) (q (w 0x236a49fc0f7061d 0x9407f49418586 0x111622287ba9287 0x209641281eb0fe9) (w 0x16ca4a2c2b70359 0x167c3424487890e 0xdac02c814e928f 0x14cc2df494990fe))) (q (q (w 0x52446e83689297 0x2536235859491bb 0x17ba4a7c46b0f09 0x13ba094c12b0252) (w 0x72c289412b828e 0x254e20787a492a3 0x22ba4aac28f04bd 0xe3c4a249578a26)) (q (w 0x98a4acc36f06d6 0xa544a2495b8116 0xb0c1b3495d8522 0x1fd4011830e92bf) (w 0xfb439d49618586 0x134a4b1c4af0966 0x7c492496587da 0xb0c15b85b2924b))))) (q (q (q (q (w 0x259e39586c28b67 0xc3a46cc8d91261 0x744186496981f2 0xc4c0e5894492d7) (w 0x72c46f496d861e 0x137c3aa85d492df 0x25c621e84388eab 0x1eda4b9c28510f9)) (q (w 0x12e42de49758292 0xc024bbc7bb10a6 0xbfa071c32501c6 0x239c0d649798556) (w 0xcfc0d648e791ca 0x16c39b497b866e 0xce40d6497d80ae 0x260615c830c92ff))) (q (q (w 0x1b444c1c12d0cd9 0x11241e14985830a 0x260e09d8982930f 0x197a4c4c20104b5) (w 0x147232fc0ed01be 0x12c037498b8372 0x19ea037c17902e6 0x197e32f865b01c2)) (q (w 0x1e220c9c1930cad 0x258c276467b8542 0x1bb24c6c46b0eb6 0x10ea1f9c3eb07e6) (w 0x26461e5898f810e 0x12ba4c9c0ed0601 0x17e41b74995911e 0x1e940a5821d0abe)))) (q (q (q (w 0xccc40a897e8bf3 0x1ce436147a58756 0xe9a39cc46b0f7e 0x21c129481584e2) (w 0x265e204855a92ff 0x26662ac857f11b1 0x266e16288bd061d 0x15ba45ec88f1179)) (q (w 0xb640d2499d885a 0x3d4005499f83c6 0xcdc07e49a181e2 0xd160048005068a) (w 0x16c249ec93d0015 0x1a428149a3891a 0x1a524d2c17302de 0xea213dc65904f6))) (q (q (w 0xc1412d46598642 0xe041c1469586ce 0xe0e1cd85de8703 0x24c44cc823f11ad) (w 0x205a4d3c2190ab2 0x103c2af49a9858e 0x22743b788449357 0xb0c3af86c70fea)) (q (w 0xc4a3afc9410eea 0x24423b7c1d501e6 0xaf41b447758b0a 0x249a4d6c13f1283) (w 0x223a4d7c52b122a 0x243c44f830d0042 0x249c0fb81fb122a 0x187e30f81d10a5e)))))))) (q (q (q (q (q (q (q (w 0x24562bb85b90ba5 0x21524d8c4710e5d 0x243c48448558e56 0x54e04481529213) (w 0x25fa4d9c371076d 0x15443ce49b5835e 0x17e620785f88f3b 0x26de49281cf04c1)) (q (w 0x26e61d783b511ad 0x1f0a4ddc1370bc1 0x15a44cb47c38bf6 0x166c3268472932f) (w 0x26fe0398260937b 0x14324e0c0e90bc1 0x24342e049c38c76 0x271e13887e6938b))) (q (q (w 0x146c28f83e30a7d 0xc8c0d882fc87c7 0x9540c083028a7f 0x26ee09989ba9393) (w 0x3944e049cb8bd2 0x2736287851a9383 0x8140db81b10e39 0x17fc28649cf8406)) (q (w 0x16324e9c5e913a3 0x18e40d2850d0b42 0x20403d85ec8b43 0x275e101824e93ab) (w 0x156a4ecc51111bd 0x112a4edc22f0476 0x2b416944498892 0x223a056c36106ba)))) (q (q (q (w 0x227c186890f11ee 0x7ec3ca42d383a2 0x1e5601981208897 0x36412981af0621) (w 0xf8e32183e28623 0x277616f82e50619 0x24424efc0870da1 0xcd448c49e18386)) (q (w 0x19a6190866893c7 0x27961c6838f0359 0x4f24f3c3c50a59 0x156a09ec5e70be6) (w 0xc642f4456d8ada 0xdac444836e8be7 0x8644ad48898432 0x27a6021825492b7))) (q (q (w 0x19d22b6c2130ad9 0x183c10449eb918e 0x27be10e836e93db 0x16ca4f8c5450a59) (w 0x212c32d49f38922 0x19dc32e465b8e4a 0x84c466465d8e4a 0x212e07088c68cef)) (q (w 0x1f6a466c1b904a5 0xa5c0d649f5839a 0x103c2ad49f78526 0x27ee24a86fa93f3) (w 0xc4a4fec051029d 0x220e0c380d91106 0x24424ffc2a106bd 0x25444884a018396))))) (q (q (q (q (w 0x6bc18b831292a3 0xd5e1ab82509407 0x280e1298a030751 0x1a6634c80ed0cf9) (w 0x28160028007029d 0x281e002800702a9 0x241a504c06902e1 0x2a483c42f016a)) (q (w 0x34c0b84a0b924a 0x34408d4a0d89fe 0x284619e880e941f 0x284e19a82bb127d) (w 0x28560a1813f0015 0x27a50bc33d0359 0x15ac1214a1980be 0x25be288896e8ad7))) (q (q (w 0x15aa474c50b11d1 0x5d22b5c0670426 0xc408d4907920e 0x2876215809e9437) (w 0x19c250fc2bf06d1 0x34c08f46698cd2 0x7bc32344cd899a 0xe5411e81708c8f)) (q (w 0x288638a821e8ce3 0x22b615588ad1151 0x1fda121c4250485 0x26ec0c447f786e2) (w 0x289622b861a9447 0x6b2513c35904a9 0x75c4934a29845e 0x6a40d5829c9457)))) (q (q (q (w 0x1946328868c945b 0x27420d80330899 0x63c3374a2f8146 0x28ce207800a9463) (w 0x1a3a4a1c0bd1285 0x1952347c6a30276 0x9cc1294a3580f2 0x28d63508655146a)) (q (w 0x2442182c305124d 0x124c06a49dd93ba 0x3fa51bc16f02ea 0x1e24186830f03aa) (w 0x28ee14883b69473 0x214c2bc4a3d8342 0x14443af4a3f8af6 0x290e00e874c9483))) (q (q (w 0xc4c18689430a5d 0x1ed24a1c1cb0a22 0x291627784f10b26 0x1724a8c1a912a1) (w 0xe4c51e4a47883a 0x27438886e2947b 0x12c2371c05f014e 0x7e601d81f907f6)) (q (w 0x292607c80fb0015 0x2a500c1a91401 0xadc382838708a2 0x84c393800a88a3) (w 0x6841db47058fda 0x8742af4a4b8716 0x12bc4b284b2949b 0x293e29985c292cb)))))) (q (q (q (q (q (w 0x692182c30511b5 0x129c3a94a5184d2 0x284c3ce4753804a 0x14442b781ad077a) (w 0x8fc11d83b68f3b 0x144400588f90f3a 0x1e763b786c10bba 0x25ba529c397076d)) (q (w 0x25be0e5831301ee 0x19ae335812f0d0d 0x1d8a52ac1e90661 0x3dc189476381de) (w 0x1dbc4b7879c94af 0x8bc4cc496f8bb6 0x296643b83b7053a 0x6b252dc08704a1))) (q (q (w 0x1b8a52ec7890576 0xc414a800b0e2a 0x68c3608a5d0ef6 0xa5452946e3947a) (w 0x28ba529c1a9034e 0x8f4387840f1416 0x1e240ed89108e1f 0x13402b816e83b7)) (q (w 0xe440688931043e 0xa5451089309417 0x28f450581db0062 0x76e28981a30bba) (w 0x19b2182c5110609 0x24f2336c7710ce6 0x25b418685f10046 0xe2c1db8a3d12ba)))) (q (q (q (w 0x8440a18750927b 0x28863f2800a9417 0x28be0e581f70a55 0xcec383838b1441) (w 0xe2c0cf83b694bf 0x298e10e800a94c3 0x297a51dc3891475 0x1aea52fc33b0ede)) (q (w 0xfdc01d4a658b3e 0x267201dc09d0146 0x91413d42418482 0xfde1c689ac84f7) (w 0x22f20a9c28102a5 0xa4c2b548bd800e 0x84446456b871e 0x8d40d6488d8f7e))) (q (q (w 0x16f442985d2846b 0x1d94415832909f6 0x11124cec59f06fe 0x15ec2d485a7065e) (w 0x11162de85c30aee 0x195c35980751105 0x68c4d6c2450b4f 0x198a533c18b0676)) (q (w 0x62c533884b9096 0x29a42ee86a694d3 0x51c3d64a698d36 0xb0c096868894d7) (w 0x61c06c830f030a 0x13a4162814c94db 0x1a72537c59b09da 0x38449a4a718f06))))) (q (q (q (q (w 0x29ce34d890d0cc6 0x297c18681eb0f11 0x1ef42c7866f0542 0x1aa434e84590b3e) (w 0x9141db869b0d56 0x1c2c4154a758676 0xe2c53bc6ab0d52 0x29a45398a7506e2)) (q (w 0x12e4008891a94eb 0x36449a84a10312 0xabc20a84f5061e 0x163c27184df0542) (w 0x1a242cf813b08b2 0x1a6c35586a90d3a 0xabe539833b14ea 0x634329893d0cdd))) (q (q (w 0x212c2de83170326 0x1aac4868663138a 0x194c46244158d36 0x21961c58864918b) (w 0x63c128866f0402 0x195c35989ad00ea 0x754228491b848a 0x25740d6830d0f12)) (q (w 0x1f5c0054451852a 0x20ac0d684f30ef6 0x11441db8371070e 0xcec383891b1476) (w 0x1aa4353859f082a 0xabc53482450d56 0x11460c68770882b 0x13f41328417147d)))) (q (q (q (w 0x25dc1c885d1076e 0x28f45008457035a 0x19bc3298539093a 0x64c18b8329065e) (w 0x27144ce85bd01c2 0x1a2448686631096 0x1c1e35486ab0b3e 0x24445168391076d)) (q (w 0x63c129866f035e 0x195c35989ad00ea 0x2a0c7c6a7048a 0x156c3c4840f0ede) (w 0xd7c2b082010542 0xdfc09685d31076 0x3cc08d4771848a 0x5e40a280990016))) (q (q (w 0xc24296484b82e6 0x46c0ed83ed107e 0x16c401982f113c6 0x34442584ff0ff2) (w 0x6b43b187710cde 0xedc1328291052a 0x1aac2cf8689048a 0x185a0edc33b0d52)) (q (w 0x2a1f6c1a712a2 0xc3c207876f01de 0x804150855b0f12 0x19bc096836106be) (w 0x174c2b083ed10ee 0xcec0c781db06e2 0x1a9c344859f0e0e 0x91434d86ab0d52))))))) (q (q (q (q (q (q (w 0x105415784d514d2 0x194a0edc5db0bba 0x198c222849f13ce 0x2912157c6ab121a) (w 0x49c09d869d1466 0xabc3bd80750312 0xc4c34482c501b2 0x1a9c32b87f50f22)) (q (w 0x99414a81f703d6 0xce41db85dd0d36 0x230a157c1db14d2 0x290441243ed8886) (w 0x1e941db44158762 0x166a20ac245082a 0x14441878a39017e 0x6b452e82bb0f3a))) (q (q (w 0x24ac46247078762 0x1c1c148823b0cae 0x76c534824504ca 0xc1432947078d4e) (w 0xc5c19d890d0b86 0x1a9c20a8707076e 0xabc0ed8a690d56 0x194c2e142af8bba)) (q (w 0x194c41e44158976 0x1d7c0d787078d4a 0x1e323afc7f51482 0x142c28886a50796) (w 0x1aac41d82011262 0x17a23b8c1a70d4e 0xca41e882491446 0x1a9420a849f015a)))) (q (q (q (w 0x12ec331894301c2 0x784355858505e6 0x25bc37140ad84d2 0xe5c3b886b3015a) (w 0x29a412281a9034e 0x1d7c344869b06e2 0x76c15783ab0d4e 0x195c1ef8772815b)) (q (w 0x11141978841087a 0x8f447d86bb0af6 0x29743528653082a 0x8f633186ab0976) (w 0x1bcc1e8c23f1261 0x1c3c49644458a22 0xb142bd86330d3a 0x2974329823d0542))) (q (q (w 0x20ec10084450f12 0x1a243538371048a 0x1a6c3158662847b 0x18cc34e44458d12) (w 0x1e2452e82a10e1e 0x1acc22286c112de 0x2b443b866f047a 0xeb4353875f0d12)) (q (w 0x76c53482450756 0x2a056c5dd055e 0x74449341db8582 0x1a9c53286a4847b) (w 0x86449842af8d52 0x28c432b43ad8712 0x12ee35986a6888b 0x16fa315c18d0cdd))))) (q (q (q (q (w 0x1a9c355859f0ca6 0x1d5434e46338d52 0x29c433746e38e16 0x21c536470f8d52) (w 0x6cc4e6475f8cde 0x188c31085eb0c72 0x12f43f785bf0b52 0x194c5278221097e)) (q (w 0x6ce35281ad0cc6 0x8a2311c1a913c1 0xca425f84bd0f76 0x169c353432f865e) (w 0x28022d3c18b0342 0x11ac27447718672 0xdfc096835e8ee7 0x14ec2f685a08ef7))) (q (q (w 0x16fc102820306b2 0x37406d8251030a 0x167c4418187062e 0x198c35486b30326) (w 0x1e8a06dc6750d12 0x16862358a6f0c96 0x19d23c4c3390c45 0x6bc37c4791815a)) (q (w 0xcec2588313078a 0xcbc331479d81ee 0xabc4d681a3065f 0x1aac31986530b3e) (w 0x62c2ee86a70d52 0xb044b447bb8766 0x1eee3dd86749077 0x1d741b3896914c5)))) (q (q (q (w 0x162c2c684530542 0x61406e81288ebb 0x143431d8087118e 0x68c33786630eba) (w 0x1aac2cf89ad0342 0x62c2ee86a70d52 0x1eec28a83b3075e 0x2a06ec6750f22)) (q (w 0xda42f881298176 0xb0c36389610ebb 0x3761d783b301ba 0xabc25a879d065d) (w 0x1aac329859f0c66 0x177435386a50d52 0x26b23cec791065f 0x63446347bb888a))) (q (q (w 0x25b406c80f70cc6 0x1a9c33787bb1476 0x198c0c989ac907b 0x1a9c41e8a5f127a) (w 0xd9c3e78704907b 0x12d4401821310fe 0xce41d585c1035a 0x167c41e83170666)) (q (w 0x3742ee86a90d56 0x1c1633a879d0f22 0xdc41c581270dc5 0x29241db85f90ef2) (w 0x3743d288250d8e 0x29043c887050586 0x1b2c3bd40dd8e0a 0x684331866f08a2)))))) (q (q (q (q (q (w 0x62c1d989ad14ce 0x19d434485dd0d4e 0xc5c524830e88a3 0x214c2ad85bf081e) (w 0xa9c27d85610402 0x20ac2e983610542 0x1c3c1bf812d0ef6 0x1aa42cf86a70cde)) (q (w 0x1f1449344fb8d12 0x62412881af06b2 0x1aa406c808704a6 0x1b8c4da83128dc7) (w 0x6b41c883b704ca 0x1aa42cf818f147a 0x63e3b886890d56 0x19d432b807501b5))) (q (q (w 0x6240938a3681b7 0x29a371c0d901f2 0x12c40fc83c512e2 0x19c01d80730dc6) (w 0x6b425a880301b6 0xec419d83ab0b82 0x13ec0c783170666 0x1e7428a877108a2)) (q (w 0x1aac05686a90b3e 0x37433a85dd0d4e 0xecc2d3875e8077 0x19d42ee803b0316) (w 0x1dec529867a81b7 0x19d4344866f0f76 0x6bc52b8662831f 0x26b403a82530326)))) (q (q (q (w 0x1cda0fcc6570d66 0x49c09d869d1466 0x2740f7830c88a3 0x6241af80730542) (w 0x3e4005805f08a2 0xd7a27dc0d901f6 0x72415082c508a2 0xdc427d8313061e)) (q (w 0x28f452e8295076e 0x1774353818f03f2 0x1e320c7c6750d12 0xce40d941f9878a) (w 0x63c18b83330676 0x1a9c35580ad01b6 0x161406e86750bba 0x364336418f8076))) (q (q (w 0xc3c150877a8367 0x3640c341b38366 0x198c0c681b288a3 0x19bc288896f0b42) (w 0x63c01d80db0d12 0x37606e8675015a 0x195c0c9807508a1 0xef43b58842831b)) (q (w 0x63451e856f0e22 0x2c39588f90482 0x14442ee80fb01f2 0x28f452c418d8cc6) (w 0xc3c0e582bb035a 0x14444b7818d0626 0x63c01d80db01ba 0x2b633a80ad0bba))))) (q (q (q (q (w 0x63c05683390609 0x24da01dc5dd0076 0xeda056c3af076a 0x17741d6821911b2) (w 0x2b601d80ad0a26 0x2b41d883ab126d 0x24ec3ae40ad8076 0x1b1c3fa89610386)) (q (w 0xec05687a50586 0xb4c15b88d2815b 0x1a5206dc1d1061a 0xec41d5891f0416) (w 0x2b601d80ad01b6 0x25a206dc1450fc5 0x1edc47940dd858a 0x2a0c6c97d04be))) (q (q (w 0x83c0d687630d92 0x8a42b088f90ab2 0x18cc2cf890d096e 0x1e2428986a9055e) (w 0x1aac2ee86a70ca6 0x24b42bd418f8d36 0x6bc1e586f88367 0x6cc132890f055f)) (q (w 0x1aea182c6a50016 0x266c360859d121a 0xa2c1578908875b 0x177435386a5060a) (w 0x24bc46942af8d36 0xeb415789b7039e 0x1a9c329803b031e 0x2b435586a50bba)))) (q (q (q (w 0x146c2858854815b 0x6cc132890f035e 0x6ce1458856831f 0x1774353800b031e) (w 0x26dc15d88d2831f 0xcbc06e818f11da 0x1a9c3528653015a 0x1632056c03b0bba)) (q (w 0x1aac35480dd8b3e 0xa8428588d30576 0x744186861f05a6 0x2b601d85dd015a) (w 0x3e42cc848d12c9 0xabe2378831058a 0x73c47b887b04c1 0x105425a82af031e))) (q (q (w 0x1a943298a4f0c66 0xcec1d883170076 0x1aac2ee86a7015a 0x63c0e88928831f) (w 0xccc1d88339035a 0x95201dc03b015a 0x1d143a640ad810e 0x3e43a3418f8586)) (q (w 0xec2ef42af8582 0xda41608a20860b 0xcce0ed8368865f 0xce602b85130e4d) (w 0xcee065819d0235 0x5ba1d6c21b1355 0xb041b743af833a 0x1c8c08d43b58432))))))))) (q (q (q (q (q (q (q (q (w 0xb840bb4415823e 0x1146162881682ef 0x2a27dc08912a9 0xed400542af855e) (w 0x86c4cc8854876b 0xa240e1825a8b43 0xcce42483328b4f 0x1b62319c0c50f25)) (q (w 0x30c2cd466d8446 0x15c423467b8182 0x1e0234ac05900a2 0x192c28146b38916) (w 0x28c01989868d83 0x17c0448715141a 0x2892363c28f09f6 0x3e44c646c988ba))) (q (q (w 0x9e01384b08db3 0xdba371c0071119 0x52c45c4705842e 0x12a4278470f8012) (w 0x1c9e244811c8e47 0x1cba3a2c0f91129 0x112c500474788da 0x1d761bf87328897)) (q (w 0x192c3d187430f69 0x48c17380d68c97 0x197433c4743823a 0x8400e84b08cbb) (w 0x1dae09d84de8ebf 0x23320c9c1930cc5 0x27fc3aa4771810e 0xef41df85028f13)))) (q (q (q (w 0x198c0cc86568f1b 0x1e460dc82548333 0x1f7428884290d81 0x1e4e09d87888d83) (w 0x1b043c084530ed5 0x1e7634e878d09e6 0x4c61bf81310f11 0x1a423c4c1bd0df1)) (q (w 0x13cc3c987a586f2 0xc8c0da83008f77 0x18d605e86348f8b 0x66a3ddc7bb0d39) (w 0x2704339818900ee 0x14dc2fe85e90bee 0x101422987a30a16 0x1e7c3b5837b06fa))) (q (q (w 0x1aac33f87930276 0x40c1cd869d0d4a 0x176c0ab84d30076 0x122c282878d0d82) (w 0x14de3dd84f30f3a 0x19ba2fbc3d50d9d 0x166a2fec6910322 0x1b3e2578891017a)) (q (w 0x1dae06580f10239 0x1a423c9c2710745 0x9c0c741998332 0x21c3c840278e9a) (w 0x1a4c3c88678831f 0x1dc433f479d810e 0xf6436a47718d4a 0x1eee0e389f08f3f))))) (q (q (q (q (w 0x12cc24580f509a5 0xd1c53047cf8f0a 0x14de29b86888fbb 0x235a359c4850d65) (w 0x1f8e1d2826506e2 0x1fd6214841d0c05 0x1b043fa86b30a05 0x1b4a401c5370f1a)) (q (w 0xe8c1d282650146 0xc5c489865a902f 0x5943ce81ad102e 0x1d7c1b48371071a) (w 0x164c26f800b024e 0x13cc3c0845308de 0x160c1328770902f 0x1e7419085c30a62))) (q (q (w 0x205c25a867f0d56 0x156c2ab8201043a 0x10a4215841d0ada 0x141435985030846) (w 0x200c33a878d0a6e 0x177c215c5dd0d82 0x6c253811a902f 0x16643e784d30dbe)) (q (w 0x285426f84530f02 0xda4093815d02c2 0x576359838b09e6 0x1f740b0c26514b5) (w 0x164c0d6878109a6 0x192c2b6855b0402 0xafc20e84290d66 0x1acc281867502ba)))) (q (q (q (w 0x205c360842b0f1a 0x57640185050a6e 0x134c0e48a130359 0xabc52480270e9a) (w 0x10742b6855b043a 0x1e3435985030852 0x14dc401815d0d82 0x1ab40c78682804f)) (q (w 0xabe138877082bb 0x80433a879d02ba 0x14dc3fa85d90ab6 0x140c20e8429004e) (w 0x176c3c686c10d66 0x20ec531415d804e 0x14dc2b6897b12c2 0x140c214841d0ab6))) (q (q (w 0x1b043c680270d66 0xea2013c69d02ba 0x182c322415d8fc6 0x1e0435989008857) (w 0x97c33a44a7804e 0x141600f81dc89a7 0x5c229bc01d0dc5 0xb4c33a459380be)) (q (w 0x20541d2831704ca 0xa04494460b874e 0x192e07c87008c8b 0x121a359c0870871) (w 0xb8e18784af05c6 0x93a243c14712b1 0x78c44d46c183c6 0x94405480430026)))))) (q (q (q (q (q (w 0xb5c0c3818504a6 0x150c19e87d885af 0xb5c1d3433d8396 0xb8c2e542d78752) (w 0xc641b983a285c7 0x80c10285ed034a 0x94c12881b1036e 0x5c432781248dbf)) (q (w 0x1c06388855a8dc7 0x1c4608e864f014d 0x1faa3b8c4250ab5 0x454053479d86f2) (w 0x1f6603487cf82e2 0x21ca3f1c1a90aa1 0x7436147eb8a26 0x14be0e8852e8feb))) (q (q (w 0xc3a401c45909bd 0x23944054817866a 0x8b41138360904b 0x196e32d865c9063) (w 0x19d232ec2ab0605 0x24208483b8d86 0x2402d88ee8823 0x6560ca8690907b)) (q (w 0x1eaa420c4590941 0x1ea2423c5570836 0x7dc2a648498542 0x4c627c81308a9b) (w 0x62227cc4f90ea9 0x10cc250484b810e 0x5c2219c4e30312 0xe2c1b548538196)))) (q (q (q (w 0x6a40d5829a90ab 0xe2413f88d68537 0x141412d48578416 0x7c0ef450584be) (w 0x220e06282ca90f7 0x57215ac2d50569 0x79c31f415d8432 0x4ae204812a83cf)) (q (w 0x175a16ac3cb093d 0x167c2e8463f86f2 0x13a40a684ec911b 0x13a60c88648829b) (w 0x6b2324c51312cd 0x22414f4895846e 0x85c44dc90f04c6 0x1a8409d868c9173))) (q (q (w 0xee2ed803a8d1b 0xd8a350c4190f85 0x9c412743638556 0x2366144887c918b) (w 0x127c250847908c1 0xdd44e58184893f 0xe9c0748319063a 0x17a2477c1870752)) (q (w 0x6044e0835f06e6 0xbfc4dd85f291e7 0x23ce38e88f30306 0x23ca115c22b0d41) (w 0xc7447bc07d0106 0xe9c1d488ef06ea 0x29c024807091df 0x106c3ea4071814a))))) (q (q (q (q (w 0x23e60ce88fc8fab 0x1b0a2fbc3bd0bed 0x1b0e10c825f03d6 0x1faa2a3c54707fd) (w 0x864143808910fa 0x3044fe47eb8d86 0x47c1fd873a91fb 0x4fc0b743fb8236)) (q (w 0xcd415b830e8e77 0x24260d180a69203 0x192618482c30c91 0x156c2d983c10add) (w 0x1eec2a287530b96 0xc1c0d385a70c92 0x22e2324c055042e 0xc24199890f046e))) (q (q (w 0x14400e86490bb2 0xa0c0d643338076 0xadc2d3825b0c93 0x24460ca86629173) (w 0x654489c0d9118d 0xec0ed80f30cc6 0x2494184883a832b 0x6560ca81db060e)) (q (w 0x1dc20edc3cb1081 0x10342ad47718836 0x1b4c0a185929083 0x98a48dc18b0bfa) (w 0x65418482170666 0x1d4c2968956842f 0x244c33a43338b96 0x16cc2e5491f842e)))) (q (q (q (w 0x249618380d30216 0x35424a84c30b95 0xadc160892501fe 0x3560ca8005060e) (w 0x3544ac854512ad 0x1442ec82c31236 0x176c48f85fd032a 0x49425380fe81ab)) (q (w 0x15242a281fd1052 0xdac17585c712b2 0x17f406a880d0666 0x1441b5891f0316) (w 0xc1c16082c300aa 0x17640ca80050612 0xce445740d58bb6 0x3fe3a9852d0a26))) (q (q (w 0x16cc48984951235 0x85c33a819513e6 0x7dc04e42178bb6 0x50c4ac805f03fa) (w 0xade0c585fd0da6 0x247a160c92d0d4d 0x6542ed80d5056e 0x35407f85ca81ab)) (q (w 0x65418483070586 0x1b4a06ac2170bb2 0x35207fc18b013a 0x156206ac195043a) (w 0xaec40b41958432 0xade288867a842f 0x6b2183c4430871 0x5c2199c1ed0e36))))))) (q (q (q (q (q (q (w 0x1b2c1af4339824e 0x14942a744438306 0x35606a83128a4b 0xcca2a4c01f1485) (w 0xc5440f874f0462 0x25d2199c2c3061e 0x354186436586ca 0x123e247812281ab)) (q (w 0x153e14a8347076d 0x153a2d9c0091179 0xcd43b1454f8346 0x1d1600387448d97) (w 0x20f219ec2970679 0x6743ec476380b2 0x1b1e0ce86c68fb3 0x1b1a0c6c0090319))) (q (q (w 0x52c38246c7828a 0x205e04780288e0b 0x26fa3f9c7f3086d 0x184413e481f84ca) (w 0x70c33a427d8bf6 0xfbe1f785248bf7 0x1a2434e81310cdd 0x149631586628263)) (q (w 0x19f2308c56f0f55 0xbfa315c66101be 0x198c355832501be 0x54402581788cc3) (w 0x19c40b9415182aa 0x1986330867e8ce3 0x141241ec5db1221 0x1ca40aa48bd841e)))) (q (q (q (w 0x11bc163859a9227 0x1e3e0f5878e923f 0x55235fc3ff0d7d 0x24046492580a2) (w 0x2064331492b800e 0x5d42fe48198cfe 0x9ec128492f8316 0x12342da427b810e)) (q (w 0x24d61908806891b 0xcea496c92d086d 0x1ae43b5433b81e2 0x31e07880c69277) (w 0x19220a8c15102e5 0x11d427842898512 0x8d42af447589de 0xca437542358aae))) (q (q (w 0x832194c4bd097e 0x142c28985910542 0x3b434044bd8b0a 0x12bc09484ec897f) (w 0x1dcc2358785081e 0x192610d889a8253 0x10c375c2230ff5 0x13f23c2c35f06ba)) (q (w 0x32c39d489b8832 0x24f61e5898a8e77 0x47203cc0791185 0xd9a4a1c12305ce) (w 0x19aa47ec36b11fa 0xd4038466b9306 0x1542174035852a 0x30405b817080e3))))) (q (q (q (q (w 0x1b0c33a42cd859a 0x1dbe1a0876e92a3 0x224a4abc737004d 0x275c2f44893800e) (w 0x257618c831d10ba 0x7a60f481e30a35 0x259623284c5095d 0xf4c48288850fb5)) (q (w 0x219c4ca48858a22 0x1efa433c4650c9a 0x1b5c426496788d6 0x25b60d7830292d3) (w 0x21ba4b7c387143d 0x273c1b0486f870e 0x24141e1497186be 0x120c08e486d90da))) (q (q (w 0x108412085568907 0x1a244e386a6920b 0x2476003891c92f7 0x120a4c1c335141d) (w 0x213433a44838912 0x16ce2d988328913 0x14aa39fc1a90e7d 0x74c45882610b02)) (q (w 0x11c43ab87a28a57 0x8c45b48338cf6 0x22c40e989ae909b 0xff40fe8550916f) (w 0x261e079891c87fb 0x16621e8c3d10ab1 0x1da24c5c8350f66 0x11943c045c58b8a)))) (q (q (q (w 0x5da261c3bf0986 0x162a0bbc2c9106a 0x1d9c31c85a30a1a 0x1aaa2d1c4050bda) (w 0x38e33f866301c6 0x1fd23e7c19d0f9d 0xd0418747f58046 0x116c0738432932b)) (q (w 0x266e16e820c8867 0xbfa4adc1d312b5 0xd560c183a506aa 0x1a4224fc62d093d) (w 0x142c06e462d8076 0xb4c15d8288933b 0x4ec0c449ab92d6 0x56c0ac882a935b))) (q (q (w 0x14443e8880482b3 0x1ccc26c858e82b7 0x13662cf82ab1056 0x18fa470c8e10d51) (w 0x225c35449af8ac2 0x4a64368128912f 0x19d435280790cad 0x22ec07140798582)) (q (w 0x166e2cd86a881c7 0x1626229850b0b12 0xfb24dac0871359 0x1cc40d643ed80ee) (w 0x26fe10c88630d86 0x21d2449c8930d51 0x19ec2cb864d0e92 0xe842e1464d858e)))))) (q (q (q (q (q (w 0x271629c84410af6 0x162a4e3c0870309 0xd7a4e6c4590b3e 0x17424e7c13b06f2) (w 0x138a2e8c4f70ac6 0x10ca4ebc139080a 0x1ee421b4433826a 0x1f1c2d787688f73)) (q (w 0xaac18c87848b5f 0xa0c494476983ca 0x1dde04487769253 0xd8c155824d0605) (w 0x1bce37986a8849b 0x1aa2235c46b0d51 0xafc35442bb8576 0x16b62d686a8857f))) (q (q (w 0x1aa22cbc5970d51 0x166435445958b2a 0x144628886a88b33 0x1aa22d8c5850b61) (w 0x161416546d78dae 0x11de2c284768597 0x1aa2232c4650d51 0x11c4354446988d2)) (q (w 0x11be23786a888e3 0x1aa2167c585059d 0x16ac35442c38586 0xb1e16386a88b57) (w 0x1aa2162c2c50d51 0x161428947378e6e 0x1d5e3ab86a88a27 0x1aa23d1c7a30d51)))) (q (q (q (w 0x1d3435447798ef2 0x1f1e3e386a88e9b 0x1aa23e0c5850f81 0x1adc35445418a82) (w 0x1f263e486a88d6f 0x1aa23f8c5850fe1 0x210c35446ed8dda 0x202640486a89087)) (q (w 0x1ffa44cc8990d51 0x21e435447ff8b0a 0x228e2c288a290f3 0x2032048c5850121) (w 0x2014354480d8b0a 0x21d643a86a8900b 0x1aa246dc8db0d51 0x1e6c354489d913a))) (q (q (w 0x253e4a786a88f37 0x1aa24a6c94d0d51 0x257c354496192c2 0x208641086a892bf) (w 0x1aa2448c8910d51 0x1ce4354497d92fa 0x1d563aa86a88e73 0x1aa2283c5070d51)) (q (w 0x263435443f387e6 0x26a64d486a8931b 0x1aa23ccc7990d51 0x213c35449bd937a) (w 0x26c64d886a8909f 0x29da405c5851015 0x16144ee49e18b0a 0x279e52286a893bb))))) (q (q (q (q (w 0x1aa2311c5850c45 0x161429b445188a2 0x6360c686a88a6f 0x112a36cc6d90d51) (w 0x1614387444b8b0a 0x19ee33d86a88e1f 0x1aa2013c0270d51 0x1dcc35446cf8d9e)) (q (w 0x1d3e3a786a88ee7 0x2092171c58505c5 0x16143b148258b0a 0x1fae2c287ea8ec7) (w 0x1aa237ac6f50d51 0x16144d148e391c6 0x13e627c86a89347 0x1f82199c3330d51))) (q (q (w 0x161441b47e18b0a 0x4c609886a8906f 0x11d22a4c5490d51 0x255c35444758b0a) (w 0x36e06d86a892af 0x1aa2166c5850599 0x2214354491f923e 0x25be4b786a8910b)) (q (w 0x1aa2437c86f0d51 0x21b435442b7856e 0x262e4c586a890db 0x261a48ec5851239) (w 0x16cc35449878b0a 0x25a64b486a88b67 0x1aa2433c8670d51 0x1614441496592ca)))) (q (q (q (w 0x130e26186a88b0b 0x1aa2419c8330d51 0x259c35445c58b8a 0x259e4d586a89107) (w 0x1aa24d5c9d90d51 0x4a4354415b82b6 0x193632686a88253 0x1aa210bc2170d51)) (q (w 0x88c1d345af8b5e 0xbdc2f4837506b6 0x1e521adc31d0632 0x25ec34844cf899e) (w 0x1e560ce86fc8d53 0x1a240ab87830261 0xa040d641318d3a 0x5540ba4783850e))) (q (q (w 0x20c0c449d9816a 0x5760ae867493e3 0x167c415889b0ba5 0x27ce08a809e9137) (w 0xfee1e0849307f5 0xd321cac2370729 0x49c425434d85ca 0x27f628889a68927)) (q (w 0x14124ffc0751199 0x16fa105c1a70416 0x19c05345058642 0x9340c44a018526) (w 0x14344cf858c849b 0x35c05c859a933f 0xbbe24a82ef13f6 0x225c33d80bd1319)))))))) (q (q (q (q (q (q (q (w 0xc5c40344959132 0x115c240858a8cf7 0xf9c1e4851888af 0xb8405b82ca8793) (w 0x19ba05bc36902e6 0xb408d41318262 0xf9e4748590805b 0x2a240c0d91405)) (q (w 0xc841d2458b92b6 0x143421585669133 0x79e25c81e68857 0x1ccc40185cf0b1d) (w 0x8222b3c2ab08b2 0xc5c2214227844e 0x173e07d891c8887 0x5c2474c27313fd))) (q (q (w 0x26f2027c04f00b2 0x6742c943098612 0x164e4d68650833b 0x137a328c19f02e1) (w 0x17f248ec70b0cd6 0x5ba4adc18b009e 0x67c01d86511316 0x26b615586889317)) (q (w 0x1a9433f81b90606 0x16d4069898a93f7 0xec41a85990722 0x20d43a485988b6b) (w 0x1d2601d802702a2 0x21022afc5130abd 0x27fe02b898b8852 0x212c33a81c711a1)))) (q (q (q (w 0x5441c88393035a 0x49c3a4855f13fe 0x15c0a2805900a2 0x1314265819f0286) (w 0x164c34e455f8d72 0x21c02e820104a2 0x1b923a4c675011e 0x13244178749050a)) (q (w 0xe2c37e86510852 0x5bc1c88393035a 0x1d2635c8065033e 0x6b43a482951211) (w 0x5bc37183910726 0x43c35c80650abe 0x364252810b0222 0x1407e819f0202))) (q (q (w 0x243c33a41118076 0x129625583c50d66 0xc40f781f50582 0x22040d68477024a) (w 0x19441c88393004e 0xf0403286fd02de 0x96433a455f833e 0x1944026804913f6)) (q (w 0xec25484850a5a 0x1e02024c4a501b2 0x12423286cf0a22 0x444080855f0786) (w 0xb0401d800501fa 0x7f40f781f514c2 0x3f408680370062 0xbc201bc03b000a))))) (q (q (q (q (w 0x12637682cf0b62 0x122252c477004d 0x255c3c6803b1146 0xefc1f884210bb6) (w 0x67c0b9816f0072 0x18c02681ad00be 0x43401b887702de 0x1407e819f0202)) (q (w 0x220201bc1110076 0x67c01b81250e96 0x44401d800501fa 0x1263f889fa806f) (w 0x103c01d80270fda 0x5d402e841d0786 0x8bc51e8675011e 0x67c1db827f00c6))) (q (q (w 0x8be0028a3280c7 0xffa0b4c16907c9 0x5d43fc844f0e46 0x153c083822f02d2) (w 0xedc06881ad03ee 0x5d20b4c19f0212 0xf0a117c065148e 0x8041b5822f0092)) (q (w 0x67c06c803b04a2 0xffc1e284388093 0x19422782c10786 0x5a4024802702ea) (w 0xa1433a808f010e 0x18c0d6854f03ee 0x40406c83b704ca 0x41c0848111033e)))) (q (q (q (w 0x3f401b80d301a2 0x28d2024c03b000a 0x1a9446681b90b26 0xec1f2867f00c7) (w 0xe2c33a808701b2 0x5a41e9854682d3 0x1aca0b4c44f10ee 0x10bc2a986bd078a)) (q (w 0x19d42ed840d00ba 0x18c160844f011e 0x5a41e183e50cfe 0x36401d8675010e) (w 0x16e435540638716 0x1afc28d85610ba6 0x16d444e84a90a16 0x97c02a86890556))) (q (q (w 0x1a9418083030436 0x113c1b880d90cfe 0x71c2ed81f1035e 0x59c0318285121e) (w 0x44408380d101a6 0x1407e88770202 0xec41a803702d6 0x2422031c0490716)) (q (w 0x1541c982950e02 0x18c14a8715013a 0x41c024887702ce 0x1407e819f006e) (w 0x212c33a40378076 0x7bc0fa82590093 0x21dc0af8881024a 0x144093819f0726)))))) (q (q (q (q (q (w 0xa14024406380ae 0x49c0cf8347076e 0x49c06c81888093 0xe43c68150811f) (w 0x5a60d6891901a2 0x5a2047c08f006d 0x1412f827f1102 0x21c0474169833e)) (q (w 0x18c02481690cea 0x5140a1805701b2 0x3f4088803700a2 0x16c2047c03b000a) (w 0x9c16782f10922 0xec408381ad02a2 0x67c051809f0522 0x18c024804b00a2))) (q (q (w 0x44401b81450286 0xec002810101fa 0x6b20b4c5db01b2 0xedc51e809b1232) (w 0x434450416b833e 0x1440cf816902d6 0xdc03180490096 0xec00280fd0222)) (q (w 0x227201bc08f01b2 0x177401b40498a22 0xf0428084a4806f 0x1cc0c9818680c7) (w 0x23e12d82630516 0x62429281270f59 0x1dc4964111830e 0x4b440c40778cae)))) (q (q (q (w 0xec0d081a30cde 0x1c2423041698316 0xb542508479015e 0x60c01f80830796) (w 0x21241b440af830e 0x10e20b5c371073e 0xbe41d441f18f72 0x9663d98598845f)) (q (w 0xffe3fc814102e5 0x25341e184910251 0x4a628885410fa2 0x61a227c7db0785) (w 0x2a230c3a9103e 0x73c1d683b50292 0x124623987c6876b 0x14440d482bb0ff9))) (q (q (w 0x8d40e582c88a83 0x150628888e30a82 0x151e03e81390309 0x6b22a9c38d1281) (w 0x3644254335866a 0x239c0e486750e9a 0xe3c50a8961035a 0x726093895f071a)) (q (w 0x2a2afc72d0015 0x119c067459388de 0x140c2428962819f 0x16c60d388bc88cf) (w 0xf0a2dac54511c5 0x21b445a45b99182 0x1f7c2c946518786 0x170c3554593895e))))) (q (q (q (q (w 0x14c442185dd0dde 0x23840ea85c70d6e 0xf6444284b50d6e 0x1f1a2e3c0050fbe) (w 0x1444004846f10ce 0xb243f185408d6f 0x22740d48a2a8d7b 0x230420f821b0d7a)) (q (w 0x22442328651077a 0x171c35b800b0a22 0x194423284ae8d7b 0x293435e465190da) (w 0x14442b4800b083e 0x107e2e386b70ca2 0x7f4050c0a104f5 0x22740d68541145e))) (q (q (w 0xec33a85110e56 0x249c0d780ac83fb 0x15a420f81fd0352 0x1f24212804d0cea) (w 0x16c10d8215043a 0x8042e386b70016 0x16e28886511182 0x14443cb87990359)) (q (w 0x7ac0f780a0815b 0x1cac0d685db0b6a 0x137c34340a18a22 0x17f43358087130a) (w 0x16b42cb81770e16 0x224422980a10bb6 0x19d42b48425015a 0x85410e89570aae)))) (q (q (q (w 0x1ca4026840d0436 0x194446082010012 0x1712026c05b0a22 0x134005859308de) (w 0x225a026c5c700b6 0x1344be898d0de2 0x14442e386511182 0x16e04382d6809b)) (q (w 0x1fc2f040a184e2 0x1f3430d407f810a 0x10ec26e84e3007e 0x116425c84b70ece) (w 0x21622183a4807f 0x26fa056c9810ee9 0x20b43c58073024e 0x8c1ec88e082ef))) (q (q (w 0x84c40541fd8b8e 0x1fac495427b871e 0x262c3eb441f8d86 0x110e204855f043a) (w 0x213c2888059115d 0x271c33a4059843a 0x155e321853c8a83 0x258a2afc0871059)) (q (w 0x994053459381e2 0xdc41ae45ad887a 0x96c3fb83b68b6b 0x3bc16289948b8b) (w 0x178623780c68b8f 0x28720e4c1c90e9d 0xe2c49b461b8846 0x19462ee86908c87))))))) (q (q (q (q (q (q (w 0x23aa01bc009006d 0xec45144a5894a 0x9ee0d5827a8cd7 0xe9a01ac1a70069) (w 0x1af60c281a786ae 0x13b235fc2ad0605 0xac3ea46cf88d6 0xc842c385c08dc7)) (q (w 0xb1428586cc8b0f 0x1c8413142c588a2 0x1b3610d85a10a16 0x1bb61ae804306bd) (w 0x1bc61af82f70305 0x224237ec51111b5 0x189c22347018a22 0xf2c21d43bb8776))) (q (q (w 0x189e10d89f8888f 0x19d2384c89f0ce9 0x266c44f42198432 0x1c8e1b887328e43) (w 0x1cae140827f0da5 0x250a2a9c5530015 0x1aaa396c0f50056 0xd3c51e47499056)) (q (w 0x114c26f434f8076 0xba416e85988e97 0x1d9e29b81fc85d3 0x1c7e10182050e3d) (w 0xd8410182050e39 0x4144bc47ad86be 0x16744a541058eca 0x1a9452784b50b66)))) (q (q (q (w 0x1aac2ee86b70d4e 0x2c19289790b67 0x198c2ed88690d56 0xa2c32186890366) (w 0x11ac0aa89a48d6f 0xb9c174846508de 0xd3c0d68391076e 0xa2c32181b30bb6)) (q (w 0xc942ed86aa85cf 0x1adc173897905d3 0xa2c06f86430d12 0x19fc0c581930a4a) (w 0xc02173c6630076 0x41437e86439176 0x19fc35583250d12 0x4142498368820b))) (q (q (w 0x198c173867501be 0xb741c8803b0cfe 0xe441db834f035a 0x62c2ed834f035a) (w 0xb762888642820b 0x124e1db8a3d0fa5 0xa8415582dd1139 0xec3558661064a)) (q (w 0x22ec18142dd81be 0x19d441e82dc8d6f 0xec33f866305ce 0x41452586890352) (w 0x25e4471864285bb 0x21c08846438076 0x190c34486610542 0xc5c0fd81ed0692))))) (q (q (q (q (w 0x19fc06f810505ba 0xb9c33a86630076 0x5bc17085f0820b 0x154c088c39100be) (w 0xa4414a81ad142a 0x240c3f8855083f7 0x6bc45d83d90a5a 0xa8433042dd8602)) (q (w 0x37c01d82dd14d6 0xb7633186ab064a 0x8040fe86c50d49 0x176c0fd82dd10de) (w 0x19d414c81ad04ca 0x190a0fdc291052a 0x19d401d854d03b2 0x25e40fe81d98d12))) (q (q (w 0xa5414c85db0d12 0x4140fd80df05d2 0xec33f866305ce 0xba433f42dd8316) (w 0x2382174c6630076 0x7642d7804d0952 0x75c17489790bb6 0x37c0fd868905ba)) (q (w 0xa6414a8291035a 0xec33f818b020a 0x1ff2082c2e70cc6 0x41429241d78a22) (w 0xdc00541058326 0x21020fdc0f503b3 0x207429b800b0e2a 0x27405384250836)))) (q (q (q (w 0xc426486b900d2 0xb764e081888533 0x1a742fa89d70276 0x1664229819b0d12) (w 0x20740398299091a 0x132435c809d0836 0xbac0b387cf0996 0x7ec08d815f0246)) (q (w 0xd1c3ee833b0592 0x6a414a854f0062 0x55c04a81030736 0x62c01d867f020a) (w 0x1a437083c282cf 0x44c084809d014a 0x4261db815101a6 0x2c0bc81170ebd))) (q (q (w 0x19c0d6419b80ce 0x59c43b42c982ea 0xd0c0b381ac85cf 0x4140c582e7076e) (w 0x208c3fc819a85d3 0xc96005802b0bee 0x1fe408986e1014d 0xdc0a2817502de)) (q (w 0x4141748067064a 0x44e0c582e7076e 0x32c1ff84c911fd 0x414173811301e2) (w 0x46425741138316 0x27641d787110186 0x3c406581ad00ce 0x121425242e78012)))))) (q (q (q (q (q (w 0x232a174c151095e 0xba435c81190c9e 0x249416442e982a2 0x45c25784a50212) (w 0xd0c17382e901a6 0xd0c17381fb076e 0x59c0c58105076e 0x4260b388770226)) (q (w 0x66a089c03b04f5 0x2c0158823004e 0xe2c5058a610226 0x19c505873b064a) (w 0x29841c58343035a 0x59c0c581050212 0x44e14881ac8213 0x4420cdc0f50ef9))) (q (q (w 0x3440cd800b0286 0x59c0c581130686 0x6b2088c1050212 0xa440b3811107ee) (w 0x268c01341118212 0x2d40b780c105e2 0xcc04c84cb07fe 0x344078833b023e)) (q (w 0xb3c4d182f08133 0x5e42658145004e 0xdc02f811f02de 0x3440cd80990016) (w 0x4440d6803b0686 0xa440b3818b020a 0x42414887d30212 0x1c9c257409982ce)))) (q (q (q (w 0x15b409840b58e86 0x27405388830836 0x12d435c876500d6 0x2c4d0802b016a) (w 0x29a035c6ab0316 0x1ae408c87150486 0x1cdc09840b580c2 0x27402880550ea2)) (q (w 0x14603082910e2a 0x1a7437f870b0e95 0x1440868507095e 0x1d72028c1050316) (w 0xb2c2f8868902b2 0x19fc03580b500a2 0xd2c35583170076 0x62c1488105076e))) (q (q (w 0x11b43de869c80a3 0x1d9425a84af08a6 0x14400380f10b66 0xedc1a586ab062e) (w 0x2642a781ad0522 0x1a72028c1050316 0x19ba035c46b123a 0x1e8a028c0510132)) (q (w 0x227441a870308de 0x8743b1855a816b 0x48c1e089a10ade 0x35c0cd40b38166) (w 0x278427987470886 0x2cc26286b91056 0xdc401d83970d56 0x4141a3818b0062))))) (q (q (q (q (w 0x26402881ad0bb6 0x4b439940b38bba 0x2cc1c4866f0d12 0xdc404c803b0cfe) (w 0x1342d840b380a2 0x6cc14589a1072e 0x1c1c05a41098076 0x8fc2ed89710de6)) (q (w 0xdc401d867f0462 0x19d43378689025a 0x26402880b30212 0x14404c8397020a) (w 0x77c00288f0816b 0x4262a581ff10f6 0x35a05ac0b50d4d 0x259408d898d0292))) (q (q (w 0x35e23589531342 0x259408d86fb0ea9 0xfd401a410d9342 0x4240ff83bd077e) (w 0x140d9805903be 0x1a7438586ff021a 0xc414a803b01ae 0x62c2ed8105068e)) (q (w 0x26405a8389035a 0x1774059805106e2 0x1664235869c806b 0x1a24096873309f2) (w 0xdc401d867f0cde 0x1ae229806a80a3 0x1ac49885af0e0d 0x6ac4b883610402)))) (q (q (q (w 0x142035c6890d4e 0xa2c1db82ed05be 0x19fc0c5806b0cea 0x41401a83430076) (w 0xdfc09685db0bba 0x1ccc04c866f0d12 0x19bc344812d06fe 0x14604c803b0cfe)) (q (w 0x1ae29f89d30b19 0x2661b3820114b5 0x16340cd850b1455 0x6a404c82a105c2) (w 0x8044cc40998cea 0x26428986a50d8a 0x1aac33a82650b3e 0x13445d824e8133))) (q (q (w 0x21bc2f882011342 0xa2c33a8099057e 0xe1c2ee83b704ca 0xd41a180510bb6) (w 0x41401d867f0316 0x17a44dd82dc806b 0x81410181b1036e 0xa72028c25104a6)) (q (w 0xedc0d581a90bba 0xd0c01a84450722 0x2a04cc18b020a 0x2ce0d4841501e2) (w 0x1fe4252801b0965 0x3d42fb811b07f6 0xdc05940b5800e 0x3441a181a9082a)))))))))) (q (q (q (q (q (w 0x10b42108602806f 0xdc05a806f02f2 0x41406883430132 0x11141c8818b0356) (w 0x144c482406f806a 0x10840378a070ee6 0x15440b981790f3e 0x176c01b85f7016a)) (q (w 0x3441c880990bba 0x62c0d481ab0686 0xde01a8445020a 0xedc44082330f6d) (w 0x5cc0bc814111a6 0x6b2037c4450316 0xb607a8881005a 0x46c14281ef1245))) (q (q (w 0x76204cc18b082a 0xd4222810501e2 0x2cc1d580988167 0x62c0378393005a) (w 0xdc01a8445020a 0x1a7409d836080df 0x26408240b58d12 0x12ba04cc0b3006a)) (q (w 0x6b4061806d0d72 0x5cc0bc804b0016 0x2cc04c83470756 0xd422281050316) (w 0x8cc46b4099806e 0xb41c9817902a2 0x1bc04c800711a6 0xd422281050316)))) (q (q (q (w 0x6c258406f806e 0x1b435c811d0037 0xeda04cc0f5005a 0x35e1a3811b03ea) (w 0x1b449d89170959 0x2c06180d7035a 0x5e402580990166 0x1114082818b02e6)) (q (w 0x156a025c037006a 0x1a22036c421085a 0x30c06085990e66 0x12340368171024e) (w 0xd1c08f84cb0d72 0x19fc0048877043e 0xe2c1b8806f0076 0x12c1c9802d0166))) (q (q (w 0x41401b8035088a 0x3a40c4406d8316 0x1a2432b87ad00ea 0x1940b881270133) (w 0x22040f0811f0d72 0x19fc036800b10ee 0xdc403786750076 0xe4c01680b30716)) (q (w 0xdc01a84450096 0xba025c18b020a 0x12c2017c4c901ea 0x2cc08e806587e2) (w 0x62c3fc84c9005e 0x12c01a8445020a 0x1962648064805f 0x1aac279882b004d))))) (w 0x35c08f83710996 0x62c0328039068e 0xbc0258035020a 0x658166)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(13,972895727079465095),(19,121510666362994),(22,532372554205112497706848387207),(23,986406528847347745),(26,118210453184545),(27,118210453479457),(29,1581239),(31,299616249482084236729788809222),(36,1117019713261944946),(37,990910128474718241),(38,127008022642802),(39,8117481711128026448011),(40,2176963527267756400654),(44,1080990916712423538),(45,35737349513248),(49,8154429270511741804690),(50,7932969227796245168161),(53,2454458798891347026959589687287852),(56,71334740861516985543000203),(59,9664602186),(60,1080990366084235351),(63,213858165866511),(66,6751801097942783492122),(71,7121231435856306438166),(72,6899902034917157068915),(76,56220363544619702341140506),(80,62126769430560),(86,6863017558367844589683),(87,4206321569051258912790),(89,968380032891273249),(90,119859250167850),(91,544750443698991235197847158899),(99,64987511238522682488291475),(103,64987621918987124745617555),(106,1121499123901980838),(109,986406526431354994),(110,66528171802674),(113,9150620988539992203311),(127,7084342435913606955041),(130,118210453241889),(148,1085494518487900274),(149,990912328303599773),(158,27202970889757340920266758),(166,8117553796211801292946),(168,544759510679549847462585991314),(169,96218878451851),(172,544998779045257243),(173,8892371095453014081650),(174,842208868204658720),(176,11878653994),(180,106113677795387),(181,56522964056007522262638625),(187,842269343424634912),(198,8080642274973436698738),(199,56628540203050),(201,10201727009),(202,129757540212911),(204,105563317993505),(205,64986551926765506207555719),(206,66496713050082214595928203),(210,222104838832168),(211,19647221500737044600807438),(221,31131758528153741401669642),(228,842273747042017394),(235,8560329681782390980722),(237,517970588104056854),(243,2454448892348718348022446475845676),(244,56631425966121),(248,3357699280767576850446),(252,896282853884354658),(254,127008022519922),(261,8486344547104082747565),(262,1040432131183337622),(267,824258247879999602),(268,12550758446),(275,1342132616232787978),(276,35063018219430844759179321),(277,4132561616001103700008),(279,2398324453952643661847),(282,124258371403944),(286,74962256293718160435437736),(288,16108069005),(294,4243016879570935824406),(300,9150580471538992431218),(317,842273197487530099),(318,33852284366665173325643792),(324,132503232192687),(332,295400821059883868239091658075928813248627),(333,1080969475833340078),(343,1035927977437175855),(346,34456636623030742931537938),(347,127003996086386),(349,100617462112370),(351,102816485367922),(352,16107307089),(353,102816619585650),(354,66195440807852690872524870),(355,102816350888050),(357,819754100241612915),(358,544749838977813500052443857011),(361,1040432681274704047),(362,56630755123222),(363,292760367212527630),(369,616564265231618840321659682931),(373,121508719665298),(375,1103506163989913714),(386,16644964535),(387,62127104729102),(388,559614792110191595643278082162),(392,55617340012271044837695502),(399,977399328853729337),(404,4464512927989814886425),(407,6936818045460960985222),(408,19344916285881439817629720),(409,842273745968218226),(410,833266547921584281),(412,8117288054694178029595),(413,64986551913254707258335368),(414,8892371075658583056529),(418,1121498024188764299),(422,9150449855604658192552),(423,9150454350406313246865),(426,2398342472750273396758),(427,2250768515762013560846),(429,960661117706996367161014042647),(433,517946396431958042),(434,8080525187430506422427),(448,224854490456104),(449,16644964417),(458,864795044787683505),(470,124259512213643),(474,8338914712451731021991),(477,4132449019414960472080),(483,27506272508045244336586758),(484,463924643528056905),(488,131956563484842),(497,123314861323729655803740198),(498,120960977182859),(499,8523143422819378454578),(502,62129319895057),(503,131957033328807),(505,986406529921523826),(510,136355549880457),(520,119860459298963),(522,455612715245090992391564951686),(527,8043622685486292820083),(533,4132561620952060362796),(537,6107619347),(546,10470162465),(547,56630687907854),(548,132505379938449),(549,8523413677836462268531),(551,1040455772965273766),(552,1017933924591100018),(555,517967839459205205),(560,6457108059074372829206),(562,118211795902578),(563,995415378846384278),(564,120410819158130),(565,120410953375858),(568,120410684416114),(570,8080637785666051260531),(571,981901281160478835),(576,55310754540297489769226254),(577,7859263322892843270280),(579,8080516178031825715357),(580,102816283836462),(583,3732409073848838952774638649884808),(584,74961924193771443383844978),(585,58337459990950886927212689),(586,8338914727845095194738),(589,56630755123282),(591,123314639863712781514752018),(594,995415378645115026),(595,8486497689285307326664),(605,131953073455153),(606,8375646064413279936594),(607,1035927976699158551),(609,1121522765482598514),(611,136903762043084),(614,75263491412736369298186390),(615,75263048690874751508447377),(616,136354006221005),(617,96768432914478),(620,4464630029826665177143),(628,35738087784477),(636,6567554350629926445082),(637,1085463728873414795),(638,3431499767861029175324),(642,544999333566095415),(643,986407080079573106),(648,15504007282),(649,15436898419),(658,10470228001),(660,8523413684433464967302),(661,1085494518957334663),(663,1040455772025577647),(667,981902925864427635),(672,11677204506),(675,6107168779),(676,842273745229897842),(679,869298093518168209),(683,15053047625036465766440),(686,1017933926067683482),(687,47832447180832),(691,4243161012352003268634),(693,1085470326144606353),(706,950359589014364275),(707,36574249190841887035416598),(708,97863179329587),(709,8523238031401197641866),(713,8154429269961918849171),(714,134155586912370),(715,134155586650226),(716,134154512908402),(717,124258908258418),(720,15168037003),(721,284757040001714394091854381062),(722,63228495716405),(723,1085468127255675049),(725,136905641074802),(726,5903611202507966652465),(727,1117019715275235442),(728,1035927981665935533),(730,103907808657450),(732,124259042656426),(738,477900472245901194203853447218),(739,1121496922798055538),(740,1121524412602171542),(743,7932937721842857205875),(744,63779258458189),(752,64986330538815023928729714),(753,66528171671602),(754,216055242899462),(755,218254266155014),(756,213308745809960),(757,224853617901608),(758,222652312666118),(759,224851335921670),(761,14314966166514163875880),(763,118210990121095),(764,126458535567499),(765,100616656707630),(766,12886179873),(767,3187043),(768,3186983),(769,129755929600175),(770,3186987),(773,8523219982912391184416),(776,1080988170014261420),(777,3186995),(779,1062973769357050028),(780,15838961803),(781,8154384206473894936712),(782,3318099),(783,9150666051479267631279),(784,222656742391880),(785,6863017558368448749683),(787,129757070352523),(788,3187027),(789,981884784526180375),(790,1499200),(792,2176963522319282823190),(793,116010826260627),(794,102266997989527),(795,4464634545524142047297),(799,59379802447931),(802,96218878623889),(803,126455515504777),(804,72542633514826559015665803),(805,972895731307700371),(806,1117016964952383602),(807,14832836817),(808,1974336),(809,136354877808745),(812,544971292731113504),(813,1116998272919207993),(814,517946396431925270),(815,117659959230487),(816,136351656902706),(820,9150404801458388541468),(821,7121285479051029528691),(822,282266651374322594358569009170),(824,544751652587908354480348020884),(825,50031738748950),(827,132506319282349),(829,101709188128800),(837,1035947773545725979),(838,1080983769819512859),(839,1117012566838542363),(842,132502896468107),(844,981902378725490711),(847,8486484158686758821927),(848,4132561616001103659048),(852,1080969476167819296),(857,5369282607),(858,12482994203),(859,8486321959278500765718),(860,119311441690777),(861,544999334170386520),(862,2398342468351690014734),(863,517944196267687955),(864,256731570193645609),(865,102816082632846),(866,463901001410535466),(867,72845861093901949281116299),(868,34759827421229969580310534),(869,100617461899411),(870,788208009444384838),(871,990912328974418034),(872,50031738748942),(873,12886081569),(874,1044962120431952007),(875,842271545871089778),(876,8080642278820318175346),(877,544971292731129894),(878,35738087784496),(879,19647221532262792754774030),(880,118211527385238),(881,61964938354003734032400519),(882,129754184671371),(883,3210111812980367835146),(884,120407060603014),(885,1918682085339187970058),(886,32989308665867),(887,136352328237113),(888,2213875032562933694490),(889,129757875617906),(890,127007687327858),(891,1040432130981970062),(892,544997684231585830),(893,116560246309013),(894,1117019713597489266),(895,14631010331),(896,8523341620242357043314),(897,118211795427475),(898,986391134678147211),(900,1040432681274490926),(901,14631010397),(902,72846304000435343800713352),(903,8080637785668265795699),(904,4482848325663525781442146834940040),(905,120410080493651),(907,1116998273120780461),(908,65289669010057027776749704),(909,102816753819802),(910,17833685210871661313736710),(911,17833574512392270791196678),(912,1040432131384664214),(913,851243555451494426),(914,1116976274834137143),(916,15167873163),(917,97318524526625),(918,65289927174381174294454407),(919,990912328639144083),(920,842269349196808334),(921,517946946456313882),(922,463901551636135983),(923,986406529451376754),(924,8080642281020750618738),(925,56826413324833400894414988),(926,995413729243439254),(927,1080969475833340048),(928,11409399883),(930,1035948325248360595),(932,136347160117308),(934,842273746773524594),(935,842273747041992818),(936,869297544030929050),(937,14564253847),(939,1017933926604423282),(940,118211594494102),(941,120410617782426),(943,118761685377159),(944,124807925784691),(946,66528171720760),(947,1040451375119589511),(948,284745856294081233513821380654),(949,65289927079803932852248712),(950,27506272503542194532073478),(951,1121523313090437255),(952,14027432106),(953,990912328974811250),(954,6863017558368784269427),(955,61057211016662830317445259),(956,842273745968128114),(957,3959832605),(959,48384350666807),(960,1035946675981140168),(961,98967926202513),(962,18136064244234807050354728),(963,109413756493959),(964,4464621029225151258631),(965,47832447057946),(966,14832845001),(967,100617193595030),(968,463901001343385614),(969,508942496047759407),(970,542279700448223087761007190156),(971,1121523315976364201),(972,1121520564311597170),(973,1044962121505898610),(974,4464621023177971605563),(976,120960977617101),(978,12885401659),(979,119860459298951),(980,47832514355250),(981,129757540466892),(983,91816201085026),(984,2147696657),(986,131956563747018),(987,792729753094414482),(989,1121523314097250473),(991,118211594018951),(992,8043753311868605218931),(993,4132561606655254822952),(994,544992183451983894),(995,1117019715409690738),(996,129757875880050),(997,972895730301067417),(1000,132506319544525),(1004,4462667441652123926058495919726737),(1005,127008761258150),(1006,7121285482350571135129),(1007,1040450275608019079),(1008,6899902032168378056819),(1010,103366643654795),(1011,35738087718944),(1012,27506272508045244403736594),(1014,106115422855322),(1015,7584153677),(1017,990912324880171022),(1018,102816082485383),(1020,121510733349021),(1021,1918668573440794230794),(1022,8560329705972183711912),(1023,6863013045421294633075),(1024,63227757641747),(1025,517964540790104090),(1026,1040450825297166450),(1027,35738087784480),(1028,990912325082046578),(1029,6936818044912748806259),(1030,134705007009907),(1031,65288783422205408773849233),(1032,129757540073547),(1033,517970588104065111),(1034,508942496047685664),(1035,59848248285541806252294279),(1037,130306826453197),(1040,1121511768487010418),(1041,53199119357155448965939336),(1042,6936818046562150465651),(1043,1017924578943811722),(1044,986399382491603098),(1045,66528171753532),(1046,47832447057934),(1048,59927343505434),(1049,1117016967099867250),(1051,981904029939548275),(1052,517963990832963606),(1053,102815478431790),(1055,1117024664621359281),(1058,116009685147786),(1059,129757540466897),(1061,3154329622),(1062,127008760848519),(1063,127007150391410),(1064,869290946491195534),(1065,66496823744058005826723980),(1066,869297543829495962),(1067,106115422871725),(1068,224854087524358),(1069,66524815990816),(1070,1747432393037717551),(1071,222657211752454),(1072,1819489987075645487),(1073,102816485294234),(1074,986394433816969373),(1077,103366643802266),(1078,127008157302898),(1079,869297544567799922),(1080,1017933376177651850),(1081,1017933375103950986),(1082,846779544618819698),(1084,1121520564580032626),(1085,1035927981531652239),(1086,1040428282691272873),(1087,103366643761299),(1088,106115288629401),(1089,986406525491798130),(1091,8523382168583801094294),(1092,7084391993653597536410),(1093,864795044317896860),(1094,66528171884636),(1095,98416425255046),(1097,1035946121862733938),(1098,103915929870504),(1099,1017933926738837618),(1100,544971293066715168),(1101,36574249199849636515774492),(1103,1040432681274695830),(1106,131957301944492),(1107,109408319979558),(1108,517946396499173414),(1109,9150666052579047956630),(1110,34758831188952601950822447),(1111,1080988167933608090),(1112,127008760782983),(1113,66528171851832),(1115,9150666051479267565703),(1116,72844680538322124993282214),(1117,126456051392551),(1119,32439284441130),(1120,15168282794),(1121,56630687957006),(1122,508942495175229478),(1123,3154378774),(1124,48384350765111),(1126,463901001410535438),(1127,35738087735338),(1130,85221816000646),(1132,1085494515534741673),(1133,1117016964818419826),(1134,986399381686542483),(1135,1040455773099180166),(1136,127006881923186),(1137,127558852329586),(1138,102816753819818),(1139,842274846889312426),(1140,508963386433069073),(1142,968374537145409671),(1143,292766415063482400),(1144,435806883542358030672054009992),(1145,1318502717786347765770225310580742),(1146,3357699280217485934598),(1147,19647221532260593261871119),(1148,65289410557456870878118033),(1149,544997684567400496),(1150,8043627195683057139855),(1152,842273747780182166),(1155,39216688545572550453213186462837874828),(1157,1117024664621293736),(1158,136353804386393),(1159,96768768655499),(1160,12886147105),(1161,1017933375036678290),(1162,4464621031973259255856),(1164,65288783476248604570755208),(1165,8117432186374928293921),(1167,1017931725836279922),(1168,27381350499),(1170,981886983751221391),(1171,9150666051479267508390),(1172,132502896615590),(1173,9866182799),(1175,8117432186925086769185),(1176,131956563345578),(1177,981902374229180438),(1178,544971292999606304),(1179,103366643810479),(1180,981870491076845706),(1181,64987289796530653948436616),(1182,468430991934283823),(1183,968375087236792473),(1185,7969808679346279465096),(1186,842273747646120104),(1187,1116992770998689846),(1188,8043694750228364476572),(1189,544999334170386488),(1191,986407080079450226),(1192,102815679758382),(1193,120410617634955),(1194,1085463728873414798),(1195,995413728706117746),(1196,6899906535768945041562),(1197,8117481728719608438817),(1198,117268202845092329975832614),(1199,846779546565165170),(1203,8892371076209278574706),(1204,6899870498173819601010),(1205,1040432681274720431),(1206,91812912316438),(1207,869297544567668850),(1209,1040437628540108969),(1210,8080516174183870578843),(1211,299616552525285951623789969448),(1212,517946396499173398),(1213,1080966169512763424),(1215,3221610534),(1217,55315034689386229911437448),(1219,6863013050369298194547),(1220,96768768655403),(1222,986406526230118514),(1223,4966629423),(1224,56630687907887),(1225,47832514355238),(1227,132505849667754),(1228,15168053418),(1230,124802690867250),(1231,1000362545920833692255079727143),(1232,118207768879242),(1235,131956563468463),(1236,1017933924859535474),(1237,1040449172807925874),(1238,102262299353139),(1239,130298302439483),(1240,990912327095312498),(1241,869295894964731965),(1242,50031738871830),(1243,828762948562706567),(1244,869297544165146785),(1245,213858971246598),(1246,8338910223695174844530),(1247,102816082509966),(1248,213858702778378),(1249,27381252195),(1250,4464621020979015458849),(1251,3154378778),(1252,2029367053930761338907),(1253,2176950012070290743302),(1254,544998783407841367),(1255,50032141623346),(1256,26106183779),(1258,222654258888719),(1259,6107578379),(1261,13557440685),(1262,6973707030560253460595),(1263,50031738871840),(1265,65288746582760457151651976),(1266,103916399558813),(1267,8855423554761667068018),(1268,211690075019395083),(1269,11677204502),(1270,1819486138248028170),(1271,102816283836555),(1272,1745010695),(1273,537328847096122236276697055372),(1274,1040455772226789511),(1275,132503232192657),(1278,1080990916712718450),(1280,72845455256526777952116872),(1282,119857237680263),(1283,119859250946183),(1284,66498483964537087903039633),(1288,65288746528717261354746001),(1290,102814874558598),(1291,833266548458487961),(1292,62870046285209169762017416),(1293,55616823422429918951276689),(1299,2176945510119796596750),(1300,98967926169768),(1305,120410147537030),(1309,7121285486748886106257),(1317,7121285486749087408273),(1318,124258371461259),(1319,544997684231733304),(1320,14905478146905801613352),(1322,31736664204860319722733592),(1325,3221610538),(1328,7121285486749087408281),(1333,986394433817034909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570227,get4 s2570227 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570227 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5c0178765004d 0x4741a586ab096a 0x2cc032811b0096 0x9a032c1050316) (w 0x8e40b78a0704f6 0xb41c9802f0076 0x1114025818b006e 0x1b60828065006a)) (q (w 0x12d43ef894b0d49 0x1a9c013859f0eca 0x3d4025802f062e 0x1b41db834b0d56) (w 0xdc032802d0726 0xd4082818b088a 0xf4c1e1402d8bba 0x41407a80b2805f))) (q (q (w 0x19620588288097 0x2641b089890ce9 0x1a2434e813b0d12 0xedc1b8815f00ca) (w 0x7840fa87dd03de 0x12c41f883c30072 0x48c01d867f01a6 0x32c005818b0096)) (q (w 0xd42228105005a 0x4140c581230036 0xdec16d401b8096 0x14418d82a30b52) (w 0x6bc40b40398d12 0x1aca032c08704a6 0xd42ee83c50582 0x45402580650cea)))) (q (q (q (w 0x1cac33a82650036 0x6b41c9818b076e 0xd42228037005a 0x10344ed4065820a) (w 0xe603a803880db 0xedc032806d0015 0xdc0c581ad0726 0x1ae4222802d0196)) (q (w 0x19601a81050036 0x19fc01cc0390cad 0x177406484bb0076 0xb401a85db0d56) (w 0xf14183406f848a 0x195c46686a50a5a 0x9940fb81eb010e 0x11140378a610d4e))) (q (q (w 0x41401d867f0bba 0x2452037c065006a 0x1a943728a4f0ac2 0x1a9c0e281c70016) (w 0x1d9c2aa882880eb 0x984455800b1162 0x11140ff890f04b6 0x2d418d87fa8133)) (q (w 0x9dc01e83e50b86 0x71c03a800b0ca6 0x195c3538099038a 0x19fc2ed86ab0bba) (w 0x132425a804b0076 0xdc40f0801b022a 0xedc0af80cb05d6 0xa14530802d0316))))) (q (q (q (q (w 0x414032806f0cea 0x2a00dc035088a 0x19648782610ebe 0x9ec352853103ad) (w 0x91401c88e90af6 0xe6353865704e6 0x1a240d788a90099 0x19d442b80650b62)) (q (w 0x176c35580c90072 0xc5c025803b0cfe 0x32c1a381ad022e 0x11142ee8037005a) (w 0x6c1d88105006a 0xd42ee82c08037 0x109c04e401b8036 0x1b8c35c402d814a))) (q (q (w 0x62c3b989110da6 0xd6441894f0036 0xd43fc84c91221 0xd600d85fd129e) (w 0x24442fe85f70ff1 0x144c41340378036 0x8400f80050a5a 0x51c01a87bf09ce)) (q (w 0x1ae4034809f0116 0x2444015818b0bfa 0x20fa01ac01b0da6 0x139c21780350afa) (w 0x29c26580370f7e 0x17f435c8069013e 0x1b4c488802b0316 0x4ac2fe40358036)))) (q (q (q (w 0x5d406883950036 0x1a405380350f2a 0x17f401b818b0d72 0x6c48886d30056) (w 0x5d40f98894806b 0xf5438c4037814e 0x1a403383c3035a 0x12e3af809e8073)) (q (w 0x47409180d30072 0x3d401580350e5a 0x62c48885fd0da6 0xac02540358036) (w 0x244400d86d30316 0x6c488404b8036 0x474069803880cb 0x1b4c015872d0246))) (q (q (w 0x62c025806501ea 0xe600d85fd0036 0x260c0cd834d02f1 0x280414b81ad01a2) (w 0xac05384cb01ea 0x17f435c80690316 0x12e00d80390da6 0x15240aa80370625)) (q (w 0xa6c00f8007000a 0x62c04f808b014e 0xde36985fd00d2 0x1a92037c0731199) (w 0x19fc0378075809a 0x14dc031804b006e 0x3d401a80070f7e 0x22c33a80a704ca)))))) (q (q (q (q (q (w 0x1a40c5802b013e 0x6c36985fd0d72 0xd600d89110072 0x244201bc01b0da5) (w 0xde00d80370056 0x98413181f31451 0x7cc51487708073 0xf0c016872d0246)) (q (w 0x474069875f0bee 0x17f4488803701ea 0x62c00d86d3006a 0x112426585de805b) (w 0x244401686d3098a 0x1a42016c0350036 0x293c2bd80358742 0x50427540378a66))) (q (q (w 0xf94005404b88da 0x6c2fe802d0096 0xe8402886748097 0x17544bc877705b2) (w 0x233c0be817b0402 0x1a441bc82ab06be 0x6c36986890bfa 0x29a031c02d0016)) (q (w 0x284437081ad13b6 0x18c33f80f71306 0x140435c84f30316 0x24443fc803300be) (w 0x51402589570da6 0x6c2fe802d0016 0x1fe435c88f880c7 0x140403180f10196)))) (q (q (q (w 0x1b4c2fe89110096 0x3441ca404b8036 0x18e02f819d02ea 0x14043fc80331275) (w 0x5cc16f867080df 0x32c23680c700de 0xb40c5840f0016 0x6c36985fd1222)) (q (w 0x6c2fe804b0dd2 0x16b4129404b805a 0xe7c4bc406f8872 0x214c23b40998e66) (w 0x2ce1e08423084e 0x192c069819d0015 0x62c05983c308ce 0x3dc36985fd005a))) (q (q (w 0x19d205ac01b1222 0x249402b86f70d66 0x13405a80c30016 0xf741e2804b087a) (w 0x244407b83eb005a 0xb3205ac4a30036 0x149c18a87ff0572 0x109c212804d108e)) (q (w 0x2d4257873d0d72 0x17f4488818b01ee 0xb41ee801b0096 0x136402640b587d6) (w 0x132c3a980c78d56 0xfac01683dd1222 0xaac2f140c98036 0x35e257804d08a6))))) (q (q (q (q (w 0x12a4380837909b1 0x1a2448880d701e2 0x6c33f804b0d3a 0x10942ec844c81af) (w 0x14c08380fe81eb 0x108c3b8819d00c6 0x62c30c85d9089a 0x1b4c2fe805f1222)) (q (w 0x1aac07a80f10016 0x19fc1bc80c901ae 0x1a24025869d016a 0x24441f5802d07ba) (w 0x30c23b40f58036 0x11341e080b38166 0x3d4257804d0bb2 0x24440c580d70d56))) (q (q (w 0xfac01683dd0bfa 0x2d433f83790192 0x6c344804b0d3a 0x244426580c6816b) (w 0x1d2063c3790036 0x1aac25a86a7006e 0x2cc00d89110996 0x17f421e818b0966)) (q (w 0x1ae426286d30892 0x3fa01bc01b1222 0xdc449283a304ca 0x19fc0a881710642) (w 0x43c07b80f10216 0x17f4025818b006e 0x193c26586ab016a 0x6c48886b9084e)))) (q (q (q (w 0x1d623284aa806f 0x36424283390131 0x1d40c584b10956 0x19fc224807581a6) (w 0x17f402f89110f96 0x2462059c01b0da6 0x26e3c1809b068a 0x15c12e86f303b9)) (q (w 0x41c2268171084a 0x26c04e80310066 0x17c488818b0112 0x19d204dc6d30bfa) (w 0x1a742ef809b136a 0x2c05989110f96 0x12c406c8689005a 0xdc25584a50f82))) (q (q (w 0x26e02580b50036 0x213a04ec2790bd1 0x1d404d40b380ae 0x17f4016800b00be) (w 0x1f2c33f86890da6 0x6c48880b5006e 0x1d407884b080eb 0x6c48880b5006e)) (q (w 0x174a01bc01b0d22 0x1f0203ac59f0f4a 0x1eac1de83c107ba 0x1d42b08513005a) (w 0x6c344804b0d56 0xa3c14986168137 0x1aec29886a70b06 0xdc04d84b50b7a))))))) (q (q (q (q (q (q (w 0x15842cf86d30a26 0x1a2435286ab00ea 0x3c4449409b8036 0x293c01a88fa816b) (w 0x10bc2b085690d4e 0x12d435c86ab081a 0x6c369805f0d4a 0x27c4928062806b)) (q (w 0xf741f880c9814e 0xdc0c580350962 0x2c02f804b004e 0x17f40168065016a) (w 0xd600d86d30136 0x1e0c03988cd0ce9 0x41c053809f04ca 0x15d206bc05f01a2))) (q (q (w 0x15a435386530862 0xf0c21781890ac2 0x1a74229846509c6 0x3d4087878081eb) (w 0x49c492809f0066 0x19fc06b8171009e 0x17c01a80d901ee 0x62c36986a50016)) (q (w 0x6c2fe8037005a 0x26c05a804b004e 0x30c504403580ca 0x32c38184af0786) (w 0x2494051404f81e2 0x17c0a8819d072a 0x3dc06b867e80cb 0x17c064409b8316)))) (q (q (q (w 0x5c404d84b08193 0x132c352892507ba 0x2c064803300be 0x244402585fd005a) (w 0x62c01b80350da6 0xa6c032409b8036 0x12c40ee810704c6 0x18c02b83dd0f96)) (q (w 0xc4019809b0146 0x2444265804b0192 0xb4005805f0bb2 0xdc01a86d30bfa) (w 0x129a02bc01b0316 0x132c02580570f1a 0x15e01a801b1222 0x32c25888f907b9))) (q (q (w 0x1b4c265805701e2 0x6c01a89110bfa 0x8c42ad4035805a 0x30c0b782e5035a) (w 0x1dac257811f0062 0x15e06580f10316 0x1aac25a83170b81 0x6c06386908137)) (q (w 0x2952063c89f0cfe 0xde404385bd00a2 0x20ac132822d06f6 0x24c0518765111a) (w 0x167c04d80c70cea 0x15c25a84cb0d56 0x1a4214841d004e 0x62c1e186890d3a))))) (q (q (q (q (w 0x40c01b804b005a 0xd438180f10012 0x132447c405189e6 0x6c2b0807480af) (w 0x834399867e8137 0x10bc200898f0cea 0x12cc1e282b70136 0x3041b886890d56)) (q (w 0x5e426581270186 0x144034804f02e2 0xdc0c580570786 0x32c01a870301e2) (w 0x6c2fe801b0da6 0x14627d8674809f 0xd0417183ef0ffd 0x1ccc33f80f70f96))) (q (q (w 0x13c34487490bb2 0x4ec025802709e6 0x12c34483790d3a 0x19202bc01b0d22) (w 0x34c08f815105ca 0x62c07b84af08ee 0x1b4c2fe80370096 0x6c016804f0016)) (q (w 0x49c391406580ae 0x322060c17102a2 0x34c23b84af020e 0x13c00580370316) (w 0x6c36985fd005a 0x19fc060804b00ae 0x1a24025818b00ca 0xb4027800b00be)))) (q (q (q (w 0x15c00d86d30bfa 0x306147867480cb 0x62c0b8895b0165 0x13c005805f006a) (w 0x6c36985fd005a 0x213a059c06500ae 0x41c04f805500a6 0x17c01a80370316)) (q (w 0x1b4c016804f0016 0x6c2fe80b300ca 0x29c0f9812280cb 0x1c405140c78062) (w 0x31c0d68395047e 0x19425883d30786 0x17c01a80370316 0x1b4c016804f0016))) (q (q (w 0x2cc06980d100ae 0x241a032c01b0bfa 0xcc0d683c30476 0x249404f80a30062) (w 0x3440698065125e 0x2c02f80570166 0x6c0c585fd0da6 0x13c01b804b005a)) (q (w 0x5e449289f280af 0x1b4c2fe818b125e 0x9c3d2882a80cb 0x1a2401b806509e6) (w 0x17c26586ab0096 0x17f4016804f0016 0x19600d80570da6 0x1f62038c4f31055)))))) (q (q (q (q (q (w 0x17f40c5807100c6 0x249442780638da6 0xd401b805500a6 0x131426483c30096) (w 0x13c00584cb0d56 0xdc400d8057005a 0x256c217404b80ca 0x14e36985fd00be)) (q (w 0x26c029816300c5 0x27c0878115009a 0x17c03283710096 0x1a2400583c30d56) (w 0x132426585fd0da6 0x62c0278057098a 0xd401b802d0036 0x286201ac01b1222))) (q (q (w 0x2c01983f300aa 0x1cdc3ad85930ff2 0x62c0a3846b0d9e 0x1b4c2fe8911005a) (w 0x5d201bc0350036 0x62c0a1805f004e 0x32c2f0404b806a 0xb400586d7027e)) (q (w 0x6c2fe8911006a 0x13c0a189ee809f 0x14e00d80350bfa 0x183418180e50bcd) (w 0x1bc1118209079e 0x1a940dc88cd0f22 0x174427867500e6 0x17c01e818b0eee)))) (q (q (q (w 0x1ada01ec6d30bfa 0x1b8422480d900b2 0xf0c361809f0cea 0xa8401e840d00aa) (w 0xe340d6803100a6 0xd440c5804b071e 0x1b4c02f80371222 0x50c3bc867f043a)) (q (w 0xd400d85fd009e 0x34c013891a807b 0xd401b8911007a 0x9e00d85fd009e) (w 0xde068838d02dd 0x84419782cb06d9 0xe3c39d800b0286 0xb40c581ab00ce))) (q (q (w 0x1b4c2fe8911006a 0xa6201ec0270036 0x1b4c0c580f70f1e 0x9c00d89110bfa) (w 0x1d9418f86908097 0x132c355804b096a 0x6b40a18009004e 0x17f401a8911007a)) (q (w 0x1f84013404b8036 0x6c2fe81430012 0x3dc5084009806a 0x1b4c01e81ad0012) (w 0x12c0c5801b1222 0x24442fe8143006e 0x87400d818b006a 0x7cc3884009806a))))) (q (q (q (q (w 0x5c40d680310676 0x4fc07880cb006e 0xb40c580090016 0x1b4c2fe8911006a) (w 0x33a004c03d0036 0xc41e181ad057a 0x4fc07880cb11f2 0x1a400586b91276)) (q (w 0x1b4c01e800900be 0x6c0c589110bfa 0xb5a004c035005a 0x120c239401b84e2) (w 0xd72013c0090316 0x17a44ae820305ea 0xc641cf86df00fe 0x101a016c3a1063a))) (q (q (w 0x216201ac5e70c4a 0x79436040378106 0x12e1418674807b 0x19d2027c8570ce9) (w 0x1eec33a40538e62 0x15e150858880ab 0x19d202ec8390d45 0x26fc33a406382ee)) (q (w 0x17bc49083c880cb 0x161c24e406791ea 0x1be4fe867480d3 0x1c601d827f0b61) (w 0x1fe0df85ed0c11 0x1da204dc6b50d39 0x4dc0c440a3873a 0x6fc30385e500fa)))) (q (q (q (w 0xaac4bc83030646 0x31e4e185908167 0x8f202ec06900b9 0x3b432e40c98896) (w 0x35e141820a819f 0x28e3f380a3100d 0x16c2078c039113d 0xd0416940f58502)) (q (w 0x143c2f7863a81ef 0x74439080f081ff 0x61406c807301e3 0x41e04d81058306) (w 0x1a2435589350cfd 0x41c085c6910213 0x2734418842a820f 0x4ec271840300ea))) (q (q (w 0x1a7434486ab08b2 0x145408380090d36 0x26c4e340758ae2 0x43603a81078cea) (w 0x17bc31d850d1399 0x10cc4da89d701d6 0x1a6c34486ab08b2 0x19d428a810d0012)) (q (w 0x236a03ac69d00ea 0x436288804d0c6a 0x1f6c086852b07b5 0x14440e889670a5e) (w 0x41c03a810b021b 0x213c4608410820f 0xd841508201137a 0x1a441bc810b939e)))))))) (q (q (q (q (q (q (q (w 0x24344813b0a22 0x1d634e8075020e 0xcd2083c92b0ffd 0x74419e82d30c8a) (w 0x13434d410f851e 0x402088c0d901da 0x49408f802b017e 0x150409d81048227)) (q (w 0x416344869d0276 0x196403e827911e5 0xbfc1ba80e90da2 0x1aac35382ab0e66) (w 0x1a2409d867f0dde 0x45634e810500ea 0x212a08bc0750d4d 0x25ac33a80870622))) (q (q (w 0xe7c1d0835f0542 0x1b9c2504119862e 0x142c25e845701b2 0x326004869b0192) (w 0x3ac1a985ef018d 0x9c4425879304a2 0x4640648675010e 0x31e004869b0a2a)) (q (w 0x31c33f80ed0131 0x10cc27189d70806 0x1a7404d84591006 0x2434d80750d12) (w 0x2663488117022a 0x272063c5110c3d 0xea44e0837506e6 0x1f4377867f074a)))) (q (q (q (w 0x41434486d10ce6 0x201c343409d822e 0x274351867d0642 0x1e9a04ec691020a) (w 0x8044d5884f1182 0x21c1298251035e 0x31c353867504e2 0x26403a80090a22)) (q (w 0x1c4d54075813a 0xa844c989bd035e 0x26428886ef05fe 0x2434d867f01da) (w 0x1d63488075013a 0x2660e8810701e1 0x2c2c087870da9 0x1bdc13080ad0436))) (q (q (w 0x61c2308073062e 0x2660e8809901b2 0x21c35e826f0cad 0x26634480990cea) (w 0x276147867b05a5 0x174a064c24906c1 0x167c42d882b0d42 0x69c135826706f2)) (q (w 0x3243f340f1810e 0x19d4078818506f2 0x26434486ab013a 0x17b430740998ae2) (w 0x422064c207013b 0x182a04cc5df0132 0x7044f440f186f2 0x9d413c88f6820b))))) (q (q (q (q (w 0x2172083c8ef030e 0xe9407589bb064e 0x21c46389c70d7a 0x43437783a48213) (w 0x1a6c1bc81090cea 0x1a2404c80750252 0x28433a41098d56 0x41a063c6a7018e)) (q (w 0x1a9c063867f0222 0x26604c86890212 0x1a42034c0ed00d1 0xadc38040998132) (w 0x31e288875708d2 0x42627983791055 0x128424e84b70dcd 0x4dc09984ed08a6))) (q (q (w 0x79a086c84b024e 0x1d941d185bf054e 0x5ec08c835f1062 0x20ac2e98419021a) (w 0x19d408483790b3e 0x1d428a8571021e 0x1aac34489110d36 0x42604c80090da6)) (q (w 0x13cc3fc83df0f39 0x1b2c50b410f8bfa 0x261c0058645015a 0x10fc3f9411583a2) (w 0x436425810d024e 0x164429d84990b85 0x18241a9850d0382 0x4642f683a30c72)))) (q (q (q (w 0x4340bd80e701d6 0x9c41288253040a 0xf9408a8675010e 0xbcc08486a7021e) (w 0x244434d80750a2a 0x1b4c2fe86ab0d12 0x25e2084c0990012 0x42433f86ef01da)) (q (w 0x26400486890d36 0x13944d787c88213 0x17f427984ff0f8e 0x6b44fb8822821b) (w 0x22c4015833d13c6 0xf5c386410f8a22 0x43c06383c30892 0xac288815b0fa2))) (q (q (w 0xf94404800b0bbe 0x24440c58075021a 0x2436985fd0d12 0x1d634881090132) (w 0x4b41bb86f109d1 0x42607481868133 0x60a086c98d0d35 0x17ba01bc187006e)) (q (w 0x43e01b80e901ca 0x2a08ac12706c1 0x8aa08bc7450b9e 0x216c2ea85d30656) (w 0x167c1bc88070fce 0x4662b886890d56 0x198c150893f0d35 0xc9c196878512ee)))))) (q (q (q (q (q (w 0x19fc13c847f062e 0x14143f3882b074a 0x1aec29983790c6e 0x1a94353897b0b3e) (w 0x1d408c86890d56 0x3b405741198d22 0x19fc0768354824b 0x3b408641298dde)) (q (w 0xaec01c410d81b2 0x3ec0e788ed0626 0x9e413a88f28263 0x4c20a0c8ef00fa) (w 0x22c33a41319106 0x5461bc80848117 0x201c1b0832b0dd5 0x1f434483790fce))) (q (q (w 0x26c0c2885b138e 0x54434441558d56 0x104c022803482a3 0x28ca0adc8c30876) (w 0x1b644c6873701f6 0x3ac0ad40fb824e 0x59e05786a482c7 0xacc46782230349)) (q (w 0x3ac00185ed0c2a 0xc9c3f381e502ce 0x13541798379074a 0x1aac34d8133026e) (w 0x55408c807501f6 0x2ac33640038d12 0xd7c1b081e5064e 0x1aac3f383a50306)))) (q (q (q (w 0x1a24001837905e6 0x26844c640038232 0x1bc4334812701b6 0xde41d2867f0132) (w 0x264094869a8133 0x1a241bc83a50cb6 0xe08c81550006 0xc4c15d81c30359)) (q (w 0xc3484099861e 0x76c075803e8007 0xfe40983cb0866 0x2ae27087410bad) (w 0x1f416a84b90ed9 0x138c223817f0106 0x1fa207dc0090d36 0x135c24d84a10972))) (q (q (w 0x10cc27b84f501f6 0x3ee004869b0796 0xde41b082010156 0x3c37c40ab8d3a) (w 0x12e424b81890eda 0xe8447d41198932 0x4a635d8a4f0b9a 0x1a2403a80ab0d49)) (q (w 0x2ae001809b0d56 0x2434d84b91389 0x3ac03388c282ab 0x116c16a840502fe) (w 0x101408c80090d36 0x14cc004869b0fde 0x4a2033c4e109be 0x1fbc3ce84fd08fe))))) (q (q (q (q (w 0xeea08cc53302aa 0x111c25c84b70826 0x1a6c08c82d51186 0x65c0bd817d0012) (w 0x1aac35284d50322 0x1f425c86c88233 0x62416a89f10942 0x204422341298796)) (q (w 0x10642b0812902fe 0x144c2cf882b0ba6 0x80435280090d36 0x2c42f7849e8253) (w 0x6244f884a100fa 0x104c02380348163 0x3ac07388c3088e 0xf2c09480b102fe))) (q (q (w 0xd7c35280090d36 0x1aac08c837906c2 0xc05584d50d12 0x4cc0ad400380ea) (w 0x2434d83cb02fa 0xe0018690806b 0x20c0a040478bb2 0x20e04181088157)) (q (w 0x542073c0f91125 0xd6c40340eb8136 0x19cc368807d1382 0x1a2434e809b0cfe) (w 0x1ed427740eb81d6 0x238401285c881f3 0x103c00581d511c6 0x1e5c2288799046a)))) (q (q (q (w 0xcfc31140258a22 0x176407886a68213 0x45a078c6890006 0x1a9c0508675075a) (w 0x3c428980eb0bb2 0x15cc21a41178006 0x13c40d784010a3a 0x26dc0058633015a)) (q (w 0xc5c0938265075a 0xde43f38807010a 0x176435380a10cea 0x144c08b869b0796) (w 0xc07580f10d4a 0x1b445240858d12 0x634313814d0a12 0x11ac098800b01b6))) (q (q (w 0x19d2036c4c301ce 0x1a241bc806d102a 0x2a036c6a7004a 0xc4c04c81cf02a6) (w 0x198c32b8341058a 0x364070867507da 0x1a6c1e580af0142 0x1a9402386a700da)) (q (w 0x13540018085004a 0x78c03f404781d6 0x1a24339869c80db 0x1fe01d867f0222) (w 0x1a3c099800f0165 0x61c0c188c70606 0x277c103400f8556 0x179c3068733044a))))))) (q (q (q (q (q (q (w 0x39407486d10082 0x3c34e813b06c6 0x1a242ed807f0a2a 0x1fe01d867e801f) (w 0x1e8435c400f801e 0x19bc25787590ff2 0xaac2f1877b08a6 0x1a2406c80ed0d36)) (q (w 0x231c09980b2810b 0x198404180850306 0xec35586890556 0x322042c00f0a2a) (w 0xba020c2250082 0xbe25784b108c6 0x2a04cc0850221 0x14441d688b71066))) (q (q (w 0x2144f5800f0bba 0x1b4181400f8132 0x1b615589790266 0xec33f85db001d) (w 0x2161ef83c2801f 0x21b204cc6b9005d 0x1c7c12840af89a2 0x91c2da83b68167)) (q (w 0xb642c640c984ca 0x18ec06480b30a1a 0x33c0db81b110b2 0xbfc0be8133062e) (w 0x62c28a82ab1096 0x1a6c01d867f01da 0x2ce344800f0012 0xa14493899d0d55)))) (q (q (q (w 0xc5c06781af0b8a 0x3b40c582ab05fe 0x2434d803b0cfe 0x2cc33a800f0d12) (w 0x18ec4cf40b38bb6 0x4cc42c82030bda 0xaac39986ed06ba 0x5f41ab40e1836e)) (q (w 0x32606480e1049a 0x322059c5dd0165 0x3b417f83170316 0x2434d80cf0556) (w 0xc0a064c03b0cfe 0xf0c3ed81af144e 0x49c0be80f90812 0x386004869b01da))) (q (q (w 0xc5c2cd88450245 0x6bc18183010542 0x20141e187db0066 0x39e288840f0812) (w 0x19d407680e11095 0x19fc004869b0a22 0xec059800f018e 0x3b404d884a81c3)) (q (w 0x2434d803b0cfe 0x3860708675001e 0xc0c18b81af0b89 0xc5c4d940eb85fe) (w 0x232408f890c81e3 0x1bd422980bf0172 0xc0c18082a1062e 0x22dc4d5800b035e))))) (q (q (q (q (w 0x14442ed85a1015e 0x19fc076818b01c2 0x3c004869b0076 0x3e34485dd0166) (w 0x19fc06481b9019d 0x2ce01d80090d36 0x2e613682690e39 0x16442c6847d08bd)) (q (w 0x8040d78262817f 0x6240398363019e 0x3c35240c981da 0x61c00886f881c3) (w 0x22a2008c0e9037a 0x26ec2f48317036a 0x20c1b8837d076e 0x22fc1ae828b0342))) (q (q (w 0x24c4200820100ee 0x19bc353812701f2 0xec33f82ab025a 0x23a038c0710a26) (w 0x36c06c89a10aaa 0xec24a898d0e6e 0x23c092869a811f 0x18ec287851b035e)) (q (w 0x1aac329801110b2 0x26c33780710bb6 0x3c01d867f0d4e 0x38409d812d024e) (w 0xd8c07280408023 0x12ca006c00d0e66 0x1254235850b03f2 0x6142ed800d0d56)))) (q (q (q (w 0x60c07680d90d36 0xec33f86a50d4e 0x1060088245001e 0x60c0c2800d00fd) (w 0x1eba006c011048a 0x195c31d88510a1e 0x1cc2a387b1021e 0x194c01d867f030a)) (q (w 0x176c35286a70d3a 0x440078041001a 0x9941e883b6801b 0x80418b81a3119a) (w 0x22a432a81810c56 0x1a7c47483031392 0xec09d868b0d1a 0xaac00785130cea))) (q (q (w 0xd6405c86c48023 0x49c08688c68083 0xc6c2ed868e80e3 0x80c13682fd1396) (w 0x3a43c888cd06b2 0x3c34f868b0302 0x10203fc13b0076 0x1fc0c383030102)) (q (w 0x4dc345868d0d3e 0x106007803b0276 0x99435c880f0925 0x19bc10088cd0aba) (w 0x4b400889c90302 0x23a432b8169024e 0xc5c28986a50d4e 0x37c33180d91152)))))) (q (q (q (q (q (w 0x33c34d82ab0d6e 0x3c01d86751176 0x460068675138e 0x444e380710081) (w 0xec33f800d0cea 0x6e43188790801b 0x3e420080768023 0x32407581270516)) (q (w 0x144c15580b30cea 0x19fc34d80ed0316 0x10601d80090d4e 0x1a6c01a83cb0f11) (w 0x3aa038c4d50012 0xfb405886570516 0x1aac03880ed0796 0x19fc34d818b0bb6))) (q (q (w 0xec00486a509aa 0x3b40be801080e3 0x19d442580090d36 0x1a94353804100e2) (w 0x2434d80ed001e 0x4601d800d0cfe 0x2cc33a809b0191 0x24008867f0d36)) (q (w 0xc02020c03b001a 0x8040d7836101e2 0x15ea038c25f04c2 0xa2c3298657012e) (w 0x62c03885db04ca 0x1c6039803b0cfe 0x3fc10181e90e39 0x2e41548301049e)))) (q (q (q (w 0x1adc45d808100f6 0x1040c480710cea 0x4435286a70136 0x2434d80ed001e) (w 0x177401d800d0cfe 0x17b44f6400d8d12 0x1e4446680430446 0x3e07280e90302)) (q (w 0x19d2008c50d0b21 0x83c33a40418516 0x1de0e7867480e3 0x19d203fc1d30ce9) (w 0x1b5433a4081838a 0x25e12d8674811f 0x19d2058c28d0ce9 0x74433a40b384c6))) (q (q (w 0x32614286748173 0x24a06dc2570ce9 0x22433a4093848a 0x38614386748113) (w 0x19d2075c2450ff9 0x24433a40f18c06 0x43612285288123 0x19d2087c87d0ce9)) (q (w 0x21cc33a41178f6e 0x47e4aa86748233 0x19d2092c7390ce9 0x25d433a412991ce) (w 0x4c64dc8674825b 0x19d2099c5a70ce9 0x168433a41418d2a 0x5463638674829b))))) (q (q (q (q (w 0x19d20a9c2450c8d 0x191433a415590d6 0x59e0ca867482b7 0x21ea0b4c9370ce9) (w 0x236433a4171848a 0x5d6382867482e7 0x19d20bbc3650ce9 0x22e433a417992d6)) (q (w 0x5fe324867482f7 0x19d20c0c2890ce9 0x25a433a418d930e 0x65e4d38674832b) (w 0x19d20cdc8890ce9 0x91403c419d8fea 0x686494867480f3 0x19d206bc0d70ce9))) (q (q (w 0xed433a41a58b16 0x6a620f8674834f 0x19d201cc0390ce9 0x1cac33a41b392e6) (w 0x6fe3668674836b 0x19d20e0c24503ad 0x42433a40f781ee 0x3d607a86748213)) (q (w 0x1a6a0e1c0090d35 0x3400141c59006 0x71e00686908007 0x1aa2051c6890146) (w 0x74605181cf801a 0x70c34e813b0acd 0x18fc279892e8277 0x15641e885610482)))) (q (q (q (w 0x233c3998201024e 0x1a24155869106f2 0x74e0e88513001a 0x4631d845d0021) (w 0x20c01b80ff07c5 0x1bc409b81070d5a 0x1e1415482f705ea 0x201c3f381e50632)) (q (w 0x74c00185b706f2 0x343548689038e 0x13f43d08084806f 0x174c2ea856309e6) (w 0x20e26a859d0b56 0xd7c18181bd0069 0x11e404185990542 0x3b43bf84a108a6))) (q (q (w 0x135434883790d4e 0x1a941e585fd02ae 0x14d426040358386 0x1f42f785190c5e) (w 0x6244f8805708aa 0x273c219877f0942 0x1a4435380ed0136 0x40c1e580350d3a)) (q (w 0x3435286891222 0xdc0e181d30b6e 0xd600185d90006 0xde1bc88ad0db9) (w 0x3aa02bc871109d 0x14441fe88e303de 0x20e0f681ac80fb 0x21609189430e2e))))))))) (q (q (q (q (q (q (q (q (w 0x1d601a800d00e9 0x1a2415588cf0d21 0x17644988201001a 0x49c38940eb80ea) (w 0x3fe15583630b22 0x114c2e585210955 0x16342c883170b3a 0x1a2428582ab12f2)) (q (w 0x131c01780d901d6 0x3fa081c03500ea 0x3fe28582010aaa 0x5f403680150875) (w 0x33c07687330dda 0x156c200869106f2 0x1a2415580a301fe 0x5601a8515001a))) (q (q (w 0x73c348802d006d 0x1a24155859108ba 0x3ac00a850b001a 0x17642b781030d36) (w 0x3fc344401580ea 0x5420480eb0ab6 0x114c4d68590806f 0x3ac28580371036)) (q (w 0x1a2409d8015802a 0x4ec34440378146 0x176400a8037039e 0x17640e8401580ea) (w 0x78c2f9403780ea 0x81c30280cf0f52 0x42036c2ab0386 0xc6418e802d0bd6)))) (q (q (q (w 0xd7c021806d0f26 0xaac3538379119e 0x88428a81c70d12 0xd401b81c3002a) (w 0x1a9a008c0750bb2 0x1a2408881870156 0x3434880350022 0x3e41008114802b)) (q (w 0x144406380e7109e 0xd400880090316 0x42a016c01505e6 0xde4016869d0136) (w 0x1b4c4888111038e 0x440048511001a 0x176400a8689006a 0xe042ab401180ea))) (q (q (w 0xb6008867e802b 0x71c016800d008d 0x9418489aa805b 0xc1433f40358a22) (w 0x2240df40378022 0x70c35283cb008f 0x133c03885b880db 0x32c36581ad099a)) (q (w 0x62c036800b01de 0x42428983410bfa 0x4433f8037031a 0x1b6016800d1222) (w 0x1d607980770625 0x1d42e380470015 0x70c1e589110682 0xb4008867f0d4a))))) (q (q (q (q (w 0x11e01b806d001a 0x49c26d84f10d39 0x1284229837906be 0xc4c18680d90542) (w 0x70c1e589110682 0x9c44bf406d8802 0x2240d7806c8113 0x1a9402381c71322)) (q (w 0x19fc0e1800d0d12 0x11e01b8011005a 0x1b6016800d0da5 0x384077817f0015) (w 0x3dc3848075036a 0x1b435380470172 0x19fc00689110682 0x1d601b8011005a))) (q (q (w 0x5bc22c81450d39 0x344150859100be 0xc34056850b0016 0x62c46f89dd0eea) (w 0x70c1a085fd0012 0x19fc00689110ede 0x2240e3405f8022 0x1b4023805f035e)) (q (w 0xb403a80370d4e 0xf44281892e80bf 0x18410a840d099a 0x8d401a800b1226) (w 0x72c3cc85c7035a 0x62c4d580250a22 0x17f402f83410012 0x1a9c02389110ede)))) (q (q (q (w 0xb433f806d001a 0xa006c0370022 0xd44001c00d0bb2 0xc2898196801b) (w 0x122420789e68023 0x25c0968081032a 0x13c43781ad0192 0x4434880030432)) (q (w 0x9941d340258706 0x65400f8371012e 0x17e410c806502aa 0xe141d3401f8006) (w 0x4b40a382650cde 0x176c3488219003e 0x7e0018011004a 0x51c032808b0329))) (q (q (w 0x17e400f85fd0da6 0xc01280110bb6 0x7e43280028023 0xa012c2bf0005) (w 0xe34001402d870e 0xde1098002806b 0xa023c21d0005 0x1b5c001405f8432)) (q (w 0x1b60a5800280c3 0xa03ac1490005 0x50c0014089828e 0x28e1c580028137) (w 0xa055c13f0005 0xdac00140ad86ce 0x3261b48002818f 0x822065c36f0005)))))) (q (q (q (q (q (w 0x3415840cf801a 0x39e161800281a3 0xa075c3890005 0x84400140f7858e) (w 0x40e1c7800281ff 0xa083c74d0005 0x1fb400141098fca 0x3c607880028217)) (q (w 0xa088c72f0005 0x22bc001411590fe 0x4ee43c8002826f 0xa09fc66b0005) (w 0x21d400140918122 0x5163a880028287 0xa08cc1190005 0x14c00141479076))) (q (q (w 0x52638d800280a7 0xa0a5c8e50005 0x25640014157928a 0x5f64a9800282df) (w 0xa0bfc9490005 0x2374001418d92be 0x6f64108002836b 0xa0dfc5f90005)) (q (w 0x4a40014125824a 0x71e4d480028253 0xa096c12d0005 0x26c400141318262) (w 0x4f6006813c839f 0xa0e8c56b0005 0x28ec00141d39496 0x75e387800283ab)))) (q (q (q (w 0xa0ecca150005 0x1d3c00141dd949a 0x78e412800283bf 0xa0f3c80b0005) (w 0x1224001415582aa 0x7b6243800283d3 0xa0f9c9e50005 0x59c00141f590aa)) (q (w 0x5a60b4800282cf 0xa0fbc9510005 0x13c001415d82ba 0x5d60ba8002809f) (w 0xa0bbc1770005 0x5ec00140d581aa 0x7e6199800282f7 0xa0fdc7e10005))) (q (q (w 0x240400142038cee 0x81e47e8002840b 0xa104c91f0005 0x21bc001420b92de) (w 0x6560ca8002841b 0xa0cbc1970005 0x66c001420f94d6 0x6760ce80028337)) (q (w 0xa108c64d0005 0x2dc001421390c6 0x8560068226816f 0xa06bc0d70005) (w 0x4ac00141a5834a 0x5ae0b580028257 0xa037c06f0005 0x72400141a7834e))))) (q (q (q (q (w 0x19603280028393 0xa031c0630005 0x6a4001421984f6 0xe02c80028353) (w 0xad2007c00d001d 0x17ec06a400d801a 0x15fc0bb4059867e 0x144c0b380ad0196)) (q (w 0x5b40b280a68437 0x66a053c5dd0732 0x29c22484ff0bba 0x6b4088809703de) (w 0x84c49580c50302 0x29e032815503f6 0x86c053857f0259 0x4406b851302ce))) (q (q (w 0x1e2c33c40c580be 0x2c092869b074e 0x1d40bb82650162 0x32c0ba8371024e) (w 0x6fc0ca40b1815a 0x6b404b81170102 0x2c401280f70302 0x17c00880d7018a)) (q (w 0x7a405381948103 0x2240a8811f0116 0x177448885fd0da6 0x20400880d700be) (w 0x5ec28981a68103 0x29e02f81e903be 0x2c0ce80770615 0x55c05683990296)))) (q (q (q (w 0x1b403a812d0096 0x17c09981ed014e 0x4600880810076 0x61203bc0910231) (w 0x1a4403981f50dfe 0x1aac33f889900ca 0x174a040c0c706e2 0xc6c2dd84b712ee)) (q (w 0x3b43d487c505aa 0xdc415080810386 0x1a9402f80c70196 0x4433f86a70d56) (w 0x29e39481188103 0x17c0ce814b0235 0x1cc0d781468163 0x29c28581850a36))) (q (q (w 0x1a9c32986a5024e 0x3ec01f8066818b 0x1a9434e80c50386 0x20409386a70d56) (w 0x29c03b40678022 0x24e40ce81d880ef 0x49c03980648103 0x12c2032c183030e)) (q (w 0x36418f82f9114e 0x18c032815d0d36 0x65c28585db0d22 0x196352867f00ce) (w 0x6bc0d680e1012d 0x1284229851f037a 0xf2c0cb850b0a26 0x17c2ed86d301ea))))))) (q (q (q (q (q (q (w 0x70c07686a500ce 0x1da032c67f00ca 0x53408c40678a26 0x1a44377815c80ef) (w 0x31603285d90bba 0x47c04581d90329 0x3142fe86d300a2 0x4402f80670bba)) (q (w 0x144c03b405180ca 0x20dc25940658022 0xcdc06a40678962 0x16403880db035a) (w 0x49c1b884f880e3 0x7a40c681c90cde 0x4434e80e700be 0x6b2008c05100ca))) (q (q (w 0x14c26980b303d6 0x640a340518426 0x3840cc4017802e 0x40c09481ad0236) (w 0x660c5803502be 0x19fc22c80ed0941 0x6b2029c69b0d3a 0x440d98213009e)) (q (w 0x1de2ef805f00cb 0x60a062c0e1021d 0x1a4206bc0ed0dfe 0x8642fe867f1132) (w 0x84c0328371035a 0x1dc0b986ab02aa 0x19fa06dc05f0022 0x73a06bc69b01ae)))) (q (q (q (w 0x1bca07ac47104b2 0x31c10981ad047e 0x1dc06d805f02e6 0x1cc01440778022) (w 0xa60c180d9030a 0x36e03680750015 0x8401440fb80ee 0xa603f80170166)) (q (w 0x1dc093801101f6 0x23540fb40fb80be 0x6b2070c10f01c2 0x12ca081c04f005a) (w 0x177a05dc0bb0186 0x17c00880e10206 0x105432f40c380ee 0x4c40c180d90966))) (q (q (w 0xf0423b85df0082 0x51c07887610ade 0x81c0bf81ab05c2 0x79c056811503c6) (w 0x76407080c302d2 0x29c02f81270022 0x44014807701f6 0xa602f8077024e)) (q (w 0x2cc0108581011d 0x1b4096800b00fe 0x17c014807700ea 0x304046408f8022) (w 0x2ec3b080b3012e 0x29c0ec8141029e 0x30c0ec80d68187 0x1dc02f8029011e))))) (q (q (q (q (w 0x2b415080dc8187 0x68435581ad006a 0x142c061807f140a 0x5cc03b808f014e) (w 0xa6008805f0052 0x11140ec80170161 0x2b402082e10326 0x6b40948103076e)) (q (w 0x62c00881b3009e 0x1cfc00c81e6806b 0x45c0d28081002e 0x224055809b03b2) (w 0xd42fe80350022 0x5e014805f00ee 0x17f406080ab022d 0xa400b85dd0da6))) (q (q (w 0x45a00bc05f00ee 0x4415b85111332 0x5e03b805f002e 0x4a40bc4019860a) (w 0x17c04b817b0096 0x4400b80190172 0xe940318678802f 0x148c24585cb062e)) (q (w 0x6b40f9815b0a12 0x1a6c0468197018a 0x13b43ad8887101a 0x14405e858506e2) (w 0x7ec0658091018e 0x4400b80650426 0x4bc26f401980be 0xa6031867d08b2)))) (q (q (q (w 0x8640fd81a90359 0x1a6a01ac01900be 0x25c3b084b30052 0x223c337888b0e16) (w 0x7a40aa80910b0a 0x17c00b85db032e 0x17c10980350032 0x1d8405d80668033)) (q (w 0x3640c28073028e 0x1a62014c1270306 0x49c0c18029038a 0x36c0ec870b032e) (w 0x8dc0f340198032 0x1542ed829f0e7e 0x2cc04b808b0042 0x3140d6402180fe))) (q (q (w 0x176c2fe86d30432 0x5c02f80210032 0x7642fe40298022 0x17c01080190bb6) (w 0x17c1098011002e 0x1764008806f0052 0x5bc4454019802e 0x16401d81e902aa)) (q (w 0xcdc01c8071012e 0x4405c801701aa 0x1cc0c240218032 0x49c1a0803b1222) (w 0x35419b80390042 0x4400c80b9002e 0x1a940c7867e8023 0x4da00bc2010022)))))) (q (q (q (q (q (w 0x286a00bc0170a26 0x296a00cc3470346 0x3c0c2402184e2 0xa6043800f830e) (w 0x28433c40358d26 0x10601486ac8073 0x93c01e89d514a1 0x32a025c1b90f22)) (q (w 0xa94025804f8402 0x264c18182a1055a 0x12e07686930372 0x13a028c8bb0021) (w 0x14418188c50542 0x19fc0e180ed0096 0x5a025c6a70022 0xa4008404f8bba))) (q (q (w 0x1561f4801480a3 0x22640f087650b7e 0x1a4c0d6859f0642 0x80c2b880510d5e) (w 0x1460278513002e 0x22642df80550b81 0x1144c740558642 0x33a022c1bb0a2e)) (q (w 0x163402282550086 0x2174302861301a2 0x61416b80a904ce 0x1160438679030e) (w 0x19e4342894710b6 0x4402780510d02 0x18a442f845e809f 0xfa429e863d0c82)))) (q (q (q (w 0x1d942df858f08f2 0x167c0d882f905f6 0x1764027405181d2 0x88c13e404f802e) (w 0x23343c883a103ca 0x17743698095010e 0xa9418080598ae2 0x6e40e180ed0606)) (q (w 0x5c027867f0022 0x105c31040178d4a 0x223431c853908f6 0x159428685790aee) (w 0x178c035858d04d2 0x176c357404f8b3e 0xb4401486ad009e 0x5c01680c90542))) (q (q (w 0x8401a405f8022 0x5c10982010082 0xcc2010c05f0022 0x8a42b185650652) (w 0x252c35d803d08f2 0x1a144a385330bc6 0x32410082a10bb6 0xb441cd802d0426)) (q (w 0x1a0434180390d06 0x8600880170042 0x16c00840398bba 0x2fa01ec0390d26) (w 0x61407282fb10be 0x6dc1258187105a 0x270435f40418c3a 0x10412a807b13aa))))) (q (q (q (q (w 0x218442e85ff0a1a 0x5c1688011007a 0x84a01cc0390d26 0xe600b80390402) (w 0xf6021809d019d 0xe600880290071 0x112020c5d90041 0x251c00882d10bba)) (q (w 0x1a0401080170082 0x1644c940218072 0xb4400886a50372 0x5c010867f0386) (w 0x1abc02786ac8073 0xedc15082650d8a 0xb42ed81490192 0x12c109820105a2))) (q (q (w 0x8433f818b002e 0x271a00bc0110072 0x860088017024e 0x94a01cc59f00a9) (w 0x20b434d4041845e 0x12e2ed8690808b 0x61c02082710d4d 0x14342d240558022)) (q (w 0x16642f863910c2 0x2a025c0550095 0x12bc236813f008e 0xbdc02740558fbe) (w 0x1a9c027c7650636 0x1a4402a84b50d56 0x61c06c8185024e 0x12c02280110a2a)))) (q (q (q (w 0x168c34e40558042 0x114c21c898f0882 0x17e25884af078a 0x17c25a804f0d55) (w 0x61c07480e501b2 0x61c076869b0d4e 0x12c008851500aa 0xe4358404f8042)) (q (w 0x13c02d827104d6 0x8428a80110096 0x954111803c8097 0x3b4074805104a6) (w 0x1a5c4e388c70152 0x15c428a80110bba 0xf6010804b0bb2 0x114c12a82fb0b21))) (q (q (w 0x265c3ad850b0402 0x1d94333404f8fa2 0xbc04c84b50e4a 0xbe06c8011009e) (w 0x9ac01c80590d45 0x6140208127005e 0x440c380df01d2 0x176402285710a2a)) (q (w 0x860258021007a 0x19fc01080870021 0x21c00d86908043 0x1a9c010803b0022) (w 0xbe05086a68037 0xe60438481118d 0x5240e580370359 0xf618783150196)))))))) (q (q (q (q (q (w 0x1632020c5d90035 0x216c2cf885d13a2 0x49c01e82a10d56 0x231c4e3803901b2) (w 0x41201cc62d0a2a 0x218442e85ed0c02 0xe4008403d84d6 0x95201cc0210082)) (q (w 0x40098045819e 0x2a442e803d0c0a 0x18b4010400184ce 0xb5c42d80008027) (w 0xf2c0b140018d5e 0x1f0c446403d8152 0x178c22f83b908f6 0x217430e861301a2))) (q (q (w 0xb5c133826b10c2 0x21c179803d10b6 0xf646389c70152 0x21740dd86050089) (w 0xf42a382d704ce 0x2a400086ab10b6 0xbcc04388c7138e 0xe400980110ae2)) (q (w 0x600d80210082 0xab422e83e71001 0x10c0d781b7027a 0x21c425825104a6) (w 0x64426a81c301da 0x176c353869104e2 0x15da009c0110002 0x14b43078531042a)))) (q (q (q (w 0x6bc0db83c50bda 0x94412981390942 0x21c42584590866 0x4c0e180ed0d3a) (w 0x176c353869104e2 0x4e00880010cfe 0x1f6c2aa81b508e9 0x2dc18187f9035e)) (q (w 0x83c00f80a30542 0x19fc004818b0112 0x1aac0ac884a8037 0x3b4348801b0cde) (w 0x40e180130cfe 0x1744373401b8022 0x212c2198139096e 0x1a74499801f8b3e))) (q (q (w 0x3b402986a70d56 0x6c00481c30cfe 0x6e00980110002 0x1bbc138816b0745) (w 0x70c1cd867f0d4e 0x4c008866f0112 0x86000801b0322 0x14c353801f0d39)) (q (w 0x3b402e80090d56 0x6c01081c30cfe 0x4e00880010026 0x5444d401b8ca2) (w 0x264c25b84b90362 0x1aac37780691166 0x6442b885150bb2 0x13541cd81c30cfe))))) (q (q (q (q (w 0x4400980010036 0x7c420b84dc802b 0x6e1e686e7078e 0x176400d84b70d55) (w 0x20e409a81390942 0x5434e818908b2 0x3b40088013010e 0x4e00081c30cfe)) (q (w 0x70c33f80ed1095 0x5c09380110002 0x5631680138026 0x177c00bc34101a9) (w 0x21c1388253035e 0x5401d89110d4e 0x5600880010026 0x6c2d1847f09b9))) (q (q (w 0x20e425083e1079a 0xdc0ab401b88b2 0xcf40f981ed0192 0xec2fe89110112) (w 0x74410281ac803f 0x244419e801b01b2 0x11644eb85150bfa 0x7c0e1869d0866)) (q (w 0x54043803b0da6 0x5600980010022 0xd0400b81530245 0x204c35580d9096a) (w 0x244434e803f03b6 0x70c01d818b0d4a 0x24c0b6809e802f 0x20a400381b50066)))) (q (q (q (w 0x1004277847503ae 0x2243598447087a 0x240c585fd1222 0x4404381c30796) (w 0x436980150d4a 0x5400b80130076 0x600080110026 0x1444026820901f9)) (q (w 0x49c0fc400783fa 0x44463818501b2 0x4e00880870002 0x197c00ac8c70021) (w 0x2444003c001000e 0x1a440178010802f 0x37c00786648037 0x231c043867f0022))) (q (w 0x4c00b89110022 0x27d40d640179222 0x102401b800b0786 0x4dc09d81c70eae) (w 0x4288800301f2 0x3f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,115),(1,131956898619506),(3,127005808066592),(4,1761313),(6,4206132396423546994706),(7,463901001343303694),(8,46),(9,1499168),(10,262166),(11,1573016),(12,7121204404911619604625),(13,16107700256),(15,1121528264114528410),(18,12148170866),(19,65894242384129611611045921),(20,56628540203040),(22,12953559221),(26,8486367000222912340000),(27,1417387),(29,1581239),(35,1400971),(36,1117019713261944946),(38,127008022642802),(43,8523413695427775643762),(48,98415552807026),(54,14698111115),(58,14698111123),(60,1080990364070502447),(62,74962256293693968092119087),(65,101716906573991),(66,5030572429837740257951814373261448),(68,14698127515),(81,12953559197),(86,12617924778),(87,1117019715745267826),(90,1035946122064060530),(113,9150620988539992203311),(115,12282388594),(117,12953559213),(122,9150571452794127147122),(123,12013690994),(127,11611234443),(131,100616455241842),(132,12617752715),(133,12953428122),(134,8523413684433464639535),(137,4381530376503201160564180564213905),(149,120960977576093),(157,136904365744242),(161,103364428980338),(162,106114483306650),(176,11878653994),(184,1035927981061693487),(190,14698561675),(201,10201727009),(224,8560329681781987885103),(225,704545),(227,124259511984242),(228,100616723734642),(233,869295894964707473),(234,869295894763405457),(238,15168258187),(254,127008022519922),(257,16175087789),(260,124259243548786),(261,106115020046450),(262,106115020177522),(263,120409476710557),(264,136354609651826),(267,824258247879999602),(282,124258371403944),(343,1035927977437175855),(352,16107307089),(375,1103506163989913714),(423,9150454350406313246865),(546,10470162465),(551,1040455772965273766),(564,120410819158130),(565,120410953375858),(583,3732409073848838952774638649884808),(584,74961924193771443383844978),(607,1035927976699158551),(643,986407080079573106),(648,15504007282),(658,10470228001),(679,869298093518168209),(687,47832447180832),(714,134155586912370),(715,134155586650226),(717,124258908258418),(727,1117019715275235442),(766,12886179873),(776,1080988170014261420),(781,8154384206473894936712),(809,136354877808745),(812,544971292731113504),(860,119311441690777),(873,12886081569),(877,544971292731129894),(887,136352328237113),(893,116560246309013),(894,1117019713597489266),(922,463901551636135983),(939,1017933926604423282),(941,120410617782426),(973,1044962121505898610),(976,120960977617101),(995,1117019715409690738),(1005,127008761258150),(1062,127008760848519),(1088,106115288629401),(1089,986406525491798130),(1099,1017933926738837618),(1112,127008760782983),(1117,126456051392551),(1137,127558852329586),(1144,435806883542358030672054009992),(1157,1117024664621293736),(1182,468430991934283823),(1185,7969808679346279465096),(1206,91812912316438),(1225,47832514355238),(1232,118207768879242),(1246,8338910223695174844530),(1267,8855423554761667068018)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570227 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x6b41de85450f35 0x144409d80370c22 0x86288800300ae 0x1e00b803b000d) (w 0x52014c0290cc9 0x1c008802901be 0x1e00b803b0cfe 0x113a014c0ff0289)) (q (w 0x6b43ab8409039a 0x83c044802513ce 0x960008511002e 0x9430883c10921) (w 0x428882110016 0x28c08480070012 0x70c00880e3002e 0x176c1a785dd0076))) (q (q (w 0x5c00385250326 0x7f40be8060800f 0x4288846b112e 0x96280812a802f) (w 0x5f400389a10a0d 0x52017c00108d6 0xe633f869b01da 0x2a01ec40f03b9)) (q (w 0x824005403f81e6 0x106000851103fa 0x6a01ac0350cf1 0x25b447140438bb2) (w 0x166c0d682a10a86 0x36408684a90b5e 0x80c008804d03fa 0x1a6a022c0010a22)))) (q (q (q (w 0x6c00880450abe 0x1b6a00dc67f0086 0x9ac35281b9001a 0x19641d280e504ce) (w 0x443558321002a 0x4401a867f0002 0x3600980430036 0x212009c089003d)) (q (w 0x2c3ed80330046 0xf43ab82110786 0x62c0038089004a 0x2bc28886d30bfa) (w 0x56000800d0012 0x8200dc5d90d4d 0x17f400480130002 0x44a009c5d9001a))) (q (q (w 0x1bf42cd89bd019a 0x428880070092 0x7c15082fe803f 0x4c05786ef002a) (w 0x1b4c00080090316 0x3433f81c301da 0x4c15786908027 0x264a00ac01b0022)) (q (w 0x4c45d80150dde 0x340e1867f0022 0x1c077803e8027 0xc3c10b8082802b) (w 0x11c01b8015020e 0x1c00080e70392 0x3600685fd0026 0xec40e0890b0149))))) (q (q (q (q (w 0x1c0d18123068e 0x4400085dd00fa 0x10da009c00d0076 0x250c1a382350802) (w 0x177403e80070246 0x144442680870076 0x56008800d0002 0x165c2ca84690df5)) (q (w 0x67c1d9812105de 0x5400680070002 0x213445880130582 0x71c00580af00fa) (w 0x144400180170bb6 0x342ee803b0022 0x82c0d640158002 0x5e006800100da))) (q (q (w 0xc400c80a3091d 0xa400b88810a9e 0x404005806d0416 0x340d1803b0002) (w 0x176c0064017800e 0x1ae430d87a08033 0x2c01788830056 0x423580b502fa)) (q (w 0x1c00681a3002a 0x3dc07a81428037 0xfe42a5401f8002 0x5c400e81ff0246) (w 0x3401d80070022 0x740e988f0803b 0xac44081ad052a 0x1c00681a3000a)))) (q (q (q (w 0x1400f8016800b 0x34000810b0416 0xbfc39a84be803b 0xdc18b80ad0542) (w 0x68c00880eb03aa 0x3401d867f000e 0xedc1008160803f 0x2204002802d041a)) (q (w 0x7403a801f002e 0x1c0d180110002 0x6c34d80150032 0x1600685dd001a) (w 0x1ae43ad81270309 0x4004846b005e 0x260088087000e 0x1400480790d35))) (q (q (w 0x342ee80150022 0x21344588012800b 0x844020800b015e 0x177428880030bb6) (w 0x1a92004c00d0002 0x3e0438011001e 0xec004867f0022 0x194c49e4013801a)) (q (w 0x70c00886a70d4a 0x4c006803b0cfe 0x342ee80090032 0xc02080388013) (w 0x4e006803b0002 0x9c08e80d30f8d 0x2134009818b088a 0x844020800b015e)))))) (q (w 0x144400185db00fa 0xec00380010022 0x60048005001a 0x44000800f0cfd) (w 0x70a001c00d0076 0x24000800300f2 0x177400640018022 0x2)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h48 h55 h59 h61 h62 h79 h95 h97 h103 h112 h117 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u179 := (R Z3787 u209 209)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2570227 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1023,Z1852,Z3495⟩,⟨(R u15 Z317 15),Z1211,(R u34 Z2134 34),Z4044⟩,⟨(R Z564 u79 79),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2364,(R Z564 u79 79)⟩,⟨(R u15 Z735 15),(R u62 Z1513 62),(R u128 Z2903 128),(R u15 Z735 15)⟩⟩,⟨⟨(R u65 Z127 65),Z1076,(R u98 Z1938 98),Z3639⟩,⟨Z402,Z1235,(R (R (R Z2196 u47 47) u59 59) u171 171),Z4129⟩,⟨Z615,Z1401,Z2623,Z615⟩,⟨Z817,Z1623,Z2969,Z817⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1121 82),(R u39 Z2017 39),Z3799⟩,⟨(R u65 Z449 65),Z1273,(R Z2249 u48 48),(R u65 Z449 65)⟩,⟨Z651,Z1430,Z2679,Z651⟩,⟨(R Z941 u17 17),(R u98 Z1739 98),(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z941 u17 17)⟩⟩,⟨⟨Z276,(R (R Z1180 u95 95) u119 119),(R Z2089 u33 33),Z3930⟩,⟨(R u15 Z519 15),(R u82 Z1322 82),(R (R (R Z2300 u47 47) u61 61) u173 173),(R u15 Z519 15)⟩,⟨Z704,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2753,Z704⟩,⟨Z970,(R u34 Z1801 34),Z3317,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1048 u17 17) u53 53),(R u117 Z1886 117),Z3505⟩,⟨Z329,Z1215,(R u98 Z2152 98),(R (R Z4056 u48 48) u112 112)⟩,⟨Z594,Z1381,(R (R Z2381 u112 112) u126 126),Z594⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1528,Z2932,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩⟩,⟨⟨Z139,(R u18 Z1087 18),(R u98 Z1948 98),Z3697⟩,⟨(R u1 Z417 1),Z1247,Z2211,(R (R Z4138 u48 48) u112 112)⟩,⟨(R u15 Z619 15),Z1410,(R (R Z2641 u119 119) u123 123),(R u15 Z619 15)⟩,⟨(R u82 Z907 82),(R (R (R Z1631 u31 31) u64 64) u160 160),(R u62 Z2978 62),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1132,Z2053,Z3854⟩,⟨Z459,(R Z1282 u81 81),Z2258,Z459⟩,⟨Z663,Z1438,Z2693,Z663⟩,⟨Z951,Z1754,(R u128 Z3115 128),Z951⟩⟩,⟨⟨Z288,Z1186,Z2096,Z3944⟩,⟨(R u15 Z529 15),(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),(R u15 Z529 15)⟩,⟨Z715,(R (R Z1496 u95 95) u125 125),(R u117 Z2782 117),Z715⟩,⟨(R u18 Z985 18),(R u34 Z1813 34),Z3323,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1057,(R (R Z1900 u97 97) u103 103),Z3547⟩,⟨(R (R Z351 u79 79) u103 103),Z1222,(R u98 Z2160 98),(R (R Z4070 u48 48) u112 112)⟩,⟨Z601,(R Z1391 u123 123),(R u117 Z2525 117),Z601⟩,⟨(R u15 Z780 15),Z1538,(R (R (R Z2938 u59 59) u61 61) u185 185),(R u15 Z780 15)⟩⟩,⟨⟨Z184,(R u82 Z1107 82),(R u39 Z1962 39),Z3745⟩,⟨(R u1 Z426 1),(R Z1256 u17 17),(R (R Z2221 u111 111) u123 123),Z4163⟩,⟨Z628,Z1415,Z2647,Z628⟩,⟨Z922,(R u128 Z1650 128),(R (R Z3012 u114 114) u126 126),Z922⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R Z2062 u103 103) u112 112),Z3902⟩,⟨Z497,Z1288,(R Z2270 u112 112),Z497⟩,⟨(R Z667 u79 79),Z1447,(R Z2699 u114 114),(R Z667 u79 79)⟩,⟨Z961,Z1766,(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),Z961⟩⟩,⟨⟨(R Z298 u66 66),Z1191,Z2109,Z3959⟩,⟨Z542,Z1337,(R (R Z2328 u111 111) u125 125),Z542⟩,⟨Z719,Z1500,Z2859,Z719⟩,⟨(R u82 Z1000 82),(R u98 Z1829 98),Z3328,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u117 Z1064 117),(R u34 Z1922 34),Z3613⟩,⟨Z391,Z1228,Z2174,Z4114⟩,⟨Z611,Z1395,(R (R (R Z2615 u55 55) u59 59) u179 179),Z611⟩,⟨Z794,(R Z1552 u126 126),(R (R Z2961 u123 123) u125 125),Z794⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1114 82),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3773⟩,⟨(R u65 Z441 65),Z1264,Z2231,(R u65 Z441 65)⟩,⟨(R u15 Z633 15),Z1425,Z2664,(R u15 Z633 15)⟩,⟨Z935,(R u34 Z1723 34),Z3086,Z935⟩⟩,⟨⟨(R u65 Z238 65),(R Z1176 u95 95),Z2076,Z3914⟩,⟨Z512,(R u18 Z1303 18),Z2283,Z512⟩,⟨Z674,Z1464,(R (R (R u117 Z2748 117) u119 119) u125 125),Z674⟩,⟨(R Z965 u81 81),Z1792,(R u128 (R u127 Z3295 127) 128),(R Z965 u81 81)⟩⟩,⟨⟨(R u39 Z310 39),Z1200,(R u34 Z2119 34),Z4035⟩,⟨Z554,Z1349,(R u62 Z2339 62),Z554⟩,⟨Z723,(R u62 Z1504 62),(R (R (R Z2883 u55 55) u64 64) u184 184),Z723⟩,⟨(R u82 Z1010 82),(R u98 Z1839 98),Z3488,(R u82 Z1010 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1025,(R u39 Z1854 39),Z3496⟩,⟨(R u39 (R u15 Z318 15) 39),Z1212,(R u98 Z2145 98),Z4046⟩,⟨Z565,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2376 u112 112) u126 126),Z565⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u62 Z1515 62),(R Z2908 u119 119),(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1077 18),(R u98 Z1942 98),Z3641⟩,⟨Z403,Z1236,Z2198,Z4131⟩,⟨Z616,Z1403,Z2624,Z616⟩,⟨Z820,(R (R (R Z1628 u31 31) u64 64) u160 160),(R u62 Z2971 62),Z820⟩⟩,⟨⟨(R u1 Z211 1),Z1126,(R u39 Z2021 39),Z3800⟩,⟨(R u65 Z450 65),Z1274,Z2252,(R u65 Z450 65)⟩,⟨Z652,Z1432,Z2680,Z652⟩,⟨Z948,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z3096 u59 59) u64 64) u188 188),Z948⟩⟩,⟨⟨Z281,(R (R Z1181 u95 95) u119 119),Z2091,(R (R Z3931 u48 48) u112 112)⟩,⟨Z522,(R u82 Z1323 82),(R (R (R Z2302 u47 47) u61 61) u173 173),Z522⟩,⟨Z707,(R (R (R Z1473 u31 31) u61 61) u157 157),(R u62 Z2767 62),Z707⟩,⟨(R u18 Z972 18),(R u34 Z1802 34),Z3318,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1051,Z1887,Z3517⟩,⟨Z332,Z1216,(R u98 Z2154 98),Z4059⟩,⟨Z595,(R Z1388 u95 95),Z2488,Z595⟩,⟨Z777,Z1529,(R (R (R Z2933 u59 59) u61 61) u185 185),Z777⟩⟩,⟨⟨Z172,(R u18 Z1089 18),(R u98 Z1949 98),Z3704⟩,⟨(R u1 Z420 1),Z1248,(R (R Z2217 u111 111) u123 123),(R (R Z4139 u48 48) u112 112)⟩,⟨(R u15 Z620 15),Z1412,(R (R Z2642 u119 119) u123 123),(R u15 Z620 15)⟩,⟨(R u82 Z910 82),(R u128 Z1645 128),Z2994,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1135,Z2056,Z3866⟩,⟨Z486,(R Z1285 u81 81),Z2259,Z486⟩,⟨Z664,Z1439,(R Z2694 u114 114),Z664⟩,⟨Z952,(R u39 Z1763 39),(R Z3121 u123 123),Z952⟩⟩,⟨⟨Z289,Z1187,Z2102,Z3945⟩,⟨(R u15 Z530 15),(R u82 Z1331 82),(R Z2324 u111 111),(R u15 Z530 15)⟩,⟨Z716,(R (R Z1497 u95 95) u125 125),(R u117 Z2783 117),Z716⟩,⟨(R u82 Z997 82),(R u98 Z1826 98),Z3324,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u117 Z1058 117),(R u34 Z1906 34),Z3553⟩,⟨(R (R Z352 u79 79) u103 103),Z1224,(R u98 Z2161 98),Z4073⟩,⟨Z605,(R (R Z1392 u95 95) u123 123),(R (R (R Z2538 u81 81) u97 97) u114 114),Z605⟩,⟨(R u15 Z782 15),Z1540,Z2958,(R u15 Z782 15)⟩⟩,⟨⟨Z185,(R u82 Z1108 82),(R u39 Z1971 39),Z3756⟩,⟨(R u65 Z434 65),(R Z1259 u17 17),(R (R Z2222 u111 111) u123 123),(R u65 Z434 65)⟩,⟨(R u15 Z630 15),Z1421,Z2652,(R u15 Z630 15)⟩,⟨Z924,(R u128 Z1651 128),(R (R Z3016 u114 114) u126 126),Z924⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1154 u31 31) u55 55) u151 151),Z2064,Z3903⟩,⟨Z498,(R u18 Z1290 18),(R Z2275 u112 112),Z498⟩,⟨(R Z668 u79 79),Z1452,(R u117 Z2733 117),(R Z668 u79 79)⟩,⟨Z962,Z1780,(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),Z962⟩⟩,⟨⟨Z300,Z1192,(R Z2112 u97 97),Z4019⟩,⟨Z546,Z1341,Z2329,Z546⟩,⟨Z720,Z1501,Z2878,Z720⟩,⟨(R u82 Z1007 82),(R u98 Z1836 98),Z3445,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u117 Z1065 117),(R u98 Z1932 98),Z3632⟩,⟨Z398,Z1230,(R (R (R Z2191 u47 47) u59 59) u171 171),(R (R Z4115 u48 48) u112 112)⟩,⟨Z612,Z1398,(R (R (R Z2616 u55 55) u59 59) u179 179),Z612⟩,⟨(R Z803 u48 48),Z1606,(R (R Z2964 u123 123) u125 125),(R Z803 u48 48)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1115 82),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3774⟩,⟨(R u65 Z443 65),Z1265,Z2233,(R u65 Z443 65)⟩,⟨(R u15 Z634 15),Z1426,Z2665,(R u15 Z634 15)⟩,⟨Z936,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3087,Z936⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1177 u95 95) u119 119),Z2077,Z3923⟩,⟨(R u15 Z513 15),(R Z1311 u154 154),Z2294,(R u15 Z513 15)⟩,⟨Z675,(R (R Z1468 u31 31) u157 157),(R (R (R u117 Z2750 117) u119 119) u125 125),Z675⟩,⟨(R Z966 u81 81),(R (R Z1794 u97 97) u103 103),(R u128 (R u127 Z3297 127) 128),(R Z966 u81 81)⟩⟩,⟨⟨(R u15 Z314 15),Z1202,(R u34 Z2122 34),Z4039⟩,⟨Z558,Z1355,(R u62 Z2348 62),Z558⟩,⟨(R u15 Z725 15),(R u62 Z1507 62),(R (R (R Z2884 u55 55) u64 64) u184 184),(R u15 Z725 15)⟩,⟨(R u82 Z1011 82),(R u98 Z1840 98),Z3489,(R u82 Z1011 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1037,(R u39 Z1867 39),Z3498⟩,⟨(R u39 Z319 39),Z1213,(R u98 Z2148 98),Z4048⟩,⟨Z572,Z1369,(R (R Z2378 u112 112) u126 126),Z572⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u62 Z1516 62),Z2912,(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1081 18),(R u98 Z1943 98),Z3665⟩,⟨Z404,Z1239,Z2200,(R (R Z4135 u48 48) u112 112)⟩,⟨Z617,Z1404,Z2630,Z617⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R Z1629 u31 31) u64 64) u160 160),(R u62 Z2972 62),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u1 Z212 1),Z1129,Z2030,Z3813⟩,⟨(R u65 Z452 65),Z1277,Z2253,(R u65 Z452 65)⟩,⟨Z653,Z1436,Z2682,Z653⟩,⟨Z949,Z1746,(R u128 Z3109 128),Z949⟩⟩,⟨⟨Z282,Z1182,Z2093,Z3934⟩,⟨(R u15 Z524 15),(R u82 Z1325 82),Z2307,(R u15 Z524 15)⟩,⟨Z713,Z1481,(R u62 Z2768 62),Z713⟩,⟨(R u18 Z981 18),(R u34 Z1810 34),Z3319,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1052,(R u117 Z1888 117),Z3521⟩,⟨(R (R Z348 u79 79) u103 103),Z1217,(R u98 Z2157 98),Z4061⟩,⟨Z599,(R (R Z1389 u95 95) u123 123),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z599⟩,⟨(R u15 Z778 15),Z1532,(R (R (R Z2934 u59 59) u61 61) u185 185),(R u15 Z778 15)⟩⟩,⟨⟨Z175,(R u18 Z1094 18),(R u98 Z1950 98),Z3706⟩,⟨(R u1 Z423 1),Z1251,(R Z2218 u111 111),Z4154⟩,⟨(R u15 Z621 15),Z1413,(R (R Z2645 u119 119) u123 123),(R u15 Z621 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u128 Z1647 128),Z2995,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z226 65),Z1141,(R (R Z2058 u103 103) u112 112),Z3868⟩,⟨Z488,(R Z1286 u81 81),Z2265,Z488⟩,⟨(R Z665 u79 79),Z1442,(R Z2695 u114 114),(R Z665 u79 79)⟩,⟨Z953,(R u39 Z1764 39),(R u62 Z3194 62),Z953⟩⟩,⟨⟨Z293,Z1189,Z2103,Z3951⟩,⟨(R u15 Z531 15),(R u82 Z1332 82),(R (R Z2325 u111 111) u125 125),(R u15 Z531 15)⟩,⟨Z717,(R Z1498 u125 125),(R u117 Z2789 117),Z717⟩,⟨(R u82 Z998 82),(R u98 Z1827 98),Z3325,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u117 Z1059 117),(R u34 Z1910 34),Z3559⟩,⟨Z353,Z1225,(R u98 Z2163 98),Z4075⟩,⟨Z606,(R (R Z1393 u95 95) u123 123),Z2594,Z606⟩,⟨(R u15 Z783 15),(R Z1548 u126 126),(R (R Z2959 u123 123) u125 125),(R u15 Z783 15)⟩⟩,⟨⟨Z186,(R u82 Z1109 82),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3765⟩,⟨(R u65 Z437 65),(R Z1260 u17 17),Z2223,(R u65 Z437 65)⟩,⟨(R u15 Z631 15),Z1423,Z2653,(R u15 Z631 15)⟩,⟨Z926,(R u128 Z1652 128),(R (R Z3017 u114 114) u126 126),Z926⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2065,Z3908⟩,⟨(R Z509 u66 66),(R u18 Z1293 18),Z2276,(R Z509 u66 66)⟩,⟨(R Z670 u79 79),Z1453,(R u117 Z2745 117),(R Z670 u79 79)⟩,⟨Z963,Z1781,(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),Z963⟩⟩,⟨⟨(R u15 Z308 15),Z1197,(R Z2114 u97 97),(R (R Z4025 u48 48) u112 112)⟩,⟨Z547,Z1343,(R u62 Z2335 62),Z547⟩,⟨Z721,Z1502,(R (R (R Z2880 u55 55) u64 64) u184 184),Z721⟩,⟨(R u82 Z1008 82),(R u98 Z1837 98),Z3469,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u117 Z1069 117),(R u98 Z1936 98),Z3633⟩,⟨Z400,Z1231,(R (R (R Z2193 u47 47) u59 59) u171 171),(R (R Z4124 u48 48) u112 112)⟩,⟨Z613,Z1399,(R (R (R Z2619 u55 55) u59 59) u179 179),Z613⟩,⟨Z814,Z1617,Z2965,Z814⟩⟩,⟨⟨Z194,(R u82 Z1119 82),Z2011,Z3793⟩,⟨(R u65 Z446 65),Z1267,Z2239,(R u65 Z446 65)⟩,⟨Z643,Z1428,(R Z2670 u50 50),Z643⟩,⟨Z937,(R u98 Z1735 98),(R (R (R Z3092 u59 59) u64 64) u188 188),Z937⟩⟩,⟨⟨Z244,(R Z1178 u119 119),Z2080,Z3925⟩,⟨(R u15 Z517 15),(R u82 Z1316 82),(R (R (R Z2297 u47 47) u61 61) u173 173),(R u15 Z517 15)⟩,⟨Z701,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R u117 Z2751 117) u125 125),Z701⟩,⟨(R Z967 u81 81),(R (R Z1795 u97 97) u103 103),(R u128 (R u127 Z3299 127) 128),(R Z967 u81 81)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1208,(R u34 Z2125 34),Z4040⟩,⟨(R Z559 u79 79),(R (R (R Z1363 u31 31) u59 59) u155 155),(R Z2351 u48 48),(R Z559 u79 79)⟩,⟨(R u15 Z726 15),(R u62 Z1509 62),Z2898,(R u15 Z726 15)⟩,⟨(R u82 Z1012 82),(R u98 Z1841 98),Z3491,(R u82 Z1012 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1046 u17 17) u53 53),(R (R Z1877 u33 33) u53 53),Z3500⟩,⟨(R u39 (R u15 Z320 15) 39),Z1214,(R u98 Z2151 98),Z4055⟩,⟨Z593,Z1370,(R (R Z2379 u112 112) u126 126),Z593⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z1527,Z2922,(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1083 18),(R u98 Z1944 98),Z3690⟩,⟨Z405,Z1242,Z2205,(R (R Z4137 u48 48) u112 112)⟩,⟨Z618,Z1407,Z2636,Z618⟩,⟨(R u82 Z906 82),(R (R (R Z1630 u31 31) u64 64) u160 160),(R u62 Z2977 62),(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1130,(R Z2037 u48 48),Z3823⟩,⟨Z455,Z1280,Z2257,Z455⟩,⟨Z654,Z1437,Z2683,Z654⟩,⟨Z950,(R u39 Z1751 39),(R u128 Z3114 128),Z950⟩⟩,⟨⟨Z287,Z1184,Z2094,Z3938⟩,⟨(R u15 Z525 15),(R u82 Z1328 82),Z2320,(R u15 Z525 15)⟩,⟨Z714,(R (R Z1495 u95 95) u125 125),(R (R Z2776 u50 50) u53 53),Z714⟩,⟨(R u18 Z983 18),(R u34 Z1811 34),Z3321,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u117 Z1053 117),(R u117 Z1898 117),Z3524⟩,⟨(R (R Z350 u79 79) u103 103),Z1218,(R u98 Z2158 98),Z4063⟩,⟨Z600,(R (R Z1390 u95 95) u123 123),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z600⟩,⟨(R u15 Z779 15),Z1534,(R (R (R Z2935 u59 59) u61 61) u185 185),(R u15 Z779 15)⟩⟩,⟨⟨Z176,(R u82 Z1103 82),Z1955,Z3732⟩,⟨(R u1 Z424 1),Z1254,(R (R Z2219 u111 111) u123 123),Z4156⟩,⟨(R u15 Z622 15),Z1414,(R (R Z2646 u119 119) u123 123),(R u15 Z622 15)⟩,⟨Z917,(R u128 Z1648 128),Z3001,Z917⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R Z2061 u103 103) u112 112),Z3900⟩,⟨Z489,(R Z1287 u81 81),Z2269,Z489⟩,⟨(R Z666 u79 79),Z1444,(R Z2696 u114 114),(R Z666 u79 79)⟩,⟨Z960,(R u39 Z1765 39),(R u62 Z3196 62),Z960⟩⟩,⟨⟨(R Z296 u66 66),Z1190,Z2106,(R (R Z3952 u48 48) u112 112)⟩,⟨Z541,(R u82 Z1334 82),(R (R Z2326 u111 111) u125 125),Z541⟩,⟨Z718,(R (R Z1499 u95 95) u125 125),(R (R Z2805 u114 114) u126 126),Z718⟩,⟨(R u82 Z999 82),(R u98 Z1828 98),Z3327,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1063,(R u34 Z1916 34),Z3582⟩,⟨Z362,Z1227,Z2172,Z4077⟩,⟨Z607,Z1394,Z2610,Z607⟩,⟨(R u15 Z785 15),(R Z1551 u126 126),(R (R Z2960 u123 123) u125 125),(R u15 Z785 15)⟩⟩,⟨⟨Z187,(R u82 Z1113 82),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3769⟩,⟨(R u65 Z440 65),Z1262,Z2226,(R u65 Z440 65)⟩,⟨(R u15 Z632 15),Z1424,Z2656,(R u15 Z632 15)⟩,⟨Z934,(R Z1653 u95 95),Z3071,Z934⟩⟩,⟨⟨(R u65 Z237 65),Z1167,Z2067,(R (R Z3909 u48 48) u112 112)⟩,⟨(R Z510 u66 66),(R u18 Z1299 18),Z2281,(R Z510 u66 66)⟩,⟨Z671,Z1455,(R (R (R u117 Z2747 117) u119 119) u125 125),Z671⟩,⟨(R Z964 u81 81),Z1782,(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),(R Z964 u81 81)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1198,(R Z2115 u97 97),Z4030⟩,⟨Z548,Z1344,(R u62 Z2337 62),Z548⟩,⟨Z722,Z1503,(R (R (R Z2881 u55 55) u64 64) u184 184),Z722⟩,⟨(R u82 Z1009 82),(R u98 Z1838 98),Z3472,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1070 u81 81),(R u98 Z1937 98),Z3635⟩,⟨Z401,Z1234,(R (R (R Z2195 u47 47) u59 59) u171 171),Z4127⟩,⟨Z614,Z1400,(R (R (R Z2620 u55 55) u59 59) u179 179),Z614⟩,⟨Z815,Z1618,(R u62 Z2966 62),Z815⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1120 82),(R u39 Z2014 39),Z3794⟩,⟨(R u65 Z447 65),Z1268,Z2243,(R u65 Z447 65)⟩,⟨Z650,Z1429,(R Z2673 u50 50),Z650⟩,⟨(R Z940 u17 17),(R u98 Z1736 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R Z940 u17 17)⟩⟩,⟨⟨Z275,(R (R Z1179 u95 95) u119 119),(R Z2086 u33 33),Z3929⟩,⟨(R u15 Z518 15),(R u82 Z1319 82),(R (R (R Z2299 u47 47) u61 61) u173 173),(R u15 Z518 15)⟩,⟨Z703,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R u117 Z2752 117) u119 119) u125 125),Z703⟩,⟨(R Z969 u81 81),Z1799,(R u128 (R (R Z3316 u112 112) u126 126) 128),(R Z969 u81 81)⟩⟩,⟨⟨(R u39 Z316 39),Z1210,(R u34 Z2128 34),(R (R Z4041 u48 48) u112 112)⟩,⟨(R Z560 u79 79),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2362,(R Z560 u79 79)⟩,⟨(R u15 Z729 15),(R u62 Z1510 62),(R u128 Z2900 128),(R u15 Z729 15)⟩,⟨Z1021,Z1850,Z3493,Z1021⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
