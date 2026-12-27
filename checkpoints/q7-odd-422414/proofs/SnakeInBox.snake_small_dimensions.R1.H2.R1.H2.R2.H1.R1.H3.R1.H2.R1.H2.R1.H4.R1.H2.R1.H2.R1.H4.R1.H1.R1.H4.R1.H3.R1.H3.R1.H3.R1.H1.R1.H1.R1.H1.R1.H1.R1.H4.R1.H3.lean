import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1779136 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 123159664394326) (lf 155655) (lf 155655)) (lf 3288719399) (lf 16443482325) (lf 3383707)) (node (lf 927820697673220230) (lf 135801968418983) (lf 1135028616360984732) (lf 3359063)) (node (lf 84628054252200188107194376) (lf 680003) (lf 8855486620552901755048) (lf 10939924496)) (node (lf 352291) (lf 1695823) (lf 8389566549) (lf 12215148598))) (node (node (node (lf 13355835527) (lf 126458870415456) (lf 13355835527) (lf 13355835527)) (lf 62126769446953) (lf 1777753) (lf 3490077)) (node (lf 6493974569610265067656) (lf 106115288719541) (lf 123709890896033) (lf 3440993)) (node (lf 10537361555) (lf 56630687883271) (lf 68727060930667) (lf 95667712540696)) (node (lf 1026919682631073954) (lf 8781650092566125297806) (lf 66528306077785) (lf 105564793733166))) (node (node (node (lf 5033385995) (lf 131957099724906) (lf 5033385995) (lf 5033385995)) (lf 132504104607913) (lf 123709622509769) (lf 3309867)) (node (lf 29139004497941) (lf 1400987) (lf 2007269) (lf 3375473)) (node (lf 18144022470673) (lf 13490512009) (lf 16175194347) (lf 100066027552796)) (node (lf 12416524455) (lf 123709085573321) (lf 16980599019) (lf 117659958689846))) (node (node (lf 918828892453732493) (lf 16443154611) (lf 1558296054712647706) (lf 3195205)) (node (lf 100615582834823) (lf 532535) (lf 1908841) (lf 3424633)) (node (lf 53328528744465) (lf 113263389532298) (lf 132507192074449) (lf 12885426206)) (node (lf 129204361715851) (lf 6107603027) (lf 2023663) (lf 15369502784)))) (node (node (node (node (lf 1335431) (lf 131955757547606) (lf 1335431) (lf 1335431)) (lf 97318524510351) (lf 1540279456911474710) (lf 3326221)) (node (lf 26939175854093) (lf 1107986675685277846) (lf 123160269340878) (lf 3490135)) (node (lf 7969822190145161576584) (lf 1745097) (lf 59930565173323) (lf 113259361976336)) (node (lf 1466531) (lf 1504246261309063182) (lf 139104933028053) (lf 13825761358))) (node (node (node (lf 1122313) (lf 138553498501216) (lf 1122313) (lf 1122313)) (lf 106114751783085) (lf 66526426882121) (lf 3440927)) (node (lf 3422724115) (lf 106115288719513) (lf 1013431976446263456) (lf 3359079)) (node (lf 15944730714125) (lf 127008023060679) (lf 68726792478765) (lf 117657945423896)) (node (lf 100617059377319) (lf 62127843434573) (lf 1693419988130136120) (lf 11677679662))) (node (node (node (lf 10403045515) (lf 138554572243056) (lf 10403045515) (lf 10403045515)) (lf 11289650596080848748562) (lf 136903762043033) (lf 3277107)) (node (lf 954862087519248530) (lf 1581229) (lf 1612345848116297766) (lf 3482023)) (node (lf 35736342749209) (lf 14564270217) (lf 16040943847) (lf 10469720092)) (node (lf 11879653513) (lf 132505178595473) (lf 1711436585663037532) (lf 15369420854))) (node (node (lf 25840603766799) (lf 1499191) (lf 53332555817045) (lf 3211591)) (node (lf 819738705199775878) (lf 450591) (lf 66527500755017) (lf 3187075)) (node (lf 106113677893785) (lf 5436448843) (lf 1085498367919587536) (lf 737310)) (node (lf 3288703019) (lf 14228807826) (lf 3162371) (lf 136352327729216)))) (node (node (node (node (lf 89070240874630) (lf 827482) (lf 89070240874630) (lf 89070240874630)) (lf 1071953480082866342) (lf 135804250415303) (lf 3522833)) (node (lf 44531361882121) (lf 1515577) (lf 1585320401323098144) (lf 3391835)) (node (lf 17044376608779) (lf 125358554317000) (lf 1630361895557480490) (lf 126453501706256)) (node (lf 1417379) (lf 131405666967751) (lf 16712130791) (lf 15436374118))) (node (node (node (lf 92919001391241) (lf 16108003440) (lf 92919001391241) (lf 92919001391241)) (lf 97318524493969) (lf 66526426865689) (lf 3195173)) (node (lf 12013707411) (lf 136901614297241) (lf 1053968771944571042) (lf 3506535)) (node (lf 10478164982626875768844) (lf 1035941177416278150) (lf 132507057873101) (lf 126454038577176)) (node (lf 127005875314855) (lf 53331750412305) (lf 136905641238745) (lf 126455514972206))) (node (node (lf 13624369291) (lf 819754100241744018) (lf 136904298930329) (lf 3522869)) (node (lf 30238247673863) (lf 2072757) (lf 135805190037671) (lf 3391859)) (node (lf 53330676293663) (lf 58829979623499) (lf 16040911023) (lf 128653330300956)) (node (lf 8560118009301034123400) (lf 123709085524113) (lf 16980599029) (lf 136351656640566))) (node (node (lf 43433863667727) (lf 30239992635415) (lf 68725718605901) (lf 3342667)) (node (lf 48929945346069) (lf 4362477601) (lf 108807751456828358694338600) (lf 3416479)) (node (lf 106113677861009) (lf 7315628109) (lf 203417436569682) (lf 15435874334)) (node (lf 11879686315) (lf 5704933397) (lf 3293443) (lf 13825163342)))) (node (node (node (node (lf 79187223900077411688054791) (lf 16107044954) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1450033) (lf 9076798002144061571222) (lf 3522841)) (node (lf 82209907429036952849072140) (lf 66524816023605) (lf 123710025212113) (lf 3539291)) (node (lf 50029859659795) (lf 56630687899719) (lf 9224444023324234301610) (lf 138548129792016)) (node (lf 1876137) (lf 122609439662223) (lf 16577781943) (lf 16644333688))) (node (node (node (lf 1138699) (lf 128658296356966) (lf 1138699) (lf 1138699)) (lf 132503030849681) (lf 66526426767385) (lf 3162407)) (node (lf 14161240211) (lf 136902151184537) (lf 893029) (lf 3441003)) (node (lf 2080563215) (lf 99135754527527676485877768) (lf 132507057627309) (lf 138548666662936)) (node (lf 8486285992611741450374) (lf 62127843385361) (lf 1121531563521933496) (lf 138550143057966))) (node (node (lf 24740957921293) (lf 7852204085) (lf 51133398278219) (lf 3473729)) (node (lf 47830836371463) (lf 12953493661) (lf 8781695141208057757862) (lf 3539315)) (node (lf 35736342732817) (lf 99739700883462732043010058) (lf 1657386792527921200) (lf 286750)) (node (lf 129204361732267) (lf 8855446076609906933904) (lf 1139548161054703836) (lf 117660629778496))) (node (node (lf 113811198713999) (lf 101717107859607) (lf 68725718556701) (lf 3457359)) (node (lf 84626873552489231146975240) (lf 12953460897) (lf 136905372803273) (lf 3539325)) (node (lf 1008894837687255184) (lf 14832771277) (lf 2007157) (lf 16912449566)) (node (lf 15906250925) (lf 14832804051) (lf 3449251) (lf 128656685744206))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369683030) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3154468903) (lf 14832803989) (lf 3408135)) (node (lf 927837190414786698) (lf 135801968320663) (lf 15101321431) (lf 3408215)) (node (lf 119307817394327) (lf 630857) (lf 9150634525732254580904) (lf 95667175669776)) (node (lf 417827) (lf 44535523139655) (lf 8389566517) (lf 12885426211))) (node (node (node (lf 11208417415) (lf 128657893703776) (lf 11208417415) (lf 11208417415)) (lf 62125695639569) (lf 48934106603545) (lf 3522845)) (node (lf 7674638247921714299016) (lf 101717107974297) (lf 1013431976714764496) (lf 3473761)) (node (lf 10537361547) (lf 98530627489893313900199942) (lf 62129722712141) (lf 100065759117336)) (node (lf 1368103) (lf 8781650092566125265038) (lf 66528306077753) (lf 11677491246))) (node (node (node (lf 5033517067) (lf 136355146301546) (lf 5033517067) (lf 5033517067)) (lf 8855234388183685070992) (lf 136904298930391) (lf 3326251)) (node (lf 46731190542357) (lf 2056363) (lf 1892455) (lf 3408241)) (node (lf 35736342749213) (lf 14564335817) (lf 16175194343) (lf 105563585773596)) (node (lf 11342766217) (lf 132505178595529) (lf 2072827) (lf 12214550582))) (node (node (lf 1171471) (lf 1515701) (lf 1558296054712582170) (lf 3227973)) (node (lf 118209782161559) (lf 532527) (lf 66528037642343) (lf 3449251)) (node (lf 53330676293657) (lf 1053955576194228362) (lf 132507057856721) (lf 548894)) (node (lf 15771984011) (lf 6107619411) (lf 2023647) (lf 126456722931776)))) (node (node (node (node (lf 1204363) (lf 136353804124246) (lf 1204363) (lf 1204363)) (lf 96218744414351) (lf 1540279456911376406) (lf 3211535)) (node (lf 44531361898509) (lf 9076626847213796245654) (lf 1843297) (lf 3539287)) (node (lf 7969822190145161560200) (lf 1745101) (lf 1630362445917470794) (lf 9664413712)) (node (lf 1859747) (lf 1504246261309030414) (lf 136905641074869) (lf 14362632278))) (node (node (node (lf 13745036271623) (lf 15436914790) (lf 13745036271623) (lf 13745036271623)) (lf 97318524526737) (lf 66526426882073) (lf 3473695)) (node (lf 1812127763) (lf 136902151184567) (lf 1013430876934635680) (lf 3408231)) (node (lf 10477894764999764770828) (lf 127008023109831) (lf 68727060930637) (lf 10201284632)) (node (lf 96218610196615) (lf 62127843434569) (lf 1693419987324829752) (lf 123156980039726))) (node (node (node (lf 11476787339) (lf 138555109113976) (lf 11476787339) (lf 11476787339)) (lf 12282405043) (lf 136904298930389) (lf 3309875)) (node (lf 1237015) (lf 1581213) (lf 1612345848116068390) (lf 3506545)) (node (lf 53328528793625) (lf 1663051) (lf 16040943823) (lf 123155772080156)) (node (lf 15637815465) (lf 132506252353741) (lf 208915598835820) (lf 126456051843126))) (node (node (lf 43432789811215) (lf 3825655847) (lf 53332555817037) (lf 3342663)) (node (lf 963853893275631750) (lf 385055) (lf 66528037642313) (lf 3219847)) (node (lf 106113677893777) (lf 6241755211) (lf 1085498367919587504) (lf 15033171998)) (node (lf 3020251149) (lf 14363025554) (lf 3187075) (lf 138551351017536)))) (node (node (node (node (lf 4764852231) (lf 1876058) (lf 4764852231) (lf 4764852231)) (lf 1071953480082866318) (lf 119311441649815) (lf 3211543)) (node (lf 44533509398541) (lf 31339772813337) (lf 1585320401323032608) (lf 3440987)) (node (lf 50029859676187) (lf 1630279) (lf 9224444023324234498250) (lf 128652524994576)) (node (lf 1482915) (lf 114912858267791) (lf 16712130775) (lf 15704342563))) (node (node (node (lf 900803498022609030) (lf 16644874360) (lf 900803498022609030) (lf 900803498022609030)) (lf 132503030849705) (lf 66526963769417) (lf 3227941)) (node (lf 10403111059) (lf 106115288703129) (lf 126459139874978) (lf 3342697)) (node (lf 2214846487) (lf 1035945575462789254) (lf 132507057873069) (lf 128653061865496)) (node (lf 100617059360903) (lf 62127843434513) (lf 136905641238713) (lf 128654538260526))) (node (node (lf 13624500363) (lf 1482805) (lf 9150593986187843240136) (lf 3350935)) (node (lf 47830433718279) (lf 1417373) (lf 127008828350631) (lf 3424627)) (node (lf 18143888220177) (lf 58829979639883) (lf 16040714415) (lf 131951865233436)) (node (lf 1400875) (lf 132506252353681) (lf 16980549869) (lf 138550679928886))) (node (node (lf 81605370723245044522893318) (lf 101717107957927) (lf 68725718605853) (lf 3359055)) (node (lf 48929945329673) (lf 1441187618644951072) (lf 136905372803303) (lf 3441021)) (node (lf 123705863905425) (lf 7315496973) (lf 203417436569650) (lf 15704342558)) (node (lf 1417387) (lf 7852466261) (lf 3326211) (lf 123159127523406)))) (node (node (node (node (lf 13355786375) (lf 16643981402) (lf 13355786375) (lf 13355786375)) (lf 62125695688721) (lf 9076770979996205891734) (lf 3244315)) (node (lf 82209907429036952849072136) (lf 66524279119897) (lf 123710025179297) (lf 3318163)) (node (lf 50029859659787) (lf 56630687948871) (lf 9224435015574619766954) (lf 85772107743256)) (node (lf 1482925) (lf 8781650092566125297862) (lf 16577650871) (lf 16912449571))) (node (node (node (lf 1812045835) (lf 131956831289446) (lf 1812045835) (lf 1812045835)) (lf 106114751766673) (lf 103971162662587912732344344) (lf 3309863)) (node (lf 7748434236364146507923) (lf 9150449853405299277976) (lf 1876195) (lf 3457387)) (node (lf 10551681742394114621454) (lf 14027399367) (lf 8855504637150434525356) (lf 10469228572)) (node (lf 1384489) (lf 62128917192721) (lf 1121531563521802424) (lf 105565330604086))) (node (node (lf 42333143965709) (lf 11363716797751741530132) (lf 51133398212635) (lf 3522881)) (node (lf 84022336846697872777953286) (lf 12953428125) (lf 9076843046387410583718) (lf 3252619)) (node (lf 53328528777233) (lf 99740291179273090748661770) (lf 1657386792527724592) (lf 1335326)) (node (lf 15772000427) (lf 1728595) (lf 2056439) (lf 12885639232))) (node (node (lf 113811198697611) (lf 135802102669479) (lf 68725718491165) (lf 3490127)) (node (lf 84628054144109948558278664) (lf 106115221553312) (lf 136905372803241) (lf 3383707)) (node (lf 1008911880453062808) (lf 15906513101) (lf 8389599349) (lf 11677319203)) (node (lf 1417357) (lf 16443416787) (lf 3482023) (lf 131955220676686))))) (node (node (node (node (node (lf 1138823) (lf 126458199326806) (lf 1138823) (lf 1138823)) (lf 3154436111) (lf 1761367) (lf 3424519)) (node (lf 927837190414786694) (lf 828762948696850582) (lf 15101321423) (lf 3424599)) (node (lf 7969822190145161576596) (lf 11953940565911115726914) (lf 9150666052578913616040) (lf 100065222246416)) (node (lf 1368227) (lf 1504246261309063238) (lf 68727597867093) (lf 12886237248))) (node (node (node (lf 13355901063) (lf 131956428636256) (lf 13355901063) (lf 13355901063)) (lf 62126769446929) (lf 66526963769431) (lf 3359007)) (node (lf 7674638256168252833928) (lf 136901614297269) (lf 1013431976714764448) (lf 3490145)) (node (lf 85772310036618) (lf 98531217785703672605851654) (lf 62129722712109) (lf 105563317338136)) (node (lf 30239321546759) (lf 8781650092016033906830) (lf 1693419988130267224) (lf 113261375242286))) (node (node (node (lf 9597722763) (lf 138554169589866) (lf 9597722763) (lf 9597722763)) (lf 8855301943827363070096) (lf 123709622509721) (lf 3522861)) (node (lf 86321931657363) (lf 137450900242586) (lf 57731273482311) (lf 3441009)) (node (lf 53328528793629) (lf 15638077641) (lf 16175194319) (lf 113260167282716)) (node (lf 15637749927) (lf 132506252353743) (lf 2056427) (lf 123157516910646))) (node (node (lf 17043571204103) (lf 16443187381) (lf 1558295504352788506) (lf 3293509)) (node (lf 118209782145171) (lf 532511) (lf 62129454243913) (lf 3473785)) (node (lf 53330676293649) (lf 128656552321162) (lf 132507057660081) (lf 13825064990)) (node (lf 8633859947400709554314) (lf 50033618214931) (lf 1958111) (lf 128655746220096)))) (node (node (node (node (lf 1335435) (lf 138552827412566) (lf 1335435) (lf 1335435)) (lf 131403384971431) (lf 1540278906820018198) (lf 3375377)) (node (lf 26939175854089) (lf 1107986675685179542) (lf 53332287299617) (lf 3211609)) (node (lf 1269787) (lf 1876173) (lf 1630362445917470762) (lf 123154966773776)) (node (lf 10773348927599370633250) (lf 1504245711217672206) (lf 1135043461982748852) (lf 1335386))) (node (node (node (lf 40133852274697) (lf 15704342629) (lf 40133852274697) (lf 40133852274697)) (lf 132503030849709) (lf 66526963769429) (lf 3522847)) (node (lf 5570256915) (lf 101717107875993) (lf 1859683) (lf 3424615)) (node (lf 10478164982626875818004) (lf 118211393151111) (lf 68727060930605) (lf 123155503644696)) (node (lf 127005338443943) (lf 44535523123217) (lf 136905775554793) (lf 11677769774))) (node (node (lf 13624270987) (lf 100617462112403) (lf 123709622493337) (lf 3326259)) (node (lf 17044108140551) (lf 2072769) (lf 1612345298024710182) (lf 3539313)) (node (lf 35736342749201) (lf 50033081294923) (lf 16040943791) (lf 15369207836)) (node (lf 15637881001) (lf 123709085556881) (lf 208915598835804) (lf 128655075131446))) (node (node (lf 43433863553039) (lf 3825655831) (lf 68725987057755) (lf 3375433)) (node (lf 1253401) (lf 1581121) (lf 66528037642281) (lf 3375485)) (node (lf 123705863938193) (lf 5167996941) (lf 1085498367919390896) (lf 827422)) (node (lf 7315267629) (lf 1744981) (lf 3195139) (lf 737347)))) (node (node (node (node (lf 4764917767) (lf 15435874394) (lf 4764917767) (lf 4764917767)) (lf 1071953480082833550) (lf 122609976533143) (lf 3375385)) (node (lf 82208726765350394861289480) (lf 31339772715033) (lf 1585320401054597152) (lf 3473755)) (node (lf 50029725442067) (lf 47834058006599) (lf 9224444023324234498218) (lf 131951059927056)) (node (lf 1417385) (lf 122609573945487) (lf 16712130743) (lf 15704809578))) (node (node (node (lf 900812294115631238) (lf 16912449637) (lf 900812294115631238) (lf 900812294115631238)) (lf 106114751783057) (lf 53332287234073) (lf 3309861)) (node (lf 12013723795) (lf 106115288604825) (lf 128658163130530) (lf 3359083)) (node (lf 2080595991) (lf 7047028807) (lf 130307900154029) (lf 131951596797976)) (node (lf 127005875364007) (lf 62127843418129) (lf 136904835801273) (lf 131953073193006))) (node (node (lf 7453250302387237781643) (lf 3825639475) (lf 8265118743802991411352) (lf 3375425)) (node (lf 47832447000599) (lf 2072749) (lf 9076870068535266394310) (lf 3473779)) (node (lf 35736342732825) (lf 50033081278475) (lf 1974385) (lf 136349911810076)) (node (lf 10994466657705893576714) (lf 8855378520966094717072) (lf 16980549853) (lf 12885450816))) (node (node (lf 96216999387275) (lf 101717107957911) (lf 68725987057749) (lf 3408207)) (node (lf 48932092846101) (lf 12953526449) (lf 132506789404841) (lf 3473789)) (node (lf 123708011454617) (lf 14027432139) (lf 203417436438578) (lf 16107044894)) (node (lf 15906218155) (lf 102762974726248130400632852) (lf 3350935) (lf 15369617486)))) (node (node (node (node (lf 10134610055) (lf 16912449626) (lf 10134610055) (lf 10134610055)) (lf 62126769446957) (lf 9076798002144061472918) (lf 3277083)) (node (lf 114909770817679) (lf 66524816023577) (lf 123710025113761) (lf 3375457)) (node (lf 10404098780955983101962) (lf 47834057990151) (lf 9224444022773874507946) (lf 10200793112)) (node (lf 1876141) (lf 8191291231262545068174) (lf 1117028512710705334) (lf 16912769148))) (node (node (node (lf 2885787659) (lf 136354877866086) (lf 2885787659) (lf 2885787659)) (lf 132504104607917) (lf 123709622509781) (lf 3162411)) (node (lf 1220629) (lf 1466539) (lf 1908965) (lf 3506539)) (node (lf 1318945) (lf 14564270279) (lf 9298226494919463764140) (lf 10940022812)) (node (lf 3825606697) (lf 123709085573325) (lf 1121531562716496056) (lf 12214362166))) (node (node (lf 9887797121270329483274) (lf 1482931) (lf 50033349713947) (lf 3547567)) (node (lf 100615582834835) (lf 16980123821) (lf 9076870068535266164902) (lf 3375481)) (node (lf 53330676293661) (lf 129206375243915) (lf 1657386792259289136) (lf 11677319198)) (node (lf 11745452171) (lf 50033618231379) (lf 2056431) (lf 123158187999296))) (node (node (lf 113811198697607) (lf 135802102669463) (lf 139103322218709) (lf 3539279)) (node (lf 84628054252200188107210772) (lf 581699) (lf 132506789159081) (lf 85771570872336)) (node (lf 1008911880453062800) (lf 15906611405) (lf 8121131093) (lf 11678277678)) (node (lf 1941677) (lf 14832836821) (lf 3514795) (lf 136353267253326))))) (node (node (node (node (node (lf 1204359) (lf 128657222615126) (lf 1204359) (lf 1204359)) (lf 97318524510375) (lf 1540279456911474758) (lf 3293453)) (node (lf 1187857) (lf 1107986675685277862) (lf 14967038159) (lf 3473751)) (node (lf 7969822186296669536392) (lf 1679561) (lf 1925227) (lf 105562780467216)) (node (lf 1400995) (lf 12322785372643846045710) (lf 68727597867061) (lf 13825064995))) (node (node (node (lf 13356032135) (lf 136354475212896) (lf 13356032135) (lf 13356032135)) (lf 91880723694654925561987088) (lf 53332287348761) (lf 3408159)) (node (lf 1204243) (lf 106115288719529) (lf 1013431976714698912) (lf 3514795)) (node (lf 1286173) (lf 98531217821732469624815622) (lf 68726792478797) (lf 113259898847256)) (node (lf 88858040197222780681601030) (lf 1712209) (lf 1693419988130267192) (lf 117659421818926))) (node (node (node (lf 11476770955) (lf 136355548954736) (lf 11476770955) (lf 11476770955)) (lf 1466419) (lf 136903762043081) (lf 3211569)) (node (lf 117108257235091) (lf 1581237) (lf 1612345848116297798) (lf 3457393)) (node (lf 18144022437905) (lf 15638143177) (lf 16175194287) (lf 117658213859356)) (node (lf 12416589993) (lf 123709085573265) (lf 2072701) (lf 12214640694))) (node (node (lf 43431850270727) (lf 2007221) (lf 1810525) (lf 3342661)) (node (lf 118209782145159) (lf 450607) (lf 62129454243881) (lf 3539321)) (node (lf 88521223381137) (lf 1679437) (lf 132506789224625) (lf 14362001438)) (node (lf 1417261) (lf 118211795902611) (lf 137455464202462) (lf 131954281152576)))) (node (node (node (node (lf 1335443) (lf 15033172058) (lf 1335443) (lf 1335443)) (lf 792729753094504590) (lf 122610110881943) (lf 3490065)) (node (lf 26939175837705) (lf 1107986125593821334) (lf 1585320401323098192) (lf 3359067)) (node (lf 17044376608787) (lf 1876181) (lf 1630362445917274154) (lf 15369109520)) (node (lf 1384611) (lf 114912858300559) (lf 1135041811574325428) (lf 15033720928))) (node (node (node (lf 92918464454791) (lf 15705350250) (lf 92918464454791) (lf 92918464454791)) (lf 106114751783081) (lf 53332287332377) (lf 3178789)) (node (lf 10134659219) (lf 136901614297257) (lf 7181492323) (lf 3457383)) (node (lf 10478164982626875817996) (lf 963883583378350214) (lf 139104396091627) (lf 15369175064)) (node (lf 100616656707719) (lf 62128917192783) (lf 136905775456473) (lf 15369355310))) (node (node (lf 11476885643) (lf 12282388627) (lf 136904298930377) (lf 3391797)) (node (lf 47830836387863) (lf 1482909) (lf 128108608643239) (lf 3359091)) (node (lf 53328528793617) (lf 58829174317131) (lf 16040911055) (lf 126454307012636)) (node (lf 15637749897) (lf 132506252353737) (lf 208915598770268) (lf 131953610063926))) (node (node (lf 43432789794827) (lf 3691405335) (lf 53332555816989) (lf 3457353)) (node (lf 13745439023113) (lf 4362543153) (lf 62129453998121) (lf 3391869)) (node (lf 123708011454621) (lf 5436448781) (lf 1085498367650955440) (lf 1875998)) (node (lf 11068532859376786292748) (lf 7852433491) (lf 3260675) (lf 15704342595)))) (node (node (node (node (lf 4765048839) (lf 15704342618) (lf 4765048839) (lf 4765048839)) (lf 1071952929991475342) (lf 9076798002144061571270) (lf 3490073)) (node (lf 82209907356971112272592904) (lf 66524279136281) (lf 12986944727638820388896) (lf 3490139)) (node (lf 50029725442059) (lf 56630151028807) (lf 8781713157805590528170) (lf 136349106503696)) (node (lf 1482921) (lf 131405666967695) (lf 16577781975) (lf 16107462768))) (node (node (node (lf 900812294652502150) (lf 16913309820) (lf 900812294652502150) (lf 900812294652502150)) (lf 132504104607919) (lf 66526963769369) (lf 3326245)) (node (lf 14161207443) (lf 136902151184553) (lf 860261) (lf 3391851)) (node (lf 2080595983) (lf 7047159881) (lf 139104396091597) (lf 136349643374616)) (node (lf 127005875298439) (lf 62128917192777) (lf 1121531563521933528) (lf 136351119769646))) (node (node (lf 15944059559947) (lf 7852171315) (lf 9150562459341049888920) (lf 3440961)) (node (lf 47830836371475) (lf 2072733) (lf 9076870068535266394278) (lf 3506547)) (node (lf 53328528777241) (lf 58829979607051) (lf 1657386792527921232) (lf 138548935098396)) (node (lf 11745468587) (lf 8855446076609906966672) (lf 16980484317) (lf 113262583201856))) (node (node (lf 96216999387271) (lf 135802102669491) (lf 68725987057693) (lf 3440975)) (node (lf 48932092846089) (lf 12953526433) (lf 136904835915945) (lf 3506557)) (node (lf 123708011454609) (lf 15906480331) (lf 203416228479026) (lf 16643981342)) (node (lf 1450157) (lf 14564368595) (lf 3416479) (lf 126457662455886)))) (node (node (node (node (lf 11208351879) (lf 15369764960) (lf 11208351879) (lf 11208351879)) (lf 62125695672337) (lf 9076798001593970114710) (lf 3391773)) (node (lf 114910844559497) (lf 66524279021593) (lf 123709890961617) (lf 3408225)) (node (lf 10404368998033136959498) (lf 56630151012359) (lf 1941613) (lf 10939990040)) (node (lf 1876149) (lf 8781587041621250719886) (lf 2039929) (lf 100067235512366))) (node (node (node (lf 5033271307) (lf 138553901154406) (lf 5033271307) (lf 5033271307)) (lf 106114751733905) (lf 136903762043093) (lf 3244331)) (node (lf 15944596496403) (lf 2056371) (lf 1941733) (lf 3285391)) (node (lf 18144022470681) (lf 15638012103) (lf 9298240007367613317292) (lf 95667980976156)) (node (lf 11879653543) (lf 132505178595533) (lf 1121530463204868280) (lf 113261912113206))) (node (node (lf 86321394720907) (lf 12148170901) (lf 1558296054712647754) (lf 3178821)) (node (lf 118207768879251) (lf 1135012671294636188) (lf 9076870067985174806694) (lf 3408249)) (node (lf 35736342700049) (lf 129206509461643) (lf 132507192107217) (lf 12214255646)) (node (lf 15772016811) (lf 5839167571) (lf 2056415) (lf 12885729344))) (node (node (lf 783705509597364358) (lf 100617327796375) (lf 123709890928797) (lf 3391829)) (node (lf 84628054252200188107210760) (lf 614467) (lf 136904835670185) (lf 9663922192)) (node (lf 319523) (lf 8707854109071898132620) (lf 8121131061) (lf 12214255651)) (node (lf 1433647) (lf 16443449557) (lf 3547567) (lf 138552290541646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213610d82250f41 0xe82427c3af0709 0x1aa2428c3a50676 0x1bec31248538df6) (w 0x209421b87348c4b 0xb943bb4855908e 0x169c2fd86e490af 0x17fc32d48598d5e)) (q (w 0x216e37186e08cb7 0x217637086e30d89 0xb843cf485f8aba 0x1b8c350486185c6) (w 0x1254432c6e110c7 0x21a6112855c90cf 0x1a72435c4e30b49 0x214c36e46258c4a))) (q (q (w 0x138c43584c710db 0x1abe2fd86ae90df 0x21642644871899a 0x21ce0e2850490b3) (w 0x1b0243ac01d0745 0x17fc31648778df6 0x183e353860e8bff 0x21aa316c1df042d)) (q (w 0x138c11283bb10be 0x3840d9828c90bf 0x21ee18983a290f3 0x21f63dd82e90ec1) (w 0x5360a8814d0e19 0x17742b7837b0ad5 0x1aa643b86a88e1b 0x21fe109804d0a31)))) (q (q (q (w 0x135a440c1750949 0xb2c3f54883836a 0x1bc434f488585ae 0x222624988878dde) (w 0x42445c5970bcd 0x1804376488d8f16 0x2246340840a911f 0x19e2449c6a70d49)) (q (w 0x11442df46798d92 0x12f426088330572 0x225e12082fa912b 0x124a33dc6a70cf5) (w 0x1a3a312c13b0c4a 0x226e34e88998df6 0x1bb23c6c78d0021 0x1e74008489d9132))) (q (q (w 0x1e163c28010913f 0x199a3c7c78f0021 0x228631b83050bea 0x842451c32b0735) (w 0x18943ee48a5836a 0x1f5c2a987a08c4b 0x22a61de8310914f 0x1a12455c59b0511)) (q (w 0x18a631488ad8dc6 0x1b74340c6fb0d01 0x16a4458c40b115f 0x22d63c080109167) (w 0x102c45bc8ad0ced 0x10943e848b98716 0x1a7245dc7c50f82 0x1bc437748bd8d02))))) (q (q (q (q (w 0x17f43528492917f 0xb1c11781a08bfb 0x1f243c0879f1183 0x23043d3478183ee) (w 0x23060fb88030f16 0x1ee4461c2290341 0x1ee2462c8370f3a 0x682462c8c5045e)) (q (w 0x6823c5c8030f16 0x18da3cec8370f3a 0x85a2fac18d0bea 0x1d7a31bc1dd00f6) (w 0x120c2f3480385c2 0x230e11788c2918f 0x23260c28189051d 0x1462465c1df0421))) (q (q (w 0x1cc2466c5c503be 0x223c3394731895e 0x234624285e6919f 0x1a74469c6fb0ce5) (w 0x235e378869091ab 0xf8c3ed48d98d06 0x237633c862a91b7 0x1a1a46fc3e30ed1)) (q (w 0x102c26588e18d5e 0x99c0e581a091c7 0x23960fb85bb0b7a 0x239e0c28189050d) (w 0x11442ca889511ca 0xaa40ba82fb0b3e 0xe6c026807e912b 0x974143407f8746)))) (q (q (q (w 0x23a6371867691cb 0x239c0da88e51185 0x6d42a884dc9187 0x239e0da821691cb) (w 0x42475c3e31029 0x1d72476c5530c6e 0x1e82477c76105c6 0x23be47782e505d6)) (q (w 0x42478c4e30995 0x2324008477d8efa 0x22e43eb48c98b36 0x1e2400848f38fb2) (w 0x23d625787728f13 0x203a12fc25f0191 0x84a47bc74b0226 0x1c3247cc07b03ba))) (q (q (w 0x6140dc470d845a 0x15ac1a285028373 0x8bc10a48fb8ada 0x13042dc48fd8352) (w 0x93c14448ff897a 0xd1c2b7490181ba 0x17ec36343438686 0x1e9c21287b69207)) (q (w 0x20a4239880e920b 0x7f428c49078e96 0xdec29f490983e6 0x15ec2d4490b897e) (w 0x1ad2486c5f90dc2 0x244636e890f8df6 0xd92369c6e30da5 0xde429e437586ea)))))) (q (q (q (q (q (w 0x1b3a489c56f0ad6 0x15ec2e649158df6 0x17de2fb86ef122f 0x1b0248cc90f0dd9) (w 0x223c367491b922a 0x247636e85aa911f 0x1b842e685f90de5 0x247e25f853c8bf3)) (q (w 0x17a2490c8bf0dbd 0xc31789238dd2 0x15f42d44925831a 0x24a62bd8776924f) (w 0x1b72495c6f10da1 0x1aaa496c573122a 0x1334368c6d10de2 0x165c405492f8aee))) (q (q (w 0x164c4024931907a 0x1de2498c9310b22 0x17a400149299252 0xcec19945e98bd6) (w 0x180435a850c8bd7 0x24ce45f86c28d6b 0xe8249ac0250745 0xc422f5c3a50bd6)) (q (w 0x12ec25943c38786 0x14428e49378316 0x13428e4939809e 0x14bc28a493b8096) (w 0x19ce43b86728a5f 0x17ee36385fb0cb1 0x19662ca85930f81 0x12ca363c5910965)))) (q (q (q (w 0x1b2435d44b38b32 0x7cc0fb82128d77 0x24f60df821290ef 0x24c235bc6f10d6d) (w 0x13842634931895e 0x25061e284a2927f 0xb124a1c5210b9d 0xcf4198494583a6)) (q (w 0x252620f8419128f 0x1ab24a5c5210ab5 0xcac1d2494d8dc6 0x153c451494f8a9e) (w 0x15ec2db87e89147 0x72c28149518af2 0xc424a9c5690ada 0xc421a4c3ff0692))) (q (q (w 0x1eea220c43d0882 0x1eee1488297051a 0xc424aac5450bcd 0x91c147444f889e) (w 0x25660ca82ba92af 0x1b3e30086cf0ae1 0x256e28d8549126d 0x16dc2de82650b1d)) (q (w 0x257621585a884cb 0x25424afc4e103a1 0x1fa24a8c57109c2 0xfe41f449618b76) (w 0x16ec0e6850092c7 0x72c2de49658b6e 0xf061e088a892cf 0xe6a454c1fd1215))))) (q (q (q (q (w 0x424b4c545078a 0xe4420b471f8e3e 0xbea4b5c5e10952 0x1bb42e7496d84c6) (w 0x248c32f46018c02 0xac32fc3050006 0x3fc06180bf005a 0x12c2491c15301fa)) (q (w 0x42258c5510a9a 0xf3c188418f831e 0x25c61fb83e892df 0x25ce010841f083a) (w 0xde625483790949 0xc441ff853b0bb1 0x22840c649758bba 0xc441ff85d89143))) (q (q (w 0x25de2ee83cb0abe 0x125219ec33d065d 0x1a9c36549798776 0x16dc0e685ba92f7) (w 0x134e269893692fb 0x197a4bfc6f10c4d 0xf524c0c34d06aa 0xc2425184a502da)) (q (w 0xdf429e416d8616 0x117c300868e8a7b 0x1a3e120856a8c03 0x25a24c1c5210a15) (w 0xd0401b4969890a 0x22f424a401b8036 0x25fc34840378816 0xf941ee865e8d23)))) (q (q (q (w 0xf962c885b887bb 0x25ba227c44b089d 0x44c231496f8796 0x219c2d5497f86a6) (w 0x85a433c4e3086e 0x1fa49ec553127a 0xe8203fc3a3003e 0x12424c2c0510092)) (q (w 0x19c24c3c4611136 0xc1ad85f30ca6 0x1a964bd86a486b7 0x1a1634288630921) (w 0x1cfa431c4370921 0x11b423787b905ae 0x1bee37d889092f7 0x22460d782ad0519))) (q (q (w 0x1e7a333c6670609 0x21b42d5498985d2 0x131a436c4e3098e 0x1a22354c5570d52) (w 0x5cc1ea46898d4e 0x5ce2a084a3094a 0x138c435885d0aad 0x1d724c5c7b10f6a)) (q (w 0x9420c498d8226 0xe9c1cd498f882e 0xe84010839a9323 0x155c352848e9327) (w 0x265e0e682fa932b 0x1bbe37886ef0b9d 0x1b8637086e30d25 0xebc42786730aad))))))) (q (q (q (q (q (q (w 0x263c19884169333 0xc4c2108416931f 0xe6c4c983329337 0x267622189649327) (w 0x6e24cfc4430945 0x226c24949a18046 0xdf41bd84a29347 0x113c1fd896486fb)) (q (w 0xb3447749a58622 0x26a627184c6934f 0x26ae35088ad0811 0x135a4d6c56505f5) (w 0x198c18249af8362 0x155c49985c88cc7 0x135c013832e9363 0x21cc26f432f89aa))) (q (q (w 0x714280487389aa 0x26d62bc85cc9367 0x1c82332c6650609 0x21942d249b7853a) (w 0x26ee221898e9373 0x23561c488d50925 0x1a9c34b49bd80d6 0x33c45885a48d2f)) (q (w 0x1d7418d84e30856 0x5cc3d287b50e42 0x23ba0b9c54b0a82 0x14c1b048b182ea) (w 0x1ed2029c5150a26 0x1d724dfc7b11352 0x23a435649899312 0x129c1fe84a88d5b)))) (q (q (q (w 0xc6c1c248e98bc6 0x213e18d884e9383 0x105a4a0c4851281 0x5dc47749c38656) (w 0x271e0d184c8938b 0xa1a4e4c8af080d 0x1c0a4e5c2890046 0xf4c1c589cd80d6)) (q (w 0xaac2dd49cf874e 0x2c6058825e93a3 0x12d212fc4c10b1d 0x62412844b58316) (w 0x7960c381e484a3 0x14ea2c6c4c10b19 0x12f4280453b897e 0x141625e85048a03))) (q (q (w 0x140a29fc4bf0a7d 0x16644724503897a 0x228e24388a28b1f 0x1b1a1a4c4c10691) (w 0x62c25946c78316 0x12c60c584b08967 0x267a472c2ed11dd 0xbf4193499f8906)) (q (w 0xd6617f8358864f 0x922278c4b709e1 0x5fc0d341838306 0x69e0c081d482ff) (w 0xc8a0eac2fd0649 0x154c47c424985fa 0xc9607088908647 0x1eea448c2f51185))))) (q (q (q (q (w 0x11fc0b647bb853a 0xd6e17f835a82db 0x2602461c75b11d9 0x127c4bb48ed85fe) (w 0xf7618083dc893f 0xa2f8c5f10005 0x17b400145f38be6 0xe2f780028bdb)) (q (w 0x622f7c6050031 0x18bc0c640198c06 0x1816318818c8c07 0x632317c6330319) (w 0x19140f7418d8c6a 0x18c6327825a83df 0xc1212dc65104b5 0x19bc19c43058cc2))) (q (q (w 0xce633683388c67 0x187a1fac67f07e9 0x1bc4318461f8de2 0xfd637883f48c63) (w 0x18ca2f7c6e30bdd 0x1a9c30b46338d92 0x188635386208c2f 0x1862308c65d0c21)) (q (w 0x197431146198cba 0x7be32e81ee8c47 0x18e212dc65d04b5 0x1ba431e46358dd2) (w 0x17b637585ec8c73 0xc12302c6eb0c09 0x1b6c31743058dd6 0x18f636d86628c5f)))) (q (q (q (w 0x181a001c6bf0005 0x1a6c2f846078d36 0x191634d86648be3 0x190a304c6530c11) (w 0x194c32646438ca6 0x17ce32985f28c9b 0x420c2c1850021 0x62c00841938326)) (q (w 0x61e0c380108317 0x420c4c1890021 0x1d6c00841918322 0x19463c880108c9f) (w 0x42329c7970021 0x1e64008465d8e7a 0x198e3ca80108cc3 0x682008c7010021))) (q (q (w 0x340d040098012 0x3e00781a0801b 0x12c20d0c4bb0969 0x166444844b18976) (w 0x127e1e7849e896b 0x21aa332c3130735 0x22c4390466d9392 0xd4c4e0466f8856)) (q (w 0x1a6e46b86748cff 0xe9c1e2867f0f49 0x654281856e8d4f 0x254c35fc91f03f2) (w 0x1b6e155879e8d93 0x1b8e239816f0e7d 0x1ba600680090311 0x192a375c92110d5)))))) (q (q (q (q (q (w 0x22bc204464b8be2 0xb343dc46f18b52 0x1cf645b838c8e03 0x1e923adc5430bcd) (w 0xb744ba47919386 0x15bc0fc891e85bb 0x1b8c42645698ad2 0x1b04376855b0b92)) (q (w 0x1e5648c89828dc7 0x21ca3cbc89d08c5 0x11c41ee47998626 0x173a1eec46308ca) (w 0x87c2fa866708e2 0x156c38184ed09d6 0x129c1d383c70aae 0x11c63bd87a30f5a))) (q (q (w 0xc54037813707b9 0x1be1c28389063a 0xe9c1e989cd0711 0x2136239897e87bb) (w 0x172a2fdc5fb05e5 0x22de2ad88919266 0x3400780090ef9 0x24660fb81cb11f3)) (q (w 0x1df24bac6b70a15 0x1df24bbc0e501ce 0x42a4c0c009001a 0x15d204fc2fb013e) (w 0x1a0448a840d04de 0x169c3cf86dd1383 0x1c8404f82910552 0xf5418d866d0856)))) (q (q (q (w 0x27e3da84e30f4a 0x14842b8888f0b91 0x27a4e4c57b095e 0x1ecc2f387b10a96) (w 0x1ec42bd83e31392 0x25ac2f3409f8f6a 0x119c04f87a7131e 0x1ee41fc840307fa)) (q (w 0x1ebc18887a908fa 0x169a04fc4a10932 0x240c42d855d05de 0x1e842e686f50de6) (w 0x1ee42bd8467013e 0xe9c3d7831108fa 0x27e3d887b509c6 0xbbe44c86ed0b99))) (q (q (w 0xd2c3d4898d08c5 0x22a417785e10a26 0x1ecc49b847f0e7e 0x119c1d389b10a42) (w 0xc4423e87b90f6a 0x22fc2e644038f5e 0x138c201809e92d7 0x11f43dc857b0f6a)) (q (w 0x27e3d887af0622 0x100e2b886d30ced 0x15043d984af0d4e 0x263c3d383e30bce) (w 0x1c824e6c3c50f62 0x167421589d38552 0xe2a4eac7b70f4e 0x262218fc067063e))))) (q (q (q (q (w 0x16a44ea89d78b36 0xbec379829110b6 0x14c28f85650b92 0xf1449b87b70af6) (w 0x1a6c22f49d58bc2 0xd4c1f186a713b3 0x1e9a4edc3c50f4a 0x1ecc4ed89d793ae)) (q (w 0xff423389cd13aa 0x11f43dc857b07f2 0x27c3d884a10932 0x1ebc18887a90f6e) (w 0x150435387b28943 0x1ec44c785e70f4e 0x10a432f49cd878a 0x101c1aa834d022a))) (q (q (w 0xf8c18d845f08c2 0x21844e6859b0f4e 0x234c3408899063e 0x12843d085cd0dda) (w 0xf141e987a50e06 0x1eb41d38499013e 0x119c1f6877b0f46 0x11fc39f83f907fa)) (q (w 0x1ee43db857b0f52 0x1ec43d7831108fa 0x1184370886a813f 0x1aaa1a6c3e30856) (w 0x26fc2e48355917e 0x1ecc214c4af0a42 0x105c18985e70a96 0x44c1a687a7131e)))) (q (q (q (w 0x119c0ba875d0e42 0x11fc39f83f907fa 0x11f43dc857b0f52 0x1ed43d887af0622) (w 0x22c44db85a68943 0x1e842e686f310b6 0x119c25484a10dc3 0x11f43dc857b07fa)) (q (w 0x1ed427187af0622 0x147c2e444a18f62 0x1ecc44c80530dda 0xf8c08989c908c2) (w 0x120c24287a70eba 0x1cfc23384a10bca 0x1ee42bd87a908fe 0x24dc3d7831108fa))) (q (q (w 0x275a250c7b10f6a 0x1d743908113069a 0x15ec39f86e102ea 0x128447484e30f72) (w 0x1ea423f84670f6a 0x1ec43d7831108fa 0x128644e8460869b 0x147c1f181130b92)) (q (w 0x120c4a987a70eba 0x1edc2bd87af0bca 0x118446c84088dc3 0xf8c21580cf11b3) (w 0x1e9c4aa898e936f 0x1d743908113136e 0x1b8425483f902ea 0x11f43dc847f0e7e)))))))) (q (q (q (q (q (q (q (w 0x1edc1a684670f52 0x27c3d7831107fa 0x275647287a0937f 0x26dc4eb49bf937e) (w 0x5d43ae87210226 0xf8c4c6846093af 0x21824eec7a7131b 0x275c3d089dd0b36)) (q (w 0x147c2e486ed1132 0x12a44df85e112a6 0x1cfc1fe84670dc2 0x1ee42bd87a908fe) (w 0xd343d7831108fa 0x117a04fc7b7013e 0x14841a985c9113a 0x15242a787b30f4a))) (q (q (w 0xe12370c5e7069b 0x14841a985c9119e 0x233e2a485e690c3 0x1e9418988610f66) (w 0xf8c3d389c3082e 0x1ee423389bf8dc2 0x16644c449d7874e 0x1ed424c89d713bb)) (q (w 0x1edc3dc857b013e 0xff423e83f90f52 0x1e9a24cc7af0622 0x1c0c1f183b30f22) (w 0x27540bb86e1137e 0x119c3dc857b0952 0x1eca370c7b50f6e 0x12b428f852100a6)))) (q (q (q (w 0x1b4c37685710b92 0x44c23086931132 0x12143d3875d07c6 0x277437085e50906) (w 0xfe41fe84670932 0x15ec3d4847f0e7e 0xc4423e87b90f6e 0x12663da809f0f5e)) (q (w 0x1724256851f00a5 0x226436986ed0ae2 0x189a370c4610d26 0x354378479192d6) (w 0x44c17784608de3 0x120c3d3875d07c6 0x27c24c89dd0eb6 0x1ee423387b70af6))) (q (q (w 0x1ea423f873f08fa 0x19d204fc7af0622 0x148433f835312ea 0x1e9402987b3095e) (w 0x16544c444998f52 0x25d615589888eb7 0x1d7417486db11dd 0x164c4ce46db8b76)) (q (w 0x10041fe86da933b 0x1d6c04f87af0622 0x17143d9409f813e 0x26c44dfc5210eb7) (w 0x1ed42bd87b109c6 0x6843cc886093af 0x1edc2bd87af0f66 0x22644c647998f6a))))) (q (q (q (q (w 0x1ecc29085c90dda 0x1ed43db857b0b8a 0x1e942e2879890c3 0x275c43087a71386) (w 0x176c2ef8467074e 0x1d6a430c7b70bba 0x15ec214498d9392 0x1d6c214c7b10f6a)) (q (w 0xf8c3d384170626 0x176c2ef87b1131a 0x19bc203498d8f6a 0x172418986ed0d02) (w 0x1ecc0d0852110e6 0x176c3d783e30b8a 0x1ed43db857b0bba 0x5dc1d9870293af))) (q (q (w 0x23942e287a10f32 0x27763da85dd0bb6 0x1e924efc9bf0b91 0x275c3d389c313ba) (w 0x177c43084a9131a 0xff423387b70bb6 0x1ea423f873f07f2 0xc4423e87b9013e)) (q (w 0x1bcc2e448618f5e 0x15c44a986d30a3e 0x17143d984af13b6 0x15ec2ee87af07c6) (w 0x140a4c6c7b10f6e 0x254c2b4853d032a 0x1e9c4c783c50b8a 0xfe41fe8467131a)))) (q (q (q (w 0x17742ed85df0f52 0xc4423e87b9013e 0x117a29ec8610f5e 0xf143d2835305de) (w 0x119c2bd87a707c6 0x15c428485c8931b 0x2454284c8bf08be 0x15ec36e86df1132)) (q (w 0x275c33785a493af 0x2634254856909c2 0x1e9c1f185c50f66 0x177c3d483fd08ce) (w 0x1edc2bd809f0bba 0x1ebc188847d0f72 0x21343ae456990c2 0xe9c1c2867511ae))) (q (q (w 0x19e41c6466f86a6 0x1c0c34a806b10c3 0x1e843ae8177109a 0x19bc254835311ca) (w 0x1e9418985c50f66 0x14f42b489c3082e 0x11fc39f83f907fa 0x27c2ed85df0f52)) (q (w 0x1ebc188847d0f72 0x1be432d82f287f3 0x1419983a288fb 0xfe223fc365009a) (w 0x27c2ed84010db6 0x27e3d7831107fa 0x15ec3d881730bcd 0x23ba0b9c8cf013e)))))) (q (q (q (q (q (w 0xff639f83f98596 0x1214370875d0226 0x15ec1f181730bca 0x14f60b788ee82e7) (w 0x1ee40b9847307f9 0x44c4db41738f6e 0x19be2a585e68ad3 0x4ea36dc9c507a9)) (q (w 0x263620486298c52 0x128a0b9c9a702e5 0x27c24184a50db6 0x1e9c241866f13af) (w 0x11cc3cc417382e6 0xfe424c873f0f62 0x1ed44d387b91152 0x1e9c3d283a70342))) (q (q (w 0x12ac2f28483090a 0x12660b9809f094a 0x11cc3ccc9a70f71 0x22a63ae8113136e) (w 0x14f439f88b10e42 0x1e6423989c893b7 0x23943d0816f0e7e 0xe443d8841707b6)) (q (w 0x276c3d389d70a9e 0x1ed404f84a30bce 0x239646b84648f43 0x102439f86830226) (w 0x10ac1a980cf02de 0x1e943ae88ef07c6 0x1e8424184850f4e 0x1edc24c88b10e42)))) (q (q (q (w 0x1ec20b9c1730f66 0x276c3d34499865e 0x12944c4859b0f43 0x1edc04f81730bc6) (w 0x176428f855682e7 0x15ec34387b91206 0x138c18d866d080e 0x15ec239834c8cdb)) (q (w 0x152416e87b907fa 0x1ed43d2866d0f62 0x1ebc18883ff0842 0x262a1a6c3a707c6) (w 0xb743dc857b0a42 0xd342a5854f0f66 0x27c25385e7074e 0x10f43d384210f6a))) (q (q (w 0x126216ec7af0622 0x169443584ad09c2 0x1a0449586dd0ae2 0x1ee4204857b0d06) (w 0x12143ae89a7019e 0x6121a6c7a70bca 0xb7447743fd803e 0x1c8421087b5069a)) (q (w 0x10f43d383e3089a 0x5cc3db87af0622 0xd3614b86f085bb 0x1a0420480cf0eb9) (w 0x16643d8886b0dba 0x1ed42bd834d0f3e 0x1edc16e83e30f32 0x1e9c22687210842))))) (q (q (q (q (w 0x1ebc1888173087a 0x12662fc85a885bb 0x1cfa2fcc57b08e6 0x1c8416e853d1152) (w 0x5cc21e844d0f4e 0x5ce3db87af0622 0x240417d82411301 0x1ebc15482c9058e)) (q (w 0xc5447642dd8bc6 0x273c1ee8119063a 0x1a1c2ff86790276 0x33c0a384090d16) (w 0x1e7c16e87210856 0x1dec3d688ef05d2 0x1c0c03584830f4e 0x1e9c1f1875d07a6))) (q (q (w 0x129425587a50906 0x1ebc18883ed1282 0x4660b987b7013e 0x100a16ec92b0ae1) (w 0x1ee435384af0af6 0x150c24f87b30f62 0x1ebc25385e70a82 0x9044d0431587c6)) (q (w 0xbec1448287065e 0x91c256829109c2 0x15d42b885a90b4a 0x1a0c340892b0dba) (w 0x1ee4204879f0af6 0x1d744d380cf05d2 0x108418a85e5090a 0x14a18ac7a707c6)))) (q (q (q (w 0x16a43d98291135a 0x1a0433c86dd0d4e 0x1ec418d84070d0e 0xd343cf85990966) (w 0xf143d285e10f5e 0xcbc2bd8798865f 0x108404f831511d2 0x1e9c1f1844d0e42)) (q (w 0x23bc3d78311087a 0x4660b987b70232 0x1d7418ac4730ad1 0x1c84477816f0e7e) (w 0x44c4c6432f9162 0x1d7438180cf00d6 0x4f40b781770e7e 0x22c4390842b11de))) (q (q (w 0xf8c4a087a5069b 0x150c2cc85e68807 0x19e41ee875c893f 0x1ee42bd85710daa) (w 0x12bc1ed83fb0bb2 0x1ecc3d8898f06a6 0x179c2a085430abe 0x25043d289890b36)) (q (w 0x1eca255c4830946 0x12ac3d3453d895e 0x27c3d783110806 0x142c35d86868807) (w 0xd4c18d84af080e 0x10f43d044ab87c6 0x4643d783110806 0x1df208cc7b702e6))))))) (q (q (q (q (q (q (w 0x24444c14173809a 0x100e2bd84af10d6 0x1ea22afc3a7094d 0x72c4cb41198232) (w 0x19b62e187b88ad3 0x1d6a1a6c3e30699 0x18ac33c838706a6 0x1d7403581130276)) (q (w 0x5dc0b787030e7e 0xc4c4ea80cb027a 0xd343d384170832 0xd362ed85df0f4a) (w 0x10a2197c32f0cd9 0x170c3d987b908e6 0x270c0b7873f0b8a 0x177c2ed84170626))) (q (q (w 0x250419787a713aa 0x128c1d384a5069a 0x1a6c1ee434d8bbe 0x1ecc3dc8353109a) (w 0x1cfc3ae85c50b86 0x5dc0b783d5070f 0x4642ef84a3094a 0xf7647787a5013e)) (q (w 0x15ec23984a113bd 0x1cfc3ae81130cda 0x250447787b502de 0x1edc1a683db07ba) (w 0x46404f85df094a 0x235c037434d8f52 0x1a1c34183530cf2 0x170c20487b30f72)))) (q (q (q (w 0x1eb43ae80cf0b8a 0x113439084210ef6 0x4642ef84a7074e 0x10f43d383e3013e) (w 0x1e943d78311069a 0x15d412a85a880df 0x24ac45f86dd08e2 0x1a0c34085211206)) (q (w 0x171420487b30d0e 0x1ed41f1875d019e 0x15ec2ef84a7078a 0x14b429588a084ab) (w 0x1edc1f6825487bb 0x1e9c22687210842 0x1ebc188834d087a 0x1be04f811900de))) (q (q (w 0x95617d81f70485 0x1be08c806f0cd9 0x1ea2214c5291141 0xcbc3d4406f80de) (w 0xd3421e87a700de 0x4643db87af0622 0xbec2c5891880df 0x1e7c15585bd0b76)) (q (w 0x1d743d788ef05d2 0xcbe29085568233 0x27c25285e30231 0x1ebc188806f0896) (w 0x44c2bc86e08233 0xaac39f85bb08e6 0x17943ae88ef02de 0xd363d489890b2a))))) (q (q (q (q (w 0x128c2f3854107a9 0xd341f187a6889b 0x112c04f844d0906 0x16544e287af0622) (w 0x1ea403781191312 0x1136242866e869b 0x1ee4477858913a1 0xc44225844d069a)) (q (w 0x1bc4c485950f5e 0x19d41f182dc869b 0xfec4dd89cd0f4e 0x1ec42db84af0af2) (w 0x179c1ea85430ac2 0x1ebc188844b0946 0x19b6348813a88e3 0x5bc39f8113109a))) (q (q (w 0x1d7447780cf00d6 0x1e9423884830f4e 0x1c844c48595027a 0x11c64e287031162) (w 0x1e9c37183e30d9d 0x259420b84af0af2 0xe4429087b1134a 0x179c3da83a70a9e)) (q (w 0x11c424289410946 0x1ebc188844b013e 0x1c0c03789890b2a 0x1ecc3d48119138a) (w 0xe1a08cc799069a 0x27141ea88ef02de 0x177c25284a30f4a 0x1ebc188844b0232)))) (q (q (q (w 0x26c21a6c06f013e 0x16ec23984e10af2 0x5bc155873f0b7a 0x1ecc3dc852111de) (w 0x176c4c485c50b86 0xd344a087b5074e 0x4642ef84a3094a 0x1ebc188844b013e)) (q (w 0xc6c263406f80de 0x1be03787a8813f 0x466089847308c1 0x107a1a6c6d30d25) (w 0x1ebc47c43878626 0x15740de85a68723 0x14842e441bd89da 0x105c05b83e888e3))) (q (q (w 0x17142f344ed883a 0xdc41b5850a8cdf 0xdc62fa86b286d7 0x1734348c8870921) (w 0x11c62bd84708d4f 0x1ace26f833f09ad 0x942367c9ab0921 0x129a370c2c504ba)) (q (w 0xc6c20346e392de 0xea429585568de3 0x1b8c21e84a48eb7 0xca4276443d8906) (w 0x322371c3090b2e 0x2be084810b015e 0x124a3ccc8dd0711 0x164446747a188ee)))))) (q (q (q (q (q (w 0x22a6339855a9143 0x124c467c8870b9d 0x23a621085ba91bb 0xc4227cc4f90621) (w 0xbea223c447087e 0x100413242b98572 0x237623b88dc91db 0x18e63018639034d)) (q (w 0x39447cc24f051d 0x246615285ba9223 0x16f24a0c26704bd 0x26062c884f7055e) (w 0x262e184830b00dd 0x2636280819704bd 0x17f637b83a70bf9 0x1df201dc03b0cbd))) (q (q (w 0x226c2314997849e 0xf8c378489b8922 0xebc29089948de3 0xcbe1d7832e932b) (w 0x101c22f834b0cc9 0x1402332c6811132 0x14c418849a18396 0x26ae2bc85b8934b)) (q (w 0x26b62a7832b09a9 0xd6c335830303a9 0x5402080ab0be6 0x1024203845f08c2) (w 0xc0e302864683ab 0xcb619688750839 0xd6e184858912c9 0x6e2335c9370a25)))) (q (q (q (w 0x124a43ac4fb09e6 0xe8a4e4c3bb02b6 0xcac451832d02e6 0x2736352855a82e7) (w 0xcac0b980b70839 0xf8c0ea41739386 0x147402583a083ab 0x19aa4e7c54b06be)) (q (w 0x1df2335c34b0986 0xcb62a589cf065a 0x12424eac17905f5 0xf6c20f49d790ca) (w 0x19a6182866893b7 0x87610e82210be9 0x19924eec9210b49 0x19ac22f466587c6))) (q (q (w 0x1a0428383e303aa 0x19ae3d481d59132 0x114a1e1c3bf0785 0x1afa229c3070616) (w 0x1a3a35fc95306ee 0x19240c1468f89ea 0x12440ea869c8c93 0x155c352849483ab)) (q (w 0x278623687a892a7 0x278e26a834710e5 0x13ac4dcc9b90929 0x1a2436b43b7876e) (w 0x25e4352855c89d7 0xf8c20449e58776 0x27a61f1840693cf 0xa1a4f5c4e30ab9))))) (q (q (q (q (w 0x193433349ed848e 0xd4c4ec867e8c9b 0xb7616e868293b3 0xe421dec3bd089d) (w 0x72c0fb89ef858e 0x27ce2da89f185f6 0x1a7c45f89bf0b9d 0x10843da846d0922)) (q (w 0x89a4dfc13d0f52 0x191c1c58633011a 0x160c1ee8605062e 0x1dec3d187ad0b02) (w 0x240c2ab855d03da 0x1cfc23b85cd011b 0x1ec428081bb0596 0x22fc19787b30a92))) (q (q (w 0x1a8c34f88d31206 0x1ed41d784950d3a 0xd1c270842105da 0x16bc4df85e7027a) (w 0x11dc4678490865f 0x1484165873f0c0b 0x4f43da854b0f66 0x191e04687b08c67)) (q (w 0x179c319832f0f49 0x1eac3dc89f3137e 0x27ba197c5af0842 0x13dc32345af8592) (w 0x234c17685af0376 0x1cfc23b85cd0d3a 0x1a8c34f88bf0596 0xebc4f8813d092a)))) (q (q (q (w 0x10842da87a509c2 0x1cfc1f181188c67 0x124434e88990596 0x1e9c3ae87a912f6) (w 0x27c409e8633090e 0x1ee43da85b5065e 0x1a7a197c4210f56 0x191e24886338bee)) (q (w 0xb2c39f897b88ee 0x7344dfc2fb027a 0x1ee43db85050396 0xcbc1a384210f56) (w 0x22842bc89de865f 0x30c1fa49f187ca 0x15e412983dd07c2 0x10fc39085b904be))) (q (q (w 0x1bc43d384490b26 0x1ee43bd87a30f5a 0x139c27287a90842 0x1ecc45f89f10f62) (w 0x1ee423b87b90a42 0x10fe1ff825e87eb 0x16542f349f38b72 0x1d7417485c50f3e)) (q (w 0x176c4d589de93eb 0x164c33587a693bf 0xeec4e689788cd7 0x1ec41fa808c939b) (w 0x22fc2e688a10b9e 0x11dc2e288d30d02 0x1cfc34e86a30d3e 0xbb409e82cb092a))))))))) (q (q (q (q (q (q (q (q (w 0x10841d785af0376 0xfd42ae408d8f72 0x1a8c34f86811206 0x56c24889cd0d3a) (w 0x1c0c165873f08ee 0x23417d8219047e 0x1ee421083af0b5e 0x11dc377408d8f6a)) (q (w 0xb2c24a873f0d3e 0x56c39f43f5827a 0x8fc38182cb139a 0x14841fa82fb0432) (w 0xebc2d7808d0f66 0x23621087b90f6a 0x1ecc2dc854b0cd5 0x277c28f85210af2))) (q (q (w 0x1a7c45f85cf0b9a 0x1cfc23b84910d3a 0x1dec3d1813d0596 0xfd63d287b90f6a) (w 0x16043d884e507b9 0x15742e689f10b06 0x148448188bf0f66 0x12444e686a30d3e)) (q (w 0xeec39f847702b6 0x6ec11f87030596 0xbec10c81f70722 0x1e8c3d6808d07ea) (w 0x10843dc87b50ef6 0x11dc353408d858e 0xb2c335c73f07eb 0x56c35346ef827a)))) (q (q (q (w 0x2343d546a788ee 0x97a046c975065e 0x178c2dc83ff058e 0x236197808d12ea) (w 0xcbe381823f13dd 0x15ec165873f0d4e 0x11d42e649df83ee 0x16a40de829b07ba)) (q (w 0x1a8448188bf10b6 0xeec4bc86a30d3e 0x5ac0b487030e42 0xedc3bd87a30f5a) (w 0x15ec335813d0af6 0x277c3d541bd827a 0x1eac4df87b70842 0x12621dbc7b70842))) (q (q (w 0x1cfc23b84758af6 0x19ae14884210596 0xeda350c90d0d41 0x1ee404687b70cd6) (w 0x16141ee408d8f56 0x6f42e443b78b0e 0x274c3cf41bd8af6 0x1eda335c2e90296)) (q (w 0x72c2df890d8af6 0xbec0fb82c70722 0x72c4f749bf8af2 0x16fe17d81f70b7e) (w 0x1a7c45f89bf0b99 0x123c1dd832e937f 0xcbe17d81f7137e 0x16842bc85bf0f6d))))) (q (q (q (q (w 0x240c45f855d0b9a 0xeec24986a30d3e 0x1cfc11f81450e06 0x1d7416382cb0722) (w 0xcbc17d81f70432 0x1ea2197c7b513c2 0x6f43db41d583aa 0xd2c42781d4837b)) (q (w 0x1b1c3d887a70a26 0x176c2f085910b26 0x1dec3d187af0b76 0x124434e88d30f6a) (w 0x147c29087b3037a 0x22fc37785cf0af2 0x4f43da84910d3e 0x1ee43d5808d065e))) (q (q (w 0x178c2f089f4837b 0x15e429085bb0f66 0x15ca0eac5cd0b9e 0x91c15f832d0a7a) (w 0xa34143893701ca 0x16f42bc87b1038a 0x19644be8981090e 0xba42d787a70f3e)) (q (w 0x5c4390875d084e 0xebc1dd87a50e06 0x24544498493074e 0x4f40ea86ed0dee) (w 0x17341db85ce83ab 0x124c0dd869f117e 0x5c438183bb0b5e 0x1edc21984370e42)))) (q (q (q (w 0x1e8c3d681bd03aa 0xcbc09e87b50ef6 0x2363dc87ab011a 0x2320dec5950b79) (w 0x2363d587b913c2 0x1a84248866b0eb9 0x278414889750f6e 0x1c84154898883ab)) (q (w 0x7544ba87b7086e 0x2363dc87ab011a 0x2de01180b70309 0x1f420eac4450839) (w 0x109c3e0432d886e 0x14f62bd87d0865f 0x22d22d0c0790425 0x16fe3e4800f001a))) (q (q (w 0x261a32cc57b0ae1 0x242df466b88de 0x1a8603b82148b7f 0x84a363c2390425) (w 0x1a0448e46ef845a 0xc6c39e86f0909f 0x14541bb8360923b 0x8e41a143618a3a)) (q (w 0x1f242df49758bc2 0x17842f186648b7f 0x178403c82148ccb 0x25f60d682108f93) (w 0x26fe16482c70b7d 0x232a4e9c68113cd 0x24542bb49df8bc2 0x27c60d084de93c3)))))) (q (q (q (q (q (w 0x2592476c8ed0b6d 0x155a4c6c265131a 0x1b442b849f59236 0x105c05b841c93ef) (w 0x65411688fa816f 0x27ee368857293f3 0x27f60fb825d05bd 0xe8a4ffc0b50311)) (q (w 0x87c0c6437586ea 0x1b860ee86e08747 0xa32500c5470425 0x61410b4a03836a) (w 0x1a9424b4a05830e 0x152c33744979296 0x15e444885588d4b 0x281e2de85bb09c2))) (q (q (w 0x922504c8ff1065 0x20aa124c2fd0cd2 0x26b625d84bd135a 0x282e1a3833f0839) (w 0x133428886b70d55 0x283e2ea8940941b 0x107c20c8021128d 0x28460fe853e928f)) (q (w 0x284e00f802109bd 0x97c2dc4a158342 0x248649085ca942f 0x255a1a1c3431349) (w 0xcfc19949578346 0xef420085ba934b 0x16449243bd8782 0x2fc096492580ae)))) (q (q (q (w 0x12bc2b94a19822a 0x14541bb851c9437 0x1b403886fe943b 0x1d94034870880e3) (w 0xc6c1c5406980e2 0x287e1d9855c80e3 0x1d7a4a9c3af12a5 0x1c1a173c2eb05ce)) (q (w 0x28863ee8761029e 0x14ce2a085330a29 0x1d943b5831b1331 0x26663b387750ee2) (w 0x1452511c3af0711 0x118a508ca1d1422 0x19024d1c46f1346 0x19022f8c1a70be2))) (q (q (w 0xf40d3805d0c0e 0x8bc1148008807b 0x8bc11486e88c0f 0x28963b7800e8c83) (w 0x289e00680090f19 0xe9c1d9856d0f9d 0x118c34d83889453 0x61c0c282108d37)) (q (w 0x32515c00d0012 0x22516c64f0ede 0x28965128a2d0ede 0xb242dfc5bf05d2) (w 0xace15a82b30552 0xff24c3c425130d 0xff610982110092 0x268a34dc3530d35))))) (q (q (q (q (w 0xb9c4c44a2d86a6 0x28ae0078a2a9313 0x21f4401c2e51005 0x28be339838890fb) (w 0x28c61d983531296 0x564239847d1285 0x28ce0fb8a2488fb 0x195c42d89290b4d)) (q (w 0xb4c39d815905e6 0x6d43b884e30b8e 0x1ddc51281d70422 0x24a442c4657844a) (w 0x21663bb85c511ea 0x1e5e1a987971285 0x1dcc51ac9370a29 0x4343b484730f2e))) (q (q (w 0x7f439d8859058a 0x1bfc03c876505a6 0x84c3bb84e30cae 0x8440da87710346) (w 0x195e3bc8a2503ae 0x195c3ba81fd11f5 0x8440da827305aa 0x75c3b782911466)) (q (w 0x24b42d34657944a 0x28ce49085a6925b 0x1de42908a379252 0x28e63bb84e30ee6) (w 0x151c3b8877505aa 0x289432b854d0aa2 0xa8c47782910ec2 0xacc43e82ad0562)))) (q (q (q (w 0x28ee00787848caf 0x1f840eb81dd0012 0x240068a3a947b 0x8b41fe4a3b8fc2) (w 0xb5451d4a3f8a8e 0xab432b82e51483 0x290e159887d0546 0x291629084e31465)) (q (w 0x15ec3f188fb0fce 0x171410887e5036a 0x291e3f487e10bba 0x1f9c4fcc54713f1) (w 0x1fa43f0857b148a 0x1fac14882e50fc6 0x153451a4a4985ca 0xb940da8a490fca))) (q (q (w 0x292e2bd8a449493 0x151c3f287e30fce 0x2924108854d0aa2 0x1fac0fb81fd148e) (w 0x1fa451e8a3b1486 0xac4156865705ca 0xa44477887d0546 0x151c10842a38566)) (q (w 0x15bc1bd891e855b 0xd4c3ed42b18ad6 0x195e4eb85a88567 0x23524ebc4250fb1) (w 0x1f6246ac3b106a6 0x842521c7e30636 0x261a523c1c70382 0x21c434a498787c6))))))) (q (q (q (q (q (q (w 0x293623788d49493 0x1074198830907d1 0x71c0e0820e949f 0xec41dd87fa94a3) (w 0x11b4237875694a7 0x25c64b88a4e94ab 0x5860b083bb10cd 0x2522527c1a109ad)) (q (w 0xe8a52bc5e10aa2 0x244c21e43a38c8a 0xd4c1c4443d846e 0x218643086949227) (w 0x29662cd81b3051d 0xd8252dc3b10929 0x15d21b0c54d0b8a 0x11dc40e4a5d922a))) (q (q (w 0x1eda52aca550e92 0x297e39f87b90bf2 0x120625283790901 0x298623983e311b1) (w 0xc6c1d9806d1171 0x1a1634289e680db 0x13a41c588d30671 0x118a19cc3ad005a)) (q (w 0xf8c33543ad90c2 0xe2c19a855c9173 0x183430788d30d96 0x18361d9802d0136) (w 0x1c8c151878105f5 0x1bb447a86b48f03 0xa8c17d887c8d6b 0x29961638a2494c7)))) (q (q (q (w 0x1c74531822f0452 0x1e02531c87d1312 0x7fc43e8a6305d2 0xb0c52347819312) (w 0x56c5264a638bba 0x22d4174864e949b 0xd860ef836094cf 0x241a316c54d0c59)) (q (w 0xba43e2490794aa 0xba43ba4a558ed6 0x24a432b47cf8f9e 0x1ddc39d843702ae) (w 0x191e21b864694d3 0x1f4c23b8781027e 0xb2c1748741059a 0xadc17d4a6b90fa))) (q (q (w 0x10f452287ce94db 0x1f4c43e859d0f96 0x10f63e685e10fa2 0xc4c067842b1165) (w 0x10f42cb84d90f82 0x16fc0cc81a10af6 0x178417487d10fa6 0x1e04166898913be)) (q (w 0xbec0e681c10522 0x29b43e88a6b0f8a 0xb2416385bf05d2 0x11cc3e1443d90fa) (w 0xba4215847509b3 0x153452587cc88eb 0x151c2a887cf0f96 0x11d43e084830bce))))) (q (q (q (q (w 0xbec1488a63087a 0x1d043e88a6b0f8a 0x1e044c482e90fa6 0x16fc53682cd0596) (w 0x10f643e82c9058e 0x1f3c3b88a450ee5 0x11d62a385510a9a 0x165c2d4842b0ecd)) (q (w 0x1dc437984d710b6 0x1f3c2908a450b96 0x77c3b981a10562 0x1de44948475148e) (w 0x7043af8777052e 0xb1c43e4475839a 0x151c0ef82b08b3b 0x8bc2df48b3855a))) (q (q (w 0x26242ce843d0452 0x120c3b5443d90fa 0xb1c2df459d8ece 0x21f44c48229045e) (w 0x28940d586a09497 0x1a860eb81dd030e 0x84403b80750309 0x1da2350c6a10426)) (q (w 0x1d43274a6388e6 0x29b423a4a6b80ee 0xb2416682c7144a 0x21f421e8a4b05f6) (w 0xb7a23ac9890f02 0x83c0e180a100be 0x8c40ca819700ea 0x6ac03b820e8143)))) (q (q (q (w 0xbec05047818462 0x2863c082310c9e 0x293a525c6b71305 0x1d82527c5db0b8a) (w 0x29be10c822505f6 0xf361e683d10621 0xf4600e80230429 0xdec1a44a718bca)) (q (w 0x16f42b585b903a2 0x178c15784fb0352 0x7d451243498bca 0xd262b28349055a) (w 0xa341438a7113fd 0x8b451245658bc6 0x113c2dd4a718466 0x172c23689290ed6))) (q (q (w 0x29ce3bc876f0b9e 0x16e42dd83471365 0xc244d985bc94eb 0x26ce53a825f07fe) (w 0xa7c14d843907b9 0x29e6236876894ef 0x24543768a7b8b9a 0x1a3421d83db0aea)) (q (w 0xc163b68763060a 0xf5e1eb830707b1 0xbb4477826714e1 0x7d40fc821087b3) (w 0x250c3bc41f58bca 0xebc249443b85aa 0x29f627185588d1b 0x1d9a0eac48303a9)))))) (q (q (q (q (q (w 0x165443e4a7f87c6 0xd242b74a81859a 0x8cc0d485e70ad6 0x13ec40188ef0a8e) (w 0xd2617685c31502 0xd261a482cd0ec1 0x2892401c4170ecd 0x6f21a4c2d10692)) (q (w 0xd4c3b44a81855e 0x2a161a984629507 0x27062e489c10dd9 0x2702543c8bf0d05) (w 0x27643b980530a3e 0x1d7c3b3831b07c6 0x24dc2ed85e10b26 0xc2c22585bd037a))) (q (q (w 0x15e43b283a70ee2 0x26322c9c5c71282 0x1b6c25249c192de 0x14c2f285410a9a) (w 0x16c44e0830b0802 0x171c3b78593068a 0x27643b985c5126e 0x11cc3b2877107c6)) (q (w 0x120c4dd4593874e 0x1b6c2c987668db7 0x16c44e083fb0b66 0x14040ca890b0ede) (w 0x1a922c9c5c7068a 0x14843b98593090a 0x15e41d384731362 0x1da42c9c77509c2)))) (q (q (q (w 0xf042c48779078a 0x11644d849bb8ede 0x23d4290850b0ae2 0x24543b486a50ee6) (w 0x8942ae86c1121e 0x26ec39d816f0ec2 0x1dd437f85890ef2 0xf1c1e083bd094a)) (q (w 0xe9c3b78485078a 0x16c42d984e10af2 0x148435443bd8ee2 0x1794029877311ea) (w 0x1cec485816d0bbe 0x1dd42808593032a 0x1de4225830b074e 0xc6c27089370b12))) (q (q (w 0xc241fd86db0ece 0x1dc42d683bd0eca 0x19fc35684c682db 0xf1e18d877311ea) (w 0x1d72252c9f7098d 0x1a4512851703b2 0xf4c27d85630ac2 0x16b41de858b02da)) (q (w 0x1d742a6851282db 0x2704034837b0b82 0xd2c0b683cd0622 0xe9c3b783850716) (w 0xef43b285b1068a 0x1d7a034c9370b5a 0x91c06582710516 0x68c1f18575081a))))) (q (q (q (q (w 0x13b4003833082db 0x1b6c24183fb07d2 0x25340b684ca83b3 0x19d433b892b115a) (w 0x5b403483c682db 0xe9c0ec87670636 0xd142d984e10af2 0xef43b287710b62)) (q (w 0x17941cf40698b5a 0x16f43bb416d873a 0x15ba0ecc421084a 0x241c24942718a8a) (w 0x1574537813d02d2 0x1bd437b89031126 0x15e427083bb14f6 0x17443bc876b0b66))) (q (q (w 0x11dc44485cc8517 0xbec39d83a7027a 0x7f40fb82db0ada 0xa2c3ba84fb144a) (w 0x99c2bc85dd0ed6 0x22042d985d10ef2 0x97c2d885df0802 0x2892145c2670ba2)) (q (w 0xbec1cec23b0396 0x99c14586ff02e2 0x8444c4428b8b66 0x71415f82c3050e) (w 0x99c2ee85db144a 0x270c280439f8b66 0x176c2ef830907f6 0x1dd4346876504be)))) (q (q (q (w 0xe7c0ca81fd0ada 0x12441d384270ece 0x173437b88930926 0x5ac3b5873b08ee) (w 0xe7417d813d02ee 0x1de413385790bba 0x1c742d985b10ba2 0xaac143428b8516)) (q (w 0xe7e48287aa873b 0x1e9a1dec2a30209 0x16542cd87b70856 0x6f21e3c79f0e42) (w 0x10ac39643cd8556 0x109c41343d3884a 0x1ca21e9c3d30e6e 0xbea276c801086e))) (q (q (w 0x145e1178513854e 0xd1428085671401 0x158629088b6868b 0x158e184830b07a9) (w 0x159e47682650946 0x13b61e984ed1015 0x239a2c4c8c91119 0x8bc107458b8aa2)) (q (w 0x23d426445938352 0x16ce072864e8b5b 0x263a2e8c88f0b95 0x132219fc417067e) (w 0xd5426444178d5e 0x121c14585e686ab 0x1a341dd87650dfe 0x12c108428b8926)))))))) (q (q (q (q (q (q (q (w 0x1dcc3cb87748cff 0x154c2a685470eca 0x1b6e0d48a248d5b 0x16542cd89d70fd1) (w 0x1ddc21287668e53 0x1e82396c5950b36 0x5a437f873b0776 0x1d9a39bc13d02e2)) (q (w 0x764146879f81c6 0xb6451281cb037e 0x1cb415482fb05b6 0xb6c16c8a248f43) (w 0x7860f0887e9103 0x289233fc67f0429 0xd0a11ec241047a 0x16f415885b907fe))) (q (q (w 0x279c47084c88687 0xa2414380cb0346 0x10842ed84e10b6a 0x21fc2e288f490ff) (w 0xafc143487f90fa 0xb0c156488f8bb6 0x15da464c88f1312 0x13ae1f189e709d6)) (q (w 0x23860e581c50429 0xd96183836510a1 0x1dca428c4fb0561 0xc6c01b48e785d2) (w 0x12bc5248464806f 0x10ac39848ed86a6 0x1a0448a89e70ae2 0xf8c2bd89170dda)))) (q (q (q (w 0x1bfc0b2876a8e63 0x12ec259414d829a 0x12ce2008a0e82cb 0x253a466c54d1199) (w 0x5345104905890e 0x150e2a1868e929b 0xf2347c00f0dd1 0x15444be403d83d6)) (q (w 0x253e2ca89d08dd3 0x29624bec5dd149d 0x179452b498f81ce 0x7862a681e09377) (w 0x17c21adc30f06b5 0x23fc53a41818302 0x21460ca88508be3 0xf720b9c48702e5))) (q (q (w 0x12e41db43dd8972 0xce618b8338876f 0x20e04180050109 0x27e2042c5531375) (w 0x2c37044b9833a 0x5ce2cb81728dc3 0xce223ec22508f9 0x10432543398872)) (q (w 0x2ac06982570306 0x15dc2b8846108be 0x34e25783e313ce 0xe2a268c4d1126d) (w 0x1f42033c067063a 0x28ac1c8431d922e 0x15bc2b684bd03fa 0x26ee44984908c97))))) (q (q (q (q (w 0x28aa4e0c01702fd 0x247a4e1c2a70542 0x11b44c3491f860e 0xc3425f805293a3) (w 0xa9c1508390861b 0x27662bd86a693af 0x27de25e84bf0ad5 0x12e24fcc09d0ad9)) (q (w 0x151c0fe81f3114a 0x6d40d488fa914b 0x247c2814a018a8e 0x247e03487688a07) (w 0x17c2507c8bf1285 0xff2510c595036a 0x1acc2824a49809e 0x29fc3b4450589ae))) (q (q (w 0x213e427840a8d67 0xda527c31b09c6 0x5dc37f4037875e 0x295e1d783b30ed6) (w 0x212a2afc4670abd 0xe8a52cc83f09c6 0xedc2ab8559076a 0x1b0436e886b0b0a)) (q (w 0x298c2e643a389c6 0x29be43586df117e 0x29d6080808f0261 0x11c21b8c37109e1) (w 0x249409844f1917e 0x1bae375891694f7 0x1da244dc46f1135 0x1ec3274a7f93d2)))) (q (q (q (w 0x279c3b44a8980fa 0x154c03e89349517 0x280e2cc8a02926b 0xc4c18d858f0ee1) (w 0x138c2dc8776951b 0x2a2c3b34a8f89c2 0x145450e853e9523 0x340078a048a7f)) (q (w 0x2816114822f0c0e 0x181c006800f0ca1 0x1982303c22f0452 0x20cc004800d001e) (w 0x8a415082ab143b 0x279c4004229838e 0xd4c2324a93901e 0x2a5e2bd880c952b))) (q (q (w 0x6a415682bd0509 0xbdc16482c71456 0x2a662a3823713ee 0xdf44c984110735) (w 0x25542b686c90d7e 0x5dc0408485078a 0x1c2a3823713ee 0x147c35a85ce86fb)) (q (w 0x77c3b981d30ada 0x22cc27a8771055a 0x27dc16382c91456 0xb343bc84770a8e) (w 0x1046165873b046e 0x31c05d83f7020d 0x1e40bc84110786 0x73c15e82c10596)))))) (q (q (q (q (q (w 0x13f427a837d14aa 0xb2451588b309f6 0x77c16189f7058e 0x151c10a867f055a) (w 0x31e54c8237059a 0x15b421b851f0c09 0x2040b8809d0e3a 0x1c1be8a55018e)) (q (w 0x1cec3bc8a99027a 0x77c33f82150596 0x13d427e82ad0586 0xb3445984fb0eee) (w 0x27dc16382c91456 0x10a2063c547046e 0xc5c1a785850b0e 0xe2c1c485cd0b9e))) (q (q (w 0x1a7434f88d3117e 0xf0e23b83b10926 0xe242c3896b0ce9 0x199c23983530bea) (w 0xe9c4b783ed0ed2 0x147c29385290ada 0x1db43ac876313ee 0xce451b87650ee6)) (q (w 0x29540ba871d052e 0x2a2437f87650786 0x1ddc3b880c70d42 0x138427d84f50ee6) (w 0x85445981df00c6 0x1db43ac8763055a 0x1de454c875f027a 0x6ec165873b059a)))) (q (q (q (w 0x27dc16382c91456 0x24ea063c547046e 0xf142f3808109a2 0x84c04e85c5093a) (w 0xf0e11b854703be 0xe9c1e188dd14a9 0x15ac2b782b10a3e 0x1cec06381c50356)) (q (w 0xb1c1658a2b0ef2 0x8dc4fb82c9059a 0x31e54c813d0a8e 0x1d43b288d50dfd) (w 0x31a1e1c0630646 0xb244e140c785ee 0x8dc4fb847505f6 0x2cc09243ed8a8e))) (q (q (w 0x7142e282b08823 0x10a62a382ad058a 0xa5c52a847714d1 0x13d427e877706fa) (w 0xb0c158885111c2 0x2cc05a842903be 0xb343bc85470016 0x8dc16482c7144a)) (q (w 0x1c743af82cb0e76 0x233a268c3ed018e 0xec42b584930a3e 0x29543b281c508ee) (w 0x5d4191867f0dfe 0x4f40748a670d42 0xb1c51282cd0ef2 0xf44165873b0592))))) (q (q (q (q (w 0x8dc2a383ed018e 0x149e49483f481d3 0x1d9c4288777084a 0x5d406f81df14aa) (w 0x2cc05a84d10852 0x31c09e854701d2 0x2894166877907da 0x1cec11b82c9058e)) (q (w 0x149c3b540e98596 0x39406e837d09da 0x193c27d84f509fa 0x19fc45981df0586) (w 0x3a447e81a9055a 0x1de4512873b07a2 0xb2416682c70596 0x8dc1f6813d018e))) (q (q (w 0x1a0454940c78a8e 0x3a62e786050dda 0x21143ff84ab1039 0x1d221f6c83f101a) (w 0x1d143a387510956 0x147c1f680e90e9e 0x241c03c809d0ada 0x13f41be817909da)) (q (w 0xb0c459885109ea 0x10a447e81a903be 0xb3416382cb001e 0x151c11b89f70592) (w 0x39406e813d0016 0x3a605a80b30196 0x13d40ef82c306f9 0x10a427e84fb11c2)))) (q (q (q (w 0x8dc16482cd137e 0x15bc1bec00b0a8e 0x31c1748547046e 0x4ec1a9879887db) (w 0x77c08987cd0957 0x20403582130f86 0xfb41d383c50f7e 0x31c17481770e0a)) (q (w 0x8dc2a383d10196 0x4f405a80b30016 0x44c51643ed81d2 0x1efc0ef87cd0f86) (w 0x5e404e83c90426 0x1f143a0813d0a8e 0x26e2268c3a705d2 0x13843e888bb0af6))) (q (q (w 0x10a40ef82b110a2 0xb2416689bf0fa6 0x8dc1d384d101be 0x4f405a80b30a8e) (w 0x3a43a083ed0f8a 0x1812268c0c705d2 0x26fc3e984fb1176 0x37e3e280df059a)) (q (w 0x1f4c27d832d0c09 0x1c8c196c2cd137e 0x15bc2b6851f01be 0x1d041f687c509a2) (w 0x8dc2a380c705d2 0x37e16580e9027a 0x10f44e182ab1149 0x151c11b89f705f6))))))) (q (q (q (q (q (w 0x6a433f818e81d3 0x27dc16482c71456 0x37c11b854707a2 0x10a21f6c0c701d2) (w 0xb344df82c704a2 0x22d40ee83fd0592 0x8dc1e880df07da 0x31c07482e90a8e)) (q (w 0x15ac27d831c81bf 0x11dc2a385cf0a3e 0xb343e981690e82 0x3a40ba87c5137e) (w 0x94611b80c705d2 0x2f409681130f85 0xe9c2b781cf020e 0x224c24884930842))) (q (q (w 0x94437c86f70c46 0x1d0423b80df0a8e 0x26fc16687d302d2 0x4f40ba87c50546) (w 0x8dc06382e901d2 0x22644bf87c2817b 0x1f3428f85cf0dda 0x1a6a083c2e90fa6)) (q (w 0x41c51487c30226 0x136417487bf0f9a 0xb3416587d30e82 0x85403182ad03be) (w 0xba438282370a8e 0x85403e8077018e 0x26fc2a382370356 0x5e2083c0c705d2)))) (q (q (q (w 0x29520d5c3c9078a 0xcb416082bd06fa 0x6ac2b7856d0a3e 0x151c11b82cb0e82) (w 0x2f439180e9027a 0x77453380c705d2 0x23844df41cf820e 0x3a42a381770102)) (q (w 0x94606382e9020e 0x26fc28f89f911c1 0x9443e28179065a 0x3a409e8547046e) (w 0xba43a080bd0e46 0xb341584251818e 0x75c2a3823704a2 0x73e16581cf03ba))) (q (q (w 0x26fc16481c50561 0xab406382e9059a 0x73e11b8547039e 0x9462b781c5137d) (w 0x31c07482e9013a 0x73c0ef8213055a 0x1b8204ec2370a8e 0x151c10985c50092)) (q (w 0xb060e781df046e 0xb0404081ab04a1 0xab410982cb013a 0x2f408381cf03be) (w 0x3a41748547046e 0x124040409d818e 0x31e4e8889e817b 0x3a616482c71455))))) (q (q (q (w 0x27dc15681078352 0x2742a381ab846e 0x3a40d48284839f 0x73c0eb89c3057a) (w 0x37c2a3823713ee 0xffc4a0409d813a 0xb3427d83cd0b72 0xaac47f825d0d1e)) (q (w 0x2744c482c90b2a 0x73e4f983cc81bf 0xb1c15582cd0b2a 0x8f4175839084a3) (w 0x94211ec2410592 0xa24143802310ea 0x26242ca82ab01be 0xbac32740df813a))) (q (q (w 0x44c4c342418efa 0x1ea439f87ab0f4e 0x1812128c2eb0f6e 0x38c45542c1886e) (w 0xb1c04e823c863b 0x340078240847b 0x25dc146432d8012 0xbac128837d8b36)) (q (w 0xc9438e43ed9312 0x24a41fa84370e5a 0x1de43bb873b0ed6 0x262412081af07da) (w 0x3ed920e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(12,125730867955240634914242567),(13,109412682498185),(27,279805582297415733729370046486),(29,16617053857906804222867419894030376966),(30,342298863333408781),(41,75566645439072129009696972),(51,12322816898391328563207),(52,616568194867789462908745506846),(54,279805581965369832402776670225),(55,1013422079767593006),(56,12322888959833724805134),(63,589326561757607511420547948688),(65,113261375783055),(66,8818512056613516525702),(70,9298240000218438680622),(78,16174817455),(79,13208337187768711700559),(80,5111622834951455229097265597653022),(87,534854176828936409132123234440),(88,116560246309013),(91,74357129233564151586283658),(94,927826745054322822),(99,41873643440738937462622829682213781530),(105,33801083857720534242867136353181743058564153622553),(111,16712081601),(116,8781677105915471716520),(131,71939498851663392659595431),(140,12765709898993713274909),(166,123154966519841),(176,36574175471427282584936465),(178,16577749175),(182,936862535504150670),(185,589329282135885583812335616046),(191,10846928735012546469894),(192,19948973322278186973741062),(193,1378131176279400466),(194,91819019944070),(195,94018043199622),(196,98416089710726),(197,124804368777350),(198,14905419600110310195234),(199,92918531571846),(200,95117554827398),(201,99515601338502),(208,1917155),(211,1342097980676988938),(213,8892402606354472493226),(220,1035923583082487942),(222,1121523865061097655),(231,623997044508945694709155029172),(234,9076811512392046551190),(236,74357498024265559199899678),(240,9224435015571264102539),(242,1053937981860438154),(247,15975366782983527022604),(250,1067475718978773158),(270,123616834470152191827386402),(276,7121276479000144109688),(286,16174817457),(288,95667310641286),(292,247614002861602096447494873094),(296,614085967227437211234680963103),(298,72542670448848202592682128),(301,15975402816179129434132),(303,138554908508340),(306,76171514222283412347748564),(312,1085495067505451184),(325,32155812798935642748426979327539768523928222564382),(337,1515673),(342,1085464278964977830),(344,76171219038350535755694252),(345,864749957629435968),(348,1121502421899804825),(352,37783396461465087638741017),(366,188574029594706),(371,1490991),(375,190773656977500),(385,11252964273515818975266),(386,287219089221686095819193374556610359443480),(390,9224444022774076031182),(394,37783396384898396348194841),(398,968375087236792473),(399,12322888955985366491143),(401,113811266068619),(402,1107986124989735047),(403,12027736550504451858438),(406,1026919682765324456),(407,7896026172012156600345),(412,36573806428446221117038606),(414,977398780709625990),(415,609136927743901839185151672526),(417,343046003067744298214703281591343224586412),(418,70428415436174596618125454),(420,1139547611097038878),(422,3039579),(426,1715928639545819174),(428,12175256455500821782538),(429,76473745677191467822153941),(432,1058470171071864970),(434,71939720343209862184943754),(437,1630361895557636173),(440,2434149150677748454006948261855266),(442,589330189051575192122328989834),(444,1013431976446238880),(446,64986552030359843717070894),(451,9076798001593969721415),(456,810743601982406702),(462,9187586540330844307622),(463,9150593984535890436142),(465,37635061122561101332201712460818194206604780650513),(470,27808651514382943346966542),(475,2535600817311215543840439949131810),(478,972865490711134356),(480,1026944424327389391),(481,29246565683041653602098444601454231582),(483,9113475282316537806894),(486,1121523865061171383),(488,1071953480082710663),(489,1117015863091470423),(491,1080987069898670224),(492,1103514411735719966),(494,2535581007851665260734022372622370),(498,1121530463204991160),(502,41875712459459310218515829173649489952),(506,4612208489316382670877),(508,1425565),(510,8781442908838840983698),(513,37783396483988588098945098),(520,85772310077578),(523,1914087023150120998),(541,14020304680884382695454),(543,138554908549300),(544,1026944424662982860),(547,1121521666105204940),(550,1126035162545266895),(551,1121521666642092236),(553,1117015867454570701),(568,14020088512500718198876),(570,1491104),(574,309519165923762277076787503121),(575,39549279527968023060174328156261015752),(576,76170628670472686065156252),(587,2535581007247682056356713288040480),(588,4612231017760148881464),(591,1126032413497737399),(592,1715922041670615066),(594,4280113056093288677446),(597,2170443156859309796560849382588430),(600,16040878255),(601,2007261),(602,8523422688884007772335),(604,9150670557827942441133),(617,15235342503),(629,3615971714397513334806),(630,1117015867252736089),(632,15385147573955225018460),(636,9187564044325960188108),(640,1080992019110232232),(641,623996741945458426917663637672),(642,614092617278964055144869986470),(644,8458680984928513353349666960007250),(649,869295345208991904),(651,869295345141883040),(659,623996737812770681529892585501),(663,76473782548160517928403114),(665,9224457533572756381866),(669,1080994218401956012),(670,1116992771535577142),(671,623997346519066714172260974762),(673,1085497268072095913),(687,1013431972687224913),(688,4612208498113751154736),(689,1080981022584717456),(690,67404403669590202182320266),(691,343046003067741820520903908487029113602192),(692,128106058031264),(708,6752183951195412414550),(709,1040432130981970062),(710,138555110105268),(711,1044962120432017583),(713,7121267467402373046414),(718,122601989652510),(720,8781582520977380950161),(726,13208922656270360821790),(727,106114550399022),(729,7932924193449306013726),(735,100067639132328),(744,203967796510828),(756,14351864145614343323654),(757,589328980125787104889837568134),(758,14499438098204019736582),(759,127242025229758921382625287),(760,75264709168105197135134887),(761,15089733908562725388294),(762,15089887040847405711394),(763,229256563990620),(764,4612231004015984836637),(765,1661864000386105376),(766,1715986363503575072),(767,3547423),(768,4612172457770786373706),(769,14315123789751604543522),(770,4612172460519363706909),(771,69521647212432485109850214),(772,3350797),(774,279798327856874156190974746638),(775,3514641),(776,3547409),(779,3514649),(780,3547417),(783,3416349),(784,3514653),(785,3547421),(786,37222278332426693668257632392103247886),(788,12654610566797003505678),(790,129204361674894),(791,14647165183078376472610),(792,15385107005820423782420),(793,194072191901788),(794,3186983),(795,1071970522513064075),(796,247603725590029681966163705866),(798,14647165200672710262850),(800,68915892971992665942253714),(801,3350827),(802,14942313105852063088706),(803,4612231007314787958809),(804,1801469541252227090),(805,72846562218808183874715694),(806,11326751267404990971970),(807,80273610948638),(808,1035908187906162790),(809,1080944184179867760),(811,36574286124867380446691360),(812,1666400589724794962),(813,3547457),(814,702641815480746012),(815,2028448957264014187361744988487686),(816,1116972981198831736),(817,1053922586415644778),(818,1022613131293863140787896385623),(819,15052993570294320398402),(820,12064621030353373036610),(821,29319808829438021958082586),(822,12802184519386679918606),(823,135255904051422),(825,3023183),(828,3481935),(829,3514703),(831,1071953480082833547),(832,3383639),(834,29319845736440270485192726),(836,3514711),(838,12987016787981905813536),(839,1026919683100868776),(840,1715924790516842528),(843,3514715),(848,71937727887666722817318942),(850,135255702618319),(851,4612208489316382646289),(852,34156139369264188121284678),(854,72239774645400428595101722),(855,3481959),(857,14361976862),(859,3416427),(861,3481963),(867,8892402596457995182222),(871,29319845722928921511723030),(872,3039591),(873,3449203),(877,6752319075129434103838),(881,1040453574210543817),(884,1040428282691272873),(885,37783396497502685515972696),(887,8892402596458196713614),(888,12618036867212637823055),(893,1860035030454681622),(896,106114550038574),(902,9261351020069498773677),(911,684627416971264024),(916,9113556364152797864000),(918,1112489719784742942),(920,4665330580395223410070180321746966),(923,871568124268244830591187165214),(926,1544778107864006670),(941,13577366650333038239821),(960,788223404620783751),(962,864771402066083904),(964,927821796849270862),(965,963869287847886934),(966,80273610948698),(967,1008886590141939808),(968,157788308144220),(970,14056981996249688064074),(971,37783101309053563839307802),(974,1135006073687965820),(975,824242854582468638),(976,477900169424069408243508256798),(989,74356022203704008348475417),(996,9113623914304152846481),(999,16107618416),(1025,74357129233561402806550558),(1062,104576695564619044209549341),(1063,36573843362474464784089110),(1065,3383655),(1066,9150666047626010296409),(1067,16643981377),(1068,623997649045065968079662792734),(1069,3449209),(1070,3088753),(1071,299616552525258935523852427281),(1072,1562792506373488654),(1073,12987052816778924392473),(1074,3088737),(1075,299615645461932312132019552281),(1076,13577312602188096741393),(1077,13872496542763753201752),(1078,36574175471427834488602680),(1079,36574286196931022469922886),(1080,1914086473058533414),(1081,5030646720749273539747878333382854),(1083,130853629173902),(1084,9076626847213594812551),(1085,8781650092566124806215),(1086,1573046),(1087,41709579264688694395345232786681946142),(1088,106114147655710),(1089,74357719601440902302064815),(1090,10537107520),(1091,3121505),(1092,1715924790516776992),(1093,1126030764230295767),(1094,963850593868234838),(1095,138001058816166),(1096,202868284883052),(1097,3514721),(1098,1121520015226888345),(1099,1085473625417785504),(1100,3383643),(1101,29319808829433623911571482),(1102,3121499),(1103,1134987379708313724),(1104,1126036811812757726),(1105,1040449725382910154),(1107,1076465869292830766),(1108,1508768004824498224),(1109,968375087236792470),(1110,3449175),(1111,3088727),(1112,123706736386201),(1115,4612208498113818263600),(1116,29319808829440770737152026),(1118,2892119),(1119,3416445),(1120,963876435008340014),(1121,7637740267719808303134),(1122,9298028306845622304814),(1123,1126035162746593495),(1124,1130536009970614438),(1125,1071985915743035558),(1126,129758144315567),(1128,1126035162746593487),(1129,3383631),(1131,3416411),(1132,27808651554922487624187926),(1133,105558955417664),(1135,5839151134),(1136,1071984816164249742),(1137,31435871735624143372337174),(1138,1878051077896093722),(1139,15704342583),(1140,1121531563521540185),(1141,126450683011155),(1142,264950301604603215549651271706),(1143,1573038),(1144,13208413754460270542886),(1145,4340945744509329376183600873127950),(1146,128649773473822),(1147,1008892084880662555),(1148,1107986124788383891),(1149,614091106047893552814687125672),(1150,8781519474430888452238),(1151,136905708314808),(1152,1107986675685073043),(1153,3481969),(1154,1040449725315760270),(1155,138553498763357),(1156,1126030764498567341),(1157,1135039063399211180),(1158,1116988373489066030),(1159,3383659),(1160,1108003718115410067),(1161,12322906976431257542670),(1162,3383667),(1163,208915598876764),(1164,9187586568370605449397),(1165,3039601),(1166,31133197558862717653696526),(1167,75264672225071955921477662),(1168,207266331394156),(1169,3122240455364105195389349438561857214248787978),(1170,16616688715103144019930474951534026758),(1171,1693419986251063352),(1172,138555109056542),(1173,3416435),(1174,4464634540575668240434),(1175,3800470677032324710438),(1176,1112455085839638614),(1177,3121521),(1178,8191291231260732743815),(1179,1884387),(1180,9224444022773874122891),(1181,9224444022773874024587),(1182,932341341543014542),(1183,1612416766616289350),(1185,1711436585461702748),(1186,137450900111403),(1187,609136020754357694537386868879),(1188,609136020754357694537386868870),(1189,13577366650333239574576),(1190,123158188392481),(1191,1121530462130938039),(1192,7505100685139524835877697606008896),(1193,34156139369260888915304480),(1194,1126035162947895503),(1195,1107986123713830951),(1196,9150449853405299318936),(1197,9224448526923861672106),(1198,13872496542762007986201),(1199,6789194545579405934697),(1200,74357940890290749482926144),(1201,14832787602),(1202,616568497505117774933978185928),(1203,9187586552975295127721),(1204,1085491219147604166),(1206,106115020226720),(1207,1085492869623087313),(1208,4990042282019698238153872857251974),(1209,74357129229024814341152903),(1210,9113777059233216716945),(1211,7932924206094562181166),(1212,12987016787981636993041),(1213,4612231007314519523357),(1214,138004280434854),(1215,104576031414278396255133725),(1216,1121523315305275561),(1217,13356005721448725102666),(1218,8781650092566124912779),(1220,1491118),(1221,123709353738286),(1222,5111783788617578445619955035177160),(1223,968374537145409671),(1224,8781650092016033906769),(1225,589328980125787105439929417928),(1226,309519165923820841466545766479),(1227,6752314570977768947758),(1228,4868347825002214209357479223574558),(1229,9076798001593969221703),(1230,616567892894588977933727752392),(1231,1121520017039089872),(1232,1080992019110232241),(1233,29319808793404826892607514),(1234,1049465171377447046),(1235,2072750),(1236,13208413754460270772294),(1237,1121531562716233845),(1238,1108011416844623974),(1239,74357719601440902302064809),(1240,37783212016548400826384464),(1241,5111783788617578445619952887431335),(1242,208923651973212),(1243,36573400654127492019470361),(1244,36574286156395326617550880),(1245,1932097572630626336),(1246,240188175867049786649616834577),(1248,10847005300604660940839),(1249,589328374592835523715018383532),(1250,123706736386193),(1251,1612380482799722594),(1252,12987016787981905403921),(1253,1107986675685277831),(1254,34156139337730741036646417),(1255,75566534713564542445150347),(1257,1860036679789371414),(1258,67706967170390784600113296),(1259,7121276478999942758446),(1260,4612231007314519498769),(1261,9076798001593164415059),(1262,1715937986267119704),(1263,1112518312389370022),(1264,227055728476210),(1265,5030646720749273539747878333522118),(1266,34155991763778151360233489),(1267,1540281106246066198),(1268,1540281106246066246),(1269,13577348635934461657136),(1270,1107986675685179443),(1271,869290397138223150),(1272,9076870069634777792678),(1273,76171514222283411609288884),(1274,1670897591410032720),(1275,132507124932784),(1277,197370122616882),(1278,1135012671227568284),(1279,98416425255046),(1280,614091105974070521880817033383),(1281,1040432681274695830),(1282,71939498851661743459262606),(1283,616568496471847847495031685168),(1284,135255299653752),(1285,9076847545038497456278),(1286,32342566145363964701524006),(1287,1878069771674411100),(1288,76171551088753261007356074),(1289,9076870067985174356103),(1290,9076870069634777342087),(1291,76171514222283411273744564),(1292,85837127803393394184757267),(1293,1666395640982986802),(1294,1116991675178483832),(1295,13577312602188029493265),(1296,75264635363083714307678375),(1297,12322934001327489499150),(1298,98967590600734),(1299,8412526040113757700186),(1301,71939498793112749145948328),(1303,1661872248267030542),(1304,309519165923762284772831928334),(1305,4612231017761222754360),(1306,9224444023324234530986),(1308,76171477274686640068427806),(1309,864790096045736000),(1310,7084360468456138932288),(1311,8892118868581959295122),(1312,1139516270921973824),(1313,8486466149785069477952),(1314,37783396497502685784498232),(1315,1071958427885191337),(1316,8781442908837834277003),(1317,15385147569556775780426),(1318,32342344752912628822712334),(1319,299615645461891783585207615510),(1320,833262149740863630),(1321,1080977166776803345),(1322,15033876576),(1323,7121168354119737008158),(1324,9298276032309361516649),(1325,12986944725439192760337),(1326,227056936435762),(1327,623996739620817314784469254190),(1328,37782289566743174758744086),(1329,68725718106141),(1330,106114416181278),(1332,623996738956468816300518653977),(1333,788210208870621214),(1334,1121502421899878560),(1335,309521584107541999746579415069),(1336,1085466478122491934),(1337,7707939645525375429001655454752798),(1338,386607293668238144459582492876292518739985),(1339,170161290326087664951897333753144326504473),(1340,68725987057694),(1341,25942769225118331541927407547180849387806027554822),(1342,13577348635934797389872),(1343,1540279456911376414),(1344,1121523865061089449),(1345,58829174300702),(1346,12765628834750780792858),(1347,3121495),(1348,932341339932188702),(1349,1540279456911048726),(1350,70124449834157238676676638),(1351,74357940746132125396033566),(1352,1540348726210707478),(1354,12765628834200420999194),(1355,1135024761962668118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1779136,get4 s1779136 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1779136 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10dc212879f0e39 0x1cec3b5892907ea 0xfd21ffc7790eee 0x38c2bd8721086e) (w 0x1edc39f87ab0f72 0xa341ff82eb04a2 0x268a214c9071312 0x1ea439f87ab0226)) (q (w 0x2224539443d85d6 0xd2c21e87690ed6 0x147c29883a70a3a 0x6c42b5856f126e) (w 0x17144c48429038a 0x180221ec9070a82 0xd2c3bc876907c6 0x147412887670a3e))) (q (q (w 0x10f40b2859b0a2a 0x15042e289890b1a 0x4f406f81e3120e 0x27dc164832d0596) (w 0x2741638541047a 0x39412883fe887b 0x149a268c9071312 0x1de439d876b0e5a)) (q (w 0x134414488ab04a2 0xcb421e83ed049e 0x37c04e89890592 0x150411e89f7058e) (w 0xbdc1658907027a 0x24dc0294251859a 0x15b42a183c50796 0x2a1c37840538a82)))) (q (q (q (w 0x1d942158473122e 0x1da439d87710e3a 0xbac3b387790eee 0xf3c2f3806f0b36) (w 0x17144c483c5093a 0x19ba1e5c8b10a82 0x27721e7c59b0906 0x11cc49489170856)) (q (w 0x1da439d871d0ece 0x1bc17587790eee 0xf2a037c4e109fa 0x1bc2b7849d093e) (w 0x171406f80530a62 0xcb416688b102de 0xb1c11e89f70592 0x26242a08251079e))) (q (q (w 0xa9c1964053813a 0x27dc02982fb0592 0xb1c04e89890a82 0xbac5124053847a) (w 0xb2415389d700df 0xb1c04e898905f6 0x26dc3d34251847a 0xf2e4898764865b)) (q (w 0x274164806f0721 0x714464406f858e 0xfb60ca85dd0562 0x1e9c2cd848712a9) (w 0x213408c87a507c6 0x15ec2e686ed1132 0x1ee439f847305d6 0xbac3db87b30f52))))) (q (q (q (q (w 0x14440868944887b 0x15cc1a9824708c6 0x1dc42a288f50eca 0x6540e281b10562) (w 0x120c24f449d8ee6 0xf8c47a87670ee2 0xa1c12385750ae6 0x1bb448a89890852)) (q (w 0x1da423989290b9a 0x15c2214c7790e76 0x1dc43b388f507c6 0x127421485990b36) (w 0x1bb444c890f122a 0x1cec23989290b9a 0xfb421e87690ef2 0x1bc15382cd0596))) (q (q (w 0x37c04e898900a6 0x14e128813d047a 0x1be1e388b1073d 0x2763b882eb0f61) (w 0x37e3bc82eb0f71 0x109438e88b10ed5 0x11dc32b423d8856 0xb244eb4251886e)) (q (w 0x12021f6c989073f 0x1ea2214c98b0842 0xb2c214843d94be 0x265c14444818b3e) (w 0x166c1be8977035e 0x127623987a886fb 0x138c50f44998932 0x11342a487a5013a)))) (q (q (q (w 0x17144c4859b079e 0x5ce2a78172893f 0xecc27187a50f62 0x14844a58559074e) (w 0x5ca24fc49f0f66 0x19a20b9c7af0782 0x264015832700b6 0xecc035809b0716)) (q (w 0x138c3d881730f4a 0x1844469885b0b4e 0x127c36686c10d8a 0x262c3d187ad0eba) (w 0xd0401941738f4e 0x28cc27081d109b6 0x15243d981a10a42 0xce0d8888f0bce))) (q (q (w 0x1b7c45f849d0b99 0xcc04e84e30b4e 0xb1c1c8837d000a 0x1e9c0b982190592) (w 0x10ac1e384390862 0x1cfc38184990842 0x1ed4240816f02ee 0x262413480df00a6)) (q (w 0x1b72019c3ed01da 0x33c2d4817393a6 0x120c3d387a90856 0x10f2019c75d0066) (w 0xe440e480af0842 0xbec0fb82c70596 0x167c4c582a31162 0x4fc165873e864f)))))) (q (q (q (q (q (w 0x1d7419387210066 0x65c0e58a168067 0x44c53043278b2a 0x1e9c06583418f52) (w 0x7142108443051a 0x262c12f85b9129e 0x1cfc16382ab0b2a 0xb2416383910596)) (q (w 0x2864032892487db 0x17fc311813b025e 0x1ea423985cd0df2 0x1e8c3d6877b021a) (w 0xd542e5443d8196 0x238a1aac521095e 0x1e9c240c42b0636 0x10f416281e306fa))) (q (q (w 0x10f60dd82890196 0x44c23989490659 0x28442f287a907d2 0x10f412782bd04fe) (w 0x6bc4c5844d0f4a 0xd543d981b1126e 0xcb63da81a309c6 0xc4c3d283c100fd)) (q (w 0x1e9c06788e30902 0x178c2f0859b00de 0xd543d985c5065a 0x68c0d8809d09c6) (w 0x1ebc3ae80df0f6a 0x1edc4c482691316 0x199203fc703027a 0x21ac3d486dd08e6)))) (q (q (q (w 0x11341be806f0f4e 0x1ed424283c1139e 0x1edc134898b0f5e 0x11cc3c8813a865b) (w 0xa3406587a90226 0x1bec1d1437d8b36 0x1e9c21580cf0636 0x1e94035833906fa)) (q (w 0x1eb43bd87b5065a 0x6ec09e87b70f46 0x10ac2188248865b 0x5c1b483b30772) (w 0x131c285855710d6 0x214c487890310b6 0x172c37686f50de6 0x1ecc29084af06aa))) (q (q (w 0x27449b84e3065a 0x1d7406f87b51312 0x136a00bc7b70f5a 0xe2c2ab831309c2) (w 0x1bb437a88d31206 0xecc03582498b96 0x1ecc0d087a50a42 0x1ea2196c5490a9e)) (q (w 0xda624187a7062a 0x5c2cc832d0bce 0x1c8414d807f111e 0x5d439f83910e06) (w 0xbec16582c702ee 0xcc14887b50592 0x37c3ae83ed0f6e 0x3aa00bc0531312))))) (q (q (q (q (w 0x179c26e8483004a 0xa34381824f065a 0x8fc0e5888f050e 0x7dc1638391037e) (w 0x16643ae80530f6a 0x19cc1c5407f9312 0x1fe076807e86fb 0x179c26e84850679)) (q (w 0x223c3818445065a 0x7240e583250216 0xe4406481bf047e 0x24040fb82c70596) (w 0x166403f87211162 0x1d7402987b51312 0x1214253407f9316 0x157423387a5074e))) (q (q (w 0x22fc48185cd143e 0x108443586df0dca 0x262c45882cb015e 0x157c2ae40af89c6) (w 0x1b9445f89030b9a 0xda4214886b0dbe 0x86417c82cb0e7e 0x5c03f809d09c6)) (q (w 0xfb43db80330522 0x1ed44c480df0eba 0xee41ee40c980a6 0x172a085c5590aba) (w 0x22fc42d886b14ee 0x11e408586c30d8a 0x29da085c29b09c6 0x216c2e4886b0862)))) (q (q (q (w 0xcb636186c5117e 0x72405780c90e41 0x1ed404e8219032e 0xcc148801700fe) (w 0x26243ae83ed0f6e 0x1452057c0df00a6 0x14843d287b30a96 0x42c1968559143e)) (q (w 0x5d439f8721053e 0x9540f881f902de 0x1dec49b80af0486 0x138c10c87a30f5a) (w 0xa4400b807f013a 0x1d741f687b70066 0x14c3da898901be 0x116423840af810e))) (q (q (w 0x22fc28580c98ae2 0x1b04361890f122a 0x1ea429084af0ab2 0x42e27185c50f66) (w 0x72611f823b13dd 0x27408580af0e06 0xa4400b821900fe 0x26241f687b70066)) (q (w 0x1d7406f80530f6a 0xce1cf82fa802f 0x243203fc1770392 0xc9c486409d8556) (w 0xce019809d04aa 0x110c3d380cf0681 0x15ec3db894f0842 0x1c840b7873f0af2))))))) (q (q (q (q (q (q (w 0x262c03f803302ea 0x262406f875d002e 0x12c44e1401780a6 0x15ec41b40338976) (w 0x15ec44f407f9066 0x24006800f0cc2 0xa84164809d80fe 0x270a057c2a70556)) (q (w 0x42e15588330452 0x245445f80c91305 0x169c36e86df121e 0x20ac41784e3095e) (w 0x32641888371026 0x3240e4c2f51385 0x2bc14880530d4a 0xb242a9810b090a))) (q (q (w 0x77c28a4229802e 0x72425f80c90487 0x154c08582290bb6 0xb24057829100a6) (w 0x90a0e4c017126e 0x24dc25f80c90b8a 0x8d40408a048453 0x8a44e18009001a)) (q (w 0xa8414880530216 0x2914331410b854e 0x227c33086510ca6 0x8a6004800d001e) (w 0x153411480c91065 0x14c0e4810b0193 0xa9c15582a10522 0x42e16480af002e)))) (q (q (q (w 0x24006800f0315 0x6d4282418b8976 0x5c029810b0b32 0xa9c164818b0556) (w 0xe0c2ab410b8542 0x3220e4c4c71306 0x2bc164810b0aa2 0xa4415082ab054e)) (q (w 0xd52057c01700a6 0x1aec0e440c98346 0x15cc36a89030d5e 0x12bc0648287048e) (w 0x1fd42718521013a 0x20cc41b882b105e 0x15442f0819f1062 0x1a3a064c5530a9a))) (q (q (w 0x3c0c2410b8496 0xb1c114c00d0393 0x42c14482870046 0x8a2064c5e10192) (w 0xa1c0118a2104ce 0x32447f810b0512 0x97a064c5e10592 0x159c2dd833f07f6)) (q (w 0x297437642298886 0xa7e2bd88488487 0xa7c23982ef1099 0x20643fd87531082) (w 0xbbe3ba8849108e 0x20543fb897f0e9d 0x4ea193c4af0ee2 0x1dcc3a888170226))))) (q (q (q (q (w 0xcb41938572865b 0x1bb42ff8899122a 0x1e5a193c5cd0df2 0x1ff43aa881b0226) (w 0xc9c494857b1086 0x1d54239881a864f 0x1aa431d89c0865b 0xecc290864506aa)) (q (w 0x205c19c84e3095e 0x20543f688110fe2 0x11e423d870b0e56 0x15ca1b4c57b08e6) (w 0x12bc1d9852113ea 0x1d1437e875109c6 0xcb42bd83690e9e 0xecc2554327864e))) (q (q (w 0x1ffc422881d0226 0xc9c3bc87570e32 0x74075822905de 0x93c065859300c6) (w 0x5dc0ba82bd048e 0xa1c146813d02de 0x6ec11781a905f6 0x154c06481970332)) (q (w 0x17942f085510a9a 0x2bc134801700a6 0x3260838210802f 0x250c09786230df1) (w 0xaf4064410780b2 0x1f32064c199045e 0x246c2ac422991ce 0xbbe25784e30ae6)))) (q (q (q (w 0xc9e39d82e90e81 0xda63b482e90f85 0xba4494438388e6 0x1d921cfc5c70a7a) (w 0x26321d1c7bf05d2 0xba438243c18802 0x1f3c23a8a570766 0x27a1f6c87d00a6)) (q (w 0x27e3b3877111ea 0x10063b882e90f95 0x2342214c42b149d 0x1ba449b443d8aa6) (w 0xb1c17c84458b7e 0x77c28a84750592 0x8a42a685c50a3e 0x21f402987cf0a42))) (q (q (w 0x5dc52a444d9312 0xe2451183ed87da 0x21f402987cf08ea 0x11d41d783ec88cf) (w 0xfb643e80530f9e 0xb2429f82c70889 0x14c2e289890a9a 0x21f417c85c710fa)) (q (w 0x12bc114444588ea 0x127632186668933 0x13240d384b709ca 0xbfc1f8850d03d6) (w 0x118c230836d007e 0x214c487812f025a 0x1be437686231132 0x4341b484731286)))))) (q (q (q (q (q (w 0x1f3c23a813d05ce 0xfe226887d00a6 0x7ac1f8849d034d 0xbfc097812d08c2) (w 0x11742bb41eb8086 0x12dc272835103d6 0x226442989150992 0x250c37c86ed0c46)) (q (w 0x4f4173836908e6 0x21f402987cf08ea 0x1bb4487850d1306 0xb1412383831286) (w 0x14c3e78499007e 0x68c2228229089a 0xb2c19385530422 0xb1c2df86e90802))) (q (q (w 0xfe4c4887d0592 0x138c54782e90fa1 0x172437688530992 0xda41cf858d08e6) (w 0xfc2ed89b30932 0xc9c0cc86e90802 0xb2416382cb0b7e 0x1f3c23a85c705ee)) (q (w 0x1114226887d00a6 0x26242a982110346 0xbfe1c18326807f 0x14341b6c8f50801) (w 0xd2c0f587671146 0xb9c230846311be 0x1db41148475027a 0xbe401f41eb86d2)))) (q (q (q (w 0x60201fc87d08ea 0x143c2ad801303d2 0x243c4818467070a 0x1bd408b811511a6) (w 0x11cc4a187970dda 0x21f402987cf05ce 0xe8c1a983ed089a 0x4e2228229007e)) (q (w 0xda400982cb064d 0x304492401390fa 0xfe097812d017e 0x45e08f80030c39) (w 0x222a0c0c7630025 0x43c2f941e98aa2 0x1ef4009410f8222 0xcba009c18105d2))) (q (q (w 0x5c41d08723090e 0xeec2a9870500f2 0x12441a583a3074e 0x224c287868d0926) (w 0x250c37686f7121e 0x14c3e78475027a 0x8a40e9844d10fa 0x4464c4801303be)) (q (w 0x4440c0c46d06d1 0xcbe0b782fe8223 0x21f423a811114aa 0x199c06685f2873f) (w 0x15c05f80c30276 0x188c097812d0116 0xee44a186f90bfe 0xcbc23a40bf876a))))) (q (q (q (q (w 0xcbe0898368819b 0x1f3c09e839f017e 0x4c0ef822900a6 0x1dfc3de875f1312) (w 0x1c140b783270f8e 0x29540ba872302ee 0x2fe23a887d0222 0xcbc09780890275)) (q (w 0x1d7c09e87c1019e 0x5dc382816f064e 0x11d443e81750e46 0x7a42578400865f) (w 0x8a44c4832f0906 0xf8c19587c0865f 0xd4c08c84d50746 0x177424c83690f96))) (q (q (w 0x12b4270832f0bb6 0x1434287855b0aae 0x188c44c890f1206 0x1be437686f50bfe) (w 0x113402987cf1286 0x4c0ef822903a6 0x5bc193875f1312 0x11d443e811114aa)) (q (w 0x5bc1938383017e 0x11d443e811114aa 0x1c74068803e817f 0x29540b78175064e) (w 0x11d409e887d0926 0xba43b687590ec6 0x6060c08a548223 0xe0c193832f82de)))) (q (q (q (w 0x224c2ad82230222 0x1bd437b86231206 0x14c3e784750df2 0x44605f844d10fa) (w 0xbfc23a832f10f9 0x21f402987cf1286 0x262400981df0452 0xc9c1c181ea85ff)) (q (w 0xed41d18a5502de 0xe9c52b83bb0772 0x4443118899121e 0x11d417f86f90dda) (w 0x113443e80530f9e 0xba44c4801303be 0x188c0964111817e 0x18144a180f10df2))) (q (q (w 0x2954193871d08ee 0x1bfc0bb816b02e2 0x1f3c23a813d0222 0x8a4226887d00a6) (w 0xba44c4801303be 0xdbc01d4111817e 0x188c44981310926 0x10bc07886f90dee)) (q (w 0x18140688943086a 0x2954193871d08ee 0x4f40bb816b02e2 0x21f402987cf08ea) (w 0x4c0ef8229089a 0x1db43ac87631312 0x44405580bf05d2 0xe9c451836c8077)))))))) (q (q (q (q (q (q (q (w 0xfcc12d416b8ece 0x88c19b86030cce 0x1640b5855b0aae 0x11d409e80f10262) (w 0x1d8c43e80530f9e 0x3c6311876d0eb2 0x4c408080911295 0xee404b410194ea)) (q (w 0x4a406180ef0cce 0x1cc1d180f10202 0x45c305835306a2 0x3442f985e90bda) (w 0x11d409e82e701aa 0x1d8c43e80530f9e 0x9b4137876d0eb2 0x2fc17486ff0156))) (q (q (w 0x1be431186190c22 0xd2c28686f51206 0x1bb4487850f0082 0x11340e9803b05fe) (w 0x262400981df0452 0x1cdc52a403b8222 0x14c3e7847502ea 0x35605f82e910fa)) (q (w 0x187422d803b0239 0x1c740688003022e 0x224c287804101aa 0xbfc37686f7121e) (w 0x74c22681110156 0x262400981df0452 0x2fc17487590ec6 0x110c10f8a068077)))) (q (q (q (w 0xa543bb89310c06 0x1d9c1488293052e 0x14c3e784091246 0x4c0ef8229089a) (w 0x1db43ac87631312 0x1bfc34486170076 0x3b40bc80bf05d2 0x2ae43e8475024e)) (q (w 0xa4c14a80f514f5 0x249410f81ee81a3 0x23c2ad40ef8c06 0x185c07c81310122) (w 0x88c077408f8c42 0x4a406080f3012a 0x117405580d1011e 0xec3b68475027a))) (q (q (w 0x240c37c86210c1e 0x17a437f850d0dea 0x143c1a9807306a2 0x1f3c4a186ed121e) (w 0x11340e9887d00a6 0x262400981df0452 0x1d643b185ed0c16 0x1ce05f82e905ce)) (q (w 0x88c33384ef0ab1 0x1cc096803f0186 0x1db423a813d06a2 0x143c37a89030c42) (w 0x1f3c4a186ed121e 0x11340e9887d00a6 0x262400981df0452 0x1d8c3ac85f30dfe))))) (q (q (q (q (w 0x252a039c0bf05d2 0x16c111835907da 0x1cc08b812f007e 0x11d409e85f30ce2) (w 0x18843b687590ec6 0x243c28786f51206 0x14c3e789430dda 0x8a422681d310fa)) (q (w 0x1bfc4c4801303be 0xda2039c0bf05d2 0x188409e80731432 0x15c097407388ea) (w 0x9ac49140578082 0x191419a83370032 0x24c044818d0aae 0x1bd448188bf0446))) (q (q (w 0x62048c05b0056 0xe6c2fa8313034a 0xe8c3338553090a 0xe9c52b83b90116) (w 0x30c06080911296 0x4bc096810700b6 0xec3b687590ec6 0x1bd448188bf0c2e)) (q (w 0x49c07681790696 0x143c02b80730056 0x1f3c4a186ed121e 0x11340e9887d00a6) (w 0x262400981df0452 0x1bfc23a813d0c42 0x199a00cc0bf05d2 0x1f3c1dc816b0846)))) (q (q (q (w 0x1db43b1887d00a6 0xdc426285ee8117 0x156c2ab8089066e 0x47c1a983a30116) (w 0xa5431785f50c36 0x3ec149829704d6 0x4a402c805b011e 0x8a443e80530f9e)) (q (w 0x185c174876d0eb2 0x4f431080570696 0x166015800108ea 0x102c3b889050ecd) (w 0xcdc272833500c6 0x19141dc8557012e 0x47c1a983510746 0x87c317818d0c36))) (q (q (w 0x1f3c23a813d0446 0x1d643b1887d00a6 0xd2c344860f0eda 0x154c24283a080b7) (w 0xe9c52b80630746 0x30402d894b012a 0x6402c81310186 0x15c03980010056)) (q (w 0x11d409e86ff02f2 0x3b401d80bf05d2 0x240c37986210c1e 0x143c1a5850d0dea) (w 0x1f3c4a186ed121e 0x11340e9887d00a6 0x262400981df0452 0x121c1d04001824e)))))) (q (q (q (q (q (w 0xe8c3b3855300f2 0x124c3468427074e 0x26240bb8a550922 0x14c3e78475027a) (w 0xeec249401990fa 0x4193816f14aa 0x143c1a580190dfe 0x4f44a186ed121e)) (q (w 0x21f402987cf08ea 0x77c11481d3089a 0x2fc17489890026 0x66165887c8003) (w 0x6419383830001 0x1bdc1c189428003 0x1f3c00c83270002 0x77c114887d00a6))) (q (q (w 0x250a000c9890026 0x434f88bf019a 0x262400981df0452 0x60443e80530f9e) (w 0x434f88bf1286 0x8a443e80530f9e 0x64c4801303be 0xc9c34f8477141d)) (q (w 0x5d40b480d514aa 0x2fc17480010e3a 0x1f3c00981df0452 0x21f44c4847500a6) (w 0x8fc11d8a648003 0x66507869e8027 0xc43b380e30211 0xb1c3bb8a25084a)))) (q (q (q (w 0x4c21082b90592 0x4f40ae87610063 0xee1518493091e 0x1d84009c01305f5) (w 0x16609e815d00af 0xa8c00087370061 0x1a841158a248063 0xa3412581a900b7)) (q (w 0x7643b340738512 0x8642ac80e309c2 0x1cc070864f0646 0x154c4a186f51206) (w 0x1cb4480803111de 0xebc3b280590922 0x644e486ff0076 0x6615180010a42))) (q (q (w 0x12448584d302d9 0x146414382c51212 0x17140f1835f0a3a 0xb2408540318a96) (w 0x230c47789810077 0x1ddc018827f126e 0x78c1af84250a3a 0x384071864f0ece)) (q (w 0x10842e2876f0b8e 0xa8c000872d1202 0xd7c28e40318a96 0x6dc26781db0482) (w 0x7144d9810b036a 0x1d9c21281d90eee 0x1dbc2e3866f090e 0x92c2a5872d0b8a))))) (q (q (q (q (w 0xc4144828d0002 0xa8c000872d1202 0x7f40da8a348063 0x6c449b405991de) (w 0x2262e2810b0a7e 0x171c04482c900b1 0x78c00085c50ede 0x1064295830480b3)) (q (w 0x10cc27187671362 0x1ddc4948425085a 0x17942a487711366 0xa8c3b785c700b2) (w 0x92c123872d0842 0x15543b9800104fe 0xec47740898e3a 0x22432781b3064a))) (q (q (w 0xa8c39689010ede 0x1032044c0010e3a 0x1dc436b831b0d12 0x12241f188a10aea) (w 0x17142dd85790ed2 0x10943bb87670eca 0xa3406580e30ece 0x1cb421082470112)) (q (w 0x1d941d782a30002 0x155400c87730062 0x26ca044c76b0e3a 0x12242dd88a104ce) (w 0xc743b384250eee 0x1cb40188089050e 0x1dbc00085c70842 0x1dcc2e285550546)))) (q (q (q (w 0xc63b5871d0032 0x4f40ae80570dfd 0x1bfa02bc3f50d4e 0x4f40ad80898026) (w 0x36a045c15d0ec2 0x45400a85ed0c26 0x1b3c203845f0082 0x1a7444c86810cd6)) (q (w 0x1d8c13483e30922 0xa8c18e87670eb2 0x24a200ac0010e3a 0x543b440418b2a) (w 0x5638e82a30116 0x38414681b71365 0x152402c408f8b2a 0x92c3b785c71366))) (q (q (w 0x2a4202cc0010b2a 0x16414680cb01c6 0x1ddc2ca808f0c9e 0x124434e86330d02) (w 0x54125824f0116 0x155400c87730062 0x1dac3b780010b8e 0x27a00ac71d0546)) (q (w 0x1342708449119a 0x15ac2dd81b50eca 0x24a415683230426 0x151c151824b14e2) (w 0x15e402988ef03ba 0x662e380010082 0x32c018c8df0d9d 0x6418e82890ece))))))) (q (q (q (q (q (q (w 0x1a7428f804110a6 0x171c248860507ea 0x1d840ae82a30002 0xf64191401980a6) (w 0x214c265831b0eca 0x16ec2bc85cd0dda 0x7643b8877709c2 0x1d9c0d181b5084a)) (q (w 0x1d84151831d050e 0x1cb4210805311de 0xc2405840598002 0x5f40848105006a) (w 0xab4350827f0352 0x108402c824b14e2 0x1400581dd0032 0x1dac09382a30002))) (q (q (w 0x6602988ef0a8e 0xd648088790c9d 0x171c396804107e9 0x6401a408f8002) (w 0x1d84477815d011e 0x400a877500a6 0x5638e82a30ed6 0x1ddc45f89b50b75)) (q (w 0x1d9c34684250d3e 0xa3446180e30eca 0x108400580050546 0x1dda048c0010e5a) (w 0x109416780939366 0x1cb43b780e30ece 0x25e169810a812b 0x6a40da80950512)))) (q (q (q (w 0x1dbc2e387750122 0x246000872d0546 0x29c415681a9012d 0x1dbc04880590496) (w 0x84a02cc00103ba 0x252a048c1dd0786 0x1b1a04ac9431266 0x24dc50840ab8a8e)) (q (w 0x2543b985c50a9a 0x1d42c580ab0eea 0x1e843b0894d05e2 0x77402c813d091a) (w 0x1c743b580010b8e 0x1e8202cc0150e76 0x402c88ef02d2 0x5439d871d0ed6))) (q (q (w 0x2c62c5893680b3 0x23342a68a11009a 0x125c28f87730b8a 0x25341dd8225139a) (w 0x1dac00085c70dfe 0x1dd447781dd0ec2 0x25e04b82c4817f 0x84c11582cf1449)) (q (w 0x1d405080970bba 0x774091800b0ede 0x1dcc04887688143 0x6a404b85c50123) (w 0x2fc2a38a71055a 0xb3c3b5876f129a 0x409188ef03ba 0x2fc0b380a0817f))))) (q (q (q (q (w 0x171c02c82cb11de 0x1cec38e82a30002 0x8c43504059802a 0xb141678097049e) (w 0x1dc10b40a18ede 0x284090864f0366 0x854118810a8143 0x3840d98077050a)) (q (w 0xa1416786da817f 0x193c061c24f01ba 0x1dbc05081d7017e 0x28601a85e10bb6) (w 0x32436b894d1375 0xa14123810b0ae6 0x30c32780e10366 0x1dbc0ef81d711ea))) (q (q (w 0x1dc43b5872d0bc2 0xa8c05080350b32 0x1dd442f8760817f 0x8441258a710c82) (w 0x193c07081b3050a 0x1dc439685e10ede 0xd42ca87770b32 0x93c09082c48187)) (q (w 0x28437f80bf0186 0x171c01a85db0082 0x1c74151876b0002 0xfe402c80150e76) (w 0x146200ac0150e76 0x8fc085405992b6 0xc6420540a18476 0x160c34e83dd0d02)))) (q (q (q (w 0x15c248860507be 0x1d9c3b884270d9e 0x32c07383ff09ee 0x6bc017828d03a2) (w 0xb24047810b0376 0x1d8c3b785c70142 0x402987750eb2 0x543b5873b02ae)) (q (w 0x17344d58776805f 0x1384050c08f122e 0x1a7c48188bf0aba 0x272410d83bb0d46) (w 0x1cec0ab802f0dfe 0x1d7400a876b07f2 0xbe47780530eea 0xaac153888114d1))) (q (q (w 0x42e3802f0522 0xbe47780150ed6 0x2415381af050d 0x55c16382c9011e) (w 0x193c3b780010e76 0x1dac327802f07f2 0x282017c8ef002a 0x1bfc4e4869f117e)) (q (w 0xbe451280130396 0x55c16382c905ea 0x543b583f90e76 0x28647780530eea) (w 0xa9c00a80ed13a9 0x23bc16482c7144a 0x55c32340bf8002 0x146c1ae84468187)))))) (q (q (q (q (q (w 0x13dc146893701d6 0x142dd85b9038a 0x17409840cd8b8a 0x199c31180c10c12) (w 0x10d421786f907ba 0x3342bc80570b9a 0x14b43b980c30eee 0x1dbc28f85210a56)) (q (w 0x1dd43b687590ec6 0x6ec047803900a6 0xb241638a25054e 0x3b447781570002) (w 0x1dc42a585ac80af 0x1d94270828b0402 0xf342dd8a071302 0x224c3b387770d1a))) (q (q (w 0x1084213843710a6 0x173c30286ed0dee 0xa9c05f808700ae 0xb1c164808f144a) (w 0x14c3ba875d0002 0x55c050802f11de 0xb2c00a876b0e76 0x109c018402f91de)) (q (w 0x32c07280318ece 0x23c51282a70512 0x1cec0ab82c70592 0x4017824f0596) (w 0xbe47780150ed6 0xa1c0d880c30125 0x28940ab82a7011e 0xb2c16382c90e76)))) (q (q (q (w 0x23bc029876f0b8e 0x543b58001049e 0x10dc348847080af 0x1ddc278869e80bb) (w 0x55c165873a811f 0x17f4051409391de 0x11c16580bf1286 0x7940df81c30096)) (q (w 0xa1c16382c9144a 0x23bc02987750002 0x1dac00a802f0126 0x1743bb40478ee6) (w 0x1dcc15e80470b2a 0x23bc02987750002 0x1dac00a802f0126 0x1244432886a808f))) (q (q (w 0x1cb402087710eee 0x42e385990b2a 0x6bc08582888097 0x39c018405d8046) (w 0x193c02e828d0196 0x402381e303b6 0x15c049804b0ede 0x14c3ba8015005e)) (q (w 0x1dca018c76b11de 0x10dc0ed8491011e 0xaac1538777144a 0xbc04980310542) (w 0x447780530eea 0x193a00ac0150ed6 0x134327402f8366 0x24dc501858b003a))))) (q (q (q (q (w 0x17140fe88cd0a2a 0x69a018c54d03be 0x2a0c28540478c7e 0x874333404b921e) (w 0x1d6c2ab85590756 0x42c152828680af 0x68202ec76f144a 0xc4c1a584df119a)) (q (w 0x7e4031838b0712 0x15440eb8211042e 0xecc52b8088811f 0x22602982ab0eea) (w 0x92c12784f700b5 0x15442c882870b72 0x75c108405b836a 0x16c157805d0456))) (q (q (w 0x15442c883b30dfe 0xa94538405b836a 0x1dd4279856f07ca 0x224477855100b6) (w 0x19cc047405b874e 0x8642ca805b143e 0x1544108822b0dfe 0x84202dc1d7036a)) (q (w 0x75c2a9808983ee 0x7141648a64811f 0x13ac3b440938b72 0x14c53888ee8143) (w 0x16c04787648147 0x2fe16488ee80b7 0xe2c1d98a6b0dfd 0x27c18d86b10cf6)))) (q (q (q (w 0x93c13a8a0b0ece 0x30e031877109c2 0x2cc066c0490c9d 0x34614782c5003a) (w 0x17742a685bb0186 0x7dc108820f0bca 0x16c3b28501068e 0x138405f81d7011e)) (q (w 0x16e2ca81950eea 0x57c3bc85fb1295 0x1bfc16a83b3044a 0x276c2bb40c380ea) (w 0x1b044298915013e 0x1bfc1d982250aba 0x30c327802100ee 0x344123824f04ea))) (q (q (w 0xa4415188f50e3a 0xb242dc87730ec2 0x83c2f285dd0a9a 0x1d940eb87710422) (w 0x1dd40fb8595011e 0x171428a402180b6 0x243c37685ca811f 0x148447a80c38a1a)) (q (w 0x93c14340d58ee6 0x135c50981cd031e 0x10406a40db8b32 0x10ac42740ef8ef2) (w 0x3943bb80cb0ece 0x193c189805d11f2 0x284c26f80db09c2 0xa8c38e829109ae))))))))) (q (q (q (q (q (q (q (w 0x75c1318a2481b7 0x15ac3ba40f191de 0x14342d5851f09c6 0x1a1c34086bb0dba) (w 0x10ac54580f38eee 0x23e407280cb0ece 0x1c74148877303a6 0x36c3b888f50546)) (q (w 0x75c0ee82150342 0x1ddc47781df10fa 0x1da207ac0f1039a 0x263a07cc7650de2) (w 0x23bc0ee864f057a 0xb4449440fb90fa 0x4063bb82910b52 0x15c40c1857d0c99))) (q (q (w 0x121c1d241058aee 0xc4c1a58a830eca 0x214c48784cd0a22 0x82c51281010dba) (w 0x3ec07a81a30352 0x77c3b981d703a6 0x41e43e859b11de 0x166c08388830ee1)) (q (w 0x23bc0ef81a110fa 0x41c0e680f0820f 0x75c0d48a25054a 0x21f40da877111ea) (w 0x412083c8ef03be 0x1da435583511256 0xc4c1ed84cd141a 0x1dac241841d0832)))) (q (q (q (w 0x41c2108439086e 0x94c15288f50eee 0x193c5128771014e 0x6cc0d481b504f2) (w 0xb843b687630346 0x7740eb81d30ec2 0x1c7447781df0ee6 0x41643e859b0546)) (q (w 0x4142cd80f501f5 0xabc02e40fb90fa 0x166c08280fb020f 0x3ee47781d710fa) (w 0x73454480f301f1 0x1ddc07880f50856 0x36c3b888f5020e 0x75c0e9887d042a))) (q (q (w 0x1c74148877303ba 0x23bc0ef81a10546 0x1dd206dc0fb0ece 0x1434271851f1402) (w 0x1b74429890f0992 0x23d43bb842b0202 0x6d45128771054a 0x1dbc06d81a30352)) (q (w 0x1dcc0eb81d310fa 0xa8c38e88ef03be 0x21a206dc0fb0ece 0x1f241cd86ff074e) (w 0xc4c37287651206 0x138c43685ab013e 0xd2c28f856b0eea 0x214c48785110a1a))))) (q (q (q (q (w 0x23d43b985e10bc6 0x125207ac77113be 0x1f244b4876b029a 0x1d9c1898a8d0eca) (w 0x17842b783a70b36 0x3e62cd876714fe 0x14dc07c838f06c5 0x138c3ba856b0ade)) (q (w 0x1b742d485ab0082 0x23d407980f50d3a 0x277c33f82150ee6 0x7340e3876111de) (w 0x9ec2f08291054e 0x1d9c21585990ee2 0x1ddc151871d0b36 0xa840f98a2481e7))) (q (q (w 0x3c60e980f301e2 0x3ce43e82f708e9 0x3d61538a4711dd 0x3d451282c90575) (w 0x3cc2ca80f104c6 0x1daa078c2a30bc2 0x10ac21b8767079e 0x16742f340f98e3a)) (q (w 0x3ee38e842b086e 0x40615082c91449 0x834083892901a9 0x171c07881d303ae) (w 0x1dc42a387750a9a 0x41608088ef0aa2 0x12543b384410ed5 0x252c1c282f1151a)))) (q (q (q (w 0x199c1b383a9069e 0x139c2db85f50842 0x1b0402b84e109ca 0x1af4487867b1126) (w 0x23d42c085830a1a 0x1d643b1876f0af2 0x148447787610eda 0xa442e38a390ee6)) (q (w 0x12bc061405781e2 0x15443b880570187 0x1dcc29085530eca 0x23bc2a387750a9a) (w 0x344107405783ce 0x304086812a81a3 0x91c31c803d058a 0x8841128043069e))) (q (q (w 0x2454179850b0ae6 0x55432d8623121e 0x172c39d86f90dda 0xa443b6875905a6) (w 0x148417182a30e3a 0x17743b088f503ce 0x15343b985470eea 0x154c3b285510ee2)) (q (w 0x113a01ec05711de 0x1814333876b06ce 0x139427384210bea 0x9cc02d80210b6e) (w 0x1db43ac87630ede 0x14843b888ef01e2 0x1c740aa81e70eea 0x1e5a010c7610546)))))) (q (q (q (q (q (w 0x4343b4804388e6 0xb4c39d8021058a 0xf42bc85810b06 0x4141318a39144a) (w 0x1dd43b987710eca 0x151c2a685510aa6 0x40447782910bba 0x1e5421d40218b8e)) (q (w 0x23d43b4847306a6 0xf628382d30e76 0x1e437f847d0ed1 0x23bc3b0803d0eca) (w 0x28d201ec2d30e76 0x8440da81fd0b8a 0xf2a02bc1d703ee 0x224c249876b078a))) (q (q (w 0x132423986b10cf6 0x13841d388f50ed2 0xf43ba856b0c96 0x6d43b880570ee6) (w 0x84403181550346 0x7dc0fe88770e76 0x98c51281d705a6 0x23bc151871d0522)) (q (w 0x84080876105c6 0xf621589e68043 0x98c02bc2d51449 0x842010c0210ef2) (w 0x71c0e080f101b6 0x36e01082a711de 0x128a080c4290ecd 0xd4c4a3899908ae)))) (q (q (q (w 0xc2c1bd876907d2 0x147c29d85d7060e 0x1dc427187650ee6 0x21b2082c7750eee) (w 0x251a083c42b0636 0x1764083876712c6 0x23d44968579020a 0x83c123824f04ea)) (q (w 0x1c741488a3901a2 0x7040ca80f10546 0x15342ee85e5038e 0x1dc427185530eca) (w 0x1dd415787770aa2 0xa9c47780db0a8e 0x263c2d940d18042 0xaf414780cb0202))) (q (q (w 0x1dc43b280d103ba 0x151c2a885530eea 0xabc477877701b6 0xa4401081c1054e) (w 0x3cc07882a30e3a 0x416687788043 0x7414640d190fa 0x103c19e401f803e)) (q (w 0x2a2400e85e709ba 0x162c2a884f71302 0xa1c14680b50b86 0xb5451289a70352) (w 0x84068859505a2 0x1da403483d681b7 0x134022807506fe 0x83c2a9801d0c9e))))) (q (q (q (q (w 0x174c2ea83110422 0x16ec1ad84ff0396 0x2d41a4876f037a 0x269c0d48287051a) (w 0x165416882d5144a 0x11606d802101a2 0x27c4bc84430ed5 0x1b0436588531126)) (q (w 0x1bfc1128159143e 0x743b2864f00ea 0x84410785530a9a 0xb343b084e10396) (w 0xd243ba82d70e76 0x6a4143828d016a 0xb4416a8a25134e 0x36c01080d10b2a))) (q (q (w 0x1d9a078c0450842 0x25e4546876b0886 0x1b5c33c88930716 0xecc0ac85730daa) (w 0x1d446686ff11ea 0x10840688063009a 0x110c22880ea81e7 0x224c4bc876b0203)) (q (w 0x1bfc2b981590dae 0x83c316823111ea 0xb343b0864f01e6 0xd243ba82d70e76) (w 0xa1c123828d016a 0xb5451289a70352 0x108406d877105a2 0x16e42e98579008a)))) (q (q (q (w 0x3442ca802101e2 0x1d9c47a80a081e3 0x32c00f80e70c5a 0x3441438247051a) (w 0x3c43b240a18042 0x11421080a11186 0xa1c05a80db0ee2 0x269c51281a9051a)) (q (w 0x165401082d105aa 0x29e400a404581a2 0x92c12f40a18ed6 0xb14024887681b7) (w 0x99c022843e81e3 0x8406885950b72 0x4160d9821681e7 0x6dc2f8805311dd))) (q (q (w 0x23d2084c5950366 0x1b427587650a96 0x27142f386ff0ed2 0x1d9c21084550936) (w 0x23bc02987750eba 0x1dac23b801480db 0xb2c39d806d0896 0x72c3b88a6d111e)) (q (w 0x14c02d8a2509ee 0x39c065834711de 0x92c123828d01c2 0x16542d88109050e) (w 0x2682036c0d10042 0x1b42c5820f0146 0x7c08482870496 0x1de406885950042))))))) (q (q (q (q (q (q (w 0x3cc1a385b1008a 0x42653882ac80db 0xecc2ab804b0d81 0x1dcc47a86ff0a42) (w 0x844107854d00ea 0x13843b885010396 0x2892025c775068e 0x42402d804b09ee)) (q (w 0x1143bc88c30eca 0x1b432780f30b62 0x842ca82870496 0x404050404b81a2) (w 0x1654010828d0096 0x1b4022877901a2 0x8404988ee8097 0x12c2d880d10b2a))) (q (q (w 0x14e42b6405b81e6 0x24e227844b12de 0x24c3b5814d14b5 0x1d9426486b11126) (w 0x29c4018832311ea 0x1cc125810b0dfe 0x1654010876f0512 0x1d842a3842101a2)) (q (w 0x29343b4407380a6 0x1d9437f82d30e76 0xc8c350877300c6 0x289453880310426) (w 0x24e2a380d10042 0x1cec2e284770121 0x1d416782c5029a 0x2463b5821307fa)))) (q (q (q (w 0x103c264866f11e9 0x6434e80eb10a6 0xb3c39d84770922 0x24c0488239029a) (w 0x1143bc85950ed6 0x14c3b085470842 0x6d43b8807304fe 0x16c2d880211442)) (q (w 0x1b432781a3038a 0x12c06880f309c2 0x6d43b880730202 0x68c0e2805b1442) (w 0x16c4036864f0096 0x34401080f309c2 0x13cc48f864a8033 0x6f42a381ff14e2))) (q (q (w 0x6406885950b76 0x99c2dd404b8042 0x34401080190b2a 0x1b64fd84c880b7) (w 0x24a025c05b0095 0x193c025876b04ce 0x8400c85950b76 0x7c082404b81a2)) (q (w 0x842a3804b00b7 0x172025c0d10b2a 0x7c0d9820f03ee 0x17606885950042) (w 0x1404133830904bd 0x842a881bd0b76 0x1ce02280d10b2a 0x28c2048c1f70cfd))))) (q (q (q (q (w 0x19fc3b286ff0432 0x6d40318a8900ea 0x1da418485010b16 0x1dd4022877904be) (w 0x12c039805d0c9e 0xc43b9819b0032 0x16542de80d10042 0x16ec06880210032)) (q (w 0x34401080190b2a 0x165401085ba8097 0x12c512826701a2 0x259c108404b8032) (w 0x6a401085950032 0x27a02ec04b01a2 0x15cc19f86d50d5e 0x15e412f88f507f6))) (q (q (w 0x16ec3b8876509c2 0x15442a9854d037a 0xa1c123805d0bca 0x8402581970352) (w 0x6402280d10b2a 0x5403484a28097 0xf344a7876908e6 0x30a02ec0d111de)) (q (w 0x1dcc29083550406 0x1cec02e85e50a7e 0x24dc44782cb0966 0x6544c081c50ee2) (w 0x1d7402287790042 0x253c2bc80530eea 0x12c47783cd09c2 0x2fa00cc01901a2)))) (q (q (q (w 0x12c4778a650096 0x6c451240198032 0x14c16482c71366 0x3442ca80210ede) (w 0x16ec43f85b88097 0x23bc0da87710ed2 0x840688595050e 0x1b54270841680bb)) (q (w 0x99c21f8571037a 0x1dc447a805d0af2 0x171402588ef036a 0x2cc3b382c511be) (w 0xa1c14481a301ca 0x16540228019049e 0xf200cc0d10042 0x1d9c47a88df05ba))) (q (q (w 0x32c07289290ee2 0xa243b4871d036a 0x17142e18901050e 0x93c3bb80210bb6) (w 0x128448b404581a2 0xb4402b405d88e6 0xf8c02e80578ef2 0x1cec3b487670352)) (q (w 0x2cc09088ab050a 0x8402282c5021a 0x34412780190eee 0x11cc3988766808b) (w 0x1da40d880cb01ca 0x223c48082890ee6 0x93c01085db0b8a 0xf8c02e406981a2)))))) (q (q (q (q (q (w 0x22ac3b4876700bb 0x1a4162810d0166 0x1de416482c7144a 0x23bc165873b134e) (w 0x344010824f008a 0x23ba022c0190eee 0x3441658123005e 0x1de402e8768805f)) (q (w 0x1d9c08680190eee 0xbc39d80d10b36 0x1b6a034c045058a 0x1a44d382d105aa) (w 0x7405e406981a2 0x85c51282311512 0x269c16882d507fa 0x740664073808a))) (q (q (w 0x1dcc10183548127 0x1dd429f84e301de 0x23bc3ae80530592 0x1de40208093042e) (w 0x1dc4034828500e6 0x842f0859902ca 0x11400c877701a2 0x147c2ac4069858a)) (q (w 0x1bd43b989030a36 0x24a448b8355126e 0x1ddc3b884e30ef2 0x271437f821b0032) (w 0x2840df81b105f6 0x1de43ba8a2508e6 0x269c02982c9058e 0x1cec0d188ef0eba)))) (q (q (q (w 0x193c3b48051005e 0x1a414382890046 0xb14022802101a2 0xa740aa82f280e7) (w 0x1be418e865b0e3a 0x1d8402e89170ece 0xff45128219058e 0x1ddc23986ad01e2)) (q (w 0xbc39d810d0032 0xa24011864f0ed2 0x1cc0d482c5008a 0x840688069050e) (w 0xa1c03981a900ae 0xbe068802100d2 0x1bfa02bc54d0a39 0x864112820f00ea))) (q (q (w 0x1ce2a6893a80d3 0xecc51740938c5a 0x18c03a86ff143e 0xa642928638813f) (w 0x243c17985110a16 0x287c36686c10cb6 0x83c11886ff02b2 0x1ddc3b68759013e)) (q (w 0xe40dd81ff0032 0x11400288c30eca 0x2a0c06881a900d2 0x1d94049877311ea) (w 0x1cec02280051186 0x3440d482cd0ec2 0x1ddc3b884e3126e 0x23d4083409f8032))))) (q (q (q (w 0x18b43b3829d0eca 0x7c073871d127a 0x1dc404f864f006a 0x1d8402280190eee) (w 0x6a4010828d059a 0x147c454409f81a2 0xc4c1d988cd0716 0x163c37f804d0342)) (q (w 0x8c43b2864f1106 0x2a2400e82190396 0x162c2a886e900c6 0x114010828d013e) (w 0xdf204fc0d10352 0x1bfc50f831b0766 0x86411884e30eca 0x1dc43b380631512))) (q (w 0x16642cd82170422 0x4243ba809f0bc2 0xb5c16a810b0352 0x11400c87770ede) (w 0x27e01780d10496 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491069),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(9,869295893890867230),(10,1008901982431969310),(11,9298235497168567197742),(12,16711499806),(13,109412682498185),(15,1107986675684991111),(16,1515550),(23,137450900242462),(24,71031181128433539816243230),(25,68613661539609205741576364),(26,74355727132373768704442398),(27,279805582297415733729370046486),(29,1026926830194942120),(30,12618117932005862875158),(31,3166841946425577551089311086220187494791651334),(32,1135042908065275934),(33,37783101309053013277777946),(34,11409711134),(35,1783450744159297546),(37,1135044008248401950),(41,1974465),(43,9224430507025579237546),(44,1126029664986939562),(45,74357719385241728486555783),(46,4612231004015917506586),(51,12322816898391328563207),(52,433330399222161812901163573278),(54,4280113056093288415270),(55,614092918550899998101013446702),(56,12322888959833724805134),(57,9224430507023767036043),(63,138555109974133),(65,113261375783055),(66,8818512056613516525702),(68,1071952930192834726),(69,828715659964956701),(70,9298240000218438680622),(71,1071986469458690218),(72,1071952930192801931),(73,9224430507023767224459),(74,4612194984015327526960),(75,75566276265464136547410074),(78,9298276004824792498293),(79,1139548156423651358),(80,123156980277278),(81,132503232192542),(85,1085463728873414798),(87,9298172429181061095470),(88,1022417732472488078),(91,74357129233564151586283658),(97,4612208495364972273706),(99,41873643440738937462622829682213781530),(100,8781519474431156936873),(104,1490974),(105,33801083857720534242867136353181743058564153622553),(106,70726772655953920202719262),(109,1135041810500346035),(111,16912859260),(116,8781677105915471716520),(119,623996439603093309257895198750),(120,75566645177830361716310155),(122,1071958428422062249),(124,71939757061027382197690398),(125,75566940595938870837321758),(130,8781474434036232470663),(132,8892141387679607865374),(133,1026921332368310440),(135,123615100178952994481725446),(140,12765709898993713274909),(176,36574175471427282584936465),(178,16577749175),(185,1697907093204033558),(191,10846928735012546469894),(194,91819019944070),(195,94018043199622),(196,98416089710726),(197,124806650757288),(198,14905419600110310195234),(199,92918531571846),(200,95117554827398),(201,99515601338502),(208,1917155),(213,8892402606354472493226),(220,1035923583082487942),(222,1121523865061097655),(228,68915413320611904489603206),(231,623997044508945694709155029172),(234,9076811512392046551190),(240,9224435015571264102539),(242,1053937981860438154),(244,1126026915335561391),(250,1067475718978773158),(286,6420192083717357494302),(289,209464750391346),(292,334876235092817341795322989753470030569486),(296,309521584107469916310260129817),(298,72542670448848202592682128),(301,15975402816179129434132),(306,76171514222283412347748564),(312,1085495067505451184),(335,1135039055613829232),(337,1515673),(342,1085464278964977830),(344,76171219038350535755694252),(345,864749957629435968),(352,37783396461465087638741017),(375,299616552525281459020553928752),(385,11252964273515818975266),(390,9224444022774076031182),(394,37783396384898396348194841),(398,968375087236792473),(399,12322888955985366491143),(401,113811266068619),(406,1116978477884440669),(412,36573806428446221117038606),(414,977398780709625990),(416,430840915850194088257915166742),(417,343046003067744298214703281591343224586412),(418,70428415436174596618125454),(422,3039579),(426,37783212016547851070660646),(432,1058470171071864970),(434,71939720343209862184943754),(437,1630361895557636173),(442,589330189051575192122328989834),(444,1013431976446238880),(446,1661872248266997774),(451,9076798001593969721415),(456,810743601982406702),(462,9187586540330844307622),(465,13825917006),(470,27808651514382943346966542),(475,2535600817311215543840439949131810),(478,972865490711134356),(480,41875732796356714152737085205759328456),(483,9113475282316537806894),(486,1121523865061171383),(488,1071953480082710663),(489,1117015863091470423),(494,2535581007851665260734022372622370),(506,4612208489316382670877),(511,623996741465613355083718983710),(513,37783396483988588098945098),(520,85772310077578),(542,1126035161874030767),(543,138554908549300),(547,1121521666105204940),(553,1117015867454570701),(575,39549279527968023060174328156261015752),(576,299612925378793142669138927638),(594,4280113056093288677446),(597,2170443156859309796560849382588430),(600,16040878255),(602,8523422688884007772335),(604,9150670557827942441133),(629,3615971714397513334806),(630,1117015867252736089),(636,9187564044325960188108),(640,1080992019110232232),(641,623996741945458426917663637672),(642,614092617278964055144869986470),(644,8458680984928513353349666960007250),(649,869295345208991904),(651,869295345141883040),(663,76473782548160517928403114),(665,9224457533572756381866),(671,623997346519066714172260974762),(688,4612208498113751154736),(689,1080981022584717456),(690,67404403669590202182320266),(692,128106058031264),(708,6752183951195412414550),(709,1040432130981970062),(710,138555110105268),(711,1044962120432017583),(720,8781582520977380950161),(727,106114550399022),(744,203967796510828),(757,589328980125787104889837568134),(760,75264709168105197135134887),(761,15089733908562725388294),(762,15089887040847405711394),(763,229256563990620),(764,4612231004015984836637),(767,3547423),(769,14315123789751604543522),(770,4612172460519363706909),(771,69521647212432485109850214),(774,279798327856874156190974746638),(776,3547409),(780,3547417),(783,3416349),(786,37222278332426693668257632392103247886),(788,12654610566797003505678),(790,129204361674894),(792,15385107005820423782420),(794,3186983),(795,1071970522513064075),(798,14647165200672710262850),(800,68915892971992665942253714),(802,14942313105852063088706),(804,1801469541252227090),(807,80273610948638),(808,1035908187906162790),(809,1080944184179867760),(812,1666400589724794962),(814,702641815480746012),(815,2028448957264014187361744988487686),(816,1116972981198831736),(817,1053922586415644778),(819,15052993570294320398402),(822,12802184519386679918606),(823,135255904051422),(828,3481935),(831,1071953480082833547),(832,3383639),(834,29319845736440270485192726),(836,3514711),(839,1026919683100868776),(840,1715924790516842528),(843,3514715),(850,135255702618319),(851,4612208489316382646289),(855,3481959),(857,14361976862),(859,3416427),(861,3481963),(871,29319845722928921511723030),(872,3039591),(873,3449203),(881,1040453574210543817),(885,37783396497502685515972696),(887,8892402596458196713614),(896,106114550038574),(902,9261351020069498773677),(911,684627416971264024),(916,9113556364152797864000),(926,1544778107864006670),(960,788223404620783751),(962,864771402066083904),(964,927821796849270862),(965,963869287847886934),(966,80273610948698),(967,1008886590141939808),(974,1135006073687965820),(989,74356022203704008348475417),(1025,74357129233561402806550558),(1062,104576695564619044209549341),(1065,3383655),(1066,9150666047626010296409),(1067,16643981377),(1068,623997649045065968079662792734),(1069,3449209),(1070,3088753),(1072,1562792506373488654),(1073,12987052816778924392473),(1075,299615645461932312132019552281),(1077,13872496542763753201752),(1078,36574175471427834488602680),(1079,36574286196931022469922886),(1080,1914086473058533414),(1081,5030646720749273539747878333382854),(1083,130853629173902),(1084,9076626847213594812551),(1085,8781650092566124806215),(1086,1573046),(1089,74357719601440902302064815),(1090,10537107520),(1091,3121505),(1094,963850593868234838),(1095,138001058816166),(1096,202868284883052),(1097,3514721),(1098,1121520015226888345),(1099,1085473625417785504),(1100,3383643),(1101,29319808829433623911571482),(1102,3121499),(1103,1134987379708313724),(1107,1076465869292830766),(1109,968375087236792470),(1110,3449175),(1111,3088727),(1112,123706736386201),(1115,4612208498113818263600),(1116,29319808829440770737152026),(1118,2892119),(1119,3416445),(1120,963876435008340014),(1122,9298028306845622304814),(1123,1126035162746593495),(1125,1071985915743035558),(1126,129758144315567),(1129,3383631),(1131,3416411),(1132,27808651554922487624187926),(1133,105558955417664),(1135,5839151134),(1136,1071984816164249742),(1138,1878051077896093722),(1140,1121531563521540185),(1141,126450683011155),(1142,264950301604603215549651271706),(1143,1573038),(1144,13208413754460270542886),(1145,4340945744509329376183600873127950),(1146,128649773473822),(1147,1008892084880662555),(1148,1107986124788383891),(1149,614091106047893552814687125672),(1150,8781519474430888452238),(1151,136905708314808),(1152,1107986675685073043),(1153,3481969),(1155,138553498763357),(1159,3383659),(1160,1108003718115410067),(1162,3383667),(1163,208915598876764),(1164,9187586568370605449397),(1166,31133197558862717653696526),(1168,207266331394156),(1171,1693419986251063352),(1172,138555109056542),(1173,3416435),(1175,3800470677032324710438),(1178,8191291231260732743815),(1179,1884387),(1180,9224444022773874122891),(1181,9224444022773874024587),(1182,932341341543014542),(1183,1612416766616289350),(1185,1711436585461702748),(1188,609136020754357694537386868870),(1190,123158188392481),(1191,1121530462130938039),(1192,7505100685139524835877697606008896),(1193,34156139369260888915304480),(1195,1107986123713830951),(1196,9150449853405299318936),(1198,13872496542762007986201),(1199,6789194545579405934697),(1200,74357940890290749482926144),(1202,616568497505117774933978185928),(1203,9187586552975295127721),(1206,106115020226720),(1208,4990042282019698238153872857251974),(1209,74357129229024814341152903),(1210,9113777059233216716945),(1212,12987016787981636993041),(1213,4612231007314519523357),(1214,138004280434854),(1215,104576031414278396255133725),(1216,1121523315305275561),(1217,13356005721448725102666),(1218,8781650092566124912779),(1221,123709353738286),(1222,5111783788617578445619955035177160),(1223,968374537145409671),(1224,8781650092016033906769),(1225,589328980125787105439929417928),(1226,309519165923820841466545766479),(1229,9076798001593969221703),(1230,616567892894588977933727752392),(1231,1121520017039089872),(1234,1049465171377447046),(1235,2072750),(1236,13208413754460270772294),(1238,1108011416844623974),(1239,74357719601440902302064809),(1240,37783212016548400826384464),(1241,5111783788617578445619952887431335),(1244,36574286156395326617550880),(1246,240188175867049786649616834577),(1250,123706736386193),(1251,1612380482799722594),(1252,12987016787981905403921),(1253,1107986675685277831),(1259,7121276478999942758446),(1260,4612231007314519498769),(1264,227055728476210),(1265,5030646720749273539747878333522118),(1266,34155991763778151360233489),(1267,1540281106246066198),(1268,1540281106246066246),(1269,13577348635934461657136),(1270,1107986675685179443),(1271,869290397138223150),(1272,9076870069634777792678),(1273,76171514222283411609288884),(1275,132507124932784),(1278,1135012671227568284),(1279,98416425255046),(1280,614091105974070521880817033383),(1281,1040432681274695830),(1282,71939498851661743459262606),(1284,135255299653752),(1285,9076847545038497456278),(1286,32342566145363964701524006),(1288,76171551088753261007356074),(1290,9076870069634777342087),(1293,1666395640982986802),(1294,1116991675178483832),(1295,13577312602188029493265),(1296,75264635363083714307678375),(1298,98967590600734),(1299,8412526040113757700186),(1301,71939498793112749145948328),(1304,309519165923762284772831928334),(1305,4612231017761222754360),(1309,864790096045736000),(1310,7084360468456138932288),(1311,8892118868581959295122),(1312,1139516270921973824),(1313,8486466149785069477952),(1315,1071958427885191337),(1316,8781442908837834277003),(1317,15385147569556775780426),(1318,32342344752912628822712334),(1319,299615645461891783585207615510),(1320,833262149740863630),(1321,1080977166776803345),(1323,7121168354119737008158),(1324,9298276032309361516649),(1329,68725718106141),(1334,1121502421899878560),(1335,309521584107541999746579415069),(1342,13577348635934797389872),(1344,1121523865061089449),(1346,12765628834750780792858),(1348,932341339932188702),(1349,1540279456911048726),(1351,74357940746132125396033566),(1354,12765628834200420999194),(1355,1135024761962668118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1779136 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa3417d813d07fd 0x190410885e1002e 0x64010876f05be 0x7fc068824b008a) (w 0x148402c8772802f 0x1bfc1d988b70a3e 0x1d94034804d00ea 0x1dca02cc0451512)) (q (w 0x284411283b30ac2 0x1e042f081650dfe 0x1d8402c864f003e 0x840ca80170596) (w 0x6404f89290ef2 0xbc12581090eea 0x114544876501a2 0x178400f864e802f))) (q (q (w 0x7dc3b0821100b2 0x1dbc00b810b0592 0x24a43bc80450042 0x4243ba8019013e) (w 0x5e068802f0496 0x1dcc02cc52105dd 0x83c31687710432 0x4243ba80170b16)) (q (w 0x1de412582470eee 0x344017809f1252 0x12e43ba40178032 0x1b5435784c909c6) (w 0xc40fe88f50ae6 0x6a40da810b0ee2 0x27c49480170346 0x643bb80210ede)))) (q (q (q (w 0x3440178247008a 0x11cc2fb86c2802f 0x1d943b4821b143e 0x271429f854b0dfe) (w 0x138c1aa82fb0ee6 0x6c43b889370142 0x34401081a3037e 0x24a43bc875d0eee)) (q (w 0x23bc02987750032 0xc4c18d88028063 0xe9c52b84a880d3 0x1a447882050716) (w 0x15d42d283db0842 0x234c429891510b6 0x1dd427186ed0de6 0x298c48b406980a6))) (q (q (w 0x643bb8069013f 0x1a63b288ef0eba 0x1a43b5808b07fd 0x17942f0854b051a) (w 0x843b889370a7e 0x1de4477805301a2 0x1a639d80191252 0x15cc48a86ed013d)) (q (w 0x1a42a48a11095a 0x1de447780530eee 0x1a639d80191252 0x3ec05088b105f5) (w 0x135c27081cb0b4a 0x166447780190eee 0x252045c02101a2 0x298c10c86ff0766))))) (q (q (q (q (w 0x1dd401082fb0026 0x86c45b401380a6 0x4c4e28a570dfe 0x14c3ba85210eba) (w 0x241c00a401391de 0x22c2a787650026 0x216c2b988f50ee2 0x172c37686f3122a)) (q (w 0x1a43b981a10a42 0x1dd439d810b0062 0xb2c16487791252 0x5c47789a700a6) (w 0x3443b7802f048e 0x138c1aa40138032 0x28940d88771002b 0x14c16482c70eea))) (q (q (w 0x5e2bd81a301a2 0x15c200ac57b0029 0x1c74495831d0d66 0x2164264829d0d56) (w 0x3442ed82870346 0x170c3bc857b0042 0xbe2e288f50eee 0x14a431e80470a21)) (q (w 0x245c2e5836b08b2 0xf842bd86b7117e 0x16a44cd84cc8063 0xa7401886df0d56) (w 0x237c3b3831d0e3a 0x177c3b6876307b6 0xa1c0d187690ee6 0x15ec01080d10bb6)))) (q (q (q (w 0x23d417185c30ef2 0xb3c05140318b8a 0x11cc28f873b1402 0x245437689170b96) (w 0xbc27480310ae2 0x1dc447a80150eea 0x5c3b088ef036a 0x8c2bd864f0072)) (q (w 0x1dcc3bc87690346 0x170c15f82870512 0x1dbc00985db0b8a 0x643bb80d10042) (w 0x5c3bb4013808a 0x78c3b987790096 0x269c14480230c9e 0xa1c009820d11de))) (q (q (w 0x6601080d10bc2 0x16343bb8a8f0901 0x1d9c2a587650096 0x240407281e50e3a) (w 0x6c43b880190016 0x14c1638775144a 0x32c0f988ef134e 0xa1c14481a3041a)) (q (w 0x178400980d10042 0x1d9200cc013057a 0x144418d834b074a 0x74c340890f0816) (w 0x1cea017c0190026 0x16a40aa892905ae 0xbc32a86dd05e6 0x1c7447a829d0856)))))) (q (q (q (q (q (w 0x3843b887770432 0x32c1e8801d004a 0x1d9c2f185990b2a 0x6cc4c78287050a) (w 0x1d8400c80d10042 0xaf447781df0ee6 0xc4c01740318026 0x1dd4179886d0caa)) (q (w 0xb4439d80a302aa 0x23bc0ef877305ae 0xa7410c85e30026 0x16543bb842b0ec2) (w 0xf43b4402f81a2 0x11e36e80458d02 0xbc020c0410b52 0x85438e829d0856))) (q (q (w 0x64065828301ba 0x774018864f0ec2 0x4c47781df11ea 0xbe06885950eee) (w 0x2804034c5030561 0x289416880ef0eea 0x74c3b781a9040e 0x4c0ef81d70032)) (q (w 0x22e06885950986 0x16543bb842b0081 0xa44af404181a2 0x185436e80ff0b56) (w 0x1cec5128155008a 0x10ac02082d705a2 0xbc38e8209053a 0x22c14280cb01ba)))) (q (q (q (w 0x34401085950eee 0x193c15e81d70ec2 0x4c47781dd0062 0x1ac43448a8a8053) (w 0x16ec27084210992 0x1da2017c0210b72 0x1ddc14e842b0bf2 0xb3c3bc873b005e)) (q (w 0x32c51282d104ce 0xa2438e81a30352 0x840148035050e 0x7740eb876101a2) (w 0x23bc0ef88f5057a 0x39445540298026 0xd60da8286805f 0x1d9c01487710b32))) (q (q (w 0xaf4018864f005e 0x23bc0ee80d10042 0xb3402540298026 0x8f453740318052) (w 0x193c017876705f6 0x6fc0d881af0ee2 0x1de44948a250352 0xb2c16682c70e76)) (q (w 0x84018877703e6 0x14c3ba801301a2 0xf7c1ee40318052 0x102c20485cb0632) (w 0x1b7436f8681117e 0x3e4020886b0536 0x1d643b180dd0e3a 0xa402987750032))))) (q (q (q (q (w 0x1ddc2cc87710196 0x24a43bc859b0ece 0x21aa020c0d10b2a 0x38438e80f9008e) (w 0x28940dd80410c9e 0xb34163892901de 0x1dd400c801303a6 0xb2414280cb00a6)) (q (w 0x1ddc2cc87710052 0xa1c2cd87670b2a 0xaf406880210062 0x6c408540198026) (w 0xc62cc8289051a 0x35414385990ee1 0xb343bc8929002e 0x1dd40e980d10042))) (q (q (w 0x78c3b9802900a6 0xaf42cf80130032 0x12c14340178026 0x1ddc2ca82bd059a) (w 0x3440098029002e 0x5d417d40138042 0x17442b94017856a 0x34007871e8033)) (q (w 0x8639780090e5e 0x3c00680090cc5 0x240c34029905e 0x243c44041801e) (w 0x1163fa800f001a 0x14ba023c24d050d 0xd4c407404b8b82 0x1504025408b8fe6)))) (q (q (q (w 0x2564fb8a2a8097 0x1e3a04fc34d0aed 0x286006800f0012 0x282051c00d0021) (w 0x2432840a1903e 0x2f6415800d001e 0x4a01ac5e30069 0xbac00940bf85ca)) (q (w 0x6a40648286819b 0xb241668045015e 0xe8c2f285e3058e 0x3343d280bf0fae) (w 0x3260cd8958808b 0x172a06ac1b503e9 0x3c2077c5210af6 0x11b424940f183ba))) (q (q (w 0x3e613182ba81e7 0x55c1fa40fb948e 0x41e0ab86048203 0x179a084c4510b75) (w 0xeec07941118a8e 0x45631a860281e7 0x173208bc3af10cd 0xf142b7411d88da)) (q (w 0x7c40fc8518823f 0x15bc29c84f8824f 0xf444ff41298ada 0x6d450182870cfe) (w 0x17c413089b28257 0x4be33f8564825b 0x26ba098c0dd1119 0xa1a0a6c599039a))))))) (q (q (q (q (q (q (w 0x131a0acc25d04c6 0x134093415b862e 0x57e1a1856a824f 0x42a0b3c57b0ead) (w 0x6cc097416983ae 0x5b62f1887882d7 0x240068185051d 0x5f62f1810b001e)) (q (w 0x15ec1f18243122d 0xc042064181848e 0x1ec49e418385fa 0x69629a85188337) (w 0x6920d3c24b05bd 0x1f410b41a583b6 0x1c241d78714835f 0xba43e941b794a6))) (q (q (w 0x32068c00101a2 0x281451541c184ce 0x13dc26e41c391fa 0x75c115821283a3) (w 0x8c40d4821483b3 0x7962f189ca83b7 0x492020c00d0081 0x1462092c00f001a)) (q (w 0x17942ef81e306be 0x7ae0c2828683cf 0x20620f7c009001a 0xb120f8c7530226) (w 0xb120f9c68f0082 0x7d62ef8041024a 0x7d2100c2d10019 0x3c05141f58d1e)))) (q (q (q (w 0x1a3c0f740a38012 0x6240f541ef8bc6 0x1fe429087fa83d7 0x24007865c8407) (w 0x3c3294205801a 0x199a10dc00d0012 0x24ba10ec46b08d2 0x1d0a110c31b095e)) (q (w 0xd5c2324225828a 0x22742e4411b8236 0x8ee09187848453 0x2320f7c00f03dd) (w 0x334046423d80a6 0x177c18681f48483 0x612121c18b0bca 0xa2414381e501ba))) (q (q (w 0x72c0e7424d8bc6 0x269c066823c839f 0x1c9212ec8ef047b 0x1c720a5c1510296) (w 0x289a0b1c15102c6 0x20c410d425f801e 0x1c9c21b87fc8437 0x97e409825e84c3)) (q (w 0x1f8a051c70f0145 0x22e43a1426b89c6 0x1ce421b884a84db 0x212c23b875484df) (w 0xa9c0cb81ce8517 0xa4e018812c839f 0x124c13083af10a9 0x225a130c48b0922))))) (q (q (q (q (w 0x80c2e74295854e 0x2a5c2e642038ffe 0x1a3a14bc80d1016 0x21ec20542999412) (w 0x16642a4866e853b 0x107c01389488563 0x1b8c43942b5851a 0x130c19589ad13c6)) (q (w 0x3400481c88573 0x94209833c8393 0x210414f8a1a85bb 0xb860b8871685bf) (w 0x16640d881cb09ad 0x8163a6820485c7 0x20142bd84250d4d 0xb9e41f874f0e22))) (q (q (w 0x19ba175c521020d 0x34c3f842f18a82 0xc6c3fc87270f0e 0x1b3c205818311d6) (w 0x116242804481a7 0x181a0c1c5950739 0x154444142f39056 0x24e2e2809285fb)) (q (w 0x6920e0c4c10381 0x154c0d741a58b8a 0x5ae2f2816a835f 0x4ba095c5510255) (w 0x27dc47d412f8bca 0x2be06680ae85ff 0x28420abc15704a1 0x67409442518b8a)))) (q (q (q (w 0xad62cd82b48253 0x4b2180c8ff1365 0x27dc0af412d91fe 0xae624382b882bf) (w 0xbf201fc153007d 0x166409541538b32 0x73e2ca81ce8257 0x227a15cc5970571)) (q (w 0x1974008866113b2 0x211c16f883a8023 0xbf60c482c485bf 0x2472182c23f0a25) (w 0x22e3f9880f0116 0xc1e46b892b0a11 0x2872184c90314f9 0x287216cc2d905b6))) (q (q (w 0x60a16dc2c9058e 0x24006800f030a 0x167c16381cf0532 0x7dc155859511fe) (w 0x9426d87b0839f 0x93c12380eb05de 0x1484143828d1162 0x2343db87b30af6)) (q (w 0x23140df81cb0f6a 0xa9c0cb8219045e 0xb9c41e430b8342 0x22fc101829700e2) (w 0x124c34e869f11a6 0x6044074071836e 0x1c441388291002 0x7c0758171120e)))))) (q (q (q (q (q (w 0xaf42a9820f00c6 0xa342f3824f0596 0x2340d4888f050e 0xa9c066830b027a) (w 0x6064f6801880e3 0x15ec29084af0346 0x1ecc3dc87b1002a 0x3aa101c7b50f6e)) (q (w 0xaf405a820f003e 0x80c0d48287051a 0x3341858071002e 0xf43d44071854e) (w 0x172c37680b58d02 0x22c42bd85210e42 0x1edc3d987b90f4e 0x32c2a887b5011a))) (q (q (w 0x6c4447828d0bce 0x1c615380cd00e2 0x1bc53e885d10d5 0x1ecc3d8857b0a42) (w 0x8bc46287b50f6e 0xa5a037c1970432 0x226448a88bf01a6 0x98434e869f0d02)) (q (w 0x208c045882081a7 0x1e448380d31002 0x18c09e817909da 0x1094008408b8196) (w 0x5c43c7888d0cc2 0xa141e8808b01ba 0x19fc10882bd0596 0x178404681a911fa)))) (q (q (q (w 0x334038859900de 0x21aa008c2a704d2 0xf1c2bd85211242 0x1edc3d987b90f62) (w 0x44c314408b8f6a 0x15ec40e89e701a7 0x148440e416782ce 0x243c25789e70a1a)) (q (w 0x59c2d286dd0d02 0x17440c416789c6 0x5c642481f10ea6 0x205414bc11300b9) (w 0x205a173c83f0e9e 0xc2e4228751052e 0x1c6c39c82970e55 0xb9c18581670856))) (q (q (w 0x1484061416782e2 0x20344048807100a 0x59c00940c3952e 0xcb44a140c38186) (w 0x12bc286890f0dda 0x211c421883d0a42 0xa1406580c31096 0x84403181d3057a)) (q (w 0x5bc04581a911fa 0x16640378011002e 0x33413480710bc2 0x1b72008c2a7027a) (w 0x10ac067886b016a 0xac439087b10eba 0x1edc3d3857b1162 0x8bc46287b5011a))))) (q (q (q (q (w 0x1be0088197019a 0x1c60d4854d1195 0xa5c3d4408b811a 0x2d63ae87b90e7e) (w 0x5bc03887b70f4e 0x1bc00880cd0116 0x1be12781888023 0x20dc41880591055)) (q (w 0x20bc123810b00fe 0x55c10240598216 0x22e04e879d0042 0x16640da85510a09) (w 0xe00186488187 0x2743ce842507e9 0xb2405082050f16 0x59e09e82cb058e))) (q (q (w 0x18144e482e107a5 0x1d542e786f71126 0x212c413813d0516 0x211c421852105b2) (w 0x59e0b3880b1096 0x171416481df0a7d 0x24dc0b381718a9a 0x154444785e682cf)) (q (w 0x2340b38599036a 0x59e17b8011019a 0x1bcc42d886b0179 0x84290842b0b96) (w 0x1e2c04e879d0436 0x2f616382c90052 0x5c41c8426985b6 0x24dc13482c70592)))) (q (q (q (w 0x9a409585ae84d3 0xbdc17c816702ea 0x4602980cd0022 0x282034c06905fd) (w 0x15a4282408b8116 0x15442f381a112fa 0x59e2cc82b1036a 0x8bc06184bb0969)) (q (w 0x33405a87b684d3 0x14844488a7c816b 0x24dc17981710052 0xb1c117821b0432) (w 0x2740b3829783ee 0x231405a822f05b6 0x3340fb82c71182 0x2f205ac2cb0022))) (q (q (w 0xcc50e816702e2 0xb2415482a713ae 0x33405a896d05f6 0x25b404a40338022) (w 0xa544f782370a8e 0x33400880330592 0x20a407788228023 0x2bc1014033904a)) (q (w 0x442cd80cd011a 0x169c07b85a4812b 0x1b14308885b0136 0x2d61d98a1f0d9a) (w 0x15ec23c84310dd5 0x191423d89b0817b 0x4ea07bc18d07ba 0xc7c455810f0196)))))))) (q (q (q (q (q (q (q (w 0x17fc12d88d3048e 0x14ac37386dd0cce 0xa6c0608a330b4e 0x87c11180bd01ee) (w 0xecc0358339016a 0x5bc0bb873f0e06 0x1e8c3bd87ad027a 0x2d2087c57b09c6)) (q (w 0xc1409f870300d6 0x86416585af0e7e 0x2343ae810f05f6 0x1ee42bd87b509c6) (w 0x1c843d887a5015e 0x1a94066808d0f6e 0x43e008859b012a 0xb2c16185a102f1))) (q (q (w 0x166c2a985e705f2 0x5c629082c082cf 0x198c44f871f0ca6 0x83c3c080750cba) (w 0x93c02c82bd0352 0x840b88204831b 0x6a4014879d0436 0x1bd20b8c18d050e)) (q (w 0x208c01985210612 0x5c441288211052 0x148421b81068067 0x1974331871f020f) (w 0x6a43c0820f00ea 0x84083820482e3 0xaf40b841078052 0x41c0d48287049e)))) (q (q (q (w 0x89c2bf8302820f 0xebc0dd81ed1372 0x29643ff879d12a6 0x41c3cd883504de) (w 0xb2c16381ff05da 0x21540804087810e 0x212414f87350ea6 0x602043c2cb010e)) (q (w 0x15ec25785210352 0x208441488230142 0xb1c0198087104a 0x221c13040338596) (w 0x211c421828b1286 0x5e401988271096 0x166c0b382f90596 0x4f408782c90022))) (q (q (w 0x198c00a86508067 0x223c4c7802f0346 0x166c21e8323057e 0x1fdc1d98710810f) (w 0x1bd4481855b14fa 0x2d2080c52101de 0x1fe4389857b09c6 0x18c08088390e66)) (q (w 0x16415e81a9041e 0x54415800c80b3 0x68c0d4802903d6 0x166c4c7802f050e) (w 0x15ec2578018816b 0x213440a40198a42 0x226400c87f70e9e 0x1b7a077c0ef0dda))))) (q (q (q (q (w 0xa6c06085a70c62 0xecc10f822301ee 0x15ec2718339017a 0x1ccc3fc87510e26) (w 0x1e4c3f7882d1072 0x4c107806301de 0x42c00a882a817b 0x2f40d181a90052)) (q (w 0x2d412382bd00b2 0x44c2554059810e 0x1ac05ac81d010f 0x10f406587ff0766) (w 0x1e740d4888f051a 0x16442287570e32 0x4ea02cc0130b36 0x1ac36c85ff03e2))) (q (q (w 0x91c06587fb05be 0x223c143828d087a 0x16438a821b0352 0x206a02cc0130b36) (w 0x1ff41d9806b010e 0x223c146843d0196 0x210c38b87550352 0xb1c02c884705b6)) (q (w 0xcc0bb816f05f2 0x4c008859b027a 0xa5a019c10f0592 0x8bc46282db013a) (w 0xb2401982fb058e 0x22a019c10f03fe 0xa8414882c90596 0xa9c16d80af054e)))) (q (q (q (w 0x153433740338066 0x166c087803300b3 0x12bc03640338022 0x274085882b09c6) (w 0x6a450e80290436 0x92c12380950592 0x166c071828d0346 0x4401982a9063a)) (q (w 0x9c0ea824080db 0x38c14681bf0372 0x902013c59b0552 0x16401382fb02ea) (w 0x166c01982a900da 0xf5425440278022 0x1b61a580548067 0x922045c54f0571))) (q (q (w 0xecc2bd85210362 0x1d74381806b0b5e 0x1ecc04687a502ee 0x684045859b019a) (w 0x37c00880270562 0x334057808c812b 0x25406687b4817b 0xa9c171812a812b)) (q (w 0x68404a80c30aa2 0xca04ac0270562 0x136c194841306f2 0x6640d881cb0062) (w 0xbec0fb859b04aa 0xbec04685af047e 0xac40d0808b019a 0x2f404a8011004e)))))) (q (q (q (q (q (w 0x9a416182108063 0xc40da81e90aa2 0x4aa018c0270022 0x682019c2a7045e) (w 0x3343db408b8562 0x22c28240318062 0x442cd8033036a 0x14c01380310aa2)) (q (w 0xf2013c2cd0023 0xa9c515403181a6 0x15dc4ab84cc8067 0x106420e83db0626) (w 0x93c017408b8b36 0x2560a78978805f 0x19fa020c1d70081 0x9c47740bd8352))) (q (q (w 0x52c0b187608183 0x1fac4bd874281a7 0x1a0403c829c81df 0xe9c1dd86dd0e0e) (w 0x1f5c45389b910d6 0x33c01b84e30af6 0x1c943f187e70fd6 0x4c0ff82e50fb2)) (q (w 0x30424584ed004e 0x1f5a07bc02701a6 0x254c4dc88a71322 0xd2c18980d30203) (w 0x15ec20184af10de 0x1f9421b84e30a42 0x1c943f187e70fd6 0x7fc02c801305ca)))) (q (q (q (w 0x3dc2cd80270182 0xd2c189810081ef 0x100c257852110de 0x1fac3f284e30af6) (w 0x7fc05f81018fc6 0x2fc3f3410780b2 0x942083c107021f 0x4c172810103be)) (q (w 0x178447781ff126e 0x9c477810f020e 0x100c02f806c8203 0x1d0c0ee812300ea) (w 0x1f8c3f587850fca 0x4c4a682e5028a 0xa8c245890100b2 0x1b64f387da80bf))) (q (q (w 0x1b74340859b0fb2 0x1fac271857b0b4a 0x4c17281330fc6 0x23bc087810100be) (w 0x129202fc0f7004e 0x15ec257831307b6 0x38c20e841909c6 0x1f643f187eb0fca)) (q (w 0x16602c801305ca 0x43c02c80bf0e51 0x17c210842511de 0x162202cc0f7004e) (w 0x1a4408e405f81c6 0x56c33340f788da 0x9642be85f510a6 0x26e429185250d3a))))) (q (q (q (q (w 0xebc4a9849510ce 0x66c3f287d7095e 0x9fc08580930376 0x1f542e182c505aa) (w 0x138c3c187df0fc2 0x271c10b410183ba 0xd4c34e88a710a6 0x11bc3f28863095e)) (q (w 0x1d0c3ed80571136 0x434091804900a2 0x7fc2e181dd0202 0x1e4383410189c6) (w 0xa440e38161042a 0x229c3eb81a9050e 0x1f641628037147a 0x27fc07280b305a2))) (q (q (w 0x170c06581010f0a 0x45c3eb410183fe 0x41e0d4819b0f76 0x41c08bc2d50401) (w 0x3e2083c7e103ba 0x93c47c82890352 0x1c9408081070f0a 0x1a12080c02701a6)) (q (w 0x1d0c3ed810788de 0x1f6406980cb05ae 0x66c08b411d8b36 0x33c01b81338fae) (w 0x1f8c3f081dd0026 0x1e43eb414b8fb2 0x219c10a8707075e 0xa1414881c702c2)))) (q (q (q (w 0xb4451e415b8352 0x1f6a0b1c5c3058a 0x58c086812104da 0x1e14127815b02cf) (w 0x166c3ec811d0296 0x1c9406981010bc2 0x4ca080c0270fc6 0x1f643c2803703ba)) (q (w 0x1f8406580e301ba 0x6a408b40378fc6 0x1c1a099c7e1023b 0x85c10c807513ca) (w 0x4cc14685e10cfe 0x6a40b3413383ba 0x93c01782850fb2 0xa8c01b81330f0a))) (q (q (w 0x9c3f184e30202 0x240408e8188806f 0x38c1518289051a 0x10dc39487d90e4a) (w 0x4a080c7e1084a 0x1d0c0808037028a 0xde49b802705ae 0x1f6439282a30639)) (q (w 0xda080c425086e 0x43c02c80c1017e 0x48411d4037804e 0x1663b081450e86) (w 0x1d8208ec0e30261 0x17841464131844a 0x52e2cd84188267 0x476059811d0e3d))))))) (q (q (q (q (q (q (w 0x1c7a0adc5530749 0x93c162405f80be 0x3b415d416783be 0x17c0f5818f0326) (w 0x1cea076c4050b36 0x4c6098815d02a2 0x1e140a8c1510c9d 0x1f6c54a87d682bb)) (q (w 0x4840a8416f8fca 0x1fa202cc13100b2 0xde01b802710ae 0x12c1628533034d) (w 0x22e2025c5c503c6 0x1f643a184250226 0x5c6013815185ca 0x12442f983190439))) (q (q (w 0x279c06c80d713d2 0x1e0c3f187d9084a 0x224c34487d50fbe 0x1fac36b865881af) (w 0xb5c06b83e3095e 0xb943f187d90fca 0x84a06bc039004e 0x12fc00688ef0466)) (q (w 0x145449d8533059e 0x35c2a085c503c6 0x4c01b802702e2 0xb943ed40d7926e) (w 0x4c01380d701b3 0x1861df806081af 0xe8402a80ab045a 0xd4c3eb807b0646)))) (q (q (q (w 0x5c60ee85470696 0x1b4c04580e30e49 0x1a4c21084370d5e 0x5c4231889b0d2a) (w 0x1f94257846f0226 0x12c17287e30e86 0xdc01380c1126e 0x21c2025c0d70026)) (q (w 0xa3436a83130346 0xa8c0718573083a 0x10dc0808725048e 0x1fac2bd80f70842) (w 0x1f8c3f282d7095e 0x2aa045c59b05ca 0x9c04540ab80ea 0xbc402580d70026))) (q (q (w 0x12e06b859b006e 0x22e009802701b1 0xc1c34f404b8096 0x4041f1857b0922) (w 0x11b43ec87e50fd6 0x2fc3c287eb049e 0x54400940d7804e 0x12c06b802705ae)) (q (w 0x3661318a3a81af 0x6a415180c905ca 0x39447c802f0026 0x9c06b859b01da) (w 0xbf206bc0c10096 0x3de2e2816703be 0x22c02580c101ae 0x22e4b889488097))))) (q (q (q (q (w 0x84205ec2330179 0x151c11980d78352 0x60652187d682e3 0x2fc00981510fb5) (w 0x4c17280ee82a3 0x12c013812301df 0x1e34063888c831b 0x31c0908150818f)) (q (w 0x48407740c7821a 0x9c0c680c701da 0xb9439240ed8096 0x166c20c801301c6) (w 0x12c013812302a2 0x3be07684370842 0x3bc063811d0295 0x1094210804b004e))) (q (q (w 0x402063c0ed086e 0x2f451f810b017e 0xfa402f830f009e 0x10dc06380b907d6) (w 0x12c01380ed084a 0x13e01b80c10a8e 0x544477859b0221 0x31e2e1812300bf)) (q (w 0x9c06380bf0f09 0x31e027804b006e 0x48401385c300bd 0x13c0258037018e) (w 0x14402485ea8097 0x4c40918058809f 0x25340ee80aa80b3 0xc4202fc48b004e)))) (q (q (q (w 0x24044ba845307ee 0xa8c1de87e1005e 0x93c05d80dd017e 0x374245894d027a) (w 0x4c4069815d018a 0xdc02580c100be 0x12c0138059004e 0x85c0e38040806f)) (q (w 0x1c4b94041842a 0x17e1e089648097 0x1d0c392813f0ec1 0x3060a4871a8177) (w 0x31629082291509 0x31e15b896714d9 0x260a060c1430181 0x50c3b540ed86a6))) (q (q (w 0x3be09887dd0e96 0x30438e81550e75 0xec44de40bb8176 0x1a5435d80ec8183) (w 0x15440d681d081db 0x446169800c8203 0x197a060c14f0181 0x3940c3411d86a2)) (q (w 0x4c62cd828f131e 0x5f408582630511 0x6a4523828c827f 0x3209fc5e5027e) (w 0x19fa0a1c1c11232 0x50c0d48a810396 0xb3c08841438bca 0x62400e82168293)))))) (q (q (q (q (q (w 0x4120a5c24f04fe 0x17940484105803a 0x264c1bb847e8123 0x7ca0a7c3c50ada) (w 0x1c40d04125824a 0x32408581c7029a 0x6d42a88a03051e 0x83c1578168829b)) (q (w 0x39c0d9898f051a 0x4a61c9812882a3 0x1bba0aaca0b0a01 0x2c075415d8a8e) (w 0x2c5244169800a 0x4e4430816e82fb 0x5ba0c6c381026a 0x19e446b838d026e))) (q (q (w 0x63420686870d06 0xd4c3b0818d8702 0x1b20c7c31b0a0e 0x138c2d586dd0d02) (w 0x1c9406782910fce 0x472036c7610546 0x249c016802b0152 0x3fc07e85110236)) (q (w 0x186435d88d70dba 0x1a2c34386830d02 0x33c1f189e709d6 0x1c1c3ed802d828e) (w 0x8540e982390153 0x12bc0368547042e 0x1e0c3ef82a50fd2 0xa443f2887d0faa)))) (q (q (q (w 0x1c94477862d0fc6 0x83a036c7610546 0xabc51d8a3d03ee 0x1f9c52787e901fb) (w 0x1b40208547114e 0x21f447780cd0fc2 0x1c9406787e30522 0x3f2036c7610546)) (q (w 0x1b421587e9054a 0xa8c392887d11de 0x3f62cd891080db 0x214243808110ed) (w 0x4a40aa40ff8832 0x7dc13280b70102 0x58c2ef85dd10ee 0x3fc05c83e7058a))) (q (q (w 0x93c0da859b0fc2 0xbc1528a3d1476 0x23bc0d481b3030a 0x23b43eb40ff90fa) (w 0x1e418983db0226 0x10643ed87e50e86 0x17141698877016e 0x1d8416285df0bba)) (q (w 0x6d43f181a30b36 0xa9451e8a3b049e 0x6a40d98185005e 0x2de07f887d11de) (w 0xcc40fd833b0149 0x6c241848702f6 0x48405c841b0832 0x28ec07f822b016e))))) (q (q (q (q (w 0x6a40da859b054a 0x6cc0c2802f0546 0x3e400dc87d11de 0xa8c0d48421014b) (w 0x23bc0d98185005e 0xa8c05240b790fa 0x6a40d98185005e 0x1f92052c8ef10fa)) (q (w 0x17143f3874305d6 0xb1438687dd05a6 0x28f422384430b6a 0x2941318a3b0576) (w 0x6a43f081630fd6 0xbc1518725049e 0x21f447781b3030a 0x121c1c340a5816e))) (q (q (w 0x25fc25787d7099a 0x69444c88530fca 0x226c248834b0d3a 0x111c22187dd08de) (w 0x1d843f080c90036 0x166c0da87e30346 0x1d0c3ed810d016e 0xbc15181210176)) (q (w 0x61405280b9010a 0x364477887d0366 0x6a40d98185005e 0x24da00dc87d11de) (w 0x233409f851d01aa 0xd2c1a987e503be 0x2162f285df0fc2 0x77400d82bd051d)))) (q (q (q (w 0x21f447787e1027e 0xe0424482d30bc6 0x1f402040a58916 0xa3c14681870496) (w 0x7742f285e311f2 0x6a41678a3a816f 0x1f84169813f016e 0x2e62f1887d11de)) (q (w 0x7740c380e50035 0x326477887d0366 0x1d0c3f5843712f5 0xb4402c87250fd2) (w 0x103c07185bb059e 0x4fc1318267058a 0x6a451d810b0192 0x21f447787e10366))) (q (q (w 0x279202cc5e30bbe 0x72c3f3858f04d6 0x1c1c51d8437017a 0x50c03a81590fd2) (w 0x8643c2872501a6 0x74207841501c6 0x1f8409f82170422 0x3f42f285e311de)) (q (w 0x1d0a05ec87d00b2 0x1dc3838a4d014a 0x92c146804100c6 0x61c09887e501ce) (w 0x3f405e81df03ba 0x21f447787e100b2 0x121c3eb85e50bc6 0x75c2f2808880b3))))))))) (q (q (q (q (q (q (q (q (w 0x76203bc8ef00b2 0x11bc060870700ea 0x21400d82d30e86 0x178c43e88ef0ec2) (w 0x16424387d70bca 0x3c40c840a580ee 0x6cc05280e504fe 0x21f4477805900ee)) (q (w 0xb1202cc5e50bbe 0x75c16980f10822 0x1a1203bc5e50bbe 0xb441678427120e) (w 0x1f64126872501a6 0x1dc51d82790196 0x1f743ed805904fe 0x29643e88ef0352))) (q (q (w 0x41c210842512c1 0x7040a4874301de 0x9e413f8077014a 0x1f642f187e10196) (w 0x6a43ee87db00b2 0x2782052c87d11de 0x1f941f1869d095e 0x1c1c0f382471392)) (q (w 0x7640fc80f10fce 0x1ec191813f02ba 0x21f447787e103ba 0x1f642f285e30bbe) (w 0x2e43a1846f00b2 0x33c2138106817b 0x93c14482a30e4a 0x1d0c07780bd030a)))) (q (q (q (w 0x6d43f180a50172 0x21f447787610366 0x16424487d90bc6 0x622052c7dd0fb6) (w 0x92c02081af00f6 0xa3c14688f9016e 0x25205bc5e50bc6 0x1f9c3838409117a)) (q (w 0x8cc11883e3084e 0x5b40978a3d0e4a 0x9d44ff824b0296 0x179443e88ef0ec2) (w 0x25606580590fb2 0x940ef89f100d9 0x17942f181af003a 0x1f84477887d016e))) (q (q (w 0x1f8c0b087e68173 0x163c3f4870704e2 0x71c1cc8079072a 0x3c02081cd055e) (w 0x1c9405c878502b2 0xa1c03b82910546 0x1f642f285e3012a 0x21f405b87db00b2)) (q (w 0x29431b87e111de 0x23bc3ed80590912 0xb12007c7dd0bca 0x290a02cc24f0166) (w 0x102a03bc3130b1e 0x19e41c540958e7a 0x16414440a58d0e 0x1743f440b7849e))))) (q (q (q (q (w 0x1d0c08480b98fd6 0xb3c13382d101d6 0xf8c4728674817b 0x9fc0c08085071a) (w 0x23bc04880f1036a 0x17942f185df10fa 0x120c3ec8485008a 0x2e2060c00f0fb6)) (q (w 0x28ec0e0810905a2 0x5243a181130182 0x1f84480816d0f0a 0x178c43e88ef0ec2) (w 0x3c3ed84830fb2 0x1f941a983ac8173 0x1fac0ef811308e6 0xb3c16880590e86))) (q (q (w 0xa240f2818101d6 0x23bc3b0824b006a 0x120c2f185df10fa 0x3c3ed8485008a) (w 0x178c2ef80b68193 0x3040898742816f 0x1f6c3b087e10222 0x16c3c240c19476)) (q (w 0x32451e80b70182 0x178c43e88ef0172 0x2f43ec405b8bca 0x178c0f282890fb6) (w 0x2e6007848310fa 0x1f9405ec3e3031d 0x2e402c81df0183 0x28ec01a82890fc6)))) (q (q (q (w 0x4dc38381d90216 0x1f8402d806300d6 0x177c43e88ef0ec2 0x1f6402285e50bc6) (w 0x16e00787db0906 0x177c048827301e1 0x6cc04440918bca 0x24451e85e50f0a)) (q (w 0x21f402d82631476 0x11cc1d6408991de 0x18c3a187eb0302 0xb54042810d036a) (w 0xb14147887705a6 0x28f4044824f00b2 0x23bc02d82631476 0x17942f185df10fa))) (q (q (w 0x1f6c24280450906 0xd4c04a405b801e 0x18c06787e50856 0x1c940ef80770fd2) (w 0x3d40e682af0082 0x17943b087e10546 0x1f6c24187d9008a 0x16c0d48197001e)) (q (w 0x1032042c87d11de 0xf8c1d9806b014a 0x32c03b87e70e0e 0xa340e582330462) (w 0x16c0d48085025e 0x120c02287d90fb6 0x23bc3b085e3001e 0xecc383400f90fa)))))) (q (q (q (q (q (w 0x1c40b882310fce 0xe2c1a987e503be 0x16e43e88ef071a 0x5bc0b2809306c1) (w 0x10340658135051a 0x19d433b88d7115a 0x6a41f1876100b6 0x16e1c0887d11de)) (q (w 0x290c03b81cb0255 0x1f941a9818c80ef 0x1dc02d80630c5a 0x6a43ec83e30ec2) (w 0x45202dc87d11de 0x15c40bf852504ae 0x24ac266850d0aee 0x1a1c34186af0d76))) (q (q (w 0x56a03bc4af081a 0x226189808586ea 0x1943f387e300ee 0x774383823305c6) (w 0x8543f281a103a6 0x4e4316893d03b6 0x3343c187df00c6 0x6ec007876105d2)) (q (w 0x19643e88ef0352 0x221428683b70ae1 0x1a0c3a186bb1256 0xf40a380310d0e) (w 0x165406e87e90e4a 0x1e141278287050a 0x74c0ee808500fa 0x3c3b087d50f06)))) (q (q (q (w 0x33445380650376 0x1f641f1805b0fae 0x1f9443e88ef0352 0xa1444780588063) (w 0x6bc0cd8785049e 0xf643e88ef0352 0x1f9c0a784fd023d 0x1fa401b80310fba)) (q (w 0x12bc18c85950196 0x93c3f18287050a 0x82438387850256 0x1f94042807900fa) (w 0x1f6443e81a9001e 0xf40ee80cd114e 0xc4c477805b0fae 0x131c2d185708063))) (q (q (w 0x10ac01686af1256 0x103439286870d06 0x165406580dd0fd2 0x1f8c1438285095e) (w 0x1c1c3c2812b049e 0x1f7c03c807d0412 0xf8c3b087d50f06 0x1f940ee81d310fa)) (q (w 0x26a2016c8ef03be 0x91c3f485770da2 0x12bc14682850b2a 0xccc3f187e7004a) (w 0xd9404281530466 0xc401688e1042a 0x7740ef87e50342 0x16c3eb88a7007a))))) (q (q (q (q (w 0x6a400780cd07c6 0xb63ec887d11de 0x1f6a018c59909bd 0xdf42ad402d805a) (w 0x163c28f83b30626 0x72c49b88cd0e0e 0x18c02680750432 0x153431680711276)) (q (w 0x66c3eb81a90b8a 0x23bc0ee81710fce 0xfbc32f403d90fa 0x156c1b9802b015a) (w 0x26404d85770ae6 0x184449586c10276 0x19f433a88d30bfe 0xacc1c4402b828e))) (q (q (w 0x12bc015c60d0056 0x1c1c3f183b3028e 0x86411882e300c6 0x1e0c3ef8211042e) (w 0xe40d487610faa 0x5c43f3819b0fae 0x13643e88ef03ba 0x1ac1d981470055)) (q (w 0x1f7c10c82310e0e 0xe43b087d50f06 0x5c43f3819b0fae 0x1f8c257887d03ba) (w 0x2212015c8ef0aa2 0xe243a186751496 0x51c3ed8353010e 0x18c03a87070766)))) (q (q (q (w 0x1f8c257802b041e 0x1f940d0804d0aa2 0x5c43eb87e7007a 0x1e1439281dd0336) (w 0x91c06580e701c6 0x166c0178287051a 0x23bc3b081a9005a 0x10c3f3402b90fa)) (q (w 0x1d0c4fe8113055a 0x45c04b827f0fd6 0x21f43b087e1058a 0x1c1a016c8ef03ba) (w 0x17fc055813b00d6 0x213402186990fce 0xe647781dd0ec2 0x1fac01ec2d11481))) (q (q (w 0x1d0c05d80398072 0x32c016810d0246 0x21f4071804d8fb6 0x162c3f1405b8056) (w 0xf8c016818f0092 0x21f402d87d90fb6 0xb647781dd0056 0x5043f380ab0e0d)) (q (w 0x1d0c08980390086 0x1d8443b8a3b059e 0xe606588ef03ba 0x44c42681410cd9) (w 0x8b451887e680b7 0xb4c51d40658432 0x16c3a18077859e 0xe403180750e0e))))))) (q (q (q (q (q (q (w 0x17742e187eb0fb6 0x23bc0158761005a 0x49c10b402d8196 0x77413f810b0422) (w 0x24e201cc54d0b8a 0xe416280490162 0xb43f285c50a9a 0x774015887d0fc2)) (q (w 0x1743ed402d91de 0x1fac16287e9021a 0x1f642ed85950e86 0x22ac1448077007a) (w 0x16e076884c8073 0xf6c1f182b50fb1 0x15dc1a68464810f 0x1f942578353010e))) (q (q (w 0x43402887db00ae 0x24dc3f18381001e 0xb401c82471406 0x21f401588ef03ba) (w 0x21c04f884c80af 0x12bc1c0800f0ec2 0x21f44778a030fc6 0x7f40f087e50fb6)) (q (w 0x25c3f5874313fa 0x42c1238057022e 0x23bc0ee802d0072 0x15e01587e110fa) (w 0x68c3ec80870441 0xa3404587db0fca 0x91c02b85db0b8a 0xb450187e30072)))) (q (q (q (w 0xe04015800f10fa 0x23bc0ee800b000a 0xd8406087d8805b 0x1e143f18937005e) (w 0x21f447781b3036a 0x1e1202bc02d0702 0xc2017c02f01ce 0x68405e87e30aa2)) (q (w 0x74012862d0fca 0x1f92043c87d11de 0x16643f180bd01ee 0x1e144ff80b3050e) (w 0x15c01787d9010e 0x21e016887d11de 0x166c048c0bd0fb1 0x24dc14683610fca))) (q (q (w 0x21c50187e300ae 0xb41c0887d11de 0x12543ee402d8fb6 0x1c1c1228147078a) (w 0x27ac3f34057874e 0x224c36080570792 0x1fa435e890f0856 0xa1c25785950a22)) (q (w 0x864085834b0fc6 0x56c01883a70e4a 0x3841e881d303ae 0x6bc03e8025126a) (w 0x3c3b087e10366 0xb445387d70056 0x1f9401787d9019a 0x15e477887d0342))))) (q (q (q (q (w 0xb3c3a183150fb5 0x81c02385950fd2 0x1fac3ec887d0ec2 0x11e01588ef147a) (w 0x212043c59f00d1 0x57c14389a50416 0x3c04387e90b2a 0xb445387d70056)) (q (w 0x23bc09581d7019a 0xc84001408590fa 0xf8c08d840d0aee 0x22b436986970fb6) (w 0x148428686b90d7a 0x1f8c25780850fce 0x28f412980470256 0x21f43ea878303a6))) (q (q (w 0x1f943ec876105d2 0x58c3f58785014e 0xc02001c8ef0056 0x543f485f104ce) (w 0x1f8c0d187eb0fce 0x1fa447488d8808f 0x1d0c18a811308e6 0x2163b082cf04ce)) (q (w 0x11cc1d383c50c49 0x1d0c05d856d0226 0xb4c0fb81fd00c6 0x11c0428a3b02ba) (w 0x236c14387db036a 0x1fac00180590bb6 0x2cc06e81630e4a 0x1f9402b878513fe)))) (q (q (q (w 0x229c3eb802b0ec2 0x23bc06580cd005a 0xe43e802f0fb2 0x77c02c81050f09) (w 0x21f447780030b8a 0xe066802d114e 0x1f740de80370fd1 0x56c1a283c50826)) (q (w 0x14028804f130a 0xf433787e5008e 0x21f42c582830056 0x23bc0ee807b042e) (w 0x1f5c06688a70006 0x152017c00f005a 0x1fa201bc3a100c2 0x132448b84e10b72))) (q (q (w 0x1a5444c86af0dda 0x99c01b834b08c6 0x2ac1168a3b005e 0x12bc0898473008e) (w 0x1d0c33787e50fb6 0x1f8c01e80770fd6 0x85c2c581a30506 0xc0ee832300f6)) (q (w 0x3c43e88ef0ec2 0xb445387d70056 0x15ec1774003819a 0x1fac09685210fd2) (w 0x1a943f385c30fca 0x42c140815d0bce 0x3c3f08039048e 0xc50187e30056)))))) (q (q (q (q (q (w 0x85c191821910fa 0x23bc0ee87d700f6 0xbe066802d114e 0xa240d9824f0309) (w 0xa040d74037851a 0x1d0a01cc24f0312 0x43409087db00ba 0xb140d981850fd6)) (q (w 0xac01c8285007a 0x1f642ed802d0fae 0xdc2ca87e90b36 0x21f44778003005e) (w 0xd2c0448a0c8073 0x68c0d9820b0bd6 0x1f9408584af050a 0xe40e981df03ae))) (q (q (w 0x1f8c01780370b36 0x1f5c45380031406 0x3343f0802b005a 0xe007887d11de) (w 0x1e0c3ef80790151 0x10ac3b082910faa 0xa8c39285950fd2 0x166c3ec806d03a6)) (q (w 0x1f94257800304f6 0x16643f188ef03be 0x24fc2b7402b90fa 0x1f9c34383a70d5e) (w 0x604527840b11e6 0x1f94257802b0fae 0xa4447781df0412 0x1d8406787e30bc2)))) (q (q (q (w 0x1c942ca87e90856 0x1f6403680630546 0x21f413d85990b36 0x21f42ca80fb0006) (w 0x23bc00182a30bc2 0xc1318a3c8057 0xb643e88ef0352 0xc151859f01f1)) (q (w 0x1b4c4a884c8805f 0x1a5434984210d5e 0x44c239811911b2 0x1f9425787db11b6) (w 0x10f40c040398b8a 0x109c45687dd081a 0x23bc08c88d90d26 0xa8c39287d9019e))) (q (q (w 0x11e23987610006 0xb1408687db07c6 0x28ec16987430072 0x1fac01787e9054a) (w 0x1f64067802d007a 0x6d40d4801b0fc6 0x1d84015828f0346 0xa8c392887d11de)) (q (w 0x18c09d401b8006 0x1a6451e858b0bfe 0x1fa408c82af008e 0x23bc18a811307c6) (w 0x101443e82770496 0x1d0c3b08725019e 0xae00182a30176 0x2572016c5510bcd))))) (q (q (q (q (w 0x63c3f2402f915e 0xe62e288db0fb6 0xf8c0c783610fc9 0x1f4023c7db0fae) (w 0x23bc3f1893700da 0x93c0c4800304e6 0x171450a404f90fa 0x13c2a8802d0082)) (q (w 0x9dc139824f0312 0x3c001801b0496 0xb63f088ef10fa 0x9dc127804b0311) (w 0x21f400780030036 0x2942020c02d0fb2 0xa8c12582bb057a 0x21f400d88ef0006))) (q (q (w 0x5440fb80088097 0x1f84020804b055e 0xc13b824b11de 0x21f400d824f0312) (w 0x242004c02d0fb2 0x5343f187db0116 0x14007887d0fc2 0x23bc03d87d70016)) (q (w 0x6e00182a30012 0xb62ed82770589 0x1f9449b85c500e5 0xa8c3f0801b029a) (w 0x240ee8049005a 0x6e43e800311de 0x1f8c257805b0fb5 0x7842a887e70fca)))) (q (q (q (w 0x7f43a1867f055a 0xb1404b827313fa 0x28ec03d87d70ec2 0xabc08b87eb054a) (w 0xc47781dd0036 0x2402487e110fa 0x22c01c87d88083 0x19433f81b50fc6)) (q (w 0x17742e287db0fca 0x28ec08b87eb0082 0xb400d82a5055e 0x12403a87d70e0e) (w 0x21f43f0806300f6 0x2c0028003001e 0x6e477800903ba 0x32016c8ef10ee))) (q (q (w 0x29443f0802d04c6 0x240ee80030036 0xac3ec400d91de 0xb1404b808b0fd6) (w 0x1400787e1022e 0x294443e858b0016 0x240ee80030036 0x1f6c47785530bc2)) (q (w 0x10c3f5402b8bba 0x4340918743007a 0x229c3f387db0056 0x2944066800d0a8e) (w 0x240ee80030036 0x3c451d400d91de 0x1534316826304e6 0x294400687e50b8a)))))))) (q (q (q (q (w 0x23bc00481dd0036 0x28ea004c00310fa 0x98c07a821103ee 0x9e447781df001b) (w 0x6e001887d0012 0x16416280490f09 0xc43e800904ea 0x9e400688ee8057)) (q (w 0x36001887d0012 0x10ac3ed817312b9 0xa943f587e90af6 0x1c941488a3d02c6) (w 0x4c43ec80cb0546 0x21f4001827504f2 0x2405988ef03ba 0x10242bd802e805b))) (q (q (w 0xa442e188db0fd6 0x1c9421580090196 0x1fa42f380030546 0x743c2802d055e) (w 0x4c43ec827d001e 0xc004827504f2 0x23bc00681dd10fa 0x940d08030801f)) (q (w 0x1b40e3802d0f0a 0x4c43ec800f042a 0x23bc00d800d03ba 0x21f4004827504f2) (w 0x2944026400d8006 0x39c3c281dd0056 0x2413c82a301fa 0x229c2ee800310fa)))) (q (w 0x342a687e5019a 0x5a4023400f91de 0x12c43f1800f0fb2 0x2400685530aa2) (w 0x2fc47780030546 0x7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491069),(1,192),(8,1135043460438958263),(9,30),(10,4612231016111888195622),(11,1013416030842986649),(12,4612231016111888195634),(15,1107986675684991111),(16,810742502202212376),(19,136354341593271),(20,1053941280395296874),(25,4827778044664508610275629688283308),(26,8523400165938068603055),(27,9076626847213594787978),(29,1026926830194942120),(31,386577386038278509654456906192164514570246),(34,15101321294),(41,1974465),(44,1126000523566309523),(46,4612231004015917506586),(47,5111783788617578445619955370754248),(51,12322816898391328563207),(52,5111781311226268831380319266767016),(55,100617327558790),(56,1058446529558601897),(63,138555109974133),(65,113261375783055),(70,9298240000218438680622),(71,1071986469458690218),(73,1058470168991416459),(78,9298276004824792498293),(80,1008905284121591904),(81,810742502202146832),(87,1135030814109016247),(90,41873197150959052641795859148458606606),(91,1004403884255690899),(97,74962256293718160435437736),(98,309520072839559989372977274906),(99,9187586552975899041952),(102,47),(104,2064566),(107,8781474434586324058281),(109,1135041810500346035),(111,16912859260),(116,8781677105915471716520),(121,106390084321065885076029457),(128,9187586561222571843753),(130,8781474434036232544391),(132,9187586568371209437337),(133,1026921332368310440),(135,16107700336),(146,9224398956537406881948),(151,8228076619823022727334),(153,1076461478293586070),(171,37783396497493886268317721),(179,9224430483384267128979),(180,117657945956491),(181,8228076619823022727303),(184,1085468127255675049),(190,1071953480082743435),(193,1121502422369714342),(194,91819019944070),(197,124806650757288),(205,932341341543014539),(213,8892402606354472493226),(219,1080977169931051089),(222,1121523865061097655),(225,589328374592826514866429067406),(228,1026919682631073959),(231,1135044008248533169),(242,1004403884255756423),(247,68916999794653686249390248),(250,8412719699296049758364),(258,810742502202245148),(269,1080962878159519856),(286,15033966766),(288,1135039062526664878),(289,71032620078056829302931612),(302,1835182),(303,98967590600794),(329,343046003067741819310354586219086695686294),(332,74355727118865170120900728),(366,119310837670039),(384,623997044508981743847139082407),(401,113811266068619),(416,430840915850194088257915166742),(486,1121523865061171383),(543,138554908549300),(651,869295345141883040),(671,623997346519066714172260974762),(689,1080981022584717456),(727,106114550399022),(767,3547423),(783,3416349),(800,68915892971992665942253714),(809,1080944184179867760),(817,1053922586415644778),(828,3481935),(831,1071953480082833547),(839,1026919683100868776),(843,3514715),(896,106114550038574),(964,927821796849270862),(967,1008886590141939808),(974,1135006073687965820),(1062,104576695564619044209549341),(1090,10537107520),(1097,3514721),(1098,1121520015226888345),(1122,9298028306845622304814),(1123,1126035162746593495),(1143,1573038),(1147,1008892084880662555),(1150,8781519474430888452238),(1151,136905708314808),(1155,138553498763357),(1162,3383667),(1163,208915598876764),(1179,1884387),(1191,1121530462130938039),(1216,1121523315305275561),(1221,123709353738286),(1222,5111783788617578445619955035177160),(1226,309519165923820841466545766479),(1230,616567892894588977933727752392),(1231,1121520017039089872),(1259,7121276478999942758446),(1273,76171514222283411609288884),(1279,98416425255046),(1284,135255299653752),(1294,1116991675178483832),(1296,75264635363083714307678375),(1315,1071958427885191337),(1334,1121502421899878560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1779136 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xbea004c1a9025d 0x22006c23f02ee 0xb2c16381f5118a 0x34405788370592) (w 0x33438080cd059a 0x73c02e87b68013 0x3e165873f0b8e 0x187c33c8067007d)) (q (w 0x33c09d86270c56 0x50400780170e42 0x11cc38183b300d6 0x1cfc0dd800d0226) (w 0x1e8c3bd82cb0b5e 0x1ea43d387b50f5a 0x11400980cd0906 0x42e380af00a6))) (q (q (w 0x19fc040400f8012 0x340b588fd0352 0x2bc24285e5045e 0x3c00480010b8e) (w 0x44c03f80c4801b 0x814239802911fe 0x86c12f8243024a 0xb2400682cb058e)) (q (w 0x242e38001015e 0x177c009804500a6 0xa000c4850bc6 0x260d4821b058e) (w 0x24006c2c90005 0x3e2a6808e8013 0x84412586410005 0x244188133050a)))) (q (q (q (w 0x86a005c1dd0016 0x98c1088a4703ee 0xc1558026802f 0x77400580170bca) (w 0xb2410d400b8012 0x5e0018263054e 0x165400dc0270005 0x2c00b80370bc6)) (q (w 0x4bc16480328017 0x12432940258bca 0xa1c2f08217020a 0xb1400480170016) (w 0x6a015c00b00b2 0x1904087402d8bca 0x92c13f802d0422 0x2c02c88310056))) (q (q (w 0x170c00880028057 0x70a008c02b0bbe 0x75c4188003058e 0x4bc00d402b8022) (w 0x5c015820b0412 0xaf4143401b8022 0x4400d85e1041a 0x27cc0de4011802e)) (q (w 0x2884133821a8037 0x2c4ff82870352 0x5c00882c90b2a 0x190415e820e8057) (w 0x74143824b005b 0x20c401580070046 0x442ca80170016 0x213440c40078006))))) (q (q (q (q (w 0xb3416588490ea6 0x15cc36b86970006 0x24dc0498841095e 0x91c3ba80071076) (w 0x1fec0088595050e 0x402011c0170af2 0xae2ca898105ba 0x40c0b4899d02f1)) (q (w 0x1d400182cb14da 0x16e41a381cb041e 0x66c01580230b76 0x1c0ee800b1062) (w 0x1e00b80110b2a 0x20c4003800d0215 0x5c0088595050e 0x179407440078012))) (q (q (w 0x1d5c09e80b48013 0xb943f588850a2e 0x1de403a87190766 0x32c031801d13fe) (w 0x1ffc2a688451092 0x165400d400b8aa6 0x844005820e801b 0xa340b8800d0396)) (q (w 0x165447f868f0352 0x110c08480ea8017 0x198c4ca878e802f 0x5e403a89070f12) (w 0x145c1658103002e 0x1384210843f0006 0x13ec00381cb00e2 0x340e2828d003a)))) (q (q (q (w 0x6dc24940078b2a 0x17fc449813b11ee 0x241c2e686f90dee 0xc8c2b184a30026) (w 0xb2c031802500ea 0x231c1cb899e8037 0x5d40bb80eb0106 0x8e2ca8241003a)) (q (w 0x27fc011801b0015 0x17c4c682bd057e 0x72c27f813d059a 0x6540298981018e) (w 0x9fc065824b049e 0x9d42ca88ff003a 0x6e4a78579079a 0x92c00d82c90d1d))) (q (q (w 0x6e13a859511fe 0x9d42ca88ff0075 0x10fc00b82408047 0x9d42ca824b059a) (w 0x93c00e801b00a6 0x8442a98006802f 0x8bc16682bd0016 0x6c0118195002e)) (q (w 0x9fc13a824b049e 0x232005c003000f 0xb40668017859a 0x93c001805311fe) (w 0x9d400f827f0496 0xd0200dc06f0b2a 0xb2c2dd873f0842 0x1e9c16680df01b6)))))) (q (q (q (q (q (w 0x32c06680131316 0x6c47f802d01ce 0x9fc0378595003e 0xc127824b04ea) (w 0x6e02980028027 0x92c127802d0005 0x9d42ca88ff04fe 0x262c046400b8016)) (q (w 0x110c2dd401d81b6 0x9d42ca808d003a 0x23bc16688ef0036 0x1412780eb0016) (w 0xb400b40058026 0x92c1278007112a 0x165447f801b04fe 0x334001800504ea))) (q (q (w 0xabc27d800c800b 0x1c149828c800f 0x92c2ca868f055e 0x6ac12e4007800a) (w 0xa2005c2bd0bca 0x30c29f882b0032 0x1a3c3ce818b0532 0x91c2f285e30bbe)) (q (w 0x4c11780d68027 0x90412585e50022 0xb3416482bd0016 0x20bc0ef800e8017) (w 0x1b7448a8573095e 0x10dc41589d70b52 0x12f425f84d7019a 0x28450e809d0042)))) (q (q (q (w 0xaa4153868f0316 0x178c005829104e6 0xb2412582470bca 0x2824003400b859a) (w 0xb34005859f0556 0x7ba003c5e30592 0x7ba005c2c70352 0x178c2cf8a09058e)) (q (w 0x714006400f8556 0x60c164800f032e 0x3616682ab000e 0xa1c164800b0479) (w 0x20c2005c0070bc6 0x81c0348029002a 0x177c05980b702ce 0x67c41b81a30bca))) (q (q (w 0x3e41588330332 0x51441880f30145 0x1dbc11b82351026 0x6140ee82c502fa) (w 0x245c37b8893001e 0x1794165874d08ee 0x7942f18289050e 0x6642ef82c9033e)) (q (w 0x1ebc01a82cd106e 0x2c40f8833019a 0x1d32003c00d000e 0x27441b81570596) (w 0x20cc40f872f059a 0xaa4148800d033a 0x2e00382a70542 0x2615382f50011))))) (q (q (w 0x2416480cd13ad 0x342003c0070016 0xa32004c003059a 0x162ca8287000a) (w 0x9a003c007004d 0xa1a000c0070002 0x167c50482990392 0xb1c00085950556)) (q (w 0xaac00281b10592 0xb1c18040078002 0x16541558005000e 0x2402982cd0002) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h57 h59 h61 h79 h93 h94 h95 h97 h109 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1779136 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4115,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u31 Z1134 31),(R u98 Z2160 98),Z3341⟩,⟨(R Z348 u79 79),Z1382,(R Z2380 u109 109),Z3716⟩,⟨Z591,(R u34 (R u1 Z1668 1) 34),Z2696,Z3899⟩,⟨(R u18 (R u1 Z836 1) 18),Z1958,(R u57 Z2971 57),Z3984⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4135,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1200,Z2223,Z3456⟩,⟨Z400,Z1421,Z2476,Z3760⟩,⟨(R u93 Z650 93),Z1766,Z2755,Z3922⟩,⟨(R u82 (R Z916 u66 66) 82),Z2008,Z3085,Z4019⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4158,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1226,Z2254,Z3524⟩,⟨Z471,(R u94 (R u93 Z1481 93) 94),(R u98 (R u82 Z2587 82) 98),Z3826⟩,⟨Z779,(R u98 Z1829 98),(R u127 Z2834 127),Z3944⟩,⟨(R u82 Z998 82),Z2042,(R u127 Z3152 127),Z4039⟩⟩,⟨⟨(R Z299 u66 66),(R u82 Z1323 82),(R (R Z2299 u47 47) u61 61),Z3633⟩,⟨Z546,(R u63 (R u31 Z1560 31) 63),Z2647,Z3860⟩,⟨Z795,(R (R Z1900 u97 97) u109 109),Z2891,(R Z3966 u79 79)⟩,⟨Z1065,(R u57 Z2070 57),(R u127 Z3257 127),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4120,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1158,(R (R Z2193 u47 47) u59 59),Z3380⟩,⟨Z356,(R Z1390 u95 95),(R (R Z2430 u79 79) u109 109),Z3722⟩,⟨Z616,(R u98 Z1736 98),Z2706,Z3906⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1982 u47 47) u55 55),Z3003,Z3994⟩⟩,⟨⟨⟨Z141,Z4140,Z141,Z141⟩,Z1210,Z2231,Z3463⟩,⟨(R u1 Z414 1),Z1426,(R Z2486 u128 128),Z3784⟩,⟨Z676,Z1780,Z2762,Z3929⟩,⟨Z948,Z2014,(R (R Z3094 u59 59) u64 64),(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4164,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1256 u29 29),Z2259,Z3559⟩,⟨(R Z510 u66 66),(R u94 (R u93 Z1528 93) 94),(R (R Z2616 u55 55) u59 59),Z3830⟩,⟨Z783,(R u98 Z1840 98),(R u127 Z2843 127),(R Z3951 u109 109)⟩,⟨(R u82 Z1008 82),Z2047,(R (R Z3198 u61 61) u64 64),Z4043⟩⟩,⟨⟨Z308,Z1341,Z2330,Z3644⟩,⟨(R Z559 u79 79),(R u63 (R u31 Z1572 31) 63),Z2655,Z3866⟩,⟨Z815,(R u34 Z1906 34),(R Z2906 u128 128),(R (R Z3971 u79 79) u109 109)⟩,⟨(R u18 Z1077 18),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3317,Z4077⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4125 u109 109),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1177 u95 95),Z2204,Z3399⟩,⟨Z366,Z1394,(R (R Z2458 u47 47) u64 64),Z3735⟩,⟨Z620,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2726 u55 55) u61 61),Z3912⟩,⟨(R u82 Z902 82),Z1990,(R u127 Z3049 127),Z4006⟩⟩,⟨⟨⟨Z184,Z4146,Z184,Z184⟩,Z1214,Z2239,Z3489⟩,⟨(R u65 Z440 65),Z1430,(R Z2537 u97 97),Z3791⟩,⟨(R Z697 u30 30),(R Z1795 u97 97),Z2782,Z3934⟩,⟨Z952,Z2020,Z3111,Z4028⟩⟩,⟨⟨(R u65 Z238 65),(R Z1285 u121 121),Z2268,Z3570⟩,⟨Z520,(R u94 (R u93 Z1533 93) 94),Z2635,Z3835⟩,⟨Z787,Z1860,(R u127 Z2850 127),Z3956⟩,⟨Z1021,Z2055,(R u94 Z3210 94),Z4048⟩⟩,⟨⟨Z320,Z1355,Z2337,Z3670⟩,⟨Z569,(R u31 Z1614 31),Z2671,Z3875⟩,⟨Z820,(R u34 Z1922 34),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z3975 u79 79)⟩,⟨(R u82 Z1103 82),(R u34 Z2126 34),Z3325,(R Z4104 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z113,(R Z4129 u109 109),Z113,Z113⟩,Z1182,Z2219,Z3439⟩,⟨Z377,Z1407,Z2463,Z3741⟩,⟨Z631,Z1754,Z2750,Z3917⟩,⟨(R u82 Z909 82),Z2002,(R u127 Z3062 127),Z4014⟩⟩,⟨⟨⟨Z194,Z4153,Z194,Z194⟩,Z1218,Z2243,Z3498⟩,⟨(R u65 Z450 65),Z1439,(R u34 (R u18 Z2560 18) 34),Z3805⟩,⟨(R u31 Z741 31),Z1824,Z2795,Z3939⟩,⟨Z966,Z2030,(R Z3119 u128 128),Z4033⟩⟩,⟨⟨Z261,(R u18 Z1303 18),Z2281,Z3617⟩,⟨Z530,(R u94 Z1538 94),Z2643,Z3841⟩,⟨Z791,Z1874,(R (R Z2881 u55 55) u64 64),(R Z3961 u79 79)⟩,⟨Z1053,Z2062,(R Z3224 u128 128),Z4068⟩⟩,⟨⟨Z336,Z1375,Z2348,Z3684⟩,⟨Z586,(R u94 Z1646 94),Z2690,Z3879⟩,⟨(R Z825 u79 79),(R u98 Z1942 98),Z2965,(R Z3980 u79 79)⟩,⟨(R u82 Z1115 82),(R u98 Z2148 98),Z3333,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4117,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u31 Z1140 31),(R u98 Z2161 98),Z3342⟩,⟨(R Z350 u79 79),Z1387,(R u127 Z2414 127),Z3718⟩,⟨Z598,(R u34 Z1719 34),Z2697,Z3900⟩,⟨(R u18 (R u1 Z838 1) 18),Z1959,(R u57 Z2972 57),Z3987⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4136,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1201,Z2227,Z3458⟩,⟨Z402,Z1423,(R Z2482 u128 128),Z3761⟩,⟨(R u93 Z652 93),Z1768,Z2756,Z3923⟩,⟨Z917,Z2009,Z3086,Z4020⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4160,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1231,Z2255,Z3525⟩,⟨Z472,(R u94 (R u93 Z1482 93) 94),Z2594,Z3827⟩,⟨Z780,(R u98 Z1836 98),(R u127 Z2837 127),Z3946⟩,⟨(R u82 Z999 82),Z2043,(R u127 (R u93 Z3154 93) 127),(R Z4040 u109 109)⟩⟩,⟨⟨Z300,(R u94 (R u82 Z1325 82) 94),(R (R Z2300 u47 47) u61 61),Z3635⟩,⟨Z548,(R u63 (R u31 Z1562 31) 63),Z2652,Z3861⟩,⟨Z796,(R Z1901 u97 97),Z2897,(R Z3967 u79 79)⟩,⟨(R u93 Z1069 93),(R u57 Z2076 57),(R u127 Z3258 127),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4122,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1167,(R (R Z2195 u47 47) u59 59),Z3384⟩,⟨Z357,Z1391,Z2435,Z3724⟩,⟨Z617,(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),(R Z3908 u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1983 u47 47) u55 55),Z3007,Z3996⟩⟩,⟨⟨⟨Z146,Z4142,Z146,Z146⟩,Z1211,Z2233,Z3464⟩,⟨(R u1 Z417 1),Z1427,(R Z2487 u128 128),Z3786⟩,⟨(R Z692 u30 30),Z1789,Z2767,(R Z3930 u109 109)⟩,⟨Z949,Z2017,(R (R Z3096 u59 59) u64 64),Z4025⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4167,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1262 93),Z2261,Z3560⟩,⟨Z512,(R u94 (R u93 Z1529 93) 94),(R (R Z2619 u55 55) u59 59),Z3831⟩,⟨Z784,Z1852,(R u127 Z2846 127),Z3952⟩,⟨(R u82 Z1009 82),Z2051,(R (R (R Z3199 u30 30) u61 61) u64 64),Z4044⟩⟩,⟨⟨Z309,(R u31 Z1346 31),Z2331,Z3651⟩,⟨(R Z560 u79 79),(R u63 (R u31 Z1573 31) 63),Z2664,Z3868⟩,⟨Z817,(R u34 Z1910 34),(R Z2907 u128 128),(R Z3972 u79 79)⟩,⟨(R u18 Z1082 18),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3318,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4126 u109 109),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1179 u95 95),Z2205,Z3424⟩,⟨Z369,Z1397,(R (R Z2459 u47 47) u64 64),Z3737⟩,⟨Z622,Z1746,Z2747,Z3913⟩,⟨(R u82 Z903 82),Z1991,(R u127 Z3050 127),Z4007⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4150,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1215,Z2240,Z3491⟩,⟨(R u65 Z443 65),Z1432,(R (R Z2538 u97 97) u121 121),Z3800⟩,⟨(R u31 Z730 31),(R Z1796 u97 97),Z2783,Z3935⟩,⟨Z960,Z2021,Z3112,Z4029⟩⟩,⟨⟨(R u65 Z239 65),Z1288,Z2270,Z3613⟩,⟨Z521,(R u94 (R u93 Z1534 93) 94),Z2636,Z3837⟩,⟨Z788,Z1866,(R u127 Z2852 127),Z3957⟩,⟨Z1023,Z2057,(R u94 Z3221 94),Z4049⟩⟩,⟨⟨Z326,Z1369,Z2339,Z3680⟩,⟨Z580,(R (R Z1632 u30 30) u64 64),Z2678,Z3876⟩,⟨Z821,(R u34 Z1924 34),(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z3976 u79 79)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u34 Z2131 34),Z3327,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z4131 u109 109),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1192,Z2220,Z3445⟩,⟨Z378,Z1410,Z2468,Z3756⟩,⟨Z633,Z1763,Z2751,Z3918⟩,⟨(R u82 Z910 82),Z2005,(R u127 Z3063 127),Z4015⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4154,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1222,Z2245,Z3505⟩,⟨Z455,Z1446,(R u98 (R u82 Z2577 82) 98),Z3806⟩,⟨(R Z746 u47 47),(R u98 Z1826 98),Z2802,(R Z3940 u79 79)⟩,⟨Z970,Z2031,(R Z3120 u128 128),Z4035⟩⟩,⟨⟨Z262,(R Z1311 u30 30),Z2285,Z3619⟩,⟨Z533,(R u94 Z1540 94),Z2644,Z3854⟩,⟨Z792,Z1875,(R (R Z2883 u55 55) u64 64),(R Z3962 u79 79)⟩,⟨(R u93 Z1058 93),Z2064,(R u127 Z3253 127),(R Z4069 u109 109)⟩⟩,⟨⟨Z342,Z1376,Z2349,Z3686⟩,⟨Z587,(R (R Z1657 u95 95) u128 128),Z2691,Z3881⟩,⟨(R Z826 u79 79),(R u98 Z1943 98),(R u57 Z2966 57),Z3981⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u98 Z2151 98),Z3335,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4118,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u31 Z1146 31),Z2170,Z3343⟩,⟨(R Z351 u79 79),(R Z1388 u95 95),(R u127 Z2416 127),Z3719⟩,⟨Z614,(R u34 (R Z1729 u2 2) 34),Z2699,Z3901⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1979 u47 47) u55 55),Z2977,Z3988⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4137,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1202,Z2229,Z3460⟩,⟨Z405,Z1424,(R Z2484 u128 128),Z3762⟩,⟨(R (R Z666 u79 79) u109 109),Z1769,Z2757,Z3925⟩,⟨Z925,Z2010,(R (R Z3092 u59 59) u64 64),Z4022⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4161,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1234,Z2256,Z3534⟩,⟨Z486,(R (R u93 Z1499 93) u95 95),Z2597,Z3828⟩,⟨Z781,(R u98 Z1837 98),(R u127 Z2840 127),Z3949⟩,⟨(R u82 Z1000 82),Z2045,(R u127 (R u93 Z3165 93) 127),Z4041⟩⟩,⟨⟨Z305,(R u82 Z1329 82),(R (R Z2302 u47 47) u61 61),Z3639⟩,⟨Z554,(R u63 (R u31 Z1563 31) 63),Z2653,Z3862⟩,⟨Z797,(R (R Z1903 u97 97) u109 109),Z2901,(R Z3969 u79 79)⟩,⟨Z1072,Z2077,(R u127 Z3260 127),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4123,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1168,(R (R Z2196 u47 47) u59 59),Z3392⟩,⟨Z359,(R Z1392 u95 95),Z2453,Z3726⟩,⟨Z618,(R u98 Z1740 98),(R (R Z2722 u55 55) u61 61),Z3909⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1984 u47 47) u55 55),(R Z3013 u121 121),(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z159,Z4143,Z159,Z159⟩,Z1212,Z2235,Z3467⟩,⟨(R u1 Z424 1),Z1428,Z2488,Z3787⟩,⟨(R Z694 u30 30),Z1790,Z2768,Z3931⟩,⟨Z950,Z2018,Z3099,Z4026⟩⟩,⟨⟨(R u65 Z233 65),Z1264,Z2262,Z3561⟩,⟨Z517,(R u94 (R u93 Z1530 93) 94),(R (R Z2620 u55 55) u59 59),Z3832⟩,⟨Z785,Z1854,(R u127 Z2847 127),Z3954⟩,⟨(R u82 Z1011 82),Z2052,(R (R (R Z3200 u30 30) u61 61) u64 64),Z4045⟩⟩,⟨⟨Z310,(R u31 Z1347 31),Z2332,Z3652⟩,⟨Z565,Z1606,Z2665,Z3873⟩,⟨Z818,(R u34 Z1912 34),(R Z2909 u128 128),(R Z3973 u79 79)⟩,⟨(R u18 Z1089 18),Z2117,Z3319,(R Z4083 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4127 u109 109),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1180 u95 95),Z2214,Z3432⟩,⟨Z374,Z1402,(R (R Z2460 u47 47) u64 64),Z3738⟩,⟨Z625,Z1751,Z2748,Z3914⟩,⟨(R u82 Z906 82),Z1993,(R u127 Z3051 127),Z4008⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4151,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1216,Z2241,Z3495⟩,⟨(R u65 Z446 65),Z1437,(R (R Z2539 u97 97) u121 121),Z3801⟩,⟨(R u31 Z736 31),(R u34 Z1802 34),Z2789,Z3936⟩,⟨Z961,Z2027,Z3117,Z4030⟩⟩,⟨⟨Z244,(R u18 Z1290 18),Z2271,Z3614⟩,⟨Z522,(R u94 (R u93 Z1535 93) 94),Z2641,Z3839⟩,⟨Z789,Z1867,Z2859,Z3959⟩,⟨(R Z1044 u29 29),Z2060,(R u94 Z3222 94),Z4065⟩⟩,⟨⟨Z329,Z1370,Z2341,Z3682⟩,⟨Z581,(R u94 Z1643 94),Z2680,Z3877⟩,⟨Z822,(R u98 Z1932 98),(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z3977 u79 79)⟩,⟨(R u82 Z1109 82),Z2140,Z3328,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R Z4132 u109 109),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1197,Z2221,Z3446⟩,⟨Z388,Z1413,Z2470,Z3758⟩,⟨(R Z639 u29 29),Z1764,Z2752,(R Z3919 u79 79)⟩,⟨(R u82 Z912 82),Z2006,(R Z3068 u121 121),Z4016⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4156,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1223,Z2250,Z3517⟩,⟨Z459,(R u94 (R u93 Z1478 93) 94),(R u98 (R u82 Z2583 82) 98),Z3808⟩,⟨Z777,(R u98 Z1827 98),Z2804,Z3942⟩,⟨(R u18 Z981 18),Z2039,(R Z3122 u128 128),Z4036⟩⟩,⟨⟨(R Z270 u2 2),(R u94 (R u82 Z1319 82) 94),Z2294,Z3620⟩,⟨Z541,(R u94 Z1541 94),Z2645,Z3858⟩,⟨Z793,Z1888,(R (R Z2884 u55 55) u64 64),(R Z3963 u79 79)⟩,⟨(R u93 Z1063 93),Z2065,(R u127 Z3254 127),Z4070⟩⟩,⟨⟨Z345,Z1377,Z2367,Z3688⟩,⟨Z588,(R u34 (R u1 Z1663 1) 34),Z2692,Z3896⟩,⟨(R Z827 u79 79),(R u98 Z1948 98),(R u57 Z2968 57),Z3982⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u98 Z2154 98),Z3337,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4119,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1156,(R (R Z2191 u47 47) u59 59),Z3378⟩,⟨Z353,(R Z1389 u95 95),(R u127 Z2425 127),Z3721⟩,⟨Z615,(R u98 Z1735 98),Z2700,Z3903⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1980 u47 47),Z2978,Z3993⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4139,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1203,Z2230,Z3462⟩,⟨Z406,Z1425,(R Z2485 u128 128),Z3763⟩,⟨Z671,Z1770,Z2761,Z3928⟩,⟨Z938,Z2011,(R (R Z3093 u59 59) u64 64),Z4023⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4163,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1235,Z2257,Z3546⟩,⟨Z489,(R u94 (R u93 Z1527 93) 94),(R (R Z2615 u55 55) u59 59),Z3829⟩,⟨Z782,(R u98 Z1839 98),(R u127 Z2841 127),Z3950⟩,⟨(R u82 Z1007 82),Z2046,Z3177,Z4042⟩⟩,⟨⟨Z307,(R u94 (R u82 Z1332 82) 94),Z2329,Z3641⟩,⟨Z558,(R u63 (R u31 Z1571 31) 63),Z2654,Z3864⟩,⟨Z814,Z1905,Z2904,(R Z3970 u79 79)⟩,⟨Z1076,Z2094,(R (R u127 (R Z3263 u95 95) 127) u128 128),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4124 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1176 u95 95),Z2203,Z3397⟩,⟨Z365,(R Z1393 u95 95),(R (R Z2456 u47 47) u64 64),Z3733⟩,⟨Z619,(R u98 Z1742 98),(R (R Z2724 u55 55) u61 61),Z3911⟩,⟨(R u82 Z901 82),Z1988,(R Z3016 u121 121),Z4000⟩⟩,⟨⟨⟨Z173,Z4144,Z173,Z173⟩,Z1213,Z2236,Z3488⟩,⟨(R u65 Z434 65),Z1429,(R u57 Z2499 57),Z3789⟩,⟨(R Z695 u30 30),(R Z1794 u97 97),Z2781,Z3933⟩,⟨Z951,Z2019,Z3105,Z4027⟩⟩,⟨⟨(R u65 Z237 65),(R u93 Z1273 93),Z2266,Z3564⟩,⟨Z519,(R u94 (R u93 Z1532 93) 94),Z2624,Z3833⟩,⟨Z786,Z1855,(R u127 Z2849 127),Z3955⟩,⟨(R u82 Z1012 82),Z2054,(R (R (R Z3201 u30 30) u61 61) u64 64),Z4046⟩⟩,⟨⟨Z315,(R u31 Z1353 31),Z2333,Z3656⟩,⟨Z567,(R u31 Z1611 31),Z2666,Z3874⟩,⟨Z819,(R u34 Z1918 34),(R Z2910 u128 128),(R Z3974 u79 79)⟩,⟨(R Z1100 u30 30),(R u34 Z2125 34),Z3323,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4128 u109 109),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1181 u95 95),Z2217,Z3437⟩,⟨Z375,Z1404,(R Z2461 u64 64),Z3739⟩,⟨Z627,Z1752,Z2749,Z3916⟩,⟨(R u82 Z907 82),Z1994,(R u127 Z3061 127),Z4010⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4152,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1217,Z2242,Z3496⟩,⟨(R u65 Z447 65),Z1438,(R u34 (R u18 Z2557 18) 34),Z3803⟩,⟨(R u31 Z738 31),(R u34 Z1813 34),Z2793,Z3938⟩,⟨Z963,Z2028,(R Z3118 u128 128),Z4032⟩⟩,⟨⟨Z249,(R u18 Z1297 18),Z2273,Z3616⟩,⟨Z525,(R u94 (R u93 Z1536 93) 94),Z2642,Z3840⟩,⟨Z790,Z1872,(R (R Z2880 u55 55) u64 64),Z3960⟩,⟨(R u93 Z1051 93),Z2061,(R u94 Z3223 94),Z4067⟩⟩,⟨⟨Z332,Z1371,Z2345,Z3683⟩,⟨Z585,(R u94 Z1644 94),Z2682,Z3878⟩,⟨Z823,(R u98 Z1937 98),(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z3979 u79 79)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u98 Z2145 98),Z3331,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4134,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1198,Z2222,Z3452⟩,⟨Z398,Z1414,Z2472,Z3759⟩,⟨(R Z644 u29 29),Z1765,Z2753,Z3921⟩,⟨(R u82 Z914 82),Z2007,Z3071,Z4017⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4157,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1225,Z2252,Z3521⟩,⟨Z460,(R u94 (R u93 Z1480 93) 94),(R u98 (R u82 Z2586 82) 98),Z3823⟩,⟨Z778,(R u98 Z1828 98),Z2805,Z3943⟩,⟨(R u82 Z997 82),Z2040,(R Z3123 u128 128),Z4038⟩⟩,⟨⟨Z275,(R u82 Z1322 82),(R (R Z2297 u47 47) u61 61),Z3632⟩,⟨Z542,(R u94 Z1552 94),Z2646,Z3859⟩,⟨Z794,Z1894,Z2888,(R Z3964 u79 79)⟩,⟨(R u93 Z1064 93),(R u57 Z2067 57),(R u127 Z3255 127),Z4071⟩⟩,⟨⟨(R Z347 u79 79),Z1381,Z2368,Z3708⟩,⟨Z590,(R u34 (R u1 Z1666 1) 34),Z2693,(R Z3897 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1955,(R u57 Z2969 57),Z3983⟩,⟨Z1129,(R u98 Z2157 98),Z3339,Z4113⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
