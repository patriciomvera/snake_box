import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2561585 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 2287648496959042666518) (lf 106993846205060452603936802) (lf 126456320278586)) (node (lf 47832447000599) (lf 292768064666533920) (lf 531488535422451794) (lf 1876080)) (node (lf 53328528744465) (lf 15906611405) (lf 3244363) (lf 53328528744465)) (node (lf 11611234445) (lf 4353854988144777773078) (lf 10469998620) (lf 11611234445))) (node (node (lf 1400987) (lf 12416639157) (lf 65427989127267) (lf 1015872)) (node (lf 101715094462601) (lf 56630687948871) (lf 16443662517) (lf 101715094462601)) (node (lf 1876141) (lf 1712209) (lf 3187075) (lf 1876141)) (node (lf 96768768688294) (lf 14564384981) (lf 12214255651) (lf 96768768688294))) (node (node (lf 43433863667727) (lf 846779546229620890) (lf 13282128667113555558440) (lf 128656685744206)) (node (lf 14698373275) (lf 15638012103) (lf 134155989614776) (lf 14698373275)) (node (lf 7046766631) (lf 63228026216531) (lf 133050571571216) (lf 7046766631)) (node (lf 97318457409704) (lf 120960977617050) (lf 117659421818926) (lf 97318457409704))) (node (node (lf 7674638256168252833928) (lf 103916399665309) (lf 1941613) (lf 126458467762266)) (node (lf 1318945) (lf 129207314784459) (lf 3178789) (lf 1318945)) (node (lf 58827831894059) (lf 16443416787) (lf 10469269532) (lf 58827831894059)) (node (lf 3825639475) (lf 6510338139) (lf 12214599734) (lf 3825639475)))) (node (node (node (lf 92919001391241) (lf 100617327796375) (lf 128658297356515) (lf 12483264570)) (node (lf 12215058583) (lf 614467) (lf 134706483716275) (lf 1876092)) (node (lf 10805805208) (lf 1695823) (lf 3277145) (lf 10805805208)) (node (lf 12684992653) (lf 118211661586583) (lf 524318) (lf 12684992653))) (node (node (lf 10537279629) (lf 12416622745) (lf 531481387455791142) (lf 786499)) (node (lf 7969822190145161560200) (lf 127007486189767) (lf 7986896951) (lf 7969822190145161560200)) (node (lf 56628003282983) (lf 53331750412305) (lf 9663922192) (lf 56628003282983)) (node (lf 1450033) (lf 14564384921) (lf 14362001443) (lf 1450033))) (node (node (lf 13892968591) (lf 102816283967642) (lf 1049465172316979368) (lf 119861129461846)) (node (lf 121508719730837) (lf 14027399305) (lf 68726725247036) (lf 121508719730837)) (node (lf 11342766217) (lf 133605361361107) (lf 100065759117336) (lf 11342766217)) (node (lf 1466419) (lf 68725987057755) (lf 15369355310) (lf 1466419))) (node (node (lf 5570256915) (lf 4362592315) (lf 68727060930637) (lf 14630748250)) (node (lf 53328528793629) (lf 14698537163) (lf 3326251) (lf 53328528793629)) (node (lf 129204361732267) (lf 16443482325) (lf 10469507100) (lf 129204361732267)) (node (lf 12416622771) (lf 6376087639) (lf 128655075131446) (lf 12416622771)))) (node (node (node (lf 109962438312073) (lf 100617260679318) (lf 860261) (lf 14630469696)) (node (lf 48932092846103) (lf 11953940565911115726914) (lf 134156727894194) (lf 15436054630)) (node (lf 352291) (lf 423382350740111374) (lf 3211625) (lf 352291)) (node (lf 26941189316623) (lf 118211594469526) (lf 14630469662) (lf 26941189316623))) (node (node (lf 13758603405) (lf 33539064422427) (lf 127008828350631) (lf 16241279043)) (node (lf 50029859676187) (lf 126457663258823) (lf 13798700558169410289718) (lf 50029859676187)) (node (lf 127005338443943) (lf 62128917192721) (lf 9664200720) (lf 127005338443943)) (node (lf 35737416622097) (lf 423388948615282762) (lf 917539) (lf 35737416622097))) (node (node (lf 97317584773263) (lf 35738222026781) (lf 59380809154602) (lf 126458199326806)) (node (lf 8117414157133615939732) (lf 1663051) (lf 7919616062) (lf 8117414157133615939732)) (node (lf 15637815465) (lf 133055538430163) (lf 117657945423896) (lf 15637815465)) (node (lf 102816619602099) (lf 68725987057741) (lf 133052584837166) (lf 102816619602099))) (node (node (lf 117110136316053) (lf 4228341807) (lf 130307430383788) (lf 15704342624)) (node (lf 35736342749201) (lf 1679437) (lf 3178821) (lf 35736342749201)) (node (lf 12550791339) (lf 1761367) (lf 119857237147676) (lf 12550791339)) (node (lf 12685090997) (lf 6376054815) (lf 12482773050) (lf 12685090997)))) (node (node (node (lf 1663117) (lf 35737953542169) (lf 1908965) (lf 15435874368)) (node (lf 119307280507029) (lf 1876173) (lf 68727329415253) (lf 16241279088)) (node (lf 1417385) (lf 936862535504150670) (lf 3309941) (lf 1417385)) (node (lf 279249018239107086) (lf 53332287348761) (lf 15704342558) (lf 279249018239107086))) (node (node (lf 43432789811215) (lf 279255615845777434) (lf 127008761233574) (lf 13825212494)) (node (lf 50031738740763) (lf 7047094345) (lf 16443449529) (lf 50031738740763)) (node (lf 126455515512999) (lf 114912791199888) (lf 9664462864) (lf 126455515512999)) (node (lf 62126769446953) (lf 121510733439179) (lf 102266258800686) (lf 62126769446953))) (node (node (lf 7674566190327676371080) (lf 68723570860061) (lf 129758144512202) (lf 14362312790)) (node (lf 3468267126628559306774) (lf 12175328519691929477186) (lf 3326211) (lf 3468267126628559306774)) (node (lf 8560118009301034123400) (lf 6241853525) (lf 10201464856) (lf 8560118009301034123400)) (node (lf 102266796671155) (lf 121510666338508) (lf 12214362166) (lf 102266796671155))) (node (node (lf 17044108140563) (lf 4228243487) (lf 62129655382064) (lf 15435874405)) (node (lf 35736342732817) (lf 15906480331) (lf 3293509) (lf 35736342732817)) (node (lf 1053944579064430763) (lf 65426781003799) (lf 126454307012636) (lf 1053944579064430763)) (node (lf 1499191) (lf 436900847076114464) (lf 119859250413626) (lf 1499191))))) (node (node (node (node (lf 4764852231) (lf 101717107957927) (lf 106994141352965631956762658) (lf 128655343566906)) (node (lf 47832447049751) (lf 292768064666468384) (lf 531488535422451762) (lf 16241279077)) (node (lf 53330676293657) (lf 14832738445) (lf 3342675) (lf 53330676293657)) (node (lf 15906218155) (lf 119311441748167) (lf 11677319198) (lf 15906218155))) (node (node (lf 1663131) (lf 101717107875993) (lf 65427989127207) (lf 13825065027)) (node (lf 7969822190145161576596) (lf 56630151012359) (lf 1103514964915290292) (lf 7969822190145161576596)) (node (lf 1876149) (lf 53331750412365) (lf 3219847) (lf 1876149)) (node (lf 96768768688270) (lf 119311441764505) (lf 12482723875) (lf 96768768688270))) (node (node (lf 11745239183) (lf 103366643826858) (lf 15638257865) (lf 13825343566)) (node (lf 119859250954395) (lf 13490512009) (lf 68727262249052) (lf 119859250954395)) (node (lf 7046897705) (lf 102158438002440724053245970) (lf 9664692240) (lf 7046897705)) (node (lf 97318457409680) (lf 120960977551514) (lf 119858445107246) (lf 97318457409680))) (node (node (lf 1812127763) (lf 103916399599773) (lf 68727060930667) (lf 128657491050586)) (node (lf 18144022470681) (lf 14698520779) (lf 3195173) (lf 18144022470681)) (node (lf 10994736874783114616866) (lf 14295916693) (lf 95667980976156) (lf 10994736874783114616866)) (node (lf 4094107701) (lf 6510338135) (lf 12214640694) (lf 4094107701)))) (node (node (node (lf 110511187435657) (lf 101167352135846) (lf 133056343867619) (lf 548928)) (node (lf 14362542231) (lf 680003) (lf 134706483585203) (lf 128658296356966)) (node (lf 10805805200) (lf 44535523139599) (lf 3318163) (lf 10805805200)) (node (lf 15906349229) (lf 118761685926086) (lf 548894) (lf 15906349229))) (node (node (lf 11611021453) (lf 12416524441) (lf 128108608643271) (lf 15435874371)) (node (lf 1269787) (lf 127008023060679) (lf 7986798679) (lf 1269787)) (node (lf 56628540203047) (lf 62127843434513) (lf 95667175669776) (lf 56628540203047)) (node (lf 35737416622125) (lf 14564368537) (lf 14630469667) (lf 35737416622125))) (node (node (lf 113261375783055) (lf 1548349) (lf 1925227) (lf 14362083414)) (node (lf 121508719730829) (lf 15638143177) (lf 974943) (lf 121508719730829)) (node (lf 15637749927) (lf 133605361377491) (lf 102264782405656) (lf 15637749927)) (node (lf 32439284441139) (lf 53332555816989) (lf 126455514972206) (lf 32439284441139))) (node (node (lf 46730922074131) (lf 4362592311) (lf 130307900154029) (lf 827488)) (node (lf 18144022437905) (lf 15772278987) (lf 3309875) (lf 18144022437905)) (node (lf 12550774955) (lf 14832803989) (lf 10469531676) (lf 12550774955)) (node (lf 12685058227) (lf 6376087631) (lf 12214730806) (lf 12685058227)))) (node (node (node (lf 1171597) (lf 1515577) (lf 893029) (lf 786496)) (node (lf 3246771085906328846344) (lf 1679561) (lf 134156727763122) (lf 15704391786)) (node (lf 417827) (lf 423381800648753166) (lf 3309929) (lf 417827)) (node (lf 279249568330498086) (lf 1777753) (lf 786462) (lf 279249568330498086))) (node (node (lf 112710479126669) (lf 279256166205636650) (lf 127558852821190) (lf 1015875)) (node (lf 50031738724379) (lf 126458200129735) (lf 2007273) (lf 50031738724379)) (node (lf 127005875314855) (lf 114912858316945) (lf 113259361976336) (lf 127005875314855)) (node (lf 62126769446959) (lf 423388948615282714) (lf 16241279011) (lf 62126769446959))) (node (node (lf 114910844559497) (lf 68723839311931) (lf 58830449360938) (lf 128657222615126)) (node (lf 8117414157133615939724) (lf 58829174317131) (lf 3162371) (lf 8117414157133615939724)) (node (lf 12416524425) (lf 133055538446547) (lf 119856968712216) (lf 12416524425)) (node (lf 133602945179827) (lf 68725987057693) (lf 11677958190) (lf 133602945179827))) (node (node (lf 116560313385109) (lf 4228341791) (lf 62129454063665) (lf 917600)) (node (lf 53328528793617) (lf 6241755211) (lf 3195205) (lf 53328528793617)) (node (lf 129205167055019) (lf 65426915254355) (lf 10469769244) (lf 129205167055019)) (node (lf 12685058197) (lf 6375989279) (lf 12482797626) (lf 12685058197)))) (node (node (node (lf 1269903) (lf 35737953443865) (lf 1941733) (lf 15704342592)) (node (lf 88520954929289) (lf 1876181) (lf 68727329415221) (lf 1015920)) (node (lf 1482921) (lf 114363102478478) (lf 3162487) (lf 1482921)) (node (lf 97318524510375) (lf 53332287332377) (lf 917534) (lf 97318524510375))) (node (node (lf 43433863553039) (lf 103916399648939) (lf 1908841) (lf 13825253454)) (node (lf 12550643867) (lf 7047159881) (lf 1908953) (lf 12550643867)) (node (lf 126456052383911) (lf 114912791167120) (lf 126453501706256) (lf 126456052383911)) (node (lf 62126769446929) (lf 121510733439131) (lf 11677466670) (lf 62126769446929))) (node (node (lf 7674638247921714299016) (lf 68723839311925) (lf 129758144512170) (lf 14630518874)) (node (lf 3468267126628559306766) (lf 120410416455883) (lf 3350935) (lf 3468267126628559306766)) (node (lf 1400875) (lf 7852466261) (lf 133051108442136) (lf 1400875)) (node (lf 133053122248883) (lf 121510666338460) (lf 113261912113206) (lf 133053122248883))) (node (node (lf 17044108140551) (lf 35738222010417) (lf 62129386946608) (lf 15436914790)) (node (lf 53328528777233) (lf 14832771277) (lf 3342661) (lf 53328528777233)) (node (lf 4094009387) (lf 65426780905495) (lf 128653330300956) (lf 4094009387)) (node (lf 65424767508519) (lf 436900846807679008) (lf 12483035194) (lf 65424767508519))))) (node (node (node (node (lf 2617434119) (lf 101717107957911) (lf 106994141370980030466244642) (lf 12483166266)) (node (lf 84023517546404981246148614) (lf 292768064398032928) (lf 531487984525656114) (lf 16242221170)) (node (lf 53330676293649) (lf 15906480269) (lf 3178841) (lf 53330676293649)) (node (lf 12685025453) (lf 119311441748119) (lf 12214255646) (lf 12685025453))) (node (node (lf 1663147) (lf 12416639145) (lf 65427854876711) (lf 14362001475)) (node (lf 7969822186296669536392) (lf 98531217821732469624815622) (lf 7986896999) (lf 7969822186296669536392)) (node (lf 125356406571176) (lf 53331750412361) (lf 83572547584016) (lf 125356406571176)) (node (lf 96768768655502) (lf 14564384969) (lf 524323) (lf 96768768655502))) (node (node (lf 13892722831) (lf 103366643826842) (lf 15638257833) (lf 133054732320846)) (node (lf 121508719730843) (lf 14564335817) (lf 68727262249020) (lf 121508719730843)) (node (lf 11879653543) (lf 120410953392339) (lf 10200793112) (lf 11879653543)) (node (lf 97318457376912) (lf 120410617757850) (lf 11677728814) (lf 97318457376912))) (node (node (lf 5570224147) (lf 103916332548268) (lf 62129722712141) (lf 14630649946)) (node (lf 18144022470673) (lf 15772262603) (lf 3309861) (lf 18144022470673)) (node (lf 102816082665643) (lf 14832836821) (lf 100066027552796) (lf 102816082665643)) (node (lf 7852204085) (lf 6510338127) (lf 15369420854) (lf 7852204085)))) (node (node (node (lf 109961364504713) (lf 101167352135830) (lf 133056612303075) (lf 13825065024)) (node (lf 14362787991) (lf 811075) (lf 133605898215603) (lf 15435956326)) (node (lf 10805772432) (lf 423382350740144198) (lf 3309923) (lf 10805772432)) (node (lf 15906218125) (lf 118761685926038) (lf 13825064990) (lf 15906218125))) (node (node (lf 13758505101) (lf 833265998702641304) (lf 128108608643239) (lf 15704342595)) (node (lf 17044376608787) (lf 127008023109831) (lf 7986798647) (lf 17044376608787)) (node (lf 56628003266567) (lf 62128917192781) (lf 100065222246416) (lf 56628003266567)) (node (lf 35737416622121) (lf 14564270233) (lf 786467) (lf 35737416622121))) (node (node (lf 1187857) (lf 35738222026805) (lf 59380809351242) (lf 14362124374)) (node (lf 6936696433977169445004) (lf 15638012041) (lf 974911) (lf 6936696433977169445004)) (node (lf 12416589993) (lf 119861130461395) (lf 10201071640) (lf 12416589993)) (node (lf 32439284424723) (lf 68725718605853) (lf 128654538260526) (lf 32439284424723))) (node (node (lf 99516339658901) (lf 4362592303) (lf 130307833233612) (lf 1876064)) (node (lf 35736342749209) (lf 15772377291) (lf 3211577) (lf 35736342749209)) (node (lf 129205167038635) (lf 16443416725) (lf 113260167282716) (lf 129205167038635)) (node (lf 12148170901) (lf 6376087583) (lf 133053121708086) (lf 12148170901)))) (node (node (node (lf 1269901) (lf 35737953558581) (lf 958565) (lf 827456)) (node (lf 84122774184073) (lf 1745097) (lf 133605831098546) (lf 133056611369066)) (node (lf 811043) (lf 113813078204559) (lf 3342697) (lf 811043)) (node (lf 279249568330498062) (lf 53332287348821) (lf 1875998) (lf 279249568330498062))) (node (node (lf 1171471) (lf 279256166205636634) (lf 127558852821158) (lf 117661569302606)) (node (lf 32437673615379) (lf 1646665) (lf 2007257) (lf 32437673615379)) (node (lf 127005875364007) (lf 114912858284177) (lf 117657408552976) (lf 127005875364007)) (node (lf 62125695688721) (lf 423388948615217178) (lf 1015843) (lf 62125695688721))) (node (node (lf 114910844690577) (lf 68723570860085) (lf 130307900334283) (lf 14362214486)) (node (lf 8117414155484147122316) (lf 58829979639883) (lf 3187075) (lf 8117414155484147122316)) (node (lf 15637881001) (lf 1744981) (lf 10201333784) (lf 15637881001)) (node (lf 133603213615283) (lf 121510733455517) (lf 102266795671606) (lf 133603213615283))) (node (node (lf 116560313417877) (lf 4228309039) (lf 62129655578704) (lf 16241279072)) (node (lf 53330676293663) (lf 14027432139) (lf 3227973) (lf 53330676293663)) (node (lf 15772016811) (lf 65426915254343) (lf 10469810204) (lf 15772016811)) (node (lf 16443220149) (lf 436900847076180048) (lf 113262180548666) (lf 16443220149)))) (node (node (node (lf 1400975) (lf 11511025036863824265240) (lf 2007269) (lf 917568)) (node (lf 101715631349911) (lf 125358554317000) (lf 13724904574675183108148) (lf 16241361010)) (node (lf 1876137) (lf 114363102445710) (lf 3252619) (lf 1876137)) (node (lf 96218744414351) (lf 53332287234073) (lf 16241279006) (lf 96218744414351))) (node (node (lf 25840603750407) (lf 103916399648923) (lf 62129454243913) (lf 15369617486)) (node (lf 14698127515) (lf 14027399367) (lf 1908921) (lf 14698127515)) (node (lf 126456052433063) (lf 114912656949392) (lf 128652524994576) (lf 126456052433063)) (node (lf 97318524526737) (lf 120960977617098) (lf 11677491246) (lf 97318524526737))) (node (node (lf 7674638256168252850316) (lf 68723839311917) (lf 129758144315562) (lf 14630559834)) (node (lf 3468267126628559273998) (lf 129206509478091) (lf 3293449) (lf 3468267126628559273998)) (node (lf 58827026571307) (lf 14564368595) (lf 10201563160) (lf 58827026571307)) (node (lf 133053390684339) (lf 121510666272924) (lf 117659958689846) (lf 133053390684339))) (node (node (lf 30238650343447) (lf 35737953509409) (lf 1990771) (lf 15705350250)) (node (lf 53330676293661) (lf 15906513101) (lf 3342663) (lf 53330676293661)) (node (lf 11879686315) (lf 4353854988144777773126) (lf 10469900316) (lf 11879686315)) (node (lf 65424767508503) (lf 1859683) (lf 12483076154) (lf 65424767508503))))) (node (node (node (node (lf 9740205152083120300038) (lf 101717107859607) (lf 133606435250403) (lf 133053390143546)) (node (lf 118209782161559) (lf 581699) (lf 134706483716307) (lf 1015909)) (node (lf 88521223381137) (lf 8707854109071898132620) (lf 3211609) (lf 88521223381137)) (node (lf 15906250925) (lf 119311441649815) (lf 12482723870) (lf 15906250925))) (node (node (lf 909820593553129612) (lf 12416639129) (lf 531481937547378726) (lf 14630469699)) (node (lf 7969822190145161576584) (lf 118211393167559) (lf 7986896983) (lf 7969822190145161576584)) (node (lf 1368103) (lf 62128917192783) (lf 85771570872336) (lf 1368103)) (node (lf 96218677297294) (lf 119311441666201) (lf 13825064995) (lf 96218677297294))) (node (node (lf 113811198713999) (lf 103366643761306) (lf 15638012073) (lf 13825441870)) (node (lf 121508719763613) (lf 15638077641) (lf 68727262117948) (lf 121508719763613)) (node (lf 12416524455) (lf 133605092925651) (lf 95667712540696) (lf 12416524455)) (node (lf 97318323159184) (lf 1810525) (lf 11677769774) (lf 97318323159184))) (node (node (lf 3422773267) (lf 103915929829532) (lf 62129722712109) (lf 133055537627226)) (node (lf 35736342749213) (lf 129207314800843) (lf 3326245) (lf 35736342749213)) (node (lf 11745468587) (lf 16443449557) (lf 102265050841116) (lf 11745468587)) (node (lf 7852236853) (lf 6510338079) (lf 126456051843126) (lf 7852236853)))) (node (node (node (lf 109962438246537) (lf 101167352037526) (lf 827491) (lf 14362001472)) (node (lf 1253401) (lf 696393) (lf 134156727894226) (lf 133056342933606)) (node (lf 319523) (lf 423382350740144142) (lf 3342691) (lf 319523)) (node (lf 1433647) (lf 118761685827734) (lf 14362001438) (lf 1433647))) (node (node (lf 11611119757) (lf 1531963) (lf 128108608413863) (lf 917571)) (node (lf 32437673631771) (lf 117661570236615) (lf 7986667575) (lf 32437673631771)) (node (lf 100617059377319) (lf 62128917192777) (lf 102264245534736) (lf 100617059377319)) (node (lf 62125695688745) (lf 1794139) (lf 15435874339) (lf 62125695688745))) (node (node (lf 88520417992841) (lf 35738222026797) (lf 59380809351210) (lf 15369683030)) (node (lf 8117288054694580748428) (lf 8560262142083443769480) (lf 778303) (lf 8117288054694580748428)) (node (lf 11879653513) (lf 133055269994707) (lf 113259898847256) (lf 11879653513)) (node (lf 92487031319405306755432466) (lf 68725987057749) (lf 11677859886) (lf 92487031319405306755432466))) (node (node (lf 117108525703317) (lf 4362592287) (lf 130307833233580) (lf 15435874400)) (node (lf 53328528793625) (lf 1053962173398221003) (lf 3350935) (lf 53328528793625)) (node (lf 15772000427) (lf 9003002018649834406036) (lf 117658213859356) (lf 15772000427)) (node (lf 16443154611) (lf 6376054863) (lf 12214829110) (lf 16443154611)))) (node (node (node (lf 1400973) (lf 35737953558553) (lf 1876195) (lf 1876032)) (node (lf 101715094462613) (lf 1745101) (lf 2007157) (lf 15704490090)) (node (lf 10773348927599370633250) (lf 114363102478534) (lf 3285391) (lf 10773348927599370633250)) (node (lf 279249568330465294) (lf 53332287348809) (lf 15435874334) (lf 279249568330465294))) (node (node (lf 25840603766799) (lf 279256166205571098) (lf 127558852591782) (lf 119860592590926)) (node (lf 50029859659795) (lf 5973286983) (lf 2007225) (lf 50029859659795)) (node (lf 100067236446375) (lf 114912791199944) (lf 119856431841296) (lf 100067236446375)) (node (lf 62126769446957) (lf 423388398255423514) (lf 100067235512366) (lf 62126769446957))) (node (node (lf 6493974569610265067656) (lf 68723570860077) (lf 130307900334251) (lf 133055269191766)) (node (lf 8117414157133615890572) (lf 12175328513094859710530) (lf 3293443) (lf 8117414157133615890572)) (node (lf 15637749897) (lf 6241820755) (lf 126454038577176) (lf 15637749897)) (node (lf 133603213631667) (lf 121510733389981) (lf 12214337590) (lf 133603213631667))) (node (node (lf 1237015) (lf 4228309023) (lf 62129655578672) (lf 1015904)) (node (lf 53328528777241) (lf 14832738507) (lf 3260741) (lf 53328528777241)) (node (lf 15772115115) (lf 65426915254295) (lf 15369207836) (lf 15772115115)) (node (lf 9002857885867424759956) (lf 436900847076180000) (lf 117660227125306) (lf 9002857885867424759956)))) (node (node (node (lf 1663119) (lf 101717107974297) (lf 1892455) (lf 16241279040)) (node (lf 119307817394327) (lf 1630279) (lf 16443662549) (lf 119307817394327)) (node (lf 1482925) (lf 113813011087502) (lf 3342711) (lf 1482925)) (node (lf 792729753094504590) (lf 12691760790363645214744) (lf 1015838) (lf 792729753094504590))) (node (node (lf 43432789794823) (lf 102816351084699) (lf 62129454243881) (lf 126457662455886)) (node (lf 120409073885339) (lf 14564270279) (lf 15638143161) (lf 120409073885339)) (node (lf 1384489) (lf 1728595) (lf 9664593936) (lf 1384489)) (node (lf 97318524493969) (lf 990912328639266970) (lf 113261375242286) (lf 97318524493969))) (node (node (lf 7674638256168252850312) (lf 68723839311901) (lf 129207784521898) (lf 15369715802)) (node (lf 3468267126078467915790) (lf 13893214411) (lf 3162391) (lf 3468267126078467915790)) (node (lf 58827831877675) (lf 14832804051) (lf 10469228572) (lf 58827831877675)) (node (lf 1482805) (lf 121510263619740) (lf 119858981978166) (lf 1482805))) (node (node (lf 47830836387863) (lf 292768064666533936) (lf 65428794531939) (lf 917605)) (node (lf 35736342700049) (lf 14027432077) (lf 3162443) (lf 35736342700049)) (node (lf 12684992683) (lf 3468384250458863616022) (lf 133051376877596) (lf 12684992683)) (node (lf 65424633258023) (lf 63229100089443) (lf 15369453626) (lf 65424633258023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x171234fc34b0715 0x16ea350c539036a 0x14c2351c1b50376 0x1a8e351852b0366) (w 0x1a9619383e50619 0xc6a353c2c50539 0x362354c31f057a 0x7418d46ab8172)) (q (w 0x1abe199831a8d5b 0x2e42fd46b1808e 0x1ad620384328d67 0x16da1d3c3a70539) (w 0xfea35bc26d04d6 0x37235cc0f507ce 0xcc429d46bb84de 0xcc429446bd8d1a))) (q (q (w 0x51c10646bf8b36 0x1b0e17383bc8d83 0xef2362c2130419 0xbd435346c78696) (w 0xa72365c31d0d93 0xc72366c2a705be 0xcd414e46cf803e 0xc1c14e46d18666)) (q (w 0xc7c35482b28da7 0x1b5e0b981a68dab 0xa1236cc1d70419 0x1dc10646db8366) (w 0xcc408083fa8dbb 0x175c13b85888203 0x1b8605c80da8dbf 0x1b2c18f46e381ea)))) (q (q (q (w 0xc7c00d83c28d97 0xf841f385908dcb 0x196c1f685928dcf 0x5840ca46e78dce) (w 0x3d407885388dd3 0x9b413485b88dd7 0x192415686608ddb 0x1bc60d981928ddf)) (q (w 0x1bce15e82c5071d 0x1bd60d1801f08b9 0xa0237bc1e903b1 0x4d421a46f984a6) (w 0x1bf613782828df7 0x17e237fc2690505 0x13ea380c0bb017a 0x1c0e273829109b6))) (q (q (w 0xe9a382c2ad062d 0xfc431a43a78746 0xfbc2c747078b1a 0x8d2383c70707e6) (w 0x9cc2c447098392 0x12bc2eb470b84d2 0x12bc2c7470d8c1e 0x59c0d1470f8b0a)) (q (w 0x1c4e25785ee8e23 0x49238ac1350421 0x13c414847178c9e 0x1a2634481248e33) (w 0x136e08b84db09cd 0x5c4273c049034d 0x1c7600d81a68e37 0x59412382430406))))) (q (q (q (q (w 0x1c8617483c28e3f 0x164a391c26b0b09 0x1242392c3f107c6 0x1ca620b8727883a) (w 0x914395c0210485 0x1cbe0b981a08e5b 0x1172398c2750b75 0x129c30f473382e6)) (q (w 0x101c22d47358c1e 0x1ce6156831c8e6f 0x1d239dc2a70639 0x7ce0f9836b0192) (w 0x1cf618e801f062d 0x1cfe2c182730b71 0x1cfc13c82710b0d 0x1d0617483bc84e3))) (q (q (w 0x69a3a1c135086d 0x1d1e0128745826a 0x12418e831b0566 0x94c12885808e93) (w 0x1c6e38d85868e97 0x1d362c4826d0b05 0x1d3413782790b75 0x192c1f3858e8e9b)) (q (w 0xf9c2cb47258e4a 0xffc2cc474f8cde 0xffc33847518b3a 0x1d4e3a883e70cea) (w 0x1d562ca83e70cd9 0x1243abc1710345 0x1d6e13c81968eb3 0x1d7625584a50cad)))) (q (q (q (w 0x1d7e011845d0819 0x15cc33b83cd0cb5 0x5fc0c5845c8ec3 0x106c17e84708ec7) (w 0xa5414b833c8ecb 0x1da612f82808ecf 0x1dae00b801d00ad 0x1db60f481f10489)) (q (w 0x6623b7c2590991 0x1484269477182c2 0x45c00084e10ee7 0x23bbc15d0eeb) (w 0x1322269c4d509a6 0xd7c1ef44d588c6 0x1dee0d482848ef3 0x1df62f083e50bb5))) (q (q (w 0x102a3bfc3c70985 0x8c22f440b882e 0xb9c18f47818042 0x117423084c88f07) (w 0x7400f845e8f0b 0xf941f3858c8f0f 0x18e41f985928f13 0x1b9c17387898f12)) (q (w 0x1e360d984788f17 0x1e3e2f083e70b09 0x6523c8c46108f1 0x1e4e26785c50d42) (w 0x160a3cac12b032d 0x16623cbc5c507ce 0x68a3ccc67107ce 0x68a3cdc17f030a)))))) (q (q (q (q (q (w 0x148427f479d828a 0x1e7e17383c489ff 0x1e862e781b10a7d 0x1e823d1c18f0366) (w 0xa9c1c747a18d46 0x1e9e1a583c48f4b 0x4e23d4c46308f1 0xab418f46c18d82)) (q (w 0x1eb600d831a8f57 0x1ebe2c483e70c25 0xa723d8c2590ad1 0x1bcc1c687b386ca) (w 0x940d146f385f6 0x1ede17b83c08f6b 0x70a3dcc1610be1 0x9220e1c1c50232))) (q (q (w 0x8c1e041c58392 0xd2c3dec3bd0f77 0x1f0601183bc8f7f 0x4e23e1c46308e9) (w 0x1b0410847c5828e 0x43b984f08d83 0x7343ba44f18522 0x75c10841cb8396)) (q (w 0x1dce0da8196839b 0x45a3e3c1d70491 0xcac23c47038e06 0x1f2e24b84c68f93) (w 0x1f362e083e90b85 0x10223e7c3cd0991 0xf942e24409882e 0xafc15747d18b7e)))) (q (q (q (w 0xf6c14b83dc8fa7 0xf7619883fa87b7 0xe323eac023063d 0xda424747d78696) (w 0x1f6e1a483c10fb3 0xc5a3eec2510dfd 0xc0c02d47df85ce 0x1edc1e247e185f6)) (q (w 0xfc403f80d88f6f 0x1f960eb84948fc7 0x10da3f3c3e109a1 0x13423f4c2c7057a) (w 0xe1c1b747eb8d6e 0xc9c187436f8712 0x1136231844c8fdb 0x1fbe0a982c30021))) (q (q (w 0x1fc605c827301b1 0xed23f9c0b90769 0x114a3fac2d50162 0x7d412147f785aa) (w 0xe406d47f983de 0x9cc05780d88ff7 0x1ffe00880608ffb 0xed2400c2ad0721)) (q (w 0x1e740d348038792 0x1eb601187ac8f3b 0x1242402c4a709a1 0xcbc23a480783ae) (w 0xf242614809887a 0xe4194830e9017 0x203e01c80dc901b 0x362408c0390d75))))) (q (q (q (q (w 0x9a409c2770106 0x5dc3e348158052 0x20661e483f6902f 0x158a40dc1450271) (w 0x13141e6824b01aa 0xf4c1fb481d8986 0x160c3f885b8903f 0x13ee27d82909043)) (q (w 0x130423881190891 0xe84249838d040a 0x2082411c297093e 0x1224105482181de) (w 0x208e2e48822904b 0x1bdc08d84490981 0x28402b482783b2 0x6c116833d013a))) (q (q (w 0x112412384c10f5a 0x4640c3818b031a 0x115c41381d508e2 0xe842478493071a) (w 0xa0204ec297093e 0x372116c2530206 0xc841fc4827806a 0x208c2e4809c9053)) (q (w 0xa5c022833c813b 0x208e1598317063e 0x174c415c3c907e9 0x274411482d8642) (w 0x16ec1f587ea813b 0x20be1d0838a9047 0x208e2e584ab1045 0x20c62dd86ed09a1)))) (q (q (q (w 0x75c2e584ab07d6 0x208e24f84931046 0x1702419c1d71061 0x16fc158882f1046) (w 0x8d204ec5c3013a 0x16e4138882384b2 0x158c05581c90182 0xda42e98493017a)) (q (w 0x27604e83c5077a 0x20be1c582eb0561 0x207600c80231039 0xdb424b84610b86) (w 0x115424785d306d2 0xfda04ec09d05da 0x89c26044558206 0x20de3f585ba906b))) (q (q (w 0x20da41cc4971015 0x90c2dc48339066 0x20f60c184709077 0x118441e881d08bd) (w 0xdb424b85c9052e 0x101c24785d306d2 0x1f6a40ec5c3013a 0x123c1b4881d0f82)) (q (w 0xe2a04ec09d080e 0x125c26147c18562 0x20f635b85ba903b 0x172c2db84ad106d) (w 0x20fe1598316906f 0x14ac19880f307f1 0xf8418d80450b06 0x9c407786aa9083))))))) (q (q (q (q (q (q (w 0xea403b85470b06 0x16e41f0838b0722 0x12ac41846ab8562 0x75c42086ab0b82) (w 0xf842e585cf106e 0x207424946ab8792 0xbf417c84610d56 0x27414e85d30792)) (q (w 0xc9c23c46ab8b92 0x21061c983f49063 0x82a421c43b08e9 0x1aac2e248458272) (w 0x1aac1de85c28d57 0x27414e830105f2 0x5dc0ec46ab8b92 0x49422284350266))) (q (q (w 0x123c24a845f03de 0xbe423586ab080e 0x2762e4809d053a 0x9a4235c2530465) (w 0x16e40ad85bb0d57 0x72424681d708be 0x2e41d94847813a 0x92c129883a9093)) (q (w 0x20e424884570992 0xf2441b88470b76 0x17141f084610ba6 0x1bb60eb86ec88af) (w 0xec241bc3e10761 0x115c16885d30792 0x171404e833f07c2 0xdf61f1837c88af)))) (q (q (q (w 0xf0c243802108bd 0xd2414e82f90602 0x27422b85c30b92 0x16ec1f187ea890f) (w 0xd2c2e085cb0956 0x27422b85c30b8a 0x151c1c98487106a 0xdf423a843b0732)) (q (w 0x16fc19382a1067e 0x171417c82fd107e 0x17241a4829d0b9e 0x170c1a585c10956) (w 0x11842e5809d08ae 0xdf6158838e8543 0x1bda22bc74d09a1 0x117a243c4c10406))) (q (q (w 0x11c41d8818305a2 0x4cc21a47eb852e 0x124241cc445106b 0xf0a41dc4a103a6) (w 0x202c2e1883f8042 0x174c17c830108be 0x172424b8361053a 0xa84203809d08c2)) (q (w 0xe0c0bb84869017 0x11d421d8433086a 0x1c1422f85bf064e 0xa741a682f905fa) (w 0x202c24884610b92 0x1fac04e82a1080e 0x17241d783e10792 0xa84203809d067e))))) (q (q (q (q (w 0x20fc22f43838b9e 0xd2414e82f90602 0xa841c185c3080e 0x17142e4809d0ba6) (w 0xa8627a8290813b 0x117a1c1c2af0865 0x20da243c2eb0d5a 0x2ac1d944f58792)) (q (w 0xc9c42087c08fd7 0x20ae1f0882a9017 0x20aa41bc10307f5 0x20b418d482b864e) (w 0xb7422e83e1003a 0x160c4108546905b 0x11741f0808702ee 0x1f9a410c07705ba))) (q (q (w 0x20842db883d095a 0x2744168393071a 0x20ac2df48218b96 0x174c3e083930b9e) (w 0x20862e4829d1042 0x1eb42df87d11015 0xb841de83c705f6 0xa7441085c30f6e)) (q (w 0x1f462e285cf0b92 0x8e225cc4b90419 0x52c224480b8172 0x172c25584569043) (w 0x115e3e885c107c6 0x1f4625081d30925 0xa4222bc4570b89 0x3d42c144f989f2)))) (q (q (q (w 0x1ab6356845c9057 0x202a416c3c907f1 0x56c2dc858304e2 0xe84417845d02ee) (w 0x1bb441e42718392 0x1f3441946ed89a2 0x172c2e084ab075e 0x127c249809d04e2)) (q (w 0x3041e2427188ae 0x20ce01083c48f9b 0x20be1d0882f08ba 0x12ac24f86ed0925) (w 0x16ec41785c107c6 0x27413885c30b8a 0x1162138c4570b96 0x115e22d83e3804a))) (q (q (w 0xf8a376c2ad0715 0x9c41f1c737080e 0x85c1424271813a 0x128e20e84a2905f) (w 0x11c2224c4190891 0x106c23644718836 0x11be20d846e88db 0xa920b1c11102c5)) (q (w 0xa2416c42a5850e 0xb5e14482d685b3 0x1272220c4110881 0x44c0e7449d882a) (w 0xd0e1458342839f 0x1002201c1150805 0x4542024401822a 0x10161f687f0822b)))))) (q (q (q (q (q (w 0x1b8a401c3e11005 0x4443bb46e387ce 0x1dde1f283fa8223 0x20623fdc3f30ff5) (w 0xf9c06c481987c2 0x20fe1f083b2907b 0x2116c2690459 0x1364000426989ae)) (q (w 0x135e27081168003 0x45a26cc4e3022d 0x13cc148411789ca 0xa4627b829089c3) (w 0x12c2271c51f0961 0x148426f44b18a36 0x12c629084b089bf 0x138226cc52309b1))) (q (q (w 0x147415044e18a46 0xa4628b82908543 0x9a226ec50b09b9 0x142c27c42698a16) (w 0x13a627784e889cb 0x100a000c4ef0001 0xa342004403851a 0x45614681148803)) (q (w 0x1002201c40f0805 0x103c08a4401881e 0x103620b840c822b 0x1b8a207c3f11025) (w 0xf943f644ef84e6 0x13de1f687f289e7 0x1fea27cc0210ebd 0x81437b450b81e6)))) (q (q (q (w 0x146e16a83b08a2f 0x1bfa118c23108a1 0x9a4275451d84a6 0x147e16f831a89d7) (w 0x1252290c35f0fb1 0x1132291c49106c2 0xff422646e385aa 0x1d7e12e84da8def)) (q (w 0x1fd23e7c2590f9d 0x75c39647d9879a 0x1fce19f84928fdb 0x372362c1c90d89) (w 0x60c23847f58106 0xe3a409c45f0ff7 0x774105484180ee 0x212e1a287bc908f))) (q (q (w 0xc32426c2e90635 0x1fc06e484f85aa 0x214e25284d090a3 0x2ac1e148558b96) (w 0x2ac207485785a2 0x2c41e683b2881f 0x216e03980d690b3 0x146a147c28f0685)) (q (w 0xc1524343867e 0x217619f83b0854b 0xec414f833f0715 0xd441c5485f8d4a) (w 0x218e1fe848290c3 0x21962dd882b07ed 0xc32433c2ab0865 0x16ea152c30f054a))))) (q (q (q (q (w 0x101c22c48699056 0x21b6043838e90d7 0xbb4437c0bd0785 0x145626d851490e3) (w 0xa543d380bd07bd 0xd2c13882ed0526 0x21ce05e87a684e3 0x21d606082ed0785)) (q (w 0x11c243bc17708bd 0x117c04e81830526 0x10d204ec40710d6 0xfea43cc4390582) (w 0x84c140487b864e 0x91c0f581da90fb 0xb44352487f8492 0x220e05d82469103))) (q (q (w 0x2ac384488582ee 0x82a443c3c10926 0x1d4054488983ae 0x222e1e983f880eb) (w 0x22361eb83d50539 0x116422f83010ff5 0x223e19383f88ff7 0x10d2448c88b0ac5)) (q (w 0x7a40ee4893826e 0x173a44ac211041e 0xe941c74897864e 0xd7436448998556) (w 0xe941d0829c8d93 0x227622184329137 0x2242433c44310cd 0xc9c2e182ed10de)))) (q (q (q (w 0x173c2dd80f50b8a 0x227e2e985830b8a 0x228621982bf0705 0x228e1d683ab0539) (w 0x1a9e1b282fb0d4d 0xf1c1fc80f50b75 0x1714452c5cf064e 0x21ba44fc583113e)) (q (w 0x3d444888a785c6 0x212c43385bb053a 0xc9c26884a70b82 0x174c2e885c90b9e) (w 0x1dde1c987769097 0x174442a840d1095 0x227c2c185c50b86 0x224644b83f49097))) (q (q (w 0x160c2e288a51095 0x76e0ed82429097 0xc9c44fc82b07f1 0xf242e788a58b76) (w 0x171442588a98ba6 0x22ae0fa84a29097 0x1f0a456c009014d 0x1242457c5cf064e)) (q (w 0x9c43df44b98972 0x172c176809c84e3 0x170c13885c10956 0x9c642585c51152) (w 0x2242454c8a90b89 0x20f2448c5c50726 0x225c3bb48b180ee 0xea42a3858301de)))))))) (q (q (q (q (q (q (q (w 0x171419388428eef 0x210e13885cd08c6 0x2f41e182d10899 0xc2442188a107fa) (w 0x170425585cb0b9a 0xf1c1e985630eee 0x9c445485c31122 0x1dde2e985cf0b8a)) (q (w 0x2292421c89f0b75 0xa723dfc7bf078e 0x1efc2e7489185f6 0x16ec1cc88368f7f) (w 0x22ba2a3c2270a8e 0x75c12248378876 0x118c3bf87bc912f 0x16e23bfc4970b9a))) (q (q (w 0x131412582530e5a 0x125c2dd877f0916 0xc9c23185470982 0x170425785b7106e) (w 0x17342e9884b0f7e 0x22a42e187770b9e 0x124a138c5c504e2 0x13422a3c4a103aa)) (q (w 0xd34247427184e2 0x1dde0eb88448b73 0x11223bfc40710cd 0xab421947bf82a2) (w 0x212e022831e906f 0x227e1b483610d85 0x1c12450c0450635 0x229615686cf8d9e)))) (q (q (q (w 0x20ac42a85c51052 0x16ec2e282710b7e 0x20142e048298ba2 0x912414c5d11052) (w 0x22341e1482b83ea 0xa54153886090ab 0x22be3d683c29153 0x22ce0db81b909b5)) (q (w 0x171245ac3850981 0x146424e486590ca 0xbdc3d9449d89ca 0x229419088428a33) (w 0x276175809c914b 0x100c22682d11141 0xcb429584e50a1a 0x171c42183210662))) (q (q (w 0xe5c20f847d0b7a 0x16fc45285c1072a 0x2742e685d304e2 0x27613885bf0b9e) (w 0x79e0f3835b0939 0xc6a1adc2c1062d 0x173602285c785d6 0xfe419083310a56)) (q (w 0x127c247484390d2 0xc7245bc347114b 0x14ac022831b0d9a 0x21a41fc83210662) (w 0x79c261452b8b92 0x22dc29541e78992 0x12ac2e088430812 0x16fc26885cb0b9e))))) (q (q (q (q (w 0x20a4432809d04e2 0xb74357409d8b8a 0x17260f581d88a57 0x1c822e5c8a70539) (w 0xf4c2b183c7017a 0x2742e983c90b86 0x27613885bf0b8a 0x2272138c35d06a1)) (q (w 0xbf414e45638552 0x171617486a88b7f 0x1a7a2e7c3410701 0xd041d845d3854e) (w 0x1b36193847a8d5f 0x1612390c15b089d 0xf242f7482981ea 0x21960b882469087))) (q (q (w 0x1344188837507f5 0x1df443d437587de 0xe4c1fd43ef8bb6 0x9223bec3e5071a) (w 0x101c22f486982e6 0x229e0dd8282913b 0x22e613182610249 0x245dc1b30505)) (q (w 0x2dc13448bd816a 0x6ac0d68116917f 0x230e07382829183 0x231612381eb0491) (w 0x123a463c3cb107d 0x9a1b3c36706ba 0x5cc12348c982ea 0xd9e20383669197)))) (q (q (q (w 0xd32466c049063d 0x4ec0d348cf86ba 0x101c40948d18f3a 0x1284248481390d6) (w 0xb4c22848d383aa 0x114609881a085a7 0xed22e7c4a70b9d 0xaa414e43b585aa)) (q (w 0xe2400d83c491ab 0x1e2418a87250dce 0x1ebc3d0827e91af 0x7a40ee82470496) (w 0x1e3c10782110426 0x1243d387970256 0x133c00e80450036 0x1d3c18a81270dce))) (q (q (w 0x235c3928789055a 0xab400d831e862b 0x157a3c7c7890e4a 0x13543cc40fb81f6) (w 0x842c382590f0a 0x22342cf855f0182 0x166c1de83c5078e 0x1c94373829d068a)) (q (w 0x1b9c3c482e90eaa 0x1e163c48333066a 0x1e2246bc161089d 0x65a3c2c7851142) (w 0xba43c248a1824e 0xefa3c2c6e70f12 0xc5c18f86a70036 0x1e243aa88d985d2)))))) (q (q (q (q (q (w 0x236e392838b0dce 0x57c24d84990e05 0x10f4265844f0902 0xc54214415f887e) (w 0x10f60dd87a8862b 0x14a42c983310f5e 0x1e642cd859f0f0a 0x121e17e84868903)) (q (w 0x1c943aa82a7053a 0x12663c5878908b2 0x60c24c87650fbd 0xd14205845908be) (w 0x1b9c3c487250696 0x1a9c1c5449b8f16 0x1dba381c6c30fbe 0x30422e858708c2))) (q (q (w 0x1e2c1e283c70042 0x1c0c153888d0abe 0x1b9c3c486c30e4a 0x167c240849b0eaa) (w 0x7142424481883e 0x1d5446c86ec838b 0x1dcc2cd476f855a 0x1e2417486e691b3)) (q (w 0xc0444683de91bb 0x1c0c22e83c3068a 0x1d543f48439081a 0x1b9c3c787a70e0a) (w 0xab446e831f003a 0x1e2424085970e4a 0xc7c01a88d88e07 0x1e1429484cf055a)))) (q (q (q (w 0x237418f80490f2e 0x12042cb8725055a 0x120638181270f12 0x1b9c3c4876f0e49) (w 0x1dbe17d87ac8e07 0xef616d87b7077a 0x17ea3c2c6e70f12 0x15cc0e480c11046)) (q (w 0x19dc1ea84930156 0x1e2c361889f0f4e 0x1e1414e86e7099e 0x1c943c488db054e) (w 0x1e3e24083e70eaa 0x1e3c20485210e81 0x1b9c3aa8785053a 0x1e2446d82a70e06))) (q (q (w 0x1d2c26a47858e4a 0x1ebc33983c707aa 0x19dc37387890e82 0x17ec3cc848107ce) (w 0x1e2437382e90f9a 0x117a3a0c48107ce 0x1b9c3a0878b1066 0x1c0e38187850816)) (q (w 0xa9c38183bd0539 0x1b9c3c4875511b6 0x10ec23d43bd8e4a 0x1e2c1e14703886e) (w 0x1ea433b47418dce 0x1243a086a10f32 0xccc190831f0036 0x12041f387890ce6))))) (q (q (q (q (w 0x118c0af84748e83 0xcfc2d6866b0c52 0x1b9c1de834b0cea 0xbc424083e70e4a) (w 0x3042fd86770e9e 0x12643cc87530786 0x1d04156874f0816 0xd2c3c483210ce6)) (q (w 0x1c941de8345053a 0x12041f387550dce 0x57e3738789115e 0x1e240af82a70dc9) (w 0x1e2417486e70e4a 0x1143c4415f8dce 0x5840e285fa8933 0xcfc265879302b6))) (q (q (w 0x1e640af83bb0cea 0x12041f3849b0ea6 0x1c9437383bd0696 0x126401a87970e9e) (w 0xc6c14f8314838b 0x1d3c24d8753062e 0xd2c3c484cb0e0a 0xef40af83b90e4a)) (q (w 0x71433943158dce 0xa743c483b90d52 0x1d541a2815f05f6 0xef418a848107ce) (w 0x1fa20e2c7250dce 0x1a8426781c51142 0x14e43cb80370ce6 0x57c17d829d066a)))) (q (q (q (w 0x1b9c39283bd068a 0xf9c3c483150eaa 0xa7415388cd0902 0x57c1dc831505f6) (w 0x1e2437383bd068a 0x99a0afc7550e4a 0xc560c281c583d6 0xf141e1835f1121)) (q (w 0x762240c2bd077b 0x126624a848f03de 0x126e18e86c9071d 0xe441c682bf0561) (w 0x19ae1a584948b5b 0xd2c24781ef0929 0x1b260bd87748d43 0xd2c35081d90929))) (q (q (w 0x1b9e0b8887e8dcb 0x83a392c1bb0a39 0xbec1df4741826a 0x10e40a581368e9f) (w 0x3e43ee47538866 0x1d56180847081f3 0xc6a3c2c2ad0871 0xa72240c31f0902)) (q (w 0xab43a947898556 0x51c0ee820c8f17 0x1e3e44a81390236 0x4a609681290ee9) (w 0x20ba096c1b30dfd 0xbec19e47758366 0x106441b867a8f27 0x126c4004797882e))))))) (q (q (q (q (q (q (w 0x147224dc2ad0f56 0x112426047998352 0x208e0c584708f5f 0xf0a417c2ab071d) (w 0x20ce3e6834f06be 0xd3a448c1270325 0x135433b489f86be 0x236616082b2915f)) (q (w 0xbe622d82f908bd 0x236e01d80410a51 0x236c2c680370a65 0x191c40c863691bb) (w 0xcac23d48df8c72 0x1adc39885d691c3 0x1cc602080dc8d6f 0xe02471c07d0d75))) (q (q (w 0x15ca1c0c083095e 0x3cc29848e584be 0x15f2473c6130b12 0x23a6302859b015e) (w 0x23ae2ef84af0c91 0xbe422d8823048d 0x183402085889047 0x2206440845e91db)) (q (w 0x492477c6850249 0x6c0d148f18bfe 0x59447ac24711e7 0x1c8a47bc595024a) (w 0x92236fc6df04de 0x1c8e0d0820311e6 0x1d3447b812502fe 0x1c2c2c38223043e)))) (q (q (q (w 0x161a47cc5950dbe 0x1b7c47dc70b0e3e 0x165409248fd8e9a 0x23fc0c288fc91ff) (w 0x1b7c111821f11f2 0x23f61e684d491f3 0x492213c751084d 0x1c7c2f849018c2e)) (q (w 0x88c480874d0e16 0x23e413786df043e 0x1c7c0c287228e3f 0x9bc2f881711202) (w 0x1b7c10f822311f2 0x135238fc70b0e9a 0xca41fc47238792 0x240e43c82ae91f3))) (q (q (w 0x116a482c2d51005 0x10d2431c4cd10c6 0x7c41214907880e 0x5340a381a09213) (w 0x24361af834c9217 0x243e0b2879b048d 0x67a484c1e91211 0x190a488c14d028e)) (q (w 0x1602194c3290662 0x100a1e5c3c90796 0x19a2489c4db0a1e 0xf2e1e5857107a6) (w 0x166248ac01f0f4d 0x1ea42cc491789aa 0x20b6198882c9233 0x18423f9c4970fe5))))) (q (q (q (q (w 0x1cca48dc5df04d6 0xf2c3b0491d88c2 0x19c445786728ec3 0x247e26a8646915f) (w 0x113a490c4d50cc9 0x24742cc492387fa 0x24962318598923b 0x68a493c0890719)) (q (w 0x24ae0b889298086 0x24763d4891d08f1 0x61c08c811f11ed 0x61447948f78316) (w 0x75c496c2430492 0xce4149833a925f 0xcee3a884828673 0x2182241c0bf0781))) (q (q (w 0xf242c847518562 0xb2c15f86b49263 0x21ac20384868597 0x121e175881305d6) (w 0x157a499c4450869 0x1f3c0c6818b01aa 0x1f3e2cf846108e2 0x164a49ac2ed0699)) (q (w 0xcac2cd48819102 0x16c29488db0622 0x163414f888091b7 0x121c203816f0b36) (w 0x74c41c88ff1103 0x11ac2c34937880e 0x1b7c17c815b02ee 0x220422b84710b12)))) (q (q (q (w 0x167c20381c9126e 0x5140a488da88d7 0x5c47f87650b06 0x160e2c6818302ea) (w 0xbe414e82ab1269 0x148c24a859508be 0x160a440c40708d6 0x1e1c243829f02be)) (q (w 0x111421a802510d6 0x1284440816f11fe 0x11ae203846b0922 0x5bc3a9883b11fd) (w 0x101c21c814b02ea 0x762243c46b0d6a 0x160e08f813511ee 0x1adc25787e70b25))) (q (q (w 0x164445b858f0b0a 0xa7424f848f0692 0xbe423586b50886 0x22062ca8407090e) (w 0x75c2c380230f9d 0xd241b185911102 0x1484291848f0b06 0x11c4221829d093e)) (q (w 0x11ac21c86b50b2a 0x121c22f82f908b6 0x122c0ee446b880e 0xb1c224448783de) (w 0x153c1cc86348b07 0x156c1cc86748c6b 0x220600e81a08f9f 0x69237ac1750de9)))))) (q (q (q (q (q (w 0x11ac2ce48819102 0x69249ac59711b7 0x3a0a5c1510296 0x4142c949378586) (w 0x1fe2375c6eb0a52 0xc9c2ed493982e6 0xbf422e493b8bd6 0x9640578234927b)) (q (w 0x250603680a8927f 0xa0a4a1c0410bb5 0x233a4a2c25101fa 0xda44554947870a) (w 0x208620c88209157 0xe02473c6eb11cd 0xfa42e7438187e2 0x13e620b84f88b9f))) (q (q (w 0x1f6242cc3ed10b1 0xfb437047d987d6 0x1b861f887f487db 0x1dd220ac4150939) (w 0xf841fc449d84d6 0x1fd613681948eeb 0x2142087c10f0251 0x9b436d412987e2)) (q (w 0x21461f984d087e3 0x22a2139c27307d9 0x9dc37043ed874a 0x1b861f2888e84ef) (w 0x134243dc3e510f5 0xfa435743e587ca 0x1abe109876887d3 0x207a447c2e70901)))) (q (q (q (w 0x5d40d148a9899e 0x105c20d84569293 0x253619f85ac9297 0xc6a4a7c02111e5) (w 0x12342054951804a 0x145628a844092a7 0x255629c832b0c71 0x82a4abc1d30819)) (q (w 0xbe4238495983a6 0x1ea4310495b88b6 0x240e481843892bb 0xf124afc2eb0da9) (w 0x183a4b0c40d091a 0xb3400849638b5a 0x2596043820c859b 0x259e3bb81451111))) (q (q (w 0x4924b4c46308ed 0x744092496b882e 0x25be1b084a292db 0xd6a431c8630b39) (w 0x123a1adc449058e 0x2b400049718696 0x25ce1e986e0815b 0xf0a4bac07b0001)) (q (w 0x3f42c44977817e 0x23fa4bcc4cf07f2 0x744097892b037a 0x13524bdc20d041e) (w 0x25fe2c4897d84be 0x1d8c00d87650b8d 0xbac22e82430492 0x1c6c3a6476382ee))))) (q (q (q (q (w 0x161c36f87630412 0x4d43a647638e16 0x75c175845f0816 0x83c0bb870b0b0e) (w 0x1c7c36f8763041a 0x25e238fc70b0b0e 0x166438f858d064e 0x1c7e2c9854512fe)) (q (w 0x166a3b1c2ed0f99 0x1d14205471f8e3e 0x91c131896c92f3 0x744120497f8492) (w 0x75c121498184c2 0x102c00f87449307 0x23dc399845b125e 0x23de385858702e6))) (q (q (w 0x23fc4b682210415 0x6a4470492f8b2a 0x139a4c2c1bd0a52 0x2384294498782ca) (w 0x261c4c2858c9313 0x5940d0870b0b0e 0x1c2c2c3843b0e9a 0x5c43a649858b36)) (q (w 0x1eca4c3c70b0b0e 0xe461c68391057e 0x1c2c2c3801b0491 0x1c2c2c3874d02ca) (w 0x6143cd81a10406 0x161c0f888ff02ca 0x1d323d9c74d0e16 0x90a47dc7b311f6)))) (q (q (q (w 0x1d34385858702e2 0x16543d988fb12da 0x6823d9c70b0b0e 0x1d340a68147130e) (w 0x165a3d9c6df0f66 0xc9c48e433b8676 0x22040d381a9003e 0x1c2c2c3871b0b1a)) (q (w 0x167c2cd874d0b26 0x75c0e884a28e37 0x1c7c07b88a891f7 0x30405d855f0ec2) (w 0x167c38585870492 0x1bac1ee471f8b26 0x1c7c104897b0a52 0x1d342c9859b0b12))) (q (q (w 0x1c2c2c384cf0e36 0x133e1c986df0f66 0x109a38dc0bb1301 0x1bec19d442783ae) (w 0x7240eb859d081a 0x161c26684b3125a 0xcee36f88f70e16 0x4d449684270b2d)) (q (w 0x13044c2843b024e 0x161c266833b084f 0x1ecc47b84cf0e16 0x125c213433b8dbe) (w 0x161c26688f70676 0x133c36f87b30e16 0x11c422e89168677 0x92c149802307a6))))))))) (q (q (q (q (q (q (q (q (w 0x1cb422482490b26 0x166c2cf87b30982 0x1c6c2af859512da 0x1c2c2c386df11fe) (w 0x23fc49781350ff2 0x1b7c38585870676 0x218c492433b899e 0xcac14b847108f2)) (q (w 0x130429484970946 0x6a40a881bf0b1a 0x167c0d381a10092 0x161c4448119099e) (w 0x1ecc10581c90e16 0x46c36f812f0b36 0x116a19dc74d0676 0x14a2213c95b030e))) (q (q (w 0x4d410544a3836a 0xcee4c3833a8967 0x25b2267c01d12a1 0x1c7e106820f0266) (w 0x1ece1d987f3098d 0x11ae2ce846b0b31 0x1fce484890b12d5 0x1fe6110822512d5)) (q (w 0x1e9a415c82b100d 0xe2a431c021004a 0x18f409243b98772 0x23de38582369153) (w 0x15c239fc73f0139 0x36c1398917815e 0x1ba638586e8923b 0x24be31c82d50cb5)))) (q (q (q (w 0x13da48bc0b9122d 0xec322495185aa 0x2606256868e92f7 0x1546041807d0aa1) (w 0x2ce05980b90abd 0x17da4c2c0b10acd 0x261e2a5858700fe 0x15442a4807f0bb9)) (q (w 0x1546385819480ff 0x4924c5c66d0249 0xdc2a8498d8cf6 0x263e0af84d08aa3) (w 0xf024c8c1610aa1 0x264e1a587b70722 0x265615e82c50d3d 0x13424cbc3f30625))) (q (q (w 0x1b240c949998e16 0x266e12984d48d93 0x92211ac70b0469 0x3040bb845f12a6) (w 0x12dc40349538f9a 0x85c0768280933b 0x1c2c0b18232933f 0xc16182847082c7)) (q (w 0x50621181410881 0x110611482210111 0xf624d0c0410eb5 0x268e06880cd0066) (w 0xcea4d2c0370d75 0x9e419d426f84de 0x12a42578656934f 0x1e8c351861c9353))))) (q (q (q (q (w 0x1640a781c08d47 0x75c249414f80ba 0x6340c3805c8f47 0x26b61e380d29357) (w 0x163a4d7c03504e5 0x26ce32589b181ea 0x13924dac2ed08bd 0x96c3af49b7879e)) (q (w 0x5cc21388f48ebf 0x26e612582530bee 0x23d24ddc8850add 0x116c4ad84270316) (w 0x26c414249bd82e6 0x2706137860e937f 0x19644e1c9b10a39 0x256c0128952938b))) (q (q (w 0xd324e3c7770232 0x201c3f289c7093e 0x263c256875d0bba 0x84c4e285f7137a) (w 0x192c20f83fd137e 0x58a4e2c6530c1e 0x13a4459816383c2 0x263c25281150a1e)) (q (w 0x26f44d885f70502 0x6cc0db85c11372 0x16a43268653138a 0x1964307864b07fa) (w 0x108423b41158caa 0x1964231898f03c3 0x10524dcc1150caa 0xa041e883cf03ca)))) (q (q (q (w 0x105623184d5098a 0x27161e883cf09f5 0x189423a832f0829 0x23d220ac9b108c6) (w 0x92c12985f702e2 0x17042688421082a 0xffc4dc81a90366 0x183c325815f022a)) (q (w 0x183c13786550cb2 0x10861e889b6822b 0x26de2fb89c30c95 0xa0c125825f1375) (w 0x194c32589b71362 0x26f40d985c0936f 0x58c14049b98caa 0x6cc0db88b31362))) (q (q (w 0x16a4326864b0caa 0x22020b1c25309d2 0x58c28744e9826a 0x58e4db81150802) (w 0xff40b189b90bed 0x211a0b1c9b70ca6 0x50c28a440188fa 0x26fc3d48477065e)) (q (w 0x26e623185a90c9a 0x244a4ddc9b10505 0xfea0f2c47f03ca 0xcbc23a847f8576) (w 0x79426249138996 0x26ec0db81b90502 0x16a4326864b1362 0x1954231898f022a)))))) (q (q (q (q (q (w 0x17dc12981e582c6 0x96c12e89b8937f 0x26e608a864b1376 0x82a4ddc1630caa) (w 0x1bec09a896d097a 0x100c25485dd1072 0x23d445981650a1e 0x6a40f2824b04b6)) (q (w 0x16a4327864d1376 0x263c08a865107fa 0x58a08ac9bf0caa 0x4542e081b31372) (w 0x270430786590caa 0x58e0b8892c822b 0x15ba0f2c51d0cb1 0x92c12f82470176))) (q (q (w 0xb4427b492d8506 0x24b64d8892c9373 0x26ee09a817509cd 0xfc213fc24b04fd) (w 0x26dc32c49bf8426 0x26cc0f249b78c1e 0x24b432541e58bee 0x454231844f02b6)) (q (w 0x183c4db81e50cb2 0x24b60af899883cb 0x24a62fb81731251 0xaba4d9c7871291) (w 0x69443c8439008e 0x10c01488c8936f 0x19242b780bd05da 0x1bd2464c3c907a6)))) (q (q (q (w 0x94c46484c908c2 0x194c0dd85350352 0x6cc2e0864b0cb2 0x6a4494860f03ca) (w 0x6ec29a81b30b82 0x2326329860f03ca 0x68a383c0470e0d 0x118c4cc87070e42)) (q (w 0x6cc2e081a9022a 0x183c0f281bb0a6a 0x17da08ac6591192 0x6a408a87079256) (w 0x6ec29a81b30b82 0x1be208ac60f03ca 0x183c32586591362 0x1454239847e8df3))) (q (q (w 0x17742548215082a 0x26dc09a864b0cb2 0x6a42d4864d083e 0x6cc2e081b9036e) (w 0x132c46481bb0a6a 0x79413e827b022a 0x10c38847218c1e 0x4bc41d87170e23)) (q (w 0x12b43ae85dd1102 0x6a437c87210ca2 0x6ec29a81b30b82 0x1c5e08a860f03ca) (w 0x177410a847f0a29 0x9f420a847309d2 0x1be4325865904f6 0x1034204847d083e))))) (q (q (q (q (w 0x6a42d4864d0e2e 0x6cc2e081b9036e 0x2324225860f03ca 0x14d438381150996) (w 0x6a40d981bb0b82 0x68a08ac60f03ca 0xb4427941e58092 0x9ee1768952842b)) (q (w 0x8de11b885708a5 0x183c13781150ca9 0x9f60988932822b 0x1056129870b0501) (w 0xd32229c3c7098d 0x24fa239c4950a46 0xf9c3f8447f8e16 0x1aa43c9831a87cf))) (q (q (w 0x148e0d9851c8997 0x7fe0c981ff0465 0x7fa119c3fd11ad 0x134a0ffc2530e16) (w 0xc843d440b5816a 0x192e01e82688a6b 0x1eca326c07f0b1d 0x240a37cc3c90172)) (q (w 0x842404707880e 0x1be238bc45f0f0e 0x1be638580b90e12 0x141e2708507073d) (w 0x1c260be818708b9 0x214a390c0770809 0x55441a47938e16 0x1fc608380d282ab)))) (q (q (q (w 0x82a41ac3c70dc1 0x9ca42bc1eb03e2 0x4bc42348c98082 0x24a601d87f491af) (w 0x1342499c01f0e11 0x13ac0e7493f84d6 0x13ae40c85de839f 0x25fa4a9c1711105)) (q (w 0x84c3bd49998176 0x9240bf82668ef7 0x209c0d249b1848a 0x6440d2809c904f) (w 0x6460d48035024e 0x19e0898067039d 0x10f20e7c1b10df9 0xddc06c443d8662))) (q (q (w 0x1243ce49b787ee 0x270e12f856c9383 0x3724e3c6e10d25 0x27262c4809d11da) (w 0x14fa4e5c03504ed 0xca61948533064e 0x22fa4e6c445086d 0xda447d49cf807a)) (q (w 0x274e13b85e093a3 0x275625784ab0bcd 0x5944ebc1bd0345 0x250e4a1858493b3) (w 0xdc403f80810a89 0x13ae27585ee8103 0x45a4edc8190aa5 0x4bc0d249dd8436))))))) (q (q (q (q (q (q (w 0x8ac05249df837e 0x26dc26840a58012 0x9de13b85ea936f 0x24a2418c1b31061) (w 0xbb422e49298362 0x1dd61e4877493c3 0x14da4f1c1b311d9 0x167a4f2c5430792)) (q (w 0x97c34d49319262 0x2c433249e78afa 0x2e44db49e98afa 0x211e0998846936f) (w 0x19a24f5c03704e5 0x56c3fa49ed8a3a 0x27c6099888893df 0x279a4f9c16b048d))) (q (q (w 0x1a6a36dc2810db6 0x228c05449e78a3a 0x27de011830693eb 0x33a4fcc3e70ccd) (w 0x26424fdc3d500de 0x7ec4d049918362 0x22b611188ac83f7 0x10d24fec02900b1)) (q (w 0x27dc06949ff828e 0x12b4254893493ef 0x28061e48690926b 0x280e131826111fd) (w 0x281632084630c85 0x281e2b682611151 0x1772389c7130cb1 0x17764ea8651095a)))) (q (q (q (w 0x1d7432884a70d1d 0x1d7613682828ca3 0x27561d5806f0145 0x27f2504c0fd0ad9) (w 0x52409c4a0b8016 0x1a5c1e486628273 0x9940c480ce941b 0x2246448820e941f)) (q (w 0x15a2508c4470539 0x5844054a1381d2 0x285606082489017 0x161250bc17d0249) (w 0x286e2ce8a198952 0x287625484a50bcd 0x260650e89810bd9 0x287e07480f30a4d))) (q (q (w 0x1a4a251c4a30b35 0x14a2510c60502c2 0x1ea207dca1f01f6 0x1042c34a1f864e) (w 0x12943454a238bea 0x24d649a8584944b 0x1532513c0e50ae5 0x1512514c0f501de)) (q (w 0x155a515c0f50206 0x492516c549095a 0x1040944a2f8d02 0x22740c1886a8253) (w 0x15b41e986469463 0x15741cc86589467 0x19242558660946b 0x196425586908c93))))) (q (q (q (q (w 0x28e646787d0946f 0x132251dca050c8d 0x187251ec647140a 0xdac0394a3f8dc2) (w 0x1812520c0cd01a6 0x20f2521c665080a 0xcc43d44a458156 0xcc40da87a8948f)) (q (w 0x292e3b2845c9493 0x9a526c3c90dc1 0x2e43344a4f85ee 0x2e42974a518c12) (w 0x37406c80370a6e 0xa74199851e94a7 0x295602287aa8a3f 0x1a5a52bc0bd077d))) (q (q (w 0xc7252cc60902c2 0xbac4254a5b808a 0x211e08d884694bb 0x1a3252fc6e10d31) (w 0x298e34c8a61894a 0x299631f84a50c89 0x1a52533c2ad071d 0x12943484a69944a)) (q (w 0x29b61c387d294d7 0x15c2537ca470a51 0x10d2538c7fd080a 0x163a539c13302a2) (w 0xcc42be4a75894e 0x12ac32a4a778a4e 0x12ac2b74a798d1a 0xe642fb456f8af2)))) (q (q (q (w 0xbf44d545f78a96 0x42236c46f08da 0x4602b805d0592 0xb32164c97b0a81) (w 0x63418242cd82ae 0x1a8e0c786a2860b 0x202388c1bd0e21 0x1c2c11c408183f2)) (q (w 0x213e1f5884e8473 0x267a415c1d11055 0xf84416426b84d6 0x14562088514905b) (w 0x1e5248ec70b1239 0x3c40e7479584ea 0x25ee07889a4839f 0x1cc2089c1130395))) (q (q (w 0x1c2c44341cb87e6 0xf861f086f887e7 0xed237cc407091d 0x9e409443b587d6) (w 0xfae385880a8253 0x72a398c70b1289 0x1c2c11b480b84f2 0x221e00f8832846f)) (q (w 0x19c20c1c1830249 0x10142fd494588c6 0x14dc0758552933f 0x38c3fe40eb8b22) (w 0x182426a860281c7 0x256e0c5895a934b 0x164a397c12f0e5d 0x3ee07d8539144e)))))) (q (q (q (q (q (w 0x14ea4d5c04912bd 0x1912513c68d036a 0x14d418d4a7b8072 0x210614f88408a6b) (w 0x14ba53ec33113c9 0x46c46b4a7f905a 0x2a0603b880a91af 0x652541c0bb0481)) (q (w 0x2a1629c803b8076 0x2202543c1650249 0x292c2e34a89825e 0x23cc48a45c785d6) (w 0x2522525c8630346 0x28ac2c449498086 0xa40844a2b9452 0x66202fc05f00b6))) (q (q (w 0x9024f1c19313c6 0x61c3b24a8b84c6 0x1240d1845d0636 0x1fc2546c17505d6) (w 0x1144af47f18052 0x2a4605e8854951f 0xc62549c209034d 0x27bc1244a95866a)) (q (w 0x2a5e05d855e93df 0x8e2509ca130b11 0x5d44da42398392 0x2a6608380cc936b) (w 0x3f607e80f50abd 0x3d42c64a139426 0x3d42cb4a9b8c1a 0x2ec5094a9d8c32)))) (q (q (q (w 0x2a860058058953f 0x352551c1ed01a9 0xd741be4aa586da 0xd762d68351052a) (w 0xdf630c88530c3d 0x1344385826f0be1 0x5d421389b289a3 0x91c0128832884f)) (q (w 0x2a9e3cc81a29367 0x2aa631083d30ad1 0x2aae011801b0da9 0x185a556c52107b1) (w 0xf822cac59501ea 0x1b1411a4aaf84a6 0xef43ef46c58502 0x5c41244ab185ce))) (q (q (w 0x20ce06088329567 0x1d7255ac1610fe9 0x6cc23b4ab78496 0x2aee39285f89573) (w 0x20ca55ec021077d 0x6a40d04abf85d2 0x206040864c9583 0x1752326c2d10ded)) (q (w 0x1bde2f7852d0e4a 0x1a7a561c3490f79 0x5c446847898f12 0x2b1615e838a91a3) (w 0x2b1e2a087250c0d 0x1b1a564c16111ed 0xc1422e4acb85da 0x191c1da8668959b))))) (q (q (q (q (w 0xbdc1774acf8d2e 0x2486490866295a3 0x2b3e0af8acf0766 0x2122538c15f14e1) (w 0xe42a14ad382be 0x2b5e19f8ad295ab 0x2b662eb84ad0c31 0x164a28dc15f0a35)) (q (w 0x24be338892f09ee 0x18e256dc51d0b11 0x3d430d4a9b9536 0x3d43084add8ce2) (w 0x18341298a3c95bf 0x2b8e497865a95c3 0x16424a8c9510b35 0x2b742cc459195be))) (q (q (w 0x2b7e0af83f695bb 0x1992570cae10c8d 0x8c41da495192a2 0x3d4370423185aa) (w 0xa4c14a83d8876b 0x23e60af88f895cb 0x2ab2573c5910cb5 0xf8e1f184070602)) (q (w 0x1f0242ec85d0719 0x12b42ef4aad95ae 0x2ba6256898e95af 0x187430d84630461) (w 0x2542118c2530c1a 0xed42cc4aeb89aa 0x2bae57586930c36 0xf8c1188ae315c2)))) (q (q (q (w 0x12b42ed4231878e 0x12b42f44ae18c7e 0xf1c3e5468b8d16 0x1834557858c8f97) (w 0x2bac5714aaf8c72 0x2596113896495c7 0x164c4b28a2b0dc1 0x123456989350b36)) (q (w 0xf6418082f708b2 0x2b8c3e0833f06be 0x2b94118892d078e 0x2ab42c44aaf955e) (w 0x8c45728aaf04a6 0x24942cd4231878e 0x2ab63708592924b 0x2abe34684ad0bd5))) (q (q (w 0xfe2571c4ad0a59 0xf1c2c883f982be 0x199431b865b064e 0x57c42f42318462) (w 0x19dc1f1869705aa 0x1a6c3348647078e 0x21242cf45918462 0xf1c57287c1067e)) (q (w 0x57c2c882310cd2 0x16464a286728463 0x212633984d50ce1 0x18e430684550a9d) (w 0x115432d485f82be 0xfda22ac5530c22 0xe4c49789459456 0xf1c22a815f078e)))))))) (q (q (q (q (q (q (q (w 0x57c11883a90726 0x6cc37a873e88ab 0x3b428e81a90ce6 0x8bc30985930aaa) (w 0xea41b283d90602 0xea422a894502be 0x57c1188393078e 0x18dc193866488ab)) (q (w 0x15460ad8550925f 0x19824a8c9510d25 0x3d42cf4ad795ae 0x19dc1c983c707ee) (w 0x57c22a86210462 0x115625685ee8463 0x14ca1d9c15f0765 0x2bae306858d01e2))) (q (q (w 0x57c11788c90e7d 0x47420c889295db 0x39c2c94893882e 0x284e50986130ae6) (w 0x362577c87d0e81 0x2bc603b80d982be 0x2bce2c683270b35 0x183257ac4ad0bc1)) (q (w 0xd0c2474a099412 0x57c204868b15c2 0x270e4e186468687 0x180c30486e30c09) (w 0x57c2684af78bea 0x2be613688ba89a3 0xee351803b0a61 0x1622471c04111c5)))) (q (q (q (w 0x7545434afb8fb2 0x20360af880c950f 0x14a257ec0f50b0d 0x2a1c1224aff91f2) (w 0x57c06d4a87848e 0x183447c853081b7 0x21760af885c91f3 0x2bf62f88afd0bf5)) (q (w 0x12e21d8c15f0761 0x2bd433744b9928e 0x2bd61938692928f 0x100c28788b30f51) (w 0x1354193825b089a 0x17c430285fb05aa 0x17d430185fd0c12 0x28f2580c41f0b46))) (q (q (w 0x2c044a98b038496 0x19ca582c3c708fa 0x2c1e33b86710dc6 0x203429f81bf104d) (w 0x209e370815f0b36 0x209e41382d5138d 0x271e11580090151 0x2c1c41388e71456)) (q (w 0x32413180c712d6 0xe2c03b89530862 0xff41e38547071a 0x2c260628ab2904f) (w 0x209a585c48d12a6 0x2c045858b050dbe 0x1df2413c3c708fa 0x22451581bf0652))))) (q (q (q (q (w 0x8ec0928b0708a2 0x124c42f895304c6 0x209c1c983a9096a 0x2c2c2a3841707fa) (w 0x11461e3847d1602 0x1e8c09a84b71111 0x11f45808b0b08a2 0x28142274451878e)) (q (w 0x27323d1c6470c82 0x9f409248278262 0xf6414c895304c6 0x2c04228852111a6) (w 0xf6c118847d078e 0x91c0ad87a288a3 0x130411589268f47 0x151c4b5872d0912))) (q (q (w 0x10ac3f6888302d6 0xf6c1fe8af70716 0x40c24e485f8462 0x183432185db0a9e) (w 0xfdc58348838c72 0xff405d8a4101c2 0x2bd24e6c15f0726 0x57c189831105aa)) (q (w 0x2c06492883095eb 0x1adc04e89cd1105 0xea42a383c70fda 0x57c20b889b0606) (w 0x11441fe8af710be 0x1faa42fc23107b6 0x916122815f078e 0x9122c8c5910ced)))) (q (q (q (w 0x2bdc42f833f091a 0x1fd2122c23107fa 0x53c30d86a311ba 0xbec0ad801d0fee) (w 0xd7c24683d90492 0x2741188af7124e 0x1fae0af83fd0d6e 0x239c46e89ef11f1)) (q (w 0x2a424480090d46 0x2743f5822b0982 0x28f458384450d6e 0xf1c1fe823115ee) (w 0x4cc10547eb82be 0x1fac3fac1d70ff2 0x1fae11883fd15ee 0x220c583815f1289))) (q (q (w 0x92c3f583930752 0x31c06480cb018a 0x25ac3fa86b7013a 0x2bdc122826304c2) (w 0xf1c11883db07fa 0x287a122c15f08a2 0x18142fd873f0366 0x17d430186090be2)) (q (w 0x4fc3af47eb82be 0x100c0b5850f024a 0x11f405d82470f46 0x191c2d3863b083e) (w 0x183432388d309aa 0xf1c58186430c82 0x2a14083814e827f 0x2240ad801d02d6)))))) (q (q (q (q (q (w 0x19cc0d980bb048e 0x57c30986b7013a 0x143e33882d510ba 0x249c24589ff0981) (w 0x268457f448b888a 0x5243f086a311ce 0x111421a8127028a 0x91c00e816b024a)) (q (w 0x234c14c83c70176 0x4fc18182fb0a1e 0x27414c83c70fd6 0x1fac3f6815f0d6e) (w 0x18ee26a86208a1f 0x14fc29e84d50a85 0x56c00e8929029e 0x122c4e3804a8f47))) (q (q (w 0xea245c249004e 0x740a7803b8f46 0x234c092848b02b6 0x92c0af86b7013a) (w 0x20e4092448b84c6 0x31c13188d30916 0x4fc28780c50192 0x1fac18182fb0532)) (q (w 0x238c2aa40c5878e 0x57c30985e10b26 0x290407083f70193 0x27444188d30176) (w 0xea43f683930d6e 0x3b4064413f82be 0x251430985930aaa 0xc0c1e3813e8193)))) (q (q (q (w 0x1adc064809c827f 0x57c51e83a90726 0x75c25c87e48193 0x31409f824b0192) (w 0x91429083d90fd6 0xf6c11883c708a2 0x92c49040c595a2 0x20c42e140c992a6)) (q (w 0x1994231865b0192 0x19a42fc86110cc6 0x8c41e380c50c6e 0x2ac06d40c587b6) (w 0x4fe49f85da8193 0xf1c2f883b50b0d 0x9162fd86050bea 0x57c3068ae1027d))) (q (q (w 0x118c40e8342827f 0xd0e36f898f155e 0xed6338868b07c9 0x17bc1f2c4ad07c9) (w 0xed41a186910cee 0xf1c062813f0dbe 0x75c58487ec827f 0x28f40ad803a8687)) (q (w 0x92c06380610492 0x1fb409c81190176 0x267444489670eee 0x1d3404e81d7078e) (w 0x4fc0af84090686 0xbec11883db048a 0x102429083d90606 0xf942ef403b818a))))) (q (q (q (q (w 0xf6c32d83431236 0xec2fc86610c6e 0x196a062c0c50462 0x118c31b86111062) (w 0x199406285c30cd2 0x23d201dc03b0cc6 0x31614081a90496 0x4fe1af83650f81)) (q (w 0xa6614c829b07b1 0x11740bb82310489 0x4fc1ec830105ee 0xee01d83e315ca) (w 0x1832118c15f1021 0x3141424245947e 0xc0e5048638818b 0x3321a1c8290bc1))) (q (q (w 0x4fc3a843658176 0x57c06e413f8076 0xed60af83fa81bb 0x40206fc15f01bd) (w 0x57c1fa410182be 0xede0af83b687c7 0xc3a1bfc15f06fd 0x57c188430f82be)) (q (w 0xc360af830c8623 0x1aea189c15f0625 0x57c1ee43e582be 0xfd60af87fc87bb) (w 0x222a152c15f0549 0x57c3c943f782be 0x2760af809c87f7 0x2012228c15f10a5)))) (q (q (q (w 0x57c48e448b82be 0x143e0af873e8973 0x26da35bc15f0f65 0x57c0c846bb82be) (w 0x1cfe0af89c88323 0x203a3a8c15f12f5 0x57c529477782be 0x38e0af80e28f27)) (q (w 0xdf23d1c15f103d 0x68c04e415f82be 0x2be05780da86fb 0x1fe03f80810b09) (w 0xc3a040c1a50139 0x72c45447b385a2 0x1fae06e88fe8fc3 0x1fd606c84051309))) (q (q (w 0x1c123fbc03701b9 0x1f41f247fd85b6 0x11ec0d481a2900b 0x10ec3a9801f004a) (w 0xc8434c840d106e 0x26a415682eb0e7a 0x20023a9c1f91302 0xe841d483510112)) (q (w 0xe3c03b8750901f 0x286c2a0861f101e 0xab446680450ba2 0x7e44c087530f56) (w 0x49c3ad480f9352 0x1a643f481b50eb7 0x1e2c50d840d1562 0x6c40785410ba2))))))) (q (q (q (q (q (q (w 0x1eac01a8a55119a 0x1a1415687530e0a 0x1d4e0fc89811352 0x203e0d981fb07e1) (w 0x1502408c8410621 0x1da40dd857f020e 0x38430f84cd050a 0x1dda3b4c69d0d32)) (q (w 0xfdc2bf481d899a 0x7f440e8541020e 0xc9c34e80e10ed2 0x1d4c32286990cea) (w 0xd142e547698b3a 0xf4c1e4857f0cce 0xaac34283f9078e 0x26044d48699064e))) (q (q (w 0xe3c3a9864503f2 0x172e4d483a9071a 0x181a40fc4cd0501 0x97c129857f1506) (w 0xbc1b248298496 0x97c129857f0c0e 0x25c092881f0496 0x1a1410982290456)) (q (w 0xbe2e587690c3e 0x94c2bf89530c0d 0x219204bc24b04be 0x20742a0422984c2) (w 0x1dc3b480cd0052 0x172c3a986451436 0xa4067436583f2 0x110c007888d103b)))) (q (q (q (w 0x199c1b281f50982 0x1a14114860707ce 0x203c04e85cb00ee 0x286c30f89810d32) (w 0x13343a9864503f2 0x1da44a0806d0236 0x29144d483a9005e 0x172c03b8a1b099a)) (q (w 0x25cc322402f83f2 0x297c32242298ea6 0x6fc09243658ea6 0x25402b881f837a) (w 0x21060148043019e 0x1504429c1bb0df9 0xf2433380bd1082 0x15fc0178365078e))) (q (q (w 0x203c04e80970452 0x133434285cb0d32 0x1da430f87530c8a 0xbe33a81f91436) (w 0x1a7204bc29f109d 0x3d433a402f805e 0x7e430f802f1436 0xe6c1ce84fa805f)) (q (w 0xd9626682848453 0x3722e5c4150c0d 0x4923b4c07d099a 0x181c03389d903be) (w 0x4c406c82010226 0x6dc0dc8191034a 0x2744c086850352 0x8c42a084cd101e))))) (q (q (q (q (w 0xfc01a807d042e 0x1a6430f8a2b0ed2 0x18c4017855b0cea 0x286c3a986450d06) (w 0x28ac10b836503f2 0xbc2ad86750c3e 0x19e16a830e805f 0x44e0d484e90139)) (q (w 0x44a098c03501b9 0xf92089c28315f2 0x6de3a28191806a 0x156a0dcc51d0d39) (w 0x84c113828501fe 0x6ec01785ed099a 0x1744164819681ff 0x3fc1078741024e))) (q (q (w 0xbc2f684cd0376 0x97c34e40ff8a82 0x204406e41df8afe 0x5d42064201899a) (w 0x10439c86448463 0x6cc30f42c9806a 0x19d41e4869c8e73 0xcc407983f90ea7)) (q (w 0x3723b4c6750d32 0xba43a7484181e6 0x1d9c1a787e9067a 0x8453d8651109a) (w 0xdc04e81350e8a 0x1da43338841006a 0x17b433a84cd0a82 0x240a3a7c651005e)))) (q (q (q (w 0x27409a87450462 0x17b426686450082 0x20f2118c651005e 0x120405580bd1426) (w 0x167433a84cd0d0a 0x98c477476985d2 0x2a4066800904c2 0x15fc083802900de)) (q (w 0x20f414e80ab0162 0x13343428333066a 0xb441d848418cea 0x1aec30388410636) (w 0x199c3a9861f01ea 0x89c1b984cd0ed2 0xddc3a7802f0bda 0x16741b886750f9e))) (q (q (w 0x3d430f474f8726 0x1d4e26680dd0cea 0x1d4c01a874f0461 0x8c61b883770b3a) (w 0x36c00280630109 0x1122042c0dd032e 0xd841b184c1014a 0x150432282a7053a)) (q (w 0xbc404280370082 0x137c2588291083e 0xe341c785050a12 0x23c1138087073e) (w 0x133431886830d0a 0x3d411886570726 0x167401785ed0c3e 0x89410740858cea)))))) (q (q (q (q (q (w 0x5ac0c98125024e 0x25bc260408f82b6 0x15a052c20f1042 0x25fc0c481850212) (w 0x231c2bf4291848e 0x2ac06080bb0cce 0x8943f781250522 0x1b040e8808f014a)) (q (w 0x150433a818f099a 0x126c01785ed006e 0xe3419f8685006a 0x104322838f054e) (w 0x1a1424d878f0b3a 0x1043228035031e 0x23e01785ed0b3a 0x56c0c9842308f5))) (q (q (w 0xa4174832d004e 0x15fc333871909c6 0x38c20280b5117a 0xd42d986310d06) (w 0x191401b8541007a 0x1dc06c80ab0082 0xbc30f80f5099a 0x11a434e40e38cea)) (q (w 0xa4633a832d08f2 0x1f3442a83891529 0x2dc2bf866705d2 0x1c6427d84d3015a) (w 0x2ac07186070522 0x1a14047807701b2 0x13342d986310d06 0x156c33a861f01ea)))) (q (q (q (w 0xdc2a0803d006a 0x195c2ce80410c8a 0x3740488284811f 0x1334042855b011e) (w 0x187c07a82310726 0xc42042c6750b3a 0x21434c408f8082 0xe340f7896e810b)) (q (w 0x1dc1f240ad841a 0x38e19083f8816f 0xb4a148c4cd0261 0xfc45e84fb08ca) (w 0xe7426680dd01b2 0xef44fc42d38736 0xb4c32284cf0d52 0x16cc31886830d0a))) (q (q (w 0x840ad86990cea 0xef433342d3804a 0x133c354883d0172 0x9401084cd0d0a) (w 0xa440d181710c0e 0x167404386751456 0x17b427480770ca2 0xc9c35c439f805e)) (q (w 0x1a54169839f0c8a 0x68c0b881750c0e 0x19d430f8a2b0522 0x19442ce80870ab6) (w 0x1dc01785ed09d2 0xbd419b42d38d32 0x1a740ad86aa873f 0x72430f86070346))))) (q (q (q (q (w 0xbc2f682d3041a 0x25f42bf44698eae 0xf0c34a897f078e 0x1a141ae869d1046) (w 0x102c01785ed0c3e 0x1a721aec6990ca2 0x6c00f835d158e 0x11a400e80430092)) (q (w 0x83c09784e90d32 0x3d401785ed05a6 0xb4e2ce86750c3e 0x1ac4029805513e9) (w 0x21e404581c70e92 0x77420687ab03da 0x5c40ba8025108e 0x4d43a2820b02fa))) (q (q (w 0xb4c01785ed0d0a 0xd6c26041ed8092 0x77418f81ef070e 0x69c0b8802511ae) (w 0x181a0f7c0490416 0x1a7412488290dfe 0x187c2ce80f50352 0x2914169819b0cea)) (q (w 0x7b432881ef0412 0x3d401785ed099a 0x1dc33a861f0b3a 0x1bec21d86cc8337) (w 0xa443a28175081a 0x3d416981a90d32 0x191433a861f0b3a 0xbc2f680770336)))) (q (q (q (w 0x1a743d4869483db 0x102c16981a9084e 0x191433a832703da 0x181a0cdc6990336) (w 0xb4c0d481d10372 0x19d430f859d01ea 0xbc2f6819b041a 0x7744a981de8373)) (q (w 0x23bc1418185041a 0x66c107812f0372 0xb4c0d4802f0bda 0x19d42ce80f5099a) (w 0x1e4000419b8c3e 0x59411686068373 0x23bc109861f0cea 0x89c2ad82250442))) (q (q (w 0x1a740cd802f0bda 0x40c10985ca83bf 0xbc2f682270ab6 0x1a740cd861f0cea) (w 0x7be05f897e83db 0x40c0ef80c503d9 0x66c10982270ab6 0x17b430f8675099a)) (q (w 0x53446b40c5805e 0xed41ce80848207 0x1a6414e873906aa 0xc841da419b8666) (w 0x7b607a859c83bf 0x13c2116c61f0cea 0xc72148c35700d2 0xa441bf8645053e)))))))))) (q (q (q (w 0x36406e8035007a 0x72c2d986310d06 0x133406285d100ee 0xed4196832f15be) (w 0x19d4116859d0462 0x195c118869903be 0x66a148c22d0cea 0x19d43428321066a)) (q (w 0xa44043855b045a 0x104322802f0bda 0x66e2ce80c50ba2 0x19d41ce839b0109) (w 0x113a042c0c50ba2 0x5760ae846703c2 0x18c434184210d39 0xfc410c89dc83c3))) (q (q (w 0x187c2d9868303c2 0x174439c808515be 0xa44043855b018a 0x8b433a802f0bda) (w 0x2141da832f02ba 0x156c11686750e72 0x66c2e68695010e 0x191401785ed0522)) (q (w 0x167406285d10082 0x66c164868f0d32 0xa442ce80c50ba2 0x8b403b84cd01ba) (w 0x15d8b3a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008533760098310),(8,53198934889711963091353740),(23,133048893849655),(29,1094496220117393614),(47,7674638251770206339208),(51,481935193277063182),(58,534854176828936409132123234440),(63,117659959230487),(64,792724803412279342),(66,8928760122709215936537),(71,360331405596942367),(75,896275155826376783),(78,11677450286),(82,4908912641791555203531862099525782),(86,74055635648423441735278742),(87,2287661995112265916430),(89,85768014356507),(90,117570471193471488694116358),(91,680079280008585230),(98,133052651987058),(100,698092029250625550),(108,279240771163602966),(109,279240771163602958),(110,279240771163570190),(111,279240221072211982),(113,114905475416096),(117,981868291314892833),(124,292766414593564689),(125,10470162465),(126,85768417058849),(127,4908915114647068470241528504000577),(128,508960090112598033),(129,8929061901823307538601),(135,255045873673483133110347685906),(136,2170465435547780508135207559380998),(137,69822218100018308717183008),(138,1753174),(139,14905419600110310195234),(148,3210089279036695240729),(150,4169256927623446388768),(152,644048833722179606),(156,126455515504777),(159,69521389070625237620080840),(160,1621361293842251815),(165,128104850071694),(167,62870562861605474578579596),(170,1040455771153162409),(174,1089954132683317362),(175,133056342523966),(177,102816284008621),(193,1067478468093370536),(200,644050482989621270),(219,571983612963219129759409889302),(220,123615100178952994213257222),(225,11879694480),(226,103915862720668),(229,2914864812663677116438),(230,1094477526070509718),(231,292766964282286097),(237,8929070911221921120426),(239,114905475383328),(242,113811266068650),(243,2535583483430102762485912124850242),(246,1089933788496535585),(247,68916852234211894783967389),(249,14832607381),(253,35968457975834282608156703),(255,309520977762821076142776508458),(256,534855081124773986020482080782),(266,914292853273387022),(276,123314123386405014953541657),(278,16241279009),(280,1089936538416652375),(281,1022376496222134319),(282,32989308665882),(283,66499000234647929617866794),(284,98410250453018),(290,927794855726809120),(308,1823994135250616326),(309,292766964819157017),(311,532543),(312,133055538471123),(313,409860003831472142),(315,6715119293819445829646),(317,129208053096635),(318,127008761045161),(319,851216067862134832),(327,12470512451469747757074),(332,15369740506),(336,14647165200672710262850),(338,98531217821736868208263240),(357,1094503917571219657),(358,15637610633),(363,1486246156383649867),(364,1486246157188956235),(380,129207784546474),(385,113260167282721),(386,1941645),(390,43985767317574),(391,43985767317518),(392,43985767284750),(393,43435675926542),(394,103915862761628),(404,113259362132049),(412,14027440272),(413,516126),(417,100059920646177),(434,535964093543481376),(435,1094503917571219669),(439,73752592532275843088703636),(442,29319661219454988008554510),(446,792727002435534894),(448,396364601467789343),(449,8560329705974331457736),(456,8412710711340798935190),(463,114912791191752),(467,1026940026482163865),(472,50583642456138),(473,50583642456090),(474,53332220182560),(475,50033282596890),(476,8154447287659701821638),(478,8412701700842472407194),(485,119857237205085),(493,14832844956),(494,508960090112655377),(496,73446855664506345412321311),(497,53332488683600),(498,292751570045681678),(499,3579078210303484485654),(500,517964540790104138),(501,3948013091778883608607),(502,1089990971021189321),(503,62266394833956322886991904),(504,508942495779250208),(505,73753441105024531137265723),(506,265729972281516054),(507,563003285104230429),(508,53332488618016),(509,7718363195),(512,6863017558368784269427),(513,194621209362531),(514,409860003831472150),(516,15705358563),(517,16242229475),(518,16242262243),(519,698105774689484831),(522,562985691509096480),(528,122408351372412926619615298),(531,15772434607),(542,4612194984015662948369),(544,12416622743),(548,128108541313192),(550,563012083009732682),(552,7718363198),(553,121504424427580),(554,100063880601703),(555,15839617250),(565,127001244287006),(566,1067481765285863566),(567,15906717868),(568,15906472108),(569,1094498968896454834),(575,562982392370028573),(576,8412701699742960402574),(577,990912328639144093),(579,134704335896755),(581,7718232126),(588,1094498968359354550),(589,8523422700980246069390),(590,4169256924873861890073),(593,79168125919262),(601,1040432681274720431),(604,8043483010116975058958),(613,995409330659524750),(615,13960339627),(616,1523830),(617,1751936541212688390),(618,563012083009683516),(619,14315123789751604543522),(620,14499591230488700059682),(621,15089887040847405711394),(622,3318025),(624,14499591248083033849922),(626,14942313105852063088706),(627,113811198918822),(628,127005875372207),(629,8043600124601765904416),(631,3579078213603831308302),(633,508960089509019662),(634,563003285842837578),(635,414381198463688735),(636,133056746512539),(637,15052993570294320398402),(639,3187019),(643,247614909629780805311978291224),(645,3579024168757156331537),(647,12483674158),(650,31738066224962816010682402),(651,102266997989527),(652,1026942225639629000),(653,481935743771099215),(654,562985691509030944),(655,8412670174545434517646),(656,133605831188693),(657,4612194960923368480800),(661,1058459725644046478),(666,62569364289242712597422128),(675,133604757168309),(680,6309052211978114949137),(689,127008761307337),(695,1035945572509343772),(705,128108541386920),(712,15704367200),(714,15368724513),(726,1035946125889749142),(732,9003105606939157643476),(735,1067478470241165512),(738,120410416423054),(739,1058459723429658766),(740,103916332564659),(742,129206576603281),(743,517963990832963606),(745,8966104026902922125513),(750,126458199982199),(763,7896044216647773003834),(794,7896134288640320413774),(797,508965587939491900),(804,1035947775424913498),(805,122406174417886809864421391),(806,1022428724232855659),(808,133056343752823),(821,1094498968963571890),(836,98967590600828),(837,1053968768856678506),(847,1094495120471548102),(848,1094498968963571893),(849,9664077871),(850,508960089509019718),(851,125359158403281),(852,113813011112078),(854,1062978718636040394),(855,6825858292964244324381),(857,837722313356206107),(858,1094503917638443206),(859,73448811145479500027363354),(860,436897547735801887),(861,240188176272914178472988114975),(862,1035907085978312785),(863,79171347423262),(864,1035928531555958934),(865,1058466873409683663),(866,453131391495040714955578146842),(867,1094495670428688586),(868,1115127104774152607910333941118177508008804358),(869,8412692695292820635790),(871,1040449725382910150),(872,1026937277300465809),(873,584376615431939793531317059724),(874,1035945575932575886),(875,1058448728514674830),(876,1094477526137757846),(877,5755676919061778128928),(878,101167352135703),(879,1491007),(880,508960090381475872),(881,4612194984015730270287),(882,8966135553749580988598),(883,1089973926376104090),(884,481917598943272974),(885,9664208929),(886,1040450275608510671),(887,8043712770668483002454),(888,4169256928722152669222),(889,8412710711340798976150),(890,129758144102575),(891,56221765875503560011464736),(892,1099011915513651410),(893,1044962122311065775),(894,292766964349403167),(895,292766965087731744),(896,86322065391674),(897,8523287566047081267248),(898,1040449725382910154),(899,8966176092743230144678),(900,129206173704365),(901,516155),(902,117659958960192),(903,117659958960158),(904,11745468561),(905,117659959001207),(906,1040432131183337622),(907,8670996659618042208458),(908,14315123807345938333762),(909,842273747780321437),(910,96218677297307),(911,69823878640316744065187990),(912,680093575471693855),(913,4612194984015663161404),(914,4612194960923368357905),(915,133606032556210),(916,16309330098),(917,103366643826843),(918,12617998514),(919,8670811988390934077609),(920,436884901942657053),(921,1062978718233223343),(922,133055269232704),(923,1094504467595583658),(924,1089933789570146351),(925,968388282987126926),(926,13960339654),(927,7600842219892030832662),(928,1040432681274695830),(929,1044962120432017583),(930,1040432130981970062),(931,1040443126635159694),(932,7896143326083057901743),(933,85766269542459),(934,1425471),(936,292759816382890001),(938,15906611372),(940,113812004274351),(941,752127529204310030),(942,292766964349526048),(943,123617277192009961460531234),(944,14631010397),(945,129207314825403),(946,15906513068),(947,14295900304),(949,792727553399988360),(950,102816753819802),(951,121509928083611),(952,3947882487389488463886),(953,4169243409676329164814),(954,563003285842821152),(955,2914864804417272725521),(956,121510196510876),(957,833263242205184032),(958,64987511112390551941013536),(959,1094503917571203273),(960,15772434587),(961,1058466322848465038),(962,1040455773166624934),(963,15772434575),(964,601708682971479263127449272524),(965,8523413693780991590574),(966,508966136890007599),(967,8929260061856581927062),(968,130299711848496),(969,539798077491979422358560825366),(970,463901001410535438),(971,125908511481958),(972,797205857883873312),(973,103915594293390),(974,96218677321870),(975,1058466323049865370),(976,95667175825457),(977,563003285641101341),(978,972895730905194646),(979,1094495120404332698),(980,563012083009585200),(981,1040449725315760270),(982,13960339611),(983,9003047054645235482792),(984,702630265642000443),(985,111605799575566),(986,111612242813070),(987,120410617782426),(988,837728358858350635),(989,120960977617099),(990,14765744338),(991,128108541313201),(992,8486475169637500305608),(993,563012083009781840),(994,126456253759655),(995,1094477526070542490),(996,508966136822759441),(997,134705006485564),(998,120410617757883),(1000,133604757135541),(1001,119311374598343),(1002,113812742299790),(1003,1094495120471548054),(1004,4612167953620597465117),(1005,1094498968963555482),(1006,292766414593589277),(1007,1058466322915647686),(1008,4178622088756395472918935939309590),(1009,3210012709596625584153),(1010,1094498968359362743),(1011,64877696344126),(1012,127007620407462),(1013,54408008319258493353902094),(1014,133603280773303),(1016,8117414155484147163281),(1017,8375664084311025746090),(1018,56220806406092907102855190),(1019,2287607951916737413137),(1020,124806986391724),(1021,129207784677578),(1022,8523382168583667310797),(1023,515043509127709532471063355532),(1024,1040449725517127830),(1025,563003285842771994),(1026,2398324445156013711374),(1027,1099011914909311159),(1028,508966138433773641),(1029,355810211233259542),(1030,436892599530545169),(1031,294663884419202946561789394975),(1032,7969961757748177854478),(1033,1094503917571113162),(1034,7453250304037310570638),(1035,1094503914618151066),(1036,563003285842886688),(1037,126455716888743),(1038,8117288054694580748433),(1039,1026919682966675601),(1040,128108541313191),(1041,1058470169796755610),(1042,9039999095634050605222),(1043,127006881996969),(1045,8966135536155247419546),(1046,4612194978517701885969),(1047,1040450275608436886),(1048,4169450602749730758703),(1049,1089991520709853371),(1050,995357646566055968),(1051,1044962122311327951),(1052,127008761110697),(1053,133605830877365),(1054,3578947591070816616470),(1055,436899747497394202),(1057,819708464737247286),(1058,8486331036855090659496),(1060,1053911038724636732),(1061,113813011087505),(1063,481935193277063238),(1064,64876488146975),(1065,4169256927621634318353),(1066,8412701696994047139994),(1067,103916131229862),(1068,562999986703556637),(1069,544757697290793403921059741836),(1072,8929206035155875692742),(1073,133605361377451),(1074,103366643802266),(1075,127008761372873),(1076,1058448728716075162),(1077,1094504467595583690),(1078,972895730301067417),(1079,120960977551517),(1080,129207382007965),(1081,1094495120404332701),(1082,129207382007995),(1083,129207784521915),(1085,508960090113040416),(1086,833201669352685600),(1087,1089973926376063130),(1088,11812593830),(1090,129205234262173),(1091,8929210537654111912079),(1092,1094477526137757862),(1094,1026942225773822109),(1095,8670996655768945770638),(1096,55617339886177951920021546),(1097,127008962429102),(1098,1089973376687325334),(1099,1094478076094898330),(1100,127008023060630),(1101,125358889951436),(1102,1094503917571096746),(1103,133055739773139),(1104,752135225852944398),(1105,125358889861273),(1106,133605831123154),(1107,4169256928723025002513),(1108,927840490828922958),(1109,134706416558269),(1110,65288746528717261354746001),(1111,128649303654460),(1112,5571353593511147724826),(1113,123616834470152191827386402),(1114,9003056061295472607383),(1115,133605831139541),(1116,1026924631440031901),(1117,4169256928723025125408),(1118,123615100291544634567647238),(1119,122407096840658888262115334),(1120,122105197422654854925770786),(1121,2398355985747708993565),(1122,102816485294234),(1124,3357663238224448061471),(1125,1058449279075868826),(1126,113813011087535),(1127,119861331804371),(1128,1035930730847658126),(1129,133605830910133),(1130,8523422699330979070151),(1131,8929061902373466005673),(1132,128108541427911),(1133,129208119345182),(1134,113259361722383),(1135,981897974370648096),(1136,508963937799503889),(1138,702630267789516861),(1139,1179681),(1140,102265051283483),(1141,981902378725728346),(1142,113253993013263),(1144,837768498281513018),(1145,96768768688283),(1147,32989308600346),(1149,1103498469489172659),(1150,4612194984015260254237),(1151,98967590600734),(1152,98967590600768),(1153,1040455773099507878),(1154,4612167956919938048026),(1155,1094503917638443174),(1156,102816753819818),(1157,101716571013289),(1158,121510666354899),(1159,842269349196808334),(1160,833262149740863630),(1161,4390834055680904208416),(1162,1094495120403939471),(1163,981870484633411611),(1164,8633639238577267539998),(1167,7600567523956274872380),(1169,124801818386474),(1170,128651249950750),(1171,972895731106365592),(1173,102816149790865),(1174,966715),(1175,981897974974726225),(1176,119853277749278),(1177,129204495949967),(1178,129204831051806),(1179,109412682432649),(1180,1103511113872875695),(1181,927841585306673206),(1182,1058460825156141226),(1184,65288783476248604570755208),(1185,927841582420713487),(1187,126456051982432),(1188,129204428857489),(1189,1925349),(1190,1035946125620854867),(1191,11812593819),(1192,8634058072793662742587),(1193,103366643802269),(1194,927820695659610193),(1195,1053967119656853683),(1196,1094475876803190950),(1197,1067482319471222954),(1198,508965587134185520),(1199,1058472370632253582),(1200,8634098664021563957402),(1201,8486448143087906242624),(1202,118209782366361),(1204,563012083009781808),(1205,124806650757288),(1206,8412557571359201657000),(1207,134706416476340),(1208,1099011914909573335),(1209,4612194978516896579613),(1210,123615100178952994213257234),(1211,990912328102273181),(1212,8929246549407895470222),(1214,4612194984015327404061),(1215,68915671624569631903293594),(1217,1094478076094898346),(1219,963872585039691799),(1220,5313171257166150369310),(1221,98967590600800),(1222,1035926881885814886),(1223,966718),(1224,3947895998188370518033),(1225,8966144560948835467414),(1226,1094495120404390089),(1227,355825057190371342),(1228,8412557571358597644445),(1229,4612194984015327404091),(1230,1094498966815842487),(1231,6862621191014107570198),(1233,539805937133561809179447034001),(1234,8633913958155342544954),(1235,516143),(1237,1058472370632253615),(1238,6936696433977169379421),(1239,644064778452729887),(1240,842272098311438490),(1241,8929210537654179291290),(1242,129207784661167),(1244,914281307998478367),(1245,1058472919918108847),(1246,129207784399023),(1247,833228057832972320),(1248,113811198918825),(1249,927827290380312637),(1250,123315045737123898500644930),(1253,644062579161038879),(1255,1002758937318736161087940681743),(1256,1103503417291497651),(1257,6715047236225407901710),(1258,7859141725703172726934),(1259,788225053955334286),(1260,842269349196734606),(1261,65892065542198983366279192),(1263,824254950418817166),(1264,129758144454826),(1265,7600567499214243053606),(1266,981863890114289680),(1267,504438896353214496),(1268,981870488190181403),(1269,3357573159633824243729),(1270,8043185775841915568160),(1271,56523849801464234482458638),(1272,8966158054153451397289),(1273,103366643785882),(1275,584374197137547170308611612812),(1277,66196547657538609962229900),(1278,7674566196924947480712),(1280,1035883995898552411),(1281,851283145185796126),(1282,1053955570891857998),(1283,62266653421680964301078556),(1285,62871558931740610635374734),(1286,1053962166686457949),(1287,544750745893543643508466991252),(1288,1049464071731642537),(1289,1277985),(1290,120409074057386),(1291,1026919682966642856),(1292,100063545024542),(1294,126456051982451),(1296,1053944574902657067),(1297,927843781712404495),(1298,1053968764628787306),(1299,1035907085977919535),(1300,83569393541151),(1301,10201341985),(1302,1035927980054863896),(1303,98967590600816),(1304,1094503917571096749),(1305,927827291655610446),(1306,963853891463290969),(1307,126458199507063),(1308,8966099523852983263413),(1309,128656685768782),(1310,1053955568677011516),(1312,56826155070416369027842188),(1313,8043618147242854309910),(1315,4612194984015662809105),(1316,4612194984015662800913),(1317,1094495120404119727),(1318,4612194978517702271008),(1319,8154384211972057055372),(1320,981886981669904411),(1322,1040449725315760273),(1323,990912328639266973),(1324,1053944575707963435),(1325,114363102445713),(1326,129206509420689),(1328,126451824091248),(1329,133056342974576),(1330,1089997567486255182),(1331,1040450275608486038),(1332,1089999768120123498),(1333,126452159668339),(1334,119310837670039),(1335,43525941701110665952231454),(1336,8043483010116975058966),(1337,1040455771018895529),(1338,117655731068958),(1339,702640713217220636),(1340,126458199466096),(1342,8043428996612623147089),(1343,460557220555862567430465732640),(1344,680086977596620831),(1347,73450656103665879947215002),(1348,100617126535337),(1349,6899884019420209848474),(1350,15772278959),(1351,1058472370632253585),(1352,1026941125121343645),(1353,6752314571529672384654),(1355,102814739316764),(1356,56825306493165181198278796),(1357,13825064993),(1358,126450683093025),(1359,102814739865633),(1360,62871558931738411075223692),(1361,66497856869826268782346380),(1362,74054823978158554413744268),(1363,52896777140704958566850592),(1364,85768417288256),(1365,126458200187035),(1366,508957340729606174),(1367,126456051982448),(1369,102816284008602),(1370,3947895998188437757966),(1371,851216066922536992),(1372,508966138500620335),(1373,539798076791232854780308357137),(1374,990912328639266987),(1375,1089991520709894331),(1376,96218677297201),(1377,133605428519125),(1378,972895731106586825),(1380,481918149437284378),(1381,1094503916833038551),(1382,129206173646989),(1383,70730204155664050361434138),(1385,414381199000559647),(1386,648586521364127759),(1387,1035947773277429850),(1388,126456051982400),(1389,562982392235819038),(1390,15704342561),(1391,53332488683552),(1392,1035941176207663182),(1393,819734305005428752),(1394,14832845001),(1395,14630469665),(1396,6912720951),(1397,113259361976353),(1398,6419876808651683659807),(1399,571983612963129057768875982880),(1400,680077630741143578),(1401,113256207884318),(1402,8633513125693006331918),(1404,508942496047685664),(1405,4612167953620597735453),(1406,12482723873),(1408,579393721486821979071785066526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561585,get4 s2561585 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561585 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16740ae87f70a81 0x17442668077045a 0x1e410e415d818a 0x135c26c84d309da) (w 0xbc2d986310d06 0x13340bd88908337 0x3142e8802f0bda 0xed433a417b82ba)) (q (w 0x18c002800083c3 0x1040e580db032e 0x195c1c98200800b 0x3142e880410462) (w 0x299c32b40638b3a 0xf741c982018462 0x150434c815d0cea 0x8740ae80fe843b))) (q (q (w 0x1a7207fc61f0d32 0x1a642e6869508c6 0x50e0a18514843b 0x78c0bd821d08ee) (w 0x174439c85b30426 0xcbc19080ff018a 0x107c0f083270c8a 0x187c1f886990cea)) (q (w 0x2be434c80c50ba2 0x3142e886990c3e 0x19d4193806281ff 0x1912031c0ff0d32) (w 0x3fc1c980630402 0x7443c7406382ba 0x2961c680a50d82 0x29411380850ab5)))) (q (q (q (w 0x17b41c9838f054e 0x1a6439c815d005e 0x18c32880c50ba2 0xa9c4df80a4810b) (w 0x187c01785ed071e 0x1a640ae80c50ba2 0x24a07fc0630ca2 0xcbc27d800700d6)) (q (w 0x45c0cd84dd076a 0x49c0bd86c909b6 0x84c10c821b041e 0x18c434182850506) (w 0xbc2f684cd0b66 0xf4178815d0c3e 0x1ce4042855b0202 0x19d406285d10d32))) (q (q (w 0x194434280ff1136 0x83a003c59d00c6 0x167414282130eb6 0x17440ae86990e72) (w 0xbc2f6861f018a 0x292003c007099a 0xea4113838f054e 0x31401785ed000e)) (q (w 0x1e031865102ba 0x83a035c0ad0981 0xe3c03582c11042 0x1a642e8861f137e) (w 0x3140ae80630ca2 0xed2017c02f0bda 0x1914193802f0726 0x7b433a8699000e))))) (q (q (q (q (w 0x2a2003c6750c3e 0x37a017c0cf0d4e 0x1144fe40638082 0x24e137898e810b) (w 0x172052c61f000e 0x253a056c307003e 0x263a062c09d0352 0x1044cb40df84da)) (q (w 0x40612f8af881ff 0x57616282bf0fbd 0xc5a0bdc9a7131d 0x786154819b81c6) (w 0x1f220f6c32b0621 0x6a4399853108c2 0x1b5c397801f0086 0x18744e0860d025e))) (q (q (w 0x1d3438585f102e2 0x92c31d42018dbe 0x18441e18865078e 0x14c4195830f05aa) (w 0x6fc01a801b003e 0x183409781a1034e 0x17c40b8861d1382 0x186c36f874d0e16)) (q (w 0x23f430e42018402 0x82418a81a0843b 0x185c124897f10ca 0x1c2c2f881710dbe) (w 0x2bec310422d8e9a 0x17c411680bb0ad2 0xc54440422d8e16 0x92443282090463)))) (q (q (q (w 0x8b430880c103de 0x5c410086df0c2e 0x8b63a6870b0be2 0x1c6c05d8a8b1201) (w 0x69a148c70b0be2 0x8244b681a11266 0x25e43c042bf82e2 0x186c15f82490036)) (q (w 0x80436f8617045a 0x1d3438585f102e2 0xcfc1a08962845b 0x117c30d83ff090a) (w 0x133406080230c22 0x1d0420586190612 0x187c116820d0392 0x1d3438585f102e2))) (q (q (w 0x221c3cd42bf8dbe 0x1844242833f0b5a 0x1bd430d83ff15f6 0x18842b483150316) (w 0x133415f897f10ca 0x7243a086190612 0x187c116820d12da 0x185c36f874d02e2)) (q (w 0x8b638585f10402 0x184415fc3cd0d6d 0x2ac06085690c42 0x75c124824b0522) (w 0x17c40b8822d0fda 0x80436f874d0e16 0x92c10e8610845b 0x5c412482430182)))))) (q (q (q (q (q (w 0x186c38585f10e9a 0xa443108569151a 0x5c402481a70412 0x1b7c3a6870b0be2) (w 0x876116860d0402 0x8c30d85350c41 0x61c487861d08b6 0x1b64106840b12da)) (q (w 0x5c43ac80490352 0x80438585f10c2e 0x8743a0822d0c1a 0x8c2100c6df0e9a) (w 0x924432897f0406 0x8043a68171044a 0x17c400d86170dbe 0x14d4306421d8e16))) (q (q (w 0x187412080230fb2 0x68c0d485890f36 0x80c31082910ad2 0x87448886df034e) (w 0x1c2c2f881710402 0x2424092422d8e9a 0x244430b8611045a 0x17c40b88201043a)) (q (w 0x80c50a874d0e16 0x5c410086df034e 0x8743a6870b0be2 0x80c0b18900845b) (w 0x8b430d86d71212 0x17c40b8821d1222 0x80436f874d0e16 0x80e195830e8403)))) (q (q (q (w 0xeda10ec1350871 0xc84427422d85aa 0x133c02480268463 0x20ca120c2e90f5a) (w 0x80c2984291804a 0xb2601c830e8407 0x36a148c29102f1 0x1e4c04e42d3806e)) (q (w 0x9be137820085e3 0xcae53887f50bf1 0x184c2f0826b0aa9 0x5a60b489d68683) (w 0x263a1aac37901b1 0x19444c7435784de 0xd7616a880c86b7 0xd921bcc1fd06c9))) (q (q (w 0x47c0e0436583f6 0xcc41fc41c18236 0xc7416d88d486ff 0x13ea1cdc6d10636) (w 0x17ba1cbc395072e 0x94c47b439d8f46 0xffe06d859a879b 0x25b451781f10419)) (q (w 0x83221cc12f0d02 0x166c13780e70d5e 0x15f430e869b047a 0x263a233c43904c6) (w 0x1f1c137846994c6 0x4d421c817f08ce 0x11a2233c8650873 0x59421c8983026a))))) (q (q (q (q (w 0x5944b6872a82cb 0x119c21c812f0d02 0x10e6107816584de 0x14fc30e80f10509) (w 0x69c0d080430352 0x5c421c859b0426 0x22020b2c26f02ca 0x10c0e34439829a)) (q (w 0x5c4233c881034e 0x187413788c288d3 0x166c12588f30352 0x121612480bb0afa) (w 0x18742cd80f10df9 0x68402181a90a7e 0x92c2428209034e 0x82438e448582ca))) (q (q (w 0x5942428243048e 0x39c06c416582e2 0x199405c860481cf 0x12c65148612890b) (w 0xcf2269c4a91259 0x129400342c5858a 0xbac0ba845e89af 0x13763c8845889b3)) (q (w 0x1b5a26fc2e70e2d 0x68e0b981a3028a 0x202271c39310f5 0xf12040c1a90366) (w 0x214a276c3c30ef2 0x9e406e40f181e2 0x13ee26b898e89e3 0x75c13780dd0b2e)))) (q (q (q (w 0x10c473803500ee 0x23ec14b84708a0b 0x103453684c108ba 0x141413e8827088a) (w 0x5c410281d70232 0x11a2282c049003e 0x8244328881030a 0x166a234c01b0a0a)) (q (w 0x3b425845059312 0x12c651585550b26 0x1ea21ccc3990a49 0x129c00345098366) (w 0x1416282858c8a2b 0x22a292c2f51279 0x23ea29ac89b1146 0x170a2a0c9d1154a))) (q (q (w 0x5ec2e885c10b9e 0x145408a455b8ca2 0x16ce1b083508b3b 0x3044d983850f99) (w 0x18344e186fc8b83 0x6cc31045c38b1a 0x2ab42c645cb8d36 0x173e2c989310b36)) (q (w 0x1b843068a6501bd 0x17b640586428ba3 0x18dc31c83c90ba1 0x173c2f681cb0c8e) (w 0x2be42c44607934e 0x24c42c9461f8b36 0x190c45d860c8c63 0x92c30f880b0c77))))))) (q (q (q (q (q (q (w 0x2bc2322c26f00ee 0x97c30f465784de 0x187e2c4855f0b3e 0x199e05580bb0cae) (w 0x270c12380170a81 0x19d6306863b0496 0x19163338645048d 0x5c2a0880b0c3d)) (q (w 0x199c33a86450476 0x207230fc26f00ee 0x38450988e70176 0x5c423481a68c8b) (w 0x111430344698412 0xa5c4bf85350982 0x25fa14dc0770536 0x181e20c8607088a))) (q (q (w 0x1440ac87e111fd 0x21c03980cf009e 0xe4c53684370ab6 0xf0c14d86070982) (w 0x12c137809d00ee 0x164a027c24704c6 0xe4c06e805195be 0x9bc03b86070982)) (q (w 0x1064508897e8537 0x20cc1ea83850982 0xf1c14d83d70f9a 0xd4137809d009e) (w 0x13e009801b003e 0xbec04381090ffd 0xf6c27688330526 0x9bc06e85ce8537)))) (q (q (q (w 0x71408c829b0786 0x75c30f804f062a 0x824102807703a2 0x7c01a826f013a) (w 0x91c234804b0026 0x23ec260404f8036 0xa6e102806f0132 0x1cc1b683a10981)) (q (w 0x8140e8829b0116 0x2184328817a8537 0xac40308337052e 0x111c222815702a2) (w 0xa6c20c84bb12fe 0x2740eb83c30c8a 0x4c00d801f04de 0x284c07084690096))) (q (q (w 0x4fc045404b809e 0x11140ab88550152 0x106425d897f088e 0x156a1edc24703e6) (w 0x12c2333c01b110e 0x29b421b8667010e 0x22ac1ed84c10726 0x13c0708a130096)) (q (w 0x75c00f801b048e 0x11a4104820500ee 0x19b428c80268097 0x284c51586450196) (w 0x17440e58638809f 0x14613780510bda 0x191c31c83c90c6d 0xf1c1e086310396))))) (q (q (q (q (w 0x9bc123804f00a2 0x2394309404f8726 0x1d8450980508197 0x1cc02780c10176) (w 0x21c1c283a50742 0x156a027c39300ee 0x165433643db8182 0xf1c28c80510b2b)) (q (w 0xf6c2ad83c10f9a 0x22c1d583ad069e 0xe4c5368437009e 0x13e137809d00ee) (w 0x23ec30f836d0c89 0x9bc234809d13a2 0x55c0a8805680a3 0x239c05d897f0052))) (q (q (w 0xd3e20c80e11426 0x120c14e834506b5 0x111442a888d05c6 0x2744bf8607088e) (w 0xdb61a7841904de 0xca619489550ce5 0x1a8c46e85c3061e 0xe7e163839e875b)) (q (w 0x17402d809b0211 0x9c16883ad073e 0xdb418a81c50312 0x27403b81d7048e) (w 0x12c1a7826f08d2 0x30406c85ce8137 0x1dc1a7809b0156 0x130204dc04b04de)))) (q (q (q (w 0x75c025809b009e 0x11a4104820503a2 0x5643f5404b80a2 0x239c0e188dd001a) (w 0x167a027c26f013a 0x16342c985891602 0x202c46f409b8b36 0x268c509409b8136)) (q (w 0x1cc027809b01c2 0x156c04383a50742 0x130421a83930b82 0x1034137809d00ee) (w 0x38402b88e6809f 0xa5c430835a80e7 0x7402d83bd066e 0x26e1588025002e))) (q (q (w 0x1a8c46e80dd0a09 0x55c0a880730136 0x12ec0928447088a 0x94027843b0832) (w 0x8fc0b58177002e 0x144025801d0476 0x75c1378469013a 0x824102807703a2)) (q (w 0x135c1fc866e8097 0x146137898f009f 0x135c3778a010cdd 0xdc41378051131e) (w 0xc7c190844511b2 0x942678481024a 0x75c00e823f02d6 0x26e20c804b03a2)))))) (q (q (q (q (q (w 0x13c0abc7850229 0x263c027c40d0a2a 0xb343df805e86b7 0xfa408a80870f0a) (w 0xb0416882e90cca 0x14fc0228a5b0636 0x1a642cd861d039e 0xb361568114839f)) (q (w 0x37c52d851514d2 0x1a421b6c61b0a7a 0x296c26b8515059a 0x1354310854301be) (w 0x22bc0e7833106da 0xc843d682470496 0x73e206826f06b6 0x135c28a81570d21))) (q (q (w 0x1d820abc26f131e 0x25da166c0c10176 0x2aa4308836d85d2 0xdb42be439f878e) (w 0xf4c1cf8af90cca 0x184a1b6c3c70792 0x92c1b6867315f2 0x73c0ab82cd048e)) (q (w 0x73e137809d081a 0x49400d818b048d 0x102c2158445063e 0x73c175845d10ee) (w 0x7440eb84190136 0x26e234804b0412 0xab408a851506ad 0xbac43b840b086e)))) (q (q (q (w 0x26c025820903ae 0xc4014833c839f 0xdb6354831b004e 0x56404383ed0019) (w 0x1141ab81c30ca2 0x13a006c97f06da 0x1141ab84d70d7a 0x1d840c488af004e)) (q (w 0x12c102800d038a 0x73c206843508d2 0x92c104809b03ae 0x25bc45a400d847a) (w 0x19f2027c7cd1066 0x197c340866d0e46 0x744027800d02b3 0x10340ab809b040a))) (q (q (w 0x75c104804b039e 0x118c332400d8496 0x13142c88a0d0792 0x14d42608497098e) (w 0x3417482df02b2 0x55c04d82050496 0x82402581cf081a 0xc841ad400d83ae)) (q (w 0x55e13787ad059a 0x13042a0876100a1 0x1b540278321070e 0x5c01284cf063e) (w 0x8140e88247003a 0x55c04d840d086a 0x75c104804b039e 0x13c11d800c809f))))) (q (q (q (q (w 0xa6435384c0801b 0xa6c17486451156 0x98c1a7836d029e 0x11a410281d70476) (w 0x12c02280bb01c2 0x3450988e70052 0xdac14883d8809f 0x5ac26782fb010e)) (q (w 0x22140698a41019a 0x2ec014804f048e 0x340708a1311ce 0x12c0e881d708d2) (w 0x1eac175840c801b 0x13ec337404b8f0a 0x1460d98968809f 0x4204dc7811045))) (q (q (w 0x5cc22d40118056 0x182453f85f882af 0x118c30d41598c0a 0x11ec23a85cb0366) (w 0x2c41aa88588313 0x92c3f685668387 0x15f40d98af90a3a 0x1c3c089859a838b)) (q (w 0x73e12f81c306e2 0x12ac0e781c30b2d 0x73c0e18588839f 0x118c30e41c384de) (w 0xd7c01180d4839f 0x101c37c85b906c6 0x8f61d7834c83a3 0x127c11e82390929)))) (q (q (q (w 0x5fc2f880b903a2 0x4940b6c16d0302 0x101c0ad88391076 0x73c30d873710d6) (w 0xebc28a837108c2 0x12bc2eb81c30ad2 0x12ac30c85890c2e 0x16240ad816c839f)) (q (w 0x185c1b881251462 0x175c203883b1072 0x12ac30c83af095e 0x3fc04e416d8a2a) (w 0x1ad437d860d053e 0x127c14e84430ac6 0xbe40c6818b03a2 0x28c4168816d08b6))) (q (q (w 0x101c41c883b024a 0xebc28a837104de 0x162430b84af0bae 0x1aea0b6c4ab0c32) (w 0x8f6309818d8792 0x260c0ad892308e5 0xa4628a81d706e2 0x240214cc22513e1)) (q (w 0xa4214dc72d04c2 0x75c14c829b04c6 0x5b430d823d0be2 0x175c2c48619039e) (w 0x1454257826f0ad2 0x5b60e183af0956 0x73e28a82630fd9 0x73c0b181c50139)))))))) (q (q (q (q (q (q (q (w 0x75c0b681c304de 0x140416b41c58a2a 0x79c15083b108c6 0xcb4197839506e6) (w 0x129c1fc8adf0dc2 0xf2425785e30bb2 0x7140e7c5e10bd6 0xae40a141c5895e)) (q (w 0x73e25781ce8287 0x4d4444877b0349 0x75c23941e78812 0x21a405d856e847b) (w 0x75c1b881e7080e 0x2ec40b41e78a2a 0x14541b884070ade 0x6cc130857c8523))) (q (q (w 0x92c0998283024a 0x22c11181248533 0xa6444481cd10ae 0x75c396809d06e2) (w 0x21f444442238a2a 0xa4411184088537 0x79e20b803503ce 0x2ec03b80dd0abd)) (q (w 0x1fe428a81d7041a 0xdc428a823d03ce 0x51c3b681248447 0x37414c85968523) (w 0x8340b88077013a 0x1f1c125829b0522 0x105c0f38223112e 0x7140e781d7047a)))) (q (q (q (w 0x12ac28a837104de 0x7160b681c3075e 0x25ac2508a390981 0x73e3fc8133085a) (w 0x35c06686a70f59 0x22c018809f0132 0x10dc53685350bfe 0x13020f3c4450bfe)) (q (w 0x111410781e7104a 0x17fc4ac8265024a 0x17520e7c1cf0ff2 0x17d20f3c4af0416) (w 0x5f437087450092 0xf24028809d09d2 0x1754260843b0bf6 0x18142038603095e))) (q (q (w 0x12ac30085150912 0xe4c40c85fa8447 0x79e0f382230537 0x14243d48ac10139) (w 0xc840c8831a8447 0x17d40ad82d10446 0x118c371844f089a 0x79c11389870c0a)) (q (w 0xff42c3816d04de 0x159c0e784070c06 0x175425586010386 0x14541d781c5095e) (w 0xfc430241cf86e2 0x4d404e816d0426 0x180425785d5039e 0x79e13784ab038a))))) (q (q (q (q (w 0xd418e83210a11 0x14ba111c09d01ba 0x17ec36583dd008a 0x83424484c10756) (w 0x88c03b898706ee 0x161c25785d506e2 0x145420386030bfe 0x17d2111c4ab0c02)) (q (w 0x180c1fe82230dc6 0x12ac3008515080e 0x10b421881e70c0a 0x5b413781cf026a) (w 0x12ac30084af0baa 0x127c28f41cf838a 0xd401b84c10a5e 0xddc2fb80dd044e))) (q (q (w 0x27414d85fb1032 0x17542ff85870df6 0x158c1b88515095e 0x1d120f3c4ab0c02) (w 0x1754274817d0092 0x88e2558601095e 0x1454111883b11e1 0x180425785d51072)) (q (w 0x29342fd42238956 0x79e30281e70bea 0x74214dcab90c09 0x6040bf829d093e) (w 0x180c518845b05ba 0x6062ff846108c6 0x60414d82230139 0x110c21d83710c0a)))) (q (q (q (w 0x18040f3844511e2 0x12bc2ea883b0956 0x240a0c0c515075e 0xb4451841d1826a) (w 0x118c1bd860301fe 0x2745118ab901ba 0x23c40c085f503a2 0x20ec0f3843b088a)) (q (w 0x159c2c381cf0c0a 0x9bc0e285d50c02 0x12ac28a84af06e2 0x1f8a0b6c16d0386) (w 0x10120c0c0b9099a 0x6042ab82270dba 0x72425583710bba 0x186412980b9046a))) (q (q (w 0x60625585970956 0x1d120e1c76107f1 0x1d1455541c582ea 0x2a2409241cf8042) (w 0x19240c0869083cf 0xbd418e41818956 0x1dc1fa4223863e 0xa8621788208537)) (q (w 0x120215cc00d041d 0x58c09242d7804a 0x18f40eb87c50442 0x9fc3f6432d828e) (w 0x1c5404e81b30426 0x1834137820703ae 0x1bc213fc32d0c86 0xcbe321832d84de)))))) (q (q (q (q (q (w 0xd3e06088fd0c6d 0x191c197815b0492 0x92c3208643140e 0x191c1a7856c865f) (w 0xcbc0b582630492 0x101c32087ed0496 0x183432181d7100e 0x4d404e8133024e)) (q (w 0xc0c31d432f84de 0x4943f6824b04c6 0x4cc04e832f0942 0xc0e31e826f026a) (w 0x2ec2b680e70b19 0x75c13782490156 0x2baa073c0770c1a 0xa0c197c0e10ed6))) (q (q (w 0x27409c881b0366 0x9bc12580e702e2 0x9fc106860d0c86 0x75c396830303ae) (w 0xcbc57c809c8273 0x22a40a681530872 0x92c0f880e702fe 0x4e40e688890e5a)) (q (w 0x75c13786430c1a 0x12dc3fc880681cf 0x4e63f6888902fe 0xa040a9c0d90b11) (w 0x92405580bb1426 0x92c44482130272 0x4e603b81d70fda 0xa0c062caf90189)))) (q (q (q (w 0x92c50980d90b36 0x73605d80ab0fda 0x2ec0e68a1302a5 0x1f920a9c0770156) (w 0xc7c36a84090712 0x20ac20e8124839b 0x73409984310922 0x5fc00e8025063e)) (q (w 0x4e40a987c7102e 0x1c9a09cc7ed03ae 0x1f1c0bf829112d6 0x54e0f8814703ae) (w 0x10c44b581630f89 0x8c00d831f133a 0x8340a381f102a6 0x75c3f681390422))) (q (q (w 0x225a073c26f01ce 0x75c106821102a6 0x51e3fb85308273 0x22a0a9c2b90415) (w 0x106c0c141638696 0x60e0d98a2082ff 0x2012057c70b015d 0x46400841cd81da)) (q (w 0x82e13c81948023 0x57a108c2790f25 0x12ac4c7415f8402 0x73e00d81ce84ff) (w 0x278a148c70b0d75 0x9b436d42b9934e 0xc0e100873e84db 0x2bba197c70b0d89))))) (q (q (q (q (w 0x9e4002434f8e16 0xd560608ab2800b 0xd6e35485bf0635 0xedc1d880ab1359) (w 0xdb6450809c86d7 0x167a150c2c10541 0x10ec47042c195aa 0xf0c380856686e7)) (q (w 0xdee1d783c707a6 0xe562cb84ab0b1d 0x42177c2f505dd 0x6c437f40118036) (w 0x12ac0c0860085eb 0x6c00f83bc873f 0xf6e28b8492875b 0xfa62a9807d0bbd))) (q (q (w 0x30e061801501ad 0x167a06bca0f01a1 0x8b21fec58715b6 0x2374105422d8172) (w 0x1b842b644358d46 0x17ec256892c886f 0x14ea21cc66f0bc2 0xb3c369444795c6)) (q (w 0x165c5748584859f 0x202a234c6df08c3 0x1154348447580fa 0x120e5268ad688ab) (w 0x125607080d31425 0x19cc29c89550591 0x19c416a85930c72 0x1352164c65b0c72)))) (q (q (q (w 0x12b430044c78ec2 0x94c13544cd8baa 0x153403e83e68a03 0x147433b45058c22) (w 0x14660de89488a2b 0x16242cd81bb0a51 0x15321fec3fd0a3f 0x14f606e85d700fa)) (q (w 0x16222a0c3270621 0x191a29ec26f0a7a 0x104321455b8792 0x1404309456f8b36) (w 0x159c12f86088b1f 0x30c06845bf8e96 0x3462ad86368187 0x11ec23b83271475))) (q (q (w 0xf0c44f83c48ab7 0x11640bf845e8b83 0x117e1748a9082ff 0x4a22e1c201131d) (w 0xc9c30640ef81de 0xbb443941298c3a 0x11c4010845c8b9f 0xda426084490232)) (q (w 0x2234203829d09da 0x112617387fb082e 0x112418082fb0d59 0xc9c302430185ce) (w 0x119e0ba84668893 0x2b7c1da83251389 0x6f40df88fe864b 0x263a2f6c92b0ba3))))))) (q (q (q (q (q (q (w 0x46c2f6433b8676 0x284c50189528bdb 0x10bc10745ed8bda 0x17de0438227071e) (w 0x159a303ca69131d 0x245c2fc80b10166 0x15b4128860c8163 0xcbe03b832e8167)) (q (w 0x2ba30fc7a70075 0x15cc2c9863b806e 0x166a333c04d01f6 0x15f233ac63b07ba) (w 0x3ec333867507ba 0x1cc42c44675809a 0x18ee026863b0946 0x108428981410ee5))) (q (q (w 0xdc1bf847b0576 0x15d62b58575036a 0x15f453b855f0b02 0x24b433386750c76) (w 0x18ee02680fb134e 0xf72333c2bb08f5 0x29dc2af85810aea 0x1364d3804d0afa)) (q (w 0x15d61a383a30719 0x19d60b081ff131d 0x170a341c4070f0d 0x1a0c30c46858956) (w 0x245430746838d0a 0x10a2341c01b0d06 0x12b42e1412b8256 0x205c214c6190bae)))) (q (q (q (w 0x142c30945c38036 0x2e4298860d0402 0x170c2c486110be2 0x142e34180490086) (w 0x2e42f880e70851 0x274341861105a6 0x239c29882010a16 0x142e02283090b12)) (q (w 0x10ca2e1c2eb1199 0xb2c14e44bb8976 0x2e41db42cb86ce 0x1a4412f857886cf) (w 0x1a3e25e81528d0b 0x1a5629f80370b35 0x1a4234cc5150bf5 0x1aae300869d8a46))) (q (q (w 0x1ab608a8a790956 0x17ec33985230ced 0x1ac60d9847a8d5f 0x23421cfc39f0229) (w 0x133c01346b58092 0x1143d682df005a 0x1aee55b82468d6f 0x15cc2b682cd0dc1)) (q (w 0x15e235eca130afa 0x45426b86c5855a 0x8c245898f063e 0x15fc13786bd0036) (w 0x6cc35d46bd83ae 0x1d0438f809d02d6 0x1af400685690aee 0x36509857d04de))))) (q (q (q (q (w 0x92c38888a70a4d 0x274097886512da 0x342bc84d701be 0x15dc0eb86bd1426) (w 0x15f413781530ad2 0x21145098298801b 0x46c08f8171013a 0x15a42bb89b10492)) (q (w 0x34396826f02a6 0x2a7c41e8a968533 0x9bc2b982990156 0x36006820d00ee) (w 0x9bc2be80c50dfd 0x342b385690b7e 0x1e6444040c59426 0x1aee291809c8533))) (q (q (w 0x15f435ec7250a4d 0x1aea364c5690b02 0x16042be86c90086 0x131c2bd46bb8ad2) (w 0xc14016845d09da 0x16fc2c0857d004e 0x3142b48a130d76 0xb6137800d0ace)) (q (w 0x102441d84d71259 0x5d409281130af2 0x15f42bb89df0e22 0x15a450986bb0b7e) (w 0x316137800d0ace 0xb4062812d0139 0x15a450985bf0afa 0xb6137800d0ace)))) (q (q (q (w 0x159c2df812d0af9 0x3162b48a13001a 0x940628aa70139 0x284c35d8581005a) (w 0x9bc00685670ad2 0x159c2c0857d0d7a 0x362b48a13001a 0x12bc25686c50229)) (q (w 0xc8453b8a5b131e 0x342b2826f0ae6 0x149c026809c805b 0x15cc52a88cd01f6) (w 0x12b42bc82ad04de 0x15941ab84af022a 0x284c0e1404d801a 0x15cc016804d05d2))) (q (q (w 0x140c14782a4805b 0xec4034800109fa 0x226c34f40019006 0x1d84000404d85c6) (w 0xa7c001804d0ae2 0x15842bb830d09e6 0x15cc19385810ad6 0x15b42be82d10afe)) (q (w 0x12bc08a84ad005a 0x600685650952 0x284c2be802d086d 0x1b1c1e540038ae6) (w 0x15fc0008003078e 0x15cc25784a9022a 0x61ab800d0aca 0xe0d481b306f9)))))) (q (q (q (q (q (w 0x2742b3892b0a4d 0x9b420a81a90376 0x15a42c0857d050a 0x9bc50980010426) (w 0x3613782808003 0x166a016c95b08b5 0x1052026c59f0f86 0x88c14e406983fa)) (q (w 0x12b40748596818b 0xe841a387c081f7 0x2b143e041bb852a 0x1b1c1e383e28387) (w 0x19ec1c9889b05c2 0x2abc256863f064e 0x8bc1a584990812 0x12bc08a84a9000e))) (q (q (w 0x173c1ef426d83f2 0x9b456587c10526 0xd2c11784990812 0x1c0fc84af022a) (w 0x9b6256866f0952 0xa74361876f0f3d 0x19ec24c85d30812 0x3ec3d142818696)) (q (w 0x1a44363888d0af2 0xe4c1d2889b05b6 0x19ec117826d0502 0x1c0fc84af022a) (w 0x3ee256866f0952 0x102428b83010d85 0x6ec45b87d70926 0x3ec14a83a1093e)))) (q (q (q (w 0x12bc08a834b045e 0x19ba07dc4a9000e 0xf842cb426d953a 0x3ec56b84a9000e) (w 0x1a4430c825303f2 0x1e256866f095a 0x3ee0ec85c91545 0x31615687970189)) (q (w 0x312140ca4d0c21 0x1302147c6ed068e 0x74c23942a587b6 0xc161c983dc8603) (w 0x32606487b30789 0x832186c3c706fd 0x7a438a437d844e 0xec6012831e83d3))) (q (q (w 0x44a0dcc1b90451 0x6143f9411384de 0x4d40d084b30486 0x6f416882028487) (w 0x185c0a6896d0e12 0x18340d086d7006a 0x5cc30e813509ce 0x1e02101c13502a6)) (q (w 0x5cc10188690486 0x68438481c682e7 0x10c259890b026a 0x80e0ba8745003e) (w 0x77408fc11f08cd 0x5cc10181350206 0x5ce2dd84e90b76 0x285c48081870e6d))))) (q (q (q (q (w 0x241c0e984e902a2 0x5cc10181350c2e 0xf9c30841738b76 0x162430984b1078a) (w 0x4d448180870712 0x183a101c077043a 0x80410187850916 0x4d40b9840d014a)) (q (w 0x8401288950b76 0x8062dd81350be2 0x80411d823f10c9 0x285c44042018b76) (w 0x55409a86170442 0x5cc20682010966 0x7b429841558b76 0x187402480430c1a))) (q (q (w 0x5cc206821d053e 0x16ec0aa8745006a 0x80602485ba82ab 0x1872101c4e90b75) (w 0x7b211dc53106e6 0x8ec3a181ed853e 0x183430e85bb0352 0x80610185310402)) (q (w 0x184c47383050981 0xc844ae42038a62 0x1d0c0f6860d099e 0x186c30e81c702a2) (w 0x1d140be853102e6 0x4d410081a50352 0x24b42f841ed8b76 0x12cc24482028403)))) (q (q (q (w 0x29cc0a8814d0c3a 0x1d140be8155038e 0x4d40f68035034a 0x88425941ed8b76) (w 0x6f40df890103a6 0x13a40f681550b76 0x20443bb41558b76 0x226c3c441ed8072)) (q (w 0x292101c3d707aa 0xf84052423b8cd6 0x18e05c8062847f 0x39601b80e5015d) (w 0x1742121c0e709f5 0xc1625984e903a6 0x3ac29b8abb0cc9 0x25aa075c6110cd2))) (q (q (w 0x10c40a437384c2 0x3a607483f68797 0xf56174888d14ad 0xf542bc80e90b2d) (w 0xc8436883450d22 0x19bc36a831b0d52 0xf5e17480450cf6 0x1cdc05243db8c7e)) (q (w 0xd2e1a580a487c3 0x2920eec47d03b9 0x75405241d383a6 0xf8e25080a483ab) (w 0x29221bc4910149 0x124c052445b891e 0x101e20380a4891f 0x292206c47d0819))))))))) (q (q (q (q (q (q (q (q (w 0x123405244898912 0xd4623e8350891b 0x2921a3c3470149 0x11f41a943498692) (w 0x75e0eb80a486a7 0x1cd2248c49f0149 0x11f427c449388fa 0x12863d380a4893f)) (q (w 0x292205c47d0815 0x1f6c05244c78fca 0x13e640b80a489af 0x218227dc7d10149) (w 0x148405244fd88fa 0x145e45b80a48a07 0x292290c77f0149 0xfcc05245618d3e))) (q (q (w 0x159e2dc80a487e7 0xfb22b8c5d30149 0x1b9405243ed88fa 0x15ee23e878e8ae7) (w 0x22522bfc6a10149 0x204c05245b988fa 0x172646980a48b77 0x2922e8c47d0dcd)) (q (w 0x201c05245d392e2 0x185e4c180a48c1f 0x2922a3c5470149 0x218c05244998932) (w 0x1a7e3eb80a48cd7 0x292350c9950149 0x20ec05246bb9326 0x11ce23980a48d7b)))) (q (q (q (w 0x1942361c89d0149 0x28c4052465188fa 0x1b2623e8a648d8b 0x57a366c47d11ad) (w 0x292c052415f88fa 0x1b5623e8abe8da7 0x29201dc03b0149 0x1b1c05246d79586)) (q (w 0x1b663f680a48d8f 0x29236dca870149 0x1f1c05246dd8f12 0x40e23e81028dbf) (w 0x76a035c47d00d5 0x241c05241db88fa 0x13e23e804e8dc7 0x292073c0e70149))) (q (q (w 0x4e405242bf857e 0x1b9623e887e8273 0x292138c47d04e1 0x11f4025416382c6) (w 0x1b9e39480a48097 0x2922d9c47d0b65 0x11f42e046ef914a 0x167623e859c8b83)) (q (w 0x181a30fc61f0149 0x173c052447d88fa 0xc0618080a48b9f 0x292165c2cb0149) (w 0xa9405246078d06 0xa3e14780a4854b 0x2922bac5750149 0x8f405241bb8376))))) (q (q (q (q (w 0x142e28580a4847b 0x292341c7070149 0xc1405242038406 0xc163578612814b) (w 0x16242f883eb0c35 0x114430043eb8c22 0x11e40a184768d5f 0x1bc656f85e08287)) (q (w 0x15242f080f70739 0x3de2b283930752 0x9bc07b848b0229 0xd0e1a185d681ef) (w 0xd5a132c18504c9 0x101c4de439d943a 0x7960b381e48a93 0x184237ac275131d))) (q (q (w 0x179444d46f980ce 0x17aa37ec34b0f6e 0x17841a183f9064e 0xf1c37e85710bb6) (w 0x135c1e087b7053a 0x1d8c2f284090696 0xd2c3db889b0dba 0x15ca26bc5e50ae6)) (q (w 0x140c26b45718182 0x3041e044d78ae2 0x135e1a5857309ae 0x15c61a587bb0d8d) (w 0xf1c1c983430de1 0x20f42c246f18ae2 0x10242f0879f0156 0xd2c1a186ed04de)))) (q (q (q (w 0x1bc434f807709ae 0x16141fa85648dfb 0xd0c3b185cf0baa 0xd2c378869f00ee) (w 0x159412c845287eb 0x102415585ef111a 0x1794378856109ae 0x11fc2c242598ae2)) (q (w 0x96424b848f0392 0x22342b2834b0baa 0x135c20482ab0bde 0x15c42f286f10ac2) (w 0x69c2db425987ea 0x1f34335801f0396 0x10c412c858504de 0xd2c1a183f50812))) (q (q (w 0x1a7c03b856109ae 0x72e37e85db0de2 0x3dc14985e508bd 0x129c44d811481ef) (w 0x966137898f0bca 0xfba1fac78b1439 0x20642ef825901ee 0xd0c1c985eb0bde)) (q (w 0x52c09240f78bc2 0x96631a86388297 0x18821ccc3990a71 0x19ea1f7c5bf0f62) (w 0x12bc1ab44538df6 0x16de137828289af 0x1b9a31ac4a906ad 0x17920ecc12303b2)))))) (q (q (q (q (q (w 0x105c25484a508a6 0x1c8c32f44538832 0x2634255864f0ba6 0x1a04336841d082e) (w 0x474480868904a6 0x19f42ff81210246 0x1b9e1ab84531296 0x114c37386fb03b1)) (q (w 0x7661ab8419082e 0x76404e85950a45 0x47448085ff0d12 0x1a0413781210246) (w 0x89c1d4806a83b3 0x26fc26045ff810e 0x4744808419083a 0x138c34081210246))) (q (q (w 0x19ec41b863d0b2a 0x183c25384a50c9e 0x19b420c841d082e 0x19ea20cc68103b2) (w 0x10642f284ad1126 0x15da20cc26f013a 0x1c8c125825f12a6 0x193c2e9865f0d12)) (q (w 0x19f430785e5095e 0x105c20c815708a6 0x474480841b083a 0x1a0433681210246) (w 0x263a08ec35703b2 0x239a090c26f072a 0x39c1fe4123808a 0xc24137845102af)))) (q (q (q (w 0x165c2c48529020a 0x11ac55a858683b3 0x6c41ab8a7501ce 0x27401a85890a52) (w 0xc341e141b184de 0x6c2cd876709fa 0x1c1429482ad020a 0x6c41c28589003e)) (q (w 0x55c02481d90612 0xc242948589020a 0x39c36a8352820b 0x2943b341578612) (w 0xd3414a8749044e 0x142052c12106a6 0x13042cf859b0876 0x11ac2c4809d044e))) (q (q (w 0xd341a98361014a 0x146090826f119e 0x1d1402881cf05ad 0x22c08e81210092) (w 0xc7c3688104814b 0xd2417485930e7a 0xd5c53a808b00a2 0xbd429441b1823a)) (q (w 0x3f413780a5013a 0x117c2af82510b26 0x14409081b10552 0x22c0ab85870b12) (w 0x1141cd40a5823a 0x4840288349014a 0x4741ab8a750116 0x167c175891880a3))))) (q (q (q (q (w 0xc8452d40a5863e 0x3f6022859b014a 0x3f408286bf0149 0x1442c983890b36) (w 0x2743da88cc814b 0x6a428f81b3008a 0x1624137859b014a 0x296a028c0510712)) (q (w 0xc62052c11d0da2 0x4c207ec0450da2 0x12c4278410584de 0x27401a808700ee) (w 0xc7c028804904de 0xba412182108243 0x1d44184826f0a76 0xa3a0a3c26f028e))) (q (q (w 0x12e20f804b0fd2 0x12c10482490421 0x51c17480250046 0xe14090831d11ce) (w 0xdaa0a3c07700a2 0xcfc1db80b1021a 0x129407380ea8363 0xc241378661131e)) (q (w 0x1af409240eb810e 0x6c430084a50f36 0x474473840506ae 0x39c2d984c08363) (w 0x160c00c80eb0362 0x81c204831d1382 0xbac0128745034e 0x51c04e838505d2)))) (q (q (q (w 0x484168808704de 0x7c184807700a2 0x114433040eb8242 0x1dc12486af080a) (w 0x12c1a384b1040a 0x144137831d0da2 0x1141038087070a 0x48401182e901d6)) (q (w 0x51e0908025023a 0x54c33084050c01 0x9bc025898f094a 0x12e1a3838500ee) (w 0x290a0d8c8210981 0x27421d82490312 0x8240d88745106e 0xe1403b826f0096))) (q (q (w 0xd1c20683610642 0xc7436883350962 0x1140a3808700a2 0x9417582e901d6) (w 0x12e08e81210046 0x3ae1748123063d 0x239c01487d5019d 0x48650980e10246)) (q (w 0x51e00c8023019d 0x24341a683630241 0x82423940eb81d6 0x160c10384c08243) (w 0x1d243a281a71382 0xd341b08295119e 0x62600f80250096 0xcac0a381070421))))))) (q (q (q (q (q (q (w 0x1dc1378189013a 0x2434028808b01d6 0x12c0ab834d06c6 0x27442582108313) (w 0xc7a0d8c26f119a 0x6240d841318262 0x12c075807702ae 0x47407e415780a2)) (q (w 0x1dc137813081fb 0xba4025805101d6 0x18ec2f8404b82ae 0x41424041578a62) (w 0x41608e83bb05d2 0xaf4161808511cd 0x4140708a1308be 0x284c06c4105823a))) (q (q (w 0x4141e180ab017a 0x14403b82e904de 0x41c40e41058096 0x624073832a8313) (w 0xc2413780d90156 0x76618480e68363 0xfac11a80f50bf5 0x10ac04e84730392)) (q (w 0x16ec12580ab039e 0x30c0c482270982 0x6c40708a13028e 0xa5c1b0836304de) (w 0xd3414a82b303b2 0x6c6467890d06a6 0x1d9c137874905e1 0xa0a102c8e7052a)))) (q (q (q (w 0x76410242078f42 0x4141a683530362 0xe24045805100ee 0x16fc2f8404b8096) (w 0xcc42c9405187de 0x1664294859b009a 0x6c6025808c820b 0x4c20ecc3f9133d)) (q (w 0x66a098c26f05d6 0x4c42c9893105d6 0x6c41c4807711ce 0x4c60d8838914ba) (w 0x1fa409b81190ec9 0x741d6840b08ba 0x1e0c17384df0b86 0x4c41a5811d0fbe))) (q (q (w 0x4c60d883890096 0x9bc46683f5131d 0xd2c20683890096 0x4de17481310362) (w 0x66e137804b08c1 0x1234473824907f9 0x9401182c7106e 0x1b4420f87ab018a)) (q (w 0x1c0a102c11d068e 0x12404e84a306da 0x1b442cd8205006a 0x1b3c190826f068e) (w 0x4740d8819b0712 0xc840268598840b 0x81420684330876 0x6c41c4819b0d9e))))) (q (q (q (q (w 0x1e2c09e404d8262 0x284c195413d8ba2 0xc7c0118189027a 0x22439e8767008a) (w 0x134025807704de 0xd7c1b18131081a 0x6c41c2838909fa 0x51c509413d826e)) (q (w 0x1e141ce414781c2 0x4c420681b1027a 0x1fdc22341318096 0x9bc35a809d131e) (w 0x66e2468248827b 0xa3c01282c7106e 0x816367841f063e 0x12400e819b0f15))) (q (q (w 0x6c3ea419b840a 0x1dc052813d0336 0x4c41a3804d070a 0x29602581b10712) (w 0x4f6266840515ad 0xc840ec83f90cb5 0x184209ec13d0d9e 0x1b4433489e50e4a)) (q (w 0x17e456b86650d9e 0x29409e83470cb6 0xe2409b804d0262 0x47403b804b0362) (w 0x17ec1e486088337 0x29409e819b080a 0x6c41c48137009a 0x1361ab80770096)))) (q (q (q (w 0xb7c00c8aa10539 0x474368804501fa 0x4de00384cc814b 0x13407080a511cd) (w 0xd1c1c4804b0112 0x1882025c1b10262 0x15a4026c61307ee 0x38e071831a8263)) (q (w 0x1a2c2238a4708a9 0x1b2a09ec947155e 0x66e08e83870746 0x17520d8c04b0715) (w 0xd0c2f085df07ce 0x5c56641d98b0a 0x8261a8803a840b 0xc60188a4f01a5))) (q (q (w 0xa72108c4eb0bc1 0x4741d34243823a 0x97e08e86f284a3 0x492141c11d0d95) (w 0x47444d4125823a 0xa7608e86a6851f 0x228a159c11d1119 0x47424d42c7823a)) (q (w 0xbc608e83bc85af 0x25b217ac11d0901 0x4744bf430d823a 0xcae08e83908633) (w 0x215219ac11d0d75 0x47436d4353823a 0xdae08e86dc86c3 0x7ba017c11d005d)))))) (q (q (q (q (q (w 0x47445c41ef823a 0xe1608e8a1686db 0x137a1c3c11d0da1 0x4744cc4391823a) (w 0x79e08e81e68747 0x14d21d3c11d0759 0x4741ad43ad823a 0xb3e08e82ce86b7)) (q (w 0xe6a1ddc11d08bd 0x474447439b823a 0xb2e08e82ca877b 0xf52101c11d0405) (w 0x47440f43d5823a 0x47608e814a87d7 0x1baa0a5c06d0199 0x5044c743ef8bda))) (q (q (w 0x11942708511032e 0xd6423c847b0826 0xf741fc81b50cce 0xa242268632836b) (w 0x6d613c81b5051a 0x12c5334279806a 0x3fc2c543f58dda 0xfd2209c289050e)) (q (w 0xd40e64417851e 0xa2c14483668833 0xa2414380fe86cf 0xa2427a40ff8c46) (w 0x22c412f428b8516 0xd9e1b3858a84bf 0x12b414682870255 0xa24226412b8c56)))) (q (q (q (w 0x106e319862f051a 0x10762de84a90de9 0xbe2229c6f50b79 0x148428b824302ee) (w 0x101c22984af0c4a 0x106c20e812b0c5a 0x1134316412b8b7a 0xa2414386a4883b)) (q (w 0x117e3528628889b 0x17cc13a86750c65 0x18bc2de81b30256 0x90c0ad82f884eb) (w 0x101c319851703fe 0x6cc13a862d0a42 0x7e409b84a90c16 0x4ac2f985bd0c5e))) (q (q (w 0x12bc229412b88a6 0xe42095c12b0c4a 0x101c3c541ff880e 0x114e20384d884eb) (w 0x15ca145c28b0c65 0x1074230c4070a92 0xa2414586270c66 0x12a431781f9051a)) (q (w 0x12b431584af0c4a 0x4ae314812b06ae 0x284c2f987dd0ad5 0xa3630580c1017a) (w 0x4ac2ec844d01cd 0x24b42f9441d8c52 0x106c316441d883a 0x18ac31181ff089b))))) (q (q (q (q (w 0x1894317841d0956 0xa1c144845e83ff 0x7fe31781ff083b 0xa3220ec41d0c5d) (w 0x97c12085bd0366 0x5405e858b1426 0xba43de84a10156 0xd2c20e826f0c46)) (q (w 0x18a4305862f03fe 0xa1c22f80e6802b 0x4ac2ec862f0512 0x7fc1b385f283ff) (w 0x5fa00ac0150c4e 0x101c35e883905d6 0x54228862a83ff 0x5741d3425f84de))) (q (q (w 0x18941fa87ab0e0a 0x97c00a8357094e 0x17cc1b3862705ce 0x1c1207fc58b01fe) (w 0x1b540aec3f5053a 0x30417380150786 0x3fc12f84130c46 0xfd41388800802b)) (q (w 0x54145862681ff 0x6da00ac44d0c52 0x188a0dbc07702ea 0x1d1401a80490626) (w 0x1764144828702ea 0x97c00a85bd0256 0x1ef200ac41b0c5a 0x1e44ba412b87be)))) (q (q (q (w 0xdcc1b0425f802a 0xa1e1a2824284e3 0xa261ec835f0655 0x32a145c4450dc5) (w 0xa36125867712a6 0x20ba14ec7610dc1 0xe32173c2430596 0xb2c1738313868e)) (q (w 0x20e435e81248597 0x10d446d42e7880e 0xa2c0a2814900b6 0x5162038787024a) (w 0x52625c83b30bf1 0x5244768af90add 0x1d8450980510162 0xf8c21b80fb11b6))) (q (q (w 0xb9c24c833f028a 0x187c22c850f05fa 0x5d40b7817705ae 0x1e043c3801705ca) (w 0x101c16582f902b6 0x101c16582f90cd6 0x3744e780d8802f 0xfdc2b240fb802a)) (q (w 0x526137827e828b 0x173213fc26f06e9 0x114162428b870e 0xb1618f83170716) (w 0xd430e81cd0b35 0x156414782ad0446 0xfd2165c5eb0752 0x8c41142e78752)))))))) (q (q (q (q (q (q (q (w 0xc5e0bb86c3080e 0xffa04dc1770135 0x9bc245434584de 0x166c07a867286bf) (w 0x9de2b7827686cf 0xef21b9c0af0af9 0x23a41a243759396 0xef65308356874f)) (q (w 0x6321ffc5010c09 0x362209c26f01ea 0x9bc0cb40d984de 0x64e1378192832f) (w 0xa120ccc26f0331 0x9bc06e428584de 0x36e13780da81bb 0x1f9a088c0150221))) (q (q (w 0x9bc41e441b84de 0x10d61378850883b 0x1392134c01504d1 0x5438c4437802a) (w 0x276137809c889b 0x22f222cc015117d 0x54087445f802a 0x108600a8420821f)) (q (w 0x27120cac26f0329 0x543254473802a 0x2d600a80b488f3 0x12114c0150451) (w 0x9bc1694005802a 0x120600a850685a7 0x13a1cbc015072d 0x9bc0c6404f84de)))) (q (q (q (w 0x11f6137847c831b 0x2ba2192c0150649 0x9bc001448b84de 0x20613780808007) (w 0x18a064c26f0191 0x540dc406384de 0x6e613781ec802b 0x1dc20f6c26f08a1)) (q (w 0x9bc357445184de 0x81e13782068937 0x1a6a07dc26f01f5 0x3d42cd426f9032) (w 0x12e613784a38c3a 0xd5a26cc80b0b35 0x2ec36f44df955e 0x3b454086c089c3))) (q (q (w 0x5940eb861d013a 0x13962cd864309be 0x1b4a275c0c10669 0x202c04e88c507d6) (w 0x166c1b3880d0a7e 0x19ac16882e90c86 0x30427583c500ee 0xd9e1a5861d0ce6)) (q (w 0x137a275c0ab01b1 0x13c618484df81ce 0x137e18483f509bd 0x1a6a251c4a30ce5) (w 0x1a4c16a867309ea 0x137c32182b1002e 0x19941c7838d067e 0x75c4b244f586ce))))) (q (q (q (q (w 0x13942ac841b155e 0x19cc33284f50556 0x137e1b3838f09be 0x19cc1b3826f0cc9) (w 0x9be26f83930946 0xb2a26fc6b50139 0x13c41fa830901ce 0xf8c21684c08597)) (q (w 0x69c1f585c91212 0x14fc0b880431256 0x1524349867306ba 0x190c3328357155e) (w 0xd76165859b06ce 0xd741c984b90ce5 0x13621aec3670cca 0x274251864300ee))) (q (q (w 0xd7613782cb06ba 0x166c2b780ed01b9 0x594043809d0ab2 0x9bc03b82cb06ba) (w 0x7e409b40ed8c3a 0x826104890c826f 0x452079c0f305a5 0xe1c3d641818302)) (q (w 0x2ac2cd82d30a7e 0x14ea137c1cf013a 0x15e41ed8a2701f2 0x2f418486010c32) (w 0x27207cc1cf013a 0xd762df82cb95f2 0x162430980370369 0xd740dac5310c36)))) (q (q (q (w 0x1b0c18d839b0642 0x45417484ab01f2 0x284c137801b0042 0xc240738349017a) (w 0xd5c1a581cf013a 0x396072856881f3 0x181c29883310369 0x18640aa82f5008a)) (q (w 0x45430983570956 0x6d630e82e90942 0xeec01482c300b1 0x284c0758123070e) (w 0x12840da80e111ce 0x3ae17483c50692 0x12c409183871415 0x38450983bb0dd6))) (q (q (w 0x16c0be8178836b 0xa416180270482 0x1141c3828b01fa 0xba417a405b85d2) (w 0xd5c0f086ac81fb 0x39c34c830901ce 0x1243d0809d0612 0xc24073805b01fa)) (q (w 0x3ac0da83c70942 0xba41e183c50692 0xf141a4829307be 0x81a02dc2e90786) (w 0x1d2402882f5008a 0x39c02d82f10776 0x3ac0da84a10612 0x16e17483c50692)))))) (q (q (q (q (q (w 0x3ae02d801b0b89 0x8d40bcc9a50c09 0x3e43b787bc836b 0x1c2400841e180b6) (w 0x21c08485c70996 0x140c204895f0656 0x6c01081e10486 0x2f43de80eb05d2)) (q (w 0x6d2008c05b01f2 0x1b0c02883c70156 0xda424781c90042 0x4418d82fb0486) (w 0x1ef407582e90036 0x3e418480e7017a 0x16741ab401180b6 0x14e4169859280b7))) (q (q (w 0x3e61fb852681d7 0x4262c486ff0b0d 0x2ac16986ff0a5d 0x14c20dac6a30212) (w 0x4240da85f101ca 0x1a42072c0510d46 0x2984252853b0e4a 0x1d140af849b06ae)) (q (w 0x8400880e5013a 0x12941eb40e58036 0x84008874506ae 0x1aac53041098036) (w 0x129c25281150f56 0x441ab801b05d2 0x3960728109013a 0x129424987ab0c31)))) (q (q (q (w 0xba407285f1125a 0x396509801b0022 0x274351875d02ad 0x14450980450092) (w 0x40e08181c68213 0x396072810901f9 0xbd2084c04b0af5 0x39405e82e90092)) (q (w 0xa4c15382c482af 0x4240dac2e907aa 0x19441ab41098022 0x4260088109038f) (w 0x2f400882e90b81 0x7ac0ee41e181ca 0x12fc086820d01a6 0x12c206883705ce))) (q (q (w 0x6d4022801310e2 0x7843d583f502ba 0x39405e81570212 0x29aa072c01105d2) (w 0x11f41de835709aa 0xbd400e82470496 0x1b540ae827b078e 0x30417483c30022)) (q (w 0x16dc026401181ca 0xc6c1908a1300a2 0x6a405e80010182 0x1361748049129e) (w 0x3962f586f70bad 0x15942f780e90bc1 0x12402682f481d3 0x4042af404d85d2))))) (q (q (q (q (w 0x14b2084c5890b3e 0x55e2f585e106fe 0xe720dac12301f9 0xba425083c302ba) (w 0xcc413c415d8022 0x77629685eb0bd2 0x7862cd837f0a51 0x3f402289cb03b9)) (q (w 0x440ae8115036a 0xd44e9804d013a 0x57408a81b501fa 0x1c3c1ab41dd8022) (w 0x57400881dd03d7 0x7860f0859283bb 0x78408a837502ad 0x5741e183c703ba))) (q (q (w 0x4407e8045036a 0x4dc1ab40fd85d2 0x257c20581cb02af 0x30400d80110722) (w 0x15cc2ee415d81fa 0x10240dac357143a 0x4407e80c102ba 0xd0c257817a82bb)) (q (w 0x1eac08a804d013a 0x3f400d82e902ba 0x24b42c3404d8022 0x1eac06080110e1e) (w 0xba407e801b02ba 0x774026840e83bb 0x6c17487ab022a 0x17ba0aec15d01fa)))) (q (q (q (w 0x5742b285e107ee 0x6c18d8321009a 0xba400880fd017a 0x13603b80dc8023) (w 0x1a4207ec34b0781 0x108c0cb415d83da 0x36a0f0c47b03bb 0x172c4f782078156)) (q (w 0x39c020862103ae 0x3d433b42358c12 0x92c00640f58c42 0x8d611a809c8483) (w 0x84c31082410db1 0x8bc11a42418c12 0x5c427586de846b 0x8d40eb820d00ee))) (q (q (w 0x8d62cf822f0482 0x8d407ac0f50b3d 0x90621b8512846b 0x36a137c0ab0839) (w 0x1ee430d4279806a 0xb4e2038498858b 0x8ae11582c70151 0x5fa163c4d30685)) (q (w 0x87c0fb42e992d6 0xc9c06441f780da 0xd5a178c041043f 0x5d44f042f58bba) (w 0x7a60f487408657 0x2721aec1ed0c7d 0x1ec00a436789d2 0x2bd44978310802b))))))) (q (q (w 0x184405c85f08623 0xdfe0d9809c86eb 0x13121c8c1bd11cd 0x251c1ab43bb892e) (w 0xb5c0cd83f4878b 0xd4e17183528337 0xe121eac2e50e11 0xf5e0d281a7029a)) (q (w 0x2bf21edc86f1425 0x21c44c440f925a 0x1294254826d0686 0x4405e861f081e) (w 0xf6c50984b10566 0x7b7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1277980),(1,765690009562390577),(2,123615579857358102141861919),(3,126451823632439),(6,35738154893344),(8,1794255),(10,247617327592064447123070066711),(11,1058472920454709362),(22,129207784415402),(23,4239479217460481894408915371786376),(24,61964384996721368115658894),(29,995415378846400626),(37,14161666199),(38,83015275634702),(39,15435980896),(40,12483526717),(45,1753203),(47,7674638251770206339208),(49,3357663238224448053270),(51,481935193277063182),(52,37783322480813119646203927),(53,70125667499463421895819379),(57,792711609139134497),(58,534854176828936409132123234440),(63,117659959230487),(64,747675611052908593),(66,7674777867757506666632),(71,360331405596942367),(73,966721),(75,896275155826376783),(77,15772434619),(78,1425454),(82,7822351841238105399441),(86,584374197137547163711541747852),(87,265729972281516046),(88,981886983817388059),(89,927827290380279867),(90,14351832620417824284678),(91,680079280008585230),(97,66498963705999737239085204),(98,69823399137573463825432678),(100,66196436616743308373516302),(101,85770296361021),(104,981897974974750798),(107,66497783078335928956305556),(108,17594266632214),(109,17594266632206),(110,17594266599438),(111,7919378479),(113,7637861851712319094816),(114,837769595913158688),(115,102816619053134),(116,819740899457548319),(117,648571126053863450),(118,118210050277488),(119,3579060206901097914393),(120,508942496047554577),(121,436875004458778641),(122,1015841),(123,119309226369078),(124,47153420190267051268636688),(125,122407096755090495409217558),(126,990912328974418034),(127,8523377664983972364403),(128,4612194960922563051549),(129,56221802917644587175641203),(130,128652524978206),(132,702623667431145502),(135,31133529438104465258635282),(136,264949393471234821048244518918),(137,8523219982912391184416),(138,1753174),(139,14905419600110310195234),(142,1049437680969285774),(143,1058445429979807910),(144,68312352552513622515048562),(145,13892706337),(146,12081004712),(148,113256207884352),(149,986404880721215644),(150,4169256927623446388768),(152,85767276199968),(155,126456320417847),(156,842273745968218226),(158,8634112154475588149296),(159,69521389070625237620080840),(160,1621361293842251815),(161,279807093639018061920951697442),(162,55011880739619909933645856),(163,120959903367201),(164,843863),(165,56826191963904516446953612),(167,62870562861605474578579596),(169,102816686727334),(170,127005874454574),(171,15436562487),(172,8043618164839402651680),(174,15436054643),(175,15435980864),(177,986404327072653426),(178,102816619552880),(180,1058442131310518414),(182,4612221996816663003168),(185,1058472918306521134),(188,1053944573560586298),(189,966703),(191,1058470170803470504),(192,8486484176280891121696),(193,8633913931764177690667),(196,8117274542246364086417),(198,37782510941182860168790047),(200,644050482989621270),(201,26391433527334),(202,26391433527310),(203,26391433494542),(204,25841342136334),(205,1040449725315358862),(209,1058448728514699406),(216,972895730905170071),(218,1035952173807517878),(219,581901640682508017967403630623),(220,65289926719473073588002833),(221,1035946126091075698),(224,12148154542),(225,8486475169637500330190),(226,1058472918307430542),(227,15436791923),(229,986406528108871734),(230,292764214429425678),(231,963884131993116827),(232,8523413693231168676015),(233,100617462112370),(234,102816485367922),(235,102816619585650),(236,981886985562406934),(237,6936818044912748806259),(238,4390798024131817627662),(239,114905475383328),(240,35969712561610621612056590),(242,113811266068653),(243,824257699667894444),(244,1040432131384664214),(245,14362787870),(246,942183),(247,8080516178031825715357),(249,14832607381),(251,73751411796522344006262937),(253,35968457975834282608156703),(255,1058472919918108786),(256,12483215424),(257,8523391177982414659698),(258,15772237965),(259,85214298890254),(260,995415378645115086),(261,216198623455862798),(264,981884780230918176),(266,914292853273387022),(270,1040455772025577647),(271,542281209981927381692559122446),(273,113813212414094),(276,15052993577442018426905),(277,7527032778381721763976),(278,3948013104425213583391),(280,941311152100073542),(281,1022376496222134319),(282,102816619135090),(283,66499000234647929617866794),(284,98410250453018),(285,1017933926738837618),(286,8338910223695779127410),(287,37783138157505163148353567),(288,1625854446699905096),(289,14228750536),(290,927794855726809120),(296,119311441690777),(300,963883580156223566),(303,1841990941372784663),(306,103916332548273),(308,222653386473478),(309,292766964819157017),(310,15435874337),(311,698111270704111638),(312,562081301574764766021884788850),(313,409860003831472142),(314,71032915266509249380204658),(315,62266394829447222949838879),(316,78617229123610),(317,129208053096635),(318,127008761045161),(319,3579060207453001220110),(320,65891069363975806918328352),(321,977397681265098894),(322,35737886392352),(323,986406530055766216),(324,995415378846384278),(325,129206845038737),(326,102816082034749),(327,14564384972),(328,29319845736439718850330655),(332,6457108092060325863456),(333,680075981473701917),(334,8043483039808151478304),(336,15637995687),(338,73753035258635561605455986),(345,121510733349021),(348,927803648799752230),(351,53801811172329814988398618),(352,79173159346191),(354,1053944571681431595),(355,100063276130337),(356,1053962173397729376),(357,783688461932003360),(358,12550627421),(359,39216931939441972540383522010923368584),(361,8671010161618616500338),(363,1040449725315334286),(364,1486246157188956235),(371,127008023109785),(372,1058456975187476648),(375,1053962173599563979),(376,542281209981927381693565763615),(378,15436791990),(380,129207784546474),(384,8338910223695510675570),(385,927837185045168150),(386,102261024219168),(390,842273747646120104),(391,43985767317518),(392,70730204155666798939258894),(393,972895731307430002),(394,103915862761628),(395,129208119943282),(396,6899906535768945041562),(402,123315045737123898165157920),(404,13825605713),(405,129758144454831),(406,508942495175229478),(407,55310754594347282367463447),(410,986406526230118514),(412,14027440272),(413,966686),(416,819738701508083743),(417,12214255649),(418,61574798852110),(419,118211795902578),(420,120410819158130),(421,120410953375858),(423,571983612963129057768741756960),(424,119860996235379),(425,986401031759044762),(426,120409074057391),(427,118),(429,1067469673812541582),(430,126457662562382),(431,942167),(432,6936818041063652671602),(434,294653608033182348305372545055),(435,127005875372078),(437,69823546729544850863652978),(438,103916399558813),(439,73752592532275843088703636),(441,5755888586593386356750),(442,981886977643372571),(444,4390617853758443618327),(445,66196141946244982651985978),(446,100617260572822),(447,95665095450673),(448,396364601467789343),(449,8560329705974331457736),(450,98967926169768),(451,116562259992721),(456,97318524526625),(458,126458199466014),(459,15052993577442018517068),(460,684626314170916880),(461,8523382166934332252302),(462,15436529779),(463,8486484176285387907104),(465,842273747042107549),(467,837755300114333710),(470,14564294807),(472,113812742430862),(473,50583642456090),(474,53332220182560),(475,50033282596890),(476,8154447287659701821638),(477,134698563895356),(478,15435980912),(482,15436529760),(485,7453272829182474403985),(486,562985691508981786),(490,129206375030957),(491,833264898855452814),(493,986406529451638817),(494,508960090112655377),(496,1062978720179241074),(497,16443154546),(498,292751570045681678),(499,3579078210303484485654),(500,8043600154838469697559),(501,98967926202513),(502,981902930159935603),(503,842269341948059678),(504,508942495779250208),(505,73752592550288586625744955),(506,127008090284239),(507,563003285104230429),(508,53332488618016),(509,7718363195),(510,102264245321758),(511,56219662802537580096380953),(512,6863017558368784269427),(513,194621209362531),(514,409860003831472150),(515,129208120270962),(516,15705358563),(517,15436898419),(518,15705333875),(519,12483215393),(521,37782510941182860571664415),(522,562985691509096480),(523,127008023109836),(524,644050484533125145),(525,7919640667),(526,436866758121570326),(528,14942425704640249831496),(531,15772434607),(532,15436529728),(538,7919493151),(540,126456320933984),(542,4612194984015662948369),(544,12416622743),(547,1035927979517992976),(548,837722862441324602),(550,1747451636638908488),(552,481917598876090382),(553,1058472919918043250),(554,126456052023415),(555,15839617250),(556,14942272545964605792262),(557,134155586912370),(559,15089702383366206349318),(560,71032915284528045936205938),(563,1058442131243597990),(564,15436529694),(565,127001244287006),(566,1067481765285863566),(567,15906717868),(568,15906472108),(569,15053106169082507141192),(570,2914833287466285522969),(572,14942074387581001416719),(575,562982392370028573),(576,30226429398166602210934808),(577,4665494005707749637782263225245728),(578,981886980864598043),(579,134704335896755),(580,134705409581170),(581,843831),(582,124808731189362),(583,134154512908402),(584,16443416690),(585,117655731068992),(586,990895282450432033),(589,126456320385082),(590,4169256924873861890073),(591,129757607059571),(592,986406529451376754),(593,917537),(600,1245217),(601,1040432681274720431),(605,127008761389254),(611,1017928977057505394),(613,995409330659524750),(614,1035930181091385402),(615,13960339627),(616,1523830),(618,563012083009683516),(619,712759),(621,15089887040847405711394),(622,8670987639217533354032),(623,1035941726299537454),(624,842273747042017394),(625,977343248056573984),(627,113811198918822),(628,127005875372207),(630,986400482137440410),(631,3579078213603831308302),(633,508960089509019662),(635,414381198463688735),(636,1058448729051447410),(637,115461003321458),(638,8043753311868605218931),(639,3187019),(642,539787799888527768879745990687),(644,4612194984014522097711),(645,8671005656366835449920),(650,432381302315286560),(651,124259244089458),(652,129204361732241),(653,481935743771099215),(654,562985691509030944),(655,9664077854),(656,1058472920455127154),(657,4612194960923368480800),(658,129206643695786),(661,1058459725644046478),(670,819738699360370702),(672,508960089508986894),(675,115461271756914),(676,1058472918575865970),(680,6309052211978114949137),(685,8634004030148695564336),(688,986407080079966322),(689,127008761307337),(691,9003029041347177382002),(695,113257214238735),(696,120960977657970),(697,8338914727845095194738),(698,968391028141899890),(703,1017933926738862194),(711,4612118396430899732505),(712,15704367200),(726,1035946125889749142),(731,35738154827808),(732,837770147146154099),(740,124257364779122),(743,1058466323385000050),(744,842273197621723251),(745,1099002568590942322),(750,126458199982199),(763,8597223188624259342489),(767,1044953323332116595),(779,846779546565165170),(783,8154429267762761384050),(792,14630494238),(794,942135),(802,120958829625377),(804,1035947775424913498),(806,1022428724232855659),(808,126458199466099),(811,83015275634714),(821,120410953048178),(833,8671010163818981802098),(834,1035913683047817277),(837,1053968768856678506),(839,128105655492774),(842,79172353777679),(846,69517404051404735983771680),(847,986407080079573106),(848,986406529921523826),(849,9664077871),(852,113813011112078),(856,508963937866752047),(857,837722313356206107),(859,114363102503057),(860,436897547735801887),(862,124257096343666),(865,1058472919582457970),(866,1058472919582482546),(867,990912328974811250),(868,1035941171979771982),(870,6863017558368448749683),(873,986406527706718322),(875,120960977641586),(876,103366643867762),(879,842273747041992818),(880,508960090381475872),(882,842273197286178931),(884,481917598943272974),(887,124259109847154),(892,8043262345283260383246),(893,1044962122311065775),(895,292766965087731744),(898,1040449725382910154),(902,117659958960192),(903,117659958960158),(904,11745468561),(905,117659959001207),(906,1040432131183337622),(909,842273747780321437),(912,680093575471693855),(914,4612194960923368357905),(918,12617998514),(920,436884901942657053),(925,968388282987126926),(926,13960339654),(928,1040432681274695830),(929,1044962120432017583),(930,1040432130981970062),(931,1040443126635159694),(936,292759816382890001),(938,15906611372),(940,113812004274351),(941,752127529204310030),(942,292766964349526048),(943,123617277192009961460531234),(944,14631010397),(947,14295900304),(949,792727553399988360),(954,563003285842821152),(958,64987511112390551941013536),(960,15772434587),(962,1040455773166624934),(966,508966136890007599),(970,463901001410535438),(974,96218677321870),(978,972895730905194646),(980,563012083009585200),(982,13960339611),(983,9003047054645235482792),(987,120410617782426),(990,14765744338),(997,134705006485564),(998,120410617757883),(1001,119311374598343),(1004,4612167953620597465117),(1016,8117414155484147163281),(1020,124806986391724),(1022,8523382168583667310797),(1025,563003285842771994),(1028,508966138433773641),(1029,355810211233259542),(1031,294663884419202946561789394975),(1036,563003285842886688),(1040,128108541313191),(1043,127006881996969),(1046,4612194978517701885969),(1048,4169450602749730758703),(1050,995357646566055968),(1052,127008761110697),(1055,436899747497394202),(1057,819708464737247286),(1058,8486331036855090659496),(1060,1053911038724636732),(1063,481935193277063238),(1067,103916131229862),(1069,544757697290793403921059741836),(1075,127008761372873),(1076,1058448728716075162),(1078,972895730301067417),(1079,120960977551517),(1080,129207382007965),(1082,129207382007995),(1085,508960090113040416),(1090,129205234262173),(1100,127008023060630),(1110,65288746528717261354746001),(1113,123616834470152191827386402),(1120,122105197422654854925770786),(1122,102816485294234),(1124,3357663238224448061471),(1125,1058449279075868826),(1126,113813011087535),(1133,129208119345182),(1139,1179681),(1140,102265051283483),(1141,981902378725728346),(1142,113253993013263),(1145,96768768688283),(1153,1040455773099507878),(1154,4612167956919938048026),(1156,102816753819818),(1157,101716571013289),(1159,842269349196808334),(1161,4390834055680904208416),(1167,7600567523956274872380),(1170,128651249950750),(1171,972895731106365592),(1174,966715),(1175,981897974974726225),(1178,129204831051806),(1179,109412682432649),(1180,1103511113872875695),(1181,927841585306673206),(1184,65288783476248604570755208),(1185,927841582420713487),(1187,126456051982432),(1188,129204428857489),(1190,1035946125620854867),(1192,8634058072793662742587),(1193,103366643802269),(1195,1053967119656853683),(1200,8634098664021563957402),(1202,118209782366361),(1205,124806650757288),(1209,4612194978516896579613),(1214,4612194984015327404061),(1221,98967590600800),(1222,1035926881885814886),(1224,3947895998188370518033),(1229,4612194984015327404091),(1237,1058472370632253615),(1239,644064778452729887),(1242,129207784661167),(1244,914281307998478367),(1245,1058472919918108847),(1249,927827290380312637),(1258,7859141725703172726934),(1260,842269349196734606),(1261,65892065542198983366279192),(1263,824254950418817166),(1267,504438896353214496),(1268,981870488190181403),(1269,3357573159633824243729),(1270,8043185775841915568160),(1273,103366643785882),(1275,584374197137547170308611612812),(1277,66196547657538609962229900),(1278,7674566196924947480712),(1282,1053955570891857998),(1289,1277985),(1292,100063545024542),(1296,1053944574902657067),(1297,927843781712404495),(1298,1053968764628787306),(1302,1035927980054863896),(1305,927827291655610446),(1306,963853891463290969),(1307,126458199507063),(1309,128656685768782),(1310,1053955568677011516),(1315,4612194984015662809105),(1316,4612194984015662800913),(1318,4612194978517702271008),(1320,981886981669904411),(1324,1053944575707963435),(1328,126451824091248),(1335,43525941701110665952231454),(1338,117655731068958),(1340,126458199466096),(1342,8043428996612623147089),(1344,680086977596620831),(1350,15772278959),(1351,1058472370632253585),(1353,6752314571529672384654),(1356,56825306493165181198278796),(1357,13825064993),(1364,85768417288256),(1367,126456051982448),(1374,990912328639266987),(1380,481918149437284378),(1383,70730204155664050361434138),(1385,414381199000559647),(1387,1035947773277429850),(1388,126456051982400),(1390,15704342561),(1391,53332488683552),(1392,1035941176207663182),(1394,14832845001),(1395,14630469665),(1398,6419876808651683659807),(1401,113256207884318),(1404,508942496047685664),(1406,12482723873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561585 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x624069806d04c9 0xaf41dc842d8052 0x90c005805900ae 0x7c17189fb04a2) (w 0x284c25880e10052 0x284c1ed80bd11ce 0xee61c3831a85c7 0x5c1a88297066d)) (q (w 0xc844278add06a3 0xa7c54d82e315ce 0x12c404382bd0562 0x10de4278adc87b7) (w 0x2a6c171823115cd 0x10c42dc4231853e 0x8c456e801708ae 0xf6c1c6825105fa))) (q (q (w 0xaf415884b1010e 0xf6e1d484b08463 0x1ca23ec2fd066d 0x624216801d012a) (w 0x127c19b82fb0a4a 0xa425880e108ae 0xe2416988e71426 0xaf4158823108fa)) (q (w 0x1cc1a8838c80e7 0xb8c1ed82bd0562 0xb8c5738321086e 0xe2a039c29f1536) (w 0xaf631a8231868e 0xfac02984411281 0x4ec1f08adc85a7 0x841db819f05aa)))) (q (q (q (w 0xcdc06782fd0156 0x15c004800b012a 0x12c4070804305a6 0x239c50980291536) (w 0x18c428d846a833f 0x18c0cf809c85a7 0x8241ab813705a6 0x2a6c1718ae709fa)) (q (w 0x2bf4258886d0686 0xe2c19f838f00ee 0xd0c15e807307b6 0x12c403983db10da) (w 0xd0c043857480c7 0x9b41ab84ad094a 0x1244247407387ea 0xe1c1288072826f))) (q (q (w 0x18c25888e70666 0x1ce023809c80c7 0xfac01a87950139 0x25403080590352) (w 0x1720cfc02900da 0x30c0c482650036 0x67c1a141898052 0x10b20cfc0e1010e)) (q (w 0xa403080590036 0x33c0cf838e8413 0x9b4091801b0562 0x82400580290752) (w 0x18c47384b11426 0x7040c4419f81c2 0xe3c09d8095034e 0x1eb401082b110da))))) (q (q (q (q (w 0x2c0cf805d085a 0xea417182090012 0x239c50980290962 0x1eba09dc0e100c6) (w 0xa2400483690142 0x4fc35b80850486 0x284c171813b15ca 0x18c25883a911ce)) (q (w 0xa842dc408581c2 0x21c436822700d6 0x4ee57e82c70143 0x2141fa82e30076) (w 0x89c2fb806a827f 0x8c20c4c08700d7 0x11b4183419f86de 0x7c4051819f0486))) (q (q (w 0x2c0c2812503ea 0x16402e86c30012 0x51c061801b0042 0xb8c03180e1019e) (w 0x239c5098029010a 0x2b72051c13b027e 0x7404e86c30dd2 0x6a41f58035003e)) (q (w 0x38404a806100b2 0xa40428afd00c6 0x28c036813b11ce 0x53405340959426) (w 0x2b2067c00900c2 0x33c09282650316 0x2541c782ab0486 0xa4042806301c2)))) (q (q (q (w 0x1bc036813f11ce 0x27da042ca130146 0x2c0928243030e 0x6c02c805d0012) (w 0x1b40378085092a 0x239c014813f0146 0xea403180e11426 0x7c4fe40638962)) (q (w 0x1284159800b0d42 0x12c407080bf01fa 0x2e03188e71426 0x106a042c4ad02f5) (w 0xc5c1e2826d095a 0x13e41a1800b15ce 0x2560318a130176 0x1e5416782ab04d9))) (q (q (w 0x6a40a882510486 0xd0c0708061060e 0xd41e5809d09c2 0x494004864500de) (w 0xec24a826304c2 0x2ec00580270246 0x12c40318a130052 0xc84033406191ce)) (q (w 0x2b74573846f00c2 0x98c54d8035012a 0x9c091803b092a 0x239c01480bb0016) (w 0x332030ca1300c6 0x3d2033c06d04c2 0x104125863109aa 0x2a6c01d8195092a)))))) (q (q (q (q (q (w 0x128c017806f070e 0x1dac02c81a9029a 0x7404e81250012 0x2c0ad816b02e2) (w 0xa4033809515ba 0x12c450980bb11ce 0xba036c0e100c6 0xbbc0a6838700de)) (q (w 0xbe004805900ae 0x1bc05282a70485 0x34c06680310076 0x7c017812504c6) (w 0x254033806d00c2 0x38400580bb0052 0x239c50984b100c6 0x98c05d89f28017))) (q (q (w 0x2a017ca1300c6 0x18c50980bb0dca 0x2c04388ac8017 0x12c4473802f024a) (w 0x2ec03383db01c2 0x38403184b11426 0x128c3d480f48017 0x2b7402c81a90642)) (q (w 0x2c0bb801d0ed6 0x2ec03381250012 0x284c258806301c2 0x239c014802f11ce) (w 0x1f420e40099426 0x37401c83988017 0x15e0b68356805f 0x27202cc90f0139)))) (q (q (q (w 0x209c04e40618346 0x19e324835680c7 0x1b6138826306c1 0x1bba04ac5490139) (w 0x6340b640a38692 0x2b60e8809c814b 0x19cc066c2530225 0x176c3ec8564819f)) (q (w 0x4ee359865a8247 0x20fa09fca7506ad 0xcbc20e41479086 0x5461eb8740829b) (w 0x266a0adc4d70bc1 0x5ae2c480f50c62 0x9b20c3c4d70229 0xddc1da41958292))) (q (q (w 0x6640c18196833f 0x4d40f481508307 0x66603b834e82a3 0x68e03b827902a1) (w 0x66612981990809 0x1dc04180170229 0x7a603b841c8383 0xbac18086c505d1)) (q (w 0xec43a241f1880e 0x10720fac2ad0092 0x10c0e241a38346 0x98609a85b88413) (w 0x1a6a138c9bb0139 0xa26464809d0332 0x191a150c1510139 0x17d4158c11304a6))))) (q (q (q (q (w 0xb5c0cd8088857b 0x215c0a5419b808e 0xfac01080290116 0x4d40d2874502a2) (w 0xf441fc414b808e 0x8a419242c78646 0xb3e163821909b6 0x105410c88c10eb9)) (q (w 0x9a6129807b04d2 0xe3c15582b310e1 0x6cc10a84dc85a7 0x27210ac3271446) (w 0xd4c14342d5936a 0x16e2143c0bd0782 0xa6c1a742d78712 0xddc06e429b84a6))) (q (q (w 0x274335874485c7 0xd2c06480351446 0xc9c1b942e98bea 0x190a177c0410192) (w 0x2ce17780b3025a 0x191a096c3350229 0x11c1cd42ef8a46 0xbf61fd866e808f)) (q (w 0x20e03b80830259 0x4b61c3873b0485 0x1012180c0770b59 0x8fa191c253065e) (w 0x8fc2ef433384a6 0x9443d28242847f 0xd3e4d5809c866f 0x83c0e9812f0249)))) (q (q (q (w 0x6dc130420d841a 0x6dc20686fa836f 0x98631a85e0836f 0x177a1a8c6351275) (w 0x66457643618c6a 0x666193869b0c0a 0x66415ec2bd0c85 0x33c33b4199925e)) (q (w 0x6a427440cf8bf6 0x18221b4c43b08f6 0xdce2fc836f8eea 0x68a144c2890cc9) (w 0x19a20d1caed0172 0xdcc14481a3019a 0x3360678199057a 0xd820ccc6350bdd))) (q (q (w 0x9841a881990eea 0x11242fa4199819a 0x986135854e8347 0x1472144c8eb06ad) (w 0xc2c40142bd86fe 0x2e4193869b09de 0x10140e08a3c8617 0xc2c068864704a6)) (q (w 0xc2e49d892f0346 0x135408a80170bd1 0x1dc129818d0792 0x7660ec85ef0bd6) (w 0xd5c20a81fd07cd 0xea404b838e83fb 0x70403e86970aba 0x25e0fe840500ee))))))) (q (q (q (q (q (q (w 0x7f404b871306ad 0xdbc0ec81fd0c8e 0x5d417c40978616 0x101c29085170486) (w 0x9ac489848083b3 0xf441e786b904a6 0x764331846307f2 0x19741ab880f013a)) (q (w 0x177c1b885f90cca 0x25c31b86690512 0x25e06681990616 0x1784202806906ad) (w 0x25c2fd865b0cee 0x7b43304069819a 0x2ac06b80b0812f 0xd5c3708a608163))) (q (q (w 0x3361ae815d0792 0x101411680771299 0x25c03480cc81af 0x2934304409780d2) (w 0x832066c5f50c0a 0xb040b487f90e42 0xccc21384ef006a 0x574199864682bb)) (q (w 0x2324177864282bb 0xd5a0aec15d013a 0x63608a818d146e 0x57604b815d0199) (w 0x6661f5871103cd 0x254206bc0d70d2d 0x33406b83c90dc2 0x191c068899a81af)))) (q (q (q (w 0x33406b86410c86 0x1a40ae80cd031a 0x10c001847a819b 0x884260843b02ea) (w 0x277c092400387c6 0x37401a80d782d2 0x94c07885370006 0xdf400a85528007)) (q (w 0x1dc3be848d10f6 0x199432e85ab0006 0x362001c66509c6 0x24bc0014015865e) (w 0x18dc33286e107a2 0x782001c4270cd2 0x1040bd80f18366 0x17e4001806682bb))) (q (q (w 0x18dc332815d013a 0x1132001c661125e 0xc42033c0b51012 0x5205ac03f0546) (w 0xf441e780b500ce 0x19a412983f908c6 0x24bc31b86650bf2 0x198c33085ab0cba)) (q (w 0x1a404b80cd0006 0x196c19186768007 0xe00185fb0276 0x5600180690739) (w 0xd5a033c4cd06ad 0xccc22a409795ae 0x5404b8067125a 0xc21c800300d2))))) (q (q (q (q (w 0xb441bd400380d2 0x27200ac30f07f2 0xd45118067838a 0x68c2fa8609002a) (w 0xda437d40158006 0x2d6284809c812f 0x180c2068609012e 0x560d18605002a)) (q (w 0x17d420382150159 0x1c541138162815b 0x25c10f848d0966 0x25841f181f6812f) (w 0x66412580511206 0x14bc2db808b0042 0x5443a287470102 0x4d404b80350072))) (q (q (w 0x68c17480ad0bea 0x180c30480b50c0a 0x68c00a82e9015a 0x36a00ac0030c0a) (w 0xacc1d3402191d2 0x20443883a68103 0x10403340818886 0x1002033c081006a)) (q (w 0x4d422284bd023e 0x19c19386b1013a 0x2a0444c40678876 0x1041d388710566) (w 0xc9c1048081813a 0x6dc04040978652 0x2b601a80c88103 0x4d43a181c505ae)))) (q (q (q (w 0xd6427f844c816b 0xfe415b82f305b2 0x1044047830f0d72 0x2d404e80410d62) (w 0xebc03380970102 0x1d1a033c0030896 0xacc1f283bf006a 0xa6c03b857d017a)) (q (w 0x4d4221869b0b72 0x1d143a38abc8103 0x20441a8541006a 0x4d410e829f05ae) (w 0xacc0104081881a 0x2d603c8268812f 0x110c04b82870041 0x19c040809d0082))) (q (q (w 0x1ac2066c003002a 0x20404e80cd064e 0x19c00a80030876 0x156405a880a8103) (w 0x2d62d8867f0d36 0xc9c047829f0865 0x1bec04e85ff016a 0x540338081081a)) (q (w 0xac4321406780b6 0x19e00a80670103 0x2cc34d829b0139 0xd2c10188350afa) (w 0x5fa059c34b0f7a 0x101c41c86bd05da 0x123419480ac816b 0xe140e881bd0e8a)))))) (q (q (q (q (q (w 0x13a425981d3024a 0x1d0a056c445097a 0x25a056c0ad055e 0x2f41a94097906a) (w 0x8604e80410042 0x84066c32704fd 0x10404b86d70486 0x2cc08a80ad013a)) (q (w 0x86001801500ce 0xf1c37082990d35 0x89c0454097826a 0x1ef424684b30e2a) (w 0x25e22186fb012e 0x1041ab82e315bd 0x14342018236815b 0x1a6c51082530842))) (q (q (w 0x2b41e3867f0d26 0x25c04e8041019a 0x107c05a8021056a 0x5403380b3022a) (w 0x5600a80810006 0x22cc2ab82190019 0xad41d284730142 0x8943664021850e)) (q (w 0x15e41e3802080cf 0x94c1fb86e10b6e 0x19e4001849b0d22 0x298419384a50b5e) (w 0x540e38357002a 0x18fc1fd85f48043 0x17a010c0150042 0x15840e183eb0586)))) (q (q (q (w 0x1edc04383ad0486 0xd2c27d81bb066a 0x206180841c80bf 0xe4297805f0156) (w 0x4541a5821f006a 0x17e30086050956 0xca41a584fb0331 0x84001834b0192)) (q (w 0x8ec3358a92812f 0x1edc1ef85cf0812 0xd2c0dd83c1066a 0x3e42a140a1806a) (w 0xd406b85cf0652 0x2061a58080815b 0x8404b80a10156 0x37204bc003002a))) (q (q (w 0xe5c1da40b3833e 0x53401fc03f08be 0x28dc12986e107a2 0xc9c33c85af0166) (w 0x25c08a8a790956 0xc010801500be 0x2a0419a405f86ae 0x29e204bc041040e)) (q (w 0x45402080b3064e 0x17c04e8357012e 0x17e0018021002a 0x36c055804d0669) (w 0x2ac05082bc809b 0x13404086470bea 0x52408a404d8c86 0x17c31f804d0103))))) (q (q (q (q (w 0x5600180150042 0x542fd82fd019e 0x136255817a8043 0x1ef41ef83d50ea9) (w 0xd2c2e786d30656 0x16441dd85d280bf 0x94c0dd805f0812 0x94c16585fb0cee)) (q (w 0x19cc06785fb0cee 0x84067866f0102 0x6d200ac003002a 0x146423840218816) (w 0x20d42ed405f8656 0x2ac32b82d28103 0xb8404083c3028a 0x6e429685ef00be))) (q (q (w 0x176c07b85eb1276 0xacc143405f881a 0x27402f886701d2 0x17bc2f5893b0a46) (w 0x18d400a80030baa 0x54001802100b6 0xdac13787b68043 0x1dc21582a50922)) (q (w 0x17e1a5869f0ac2 0x1f413740818ae6 0xea4147854b0f6e 0x2060e5834b0102) (w 0x10ac3de87cb0549 0x94c1a5869f0ac2 0x9ac2ac40978d36 0x1a6c12980970752)))) (q (q (q (w 0x25c271805e812f 0x10ac1dd82a4812f 0x94c1a5869f0ac2 0x3241d482608193) (w 0x25c3238253140a 0x72c2b984070102 0x20601080150006 0xfc20e837710f5)) (q (w 0x16842f186e107a2 0x2cc2ea85eb0bde 0xd5c2ed893b022a 0x54040811509ae) (w 0x2060e582f4807f 0x31204bc33f028d 0x31620f83f50742 0xcda066c009030d))) (q (q (w 0x90c15382510362 0xb6c17d86c6819f 0x292429740d78ffa 0x3e649a835681d3) (w 0x27208fc3ed0189 0x114c04e4145884e 0x4be097809c828f 0x2720a4c1750139)) (q (w 0x69404e414d8342 0x5760d3809c82a3 0x2720b1c1710139 0x67404e4135826a) (w 0x126024809c82d3 0x272021c0430139 0x6f404e4171837e 0x59e0b3809c82eb)))))))) (q (q (q (q (q (q (q (w 0x2720c6c7590139 0x174404e41998f3a 0x67e479809c833b 0x2720d0c90b0139) (w 0x1bec04e41a38e8a 0x69e0c78844834b 0x2720a7c18f029d 0x63c18141b193be)) (q (w 0x6de4ec809c836b 0x2720dcc8cd0139 0x252404e41bb951a 0x6fe4a9809c837b) (w 0x2720e1c27d0139 0x21a404e41c59196 0x5960b2809c838f 0x2720e8c3550139))) (q (q (w 0x79c04e41cf839e 0x79e259809c83b3 0x2720fbc4e70139 0x24e404e41fd88ce) (w 0x47608e809c840f 0x272104c3eb0139 0xfbc04e41e583ca 0x63e0c78274841b)) (q (w 0x27210ac4610139 0xa3404e406d80da 0x40e081809c843b 0x272116c3d70139) (w 0x19c04e42378722 0x8ee3a3809c80cf 0x2720cdc19b0139 0x2b404e41f583ea)))) (q (q (q (w 0x286050809c815b 0x272023c0470139 0x2408a409d8296 0x9464b589028297) (w 0x167a130c575019d 0x184a134c59b0a46 0x842c3426b8a0a 0xe2a13ac5f10bf6)) (q (w 0x2bf413a427d8856 0x55c31a814684ff 0x51c0c78186828f 0x51e0fc81570c6a) (w 0x63e2f8803f0bf5 0x184410a870d1259 0xb5210ac61307ce 0x1a40ab8635080e))) (q (q (w 0x63c0e081f9042a 0x18d4225846b028e 0x203c31c406982ae 0x6d401f83570ce6) (w 0x11ac0e0814700d2 0x3340ab86350896 0xe4c14f838e80d3 0x118c12e8142828f)) (q (w 0xa0c20c854a8287 0xfd415683a90742 0x12bc08a85f1031e 0x63e0fc8357099a) (w 0x6d61568223082d 0x63e066818f0b0d 0x9aa005c00b0a99 0x70620b82e701ae))))) (q (q (q (q (w 0x3f41d480ab0015 0x7e42b9820300be 0x18441ba89048017 0x183409481310016) (w 0x80438685890382 0x63c31a81f902ae 0x184c31080690c36 0x17e38683568017)) (q (w 0x2e0fc800b0012 0x6420e0c3ff0ab1 0xab42ae822300fa 0x167c01f82e7082e) (w 0x1c144dc85368323 0xed4190833114fa 0xfd406b819b0726 0x2c31a803f082e))) (q (q (w 0x7e4257811502ae 0xff210ac18f06ae 0x12bc08a81570336 0x1b1a0cdc35703f2) (w 0xf1c31885730c9a 0x11ac0cd858d0dc2 0x2c31a8191042a 0xd5c257811502ae)) (q (w 0xb9c0e0419183f2 0x66e34d859b007e 0xd5c25781150322 0x15520c8c00b02ae) (w 0x63c17381c18b1e 0xea40e042158cee 0x85400185730192 0xd5c08a80070b26)))) (q (q (q (w 0x6442c8867702b6 0x1a40c7863503f2 0x106411140078016 0x105c156855d0b3e) (w 0x9040a040c985ce 0x119415d8359065a 0x156c418887b0dc2 0x1a1c52c80c90c8e)) (q (w 0x6cc0ab80690d2e 0x12bc08a80070016 0x63c0d9851d06ae 0x452034c0070016) (w 0x1a40bd84af0336 0xc14003800b02ae 0x90a003c0cd000e 0xf24264400b8552))) (q (q (w 0x94c23180110cc2 0x19bc30c86010d22 0xd5c5128a61094a 0x72c11f40698376) (w 0x178403483570bba 0x17542f782530b0a 0x14ba066c0070bae 0x5060d48209148e)) (q (w 0x17ea0abc1e503b1 0x180c30286090282 0x63e39885808283 0x354086806f019d) (w 0xb7c27b83c701a6 0x6616880230032 0xe3441084870981 0x89c04383a9041e)))))) (q (q (q (q (q (w 0x43442d40d392ca 0x1d9c19e82ff01a6 0x64354831b0996 0x663108669031e) (w 0x147430d8a470a61 0x187200cc3fd0032 0x184a00cc01913ce 0x8240a080190a2a)) (q (w 0x1af40ab81a904ca 0x1a40dd84090022 0xe7c1ab4019819a 0x6602480110032) (w 0x3dc034c3f500b5 0x9c4066c019000e 0xeac05440d38032 0x89c038805300aa))) (q (q (w 0x22c1c28103070e 0x68c0a88167099e 0x10343c280670542 0x3340698049026a) (w 0xacc1f940538032 0x123c0e4847f0aca 0x15614a84910692 0x11a033c00701c9)) (q (w 0x45405285df00aa 0x94c0338073036a 0x17542eb85ef06ae 0x1c00c80530bc2) (w 0x17e2023c0070b0a 0x36202ac60900ae 0xa9404c809f0162 0x70c1fe84cb0912)))) (q (q (q (w 0x74c0928209023a 0x59c045822703ce 0x54411d80770096 0x440fa82a10346) (w 0x14c00c8047026a 0x241a740198092 0xd7c0a540478032 0x49411b81e480a7)) (q (w 0x1cc0d880530d7a 0xd0c023840911ce 0x284a023c0070032 0x2407088e7013a) (w 0x6402380070686 0x17ba023c17b0033 0x17ac1a185d50a46 0x15e00c80070bae))) (q (q (w 0x134453084a50d39 0x19e24d815f0032 0x562038c43b0549 0xbac071808b808a) (w 0x4430485f90792 0xc4c09640998bf6 0x14c4295809d851e 0x142c1f3807713d6)) (q (w 0x184c1ab86110302 0x27204fc0190b12 0x12441a3847b00e2 0xc6c1218321067a) (w 0x640d9828f0d52 0x640d989ec80e3 0xcf40f4809c8153 0x2c605c86a90636))))) (q (q (q (q (w 0x2c402280f30a85 0x2a405c82eb0032 0x640d9851d0022 0x1c402280ea8153) (w 0x60417580a90276 0x4400c809f09a2 0x1a52054c0670132 0x13bc03b8035013a)) (q (w 0x2a4339866507ce 0x6404f84d10302 0x27604c80670022 0x166c1fe804500e1) (w 0x13440c082eb013a 0x2640338011013e 0x150c2a8845c80e3 0xb7414b852b06b6))) (q (q (w 0x6cc2cf8669135e 0x6404f81b30a3a 0x1c403380990022 0xd42958694813b) (w 0x166c339866509de 0x4404f8071013a 0x1c600c80670132 0x47a023c4a7008d)) (q (w 0x18441008493135e 0x4403885f10b12 0x454045811e8133 0x4403885fb008e) (w 0xd405b80fe808f 0x24b42538115023e 0x11c04c801100e2 0x6404c804704d2)))) (q (q (q (w 0x11e02b807103fe 0x2a3a038c3fb0c31 0x11a045c8e70012 0x20e40f8409980a6) (w 0x22c0088099080e 0x11e023800900ae 0x45a045c1ed0b2d 0x11440c98479035e)) (q (w 0x1945694099821e 0xdd406c86110be2 0x132412b82550132 0x184431084630792) (w 0x186430d82c50c26 0x17c42d286150c3a 0x27602380110032 0x27e1968425089d))) (q (q (w 0x11e407d80650765 0x60c01ec03d08b2 0x11dc211843f022e 0xf240bc825d04b6) (w 0x17e40d9860908c6 0x180c30286010bf6 0xd5c00c85a30bfa 0x2a628e869680cb)) (q (w 0x15d413082df0771 0x1e406c40b1810e 0x16d404c80b10aba 0x58410580350d0e) (w 0x93c4c885430366 0x6cc52886ff049a 0x1a7400c85230032 0x640d9839f0152))))))) (q (q (q (q (q (q (w 0xd5c008809d00ca 0x19e02b804700ce 0x288424283cd0d35 0x4404e806500ce) (w 0x1622032c0470032 0x194033c58704d2 0x29431040658032 0x9cc01a81b5022a)) (q (w 0x184c1ab80110c22 0x50a04cc0650be2 0xd40c1409d83c6 0x4543c280c5024e) (w 0x6420684a70ac6 0x11c032809906ae 0x3a402281b4814b 0x4402a8609022a))) (q (q (w 0x19402386030bf6 0x9e40da40558032 0x2de2918a508163 0x41c3d68a3503bd) (w 0xd341b180c301aa 0x1adc00540c38052 0x4dc005c387063a 0x150c1e380c30472)) (q (w 0xdc12580510522 0x1bfc3348115006a 0x2dc28e80b10416 0x6cc05481610a2a) (w 0x29402a80110032 0xde02380650132 0x199405884130229 0x1a6c3028011090a)))) (q (q (q (w 0x19404c80370ce6 0x103a01bc01900ce 0x14601b814b094e 0xc7a02ac1950295) (w 0x2a6422d80230856 0x275403784c10096 0xa400584910756 0x89c47380e1008a)) (q (w 0x2e02b80370962 0x2e4005824b1591 0x14402a801115ce 0x11c00c8afd15ba) (w 0x166a005c0371426 0xdc008859902d6 0x2e0058587008e 0x175c2c280210bc1))) (q (q (w 0x57a00cc00b000e 0x165a010c01902e6 0x94c49684a50226 0xa600a859b0b3e) (w 0x8400c800b04ea 0xc01f80808043 0x1c2eb85850bc2 0xe405640038016)) (q (w 0x4541a584fb043e 0x18742f8892d0956 0x184c005860d0b12 0x8400181730c32) (w 0x183430986210502 0x6f201bc00b0c3a 0x167c1fe851d0352 0xc00580150b0e))))) (q (q (q (q (w 0x21c2010c0370042 0x2bc0004037906a 0x184c2c4861d006e 0x183447682730c22) (w 0x2c010827f0b12 0xdc00a8268806f 0x2c010827f0032 0xe61a5821e806f)) (q (w 0x2cc08a82730c22 0x184c09488ed06ae 0x17c430e85890c1a 0xfe01b800b0042) (w 0xfc00a82690b0d 0x2c01080370006 0xde0aa80708043 0xfe00586f90c19))) (q (q (w 0x8a2023c25f01b9 0x6242a68047058e 0x1864310887b0726 0x23b41ab84a50926) (w 0x16243068613006e 0x642d286150c3a 0x9d4014800b04ea 0x28200cc00b0032)) (q (w 0x18341a5821f017a 0x2c00a81550c26 0xd5c25581150502 0x55430c86210262) (w 0x187430686130252 0x64001800b002a 0xe5409a81508053 0x18c40d480430ae2)))) (q (q (q (w 0x1b842db8529078e 0xd5c2cf82530e4a 0x16242c6859b0b26 0xc00580290b0e) (w 0xe408a40298032 0x23b41ab80b3007e 0x1834309861b0252 0x2c01080150c3a)) (q (w 0x19c01480190006 0x293431040038052 0x48434140158c22 0x9b200cc407016a) (w 0xa010c14b009a 0x239c001402980aa 0x9440fe8956806f 0x79c481823702e2))) (q (q (w 0x24005813506ce 0x12c411380370052 0xe600380030686 0x125201fc0530005) (w 0xb944ea802d07b2 0x643c0802b02de 0x4cc35e812502fe 0x2c34180b5080e)) (q (w 0xfc113800901c2 0xdc01484b11426 0x1e00380030686 0x240c57e823315b9) (w 0x118c01c800b0012 0xa407a800715ba 0xae200cc0030946 0x2b740b08019024e)))))) (q (q (q (q (q (w 0xe40058afd000e 0x65a001c0030946 0x8bc0014007824e 0x6626f80028017) (w 0xa014c27b0005 0x754001402b833a 0xe60bb8002806f 0xa01fc0c10005)) (q (w 0x2ec0014047817e 0x13612380028097 0xa028c2490005 0x58c001405783ae) (w 0x19e131800280cb 0xa037c18d0005 0x1cb40014071898e 0x26643a80028103))) (q (q (w 0xa050c8850005 0x172400140a58f9a 0x16602c80028153 0xa056c9090005) (w 0xc6400140af861a 0x2ce30b80028163 0xa05ac5470005 0x6dc00140b78e36)) (q (w 0x2ee0df80028173 0xa05ec6d90005 0x76c00140bf8dbe 0x30e0e280028183) (w 0xa062c1c70005 0xdb400140cd83de 0x3560b2800281a7 0x5b2030c0610005)))) (q (q (q (w 0xe8c001400b8016 0x38e073800281c3 0xa072c1d10005 0x4e400140e782a6) (w 0x3ae166800281d3 0xa079c2070005 0x8f400140f58d1e 0x40e462800281f7)) (q (w 0xa086c20d0005 0x1b40014095812a 0x43e270800280db 0xa089c21d0005) (w 0x26c001411d862e 0x47e11a80028137 0x492001c0ed0005 0x40c02c80ed8332))) (q (q (w 0x494161822a80b3 0x90c03380c70ac2 0x2240f9812b051e 0x13419a80fd0f6e) (w 0x15fc051803f0696 0x1941ce80290812 0x4bc073402985ea 0x25cc34840c7844a)) (q (w 0xd5c25286c90af2 0x4406380cd01aa 0x486027802900ca 0xa4090805701c9) (w 0x120c22a402980aa 0x641ab8aaf15c2 0x2417a40198052 0x4342c440198032))))) (q (q (q (q (w 0x6600c83c480ab 0x2bc03281cf00a1 0x2be06380730172 0x2dc0d486850b6d) (w 0x1be30c806500de 0x14ea05bc0730171 0x1bc4c680b7087a 0x129451286910c32)) (q (w 0xd5c2058145018e 0x2bc473406f81aa 0x1be00c806f0012 0x5a4092822101cd) (w 0x13a057c0c702ce 0x2934348406f80de 0xd5c25286c90cc2 0x64037802901aa))) (q (q (w 0x15432884348173 0x13a02ac0091536 0x13e03780550172 0x38c0a4810f0539) (w 0x1d84567405581aa 0x2cc08780ab0496 0x1c419f8065017e 0xc2401480550812)) (q (w 0x15600c804f01c6 0x4055824b057d 0x314059810f023e 0x146a037c0570292) (w 0xcfc0b380bf01d6 0x19c405480711316 0x15432d806f0812 0x13c07180c70052)))) (q (q (q (w 0x12c03640558032 0x1540048a1301f6 0xa400c80c7009e 0x6600d80ec8013) (w 0x176a014c01b00c1 0x13e2f585e10dc2 0x17a42f781230bbd 0x1561ab84a91432)) (q (w 0x18607f82e70111 0x147c2c98a6f0b31 0x16a036c59b0b3e 0xac004803f00c2) (w 0x25ac0c2819e80b7 0xac0a280c10052 0x12c02a402980ca 0xac01f805b0052))) (q (q (w 0x130404b827c8053 0x3dc2ef85e1022a 0x2b41ab84a9094e 0x154055814501e6) (w 0x16c01f80290096 0xa603280090056 0xae05b807301d9 0x2e389800b11d5)) (q (w 0x1f4c147861f060d 0x11140d084890982 0x34c23781c300c6 0x4c00f804d00ce) (w 0x14402480430672 0x219a02ac00900b2 0x8c41c58243091a 0x90a02dc28f0012))))))))) (q (q (q (q (q (q (q (w 0x16c21882ab0a2e 0x16e004861f060e 0xe0403f802f04b1 0x10ec25e80a7020a) (w 0xabc1c1800f0976 0xcfc1e38293009e 0x258405283c309da 0x12bc027400f822a)) (q (w 0x234007876106ae 0x62c0a6805b022a 0x42c13383150232 0x7c009833900aa) (w 0x14404a80490086 0x240328059009a 0x19c05d400f8052 0x7e00d81b48027))) (q (q (w 0x1fc20e81130681 0x159c25a84b700ea 0x6e43b38431126e 0xfc01187ad00da) (w 0x4c085801f03ee 0x25401580190232 0x3c05580090052 0xfe4164401380ca)) (q (w 0x5d4194803f01d6 0x2404a8019033e 0xa40098065001e 0x52c26b8342801f) (w 0x452007c00f0027 0x194081400b8016 0xc7c5674019801e 0x3ac0ae824b0862)))) (q (q (q (w 0xfc011801b0102 0xdc054800900ca 0x6405a80ab067e 0x240148095001e) (w 0x30c0588314801f 0x3d40d24019818a 0x31c0a68019081a 0x88411680af017e)) (q (w 0x3c004813501ce 0x39c110822d0036 0x26004800f026a 0x3e176803908b9) (w 0x159200cc80b0011 0xf4c16883c710de 0x17bc2f084f30dc2 0x177c52685e08037))) (q (q (w 0x176c2f585ef0036 0x1a431a80091286 0x6e31a80f7073a 0x21ec0478077028d) (w 0x1d5200fc3271016 0xe4007804d0316 0x39a007c099007e 0x1e1f88213000e)) (q (w 0x2402080150366 0x92c05089c2802b 0x2400a860d15f2 0x89409980e6802b) (w 0x19dc08086128047 0x40078009002a 0x6c01c802301c2 0x15bc4f483448003))))) (q (q (q (q (w 0x2401c80e10002 0x600d8023001e 0x8c01c80e10211 0x42cd801b0012) (w 0x183400f86128003 0x102c04d40158c3a 0xd5a000c001003f 0x9406640298926)) (q (w 0xf1c554861110de 0x188430986e1149a 0x6cc0208006804b 0x1d7404e83f0800f) (w 0x1c012402b8366 0xac32040078046 0x107c2d386470c1a 0x2400d80070012))) (q (q (w 0x5401440078002 0x16bc0158690802b 0x541ab8a25094a 0x1e0008009000e) (w 0x8a41c9806b0ab1 0x56339867f064a 0x1562006c00d0c39 0xc941148015010e)) (q (w 0x5633982c70cfe 0x19fc00a875f0019 0x18740d6869b0b62 0xe3a006c6430012) (w 0xea42ff8087085e 0x941678558804b 0x6b4006821301ce 0x16c433f80090356)))) (q (q (q (w 0x19cc30e869b0c86 0x340028014801b 0x1a6c32185b10012 0x361af8654800b) (w 0x1c00680050779 0x16a401540058036 0x167a003c6530cb2 0x16642c98af30a12)) (q (w 0x142cd85890002 0x7429240018012 0xab40da84170e7a 0x129c08a801f0002) (w 0x114298400586ae 0x184c30e839307ba 0x124c30c83f5036a 0x1d6c3c2400d894a))) (q (q (w 0x6cc00380158012 0x3425284a70012 0x1143514007881a 0x1c32a81b5002a) (w 0x1e20684a70012 0x1c01a81b50229 0x40028357094e 0x133c190878c800f)) (q (w 0x92c342804b009a 0x118c33783c909aa 0x2894006868d0d22 0x240088661000a) (w 0xd5c0038001094a 0x6d4022806c800f 0x4fc0008005000e 0x14c003808b000e)))))) (q (q (q (q (q (w 0x161e9897c8003 0x1832003c089002d 0x15342c485d708ea 0x561f88276801b) (w 0x36c03b80ab01d1 0x407180091016 0x407180090082 0x1834077854c802f)) (q (w 0x5408a401b8c26 0x153c10b85da802b 0x6c00a8019003b 0x1fc08a88db0012) (w 0x1e2588001000e 0x12c400483f10019 0x186200ac0010006 0x24ec0f040198916))) (q (q (w 0xd5c0fd89470bce 0x400181b30082 0x161200dc01d0012 0x10a400d8545042e) (w 0x3200ac007002a 0x1774049401b8962 0x1c004801b002a 0x360068008800f)) (q (w 0x101c05e80390059 0x5c2c440158002 0x166a00dc4b1000e 0x2f4125801d95f2) (w 0x4258801b002e 0x32003c0070012 0x250c06e400d8962 0x24ec3d4401b895e)))) (q (q (q (w 0x203c2f485ef0bc2 0x2400080030366 0x1274001401f86ae 0x3425880010012) (w 0x1c00f85db0a9e 0x24a00fc00d0962 0x7c08a807f0036 0x6e00684b10012)) (q (w 0x2449288310005 0x1634003859f0002 0x7ac00d800d0b26 0x12c400b800d8036) (w 0x2494418859a8037 0x47c00d85890b26 0x3407180070012 0x408e40078002))) (q (q (w 0x6e4a3817a801b 0x1c18480e30851 0x276c2aa401f8002 0x105c06b80c9039a) (w 0xe4c0da80350002 0xc24071821107ea 0xe4c000841701ae 0x12742c2402587ea)) (q (w 0xd429e80250a8a 0x38c00481b50006 0x9600080070612 0xd5a014c011000d) (w 0x94014802b8016 0x4003830901c6 0x249a00fc01f004b 0x14ac147812d068e))))) (q (q (q (q (w 0x1d4401a853b005b 0x28b400484ad039a 0xbe000830901c6 0xf9429680350059) (w 0xc2407180090ea2 0xb61ab802f0002 0xfc404888190bc1 0xd5c22a8a2d00fa)) (q (w 0xc24071802d07d2 0x400180070052 0xb60048025003e 0x38c016893502f5) (w 0x2400080070612 0xbe24e8008805b 0x45c1e4803d01b9 0x86c10c825d0bc2))) (q (q (w 0x240d982850b6e 0x27a01bc5e30b42 0xfc410d82190222 0x179c01b807b00f2) (w 0x2b5c231802f0bc6 0xd5c3458455145a 0x4003830901c6 0x2142cb402f8012)) (q (w 0xc016802f0b0a 0x38c004801f05ea 0x9400080070612 0x1b82003c4b10052) (w 0x2b8200fc60d1552 0x2400c8357101e 0x3c200cc0010006 0xd5c4a185e71276)))) (q (q (q (w 0xc00d80190bae 0x6623480090002 0xbac102826f004d 0x6e1f280350072) (w 0x15d4145882d088d 0x6456c801b00ee 0x1154557894715ae 0x3c00383570bba)) (q (w 0x3607c800d0002 0x46c08c810f04cd 0x89c05e81a70072 0x402b80070012) (w 0x4c006c00d002a 0x401c810e801f 0x360068a13001e 0x17a007c01f0c39))) (q (q (w 0x3e003800f05ce 0x11c000820301f9 0x184c007805f002b 0xbc4004400f8852) (w 0x270c519891e8033 0xd2c00180190c82 0x61c003800105ce 0x45417386388033)) (q (w 0x5ec0d9815b06ca 0x2400c801b8ce6 0x540c34019800e 0xbdc1ef40158032) (w 0x28c1a587bd014a 0x5420482f50002 0x28ec26186468033 0x125c1e380cf1016))))))) (q (q (q (q (w 0xd2c2e980fd0f6e 0x10240518009000e 0x11c04182f50002 0x3c00a80010032) (w 0x4449d400f801a 0x17a42f585ef0a12 0x3c2f085d70012 0xb9c122400f801a)) (q (w 0x2c0bd4011800e 0x184431083c90022 0x4600780090c26 0x6cc0bd83650c8d) (w 0x15b40028640802b 0x6cc00a80df06ca 0x400382e70006 0x2c06f40198012))) (q (q (w 0x340048019003f 0x19dc06588488033 0x3c00887610032 0x92c3f84019801a) (w 0x190452484d50a66 0xd5c1b280d10096 0xc01d81b3002a 0x24000800705ce)) (q (w 0x6c0068009003e 0x1c00480110032 0x5f40184011801e 0xd4055814f00ba) (w 0x41c00483e501b2 0x92c1bc8033000e 0x15e426a80cf070e 0x12b400283c915c2)))) (q (q (q (w 0x2b5c09e845506ca 0x6cc1ab868b128e 0x400380030a2e 0xac20484290012) (w 0xe006800f0022 0x20c400582e70bb5 0x17ac2f7846306ae 0x342f485d7000e)) (q (w 0xf40ee40058012 0x97421f811706ae 0x118c26a847704b6 0x17ac0d985ef0792) (w 0x242ef85e30b42 0x17842f480050bce 0x3400780030bae 0xb9c418858c8007))) (q (q (w 0x167c0bd89250e1e 0x162400480070b36 0x1600680030b26 0x142cb84ad0675) (w 0x5c001c0030b0a 0x92c00e8008800b 0x142c48001017a 0x1600980038006)) (q (w 0x2400280230041 0x34c05e40078006 0x400280031426 0xe) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h55 h61 h67 h69 h79 h95 h96 h124 h126 h128 h136
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2561585 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z1362 u155 155),Z2511,Z4059⟩,⟨Z522,(R (R Z1629 u64 64) u160 160),(R (R Z2933 u61 61) u185 185),(R Z4146 u120 120)⟩,⟨Z795,(R u98 Z1948 98),Z3665,Z795⟩,⟨(R u82 Z1108 82),(R Z2193 u171 171),(R Z3960 u126 126),(R u82 Z1108 82)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u124 Z1424 124),Z2596,(R (R Z4078 u96 96) u126 126)⟩,⟨Z599,Z1763,(R u124 Z2995 124),Z599⟩,⟨(R u82 Z912 82),Z2011,Z3866,(R u82 Z912 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u124 Z2252 124),Z3983,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z320,(R Z1494 u95 95),(R Z2671 u60 60),Z4109⟩,⟨(R u69 Z664 69),(R u98 Z1828 98),(R u124 (R Z3121 u123 123) 124),(R u69 Z664 69)⟩,⟨(R u18 Z974 18),Z2076,Z3915,(R u18 Z974 18)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z2325 u111 111) u125 125),Z4023,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z405,Z1532,Z2753,Z4127⟩,⟨Z777,Z1886,Z3488,Z777⟩,⟨Z1038,(R u98 Z2151 98),Z3941,Z1038⟩,⟨(R u18 Z1290 18),(R u63 Z2385 63),(R Z4041 u112 112),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨Z184,Z1381,(R (R Z2537 u81 81) u97 97),(R Z4064 u126 126)⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R u34 (R u1 Z1666 1) 34),Z2947,(R Z4152 u126 126)⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z1958,Z3729,(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1119 82),Z2211,(R (R Z3966 u79 79) u96 96),(R u82 Z1119 82)⟩⟩,⟨⟨(R u69 Z275 69),(R u124 Z1436 124),(R (R Z2620 u55 55) u179 179),(R Z4085 u112 112)⟩,⟨Z617,Z1778,(R u63 Z3031 63),Z617⟩,⟨Z924,Z2020,(R Z3897 u79 79),Z924⟩,⟨Z1182,(R u124 Z2259 124),Z3995,Z1182⟩⟩,⟨⟨(R u69 Z342 69),(R (R Z1499 u95 95) u125 125),(R Z2696 u120 120),Z4114⟩,⟨Z716,(R u98 Z1838 98),(R (R (R Z3201 u61 61) u64 64) u190 190),Z716⟩,⟨(R u82 Z999 82),Z2096,Z3923,(R u82 Z999 82)⟩,⟨Z1235,Z2332,Z4027,Z1235⟩⟩,⟨⟨(R u1 Z424 1),(R u63 Z1557 63),Z2767,(R Z4132 u126 126)⟩,⟨Z781,(R u69 Z1893 69),Z3525,Z781⟩,⟨Z1053,(R u98 Z2160 98),(R Z3946 u96 96),Z1053⟩,⟨(R u82 Z1316 82),(R u63 Z2394 63),Z4045,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),(R Z4069 u96 96)⟩,⟨Z575,(R u34 (R Z1729 u2 2) 34),(R (R Z2960 u123 123) u125 125),(R Z4157 u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1983 u55 55) u167 167),Z3794,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1135,(R (R Z2222 u111 111) u123 123),(R Z3971 u79 79),Z1135⟩⟩,⟨⟨(R u69 Z282 69),Z1455,Z2636,Z4097⟩,⟨Z622,(R (R Z1795 u67 67) u97 97),(R Z3042 u60 60),Z622⟩,⟨Z950,Z2031,(R Z3903 u96 96),Z950⟩,⟨Z1190,(R (R Z2297 u61 61) u173 173),(R Z4009 u120 120),Z1190⟩⟩,⟨⟨Z387,Z1503,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4118⟩,⟨Z720,Z1852,(R (R (R u63 (R (R Z3247 u55 55) u61 61) 63) u64 64) u191 191),Z720⟩,⟨(R u82 Z1009 82),(R (R Z2115 u73 73) u97 97),Z3929,(R u82 Z1009 82)⟩,⟨Z1262,Z2343,Z4031,Z1262⟩⟩,⟨⟨Z501,(R u63 Z1568 63),(R (R Z2805 u120 120) u126 126),(R Z4136 u112 112)⟩,⟨Z785,Z1905,Z3632,Z785⟩,⟨(R u69 Z1063 69),Z2170,Z3951,(R u69 Z1063 69)⟩,⟨(R u82 Z1325 82),(R u63 Z2401 63),(R Z4050 u96 96),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1406,(R u98 (R u82 Z2583 82) 98),(R Z4073 u96 96)⟩,⟨Z595,(R u98 Z1740 98),Z2971,(R Z4162 u120 120)⟩,⟨(R u82 Z906 82),(R Z2006 u111 111),Z3848,(R u82 Z906 82)⟩,⟨(R (R Z1155 u55 55) u151 151),Z2230,(R Z3976 u79 79),(R (R Z1155 u55 55) u151 151)⟩⟩,⟨⟨Z309,(R (R Z1473 u61 61) u157 157),(R (R Z2646 u119 119) u123 123),(R Z4105 u112 112)⟩,⟨Z634,(R u34 Z1811 34),(R u124 Z3113 124),Z634⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2061 u112 112) u120 120),(R Z3909 u112 112),(R (R Z966 u67 67) u81 81)⟩,⟨Z1200,Z2307,Z4018,Z1200⟩⟩,⟨⟨Z401,Z1510,(R (R Z2747 u119 119) u125 125),(R Z4123 u126 126)⟩,⟨(R Z747 u143 143),(R Z1877 u5 5),Z3327,(R Z747 u143 143)⟩,⟨Z1021,(R u34 Z2128 34),(R Z3936 u120 120),Z1021⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2376 u112 112) u126 126),Z4036,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z513,(R u63 Z1573 63),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4141⟩,⟨Z791,(R u98 Z1937 98),Z3639,Z791⟩,⟨(R Z1071 u81 81),Z2186,Z3955,(R Z1071 u81 81)⟩,⟨Z1341,(R (R Z2459 u64 64) u176 176),Z4055,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1369,Z2512,Z4060⟩,⟨Z531,(R (R Z1630 u64 64) u160 160),(R (R Z2934 u61 61) u185 185),Z4147⟩,⟨Z796,(R u98 Z1949 98),Z3706,Z796⟩,⟨(R u82 Z1109 82),Z2198,(R Z3963 u79 79),(R u82 Z1109 82)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1428,Z2603,Z4079⟩,⟨Z614,Z1765,(R Z3016 u126 126),Z614⟩,⟨(R u82 Z914 82),Z2013,Z3868,(R u82 Z914 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2253,Z3985,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u69 Z329 69),(R (R Z1495 u95 95) u125 125),(R u124 Z2681 124),(R Z4110 u120 120)⟩,⟨(R (R Z667 u73 73) u79 79),(R u98 Z1829 98),(R (R (R Z3198 u61 61) u64 64) u190 190),(R (R Z667 u73 73) u79 79)⟩,⟨(R u18 Z985 18),Z2088,(R Z3917 u126 126),(R u18 Z985 18)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z2326 u111 111) u125 125),Z4024,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z417 1),Z1534,Z2755,Z4128⟩,⟨Z778,(R u69 Z1887 69),Z3489,Z778⟩,⟨(R Z1046 u5 5),(R u98 Z2152 98),Z3943,(R Z1046 u5 5)⟩,⟨(R u18 Z1299 18),(R u63 Z2388 63),Z4042,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1389 u95 95) u123 123),(R (R Z2538 u81 81) u97 97),(R Z4065 u96 96)⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R u34 (R u1 Z1668 1) 34),Z2948,Z4153⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),Z1962,Z3756,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1120 82),(R (R Z2217 u111 111) u123 123),(R Z3967 u79 79),(R u82 Z1120 82)⟩⟩,⟨⟨(R u69 Z276 69),(R u124 Z1440 124),Z2623,Z4091⟩,⟨Z618,Z1780,(R u63 Z3035 63),Z618⟩,⟨Z935,Z2021,Z3900,Z935⟩,⟨Z1184,(R u124 Z2265 124),Z3997,Z1184⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),Z1500,Z2700,(R Z4115 u112 112)⟩,⟨Z717,(R u98 Z1839 98),(R u63 Z3242 63),Z717⟩,⟨(R u82 Z1000 82),Z2102,Z3924,(R u82 Z1000 82)⟩,⟨Z1236,Z2333,Z4028,Z1236⟩⟩,⟨⟨Z463,(R u63 Z1560 63),Z2789,(R Z4133 u112 112)⟩,⟨Z782,(R u69 Z1894 69),Z3560,Z782⟩,⟨(R u69 Z1057 69),(R u98 Z2161 98),Z3947,(R u69 Z1057 69)⟩,⟨(R u82 Z1319 82),(R u63 Z2396 63),(R Z4046 u120 120),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1394,(R u34 (R u18 Z2560 18) 34),(R (R Z4070 u96 96) u112 112)⟩,⟨(R Z587 u140 140),(R u98 Z1735 98),(R (R Z2961 u123 123) u125 125),(R Z4158 u120 120)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1984 u55 55) u167 167),Z3799,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1151 u55 55) u151 151),Z2223,(R (R Z3972 u79 79) u112 112),(R (R Z1151 u55 55) u151 151)⟩⟩,⟨⟨Z288,(R (R Z1469 u61 61) u157 157),(R (R Z2641 u119 119) u123 123),(R Z4101 u126 126)⟩,⟨Z628,(R (R Z1796 u67 67) u97 97),(R u128 (R u124 Z3108 124) 128),Z628⟩,⟨Z952,Z2041,Z3906,Z952⟩,⟨Z1191,(R (R Z2299 u61 61) u173 173),Z4011,Z1191⟩⟩,⟨⟨Z398,Z1504,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4119⟩,⟨Z721,Z1855,Z3317,Z721⟩,⟨(R u82 Z1010 82),(R (R Z2116 u73 73) u97 97),Z3930,(R u82 Z1010 82)⟩,⟨Z1265,Z2345,(R Z4033 u126 126),Z1265⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u63 Z1569 63),Z2878,(R (R Z4137 u112 112) u120 120)⟩,⟨Z786,(R u34 Z1910 34),Z3633,Z786⟩,⟨Z1064,Z2173,(R Z3952 u112 112),Z1064⟩,⟨(R u82 Z1331 82),(R u63 Z2402 63),Z4051,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z1411,(R u98 (R u82 Z2586 82) 98),(R Z4074 u96 96)⟩,⟨Z596,(R u98 Z1742 98),Z2972,(R (R Z4164 u120 120) u126 126)⟩,⟨(R u82 Z907 82),(R (R Z2008 u111 111) u119 119),Z3850,(R u82 Z907 82)⟩,⟨Z1156,Z2236,(R (R Z3977 u79 79) u120 120),Z1156⟩⟩,⟨⟨Z310,Z1478,Z2647,Z4106⟩,⟨(R u69 Z652 69),(R u34 Z1813 34),(R u128 (R u124 Z3114 124) 128),(R u69 Z652 69)⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2062 u112 112) u120 120),Z3912,(R (R Z967 u67 67) u81 81)⟩,⟨Z1202,Z2309,(R Z4019 u96 96),Z1202⟩⟩,⟨⟨Z402,Z1513,(R (R Z2748 u119 119) u125 125),(R Z4124 u112 112)⟩,⟨(R Z748 u143 143),Z1880,Z3328,(R Z748 u143 143)⟩,⟨Z1023,(R u34 Z2131 34),Z3937,Z1023⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2378 u112 112) u126 126),Z4038,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z517,Z1617,(R (R (R Z2884 u55 55) u64 64) u184 184),Z4142⟩,⟨Z792,(R u98 Z1942 98),Z3641,Z792⟩,⟨(R u18 Z1081 18),Z2190,Z3956,(R u18 Z1081 18)⟩,⟨Z1350,(R (R Z2460 u64 64) u176 176),(R Z4056 u112 112),Z1350⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z1370,Z2513,(R Z4061 u120 120)⟩,⟨Z536,(R (R Z1631 u64 64) u160 160),(R (R Z2938 u61 61) u185 185),Z4148⟩,⟨Z797,(R u98 Z1950 98),Z3725,Z797⟩,⟨(R u82 Z1113 82),Z2200,(R Z3964 u79 79),(R u82 Z1113 82)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u124 Z1429 124),Z2609,Z4081⟩,⟨Z615,Z1770,(R u63 Z3029 63),Z615⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2016,Z3895,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u124 Z2257 124),(R Z3987 u96 96),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u69 Z330 69),(R (R Z1496 u95 95) u125 125),(R u124 Z2682 124),Z4111⟩,⟨Z707,(R u98 Z1836 98),(R (R (R Z3199 u61 61) u64 64) u190 190),Z707⟩,⟨(R u82 Z997 82),Z2091,(R Z3919 u79 79),(R u82 Z997 82)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z2328 u111 111) u125 125),(R Z4025 u112 112),(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1548 u96 96) u126 126),Z2756,(R Z4129 u120 120)⟩,⟨Z779,(R u69 Z1888 69),Z3495,Z779⟩,⟨Z1051,(R u98 Z2154 98),Z3944,Z1051⟩,⟨(R u18 Z1303 18),(R u63 Z2390 63),Z4043,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z1390 u95 95) u123 123),(R (R Z2539 u81 81) u97 97),(R Z4067 u96 96)⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R u34 (R u1 Z1669 1) 34),Z2958,(R Z4154 u120 120)⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R (R Z1979 u55 55) u167 167),Z3773,(R (R (R Z828 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1121 82),(R (R Z2219 u111 111) u123 123),(R Z3969 u79 79),(R u82 Z1121 82)⟩⟩,⟨⟨(R u69 Z277 69),(R Z1441 u96 96),Z2624,Z4093⟩,⟨Z619,Z1789,(R u63 Z3036 63),Z619⟩,⟨Z936,Z2025,Z3901,Z936⟩,⟨Z1187,(R u124 Z2269 124),(R Z3999 u112 112),Z1187⟩⟩,⟨⟨Z353,Z1501,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4116⟩,⟨Z718,(R u98 Z1841 98),(R u63 Z3243 63),Z718⟩,⟨(R u82 Z1007 82),(R (R Z2112 u73 73) u97 97),(R Z3925 u96 96),(R u82 Z1007 82)⟩,⟨Z1247,Z2339,Z4029,Z1247⟩⟩,⟨⟨Z497,(R u63 Z1562 63),(R (R Z2800 u120 120) u126 126),(R Z4134 u112 112)⟩,⟨Z783,(R u69 Z1898 69),Z3582,Z783⟩,⟨Z1058,(R u98 Z2163 98),Z3949,Z1058⟩,⟨(R u82 Z1322 82),(R u63 Z2398 63),Z4047,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1395,(R u34 (R u18 Z2561 18) 34),(R Z4071 u96 96)⟩,⟨Z593,(R u98 Z1736 98),(R (R Z2964 u123 123) u125 125),Z4159⟩,⟨(R u18 (R u1 Z840 1) 18),Z1997,Z3800,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1153 u55 55) u151 151),Z2224,(R Z3974 u79 79),(R (R Z1153 u55 55) u151 151)⟩⟩,⟨⟨Z300,(R (R Z1470 u61 61) u157 157),(R (R Z2642 u119 119) u123 123),Z4103⟩,⟨Z630,Z1799,(R u128 (R u124 Z3109 124) 128),Z630⟩,⟨Z961,Z2044,Z3907,Z961⟩,⟨Z1192,(R (R Z2300 u61 61) u173 173),(R Z4015 u126 126),Z1192⟩⟩,⟨⟨Z399,Z1507,Z2732,(R Z4120 u120 120)⟩,⟨Z722,Z1866,Z3318,Z722⟩,⟨(R u82 Z1011 82),Z2117,(R Z3931 u112 112),(R u82 Z1011 82)⟩,⟨Z1268,Z2362,Z4034,Z1268⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u63 Z1571 63),(R (R (R Z2880 u55 55) u64 64) u184 184),(R Z4138 u112 112)⟩,⟨Z787,(R u98 Z1932 98),Z3635,Z787⟩,⟨(R u69 Z1065 69),Z2178,Z3953,(R u69 Z1065 69)⟩,⟨(R u82 Z1332 82),(R (R Z2456 u64 64) u176 176),Z4053,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R Z1418 u60 60),(R u98 (R u82 Z2587 82) 98),(R (R Z4075 u96 96) u120 120)⟩,⟨Z597,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2989 u60 60),(R Z4166 u126 126)⟩,⟨(R u82 Z909 82),(R (R Z2009 u111 111) u119 119),Z3854,(R u82 Z909 82)⟩,⟨Z1167,Z2241,(R Z3978 u79 79),Z1167⟩⟩,⟨⟨Z317,Z1479,Z2653,Z4107⟩,⟨(R u69 Z653 69),(R u98 Z1826 98),(R u128 (R u124 Z3115 124) 128),(R u69 Z653 69)⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z2063 u112 112) u120 120),Z3913,(R (R Z969 u67 67) u81 81)⟩,⟨Z1211,(R (R Z2323 u111 111) u125 125),Z4020,Z1211⟩⟩,⟨⟨Z403,Z1515,(R (R Z2750 u119 119) u125 125),Z4125⟩,⟨(R Z749 u143 143),Z1881,Z3357,(R Z749 u143 143)⟩,⟨Z1027,(R u98 Z2145 98),(R Z3939 u126 126),Z1027⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2379 u112 112) u126 126),Z4039,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z518,Z1623,Z2912,Z4144⟩,⟨Z793,(R u98 Z1943 98),Z3651,Z793⟩,⟨(R u82 Z1103 82),(R Z2191 u171 171),(R Z3957 u120 120),(R u82 Z1103 82)⟩,⟨Z1351,Z2488,Z4057,Z1351⟩⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),Z1375,Z2525,Z4062⟩,⟨Z548,(R u34 (R u1 Z1663 1) 34),Z2946,(R Z4151 u126 126)⟩,⟨Z814,Z1955,Z3726,Z814⟩,⟨(R u82 Z1115 82),Z2205,(R Z3965 u79 79),(R u82 Z1115 82)⟩⟩,⟨⟨(R u69 Z244 69),(R u124 Z1430 124),(R (R Z2616 u55 55) u179 179),Z4083⟩,⟨Z616,Z1777,(R u63 Z3030 63),Z616⟩,⟨Z917,Z2019,Z3896,Z917⟩,⟨(R (R Z1181 u95 95) u119 119),Z2258,Z3993,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z336,(R (R Z1497 u95 95) u125 125),(R u124 Z2693 124),(R Z4113 u126 126)⟩,⟨Z713,(R u98 Z1837 98),(R (R (R Z3200 u61 61) u64 64) u190 190),Z713⟩,⟨(R u82 Z998 82),Z2093,Z3922,(R u82 Z998 82)⟩,⟨(R (R Z1234 u96 96) u120 120),Z2329,Z4026,(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1552 u96 96) u126 126),Z2757,Z4130⟩,⟨Z780,Z1892,Z3496,Z780⟩,⟨(R u69 Z1052 69),(R u98 Z2157 98),Z3945,(R u69 Z1052 69)⟩,⟨(R u18 Z1306 18),(R u63 Z2392 63),Z4044,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),(R Z4068 u96 96)⟩,⟨Z565,(R u34 Z1720 34),(R (R Z2959 u123 123) u125 125),Z4155⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1982 u55 55) u167 167),Z3774,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1129,(R (R Z2221 u111 111) u123 123),(R Z3970 u79 79),Z1129⟩⟩,⟨⟨(R u69 Z281 69),Z1447,Z2630,(R Z4095 u120 120)⟩,⟨Z621,(R (R Z1794 u67 67) u97 97),(R u63 Z3037 63),Z621⟩,⟨Z948,Z2028,Z3902,Z948⟩,⟨Z1189,Z2276,Z4005,Z1189⟩⟩,⟨⟨Z384,Z1502,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4117⟩,⟨Z719,Z1850,(R u63 Z3246 63),Z719⟩,⟨(R u82 Z1008 82),(R (R Z2114 u73 73) u97 97),Z3928,(R u82 Z1008 82)⟩,⟨Z1260,Z2341,(R Z4030 u120 120),Z1260⟩⟩,⟨⟨Z498,(R u63 Z1563 63),(R (R Z2801 u120 120) u126 126),(R Z4135 u112 112)⟩,⟨Z784,(R Z1899 u97 97),Z3613,Z784⟩,⟨(R u69 Z1059 69),Z2166,Z3950,(R u69 Z1059 69)⟩,⟨(R u82 Z1323 82),(R u63 Z2399 63),(R Z4049 u126 126),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1400,(R u98 (R u82 Z2577 82) 98),(R Z4072 u96 96)⟩,⟨Z594,(R u98 Z1739 98),Z2965,(R Z4161 u126 126)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2005 u111 111) u119 119),Z3823,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1154 u55 55) u151 151),Z2228,(R Z3975 u79 79),(R (R Z1154 u55 55) u151 151)⟩⟩,⟨⟨Z308,(R (R Z1471 u61 61) u157 157),(R (R Z2645 u119 119) u123 123),Z4104⟩,⟨Z631,(R u34 Z1801 34),(R u128 (R u124 Z3110 124) 128),Z631⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2058 u112 112) u120 120),Z3908,(R (R Z964 u67 67) u81 81)⟩,⟨Z1197,(R (R Z2302 u61 61) u173 173),Z4017,Z1197⟩⟩,⟨⟨Z400,Z1509,Z2733,Z4121⟩,⟨Z723,(R Z1875 u5 5),Z3325,Z723⟩,⟨(R u82 Z1012 82),(R u34 Z2122 34),Z3934,(R u82 Z1012 82)⟩,⟨Z1274,Z2364,(R Z4035 u96 96),Z1274⟩⟩,⟨⟨Z512,(R u63 Z1572 63),(R (R (R Z2881 u55 55) u64 64) u184 184),(R (R Z4140 u112 112) u126 126)⟩,⟨Z790,(R u98 Z1936 98),Z3637,Z790⟩,⟨(R u69 Z1069 69),Z2180,Z3954,(R u69 Z1069 69)⟩,⟨Z1337,(R (R Z2458 u64 64) u176 176),Z4054,Z1337⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z1423,Z2594,(R Z4076 u96 96)⟩,⟨Z598,Z1746,(R u124 Z2994 124),Z598⟩,⟨(R u82 Z910 82),(R (R Z2010 u111 111) u119 119),Z3857,(R u82 Z910 82)⟩,⟨(R Z1176 u95 95),(R Z2247 u60 60),(R (R Z3980 u79 79) u126 126),(R Z1176 u95 95)⟩⟩,⟨⟨Z318,Z1490,Z2654,Z4108⟩,⟨Z654,(R u98 Z1827 98),(R u124 Z3117 124),Z654⟩,⟨Z970,Z2064,(R Z3914 u120 120),Z970⟩,⟨Z1214,(R Z2324 u111 111),Z4022,Z1214⟩⟩,⟨⟨Z404,Z1516,(R (R Z2752 u119 119) u125 125),Z4126⟩,⟨(R Z750 u143 143),(R u69 Z1882 69),Z3422,(R Z750 u143 143)⟩,⟨Z1032,(R u98 Z2148 98),(R Z3940 u79 79),Z1032⟩,⟨Z1288,(R (R Z2381 u112 112) u126 126),Z4040,Z1288⟩⟩,⟨⟨Z519,(R (R Z1628 u64 64) u160 160),Z2914,(R Z4145 u120 120)⟩,⟨Z794,(R u98 Z1944 98),Z3661,Z794⟩,⟨(R u82 Z1107 82),(R Z2192 u171 171),Z3958,(R u82 Z1107 82)⟩,⟨Z1356,Z2499,Z4058,Z1356⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
