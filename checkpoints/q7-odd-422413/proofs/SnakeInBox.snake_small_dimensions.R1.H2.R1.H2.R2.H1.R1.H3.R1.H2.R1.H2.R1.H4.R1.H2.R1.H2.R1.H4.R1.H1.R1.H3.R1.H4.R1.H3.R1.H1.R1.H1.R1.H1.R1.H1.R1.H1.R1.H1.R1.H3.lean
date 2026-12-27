import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1639906 : Store4 := (node (node (node (node (node (lf 155655) (lf 50033618231379) (lf 3293509) (lf 155655)) (node (lf 6107127819) (lf 1585320401323098192) (lf 138548129792016) (lf 6107127819)) (node (lf 166029410222094) (lf 7584161841) (lf 2064508) (lf 166029410222094)) (node (lf 35738222026781) (lf 2056415) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 3154255887) (lf 1540278906820018198) (lf 3539287) (lf 3154255887)) (node (lf 106113677893777) (lf 194620672491619) (lf 102265050841116) (lf 106113677893777)) (node (lf 106114751733905) (lf 1666395090623021106) (lf 138552827412566) (lf 106114751733905)) (node (lf 9298010295745849426076) (lf 3227907) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 5570224147) (lf 1794139) (lf 3391851) (lf 5570224147)) (node (lf 100617059377319) (lf 136905372803241) (lf 1490998) (lf 100617059377319)) (node (lf 133053390700723) (lf 2039929) (lf 133056342933606) (lf 133053390700723)) (node (lf 4899528713) (lf 3424537) (lf 4899528713) (lf 4899528713))) (node (node (lf 118209782161559) (lf 105181121531399715324264476) (lf 3383707) (lf 118209782161559)) (node (lf 128655344124076) (lf 139104396091565) (lf 126456320278586) (lf 128655344124076)) (node (lf 12282380454) (lf 16846250203) (lf 12282380454) (lf 12282380454)) (node (lf 1071978771065200782) (lf 3506479) (lf 1071978771065200782) (lf 1071978771065200782)))) (node (node (node (lf 13745036271623) (lf 50033618214931) (lf 3359055) (lf 13745036271623)) (node (lf 14631010459) (lf 123710025179345) (lf 1245208) (lf 14631010459)) (node (lf 131403519221927) (lf 132507057856689) (lf 126457662455886) (lf 131403519221927)) (node (lf 106115557187757) (lf 1024113) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 5301723143) (lf 14899929238) (lf 3490139) (lf 5301723143)) (node (lf 123708011454617) (lf 1612345848116297798) (lf 119857237147676) (lf 123708011454617)) (node (lf 8855234388183685070992) (lf 137455330025650) (lf 131956025983066) (lf 8855234388183685070992)) (node (lf 12953551024) (lf 3449251) (lf 12953551024) (lf 12953551024))) (node (node (lf 15944596496403) (lf 1558296054712582170) (lf 3539307) (lf 15944596496403)) (node (lf 126455515512999) (lf 136355549880488) (lf 123157516910646) (lf 126455515512999)) (node (lf 7852171315) (lf 136905641238745) (lf 133056611369066) (lf 7852171315)) (node (lf 58829979639883) (lf 3440927) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 1253401) (lf 139103322218653) (lf 100065222246416) (lf 1253401)) (node (lf 1417261) (lf 16175194347) (lf 136351925076026) (lf 1417261)) (node (lf 66524279136281) (lf 2072701) (lf 66524279136281) (lf 66524279136281)) (node (lf 44535523155985) (lf 3424567) (lf 44535523155985) (lf 44535523155985)))) (node (node (node (lf 5033271307) (lf 6241820755) (lf 3490127) (lf 5033271307)) (node (lf 121506840682651) (lf 123709890961569) (lf 123155503644696) (lf 121506840682651)) (node (lf 106114751783085) (lf 1085498367919587504) (lf 138552290541646) (lf 106114751783085)) (node (lf 139100906021037) (lf 991329) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 13825605775) (lf 48934106505241) (lf 3375457) (lf 13825605775)) (node (lf 1417385) (lf 131407277777063) (lf 131951865233436) (lf 1417385)) (node (lf 11289920813158069854226) (lf 13724936103172250435636) (lf 126458870415456) (lf 11289920813158069854226)) (node (lf 178126521466952) (lf 3391755) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 12080873621) (lf 1126021967399051418) (lf 3424627) (lf 12080873621)) (node (lf 15637749927) (lf 199018853261386) (lf 133053121708086) (lf 15637749927)) (node (lf 16443220149) (lf 136905574121688) (lf 136355548954736) (lf 16443220149)) (node (lf 1695823) (lf 3178789) (lf 1695823) (lf 1695823))) (node (node (lf 88520954929289) (lf 15101321435) (lf 117657408552976) (lf 88520954929289)) (node (lf 1941677) (lf 16040943847) (lf 1753174) (lf 1941677)) (node (lf 172627352576050) (lf 139104664527037) (lf 172627352576050) (lf 172627352576050)) (node (lf 62127843434513) (lf 3440955) (lf 62127843434513) (lf 62127843434513)))) (node (node (node (lf 24740957921293) (lf 1761367) (lf 3277139) (lf 24740957921293)) (node (lf 19193348110) (lf 1013431976714764448) (lf 133051108442136) (lf 19193348110)) (node (lf 132504104607919) (lf 1990771) (lf 128657222615126) (lf 132504104607919)) (node (lf 139101174472877) (lf 794689) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 10035389090457605750792) (lf 136903762043033) (lf 3408231) (lf 10035389090457605750792)) (node (lf 1368103) (lf 1908841) (lf 100067235512366) (lf 1368103)) (node (lf 102266796671155) (lf 139104933028021) (lf 136354475212896) (lf 102266796671155)) (node (lf 47834057990151) (lf 3490065) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 3691192343) (lf 51133398294557) (lf 3449251) (lf 3691192343)) (node (lf 15772016813) (lf 1941613) (lf 113262180548666) (lf 15772016813)) (node (lf 1396146674501828630) (lf 16980598971) (lf 138555109113976) (lf 1396146674501828630)) (node (lf 1504246261309063182) (lf 3211559) (lf 1504246261309063182) (lf 1504246261309063182))) (node (node (lf 1269787) (lf 14967070927) (lf 128652524994576) (lf 1269787)) (node (lf 1433647) (lf 16040911023) (lf 1917034) (lf 1433647)) (node (lf 12685107379) (lf 1139548161054572732) (lf 12685107379) (lf 12685107379)) (node (lf 123709085573265) (lf 3547567) (lf 123709085573265) (lf 123709085573265))))) (node (node (node (node (lf 141838208024582) (lf 47834460741651) (lf 3342661) (lf 141838208024582)) (node (lf 6107389979) (lf 123710025212121) (lf 85772107743256) (lf 6107389979)) (node (lf 11879702695) (lf 132507192107185) (lf 117661569302606) (lf 11879702695)) (node (lf 33539064438813) (lf 1958111) (lf 33539064438813) (lf 33539064438813))) (node (node (lf 5301739535) (lf 122610110881943) (lf 3391835) (lf 5301739535)) (node (lf 123708011454621) (lf 194621209362531) (lf 1277980) (lf 123708011454621)) (node (lf 132504104607913) (lf 138005152948403) (lf 123159932829786) (lf 132504104607913)) (node (lf 1581121) (lf 3293443) (lf 1581121) (lf 1581121))) (node (node (lf 3422773267) (lf 51133398278171) (lf 3441003) (lf 3422773267)) (node (lf 127005875314855) (lf 136355549880550) (lf 113261912113206) (lf 127005875314855)) (node (lf 1482805) (lf 66528306077753) (lf 136354877866086) (lf 1482805)) (node (lf 7047094345) (lf 3391773) (lf 7047094345) (lf 7047094345))) (node (node (lf 12215058583) (lf 139103322218715) (lf 3244417) (lf 12215058583)) (node (lf 15704899756) (lf 131957302050988) (lf 128655343566906) (lf 15704899756)) (node (lf 12282380438) (lf 16846250171) (lf 12282380438) (lf 12282380438)) (node (lf 1071978771065200782) (lf 3522863) (lf 1071978771065200782) (lf 1071978771065200782)))) (node (node (node (lf 22541666230281) (lf 63228026183699) (lf 3408207) (lf 22541666230281)) (node (lf 1286173) (lf 123710025179297) (lf 113259898847256) (lf 1286173)) (node (lf 1071953480082833550) (lf 132507057660081) (lf 131955220676686) (lf 1071953480082833550)) (node (lf 106115557187741) (lf 1024097) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 5301985295) (lf 1777753) (lf 3539291) (lf 5301985295)) (node (lf 123708011454609) (lf 1612345848116297766) (lf 123155772080156) (lf 123708011454609)) (node (lf 1466419) (lf 16376553650) (lf 133055537627226) (lf 1466419)) (node (lf 12953551008) (lf 3482023) (lf 12953551008) (lf 12953551008))) (node (node (lf 46731190542357) (lf 1558295504352788506) (lf 3285391) (lf 46731190542357)) (node (lf 126456052383911) (lf 1925227) (lf 126456051843126) (lf 126456052383911)) (node (lf 12685058227) (lf 16712106216) (lf 136355146301546) (lf 12685058227)) (node (lf 50033081278475) (lf 3473695) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 10330573011789929414664) (lf 138553499295962) (lf 102264245534736) (lf 10330573011789929414664)) (node (lf 4094042157) (lf 16175194343) (lf 138550948364346) (lf 4094042157)) (node (lf 66524279119897) (lf 8389500989) (lf 66524279119897) (lf 66524279119897)) (node (lf 44535523123217) (lf 3506487) (lf 44535523123217) (lf 44535523123217)))) (node (node (node (lf 1812062219) (lf 7852433491) (lf 3539279) (lf 1812062219)) (node (lf 1812127759) (lf 123709890896033) (lf 126454038577176) (lf 1812127759)) (node (lf 132503030849709) (lf 1085498367919390896) (lf 119861129461846) (lf 132503030849709)) (node (lf 106115557138589) (lf 991297) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 1187857) (lf 66526426882073) (lf 3514795) (lf 1187857)) (node (lf 1482921) (lf 15973810407) (lf 133051376877596) (lf 1482921)) (node (lf 102816619602099) (lf 139104933028083) (lf 128657893703776) (lf 102816619602099)) (node (lf 47834058006599) (lf 3457291) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 1237015) (lf 137453853434010) (lf 3178869) (lf 1237015)) (node (lf 15637815465) (lf 199018786078794) (lf 136351656640566) (lf 15637815465)) (node (lf 1098981675319574676) (lf 16980599027) (lf 138554572243056) (lf 1098981675319574676)) (node (lf 44535523139655) (lf 3195173) (lf 44535523139655) (lf 44535523139655))) (node (node (lf 119307817394327) (lf 15101321431) (lf 119856431841296) (lf 119307817394327)) (node (lf 12685025453) (lf 16040943823) (lf 1785946) (lf 12685025453)) (node (lf 1414163272303001626) (lf 139104664395965) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 62128917192721) (lf 3473723) (lf 62128917192721) (lf 62128917192721)))) (node (node (node (lf 9887797121271134789642) (lf 1540279456911474758) (lf 3424599) (lf 9887797121271134789642)) (node (lf 19193315342) (lf 1013431976714698912) (lf 136349643374616) (lf 19193315342)) (node (lf 132503030849681) (lf 1666395641519816786) (lf 131955757547606) (lf 132503030849681)) (node (lf 139101174472861) (lf 14167657960940944228416) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 97317584773263) (lf 136904298930329) (lf 3424615) (lf 97317584773263)) (node (lf 56628540203047) (lf 136905372803303) (lf 1425454) (lf 56628540203047)) (node (lf 1089973376620331187) (lf 136355885498548) (lf 138553498501216) (lf 1089973376620331187)) (node (lf 56630151012359) (lf 3391763) (lf 56630151012359) (lf 56630151012359))) (node (node (lf 5838675991) (lf 51133398229021) (lf 3187075) (lf 5838675991)) (node (lf 15772115117) (lf 139104396091627) (lf 117660227125306) (lf 15772115117)) (node (lf 1396146674501730326) (lf 16846315755) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 1504246261309030414) (lf 3408175) (lf 1504246261309030414) (lf 1504246261309030414))) (node (node (lf 3959660571) (lf 14967038159) (lf 131951059927056) (lf 3959660571)) (node (lf 166029477404710) (lf 16040714415) (lf 1966192) (lf 166029477404710)) (node (lf 138001394393267) (lf 1139548160517701820) (lf 138001394393267) (lf 138001394393267)) (node (lf 132505178595473) (lf 3178821) (lf 132505178595473) (lf 132505178595473))))) (node (node (node (node (lf 4764803079) (lf 63228026200147) (lf 3162439) (lf 4764803079)) (node (lf 120409073885339) (lf 123710025212113) (lf 100065759117336) (lf 120409073885339)) (node (lf 11879702671) (lf 132507192074417) (lf 119860592590926) (lf 11879702671)) (node (lf 68723570860061) (lf 16779165918) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 43433863553039) (lf 14899937495) (lf 3440987) (lf 43433863553039)) (node (lf 106113677861009) (lf 194621209395299) (lf 113260167282716) (lf 106113677861009)) (node (lf 132503030800529) (lf 16779215091) (lf 126458467762266) (lf 132503030800529)) (node (lf 106115557105825) (lf 3350935) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 5570453523) (lf 1558296054712647754) (lf 3457387) (lf 5570453523)) (node (lf 127005875364007) (lf 131957033582760) (lf 117659958689846) (lf 127005875364007)) (node (lf 4094074931) (lf 66528305946681) (lf 138553901154406) (lf 4094074931)) (node (lf 50033081294923) (lf 3359007) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 14362542231) (lf 123709890977949) (lf 83572547584016) (lf 14362542231)) (node (lf 15704998060) (lf 138554371817644) (lf 131953878499386) (lf 15704998060)) (node (lf 12282282134) (lf 16846119099) (lf 12282282134) (lf 12282282134)) (node (lf 130856783569038) (lf 3162419) (lf 130856783569038) (lf 130856783569038)))) (node (node (node (lf 40133852274697) (lf 12470512451469814947858) (lf 3440975) (lf 40133852274697)) (node (lf 10478020865789331144716) (lf 123710025113761) (lf 117657945423896) (lf 10478020865789331144716)) (node (lf 1450033) (lf 132506789224625) (lf 133054732320846) (lf 1450033)) (node (lf 139101174472891) (lf 1024065) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 113811198713999) (lf 66526963769431) (lf 3244381) (lf 113811198713999)) (node (lf 1008894837687255184) (lf 1612345848116068390) (lf 126454307012636) (lf 1008894837687255184)) (node (lf 63225878470707) (lf 16779206834) (lf 136354072559706) (lf 63225878470707)) (node (lf 106115489988768) (lf 3514795) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 10182981059645553156114) (lf 122610379350171) (lf 3482023) (lf 10182981059645553156114)) (node (lf 3288670247) (lf 1630362445917470794) (lf 128655075131446) (lf 3288670247)) (node (lf 16443154611) (lf 16712106200) (lf 138554169589866) (lf 16443154611)) (node (lf 58829174300683) (lf 3490079) (lf 58829174300683) (lf 58829174300683))) (node (node (lf 10330573028832560988180) (lf 123160135155868) (lf 1179664) (lf 10330573028832560988180)) (node (lf 1450157) (lf 16175194319) (lf 1572928) (lf 1450157)) (node (lf 66524279021593) (lf 139105067180221) (lf 66524279021593) (lf 66524279021593)) (node (lf 62128917192783) (lf 3522871) (lf 62128917192783) (lf 62128917192783)))) (node (node (node (lf 9814001127880497659915) (lf 5704933397) (lf 3244369) (lf 9814001127880497659915)) (node (lf 157231907782670) (lf 123709622460577) (lf 128653061865496) (lf 157231907782670)) (node (lf 106114751783081) (lf 1085498367650955440) (lf 123159664394326) (lf 106114751783081)) (node (lf 139101174472885) (lf 925793) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 44531361882121) (lf 66526963769369) (lf 3228003) (lf 44531361882121)) (node (lf 1482925) (lf 15571148966) (lf 136349911810076) (lf 1482925)) (node (lf 133602945179827) (lf 136905641320629) (lf 131956428636256) (lf 133602945179827)) (node (lf 56630151028807) (lf 3244301) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 1677910035) (lf 1810525) (lf 3228021) (lf 1677910035)) (node (lf 1044931881915957384) (lf 16846266603) (lf 138550679928886) (lf 1044931881915957384)) (node (lf 1499191) (lf 16980599019) (lf 136355683172466) (lf 1499191)) (node (lf 43435743043599) (lf 3309861) (lf 43435743043599) (lf 43435743043599))) (node (node (lf 720660063086346376) (lf 15101321423) (lf 123154966773776) (lf 720660063086346376)) (node (lf 15906250925) (lf 16040943791) (lf 1835104) (lf 15906250925)) (node (lf 172627352576026) (lf 1139548161054703836) (lf 172627352576026) (lf 172627352576026)) (node (lf 101553901350691461164236816) (lf 3506491) (lf 101553901350691461164236816) (lf 101553901350691461164236816)))) (node (node (node (lf 1171471) (lf 1540279456911474710) (lf 3473751) (lf 1171471)) (node (lf 157231907782670) (lf 1013431976446263456) (lf 138548666662936) (lf 157231907782670)) (node (lf 106114751766673) (lf 1666395641519816754) (lf 133055269191766) (lf 106114751766673)) (node (lf 139100905971869) (lf 3162371) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 114910844690577) (lf 123159866687640) (lf 3506535) (lf 114910844690577)) (node (lf 56628003266567) (lf 132506789404841) (lf 123156980039726) (lf 56628003266567)) (node (lf 133053122248883) (lf 138554908754100) (lf 128658296356966) (lf 133053122248883)) (node (lf 12027736546106405347334) (lf 3178773) (lf 12027736546106405347334) (lf 12027736546106405347334))) (node (node (lf 47832447000599) (lf 68725718605853) (lf 3219847) (lf 47832447000599)) (node (lf 15772115119) (lf 132507057873069) (lf 119859250413626) (lf 15772115119)) (node (lf 1396146124410372118) (lf 16846315739) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1504245711217672206) (lf 3440943) (lf 1504245711217672206) (lf 1504245711217672206))) (node (node (lf 6107144219) (lf 1008928926708973774) (lf 133050571571216) (lf 6107144219)) (node (lf 166029477404686) (lf 1974385) (lf 1982578) (lf 166029477404686)) (node (lf 1126003273486450842) (lf 1139544861982818492) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 132506252353681) (lf 3227973) (lf 132506252353681) (lf 132506252353681))))) (node (node (node (node (lf 1543626759) (lf 63228026216531) (lf 3342663) (lf 1543626759)) (node (lf 12483526811) (lf 123710025212065) (lf 102264782405656) (lf 12483526811)) (node (lf 16040468655) (lf 132507191877809) (lf 123159127523406) (lf 16040468655)) (node (lf 106115557187765) (lf 1024121) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 5301723147) (lf 122060287959190) (lf 3473755) (lf 5301723147)) (node (lf 123705863905425) (lf 1892455) (lf 117658213859356) (lf 123705863905425)) (node (lf 132504104607889) (lf 137455330025650) (lf 128657491050586) (lf 132504104607889)) (node (lf 106115489988768) (lf 3416479) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 82814444134824463330082835) (lf 1558296054712647706) (lf 3506539) (lf 82814444134824463330082835)) (node (lf 100067236446375) (lf 136355080093864) (lf 119858981978166) (lf 100067236446375)) (node (lf 3557187605) (lf 8121032761) (lf 131957099724906) (lf 3557187605)) (node (lf 58829174317131) (lf 3408159) (lf 58829174317131) (lf 58829174317131))) (node (node (lf 14362787991) (lf 139103053766813) (lf 85771570872336) (lf 14362787991)) (node (lf 15704998062) (lf 138554573168812) (lf 133053390143546) (lf 15704998062)) (node (lf 31339772813337) (lf 9298289549712696230074) (lf 31339772813337) (lf 31339772813337)) (node (lf 1712209) (lf 3408183) (lf 1712209) (lf 1712209)))) (node (node (node (lf 11275468937) (lf 5973385299) (lf 3457359) (lf 11275468937)) (node (lf 10478164980977407000588) (lf 123709890961617) (lf 119856968712216) (lf 10478164980977407000588)) (node (lf 62125695688721) (lf 1085498367919587536) (lf 136353267253326) (lf 62125695688721)) (node (lf 139100906021045) (lf 991345) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 11678122127) (lf 53332287348761) (lf 3318163) (lf 11678122127)) (node (lf 160532187676712) (lf 1612345298024710182) (lf 128653330300956) (lf 160532187676712)) (node (lf 63225878437907) (lf 2007157) (lf 138553095848026) (lf 63225878437907)) (node (lf 12953452704) (lf 3547567) (lf 12953452704) (lf 12953452704))) (node (node (lf 10470228117) (lf 137453853442267) (lf 3391859) (lf 10470228117)) (node (lf 11879653543) (lf 199018853261410) (lf 131953610063926) (lf 11879653543)) (node (lf 12685058197) (lf 16712007896) (lf 133057014022256) (lf 12685058197)) (node (lf 5167996941) (lf 3522847) (lf 5167996941) (lf 5167996941))) (node (node (lf 10330573028832560988168) (lf 138553297944732) (lf 113259361976336) (lf 10330573028832560988168)) (node (lf 1548461) (lf 16175194287) (lf 1687630) (lf 1548461)) (node (lf 1531963) (lf 139104664527069) (lf 1531963) (lf 1531963)) (node (lf 53331750412305) (lf 3391803) (lf 53331750412305) (lf 53331750412305)))) (node (node (node (lf 15944059559947) (lf 7852499029) (lf 3162451) (lf 15944059559947)) (node (lf 19193348118) (lf 1013431976714764496) (lf 131951596797976) (lf 19193348118)) (node (lf 106114751783057) (lf 1085497268139327664) (lf 126458199326806) (lf 106114751783057)) (node (lf 106115557073053) (lf 925761) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 10035389090457605750796) (lf 136904298930391) (lf 3309923) (lf 10035389090457605750796)) (node (lf 12081004712) (lf 15973802150) (lf 138548935098396) (lf 12081004712)) (node (lf 133603213631667) (lf 139104664576181) (lf 133055940280416) (lf 133603213631667)) (node (lf 56630687948871) (lf 3457297) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 1677910023) (lf 53332555816989) (lf 3252619) (lf 1677910023)) (node (lf 12550791341) (lf 137454927315179) (lf 1523770) (lf 12550791341)) (node (lf 1396146674501828646) (lf 16980599003) (lf 138554706460786) (lf 1396146674501828646)) (node (lf 1504246261309063238) (lf 3326245) (lf 1504246261309063238) (lf 1504246261309063238))) (node (node (lf 972865490711134356) (lf 14967070935) (lf 126453501706256) (lf 972865490711134356)) (node (lf 15906349229) (lf 16040911055) (lf 1884262) (lf 15906349229)) (node (lf 172627285393434) (lf 1139548161054703804) (lf 172627285393434) (lf 172627285393434)) (node (lf 132506252353743) (lf 3522875) (lf 132506252353743) (lf 132506252353743)))) (node (node (node (lf 43431850270727) (lf 1540279456911376406) (lf 3490135) (lf 43431850270727)) (node (lf 106113677893785) (lf 63229100089443) (lf 100066027552796) (lf 106113677893785)) (node (lf 132504104607917) (lf 1666395641519685682) (lf 136353804124246) (lf 132504104607917)) (node (lf 139100905906333) (lf 3187075) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 5570207763) (lf 136354476007576) (lf 3539303) (lf 5570207763)) (node (lf 10847144912192706764806) (lf 136904835915945) (lf 102266795671606) (lf 10847144912192706764806)) (node (lf 133053390684339) (lf 138555110105268) (lf 131956831289446) (lf 133053390684339)) (node (lf 12027736550504451858438) (lf 3375385) (lf 12027736550504451858438) (lf 12027736550504451858438))) (node (node (lf 5838921751) (lf 105181121531399715726983244) (lf 3416479) (lf 5838921751)) (node (lf 12483674284) (lf 139104127639725) (lf 123157785346106) (lf 12483674284)) (node (lf 100617327796375) (lf 16846315707) (lf 100617327796375) (lf 100617327796375)) (node (lf 130856783577295) (lf 3457327) (lf 130856783577295) (lf 130856783577295))) (node (node (lf 50031738724379) (lf 1843297) (lf 136349106503696) (lf 50031738724379)) (node (lf 1360113478899384334) (lf 7584161873) (lf 2031736) (lf 1360113478899384334)) (node (lf 1548349) (lf 2056431) (lf 1548349) (lf 1548349)) (node (lf 123159329751184) (lf 3260741) (lf 123159329751184) (lf 123159329751184))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12f623a810f0979 0xf721e2c4610789 0x157621d855b88b2 0x157e21d84590791) (w 0xee21e7c3af079d 0x2ec07d43b98866 0x14a412b84b08ac3 0xf7c22683ca8ac7)) (q (w 0x159e04180988acb 0x15a629f80c3099d 0x4c41e8845b07c9 0xb6c1874131815e) (w 0x15ae11c834e87cb 0xb5a194c3330651 0x1134207456d85b6 0x15be09181ae881f))) (q (q (w 0xf84208c4330821 0x48c0ca80b68ae3 0x15ce0d781ab01e6 0xfba1d4c3a907d1) (w 0x15de1e3857588be 0x6ac0d780f30341 0x6c41d284028af3 0x3d40d6440387ae)) (q (w 0xf7a2bdc19906f6 0x4ac0b943ab8756 0x15f61d683ea87bf 0xf2420dc4590835) (w 0xf222c0c21f0aff 0x15f40ae45838752 0xf8a2c2c12d079a 0xf8e21080ff075e)))) (q (q (q (w 0xf322c3c41b0819 0x8e41a643ad875a 0x162606880b6879b 0x2da2c5c115016d) (w 0xfec0d8458d8222 0x2bc1d283d68b1f 0xf5e199834c874b 0x6a22c6c1150b19)) (q (w 0x164e0c4859181da 0xd341a783350b11 0x165608c81a88b13 0x5740b9857507cd) (w 0x10c423084088b2f 0x10c622f84228813 0x118628881f70aa5 0x76c2ccc40f0795))) (q (q (w 0xe2c1c385388b37 0xe3c1ca85388b3b 0x13241c884d28b3f 0xfa62ad83e88b43) (w 0xd3c0a880d3016d 0x6b22adc0f3069a 0x8dc1a745a3823e 0x6bc11d855a8b4b)) (q (w 0x169e054855b8356 0x26a2d4c14b02c1 0x16a42c645ab8b02 0x81c29245ad818a) (w 0xa7c29945af8a82 0x12ac03e85228b63 0x14c41c885428b67 0x3fc2b2809a8b6b))))) (q (q (q (q (w 0x16e616383108b6f 0xc8e0a68323027d 0x16ee06081150215 0x16f6270807b0959) (w 0x167c29a83910aa1 0x16fe0c281748b3f 0x11422e0c3ef02e1 0xb9418845c388b2)) (q (w 0x171e07681ac8b8b 0x14922e4c2d90621 0x4022e5c4c70176 0x116c1ce45cd87d2) (w 0x2bc00183d10b9f 0x174622f844e87a3 0xe761cf839d0005 0x39c1cfc59301c5))) (q (q (w 0x10e62ba84388ba7 0xfbc2eac45f07b5 0x48c0d081a887df 0x4022ebc0b10166) (w 0xebc1fb45d98176 0x37c07882d6875f 0xabe05d82ae87ef 0x176e197817f06f1)) (q (w 0x113a2eec2db06e9 0x1134222444f8baa 0xdec0a88374888b 0xdd40a8833a8bab) (w 0x4b40b945df86f6 0x110622f84408bc3 0xc2c17145e387ce 0x114422c84428617)))) (q (q (q (w 0x105a228c31b059a 0xa5a20bc3fb08b6 0x6341bc45e583ee 0x10ee22c843a8bcf) (w 0x7922f4c3ef02ed 0xe9c2e045eb85ee 0xc4c06982c6874f 0x34c1a745c1861e)) (q (w 0xb4622282d08bdb 0xfcc2f7c3ab01f9 0x17ce0fb81de8be3 0xd8c16b45f585da) (w 0xacc06880c68bef 0x173c1fd45f9856e 0x241fdc1b10006 0x1bc0258049001a))) (q (q (w 0x52c0d5400980da 0x62c13745cf8272 0x8dc11245fb831a 0x17fe06481608bfb) (w 0x6aa201c403015d 0x93a300c1af01e6 0x34c094460384c6 0x181e17981de8c0b)) (q (w 0x11a2304c26306f1 0x25a25cc4b90042 0x4dc196460b80b6 0x117c1e3460d86be) (w 0x5cc2bb80988c1f 0x184e06282b68c23 0x5b6005816d00dd 0x18560e281cb07f5)))))) (q (q (q (q (q (w 0x182c30bc57702e9 0x160c04d461980f6 0x48c188461b82b2 0x187e13a85f48c3b) (w 0x6aa310c083012d 0x183c2114623813e 0x20c12486210847 0x82410083fa8c1f)) (q (w 0x72403e824887f7 0xc3c07a82e48c4b 0x1ec04b42e5862a 0x18a61a983748c4f) (w 0x5622bec57d083d 0x15fc04d462b8b06 0x160404b462d843a 0x6ba317c05f0b03))) (q (q (w 0xa9415446318242 0x66c0d542a5886e 0x62e0c586228c67 0x107a311c19b0c45) (w 0xfe41f6441f8866 0xfe60c2817287db 0x57231ac0a90355 0x17c04b463787da)) (q (w 0x18ee15f834e8c73 0x18a21fec3fd0361 0x20c0bb46298666 0x18fe06882c48c7b) (w 0x8941148061047d 0x100620081b08c83 0xc94196814d067d 0x191614581aa8c87)))) (q (q (q (w 0x10a220bc4170361 0x5fc0d444298866 0x191e0db81d68867 0x19260bc80ef01bd) (w 0xc3a2f2c2750bc9 0x8c04c464b8576 0x8c2cd80988c9b 0x18261ab86088c9f)) (q (w 0xa328c27503bd 0xe8400143a38746 0xe861d980148007 0x11a00ac3b10029) (w 0xf4c05740478776 0x2be1ea80ae8763 0xe6a0d8c3ff0361 0x117c1e1439b88c6))) (q (q (w 0x5622f80148767 0xf02023c45f008d 0x11341db43bb88b2 0xe8622683a0876f) (w 0xec21e0c45b0809 0x115c21a43b188ba 0xf4e22b84548787 0xff2001c4570005)) (q (w 0x112c0d843d588ae 0xe8e21783a28363 0x191a1fec42f0801 0x10c420543ff8392) (w 0xfe603f83f88803 0x18e2202c08902f9 0x166404c442f80fa 0xe12225c1dd086b))))) (q (q (q (q (w 0x974312444d85d6 0x10d621a81d888ab 0xdea22bc07d0c15 0x33c0b04459831a) (w 0xc6c2e1840c88b7 0x7c0dd81da88bb 0x82e1058614803f 0xaa412284290879)) (q (w 0x6ba22fc1c9036e 0x15fc04a4463821a 0x8cc02d862c8c8f 0x6ac07981288ca7) (w 0x6240d64655835e 0xc340d74657823e 0x1f412e82468cb3 0x19760a8837a8cb7))) (q (q (w 0x83232fc5c30849 0x49c0d64417882e 0x198e17882b28cc3 0x6e410f800703b9) (w 0x199619b8326800f 0xf92333c0c302c9 0x6dc10d43e585d2 0x19a607680e28437)) (q (w 0xb9e2fb80db05cd 0x762335c13702c1 0x4342e4466d8b32 0x19be09381ae8b93) (w 0xe12338c2f10709 0x3bc1bd467385d2 0xce41a5467585be 0xce40c783788cef)))) (q (q (q (w 0x19ee0a8833c8cf3 0xd3a33ec19f06f5 0x2cc19e467f8582 0x8141054681858a) (w 0x82e1b18384840b 0xd3210dc2070435 0x16404b4683866a 0x1a1e09b817c8d0b)) (q (w 0x6a2344c2e106ed 0x34c162468b8312 0x1a3e33d81aa8d1b 0x1a4616082bb0191) (w 0xc6c19081490661 0xc6e02f809a8293 0x1882349c0a10355 0x52c09c469580be))) (q (q (w 0x1a6615d82b28d2f 0x872151c2a305a5 0x81c316469b840e 0x4ac0b0462d80b6) (w 0x1a7e19c834c8d3b 0xd3230dc0590c35 0x4340d4468f8d1e 0x1a8e07681288d43)) (q (w 0xe12352c33d0695 0x1aa617986a786b6 0x91a355c13f02c1 0x16c2d546ad80fe) (w 0x102620481d88d5f 0xc4a358c1930355 0x1f404c46b381e6 0x1ade05c82b68d6b))))))) (q (q (q (q (q (q (w 0x1a061a786810699 0x16e235cc14d0279 0xc52089c0b10226 0x2c407241ff83fe) (w 0xc940a681388d77 0x8e411346bd865a 0xfbe1f781708d7f 0x2ec2ec83e902b9)) (q (w 0x2cc09f81628bb3 0xe12360c1650192 0xd541c246c386a6 0x1b1e087846a8d8b) (w 0x82a364c12d063d 0x174418f46cb85e6 0x1b3617986c4863f 0x1a2a367c12d02ad))) (q (q (w 0xba41fb46d1823e 0x1b561b9867a8da7 0xc921f7c3ef0201 0x3d417146d78666) (w 0x2e434e46d986ee 0x1b6e17683848d3b 0xf4236ec0bb0a61 0xc721e8c0170032)) (q (w 0x7c432746df853e 0xac010846e8dc3 0x1b7636e84c88dc7 0x1292372c05f0439) (w 0x12c2373c4d900f6 0x1162374c4e500f6 0x3bc0d6445986b2 0xb8417781128dd7)))) (q (q (q (w 0x7bc0f9850a8227 0x1bb616e85b883e7 0x75a377c2db0621 0xccc1bb41d78392) (w 0x1bce0c381aa8de3 0x7160e581c507f5 0x1bd61bb80dd05c5 0x13e237bc187016d)) (q (w 0xb8c1bb46f981ba 0x1bf60c681ac8df7 0xd2a031c063044d 0x18fe19e82278c7e) (w 0x177237fc18d0351 0xc422eec2db0cba 0xb1a32ec2bb05d6 0xb1e189831705d6))) (q (q (w 0xd6419c818f06ed 0x1c0e0e482488e03 0x15622b8c57101fd 0x16762ce853b0722) (w 0xb12382c3530651 0x121a383c2ed05ee 0x1212384c4e90466 0x2da385c4d30466)) (q (w 0x8cc248470d81e6 0x8bc29c422d845a 0x1232116c22d0936 0x6ba117c515046a) (w 0x8bc28f4235822a 0x1940b2422d845a 0x1c3e07781a8845f 0x6a2388c0ef016d))))) (q (q (q (q (w 0x1c5608887138332 0xc4c38bc0f7016d 0x7dc0fe86e28e33 0x1aac0bd81608e37) (w 0x34c068810a82f7 0x1c7e16085c48e3b 0x6a2378c3530de1 0x4cc05b47218206)) (q (w 0xc2e07a830a8e47 0x192a33cc3590cf1 0x9ec2f5464b85d6 0x1c9604f86b08bd7) (w 0xe12393c0a50c61 0xba4362472986b2 0x1b5e1a986d68e57 0x1772377c2e90ddd))) (q (q (w 0xd5433a45dd86aa 0x1cb617586988ceb 0x1c7a376c0b10dd9 0x9e4303471f8162) (w 0x1bb617486ec8c0f 0xcfe0c68187067d 0x6a2397c29f0555 0x1cce05b8731832a)) (q (w 0x1cd628881ef0901 0x2da39bc0f101c9 0x1cdc18947398182 0x1cee0db82ac8e6f) (w 0x151239ec14b027d 0x16e239fc511036e 0x16e617780c50182 0x89a3a0c14b0655)))) (q (q (q (w 0x66405b40c5818a 0x1d1617c82b68e87 0x141a016c02d03c1 0x11b23a3c47503e2) (w 0x5340b1474983e2 0xbe4309474b8696 0x1d3609a816085f3 0xb4a081c10302c1)) (q (w 0xc4085474f8392 0x1d4e14a82248ea3 0x19b604a81c90cd9 0x2b2128c27104a1) (w 0x1bda3aac1fb03ee 0x88c11e47578312 0x1d6e05a80e28eb3 0xb6c3aec26308b1))) (q (q (w 0x1d8602781528ebf 0x6a23b1c2db08b1 0xba416b47658246 0x1da6139820a8ecf) (w 0x1a223b5c271049d 0x19ac352433b8676 0x19ae05980cf01a6 0x1a2a344c0ab0355)) (q (w 0x7c4286476d8222 0x974296476f88fa 0x61c390425d896a 0x1dce08a81a88ee3) (w 0x1c8a3bac0db0e45 0xdda3bbc11d0242 0x8cc34d477986b2 0x37417187788ef7)))))) (q (q (q (q (q (w 0x1dfe11d80648efb 0x4cc19e4781846e 0x81c22f4783826e 0x594061872288bf) (w 0x30c15b478582c6 0x1e2616086a48f0f 0x1a623c5c0a9035d 0x4b40ac478d86fe)) (q (w 0xd640c7817c82b3 0x142405d84c2831f 0xc26184834a8a13 0x940e484090501) (w 0x77c27a84ef03de 0x13cc186822b0522 0x9541a5834d09f2 0xdf41c0835506ae))) (q (q (w 0x12ec236830906ee 0xc2603d84a88503 0x117a1bec0990ace 0xa040d54409853e) (w 0xa060d481270b2a 0x113e18e844f01f5 0xa0422fc339016d 0xa060d4811f0eca)) (q (w 0xa04182845f0695 0xa063b281a9023e 0xa043c7c1950e85 0xdf41d383c68f23) (w 0x1e4e199834a874f 0xdc430e82ef01c1 0x1bbc0cc818d0696 0x1e4416081230502)))) (q (q (q (w 0x187604183088503 0x2ec16785e302ad 0x178e0e4860e82af 0x55e096829f02ad) (w 0x1de2307c2eb0565 0x1642464779831a 0x55c2d0479180be 0x137c29985370a62)) (q (w 0x1b3c2c1868482af 0x1f425045838106 0xf2c1d581008f2b 0x121c02d84da8f2f) (w 0x121402d84c48f33 0xdb418847918f22 0x3f42b285668f37 0x3ec1f486ce8acb))) (q (q (w 0x132426f85310176 0x55e0ab85c90a6e 0xfa61bf879b0351 0xf7421d83470555) (w 0x2ec0ab834781f6 0x14dc2648531053e 0x12ec15985330a72 0x1b3c1a182aa82af)) (q (w 0x17441d4843b063a 0x2ec07d83db07ba 0x14b4292812d053e 0x149c29584dd098e) (w 0xd0e0ca81aa8557 0xa7c27f80bb068d 0xd1e27c84f709fa 0x11f423b80bb0b05))))) (q (q (q (q (w 0x160e2b2802108ca 0x842e4c0bb0b6d 0x121c23584e100b2 0x160e05485830d9f) (w 0x1c6c2f8c5f102e9 0xdb426b830f0106 0xdfc2c181ab02fe 0x46425d8347024e)) (q (w 0xd641a983e9021a 0xaac260828106aa 0xa0430781570976 0xd541ab835906fe) (w 0xfa408c810d06a6 0xaae010856482af 0x1c6c0f0c1e10dc5 0xfcc1d580fd003a))) (q (q (w 0xdfc1c0808302ee 0x46425d8127021a 0x17bc1e5434787d2 0x4ac1a384d686db) (w 0xfa409181190bfe 0xd1e1bf82b306b2 0x17fa2b2c2330c59 0xc240ba45838e7a)) (q (w 0xdf2184c17f0336 0xeb418481ab0146 0x3f41ed83e10aea 0xd1c26e84730042) (w 0x4341ab83590976 0x13d41f48119024e 0x2ec2a1415782ae 0xe44296430989a6)))) (q (q (q (w 0xe44155847e868f 0xd1c26b8127021a 0x4640ab84bb068f 0xa041ac835707d2) (w 0x6dc01581dc82af 0xfa602f815a83bb 0x16da2f7c07b0d09 0xdb404d473d8056)) (q (w 0x1e761b686388f37 0x6b2364c2070d91 0x6dc0ed479f823a 0xefe1e283be83b7) (w 0xf1604180210131 0xd2a0dfc407037d 0x8ec1a644078576 0x1e8e03d84a68f43))) (q (q (w 0x5d404ec5770139 0x1e960a585948aef 0x3e0a7800f00e9 0x193403ac4230c49) (w 0x1ab612b86ac829f 0xdea109c2130661 0xccc1bc433181e2 0xe0419847a786a6)) (q (w 0x1ea62ba85e08663 0xa8418e82130641 0xa8617483128427 0xd5c12747ab85b6) (w 0x1ebe30b80988f5b 0x18fe113814d0c7d 0x1e4a3d8c29f0641 0xb1433b468d8d1a)))))))) (q (q (q (q (q (q (q (w 0x1ed601585668f67 0x1aaa3dbc0c10d55 0x3a3dcc0ff0172 0xc1da400f8166) (w 0xaec08c85fe8007 0x1eee3cb809a876b 0x1ef60b180b900a6 0x11ca37cc6f90975)) (q (w 0x1be401086e304f2 0x18ac31c46f98636 0x6dc15747bf80be 0x3dc079865c855f) (w 0xc6c01084668cbb 0x7b423d47c1885e 0x2da0f6c1f308de 0x164c39141f3857e))) (q (q (w 0x1f161c585008f87 0x2da3e3c2070cb5 0x5843b8c0c10ee2 0x1f2e3e284f48f93) (w 0x1ad4103831f078d 0x1f361c48534863f 0xc523e7c23d0699 0x4960fd82c1024a)) (q (w 0x26a063c0c7056d 0x13023e8c05b0056 0x9b43d347d380be 0x1f561c084048f4f) (w 0x13b23ebc57f0d35 0x11e21ccc4f50732 0x5f23ecc47b05b6 0x9361c0837b049a)))) (q (q (q (w 0x7fa194c3810651 0x1f429441ff8706 0xeb404c47db8962 0x1d23eec0fd07c2) (w 0x151c015809904ae 0x1f7e25887db0a52 0x1ad23f0c0750d69 0x15c40ed47e3879e)) (q (w 0xb6c27c45718176 0xe0c1c082d68fcb 0x1fa606186aa8fcf 0x5840398691069d) (w 0x8423647eb82c6 0xaee15d834e8fdb 0xb9a3f7c0f1016d 0x1fbc1bd47f18706))) (q (q (w 0x1fce06782b68fdf 0x2da2fbc2db0bed 0x1c8c2ff47f5866a 0x1fbe1c087ee8fef) (w 0x38a3fcc14d016d 0xb8c1bd47fb8162 0xf5c06886aa8ffb 0x17340ae47ff869e)) (q (w 0x200634e80fe8b9b 0x7d61ea841503e9 0x10560b8869d0201 0x151234ec3830f0d) (w 0x81412347878ae2 0x2ec39d48038492 0x20161c185f88e77 0x1f9a403c1b70959))))) (q (q (q (q (w 0x3dc188480985b6 0x202e05d872e8623 0x18f2406c123016d 0x7241698449075e) (w 0x4b414f850b05a7 0x1732224c395099e 0x9dc278805f0056 0x4b422485290b9b)) (q (w 0x133c05d850b09ca 0x9dc28d4449872a 0x1b8c0f687df0ae2 0x62c0d5810d014a) (w 0x151c224818d0dfe 0x142c267854f0a7e 0x143a224c3950502 0x4b414f839105a6))) (q (q (w 0x173429642d38b42 0x1684274812d05a6 0x38a169c3910a1e 0x173637f8571823e) (w 0xc242a5855505a6 0xe44224859f0b6a 0xb4e27a84bb0732 0x1f2a184c1990675)) (q (w 0x152a169c80505a6 0xcee2a685470502 0x1af2224c11f016d 0x13fa169c2d30702) (w 0xa0427f47df8722 0x203e0c681aa900b 0xb4e169839f0731 0xe7e1ca838b0aa5)))) (q (q (q (w 0xe0c38f868b016d 0x20461a180b68d17 0x167a409c1ab0332 0x34c06786ab0f26) (w 0x6bc1a185731026 0xaf403880d48ae7 0x7fa333c0c30cce 0x7fe030816501a2)) (q (w 0x6dc03d81ef0c9d 0x143c25a847f0a3e 0x7fc1c885b509d2 0x199c31180a50502) (w 0x6a40cc8195016e 0x7fe16983990ae6 0xe640ff811f01c1 0x139437487ae83ff))) (q (q (w 0x1b8c333c17f072a 0x188c2b980a503fe 0x1ebe25d839905a6 0x204e05980b50251) (w 0x4341ca86e90fb9 0x7fc3d781a9102b 0x188c2b980a50dc6 0x7fe1cc82d30976)) (q (w 0x18422b9c0a50cdd 0x12dc3f5807b0256 0x1b8c1c5859d09d6 0x6bc0d4809f02fe) (w 0xb4c2b981ff0976 0x1b8c2db46118732 0x3c05c80530cdf 0x43425d81a50b52)))))) (q (q (q (q (q (w 0x48c08f8573016e 0x3e1cc82d30c22 0x3f403d812b0bd1 0x167427584b70fd6) (w 0x3c0d586e30716 0x47c09180b70e4a 0x12ec2b98611021a 0x3e0ff839905a6)) (q (w 0x1052169c725016d 0xf2c1d583c70aea 0x17a636384e4882b 0xe7a308c0530f35) (w 0x1672007c1ff001e 0x15c40d481870d16 0x3e00783990b9a 0x3c0ffc39509f5))) (q (q (w 0x15c61ca851a801f 0x11be285810f08dd 0x1e1a007c00f09e9 0xe2c2ce84d5080e) (w 0x48c07982d28b9b 0xf342e684f08d17 0x4341c5859d0e6a 0x1b8c34581a102a2)) (q (w 0x6bc07984bb0ae6 0xe640d5800f1012 0x1a2e1c585108b9b 0x13d400788090b9a) (w 0x3cc31880b68b9b 0x1b1e0d58195035e 0x1ea41e347258732 0x1ba43c980990a9e)))) (q (q (q (w 0xe542cf84e5099e 0x1c9432a86e301a6 0x17340d5817f035e 0x13d41cc86230976) (w 0x1c942e6839e8e4b 0x1e1e3e6853a8e6b 0x17362e687250e6a 0x1c9600783810da5)) (q (w 0x1b8c04f86670351 0xe6425d85cd014a 0x1b8c04f88150e4a 0x173405287250976) (w 0x2da2e6c4f50732 0x1bfc3e54667823a 0x1ea637980b68e6b 0x9b23d7c2810f95))) (q (q (w 0xddc05b814d049a 0xe040c682db06f6 0x62c39a8123023e 0x16741cc800f0b9a) (w 0x4a2126c3990f5e 0x6ac0d480a501b6 0x17341cc800f0eae 0x6343f840db849a)) (q (w 0xe642e6824d001e 0x9f42b5859e86ef 0x133c37c851a8e6b 0x3f41f083ad072a) (w 0x43425d86e30596 0x1cd413b82410352 0x1c9c1bb81a901a6 0x3c2e6824d01b6))))) (q (q (q (q (w 0xdb437c47cd8732 0x9dc3e684c90a2a 0x43406987350482 0x1c9c37183770352) (w 0x12ec2e6824d01b6 0x36e00782cb0732 0x906079814b016d 0x43c235807b08cd)) (q (w 0x1c941cf424d8dd2 0x1e3c3c383990f1e 0x136a1b6c3990e4a 0x1c9435143778f46) (w 0xdb40d581a9014a 0x1cf425d436d8732 0x58402980b909de 0x6a4086877502c6))) (q (q (w 0x36c007836d0eae 0x1bbc2cf436d8732 0x6bc2b5809f0342 0x1840b280cf01a2) (w 0x2c4059800f04fa 0x9f61cc80db06da 0x434067861102c9 0x1c9c371809f035e)) (q (w 0x1ffc16180d48ad7 0x59403980710d3a 0x1e5c04c40718166 0x16f206ac6e3049a) (w 0x264373837703b6 0x3fc1f083ad0822 0x1c405c80c301aa 0x68413b86e303da)))) (q (q (q (w 0x14c2038c0b30162 0x1ec32781b70d3a 0x11d428a84ab0e8e 0x1c428384df0a6a) (w 0x9dc39381af1012 0x12ec13e856b0342 0x2c41cc800f01b6 0x1e6a007c36d0166)) (q (w 0x33c0b280530dc6 0x1c9c0078071821a 0xe6406d84bb06da 0x3c03881a8801f) (w 0x36c1b687270976 0x6343e5400f8732 0x1cc1a7859e80e3 0x48c06980cf02ca))) (q (q (w 0x3c03881ab0352 0x3e1cc80db06da 0xa04038c7df09e9 0x36e05281ae81ab) (w 0x17c03d80210aed 0x135424084b703db 0x27c126c38b09d6 0x13c41cc84bb035e)) (q (w 0x36c0bf800f04f6 0x15da13ec39901aa 0x148c02f80210106 0xb0e26484df08ea) (w 0x5fc27880db04fa 0x3c13d82790976 0xb4c12640db8732 0x12ec06a817f09e2))))))) (q (q (q (q (q (q (w 0x49c079800f04f6 0x49c161839901b6 0x13c41cc84bb01b6 0x5fc007827904f6) (w 0x7fe0ff84f481b7 0xd1c0d440db81b6 0xa0406d82790976 0x93627a800f0732)) (q (w 0x13ac29782ab0901 0x6a408681270716 0x12ec12684f504f2 0x93606d800f0732) (w 0x29408682ab08f5 0x139429481ab0352 0x9e41cc84bb072a 0x13d412680db001e))) (q (q (w 0x9361cf878681b7 0x6ac0d480a50d45 0xe641c8880484fb 0xb4e1c8851e8587) (w 0x9f2161c2c309e9 0xb0c1cc80db031a 0x1c340d540db8f96 0x5fc1ef427d835e)) (q (w 0x81c2a787a70652 0xf1c2ba84310d5a 0x14a43ed84b10d2a 0xa041ca84e5099e) (w 0x13c41cc862304f2 0x11fa161c00f04f6 0x168427484b503da 0x48c0d4817f0722)))) (q (q (q (w 0x36c31187270976 0x3c13d84f10732 0x7b6161859f0586 0x153c02f87d70f81) (w 0x9e41ca84cf0a52 0x1e9c1a7822b0ae2 0x634311827904f6 0x1bfc09180d30b3e)) (q (w 0x36c39384bb03da 0x5d20f6c00f0732 0x1bfc0d484df02fe 0x18e41e385750246) (w 0x188c26482790b66 0x1452161c27b0a2a 0x14d425e827b0f3a 0x11d42d980210586))) (q (q (w 0x9e431181ed0992 0x36c39384bb001e 0x155206dc7cb0732 0x3fc10380b90e9a) (w 0xf2c21883ab048e 0x95c0108099078e 0x12d4296847f00fa 0x12ec140810d0722)) (q (w 0x6a408f80b70ae6 0x9e41cc86230f1e 0xa0416980db001e 0x7b6007827b0732) (w 0x2940f686a30351 0x7b61cc878f0356 0x13a401084150789 0x5fc1c8852d08fe))))) (q (q (q (q (w 0xa0425d86ff0352 0x36c00782790246 0x36e1cc81ed0e4e 0x634095817109c9) (w 0x153c3d3832902fe 0x15d42188247040e 0x1f6c01086b5078e 0x158c294847b0962)) (q (w 0x1c9c13c83950b3e 0x3c1cc862303da 0x36c2b884bb01b6 0x3e27a800f04f6) (w 0x1f1206dc11f0351 0x1e7a007c4f5001e 0x2e43a641ed8142 0xb0e032816284af))) (q (q (w 0x6ba169c7550625 0x1ad2194c1210142 0xd1e25b85110056 0x1aaa1b6c135016d) (w 0xbb40ef439f8b52 0x10560cd869287bf 0x1aba2b1c7070f25 0x84316456b836e)) (q (w 0xc2605a83088ae3 0xd542d9c2e90ad9 0x1846178820a8b9b 0x2da311c35b0ce5) (w 0x65c0f646938326 0x47c18881a883db 0x20c297431186fe 0x1d2c352469589d6)))) (q (q (q (w 0x1a8e05987e88d3b 0x2da352c6d10fed 0x2cc3c446ad8b26 0x36e0cc80da8ddf) (w 0x6a237cc333044d 0x1c1e0b085ff019e 0x1c8a338c3550ce1 0x1bfc0b18165019e)) (q (w 0x30c15f82b48e1b 0x1c9e07a81288e4b 0x1cd6250807d09b9 0xcf440981510351) (w 0x1d3609f85fe8e97 0x1dd631386210951 0x168a3c3c11f0e1d 0xba410545a3832e))) (q (q (w 0x1e5e13a84ee8417 0xc22092c2ed0249 0xb041da43098502 0x1bbe14086ee876b) (w 0x2032169c2ed05a5 0x195c0d581af030e 0x61c33580b68caf 0x1e7614f84f68cd7)) (q (w 0x6543cfc8130351 0x1e9e2c9870c8f47 0x180a3e0c6e30d5d 0x1fc25b47c586ae) (w 0x19ae079866a8f9b 0x52c0a883b50695 0x1f5e0db8524876b 0x12523efc1f103b5)))))) (q (q (q (q (q (w 0x191a3f4c5190466 0x1ec305464780fa 0x125c374860a8fd7 0x8c35747f18a36) (w 0x120424e85110e7e 0x127411987f78a42 0x4640d747ff8a42 0x1baa404c4bb100b)) (q (w 0xbd41c24815823e 0x206617a86a6902f 0x19b239cc1330e71 0x1db439c466d80fa) (w 0x206e05584808e73 0x1eda40ec0d90975 0x4440d447b78166 0x1ec0b9481f832e))) (q (q (w 0x405f4821830a 0x3341d8813107b2 0x5d408080eb028a 0x792000c0fd0c7a) (w 0x116c2ff40bf805e 0x3ae1b98324819b 0x1dea098c58b035d 0x187c27741458c8e)) (q (w 0x6b4185837a8763 0xc2e134819b0536 0x14321e2c3ad0789 0x81c3d843d9836e) (w 0x87c1ec854088b7 0x77c27743d98d36 0x44e08980e48b17 0xc2a323c3550ad9)))) (q (q (q (w 0x2742df430b8146 0x16fe25284d90dce 0x154e1c783870aa5 0x13ca373c7cd0a5d) (w 0x14c27c84ef0bc6 0xe1c1c485508f63 0x208e04182468f9b 0x208a412c0230901)) (q (w 0x135a411c6210846 0xd6c1af82290f62 0xe123d8c2550702 0x108c381482785de) (w 0x17b62f681ae9053 0x142a2a9c5530ab1 0x14a2415c50f071e 0x143a416c52d071e))) (q (q (w 0x14fa417c5070722 0x11fa418c543071e 0x5ca419c38f03e2 0xf1c27685750302) (w 0xa4402986270356 0xdcc13982250452 0x4ac137826d0946 0x17f20c0c4f30106)) (q (w 0x190c135883584e6 0x10ac1d7817684d7 0xe0c16b84f90e06 0xdbc19982690c82) (w 0x4ac041818104d6 0x13bc35e832d064a 0x1ec412a816f09e6 0x53e03e814e82df))))) (q (q (q (q (w 0x136427184a108d6 0x153403a834682ef 0x154a03ac511096e 0x196c25241818f9a) (w 0x72432d84ae868f 0x11a21b7c245068e 0x262252c4770176 0x1a2c28344d99052)) (q (w 0x10160c6840489c7 0x154e26786e108d1 0x199a224c1230891 0xe4c27646418242) (w 0xa440d5464389fe 0x9b40c5823e8ccf 0x13d20c5c2250cce 0x190c0c582730722))) (q (q (w 0xc941b9833309fe 0x1ec40b784d704d6 0x62e02d858082df 0x8fe054823b0d1d) (w 0x10fa135c6d50695 0x107c10f46378c6e 0x9c42fa443d887a 0x2dc0c481388beb)) (q (w 0xc4a09cc1a90296 0x6bc0d4829501ee 0xcaa0c4c37f023e 0xd2c160818906da) (w 0xe0432c829a8313 0x1e9438c85948cb3 0x12fa333c37f0232 0x740f0468b8d9e)))) (q (q (q (w 0xf2c1d580fd03c3 0x4e4086868b0eea 0x28c3c886670976 0xb0432c82950156) (w 0x8dc0c4832b0696 0xd741bf83810476 0x4e6203832506be 0x626280838d09d9)) (q (w 0x62209cc6d70272 0x622195c5c5101a 0xdfc1ad832b0622 0x4e41a483350dae) (w 0x4e41a4860e8657 0x2ec1f1821e871b 0xa241c243e380ba 0xa540d745c585ca))) (q (q (w 0x1f02183c3070c1f 0x6dc183829b0156 0x122427b818909de 0xbb41c1822b09e2) (w 0x171417784bb0537 0x1b5c11d8237071a 0xc1e19581390692 0xa240d388270c91)) (q (w 0xcb42248315052a 0xcac18382e90312 0x1b5c09c83350692 0xc9416e87f48273) (w 0x19fc174835b05ae 0xc1e3fa8324834f 0x47c18980f70351 0x47c14681ae8657))))))))) (q (q (q (q (q (q (q (q (w 0xcd405b832b070a 0x11b21c6c67f064a 0x79c04181b70c9e 0x135c27b84f10156) (w 0x89414c829709e6 0xe041ae835f0f1a 0x4e42f284ef071a 0x128c02d866c871b)) (q (w 0x79c38d84f10912 0x89427980a90146 0xa5c25d84f909de 0xdfc177824f0532) (w 0x17940d3838d0706 0x1b5c0c441398272 0x88209cc4fd0272 0x61427041a78afe))) (q (q (w 0x28c1374185895a 0x168c137424f8dae 0x1a0c33f80b7049e 0x13f409c86d70312) (w 0xd741388384849f 0x21a127c4fd049e 0x99412980b70da2 0x168a129c6830cfe)) (q (w 0x94c183826f0146 0x19fc127838306fe 0x13f409c86d70312 0xc9419a827c849f) (w 0x13f436b81890ade 0x94e09c824f0522 0x1a4c0d587410af1 0xd240d781ab023e)))) (q (q (q (w 0xd6c1af856f05ca 0x1b5c0c4825306fe 0x93c147829109fa 0xc14135424f8272) (w 0xc6414881af0356 0x157c3e84253849e 0x13dc0db829f0552 0x13c427784f90912)) (q (w 0x94c1a782b9044a 0x8fc17582e905da 0x93c18c82710502 0x160a129c2ef0976) (w 0x94c3b542658d4a 0x16da129c271070a 0x166404d426b8a12 0x9f62df851084df))) (q (q (w 0x11b40db802507c5 0x122427784f70982 0x13bc31b82ae851f 0x17414f812d0176) (w 0x13e427b84c10c3e 0x894278848909ae 0x10f415742a984e2 0x130402e829f036e)) (q (w 0x122427c84ef09ee 0xb960db85aa855f 0x8dc2fa82af09e1 0xd9439682a90456) (w 0x94c1b08281047e 0xaa625d824f0632 0x6142de85f109c1 0x5c41b582ce830b))))) (q (q (q (q (w 0x3f41ed85750882 0x136c2b58486855f 0xabe14f82ae859f 0xabc28c856b0929) (w 0x16c13e42af859e 0x61415785030916 0x49c05186e30fee 0x4ac0d481ab021a)) (q (w 0x8ac3c685ff04ca 0xa0411f86ef06ca 0x93c18c825306c2 0x1d320c2c2a90976) (w 0xaec1a685ff029a 0x8dc2fa8184847f 0x1bbc1b282a9047e 0x616127831904a6))) (q (q (w 0x12b2065c0cb0ea1 0xd3211fc4e10c32 0xc6414081a90cf6 0x9960c28119049e) (w 0x99408c860f0e6d 0x94c1b0836506fe 0xa341c24185830a 0x35c0d6831306ce)) (q (w 0x3be14080ef01e2 0x3bc07287570b29 0x124a077c2810e3e 0xa2c1a640f1847e) (w 0x6b42f980ca835b 0x2ac2eb81a102a2 0xa042ca81af0146 0x61407780dd0d32)))) (q (q (q (w 0x3bc06c824f0632 0x32e0c2824f0632 0x14442828207068d 0x1cec26340ef8a06) (w 0x146211fc5250a26 0xdbc10384a708aa 0x614279407580ea 0x25c310879484cb)) (q (w 0x6dc32d84ac84fb 0x81c10c80ef0e7e 0x10c420d82210c3e 0x1cb413e83c70792) (w 0x93c0c28281040e 0xebc1fc40ef8146 0x58c32d812b0856 0x1e6402d8483093a))) (q (q (w 0x81c07780530f22 0x2a4051821904ca 0x892077c281049e 0x99607784f104e6) (w 0x3bc132823709e1 0x1bbc39182c281df 0x1d411f42658da2 0xf1c1e484310876)) (q (w 0x77c14740758136 0xa4411584f10536 0xa0405582950516 0x1cb40d4810d0976) (w 0x2a4077883504ca 0x9aa11fc24f0632 0x9541b186e300ea 0x12ec14b838503be)))))) (q (q (q (q (q (w 0xae4182830d0faa 0x28c396823f069e 0x1e440c282810156 0xc6441a80a904ca) (w 0x3bc0d4810d049e 0x13142e4851680eb 0x106c34d85ca847f 0x8fc04d85b70792)) (q (w 0x8ac14a830503c2 0x101c0d6834d0696 0x43403a80b7029a 0x1e440c280ab0352) (w 0x12ec41a80a904ca 0xc6437780ef0da2 0xc6437786f7049e 0x1d607786d1049e))) (q (q (w 0x32a0c2c0bb0f75 0x99403a811905de 0x93c18c80ef106a 0x9bc0ed40758152) (w 0x14342a0876f0046 0x32e23e851d0a9e 0x262077c0230135 0x843cd41ad80f6)) (q (w 0x8fe17086b283c3 0x762132c00f0d7d 0x69c04a426b8802 0xea435b815c84df) (w 0xb041a5428f8706 0x4b403d87be8537 0xe6413487ee8553 0x13b41cb84fa855f)))) (q (q (q (w 0x1144159879c8577 0x13bc27c82070392 0xb0409c84f109e6 0x9d413882730706) (w 0xb641c982db09fe 0xe041bc832f06f6 0x13b41cb82af09f6 0x2da09cc39904d2)) (q (w 0xe4c15d84ff0536 0x9c4279429b89da 0xc3c144834e855f 0x2dc144c3830582) (w 0xa6c27f8371033e 0xe4c09c819f0576 0x13fa09cc39909da 0x4e40ce83790672))) (q (q (w 0xe4c1cc838104d2 0x185c326413989da 0xe4c27f419d80fa 0x92c1688426833f) (w 0x92a14dc1c9040e 0xa6c27c42b38846 0xb6c2788797055e 0x67c127827305b2)) (q (w 0x2da160c39909da 0x2da161c3810baa 0xb0c14182cf8d3e 0x135c0ce846c8587) (w 0x6440fe84f309de 0xe0c14482c3047e 0x13b40cf827504e2 0xaba0cec17f0732))))) (q (q (q (q (w 0xe640ce82c100fa 0x13e20cec1390946 0x13bc3f384f70812 0xc3c15c84f109e6) (w 0xdec12a82850c96 0x9d413882730706 0x1f414d423f8702 0xb6c16c84a309f2)) (q (w 0x67e0cf824f047e 0x13ca11fc27309e1 0x67411f8797033e 0x4e4276839904e2) (w 0x624276839709f6 0x67607f84ba8273 0x67e011859b01dd 0x8fe15d81f70731))) (q (q (w 0x4e411f83df0575 0x1f4159842e847f 0xa263e28398850b 0x85c228429b8272) (w 0x110c2e182430292 0x4b42274149859a 0x8fc27742178176 0xc6412786428487)) (q (w 0x1074222874e855f 0x13cc27b821b053e 0x90c27c84f10e5a 0x190c11b84fd0456) (w 0x4e4301821b8732 0x6242d983990312 0xd541ab821a8487 0xe6415781890486)))) (q (q (q (w 0x7140ec421b8576 0x6cc20d840f043a 0x67c1e483cb0372 0x1172121c0230136) (w 0xabe10383ff053e 0x13c2159c05b033d 0x98c3b542c1844a 0x6ec009839c8587)) (q (w 0xa5c0f381d703b2 0x10c0a4825508a6 0x10a4190824b048a 0x110c22385c30822) (w 0x7241a0829f059a 0x13e41aa87668027 0x7642cc864c8087 0x29c22b84888293))) (q (q (w 0x10ac1e7846d0946 0x93c10381c9048a 0x9a412a82bb0c86 0x29e01184f30312) (w 0x106c12580930441 0xffc205840d0862 0x11da049c1c9036e 0x11cc10380930d32)) (q (w 0x1c6c25d82ef0046 0x29c14b81e703fa 0x190c127821b0272 0xd5416b40938576) (w 0x8c053c4790fb2 0x7f438d84bb05de 0x29a0ddc2fd052e 0x1eac27c40a785fa))))))) (q (q (q (q (q (q (w 0x12ec17780a70236 0x6ec149802b0046 0x86c0c481390126 0x8c23640938576) (w 0x24c14e81fd014f 0xe6415d821b0272 0xa2410d81390582 0xaca049c1890272)) (q (w 0xb8433e411b836e 0x75e14d81888377 0x190c15d821b0cfd 0x9a43f084a2848b) (w 0x136404181768513 0xdec0dd81fd0322 0x8fc09c8289052e 0xb841cc80930436))) (q (q (w 0x5de16582bb0312 0xcbc16082af09ed 0xdec1ba81e70cba 0x4e40bb8255052e) (w 0x190c1cc824f0436 0x5de15d818905c2 0x104c1e7856709ad 0x4e414b81e703b2)) (q (w 0x7241cc80930436 0x5de0c4817706b2 0x6240bb82550511 0xb8402183990126) (w 0x10a0bbc2bb0312 0x81c00941bb8fca 0xb6439682c109ee 0xe6412781bb06d2)))) (q (q (q (w 0x62410d82bb0c86 0x20c26b40138272 0x2dc0db87010896 0x7f639682c109ee) (w 0x103c14b81e703b1 0x26426c83cb04aa 0x4c0fe41e78392 0x4e40bb81bb0392)) (q (w 0x914049821b0312 0x75c27982bb0c86 0x1372009c23f09de 0x1bf2049c77504fa) (w 0x2ac0d741398156 0x8cc02d821c82ef 0xe0c2c6810a8313 0x6ee322834e8217))) (q (q (w 0x16ea0c8c1910661 0x28c35840318062 0x120c02d80ee83af 0x3be05580a908ce) (w 0x7ee0fd82ed0625 0xc520fec35f0d0d 0x8f210dc2bd05d6 0x2a4007423f801e)) (q (w 0x9f63b980b6848b 0xa2605a83390df5 0x92a14bc2e901c5 0x1334103829b8392) (w 0xa7626884c70986 0x1b940ac83450d91 0x106c21583ed00be 0xabe10384250b86))))) (q (q (q (q (w 0x522021c2db0085 0xefc03641498046 0x834020803f012e 0x83613986c28083) (w 0x7141d181c30549 0x70e10481c90396 0xe820e5c6010025 0x2f41564209802e)) (q (w 0x12c108808e817b 0x83c01a806a8423 0x6ba025c04b0422 0x562107c1ab0cd6) (w 0x8cc02e821f0afa 0x208403d809c854b 0x153c1278554813b 0xf92159c389070e))) (q (q (w 0x1f7215dc7ab01a6 0x842db42cd8042 0x17c0d3831a85a3 0x8dc3d08064834f) (w 0x34c37f868085b3 0xd3c09b86ef0c76 0xba182c1330d5a 0x932017c6ff0eee)) (q (w 0x4cc017833d05b2 0x4dc18287c30dde 0xbc0bc8772805f 0x8fa017c0130f86) (w 0x4a11fc2230efe 0xb6613980650b4e 0xe54182c28109f5 0x1e0c16c84f50026)))) (q (q (q (w 0x4a11fc23f069a 0x57c099823f0216 0x17f4032402f805e 0xc14280410b8b4e) (w 0x42c27a838b072a 0x4a017c02f0026 0x34c0dd410b8352 0x14fa0ddc18d0dfe)) (q (w 0x14c211fc5450712 0x1e1431f42d98b62 0x4dc05b878902ca 0x167a182c02f0266) (w 0x2dc3b2870d005e 0xc1e2c98133031a 0x164c18383050b3a 0x1d6c39682e6860b))) (q (q (w 0x1dc41c180b70192 0x3443ac834e85cf 0x1dc4007816305ce 0xc1618281610b26) (w 0x7fa183c39509e9 0xc1603883050502 0xe0c1c082d701c9 0x2dc19287b685af)) (q (w 0xe040cc8371032a 0xc86088870e861f 0x1452198c05b0135 0x52c390433584f6) (w 0x167a19ec16502c6 0x46412643458232 0x88c03987ce868f 0xd141a3869f0672)))))) (q (q (q (q (q (w 0xe2c2a24347867a 0x1cc42ce434989ea 0x1cc11e435d868e 0x54419e835d069a) (w 0x16721aec3470352 0x5441ae8223069a 0xcf41a387310352 0x16b411383448447)) (q (w 0x6bc0d585a902a2 0x88e07c82231012 0xcf61118321016d 0x4c619082230261) (w 0xc3c0d083290061 0xe0c05b877305ae 0x88c190830504f6 0x59404f80648063))) (q (q (w 0x30416b830f0342 0x4c4018833d0ee6 0xc618283210446 0x37e018830501bd) (w 0x4c6067868d0d55 0x1884283805b0669 0x65c2c841a18f6a 0x3c0588655015a)) (q (w 0x27429d42238062 0x7b40d484ab0332 0xac02d8223023a 0x9e413b85070a2a) (w 0xc400784910976 0x68204ec30509be 0x20c0b983f5075a 0x3c04e85230922)))) (q (q (q (w 0xc1401884bb09be 0x37c0bf8590813b 0x11d425e82d08343 0x7b408e870e83db) (w 0x2e401885350976 0x4ac0b1805302c2 0x1e1c06f81a1013a 0x36c280409d81be)) (q (w 0x36e06f809d0716 0x3fc29483c507c1 0x1aac01082670172 0x1bc41bd847b015a) (w 0x6a408680f5023a 0x36c12684e50332 0x72c1ca800f0702 0xc1401884bb013a))) (q (q (w 0x6a204ec07101be 0xa0427140df824e 0x9dc13641a1905e 0x1e8c1bc84150f9e) (w 0x167c12681950672 0x274018800f0702 0x45c0d7400f81b6 0x13ea04ec0ab0063)) (q (w 0x63410741ed8e5a 0x1ce40b1420f8356 0x189c272422382ca 0x12f42db42678962) (w 0xec0d5426d8a6a 0x3cc1b6403b8352 0x18c40d581af073e 0xccc36c427782c2))))) (q (q (q (q (w 0x78423a427986a6 0x129c010833084f7 0x18ca168c4670906 0x2ac36342d78146) (w 0x6bc0678654861f 0x7e60fc86508643 0x6ac0d786310481 0x141c18785108483)) (q (w 0xca628583950712 0x6bc06682f703f1 0x1d8204ec09d0156 0x3820fcc339032a) (w 0x6a40cc80b70182 0x1b1c05281f90c82 0x27412686cd082a 0x13fa04ec1610652))) (q (q (w 0x7e627d80e1871e 0x90405581e30a0d 0x142a194c1f9013a 0xdfc194839503c6) (w 0xf416286710512 0x52c33b87310076 0x27412080ab049a 0x4740d4403b83f2)) (q (w 0xec05b403d8332 0x904055824d007a 0x153a01dc1f9013a 0x89c37c832f0dbe) (w 0x14c0b285eb0ad2 0x1fc404c8627003a 0xfd41f883ad0b86 0x1ba436681730a8e)))) (q (q (q (w 0x55428584e50962 0x93405080a50256 0x5fc04e82410156 0x7e401d81210352) (w 0x14dc16c831c8653 0x17ac11386f9065e 0x7428a805302ca 0x170c04c860b0c4e)) (q (w 0x5cc1fa83f1075a 0x12ac24886cd00f6 0xca41ca850709be 0xec09081a902fe) (w 0x29405580a1049a 0x7e404e812b0482 0x30c37c813e8077 0x276059816502c6))) (q (q (w 0x2b209fc46f0cdd 0xd3c0cd80730f02 0x33c06883210352 0x27604e803b0182) (w 0x2740b9c6d70d55 0xe24280409d8166 0x27416cc4fb0483 0x158c3a6409d83f2)) (q (w 0x13bc3d180bf05ee 0xee0fc809d0076 0x2da05fc2fb0c25 0x1c5427780bf0f66) (w 0xee0fc809d0076 0x140204ec07b0599 0xee27d83890076 0x16a40d4830d0b15)))))))) (q (q (q (q (q (q (q (w 0x1b6c191834b05da 0xb4a05fc03b02c2 0x6a4039819701ee 0x2fc05b811f0396) (w 0x5840b28323069a 0x6aa05fc03b0db6 0x7dc2c540f78b52 0x2fc0fbc59d032f)) (q (w 0x1b0205fc03b05da 0x57c09a814d080e 0x4d40f680cc826b 0x101c2ff413585fa) (w 0x4d40d4814b02a2 0x2dc3488310826b 0xb4209ac1350db6 0x3fc1f083ad035a))) (q (q (w 0x2fc09a81f682bf 0x155a05fc03b05da 0x1aa438f41358566 0x15bc051859d0dde) (w 0xbb405f85d70246 0x65c01d80d50076 0x2fe277803b05da 0x2b20f6c7150e65)) (q (w 0xd340398755005a 0x1e940a8819302c6 0x4640d7859505de 0x16540f687110b3a) (w 0x15b42ce402d8232 0x39440c86ef02f6 0xb405980b10182 0x13bc0cb859505de)))) (q (q (q (w 0xb601d80bf05de 0x36c1a182870bb9 0x1ac4050879e8077 0x1e5c00740738326) (w 0x332016c02d017f 0x4cc182875b0c22 0xbc3e440cd8e62 0x13ec070876d0446)) (q (w 0x2ac3a540db805a 0x16c28140e1841e 0xa540ef813f0916 0x12ec05c80e1069a) (w 0x1ca410780ab0b4e 0x1e5c0fc85fd01b6 0x592070c02d03fe 0x1a72072c161005e))) (q (q (w 0xbc3d3863f0562 0xb40fc80e501c2 0x4fc36580e2805f 0xbc2c9816300a6) (w 0x2ac06d84bb0f2e 0x39405c81ff041e 0x1622017c02d03f2 0x4dc2c981630f02)) (q (w 0x7fc0fc80e5005e 0x1834016402f805a 0x3862ca875a81b7 0x2dc17381870416) (w 0x39436880db0dde 0x36e017802d0502 0x6342ca85f70ba5 0xb40d0859d05da))))) (q (q (q (q (w 0x63a099c0db005e 0x1d9405b87230112 0x4fe368818d0ebe 0x5ee06d838709fd) (w 0x8cc31686070a5d 0x120424e85210042 0x5ec2ac851108c2 0x1da405480ab05fa)) (q (w 0x36c016802f05d2 0x4cc051813f026a 0x4ce01784bb005a 0x38a09fc17b0a01) (w 0xbc01686d10266 0x46437f813e8267 0x4ce017802d0266 0x14bc29080210ac9))) (q (q (w 0x4fe2ac8481093a 0xbc01681330cad 0xc9c19f87068267 0x4dc05f844d104e) (w 0xbc06d813306be 0x3c009402d805a 0xbe1ac85e6801f 0x4a03ac0750025)) (q (w 0x83c13b40bf84a6 0x4ce1ac840481b7 0x4a09bc1690549 0x16c0a2417b8f52) (w 0x63e0e981c2828b 0x69a000c0830001 0xa620cbc1b70046 0x3542ce41a18146)))) (q (q (q (w 0xe1c3ff41a78b3e 0x77e1c385008387 0x7b627f81a704c6 0x70e05480ab0385) (w 0x13ea0fbc1df09fd 0xe3c23d42239066 0x1eb40fb425388fe 0x7b60d3827103da)) (q (w 0x9cc05180ef094d 0x70c27f40ef8d6a 0x69c139802d03a2 0x1ef42d4427785f2) (w 0x86c05b81a90296 0xac0d3828d0302 0x86e01682770976 0x11fc28f805b03c1))) (q (q (w 0x2ac05483870936 0x9dc25d81a704e6 0x4d412b873c8533 0x1274290813f00b6) (w 0x43409180b70532 0x2ac05481ed005a 0x12ec0c081a704e6 0x2f40c7413f84ee)) (q (w 0x9bc225843b040e 0x1f408d81b70792 0x147c296805b0fa2 0x126c25a847f0a86) (w 0xc5410d82b90386 0x2a40f681d1027e 0xe0c0c080ab0146 0xac0d3828d04e6)))))) (q (q (q (q (q (w 0xcac01682770976 0x6040d38383051a 0x9740a7854a817b 0x156425a847f0a5a) (w 0xb40a7c1df027f 0x69c05580a303da 0x12dc0a28520831f 0x208a0a2c559093a)) (q (w 0x974274805b040e 0x5141c3849b0a3e 0x14b41c3852e828b 0x77e015881c8387) (w 0xa540ef82250289 0x1bb409a82a10c22 0x63c17486a705ba 0x28c054802d023e))) (q (q (w 0x70c05e8181034e 0x9641fe414583da 0xb542dc418f84b6 0x2e402987bb0976) (w 0x6a40a585a902c6 0x69c05185d7016e 0x60405e8673028a 0x7b434a87dc8297)) (q (w 0x60408c84bb021a 0xeac400882082c7 0x1ad41e383cb0aea 0x58c1c384b509d2) (w 0x70c08681190976 0x69c051818103da 0x113441380c882c7 0x6a40a585a906ce)))) (q (q (q (w 0x7b42eb80b702c6 0x2f40c081a70146 0x53a064c319028a 0x28c01680c90416) (w 0x2f40c081a70156 0x60c27540c983da 0xd4057808d0c1a 0x1040b6806b02d6)) (q (w 0x105c20c8055007e 0x7ac12581b1031e 0x8ac1d984310776 0xf240a4825b04b2) (w 0x72426c81e7078e 0x12042a6807d0d6a 0x4fc1c3849d096e 0xb406481350c46))) (q (q (w 0x69c05580a30152 0x7b40e180bd0302 0xe1c23f40358432 0x10c43e340418902) (w 0xba435383c7026a 0x12d428f813f0d6a 0x2f40c080a3070e 0x8c01a81ed0386)) (q (w 0xb40d380ab0082 0xfec00b801480d7 0x7ac0e981b9002b 0xf1c12186af03d2) (w 0x1ad4119805b0ca6 0x127425b852100fa 0x8c01a806b0ab2 0x7b401681c30082))))) (q (q (q (q (w 0x69c05580a30152 0x15d400084e0802f 0x61e583ab078e 0x72424a87e90315) (w 0x136a01ac1dd036e 0x401a806b8c7a 0xcb430684bb0256 0x1b0c1a982ef05d6)) (q (w 0x15d403e802d02aa 0x1ad41e5840f078e 0x96c0f580148003 0x13641198149000e) (w 0x152428e84990392 0x1f4016800108fa 0x103c1e4841b078e 0x1252000c6b50796))) (q (q (w 0x92c0e485190ca6 0x1ad41e384310002 0x201a000c02d00fa 0x8cc36186af05d6) (w 0xb425384830966 0x1abc17587d6802b 0x123c29582330d86 0xb400a80010a26)) (q (w 0xff421b82a28003 0x560a481e90096 0x6412f803f011d 0x163c201842d073a) (w 0x80c1e8403587aa 0x240b580350422 0x5b400a81cd038e 0x7f2004c23300b6)))) (q (q (q (w 0x1e430e84dd031a 0xecc22083bb0012 0x6dc0dc83c70792 0x194c357809b0366) (w 0x149c295823300b6 0x144c24784a908e6 0x2a40f6827f005a 0xda40d380ab0146)) (q (w 0x540fa4009802e 0x724312866d04b6 0xf1c22084310766 0x5603e83c90776) (w 0x7a401ac20907f5 0x5423c81c50486 0x8040d981b70372 0x8cc02d81890d5e))) (q (q (w 0x106c1e5838f005a 0xd200ac07d0792 0x92c12d81eb0372 0x72431281490896) (w 0xf2c00a849508ca 0xb403e83c70862 0x114306806a802b 0x96c12c81eb082e)) (q (w 0x72431281490496 0x54238851d0a32 0x10c42ba827f00fa 0x400480ef078e) (w 0x2a405180ab002e 0x5601681a703da 0x204216826109b1 0x6cc0f483fb07aa))))))) (q (q (q (q (q (q (w 0x8043578243000e 0x194c119805b0392 0x129c2338483095e 0xf2c20d840f002a) (w 0xb400080ef0792 0x28c05481ed04fe 0x5c1b481a70156 0x61c784fb0012)) (q (w 0x125c119805b0485 0x16cc003c38f04a6 0x69c05580a9005a 0x88a004c01706aa) (w 0x69c055802d0b66 0x2400ac01706aa 0xdec15d87428013 0x1cac143828d0076))) (q (q (w 0xd61aa851b05b6 0xa3401d84490f55 0x14a429582e90d86 0x7b400080350012) (w 0x61c78017034e 0x135a01ac1ed09e5 0x3440b0812b074e 0x5fc0d282c7062e)) (q (w 0x7b40b7845906f6 0x7441bf80170146 0x13f40d38001005a 0x46415584ba8077) (w 0xc4c23e84e7021a 0x2ac01d820d0e52 0xd40d38273002e 0x83427e40358002)))) (q (q (q (w 0x2dc1b887648077 0xc0c39884fd064a 0xd4170803b06fe 0x1d4c00081a7002e) (w 0x13ec00081a704e6 0x4cc2724001871e 0x124023812b025e 0x200c12c861500aa)) (q (w 0x20c400f81b5040a 0x9cc3388431081e 0x193c28d83c70796 0x12c4004864d086a) (w 0x20b412987db092e 0x28c05481ed005a 0xe3c00b81a70156 0xd542d980150002))) (q (q (w 0x63435d4009802e 0x5c0048765002b 0x2dc0ca80e0803f 0xc6400b8309003e) (w 0x39a000c0090002 0x5c00083590012 0x7c17c8112803f 0x5c00083590012)) (q (w 0x29c27f838f09f6 0x60d380ab005a 0x401880a70059 0x5e01584ba8013) (w 0x1baa004c02d0012 0xe1c275401f823a 0x9ac124403189d2 0xee0008814806b))))) (q (q (q (q (w 0x1fc37383870969 0x43401885f10386 0x6ac0bf8009035e 0x20240f6856f02f6) (w 0x15bc40880010076 0x2da004c0010076 0x15bc0d3800903ae 0x1492000c03b0002)) (q (w 0x144c23985290fbe 0x12d41c784b08013 0xee08787dc8063 0x13a2000c00103f1) (w 0x39201fc4e5071e 0x1a3407f874d0172 0x1c540d484bb021a 0x2c405a80010332))) (q (q (w 0x1b5c40d853a808f 0xab405c80e50d56 0x10fc0ed87df05fe 0xe241ca87e30826) (w 0x72c05a802d036e 0x7c408d40498002 0x169c055849d0902 0xe54000802d0a76)) (q (w 0x98c3a3404b8712 0x1d340ed800908b2 0x1c9c1f0868d0822 0x66438a80470352) (w 0x72c024804b007a 0xb40e880b50162 0xa9c10c83950002 0x2ac3a4802c8013)))) (q (q (q (w 0x126032870c808f 0xb4244811b08d9 0x2cc098800080cb 0x2ac023806480d7) (w 0x4a2023c0010b4e 0x1bfc39480cf0212 0x13d2032c00101ca 0x2da023c395008e)) (q (w 0x83c0d7834300d6 0x11e1538001008e 0x15e40a8822701ed 0x11c025820f0356) (w 0x22c00082a70012 0x90c12885248013 0x21c1158291057e 0x2dc1a983d70f26))) (q (q (w 0x12e000802d0d56 0x3fc03fc0c10975 0xeac11780b9016e 0x20610c809b0796) (w 0x415f87930d45 0x12c087807e810f 0x124c0f8805b0102 0x2b4016808708ee)) (q (w 0x21a024c2190092 0x169c007853100ca 0x2dc1ca80010092 0x14c437f80868093) (w 0x2dc02480ab0242 0x29411e4049872a 0x3143a2404b8156 0x1a7c3d9804b0f46)))))) (q (q (w 0x402480b30672 0x21c03540498432 0x1ae1a180b70097 0x124107807f835e) (w 0x2404580010482 0x240cc85908013 0x13c2004c3890a02 0x401980ad106a)) (q (w 0x9cc2c980648103 0x13d405584f10902 0x1961c483950102 0x3c28a80610d7d) (w 0xe5403280010b4e 0x18641a8000801f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16644579511),(1,147885521977350),(3,5030631838868965600305595418280015),(4,72542670444311062423773198),(7,594269556427685468629596250198),(9,192),(10,1139539361538744489),(11,11677589519),(15,106114483224721),(22,12953509966),(23,1139544860908855483),(24,136355549249564),(26,27808651518889292021841934),(29,508932598161088526),(30,139101174341777),(31,136355549495354),(32,138555109277712),(33,139104396075114),(35,626470202548846762598719086679),(36,344405636078821464050023855579650528567310),(37,76473413397077670831202473),(48,123709488111799),(49,999917878961946776),(53,626470202548860279449210683552),(56,2031840),(57,1080970025589129373),(58,136905372737697),(63,76473413397077670831161504),(73,1288149352678916118),(78,265738769448280081),(83,9664323599),(95,1126036812215361755),(98,9187577558970112794791),(99,1071983717122425000),(101,599235523049767088287671795734),(102,76472823101267861881397422),(106,139104395985089),(109,9187347844051894534289),(111,132504104698001),(114,136901748514982),(117,1139548160987472061),(120,69520097519281709098131516),(129,100617260769455),(133,1540272),(146,1121528812259319953),(155,36574249186331140179812377),(156,9335065917328614359185),(171,1139548710609158337),(172,11437499272096421175318),(175,4340821938418208582758386740019214),(183,1094496220117393614),(185,9335173999871112151206),(187,123708011577489),(192,16913465584),(194,463901001343221774),(200,1139533316036714669),(203,3800421137437027655697),(206,1360182748199043086),(207,360331405596737553),(208,8302034753247350628509),(214,157234122432526),(221,76473745582606527315271849),(223,15053002578592818323462),(226,27506272503543844001349638),(229,1417376),(235,123708011618461),(240,26391433363473),(249,1121524415823511724),(251,2064632),(252,2031856),(253,1085497266461343889),(255,1966304),(263,1121502422638190752),(265,61816607172050968150277726847409487922),(267,287236849531992808752303964207),(273,1117024658647556175),(278,1117015867252736089),(282,106114617516192),(287,138554573111398),(290,1004408831453962393),(294,16913400032),(295,136905372737650),(297,136355549151248),(306,9187487473233065877654),(307,10552618576337483726870),(310,4868332954607587000011497868017678),(316,76473745663680669208248497),(317,8264789916148000219158),(318,869298094256545964),(320,139104932995265),(322,3357699279667662872605),(324,76473782584190414391574709),(327,15533198964176602939414),(331,132507191591084),(333,12765628834200420999194),(334,7018312956572696246452328841265178),(340,4243142982560129671197),(343,104878779481598909382877239),(352,14899937366),(353,139104999973083),(359,1139547609419317416),(363,139103321989277),(364,2064624),(370,3800425643785433825294),(387,1835121),(388,9335178534260957520045),(389,76473782516628172838543517),(391,139103321989265),(397,157236001693710),(399,35063091929836597465554958),(413,8633945489401927565418),(417,139101174407328),(420,138553901973606),(443,963872585308356635),(446,1288149350664855566),(461,14610379818709973467200),(466,224853617901608),(468,3449143),(469,3481903),(470,3514655),(472,16175079502),(474,75264524470952838343073969),(475,3481873),(476,3514641),(477,3449113),(480,3187015),(481,3252579),(486,136905573982361),(487,3547423),(489,3252597),(492,846824135369716858559388114966),(500,1396163716999208998),(503,2213875028714106175502),(507,1126030764498436270),(509,27506272503542194532073478),(515,136905574195431),(520,3514703),(522,139101174210705),(525,3449175),(527,3514711),(529,2842911),(536,3416411),(537,12953452605),(540,2941243),(544,3416427),(549,355825057190330382),(555,1288079527045734425),(556,1139540462862344379),(557,111829881547431942942285874),(559,1139547611365474472),(561,12953321521),(594,8486322008206566809616),(604,819750799357165583),(625,138553499172942),(681,72542264440282362507870234),(685,1121520015226699929),(686,2941231),(688,1360143716006101039),(694,1139548160853393643),(695,132504104542368),(696,34759975017706603029930001),(697,132504104411281),(698,3416379),(699,270248414980259854),(700,9298028310144358809756),(701,9335178522163108225184),(702,2810167),(704,396364600662245398),(706,10588949044705714552854),(707,2810191),(712,12953551021),(714,132504104698031),(715,18136064257745605194104854),(718,16913465568),(719,16644964576),(720,136354475720758),(722,136904768757975),(723,136904298733721),(727,8929260079443331440723),(730,136354878718054),(731,216198623187353614),(736,9150670558927857172688),(739,106115489964192),(742,16980517099),(743,869296994879168672),(744,3416435),(748,3800277004654618001422),(749,1139548159443116093),(751,9335178537559559864540),(752,11585073225236054728730),(753,3948017612972643278870),(756,8855274904080005603375),(758,1121515067424448672),(759,1288061932712206361),(764,130857387344046),(765,995415377369866427),(766,136904298971351),(769,1139548159779520731),(770,8855486591412219510928),(772,1139544861244612796),(779,157783945601050),(781,252231819058159630),(782,119857236893723),(783,16175079631),(784,157236270161942),(787,157234122432534),(788,1139547611231781084),(789,1292563883072307222),(790,4243161012903637884942),(791,396364600662482970),(794,123708011675801),(796,157236001693722),(797,136904701575337),(803,139104396099819),(809,544983389170769934),(811,132504104689824),(815,3039579),(816,1085473625686147217),(817,15772483815),(818,1139548160987144370),(820,15704924334),(824,139103993389278),(826,139103993299117),(828,1139547609687875765),(834,157233853972505),(836,123708011675793),(837,569508639837186475852587991087),(843,103916332564659),(845,12618090910408166268950),(847,139104932790453),(848,12953550897),(853,1089973376687440038),(855,396364600662237198),(860,134706416238771),(862,137455262449846),(866,139104194748638),(868,111829918476942290041921591),(873,1126032413765877934),(875,16980582643),(876,76473782561672416254722225),(878,8486511180284925698087),(880,508950193299996689),(881,113259361722383),(888,1139547611231781052),(889,106115422920864),(890,626473226745220408669849903276),(895,139101174456496),(898,139104933011634),(900,9150422813659485626426),(901,9150404799260976144438),(902,9334921798841735151766),(905,139101174366381),(906,139101174358189),(907,130304812941480),(909,1085491219280551951),(910,1071984816164249742),(913,842273747646120104),(914,136904701305001),(915,8855504605810728960144),(916,139104194642107),(918,16712081639),(919,13208386729564038815782),(920,139101174407344),(922,981886983817609243),(926,355810761995763734),(927,9298194954321929101383),(930,15503581350),(931,8265069165717538734161),(935,1630361895557619791),(942,9335115474518849102011),(945,9335137998014611202235),(953,106115489980585),(956,1139544861982597307),(957,103367622207080622914215958),(958,76473561182700542774075564),(960,136904298930327),(965,123708011577497),(967,139101174472872),(968,117659959230487),(971,15101321294),(973,26391433363470),(977,9335133471322622247056),(982,139103120883931),(983,136905372729537),(985,9335174029561080225960),(988,747788930603469424215170867214),(989,25841073569806),(997,2064608),(999,1121530462667980952),(1001,12214525975),(1007,100949475365900790123339790),(1013,1288077326143430681),(1014,9664061455),(1017,130857387303081),(1020,134702188298408),(1021,15704899753),(1022,76473782543654718270832812),(1026,132504104591520),(1029,108203104088588605979025455),(1031,139101174456480),(1033,1080963428250927248),(1035,137454725873839),(1039,106114617548957),(1041,414381199000559638),(1042,1134986279256711183),(1045,136355549659214),(1046,136355549757530),(1050,16711950551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1639906,get4 s1639906 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1639906 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x3d425d86f10f71 0x43400080b50e2a 0xe9415381be80cb 0x12c05b81430f66) (w 0x704005801900ca 0xeac01c8037000a 0x7c437083cb076e 0x12342388377035a)) (q (w 0x4340d2806109b6 0x22c004800f005a 0xc1c05580010b4e 0x439881728017) (w 0x136c087815e8033 0x12ec1a7823708e2 0x6405c80c101a2 0x6a43988199016e))) (q (q (w 0x22c004800f0016 0xc1c05580010b4e 0xd32005c3890a02 0x14842bc823702a2) (w 0x40d5820f0a76 0x83c0d781cb00d6 0x22c00080090016 0x5a004c389072a)) (q (w 0x2092005c02d0e2a 0x29a007c53b0156 0x13d400bc02d0156 0x72c03f85008033) (w 0x661c483950032 0x40c34f87810199 0x33c3868723016e 0x83c00786ff0016)))) (q (q (q (w 0xe24004801901ca 0x26000802d072a 0x2e08681110339 0x12c2004c00909f5) (w 0x75c007c4b70712 0x33c03f80b7049a 0x410781af0396 0x3143d140198012)) (q (w 0x129a01cc0010672 0x12b41a78047046e 0x405b80c301a2 0x2405184b70072) (w 0x11e00c80ab0712 0x1cf402d8061094d 0x1c540d484bb021a 0x120c25b80470332))) (q (q (w 0x401685a70146 0xe2400c80b90012 0x44001801a808f 0x104401b81d9039e) (w 0xe02b80550772 0x2c25d826d07c2 0x33c05b80e9103e 0x12440d48023021a)) (q (w 0x27c0cd84750e8e 0x93425584150072 0xb40e88395008e 0x4600c80b90012) (w 0x12ec1f080030e79 0x2dc074881f0016 0x66c0d4810d019e 0x9340f780230072))))) (q (q (q (q (w 0x28c24b847b0a6a 0x44258809f0142 0x2401680b90032 0x6a439386f08007) (w 0x66438a803d0d56 0x407280b50162 0x407281728017 0x12ac1ca84b08023)) (q (w 0x2400880730033 0x1eca008c003049a 0x5cc00080b30e8a 0xc072824d0022) (w 0x6dc02440118002 0x7c4030819f094e 0x12c4233807f002e 0xb416b800b061e))) (q (q (w 0x59402980e50012 0x2e00880010006 0x1cfc3ef8587043d 0x12042908545004a) (w 0x1c9427d81d10712 0x17b425d822b046e 0x594029802d046a 0x2c00780a301b6)) (q (w 0x400180110012 0xc0e580b68007 0x2c00780a303ae 0xad2001c0090022) (w 0x1ebc00040098172 0xed405b400b8006 0x6ac2b781af01e6 0x2007c0030002)))) (q (q (q (w 0xc005800f00ea 0xe041829a8003 0x2e1be87350131 0x1f2a007c0590f75) (w 0x16404d401184e6 0xe2c26a40178056 0x4636b80108037 0x46008827300e1)) (q (w 0x960ae857d0441 0x18d2016c42308ad 0x2a42bd4037832a 0x20c25040398702) (w 0x187439a403d80fa 0x19c0288076808f 0xdc141828704d2 0x12613980130002))) (q (q (w 0xd60e482230069 0x25a025c1990b8d 0x954123842b079e 0x9cc02480010f22) (w 0x9240d981c480a3 0xf1c31784310372 0x134424c86390466 0x95402882070a1a)) (q (w 0x9cc024800109e2 0x208c274405184ea 0x15e143834280ab 0xe0414380eb0355) (w 0x1554103805480b7 0x6ac2fd803d00a2 0x1e4427882550bda 0xa0c02484f30002)))))) (q (q (q (q (q (w 0x9cc1388269050e 0x12c02b80b700b6 0x1af201ec013050e 0xe0400980498002) (w 0x1460db85528097 0xf1c2ba84330bc1 0x131c3bd84d280ab 0xf2420d800100aa)) (q (w 0xfa415e800880af 0x1554119816907b2 0x106c02b852b09a2 0x431383c90752) (w 0x92c0ea809480b7 0x81c02b82af026e 0x12a425984b5093e 0x24a02dc00100b6))) (q (q (w 0x121424c806180aa 0x11c278827500b6 0x43c882710096 0xa043c5879704e6) (w 0x754142405b8026 0x12fc103862d0c5e 0x137427384a10e12 0x13c4140805b090e)) (q (w 0x12c023800104e6 0x4c3c5879704e2 0x6dc31d84e080b7 0xfc34d82210456) (w 0x115c10383c90836 0x121c26e84e70942 0x1e44278804b04e2 0x1e2c3cb82730002)))) (q (q (q (w 0x132a032c05b0026 0x24c31d805500a2 0x13c40d780ab0516 0x1e2c3c88271008e) (w 0xc2028c2730002 0x13c402880570fd6 0x1e2c3c88271008e 0x32a028c2730002)) (q (w 0x6bc055828b0c76 0x9d42a7838f0aaa 0x9cc000878b0f22 0x144030848480af) (w 0x1e5c02d806500ae 0x4c000878b0f22 0x9cc0258271008e 0x15e3c8879a80a3))) (q (q (w 0x1e5c01582730002 0x138411d863a80b7 0x11ac1038197007e 0x18626e84e7097e) (w 0x2a40d5817f0aed 0xac086805b00c2 0x48c3cb81150976 0x11c02580510242)) (q (w 0x9cc27880130002 0x9cc27887d304e2 0xa028c0130002 0x16e103845b0cbe) (w 0xf401b8039016d 0x13ca01bc0510026 0x9cc278827100b6 0xa01cc12d0f2e))))) (q (q (q (q (w 0x16bc29286850846 0xa41fd40038926 0xa1412d8231004e 0x7242f185810896) (w 0xe424c852b0966 0x12c1388047036e 0x4c000879109e2 0x9e01b879704e6)) (q (w 0xe0c01382b70005 0x9cc138804709e2 0xe02580370f2e 0xa3c11081b70a79) (w 0x4b410383c90836 0x12542a485270d0a 0x13c413880470006 0x9cc00980010f22))) (q (q (w 0xe02580370f2e 0x131c24f802d0539 0x13c413a8003090a 0x11c009800104e6) (w 0xe01b804b04e2 0x8ac3858675059d 0x81c1e4841b043a 0x1344263849f08ae)) (q (w 0x176c3644027890a 0xa62e885750bc2 0xb61c083c709fa 0xde429682df08bd) (w 0x5640bf816906f6 0xb4247852b0bc2 0xf41c08003004e 0x144025804709e2)))) (q (q (q (w 0xf241d483c70aea 0x9cc00087910126 0x135c1388013006e 0xa41f3815c8007) (w 0xb43134029825a 0xe0401e80290966 0x13c40258271008e 0x9cc00980010f22)) (q (w 0x135c00180b9006e 0x14ac2c286268053 0x12c13880290952 0x4c00080370f22) (w 0x135c00180b904e6 0x189c211829c8007 0x135c001849f004e 0x12c02880370f22))) (q (q (w 0x9d40098001008e 0x9cc278803d04e2 0xc16b80128007 0x9e00084c08007) (w 0x4a014c2e30bbd 0x19e405b80030376 0x1542016c03d0006 0x88c3cd8007021e)) (q (w 0x1e443718253105a 0x13c425d80a90156 0x4c000818d0356 0x9c4001827501ba) (w 0xa43cb8273005a 0x1e1c0803d005a 0x4c003859501c5 0xb60c680128053))))))) (q (q (q (q (q (q (w 0x1c2e680030052 0xa60168002800f 0xa41bc833704f9 0xb601e80070702) (w 0xde00181210271 0xea016c02d01c5 0x11a424f84cf00fa 0x1a843cd4039898e)) (q (w 0x1b8c000803900be 0xb43b180dd0976 0x9d4278803705ae 0xde419b80b704e6) (w 0xc00383810052 0x6440098271007a 0xef2001c03d0006 0x3402681bd0782))) (q (q (w 0x1b40378215028e 0x194c1e480450776 0x1ba003c2330136 0x1c1e480050776) (w 0x8cc02c861b0136 0x15c4249400582d2 0x11dc29285170a82 0xe441c5833a800f)) (q (w 0x5a4315400d8026 0x782014c0590d0a 0xa0424b402d821e 0x12741c883950936) (w 0x199405b40378716 0x11fc011850e8073 0x2dc19b86f48077 0x1bfc08c81150222)))) (q (q (q (w 0x1df201ec18d06b2 0x167a022c119031a 0x2dc02281190672 0xec01a404b822a) (w 0x8cc2a5850f0a5a 0x8c316403589e2 0x13f4129882d1056 0x11643ae8255006a)) (q (w 0x12c05482e30912 0x1bcc08b84f1007a 0x1e419c80dd0232 0x2dc022814d02fa) (w 0x8e1ac818d022a 0x8c0f280030b3d 0x11419c8107020a 0x6a408c8115016e))) (q (q (w 0x1322011c0d7031a 0x124201ac4cf072a 0x6342c84037806e 0xd3c148823c8077) (w 0xec05b86ff01a6 0xf619c818d0356 0x11600086d70279 0x6ac39380ab0f9d)) (q (w 0x8c02280b30dfe 0xa040c6803d0ef2 0xd4414880ac808b 0x2dc37f80d30242) (w 0x6ac048804f02a6 0xd6401e804502fa 0x11ea01ec03b031a 0x222022c1e1072a))))) (q (q (q (q (w 0x6ac022827b0146 0x11614084bb031a 0x1eb404280030159 0x8c0be8791008a) (w 0x63400083590356 0x2dc37f8121021a 0x1ae401d803d0cf2 0x436b803d005e)) (q (w 0x1e6c0108252805f 0x133a022c6a1007b 0x112025c4d3071e 0x8c0c684bb0f22) (w 0x130a022c001005e 0x132c35781b70c3e 0x13c438584b9090a 0x40118045005e))) (q (q (w 0x1b8c17681e2809b 0x13dc0c2801d0e36 0x12ec0228003009a 0x1a2400087910046) (w 0x4840d44045831a 0xbc022859e809b 0x1460008790809f 0xec011864701c5)) (q (w 0x87c0db850705da 0x5a40ad83eb083e 0x1b7429884c90922 0x8b402784bb0a72) (w 0x42788045005e 0x16e1c880510046 0x11fa030c18d01bd 0x13c017806100b6)))) (q (q (q (w 0x196010818480b7 0x150c01080050d5d 0xcc056808b00ca 0x8b440784bb00b6) (w 0x8c2788045005e 0xf3c00b400580a2 0x16d40db821f0842 0xbc11684bb000a)) (q (w 0x14401184f1008a 0x840308464800b 0x12ec0028493030a 0x160288023009e) (w 0x1401780450b41 0x63402640058002 0x38a00bc02f0592 0x14011803b0cc6))) (q (q (w 0x5e0c680df002e 0x141ac82eb0ad9 0xbe011803b01c6 0xce01d802301c5) (w 0x6a417887f30251 0x1f40144045831a 0xec02280328053 0x8c0178017000a)) (q (w 0x6ac1228728800b 0x5e0028023031a 0x2a400b829703fd 0x8c0c6803b0356) (w 0xe540064005800a 0x12041c4847a801b 0x8e32b8012802f 0x12a017c0590911)))))) (q (q (q (q (q (w 0x126a019c0130002 0x1674054849d070e 0xe2c23a403b8026 0x99424e40458902) (w 0x994248404b8b3a 0x12e2ce804b0716 0x14ca01bc0370025 0x1574405400d801a)) (q (w 0x6c264404d8ac2 0xd2a00dc0130002 0x6a026c04d0572 0x44114404f80be) (w 0x13427e804f09e2 0xf741d4815d00a6 0xd2400d85610176 0x167405b814d080e))) (q (q (w 0x47c091810d0256 0x4c00680d50026 0x1e6c01784c0801b 0x4c054810d0002) (w 0x11fc01484728023 0x12e4010846508ce 0x49c07c80010022 0x4c05180a90502)) (q (w 0x340d5812b0c12 0x4c091811f0ff2 0x13541c384d28023 0x1040f080590053) (w 0x4c00080750076 0x3400881ab009f 0x360868013024e 0x1a24409401185b2)))) (q (q (q (w 0x4c00082790276 0xc404e825280a3 0x173c00980a30156 0x4c0008051007e) (w 0x44006810d01f2 0xfe0d580128063 0x2a4055802f0079 0x4340098033007e)) (q (w 0xf611b80628067 0xc400280330c6a 0xc00680130002 0x1ae436c40318022) (w 0x9e4009800106b2 0xc42cf82790282 0x4400680130002 0x1ec2cb400d8216))) (q (q (w 0x8425c846708d6 0x3e400980010f76 0x401080568023 0x401440318026) (w 0x176407840298026 0x49438b81fa8067 0x842718045024e 0xae009859d0056)) (q (w 0xfe26f838b09d5 0x1a5a025c04b09e1 0x340bc80130002 0xeac2318560801b) (w 0x4c096817107e6 0x14c02c804a80a3 0x6c07c85b70636 0x12aa02bc0450042))))) (q (q (q (q (w 0x15a02dc4b70716 0x49c2b083e1075a 0x4c05d810b021a 0xac3dd40578036) (w 0x1cb41a480570176 0x6c01b80590b3a 0x1ec30b85ee80c3 0x61c0c9803f00b6)) (q (w 0x1840bf801b0026 0x1cb41a48057006e 0x15cc02240618b3a 0x1ec02f85770042) (w 0xfc1e6805b09e2 0x5fc0c381510326 0xd2402b801300c2 0xfe2ce801b0e5a))) (q (q (w 0x1eec18d80530095 0xac08083e1075a 0x15c0308069007e 0x6c39683490176) (w 0x3a00dc0f90b3a 0xa402080bb0042 0x4a007c0750076 0x3e00d800f035e)) (q (w 0x3c014c72d09ed 0x5dc009400f83ee 0x4a007c01b001e 0x2ec2604027804e) (w 0xa600980010052 0x13ca015c365017d 0xae01584ef0e9e 0x6ac0bf805109ad)))) (q (q (q (w 0x187c0158013049e 0xf6c220824f053e 0x9c27c84f701f6 0x434027872d0052) (w 0x4c00781270036 0x10e40b8400f83ee 0x1c200dc12d0e5e 0x4c00782810762)) (q (w 0xd6418480e28053 0x4c06a800e8057 0x128c04e84d68077 0x42c086812708da) (w 0x98c134816f000a 0xfe1a9801306f6 0xb841a9800d0071 0xa40e8803b007e))) (q (q (w 0x3e40714039801e 0x198201fc00f05c2 0x6aa020c0130156 0x116009837b0526) (w 0x1140ab830d0351 0xec01f800f0026 0xf841d6800a808b 0x6a408686e301fa)) (q (w 0x7441bd830b04c6 0xec02080030052 0x4c07c800f0056 0x406385c08017) (w 0x3e4005837f0502 0x3c02280390026 0x4c007878f007e 0x2c07c87fa8017)))))))) (q (q (q (q (q (q (w 0x3e38284fc8017 0xa6272839509bd 0xae07c86690215 0xc201cc00b03f1) (w 0x4a400b80d30b4a 0x18d407c81ab0156 0x2c12680130302 0x2c16c4031821a)) (q (w 0x2600481008077 0x13f40b8812d004d 0x241ed857509ae 0x6340bf800d0e0a) (w 0x26009802b0076 0x13dc09680bb07dd 0x1c1427e84d70982 0x340008009007f))) (q (q (w 0xac01d818d02fe 0x401f40098026 0xec0c6817f001a 0x240f980130056) (w 0xac01d81950332 0x2600581f90026 0x34c1a782910ff9 0x2c0d581a90062)) (q (w 0xc601c801306fe 0x4c00481210fd9 0x5e01080168077 0x11ac02c812d0021) (w 0x84252846508d2 0x5c382818d09fa 0x2ac05186e305ee 0x5fc01d81af0f16)))) (q (q (q (w 0x3400980010062 0x4601c80090016 0x2dc010c1950511 0x2c009801105b2) (w 0x7a008c03906fe 0x7e00980170156 0x4400f87130025 0x44076800b0012)) (q (w 0x132004c00b03fe 0x4614f8217065e 0x7e27882370581 0x2ec00883010035) (w 0x13ec27c84d709ee 0xac0c6817f0016 0x42fc80270026 0x3c00480f90026))) (q (q (w 0xb6400581f9001a 0x81c01240098016 0x7c005c05d036e 0xb0c09680bb09e6) (w 0xb6427e84f709de 0xcb41c182f105e6 0x135c2e783f70da6 0x4260800901f2)) (q (w 0x17f4002400d8026 0x3401182d90006 0x2c278400d8026 0xec409680bb106a) (w 0x13cc16c84fd09ee 0xd541ad85f909ae 0x341bf836306c2 0x4c00084c10912))))) (q (q (q (q (w 0xb2005c00901f2 0x3600980010f22 0x4b42e881670425 0xf1c15483c307a6) (w 0x99c258839b09ca 0x11b2007c0130346 0x13c43c8800f001a 0x2ac1a0827f0596)) (q (w 0xa9c24480750146 0x2436b84fd06d2 0x20d400580130002 0xb6400482f10e52) (w 0x612006c00b00ea 0x3e00b823f00b2 0x4c000803d0009 0x42f4868a8023))) (q (q (w 0xd5430140178026 0x128c18f84f28037 0xbcc3718379065e 0x181200fc00906aa) (w 0xa440d4834f01da 0x20d4278801b003e 0x3e402484fd025a 0x4400b83550146)) (q (w 0x1d40068489001e 0x4c00580ab0012 0xa441b9834c8037 0x13f40968032803f) (w 0x1b8c00b800f0c52 0x4c000879109e2 0x1c17284ee802f 0x1b5c3d6834d0456)))) (q (q (q (w 0x13c43c8801706e2 0x1b8c00880a30002 0x7c0bf800905e6 0x1d4244800d001e) (w 0x20d400580130156 0x1b1400740078036 0x4c055800900ea 0x2c0068489000e)) (q (w 0x1e00980010982 0x1c03a800305b1 0x10c27d40078016 0xb2c27f81f7071e) (w 0x1e00480070017 0x2a42ad800b0011 0x4a003c013000e 0x1c0ff80070f5e))) (q (q (w 0x7e2003c00700e2 0x1c25d810b0232 0x1a6c27840098026 0xb3c006c22b046e) (w 0x1f404b83c90836 0x9e427e81110ee6 0x2431a802f0502 0x3e00980070976)) (q (w 0x4c25182690341 0x188426b40118006 0x340028421079e 0xbc0078011046e) (w 0x18d4140827909fa 0x7fc01380130012 0x1600980090502 0x6a2006c6d70011)))))) (q (q (q (q (w 0x17ba002c013000a 0x1374247804700aa 0x4c00084c70952 0x3437f84fd0586) (w 0xc2c31a80050222 0xc00980070976 0xa040108773016e 0x4c00384bb0012)) (q (w 0xd5c00284f2801b 0x2414081ff001a 0x9f425d40058026 0xd42006c013000e) (w 0xc1488671058a 0x1c25d81ab0ee6 0xde400980090502 0xce40ff800506aa))) (q (q (w 0x4c0048281001a 0x1c25d800501b2 0x8e438e834e800b 0x26401b84f1003a) (w 0x1c25d85ef0c72 0x1ec0008035075a 0x634014819b0032 0x4c1408003000a)) (q (w 0x41fa81748003 0xc014801900f6 0x2dc0058281102e 0x6540cd819902fe) (w 0xbd40098005031a 0x61aa80070976 0xe009878f0009 0xc00080150009)))) (q (w 0xe0fb80018026 0x4a002c00105b1 0x1e00384bb100a 0x1c03a80010f95) (w 0x3000a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h15 h16 h31 h55 h59 h61 h64 h67 h69 h73 h85 h92 h95 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u21 := (R u85 Z1023 85)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1659 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u17 := (R u97 Z3990 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have good : Claims4 f s1639906 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z2065,Z3639,(R u1 Z9 1)⟩,⟨(R u15 Z633 15),(R (R Z2457 u16 16) u47 47),Z3917,(R u15 Z633 15)⟩,⟨(R (R (R Z1155 u21 21) u31 31) u55 55),(R u64 Z2877 64),(R u97 Z4102 97),(R (R (R Z1155 u21 21) u31 31) u55 55)⟩,⟨Z1503,(R u127 Z3255 127),Z1503,Z1503⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z2196 u47 47) u59 59),Z3724,(R u15 Z308 15)⟩,⟨Z817,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3945,Z817⟩,⟨Z1225,(R (R Z2938 u59 59) u61 61),Z4123,Z1225⟩,⟨Z1551,Z3321,Z1551,Z1551⟩⟩,⟨⟨(R u1 Z421 1),Z2276,Z3803,(R u1 Z421 1)⟩,⟨Z948,Z2691,(R u97 Z4037 97),Z948⟩,⟨(R (R Z1287 u73 73) u81 81),Z3071,Z4155,(R (R Z1287 u73 73) u81 81)⟩,⟨(R u34 Z1803 34),Z3434,(R u34 Z1803 34),(R u34 Z1803 34)⟩⟩,⟨⟨Z548,Z2355,Z3881,Z548⟩,⟨(R u85 (R Z1071 u81 81) 85),Z2794,Z4059,(R u85 (R Z1071 u81 81) 85)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R u127 Z3164 127),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,⟨(R Z2008 u101 101),Z3542,(R Z2008 u101 101),(R Z2008 u101 101)⟩⟩⟩,⟨⟨⟨Z146,Z2077,Z3680,Z146⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),Z2466,(R u97 Z3927 97),(R (R (R Z666 u69 69) u73 73) u79 79)⟩,⟨Z1162,Z2898,Z4108,Z1162⟩,⟨Z1528,(R u64 (R u63 Z3266 63) 64),Z1528,Z1528⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z2222 u99 99) u105 105) u123 123),Z3739,(R u15 Z318 15)⟩,⟨Z822,(R (R Z2615 u55 55) u59 59),Z3951,Z822⟩,⟨Z1231,(R (R Z2961 u105 105) u123 123),Z4129,Z1231⟩,⟨(R (R (R Z1654 u92 92) u95 95) u128 128),Z3333,(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R (R Z1654 u92 92) u95 95) u128 128)⟩⟩,⟨⟨Z460,(R (R Z2300 u47 47) u61 61),Z3809,Z460⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2699 u100 100) u114 114),Z4041,(R (R Z966 u67 67) u81 81)⟩,⟨(R u18 Z1297 18),Z3111,Z4159,(R u18 Z1297 18)⟩,⟨Z1866,Z3463,Z1866,Z1866⟩⟩,⟨⟨Z565,Z2371,Z3901,Z565⟩,⟨Z1076,(R u127 Z2834 127),Z4063,Z1076⟩,⟨Z1404,Z3177,Z1404,Z1404⟩,⟨Z2015,Z3575,Z2015,Z2015⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R u34 Z2122 34),Z3686,(R u1 Z201 1)⟩,⟨Z701,Z2474,Z3931,Z701⟩,⟨Z1210,(R Z2907 u128 128),Z4113,Z1210⟩,⟨Z1535,(R u64 (R u63 Z3270 63) 64),Z1535,Z1535⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u79 79),Z2232,Z3758,(R (R (R Z348 u67 67) u69 69) u79 79)⟩,⟨(R u82 Z906 82),Z2627,Z3957,(R u82 Z906 82)⟩,⟨(R Z1259 u17 17),(R Z2991 u50 50),Z4135,(R Z1259 u17 17)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3363,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R Z2326 u101 101),Z3837,(R (R (R Z510 u66 66) u73 73) u106 106)⟩,⟨(R u82 Z1000 82),(R (R (R Z2724 u21 21) u55 55) u61 61),Z4047,(R u82 Z1000 82)⟩,⟨(R u82 Z1332 82),(R (R Z3123 u92 92) u128 128),Z4163,(R u82 Z1332 82)⟩,⟨Z1958,Z3488,Z1958,Z1958⟩⟩,⟨⟨Z596,(R u127 Z2411 127),Z3907,Z596⟩,⟨(R u85 (R u82 Z1109 82) 85),(R u127 Z2843 127),(R u97 Z4082 97),(R u85 (R u82 Z1109 82) 85)⟩,⟨(R (R (R Z1469 u21 21) u31 31) u61 61),Z3221,(R (R (R Z1469 u21 21) u31 31) u61 61),(R (R (R Z1469 u21 21) u31 31) u61 61)⟩,⟨Z2021,Z3593,Z2021,Z2021⟩⟩⟩,⟨⟨⟨Z261,Z2170,Z3703,Z261⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R Z2484 u128 128),Z3937,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1217,Z2912,Z4119,Z1217⟩,⟨Z1541,(R u64 (R u63 Z3274 63) 64),Z1541,Z1541⟩⟩,⟨⟨(R Z378 u16 16),Z2259,Z3786,(R Z378 u16 16)⟩,⟨Z917,Z2647,Z4017,Z917⟩,⟨(R (R Z1282 u73 73) u81 81),Z3004,Z4139,(R (R Z1282 u73 73) u81 81)⟩,⟨Z1764,Z3397,Z1764,Z1764⟩⟩,⟨⟨(R u15 Z518 15),Z2336,Z3861,(R u15 Z518 15)⟩,⟨(R u85 Z1053 85),Z2753,Z4053,(R u85 Z1053 85)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u127 Z3154 127),Z4167,(R (R Z1364 u31 31) u59 59)⟩,⟨(R (R Z1982 u47 47) u55 55),Z3500,(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩,⟨⟨Z618,(R u127 Z2422 127),Z3913,Z618⟩,⟨Z1129,(R u127 Z2850 127),(R u97 Z4094 97),Z1129⟩,⟨(R u85 Z1478 85),(R Z3226 u128 128),(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨Z2046,Z3620,Z2046,Z2046⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2068,Z3641,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u15 Z634 15),Z2462,Z3918,(R u15 Z634 15)⟩,⟨(R u85 Z1156 85),Z2889,Z4103,(R u85 Z1156 85)⟩,⟨Z1508,(R u127 Z3260 127),Z1508,Z1508⟩⟩,⟨⟨(R u15 Z309 15),Z2203,Z3735,(R u15 Z309 15)⟩,⟨Z819,(R (R (R Z2512 u17 17) u33 33) u50 50),(R u97 Z3948 97),Z819⟩,⟨Z1226,Z2945,Z4124,Z1226⟩,⟨Z1606,Z3325,Z1606,Z1606⟩⟩,⟨⟨(R u1 Z423 1),Z2283,Z3805,(R u1 Z423 1)⟩,⟨Z952,(R (R Z2694 u100 100) u114 114),Z4038,Z952⟩,⟨Z1288,Z3086,Z4156,Z1288⟩,⟨(R u34 Z1811 34),Z3452,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z2358,Z3889,(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨(R u85 (R (R Z1072 u69 69) u81 81) 85),(R (R Z2802 u102 102) u114 114),Z4060,(R u85 (R (R Z1072 u69 69) u81 81) 85)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R u127 Z3165 127),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨(R Z2009 u99 99),Z3543,(R Z2009 u99 99),(R Z2009 u99 99)⟩⟩⟩,⟨⟨⟨Z158,Z2083,Z3682,Z158⟩,⟨Z671,Z2468,Z3928,Z671⟩,⟨(R Z1180 u95 95),Z2901,Z4110,(R Z1180 u95 95)⟩,⟨Z1529,(R u64 (R u63 Z3267 63) 64),Z1529,Z1529⟩⟩,⟨⟨(R u15 Z320 15),Z2223,Z3741,(R u15 Z320 15)⟩,⟨Z823,(R (R Z2616 u55 55) u59 59),Z3952,Z823⟩,⟨Z1235,(R (R (R Z2962 u105 105) u113 113) u123 123),Z4130,Z1235⟩,⟨(R (R (R Z1655 u92 92) u95 95) u128 128),Z3335,(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R (R Z1655 u92 92) u95 95) u128 128)⟩⟩,⟨⟨Z472,(R (R Z2302 u47 47) u61 61),Z3823,Z472⟩,⟨(R (R Z967 u67 67) u81 81),Z2700,Z4044,(R (R Z967 u67 67) u81 81)⟩,⟨(R u82 Z1319 82),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4160,(R u82 Z1319 82)⟩,⟨Z1867,Z3464,Z1867,Z1867⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z2376 u102 102) u106 106),Z3902,(R Z587 u16 16)⟩,⟨(R u18 Z1087 18),(R u127 Z2837 127),Z4064,(R u18 Z1087 18)⟩,⟨Z1410,(R u64 Z3192 64),Z1410,Z1410⟩,⟨Z2018,Z3578,Z2018,Z2018⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u34 Z2125 34),Z3688,(R u1 Z205 1)⟩,⟨(R u15 Z735 15),Z2476,Z3934,(R u15 Z735 15)⟩,⟨Z1212,(R Z2909 u128 128),Z4114,Z1212⟩,⟨Z1538,(R u64 (R u63 Z3271 63) 64),Z1538,Z1538⟩⟩,⟨⟨Z353,Z2233,Z3763,Z353⟩,⟨(R u82 Z907 82),(R (R (R Z2641 u99 99) u113 113) u123 123),Z3958,(R u82 Z907 82)⟩,⟨Z1262,Z2992,Z4136,Z1262⟩,⟨Z1751,Z3366,Z1751,Z1751⟩⟩,⟨⟨Z512,(R (R Z2328 u101 101) u105 105),Z3842,Z512⟩,⟨(R u82 Z1009 82),(R (R (R Z2726 u21 21) u55 55) u61 61),Z4048,(R u82 Z1009 82)⟩,⟨(R Z1337 u92 92),(R u127 Z3151 127),Z4164,(R Z1337 u92 92)⟩,⟨Z1959,Z3489,Z1959,Z1959⟩⟩,⟨⟨Z598,(R u127 Z2414 127),Z3908,Z598⟩,⟨(R u82 Z1113 82),(R u127 Z2846 127),(R u97 Z4084 97),(R u82 Z1113 82)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3222,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2031,Z3594,Z2031,Z2031⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z2191 u47 47) u59 59),Z3719,(R Z272 u2 2)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R Z2485 u128 128),Z3938,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨Z1218,(R (R Z2933 u59 59) u61 61),Z4120,Z1218⟩,⟨Z1542,(R u64 Z3290 64),Z1542,Z1542⟩⟩,⟨⟨Z387,Z2268,Z3787,Z387⟩,⟨Z935,Z2678,(R u97 Z4021 97),Z935⟩,⟨(R Z1283 u81 81),(R (R Z3015 u106 106) u114 114),Z4140,(R Z1283 u81 81)⟩,⟨Z1765,Z3403,Z1765,Z1765⟩⟩,⟨⟨(R u15 Z519 15),Z2338,Z3866,(R u15 Z519 15)⟩,⟨(R u85 Z1058 85),Z2781,Z4054,(R u85 Z1058 85)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u127 Z3161 127),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R (R Z1983 u47 47) u55 55),Z3538,(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩,⟨⟨(R u15 Z621 15),(R u127 Z2425 127),Z3914,(R u15 Z621 15)⟩,⟨(R (R (R Z1151 u21 21) u31 31) u55 55),(R u127 Z2852 127),(R u97 Z4096 97),(R (R (R Z1151 u21 21) u31 31) u55 55)⟩,⟨Z1480,(R Z3227 u128 128),Z1480,Z1480⟩,⟨Z2047,Z3632,Z2047,Z2047⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z2070,Z3642,(R u1 Z92 1)⟩,⟨Z654,Z2463,Z3923,Z654⟩,⟨(R u85 Z1158 85),Z2892,Z4104,(R u85 Z1158 85)⟩,⟨Z1510,(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),Z1510,Z1510⟩⟩,⟨⟨Z310,(R (R (R Z2217 u99 99) u105 105) u123 123),Z3737,Z310⟩,⟨Z820,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3949,Z820⟩,⟨Z1227,(R (R (R Z2959 u105 105) u113 113) u123 123),Z4127,Z1227⟩,⟨Z1646,Z3328,Z1646,Z1646⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z2297 u47 47) u61 61),Z3806,(R u1 Z426 1)⟩,⟨Z961,(R (R Z2696 u100 100) u114 114),Z4039,Z961⟩,⟨(R u18 Z1293 18),Z3087,Z4157,(R u18 Z1293 18)⟩,⟨Z1854,Z3460,Z1854,Z1854⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z2359,Z3895,(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨(R u85 (R (R Z1074 u69 69) u81 81) 85),(R (R Z2804 u102 102) u114 114),Z4061,(R u85 (R (R Z1074 u69 69) u81 81) 85)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R u127 Z3166 127),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨(R (R Z2010 u99 99) u101 101),Z3553,(R (R Z2010 u99 99) u101 101),(R (R Z2010 u99 99) u101 101)⟩⟩⟩,⟨⟨⟨Z159,(R Z2088 u33 33),Z3683,Z159⟩,⟨(R Z692 u16 16),Z2470,Z3929,(R Z692 u16 16)⟩,⟨Z1182,Z2904,Z4111,Z1182⟩,⟨Z1530,(R u64 (R u63 Z3268 63) 64),Z1530,Z1530⟩⟩,⟨⟨Z336,Z2229,Z3745,Z336⟩,⟨(R Z825 u79 79),(R (R Z2619 u55 55) u59 59),Z3955,(R Z825 u79 79)⟩,⟨Z1248,(R (R (R Z2964 u105 105) u113 113) u123 123),Z4131,Z1248⟩,⟨(R (R Z1656 u95 95) u128 128),Z3337,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R Z484 u2 2),Z2306,Z3830,(R Z484 u2 2)⟩,⟨(R u18 Z971 18),(R (R Z2721 u55 55) u61 61),Z4045,(R u18 Z971 18)⟩,⟨(R u82 Z1323 82),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4161,(R u82 Z1323 82)⟩,⟨Z1868,Z3465,Z1868,Z1868⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z2377 u102 102) u106 106),(R u97 Z3905 97),(R Z588 u16 16)⟩,⟨(R u85 (R u82 Z1103 82) 85),(R u127 Z2840 127),(R u97 Z4066 97),(R u85 (R u82 Z1103 82) 85)⟩,⟨Z1414,Z3212,Z1414,Z1414⟩,⟨Z2019,Z3579,Z2019,Z2019⟩⟩⟩,⟨⟨⟨(R Z218 u21 21),(R u34 Z2126 34),Z3691,(R Z218 u21 21)⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z2479,Z3935,(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨Z1213,(R Z2910 u128 128),Z4115,Z1213⟩,⟨Z1539,(R u64 (R u63 Z3272 63) 64),Z1539,Z1539⟩⟩,⟨⟨Z366,Z2242,Z3769,Z366⟩,⟨(R u82 Z910 82),(R (R (R Z2644 u99 99) u113 113) u123 123),Z3959,(R u82 Z910 82)⟩,⟨Z1265,Z2995,Z4137,Z1265⟩,⟨Z1752,Z3375,Z1752,Z1752⟩⟩,⟨⟨(R u15 Z513 15),Z2329,Z3845,(R u15 Z513 15)⟩,⟨(R Z1021 u92 92),(R u85 Z2735 85),Z4049,(R Z1021 u92 92)⟩,⟨Z1341,(R u127 Z3152 127),Z4165,Z1341⟩,⟨Z1971,Z3495,Z1971,Z1971⟩⟩,⟨⟨(R Z612 u92 92),(R u127 Z2416 127),Z3909,(R Z612 u92 92)⟩,⟨(R u82 Z1115 82),(R u127 Z2847 127),(R u97 Z4086 97),(R u82 Z1115 82)⟩,⟨(R (R (R Z1471 u21 21) u31 31) u61 61),(R Z3224 u128 128),(R (R (R Z1471 u21 21) u31 31) u61 61),(R (R (R Z1471 u21 21) u31 31) u61 61)⟩,⟨Z2037,Z3595,Z2037,Z2037⟩⟩⟩,⟨⟨⟨Z300,(R (R Z2193 u47 47) u59 59),Z3721,Z300⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R Z2486 u128 128),Z3939,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1222,(R (R Z2934 u59 59) u61 61),Z4121,Z1222⟩,⟨Z1545,Z3317,Z1545,Z1545⟩⟩,⟨⟨Z399,(R (R Z2271 u100 100) u106 106),Z3791,Z399⟩,⟨Z936,Z2680,Z4025,Z936⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z3016 u106 106) u114 114),Z4153,(R (R Z1285 u73 73) u81 81)⟩,⟨(R Z1769 u33 33),Z3412,(R Z1769 u33 33),(R Z1769 u33 33)⟩⟩,⟨⟨Z522,Z2339,Z3868,Z522⟩,⟨(R u85 Z1064 85),Z2783,Z4055,(R u85 Z1064 85)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u127 Z3162 127),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R (R Z1984 u47 47) u55 55),Z3539,(R (R Z1984 u47 47) u55 55),(R (R Z1984 u47 47) u55 55)⟩⟩,⟨⟨(R u15 Z622 15),(R Z2430 u79 79),Z3915,(R u15 Z622 15)⟩,⟨(R (R (R Z1153 u21 21) u31 31) u55 55),Z2859,(R u97 Z4098 97),(R (R (R Z1153 u21 21) u31 31) u55 55)⟩,⟨(R Z1496 u95 95),(R Z3229 u128 128),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2057,Z3635,Z2057,Z2057⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z2076,Z3651,(R u1 Z99 1)⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z2465,Z3924,(R (R (R Z665 u69 69) u73 73) u79 79)⟩,⟨(R u85 Z1159 85),Z2895,Z4105,(R u85 Z1159 85)⟩,⟨Z1527,(R u64 (R u63 Z3265 63) 64),Z1527,Z1527⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z2219 u105 105) u123 123),Z3738,(R u15 Z315 15)⟩,⟨Z821,Z2594,Z3950,Z821⟩,⟨Z1228,(R (R Z2960 u113 113) u123 123),Z4128,Z1228⟩,⟨(R (R Z1653 u92 92) u95 95),Z3331,(R (R Z1653 u92 92) u95 95),(R (R Z1653 u92 92) u95 95)⟩⟩,⟨⟨Z429,(R (R Z2299 u47 47) u61 61),Z3808,Z429⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2697 u100 100) u114 114),Z4040,(R (R Z964 u67 67) u81 81)⟩,⟨(R u18 Z1296 18),(R u64 Z3089 64),Z4158,(R u18 Z1296 18)⟩,⟨Z1855,Z3462,Z1855,Z1855⟩⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u79 79),Z2365,Z3896,(R (R (R Z564 u67 67) u73 73) u79 79)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2805 u102 102) u114 114),Z4062,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1397,Z3175,Z1397,Z1397⟩,⟨Z2011,Z3574,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R u34 Z2119 34),Z3684,(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R Z693 u16 16),Z2472,Z3930,(R Z693 u16 16)⟩,⟨Z1192,(R Z2906 u128 128),Z4112,Z1192⟩,⟨Z1533,(R u64 (R u63 Z3269 63) 64),Z1533,Z1533⟩⟩,⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),Z2230,Z3756,(R (R (R Z347 u67 67) u69 69) u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2620 u55 55) u59 59),Z3956,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1254,Z2965,Z4132,Z1254⟩,⟨(R (R (R Z1657 u92 92) u95 95) u128 128),Z3339,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R (R Z1657 u92 92) u95 95) u128 128)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),(R (R Z2323 u101 101) u105 105),Z3835,(R (R (R Z507 u66 66) u73 73) u106 106)⟩,⟨(R u82 Z997 82),(R (R (R Z2722 u21 21) u55 55) u61 61),Z4046,(R u82 Z997 82)⟩,⟨(R u82 Z1331 82),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4162,(R u82 Z1331 82)⟩,⟨(R u34 Z1912 34),Z3467,(R u34 Z1912 34),(R u34 Z1912 34)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z2380 u102 102) u106 106),Z3906,(R Z590 u16 16)⟩,⟨(R u85 (R u82 Z1107 82) 85),(R u127 Z2841 127),(R u97 Z4080 97),(R u85 (R u82 Z1107 82) 85)⟩,⟨Z1447,Z3220,Z1447,Z1447⟩,⟨Z2020,Z3591,Z2020,Z2020⟩⟩⟩,⟨⟨⟨Z249,(R u34 Z2134 34),Z3697,Z249⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R Z2482 u128 128),Z3936,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1216,(R Z2911 u128 128),Z4118,Z1216⟩,⟨Z1540,(R u64 (R u63 Z3273 63) 64),Z1540,Z1540⟩⟩,⟨⟨(R Z377 u16 16),Z2255,Z3773,(R Z377 u16 16)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R Z2646 u99 99) u113 113) u123 123),Z3960,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1274,Z2998,Z4138,Z1274⟩,⟨Z1763,Z3395,Z1763,Z1763⟩⟩,⟨⟨(R u15 Z517 15),Z2333,Z3854,(R u15 Z517 15)⟩,⟨(R u85 Z1051 85),(R (R Z2747 u101 101) u113 113),(R u97 Z4052 97),(R u85 Z1051 85)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u127 Z3153 127),Z4166,(R (R Z1363 u31 31) u59 59)⟩,⟨(R (R Z1979 u47 47) u55 55),Z3496,(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩⟩,⟨⟨(R Z614 u92 92),(R u127 Z2420 127),Z3912,(R Z614 u92 92)⟩,⟨(R u82 Z1120 82),(R u127 Z2849 127),(R u97 Z4092 97),(R u82 Z1120 82)⟩,⟨(R (R (R Z1473 u21 21) u31 31) u61 61),(R Z3225 u128 128),(R (R (R Z1473 u21 21) u31 31) u61 61),(R (R (R Z1473 u21 21) u31 31) u61 61)⟩,⟨Z2045,Z3596,Z2045,Z2045⟩⟩⟩,⟨⟨⟨Z307,(R (R Z2195 u47 47) u59 59),Z3722,Z307⟩,⟨Z815,Z2499,Z3944,Z815⟩,⟨Z1223,(R (R Z2935 u59 59) u61 61),Z4122,Z1223⟩,⟨Z1546,Z3318,Z1546,Z1546⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z2275 u100 100) u106 106),Z3792,(R u1 Z415 1)⟩,⟨(R Z941 u17 17),Z2682,Z4034,(R Z941 u17 17)⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z3017 u106 106) u114 114),Z4154,(R (R Z1286 u73 73) u81 81)⟩,⟨(R Z1770 u33 33),Z3432,(R Z1770 u33 33),(R Z1770 u33 33)⟩⟩,⟨⟨(R u15 Z531 15),Z2350,Z3875,(R u15 Z531 15)⟩,⟨(R u85 (R (R Z1070 u69 69) u81 81) 85),Z2788,Z4056,(R u85 (R (R Z1070 u69 69) u81 81) 85)⟩,⟨Z1381,(R u127 Z3163 127),Z1381,Z1381⟩,⟨(R (R Z2005 u99 99) u101 101),Z3540,(R (R Z2005 u99 99) u101 101),(R (R Z2005 u99 99) u101 101)⟩⟩,⟨⟨Z628,Z2435,Z3916,Z628⟩,⟨(R (R Z1154 u31 31) u55 55),(R u64 Z2876 64),(R u97 Z4100 97),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1500,(R u127 Z3254 127),Z1500,Z1500⟩,⟨(R (R Z2059 u100 100) u102 102),Z3637,(R (R Z2059 u100 100) u102 102),(R (R Z2059 u100 100) u102 102)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
