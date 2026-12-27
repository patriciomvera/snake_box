import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16241680498) (lf 155655) (lf 155655)) (lf 8633913990596238000266) (lf 114912858267791) (lf 8389615675)) (node (node (lf 113810124972175) (lf 133054732320846) (lf 113810124972175) (lf 113810124972175)) (lf 100617462112403) (lf 2039961) (lf 3440943)) (node (lf 828746454143238280) (lf 136901614297241) (lf 15638257831) (lf 3539307)) (node (lf 352291) (lf 1745097) (lf 1974385) (lf 113259898847256))) (node (node (node (lf 10134560903) (lf 138550143057966) (lf 10134560903) (lf 10134560903)) (lf 11142112670088899674126) (lf 14027432081) (lf 16980541676)) (node (node (lf 936845489248256136) (lf 136354072559706) (lf 936845489248256136) (lf 936845489248256136)) (lf 7852236853) (lf 120960977617050) (lf 3473723)) (node (lf 102815008792731) (lf 94905178124558541550665754) (lf 108807751488355205353373736) (lf 3424633)) (node (lf 30239724216359) (lf 1646665) (lf 111830139851395719213236274) (lf 105563585773596))) (node (node (node (lf 1812062219) (lf 14362820666) (lf 1812062219) (lf 1812062219)) (lf 35737416622121) (lf 133605361344659) (lf 8658067569)) (node (node (lf 99516339626131) (lf 138554572243056) (lf 99516339626131) (lf 99516339626131)) (lf 93696104730989123407855638) (lf 16980353229) (lf 3359055)) (node (lf 8043618171440365453450) (lf 68723570860061) (lf 15772442827) (lf 3441023)) (node (lf 8486285992611741450374) (lf 129207314784459) (lf 68727597867093) (lf 102265185058846))) (node (node (node (lf 918828892453707914) (lf 136352327729216) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030849681) (lf 14430134423) (lf 3383707)) (node (lf 100615985488019) (lf 66524816023607) (lf 128658297348258) (lf 3162467)) (node (lf 87421510402190) (lf 4362543153) (lf 139104396091597) (lf 119856431841296)) (node (lf 1400875) (lf 13758980237) (lf 7986896951) (lf 12215148598)))) (node (node (node (node (lf 1335431) (lf 102266258800686) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 13893197967) (lf 8255266907)) (node (node (lf 96217938911367) (lf 1753189) (lf 96217938911367) (lf 96217938911367)) (lf 102816619585683) (lf 51133398212635) (lf 3162419)) (node (lf 32437539397651) (lf 136902151184553) (lf 15503777959) (lf 3441009)) (node (lf 1400995) (lf 56630151028807) (lf 13577380161132188991568) (lf 126454038577176))) (node (node (node (lf 11208351879) (lf 113261912113206) (lf 11208351879) (lf 11208351879)) (lf 97318524510351) (lf 8855378520966094717072) (lf 1056891)) (node (node (lf 3422740499) (lf 16241279077) (lf 3422740499) (lf 3422740499)) (lf 12416622741) (lf 68725718605909) (lf 3375425)) (node (lf 102814874558603) (lf 102816283967642) (lf 1117024664621220008) (lf 3539321)) (node (lf 56628540203047) (lf 1646791) (lf 133605898215603) (lf 119857237147676))) (node (node (node (lf 10403029131) (lf 131953878499386) (lf 10403029131) (lf 10403029131)) (lf 62125695688721) (lf 1744981) (lf 8657969217)) (node (lf 1237015) (lf 101717107957911) (lf 9298154428528259072156) (lf 3490127)) (node (lf 990878240020267148) (lf 4362592311) (lf 68727060930667) (lf 83572547584016)) (node (lf 3825541159) (lf 129207314768011) (lf 136905641320629) (lf 14362591262))) (node (node (node (lf 43432789811215) (lf 14630469699) (lf 43432789811215) (lf 43432789811215)) (lf 132504104607913) (lf 16711868629) (lf 3522847)) (node (lf 118208171532423) (lf 66524816023593) (lf 860261) (lf 3408231)) (node (lf 87421510402190) (lf 12953518256) (lf 1135037413930401964) (lf 133050571571216)) (node (lf 32438747488267) (lf 15906611405) (lf 66528306077753) (lf 1335363)))) (node (node (node (node (lf 89070240874630) (lf 14362722350) (lf 89070240874630) (lf 89070240874630)) (lf 15906250925) (lf 62127843434573) (lf 68727329366077)) (node (node (lf 7600842271574514024582) (lf 16242098290) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 6863008549520194945170) (lf 104576584825608357357961242) (lf 3424567)) (node (lf 50029859659795) (lf 9150418326558640242840) (lf 62129454243881) (lf 3359091)) (node (lf 1384611) (lf 118211393167559) (lf 16175177937) (lf 136349643374616))) (node (node (node (lf 13356032135) (lf 128655075131446) (lf 13356032135) (lf 13356032135)) (lf 11879702671) (lf 12470512450370236071954) (lf 1007735)) (node (node (lf 5570453523) (lf 136354877866086) (lf 5570453523) (lf 5570453523)) (lf 31339772796967) (lf 14832853197) (lf 3547567)) (node (lf 120407194820755) (lf 102816283967642) (lf 59930564976683) (lf 3391869)) (node (lf 100616656707719) (lf 1908937) (lf 1099011914909499570) (lf 131951865233436))) (node (node (node (lf 11476885643) (lf 12885450816) (lf 11476885643) (lf 11476885643)) (lf 106114751783085) (lf 14832804051) (lf 3293443)) (node (lf 30238650327059) (lf 101167352135846) (lf 1810641) (lf 3359067)) (node (lf 1302559) (lf 4228341807) (lf 59930564993069) (lf 10939924496)) (node (lf 12416524455) (lf 1679437) (lf 1135043461982863540) (lf 128653464518686))) (node (node (node (lf 43433863536647) (lf 16241279043) (lf 43433863536647) (lf 43433863536647)) (lf 1466419) (lf 1761433) (lf 3326245)) (node (lf 7896026202252887867526) (lf 106115288719541) (lf 65427989127267) (lf 3539303)) (node (lf 2080579601) (lf 12953518256) (lf 1974447) (lf 86871619387416)) (node (lf 96218878664843) (lf 1695823) (lf 13872528070710259417144) (lf 14630469667)))) (node (node (node (node (lf 4764852231) (lf 128654538260526) (lf 4764852231) (lf 4764852231)) (lf 34637904994343) (lf 14027448521) (lf 114852675792889672658419772)) (node (node (lf 114910844559501) (lf 126458467762266) (lf 114910844559501) (lf 114910844559501)) (lf 3825639475) (lf 121510733373595) (lf 3211577)) (node (lf 50031738707987) (lf 33539064487963) (lf 66528037642313) (lf 3506547)) (node (lf 1482921) (lf 118211393151111) (lf 1990771) (lf 10940022812))) (node (node (node (lf 92919001391241) (lf 138550679928886) (lf 92919001391241) (lf 92919001391241)) (lf 792729753094504590) (lf 133605361361107) (lf 974911)) (node (node (lf 14161207443) (lf 136355146301546) (lf 14161207443) (lf 14161207443)) (lf 65424633258023) (lf 139103053766861) (lf 3342661)) (node (lf 120409073868947) (lf 68723839311931) (lf 13355992207350703931434) (lf 3539325)) (node (lf 127005338427527) (lf 58829979639883) (lf 68727597867123) (lf 10603487262))) (node (node (node (lf 112710479093899) (lf 126456722931776) (lf 112710479093899) (lf 112710479093899)) (lf 97318524493969) (lf 1745045) (lf 3449251)) (node (lf 100615985504407) (lf 1515577) (lf 106993846205060452603936802) (lf 3490139)) (node (lf 52228882882575) (lf 4228243487) (lf 139104396091627) (lf 105562780467216)) (node (lf 12416524425) (lf 7315628109) (lf 8121147507) (lf 138549069316126))) (node (node (node (lf 87420906365063) (lf 119860592590926) (lf 87420906365063) (lf 87420906365063)) (lf 63225878470707) (lf 2040021) (lf 3326247)) (node (lf 10268893321) (lf 106115288719513) (lf 13208400238713586335814) (lf 3391851)) (node (lf 4362313753) (lf 811075) (lf 1892559) (lf 100065759117336)) (node (lf 129205167055019) (lf 12322848423588720623630) (lf 136905574121656) (lf 15436374118))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16644333688) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417261) (lf 14027448463) (lf 8255332459)) (node (node (lf 96217938911371) (lf 136353267253326) (lf 96217938911371) (lf 96217938911371)) (lf 133602945179827) (lf 1117010369560772760) (lf 3457327)) (node (lf 1269787) (lf 106115288703129) (lf 15504007367) (lf 3342701)) (node (lf 417827) (lf 1745101) (lf 62129722695761) (lf 14362542104))) (node (node (node (lf 11208302727) (lf 102266795671606) (lf 11208302727) (lf 11208302727)) (lf 11142112670088899641358) (lf 16174948553) (lf 16980541660)) (node (node (lf 936845489248239752) (lf 138553095848026) (lf 936845489248239752) (lf 936845489248239752)) (lf 12416622771) (lf 120960977551514) (lf 3506491)) (node (lf 120407194837147) (lf 94905178124558541550600218) (lf 1117024664621465800) (lf 3449251)) (node (lf 56628003282983) (lf 5436416071) (lf 111830139851395168316571698) (lf 10469531676))) (node (node (node (lf 5033287691) (lf 119859250413626) (lf 5033287691) (lf 5033287691)) (lf 62125695688745) (lf 981902380739747986) (lf 8658067521)) (node (node (lf 954848893111279762) (lf 136355683172466) (lf 954848893111279762) (lf 954848893111279762)) (lf 93696104730989123407757334) (lf 14832738461) (lf 3408207)) (node (lf 8043618172539877081226) (lf 68723839311901) (lf 15772442795) (lf 3473791)) (node (lf 8486322021408760414342) (lf 120410282221707) (lf 68727597867061) (lf 105563719991326))) (node (node (node (lf 1171471) (lf 138551351017536) (lf 1171471) (lf 1171471)) (lf 106114751766673) (lf 14430036119) (lf 3408159)) (node (lf 118208171532435) (lf 66524279136297) (lf 133056343859362) (lf 3309923)) (node (lf 10671571094) (lf 8657575985) (lf 139104396091565) (lf 126453501706256)) (node (lf 32438747504683) (lf 14832771277) (lf 7986798647) (lf 12483584058)))) (node (node (node (node (lf 1204363) (lf 105564793733166) (lf 1204363) (lf 1204363)) (lf 11879686315) (lf 13893165199) (lf 8255266875)) (node (node (lf 113810124955783) (lf 15436791910) (lf 113810124955783) (lf 113810124955783)) (lf 133603213631667) (lf 52232909905947) (lf 3309875)) (node (lf 32437539397643) (lf 136902151184537) (lf 1044962122311188646) (lf 3457393)) (node (lf 1466531) (lf 56630151012359) (lf 13577380161132188991536) (lf 128653061865496))) (node (node (node (lf 13355835527) (lf 14362787894) (lf 13355835527) (lf 13355835527)) (lf 11879702699) (lf 1728595) (lf 1056887)) (node (node (lf 5570224147) (lf 128658296356966) (lf 5570224147) (lf 5570224147)) (lf 16443187381) (lf 68725718605853) (lf 3408193)) (node (lf 120407060603019) (lf 12550815914) (lf 1925227) (lf 3187075)) (node (lf 88858040197222780681601030) (lf 13490512009) (lf 134156727894226) (lf 10469810204))) (node (node (node (lf 10403045515) (lf 133053390143546) (lf 10403045515) (lf 10403045515)) (lf 62126769446953) (lf 6241820755) (lf 3162371)) (node (lf 30238247673875) (lf 101717107859607) (lf 6376087631) (lf 3539279)) (node (lf 120956816408724) (lf 4362592303) (lf 62129722712109) (lf 85771570872336)) (node (lf 7046832169) (lf 981897982156300426) (lf 139104664576213) (lf 119857371365406))) (node (node (node (lf 43433863553039) (lf 15435874371) (lf 43433863553039) (lf 43433863553039)) (lf 132504104607889) (lf 14430150809) (lf 3178789)) (node (lf 118209782210711) (lf 66524816023577) (lf 893029) (lf 3424615)) (node (lf 2080612377) (lf 1581240) (lf 1974507) (lf 136349106503696)) (node (lf 58827831894059) (lf 14832738445) (lf 13872528070710259515496) (lf 13825761358)))) (node (node (node (node (lf 1105927) (lf 119858445107246) (lf 1105927) (lf 1105927)) (lf 15906218125) (lf 62127843434569) (lf 68727329235005)) (node (node (lf 1187857) (lf 16644751480) (lf 1187857) (lf 1187857)) (lf 8929043885775664726162) (lf 104576584825608357357895706) (lf 3473719)) (node (lf 32437673615371) (lf 9150449853405299277976) (lf 66527500755017) (lf 3391859)) (node (lf 1417379) (lf 113812943986823) (lf 16175177905) (lf 138548666662936))) (node (node (node (lf 7305658333200028598407) (lf 131953610063926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11745452199) (lf 120410953392339) (lf 1007711)) (node (node (lf 10403094675) (lf 138553901154406) (lf 10403094675) (lf 10403094675)) (lf 31339772796951) (lf 16980353243) (lf 3178821)) (node (lf 102815008776331) (lf 35738222026805) (lf 13355992207901063921738) (lf 3416479)) (node (lf 127005875314855) (lf 1646729) (lf 1099011914909499570) (lf 133051376877596))) (node (node (node (lf 13624369291) (lf 113262583201856) (lf 13624369291) (lf 13624369291)) (lf 97318524526737) (lf 16443416787) (lf 3326211)) (node (lf 30238650327047) (lf 101167352135830) (lf 1802448) (lf 3391835)) (node (lf 2080595991) (lf 4228341791) (lf 68727060930637) (lf 95667175669776)) (node (lf 15637749927) (lf 5436448843) (lf 1117027414004367540) (lf 131951999451166))) (node (node (node (lf 43433863667727) (lf 16643981379) (lf 43433863667727) (lf 43433863667727)) (lf 32439284441139) (lf 16711868617) (lf 3162407)) (node (lf 1253401) (lf 101717107974297) (lf 57731273482279) (lf 3178857)) (node (lf 4362330137) (lf 581699) (lf 1925351) (lf 10200834072)) (node (lf 102815948431499) (lf 52232104534031) (lf 13872528070710125199416) (lf 14631067738)))) (node (node (node (node (lf 4764917767) (lf 131953073193006) (lf 4764917767) (lf 4764917767)) (lf 34637770743847) (lf 16174948559) (lf 114852675792889672658288700)) (node (node (lf 936828446616682632) (lf 128657491050586) (lf 936828446616682632) (lf 936828446616682632)) (lf 7852171315) (lf 120410684874907) (lf 3359035)) (node (lf 50031738707979) (lf 33539064422427) (lf 66528037642281) (lf 3342709)) (node (lf 1482925) (lf 127008023044231) (lf 64329148555347) (lf 95667980976156))) (node (node (node (lf 900803498022609030) (lf 105565599039546) (lf 900803498022609030) (lf 900803498022609030)) (lf 1450033) (lf 133605361377491) (lf 778303)) (node (node (lf 12013756563) (lf 138554169589866) (lf 12013756563) (lf 12013756563)) (lf 65424633258007) (lf 139103053766813) (lf 3211591)) (node (lf 120409073868939) (lf 68723570860085) (lf 15906726115) (lf 3359103)) (node (lf 127005875298439) (lf 99739700883462732043010058) (lf 66528306159701) (lf 10940039198))) (node (node (node (lf 95118293082253) (lf 128655746220096) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849705) (lf 16443482325) (lf 3482023)) (node (lf 118208171548823) (lf 35737953558581) (lf 106994141352965631956762658) (lf 3539291)) (node (lf 86441664369572064459407374) (lf 1581121) (lf 139104127639757) (lf 9664225296)) (node (lf 15637881001) (lf 14027432139) (lf 8121147495) (lf 11677319203))) (node (node (node (lf 96216999387271) (lf 126457662455886) (lf 96216999387271) (lf 96216999387271)) (lf 92487031301390908245950482) (lf 1745049) (lf 3309867)) (node (lf 12416393367) (lf 136902151184567) (lf 13208400238713586335782) (lf 3441003)) (node (lf 4362313745) (lf 696393) (lf 1892527) (lf 102264782405656)) (node (lf 129205167022219) (lf 12322848423588720590862) (lf 8389615731) (lf 15704809578))))) (node (node (node (node (node (lf 1138823) (lf 16912769148) (lf 1138823) (lf 1138823)) (lf 3288703019) (lf 13893198023) (lf 8255332443)) (node (node (lf 113810124955787) (lf 138552290541646) (lf 113810124955787) (lf 113810124955787)) (lf 102816485367955) (lf 1794139) (lf 3506479)) (node (lf 32437673631771) (lf 136902151184565) (lf 15504007335) (lf 3375473)) (node (lf 811043) (lf 14228750536) (lf 62129722695729) (lf 119856968712216))) (node (node (node (lf 13355786375) (lf 105565330604086) (lf 13355786375) (lf 13355786375)) (lf 11142112669538808283150) (lf 14027399313) (lf 16980476124)) (node (node (lf 1204243) (lf 15435874405) (lf 1204243) (lf 1204243)) (lf 12148170901) (lf 120410617757850) (lf 3522875)) (node (lf 102814874558611) (lf 94905178124557991190806554) (lf 1080992019110232232) (lf 3473785)) (node (lf 56628540153895) (lf 7047028807) (lf 134706483716307) (lf 113260167282716))) (node (node (node (lf 5033385995) (lf 126456320278586) (lf 5033385995) (lf 5033385995)) (lf 35737416622097) (lf 1089988771796639890) (lf 8658034801)) (node (node (lf 954862087250813074) (lf 138554706460786) (lf 954862087250813074) (lf 954862087250813074)) (lf 93696104730988573316399126) (lf 16980353181) (lf 3440975)) (node (lf 1286173) (lf 68723570745373) (lf 1062978719843958954) (lf 3506559)) (node (lf 8486322024707295297670) (lf 129207314800843) (lf 112434676557187076642734132) (lf 10603749406))) (node (node (node (lf 25839664226315) (lf 13825065027) (lf 25839664226315) (lf 25839664226315)) (lf 132504104607917) (lf 118211594469526) (lf 3440927)) (node (lf 118209782145171) (lf 66524279136281) (lf 133056612294818) (lf 3342691)) (node (lf 10671571086) (lf 96718788228421268288241712) (lf 139104127393965) (lf 128652524994576)) (node (lf 58827026571307) (lf 15906513101) (lf 2039929) (lf 12885426211)))) (node (node (node (node (lf 1335435) (lf 11677491246) (lf 1335435) (lf 1335435)) (lf 15906218155) (lf 936862535504150670) (lf 8255135803)) (node (node (lf 113811198828687) (lf 15705227370) (lf 113811198828687) (lf 113811198828687)) (lf 133602945163411) (lf 52232909840411) (lf 3359031)) (node (lf 50031738724379) (lf 136901614182553) (lf 1908841) (lf 3482023)) (node (lf 1859747) (lf 12027628456416746422278) (lf 13577380161132188794928) (lf 131951596797976))) (node (node (node (lf 11208417415) (lf 119858981978166) (lf 11208417415) (lf 11208417415)) (lf 97318524477583) (lf 63228026200147) (lf 1056863)) (node (node (lf 3422773267) (lf 131956831289446) (lf 3422773267) (lf 3422773267)) (lf 1098979476296319124) (lf 68725718491165) (lf 3473729)) (node (lf 120409073885339) (lf 12550815898) (lf 59930565173291) (lf 3219847)) (node (lf 88859811120682653817520134) (lf 1712329) (lf 134156727894194) (lf 126454307012636))) (node (node (node (lf 11476787339) (lf 136351925076026) (lf 11476787339) (lf 11476787339)) (lf 62125695639569) (lf 7852433491) (lf 3187075)) (node (lf 30238650343447) (lf 100617327796375) (lf 6376087583) (lf 3293523)) (node (lf 120956816408716) (lf 4362592287) (lf 68726792478797) (lf 86871082516496)) (node (lf 7046897705) (lf 1053955576194228362) (lf 139104664576181) (lf 10604027934))) (node (node (node (lf 25840603750411) (lf 15704342595) (lf 25840603750411) (lf 25840603750411)) (lf 7084346957107568115856) (lf 1761481) (lf 3195173)) (node (lf 118209782145159) (lf 66524279021593) (lf 958565) (lf 3457383)) (node (lf 2080612369) (lf 1581232) (lf 1974503) (lf 138548129792016)) (node (lf 90068884532266470469812234) (lf 15906480269) (lf 113643749955258445950943288) (lf 1753123)))) (node (node (node (node (lf 1543626759) (lf 11677769774) (lf 1543626759) (lf 1543626759)) (lf 1433647) (lf 62127843434513) (lf 68726792364093)) (node (node (lf 97316511015053) (lf 16913186940) (lf 97316511015053) (lf 97316511015053)) (lf 8929061900174174208146) (lf 104576584825607806998102042) (lf 3506487)) (node (lf 50029859659787) (lf 1531963) (lf 66527500754985) (lf 3424627)) (node (lf 1482915) (lf 118210990497927) (lf 132507057660081) (lf 86871887822876))) (node (node (node (lf 84122371432583) (lf 133053121708086) (lf 84122371432583) (lf 84122371432583)) (lf 11745452175) (lf 133605092925651) (lf 1007679)) (node (node (lf 10403111059) (lf 131957099724906) (lf 10403111059) (lf 10403111059)) (lf 34638441930791) (lf 14832853149) (lf 3195205)) (node (lf 120407194820747) (lf 35738222026797) (lf 13355992207901063921706) (lf 3441021)) (node (lf 100617059360903) (lf 15638012041) (lf 133605831098546) (lf 136349911810076))) (node (node (node (lf 13624500363) (lf 14362869824) (lf 13624500363) (lf 13624500363)) (lf 132503030849709) (lf 1810645) (lf 3350935)) (node (lf 87421443301523) (lf 101167352037526) (lf 1859683) (lf 3440987)) (node (lf 17044242358287) (lf 4228309039) (lf 68727060930605) (lf 100065222246416)) (node (lf 12416589993) (lf 6241755211) (lf 1135041812513849524) (lf 133051511095326))) (node (node (node (lf 87420906365067) (lf 16912449603) (lf 87420906365067) (lf 87420906365067)) (lf 63225878454323) (lf 14430052505) (lf 3211559)) (node (lf 3825410071) (lf 136901614297269) (lf 57731273252903) (lf 3309929)) (node (lf 4362330129) (lf 614467) (lf 1925327) (lf 10939990040)) (node (lf 129205167038635) (lf 52232104501263) (lf 16712114361) (lf 1335397)))) (node (node (node (node (lf 4765048839) (lf 133052584837166) (lf 4765048839) (lf 4765048839)) (lf 25841409253391) (lf 14027448465) (lf 114852675792889672121417788)) (node (node (lf 7674638247921714299016) (lf 131956025983066) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094107701) (lf 120960977617098) (lf 3391803)) (node (lf 87421711769747) (lf 32439015923739) (lf 62129453998121) (lf 3375481)) (node (lf 98967590600866) (lf 1035941177416278150) (lf 111830139851395719213367378) (lf 100066027552796))) (node (node (node (lf 900812294652502150) (lf 12482797626) (lf 900812294652502150) (lf 900812294652502150)) (lf 35737416622125) (lf 120410953375891) (lf 14093889000144529768510)) (node (node (lf 14161240211) (lf 133057014022256) (lf 14161240211) (lf 14161240211)) (lf 65424633159703) (lf 16980353237) (lf 3342663)) (node (lf 6862900449933387776138) (lf 33539064438813) (lf 15906726091) (lf 3383707)) (node (lf 6715398561535624495238) (lf 120410416455883) (lf 66528306159669) (lf 95668115193886))) (node (node (node (lf 112711552868493) (lf 131954281152576) (lf 112711552868493) (lf 112711552868493)) (lf 106114751783057) (lf 14832803989) (lf 3514795)) (node (lf 100615582834823) (lf 66524279136309) (lf 106994141370980030466244642) (lf 3318163)) (node (lf 87421577519247) (lf 35738356228145) (lf 139104127639725) (lf 113259361976336)) (node (lf 15637749897) (lf 14832738507) (lf 8121147447) (lf 11678277678))) (node (node (node (lf 113809185431687) (lf 128656685744206) (lf 113809185431687) (lf 113809185431687)) (lf 92487031319405306755432466) (lf 2040009) (lf 3359023)) (node (lf 12416393365) (lf 101717107875993) (lf 13208400238713586106406) (lf 3457387)) (node (lf 4362280977) (lf 11953940565911115726914) (lf 1695919) (lf 105563317338136)) (node (lf 6862972516324592599178) (lf 12322848423038629232654) (lf 8389615723) (lf 16107462768))))) (node (node (node (node (node (lf 1204359) (lf 100067235512366) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 113813078204559) (lf 8255332411)) (node (node (lf 113811198697611) (lf 14631485530) (lf 113811198697611) (lf 113811198697611)) (lf 133603213615283) (lf 52233044189267) (lf 3522863)) (node (lf 50029859676187) (lf 106115288604825) (lf 127008828350631) (lf 3408241)) (node (lf 1368227) (lf 1630279) (lf 62129454063665) (lf 10201374744))) (node (node (node (lf 10134610055) (lf 12214362166) (lf 10134610055) (lf 10134610055)) (lf 97318524510375) (lf 16174948497) (lf 139104597410012)) (node (node (lf 1812127763) (lf 16107044965) (lf 1812127763) (lf 1812127763)) (lf 16443154611) (lf 1810525) (lf 3350935)) (node (lf 120407060603027) (lf 102816351084699) (lf 1117020816129196200) (lf 3506553)) (node (lf 30239724199943) (lf 14027399367) (lf 134706483585203) (lf 14362574876))) (node (node (node (lf 9597722763) (lf 128655343566906) (lf 9597722763) (lf 9597722763)) (lf 62126769446959) (lf 1089990970819895442) (lf 8658034753)) (node (node (lf 954862087519248530) (lf 138555109113976) (lf 954862087519248530) (lf 954862087519248530)) (lf 101717107957927) (lf 139103053652125) (lf 3457359)) (node (lf 86321998758028) (lf 4362592315) (lf 1941613) (lf 3539327)) (node (lf 3288670247) (lf 120410416439435) (lf 139104933028083) (lf 113260301500446))) (node (node (node (lf 25840603766799) (lf 1753155) (lf 25840603766799) (lf 25840603766799)) (lf 106114751733905) (lf 1761493) (lf 3490079)) (node (lf 100615985488007) (lf 66524816023605) (lf 827491) (lf 3359079)) (node (lf 10671538318) (lf 12953518256) (lf 1080994218401956012) (lf 131951059927056)) (node (lf 58827831877675) (lf 14027432077) (lf 66528440393833) (lf 12886237248)))) (node (node (node (node (lf 1335443) (lf 113261375242286) (lf 1335443) (lf 1335443)) (lf 11879686285) (lf 1712209) (lf 2072701)) (node (node (lf 7600842263877932630150) (lf 16107880560) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 133603213598867) (lf 104576584825608357357961290) (lf 3408183)) (node (lf 32437673615379) (lf 9150449853405433594024) (lf 66528037642343) (lf 3539313)) (node (lf 10773348927599370633250) (lf 12027736542807803314182) (lf 13577380161131920359472) (lf 133051108442136))) (node (node (node (lf 13355901063) (lf 126456051843126) (lf 13355901063) (lf 13355901063)) (lf 11879702695) (lf 12470404363979179180050) (lf 1056831)) (node (node (lf 5570256915) (lf 133056342933606) (lf 5570256915) (lf 5570256915)) (lf 1499191) (lf 14832853205) (lf 3522881)) (node (lf 102815008776339) (lf 12550750362) (lf 67627280850987) (lf 3375485)) (node (lf 100617059377319) (lf 15638077641) (lf 134156727763122) (lf 128653330300956))) (node (node (node (lf 13624270987) (lf 138550948364346) (lf 13624270987) (lf 13624270987)) (lf 62126769446929) (lf 1745107) (lf 3195139)) (node (lf 30238247673863) (lf 828762948696850582) (lf 6375989279) (lf 3342675)) (node (lf 120956816359564) (lf 4228341815) (lf 68726792478765) (lf 9663963152)) (node (lf 11879653543) (lf 1053962173263995018) (lf 139104933028021) (lf 126454441230366))) (node (node (node (lf 25840603750407) (lf 16107044931) (lf 25840603750407) (lf 25840603750407)) (lf 8855234388183685070992) (lf 2040023) (lf 3309861)) (node (lf 7895918115861830975622) (lf 94298575369917379513745432) (lf 1892455) (lf 3506535)) (node (lf 4362330141) (lf 12953518256) (lf 1974479) (lf 85772107743256)) (node (lf 102816082665643) (lf 8707854109071898132620) (lf 13872528070710259515448) (lf 1753251)))) (node (node (node (node (lf 2617368583) (lf 126455514972206) (lf 2617368583) (lf 2617368583)) (lf 26941189349415) (lf 14027448525) (lf 114852675792889672658419804)) (node (node (lf 114910844559503) (lf 14630559834) (lf 114910844559503) (lf 114910844559503)) (lf 1482805) (lf 121510733439131) (lf 3522871)) (node (lf 50031738740763) (lf 33539064487979) (lf 57731273269289) (lf 3473779)) (node (lf 1417385) (lf 127008023109831) (lf 1085497268139327664) (lf 10469269532))) (node (node (node (lf 92918464454791) (lf 136351656640566) (lf 92918464454791) (lf 92918464454791)) (lf 11745419407) (lf 118211795902611) (lf 974943)) (node (node (lf 12013723795) (lf 133056611369066) (lf 12013723795) (lf 12013723795)) (lf 30239992635415) (lf 139103053766869) (lf 3293509)) (node (lf 120409073901723) (lf 35738222026781) (lf 13355992207901063725098) (lf 3473789)) (node (lf 127005875364007) (lf 1663051) (lf 2007157) (lf 138548935098396))) (node (node (node (lf 86321394720907) (lf 119859653066816) (lf 86321394720907) (lf 86321394720907)) (lf 106114751783081) (lf 2007253) (lf 3416479)) (node (lf 87421443301511) (lf 100617260679318) (lf 63229100089443) (lf 3473755)) (node (lf 52228882915343) (lf 4228309023) (lf 110016824881924623227781164) (lf 102264245534736)) (node (lf 11879653513) (lf 7315497035) (lf 1135043461982617780) (lf 136350046027806))) (node (node (node (lf 113809185431691) (lf 14362984526) (lf 113809185431691) (lf 113809185431691)) (lf 32439284424723) (lf 16711868569) (lf 3309863)) (node (lf 10268893333) (lf 106115288719529) (lf 65427854876743) (lf 3359083)) (node (lf 1946361873) (lf 680003) (lf 1925295) (lf 95667712540696)) (node (lf 102816082649227) (lf 12322848423588720623686) (lf 16712016057) (lf 15435874339)))) (node (node (node (node (lf 9597689991) (lf 136351119769646) (lf 9597689991) (lf 9597689991)) (lf 11142112670088899674150) (lf 16174948557) (lf 139104597410012)) (node (node (lf 936845489248256140) (lf 133055537627226) (lf 936845489248256140) (lf 936845489248256140)) (lf 7852204085) (lf 990912328639266970) (lf 3440955)) (node (lf 87421711769739) (lf 94905178124558541550665770) (lf 108807751456828358694338600) (lf 3408249)) (node (lf 1368103) (lf 1035945575462789254) (lf 111830139851395719213367346) (lf 102265050841116))) (node (node (node (lf 900812294652559497) (lf 113262180548666) (lf 900812294652559497) (lf 900812294652559497)) (lf 62125695688749) (lf 133605092909203) (lf 8658067577)) (node (node (lf 14161436819) (lf 136355548954736) (lf 14161436819) (lf 14161436819)) (lf 93696104730989123407855654) (lf 14832803997) (lf 3342667)) (node (lf 8043492070650799079562) (lf 68723570860077) (lf 15906726059) (lf 3408255)) (node (lf 8486322024707362447522) (lf 113813212455051) (lf 64329148440629) (lf 100066161770526))) (node (node (node (lf 918828891648401546) (lf 133053792796736) (lf 918828891648401546) (lf 918828891648401546)) (lf 132504104607919) (lf 14430134471) (lf 3547567)) (node (lf 118209782161559) (lf 35737953558553) (lf 133606435250403) (lf 3514795)) (node (lf 87421510402190) (lf 4362575921) (lf 130307900154029) (lf 14362476560)) (node (lf 8560118009301034123400) (lf 15906480331) (lf 7986896999) (lf 12214255651))) (node (node (node (lf 96217938927759) (lf 131955220676686) (lf 96217938927759) (lf 96217938927759)) (lf 102816619602099) (lf 1646745) (lf 3408175)) (node (lf 12416393353) (lf 136901614297257) (lf 13208400238163494748198) (lf 3506539)) (node (lf 319523) (lf 1679561) (lf 1080992568866095278) (lf 10201096216)) (node (lf 8633859947400709554314) (lf 14027448523) (lf 8389615707) (lf 16241279011))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2326124824f1015 0x23243a982470eb1 0x232e1d683849193 0x163a466c5db09f1) (w 0x1cf437348cf9192 0x234e391868091a3 0x1aba46ac73d0d51 0x1c8c39046af8cbe)) (q (w 0x1c84391870891af 0x11d623a838491b3 0x1c7446dc73d0cf9 0xd2c1a4880691bb) (w 0x143c2ed85ea91bf 0x198439d863c91c3 0x196439085ee91c7 0x239e39e873a91cb))) (q (q (w 0x13e4474c8d10e39 0x23ae2ed850f11c2 0x59a476c73d0d35 0x196c37648ef81b6) (w 0x1c72479c4ff11e3 0x238431e88e791ce 0x19f247bc5db11eb 0xf1424e48d591aa)) (q (w 0x23ee1ed88ca91f3 0x1cec47ec73d0e09 0x19a632f866891ff 0x1c12480c1a9043d) (w 0x1d1431e490391b6 0x24160cf82d68e8b 0x202a483c0d702cd 0xd5c3e1490986a2)))) (q (q (q (w 0x182c421490b904a 0xd24411490d8c12 0x176c445490f868e 0x177441549119126) (w 0x177441749139126 0x178c45849158bb6 0x233a48ac915106e 0x7ac11048cf8a1e)) (q (w 0xd2c1a38808922f 0x19ac39586889233 0x5a213dc18f04f6 0xb8415f468981d6) (w 0x247619c83649237 0x247248fc2ab0bad 0xd44123821f11aa 0x170c19d86189243))) (q (q (w 0x146c2c549238c7e 0x23642c549258486 0x152428789278be2 0x24ae2ed863f1253) (w 0x1882496c2a30521 0x113c47d492f841a 0x128c25084d31263 0x24d6181819c9267)) (q (w 0x20aa49bc0db02c5 0x24e60b180d901b6 0x4249dc7ef0021 0x201c3f0893d8106) (w 0x1b1e38686c6927f 0x1a14364c6df0d91 0x250e32c86909283 0x251639887330d55))))) (q (q (q (q (w 0x424a3c34f0f81 0x1b424a4c1270256 0x13140a7494b8e7a 0x210c2ff884e929b) (w 0x1a8e32e86a2929f 0x198c4a8c7330d39 0x1a8e35186d88cc7 0x25263f189491085)) (q (w 0x4a43f9c7f30021 0x25264a4812d024a 0x424a9c94b0e5d 0x1f9c0084955900a) (w 0x25663f1801092af 0xdf44adc6550d71 0x10641c2495d8ce2 0x25863a0863c92bf))) (q (q (w 0x13044b1c41709a5 0x259623f847b070a 0x259e26084bd0709 0x18944b4c21106d9) (w 0x24d6183893492d7 0x21e2235c46b08e9 0x132c443447592ca 0x25be4b2887692db)) (q (w 0x1a0a4b8c4b31265 0x1ab411189738cb6 0x25de46d872e92eb 0x202a4bcc2d90585) (w 0xe124bdc8530afa 0x25fe429897d882e 0x260643b84cf0f91 0x4c44c1c1350021)))) (q (q (q (w 0x132c3f78887130b 0x262639e868c930f 0x12724c5c2710641 0x263625984d311f6) (w 0xe142e983e50c3d 0x163c32f870e931f 0x220c2ee88289323 0xd1c1a987c29327)) (q (w 0x1f863f08010932b 0x1a0c4cbc70d0e85 0x266611186838c7a 0x88c4cdc65f0d0d) (w 0x267e128836c933b 0x215441582e11125 0x268e25c83849343 0x199a4d2c7330e61))) (q (q (w 0x2140b2465d8cba 0x20e24d3c1330ccf 0x6724d4c82912ca 0x201441089ab84a2) (w 0xd541288808935b 0x1f8e3f18823126a 0x20824d7c5fb0c35 0x6724d6c9ad04ae)) (q (w 0x1acc1be49b18fde 0x6240c5832a8d67 0x20140ce49b3926a 0x11c42408912900b) (w 0x1efc2ee87d6936b 0x63c32a8670936f 0x19c61e384a28cab 0x5924dcc3490f7d)))))) (q (q (q (q (q (w 0x4cc40589bb8106 0x20ec412895706aa 0x26fe06a8162937b 0x20ec4de89c1825e) (w 0x20ec4e08956937b 0x26ae12b89aa9387 0x203a4e2c08512ad 0xb5a4e3c0850106)) (q (w 0x1fca4e4c1870316 0x272e09b8133025e 0x4cc4e6c08302d1 0x27164e28852939f) (w 0x1f824e8c3551015 0x4cc09789570692 0x4cc097801093a7 0x20942ee886093ab))) (q (q (w 0x12c05d801093af 0x3ac0b3816305a6 0x276e4a8868e93b3 0x16b24eec2c50642) (w 0x38c49e49df8b8e 0x58a49ec16302ca 0x1cf436049e18262 0x1b4e39986d293c7)) (q (w 0x21824f2c63f0fb1 0x224a4f3c6430c7e 0x192443049e98c8e 0x107c26949eb8c8a) (w 0x234e469869093db 0xf7426949ef8446 0x27ce132836c93e3 0x2434423860d1135)))) (q (q (q (w 0x1ef41a98808921b 0xd641a887c093eb 0xbe41b549f593ea 0x203c26787bc93ef) (w 0x1f24266888693f3 0x27f61e3849c93f7 0x27fe19c83370f6d 0x28063cd83431041)) (q (w 0x280e3e1834b0f79 0x280c1a683591015 0x1f5c26688a09407 0x281e28784fc940b) (w 0x28263eb84cf1105 0x42505c7dd0021 0x1fac0084a0d9392 0x1f5426b87d0941f))) (q (q (w 0x284e0c381c09423 0x1c2a50ac27f0655 0x1cf437b470b8cb6 0x17c250cc71d142f) (w 0x28762c48a1b91b2 0x287e1a081eb0645 0x28860cb819b0621 0x1a7c38ac7230e29)) (q (w 0x1bde47e86f69447 0x1aa4388c73d0e21 0x289e09b8162944b 0xca136c1d504d9) (w 0x38c0b14a298732 0x28b650b872e9457 0x1a3a517c7110e09 0xcaa518c7130e66))))) (q (q (q (q (w 0x28d60f08a3384e2 0x17c251bc12f02c5 0x38c0084a398e3a 0x143c50e4a3b81d2) (w 0x260a50ec62d0a92 0x59c0b280b501d2 0x28f6151832c9307 0x1cba4f0c0e313c1)) (q (w 0x234c1124a3f9312 0x19ac395864a9483 0x1d82521c18f0006 0x291609b89cb00f2) (w 0x1f5a523c0b702c5 0x1ccc3894a498b72 0x2936388871c9497 0x28c41604a4f8b3e))) (q (q (w 0x294631d86330b3e 0x58a529c0c902c5 0x295e0988a5581c2 0x18cc2cf8a310589) (w 0x1ccc3744a318c76 0x29243ec47138e26 0x193432580029493 0x193647287348c97)) (q (w 0xb0252cc12302c9 0x1c7413886610d1a 0x29764d2870694b7 0x19fa52fc5b90b41) (w 0x298e34e8a618e66 0x299616f82e10f21 0x299e42681eb103d 0x29a601380b50021)))) (q (q (q (w 0x18ec31982790649 0x29b60d4822494d7 0x29ac32fc65f0d49 0x3a40b34a6f8e72) (w 0x29ce172878494e3 0x138a53ac1a909fd 0x23b439744e3831a 0x59a53cc32114ef)) (q (w 0x143c2f84a7b8116 0x1b0647e86c094fb 0x163a47ec5b70c3d 0x276c15f4a1b9436) (w 0x2a06172878294ff 0x17c2541c2790b45 0x12dc4d14a8591ba 0x29b2543c49d1347))) (q (q (w 0x115c2e94a898c76 0x2a3612f87d29517 0x188a547c497065d 0x4e42504a918b6e) (w 0x2a564ed831e9527 0x1a8454bc70d0df9 0x9e41904a998a72 0x2a760f585369537)) (q (w 0x1a3c54fc7330df1 0x151c2db86209543 0x2a9617b83689547 0x422cac5950acd) (w 0x1892553c0d701aa 0x197c18f4aa98a8e 0x240e48182209557 0xafa37cca610df1))))))) (q (q (q (q (q (q (w 0x116c3124a618352 0x2abe0818162955b 0x2212558c5b70bdd 0x2345054ab38b72) (w 0x22c4834ab58116 0x206c1228766920f 0x29f255bc215048e 0x187253ec6370c5a)) (q (w 0x4d44ab4ab98a92 0x2aee24e84a3017a 0x218255ec5d70b59 0x15e40e24abf85ca) (w 0x119c1c24ac18afa 0x2b1623283911587 0xf1c1de8011087a 0x2b1e3e184cd10ae))) (q (q (w 0x255c26683c710ad 0x2b2607580e50f86 0x3ac565c98502c5 0x133c26587c310ae) (w 0x21543f38853159b 0x14c05e8010959f 0x2b14227838495a3 0x2b442324ad388da)) (q (w 0x2b1c0b38163080e 0x21543f38acf1592 0x2b1e47d84d2880f 0x11b41c28ac987ba) (w 0x21540188465089e 0x1f0a203c407005a 0xeb44bf4acf82ce 0x101c1f8840d15a3)))) (q (q (q (w 0xc4232844f0052 0x2b3a56ac02d10aa 0x2b664298ad7899e 0x2b56014802d15aa) (w 0x163256dc43b0949 0x1f9c5664add8a92 0x1baa566cad510aa 0x3ac0b14adf8e46)) (q (w 0xb4a571c85515c3 0x2ec572ca1303a2 0x3ac42989c5011a 0x11941cb8ae302ce) (w 0x3ac566885315aa 0x27140b34ae390aa 0x2b3456a8ae3017a 0x702573c85501d6))) (q (q (w 0x2fc16981d10af2 0x2b9c0b489c5011a 0x21543f380eb15c6 0x2b8e566885315aa) (w 0x12c4573c46d0709 0x2bae21984a315d3 0x2bac025845f0819 0x10f4219895715a2)) (q (w 0xe441c24aeb90a6 0x27f402584b1081a 0x12c41c24391894a 0x2bbe25884d295db) (w 0xe4400880e5158a 0x119c568439188ce 0x215c575839115e3 0x214c57187c3099a))))) (q (q (q (q (w 0x1f9c2038ad5159a 0xd043d0439190aa 0x2b36257849c880f 0x2b56016803108c9) (w 0xeb4571c4550709 0x15f40e24aeb87c6 0xa4018840c838b 0x2bd6014898295e7)) (q (w 0x2716429808b1389 0x71257bc46710a9 0x214c568857915e6 0x71657b83910fce) (w 0x1f0c57b8ae91575 0x7142658857099e 0x1f0c42b8af510aa 0x1f9c0e284cf0996))) (q (q (w 0xea41ce41c590aa 0x714284840515d3 0xef41c244058062 0x1f0c267885308ce) (w 0x215421e846501c6 0x214a202c405038a 0x215c2658ac19582 0x1f9c0088391080a)) (q (w 0x2152202c85508da 0xf0c5614af588da 0x2bd442a84cb10ae 0x1f9c56081c5080a) (w 0x24c456a44058722 0x24c620281c510aa 0x87c27d852d0b15 0x19f437387091583)))) (q (q (q (w 0x1c7439086610cb2 0xb9428788c914fa 0xf843be8861013a 0x73c569847108de) (w 0x21640df885d10b6 0x25ec2be856f0aea 0x18b41f889310af2 0x67c3f3863b0c6e)) (q (w 0x7141c8882510aa 0x1014011802d0052 0x1f0c4c188568047 0x8c42984cf0996) (w 0x1f9c42a84050052 0x215c2668ace8047 0x6fe22b8384813b 0x2b9a0e2c46510a9))) (q (q (w 0xb54412439188ce 0x1192202c2d905ca 0x2b1442a46e78732 0x2b6404e849b077a) (w 0x5860b087c2813b 0x28a2498c09d099e 0x10f41c289570766 0x2b141de83c70866)) (q (w 0x24c442983bd0046 0x260e469821e9263 0x11f41c24acf8586 0x215256cc44f15a7) (w 0x13340b049319262 0x27604e893110ae 0x2720b0ca4d0bdd 0x29742c549318812)))))) (q (q (q (q (q (w 0x65c1894ae78c3a 0x16e430f886295eb 0x126c0b14af78b6e 0x215c26787c308ca) (w 0x24c442988550996 0x2bee1ed84d295f3 0x1f9c57c802b1595 0x215c26787c3013a)) (q (w 0x27649888530996 0x1682498cad715a1 0x2b2e2dc85ef149a 0x138a498c93109a5) (w 0x216c56bc5450ae6 0x17ba57cc1e103d6 0x19f4330871d15ee 0x202c4648af90442))) (q (q (w 0x4dc04484051076 0x18dc31684a31576 0x217c04e80230c76 0x133c42e87c300c6) (w 0x2b4420f83e50842 0x1df421d893109a6 0xe44237886108e2 0x24c642a84650866)) (q (w 0x103455dc4170721 0x29f447484fa95ef 0x218417281a90a1e 0x11bc41284d70efa) (w 0xb5c42e885b08e2 0x15e442c856f0aea 0x18dc05f843f10be 0x23440589c50046)))) (q (q (q (w 0x214c04e885515ee 0x215c26687c30996 0x24c642a84651262 0xeb457cc4510709) (w 0x2bf649883e308ca 0x24ac3e180811191 0x215c4318405099a 0x12c4260877d10c2)) (q (w 0x216c1c8847108de 0x15f42b7857510ba 0x2bf4206857910b2 0x24c404e802310a6) (w 0x2bf625883908047 0x24c401184cb10ae 0xea41c2402390aa 0x215c01184af0962))) (q (q (w 0x87c27985349263 0x1c1433f86fd0b16 0x1a8433086570cb6 0x1524191869b0d3a) (w 0x18ec319862d0682 0x24c42694aff83d6 0x2bb62578aec9263 0x58a4cec99d0e51)) (q (w 0x102c4294b01817a 0x2c0e49884cb0046 0x2c1616b80bb02c5 0x13343e18b0302cd) (w 0xcb441d49319262 0x100620081669607 0x132c26688530f86 0x10040114b0790ae))))) (q (q (q (q (w 0x59a200c8531262 0x8c3f389850056 0x2c2620084cb10ae 0x2154584845f093d) (w 0x27420084cb10ae 0x10cc562409d8046 0x215c4298ad1082e 0x1f0c42a84cd099e)) (q (w 0x2c1a04ec931013a 0x2741f18385095e 0x8e0118931074e 0xcc204ec13502c9) (w 0x276c160440184e2 0x2b6c02781649263 0x25fc1de840c95a3 0xbc23684670722))) (q (q (w 0x1f9c53480b512ae 0xef41c8497f90a6 0x214c4bf849f14d3 0x1f9c51d87c3099e) (w 0xe424bfcafd0046 0x25fc57e849f0786 0x2c1c029849c960f 0x8a4bfcafd12fe)) (q (w 0x1c124bfc97f08c2 0x1bb45604b079312 0x196432d87050d02 0x1a3434886930cc2) (w 0x18b4172850f0586 0x196e0d4863b0c6e 0x118c1c883bf0819 0x27143f38a3b10a6)))) (q (q (q (w 0x13343e180e30996 0x2bc4011897f10ae 0x8e4bf88570996 0x14da346c2490cb5) (w 0x8c42a47e7952e 0x12c44af840c8047 0x257e252849d02ba 0x257a4bec41912f9)) (q (w 0x134c25883850752 0x240c2c6495f92fa 0x257e566895e92ff 0x64c1b6856f04dd) (w 0x18724c2c9850322 0x7ac2a4822112ee 0x25de31d86330c5a 0x22c04680811309))) (q (q (w 0x257e4af816702c6 0x261620e80810819 0x18ec0d4899d14f9 0x1a1e4c88686933b) (w 0xb5a4c8c1d11425 0x58c05d8ac195ca 0x1dd40084acd81c2 0x2bc611d836e8eeb)) (q (w 0x1ff43fd83110cb6 0x17940c881950ff2 0x2c2423788029613 0x282c3ba87e10022) (w 0x15e42be856f0aea 0x3243f984cb141e 0x2c2607180db01d6 0x2bda585c97d0819)))))))) (q (q (q (q (q (q (q (w 0x2140b2805308c6 0x1ea40bb8760961b 0x2c462658b0f8f0a 0x21f450e86251109) (w 0x18dc2bd857710f6 0x220c1c283e5081e 0x29ac13c89309627 0x175a498c63b0c6e)) (q (w 0x2c5614885af0c4a 0x6640cd826f06d9 0x16e451f89ae962f 0x221416084ab0682) (w 0x2c54440898f04f2 0x21fc1728b13162e 0x20a43c088830f4a 0x47c5888879107e))) (q (q (w 0x18ec31b862d13aa 0x263e1c283e5001a 0x7ac58a89311101 0x28fe414883f021a) (w 0x2c4e330872f0c39 0x15cc43e832f147d 0x924172899d10f6 0x1d7444187a510fe)) (q (w 0x21e44e388290f02 0x271e0268063001a 0x271a51fc7050b19 0x2c5c06281491622) (w 0x263c1f38165127a 0x13441f28421083e 0x38c06d80eb0192 0x2c341c2846f001a)))) (q (q (q (w 0x24f62368b0908ce 0x27c133803d0135 0x234c161498f80ea 0x1d740bb87a491a7) (w 0x263c4e3cb110f02 0x24f426984c307d6 0x36c233846d070a 0x24c249ecb09161a)) (q (w 0x220441f82e503d6 0x1e04441887d101e 0x24b41b54b099052 0x15ec2bb84e0961b) (w 0x9cc13b8a429623 0xaac0ea819c962b 0x2c661b6836b1442 0x2c6e44184cb1141))) (q (q (w 0x4249ec4611279 0x8c41b641918322 0x108458fc08f163b 0x2c8602584030722) (w 0x2c8e3f984cb141d 0xd044d78a77063d 0x1ea42dc827903d6 0x204c421889b1146)) (q (w 0x18cc316882d113e 0x29bc4d74b258c76 0x20fc2dc81eb0682 0x203c43e88850f4a) (w 0x2c9426588291102 0x11942d7839d0ae6 0x2f409780bb1632 0x130c58e8b23001e))))) (q (q (q (q (w 0x18b458d839112ce 0x134c253804b0206 0x58c590846d08e2 0x26721cec93d02ce) (w 0x1fe43fe82e50492 0x1f8450588030ea2 0x119405e80110eea 0x15f42b780810816)) (q (w 0x18c238839d0af2 0x24f40b381630096 0x142411b8a12873b 0x2ec17b846505ae) (w 0x28344e489d9017a 0x27260b381630096 0x24f44e4846f0739 0x108458f8166873b))) (q (q (w 0x134c1c8897d08c2 0x24f62198135092e 0xdb41b581d50621 0x29be21183849393) (w 0xe7449e846102c5 0x2c7e03a8164927b 0x2b0a590cafd0739 0x127426983db075a)) (q (w 0xe761ce893d1642 0x2c5c4e4829505ad 0x125c2698391083e 0x11bc0b181370876) (w 0x53c0a0493d88e2 0x20a2561c2d70516 0x1e12590c82d0996 0x16b2592c7810996)))) (q (q (q (w 0x2b0c4e44b2789aa 0xf9c20f8b17018a 0x11bc0b1800509a6 0x24f41c8844f088e) (w 0x224014807908ca 0xac23880070012 0x2b0e1ce80e902ce 0x271a594c28b05ad)) (q (w 0x24f41c88ac30986 0x1e4015846508e2 0x59c04580890052 0xe74003800901d2) (w 0xdfc1c18482873b 0x271e4b68876927b 0x271c042808b1275 0x10641d4840c9587))) (q (q (w 0x115c2b3861e9657 0x259c4b58417070a 0x1d7c1248aff112a 0x2cac1cf8985081a) (w 0x14c08f88410f4e 0x594081801113aa 0x15d444687ef1586 0x15e4445857d1022)) (q (w 0xe744e3856f111e 0x1a3423c88929657 0x2614206875f12fa 0xffc4f84b2d938e) (w 0x2cb44f8c575079e 0x39c06b882b0f06 0x223c5958005005e 0x15e444688111116)))))) (q (q (q (q (q (w 0x271c2ba856f0afa 0xe7456181670192 0xb6428685f89587 0x175416184fb1657) (w 0x19644b386910dd6 0x88c449868108fa 0x2244124868d09ae 0x1e0c2da8b170ebe)) (q (w 0x35405b80630102 0x58c0b280c90172 0x3c270863b0c6e 0x15d444684d308aa) (w 0x222c0d4856f111e 0x1c566882b1022 0x271c2be8ac30af2 0x298c53545d5873a))) (q (q (w 0x18c0f58891044a 0x2ec0b388410b6a 0x40c05a80bd025e 0x204444581a90baa) (w 0x3c270863b111a 0x1c566882b0aea 0x271c2be8ac30af2 0x2d40b345d5873a)) (q (w 0x1754201865982ca 0x17561ce89c71586 0x2672346c4250709 0x20ac3c1889305ca) (w 0x8ec408888b111e 0x27240cd80610146 0x1a341c2847d0766 0x15cc2bb856b011e)))) (q (q (q (w 0x102425784b5079a 0x18c25284a107ba 0x59405c80e101aa 0x1c005813102c6) (w 0x2b1a348c5d5073a 0x9c49d499d8702 0x13c4ce849902c6 0x26761ce86910baa)) (q (w 0xdaa535c28b0661 0x2cb60ce8ac385ee 0x66417881c105a1 0x25764ae818e8383) (w 0x68c2a985c30b82 0x1cc4111861d0c36 0x1c1c33086570cfa 0x18b4287858f0e0a))) (q (q (w 0x2b620d1c63b0c66 0x15cc4454ad986fe 0x68c598c88d165f 0x2224124841512ee) (w 0x13820d1c7ed10ce 0x68c447856b0ada 0x175c1b582c90b5a 0xe841c08b2d0406)) (q (w 0x1e9c42083410fde 0x7020d1c893112a 0x68c1418b170ada 0x11fc0788a6b15b2) (w 0x1d402688110ebe 0x1fbc43b893b0106 0x129c25a84b3088a 0x58c49984a5004e))))) (q (q (q (q (w 0xe7403186910baa 0x25fa0d1c99d0702 0x15240f58249082a 0x15cc2b6888d111e) (w 0x20aa0e0c63b0c5a 0xc840d4827105ae 0x198433e869b0446 0x1054287858f0e0a)) (q (w 0x18ec319862d0492 0x151c11d85968cfb 0x1cbc33f861d0442 0x1a6c34e86610cae) (w 0x7ac25383b10646 0x15ac211888d09a6 0x195e31d86330c5a 0x223c33e847d1125))) (q (q (w 0x1d7c0e0888b0cae 0xa403c83411022 0x1e9c44a88410112 0x1a441ce88771276) (w 0x57409a810300c6 0x17540d18123026e 0x195e1d684d28347 0x68e2ea81a30966)) (q (w 0xe14330c4570c3d 0x4022c8c41f0b22 0x11142e3893d126a 0xf944c680c70c3e) (w 0x7c58b84290706 0x1fbc49d808900f2 0x4d40ae81230b22 0x12cc4b584d31266)))) (q (q (q (w 0x68c1ce86910baa 0x12040bb8782818f 0x40c447867d1126 0x222c3d383411266) (w 0x2104408875f0382 0x127233ec877112a 0x15ac1c283cd089e 0x1e433e469b883e)) (q (w 0x1a4449d80890052 0x4dc0ae80c700c6 0x24cc09a869b0246 0x17541ce81a309a6) (w 0x31e2ea81a315da 0x62c0c6847d1579 0x12cc2588011070a 0x257c269844f088a))) (q (q (w 0x100c042808b162e 0x15f42b780810812 0x1a442ea839d018e 0x126424b895e818f) (w 0x257c227897c82bb 0x5940ae84d307fe 0x1e020aec5d5018e 0x283c3d280d702ee)) (q (w 0x88c16c88d28347 0x20ac44581a906d6 0x225442080e70382 0x9240d1898700d6) (w 0x1d7c064863b0c6e 0x26ac1b741a3911e 0x24f42d685c90bea 0x39c06b8b11161a))))))) (q (q (q (q (q (q (w 0x100e50787eb0383 0x100c4c387ef0381 0x59409b813502ce 0xe143488445018e) (w 0x134c1d685d5089e 0x1faa0e0c39d02ba 0x100e55380d7130e 0x68c204c5c70c3d)) (q (w 0x127422281c11022 0x10841f283db127a 0x48c09b86910706 0x100c26983ad0d36) (w 0x59c2ea813502ba 0x68e1ce80c702ca 0x20ac13c81a913b9 0x222c44880e70682))) (q (q (w 0x261c3d388951082 0x40c31d86370c66 0x187c43b81c18192 0x150429e88110b56) (w 0x12741e685730aee 0x68c1c2844f08ae 0x4d40b384d3075a 0x31c0b28123026e)) (q (w 0x68e1ce815d0baa 0x21ec2b9847d1611 0x20a413c89dd0352 0x39c06b83850682) (w 0x20fc3d288851102 0x18ec31b8633141e 0x4dc09a81030d22 0x59c06481650246)))) (q (q (q (w 0x12cc257815d018e 0x8542ea81a30962 0x13941d8850a8807 0xb40178573070a) (w 0x100c4c381c10fde 0x594091813702ce 0x12cc257839d018e 0x7062ea81a30962)) (q (w 0x2c342d7847d1631 0x100e07380d7070a 0x59c34889870fde 0x12c4257839d026e) (w 0x5942ea81a3092e 0x100a29ec1c1018e 0x70429e8a0f0fd6 0x59c09b81350d22))) (q (q (w 0x125c25884af02ba 0x31c0b285d50346 0x2c4458685b48383 0x283c3f5840381ce) (w 0x261c3f784028a7b 0x9e453c44038a7a 0x1524415853d8c3a 0x210444880e70682)) (q (w 0x18b44c387a7112a 0x1506081863b0c66 0xd042a4853d1051 0x1e94442888101ce) (w 0x100c2a08a0f107e 0x15c42bb888f111a 0x12cc24b81c11022 0x48c0ae81a3094e))))) (q (q (q (q (w 0x59c0818135026e 0x175434880c702ca 0x18ec319862d073a 0x221c08687a6818f) (w 0x68e05c80f082bb 0xcb20e0c08502cd 0x116c2d5439d8516 0x12c0148a0a8807)) (q (w 0x14f60b181670176 0x11922a0c4b30c45 0x3b400845c98752 0xf7425045d581ca) (w 0xa2c2da467d894a 0xa0614082d28d23 0x17ba34dc42109a5 0x16e434ec63d11ce))) (q (q (w 0x1b4c39f47eb8bb2 0x234e31e848f0fdf 0x128424e80530799 0xa9c2d385d2926b) (w 0x25de1f4856892bf 0x1b424bfc1370659 0x14ca368c48f1626 0xf24cec5fd0a92)) (q (w 0x764012c0250756 0x11fc23d83848757 0x29e623c8ad29357 0x124a537c41f14dd) (w 0x2a9e30483b9020e 0x1bf637e870d0dad 0x1dba386c2a70655 0xf2569c74902da)))) (q (q (q (w 0x2b66051809f003e 0x1c62584c39708c9 0x2c4e36c859d0dbe 0x16b258cc08102cd) (w 0x4840b24b2d8516 0x2cd603a815e9667 0x284a59bc1fb14d5 0x1cfc31e4b39839e)) (q (w 0x6c417e82d49677 0x1cc4399873e967b 0x185c399c63d0e63 0x1ae635c837c8e7f) (w 0x186259fc213029d 0xd5c4034b418e5e 0x2d1607581669687 0x233431e89970dd9))) (q (q (w 0x17c2376c81b0a1e 0x206c28788cd11d2 0x251430e4997902e 0x115c29d85aa928b) (w 0x18f4398861c8a77 0x2d2632f8746968f 0x1a5a5a5c63d064a 0xb043a386978d62)) (q (w 0xd043cd4b4d8c7a 0x2d1e1a08b46969f 0x1cc631e87310c31 0x202a5a8c3410641) (w 0xb641b74b5391be 0x2d5e0ed836e96ab 0x2d661a0832b1011 0x134a5adc40f09a5)))))) (q (q (q (q (q (w 0x2d7e1f48b5d87ca 0x284a29dc53b070a 0xb441698b61805a 0xd5c145880696c7) (w 0x6645b04b6593ea 0x20425b0c2d105a6 0x2da61c28b67886a 0x134a5b5c43b1021)) (q (w 0x23fc31e4b6d87d2 0x14ec5af8b6891ff 0xd5c1ce88068a77 0x23325afc7bd13ea) (w 0xbdc1684b698a1e 0x2dc60bb875296df 0xc92058c0b10921 0x259c2044b73822e))) (q (q (w 0x12725bac6411042 0x204c5bbc3c10962 0x2dee0e9852496f3 0xb4a5bec46f1021) (w 0x7ec2d785d5123e 0xdf22eac9f50516 0xbac3bb4b7f8d6e 0x17fc266863c9703)) (q (w 0x2e0c47385f09707 0x16aa473c35705ca 0x23342db8b8589aa 0x1c8c38e86eb11c2) (w 0x191439d87410e7a 0x175c2d748cd8a1e 0x17544fa8a150516 0x1f743de88e7100e)))) (q (q (q (w 0x175a2eac60f103e 0x2e1e2d585b5054e 0x27640758ad505a9 0xb6417285d5100e) (w 0x1f7446689970c7a 0x207c28785db0c8a 0x2e1c26a88171036 0x19e2466c5ff0c1e)) (q (w 0x6ac4adc37d12b6 0x17c427d85c105da 0x1c8c38e86eb11c2 0x2e0c39d87410e7a) (w 0x20343de85d511ce 0x176c32288150fb6 0x2e1c26a881f0a1e 0x7ec19745d58c1e))) (q (q (w 0x18f41a7880913aa 0x17c439087230e82 0x28ec075880705ca 0xe2c23285d501d2) (w 0x132c46683870712 0x176c32287dd0bfe 0x205c40d881f0a1e 0x203c238877716f2)) (q (w 0x2df41c283d10aea 0x259c31245d59022 0x1754410853b119b 0x1b7c36c45d58ad6) (w 0x275609d84a4932f 0x206a4eccb490c79 0x176c37648f591ea 0x176c47a46ed902e))))) (q (q (q (q (w 0x119c2ea48f5902e 0x28ee29e82d48bab 0x1ef22eac5d51021 0xd3c4044b4996ca) (w 0x246414588de96cb 0x27664ec832096f3 0x187a5a1cb430f79 0x12425c1c5cb097a)) (q (w 0x134a3f7c63d0fde 0x4841964b8988aa 0x17c415a84fa9717 0x187a15ac6ef0e4e) (w 0x15cc2ea461f92ce 0x201a393cb670bab 0xa436f82d7056a 0x4fc24881670db2))) (q (q (w 0x4440985db0206 0x58c5af42b58fba 0x15ac40d850f056a 0x15d440788130996) (w 0x1b6619589f4856b 0x58c36fc04b02cd 0xad25c6c6d916bf 0x20245c5879b0956)) (q (w 0xa416b8807069e 0x15ac40d864102ce 0x1f7400888130bfe 0x16a426a842b0db2) (w 0x169430f88210a86 0x1754230843f0a76 0xb9433b81aa856b 0x17c427d86dd05da)))) (q (q (q (w 0xdf438e86eb0d6e 0x1d042e0873d0e46 0x18f447a83890e76 0x11c43bb82b50dda) (w 0x1f6c40680110026 0x143c2ed88150fba 0x132c1c283d1102e 0x204421f8575101e)) (q (w 0x190439388130bfe 0x14ec2d2861f1042 0x175426a856b1036 0xb941698806856b) (w 0x1cf438e85f105b2 0x1ddc5c6863d0e76 0x204415a846108e2 0x203c40984cb0bfe))) (q (q (w 0x19042a185a90aea 0x17542d2861f1042 0x206c28785db0a76 0x17545b588170ad6) (w 0xbb65be881e856b 0x2b242a242b5856a 0x10d41c282b50a76 0x5022d2c5d51022)) (q (w 0x19de5af8163064e 0x1ef45a481070fdd 0x207c2ed84610cee 0x10fc40b842b08de) (w 0x17fc261879b094e 0x10d41c284c11042 0xb4c5a946b79026 0x207c48f88f506d6))))))))) (q (q (q (q (q (q (q (q (w 0x16b42db846108de 0x130441085ff0d6e 0x204c26582b50ad6 0x10d41c28575101e) (w 0x1ade2d285d51022 0x31436cc3e7029d 0x1a6c58b84d30cee 0x19de5a48b791016)) (q (w 0x105418f86110b11 0x1a6c14587531012 0x1a942f882e5100e 0x1cf435887050e3a) (w 0x18f447a873b0e8e 0x118423887770cee 0x207c2ff85db0a1e 0x169c30f846f1042))) (q (q (w 0x132c40d881704e2 0x10d41c2843f1026 0x8ec1b6461183c2 0x10842c788cf0cef) (w 0x207c28784d3081e 0x1c8c38488171036 0x11bc40f88e10e42 0x205c2db856b1036)) (q (w 0x169435b86110b5a 0x14ec4088435070a 0x15d4407856b0baa 0xad62ea8b6b056a) (w 0x16965ba8645103d 0x14ec2b5881b056a 0x13860c684e0856b 0x6f214ac18b0529)))) (q (q (q (w 0x63427241bd830e 0xa4e0c5829289cb 0x8020fec18903f9 0x6240ff42018312) (w 0x70e0c381c283ff 0x24b2148c18b0521 0x21455a453b8316 0x18460c68b108bab)) (q (w 0x248a352c64511c1 0xdcc1c746b18c02 0xeee1ba83ba871f 0x147a0f6c18103d9) (w 0x13a4290451f89d2 0x171627685c48a43 0x6aa13ec18304f9 0x13ac2ab41ab82fe))) (q (q (w 0x10be1bb842e8aaf 0x6b2218c3770861 0xdcc1c641ad82fe 0x136e0c284da871b) (w 0x137226cc18509b1 0x37459e44dd830a 0x1bae32289248d6f 0x23aa376c3471239)) (q (w 0xd2448d47218c8a 0x1c9e17c87e28e47 0x9ea39dc18b1619 0xbac202427b8306) (w 0x1cf62f08a30880b 0x287a3a0c5e114a1 0x192449047dd8c02 0x23864de890a8fc7))))) (q (q (q (q (w 0x2872475c34f13b9 0x13442c8491b8c6e 0x1b462ff86d08b23 0xa328c6510005) (w 0x193c00146538ca6 0x193e335818e8007 0x63a335c66d031d 0x1ad41be418f8cde)) (q (w 0x19b63a3863c86fb 0x1b8231ec7430c79 0x1cac339466f8e56 0xe39680028ce7) (w 0xdf2335c72d0cd5 0x1b74366437d8e5a 0x194636e86508d6b 0x19e2366c6dd16fd))) (q (q (w 0x1a9c32946798d4e 0x61e0c380108ca7 0x420cac1950021 0x624008418d831a) (w 0x62e0c580108313 0x420c9c1930021 0x1fd400846a78fd2 0x1b863dd80108dbb)) (q (w 0x42395c7f90021 0x1ff4008472d9002 0x1d1e3cc80108e87 0x423ccc8030021) (w 0x1d4400847bb8ff6 0x26004819c8023 0x672006c00d0339 0xde426d400f801e)))) (q (q (q (w 0x13661bc84d8833b 0x67226dc37909b9 0x139c26c419d89ce 0x136e27384da89b3) (w 0x165226ec45312bd 0x190c376459587ca 0x1c8e2ee87228ddb 0x233a3a8c3510fb9)) (q (w 0x108c2c847dd8c8a 0x1fa601481668b23 0x1f7620784210fb9 0x208215ac5730569) (w 0x16242a385490c3e 0x1fd615a88190a1e 0x201a3fcc6d30d85 0x1fee1a7880b05f6))) (q (q (w 0x16aa3fec10d16a1 0x115c400c2b509c2 0x200e1c28b67070a 0x2722467c0bf0b59) (w 0x130c0a082870516 0x17542bf841f09a6 0x59c5af81631016 0x11c42d68b4916f2)) (q (w 0x1384467844308c2 0xa416b491d8706 0x200c48e88009243 0x240c5491d856a) (w 0x233c2214923801a 0x249623788cf8b56 0xe0c15a84e1123a 0x1fd440d491d9006)))))) (q (q (q (q (q (w 0x130c269840f083e 0x1c2c4a887fd0f36 0x2064304863d1676 0x134a3fac5db056a) (w 0x40c20f8491094e 0x1ef428781631036 0x265c38e80cd0be2 0x176c3a288e3169a)) (q (w 0x27c457b492d85ca 0x203c3de81c10baa 0x257e40984cb099a 0x9c4145892d100d) (w 0x13045ae861e925b 0x24b440487f51042 0x11c4230877712be 0x2064409860908be))) (q (q (w 0x110c138842b056a 0x13842d68383017e 0x205c48e8803056a 0x1fd65be881f1002) (w 0x208440d85610c3d 0x1fd4176863f0c8a 0x105c2bf461f9006 0x200626987f5883e)) (q (w 0x105c47a84cb101d 0x130440048f5883e 0x200c1c184e1170e 0x14544ae4801856a) (w 0x2df4400491d8a26 0xb440738b389003 0x202c403836f05a6 0x202448c89f5069e)))) (q (q (q (w 0x130c5a7861a925b 0x1440ff49bd894e 0xcb4195819b13bb 0xb5a50ec9670bae) (w 0x2e45604a1f9322 0x247c4964a31800e 0x29462698967143a 0x24b455ac0bd0659)) (q (w 0x294423785f50886 0x200c1c182b50fea 0x1fd630f88010b4e 0x1632496c8e30d51) (w 0xad450e4a5191fe 0x200426985a70706 0x16dc3fa881f11ea 0xad440c86090c3e))) (q (q (w 0x257a564c8031026 0x204421f845f08c2 0x20844de872f11c6 0x2064409860912ce) (w 0x2b2440484d3056a 0x205c40f85db11ea 0x206440986091006 0x187c40085b7056a)) (q (w 0x27b230fcb7d0fea 0x208440d87f58982 0x200c40f863f0c8a 0x1944345480196fa) (w 0x187e400861e902f 0x2dac2588afb0939 0x206a30fc8030c3e 0x20061f2841f0b4a))))) (q (q (q (q (w 0x1b5416c88d70be1 0x200e081849306d6 0x16d2201c4510805 0x110a47ac5ad08a6) (w 0x2d244fa85b5156a 0x18c081816492bf 0x1c1c33b858c937b 0x1c1e2a4899d153e)) (q (w 0x2b261c284671021 0x206c4ce8a970c79 0x106c2694af79032 0x18645c58a0095f7) (w 0x246439b85af0b6e 0x2bdc54b8b791406 0x15242fe880b133a 0x2bde40d88191042))) (q (q (w 0x43430e89530925 0x61a4a9c3410956 0xb5c025811d0376 0x522586c16702c6) (w 0x2c4608f8165008e 0x2ce628d851912b9 0x135455386fd1339 0x2cf63698b3a8dfb)) (q (w 0x2e125a7c4ab154d 0x1bf44af4b518856 0x20641dc84850f7a 0x285c26a85328dfb) (w 0x1874215872f170e 0x129c2618a010da2 0x257e30786090706 0x784403828b16b1)))) (q (q (q (w 0x2e42214a018c3a 0x16b426a899c96a7 0x11bc36b8a1d152e 0x1ef45a486fd154e) (w 0x129c15a88190772 0x282c58f8b708dfb 0x5940b1802701c6 0x287630484930206)) (q (w 0x1b3432a851d1005 0x1b8c372832f0a3b 0x7841a282a10b82 0x14dc30e8617033a) (w 0x252c54b872f133a 0x1ddc4058a1d0dae 0x11bc238881f12be 0x254c40486fd1022))) (q (q (w 0x205425384c30f36 0x13bc2cc87db101a 0x182456483d10706 0xee431c881b0a92) (w 0x206430f8579101e 0x78419546fd856a 0xfe43618a9f0a6e 0x1a6c3a9841500d2)) (q (w 0x18243de8b4913ea 0x2bda401c3b90a92 0x103c5c384d50e0e 0x120c4e084d30886) (w 0x2b241c182b51032 0x1c1e31c881b0c1e 0x202a4afc4ab1439 0x1b8c372832f0a3a))))))) (q (q (q (q (q (q (w 0xd0c1a282a10b82 0x187430b819d03c2 0x2a5c397899d0a6e 0x1ddc4af86d71296) (w 0x20442378471103e 0x205425589531012 0x13bc2cc87db101a 0x18e42a4860907a2)) (q (w 0x203c37e88030772 0x2b2440d861f0af2 0x2c32150c2b51032 0x201c17c80d91476) (w 0x202448c834f1016 0x2b241c184830e0e 0x6ec16a451d8c3e 0x202c40382fb01ce))) (q (q (w 0x202448c8a0b069e 0x534090811f023a 0xb540ed85288e0f 0x119429e85a90a16) (w 0xe6c0748807161a 0x4744048a0b069e 0x14740a68121023e 0x1e6c26983e70e0e)) (q (w 0xee437e88030542 0x187c40c8579101e 0xad440d84851592 0x67432986e48543) (w 0x14f6261869a8a3b 0x1e6c29e81710ea5 0x2044238877702d6 0x1c1e02681fe8dfb)))) (q (q (q (w 0x1cbc29b85dd1401 0x1b4c4a58a971676 0x207c3bb8a1d0dae 0x2024408846f08e2) (w 0x152430484ab12a6 0x1ef440c83b91036 0xad456482a10dfa 0xfe43fc84948543)) (q (w 0x59c23280630856 0x474505839b01d2 0x20440a68103023e 0x130c5ad84d307ce) (w 0x1bf43de82a10f36 0xee43048ac90c3e 0x203a150c2b51032 0x187c15082b58af2))) (q (q (w 0xa842b6861e8543 0x3c0048a0a8543 0x10ac2d746fd801a 0x502401c2710fb7) (w 0xf943124815800e 0xa8441084c11033 0x208426084d31592 0x2c9a150cac90542)) (q (w 0x2dac24e495f84e2 0x2942500c3db0962 0x28044094a1d8a92 0x204a500cac90542) (w 0x280456482a115de 0x28061ed849c8543 0xad640984cb0569 0x3a451dc39b08c9))))) (q (q (q (q (w 0xef44fc81311416 0x10ec33e849d0786 0xa8415a84b11022 0x206a150c61f1592) (w 0x187c1f485a50ada 0x134a15ac2a11592 0xad41508ac91002 0x1c644cb84908543)) (q (w 0x169616c836a856b 0x187e2a483b90da1 0x1bf2368c9970ddd 0x2d5238cc3050612) (w 0x24643fd48018476 0x38450547fb9012 0x114c3114a5181ce 0x2c362a3858895ef))) (q (q (w 0x59a37ac6cd0de9 0x28644ce4b2780f2 0x28662dc84d70d4a 0x25725a4c0e702cd) (w 0x163a2a9c5550aa6 0xb642f4836f0476 0x17ac382871d0be2 0x40c52945e98e3a)) (q (w 0x23fe47f858894a7 0x2d6621583b70939 0x41e08384ab0921 0x1b52518c0bf1461) (w 0x2c4c24746d58e2a 0x1341974b138c0a 0x58c07b814896b7 0x2dae33b858e96cf)))) (q (q (q (w 0x53c0a680b30189 0x2dd640c84d296e3 0x2d725bcc02b08c9 0x2b263128ac90982) (w 0x1982469c3b911a5 0x152430b466188aa 0x2dfe215849096bb 0x9ac1b64b858206)) (q (w 0x172c21a85aa971b 0x2e462e685ac971f 0x15ac49a4b938506 0x2e5e0768a3a972b) (w 0xf561ec83d50a65 0xf662b6856b09c1 0x2d725ccc403170d 0xf242514b9b8b72))) (q (q (w 0x247c5b04b9d8276 0x2f42224b618bae 0xf045bb8b9f8946 0xb4a5d0c3830962) (w 0x29bc2694ba38176 0x16bc081898a974b 0x16142f6498b8942 0x2ad605f8ab4974f)) (q (w 0x27725c0cb810fd5 0xd925d4c32d0416 0x17042a982e90496 0x92e30e861b0b86) (w 0x2e025d5c4671749 0x202c40885fb08e2 0x2e0640f8821103a 0x2e045d6c46d0541)))))) (q (q (q (q (q (w 0x10ac2d04b819022 0x16943f54baf8942 0x207440f8b810bf6 0x2e064088bad1042) (w 0x2042564c6571591 0x2b245d6c96708da 0x181c4714ac99702 0x2ec614582d09703)) (q (w 0x58a5d9c26b06dd 0xbec1b44bb58246 0x2ee60318164976f 0xb5c16a82a30529) (w 0x2ef607381bb1777 0x11a623984690709 0xdaa5cfcb9f0939 0x15743124bbf8616))) (q (q (w 0xcbc05d82929783 0x1c542ce4bc38656 0xa2416b4bc592c2 0x2f262b28624978f) (w 0x1272564cb7d1591 0x10225bec3e907be 0x2df42344bcb8972 0x2f2e2348bcb0876)) (q (w 0x2c325e6c5630c41 0x13542a24b0d8e16 0x2f461458b62979f 0x2e7a5e9c08102c9) (w 0x23e25eac8f9089e 0xef45cf48f9889e 0x2f5e2ae8620973f 0x2f661c2855b0c49)))) (q (q (q (w 0x26ba47cc45511f1 0xdf435d49af8b72 0x14540d284fa86fb 0x2f6e14c827a834b) (w 0xcc25eec3dd15c5 0xf7457c4bdf851e 0x2f86227844695f3 0x2f8e05e80b51611)) (q (w 0x6f25f2c5610c49 0xf941c241bd839e 0x2fa61c1856697cf 0x2f62351c6a30645) (w 0x259c2694bd992ce 0x2fb625984d297d7 0x2fbe564863f05d9 0x134c5f8c47d12cd))) (q (q (w 0x2fd636486fe97e7 0x2fbc4108bad09a5 0x2fbe23c8a6e975b 0x190431f881b103e) (w 0x197c1914bf79592 0x206c32282ec97f3 0x2fdc4108ac90b22 0x2bbc53c42ed975a)) (q (w 0x206e20b8a788b23 0x1882410c2ab06d5 0x3640b34ac98422 0x2eb607e814e95df) (w 0x2fde2e185c10aa5 0x61a5fdc10d0921 0xcba5fec02d0172 0x4743f04bff83ee))))) (q (q (q (q (w 0x20da601c04b1803 0x9c0b14c0585d6 0x24b649686ec980f 0x1872604c0e91055) (w 0x146c2a94c0b8682 0x47c6004c0d8a32 0x303e0fd83309803 0x2ae2608c6011045)) (q (w 0x4543284ab98bfa 0x12fc1c241118222 0x177c5c04c138986 0x3c00687e09703) (w 0x305e096832e982b 0x6f6014822d0379 0x305260cc43f1611 0x306e1838c158012))) (q (q (w 0x16aa60ec1750f7d 0x124260fc457089e 0x3540b44c21955e 0x113c2214c238262) (w 0xf161e28bd4984b 0x2f5625180bd0939 0x30763aa8c1d1049 0x309e1d4802f073d)) (q (w 0x1f825a9c44f16a5 0x134a614c133025e 0xc0c1b54c2b883a 0x30be131836c985b) (w 0x26c04f81d70049 0x17c447484fc804b 0x534059814e91d3 0x7741da8ad89863)))) (q (q (q (w 0x5dc3aa41dd8146 0x2d465a8899c876b 0x30ce19780bb0655 0x306a61ac2490441) (w 0x76401f4c1b8606 0x29dc55c403f81fe 0x10323a8c3410ea2 0x128261bc39900fa)) (q (w 0x9e42cf4c399346 0x30f651785889877 0x62a61fc2a70525 0x14d2620c0b7004e) (w 0x2a5c2c584fb042e 0x18dc316870b11e2 0x266c11042178c66 0x1a1e34382229887))) (q (q (w 0x240e56e81eb1205 0x31161c284550941 0xa42623c0b70315 0x31262da85ab054e) (w 0x1192625c54f0c31 0x10ec2da4c4d95d2 0x16ac15385b4989f 0xe544d14c518876)) (q (w 0x10ac2db84650c46 0xe5626b85a30b3e 0x10ec62882910b69 0x311633e8c4498a7) (w 0x1b9a62ac1b705a9 0x18ec5674c57889e 0x22c5a44acf8c6e 0x31660f486509693)))))))) (q (q (q (q (q (q (q (w 0xc7a53fca7f0641 0xa5262dc22114c6 0x317616b82d505e2 0x9bc62fc1d506d5) (w 0x1be637c853698c3 0x318e3c180e30ee9 0x6640e8829505a5 0x1672632cbbb1426)) (q (w 0x288c2d04c6789ae 0x31a612487569447 0xdf61b9837d0719 0xafa635c99b043d) (w 0x235410f4c6d84f2 0xde42738a4298df 0x1aa44c482be98e3 0x31d6035822298e7))) (q (q (w 0x31de232802b15d1 0x31e663280291775 0x316e319863b18b5 0x129263dca4b0b45) (w 0x12ec2514c7d888a 0x38449d4c7f8246 0x103c2c64c8181ce 0x111422884a29907)) (q (w 0x3c24eac9d5190b 0x5a2643c0050016 0x39c6234c899902 0x30e2645c2d505a2) (w 0x12de1c084b715ee 0xd3c139833b063d 0x35406b87f295ef 0x2ce05981629873)))) (q (q (q (w 0x228a646cc8113f5 0x2e6a647c89f0b72 0x206c269464d8c9a 0x18cc31b8c669923) (w 0x324e012898498cf 0x167a1cfc3a9073d 0x18cc31b8c9589ae 0x32662ad8620992f)) (q (w 0x188429f8a8f0c45 0xec446785f90a76 0x2fc64c838508d2 0x307c2e385ad0b56) (w 0x1ac039874c8a77 0x1f1c033875c951f 0x11bc4c04a8f951e 0x326e20a858e9933))) (q (q (w 0x209264ec4b10945 0x1efa4e8c8df13a2 0x327264fc35906aa 0x2bb42694c9d8782) (w 0x298653082ec9943 0x2492651c12102c5 0x1e92652cc1f0b22 0x329e41f87c7020a)) (q (w 0xc9c148819b03f9 0xf94251854500a2 0x2fc2688a7911f6 0x15dc60f85ad0b56) (w 0x7f660f8925194a 0x1622492c6491181 0x2aac3364ca58c82 0x32a630083391557))))) (q (q (q (q (w 0x32ae00680090e59 0x32b612b82510011 0x32be006800912b1 0x2562658c1370661) (w 0x2240b34cb3869e 0x1f8265bc0d7196b 0x251c3df4cb39966 0x32e609889be928f)) (q (w 0x70a5b2c35516c9 0xfe265dc2390af6 0x18ec31a84930ff2 0x32f6232882a8ff3) (w 0x32fe1ab83531045 0x201a660c00f195d 0xd3c1a88c1b04a2 0x62c1944cc385f2))) (q (q (w 0x331e1148083198b 0x33264e08cb702ca 0x624665c18b0655 0x27046648cb70266) (w 0x3400786e09993 0x30541ab8cc9195a 0xc1c18182f904a2 0x33261b68cc30e4e)) (q (w 0xa825a1cc9f1685 0x2704195829308fe 0x327e5a186fd0416 0x20c42a285a91979) (w 0x20e265ec3b70772 0x333625384ab0c4a 0x1fe40b3802b1979 0x20a420a835500d6)))) (q (q (q (w 0xcac1498ccd14f6 0x30a4416879d01ae 0xcbc08181370242 0x98c41987551382) (w 0x306c105821113e6 0x33245a18c9f06aa 0xbe41b68cc30e4e 0xcba393c3070606)) (q (w 0x32fc4a34c1b8266 0x242c1a689b8928f 0x125c22884469217 0x2400686e088a3) (w 0x2b7436083f89373 0x26e264fc4150772 0x116c2e949b9801e 0x31dc3e44cbd8c42))) (q (q (w 0x293e52785ec997f 0xa2c3ea8a111492 0x18e431a862f04e2 0x143c1958cc38fae) (w 0x32fc11c4cc98fae 0x1884311821108a2 0x32fc2db8a4e997f 0xb2416387d51422)) (q (w 0x30cc19782710516 0x1f4c2878cc90656 0x15f42bd85710f9e 0x1f5c4dc81ef0aee) (w 0x18e431a862f0f82 0xbcc501899505b2 0x1c9c48582fd0602 0xb5c06f8854997f)))))) (q (q (q (q (q (w 0x13ec2cf819f04e2 0x333631c863509ae 0x7dc05e800912ad 0xa2c195832d03de) (w 0x216c666885f0d22 0x255a666c5770c22 0x7dc0048ccf801e 0x1c446664cd183de)) (q (w 0x143c2f6871d11a2 0x2162666c6390c5e 0xb64666cccd0af6 0xbcc17e830110c2) (w 0x242c4ca883b1406 0x334e3938cbf069a 0x18842b2846b10a9 0x30cc4918cd30b6e))) (q (q (w 0xbcc17e8cd10656 0xd3441d8a031216 0x334e3938995197e 0x333e004800d199d) (w 0x334c66ac57110b9 0x1c9c65f834d1406 0x15c4666885c99a7 0xcac145885f0b72)) (q (w 0x3344180886105b2 0xbf450189951076 0x334c431890b05e6 0x32fe65f834d0e4e) (w 0x327e31d862f193d 0x33362d688f5123d 0x15dc42d4cd390be 0x3366044895699af)))) (q (q (q (w 0xcbc0998cb712ad 0xd3c41d89d11866 0x4bc0b44cdb904a 0x32dc0c44cdd81aa) (w 0x336c0fb823519ba 0xd3c41d89d1197e 0x65266dc727104a 0x58a66fc0830112)) (q (w 0x336c65f8ce181b2 0x339605d82d699c7 0x336c65f80d919c6 0x33660418cd899c7) (w 0xad2673c0d905ad 0x215c3d085a10956 0x2ca409b812110be 0x40c31d86390c6a))) (q (q (w 0x167c36a8492856b 0x16e426b83b90956 0x48442f88570f42 0xd4441d8b29026e) (w 0x18d44e28cd91016 0x33a6081863b0c72 0x33a4675caef197d 0x364180886119c2)) (q (w 0x339c1388727197e 0x216465f8cdb19c6 0x2f466c4ce38e4e 0x3332673c16302ce) (w 0x217c2f2860f058e 0x16ca674c7270b72 0xc3c06b82a319ce 0x217c67489d10386))))) (q (q (q (q (w 0x1c9c65f85b70b72 0x338c0e8852b09c2 0x32dc0e1430f8bca 0x267442e41c393a2) (w 0x129c38b8a971756 0x18e431a8b130b3a 0x2b54574459d8c76 0x167421585b388ca)) (q (w 0xfc442c84d710aa 0x3642f28cd30772 0x338c66d82c7197e 0x1c9c29584e1061e) (w 0x234509430f8c1e 0x2b560b38a7b0b3b 0x214a2cec0290b39 0x32fc06c830f15aa))) (q (q (w 0x1c9c6718cdb03a2 0xd440da880a861f 0x4dc09a883b12ae 0x2b5606c8c2302d2) (w 0xa45098cb919b1 0x336c187885715aa 0x338c0e88727197e 0x218418081c2861f)) (q (w 0x32fc67181d1061e 0x4cc4ab41c38e4e 0xa8c581430f825e 0x6e41a788e095ab) (w 0x20ea574c9d1104a 0x6ec405830f06a2 0xc3c41d4b03836e 0x274441281b9069e)))) (q (q (q (w 0x2ba40e141b99606 0x1c9c0dc8ce10e4e 0x20ea574c1c3197e 0xec429449099212) (w 0x2c0e285856d0a53 0x2c0c015830f02c5 0xc0417e8b2909ca 0x32fc0e18ae90a56)) (q (w 0x2244704b038e4e 0x32fc41d8b0313a2 0x2c1466c48e18e4e 0xd3c1a888251016) (w 0x1c9c65f8ae911c2 0x35466c89d091c3 0x32fc39388e101b2 0x3642bd89d091c3))) (q (q (w 0x2c0e67589d095d3 0x70c4708ae902cd 0x2c0a0e1ccbf0e4e 0xc3c19848e18e4e) (w 0x712574c2c70052 0xc3c15a802b0856 0x16e40b182d704e2 0xc044308b2910be)) (q (w 0x7d465f88e115d2 0xbcc66781c310b6 0xd4441d89d105fa 0x32fa0e2c7271016) (w 0x59c65f42b582c6 0x13bc63b885491c3 0x2ba40dc885895d3 0x270c1a7882505ae))))))) (q (q (q (q (q (q (w 0x20c66c80bb017a 0xad4470808d0112 0x7163938cbf038a 0x71406c857713a1) (w 0x32fc39381c310b6 0x157465e8bc08387 0x7d4195828b038b 0xc0417e883b199e)) (q (w 0x202c4e8835105e6 0x1c9c0e188630aee 0x337411a89d091c3 0x2ab42e949c38512) (w 0x333c497820d155b 0x270c149830105fa 0x218c65f832f065a 0x26aa4e1c7270386))) (q (q (w 0x333c54586210aca 0x218c149830105fa 0x159a574c7270386 0x18840ff83e90ae2) (w 0x7fa497c92f0c46 0x189410685670ae2 0x2c0e497838308b6 0xc041868cd113a1)) (q (w 0xcac4978b030ba6 0x270c099812f15d2 0x1c9c0e18863197e 0x4cc497430d91c2) (w 0xa8c155832d0656 0x70c4318cbf061a 0x255a0e1c8e10e4e 0x7dc66e816901ae)))) (q (q (q (w 0xe744e8430d846a 0x33640b2430d861a 0xc345ef8a6b13a2 0xc360e18cbf0e4e) (w 0x32dc4e887e91651 0x70c186830f01ae 0x33920e1c727197e 0x32dc0b38957046e)) (q (w 0x3641a8880b16be 0x70c41d834f104a 0x3640b18cbf0e4e 0x70c41d834f104a) (w 0x5920e1ccbf0e4e 0x36406b80d5127e 0xd241a58cbf056a 0xa8c19542b58386))) (q (q (w 0x7540e88238861b 0x208c65b8c288e4f 0xd241a38cbf11be 0x174246fc2b50386) (w 0x2bbc46f45d1955a 0x31dc42048e1997e 0x23446f80d9036e 0xb5c0e18347197e)) (q (w 0x36409780bb017a 0x32fc15a88e111be 0x238404480830326 0x2e5c63b48e1997e) (w 0x1e40bd87529387 0x1e6c09781331416 0xad465f89190242 0x59c47081c30696))))) (q (q (q (q (w 0x1e6e65f88df01b2 0x36457780891419 0xbf40078caf0266 0xd1c3cd86fd05e6) (w 0xbcc15a81c30696 0x70e65f88df05fa 0xc9c0c487e905ad 0x364028812f0f37)) (q (w 0x2ab621d814091c3 0x2ba663b81b7011d 0x28a2cecb090b39 0xe44131842100ba) (w 0x70c1d582f1001e 0x2d140e8859d15d2 0x2f423280bb05ae 0x6e202ec0eb141a))) (q (q (w 0x31dc0db805d1232 0xb5c0e88b450b3a 0x3ac50680bb017a 0x6e630885ac80bb) (w 0x1721d5c9191211 0x3ac0b180eb0dbe 0x6d415182d680bb 0x16760e183ab0626)) (q (w 0x22411c85770401 0xbdc0ea81d10756 0x53a100c005032e 0x32bc1c8820f0986) (w 0xdb423682a106a2 0x10ec21a8141018a 0x59c0b180891386 0x140e18c5d14f6)))) (q (q (q (w 0x8042ce82f1000e 0x3ac3f480eb00ba 0x11cc01f420180ba 0x32d41d5403f8066) (w 0x3ac02e820105f6 0x20ec1a7882480bb 0x20c6594201921e 0x1740b3859d8112)) (q (w 0x32bc1a78c148dbf 0x32cc07486de9213 0x2424128823903e2 0x80418283090b3a) (w 0x15f462646df80ba 0x1c0b480bd0af6 0x2c0463b4ae981c6 0x38c574808d0af6))) (q (q (w 0x5dc3ce46df8dbe 0x1d540b18c0315d3 0x2c060bb879e95df 0x2c0e10081bd06d9) (w 0x32cc12881f11975 0x59c071802d1212 0xc1418486df1606 0x208a36fc05d0402)) (q (w 0x1b7c5b287fb06a2 0xed43ce46df80ba 0x1c9c65d83b584ba 0x3a46008cb300a2) (w 0x8040b3816501c6 0xd4440381c30ef2 0x2bba3fdc34f00ba 0x22449f807f01c6)))))) (q (q (w 0x201c0e187790ff6 0x1fee1a7805d06a2 0x1954577c6e50339 0x2c261dc83f89607) (w 0x134a589c11d1455 0x2daa36cc4c30db2 0x18bc2f887250e16 0x143c10082d90c72)) (w 0x1b7c426857b108a 0x21242be883f082a 0x1744118b650ae2 0x6df8ff6))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(17,12885680192),(18,7674741834561635860620),(31,5050852365374812762992500056113287),(46,7932937722942905901119),(78,120407194714251),(88,856691382891383663474338119699),(89,87421241958547),(99,12953313375),(131,856692290618775049775289196573),(136,122407096840658888262115334),(174,981902376980406299),(176,13688060629973163999288),(195,91819019944070),(196,94018043199622),(197,98416089710726),(198,124804368777350),(199,14905419600110310195234),(200,92918531571846),(201,95117554827398),(202,99515601338502),(206,194621209362531),(209,7896156823134823178374),(210,108203325499056536303362089),(213,10846928735012546469894),(214,10847144912192706764806),(220,134156727500975),(222,100067437764751),(223,16443343048),(224,113810125013131),(225,12416393279),(226,9335169527061300019373),(238,8597119583838369095820),(246,10994736881380184383498),(254,9187577560622870315190),(255,1053937981860438154),(256,105565600006207),(267,8620303888645783627377463232553007),(293,2329632686237818421138839405581404890183520599456237453346),(310,7084382987553988771984),(317,282280554095039643588122443794),(318,11289920815357093109778),(320,828762948898046099),(328,837769598330101906),(329,1089971177462849682),(330,1089973376486105234),(336,133604085973038),(346,101715161587775),(374,95663820357678),(390,102816753819818),(391,7084391984856363483200),(446,30226244894692669781499910),(454,1468216364308684806),(455,1468229558448218118),(456,1761484),(458,4125982263875466745008807478988652936881299506),(462,133603213631642),(463,126458200121478),(469,105565599940671),(474,58337386208482039737794585),(477,12175256455500821782538),(482,8929282598548832698575),(490,13355992207350704087117),(492,1974499),(512,102815746965555),(513,133605831188693),(514,7084297404314104045593),(515,7084252354570109820987),(516,1139547611231781084),(535,1522266157712302098),(536,1522279351851835410),(552,1089992620019769490),(564,16711868620),(565,14430077081),(570,1139530562760556622),(603,139102919499930),(620,194620672491619),(621,194621209395299),(622,136355885244595),(624,15705358563),(625,16242229475),(626,16242262243),(654,282281160218219458583758716934),(655,13282196222757367775272),(656,13282196226605859799080),(660,136355549880488),(669,9335174031210683580598),(670,13758603409),(672,16980541659),(681,20771479616325677961960456857401491490),(683,13429788193594314162220),(712,16711901392),(714,1067481768574460076),(718,56221766015140442663936063),(722,1581113),(729,8486470663288825110678),(738,13724936103172250435636),(740,118211594494102),(744,1117027414004564148),(746,932332543839166510),(756,1020120927764861235677885169744),(776,1859759),(783,21270183513565901537836806884918157372),(798,15643415502336132104254),(805,14351864145614343323654),(806,174245343525708221406364615971220455391288),(807,14315123789751604543522),(808,14942159955973048975366),(809,15089733908562725388294),(810,15089887040847405711394),(811,1802441),(812,10671513742),(813,20106865613482366968483541731550371862),(814,3514655),(815,3547451),(816,16980476117),(817,2580767),(819,113810125045899),(820,3547423),(821,14499591230488700059682),(822,15938563407515484930110),(823,3187043),(824,990912328437547147),(825,3186983),(827,1581105),(828,3350823),(830,120410617782426),(833,11179303436498420613182),(835,2596428235151315378489095767769102),(836,968374535870169230),(838,116562259968145),(840,1094498968359362743),(843,3547447),(845,14765629585),(846,316949526759199150935728701496),(849,104878816136379232241926170),(850,1693419988130340967),(851,80273610948675),(855,3547457),(856,14020088512500382261301),(857,14315123807345938333762),(858,3318099),(859,100616656593031),(860,15052993570294320398402),(864,3023183),(867,3481935),(868,3514703),(870,14942313105852063088706),(872,2941275),(873,3416411),(874,3039579),(876,13758603412),(878,80273610948709),(879,7932937722941294501905),(880,711649014735487006),(883,968389382498336903),(885,13577348635934796931113),(886,11806479192865622130736),(890,13318999627365622546498),(891,3023211),(892,11179276407203336634410),(894,810743601982406702),(899,1053937981860438159),(901,3481969),(902,134702725243050),(904,3383667),(905,3039591),(906,3449203),(908,9187347845151943131182),(912,4464634545523806453830),(913,11437526296992653131814),(915,833262149740863630),(917,1035908187906162790),(918,1089951383434608754),(920,2596457951153826611658494940004412),(921,14056995511997110665278),(925,869296994879168658),(926,287236849347511855016967454742),(927,2596457951153826611658494940250174),(928,287236849347511855567058911254),(929,1080944184179867760),(930,15790989454925808517182),(931,702641815480746012),(936,2596457948433337581042625440620570),(954,684627416971264024),(972,1116972981198831736),(973,463044889358482222868652507274),(989,1053922586415644778),(1005,134156727500883),(1006,911187042852144603715137839207),(1008,819735405792378934),(1009,309519164374091654748703113254),(1011,15680281961188467228714),(1012,91819892457607),(1013,316950433490470860304155131960),(1015,2596450522303779527950940601040922),(1017,981864992377716826),(1018,16980517069),(1020,227808473242741080245412249614),(1021,7932937722941294501947),(1022,777464128104497185438401183773),(1024,12952477745),(1025,134156726722611),(1026,1135006073687965820),(1034,8043618171440365387911),(1035,11326598117525976858630),(1036,139102986576077),(1037,16711819471),(1040,16443252917),(1124,864786795631353905),(1125,14228791500),(1126,16980476104),(1127,9003105606939157643476),(1128,3383655),(1129,21270122678716490975679337792155541566),(1130,2629935),(1131,3449209),(1132,3088753),(1133,3383599),(1134,3088687),(1135,101717040635967),(1136,6899906536318096859289),(1137,15237587132714521968702),(1138,15532735037344119160888),(1139,2596457950851595102702293651546137),(1140,316949224417000725292958285862),(1141,2474746143630839399212046044315670),(1142,3383611),(1143,118208171548814),(1144,3481959),(1145,15680263944040574664742),(1146,133605831123122),(1147,316949526759190142087810760766),(1148,129207314849999),(1149,14228791499),(1150,139104060407925),(1151,2596450522304480576290483232964670),(1152,91277699689437103546294314),(1153,21270183513565901021192847237761589262),(1154,100617260548135),(1155,113810125037703),(1156,56221766037665589102788671),(1157,105565331374143),(1158,128657491705979),(1159,102266795728959),(1160,136354878636151),(1161,136353804632183),(1162,136354878374007),(1163,91277847263391892245962766),(1164,102266258858047),(1165,309521583996834513707028054072),(1166,20106703344301110340738612848971055138),(1167,1135043461982617785),(1168,824256598411174023),(1169,810746350761476242),(1170,1135039056150757441),(1171,316949224417041260440665391152),(1172,2596457950851595143243489612333104),(1173,37783396483988588098682928),(1174,21270183535852146790855978928931536944),(1175,1139544861848199306),(1176,284754923200821343185946230806),(1177,14765744282),(1178,8634067138824709456076),(1179,118208171557017),(1180,87421510426678),(1181,117657543196806),(1182,136353804820632),(1183,55011991514685236757053486),(1184,2744623),(1185,3449143),(1186,97021019953573891794501692),(1187,102266796490815),(1188,707150362641645626),(1189,3383643),(1190,139098758217868),(1191,1135026965348048954),(1192,3416379),(1193,2596457951153457577688481755783197),(1194,1134987379708313724),(1195,864771402066083904),(1196,837749804301860922),(1197,10884029409635961733186),(1198,2028448957264014187371642338213922),(1199,134156726853683),(1200,15495841549746455691326),(1201,14765646029),(1202,16980238489),(1203,16980353224),(1204,15906381997),(1205,139102986444973),(1206,119861129502799),(1207,139102583464014),(1208,16980336794),(1209,3481903),(1210,11843088944889862602766),(1211,1135037413930541228),(1212,93698576846899878155304982),(1213,105558351282222),(1214,14228791503),(1215,120409074057375),(1216,117661569892447),(1217,11474154063415671603238),(1218,932356186828955793),(1219,7895922621109584519247),(1220,3383607),(1221,52177148344206597112451215731802472507),(1222,139102919491794),(1223,4219236431911799145939152583876742),(1224,1035929630799093894),(1225,1117005969500332110),(1226,105563719983163),(1227,3514715),(1228,2596450522303779392819309930921998),(1229,3547439),(1230,13356005721448725102666),(1231,12953444525),(1232,1117010368218447929),(1233,139103053766856),(1234,3416445),(1235,113812004135051),(1236,819739253143093302),(1237,1671321),(1238,9298028306845622304814),(1239,114852675792889122835365948),(1240,117659825176744),(1241,869297544836251801),(1242,12215066743),(1243,1116992773750186014),(1244,810742502202261534),(1245,96217939001483),(1246,10670530575),(1247,87421510426771),(1248,102815008759955),(1249,64987511364639414771900551),(1250,7084265876919165763648),(1251,119861130412127),(1252,1116998822675251352),(1253,842260551895662682),(1254,788217356300238987),(1255,842269348257251467),(1256,105565331505215),(1257,58035339243528321517011007),(1258,599229175598864247485581377675),(1259,1116998272918937664),(1260,2596450522303779392825907806093338),(1261,2580791),(1262,1053937981860438171),(1263,1139547611231699122),(1264,120410952949907),(1265,3383631),(1266,1134993976173994014),(1267,136352327803005),(1268,136353804197953),(1269,136352327802993),(1270,16175038669),(1271,11474154063415671570446),(1272,119860660625546),(1273,16174817453),(1274,102266259619903),(1275,12953510041),(1276,927837191353917486),(1277,119861130018911),(1278,990912328639307915),(1279,1134992872366907451),(1280,990912328639324365),(1281,105564794503231),(1282,1117012564959494239),(1283,108203325499062034197168166),(1284,1117005967889727583),(1285,783706608773414958),(1286,824241204979908742),(1287,927821796849270862),(1288,8929278060856559296542),(1289,1035923583082487942),(1290,102816619602090),(1291,3383659),(1292,37783396492999086157127754),(1293,316949224417041258240031522864),(1294,21270183535852147492021422507839438896),(1295,69520060747405050101547142),(1296,1116994424628682904),(1297,95207409831694568061026354),(1298,3039553),(1299,120409073901718),(1300,64987400504012844940984455),(1301,118208171557011),(1302,3121515),(1303,3039601),(1304,1035943925054292115),(1305,12550750259),(1306,12549775403),(1307,102815008735379),(1308,15200693644017347133496),(1309,1040449725516660871),(1310,102816753819802),(1311,15200693639618629337136),(1312,11474154062865580212238),(1313,2028404384168011861222355525255174),(1314,6899798441129872670736),(1315,98416962257043),(1316,9298275992726473170974),(1317,3416435),(1318,3088755),(1319,21270122686147456569155888854329655346),(1320,6752292044734167334958),(1321,10670530583),(1322,100615985512595),(1323,120408805466259),(1324,120407194837134),(1325,113947862964516032384262166),(1326,3121521),(1327,916113412504594915006008148018),(1328,6287977815932801275042511207194674),(1329,2580783),(1330,1116976274834137143),(1331,9150422825756194070571),(1332,120410953343179),(1333,1094477526070542490),(1334,91277699689437103479144462),(1335,16174973137),(1336,118208171458695),(1337,8043465029807218565175),(1338,108203214751035348977377327),(1339,3121467),(1340,2040012),(1341,113810125013127),(1342,13872496541113814605880),(1343,20273120413575898894542489486824357914),(1344,963853891261636663),(1345,916112505662629218849355423799),(1346,11179303435948664881208),(1347,1139531116342493384),(1348,91277699838055891182370830),(1349,136355885498548),(1350,7121240445803803050014),(1351,927828394320977935),(1352,16980344949),(1353,990912328639144083),(1354,93998483759847569669636138),(1355,3481963),(1356,11621998264422006079530),(1357,777463221151747451945881100314),(1358,109412288167125514036142127),(1359,3416427),(1360,2974007),(1361,16979501165),(1362,106115154444457),(1363,856686849419560108616812060701),(1364,16980344941),(1365,2596450522303779392825907806093354),(1366,601703846640862854327546560650),(1367,10671538203),(1368,13873054995715153903672),(1369,9298086821201158496334),(1370,14161502355),(1371,1080943079768596527),(1372,114852675792884724251983932),(1373,14430118095),(1374,76171477315281166437613746),(1375,9150449786876590481433),(1376,8486326530506415587462),(1377,12953510057),(1378,968389382498779286),(1379,14765686987),(1380,139104596926637),(1381,2596457951153937301133983937396786),(1382,8486326528306385674374),(1383,235225534455054903770786086934),(1384,8966104026349407781003),(1385,702645114417438744),(1386,7084382989751668965434),(1387,1090000867967975594),(1388,62871522110316104501043340),(1389,1094495120404332698),(1390,111225898334040836727767088),(1391,3449191),(1392,118209782210714),(1393,14832730312),(1394,69519986937908557633470598),(1395,2596457951153642108186761668034608),(1396,819740897712480273),(1397,1810641),(1398,14832853192),(1399,224308023312483),(1400,12953518129),(1401,936862535503896711),(1402,9150449853405299318936),(1403,94905289075238411425980458),(1404,121510196502728),(1405,16175038671),(1406,14832853207),(1407,20771479611374824904953459660200058906),(1408,837755296490397713),(1409,282281160255261575416230772770),(1410,824250001945444499),(1411,3023159),(1412,100949253964441708053258254),(1413,954876934013632654),(1414,15680799886141134012496),(1415,981870490875461722),(1416,990879339733221515),(1417,118208171581587),(1418,16616688732438838669006218255830958086),(1419,1080970025589129360),(1420,113810125013137),(1421,1117012568180719711),(1422,12953444495),(1423,87421510361227),(1424,981897980679020598),(1425,8043708237934213775455),(1426,981897978665754648),(1427,87421241925767),(1428,1094477526070509718),(1429,136905573081145),(1430,1099011914909311159),(1431,15772336230),(1432,14362165350),(1433,102815008792718),(1434,716157013214765195),(1435,8966176068551893532811),(1436,20106865608529699711243525526577840162),(1437,15348267597156779278398),(1438,12802616914984861155390),(1439,1067474069576982676),(1440,124524082349806706056069180),(1441,100067236364351),(1442,118209782210702),(1443,21270183535852147307495433874868494365),(1444,113811735699591),(1445,2596450522303779392825357446234138),(1446,2596450522303779392823708514402326),(1447,856692290065372727563801321501),(1448,896342341883292443312474710090),(1449,119861130453143),(1450,12953452601),(1451,128106058088617),(1452,120960976576587),(1453,102814673133707),(1454,940873120095352198418110701660),(1455,10671538315),(1456,623996742240588306150480822446),(1457,8486331036855090659496),(1458,102266258841655),(1459,8117283551094953418892),(1460,13208413754460270772294),(1461,13577672903354640826448),(1462,15906504909),(1463,869295345343209638),(1464,8117522254519789093004),(1465,777463220266303735857462722591),(1466,16980345037),(1467,129207314825421),(1468,968389378673074311),(1469,1080992019110232231),(1470,130306826453197),(1471,104579868472155366803333146),(1472,124826313759663920238805051),(1473,139104530301141),(1474,104579868620789547803574363),(1475,9298276039463033012434),(1476,1745104),(1477,102816283877533),(1478,16174817425),(1479,1139544311555875029),(1480,1139544311555596466),(1481,1139544311555612853),(1482,8892321555856643178700),(1483,1040449725516931207),(1484,9298276039463033086162),(1485,7707632599821125231960260919255132),(1486,1058466873409495179),(1487,73148129640483477639520461),(1488,1090000317138518221),(1489,828762947153215635),(1490,16175038676),(1491,7626502960197445134178155145658417),(1492,8633918497494803005611),(1493,16175038679),(1494,990893633384423564),(1495,7505036313162774394761121958354994),(1496,1094477526137757862),(1497,132504104665233),(1498,120407194837142),(1499,136902151168176),(1500,10671570959),(1501,8929061901822569136274),(1502,73148535320217265558929543),(1503,16711688345),(1505,1089973926376145066),(1506,2596450522304591288276824347000894),(1507,842273746773524627),(1508,139102986543277),(1509,1139547611231641815),(1510,139104597450925),(1511,1062978718233084003),(1512,73450729886136926427529384),(1513,113810125045905),(1514,120960977551507),(1515,139104597401773),(1516,139103993233608),(1517,282280554205729115229634494482),(1518,14832722120),(1520,133055538421906),(1521,1040449725315375251),(1522,139104395952333),(1523,130306356682952),(1524,1080994218402029740),(1525,16980246728),(1526,16980336848),(1527,16712081617),(1528,16980582621),(1529,16980582608),(1530,2974031),(1531,20771641895413477735266988153133924386),(1532,130870721258093759498108954),(1533,856691382891383663476418764829),(1534,116009685147786),(1535,102816082509963),(1536,6715331001493094449206),(1538,9150404751430072582169),(1539,87421510344839),(1540,819742553490382902),(1541,940873120095352194018654511133),(1542,20771641885508748347590385332159676450),(1543,1058448728715903115),(1544,837769594638655542),(1545,14832697501),(1546,819754099772031030),(1547,120409073991837),(1548,8966158069548157419667),(1549,102815747006603),(1550,864791194617643062),(1551,16309305557),(1552,856702567521385544690514485330),(1554,119861130453138),(1555,126458200121495),(1556,6899902026121131114550),(1557,14765645969),(1558,12953493657),(1559,12953428113),(1560,120956816351372),(1561,12550750355),(1562,91278068624314179287916558),(1563,7933036814230610911367),(1564,8043496572600890507354),(1565,916112505662633731795905372215),(1566,13688060625574446301264),(1567,1103514961828012178),(1568,98416425296010),(1569,15975159617400802197518),(1570,120410617741466),(1571,98416425255046),(1572,8966135548799832473746),(1573,940873120095352198417707663405),(1574,8486470663288824971398),(1575,1094498968963571890),(1576,1094498968963571893),(1577,73450582456316567458594962),(1578,1040432681274695830),(1579,968391031765778567),(1580,1002751381274109157571668623366),(1581,235226743528457478738983337998),(1583,12953460905),(1584,8855306447427124691088),(1585,5866749245605387747352),(1586,599232499111764944048062873734),(1587,111829918476951087208980562),(1588,6862837375892594237487),(1589,15975159617400802197542),(1590,767558491911644794567556259878),(1591,11843088944889862635558),(1592,245127845437653925773738852358),(1593,97020650734929353638297638),(1594,91276814245717717129936913),(1595,8486470663288824971407),(1596,599232499111764944048062873743),(1597,126035018231867061119369266),(1598,73148092724476231900414098),(1599,1139531115805270173),(1600,963870936242774154),(1601,13577744960948678787120),(1602,73148092724475682144600210),(1603,963870386017198219),(1604,7896030709701007229066),(1605,828762947891486858),(1606,8043744287073070301279),(1607,9298249004114326233178),(1608,16711909583),(1609,515045625707084013109853143180),(1610,916112505662633731796509712434),(1611,111829918476951087208980530),(1612,136903023378527),(1613,111225898279992691517685777),(1614,129207314784410),(1615,2535581007247460636867287574519822),(1616,14698545352),(1617,102815008792726),(1618,13577366650333306880080),(1619,7600896314770914394139),(1620,2596457949944015118619455594577962),(1621,8929034874177625145458),(1622,869293696008708231),(1624,986391134678106271),(1626,96217938968711),(1627,96217938993287),(1629,55012618834602977764950150),(1631,101715430023231),(1632,837768498281513018),(1633,2810231494006556227234087953286394064199417886),(1634,6899847980176219652230),(1635,463043076117326752964542587014),(1636,2810231494006556227231367870232793545202663454),(1637,842266598605668486),(1638,9298276039463032791218),(1640,58035339234529919429312576),(1642,105564861235264),(1643,105564861186112),(1644,7084337941660231131200),(1646,842260551761551502),(1647,815247750492995727),(1648,100615985512601),(1650,824250001677009043)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x256402887271975 0x59c0b280e301d2 0x1b7c3ab825d00fe 0x8043fd882316ca) (w 0x9741b6405d80ba 0x441a4830f0dbf 0x38c07481331852 0x1fee02e816702ca)) (q (w 0x42515c12f1455 0x2f06044807f0106 0x2f040b380eb0ff5 0xf323fdc05d1456) (w 0x28321e6c4a50cfa 0x6d416b4bdf81d6 0xc1418480089807 0x33641a4893e9847))) (q (q (w 0x274a49fc2150112 0x24fc0b3816501d2 0x5dc3a349d39456 0x318c657c12118bb) (w 0x8d40b3816501d2 0x1740e181f71456 0x31743ba4cb38ff6 0x59407481330242)) (q (w 0x28ac3fd81c302ce 0x32bc3fd4cb980ba 0x20c04481c30eea 0x1fee02e8a2b1972) (w 0x1fec0b18c470661 0x32cc65c80890106 0x10dc1c247fb80ba 0x4bc3f48a0c886f)))) (q (q (q (w 0x17416383310266 0x1fa63fd89d101d6 0x2832657c3df0721 0x32ce075807500f2) (w 0x28340458be11385 0x2ca40b18133026e 0x274407587e9178e 0x3ac0b3805d0ff6)) (q (w 0xcba3f4c7fb13a2 0x28ac02e4cb9826e 0x32f638885a09977 0x333e3fd8ae113a1) (w 0x32ec66781330f35 0x1744e880eb0fd2 0xd5438c479b8ff6 0xc2418282fb182a))) (q (q (w 0x7f4285857e8e33 0x17dc223832b0b52 0xac232844f0bea 0x3a453d8167037a) (w 0x282a0deccb91456 0x4cc0de8c2906aa 0x28ac1b6820b065e 0x1fec38c82fb13e6)) (q (w 0x20b20dec79b00ba 0x1f820fec81306aa 0x138238cca0b06aa 0xcac66681bb0a86) (w 0x22023f4c28b1652 0x164c3104a0b9566 0x2884188826f0556 0x119422784471652))))) (q (q (q (q (w 0x1e40158029026e 0x28ac074816702c6 0x2f7c38c459383aa 0x4cc5ad81648e33) (w 0x2acc2c987189567 0x1e6c3fd81c306da 0x164e02e8a2b037a 0x272423287e917c1)) (q (w 0x6f43cd81c3061a 0x59c01585931456 0x1740748163026e 0x9bc2b581fe837b) (w 0x6f41b681d50416 0x1e4002879b0ff6 0x1c620dec0e902ce 0x1fec0de8a2b1566))) (q (q (w 0xa8c194405d80ba 0x20ac1aa8810837b 0x594620832c8b27 0x1e6e2e386208e33) (w 0x164e5a1805d0b25 0x2b6a38ccab30e31 0x164c1b547e9809e 0x3a43c1459393a2)) (q (w 0x164c0448cb702ce 0x3106115830c8ff7 0x7e465cc3e90acd 0xaac18686230c42) (w 0x32fe65f836a9977 0x1fec4858ccf8ef2 0x32fe65f877099a7 0x1fec4858cd306ae)))) (q (q (q (w 0x32fe65f890a8ff7 0x242c65f8357199d 0x1fc0bd8754997f 0x30a415a836b104a) (w 0x30a40b242b58b26 0x1fec3ce8779056a 0x4cc0b242b5997e 0x333c1b58956999f)) (q (w 0x24fa669c8df19ba 0x27042c988df06d6 0x28ac3c14cd399a6 0x3c142832899b7) (w 0x8a6114825104ae 0x164c0418cdb0ee9 0x32fc15a834919a6 0x4bc0b242858ff6))) (q (q (w 0x334c667877499b7 0x1fec65f82b50692 0x32fc1428cdb050a 0x1dd4114836c850b) (w 0x4840b280890106 0xd5c1a487710efa 0x8a614285930ef2 0x331c1b342b59382)) (q (w 0x22415a893f06cf 0x237c14285930242 0xd5c60a42b58452 0xdac48547fb9372) (w 0x8a611488df056a 0x51c0a583eb00bd 0x8a45998cbe856b 0x24fc5994229850a)))))) (q (q (q (q (q (w 0x2241b342858b26 0x174078816286cf 0xa140b2808906ce 0x8a407985930242) (w 0x20c62e8bc0850b 0xa1411485930112 0x274c415436782ca 0xd2442a48df8b26)) (q (w 0x237e2c989d311be 0x8e4656830d06d5 0x8ac1b6493f8112 0x1f6e2db87da93a7) (w 0x59c01689d3127d 0x24fe46f85930112 0x164c12e81770021 0xa143a388df0452))) (q (q (w 0xdb41b38133127e 0xa1666d822991be 0xd9e1bf83810991 0x10a45c448df8cae) (w 0x164c11a8284927f 0x8d45238330846b 0x242a114c229025e 0xdaa11ac22906da)) (q (w 0x94412b87fb1882 0x8a42c9890b046a 0x188465c86228453 0xa160b88754846b) (w 0x18bc26984a70c99 0x164e2dc86390c6a 0xd92326ccbb06d5 0x108434647fb98e6)))) (q (q (q (w 0x96c12a89b88d1b 0x17e41d88b7a84ab 0x17fc57687ca84b7 0x162a4e9c9670fb2) (w 0x31061238b7b8a1e 0x31763ea86050f95 0x1d321b8c1cf06e1 0x4f2639c79502f6)) (q (w 0x18345fd4cb980a6 0x165c2b6852697f7 0x32ee1dc84928a4f 0x23fa65fc12d0941) (w 0x309247fc6410a92 0x76c2944c2588d2 0x10419145298bee 0x182c46d88ed0442))) (q (q (w 0x7ac29a45f783d6 0x334e300863c998f 0x18f266dc4a70c49 0x23ce30184d711e6) (w 0x7c41b782cb0471 0x3376178836a83e3 0x340b3825103e1 0x95c55241f18106)) (q (w 0x2c160708b0499c7 0x339e1c083830851 0x33a60988135030d 0x33ae0d782570471) (w 0x127e25883c3093d 0xb5416880b70529 0x33be041816699db 0x26e2678c37f1355))))) (q (q (q (q (w 0x2832679c26904ca 0x3ac3448133025e 0x3400787ba99eb 0x308e18483051846) (w 0x305267bc12f1275 0x24ca67cc26304ce 0x11c44154cfb896a 0x33fe55d84d299fb)) (q (w 0x3406537868d04dd 0x340e06a80d70fc1 0x2d4a2cac2110b29 0x2f42284b5388c2) (w 0x32060758c8088a3 0x2b72681c0d91a05 0x3c4914add8c82 0x2bde3008af69247))) (q (q (w 0x2ae24d7c63f135d 0x35c5934ab98c82 0x16762ce89469a0b 0x2422601c0ed1805) (w 0x132c5534909801e 0x41e2668106954f 0x2d3a3fec5ff0ff9 0x17740d24b4f8996)) (q (w 0x32263448c88834b 0x712638c18518e1 0x182c66341c58336 0x31063228c40998f) (w 0x2e6a4a9c60112a5 0x1c5de4b9b8c06 0x1d463208750977b 0x270a326c19b0c99)))) (q (q (q (w 0x191447b49c3804e 0x263e002898e91ef 0x234a3f5c63f0fd5 0x13ac2a948d38c12) (w 0x30362748c0c8aa7 0x32a2275c4eb17ed 0x13a448e4bf7868e 0x239e2ee88e6923b)) (q (w 0x41a2f4c6450bd1 0x19145cd41078bfe 0x1fae2fd87ea9737 0x2fda469c4cb11a5) (w 0x17f447f4bf78c86 0x23ce2ef88f291ff 0x240a473c63f11cd 0x28841b449038c82))) (q (q (w 0x14c24c83ce9953 0x2af647a8abc9a0f 0x2eea5bcc02716f1 0x1c09e4d09836a) (w 0x143c27c413d800a 0xdbc02e882a9a17 0x30408e82b49a1b 0x242457480c18016)) (q (w 0x1d544a3825104ae 0x201c18a820104ba 0x300215ac34f06a2 0x59c0b2834f1812) (w 0x16741da8315128e 0xd444038779056a 0x33f41a783150402 0x251c1008d0d069e))))))) (q (q (q (q (q (q (w 0x2052100c34f062a 0xd3e0b482b5800a 0xa021dac3b912a5 0x1b9426d428181c2) (w 0xbdc17886fc8b3b 0xa540038a12902b 0x242602e8810852b 0x2952574c02705a9)) (q (w 0xd1c42a4c09823a 0xb5411b816699fb 0x80442a805d01d6 0xd1c18a83ab132a) (w 0xeae07287c8846f 0x59c5af80890e85 0x2c3658687249a1b 0xbbe335869905dd))) (q (q (w 0x134a11bc36d046d 0x15f43e3469997ba 0x22cc28788c69a1f 0x3845d18a549a23) (w 0x345608f81649a27 0x2b8c2694d178106 0x18e45034d19927a 0x6ae33a81aa940f)) (q (w 0xdaa68dc81506d5 0x27d41a3880b1212 0x61a1a8c351062a 0x42484cc8b036a) (w 0x34760b3865901ce 0x34745e0822d1609 0x8b45828a0e9783 0x283a68ec089011a)))) (q (q (q (w 0x15f40b3865901ce 0x8045e084151a3a 0x255a5e0c351046e 0x1fc0b380e101ce) (w 0x8041a38bc104ba 0xf25e0c351046e 0x1d6412c809b0766 0x3642be8853082a)) (q (w 0x103c0b281670092 0x8041a38083000a 0x7c268ec351046e 0x347412b820119ba) (w 0x7c611b83511782 0x343a5e0c07f02cd 0x265412e874d082a 0xd4411b835303e2))) (q (q (w 0x343e28787d683e3 0x26e268ec341135d 0x95c1288d1f99ba 0x8041a9823706a2) (w 0x11bc3e44d21932a 0x22bc28788c29a47 0x34007872a9a4b 0x32b612b8251195a)) (q (w 0x8ec31c862f1435 0x32b20f8c1f1046e 0x1e6250dc85905e2 0x349e004800d001e) (w 0x75412882f105f6 0x8bc67281689a53 0x218a672c0e10462 0x34a442a4d2b95ba))))) (q (q (q (q (w 0x8dc100834700ba 0x2e8a696cd2106a2 0x8b40b34ba381c2 0x8040758d2f85aa) (w 0x21546908351046e 0x3ac67e4d31868e 0x34ce041809c99fb 0xdaa698cd2d1a61)) (q (w 0xd42696cd311a5a 0xb5a677cd2119de 0x143c50d81b71246 0x8041a382d903e2) (w 0xd4412b82511a5a 0x2e8c0af4d31846e 0x34c416a8909045a 0x8dc1a88d210402))) (q (q (w 0xbc41408908845b 0x34841008cef045a 0x34bc100422d86a2 0xa066908351046e) (w 0x143c16b81b710b1 0x75418981f10546 0x8b414082d90386 0xd4411b8201068e)) (q (w 0x80467e8d2d0bca 0x16e444a422d9a42 0xdac11642819122 0x7c669681f105b2) (w 0xd1c2bd8a1b06d5 0x8dc1a8822d0402 0x7c669681f10a1e 0xb4a116c3b90a71)))) (q (q (q (w 0x33740064a1b80ba 0x33ac67280e70e86 0x94410082310456 0x7c411b834710ba) (w 0x339468683510ae2 0xd4411b82010ae2 0x2a344ca420183e2 0x8dc1a881f10402)) (q (w 0xfb403041f186a6 0x33cc1ac86fc80c3 0x8ae05a832c8403 0x66c50a89dd0659) (w 0x8de25986248463 0xd1e2b88cdd1685 0xb4a1a8c2691549 0x9a4100435381be))) (q (q (w 0x8061a3857104ca 0xbdc40a83591371 0x15c45a1836f13e6 0x3332100c201068e) (w 0x6cc27043478516 0xa2c5d883ed957a 0x158c2e88bcc932b 0x164c2078adc8ac7)) (q (w 0x2f362618390951b 0xdaa672c50f1935 0x98c40a4ceb8386 0x5c43a9836b06da) (w 0x1ef45a18ceb0eee 0x205617d836a8ea7 0x2ec25a1c345031d 0x32aa675cbd1039e)))))) (q (q (q (q (q (w 0x3c3cc89550b72 0xcaa677c009001a 0x12c67ec239058e 0x1d4e4cf87529a1b) (w 0x3c690c1890655 0x34b60048923001a 0x24006800f0319 0xbdc3a98d2c9a5f)) (q (w 0x9fc491475385e2 0x23042dc88bc9a63 0x1ed425588a09a6b 0x285411383689a6f) (w 0x167c517858a844f 0x18d431784d70a1e 0xef453c4a158c72 0x34e628785ec945f))) (q (q (w 0x251a69dc43b0b55 0x297456e4d3d8452 0xa2c1954a5d9572 0xca609283289a7f) (w 0xb4a6a0c20b06d9 0x350e1458bb1005a 0xb40d88d3105a5 0x70c0be87709a8b)) (q (w 0x80412a8a029a8f 0x352640a8a0284ab 0x15ec292c3b10a49 0x1f0a6a4c1971a92) (w 0x2fc43eb4d479a8e 0x163c3ec850f0c4a 0x1f443e9862f15ba 0x29246a485f897e3)))) (q (q (q (w 0x1c442cf85b70c42 0x10546a38bf10e0a 0x1f3c3e3827109ae 0x15ec2be832b0fa2) (w 0x8ec31c86350aee 0x66c12a87d30422 0x34fc3ea82530e9a 0x1f040f782511216)) (q (w 0x351e501825583e2 0x12c37089c30f91 0x343c27d4d4987e2 0x8e467e819f04b6) (w 0x168c2db842b1a92 0x30cc50882710b3e 0x18d42bb832b065e 0x1f5427785810c72))) (q (q (w 0x351c0f887c11a7e 0x7bc48588d10e22 0x96e0f887c11406 0x16342a3858117e1) (w 0x1f0c1278a030aee 0x17aa5f8c62f082a 0xaac2d64c3391ae 0x7c411487c09a1f)) (q (w 0x17462e886209a8f 0x18e431a862f149d 0x25a64b485d0949f 0x1c2c1b6823b1519) (w 0x2a3610087d30e4a 0x352626e84510c45 0x352e23283a915c5 0xbec6a08d3f12d1))))) (q (q (q (q (w 0x7c43e082f11372 0x1f4454685ee92d3 0x1f5c16c86390c5e 0x34fc3ea8a490fb2) (w 0x2a3617d81f10f82 0x281c3a682191935 0x11941c883870d36 0x8043e9850f0c5e)) (q (w 0x168421588d10f92 0x1c7439287110e16 0x1f3c3e3850f0bda 0x15dc2b985750f7a) (w 0x18e431a862f151a 0x1f5c10087d305b2 0x292419582c904e2 0x7c43e08d3f0faa))) (q (q (w 0x2f3c3e8421985f6 0x1c7438885930b3e 0x352c1f483dd0bde 0x86422887c915d6) (w 0x1f5413882c91492 0x18bc69f832f0656 0x1f4c16c86390c6a 0x1f0417d87d70402)) (q (w 0x257210cc7d903e2 0x350410c45938b86 0x86617889b912d2 0x1f224b4c1790f29) (w 0x281e05a86e11806 0x8cc16b4a8d85ae 0x1f0410c8a030656 0x96c3824bcf83e2)))) (q (q (q (w 0x1b8403d874d17e2 0x9543e98cfd1a1a 0x1f1c19787cf0ae2 0x34c42be81ef0af6) (w 0x1f0410c8a030512 0x7dc503425583e2 0x954195832d179e 0x7c43e082191406)) (q (w 0x1f04546832c8433 0xbdc50181d103e2 0x16dc52742558432 0x330c3ea8a11125e) (w 0x7dc12a82710516 0x15dc16c81f10f82 0x1f5c2bd87cf0a1e 0x280c2b887d305fe))) (q (q (w 0x2a4212ac21905ee 0x9c42b38a4f07d2 0xcac2e887d51422 0x1f0412a8cc91a7e) (w 0x65c0cc82d903e2 0x15ec3e7850f0aee 0x15c43e982ff0fae 0x86610c82f71406)) (q (w 0x174a12ac4970885 0x96e11a85d117d2 0x7c43e082190451 0xb5407687c88433) (w 0x2a360148ae8940f 0x2ba6237848101dd 0xa2410c83ab05a5 0xeae0f887c11a8e)))))))) (q (q (q (q (q (q (q (w 0x1cd25e7ca8d0dc1 0x15c450147359866 0x2fc63e98be98402 0x30ce69187d70a1e) (w 0x330e0f8832b0f81 0x96e12d82110ba1 0x1f0c664c21906d5 0x3436124874c99fb)) (q (w 0x6aa6a6c5771405 0x342c2a5801d0cd6 0xba44788a1509f6 0x293c38b835d05ce) (w 0x35343e88a110b3e 0x9c467e835b0696 0x30cc5f487d31986 0x18e431a87cd0f72))) (q (q (w 0x1f5469187d7055e 0x7c43e08d471a7e 0x8640258bce8357 0x6ec503435b9a8e) (w 0x351c0d587cf0432 0x280c10c836886bb 0xee42bc87c68f73 0x2e6c397894b0926)) (q (w 0x1ee412d87d90956 0x4a409d87950f96 0x40c2bd835d0dc2 0x18d4195832f04fe) (w 0xeac69187d70c76 0x1f440d587cf0faa 0x7c43e08d471a7e 0x2fa43e985730b02)))) (q (q (q (w 0x1f220d5c1ab0f9e 0x8e40da82cd189a 0x15f41ad825b1a92 0x35342c0827f0756) (w 0x3324501857b0656 0x1f540d58a49065e 0x1f046918d471a7e 0x281a0d5cbf103e2)) (q (w 0x8641d586e1036a 0x1f0450181f71a8e 0xb4a0d5c1ab03e2 0x33240d5421981ca) (w 0x17ec39989ae8357 0x1f6c30d435b8c7e 0x265c397835d8922 0xeae2ff874511c6))) (q (q (w 0x1f421adc5d906b5 0x15cc3e847338aea 0x1f3613c82c08f73 0x15241a1824715cd) (w 0x1e343c5877d0a1e 0x1ddc2b78575018e 0x15e42be876f0f12 0x13341c887710986)) (q (w 0x129c3c28b250f06 0x1e0a3edc6330c7e 0x11bc3c14a0795fa 0x28443ed87909423) (w 0x11b44b347db940e 0x1e0c3ed8793140f 0x28460748c628fb7 0x238c4d286a90495))))) (q (q (q (q (w 0xd92125c63f1676 0x3c3ba497592ea 0xc9250ac009001a 0x1274081842b1446) (w 0x1eea511c1f10946 0x2b9e007800d0012 0x235611088d506c9 0x2f3e00780090311)) (q (w 0xbec17b8d2f1579 0x340048a0e97d3 0x6a44144bf1801e 0x7c44044c3390f6) (w 0x4143d44c6385da 0x7ac37c89169987 0x245a37cc1f10c16 0x171c2fc4cc99336))) (q (q (w 0x33f630583228bf3 0xafa661c1171985 0x135c0d48cc71542 0x2a8613c83550bc2) (w 0x14841eb844d0de9 0x168c2cf83a50396 0x87c27d84ff0a72 0x180c26b81eb1542)) (q (w 0x1a4c54b88f112e6 0x9e415f868f1496 0x14861aa85e30352 0x3304290856b1845) (w 0x1cac4ef8cab0656 0x62c0c486dd0d4e 0x305416c85e50b02 0xc141848d2f05f6)))) (q (q (q (w 0xc24182800906d6 0xc14184800d06d6 0xc24182800f06d6 0x1bf2290c56d06d6) (w 0xc2418285210ae2 0x2202290c9f306d6 0x180c42346dd80d6 0x3343c146f58c0e)) (q (w 0x52c024805e8dfb 0x7c4636405f829e 0x43408b87948297 0x132c26687c69543) (w 0x1bf637e882a98db 0x2c264188b091051 0x42685c6d3154d 0x243954d47801a))) (q (q (w 0x32aa6a4c00d001e 0x25041fc4cab801e 0x31ac33649418442 0x20dc0d488b098d7) (w 0x3326664866c9a9b 0x10ec33e8d4b0941 0x7c43208cd29a97 0x27660f889d899a7)) (q (w 0xd926a7c983057d 0x16dc4af4d5198de 0x2b7c2f6872309f6 0x2e424afc8d71286) (w 0x7d469f4d53850e 0x355e22b891e9aab 0xb126a7c1a91a9d 0x35660f880a704ee)))))) (q (q (q (q (q (w 0x6aa6adc2fb05a1 0xd640d5434d869a 0x17b4279814a86b3 0x238c336871d0d2e) (w 0x17844484d5d83e2 0x2adc464885c9abf 0x20c40d488aa9193 0xd9255bc223122e)) (q (w 0x2512492c6ed124a 0x24b24a2c6ed0c86 0x191c45f4d618c86 0x15246634d638c92) (w 0x359e26189aa9acb 0x34fa6b4c4710f4e 0x8a441f4d6b83e6 0x115c2414d6d83e2))) (q (q (w 0x18442a181fe9adf 0x2bd60cd8af49ae3 0x22c1c989f10819 0x105450e439392fa) (w 0x1a8c2494d738c82 0x2340b344938c1a 0x32dc08f893a8d47 0x1c6638c81629aeb)) (q (w 0x35e63e48d778242 0x2c0a6bdc6e30339 0x1ae26bec5b90b86 0x5c0d64d7f8a32) (w 0x2cca6c0c21f0442 0xb7432a4d8380fe 0x4845e94d8585c6 0x79c2e08b389b0f)))) (q (q (q (w 0xf5430c86b10b16 0x285c4d2870b0a6a 0x251435486ab0d5a 0x15242fe83390dda) (w 0x1ab6092893a87ab 0x36024dfc11d137d 0x13ea339c64f0ce6 0x30ea59cc50f0352)) (q (w 0x225430088910502 0x357c26f888a9877 0x137c4484d898bc6 0x362e44989110bb2) (w 0x14d26c6c07f02c9 0x17f450e4d8f952e 0x364e08f8b1e9b23 0x36560d4856d1115))) (q (q (w 0x1e9a6cbc1130c95 0x363c6694d99820a 0x19b26c7c6010a92 0x28b430c4bf997f2) (w 0x32444c04a2d8a6a 0x16b42db869c9b37 0x367e25f868c9b3b 0x1e9c6d0c53d1355)) (q (w 0x1e0c0ba816f0ebe 0x36963e48da382e6 0x45c4ec4da790aa 0x36a63e4888713f6) (w 0x5ec3c189bf0f4d 0x20c3af893b02fa 0x1e0a4dfc07f0112 0x1e9c49d8179196e))))) (q (q (q (q (w 0x23d42218a59026a 0x59c0b280b50b6a 0x21542bb84e1137e 0x23d42214dab9b4e) (w 0x15ec6d54dad8b6a 0x1e0c16f87cc9b57 0x261c34f8cb71286 0x32408189d90642)) (q (w 0x26fc43b816702ca 0x190c30081f10afa 0x9e46af88550672 0x36ac420882b1122) (w 0x35d43d349879b4e 0x2d40be817b0f06 0x35d64df816702ca 0xd764d286d306b9))) (q (q (w 0x40c0828cfb0f4d 0xe0c2588b9e9b57 0x198e331815a973f 0x1e0a6d7c1f10646) (w 0x26c40b88db1985a 0x95c12e82510ebe 0x45c6d588869b67 0x1f246d9836c9b57)) (q (w 0x1c2c6694db3930e 0xe141c989c69b6b 0x3c464384bf169a 0x59c52c805f0192) (w 0xc141548cdf127a 0x20ac1b580c105b2 0x294c5a64a599362 0x20840dc4cdf93b2)))) (q (q (q (w 0x261c12b82511362 0x5dc52c87a68373 0x9e4616875f0f06 0x19040dc88911abe) (w 0x974128888f1362 0x20ac0f8825f04ae 0x36cc4c388410c02 0x192a0dcc98706da)) (q (w 0x105c4d5498781a6 0x5940418c4694b3 0x311a6d9ccb702c6 0x36cc65b8167023e) (w 0x2ae42bb888c9b67 0x15c4443888f0956 0x36cc62387a7026a 0x23b43978167196e))) (q (q (w 0x7c40b281030642 0x29e26d9c2710c02 0x1e9c4898db78a7a 0x1e0c16f81790582) (w 0xc8434f89431b66 0x59c3af81030192 0x7c44df8d7502ca 0x6e413886011056)) (q (w 0x369c42088550672 0x94415189b09b67 0x6e41b6836b04ae 0x156c4d541b99b66) (w 0x162a6d9c60b111a 0x2dfa551c5ed1546 0xf944d54b7f8da6 0x171622685c49b73))))))) (q (q (q (q (q (q (w 0x27645258103175d 0x181c0f88da91676 0x36a625989fa975f 0x2e926ddc4811341) (w 0x46c5a54dbd88f2 0x53e22c814e9b7f 0x266269868d0132 0x134c34684570c45)) (q (w 0x6e444a8d750ebe 0x2a6a6e0cda710aa 0x1a3254dc1f10c0e 0x68a6e1c4d308f6) (w 0x58c0b284a1004e 0x22320d1c10302ba 0x23f42f64dc58c16 0x23f65bd850f0a8e))) (q (q (w 0x5026e3c5c70c45 0x59405a847f190e 0x22544b384b31782 0x369c03f8dc10372) (w 0x6e426288949b4f 0x5ec3af4dc19b82 0x21546e087a71b4e 0x18842bb85669b4f)) (q (w 0x30b41b5893d0556 0x97c12b82511362 0xdb46d381b9112a 0xc141b541b99b4e) (w 0x9446e4c9b11b83 0x369c0dc836d04ae 0x87c15c831e8373 0x372e2b6888e9b4f)))) (q (q (q (w 0x7c46d34dcd9116 0x9dc6ac89d89b4f 0x35660f8866d0d2e 0x369a6e7c2471b95) (w 0x6926d3c8db11da 0x194432786e309b6 0x78c00a8dd18c96 0x234410f82c303d2)) (q (w 0x9cc13b88db1312 0x1fec4ba86a904f2 0xce432181f10dda 0x15ac4474dd38352) (w 0x194a6ebc2471bab 0x69c05386e503d2 0x1f3454d84d9063e 0x224461d82790296))) (q (q (w 0x18040f887ed10ce 0x374c5974dd9912a 0x219c44487ed1bae 0x224c48989a10a56) (w 0x6e4408889510aa 0x1bb26e9c8411056 0x2472637c1f118de 0x17042f8861d0a9a)) (q (w 0x1a7438e872f04e6 0x18040f888e317ee 0x25da5fbc3390c86 0xecc2cb80a30426) (w 0x15bc4e38aed0762 0x2e245d284a717ee 0x91411e875f084e 0x1f8c4478c6f0476))))) (q (q (q (q (w 0x22543f688670352 0x331a3f1c88d03d6 0x1b8c4bbc54f033a 0x9dc32586510c9e) (w 0x17dc18f8af704f2 0x69c0d088ed142e 0x7c43768c6f0d52 0x2fde0f583390c02)) (q (w 0x22343f1888b1b9e 0x224c48989a11ba6 0x20ac3f6888910ce 0x6e444a88551022) (w 0xfd41c647e39082 0x13ec27f8517071b 0x193c37186bd09b6 0x5432586510ca6))) (q (q (w 0x9dc4c488d10586 0x7a40f1827904e6 0x31bc3fd89750d52 0x18040f88d610dda) (w 0x6a42f183390c86 0x35860bd87a687eb 0x374e16f84810f05 0x1fb4444886707ea)) (q (w 0x2cbc6eb852b112a 0x374c63743f59056 0xfac0ee859698df 0x134c53c848107d2) (w 0x914447875f084e 0x2fda6edc23b048e 0x376c63781a91ba6 0x1f8c1fa888d03d6)))) (q (q (q (w 0x1fb4444886710aa 0x22540dc88111056 0x2a5415f43f59082 0xb8c52147e383e2) (w 0x56c0698dd0952b 0x2fde0f88273063a 0xafc06982dd1529 0x6a46ac8bf7058a)) (q (w 0x19b434b87450cba 0x7a40f8896115be 0x19dc10f4a9583c6 0xb8c0d082be97ef) (w 0x7ac0f88bf698df 0x43c13b8b4a97ef 0x6845fb4dd183e2 0x8940aa82c49bbb))) (q (q (w 0x69c0d08c709bbf 0xc7c089833f1bbe 0x266c57b8dd11696 0x1804336865f0d2e) (w 0x129c5d7411383e2 0x31c25d7c1f106b6 0xb1417180d101a6 0x19b434b81a91aba)) (q (w 0x52a6aec27903e2 0x1b946c286550342 0x2ebc19d8d5d09b2 0x1a5c3f688890a56) (w 0x7a40f886010cda 0x1f2413c811303c6 0x2ebe0f5888c8227 0x3576039857510ed)))))) (q (q (q (q (q (w 0x193c26d81cb09f5 0x1bc329864b0dca 0x6a410f822500da 0x89415b815a8397) (w 0x37862f18b2e856f 0x378e039857910ed 0xc92087c10f1b2d 0x684327810f0cc6)) (q (w 0x7c40d382bd0572 0xc6415d815a8cc7 0x43c32742bb83e2 0x377c19f81a70342) (w 0x266c5a5831f15ee 0x1804336865f0d2e 0x15d44c0410f83e2 0x18044a88b3b0633))) (q (q (w 0x244c44a88930c7e 0x223a57bc84103e2 0x15e44454d97974a 0x377e35089731512) (w 0x379630081f10646 0x2ae46f3c56f111d 0x1d7c20e84d3094e 0x2bdc4468de500ce)) (q (w 0x25443978b3b1302 0x20ac0f8832311da 0x36ac0dc86011022 0x18fc48988410f92) (w 0xdaa57bc8951126 0x222c26f8de5999a 0x2224433852b0396 0xcfc2cc88110fda)))) (q (q (q (w 0x20ac6e88af70676 0x258456f866d1336 0x224c31f8b4b04e2 0x6e448988950c02) (w 0xfd43e48dab03e2 0x377458a41cb9082 0x223415b806d00de 0x2d2c32e899b0396)) (q (w 0x222443387450cda 0x204441581f10fda 0x1f246d581b90c02 0xcfc449863f1226) (w 0xfd4420889515ee 0x3746481888c8397 0x1d7c47c824900ce 0x106c20e897d111e))) (q (q (w 0x27ec25a84d3081e 0xd043d381cb1302 0x204442081f115ee 0x72e3e488950372) (w 0x222c15984df1b39 0x22244338a9502b6 0x7ac44685990fda 0x9c40f887450cba)) (q (w 0x357431f860113b2 0x7ac4468dab1056 0x261e06889868567 0x261c0ad821d0589) (w 0xcec18b8c6f0c9e 0x19b432e86970566 0x1fb444488670e8a 0x36ac300882b03e2))))) (q (q (q (q (w 0xc640f181e90c7e 0x244c0e581eb111a 0x1f2444a88111126 0x37320e5c8410372) (w 0x21da159c2250352 0xacc54ac0730ade 0x25cc59d8641111e 0x2bde3e486a112a2)) (q (w 0x19b432e899b056d 0x9944d842b78e8a 0x56c24086fc9b3b 0x1a146f4c65d1bbb) (w 0x20ac15b86410566 0x19c6db875e856f 0xc8c1a087a7056e 0x20ac0f88af7064a))) (q (q (w 0xade3e48dab0c02 0x1a8415e89730449 0x2bde0f883231b5e 0x254432e82bb0649) (w 0x198c112867f0d0a 0x7c457b833f0676 0x178c4458de30c02 0x1fb44448867056e)) (q (w 0xade3e48dab1056 0x324415dc4b114f1 0x2bde25a8c908cc7 0x198e4c0866313f5) (w 0x136c27d42b7856e 0x37a43a24daf8dc6 0x69c0d08b149bc7 0x37526f4c1e303d2)))) (q (q (q (w 0x7c46f18deb8c82 0x7ac4468dab0c02 0x37b65df86fc9bc7 0x72c15b8de30f91) (w 0x6e44088841112a 0x37866f0882a9bc7 0x37846ae83191bc5 0x72c15b81eb111a)) (q (w 0x6e43e488951022 0x377c18f41cb9082 0xade13c860103e2 0x1d7c47c82491ba1) (w 0x106c20e897d111e 0x1e9c25a84d3081e 0xade0f882b70682 0x134c6e8c4b11355))) (q (q (w 0x1d7c172841d0f06 0x5640ab80671262 0x43c4c089fb056e 0x1fb444488670c7e) (w 0x9e46af87c9112a 0x25cc15942b79122 0x377e41581f10d42 0x221c3d384b51b79)) (q (w 0x377a6dec117020a 0x223c6de8325152a 0x1f2444a860103e2 0x43a6efc82b04f2) (w 0x224c6ef86410cc6 0x1fb44448867056e 0x9e46af87c9112a 0x30ea15bc82b1122))))))))) (q (q (q (q (q (q (q (q (w 0x7c44b081130e2a 0x18fc6af88910c02 0x44e18c8281112a 0x198e3e48dab13b1) (w 0x198c18d8ded02b5 0x18040f887450cba 0x9e46af87c9112a 0x1f32331c82b1122)) (q (w 0x20ac0f88ded0b4a 0x36f46ee86651286 0x7c43318641111e 0x35744488d5f112a) (w 0x223441581131126 0x20443e482b703d6 0xadc0f5888d0632 0x6e440888410396))) (q (q (w 0x6a4162411387ea 0x15cc0b1888b0192 0xade0d48b2e8397 0xdb413482651b91) (w 0x2c54032875e8cc7 0x26c40d381a104c6 0xc14184821f0442 0xcfc1b6836b0476)) (q (w 0x22244338b4b0646 0x266c59d89510fda 0x1960f886010cda 0x19964458ab91b95) (w 0x35760f585731119 0x2aae0f881eb1555 0x72c445831d14d9 0x266c08181f10ae6)))) (q (q (q (w 0x1b944bb41cb8d2e 0x69c0d08653162a 0x7ac55582250352 0x2a7c4cd81cb111a) (w 0x22244338b3b0cda 0x166430081f10fda 0x221c06381190236 0x59403188930c7e)) (q (w 0x69c325431d8206 0x17040f586b3044a 0x187430d888d0a9a 0x19b44d2899b0396) (w 0x1fb444488671676 0x31c31f860103e2 0xe1408581090742 0x12c425a84af0f4e))) (q (q (w 0x18c18e8933094e 0x72e449810302ca 0x32411188010585 0xc760b2816300c6) (w 0x13fa2a6c36d07e9 0x2c54372801909b6 0x32416182e31b0a 0x660f8806302ce)) (q (w 0x64111823b0a99 0x37a444685731116 0xc8c0f581e903c6 0x25444cd869715be) (w 0x2cec336896113b2 0x7c43f6888910ce 0x224c31f85990c02 0xfd408989130396))))) (q (q (q (q (w 0x20ac0dc8811112a 0xb6416040199082 0xb8e03182228397 0x6922a6c1f114fd) (w 0x9dc58a86530b3a 0xdbc0648978834b 0x87c031823b02ce 0x31c00c459d844a)) (q (w 0x24ea00cc11307ea 0x48c08e89c714f6 0x1ace0b181670096 0x250c31e82c30192) (w 0x19b2400c68112e6 0xafc34b8977818e 0x200410f831712f3 0x7c42b9888b0352))) (q (q (w 0x20ac2d289131022 0x14e2536c36d0476 0xb040ce8b150086 0x59c32780c90cde) (w 0x18c0d481a70342 0x266c34b8917043e 0x7c459d866d153e 0x22340638a7f83d6)) (q (w 0xdb43d3823b14da 0xd0419f833b0b4a 0x224c489863f0032 0x20ac3f6888910ce) (w 0x166442088950c02 0x6e4408811307ea 0x19442888dae8033 0x161c27e4511962a)))) (q (q (q (w 0x1c41c5822307f6 0x78c08189d90a22 0x1a5c2ce831d03d2 0x35644b986c711e2) (w 0x223c3208cd30cda 0x15d42b580c710ee 0x1fb444488670a56 0x6a42cc860103e2)) (q (w 0x334c331888e80e3 0x40c67e438b92e6 0x18c347816512a2 0x7ac0f882250b3a) (w 0x1444063838a8a23 0x1c60d48071111a 0xe2e4b98cd31b95 0x2a5c29b80451629))) (q (q (w 0x334c2a4823f1556 0x18c11082b30c82 0x2224433810302ca 0x69c30081f10fda) (w 0x7ac1c585110342 0x1c44458573111a 0x1943208dcc8567 0x15cc44681eb0566)) (q (w 0x29e2032c0711116 0x31c03240718986 0x6a463a4065912a 0x15cc2ba888b10ee) (w 0x334c53f8973111a 0x7c43f6888910ce 0xace32085990c02 0xaca1c5c0711921)))))) (q (q (q (q (q (w 0x223c131875f018e 0xc1418486631362 0xdb41b5823b05b2 0x2254032833f0676) (w 0x15cc5fb888c80cb 0x6403285e31116 0x210408983f51056 0x2b72159c1b91022)) (q (w 0x223c3af8a6d8492 0x29e4207841f0842 0x1cbc33284a709a6 0x204435088ed0e16) (w 0x321c210808e8d43 0x134c4da8a791036 0x19fc4d28665094e 0x5940b182b3004e))) (q (q (w 0x33f418f81030572 0x225430081f10d42 0x222c2b9888d03d6 0x20ac00c80650bc6) (w 0x2044420811307ea 0x1c426946658372 0x40c15c832494ff 0x266c32f81650566)) (q (w 0x2b74481870f00c6 0x198c4478a7f081e 0xd041b687a70476 0x15cc44681eb0cca) (w 0x6403285e31116 0x6e4408882b03e2 0xfd442088950c02 0x40c18e40198226)))) (q (q (q (w 0x7c433689d90d2e 0xace06381a900cb 0x250c54d8a530589 0xae633f868112a2) (w 0x357c0f881a90566 0x1996415889104f2 0x9e46af860100c9 0x19644a863f1122)) (q (w 0x2bc22586b5085d 0x16844d786e30916 0x1cf452589a509b2 0x58c18e80c90d1e) (w 0x8ec171431d8206 0xb64064836f02ce 0x144418e854d11d6 0x225430081f100ca))) (q (q (w 0xa0444882791abe 0xb740578c7080cb 0x30ec2d081e903c6 0x292c34b831f1bb2) (w 0x2cec33689d912a2 0x357c30081f11556 0x225431f889104f2 0x2be0d081a70502)) (q (w 0x8ec4a181cb06dd 0x7c418f8c5b0d3e 0x1e9c67d88868397 0x42608181090232) (w 0x1b8c16e84d90e81 0x42432586510c9e 0x3240e581e903c6 0x40c0b2816300c6))))) (q (q (q (q (w 0x9e43f6888910ce 0x26ac54085ee8213 0x26bc24388871742 0x235c38a872f0b42) (w 0x42454d869f11da 0x9e46af8601111a 0x2a02084c63f1122 0x223c53785ef08f6)) (q (w 0x1864253854909a6 0x23b446b872f135e 0x7c40f5831f0d3e 0x72e31f82790c02) (w 0x357c0f882b900c9 0x2ba032c89104f2 0x1940d381a10212 0x224430086650396))) (q (q (w 0x225431f882b1abe 0x17ba032c8930502 0x2be0a589890e3a 0x169405741098352) (w 0x22446af863f0502 0x292c59d40af912a 0x2d345298b4a8397 0x72c61d84d903d6)) (q (w 0x9e46af860103e2 0x72e44a863f1122 0x7ac48b89bd1261 0x1d0434984d912e6) (w 0x72c35980c90582 0x2bc0d086550dca 0xdb43d3823b0212 0xd0419f833b0b4a)))) (q (q (q (w 0x224c31f828100ca 0x22540f887ed1112 0x20ac44882791abe 0x9e40f882b880cb) (w 0x225430082b2815f 0x2bc288888d1bd6 0x9e46af88950352 0x204400c882b1122)) (q (w 0x6e41fa81131082 0x59432c8140815f 0x72e0578b308213 0x72c0f586a1063d) (w 0x9e444a860103e2 0x194057882b1122 0x20441fa81130032 0x21da057c8410372))) (q (q (w 0x2004111806b0716 0x31c50e41cb83e2 0x1d7c0e581a91662 0x223c20782630c82) (w 0xc243318a7f1362 0x1e9c11d82d9060a 0x2bc1a0836d06d6 0x44c00c8d5f00ca)) (q (w 0x7c444a860107ea 0x6e4408882b1082 0x7ac6e7821e8033 0x1960f884df111a) (w 0x2be4158d890a75 0x13642cf85c50b45 0x193c32a866f0e36 0x72e26f853a8227))))))) (q (q (q (q (q (q (w 0x10bc32881e91b7d 0x167c2d185bb0156 0x1ad40f88b3b1496 0x310458387228567) (w 0x260c39142b98352 0x14dc25d8aa8863b 0xe2e08d8045110e 0x3240aa815f0f91)) (q (w 0xb0a0aac0630206 0x89411d815516aa 0x7c4191815f843e 0x143c6ea43f58352) (w 0x6e00d84fd090f 0x1b9426d848709f5 0x69400d82c31b0a 0x22341fa81e903c6))) (q (q (w 0x7c43f6888910ce 0x57c67e43f58352 0x290a0afc1f103d6 0x7a40f182dd0036) (w 0xc7c63782bf058a 0x7c43f6888910ce 0x9e41fa44bb8352 0x2b7c0af888d0976)) (q (w 0x35644a8899b0d2e 0x6a459d866d12c2 0x152c663415f83e2 0x1b8c2b6819d111e) (w 0x42c25dc651162a 0x1fb444488670f4e 0x136e13b85991116 0x223426d838b0975)))) (q (q (q (w 0x9dc6f485730646 0x7c43f6888910ce 0x6840d3888b0b32 0x13642de859e8977) (w 0x2c5226dc6e3031e 0x1b43284015802a 0x78c10f406d80de 0x1472037c1f1040e)) (q (w 0x245c29b8cc70086 0x81e0f882070412 0x155c48b85b7174d 0x151c1eb80430c42) (w 0x1c0c0ce8cc70a72 0x2c5432786550cde 0xac42b9888d040e 0x219c1398277062e))) (q (q (w 0x183c0f887ed1112 0x16640d081a71116 0x17b42c285568413 0x188432985b70e06) (w 0x14e42a383d7008a 0x1e9a158c60f198e 0xac2085c10b0716 0x245c103865315de)) (q (w 0x219c1608155014e 0x169408581f10fda 0x222c5a58573111a 0x1a5c4cd8b3b153e) (w 0x7c44b088d70cda 0x222c1048d5d0b32 0x19b44cd8b3b153e 0x69c0f8896111ae))))) (q (q (q (q (w 0x1b942de86548217 0xacc05584d90b42 0x7c459d8a4b09b6 0x89402080148157) (w 0x15ac44681eb19fa 0x91c120823d111e 0x1a5c1b287230586 0x19b44a886af1336)) (q (w 0x1fb444488671676 0x560d4864703e2 0x23440d2801b0585 0x1aa40f481e31312) (w 0x22346eb83651aa2 0x7c43f6888910ce 0x259a00dc1a90c8e 0x18c26980a10766))) (q (q (w 0x3240b187c88083 0xb0c0818153034b 0x1a044a889430646 0x10454481538cfe) (w 0x914447875f084e 0x7ac6a8823b048e 0x6a432381f10036 0x375c5d74015802a)) (q (w 0x6e0f887fb0fc6 0x191c00d82790029 0x91c6cb40158352 0x1c1447e8d968037) (w 0x87c34088db11ae 0x224431185cb0036 0x191c0f88279062e 0xcdc3d384c50352)))) (q (q (q (w 0xae44474041802a 0x81e31285470ab2 0x1d7c104c42709a5 0x8f61238245111e) (w 0x81c44681eb043e 0x104391869312e6 0x5419b87a7098a 0x354200ac1f10352)) (q (w 0x15cc44681eb1b9e 0x54445864703e2 0x224c48988551342 0x20ac0dc88110032) (w 0xfcc1dd40419082 0x331c29c8551091a 0x194c37186bf033a 0x238c1918b150ca2))) (q (q (w 0x1aa44768a170bee 0x9e40f8836511aa 0x22346e7820784ee 0x69c0d08de90ae6) (w 0x1fb444488670082 0x268400a888b0c8e 0x64449891310aa 0x210441581b91022)) (q (w 0x90600a8b308083 0x23b43548dcf06c9 0x10412081eb063e 0x54445864703e2) (w 0x224c48988551342 0x20ac0dc88110032 0x5459740419082 0x204444989131342)))))) (q (q (q (q (q (w 0x210441588550372 0x239434042b18032 0x191c0f8801b043e 0xace47286fa8037) (w 0x19bc0ce82b9998e 0x223400d81a10c9e 0x151c2db85cb0562 0xc5c44886250c46)) (q (w 0x191c3f6888904f2 0x224c48989a1002a 0xcd441581b91022 0xcdc3d384c50666) (w 0x6442a88410082 0x8f611e831c8037 0x2a7c053838b0ca1 0x219c59d8b4d1696))) (q (q (w 0xae2158c1f10fda 0x189431185470b6e 0xae63238599033a 0x14da18ecafb138d) (w 0x151c51183b70566 0xc742a086250b6e 0x1892159c4c5111e 0x1bf43e4431d898a)) (q (w 0x116459f85668717 0x195c1f289ab0906 0xacc2c0831d09a6 0x5432382b91122) (w 0x244c26281eb0a56 0x19bc158882b1126 0x69c0d0818f0c9e 0x6c12081eb047a)))) (q (q (q (w 0xcdc19987a7098a 0x26843238041066a 0x7c43f6888910aa 0x6e4408882b1082) (w 0x5648988930032 0xb0c0818dab0349 0x1060f881528037 0x1a5c19181550585)) (q (w 0x7c459d866d12a2 0x20ac0af8b2e82a7 0x23b446883f482ab 0x69613c88db1312) (w 0x223c0d2871d14f9 0x554597888d0ad6 0xb0a0aac82b111a 0x55c0ac832313b6))) (q (q (w 0x89428881530f92 0x1060f581f10082 0x2cec4a88a9f0975 0x6a413c889103e2) (w 0x55e0b8875e82a7 0x36a44b287831856 0x31c0acc7c91302 0x5540208153034b)) (q (w 0x6c67e40419056 0x19fc34089511286 0x2a543e4401b83e2 0x7c400d82250a22) (w 0x15ac4468d9503d6 0x20ac0208645111e 0x1f24036818e8037 0x89410f859d0486))))) (q (q (q (q (w 0x219c4cd869700de 0x1060f887ed1112 0x1f244c089650df9 0x20ac567806f818e) (w 0xadc020866d0cee 0x7c42b5888f0c8a 0x25bc37e40419056 0xb0c2ce87c900e6)) (q (w 0x20ac4cd8697044a 0x556558854082a7 0x994447423d93f6 0x19b4063823c8483) (w 0x42a0a9c1530e52 0x7c40a981a9034a 0x9e400d83171122 0xc1c6ce41539056))) (q (q (w 0x6961b58c2d06da 0x13840ea8b910621 0x6941b5856d06da 0x1040a98645111e) (w 0x244c449801b062e 0x224413b827304e2 0x21042d2882b04f2 0x5400c81b91022)) (q (w 0x2cec3228dca8037 0x250c44582c100de 0x1f8c34f89510352 0x10641581f1063e) (w 0x36ac59781a90a99 0x31c0af41538f92 0x19140a985731116 0x7ac446856b111e)))) (q (q (q (w 0x1062d2882b0082 0x1a5c38e823d0cd9 0x1bc08541539312 0x7c415f82c10352) (w 0x54a020c0411056 0x7c4020869712ee 0x8ec6a7888a8083 0x22340f5836d0ada)) (q (w 0x104322888f0ad6 0x21042d2882b03e2 0x224c00c81b91022 0x10600d80151226) (w 0xafc32881a909b5 0x7ac0f481e318de 0x292c34b80d301a2 0x2cec3368b4d1696))) (q (q (w 0x261c327406f83e2 0x26c40f481e3052e 0x8ec13482650442 0x259443b807306da) (w 0x2232068c2c10dfa 0x254419281eb0ad6 0x31bc06840d383e2 0x223c069867f0d1e)) (q (w 0x36ac0ac806f0c8a 0x1fb444488670f92 0x244c449882b03e2 0x12cc0ae406f9122) (w 0x7c44bc40d18346 0x1892085c9131056 0x54e25984d31b72 0x78c055865109b5)))))))) (q (q (q (q (q (q (w 0x8ec5a5891703d2 0x58c1b680630206 0x292c4cd80c902ce 0x25b459d866d169a) (w 0x219c4b2887702a6 0x224c0f887ed1112 0x6840d381a91122 0x5660f88cde8157)) (q (w 0x20ac0ac80c700dd 0x31620acc06f1226 0x7c45a68b4b0196 0x34419e818f018e) (w 0xaac31184c50f4e 0x28840ea89b1052e 0x1e0c0ac836b06da 0x42c0d381a10156))) (q (q (w 0x20ac3f6888910ce 0x2ae408806f1226 0x19fc48b806b10ed 0x15ac069888d0ade) (w 0xaac31184c501a2 0x9ac4d8875f185a 0xdb40ea823b04ca 0x2ac322888f06d6)) (q (w 0x224c40881f100de 0x5400d80410b4a 0x5600c81b91082 0xcdc6e384c50f4d) (w 0xb7c6dd87828037 0x2232020c8551056 0x222c103806f8396 0x35440d481a70342)))) (q (q (q (w 0x7c43f6888910ce 0x1af41c640ab9056 0x194c27d84ff0a2e 0x194067888b162a) (w 0x78c6f489750586 0x277c26a80ab03d2 0x2224433827104ee 0x262446d882b0fda)) (q (w 0xd9435488e311a2 0x1bc445406583e2 0x1fec18f81a903d6 0x1aa4476882b00ca) (w 0x369a032c1f106ca 0x1aa403280af175e 0x19641581f106ca 0x5f45f984270ebd))) (q (q (w 0x194324888f00df 0x6c02084810f06 0x546ed80191082 0x6e0dc881110aa) (w 0x168c2df848b085d 0x1b8c36784d90b3e 0x78c32886530226 0xc7c05381eb03d2)) (q (w 0x1c4447187cd1536 0x69c0d0898911da 0xd943fd86a90352 0x312020c27903e2) (w 0xf9461886270b9e 0x120423c86d907ce 0x1e9c2628a7f14f2 0x1bc3c14065866e))))) (q (q (q (q (w 0x104324888f0902 0x183c3f6888910ce 0x20ac4088ddb0bca 0x22446af8dd300ca) (w 0x20ac42088550036 0x6e00a80190372 0x6453c84c11b8d 0x17d43114041802a)) (q (w 0x1be0bb875e80cb 0x29e2b984e50a15 0x2ae0f889ef0295 0x67c0d480a71115) (w 0x1d7c43b806b0156 0x98c20c83af074e 0xc2403289b112ce 0xdb41b5823b060a))) (q (q (w 0x22444158d5f17e6 0x5400d80410b4a 0x640dc88111082 0x10242ad8a78802b) (w 0x18c431481548037 0x210400a860d110e 0x36cc31240418032 0x19630688870966)) (q (w 0x121c0208b0d1705 0x134c4458483081e 0x224c17285730cae 0x221c25986291056) (w 0x22442b5888f0c1a 0x1e0c305888d0c0e 0x210400c801500ca 0x221c44884b30036)))) (q (q (q (w 0x182c3068607111a 0x564208019002a 0xc8c18f80ad17b5 0x135c6c7401983e2) (w 0x10615586208037 0x59a032c5d91121 0x7c448b80ab80c6 0xee454e40af9336)) (q (w 0x6bc67640cb8c1a 0x134c2108a78819f 0x344212896681a3 0x5f43c140d397e6) (w 0x245c5318cfc8217 0x5e43d3411383d6 0x32043c1811f02ab 0x1d7c0b381651b86))) (q (q (w 0x368c3e48d75137e 0x1204085875e82b3 0x11fc3c140d181a2 0x12c43d3838502f2) (w 0x1e9a085c4b5095e 0x105c0bd89c70246 0x370c49c89ab0ebe 0x5762698da30f92)) (q (w 0x10746408bb5138d 0x11643af87a71622 0x1e0c241817d02f2 0x134c32b80d102ba) (w 0x5766d187c9055e 0x24ec3af8c091ac1 0x59c53d804b0102 0x1f2415780d91272)))))) (q (q (q (q (w 0x57408589c71b46 0x2a3407e86d882bf 0x105c0bd808f0f4e 0x26ac3af8b5f02ce) (w 0x368c3e48dc301b2 0x5442a815909a6 0x3204593893a82b3 0x1d7c3d38b111812)) (q (w 0x120c0be817908b2 0x195c06881590f06 0x21546d187c9002a 0x223c123897481a3) (w 0x2644449856d0c8e 0x2c1416c8301033e 0xcdc0a080071746 0x26fc4088d69028a))) (q (q (w 0x24e45af816700c6 0xabc42081f101b2 0x42c6d187c9002a 0x362c446415990aa) (w 0x223c123824b07aa 0x135430883d91022 0xbac1ad8891170e 0xce41d08a7f1126)) (q (w 0xe14221868d0c86 0x14f460484bf112a 0x5e43af87a7098a 0x18340ac878302fa) (w 0x344253810b110e 0x7c43f6888910ce 0x368c3e480151082 0x47c64640d190aa)))) (q (w 0x1d7c3d38b1917a6 0x1e0c4e3817d02f2 0x3440ae815f0216 0x5442a8da30f92) (w 0x1a3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14499438098204019736582),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,14362820790),(12,427414925892076731037272061131940495179816),(13,2535593389066516912761321021726762),(17,12885680192),(18,7674741834561635860620),(31,5050852365374812762992500056113287),(32,139104060121269),(46,118209916428351),(47,8117486221324723585168),(48,1067447680156934282),(50,133055269249143),(54,122406174417886809864421391),(55,117657408086041),(56,16711917725),(76,120958158610577),(78,120407194714251),(83,1089998668676251814),(85,10671538191),(87,130872086713497819736834095),(88,856691382891383663474338119699),(89,87421241958547),(96,6678496061240477114512),(99,12953313375),(101,109411771653779054783848495),(103,73146875104243433854066857),(104,14362869946),(105,16980582545),(131,12765709898993713274909),(132,8043618173089699971210),(135,11693407055852025952916019509374313392929077739551),(136,122407096840658888262115334),(137,264937908971150433195214979086),(158,837756402579759239),(165,93696104969681552993083430),(167,120960574529676),(169,16980336793),(170,117658213687321),(171,117657408102425),(176,13688060629973163999288),(195,91819019944070),(196,94018043199622),(197,98416089710726),(198,124804368777350),(199,14905419600110310195234),(200,92918531571846),(201,95117554827398),(202,99515601338502),(206,194621209362531),(213,10603716638),(214,10847144912192706764806),(222,842274847291949210),(223,16443343048),(224,113810125013131),(225,12416393279),(226,1139547061408850093),(238,8597119583838369095820),(246,10994736881380184383498),(248,516155),(254,981884786002575423),(255,1053937981860438154),(256,132504104452159),(260,16175038609),(267,8620303888645783627377463232553007),(268,968375087236792467),(275,58337570707452373950128295),(276,12550848575),(277,102816283811987),(278,109412288162616967747461162),(280,8633918500243850543278),(282,1139544862251368620),(283,16980476123),(288,963876435009052784),(298,8154424767462272884882),(301,76473708765688922161709233),(310,7084382987553988771984),(317,282280554095039643588122443794),(318,11289920815357093109778),(320,1135040161366614133),(322,819734300642762777),(328,837769598330101906),(329,1089971177462849682),(330,599232499111751435999570624679),(336,133604085973038),(346,981886983818403975),(349,16711917787),(369,11142477469355365228582),(374,95663820357678),(375,2028399433919380983149711151349784),(390,102816753819818),(391,7084391984856363483200),(396,129206978855007),(404,842270998262947987),(419,76171477315281164759933111),(422,10603733055),(423,65893320073950822701056135),(424,132504104657065),(425,968375087236792473),(428,10603716655),(429,37783396492988639789695036),(430,567631366935083183760035983048725752152090),(435,1135028616763613340),(440,106115221495975),(446,30226244894692669781499910),(453,963870386419859479),(455,1468229558448218118),(456,1761484),(457,65894279520840177327095943),(458,4125982263875466745008807478988652936881299506),(462,133603213631642),(463,126458200121478),(469,330784038566516350808587468363358592794650),(474,2596457946922180315549132560752669),(482,8929282598548832698575),(486,8634062630277010899082),(492,1974499),(502,5111781311830583937523975525310631),(512,102815746965555),(513,133605831188693),(514,7084297404314104045593),(515,7084252354570109820987),(516,1139547611231781084),(536,1522279351851835410),(539,968389932053233811),(552,133055739748507),(564,16711868620),(565,14430077081),(570,1139530562760556622),(585,1906774311216278323433512003518490),(591,986403780873633931),(603,139102919499930),(620,194620672491619),(622,136355885244595),(624,15705358563),(625,16242229475),(626,16242262243),(629,2535600817311215543840439949131810),(655,13282196222757367775272),(656,139104932995265),(658,131957033582760),(659,74962293209714411527602344),(660,16108036281),(670,13758603409),(672,16980541659),(681,2535581007851665260734022372622370),(689,9335169527061702672557),(712,16711901392),(713,170161290407195015609613930756355599433762),(714,130307833077937),(722,1581113),(729,8486470663288825110678),(740,118211594494102),(744,1139547061408858292),(746,932332543839166510),(756,124526480408519690563682384),(764,1139547611231748280),(776,1859759),(783,21270183513565901537836806884918157372),(798,15643415502336132104254),(805,14351864145614343323654),(806,9335133471323024957615),(807,14315123789751604543522),(808,14942159955973048975366),(810,15089887040847405711394),(811,1802441),(812,10671513742),(813,20106865613482366968483541731550371862),(814,3514655),(815,3547451),(816,16980476117),(819,113810125045899),(820,3547423),(821,14499591230488700059682),(822,15938563407515484930110),(823,3187043),(824,990912328437547147),(825,3367551376800435427685103380448792050972033058),(827,1581105),(828,3350823),(830,120410617782426),(833,11179303436498420613182),(835,2596428235151315378489095767769102),(836,968374535870169230),(838,14228791441),(840,1094498968359362743),(843,3547447),(844,13960306888),(845,14765629585),(846,316949526759199150935728701496),(849,113811198828694),(850,1693419988130340967),(851,80273610948675),(854,7896048723000072159366),(855,3547457),(856,14020088512500382261301),(858,3318099),(859,100616656593031),(860,15052993570294320398402),(864,3023183),(867,3481935),(868,3514703),(870,14942313105852063088706),(872,2941275),(873,3416411),(874,3039579),(876,13758603412),(878,8929151935873978343439),(879,12953444497),(880,711649014735487006),(883,968389382498336903),(885,13577348635934796931113),(886,11806479192865622130736),(890,128655343706227),(891,3023211),(892,32644945066125572801159182),(899,1053937981860438159),(901,3481969),(902,134702725243050),(904,3383667),(905,3039591),(906,3449203),(908,12550660250),(912,4464634545523806453830),(913,11437526296992653131814),(915,833262149740863630),(917,1035908187906162790),(918,1089951383434608754),(920,2596457951153826611658494940004412),(921,113810057543710),(922,14056995511447355031656),(925,869296994879168658),(927,2596457951153826611658494940250174),(929,1080944184179867760),(930,15790989454925808517182),(931,702641815480746012),(936,309519165923766777377276010522),(937,58337570711955972033077294),(954,684627416971264024),(972,1116972981198831736),(973,139104933011692),(988,127004197077022),(989,1053922586415644778),(998,767558491911644794567556259862),(1005,121506236194840),(1006,911187042852144603715137839207),(1008,819735405792378934),(1011,15680281961188467228714),(1012,8966104026349072146571),(1013,4612231017210527072312),(1015,2596450522303779527950940601040922),(1017,981864992377716826),(1018,16980517069),(1020,227808473242741080245412249614),(1022,94905288935628472513347613),(1025,134156726722611),(1026,1135006073687965820),(1034,16711688375),(1035,11326598117525976858630),(1036,139102986576077),(1037,16711819471),(1040,16443252917),(1124,8855301942176215605295),(1125,14228791500),(1126,16980476104),(1127,9003105606939157643476),(1128,3383655),(1129,316948317316753594907674402878),(1131,3449209),(1132,3088753),(1133,3383599),(1134,3088687),(1135,138553096478876),(1136,6899906536318096859289),(1137,15237587132714521968702),(1139,37783396443447392137895961),(1140,316949224417000725292958285862),(1142,3383611),(1143,118208171548814),(1144,3481959),(1145,316947410622438425180156444710),(1146,133605831123122),(1147,36876702132791713634959422),(1148,129207314849999),(1149,14228791499),(1151,309520677302469803284835729470),(1152,91277699689437103546294314),(1153,2535581007247054731934273276076046),(1154,100617260548135),(1155,113810125037703),(1156,6789226074074862731402),(1157,105565331374143),(1158,128657491705979),(1159,102266795728959),(1160,136354878636151),(1161,136353804632183),(1162,136354878374007),(1163,91277847263391892245962766),(1164,102266258858047),(1165,309521583996834513707028054072),(1166,2454431560583041301546289728946210),(1167,1135043461982617785),(1168,824256598411174023),(1169,98968060395688),(1170,6490995067486281900185168499900464),(1171,316949224417041260440665391152),(1172,2596457950851595143243489612333104),(1173,37783396483988588098682928),(1174,21270183535852146790855978928931536944),(1175,1139544861848199306),(1177,14765744282),(1178,8634067138824709456076),(1179,118208171557017),(1181,117657543196806),(1182,136353804820632),(1183,8855396535364604199056),(1184,1906744597028558015456429025345550),(1185,3449143),(1186,2535603290470436059051997159424048),(1187,102266796490815),(1188,707150362641645626),(1189,3383643),(1190,139098758217868),(1191,1135026965348048954),(1193,316950432973840415854866948125),(1194,1134987379708313724),(1195,864771402066083904),(1196,837749804301860922),(1197,10884029409635961733186),(1198,2028448957264014187371642338213922),(1199,573075883791680385716032233651719182409766),(1200,15495841549746455691326),(1201,14765646029),(1202,16980238489),(1203,16980353224),(1204,711654507393826841),(1205,139102986444973),(1208,16980336794),(1209,3481903),(1213,105558351282222),(1214,14228791503),(1215,120409074057375),(1216,117661569892447),(1218,932356186828955793),(1220,3383607),(1221,52177148344206597112451215731802472507),(1222,139102919491794),(1223,515043509754858294182025461899),(1225,1117005969500332110),(1226,5111781311830583955540573393682601),(1227,3514715),(1228,2596450522303779392819309930921998),(1229,3547439),(1230,13356005721448725102666),(1231,12953444525),(1232,1117010368218447929),(1233,139103053766856),(1234,3416445),(1235,113812004135051),(1236,819739253143093302),(1237,1671321),(1238,9298028306845622304814),(1240,117659825176744),(1241,869297544836251801),(1242,12215066743),(1243,1116992773750186014),(1244,810742502202261534),(1245,96217939001483),(1246,10670530575),(1248,102815008759955),(1249,7933045820878834753671),(1250,7084265876919165763648),(1251,119861130412127),(1252,1116998822675251352),(1253,842260551895662682),(1254,788217356300238987),(1255,842269348257251467),(1256,105565331505215),(1257,995405479415865374),(1258,599229175598864247485581377675),(1259,1116998272918937664),(1260,316949526648410569313740013594),(1262,1053937981860438171),(1263,1139547611231699122),(1264,120410952949907),(1265,3383631),(1266,1134993976173994014),(1267,136352327803005),(1268,136353804197953),(1269,136352327802993),(1270,16175038669),(1272,119860660625546),(1273,16174817453),(1274,102266259619903),(1275,12953510041),(1276,927837191353917486),(1277,119861130018911),(1278,990912328639307915),(1279,1134992872366907451),(1280,990912328639324365),(1281,105564794503231),(1282,1117012564959494239),(1283,16980353239),(1284,1117005967889727583),(1285,9298248997517256466510),(1286,824241204979908742),(1287,927821796849270862),(1288,7932816107608877383704),(1289,1035923583082487942),(1290,810742502202212376),(1291,3383659),(1292,37783396492999086157127754),(1293,7932924208294122405951),(1295,69520060747405050101547142),(1298,3039553),(1299,120409073901718),(1300,64987400504012844940984455),(1301,118210050646163),(1302,2596457951153752788652853595439146),(1303,136903896195275),(1304,1035943925054292115),(1305,12550750259),(1306,12549775403),(1307,102815008735379),(1308,15200693644017347133496),(1309,1040449725516660871),(1310,102816753819802),(1311,15200693639618629337136),(1312,11474154062865580212238),(1314,6899798441129872670736),(1315,98416962257043),(1316,9298275992726473170974),(1317,3416435),(1318,3088755),(1319,299616552599050415966396022834),(1320,6752292044734167334958),(1322,100615985512595),(1323,120408805466259),(1324,14027448473),(1325,113947862964516032384262166),(1326,37783101309053563100954672),(1327,916113412504594915006008148018),(1328,6287977815932801275042511207194674),(1330,1116976274834137143),(1331,9150422825756194070571),(1332,120410953343179),(1333,1094477526070542490),(1334,111225787599529898594918417),(1335,16174973137),(1336,118208171458695),(1337,8043465029807218565175),(1338,108203214751035348977377327),(1339,3121467),(1340,2040012),(1341,113810125013127),(1342,13872496541113814605880),(1343,16711811229),(1345,916112505662629218849355423799),(1346,11179303435948664881208),(1347,1139531116342493384),(1349,136355885498548),(1350,101167351849095),(1351,927828394320977935),(1352,16980344949),(1353,990912328639144083),(1355,3481963),(1356,11621998264422006079530),(1359,3416427),(1360,711654509138894875),(1361,62481180355061539810468584377324863536),(1362,106115154444457),(1363,104576031414278396255133725),(1364,16980344941),(1366,601703846640862854327546560650),(1367,10671538203),(1369,12550660235),(1370,14161502355),(1371,6125867125761139547940346212507662),(1372,14020088508102268911676),(1373,14430118095),(1374,9298276039463032750258),(1375,9150449786876590481433),(1376,8486326530506415587462),(1377,12953510057),(1378,968389382498779286),(1379,14765686987),(1380,139104596926637),(1381,2596457951153937301133983937396786),(1382,8486326528306385674374),(1384,8966104026349407781003),(1385,702645114417438744),(1386,7084382989751668965434),(1387,1090000867967975594),(1388,62871522110316104501043340),(1389,1094495120404332698),(1390,13577366650333239574576),(1391,3449191),(1392,118209782210714),(1393,14832730312),(1394,69519986937908557633470598),(1395,1053941280395296874),(1396,1121483178768482438),(1397,1810641),(1398,14832853192),(1400,12953518129),(1401,936862535503896711),(1402,1116998273120706712),(1403,136903896195229),(1404,121510196502728),(1406,14832853207),(1407,20771479611374824904953459660200058906),(1408,837755296490397713),(1409,282281160255261575416230772770),(1410,100616455315603),(1412,6774904225824438227951665614864398),(1413,954876934013632654),(1415,981870490875461722),(1416,990879339733221515),(1417,118208171581587),(1419,1080970025589129360),(1421,1117012568180719711),(1422,12953444495),(1423,87421510361227),(1424,981897980679020598),(1425,8043708237934213775455),(1426,981897978665754648),(1427,87421241925767),(1428,1094477526070509718),(1429,136905573081145),(1430,1099011914909311159),(1431,15772336230),(1433,102815008792718),(1434,716157013214765195),(1435,8966176068551893532811),(1436,886401642488316184145080803375),(1437,15348267597156779278398),(1438,12802616914984861155390),(1440,124524082349806706056069180),(1441,1000293334364073782189368819741),(1442,118209782210702),(1443,21270183535852147307495433874868494365),(1444,113811735699591),(1445,2596450522303779392825357446234138),(1446,2596450522303779392823708514402326),(1447,104576695564619044209549341),(1448,896342341883292443312474710090),(1449,14631461015),(1451,128106058088617),(1452,120960976576587),(1453,102814673133707),(1454,940873120095352198418110701660),(1455,10671538315),(1456,623996742240588306150480822446),(1457,8486331036855090659496),(1458,102266258841655),(1459,8117283551094953418892),(1460,13208413754460270772294),(1461,13577672903354640826448),(1462,15906504909),(1463,869295345343209638),(1464,8117522254519789093004),(1465,777463220266303735857462722591),(1466,16980345037),(1467,129207314825421),(1468,118211594018951),(1469,111225898316026438285582384),(1470,130306826453197),(1471,126038301770315034654367770),(1472,124826313759663920238805051),(1473,139104530301141),(1474,104579868620789547803574363),(1475,9298276039463033012434),(1476,1745104),(1477,102816283877533),(1478,16174817425),(1479,1139544311555875029),(1480,1139544311555596466),(1481,1139544311555612853),(1482,8892321555856643178700),(1483,1040449725516931207),(1484,9298276039463033086162),(1485,114852565094406983399596124),(1486,1058466873409495179),(1487,1089991520709894349),(1488,1090000317138518221),(1489,828762947421692051),(1490,16175038676),(1492,8633918497494803005611),(1493,16175038679),(1494,990893633384423564),(1496,1094477526137757862),(1497,132504104665233),(1499,136902151168176),(1500,10671570959),(1501,8929061901822569136274),(1502,8929264565456209174663),(1503,16711688345),(1504,96217938968721),(1505,1089973926376145066),(1506,2596450522304591288276824347000894),(1507,842273746773524627),(1508,139102986543277),(1509,1139547611231641815),(1510,14832820381),(1511,810742502403670154),(1512,73450729886136926427529384),(1514,120960977551507),(1515,139104597401773),(1516,139103993233608),(1518,14832722120),(1519,7932924197847889428614),(1520,133055538421906),(1521,1040449725315375251),(1522,139104395952333),(1523,130306356682952),(1524,623995229164649726271867469996),(1525,16980246728),(1526,16980336848),(1527,16712081617),(1528,927840490828922958),(1529,16980582608),(1530,2974031),(1532,2596450522303779392825907806027802),(1533,104575551798932480008347677),(1534,116009685147786),(1535,102816082509963),(1536,6715331001493094449206),(1537,968374537145409671),(1538,9150404751430072582169),(1539,87421510344839),(1540,100615985537171),(1541,940873120095352194018654511133),(1542,2535600816102142132265419658395682),(1543,1058448728715903115),(1544,837769594638655542),(1545,14832697501),(1546,819754099772031030),(1547,120409073991837),(1548,8966158069548157419667),(1549,102815747006603),(1550,864791194617643062),(1551,16309305557),(1552,856702567521385544690514485330),(1553,9187532497135450030186),(1554,1121516168144322706),(1555,126458200121495),(1556,6899902026121131114550),(1557,14765645969),(1558,12953493657),(1559,12953428113),(1561,8486430115490425069607),(1562,91278068624314179287916558),(1563,7933036814230610911367),(1564,8043496572600890507354),(1566,13688060625574446301264),(1567,1103514961828012178),(1569,15975159617400802197518),(1570,120410617741466),(1571,98416425255046),(1572,8966135548799832473746),(1573,940873120095352198417707663405),(1574,8486470663288824971398),(1575,1094498968963571890),(1576,1094498968963571893),(1577,73450582456316567458594962),(1578,1040432681274695830),(1579,968391031765778567),(1582,1089990967195295774),(1583,12953460905),(1584,8855306447427124691088),(1585,102266259095598),(1586,599232499111764944048062873734),(1587,111829918476951087208980562),(1588,6862837375892594237487),(1589,2596450522303779392819309930954790),(1590,113260301639771),(1592,29922832695026112912244742),(1593,711654512695713822),(1595,8486470663288824971407),(1596,599232499111764944048062873743),(1597,126035018231867061119369266),(1598,73148092724476231900414098),(1599,1139531115805270173),(1600,100615985488010),(1601,13577744960948678787120),(1602,73148092724475682144600210),(1604,824246153319137418),(1605,828762947891486858),(1606,8043744287073070301279),(1607,9298249004114326233178),(1608,16711909583),(1609,515045625707084013109853143180),(1610,916112505662633731796509712434),(1611,111829918476951087208980530),(1612,136903023378527),(1613,111225898279992691517685777),(1614,129207314784410),(1615,2535581007247460636867287574519822),(1616,14698545352),(1617,102815008792726),(1618,13577366650333306880080),(1619,7600896314770914394139),(1620,9150454355355390812312),(1621,1089970077414260850),(1622,8486371567602402451558),(1623,15906562251),(1624,986391134678106271),(1625,7932924197847889485967),(1626,96217938968711),(1627,96217938993287),(1628,7490215850328657715346),(1629,856691383371008017142481805338),(1630,124826092412252982841327666),(1631,990912328639144093),(1632,837768498281513018),(1633,981870484633411611),(1634,6899847980176219652230),(1635,13355929156955920621615),(1636,21270122678716490975544212208866418702),(1637,842266598605668486),(1638,9298276039463032791218),(1639,102815008669835),(1640,58035339234529919429312576),(1641,15643401989337891192891),(1642,105564861235264),(1643,105564861186112),(1644,7084337941660231131200),(1645,16980475997),(1646,12953510069),(1648,100615985512601),(1649,106115154436265),(1650,911162559004888579685101207569),(1651,1080981022584717456),(1652,986380138286637190),(1653,73450729886136926427553966),(1654,8929061902373466046630),(1655,76171477310752275358351477),(1656,1646745),(1657,8892199937224012447774),(1658,7932942225441410891910),(1659,7896048724099583787142),(1660,7121262966551994310710),(1661,14698127514),(1662,94904624722236330264051738),(1663,14765711567),(1664,7822360836893427728552),(1665,716156463526002742),(1666,87421443252359),(1667,1053963822531436699),(1668,73146875099735434166681735),(1669,126034464712438064106168349),(1670,5829819707764255350814),(1671,1094498966681591986),(1672,9298276032309361516649),(1673,101167351980179),(1674,87421711663243),(1675,96217939026059),(1676,1117010369292337304),(1677,869295345074798638),(1678,114852565094406981989916701),(1679,7121267465752971296798),(1680,842270996652179590),(1681,16711401502),(1682,9150675058121249792105),(1683,1116991675178483832),(1684,7121276479000144109688),(1685,911200038324734293855363924016),(1686,102816418201768),(1687,124806650757288),(1688,842273747646120104),(1689,120408268595339),(1690,9298249016208954138736),(1691,9150566931049000927325),(1692,930969599633477189230731780152),(1693,1099011914909573335),(1694,12215107647),(1695,133603213631658),(1696,12953428139),(1697,1094477526137757831),(1698,6899911046515666509959),(1699,54408008319304680359378960),(1700,1035926881885814886),(1701,1094495120403939478),(1702,9150620988537844391975),(1705,1139544311555645621),(1706,1094503914618151085),(1707,138555110105273),(1709,1121502422369714342),(1711,133055269232695),(1713,136355549028417),(1714,109412398870107956040917039),(1715,14832345241),(1716,14832312348),(1717,1094477526070567051),(1718,113261912113215),(1719,1117027412125221016),(1720,124806113878154),(1721,20771662180298961391694178605603356689),(1723,12550660253),(1724,117660294815774),(1725,222109000056931),(1726,2535600817310809674953263623241762),(1727,1010195646232350740450671951938),(1728,6126015639875800311292665824362536),(1729,842269348257308817),(1730,123617129618052973334986786),(1731,932347937874485393),(1734,96217939001489),(1736,2596457949944716284063034502529072),(1737,87421711687819),(1740,963856086123929627),(1741,1121517267856900191),(1743,121510061908113),(1744,10537345169),(1745,14361829407),(1746,14362591297),(1748,1139532216122196063),(1750,8966135553199758000274),(1752,117660697665560),(1754,13614260141229840515131),(1755,16711393425),(1760,16711688373),(1761,14765203601),(1762,128657222754363),(1763,139104933011676),(1768,14832853145),(1778,9298276039463032856754),(1779,14362992752),(1780,2028404386284037923464322595741730)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc417b8c2f1361 0x3441b5801501a2 0x17f42ff889a8217 0x5762fd889e82b3) (w 0x34c20afc81704f9 0x17fc1ae41a383de 0x60c056815e834b 0x1b34345827c82bf)) (q (w 0x5762ff815c8373 0x72e2fe85fb116d 0x57445186051189 0x2994602877882bb) (w 0x299455f877c840f 0x1df41a58776847b 0x9f60068bce8497 0xac63028609116d))) (q (q (w 0xace2f181a91331 0x1d6215bc18705a1 0x21b215cc85300d6 0xc761bb886911a6) (w 0x1e9219ac27113b1 0x228a19ec879021a 0x6cc676435d8c02 0x13b427485ea8367)) (q (w 0x1e742ee87b4871b 0x226c301889e8743 0x4a435642b18562 0x14003813e874f) (w 0xebe698832c827f 0xeee004800f1a8d 0x50e00280070285 0xf560958127141d)))) (q (q (q (w 0xd7215bc18b056d 0x299c45c435d8c1a 0xfce2ec888087af 0xb121facc0d0b1d) (w 0x9e44ec442f9482 0x180c3ea44438bc2 0x121e0dd819288f3 0x632032c0651125)) (q (w 0x1c8a245c4e10376 0x17f445a448d946a 0x182445d44bb9182 0x22720acc1591146) (w 0x1d1a26dc8c10bfe 0x13a60068009001e 0x14463eb85db0f9d 0x1d0a28bc11f1669))) (q (q (w 0x14760068009001e 0x225c3f8886912b9 0x46408d86508a77 0x46e0f58b728233) (w 0x1efa2a6c20b04f9 0x2b9a2a8c7d50bc2 0x22da2abccc10c16 0x161637a884b0c16)) (q (w 0x22e22cec6031175 0x168645588b51a72 0x21144248d391099 0x22842ee882c8b7b) (w 0x213430588b88b7f 0x1f4430587c08b8b 0x189e0cd82348bef 0x211a329cd0d0fa5))))) (q (q (q (q (w 0x17f442746638c02 0x7ac45a46658c16 0x1774463468b9092 0x17f43ec468f9072) (w 0x9243b646938fa2 0x6640cd826e8d43 0x1f6448187d28d5b 0x31a442446b38f82)) (q (w 0x21fc124875c8d7b 0x110e30384428d7f 0x23121aec35d129d 0x212a367c6070c02) (w 0x1b3e367884f0bf6 0x210237ac06b0ebd 0x183442546fd9b32 0x181c44f47038c0a))) (q (q (w 0x22fa381c7031086 0x1e3a38dc8330bba 0x208a391c7850c0a 0x1fca39ec82d0c1a) (w 0x1d06007800d0012 0x32ea23cc4790fa1 0x9f419547e38c12 0x1ac3b047f19a62)) (q (w 0x92411147fb90f2 0x200644e87610ff6 0xcba40bc7eb1955 0x7c442048898242) (w 0x53422e80c4912f 0x1994331445d828e 0x22d430588488cc7 0x23960138b2891ab)))) (q (q (q (w 0x72e0e5859d1189 0x167633286631175 0x198e422860b1155 0x11922d9c5b305a9) (w 0x355c2d746658a12 0x116c49a48eb8876 0x2fa222dc91f0706 0x119247ec2f11246)) (q (w 0xfb45b749318a0e 0xbc45f443ed8332 0xd1c28284e09273 0xa2c1698b2905f6) (w 0x201440b8d26929f 0x17642ed88ae902f 0x25762ef88c292a3 0x22f200dc5df0035))) (q (q (w 0x22ea4b6c8c10fd6 0x22fa4b7c84f03d6 0x22c445c83d70036 0x6e42688c71186) (w 0x22c20d9c1990365 0x8c24a8c95112ba 0x14a4285423184fe 0x25b64b688be92bb)) (q (w 0x21021f9c3f31105 0x2456049759b8a 0x238c51c49779246 0x260e564823492f3) (w 0x261e2e38b530b55 0x2d8a4c8c50f12f1 0x24d21b8c2d106e2 0x18942e9856508a6)))))) (q (q (q (q (q (w 0x350c0c444538c46 0x1a4413e8a3105ee 0x15fc6aa85431726 0x34fc145832d00a2) (w 0x26be6a08d3e9333 0x16324dfc21104dd 0xa5467643f587ea 0x34d464a429596c6)) (q (w 0x1cfa4ecc8bd116a 0x141455e49db8a92 0x15cc1458bb10462 0x32ac2fd880493df) (w 0x28861e382b6943b 0x29b2511cab91139 0x1d404e4a358e16 0xadc0dd8c8a9473))) (q (q (w 0x290e0738b269483 0x1e92529ccb31689 0x298e3d487af0196 0x3332532c1351a95) (w 0x142a536c2d70a0a 0x2f8c5064a818b52 0x2c12544c04b011e 0x23f2509c0071426)) (q (w 0x1faa54ac2f70326 0x25644aa8a9b83e2 0x59a54ec72d0f32 0x2aae07581631512) (w 0x594558c04708b9 0x302454e811f157f 0x2b2663c8166953b 0x220a567c0eb1426)))) (q (q (q (w 0x1da2577c76b00d6 0x2140b446dd8dba 0x2c1e1ee8d0695f7 0x286a030c21300c1) (w 0x854464421381d6 0x284606d8a109193 0xc8a190c1f10641 0x7c4192432383e2)) (q (w 0xc7e0f8831e864b 0x245a3fec1f10ff9 0x17840a5491783e2 0x286e0f88cfc8297) (w 0x8aa586c1f11701 0x66c060422b816e 0x1f362f087cc8183 0x44a58ac64516f5))) (q (q (w 0x1804605411383e2 0x2cc625e86229633 0x158a3a9c3590ea5 0x7c448145638336) (w 0x6160c28d7c9207 0x124a4a2c6011289 0x7c4492449383e2 0x2cd60c18de8924b)) (q (w 0x46a159c3550565 0x7c45a5411b8c12 0x2ade0f88ab6967f 0x10ba5a5c1f117f1) (w 0x176c474442f86aa 0x29862f18a6091d3 0xe4a4cac1991329 0x6ac35943938702))))) (q (q (q (q (w 0x27662ed89d88d67 0xfd24c5c1f11315 0x180c1ca43f58c7e 0x1f360f887cc872b) (w 0x2cc23f1c4cb0fc5 0x13b40c24b318b96 0x251619c8944830b 0x89a08dc1f10235)) (q (w 0x19046c8422785e2 0xe4e002839296ab 0x27625b9c5fd1ae5 0xbc44d844bb8976) (w 0x2dee02789d493b3 0x2e0607380e10311 0x12ee45f84bb1159 0x9c5bd8b811989))) (q (q (w 0x4dc0b2816314aa 0xdb4107826e96f7 0xbdc0908c0908ba 0x2de25c0c2f905e2) (w 0x83413e4ba797c2 0xb3e0cf82ce975f 0x245a37ac6f510ed 0x2ed6446888f0492)) (q (w 0x2f3e42086f50ebe 0x2a925e9c20b03fd 0xd444d84aa584ce 0xd3c6264bdb93e6) (w 0x4343d7434f98ee 0x31e417b8d1297c7 0x2fa60758167159e 0x12c6898a8d1419)))) (q (q (q (w 0x2fde075816302ce 0x169c31089bf06d9 0x28345bc802905ae 0x58c0b3804b1966) (w 0x169e5fb82f701d6 0x7fa5fcc6070ead 0xcb402889af935e 0x1dea602c28b1a7e)) (q (w 0x32e2605c78b0c16 0x16d4250849d051a 0x1d5c30687609863 0x14d410d84fa9877) (w 0x1524399421b89ae 0x194c64d858b0f8e 0x44a399c7d90e9a 0x9c41904c418682))) (q (q (w 0x285c10d88e298b3 0x152458a870511a2 0x344c520421b8bf6 0x31a6287821a98b7) (w 0x237c1c28575127d 0x86c446836b1702 0x222c44782490a1e 0x225444988910ebe)) (q (w 0x8545bd8065127a 0x34642bc84288437 0x86c1b58b8111be 0x8544fb893d16f6) (w 0x24f42148d188437 0x223c634888c927f 0x1af25bdc8951116 0x1945bd86bd9536))))))) (q (q (q (q (q (q (w 0x85400d836b05b2 0x10a254dc8950436 0x24f446f8d190aea 0x15d41e54c6993ee) (w 0x82c22e811f15ae 0xdb413789bf041e 0x24f454d8c691812 0xbc417b821513ee)) (q (w 0x1af43504a9b86d6 0x223c032801b16f6 0x9c0c946a1842a 0xf240b2816314aa) (w 0x26fc1058ad70932 0x24fc32b836d04de 0x27dc54d86a10aea 0xbdc16c821b042a))) (q (q (w 0x31f224cc89106d6 0x24fc0478381009e 0xe064fb81650af2 0x295c1c081351275) (w 0x237a1c0c215177a 0xe042bc893f153a 0xbc416c8bbd13ee 0x86e10d849906d6)) (q (w 0x2a941c0c9d906d5 0x86e10d8499985e 0xfd2350c10d0f6d 0x27cc1c0493f8e16) (w 0x86e10d83511537 0xca254ec04b011d 0x1fac68843298512 0x5c43eb4b7b92f2)))) (q (q (q (w 0x1e2c0b8876498d3 0x53e25f814e98df 0x1f2c3b081710f09 0x31f60b8874a98eb) (w 0x1db4643c16d0f6d 0x5b43d94c958fb2 0x55c3e44cb98ed2 0xbc44d882630f06)) (q (w 0x86c1b5836d05ee 0x2b4c3b8415793ee 0x1f640b587b68437 0x1f4c0b587b095a7) (w 0xbc41318d269977 0x3316552836b06da 0x370a666cad30f25 0x5ac63e4cdf9ba2))) (q (q (w 0x11ec5d2421b8436 0x55e40a815698fb 0x2a760b38a9d02c5 0x15745d78d310655) (w 0x188a67ec5d104b6 0x174c4c14d079516 0x341c4d881c5097a 0x55c66e82f706da)) (q (w 0x205466e8bdb06d6 0x34fc105893882af 0xde44ad4bdb8516 0x359429b8d8107a6) (w 0x7c42a481eb15ba 0x146c28785190b82 0x25e434e838d1a22 0x2a7c471871d0e0a))))) (q (q (q (q (w 0xf4e31e89731676 0x22344adc5491629 0x1c1444a88931116 0x139c5814d0d91c6) (w 0x15246b286eb0d62 0x1cbc382889509cf 0x13bc59d8a9f11c6 0x5fe0f58c6b02fe)) (q (w 0x245c0bf857915dd 0x3434446863d12e6 0x5fe2ce8841111e 0x1d7c4458ce510ed) (w 0x2c0e44988e30e0a 0x223c58186011129 0x5fc2b985751082 0x27641018263112e))) (q (q (w 0xdac5ed823b0b32 0x5fe0ab8ac306da 0x240a44bc5791221 0x21dc37a89d9882a) (w 0x2254420888d112e 0x223c3af89110ae6 0x2b0c0bf89b104c6 0xdb45ed823b05e2)) (q (w 0x2b0c54d815706d6 0x225e4f78cea82ff 0x1b3254dc10d0ea1 0x12b658c818f095a) (w 0x2c0e1fc83b91119 0x34fc1b6820b0fe1 0xb240e04bdb99ba 0x284c1c98dad0326)))) (q (q (q (w 0x2102672c4e10afe 0x33ae0ab8ac317b6 0x1a743b580670fad 0x168448b838519ca) (w 0x238c31e871d12e6 0x98c4b584b3121a 0x8ec16c82151362 0x24f44c185cb0b6e)) (q (w 0x33745618bdb06da 0x5fc1b582f902ae 0x21da2d0cceb03e2 0x2a3c0b281030fc6) (w 0x1b4c48b80630ff6 0x7c431e89731676 0x129c259890d111a 0x15e44d8826312d6))) (q (q (w 0x2f6c66e8ceb0b42 0x55c1b6823b1586 0x1b2458145a182fe 0x12cc20a8685110e) (w 0x21dc37a8bcf0ebe 0x223c2bc826312d6 0xdb42d089111362 0x5fc5618bdb19ba)) (q (w 0x43444c45a182ae 0x183444346f58f5a 0x223c69c888a8ff7 0x2444471871d1126) (w 0x2f5c25985b70ff6 0x7c410a826f12d6 0x150425e88ce8ff7 0x2fb46d649118c46)))))) (q (q (q (q (q (w 0x172c491800f1a02 0x1fec1318d2f1222 0xdac1b682d91082 0x15cc2ba899919ba) (w 0x8540bf81570b42 0x12cc5d245a19586 0x248c00788f51b5a 0x16844f9835107b2)) (q (w 0x55e0ab817f19ba 0x5fe58a88d90d49 0x222c2a484d71459 0x2254448888f111a) (w 0x62a2d0c1cb0502 0x2dec69247fb8512 0x55c40848d992f2 0x94412b83809223))) (q (q (w 0x25b21c0c36d1222 0x15c468d491191b2 0x225e44b836e92db 0x89e55e82271761) (w 0x1672516c1710fa5 0x19dc4954b038aee 0x2f3e694836c96f7 0x2d8a672c99f0a39)) (q (w 0xa2c1a3857107da 0x1e32675c56b09c2 0x5ac3eb4cbb9976 0x34363c887b51a03) (w 0xb644a8805d1221 0x344c3a989109a27 0xb641c081cb12a2 0x346e0bb876a9a27)))) (q (q (q (w 0x344c3c887b5198a 0x32cc5994d1386d6 0x2e0617b8b811426 0xca4698c0c50db1) (w 0x11b440b820b070a 0xbdc5c0875308ce 0x344c1b582d905e2 0x741be4b818702)) (q (w 0x1741ac401d89f6 0x2e065c0836c86fb 0x2f82689c05d0ea5 0x1c640b38c77026e) (w 0x1cca63bc0eb1456 0x1f4c3eb87cf0a1e 0x35064a889108e67 0x1e446a3c1710ed5))) (q (q (w 0x238c38287331a82 0x33126a0c35912a2 0xd644a88d411222 0xe045c0857518ee) (w 0xe426a0c36b05b2 0x8442a28d4f8782 0x35040ae8a1d0416 0xbc41c08b8109c6)) (q (w 0xe02271c36b05ee 0x138c1b64a1d98ee 0xdac50e875289c7 0x2e042ba84e305da) (w 0x13841188abc89c7 0x24e444b4b818516 0x138c1458b811aaa 0x6d40418cf489c7))))) (q (q (q (q (w 0x17414482d51212 0x2872109c0eb0426 0xe040758167011a 0x1d4c1b5489789c6) (w 0x256c28e4753912e 0x95c11d8cad15ce 0x143c6a4489784a2 0x254428e8cef0bda)) (q (w 0x238c38e84e3133e 0xb644a881cb0ea6 0x2f3c1b582f705e2 0x89a3a9c4e306d6) (w 0x13843a983470516 0x89e4fb84e30aee 0xa5667681cf0529 0x26b428e8db5112d))) (q (q (w 0x94412b82151982 0x2b3c4fa891089c7 0x89c2ce838109c6 0xbdc17882d912a2) (w 0x34a400d475386d6 0x6e1b582270ea6 0xdb23a9c05d13e9 0x5c43ec401b8036)) (q (w 0x24260b887ce912f 0x264442283d31155 0xabc2718c630ea6 0xb64113859d0702) (w 0xf4e1b5823b05e2 0x226408c80b10649 0x1fdc2db86131a76 0x1b8c32885f310d6)))) (q (q (q (w 0x331c29b819d0086 0x1c244a58a1711ae 0x19cc375851b0e0a 0x197c48b821f002e) (w 0x21ac3fb85991336 0x152435881eb114a 0x1c3c2734017867e 0x166419f80170e02)) (q (w 0x122429b40178fee 0x1c1432f8a171436 0x34ec2c588990e1e 0x2ae430c85b70bce) (w 0x15242ed8639002e 0x19e4372401783d6 0x331c375819d1b02 0x1cdc4cd8a170e16))) (q (q (w 0x7ac00b87390e5e 0x22ac656854918c6 0x18e42ed88b3108a 0xe04157823b07a6) (w 0x1664113859d09c2 0xdac17882d90036 0x2d143e9401786da 0x318c48b806300ce)) (q (w 0x1d9c1b6823b04a2 0x7c4336899b185e 0x22b4424851d0bb6 0xbc417b8017116a) (w 0x89c2ce838106d6 0x35942798c6a802f 0x9442c58c6307ae 0xbdc693836d0476)))))))) (q (q (q (q (q (q (q (w 0x1c2c54b836b05e2 0x21340f8859d19a6 0x231c45f88b90a92 0x318c2788d648037) (w 0x152411d8d290b16 0x19c5a287d68087 0x1c1402140b180c6 0x245c33f88db153e)) (q (w 0x8ec6948c630162 0x349c617876b06da 0x6c1b582f105ee 0x22fc458884d1172) (w 0x89c1c08017118e 0x6e0b58792802f 0x1c7447185770ea5 0xb6442585b90b7a))) (q (q (w 0x7c4488404392a2 0xb6400b83810086 0x89c367895106d6 0x15dc5678ad28087) (w 0x89c1c080430f26 0xdac17b82f9002e 0x4662ed89908087 0x10ec1e9cb770721)) (q (w 0x138e08c835d0913 0x12b2273c2d9108a 0x14642e085c309d6 0x1cbc4bc869d0a36) (w 0x3524101860111c6 0x1fdc43588a50f5a 0x2fea256c6011322 0x23b44a583211006)))) (q (q (q (w 0x98c1f58ad88643 0x105426987630722 0x10841c844f1881e 0x21ec2788b6a8843) (w 0x1cbc6ab832089e3 0x1bd444c84ab0c36 0x13ce3d683410c02 0x179c190870509e1)) (q (w 0x226427984ab0b6e 0xd0423684890dea 0x12b42ed87ad1a92 0xbc416c84e70c02) (w 0x1d4c2ba82f705f2 0x10c2bb838106d6 0x1ff2190c227002e 0x12ac08683ab04e2))) (q (q (w 0x19b432f8489113a 0x1ec42ed86010682 0x1d4c19088ad1092 0x10c2bb838106d6) (w 0x22ca190c227002e 0x1d4c19088c109c6 0xdac16c80430aee 0x10e00b82270702)) (q (w 0x462067c199019d 0x2114660899f0ea6 0x7c446c432185b2 0x89c36789510642) (w 0xbdc17882d90702 0x2fa4516432186d6 0x1e346178767133e 0xbc417c82f70a3a))))) (q (q (q (q (w 0x89c1c0832106d6 0x1e340b887668643 0x4663008118895b 0x314271c6d90721) (w 0x2424279cc0909e3 0xdb43b1820f029e 0x4643c48d49185e 0xbe417882d909ce)) (q (w 0xe042bb875305ee 0x13cc0b887328233 0x1d9c382820f029e 0x180461788e306da) (w 0x212428e878d0bb6 0xbdc3a98119115a 0x10c1b582f105f2 0xc842bb8c630702))) (q (q (w 0x1db208cc227002e 0x225a273c79302e2 0x1db4107814f09e6 0x23f43c98c2f06da) (w 0xdac17882f905ee 0xe0402183210232 0x1dac5f48c688087 0x349c3c88c2f133e)) (q (w 0xdac17882f905ee 0x46602182270702 0xc860b18b5f0281 0x1e4468080eb1426) (w 0xdac17c82f70912 0x4642bb83810f6a 0x5e0218227002e 0x83c0a784f318d1)))) (q (q (q (w 0x1e44617836d0ed6 0xbc417c82f711fa 0x10c08c801706d6 0x2dcc3e340178702) (w 0x10e3e886530e9a 0x276208ccd1305d9 0xbdc0d942278492 0x34bc6b58a948367)) (q (w 0x27bc07680e5157a 0x15ec4a783ed0462 0x1272118c5730516 0x105435943ed8876) (w 0x1f44329874d0f8e 0x12ac54d44f3951e 0x1f043e887950f96 0x16ac28184648b7b))) (q (q (w 0x116e475845b0592 0x179e3c7816b0f65 0x4dc5448be11385 0x28ac0b1816714a6) (w 0x176402145f381d6 0x10e3e987d90faa 0xdf417c86138436 0x15e42f9836b0232)) (q (w 0x19ce1c080170ae6 0x19cc33ccc2f102d 0xb641c0811906fa 0x19ce1b582f705e2) (w 0x294c58280bd0cc9 0x2ef407581631556 0x184e2bc86128d63 0x176452483410e61)))))) (q (q (q (q (q (w 0x1f443ea87950a92 0x1b3c3e987d90f82 0x41403981128d67 0x2b9c5f88cc10682) (w 0xdb411d826309d2 0x318c17b82f10227 0x30bc40246f58af2 0x1ac430986b30dea)) (q (w 0xbdc17c82f1002e 0x318c1c0836b0ea6 0x184e00b85730ce6 0x2de22dec5bd0fa5) (w 0x19ce0258007155a 0x11942838d570b61 0x283421f8b05051a 0x58c0b3804b0ce6))) (q (q (w 0x86c2de450781d6 0x10ec22d45b1992a 0x44c2de445b8ae6 0x333463182f705e2) (w 0x141c2bc845b0b62 0x8c4631836b05f2 0x5c1c086130ae6 0x2dca089c0170af6)) (q (w 0x1eec3a185b18bb2 0x2e5c3968011141e 0x4a4273814f088e 0x82c194845d025a) (w 0x27dc1378043041e 0xdb411d82f705e2 0xdac08c85f306b2 0x4641ac86790ae6)))) (q (q (q (w 0x17cc16c82f105ee 0xe04118857906d6 0x283208cc113002e 0x3ac6048163023e) (w 0x16c441f4329977a 0x117642588470eae 0x25cc1dc83f30c79 0x31bc2a489170df2)) (q (w 0x2a3c1ac845d18ea 0x1af4124876887e7 0x92448143f387e6 0x1fac4258769116e) (w 0xfcc25a84d3081e 0xfce6318a8f06b2 0x1db42ec82491991 0xfcc45d884f118a))) (q (q (w 0x15e45478043095a 0x44c19483590d9e 0xbe416c8c630702 0x15cc00b811906d6) (w 0xbc440b4043802e 0x6cc1f9c36b05b2 0xe0400b832906b2 0x10c617811918c6)) (q (w 0x2a0416b40438226 0x6ec1cd83298a52 0x47c0b38a0d16f2 0x3ac5fb8c0902c6) (w 0x12b627987d288bb 0x247c2d5843f09e1 0xb245a985ae89cf 0x11942d48a6c89e3))))) (q (q (q (q (w 0x247c273850309e2 0xbc4137820f029e 0xbdc2bc845b05f2 0x5c1c0836b06da) (w 0xee433b86f8829f 0x2fc43a0854900e6 0x330428e880515ce 0x15e41b582f108b6)) (q (w 0x53c5528c2f1a3e 0x318c021857308ba 0x44c00b83810232 0x10c2bd80168087) (w 0x44e0b887908087 0x33143b5836b05f2 0x4662bc85f30fae 0x1daa0a7c42109a5))) (q (q (w 0x1cc113820f998a 0x22e42bc87d71106 0x213440f88bf0d62 0x2aaa08cc8c70232) (w 0x15cc08c445b977a 0x46602180170702 0x2c411385791105 0x2fdc22e85068163)) (q (w 0x2134058820e88bb 0x4642b982311172 0x231c00b8381103e 0x5c2bd8043117e) (w 0xbc41be8816802f 0xfca021cbf705b2 0x27cc4b680430402 0x10e00b838106a2)))) (q (q (q (w 0x30c2058c4ab1a39 0x2ba08cc43b1732 0x7c433680eb0cee 0x46c1388abc815f) (w 0x8060f8866d0cbe 0x8043a08923189d 0x35242ed80af1a3e 0x33746608d2715ce)) (q (w 0x318c2ce835113e6 0x10c2b58ceb09c2 0x6b2021c0170702 0x19ac13d86750002) (w 0x5dc3a640018306 0x6b610d87950ee2 0x10e00b856d0085 0x10a067c2f7019d))) (q (q (w 0x33f200bc0170ae2 0xdb466e836b05ee 0x15d44d74043802e 0x34fc4cc832d00a2) (w 0x10e00b80430516 0xd442b18cdd0fe1 0x5c021835117b6 0x80666e825a8087)) (q (w 0x5c021857706da 0x7bc5b787f0841f 0x34fc2708b910466 0x15c410785770516) (w 0x5a021c0170086 0x5ac27442018402 0xdb2107ca151372 0x1c7455142018402))))))) (q (q (q (q (q (q (w 0x32ac586850f0e0a 0x330428e8d491a4e 0xdac11d82d905ee 0x2544021836d19ba) (w 0x80600b8201038a 0x30c210dc29506dd 0x281c311427b8966 0x9ee21d827a852b)) (q (w 0x2f5c69789230b59 0xe0650985a686fb 0x25f41f9c46d17d5 0x55c270857f171e) (w 0x5c100804318c6 0x134c34689be89cf 0x83a278c4c50c4a 0x172c27881ad04c6))) (q (q (w 0x139c66e836d06fa 0xdac17b838105f2 0x10c63181570402 0x16944c84201802e) (w 0x330469385db03e2 0x267c6718d490aae 0x8042bb804319ba 0x33c66e8ce485f3)) (q (w 0x267c671851c819f 0x138417c80cf1726 0x10c00b82010aee 0x1cc33b8916819f) (w 0x266c4dc856f17e2 0x7c42ed866d015e 0x35245738cc11a4e 0xd4466e89f30aae)))) (q (q (q (w 0x10c63181570ad6 0x10e0678571019e 0xdac12d82f717b5 0x3a057ccdd06da) (w 0x337422d8a53185e 0x10c0d98c6302ae 0x8062628d06819f 0x11c41078c2f0359)) (q (w 0x33740d980cf0402 0x15cc0578c6302ae 0x2c12067c0170086 0x3ac2d3843f0cca) (w 0x6cc23881ac8367 0x15cc0578c6302ae 0x96e00b80cf0086 0x134c1b685950c49))) (q (q (w 0x30bc10742f9898a 0xbe4238825b154a 0x318c0ab80cf0366 0x10c2b98cdd015e) (w 0x33e021857b002e 0x33a0abc9671755 0x862021c0430ada 0x1745fb40cf8512)) (q (w 0xa2c5728b288367 0x8665af8a0c841f 0x96e16b80bf1775 0x215a17ccae5178d) (w 0x7cc1d7437d8c12 0xa240c441f3865e 0x36b21c0c32f065a 0x4a43ca43af8516))))) (q (q (q (q (w 0x4843a3445b8266 0x18343f944e7825e 0x4c45ef44f192b2 0x16562bb82b08ac7) (w 0x217a2d3c0e5178d 0x215a2d8c85b0c06 0x16d22dec83b0c1a 0x1e62220c28d0882)) (q (w 0xbe22f9c12f0266 0x2f8462642f98512 0xa3451885b48c27 0x19ae2b5885a8ccb) (w 0x19ce02a800b13a9 0xcba33acbff0701 0x31921c0c3810ce6 0xa9c31146739462))) (q (q (w 0x15c450f8ba28cf3 0x158a358c0b50176 0x2f42da4563826a 0x10ec06846b38176) (w 0xb3e16c82ce8d7b 0x1bd62378579138d 0x4dc37cc5791301 0x1cc657b813c8e1f)) (q (w 0x260452082fb01a1 0x11bc37a870f0af2 0x2bca37ac007000a 0xb5c47a849b12fa) (w 0x1bd42ba84e10b6a 0x1cc65a487308e1f 0x342399c0071591 0x1cc44c08737818e)))) (q (q (q (w 0x9c0178b0a8e63 0x1a4438788f50936 0x26042ba84e10516 0x1bd637a8731026e) (w 0x260437a8b9f14f1 0x1bd62378731026e 0x27ec0028c8d14f5 0x1bd637a870f938e)) (q (w 0x1bd20a1c1670285 0x39c0b146f588de 0x28bc25147318dea 0x223c3a887a68e73) (w 0x1ce237ec6fd1082 0x1cc437a89810576 0x22c64442bb88de 0x1bd400289fb138e))) (q (q (w 0x133c43c42bb8576 0xaea37acc6d0f96 0x289c39b42bb88de 0x307c4be473181ce) (w 0x1d4e25a873989a6 0x1c146d48aa91629 0x2ed457f88db112a 0x223c44680670492)) (q (w 0x1d7a082c7c9020a 0x21043d381050216 0x15e427087531116 0x204415d88930ade) (w 0x41639889810aea 0x36a4250844f0889 0x22541a085a08ea7 0x18b409e87a70ea6)))))) (q (q (q (q (q (w 0x21044c08575000e 0x225416c891a8b43 0x134c100821b081e 0x7ac2d084b519ba) (w 0x15bc4458841111e 0x223440882bb1126 0x1cc44c080d10aea 0x1cc44c08579020a)) (q (w 0x41639889810afa 0x1cc44c0857d1809 0x9c41b84201820a 0x1c5c2f68c9705b2) (w 0x143c26b82170e4a 0x222c448888f0a92 0x80405788950502 0x18b42be85791022))) (q (q (w 0x223415d88930c6e 0x1cc44c081050ade 0x2bc6d28022815f 0xd1c6a140af8e62) (w 0x8062a4817e820b 0x1cc44c08575015d 0x119c4c685d6815f 0xaec21d8c511a76)) (q (w 0x31e42064217815e 0x2dd41c8421b877a 0xdc605784b3068f 0x1c1c884170435) (w 0x3b41cc84e1042e 0x21ea10dc57d015e 0x8021ccc7cf099e 0x21fc50588850d7e)))) (q (q (q (w 0x1a6c25684cf10fa 0x27e41cc82bb1412 0x86c1c884b11a12 0x2bc076800706e2) (w 0x24a2100c4e1042e 0x1f443de87d90ca6 0x86e31b862d0fa6 0x18b469a81610975)) (q (w 0x4b40d641618c6e 0x105c1de84a3186e 0x11c410083910962 0x292464b4201815e) (w 0x325a25dc7d50fa2 0x133c43e88811416 0x29f438e87110976 0xb5413882d902c2))) (q (q (w 0x3b42bf81b51806 0x5861cc82bb1412 0x12ee3e984cf10fd 0x2bc1b8820102c1) (w 0x29ea0b0c4e1042e 0x4dc344420181da 0x1c0da80891776 0x3b4399437181da)) (q (w 0x5a22d0c0af06e2 0x5842d08137180e 0x138410b80af01da 0x1dc4267878082c3) (w 0xe4425889ec82d3 0xb520b0c161015e 0x1394285856d0a52 0x6ec5cb839b0876))))) (q (q (q (q (w 0x58605780ed02c2 0x85e1c18cdd1a61 0x23241758a850445 0x2a3c0b482170046) (w 0x27e40cf84710a1e 0x14f41cc84bb1412 0x327409e85751776 0x18dc31d862d0722)) (q (w 0x58424482bb000e 0x2b5a09ec0af01da 0xc9c4bb850b8abe 0xb5416b82f105ee) (w 0x3514193850a8a53 0x142a2afc0ed05a6 0xbc44bb450b83ea 0x327429481b10abe))) (q (q (w 0x3b424483c10a16 0x249a294c161015e 0xc9c16c8ad70a8e 0x18dc31682d705aa) (w 0x17c446e821e8b43 0x25dc16c830d03c2 0x16840cf81b10abe 0x142c2948023048e)) (q (w 0x12ec50489f90a1e 0x32741e085750732 0x18ec316813d0722 0x58424482bb0c6e) (w 0x5842bb80af01da 0x327409b8ac8827b 0x1c09e83710722 0x2bc07681610912)))) (q (q (q (w 0x5842b981610ad6 0x2bfa09ec70f015f 0x228c3b082491986 0x227444d88430f52) (w 0x1f3a0b0c21b099a 0x30da1b8c899099a 0x85c14a816113e2 0xb5c16a84dd05b2)) (q (w 0xaec5028007000a 0x105c37380af06e2 0xe441bf82a108e2 0x1f6210bc13d01da) (w 0x2bca14ac8a3099a 0x1410b83c193e2 0x4f41c88417015e 0x86c2668c74842f))) (q (q (w 0x764514807d17d6 0xb5414182d90626 0xaec0578a0505ae 0xe441bf8471082e) (w 0x85c1e0813d01da 0x105c0578371000a 0x1f62be813d0722 0xaec03e8beb0209)) (q (w 0x1b9c223846d09c2 0x1bd462b897d000e 0x1f609e80ed015e 0x1a22082c2010279) (w 0x6d40448b290286 0x3b405781050afe 0x1b9a082c07d027a 0x50e0038c57088e))))))))) (q (q (q (q (q (q (q (q (w 0x80609e80ed02cd 0x1c5d3407d80fa 0x2bc082807d042f 0x132c43f407d827a) (w 0x80437a4105913a 0x1b643a543c1815e 0x2c94062817d02f2 0xa416b84710506)) (q (w 0x290c1c180070782 0x15d437a80c70046 0x2bc09e80ed0722 0x59c37a407d80fa) (w 0x1f4062c143042e 0x1f609e80ed015e 0x165a0a1c4cb0ec1 0x25dc13681db16da))) (q (q (w 0x11c457a82831486 0xa416b8a8d018e 0x107c2b786f50402 0x2bc15d80ed0722) (w 0x804044807d027a 0x1f4057856f0dea 0x282c2658c8e80fb 0x8065128a5e83b7)) (q (w 0x3b4057807d0189 0xca4520407d827a 0x3b400285790dea 0x119c223839b0376) (w 0x1f45cb8007015e 0x1f603e856d027a 0x3bc23f8aed0e71 0x13842be866500fa)))) (q (q (q (w 0xf1c042840c815f 0xc4c24181910752 0x1eea062c2ab0bea 0x18b43a1895516ba) (w 0x1f4062413d8c66 0x25f406380d901c2 0x2bc27085ad11ea 0xadc6748666818b)) (q (w 0x38403e80c505a2 0xa2c06840c5815e 0x2be05780c7018a 0x12c4be839f0819) (w 0xf1c4fe84a30872 0x2c6453b831e818b 0x1e542a481eb0682 0x225437e87d30f82))) (q (q (w 0x31425384b3096a 0x199456082710316 0x18cc3168811041e 0x1384446857d00fa) (w 0x4d457d40c5815e 0x1f40c58ac084db 0x2bc062857d04da 0x3202057c4e10882)) (q (w 0x2bc4c0857f1a66 0x9b6057857e818b 0x9b449d81351399 0x11040578981018a) (w 0x15d4057c07d09c2 0x4d459b80d0818b 0x9b64c080c71902 0x295c49d813502c5))))) (q (q (q (q (w 0x2bc062898104da 0x11cc1c240af80fa 0x12c42578b87018b 0xb24510849d0966) (w 0x10ec2da844100fa 0x62c25889fc84db 0x110403e826d158a 0x283a136c43b0b6a)) (q (w 0xe4215bc6e1099e 0x46215dc43b0cfa 0x9ec25884af018a 0xaec029812b093a) (w 0x9b462680eb056e 0x10ec03e84410d22 0x1f642678884818b 0x3141e984e08233))) (q (q (w 0x1cda057c0af0876 0x15d427080e1075e 0x342062c9c713f6 0x1f4063857d041e) (w 0x3164fd89c7018a 0x38637084cd0fe5 0x13840578b530b69 0x227426687d284db)) (q (w 0x3411d81de84f7 0xec2a3856502fe 0x16dc023807707de 0x148c1df85ab081a) (w 0x11b4231839116a6 0xee4c38b8f12fa 0x5fe40984cd0f79 0x261c5028a070075)))) (q (q (q (w 0x9b45c982cd0592 0xdc406f857509c2 0x1f407280e10dea 0x2bc06280eb04f6) (w 0x119c5a98b868077 0x13343b841df88de 0x77c062426d8f0a 0x1bd201dc03b015e)) (q (w 0xb3627082bb8aea 0x2bc06280eb0076 0xe1c3908a048077 0x119423785b709aa) (w 0xa3421f85af0b6a 0x130c2d28160863f 0x86a0b0c17f09a6 0x58401182eb02e6))) (q (q (w 0x15f403b820f17d6 0x117c502826d081a 0xe141df846f08e2 0xc7c070846d086a) (w 0x31401d837104f6 0x175a03bc07d015e 0xa0c237846717d6 0x15d403b85b50b56)) (q (w 0x1de05780c508da 0x105c4be84351589 0x584166807682c3 0x1de05780c50076) (w 0x86e146843f0b69 0x1f410d81c11419 0x1dc05780c50076 0x1dc2ba84e080ef)))))) (q (q (q (q (q (w 0x313421f821880ef 0x1bd403e803b018a 0x224201dc0af00ee 0x2254445888f1432) (w 0x129425083b70966 0x3bc44980b50172 0x26045cf89ab14f2 0xec446807793f6)) (q (w 0x1bf43e440af80fa 0x129c25984b5112a 0x28c417c80bb0942 0x27ec03e88111582) (w 0x2e64c0857d111a 0x31609c82890659 0x1f449d80af0171 0x2752057c9810aea))) (q (q (w 0x319205cc00b0276 0x2c03e857d00ee 0x2bc4c083c70172 0x319203bc03b13f6) (w 0x321425240af8afa 0x15d403b888c8173 0x65468340779302 0x11bc01d807d0966)) (q (w 0xef456240ef80ee 0x39421e8bd5189a 0x1dc03e84b301de 0x11b421b8ac481df) (w 0x259c10dc9630433 0x1dc37a80e508da 0x3be03e80ef01c2 0x1cd2136c4610939)))) (q (q (q (w 0xb3628786370c5a 0x283413683b71431 0x16e4166813d094e 0x1f43dd874312aa) (w 0xbe62378798827b 0x1f4396872b027a 0x3be07780770076 0x2f5209ec3bd0431)) (q (w 0x10f4626813d15fa 0x1dc03e80ef01ca 0x2fc2be8ac081df 0x39410d413d81ca) (w 0x1f4210dc0770dea 0x6b218fc89b099a 0xfac261840b004a 0x86c09e846508e2))) (q (q (w 0x1f437a8219082e 0x24aa09ec07701ca 0x4f40704219848e 0xada070c0ef00fa) (w 0x15d462640ef8aea 0x1f407780e5087a 0x38415d80e100ee 0x128c09d80ae81c3)) (q (w 0x1f41e380af84da 0x114a077c4b30016 0x12cc31285670336 0x38407784b316ea) (w 0x3bc64c80770076 0x3be07080770076 0x1dc01d807d015d 0x2be07083c70016))))) (q (q (q (q (w 0x2e6a09ec39100ed 0x12c409e421b859a 0xf0c24e40af815e 0x9b62308391027b) (w 0x21f215dc4cf1101 0x1f52166c7d1099e 0x9b403b42bb8576 0x2934352432981c2)) (q (w 0x11bc50485b918ce 0xca4626842b0753 0x46425d807700fa 0xb3401d82bb01de) (w 0x86a057c0af0732 0x2bf405740ef8b72 0x9b433940af80ee 0x1f45ce849d0aee))) (q (q (w 0x384057803b0792 0x2be03b8afd00ee 0x2bc03b8cff0de9 0x1dc236896701c3) (w 0x227c26687d48437 0xa5425380ee84db 0xdc4502821b01c2 0xc7c01d826d04f6)) (q (w 0x15d403b846f015e 0x162203bc0af0dea 0x18cc31685330dee 0x152461e8c66815f) (w 0x2a2c2a040e18c5a 0xf142b340ef8336 0x2e7c259862501de 0x86e09a867081df)))) (q (q (q (w 0x58a136ca5700ed 0xebe07583298ac6 0x9b449d809d00ed 0x13c05c409d80fa) (w 0x24ec09a809d077b 0x1dc01d807d04da 0x27603b807d075e 0x2140638ccf01a1)) (q (w 0x234566426d80ee 0x1f449d807d02ce 0x9b603b826d1902 0x2b021d7ca5500ed) (w 0x28341d780bb0d46 0x1dc13680eb00fa 0x1dc13680eb0382 0x184c05e8a548383))) (q (q (w 0x7044e380eb189a 0x1f401d8077013a 0x3ac03e83288077 0x2762b7803a80ef) (w 0x13405c8a6b01a1 0x24ec09a8165009e 0x31c4e3807d14ae 0x2f604e89810173)) (q (w 0x7061e1813b0945 0x9b62698afd0179 0x2c8a194c09d0dea 0xec2b88a3116be) (w 0x1f419480eb189a 0x276136809d017a 0x27420f83910179 0x27637c803b8076))))))) (q (q (q (q (q (q (w 0xe7205ec5790075 0x2f405c426d826e 0x310441f409d813a 0x133c65387a50d7e) (w 0x2a3c16684bb09e6 0x10f454940b98232 0x1f02194c1c1056e 0x24d21d7c83f099e)) (q (w 0x2bf4269413d827a 0x63a1e0c09d077f 0x204a1e1c6cd03ca 0x1d721e2c80f0996) (w 0x142458241438286 0x11440258465141a 0x3ac03e816302ce 0x27405e83c10dea))) (q (q (w 0x11721e4c4d30076 0x12c4b38a0d1456 0x58c0b3846f08da 0x1bd4075807d0792) (w 0xec04e80bd0782 0x132c3d4409d89a6 0x15b401d43c18f4a 0x133c3a6409d813a)) (q (w 0xe444c043c98eba 0xfbe04e841b083e 0x12b405c84cf07a9 0xe4434683290dea) (w 0x24cc2b989f908ce 0xfbc04e803b0af6 0x2e603e86f51302 0x2e4194c8190721)))) (q (q (q (w 0x46205cc981013a 0x12bc46543d58652 0x1bd405c83ef8962 0x1dc05cc0bd013a) (w 0x6dc5828b2280ef 0x58c0b38aab0096 0x27403e84670d1a 0x2f601d80b901d6)) (q (w 0x1de04e8abb00ee 0x24ec09a83bd02c9 0x2e403e89c714ae 0x1de01d857900ee) (w 0x9b40688a531555 0x31c03e8a570af6 0x1de05c803b00ee 0x15e403b80bd138d))) (q (q (w 0x133c414403b8076 0x32f203bc03b0f7e 0x17bc5bb871d0856 0x18cc31b862d0722) (w 0x10ac565811880fb 0xf94172849d0c4a 0xe44504816911f6 0x18b4237847108ce)) (q (w 0xaec4c086330c6e 0x280449a409d80ee 0x27e451a87248173 0x16e4172857b0bde) (w 0xea450481690732 0x18dc316846f08e2 0x12ec21580771302 0x29bc166840f0576))))) (q (q (q (q (w 0x2e4219868d0792 0x26041ea84d31302 0x2a3c61a40bd89a6 0x7e439489f91336) (w 0x2b5c1d785ef03c2 0x16e417284bb0792 0x29bc34683e504f2 0x27447d8a0902d2)) (q (w 0x11bc23884670722 0x260431b863b0c5a 0x2f426980770576 0x9e410086ec813b) (w 0x2f617086330c6e 0x2604269809d07a9 0x2f612780bc813b 0x2ba100c03b1055))) (q (q (w 0x272057c54909ae 0xec00a426d99fe 0xe661ff849c8577 0x3821d4c5790139) (w 0x143c44880af16b2 0x134c20d888f081e 0x224c1408895013a 0x222a057c26d111a)) (q (w 0x2be13680af0752 0x134c070c8f912f9 0x27464880af013a 0x9b420d80ee815f) (w 0x3244057809d09a6 0x1334416409d813a 0x27ea057c03b0f7e 0x1bd426984170722)))) (q (q (q (w 0x28ea04ec09d01df 0x2ec16082b70192 0x17bc2db85af04e2 0x1c0437d869711ae) (w 0xb9431b863b0c5a 0x1de03b847102d2 0x1dc4ce8bab0975 0x128424e8053076e)) (q (w 0x1354270809d0876 0x46449a8383170e 0x27421d82cd1412 0x27421d849d14d2) (w 0x25f421c839880ef 0x1dc4c0809d09a6 0x10ec05c84d280ef 0x10ec24e8a69013a))) (q (q (w 0x2cc44be4119813a 0x1dc08c898109a6 0x11bc6cd4077813a 0x122404e407780ee) (w 0x3bc03b831900ee 0x2761df84d100ef 0x269430b85491bcd 0xb9444685ef0e3e)) (q (w 0x18b44d587db0aea 0x80425386330c6e 0x12c44c084b3112a 0xa04077c09d00ee) (w 0x46604e80770966 0x12c408c8a791125 0x1f6a08cc09d00ee 0x1dc25882e51356)))))) (q (q (q (q (q (w 0x16b20b4c09d0402 0x222c2708a7d14b6 0x16dc2b7888f0af2 0x26ac077838b0aea) (w 0x80401d86370c76 0x46403b84b11302 0x27604e889302d2 0x272077c1790045)) (q (w 0x27603b84b114f2 0x46604e856f0de9 0x249c5bd82470045 0x152423887db05ca) (w 0x27ec03b86370c5a 0x281413d850f015e 0x281c14a40af813a 0x15f41b8817f015e))) (q (q (w 0x1bd403b81190af2 0x15d404e831f13f6 0x27ec237809d0dea 0x1ac1134077813a) (w 0x2be09b8718813b 0x4660bc817b0e91 0x4643a5817d0edd 0x5a60748b268233)) (q (w 0x2f620bfc17d0285 0x3a40b1420188ce 0x9b60638076844f 0xf0423887db01de) (w 0x134c57e83910986 0x3bc65089c681df 0x5e40be874a81df 0x9b6136802284f7)))) (q (q (q (w 0x1dc4c280810049 0x13241f5827b004b 0x5e43db42818fb6 0xade0638022852b) (w 0x11c45ee8c130502 0x3bc03b8b8909a6 0xb3604287988503 0x1daa140cbeb0501)) (q (w 0x1e3218cc7b502f6 0x1daa18fc76702fa 0x9ec3ed437182fa 0xe66609827a8717) (w 0x862140cca10501 0x222c44680231342 0x15e42ba80c7111e 0x1dc2be88110ade))) (q (q (w 0xa04449803b01de 0x3bc5f5889481df 0x11b44e340ef8502 0x11b4077421981de) (w 0x58c5af8cf68503 0x91c32d80c90726 0x223c445888d1022 0x20ac00a88930f06)) (q (w 0x31c23f80230502 0x15bc2bc85750afa 0x3bc03b803b0432 0xa061278a5c8433) (w 0x1f6a1d4c0af00ed 0x195c23684b502aa 0x1dc063847f0046 0x2ae2077c21901de))))) (q (q (q (q (w 0x5f400841558686 0x21240aa884e8433 0x1ba0aac79f108e 0x29e43d383eb004a) (w 0x11bc4e3807117ba 0x120426987db08fa 0x1644077402581de 0x1be2688025804a)) (q (w 0x5fa038c4711649 0x8c077c4670d1a 0x271c0128077018e 0x2c8a011c9c700e2) (w 0x271c03b80e301d2 0x106420e839880e3 0x8c03b82b7004a 0x31c23887da818f))) (q (q (w 0x1e0a063c02319fe 0x1d7c20b817d1356 0xadc0128023083a 0x2e2063c077018e) (w 0x941d6843b15da 0x2bb45d5417f818e 0xc7a1ccc0250846 0xe6423884670d1a)) (q (w 0xe6613680c7004a 0xebe3b4817d0f1d 0x2b7419c824f0ead 0x1c944d2870b0c32) (w 0x18b42dc85ef0e3e 0x9420786330c6e 0x11ac1c543bd8a92 0xf8c25784b50d1a)))) (q (q (q (w 0xeba1c5c0c7004a 0x2f442343af88e2 0x2f601d88310eca 0xefe01d8471040d) (w 0x2f61df83bd0179 0xc621dec933018d 0xef409b8123017a 0x10ac219868d075e)) (q (w 0x9403b838b0172 0x2e61cc817f018e 0xada05ec1350f75 0x1db205cc0770172) (w 0x1e4c233868d02fa 0xadc05c802508e2 0x12cc19440b980ee 0x2e606380250172))) (q (q (w 0x11bc05c8abb0049 0xadc1a182808173 0x29bc447868d0ebe 0x22342598895095e) (w 0x31c25a80b90f4e 0x1dc012840f094e 0xa0609b801482ff 0x31c03b803b077a)) (q (w 0x24ca05cc0b902fe 0x367c0a1417f8502 0x940bc817d0782 0x1a3413d426d84da) (w 0x12bc3ed80250503 0xadc3ed826d096a 0x3bc012426d80ee 0x1dc15b8b25138e)))))))) (q (q (q (q (q (q (w 0x2e46a783ec81df 0xec13680ef002a 0x48c23382808633 0x3bc01280771266) (w 0x1dc15b82bb04da 0x2e4103807c84db 0x1de413c87910b72 0x1dec3c782b70076)) (q (w 0xc6413687830f26 0x5203ec0ef00ee 0x1f603e803b08de 0x23ea136c133163d) (w 0x1bc25084a30872 0x9403b80ef026e 0x1c4055406f80fa 0x7ec4cd82490442))) (q (q (w 0x4140a183c503c2 0xf942bb8ad70e52 0x23ec2f78a6f0d1a 0x18ec31684670722) (w 0x2e403b80250c6e 0x2c6c17281db138e 0x1f401d8b251642 0x1be03e83a900de)) (q (w 0x3bc09b8c9d14f1 0x2e403b807d00de 0x1c62ba80b880df 0x11c44e3406f80de) (w 0x11c4037407d80de 0x32744d540ab8576 0x2e403e80ab026e 0x1be038807700de)))) (q (q (q (w 0x12cc03783290049 0xec0bf802300de 0x1bc01184b300ee 0x8c07080c68047) (w 0x318a011c0250172 0x5e43cf40258af6 0x1774418403b8ef6 0x1c611e882480df)) (q (w 0x1de322863f1181 0x22ec44287e31145 0x2ae35088a280fb 0x226a05ccb3d0fc5) (w 0x190459e40c79446 0x212442685dd169e 0x20fc423884f0f3e 0x251c3e088231086))) (q (q (w 0x19041da40e18046 0x216c42988630a92 0x8c42e87a110ae 0x18fc32088be81df) (w 0x5d40b7874a820b 0x1f1c46987d08287 0x76e288817f8f96 0xa0644185db10f5)) (q (w 0x1e9215bc50717ed 0x11b4609878102f2 0x1ea215dc85308e2 0x2a84249431982f2) (w 0x1ea21c5c0230772 0x5ac3e1439982de 0x1eba1d4c7a10efa 0xed63e883af82de))))) (q (q (q (q (w 0x2d2a1dec1730edd 0x7ac31f83410bba 0x220c3d2833d1052 0xcf6011887d110a) (w 0x8c08683410925 0x1e741728978877f 0x8c3da876f0742 0xf161dc83be8783)) (q (w 0x1ea42df8549168d 0x8c08281f1113a 0x1f8c18d8ab88793 0x2a5c4cb872f0a6e) (w 0x7c4669874511c6 0xc6e01185490c82 0x10c037c06f1171 0x3a462343d58046))) (q (q (w 0x7c419a83aa87ff 0x7ac1c543358046 0xeae19c83b50717 0xe663e5839910ad) (w 0x13dc0e382bd0001 0x56c1fe82251676 0x14e4039863f122e 0x1eac3ca87b50236)) (q (w 0x19a432f86c7152e 0xefc19d833f1336 0xe2c36d86d70da6 0x7c41dc87e303d6) (w 0xcd2000c0231542 0x22e41a0863f07aa 0x2a842cc80010f5e 0x69662c81a48237)))) (q (q (q (w 0x6a42f186830449 0x23b40d241c78046 0x1a3a0d2c6a90d56 0xc6a15ecb3b0086) (w 0xc6e3d887af0772 0x9219dc0230c3d 0x176c42c40258756 0x43419a438b90c2)) (q (w 0x8c0d243b58682 0x1ec434583c4834b 0x7721dfc315116a 0x231a0eec3e307d6) (w 0x15245f1440b80ee 0x81c4928945034a 0x11741df8339048e 0x15ec631856d01de))) (q (q (w 0x11bc4f38471094e 0xc541ae85730576 0x9407741a58046 0xaec25381a50ada) (w 0x9601183150ae6 0x3be3c2831910ad 0x965e68471004a 0xc841d5800110b5)) (q (w 0x77c5c38c63087e 0x16642b584e10ae2 0x8c237831506ba 0x69621f83208003) (w 0xc5427081df170e 0x5e43d8431988de 0x24b2190c85d0f1a 0x318c48a8207048e)))))) (q (q (q (q (q (w 0x7c41a7857701d6 0x6921a7c023062a 0x69618a834f16a6 0x1e8442c85db0769) (w 0xc621a7c9e710c2 0x11c419089e7034a 0xc541ae846f069e 0xc660b783bc834b)) (q (w 0x69455083350a22 0xd74000834f0672 0x11bc4f38471062a 0x115425382bb01de) (w 0x65e6802508e2 0x220c19e863f0085 0x96011831506ba 0xf52077c3b50635))) (q (q (w 0xefc07783a11536 0x46c15b856d020a 0x8c18a857b18c6 0x10c2b683c881df) (w 0x3bc450889b0c7e 0xd742538573004a 0x42bd8c6308de 0xed2012c023062a)) (q (w 0x220c14087a50c7e 0x153c53140ef90f2 0x15ac48e8c630f5e 0x1ec42e185c10ae2) (w 0x1c74172850f0bde 0x1dbc3ce83c1153e 0x1ed43d687970f46 0x24541da8b3b11c6)))) (q (q (q (w 0x8c18a81f10086 0x1ed41e288b88237 0x18fc2b8856b07ae 0x3bc18a811b020a) (w 0x15ac2a7889a81df 0x1454289889d0a76 0x17c44c885c30b82 0x1c741728b190c36)) (q (w 0x2cec471882d134a 0x18fc1a085db0086 0x22843c287a91132 0xe4401283d101de) (w 0x11bc2388001179a 0xc541ae81f1094e 0x2dfc5bc40018046 0x8c4c98a0f1676))) (q (q (w 0x1eec2158b78804b 0x3be01187e30922 0x28a08dc56d1229 0x32a01cc5270072) (w 0x2e140b140cb8a92 0xa061dc899c834b 0xade26a82711bc9 0x318c4b78539064a)) (q (w 0x2ac18a835d0ae2 0xaf215dc0231176 0x197c54b82bb00ee 0xee436d86d70da6) (w 0xd740f888bb00fa 0x231c4518885062a 0x20e203ec0230156 0x176c021899105ca))))) (q (q (q (q (w 0x15ac45980771182 0xa54431807d0ae6 0x11c45e688c70f26 0xd740f884a708de) (w 0x60118001062a 0x176c5c3842b11a5 0x22ec46388b309c2 0x27ac6b1885c80ef)) (q (w 0x2ae03a809a80fb 0xa56441864510fd 0xaee45c86451169 0xaf645086451139) (w 0xc6e3eb86450fa5 0xc8632284150ed5 0x218a000ca070001 0xcd64f388c70c8e))) (q (q (w 0xcf6596828b16c1 0x1e843e18d0b1675 0x8c42989d710b6 0xeae01d883a869f) (w 0x58c1a7831903b5 0x2cec36984910206 0x10ac19e89d1122a 0x13845c381df0ae2)) (q (w 0x115423883ab0ada 0x56419a8001094e 0x135414041db8046 0x10ac50b8b87067b) (w 0xd0c0aa833b0e5e 0x213c3cf883b1092 0x55619a883f108e 0x5ec3ba826d0e91)))) (q (q (q (w 0x2c7c13d433b82f2 0xcec3b7874708b6 0x25a43b8427b82a2 0x59c03c81188677) (w 0x9ee515827b01d2 0x9ec4eb80b910b5 0x2e601187190206 0xc661d483190675)) (q (w 0xcee3d288d30f5d 0x1b4c08180ef0049 0x2cec4e7816302ce 0x10fc0ac822903be) (w 0x2e2012c023170e 0x5dc3ac8a530452 0x28ac429877d0f42 0x56419a831904f6))) (q (q (w 0x129c00081db02aa 0x2a7c2db8b508173 0xee459d89db11a6 0x119c23880b881df) (w 0x20ec238803a8173 0x1c44c8403b8002 0x5dc3ac8a530452 0x1e841c588590bfe)) (w 0x218c430885d0efa 0xcd4515847104f6 0x1558046 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8966113035201688485947),(1,14499438098204019736582),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,14362820790),(11,9298276011972355948638),(12,427414925892076731037272061131940495179816),(13,1134990677302829085),(14,487303957653347351843305711973005760462919),(17,95),(18,103679242370839773786349521052174013370897949583588905315541418075),(28,5030634340138847922045896944132236),(29,601705660287977325182710136988),(31,5050852365374812762992500056113287),(32,139104060121269),(33,1116998822741934174),(46,118209916428351),(47,8117486221324723585168),(48,130302598029450),(50,136355683942519),(54,122406174417886809864421391),(55,1117021362663121002),(56,9150449851754151936057),(59,2810231495502891112119826162936090583573848126),(62,136355549544577),(76,120958158610577),(78,37783101309046414865981457),(83,1089998668676251814),(85,7674561686727914774664),(87,14698373279),(88,114852565094406981922807837),(89,87421241958547),(92,343045836853380259990078375809507635986523),(94,70730240837517654205972586),(96,815238954265763984),(98,120409074098323),(99,940906974040123966614305194044),(101,896306371543924372040243961903),(103,968376736571383955),(104,14362869946),(105,16980582545),(112,2810231495004430583988110519102172011569299514),(119,2709714786964996412488844409619966742676234302),(130,136355549028477),(131,12765709898993713274909),(132,8043618173089699971210),(133,14362820753),(135,11693407055852025952916019509374313392929077739551),(136,122407096840658888262115334),(137,1116976278524911633),(140,85772108693569),(141,136355616571511),(158,8634067138824709456011),(159,981871590655615111),(161,85771571175455),(165,11437499272096421175334),(167,14765711505),(169,16980336793),(170,41875712499087295635310180084846133339),(171,139104395911368),(172,138554170359931),(174,138554707230843),(175,282270278373146871828672757766),(176,1094492920978464918),(180,118208171483271),(191,38884340952081438824938186333533749278),(194,37783396502000237560561704),(195,91819019944070),(196,94018043199622),(197,98416089710726),(198,124804368777350),(199,14905419600110310195234),(200,92918531571846),(201,95117554827398),(202,99515601338502),(206,194621209362531),(209,6899906540717217243304),(210,856718283889208044379420983387),(213,10603716638),(214,86871888822416),(217,118209782210623),(220,18943527388892315203066625550404968466),(222,842274847291949210),(223,16443343048),(224,990912328303599755),(225,12416393279),(226,1139547061408850093),(227,316949526094864129164793167886),(229,138554707361915),(238,8597178146578054185105),(239,9298253512118510477463),(246,10994736881380184383498),(248,516155),(249,842273746907775115),(254,981884786002575423),(255,1053937981860438154),(256,139103993258184),(259,1116992773347090489),(260,16175038609),(263,73450729886136376067539078),(265,7932942225442484772927),(267,1089990971020664967),(268,5387097863744825860121),(269,990912328437588107),(275,118208171556999),(276,12550848575),(277,12550594707),(278,109412288162616967747461162),(280,623996742166805835105208590519),(282,1139544862251368620),(283,16980476123),(286,1116998270905163831),(288,963876435009052784),(293,864786796167815192),(298,8154424767462272884882),(301,8929174493463661822102),(310,102815008694411),(317,7932942212247070113857),(318,98967590625448),(320,109412398870107956041179215),(322,819734300642762777),(328,837769598330101906),(329,1089971177462849682),(330,1117024662808698958),(336,133604085973038),(344,133056612221051),(345,316949526095008244352936173582),(346,981886983818403975),(347,9298276039460817494067),(348,7600923328665922953231),(349,1117024664687747178),(350,1117024663614005338),(358,74961038484306139284553848),(359,824256598410469415),(369,11142477469355365228582),(374,95663820357678),(375,2028399433919380983149711151349784),(380,968354193495605368),(390,102816753819818),(391,7084391984856363483200),(396,105563720745112),(397,1117024659587473438),(398,579421829565624924151323582526),(399,1080947483117224001),(400,9150233649832362909775),(401,11585104750433446215706),(402,11585104749883086422042),(404,139102986625233),(410,138555109671041),(413,38884097439363123763655986143537119260),(414,109416162059945487457017935),(419,16980345047),(422,10603733055),(424,132504104657065),(425,968375087236792473),(428,10603716655),(429,37783396492988639789695036),(430,138553096355963),(435,1135028616763613340),(440,1116971880478679065),(446,981890280138301504),(448,73148092724462486729998470),(453,1117019164310954048),(454,1693423836756623461),(455,1468229558448218118),(456,1761484),(457,981898531710427271),(458,503659944320735686646582926196433734131762),(460,981890282487513178),(462,133603213631642),(463,126458200121478),(464,1116992773615968284),(467,963873135131844742),(471,1053928081825734687),(474,4928942484120846370356042750451741),(477,810742502202146832),(481,145657470096019569166547280476480911769634),(486,8634062630277010899082),(489,129207314866386),(490,9150639008984205287530),(492,1974499),(502,1094495670428688586),(503,14832853201),(505,16980304080),(506,61147023406922231373257586619848196130),(511,968372336846889098),(512,102815746965555),(513,133605831188693),(514,7084297404314104045593),(515,7084252354570109820987),(516,1139547611231781084),(517,1135043461646393468),(528,14430118033),(535,292170473846255545673081602062),(536,1522279351851835410),(545,38689869402176441069002778),(564,16711868620),(565,14430077081),(570,1139530562760556622),(572,1089999763288317982),(579,8523220015904585826442),(580,133606435152087),(581,8634098644228005576842),(582,93698650647388621143105574),(588,117660697682065),(591,986403780873633931),(603,139102919499930),(620,194620672491619),(621,1135039062123438192),(622,136355885244595),(624,15705358563),(625,14429692052),(626,16242262243),(627,6899798441129537486876),(628,810742502202245148),(629,2535600817311215543840439949131810),(632,8043618165941666365563),(648,1117019162029252638),(651,716158662482206859),(654,1080962878159519856),(655,13282196222757367775272),(656,139104932995265),(658,131957033582760),(659,74962293209714411527602344),(669,539769061058762446553242501160),(670,13758603409),(672,16980541659),(678,98967926169768),(680,1089971175985963038),(681,2535581007851665260734022372622370),(683,8633913994994351669371),(689,8080642278820653785222),(706,133056611958907),(713,170161290407195015609613930756355599433762),(714,133055538126971),(718,138554170097787),(722,1581113),(723,968376736504135827),(728,1089999765570019392),(729,69521167673662056447795350),(734,981890284366291008),(735,1117012566570098778),(738,1117021362931589240),(740,118211594494102),(744,1139547061408858292),(746,932332543839166510),(755,1089956881932107807),(756,124526480408519690563682384),(761,9150427321111833264248),(763,1053944577990287390),(764,1139547611231748280),(776,1859759),(777,599232500292500697545736077446),(787,1139544862251368629),(798,15643415502336132104254),(805,14351864145614343323654),(806,9335133471323024957615),(807,14315123789751604543522),(808,14942159955973048975366),(809,8855148803289835233310),(810,15089887040847405711394),(811,1802441),(812,10671513742),(814,3514655),(815,3547451),(816,16980476117),(817,1053968769125146726),(818,8966153571994233585811),(820,3547423),(821,132504036917312),(822,15938563407515484930110),(823,3187043),(826,842273747377537158),(827,1581105),(828,139102986346675),(830,120410617782426),(835,2596428235151315378489095767769102),(836,968374535870169230),(838,14228791441),(839,1135043457754038391),(840,1094498968359362743),(841,1135035759562022942),(843,3547447),(844,13960306888),(845,14765629585),(846,316949526759199150935728701496),(851,80273610948675),(854,1080963428250927248),(855,3547457),(856,72846266958301467556077702),(857,133605830647955),(858,3318099),(859,100616656593031),(860,15052993570294320398402),(862,1094495120135815354),(864,3023183),(867,3481935),(868,3514703),(870,14942313105852063088706),(871,138554706968699),(872,2941275),(873,3416411),(874,3039579),(876,13758603412),(878,8929151952371149299727),(879,12953444497),(883,968389382498336903),(885,13577348635934796931113),(886,11806479192865622130736),(897,133055538217083),(899,1053937981860438159),(901,3481969),(902,134702725243050),(904,3383667),(905,3039591),(906,3449203),(909,1117024661198004336),(912,4464634545523806453830),(913,1089990966792642584),(915,833262149740863630),(917,1035908187906162790),(918,1089951383434608754),(925,869296994879168658),(926,981886985562972214),(927,2596457951153826611658494940250174),(928,981883686357368922),(930,15790989454925808517182),(931,702641815480746012),(936,309519165923766777377276010522),(954,684627416971264024),(972,1116972981198831736),(973,139104933011692),(988,127004197077022),(989,1053922586415644778),(998,11437499272096421175318),(1006,911187042852144603715137839207),(1008,819735405792378934),(1009,12765628834750780792858),(1011,15680281961188467228714),(1012,8966104026349072146571),(1013,4612231017210527072312),(1015,2596450522303779527950940601040922),(1017,981864992377716826),(1018,16980517069),(1020,227808473242741080245412249614),(1021,842273747645841542),(1022,11585118278274758623261),(1024,6125881977415719326687508350492710),(1026,1135006073687965820),(1034,16711688375),(1037,16711819471),(1040,16443252917),(1092,102815747006621),(1124,1080969473349263407),(1126,16980476104),(1127,9003105606939157643476),(1128,3383655),(1130,1080992565912625264),(1131,3449209),(1135,138553096478876),(1136,6899906536318096859289),(1137,15237587132714521968702),(1138,8965959893569615552647),(1139,37783396443447392137895961),(1140,38690090808164962095530022),(1143,118208171548814),(1144,3481959),(1145,316947410622438425180156444710),(1146,133605831123122),(1147,36876702132791713634959422),(1149,14228791499),(1151,309520677302469803284835729470),(1152,91277699689437103546294314),(1154,100617260548135),(1155,113810125037703),(1157,105565331374143),(1158,128657491705979),(1159,102266795728959),(1161,136353804632183),(1162,136354878374007),(1163,11142315338119512449038),(1164,102266258858047),(1166,2454431560583041301546289728946210),(1168,824256598411174023),(1169,98968060395688),(1171,316949224417041260440665391152),(1175,1139544861848199306),(1176,8523418197380820164758),(1177,14765744282),(1178,8634067138824709456076),(1179,118208171557017),(1181,117657543196806),(1182,136353804820632),(1183,70617772876889756967697211924345651234),(1184,1906744597028558015456429025345550),(1185,3449143),(1188,707150362641645626),(1190,139098758217868),(1192,136355684073591),(1193,316950432973840415854866948125),(1194,1134987379708313724),(1195,864771402066083904),(1196,837749804301860922),(1198,8855477611152610369702),(1199,573075883791680385716032233651719182409766),(1200,15495841549746455691326),(1202,16980238489),(1203,16980353224),(1205,139102986444973),(1206,1085473625350701102),(1208,16980336794),(1209,3481903),(1210,128657223270523),(1212,316949526759199144338658934840),(1213,105558351282222),(1214,14228791503),(1215,120409074057375),(1217,1139544862251368625),(1220,3383607),(1221,6369280803736156874078517545369659),(1222,139102919491794),(1223,515043509754858294182025461899),(1224,2596450523211359430959640590401592),(1225,1117005969500332110),(1226,623996742166819330510323900585),(1227,3514715),(1229,3547439),(1230,13356005721448725102666),(1231,12953444525),(1233,139103053766856),(1235,113812004135051),(1236,819739253143093302),(1237,1671321),(1240,117659825176744),(1241,869297544836251801),(1242,12215066743),(1243,1116992773750186014),(1244,810742502202261534),(1245,96217939001483),(1246,10670530575),(1247,8855504605810728960144),(1248,102815008759955),(1249,7933045820878834753671),(1250,7084265876919165763648),(1252,1116998822675251352),(1253,842260551895662682),(1256,105565331505215),(1257,995405479415865374),(1261,21270183535852147602728915695626321982),(1262,1053937981860438171),(1263,1139547611231699122),(1264,120410952949907),(1265,3383631),(1266,1134993976173994014),(1268,136353804197953),(1273,16174817453),(1275,12953510041),(1278,990912328639307915),(1279,1134992872366907451),(1281,105564794503231),(1283,16980353239),(1288,968361341193633816),(1290,810742502202212376),(1299,120409073901718),(1301,118210050646163),(1305,12550750259),(1307,102815008735379),(1308,120407194738827),(1310,102816753819802),(1311,15200693639618629337136),(1312,8523224525001234464906),(1314,6899798441129872670736),(1315,98416962257043),(1316,9298275992726473170974),(1317,3416435),(1319,299616552599050415966396022834),(1320,6752292044734167334958),(1324,14027448473),(1328,767575416430541658444316205106),(1330,8966104026349407748235),(1331,9150422825756194070571),(1332,120410953343179),(1335,16174973137),(1336,118208171458695),(1337,8043465029807218565175),(1338,108203214751035348977377327),(1339,3121467),(1340,2040012),(1341,113810125013127),(1343,16711811229),(1345,916112505662629218849355423799),(1347,1139531116342493384),(1349,136355885498548),(1350,101167351849095),(1351,927828394320977935),(1352,16980344949),(1355,3481963),(1356,11621998264422006079530),(1358,7600842272124739649670),(1359,3416427),(1362,106115154387089),(1363,104576031414278396255133725),(1364,16980344941),(1367,10671538203),(1368,54407454853935372958818443),(1369,12550660235),(1370,14161502355),(1371,747786514375139103323181146126),(1373,14430118095),(1374,9298276039463032750258),(1375,54407528654423566593441931),(1376,8486326530506415587462),(1377,12953510057),(1379,14765686987),(1384,8966104026349407781003),(1385,1134993977985957913),(1386,7084382989751668965434),(1387,1090000867967975594),(1389,1094495120404332698),(1391,3449191),(1392,118209782210714),(1393,14832730312),(1395,1053941280395296874),(1396,1121483178768482438),(1397,1810641),(1398,14832853192),(1399,9150512881256066572303),(1400,12953518129),(1402,1116998273120706712),(1404,121510196502728),(1406,14832853207),(1408,837755296490397713),(1409,138550948782203),(1411,128657693171867),(1412,6774904225824438227951665614864398),(1413,954876934013632654),(1415,981870490875461722),(1416,990879339733221515),(1417,118208171581587),(1419,1080970025589129360),(1422,12953444495),(1423,87421510361227),(1427,87421241925767),(1428,1094477526070509718),(1429,136905573081145),(1430,1099011914909311159),(1431,15772336230),(1432,16980533461),(1433,102815008792718),(1434,247607957310063223079140941863),(1436,886401642488316184145080803375),(1437,15348267597156779278398),(1439,316949526648410568763380154394),(1440,124524082349806706056069180),(1441,1000293334364073782189368819741),(1442,118209782210702),(1445,316949526648410569313739948058),(1446,2596450522303779392823708514402326),(1449,14631461015),(1450,309520677302469797786337919024),(1451,128106058088617),(1453,102814673133707),(1457,8486331036855090659496),(1458,102266258841655),(1459,8117283551094953418892),(1460,13208413754460270772294),(1464,8117522254519789093004),(1465,2535593388461832583465130476830737),(1467,129207314825421),(1468,118211594018951),(1469,58335283027421969567768632),(1470,130306826453197),(1473,139104530301141),(1475,9298276039463033012434),(1476,1745104),(1477,102816283877533),(1478,16174817425),(1480,1139544311555596466),(1482,8892321555856643178700),(1483,1040449725516931207),(1488,1090000317138518221),(1490,16175038676),(1492,8633918497494803005611),(1493,16175038679),(1494,990893633384423564),(1495,130304208887976),(1496,1094477526137757862),(1497,132504104665233),(1499,136902151168176),(1500,10671570959),(1501,8929061901822569136274),(1502,8929264565456209174663),(1503,16711688345),(1504,96217938968721),(1505,1089973926376145066),(1506,2596450522304591288276824347000894),(1508,139102986543277),(1509,1139547611231641815),(1510,14832820381),(1512,73450729886136926427529384),(1513,1053939631262097546),(1516,139103993233608),(1520,133055538421906),(1522,139104395952333),(1523,130306356682952),(1526,16980336848),(1527,16712081617),(1528,927840490828922958),(1529,16980582608),(1530,2974031),(1531,118209849516191),(1532,837748703783444496),(1534,116009685147786),(1536,6715331001493094449206),(1537,968374537145409671),(1539,87421510344839),(1540,100615985537171),(1541,1053944577587634200),(1542,2535600816102142132265419658395682),(1543,1058448728715903115),(1544,837769594638655542),(1545,14832697501),(1546,819754099772031030),(1547,120409073991837),(1548,8966158069548157419667),(1549,102815747006603),(1550,864791194617643062),(1551,16309305557),(1552,856702567521385544690514485330),(1553,9187532497135450030186),(1554,1121516168144322706),(1555,126458200121495),(1556,6899902026121131114550),(1557,14765645969),(1558,12953493657),(1559,12953428113),(1561,8486430115490425069607),(1564,8043496572600890507354),(1565,981886983012835344),(1567,1103514961828012178),(1569,15975159617400802197518),(1570,120410617741466),(1572,8966135548799832473746),(1573,940873120095352198417707663405),(1575,1094498968963571890),(1577,73450582456316567458594962),(1578,1040432681274695830),(1581,1040432681274564746),(1582,1089990967195295774),(1583,12953460905),(1584,8855306447427124691088),(1585,102266259095598),(1589,2596450522303779392819309930954790),(1592,29922832695026112912244742),(1593,711654512695713822),(1594,981871590387089498),(1597,126035018231867061119369266),(1598,16175038617),(1599,1139531115805270173),(1601,13577744960948678787120),(1603,1134992876326084625),(1605,828762947891486858),(1609,515045625707084013109853143180),(1613,111225898279992691517685777),(1615,2535581007247460636867287574519822),(1617,102815008792726),(1618,13577366650333306880080),(1620,9150454355355390812312),(1621,1089970077414260850),(1623,15906562251),(1624,986391134678106271),(1625,7932924197847889485967),(1626,96217938968711),(1627,96217938993287),(1628,1089956881395236895),(1629,1080950782457741424),(1631,990912328639144093),(1632,837768498281513018),(1637,842266598605668486),(1638,1134993977986187388),(1640,58035339234529919429312576),(1641,15643401989337891192891),(1642,105564861235264),(1643,105564861186112),(1644,7084337941660231131200),(1645,16980475997),(1646,12953510069),(1647,14698094737),(1648,100615985512601),(1649,106115154436265),(1651,1080981022584717456),(1652,986380138286637190),(1656,1646745),(1657,8892199937224012447774),(1660,7121262966551994310710),(1661,14698127514),(1663,14765711567),(1665,716156463526002742),(1666,87421443252359),(1667,1139547061408727220),(1670,1116979579476705400),(1671,1094498966681591986),(1672,9298276032309361516649),(1674,87421711663243),(1675,96217939026059),(1676,1117010369292337304),(1677,1116971880478384153),(1680,842270996652179590),(1681,16711401502),(1682,9150675058121249792105),(1683,1116991675178483832),(1685,911200038324734293855363924016),(1686,102816418201768),(1687,124806650757288),(1691,9150566931049000927325),(1692,930969599633477189230731780152),(1693,1099011914909573335),(1694,12215107647),(1695,133603213631658),(1697,1094477526137757831),(1699,1116971880478400537),(1701,1094495120403939478),(1702,9150620988537844391975),(1703,129207314866379),(1705,1139544311555645621),(1706,1094503914618151085),(1709,1121502422369714342),(1711,133055269232695),(1714,109412398870107956040917039),(1715,14832345241),(1716,14832312348),(1718,113261912113215),(1719,1117027412125221016),(1720,124806113878154),(1723,12550660253),(1724,117660294815774),(1725,222109000056931),(1727,1010195646232350740450671951938),(1729,842269348257308817),(1730,123617129618052973334986786),(1731,932347937874485393),(1734,96217939001489),(1737,87421711687819),(1744,10537345169),(1745,14361829407),(1746,14362591297),(1750,8966135553199758000274),(1752,117660697665560),(1755,16711393425),(1760,16711688373),(1761,14765203601),(1763,139104933011676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1edc0edc16f10c5 0xea62388318869f 0x15cc2b5803b02aa 0x29140b1403b8172) (w 0x1f2c3c288ef01b6 0x210c0b7817902f6 0xec42b87a90002 0x15b427081de8077)) (q (w 0x2a9c08187c102c6 0x2d9459d86d30fc6 0x210c0ac84a70ae2 0x43cf8847107e) (w 0xcf42d540b98046 0x8c07741558856 0x3bc02e836a81df 0x177405c884901c2))) (q (q (w 0x213431f80171046 0x210c41f8847109e 0x56401d8001094e 0x41c19d40b98046) (w 0x8c0bf8b3b0da6 0x149c5ab859681c3 0xa1c18682ac820f 0x2a7438380090e1a)) (q (w 0x9a413581ad02ce 0x11c45a980c3020e 0xf8c1f4843f13e6 0xf6423384c9170e) (w 0xec05c83670ae2 0x3a4559818c8187 0x28ac5c3850308ca 0x308219dc467055b)))) (q (q (q (w 0x1b4c19d842b16a6 0x8a40ac84a71676 0xc3219dc0230462 0x27241b5853703c2) (w 0x123c19ec6d7152e 0x15241dc82ad0856 0x1a3c1ea871b1326 0x11c40ac84a70676)) (q (w 0xab6011823108ce 0x1f1a082c1050815 0x3be3e887d301de 0xcee3d2816b0f01) (w 0xa043c5816b0f5d 0x2a7c0778cbb0676 0x1f62077c0231676 0x22143db88bb154e))) (q (q (w 0x2e1c26a80ee8677 0x1b4c19d80e10856 0x8c08281591676 0xee419e8aa681df) (w 0xe844c989b70a92 0x3bc34783d50e36 0x8a42338471055a 0x4140ac84a70462)) (q (w 0x8c00b802481df 0x38669e80e0804b 0x1f6441c835700ed 0x10ac01280e1110a) (w 0x119c48a857f170e 0x414077801709c2 0x2e40ac84a70186 0x23fa012c0230076))))) (q (q (q (q (w 0xd1429d85190826 0x170c2e086eb018e 0x276c1e887050e5e 0x7f4264854911c6) (w 0x15ec233889d0542 0x5641b384a70ada 0x5c2df889b0f52 0x8c45188a10c7e)) (q (w 0x11c45398b7a80ef 0x1dc44c80c3113a 0x226c31f8017105a 0x9443c88a31142) (w 0x1dea012c0230076 0x2d94238899105ca 0x212441180230aee 0x24541ae884d108a))) (q (q (w 0x1de0118105002e 0xa6c05485c10371 0x298434e82c30a26 0x20cc17281a912f2) (w 0x229c437878d115a 0x24543368697117e 0x2d0c30e40a98046 0x170c2e084eb0d9a)) (q (w 0x1fdc3d685190a36 0x26444bc869d10d6 0x238c38e838d0e5e 0x2ce43c440b98046) (w 0x169405c40c385ca 0x2e61148915094e 0x3a416285f30801 0x69423240c78192)))) (q (q (q (w 0x150c27f8387018e 0x692063c02309aa 0x3860118b8703be 0x20dc6a680c71161) (w 0x2a2063c229122a 0x8a42bb85990172 0x20e406189908153 0x31c05488b31182)) (q (w 0x1a5c56f80e109aa 0x2cec33689610da6 0x24541e88001094e 0xd9c26485770542) (w 0x11c408280170452 0xadc27d40b98046 0x1c7434b88d114c2 0x6a417285f10e52))) (q (q (w 0x22cc68887931072 0x2e42ff84db118e 0x5c48a822908e2 0x1dc2bb82a1020a) (w 0x119c000803b0ad6 0x8c1b380250ae6 0x34340548ccc8173 0xa841e8800108e2)) (q (w 0x5c264857706ce 0x6a054c023020a 0x17fc4e987b708e2 0x403b80b90152) (w 0xec1b3856b08ce 0x1fca00dc0250ae6 0xb0c4c780c9164e 0x1ca44cd86971002)))))) (q (q (q (q (q (w 0x11c43c282e50be2 0x6a444e850f1456 0x5ac3c240779132 0x7f403b87cb08e2) (w 0x1ea441685770542 0x245400d88431142 0x132400b83e307d6 0x15cc2b58467020a)) (q (w 0xd9c000803b004a 0x1d52000c46f0046 0x2ca200bc7630352 0x200dc1bb01da) (w 0x7dc0c44001979a 0xee170895e804b 0x1a1a000ca070001 0x32a203bc41500d6))) (q (q (w 0x1e12054c2351306 0x272205cc78b0c12 0x8c3f740c3962e 0xe740288d3e818f) (w 0x3be0a18c7281c3 0x50e2ee85e11185 0x50c41a85d9106d 0x2c453b87fc834b)) (q (w 0x300c07281888163 0x8c0ad41b985ae 0x77e011849482b7 0xfea0fec02307f1) (w 0x8c1fb42318046 0xab601183fc8537 0x2d3215bc0230fd5 0x8c471433b8046)))) (q (q (q (w 0xd9e011869c867b 0x25821c6c0230cd9 0x8c59d43ab8046 0xefe0118744877b) (w 0x2cfa1e0c0230c79 0x8c4a943c58046 0xbb601182ec8793 0x23ca1eac02311fd)) (q (w 0x8c5e243d78046 0xfe601188f687ef 0x25021fdc0231611 0x8c39f43fd8046) (w 0x10660118c628817 0x2dca1adc02306b5 0x8c669441b8046 0x10d60118b548847))) (q (q (w 0x31aa087c023021d 0x8c15944378046 0x10f60118b4a8567 0x2642220c0230885) (w 0x8c4ed44438046 0x11460118978888f 0x2252011c0230085 0x10e23788550c86)) (q (w 0x1d62217c1a9085d 0x1904402445382e2 0x115618483050a3a 0x1cb222dcda10f65) (w 0x34540b380e901c6 0xee40f583fc88bb 0x50c2378d5e88bf 0x11ce23788908287))))) (q (q (q (q (w 0x1da43d9811d1965 0x5f40bc816702c6 0x8c42f84710f1e 0x50c41a80eb0c56) (w 0x19223ec47300ca 0x1f52032c47308e2 0x1943c7847d02e6 0x20d4315802310be)) (q (w 0x68a032c4730286 0xb545dd823905fe 0x1c07681b51806 0x68e2bd82ec8287) (w 0x34140b1811d0e59 0xccc1b2447d8a2e 0x7a4328818f05b6 0x8840d081a703c6))) (q (q (w 0xd24357899b0446 0x1e403a872c85b7 0x35c06a872c8667 0xc1c1818caa81ab) (w 0x123e57580a28907 0x57a248c095028d 0x19a41c6415f822a 0x32fc0ae449382b6)) (q (w 0xe4444844958d9e 0x2f34448449d8a7a 0x85c39644ad89a6 0x53408e811f0246) (w 0x1f5422e839107ce 0x12b4575878f02e2 0x1176448849d0ed2 0x8c427a8573115d)))) (q (q (q (w 0x92436e82231936 0x212a24ec8810ed2 0x2242256c1f10452 0x1da4257c68d08ce) (w 0x1e3c22e87b302ee 0x1b3c057815c8977 0x132e22e85e70faa 0x8ec36684110b19)) (q (w 0x18741a2836d031e 0x14642e185c10aa6 0xd9c382872f0a36 0x12b4172833d08a2) (w 0x22a44618023106a 0x11cc03287ff10e2 0x12ec26984a70996 0x11743c787b30c1e))) (q (q (w 0x281c44843459102 0x5dc3b484af09a6 0x23143c7845d0f66 0x34c4624345868a) (w 0x34e32286411186 0x12cc011839301e1 0x10465f98967140e 0xb942218579115d)) (q (w 0x230c0118835095a 0x324a239c78f00ca 0x11cc53c83dd07d6 0x19640b384110996) (w 0xd14040841d1856 0x1da42f387d501a6 0x1e3c22e87b302ee 0x34c5c688bc81a7))))))) (q (q (q (q (q (q (w 0x11743d981770ed2 0x120c1b540d38f1e 0xfa40838265068b 0x33c426984811356) (w 0x11ec537441181a6 0x22da208c0d30822 0x194462843515ae 0x2bac47d8d07117a)) (q (w 0x70c0cd840f08f6 0x82c108823b0616 0x164a22ec41101a6 0xd9c226851b0a32) (w 0x57406388c508a2 0x129c4b383d1113e 0x11fc26989ab15da 0x58c081836d08ba))) (q (q (w 0x1943ff88711152 0x19140e182d90406 0x22f4069830b1186 0xdac06980fb0822) (w 0x80e0998c0e81f7 0x3ee06980fb0689 0x120c13186d91971 0xdb406980fd1356)) (q (w 0x34e1b580fb0faa 0x259a07dc3e515ad 0x359c3d9434588fe 0x1da4069885f02f6) (w 0x11f46c980d48823 0x1d44778890889b 0xb3c41a445d8822 0x266c16d83650446)))) (q (q (q (w 0x1c0c123838d0d5e 0x18c40e89191096 0x29409780bb0262 0x1cb40b381631782) (w 0x21c4454845d01aa 0x341432180650ffe 0x104422687b30686 0x34c42f8345118a)) (q (w 0x1f540b7845a81ab 0x1044069885f01aa 0xccc62d86b081ab 0x338406c81670096) (w 0x341416c82e1106a 0x5bc3ea84811186 0x35445e8da10f66 0xb3e20880d310be))) (q (q (w 0xd2c1b2833d0d51 0xe411d8261103a 0xd0c1f483eb059e 0x1ecc0ae84811356) (w 0x33c42138da115da 0x190c20880d5117a 0x217c0328345118a 0x2e840ae403981a6)) (q (w 0xe46e140d58396 0x1f541f38b6684c3 0x1da40bd87b302ea 0x217c01c89ab04c2) (w 0xb3e01c84d301a6 0x1b1c48b849d116d 0xcf41e0870512e6 0x105c32388bd0dba))))) (q (q (q (q (w 0x12044d588c3083e 0xe403284d3081e 0x212c0f881230e06 0x32dc40e82450242) (w 0xb3c08e811f0e5a 0x5d43ea817b0f66 0x34c42f82610ed2 0x212c6c1881c8073)) (q (w 0x10f2122c1f10696 0x1cb4016823903c2 0x363405a884b0206 0x19403f8bc11b06) (w 0x5f43b481730faa 0xe43c781790f66 0x217c1af83630476 0x16c2b4402d81a6))) (q (q (w 0xec405185970ad6 0x8242628c130766 0x207412388bd084e 0x1da429e823b005a) (w 0x1e3c0bc87b302fa 0xb6069885f0072 0x19242a3833d147d 0x134c45e840f0c4a)) (q (w 0x91403284c50412 0x5f43b481730faa 0xe43c781790f66 0x349205ac0d310be) (w 0x10d42c788b70ae6 0x134c45e840f14f2 0x1f5412280650412 0x5f43b4853d02e6)))) (q (q (q (w 0xe43c781790f66 0x826069885f0c86 0xbac3768d771095 0x12fc3468a7f1186) (w 0xcf435487050412 0x19405a88c50c86 0x1da40bc87b3048a 0x1e3c0b987d502fa)) (q (w 0x2d6069885f0072 0x2d204cc4c50131 0x15c055402d805a 0x13441d9815d005a) (w 0x1ecc2628c13096a 0x1f540be876902f2 0x217c01c878f02e6 0x47c0a440ab81a6))) (q (q (w 0x188c24a405780ae 0x113c22b8057005a 0x2ac269868d08b2 0x5e43ea87690f66) (w 0xe43c7817302fa 0xf12016c0d310be 0x4dc251403983d6 0x2ae4908ac080af)) (q (w 0xc4a05ac1f115a9 0x70c0d780b508de 0x280c0da8187019e 0x2d60f8883b1216) (w 0x33c09281c30631 0x7c441d8187016a 0x2d64858a03036a 0x305a069c7110b45)))))) (q (q (q (q (q (w 0x1c4c5b4412599a2 0x1433a890a8293 0x82650181f11076 0x20ec10481290631) (w 0x4ec33a420983e2 0x242c06f82088473 0x5b43ac424590aa 0x10ac2d9885484c3)) (q (w 0x168c36a81de859f 0x216c26b83b9059e 0x40c09d88570aee 0x21641f886390c6a) (w 0x914169827118aa 0x280c0f8883b10be 0x280c00286751216 0x9160f8883b1216))) (q (q (w 0x36b2167c61310a9 0x14ac10484e101be 0xa2c198813b0016 0x20ec50181f71216) (w 0xb4c0db8cd703e2 0x20ec122828b1762 0x37e4858a0303e2 0x6d44ab80cf10a9)) (q (w 0x242c50181f11076 0x3b44ab41b581be 0x21540f8883b019e 0xb52067c0df1216) (w 0x25ec48580cf036a 0x2d442a40cf86b2 0x335205ac90b05ae 0x18e431785f10a1e)))) (q (q (q (w 0x37e06782d91406 0x37c26b80d30e39 0x34e2bb886110b6 0x2de4215812505fe) (w 0x9c431c8635042e 0x62c2bd885910be 0x2d4145827f0512 0x20ec501890b019e)) (q (w 0x52206fc85503e2 0xcc43085a3070e 0xf340ec82ff0856 0x18e431a812d024a) (w 0x15c442e857d04e2 0x37c2bb885b09ae 0xa240c5857b10b2 0x280c067827f058e))) (q (q (w 0x242c05a828b10be 0x218a019c1f11076 0x1c9c527892f0b72 0x218454583130a1e) (w 0x15c442e827105b2 0x21642bb885b09ae 0x33c0e1827f0af6 0x2d4145885f1406)) (q (w 0x4960f8883b1216 0x327c3fc8cdb10c5 0x1d640818069082a 0x8ec1088253065e) (w 0xbfc0a1800919a2 0xcc42b83b9024a 0x15c44bd885b10ba 0xd643e180df0aee))))) (q (q (q (q (w 0x33c13f828b1406 0x242c05a82890316 0xce42a81f11076 0x292c38283951a55) (w 0xe1c11886c313c6 0xfc09f8069082a 0x8ec129832f0eb2 0x50c42e800919a2)) (q (w 0x15c44bd885b05fe 0x1f0c31c8577024a 0x216442f827106b2 0xb1c144818b0af6) (w 0x33c05a828b04fe 0x7c441d8a031216 0x34a019c03310aa 0xcc5bc842b08de))) (q (q (w 0x217c2bd885910aa 0x9c414582890316 0x20ec31c8635016a 0xce4858a0303e2) (w 0xcc00282391215 0xfe0f8883b1406 0x2c002828b059d 0x20ec019890b0af6)) (q (w 0xfc501857d03e2 0x20ec01981f70656 0x255a019ca0303e2 0x20ec2d380ed0412) (w 0xcc16581c303e2 0xce42a80cf1216 0x2c1a01fc6c103f9 0x8a205ac40d0aea)))) (q (q (q (w 0x38c4ab40cf8366 0x33c42a40d381d2 0xce0f8883b0066 0xf2a021c0430669) (w 0x192444740cf87ba 0xc345e140df90aa 0x50e5f98042824b 0xbb20a4c9e910a9)) (q (w 0xe440a441b58ae2 0x70e20f8bef0293 0x522038c20700e1 0x50a021c0430fea) (w 0x134a021c0430386 0x11bc06f41438d1a 0x1f8a021c04300fa 0x4cc0f9407d894e))) (q (q (w 0x2114159882281bf 0xd340194149956e 0x7664e882ec8387 0x28a0f9c70b0781) (w 0x163202dc05b01fe 0x12ac1da40a3849e 0x8e632088848413 0x5ec0bb8db110a9)) (q (w 0x94e6d18d78848b 0x28603d80350141 0x2704682826d1275 0x42c0b7826d8f92) (w 0x2152163cb8d10aa 0x94e0858b8d04a6 0x1e9c0bc82c70f05 0x94e5c6885504a6)))))))) (q (q (q (q (q (q (q (w 0xf042078449127d 0x237c2ff8d19070a 0x191443387ed110e 0xb1e44a893d1126) (w 0xecc49d80790135 0x2bac4b3812f00c2 0x1884311832d1566 0x8a4129888f058e)) (q (w 0xc0c1b6823b052e 0xc1448982ab0546 0x42c057849906d6 0x2ccc0908490858f) (w 0xdac154836d058e 0x143c59742c78216 0x223c04c889511ce 0x7fc44388930f06))) (q (q (w 0x28f40968129061a 0xb1c3e4816b0f4e 0xdb412e882b185e 0xc14181878304a6) (w 0x26624c810b06d6 0x2644d8826706d9 0x9b43c14099985e 0x2154068817902de)) (q (w 0x8ac49d410b8132 0x2ccc58f8ca300f2 0x42c3d3809901a2 0x94e3f383c08253) (w 0x26442a81291b49 0x4a40908da48253 0x1e9c04c885501a2 0x27dc00a40998216)))) (q (q (q (w 0x35c0b1812101a2 0xf9c5d6836a8217 0x5144d58d6909a6 0x1f240ba88550253) (w 0x42e04c875f0216 0x16340fe85311119 0x1c2c36385730442 0xe341e0888b1336)) (q (w 0x1892136c8770566 0x9b42ff88950982 0x99444784150c8a 0x244c4d889ab0422) (w 0x30b411d83071126 0x1d7c1b6836b177e 0x8a441588770132 0x5409b8887002a))) (q (q (w 0x58c408806313ee 0x35c4838cb702ce 0x5ec0b688550f92 0x2643af810b0f4e) (w 0x4846038b3281af 0x26c432282408217 0x205417b88930046 0x90666e836d06d6)) (q (w 0x5c43e4810b002a 0x5dc3d3817d10aa 0x2643af80d70f06 0x1e9c44487c881af) (w 0x1e0c2a6817702e2 0x2643af830b060a 0xdac0ea8241002a 0x306c49d426d86da))))) (q (q (q (q (w 0xb1e00a80d71382 0x5b43d383a7065d 0x27242a682c70f92 0x5406b80990ebe) (w 0xdb41b581d50482 0x304078426d84da 0x5c41d387c902c6 0xc0c12287830f4e)) (q (w 0x2643af836b04da 0x56120801501ae 0x3066788c1318f9 0x24ec6b480f71621) (w 0x1f241d389c102c6 0x5ec0ba87830f4e 0x54068885502fa 0x5604c875f01ae))) (q (q (w 0x2d0204cca970781 0x17f42a48641067a 0x3c609b897081af 0x49207bc3451b85) (w 0x90610582110f36 0x9160cd85cf0469 0xc3451e855913b9 0xee4129426d8082)) (q (w 0x277419542538c12 0x1acc12a42c7865a 0xcf212ac32d0b6a 0x15ac16342cf8bfa) (w 0x1f5a16dc2870336 0x8a4411430593ca 0x181442b430783e2 0x281c312430b90be)))) (q (q (q (w 0xdac0ea854c861b 0x2e0c4be433386da 0xd160748014866b 0x102a1a6c08914e1) (w 0x5921acc5fb0b72 0x309c05ac4d3016a 0x2d21afc57902ce 0x2d60b3835f08c6)) (q (w 0x134c2378a070209 0x8021afc40f111e 0xbec011420188da 0x2ff4270869086c7) (w 0x7dc0fc8bb1036e 0x26604c853883ef 0x7e63d7816f10b5 0xf121cac4710029))) (q (q (w 0x1daa1d3c5e104f2 0x1d321dac74905ca 0x21b21e2c74902e6 0xf2e1ba83790a66) (w 0x6aa1eec5df00c9 0xfc2c6435786ae 0x4e455a83cc807f 0x93c64143cd8016)) (q (w 0xdac51e83328817 0x1d02208c121065e 0x134a20bccab0c0a 0x31841b64427898a) (w 0x1ea2226c4bd0d1a 0x5d40bd87cb1112 0x11660be876088af 0x1c0c31483630249)))))) (q (q (q (q (q (w 0xdac151833308b7 0x2544a687a888bb 0x9b4154826f02d6 0x18141b6833303aa) (w 0x26cc3918595005a 0x1c0c0ae832b03ea 0x9b413740958562 0xdb4199809303aa)) (q (w 0x181404a87cb148a 0x7d41968595005a 0xac4381815d0656 0x1c8a04ac45d06d6) (w 0x2440b983f108ea 0xc2c2ca815d18ba 0x2460168605012a 0x2c05d80b702c6))) (q (q (w 0xa8c149826f800e 0x22c067862488bb 0x7d42ae819315ae 0xac40ae841701be) (w 0x1c0c22e82890546 0x181403c8458819f 0x37e04a830b005a 0x1c0c06f89cb02c5)) (q (w 0xbf4391802d0c0a 0x33e22e82c9019e 0x25418581730e45 0x105a067c0cf18ba) (w 0x33c18082fd038a 0xac40ae82a308ba 0x12c54687f2819f 0xa240168605065e)))) (q (q (q (w 0x62206fc0cf0e06 0x37c14481fb151a 0x37e38182b1019e 0xb2619784571489) (w 0xbf60b981010e45 0x33c08083b315c5 0xa9462e81730e46 0xa4c33c80950616)) (q (w 0x37c61f86210ab6 0xe62180c15d0562 0x1fcc0258047028e 0xb43028301004e) (w 0x37c14982a5012a 0x1c0058090828f 0xc2c38182c9028e 0x2460168605012a))) (q (q (w 0xac40fd8c070311 0x291c3818091064e 0x51e3818091064e 0xa94013801f05f9) (w 0x317413782930312 0x37c04881fb028e 0xc2c1588703019e 0x3dc3b0401f812a)) (q (w 0x5cc0ba87230123 0xb430280cf82ba 0x37e62e80950616 0x51e23d847f17b1) (w 0x58c0bd81210f51 0x28dc3f980790ec2 0xc2c01686051872 0x37c00f8203012a))))) (q (q (q (q (w 0x1ea200fc7030562 0x1c8c101c1791aee 0x25418580df003e 0x7e01686050e06) (w 0x306a04acc3902cd 0x181404a40df83f6 0xac406f801f005a 0x80c18540958e06)) (q (w 0x1c8c381836b0407 0x9be0168605012a 0xb430282030e05 0x26a04ac0950e46) (w 0x840308623089a 0x9b402082ab0d5a 0x5941b683331396 0x7c2ca81f502ce))) (q (q (w 0x104413782b101be 0x1c0c0168605012a 0x116c137401f82ba 0x10200fc01f012a) (w 0xac40ae83330a7e 0x861b5845b06d6 0xab2020c4c50731 0xd84111406180e6)) (q (w 0x7c0678c5c812b 0xb430280210616 0x1fec0768014803f 0x1e4c2fd878e8043) (w 0x37e40d8bf2819f 0x57625984c1079d 0x3ea0fac4c11791 0x1457440fb87b6)))) (q (q (q (w 0xca010c2890042 0x3ac00a42038696 0x235c1d540218042 0xe8c1d2858884db) (w 0x5441ab849284df 0xabc2be8d6c854b 0xb2411488088593 0xb260f882af06aa)) (q (w 0x4bc52885d502cd 0x7c440488070266 0x3ac40842fd8356 0x203c17e8163100e) (w 0x8a17ec2c90356 0x80c3178301902a 0xbf616482fd060e 0x342164c2c9060d))) (q (q (w 0x15f417e430b81d6 0x20fc1098876864f 0x6ac17e82c9064e 0x118c1cf42fd83e2) (w 0xb243178022864f 0x205417e81510386 0xbf40a881c30592 0x14743228d268593)) (q (w 0x2a9466e8c2f05fb 0xd8618088150697 0x1ed211cc23910fd 0x5c43c6439982ee) (w 0xe7e082876712ca 0x19143b589650225 0x349a089c105073e 0x223a1cfccdd133e))))))) (q (q (q (q (q (q (w 0x337428e896b140e 0xe4c16643a3820a 0x259c5458665016a 0x260c27084d10966) (w 0x349c1b6857912d6 0x33741d18645073e 0x4142ba81130636 0x2b0c1b08301052a)) (q (w 0xb360bb87b08227 0x1eda089c8150225 0x18fc402430182ee 0x15bc08943619a4e) (w 0x27cc66e8bf08727 0x44e1c9811306a2 0xb521c9c63f1105 0xbec6ad80218042))) (q (q (w 0x2af40fa89aa873f 0x65c5b185f515ea 0xf6416d85ad058e 0x44c2b585710ada) (w 0x39423243a38516 0x2ca2072c397087e 0x2392018c031005e 0x8ac0c443978052)) (q (w 0x141410743a59a7e 0xb5c1ce86b30c22 0x83e14580070456 0x141427085431a7d) (w 0x2c2a115c28b05ae 0x1a4447a8dad0936 0xc61cb80310516 0x238431284c7027d)))) (q (q (q (w 0x17d41898abd08d6 0x2ebc2bf80310876 0x6ec0048d3f1aaa 0xb5c0e8839d041e) (w 0xb4c2d682ab0d22 0x3840c340318516 0x83c1d181130062 0xc6145822b05ae)) (q (w 0xb5c01882331a7d 0x4b418c40318516 0x3b42be8876827f 0x61e01880e1074a) (w 0x14fc47a82550c49 0xbfc1638d71157a 0x3841458199032e 0x35c4687422b9a7e))) (q (q (w 0x2fc2119caf50626 0x36b212ac2c70aea 0x15e418c84e1025a 0x3b406e820f0516) (w 0x9546aa887701ce 0x61c115823305ea 0xe946a180dd01da 0xc41ce80e11a7e)) (q (w 0x1892018c1130516 0x12e4251818787be 0x9fc2e985408457 0xac40e584b7065a) (w 0x5742504255873a 0xe042228005094a 0x12dc115825508d2 0xcb415881cb0512))))) (q (q (q (q (w 0x19e4149415d873a 0xe6c4ae82d48457 0x956076857f0376 0x15431184dd0661) (w 0x4ec25984a10946 0xbfc01082d080ab 0x4ec24340218362 0x574062857f15ce)) (q (w 0x2edc122822f039e 0x8c1cf83f10a42 0x72c15886290226 0x31601686030b0a) (w 0x12cc499812d0f5d 0x16c4057847902de 0x16140e582b1018a 0x11e2062c02d0c06))) (q (q (w 0xac409b812d075e 0x57601686030b0a 0x6c615884b30395 0x128419680bf0455) (w 0x72c158815d0362 0x2f0a0aec0c50b0a 0x72c31188210666 0x180c0ae885b018a)) (q (w 0x72c2598585005a 0xbcc11940c58562 0x3840cc82f105ea 0xb4a0aec0c51a7e) (w 0x34fc163815d03ee 0x22320aec19b018a 0x7bc57381af0372 0x31469f80e102ba)))) (q (q (q (w 0x56421288cc8333 0x1ebc3b2812d00b6 0x5cc0b781750f16 0x2f4c1ce833310b6) (w 0xb1c69f820d01c2 0x16e062815d0332 0x1e6c47080230625 0x16c3e8813702b2)) (q (w 0x65c1ce815d0c52 0x34fc0cc82c7041a 0xe94169405b818a 0x314070805b1a86) (w 0x57607083a480b7 0x6660628d4305a6 0x22520d7cd3f0189 0x6c6076805b0bfa))) (q (q (w 0x66c5c8861103fd 0x4fa0dcc0c5000a 0x7fc3088dad0046 0x31400380050c52) (w 0x6bc07680e701ba 0x39c1998af481cf 0x6c40dc80dd0332 0x2ebc3cd40dd835e)) (q (w 0x6c40dc80dd0042 0x3141ce81af018a 0x1a4a010c0c502ba 0x4dc1b187b703b6) (w 0x17f43148159025a 0x3141ce819900b6 0x354c4ef831281bb 0x34fc5d7862481cf)))))) (q (q (q (q (q (w 0x122c3488d53092e 0x7441ce813b0272 0x66406280211652 0x13845c8413981ba) (w 0x7440f781b704fa 0x66406280211652 0x104312413f81ba 0xe7402881ff041a)) (q (w 0x37409c8d3f027e 0xccc062805b0c12 0x14409f81ff0336 0x106062839d1a7e) (w 0x277c470802301cd 0x4cc0978d3f0916 0xe740e880dd0082 0x18a40cc80211652))) (q (q (w 0x14042924021818a 0x356c2fc852103a6 0x216a020c02305f6 0xb4a02dc83b0c16) (w 0x3142ce80410616 0x58a06ec0210c52 0x2e4427081bb19d2 0x10416581d10626)) (q (w 0x18a4062859d121a 0x3cc2f280dd0042 0x37418582d681bb 0x314010859d0082) (w 0x24c427040dd8c52 0xb5c0688c4f0876 0x10406e8c0b01b2 0x18a4062859d121a)))) (q (q (q (w 0x1af42d740d18042 0x10406885c50b8e 0x24342ce80c50c52 0x5cc02d40418042) (w 0x302c02085f701a3 0x36631483630042 0x17e41d889a31b8d 0x84486859d018a)) (q (w 0x18a401140d981b2 0x1042fb80d901a2 0x17da068c0211816 0x11dc4ba40d982e6) (w 0x16ba068c0d10042 0x1d9206ec5cb0872 0x16a073c7570c16 0x1a3401180e702ea))) (q (q (w 0x34406e8bed0c52 0x167448680410bee 0x52010c0c50042 0x312020c8fb07da) (w 0x104486859d01ba 0x167448684b3018a 0x1e7c30587ae8083 0x24340208bec81a3)) (q (w 0x9843e140418b3a 0x2f9a06ec0ef0f42 0x195c2a086250b96 0x39e5f680c50966) (w 0x3be3c580f70ec9 0x2e2c3e8817302ea 0x5ec07740f38082 0x216c07987af02f2))))) (q (q (q (q (w 0x5ec04880b881df 0x24642b87a902f2 0x1a3416382590141 0x8345d780b90ec2) (w 0x5d42e685cb1292 0x188c196832b02e6 0x2e2c26286250f96 0x3bc30488570122)) (q (w 0x39c0208315018a 0xccc12f864c8123 0xdb4196805117a6 0x14602080910656) (w 0xc0c16386df0359 0xccc105812d026e 0xdac1b6832d0656 0x246020805102b2))) (q (q (w 0x139a050c12d19f5 0x171c2d540b98266 0x3be2b882da81cf 0x10a079c34b0085) (w 0xd54480413988aa 0x4f64fe813c827f 0x110a0ccc6090459 0x7c422f41af8bb6)) (q (w 0x6de2f1842e8363 0x111a0dcc5d906b1 0x191449341cb8c82 0x5fe0d5817e839f) (w 0xea0e8c5ff0411 0xbc193403b8c8e 0x20420681670af2 0x4e4082402f883a)))) (q (q (q (w 0x6be32281ae8273 0x6e20e3c355038d 0x134419441b98c7e 0xee2f1803a83a7) (w 0x7e20edc32d0081 0x76c096834f0bfa 0x2440ac897f0d26 0x216a020c04100a2)) (q (w 0x182c41e405186fa 0x15e449a409190da 0x4c41cd818c83b7 0x10ec5328d4b08ca) (w 0xfb40c381da83df 0xcfc62541878876 0xc3465784a283b7 0x9941b041f78966))) (q (q (w 0x4141b5836d05e2 0x8c259810506a2 0x7e45d5889283f3 0x2252104c023020a) (w 0x82431f81f91756 0xd7a104c023020a 0x19143b3420b8642 0x113c5ca420d8ed6)) (q (w 0x8ae5f68ba5083e 0x33741158ac305f9 0x8c08983f112d6 0x228a0fcc1f90412) (w 0x1daa104c8a10c7e 0x2432115c76d0c7e 0x3ca010c0210516 0x33741dd422d971a))))))))) (q (q (q (q (q (q (q (q (w 0x8b4089896d00d6 0xbf2117c9f306a2 0x33741768ce3133e 0x8b4117820d00d6) (w 0x8b601181130c5e 0x19fc26986d300f9 0x1f60d88917081e 0x434573822f8cee)) (q (w 0x13a46968cc10ad6 0x8b40fc8cdd0e82 0x44c4f9896d06a2 0x8b41178112821b) (w 0x7e466e874112da 0x23a117c9f306a2 0x5940b180271562 0x45c4dc89f71812))) (q (q (w 0x15ac573822f0206 0x2e3408983f11982 0x33743a0896d042a 0x27cc1a881f9021a) (w 0xd444f98cdd1a5a 0x43417e8022821b 0x17440828022845f 0xccc1b68d3f0422)) (q (w 0x8ba108ccdd021a 0x84666e82111586 0x8be3da86450f61 0x8ce106831b02da) (w 0xdac0ea896b05f9 0x41466e84c506da 0x213212cc10d0046 0x224a130c8490c8a)))) (q (q (q (w 0xc6a13ec2f717ee 0x834322827d02da 0x4340798259045e 0x964119427d8046) (w 0x8ce011810d01e6 0x9f41198bf7111d 0x224a119c10d05ee 0x1894000888f0c8a)) (q (w 0x8ec0d882bb038a 0x267c1b68419137e 0x3374130823305fa 0x3cc15e81050416) (w 0x8b408682110046 0x8e08983f103f2 0x8c079c46f0029 0x4360e18d3d0047))) (q (q (w 0x44e2ee82e506cd 0x71621f828f0b69 0x9b43e78d390fad 0x84654c832283f3) (w 0x8b62998bf503f9 0x27fc3cf8343109d 0x56450383468467 0x107434c802e82b3)) (q (w 0xe1c27e425991be 0x6a40318587081a 0x103c2f181c7027e 0x4d4098895684fb) (w 0xa26608883884ff 0xa3e3ab86010ed9 0xa4e3cf86010f6d 0x3ac3b882eb0fad))))) (q (q (q (q (w 0xac616c82d306a6 0x6fa165c0010f91 0xe420dfc4c50cae 0x15e428842d58a7a) (w 0x2bf400042db88de 0x1f2216dc7c905b6 0x304c011831908e2 0x1f1c0aa817e85e3)) (q (w 0xef42db8a9f0af2 0x1f4c16d86410396 0x6ac3dc85730ada 0x2bb43e589d3094e) (w 0xa020aac9670fb2 0x1f2c3e3817f0b36 0x2a7c2bc87d10c82 0x6ac3e881cb077a))) (q (q (w 0x1f5457689d3094e 0x190417881550aa2 0x5564b387d90fa6 0x552058c2790161) (w 0x2a3a0aac56d0ae6 0x97c17682b30ade 0x6ac1b6826b0476 0xc140aa87cf13a6)) (q (w 0x1f4a0bfc7bf12ce 0xb9418c817f03f2 0x274c60981ab0ee2 0x1f5c0aa87cf07ba) (w 0x1f544b38a49060a 0x16943e1417f8f7e 0xd6c38e83430bda 0x1f540d5850f067a)))) (q (q (q (w 0x33cc1b641f987ba 0xd0c1ad42f1985a 0x1f4c17882f38f86 0x129c0d5817f03f2) (w 0x304c3ca87d913a6 0xc143eb81550f9e 0x5fe3ea89671492 0x1f5c0bf802305e5)) (q (w 0x259c3ec84a70356 0x348c3ea8c130f2a 0x5fc57682ca82ff 0x15d416541f98ade) (w 0x16dc0e587d10597 0x1f4c4e98aed094e 0xb6c0d589670fb2 0x9f2178c17f03f2))) (q (q (w 0x143c19783d503c2 0x31c3eb82ed0206 0x1efc000846f0afa 0x2cb4467842b15f2) (w 0x1f4427084030b56 0x266c0aa87cf094e 0x274c1e088f1071a 0x7443e082f10356)) (q (w 0x304c3ca8aed0f96 0x259c3ec87d30c82 0xb2c0bf81f905b6 0x520aac17f15da) (w 0x6ae260817f8722 0x32920fcc3b903f9 0x7ac21e427d8a92 0xaec10581b08597)))))) (q (q (q (q (q (w 0x2722105c2bd04c2 0x6bc42c42bd8046 0x28a16dc5bd10ba 0x8c11440a3882a) (w 0x7600e84f885e3 0xbac3ce80230f41 0x95400a42f385ca 0x15ec2b6857909ca)) (q (w 0x2b6c00042558ae6 0xbce179876e85eb 0x7260e681c909f5 0x352a17bcc1309a5) (w 0x2de413f87e901a6 0x1022069c8550876 0x143c4308c250ab6 0x23240d484150d0e))) (q (q (w 0x218c335882510ba 0x18c2de85ff072e 0x15cc42c80430a56 0xbb442b8007138a) (w 0x1e43ac80330112 0x2de404580d30002 0xacc2b588c885f7 0x15cc42c804300c6)) (q (w 0x1e4044803305da 0x11bc43042fb85f6 0xb64019856b05b6 0xbec4128b291916) (w 0xa42b98027000a 0x7b2069c85501a6 0x45408881170cf6 0x71c15982a5040a)))) (q (q (q (w 0x56c14c815e8223 0x1a144a1865d0586 0x6a411281b70d02 0x784081832e822b) (w 0x45c594883a82bf 0x2144088815b104a 0x10c1c686690fca 0x1ec22941b78066)) (q (w 0x11c43be80d30f86 0x57c0ad407b90aa 0x16f4306865d022a 0x33416181110d2a) (w 0xcc02181a9047a 0x1df442b87e510a2 0x129c5d282da8223 0x45c0db80c701ea))) (q (q (w 0x2094594883b0b7a 0x18c03d82ed0222 0xcc021852b0b32 0x34c3e188590026) (w 0x2de4215844f10ae 0xe2c43084710efa 0x15cc42a802708de 0x10ec5bc40138052)) (q (w 0x34e009885500f7 0x163a088c11703bd 0x8400f411583e6 0x151c19a8bec8043) (w 0x18c460582eb039e 0x16c123859d0042 0x3cc2e2850f0046 0x314020828b11aa))))) (q (q (q (q (w 0x15f417641178ade 0x15e433186b7022e 0xa0c1f882c90aae 0x56e06280410516) (w 0x45c3318a4101b1 0x1c0028af51816 0x56c079802300b6 0x104145857d05da)) (q (w 0x25941f882c9018a 0x314020828b0b3a 0x45e07686e681b3 0xc206cc57501b1) (w 0x15d4062403187e2 0x102018c03102b7 0x1eea0afc28d0aea 0x57c4ac860b0aea))) (q (q (w 0x3660ad80d90062 0x16c2fb816f01a1 0x86c251812b0aea 0x16e1e380310046) (w 0x16c01884b30b39 0x82018c57501b2 0x165a010c0310aea 0xea2018c3e307d2)) (q (w 0xfac4d5405b8046 0x2ddc23540d19b86 0x10ac21687a90f4e 0x195437284d907ee) (w 0x6e414e8555181a 0x1e8c3cb87ab06b6 0x17640e587af0c8a 0x73417985fb0b72)))) (q (q (q (w 0x176432285ef0bd6 0x9b42dc85fb07f2 0x17ec3da85d90c8a 0x134c205874a81b3) (w 0x1c1425386151b86 0x3032095c645067a 0x2e8417387a90952 0x26ac23882b70bd6)) (q (w 0x4ac06b86190f5e 0x1c742cc87a30f2e 0x364322833d0e5e 0x1ed42ec85fb0b72) (w 0x12a45d087a88257 0x1e5c2a48c0d0f5e 0x2bc42c6415b8f46 0x17ac16c82dd02b6))) (q (q (w 0x26ac238840f056e 0x1c14253859909a6 0x16e4322833d0e3a 0x8c3ce85d90bf6) (w 0x1ed406c812b0f42 0x36417982b681b3 0x296426940d98f6a 0x4fc0368d7a8257)) (q (w 0x6720adc1eb122e 0x63c337806d038e 0x56c11f82430c9e 0x1e62036c1eb1aca) (w 0x314a0adc0e901c6 0x352c0f78131026e 0x56c09a8ad082bf 0x19448a85dd02be))))))) (q (q (q (q (q (q (w 0x57e15780150bc2 0x63e15785731229 0x47608f811d0f31 0x19400a84611891) (w 0x5942f982af0bc2 0x540b380e901c6 0xabc08d41b78bba 0x6642bd8a668237)) (q (w 0x71e15789150bba 0x1dac577824900f9 0x2cc42bd814305da 0x265c3f18d370d1e) (w 0x220c00081c70dfe 0x4742f9884d0af2 0x5940b3810301d2 0x6dc26a811b117e))) (q (q (w 0x178403280150c72 0xabc0af85bf122a 0x4762ee818f1172 0x1dac20a8aa90459) (w 0x220c00083b90286 0x543188b310af2 0xabc0af85bf122a 0x18c2ee818f1172)) (q (w 0x6de2f08065023a 0x2140ad8c190f31 0x1acc0b141c78116 0x13542ee815b0f32) (w 0x17840328015036e 0xfc29683fc839f 0x1dac17684150492 0x18ac03a808303db)))) (q (q (q (w 0x7b2041c0630c72 0x20c0e7857b00f2 0x18c31c862b036e 0x4740e388830772) (w 0x542f08065122a 0x16fc2ee818f1172 0x1c6a0dbc2af02be 0xabc48a81b70ada)) (q (w 0x13540e2884c836f 0x1b0c54f899d0196 0x10fc2328387055a 0x1d4176815b0f32) (w 0x18c31c807f00f2 0x4740e388830772 0x542f08065122a 0x57c2df818f1172))) (q (q (w 0x22fc15781b70d1e 0x77a03fc5dd0236 0xdec0528431155e 0x9f4044851f0f32) (w 0x1c1417686b50de6 0x1b8c337815b0da6 0x1b0c4f1824d0492 0x7e401f819d0106)) (q (w 0x1fc3b58415045a 0x1a3c08d88bf0a92 0x71c44183b9036e 0x63c45c811d00c6) (w 0x1f5c48a815f0b7e 0x177431886390c56 0x19415780150bc6 0x1fe07980658bc2))))) (q (q (q (q (w 0xabc00a846f1229 0x43410980148107 0x6cc00a40cb8452 0xcc08680cb121e) (w 0x4340d988108197 0x32e065820303b2 0x32a02ec05d0029 0x176086805d06d6)) (q (w 0xcea065c1f307e9 0x8841118b350b4a 0x43633b838d1336 0x26ac238814701a9) (w 0x114c3e140d5818a 0x4762ba87808237 0x259c1648a9107f1 0x1e042b7878d08da))) (q (q (w 0x56e3c4846f0f22 0x56c0ac8a6907d9 0x56e3c0846d12ce 0x1df20afc56f0f01) (w 0x15f4176824706de 0x6bc2c582d90476 0x57c3c6850f0a92 0x17f431f833d0e0a)) (q (w 0x1e04164815b0f26 0x1e443c485db0f16 0x2aa4137415b88de 0x1e4c00e8b6912ce) (w 0x16e42dd870511e2 0x143c1fc833d0782 0xf4423687870c8a 0x1e442ed82c90722)))) (q (q (q (w 0x15bc3c6802d08de 0x56c01680c509ae 0x15e43c587810f12 0x134a00ec11d0f02) (w 0x6a401d87090fba 0x1df43c8850f0ef2 0x134c38587dc8077 0x19142ed85f10e4a)) (q (w 0x5d43a4411d8a1e 0x134c5fb868d0ee2 0xbb401d811d05b2 0x1e4423383910aee) (w 0x741f8800108de 0x15dc125403b8efa 0x92403b403b8076 0xa843a481a906aa))) (q (q (w 0x8c2bb869b0ef2 0x11b424480010076 0x191400e83f10722 0x1e2423787910a1e) (w 0x16e402e83f88077 0xb45ec8793019e 0x119c236803b0f22 0x1e3201dc46f0f12)) (q (w 0xee2b9803b0ad6 0x92c1aa80230ef1 0x35fa03bc57b0eee 0xd9c2f584a91b0a) (w 0x94c0f281850396 0x1524375871d0502 0xf0454b82cf0e0a 0x47632285dd0bfa)))))) (q (q (q (q (q (w 0x1a6c3a482490835 0x1dcc08e878515da 0x17741e887870efe 0x1e120adc0230ef2) (w 0x1ac543803f0772 0x1d2426e8249082a 0x1a6c2a383df058e 0x259c054862503ea)) (q (w 0x1e2c011815b0f26 0x1e443c686450eee 0x1ac554803e8153 0x1d2201fc247082a) (w 0x19141dc803f0286 0x4dc0fb403f8efa 0x1540ff8c170632 0x259c0fa803f0f0a))) (q (q (w 0x1ddc3c5879108ce 0x15ec2b680a90f1a 0x7401d84ef00ee 0xfe237846d0722) (w 0x2bb42338ac707d9 0x954103405588da 0x1dd402a802d056e 0x11b457683cd0382)) (q (w 0xfc423787910722 0x15601d8077003a 0xba425484130785 0x6e421a825305ce) (w 0x91c32285d9056e 0x3843ba415b8a92 0x56c016801b041e 0x1543c2811d0ef2)))) (q (q (q (w 0x2a43be803f0f26 0x15ec2b687770f1a 0x11b43c3877f0ee6 0xe441e8846f0f22) (w 0x13bc01d878b003a 0x10ec4c5401b80ee 0x1562b6878c807f 0xfc01640a981ae)) (q (w 0x1e4405485b70b72 0x11b4576877b08de 0x6c605838d0cbe 0xfe01d878b00ee) (w 0x2e943c686770835 0x1dbc3be82d50e92 0x119c01f83410672 0x1dc01d878b003a))) (q (q (w 0x11b4576801b0ef6 0xce40f58210807f 0x1df43bb810309aa 0x15ec1db8c45170e) (w 0x1de41f6843b0046 0xfc2ec85dd005a 0x11bc3c884670c1e 0x6c605877b0f16)) (q (w 0xfe2368aed0076 0x1764016843b1319 0x2a6237879108ce 0x1d2206bc2cb0345) (w 0x158416a878d0146 0xcdc312876f0a8e 0x2a419e870501ae 0x1dc00e878b0722))))) (q (q (q (q (w 0xec00d8c0b0ef6 0x7dc081846d15da 0xfb2051c03f0f26 0xe9c016862507be) (w 0x15ec3bc877703d6 0x40c051877d0046 0xe4401f879303ee 0x6c605877b0f16)) (q (w 0xfe2368aed0076 0x1e4401f864500a9 0x9240d8403f88de 0x1ac2b6878d082a) (w 0x1e2c00e857b0eee 0x1e1400d877b0076 0xe4434d8749007e 0xd6a02ac46d12ce))) (q (q (w 0x2740d140a38682 0xf243b782d50e92 0x18fc2b6878d0a92 0x1e141dc80550f26) (w 0x1e4400d877b007e 0x7401d878b08de 0x434d401b80ee 0x10542db87491a76)) (q (w 0xe442fe83d507f2 0x138400e878b07e2 0x1e4428785db0076 0xfe00d878908de) (w 0x137402acb7d046d 0x16dc1fc804102b2 0x11bc3c883910c46 0x259c01d801b0f12)))) (q (q (q (w 0x1e3401f879308da 0xd24178877c807f 0x70a03bc1f10ef6 0x1dc3bc80230426) (w 0x7c43bd80778afe 0xec00e83f1007e 0xfc403b403f8036 0x1de00d803b003a)) (q (w 0x16e43c98967068d 0x1e34236807707f2 0xb4062846f0f22 0xec00d8789007e) (w 0x152c0f3853480ef 0x2da41c486b90caa 0xa7c0e485bb152e 0x11441fc83c115be))) (q (q (w 0x1dc3bd81f10756 0xfc01680c509ae 0x1dcc3c686450a1e 0xe441e887870efe) (w 0x176c00e803b0f16 0x11bc3c8801b0f12 0x1de4b38be4807f 0x247419c844b0c35)) (q (w 0x167c13c827505de 0x1c542f581db0392 0xfdc38e872f15be 0xadc2dc833d0756) (w 0x135c03b87930c7e 0x1e1c3bf8773005a 0x1e443c485db07a2 0x7ac0da409d83e2)))))))) (q (q (q (q (q (w 0x7c417083390032 0x1df200cc63f03b6 0xb640e6801906d6 0x16643c383670bd6) (w 0x11b41c8803f013a 0x1cbc38e838d0cbe 0x1dec0f8863f067a 0x176c01d878b1816)) (q (w 0x11bc3c8801b0f12 0x2a60008baa8033 0x642db80d79a76 0x27427083f10f26) (w 0x6c01f877b1816 0xe4401d878b003a 0x11b40ab846f08da 0x11b403b4019807e))) (q (q (w 0x27601f80778722 0x25208ec99517a1 0xac41688073033e 0xb426b859f04e2) (w 0x266c38a82d9023a 0x92c1c683ab06ce 0x17f43c485db0eee 0x1e443c9863f0f16)) (q (w 0xd9a04ac5710efa 0x2543bc80710692 0x17f43c485db0efa 0x1e443c9863f0f16) (w 0x1ddc03582b2812b 0x8c3bc823b04be 0xb645d9874906d2 0x7404a82f106ce)))) (q (q (q (w 0xfc00d87890bb6 0xec3c585fd0032 0x1e4404e87930c7e 0x35c016401988de) (w 0x1e4c00c85b70b72 0x6c270803f013a 0x1e4400e83f10076 0x28440b1401988de)) (q (w 0x761f780008037 0x1b201dc1eb021d 0x2a5c13c827304ee 0xe341e0803b1336) (w 0xfe627802c8077 0x1a63aa80691051 0xdac1b682411391 0x30a036c19b0046))) (q (q (w 0x2fc25040958046 0x12cc33c82910176 0x5204ec90d0082 0x30e45a80bf80ee) (w 0x22e44f98c2306d5 0x22d406188bb0c7e 0x3cc15d40c38086 0x982061c0c30b02)) (q (w 0x3cc06181eb017e 0x34b4238806c8187 0xdb4092828703aa 0x30c00a832b06d6) (w 0x1b60f080430046 0x8ac180863f0731 0x130c1f4810704d6 0x4141c88a6f1756))))) (q (q (q (q (w 0x11c400c846d08ce 0x54036804308de 0x30e1c9888480db 0x35e3b686410ecd) (w 0x41e3ec86410fa5 0xdac087c2a31245 0x476021826904ca 0x49641c863f106d)) (q (w 0x2d20abc46f0209 0x55c00a415b92fa 0x27220afc11d02af 0x10c00a802308e2) (w 0x544c182a708de 0x10a08ec15f023a 0x47608e815f86da 0x49602180230249))) (q (q (w 0x616459863f1161 0x22e20c7cbab0029 0x520cdc8bb0c7e 0x66426b802d0152) (w 0x16d401640a9890a 0x676258817e8333 0x30c0548209031e 0x4fc33f8a9f0ade)) (q (w 0x494036823b030a 0x15b4079819b02be 0x2ea419540a9817e 0x25941058294817f) (w 0xc44131896b0966 0x8ec054802305fa 0xaac2fa81d50086 0x57c4c180bf06d6)))) (q (q (q (w 0x2a408e82150086 0x2fc0548156817f 0xa540ad831a817f 0x834330806b00ce) (w 0x65c0af8263137e 0x85405f80630086 0xbf2061c0a9020a 0x55e02181259042)) (q (w 0x55c1b68c5f0085 0x10c08280c3046a 0xc241b540c38152 0x41a0abc0c30086) (w 0x37c06b410781be 0x19e547810700ce 0x2fc205ac81b0169 0x9144dc807301be))) (w 0x55c06180bf0152 0xe7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1094496220117393614),(1,14499438098204019736582),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,73450914493193647333367872),(10,214),(11,8486322008206566809616),(12,14429650968),(13,968361341394960408),(14,1094496219916017870),(15,16242131067),(16,13893034107),(17,1581239),(18,842269349062525062),(22,1982578),(23,113813010768017),(24,1085495068377850032),(25,12885426239),(28,316949526648469115558536011802),(29,95792390646165790491515755970568301646861304848465951),(31,1017933926738837618),(32,15704932475),(33,1572993),(40,1053962172458033216),(42,139102919475405),(43,990912328102273183),(45,118209782202524),(46,63),(47,8117486221324723585168),(48,12322780866295170981919),(50,136347428249630),(51,75264487419813961329401871),(52,7600878292668978028559),(54,128651517878315),(55,1117021362663121002),(56,1116998272919207993),(57,9335106438178442059823),(59,16980517079),(61,1094495120403849351),(62,264946674384318914057694560270),(63,7986405406),(65,15436013623),(72,128655343706179),(74,9150666030585056788624),(76,316949526648469137000623489066),(78,1139539361068925051),(80,14698373277),(81,37783396492987538264776733),(83,1089998668676251814),(84,132506855677999),(85,8486326530506415587471),(87,14698373279),(88,37783396492986988307603485),(89,87421241958547),(90,136903090495630),(92,842260551895662620),(94,70730240837517654205972586),(95,128651517878286),(96,16174522521),(97,136355146375215),(98,16242262139),(99,316949526648401579158459105306),(101,11693407061300033534034174736996377386904019402786),(103,1135040157205880856),(104,10268844173),(105,8966176071297988091968),(106,16241598587),(107,1135039057157431312),(108,74959156763271189135605788),(110,105563720745104),(112,133603213631627),(114,8966158069548157690003),(115,1139547611231699154),(119,133606837543093),(120,139102919286943),(121,249),(123,16979796113),(125,1090000316467355818),(130,138555110064257),(132,8043618173089699971210),(133,102815008792711),(134,2152196156503189161312645440764359514509197326),(135,101716839465128),(136,104576584812092059776671775),(137,38690127778221449468633113),(138,316949526648496161897325248560),(139,968389382498607239),(140,85772108693569),(141,864777999537930265),(142,15704940673),(146,74962440801673151497175169),(148,12953297049),(149,14765645977),(156,1135039059909247105),(158,1053963273782313099),(159,11142297321521979711530),(161,14765686929),(163,16980467865),(164,50183103494236468530076297548616032270),(165,11437499272096421175334),(167,14765711505),(169,16980336793),(170,121509457936414),(171,128654202904623),(172,128657491943547),(174,1094477526070386822),(175,1441921),(176,1094492920978464918),(180,118208171483271),(191,204),(195,76473524262214439305699543),(196,94018043199622),(197,98416089710726),(198,124804368777350),(200,92918531571846),(201,95117554827398),(202,99515601338502),(204,124258908258418),(206,1810651),(210,136355683680375),(213,2072797),(214,86871888822416),(215,4501550551669362114616),(216,264946674421302480245042307086),(222,842274847291949210),(223,139104664256669),(225,12886196287),(226,1094498968694907027),(232,73446966471086422723354653),(233,16980304081),(238,8597178146578054185105),(239,12765696388194831515674),(248,516155),(252,12322906976431257542670),(254,1504246261309063182),(256,16980467927),(257,12885418031),(262,1117024658647949328),(265,7932942225442484772927),(267,1089990971020664967),(268,5387097863744825860121),(275,118208171556999),(279,1117024659453255708),(280,1504246261309030414),(281,1135009371148263485),(284,1135039061318180942),(290,1139547611030438069),(300,9298140911678505844881),(301,8929174493463661822102),(317,7932942212247070113857),(319,8080538682834816122944),(322,819734300642762777),(324,1135009372893569078),(327,1135009370343432208),(329,1135009371148738588),(333,1504246261309063238),(338,316949526648234912983139139598),(342,1504245711217672206),(345,38690127697123120131727374),(346,981886983818403975),(347,563016481592819768),(348,7600923328665922953231),(350,136352395329688),(355,1053945129088696492),(358,1080949679992283153),(362,14429692049),(369,11142477469355365228582),(374,11677450286),(378,8966113033551817031834),(379,13960282269),(380,968354193495605368),(382,9150666023438097121409),(384,1134992876326035473),(387,12214329398),(391,7084391984856363483200),(396,105563720745112),(398,579421829565624924151323582526),(399,1080947483117224001),(402,11585104749883086422042),(413,316949526648266451926372466710),(414,1860057023036440638),(418,10671546503),(422,118209245339783),(427,10603716663),(429,4612231017210392854588),(430,138553096355963),(435,38690127778222552604196920),(440,1116971880478679065),(454,1945625415956480062),(455,1468229558448218118),(456,1761484),(458,153),(464,1116992773615968284),(468,118210386182300),(469,1891582220428034110),(474,9150269686871960772624),(477,810742502202146832),(478,1873567821918552126),(479,1927611017446998078),(480,1909596618937516094),(482,711652313672458256),(485,1630431716156735555),(489,129207314866386),(490,37783285803524145908678718),(491,38689869460746876463071270),(502,1094495670428688586),(505,16980304080),(507,316949526648509678744729436222),(509,827014676003959742973000204302),(511,968372336846889098),(512,102815746965555),(514,7084297404314104045593),(515,7084252354570109820987),(516,1139547611231781084),(524,12483674158),(528,14430118033),(529,1909594969401598011),(531,16980246685),(538,37783285803524144297918512),(539,316949526648266447527789019174),(544,4722884429816101527578),(552,38690127778222551798890552),(582,93698650647388621143105574),(583,995392284404056200),(591,986403780873633931),(624,15705358563),(625,14429692052),(632,8043618165941666365563),(681,2535581007851665260734022372622370),(689,8080642278820653785222),(718,138554170097787),(722,1581113),(734,981890284366291008),(735,1117012566570098778),(740,118211594494102),(756,124526480408519690563682384),(787,1139544862251368629),(805,14351864145614343323654),(807,14315123789751604543522),(809,8855148803289835233310),(811,1802441),(812,10671513742),(830,120410617782426),(836,968374535870169230),(839,1135043457754038391),(840,1094498968359362743),(843,3547447),(845,14765629585),(851,80273610948675),(854,1080963428250927248),(857,133605830647955),(867,3481935),(868,3514703),(871,138554706968699),(872,2941275),(873,3416411),(876,13758603412),(879,12953444497),(886,11806479192865622130736),(906,3449203),(909,1117024661198004336),(912,4464634545523806453830),(917,1035908187906162790),(925,869296994879168658),(926,981886985562972214),(931,702641815480746012),(936,309519165923766777377276010522),(988,127004197077022),(989,1053922586415644778),(998,11437499272096421175318),(1008,819735405792378934),(1124,1080969473349263407),(1128,3383655),(1135,138553096478876),(1140,38690090808164962095530022),(1143,118208171548814),(1144,3481959),(1149,14228791499),(1154,100617260548135),(1161,136353804632183),(1162,136354878374007),(1179,118208171557017),(1185,3449143),(1192,136355684073591),(1194,1134987379708313724),(1195,864771402066083904),(1196,837749804301860922),(1202,16980238489),(1203,16980353224),(1217,1139544862251368625),(1220,3383607),(1223,515043509754858294182025461899),(1227,3514715),(1229,3547439),(1230,13356005721448725102666),(1231,12953444525),(1235,113812004135051),(1236,819739253143093302),(1237,1671321),(1242,12215066743),(1243,1116992773750186014),(1244,810742502202261534),(1245,96217939001483),(1246,10670530575),(1249,7933045820878834753671),(1250,7084265876919165763648),(1252,1116998822675251352),(1263,1139547611231699122),(1264,120410952949907),(1265,3383631),(1283,16980353239),(1288,968361341193633816),(1290,810742502202212376),(1299,120409073901718),(1301,118210050646163),(1305,12550750259),(1308,120407194738827),(1338,108203214751035348977377327),(1340,2040012),(1341,113810125013127),(1343,16711811229),(1345,916112505662629218849355423799),(1347,1139531116342493384),(1351,927828394320977935),(1355,3481963),(1358,7600842272124739649670),(1359,3416427),(1373,14430118095),(1374,9298276039463032750258),(1375,54407528654423566593441931),(1376,8486326530506415587462),(1385,1134993977985957913),(1387,1090000867967975594),(1389,1094495120404332698),(1391,3449191),(1392,118209782210714),(1397,1810641),(1398,14832853192),(1406,14832853207),(1408,837755296490397713),(1409,138550948782203),(1415,981870490875461722),(1417,118208171581587),(1422,12953444495),(1423,87421510361227),(1428,1094477526070509718),(1429,136905573081145),(1432,16980533461),(1433,102815008792718),(1442,118209782210702),(1453,102814673133707),(1460,13208413754460270772294),(1464,8117522254519789093004),(1467,129207314825421),(1468,118211594018951),(1475,9298276039463033012434),(1476,1745104),(1483,1040449725516931207),(1490,16175038676),(1493,16175038679),(1497,132504104665233),(1500,10671570959),(1502,8929264565456209174663),(1509,1139547611231641815),(1510,14832820381),(1520,133055538421906),(1526,16980336848),(1529,16980582608),(1532,837748703783444496),(1536,6715331001493094449206),(1545,14832697501),(1546,819754099772031030),(1550,864791194617643062),(1551,16309305557),(1556,6899902026121131114550),(1558,12953493657),(1559,12953428113),(1561,8486430115490425069607),(1565,981886983012835344),(1569,15975159617400802197518),(1577,73450582456316567458594962),(1592,29922832695026112912244742),(1594,981871590387089498),(1597,126035018231867061119369266),(1599,1139531115805270173),(1603,1134992876326084625),(1617,102815008792726),(1624,986391134678106271),(1626,96217938968711),(1629,1080950782457741424),(1632,837768498281513018),(1637,842266598605668486),(1644,7084337941660231131200),(1647,14698094737),(1651,1080981022584717456),(1660,7121262966551994310710),(1661,14698127514),(1663,14765711567),(1665,716156463526002742),(1675,96217939026059),(1677,1116971880478384153),(1680,842270996652179590),(1686,102816418201768),(1687,124806650757288),(1693,1099011914909573335),(1694,12215107647),(1699,1116971880478400537),(1701,1094495120403939478),(1703,129207314866379),(1719,1117027412125221016),(1723,12550660253),(1731,932347937874485393),(1737,87421711687819),(1755,16711393425),(1760,16711688373),(1761,14765203601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2242575 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1cc06fc13906d5 0x10a039c0a90086 0x16943e640df81be 0x9e4192869f1286) (w 0x305469789df005a 0x37c1228d2d1982 0x5940b381030192 0x8c314815700e6)) (q (w 0x2a408e806d0086 0x1b606180bf00c6 0x10c1b685f51305 0x1ac61780d680e7) (w 0xdac03980b50472 0x2fc03180a90086 0x19a039c06d0186 0x1b40398043185e))) (q (q (w 0x19e06180bf0152 0x412036c5cd0c4d 0x1ce03380f30ad6 0x19a054c6450f19) (w 0x6ac03940678ad6 0x188c1c88d6e816b 0x3cc05a869b0cae 0x57c10a80670d5a)) (q (w 0x8c07989c900e6 0x2a43c840678086 0x2a61c1817e80e7 0x1022033c39500cd) (w 0x95c09240b58002 0xbb40af825f04a2 0x2fe021862f00ce 0x188c2628177045d)))) (q (q (q (w 0x1cc12e820d017e 0x94412b82fd185a 0x19c176815f04be 0x10e07980430c5e) (w 0x19c17685710209 0x10e07980430c5e 0x452033c3a90029 0x5d43b840738086)) (q (w 0x30ca05fc3c502fa 0x16fa061c01700d6 0x28e434787510956 0x1bc38d879d1046) (w 0xb5461487e100da 0x40c074857304d6 0x59432c81670eaa 0x244c48a8065136e))) (q (q (w 0x10ec016406d8046 0x35e141802c80df 0xb206fc5af0059 0x16a4016410589be) (w 0x4560218364820f 0x17c208ec5c70059 0x10c2c641258086 0x55e021858a8273)) (q (w 0xb20adc28b0059 0x2b6c016415f851a 0x63e348802c830b 0xcea0cbcb870059) (w 0x2ca4016419b8086 0x6ce598802c8347 0xd9a0dac0430679 0x10c1c641b78086))))) (q (q (q (q (w 0x70602183aa8373 0xefa0e3c0430779 0x10c1e041c98086 0x7362cc8bbc8397) (w 0xb20e7cbcb0059 0x314c01641d5983e 0x76e02183d683b3 0xb20f2c04307ed)) (q (w 0x34ec01641e7957a 0x7be6a5802c83db 0x10da0f9c59915ad 0x10c18e41f58086) (w 0x7fe02182b283ef 0x1102102c04311d1 0x16644a842078086 0x82e2cc86ce8413))) (q (q (w 0x85a106c04308a1 0x166412d420f8b32 0x5860b0802c8423 0x69210bc6b30059) (w 0x401641a58b32 0x86e1f6802c8003 0x31a070c0e10059 0x10c0e840c78086)) (q (w 0x166405341d1805a 0x5260218148814f 0x262073c0e70059 0x3bc01640998086) (w 0x89602182a481df 0xb20c3c1870059 0x166407d415d82ba 0x8a62cc8be081f7)))) (q (q (q (w 0x31200fc599003d 0x166406740c58b32 0x396072802c819f 0xe2115c2f50059) (w 0x10c08940398086 0x7160e2802c8227 0x32a009c0130059 0x166406a40cb8086)) (q (w 0x436021810c81ab 0xb2069c0d30059 0x74016407b80f6 0xee021803a803b) (w 0xb2021c0b50059 0x94665402d80da 0x4bc0998025869a 0x26ec515802480db))) (q (q (w 0x2a5c0e5402580da 0xe613c803880db 0xb6405ac36b00e1 0x4be41b8839056e) (w 0xb641a1836b1049 0x281c41c82b706b6 0x1e74253846f106e 0x8be34d8754845b)) (q (w 0x11c400c823582ee 0xc1c116879d0722 0xe5405a422d802a 0x34f42f282b705b2) (w 0x2d40798836816b 0x5416a8284816b 0x1efc1168779046f 0x1b240fc882c8473)))))) (q (q (q (q (q (w 0x54c4188069081e 0x4ac21381c91352 0x51c07b80d5136a 0x20e42628239060e) (w 0x1a611687bf016a 0x2d61c283e70299 0x5206ac12319f5 0x30041a28167041e)) (q (w 0x2d4034822d01aa 0x8b432b84d30152 0x131453f812e80d3 0xc1c1ca806915d6) (w 0x1a6c0bf4069845a 0x188a095c1ab0153 0x4a43bc412f837e 0x1d543df8c1d02e2))) (q (q (w 0x3f415e41298256 0x188c36c85f50556 0x6ac097836b0356 0x201c03583fa81fb) (w 0x1b24417857b0ae6 0x1cf403981c90a1e 0x20dc63f824f105a 0x103c47d89b51066)) (q (w 0x304240847b1aee 0x1de426989651352 0x4a407e882502fa 0x1d540d5860f060e) (w 0xe543bc40c18256 0x1e74094c17701fb 0x30609587550182 0x143c176857b105d)))) (q (q (q (w 0xc1c21a83d50492 0x20b2095c0c11072 0x20e414485ff00ae 0x15cc095883080af) (w 0x6d42f4850f105e 0x26d4240883700ae 0x1de420783db1066 0x8d42698ba50eaa)) (q (w 0xe0c06083070286 0x1efc0b6822e80af 0x1de202bc79d00ae 0x2a43aa81771356) (w 0x5202bc0570f3a 0x12c412c80690002 0xb2054c0c100ae 0x103c04b80cb034a))) (q (q (w 0x13242ff84491712 0xc1c41387df105a 0x54402b80c11072 0x20cc11d80a90126) (w 0x201c67c829704d6 0x67441b836d04ba 0xb60548a7900ae 0x1e7401681290ea9)) (q (w 0x1e740b580fc805b 0x208a016c02d0f7e 0x15e41c879d03a2 0x123c354823b0229) (w 0x26d407f80d1036a 0xd0c16c8dc3060e 0x337c41c882d0bfe 0x1d5406081790ef2))))) (q (q (q (q (w 0x1e74016882502f6 0x58c61480568127 0xd403489b501f2 0x5ec3aa8cdf105a) (w 0x5bc3df81790ef2 0x3043ce802d104a 0x1f840598100806b 0x1de403a80791a06)) (q (w 0x1efc0bd875502f2 0x1e74016882502de 0x26a02bc0350126 0xd402b8aeb01a2) (w 0x5ec3bc87551b86 0x1e74016882502f2 0xd613880de805b 0x15e01682d50029))) (q (q (w 0x20e43768d771045 0x5cc3df802d0182 0x2092034c3950ef2 0x15c3aa817d1392) (w 0x15e07983950ef2 0x1d63aa82d51055 0xdac15486d902fd 0x1a202bc057005a)) (q (w 0x244c03881b50d52 0x5f43aa82d51b6e 0xc1c11d8057104a 0x17fc1ca8779005a) (w 0x15e0608839105a 0xb4412817d00e9 0x15c1b683950ef2 0x1efa02bc02d01aa)))) (q (q (q (w 0xe543bc8057046e 0x2f3467f402d805a 0x7c009805080af 0x2b8409b820e80a3) (w 0x9c01481a310aa 0x9c513805080d3 0x14603d8854804f 0x7e4363807f0395)) (q (w 0x34c42d805110ae 0x1054031803302a2 0x20944e280790eb2 0x14340534051804e) (w 0x216402885e100e6 0xcc412802703fe 0x2324014802b00c6 0x105466c880b0b02))) (q (q (w 0x1a44e280790eb2 0x255c1878b5a804f 0x2dc0f74027804e 0xae0ec803f042e) (w 0x11bc1c88055032d 0xd2019c1d500de 0x1c540e040358b6e 0x4c409a8958807f)) (q (w 0x8cc203886280a3 0x1a636381ca80ab 0x15602a82331075 0x31a039c5790105) (w 0x30c62140758bfe 0x2e9203dc1f50372 0x1fe1c1837f1826 0xdd420c81eb0131))))))) (q (q (q (q (q (q (w 0x7c4295809106f2 0x181c5414093907a 0x182054c37706f2 0xdd4088406980d2) (w 0xdcc03440b386ee 0x1834059406986ea 0x2de5d988508167 0x2da060c8ef10cd)) (q (w 0x1d6c060877f05be 0x184031806b0f8a 0x1b2416c8375055a 0x20340d484ff0dde) (w 0x21ac2f1837306f2 0x15bc43240b78ada 0x10413882bf016e 0x1bc447886970396))) (q (q (w 0x20341aa81a909fe 0x21ac2f1856b0ae2 0x2de1bc83730ada 0x30e1bc837314e9) (w 0x5cc3ad80f70efd 0x32e3e280c782ea 0xde42fd85b903c9 0x123409f40d186ee)) (q (w 0x2da4378899b0d2e 0x91c1bc83730352 0x1e8a069c0b710de 0x304599877f02f2) (w 0x88c03080630f8a 0x1bc4377899b0d92 0x21ac43281a90186 0xdd41b985730aea)))) (q (q (q (w 0x2034428824706aa 0xafa060c0b710de 0x9c40ab811d1656 0x2674020852f10ea) (w 0x2a7c38281cb027e 0x23c4439899b0d2e 0x34c37886e911a2 0xde41ba81a90186)) (q (w 0x2dc437824706aa 0x103c5f640d390da 0x884297813901bf 0x1b2c4f1899b0e0a) (w 0xdcc09b8bb9055a 0x21bc123835506ea 0x21a42fe8875016e 0x17f443a80cb0c12))) (q (q (w 0x129c0fb40cb90da 0x1d6c0d9814301e2 0xab44ce806b10ea 0x1a43638a970f8a) (w 0x15e443280cb0396 0xdd41b980d310d6 0x2dc437835506f2 0x28cc2d140cb90da)) (q (w 0x2640e081e10e2a 0x30443680cb018a 0xd541bb837906ea 0x2fca04cc80d10a2) (w 0xdd41b9829b081e 0x151c0e780428183 0x3043618a9f0a66 0x10e432837906ea))))) (q (q (q (q (w 0x21cc060c46f10cd 0x26604c85dd0197 0x1a9c04d80370011 0x30bc0998dc107d6) (w 0x59432c8a7909a6 0x18c035840f0eb6 0x184156829b0f8a 0x30a004c37506e6)) (q (w 0x21b42b9886b0bc6 0x1b1454f8adf133a 0x21bc1bc83750d86 0x17f40364037816e) (w 0x21ac43685e3133a 0xde41ba85790aea 0x1b605b886f06aa 0x4dc253807510d1))) (q (q (w 0x103c0b284d30206 0xa6c3e2806500c6 0x21940048061055a 0xdd41b9803700da) (w 0xfca004c35506ee 0x1b1c01bc29b081e 0x1b61ba83730396 0xde1ba8373006d)) (q (w 0x3140ac84b3030d 0x1b4061886b0ae6 0xdc3628adf06aa 0x15cc021886c806f) (w 0x17842ee886b10e6 0xfc401b86310bc6 0x16dc3908872806f 0x56403781ed01ce)))) (q (q (q (w 0x30c0ed88f10396 0x138443685e30352 0x21942bc857510d6 0x2443a8015006e) (w 0x21bc1aa837906e6 0x26f40ef4009816e 0x1b1c4cb87c5055a 0xde0e581c900d2)) (q (w 0x2640680090131 0x1774021c46f10e5 0x21a4306803680db 0xde1bb837506e6) (w 0x108c14d80df10e9 0x30c37788f10d92 0xdc015810510d6 0xd54157837506e6))) (q (q (w 0x20f405b886f101a 0x24036809310da 0x2a4303803e806f 0xd540368037007f) (w 0x219c004883d101a 0xdc2ba8864806f 0x26004809310da 0x22036c57510d9)) (q (w 0x2601b886500e6 0x15dc06240378afa 0xfe0f8803e80e7 0xa6c2c185770795) (w 0x2b7c3638a9709f2 0xdd41b981c10396 0x219403ac00906f2 0x21bc43581f1006e)))))) (q (q (q (q (q (w 0x1bc1e94099816e 0x21a4061c8670153 0xfc04c80910c1a 0x15dc004403f907a) (w 0x138401981588123 0x1d443540338122 0xdc43280b710de 0x240398032806f)) (q (w 0x240128357006e 0x242bd8867007e 0xde2bd886a8067 0x2600480330bc6) (w 0x158c353812700b5 0x2bf45bb867d027a 0x24413806f0722 0x24413806f172e))) (q (q (w 0xbac3bf403390ce 0x10543ad812501ee 0x21d42be88650536 0x1b2454f871d133a) (w 0x176c37786e911a2 0xdd41b98b690a1e 0x21bc011885106f2 0x32c00488270ae2)) (q (w 0x15dc019886b10da 0x24c2ed8042807f 0x24413806f031e 0x1384436803f10d6) (w 0xce43380330186 0x21b201fc57b1019 0x16e2b880930ad6 0x16a03ac07710cd)))) (q (q (q (w 0x21ac06088730bb6 0x11bc0f3405b8ada 0x56c2b584e101de 0x15b4433807500b6) (w 0x57202dc009104e 0x219c004882701da 0x26628281a28123 0x2640e280e10d4d)) (q (w 0x209c04881a30376 0x143c10240998012 0x21cc1b9809910d6 0xb640d1819f0182) (w 0x209c0ad809105a6 0x219c02d886f0012 0x209c5a288668123 0x2da401b40998012))) (q (q (w 0x1f1405986d711e2 0xde41b980870132 0x16c437803310d2 0x21cc4328091107a) (w 0x15e4435403781e6 0x24404985db010f 0x1b4079887310ca 0x1dfa01bc03710ca)) (q (w 0x8c428817308e2 0x1b64338009104e 0x1a9c0af80e51581 0x1f14075808d0116) (w 0x2194004882700da 0x2da201bc03710ce 0x40c43581df0da2 0xdd41b986890af2))))) (q (q (q (q (w 0x24413837706f2 0x20f4306805b10de 0x219401988690122 0xdc079887310ce) (w 0x23c45b48086806f 0xdc3e280b30dae 0xdcc43280f310e6 0x21bc019886906f2)) (q (w 0xde048883d00b6 0x1b5c3638061007d 0x20f401988690166 0xdd41b980370122) (w 0x21ac5b480ca807f 0x2cc36b88f1007e 0xcc434837906e6 0x16c4378091107a))) (q (q (w 0xfc04c87c4807f 0x58c0758866807f 0xddc30681df0206 0x1b0c36980b30f8a) (w 0xdc01f8063055a 0xcc434837506e6 0x244138091107a 0xde463d81c68067)) (q (w 0xb8a01bc03306ee 0x91c16b8167033e 0x1dc3e2886f01d6 0x8c1018851018e) (w 0x10a01fc009104e 0x266c01f887501a2 0xcc01b81b904e2 0x2441380230406)))) (q (q (q (w 0xfc2b980c4807f 0xcc23788730bb2 0x10a01fc80d10ce 0x2b7c2b7886f16d2) (w 0xde41b980210382 0xcc2ef80230406 0x209c406803f10d6 0x3ac48240218012)) (q (w 0x9c456f87c509fe 0xdcc01b81c100d2 0x177c011820306f2 0x203401f886b0066) (w 0x844328009104e 0x17ec10088748043 0x219c0198021018a 0x2da403a886e8043))) (q (q (w 0x7040688adf10ea 0xcc2ec837906e6 0x20f41098866806f 0x21ac01b81f10386) (w 0x8400488270046 0x304010857b10e6 0x26019802100e6 0x7a010c4710f25)) (q (w 0x2b4a019c0c51a9e 0x17ec00f812d026e 0xfa425180210416 0xcc06281f30bf6) (w 0x321a010c391003e 0x17ec3b6801f0142 0x28456940338416 0xcc66f80cf02a2)))))))) (q (q (q (q (q (q (q (w 0xce2fd801f0416 0x82c0198a270fb1 0x255200fc01f0bf6 0x1f6400f80e901c6) (w 0x82c01081fb0066 0x1df200fc5fb018a 0x1db2010c0bf0236 0x1f64569817105aa)) (q (w 0x14c543859c8067 0x2ec1cd818b0276 0x1bc0f785c908ca 0x88a01bc1590082) (w 0x174110403f80ba 0x10e02e821e8083 0xb02029c05d0229 0x174161405b80ba))) (q (q (w 0x1a602e82be80c3 0xada036c05d0589 0x1740cd407380ba 0x21e02e81b480eb) (w 0x6e2045c05d036d 0x1740e0408d80ba 0x24e02e81c88123 0xa04cc0090c95)) (q (w 0x242a940038012 0x2ce02e82ec8143 0x10d205bc05d06b5 0x1740d740bb80ba) (w 0x30602e820c817f 0x362061c05d0225 0x17408640c780ba 0x17401d40cb8012)))) (q (q (q (w 0x17403d40098012 0x17602e80a28077 0xd6045803500e9 0x270a03dc0c908c2) (w 0x8c39d408b822e 0xe62f080388147 0x65a005c00b157d 0x176c09240cf89c2)) (q (w 0x52c07a806c81a3 0x1d2036c2790bc2 0x34e2f082790b4a 0x1b634b81a900d9) (w 0x193a06cca07029d 0x7a42cf809909da 0x2660c0827903c6 0x213442782e500e5))) (q (q (w 0x7a4638809880e7 0x69c0d0807303c6 0x266c38a8041007e 0x23404882970002) (w 0x98c04b800f09a6 0xdb41ae823b04ce 0x294237806501b2 0x4240a080630102)) (q (w 0x1b4046400f82a2 0xe43dd85730e56 0x63401585e10c0e 0x40c01689e100a2) (w 0xe416a800e8073 0x5a400c8023005a 0x34c2308198801f 0x25640c680c909e2))))) (q (q (q (q (w 0xe607180a302d2 0x9e403a82e505f1 0xe401585e10c0e 0x324071818d12b2) (w 0x8c016800f02c6 0x58a007c1690032 0xae09b8cb107fe 0xe60b48a2b1a41)) (q (w 0xdb41b58267021d 0x3e0078c2f0072 0x12446f8421131d 0x364c51c8b1f01b2) (w 0x2c043ab400f801e 0x9244cd80428073 0x1ec404681a903d6 0x15bc04187ad0f5e))) (q (q (w 0x192021c5790aea 0x1e9403580cb08de 0x5443d5874b0086 0xd2021c1670192) (w 0x11bc032876b076a 0x324069815108c2 0x18340218177006b 0x4d458781670072)) (q (w 0x8c016811f0096 0xd2021c00f0032 0x8c01681851876 0x10c0b2804f02c6) (w 0x3c0a2803902ee 0x11bc1da40358032 0x17845fc827900ea 0x5140bb8039006a)))) (q (q (q (w 0x3c00c8023005a 0xd602181630192 0x1ea4172860d00f5 0x2d403287b50072) (w 0x195c269846708de 0x54400c81850456 0x214027803502c6 0xb4007804302ca)) (q (w 0x11bc3da40498046 0x181c13c807505ca 0x8c01685e10072 0x13e5e6814c8097) (w 0x6401a80490096 0x11c0b180c9001e 0x1d9a01ac04302ca 0x2fc3b14043859a))) (q (q (w 0x11bc2bc876b076a 0x11e55d83f3051e 0x1ed43d682e5017d 0xfcc149846f0af2) (w 0x10c02381771576 0x64011802d0ade 0x11bc04a4047801e 0x1260078581042a)) (q (w 0x4025c20f011d 0x10c5d58afd0212 0x85400c80470092 0x25201ac035001e) (w 0x854237839100fe 0x1db201ac00f006a 0x179404a40478602 0xaa024c00f042a)))))) (q (q (q (q (q (w 0x2d6c09b82270312 0xae515813702ca 0x7c026840100e9 0x2eac00081650192) (w 0x269c0998a9d00ee 0x17740158215000a 0x16011802d05ca 0x1ae113808f02c9)) (q (w 0x2e2025c2150095 0x59c074801102ee 0x28ac10a806b0096 0x15bc5d580010056) (w 0x3c00c8049000a 0x1ed2002c0350056 0x64237802b9a36 0x2a002c005001e))) (q (q (w 0xdac047804d037a 0x2ccc090810b00ae 0xd40078215000a 0xd340ca82bc800b) (w 0x2e68b8b1308de 0x458780b1018d 0x15c40238afd0086 0x9401c83f309a6)) (q (w 0xb4005846f0056 0x2cc2be80190046 0x28409c400f800a 0x146c28c81830b82) (w 0x30403a80c30e0a 0x4240068297010e 0xac172815100ca 0x360218023005a)))) (q (q (q (w 0x2ec00685770179 0x2c0c11d825704a2 0x544032804706da 0x19640218023005a) (w 0x360b380c902ca 0x15dc04e80d300f5 0x59c06480e9001a 0x54403280250072)) (q (w 0x2c237802b05ca 0x2cc011802d0032 0x3c20f840f000a 0x140598b1d0722) (w 0x1600280b30dbe 0x138a005cbcd00bd 0xdac12b83bb0552 0x644cf817106da))) (q (q (w 0x3600286df035a 0x26e415486d90015 0x267c1b6836b04ae 0x1436f81ad001a) (w 0x262438e80d08017 0x1eb40d4850f00c2 0x3341d087b50ae6 0x64011802d02d6)) (q (w 0x3600580b305aa 0x11b41c881550d35 0x36002800d001f 0x1e7c1388c2f058d) (w 0xcc0ac800900ea 0xb4066896715da 0x2c05987ab0f2e 0x5ac3d780230742))))) (q (q (q (q (w 0x3400c8005001e 0x11bc3da82e505aa 0x5ac0a78023005a 0x6416a846d001e) (w 0x7740184009800a 0x2465d826b0722 0x2600282d5029e 0x140048bcd0359)) (q (w 0x3e6a387d6801b 0xe3c02280030d75 0x7f405f8519034e 0x16c03080ad0462) (w 0x8943a7875d0ece 0xb940608171019a 0x23434b80930d92 0x14c43dc40038bba))) (q (q (w 0x10409c81fd0f9e 0x1f4c32987c7017e 0x1c14364899b0006 0x2a3c0438093011a) (w 0x31d2001c2e50bba 0xcc00f85ff0436 0xf6c007800303a6 0x2eac2378391081e)) (q (w 0x6b402b800d09a6 0x1400580b30012 0x11c4011802d0032 0x1611484648007) (w 0x2182004c573006d 0x143403880c106e2 0xa4053801908de 0xb42f0816700f2)))) (q (q (q (w 0x3a41cd84710006 0x2c05781cc8017 0xe6c0748007000a 0x9ec0138042800b) (w 0x409080191756 0x5a453d816702c6 0x11c407480070006 0x216c20a81b08017)) (q (w 0x20ec3ac885d10ae 0x364648063138a 0x1d743b0807d0ec9 0x2324006817d0eae) (w 0x22400c8bab0166 0x29ec0b3800100c6 0x3a4003800302d2 0x40c003c00b08e2))) (q (q (w 0xe6c232806f0ae6 0x3a40b1800501d2 0x7c10080c4800b 0x1607480050012) (w 0x83a004c201003d 0x134a006c3910962 0x232402081e101f6 0x2344cd800d1756)) (q (w 0xc1c880630012 0x524108808a8013 0x2cc014806301d2 0x232451380c50112) (w 0x11b40748aed1756 0x24062808d1336 0x11bc10480890166 0x83c002800300f2))))))) (q (q (q (q (q (w 0x1d640bb87a08013 0x240b3400d8232 0x5f42de400981d2 0xc5c3ab400f9876) (w 0x5f416f805300d2 0x216200fc2b9043a 0xfc0ff801702fa 0x1aa4016803b003e)) (q (w 0x23434b899b010e 0x1c0f08544802f 0x2de40818041020e 0x59c055816300c6) (w 0x14046899b002e 0x86c005800f07ca 0x641d6842907b6 0x745d580b31192))) (q (q (w 0x11c400480e902c2 0xad2007c1690006 0x2ac0b180d716e2 0x3c041802d02ce) (w 0x2c1f38ce7000a 0x2eac21483db0436 0x3a40b0801d075a 0x3e004847102d2)) (q (w 0x1d8c3b58405017d 0x1c009817d063e 0xa40818bab08de 0x29ec0b381630002) (w 0x2c1ae8019000a 0x32d400783f30012 0xc238816901d2 0x11bc23380ce800f)))) (q (q (q (w 0xfcc003806f0152 0x140048cb5001e 0xb54010400581d2 0xc2388319000f) (w 0x82002c0050013 0x11c4003400b88e2 0x337c06e40078006 0x1e00380030632)) (q (w 0x50c24f811912ad 0x14233839115fa 0x58c06d80d513c2 0x11c400c400f8006) (w 0x48c13f874702f2 0x14001800f026a 0xcdc103400f93c2 0x9fc0288747005a))) (q (q (w 0x40c09a81230ac6 0x1bc4f080050006 0x5e400d4013801e 0x5e4f080050e8e) (w 0x5c49b8a390231 0x5dc51c8758802f 0x1e844ab89370032 0x27840028003002e)) (q (w 0x195c05a82f6802f 0x10cc0098017096a 0xf2003c007001e 0x3e04d809f03ae) (w 0x13a006c00d0031 0x255a009c11f00b2 0x11c400c80130432 0x4e00280031626))))) (q (q (q (w 0x3600184710019 0x3600680130721 0x218a000c00109a5 0x20ec3d0886100ba) (w 0x1ed405b87b68027 0x2f3402a801302f2 0xc1f984d3094e 0x11c400c800108de)) (q (w 0xe441f0800e8003 0x204017800508da 0x1c21084710002 0xb540334001801a) (w 0x400580010006 0x13419780018006 0x4004813302ca 0x5f44778a14800f))) (q (q (w 0x23c0ca81910326 0x28ac4ab80250022 0x1400180010012 0x11c416a827a8017) (w 0x40048a2b12ae 0x1c00580050006 0x361c10c8a10800f 0x1c4d389571946)) (q (w 0xc00080091456 0x11c413d400b800a 0x1c4d389570016 0x2451580050006) (w 0x150002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h16 h43 h94 h95 h97 h108 h111 h112 h114 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4012,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1074,Z1991,(R u63 Z3128 63)⟩,⟨⟨Z335,Z4111,Z335,Z335⟩,Z1264,(R u112 (R u108 Z2268 108) 112),Z3539⟩,⟨(R Z612 u80 80),Z1430,(R u119 Z2627 119),Z3809⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),Z2859,Z3928⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4033,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1153 u55 55),(R u112 Z2052 112),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨(R Z404 u80 80),Z4131,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u18 Z1306 18),(R (R Z2325 u111 111) u125 125),Z3594⟩,⟨Z647,Z1470,Z2673,Z3860⟩,⟨Z922,Z1799,Z2935,Z3946⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4054 u43 43),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1187,Z2109,(R u63 Z3266 63)⟩,⟨⟨Z491,Z4164,Z491,Z491⟩,Z1364,(R u112 Z2369 112),Z3680⟩,⟨Z669,Z1510,(R u119 Z2738 119),Z3883⟩,⟨Z966,Z1886,Z2977,Z3965⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4077,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1218,(R u108 Z2200 108),Z3341⟩,⟨Z550,Z1401,(R (R Z2537 u97 97) u114 114),Z3765⟩,⟨(R (R Z772 u80 80) u111 111),(R u16 Z1623 16),Z2793,Z3908⟩,⟨Z1023,(R u98 Z1938 98),(R u63 Z3031 63),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4018,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1094 18),(R u119 Z2000 119),(R u63 Z3138 63)⟩,⟨⟨Z343,(R Z4116 u43 43),Z343,Z343⟩,Z1273,Z2285,Z3553⟩,⟨Z624,Z1438,(R u119 Z2639 119),Z3828⟩,⟨(R u82 (R u65 Z862 65) 82),Z1752,(R Z2880 u55 55),Z3934⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1158,Z2060,(R u63 Z3232 63)⟩,⟨⟨(R u1 Z420 1),Z4147,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1328 82),Z2335,Z3614⟩,⟨Z652,(R (R Z1494 u94 94) u95 95),(R Z2699 u114 114),Z3864⟩,⟨Z935,(R u108 (R u98 Z1827 98) 108),Z2958,Z3951⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4061,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1192,Z2117,(R u63 Z3273 63)⟩,⟨Z512,Z1370,Z2380,Z3686⟩,⟨(R Z719 u80 80),(R u63 Z1560 63),Z2755,Z3895⟩,⟨(R u18 Z972 18),Z1898,Z2995,(R Z3970 u43 43)⟩⟩,⟨⟨⟨Z309,Z4083,Z309,Z309⟩,Z1226,(R u108 Z2252 108),Z3467⟩,⟨Z556,Z1412,(R u34 (R u18 Z2557 18) 34),Z3786⟩,⟨(R (R Z776 u95 95) u111 111),(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2804 u114 114),Z3915⟩,⟨Z1037,(R u98 Z1948 98),Z3086,Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4023 u43 43),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1115 82),Z2014,Z3195⟩,⟨⟨Z352,(R Z4121 u43 43),Z352,Z352⟩,Z1282,Z2299,Z3575⟩,⟨Z631,Z1444,Z2654,Z3833⟩,⟨(R u82 Z901 82),Z1777,(R u119 Z2888 119),Z3938⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4045,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u119 Z1165 119),(R Z2088 u43 43),(R u63 Z3237 63)⟩,⟨⟨(R u1 Z426 1),Z4156,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1343,(R u112 Z2357 112),Z3620⟩,⟨Z657,(R (R Z1499 u95 95) u125 125),Z2710,Z3874⟩,⟨Z951,(R u108 (R u98 Z1839 98) 108),(R Z2962 u123 123),Z3957⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4065,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1210,(R u98 Z2148 98),Z3325⟩,⟨Z524,(R (R Z1389 u95 95) u123 123),(R u112 (R u108 Z2472 108) 112),Z3733⟩,⟨Z724,(R u63 Z1568 63),Z2763,Z3899⟩,⟨(R u82 Z998 82),Z1905,(R Z3013 u114 114),Z3976⟩⟩,⟨⟨⟨Z319,Z4097,Z319,Z319⟩,Z1235,(R u112 (R u108 Z2256 108) 112),Z3496⟩,⟨Z562,Z1421,Z2596,Z3792⟩,⟨(R u16 Z782 16),(R (R (R Z1658 u80 80) u94 94) u128 128),(R u127 (R u119 Z2841 119) 127),Z3919⟩,⟨Z1052,Z1958,(R Z3096 u44 44),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4029,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1134,(R u112 Z2042 112),Z3199⟩,⟨⟨Z395,Z4127,Z395,Z395⟩,(R u18 Z1290 18),Z2311,Z3582⟩,⟨Z637,Z1453,Z2664,Z3840⟩,⟨(R u82 Z907 82),Z1790,Z2912,Z3942⟩⟩,⟨⟨⟨Z184,Z4049,Z184,Z184⟩,(R Z1176 u95 95),Z2096,(R u63 Z3243 63)⟩,⟨⟨(R u65 Z447 65),Z4160,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1356,Z2363,Z3641⟩,⟨Z663,Z1504,(R Z2726 u55 55),Z3879⟩,⟨Z962,Z1866,Z2966,Z3961⟩⟩,⟨⟨⟨Z282,Z4073,Z282,Z282⟩,Z1214,(R u108 (R u98 Z2158 98) 108),Z3333⟩,⟨Z544,Z1394,Z2511,Z3739⟩,⟨Z742,(R u63 Z1573 63),Z2781,Z3903⟩,⟨(R u82 Z1010 82),(R u34 Z1922 34),(R u63 Z3019 63),Z3980⟩⟩,⟨⟨⟨Z331,Z4104,Z331,Z331⟩,Z1248,(R u112 (R u108 Z2261 108) 112),Z3506⟩,⟨(R u108 Z600 108),Z1426,(R Z2615 u55 55),Z3803⟩,⟨(R u16 Z789 16),(R u34 (R u1 Z1669 1) 34),(R u127 (R u119 Z2849 119) 127),Z3923⟩,⟨Z1064,(R Z1982 u55 55),(R (R Z3119 u123 123) u128 128),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4014,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1076,(R u119 Z1994 119),(R u63 Z3135 63)⟩,⟨⟨Z340,Z4112,Z340,Z340⟩,Z1265,(R u108 Z2273 108),Z3540⟩,⟨Z618,Z1432,(R u119 Z2632 119),Z3817⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),Z2871,(R Z3929 u43 43)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4034,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1154 u55 55),(R u112 Z2054 112),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨(R Z405 u80 80),Z4132,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u82 Z1316 82),(R (R Z2326 u111 111) u125 125),Z3595⟩,⟨Z648,Z1471,(R Z2694 u114 114),Z3861⟩,⟨Z924,(R u34 Z1800 34),Z2938,Z3947⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4055,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1189,(R Z2112 u97 97),(R u63 Z3268 63)⟩,⟨⟨(R Z507 u66 66),Z4165,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1366,(R u112 Z2370 112),Z3682⟩,⟨Z670,Z1516,(R u119 Z2739 119),Z3884⟩,⟨Z967,Z1887,Z2978,Z3966⟩⟩,⟨⟨⟨Z300,Z4078,Z300,Z300⟩,Z1222,(R u108 Z2205 108),Z3462⟩,⟨Z551,Z1403,(R (R Z2538 u97 97) u114 114),Z3773⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u16 Z1626 16),Z2794,Z3912⟩,⟨Z1025,(R u98 Z1942 98),(R u63 Z3036 63),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4019,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1103 82),(R u119 Z2003 119),(R u63 Z3139 63)⟩,⟨⟨Z344,(R Z4118 u43 43),Z344,Z344⟩,Z1274,Z2289,Z3560⟩,⟨Z626,Z1439,(R Z2644 u123 123),Z3829⟩,⟨(R u82 (R u65 Z864 65) 82),Z1765,(R Z2881 u55 55),Z3935⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4039 u43 43),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u119 Z1159 119),Z2064,(R u63 Z3233 63)⟩,⟨⟨(R u1 Z421 1),Z4153,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1329 82),Z2339,Z3615⟩,⟨Z653,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2700,Z3866⟩,⟨Z938,(R u98 Z1829 98),(R (R Z2959 u123 123) u125 125),Z3953⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4062,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1200,(R u34 Z2122 34),Z3317⟩,⟨Z515,Z1375,(R u63 Z2396 63),Z3688⟩,⟨(R (R Z720 u80 80) u94 94),(R u63 Z1562 63),Z2757,Z3896⟩,⟨(R u18 Z983 18),(R Z1900 u97 97),Z2997,Z3971⟩⟩,⟨⟨⟨Z310,Z4091,Z310,Z310⟩,Z1228,(R u108 Z2253 108),Z3488⟩,⟨Z557,Z1413,(R u34 (R u18 Z2560 18) 34),Z3787⟩,⟨(R u16 Z778 16),(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R u127 (R u119 Z2834 119) 127),Z3916⟩,⟨Z1038,(R u98 Z1949 98),(R Z3092 u44 44),Z3994⟩⟩⟩,⟨⟨⟨⟨Z88,Z4024,Z88,Z88⟩,(R u82 Z1121 82),Z2017,Z3196⟩,⟨⟨Z353,(R Z4122 u43 43),Z353,Z353⟩,Z1285,Z2300,Z3577⟩,⟨Z632,Z1446,Z2655,Z3835⟩,⟨(R u82 Z902 82),Z1779,(R u119 Z2889 119),Z3939⟩⟩,⟨⟨⟨Z139,Z4046,Z139,Z139⟩,(R u119 Z1168 119),Z2091,(R u63 Z3239 63)⟩,⟨⟨(R u65 Z437 65),Z4157,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1344,(R u112 Z2358 112),Z3632⟩,⟨Z658,Z1501,(R Z2721 u55 55),Z3875⟩,⟨Z952,(R u108 (R u98 Z1840 98) 108),(R Z2963 u125 125),Z3958⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4067,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1211,(R u98 Z2151 98),Z3327⟩,⟨Z529,(R (R Z1390 u95 95) u123 123),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3735⟩,⟨(R u16 Z725 16),(R u63 Z1569 63),Z2767,Z3900⟩,⟨(R u82 Z1000 82),(R u34 Z1906 34),(R Z3015 u114 114),Z3977⟩⟩,⟨⟨⟨Z320,Z4099,Z320,Z320⟩,Z1236,(R u108 Z2257 108),Z3498⟩,⟨Z565,Z1423,Z2598,Z3793⟩,⟨(R u16 Z783 16),(R u34 (R u1 Z1663 1) 34),(R u127 (R u119 Z2843 119) 127),Z3920⟩,⟨Z1057,Z1973,(R Z3097 u44 44),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4030,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1140,(R u112 Z2045 112),Z3200⟩,⟨⟨(R Z401 u80 80),Z4128,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u18 Z1297 18),Z2320,Z3589⟩,⟨Z638,Z1455,Z2665,Z3849⟩,⟨(R u82 Z910 82),Z1792,Z2920,Z3943⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4050,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1182,Z2102,(R u63 Z3246 63)⟩,⟨⟨(R u65 Z449 65),Z4161,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1357,Z2365,Z3644⟩,⟨Z664,Z1507,(R u119 Z2727 119),Z3880⟩,⟨Z963,Z1874,Z2968,Z3962⟩⟩,⟨⟨⟨Z287,Z4074,Z287,Z287⟩,Z1215,(R u98 Z2160 98),Z3335⟩,⟨Z545,Z1395,Z2512,Z3741⟩,⟨Z750,Z1606,Z2787,Z3904⟩,⟨(R u82 Z1011 82),(R u98 Z1932 98),(R u63 Z3023 63),Z3981⟩⟩,⟨⟨⟨Z332,Z4108,Z332,Z332⟩,Z1259,(R u112 (R u108 Z2262 108) 112),Z3524⟩,⟨(R u108 Z601 108),Z1427,(R Z2616 u55 55),Z3805⟩,⟨(R u16 Z791 16),(R u34 Z1720 34),(R u127 (R u119 Z2850 119) 127),Z3924⟩,⟨Z1069,(R Z1983 u55 55),(R u63 Z3125 63),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4016,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1077 18),(R u119 Z1996 119),(R u63 Z3136 63)⟩,⟨⟨Z341,Z4113,Z341,Z341⟩,Z1267,Z2276,Z3542⟩,⟨Z621,Z1433,(R u119 Z2633 119),Z3826⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2872,Z3930⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4035,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1155 u55 55),(R u112 Z2055 112),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨Z406,Z4141,Z406,Z406⟩,(R u82 Z1322 82),(R (R Z2328 u111 111) u125 125),Z3596⟩,⟨Z650,Z1473,(R Z2696 u114 114),Z3862⟩,⟨Z926,(R u34 Z1802 34),Z2946,Z3949⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4059,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1190,(R Z2114 u97 97),(R u63 Z3269 63)⟩,⟨⟨(R Z509 u66 66),Z4166,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1367,(R u112 Z2371 112),Z3683⟩,⟨Z671,Z1520,(R Z2751 u125 125),Z3885⟩,⟨Z969,Z1892,Z2991,Z3967⟩⟩,⟨⟨⟨Z303,Z4079,Z303,Z303⟩,Z1223,(R (R Z2222 u111 111) u123 123),Z3463⟩,⟨Z554,Z1404,(R (R Z2539 u97 97) u114 114),Z3774⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1628,Z2799,Z3913⟩,⟨Z1027,(R u98 Z1943 98),Z3071,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4020,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1109 82),(R Z2006 u111 111),(R u63 Z3140 63)⟩,⟨⟨Z346,(R Z4119 u43 43),Z346,Z346⟩,Z1277,Z2291,Z3572⟩,⟨Z628,Z1440,Z2647,Z3830⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1768 u43 43),(R Z2883 u55 55),Z3936⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4040,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1161,Z2070,(R u63 Z3235 63)⟩,⟨⟨(R u1 Z423 1),Z4154,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1337 u94 94),Z2349,Z3617⟩,⟨Z654,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2707,Z3868⟩,⟨Z941,(R u108 (R u98 Z1836 98) 108),(R (R Z2960 u123 123) u125 125),Z3955⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4063,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1201,(R u34 Z2125 34),Z3318⟩,⟨Z518,Z1381,(R u63 Z2398 63),Z3704⟩,⟨(R (R Z721 u80 80) u94 94),(R u63 Z1563 63),Z2761,Z3897⟩,⟨(R u18 Z985 18),(R Z1901 u97 97),Z2998,Z3973⟩⟩,⟨⟨⟨Z314,Z4093,Z314,Z314⟩,Z1229,(R u112 (R u108 Z2254 108) 112),Z3489⟩,⟨Z558,Z1414,(R u34 (R u18 Z2561 18) 34),Z3789⟩,⟨(R u16 Z779 16),(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R u127 (R u119 Z2837 119) 127),Z3917⟩,⟨Z1048,(R u98 Z1950 98),Z3093,(R Z3995 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4026,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1129,Z2021,Z3197⟩,⟨⟨Z382,(R Z4123 u43 43),Z382,Z382⟩,Z1286,Z2302,Z3578⟩,⟨Z633,Z1447,Z2656,Z3837⟩,⟨(R u82 Z903 82),Z1781,Z2901,Z3940⟩⟩,⟨⟨⟨Z172,Z4047,Z172,Z172⟩,(R u119 Z1171 119),Z2093,(R u63 Z3240 63)⟩,⟨⟨(R u65 Z443 65),Z4158,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1346,(R u112 Z2359 112),Z3633⟩,⟨Z659,Z1502,(R Z2722 u55 55),Z3876⟩,⟨Z960,(R u98 Z1841 98),(R (R Z2964 u123 123) u125 125),Z3959⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4068 u43 43),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1212,(R u108 (R u98 Z2154 98) 108),Z3328⟩,⟨Z539,(R (R Z1392 u95 95) u123 123),Z2488,Z3737⟩,⟨Z735,(R u63 Z1571 63),Z2768,Z3901⟩,⟨(R u82 Z1007 82),(R u34 Z1910 34),(R Z3016 u114 114),Z3978⟩⟩,⟨⟨⟨Z328,Z4101,Z328,Z328⟩,Z1242,(R u108 Z2258 108),Z3500⟩,⟨(R u16 Z571 16),Z1424,Z2604,Z3799⟩,⟨(R u16 Z785 16),(R u34 (R u1 Z1666 1) 34),(R u127 (R u119 Z2846 119) 127),Z3921⟩,⟨Z1058,Z1976,(R u108 Z3113 108),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4031,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1141,(R u112 Z2046 112),Z3201⟩,⟨⟨Z402,Z4129,Z402,Z402⟩,(R u18 Z1299 18),(R (R Z2323 u111 111) u125 125),Z3591⟩,⟨Z645,Z1464,Z2666,Z3858⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1795 u97 97),Z2933,Z3944⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4051,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1184,Z2103,(R u63 (R Z3247 u55 55) 63)⟩,⟨⟨(R u65 Z450 65),Z4162,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1361,(R u112 Z2367 112),Z3651⟩,⟨Z665,Z1508,(R u119 Z2729 119),Z3881⟩,⟨Z964,Z1880,Z2969,Z3963⟩⟩,⟨⟨⟨Z289,Z4075,Z289,Z289⟩,Z1216,(R u98 Z2161 98),Z3337⟩,⟨Z546,Z1398,Z2513,Z3756⟩,⟨Z761,Z1611,Z2788,Z3906⟩,⟨(R u82 Z1012 82),(R u98 Z1936 98),(R u63 Z3025 63),Z3982⟩⟩,⟨⟨⟨Z333,Z4109,Z333,Z333⟩,Z1260,(R u112 (R u108 Z2266 108) 112),Z3536⟩,⟨(R u108 Z607 108),Z1428,(R Z2619 u55 55),Z3806⟩,⟨(R u16 Z794 16),(R u34 (R Z1729 u2 2) 34),(R u127 (R u119 Z2852 119) 127),Z3925⟩,⟨Z1070,(R Z1984 u55 55),(R u63 Z3126 63),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4017,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1087 18),Z1997,(R u63 Z3137 63)⟩,⟨⟨Z342,(R Z4114 u43 43),Z342,Z342⟩,Z1268,Z2277,Z3543⟩,⟨Z622,Z1437,Z2636,Z3827⟩,⟨(R u82 (R u65 Z859 65) 82),Z1746,Z2878,Z3932⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4036,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1156,(R u112 Z2057 112),(R (R Z3229 u94 94) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4145,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1323 82),Z2329,Z3613⟩,⟨Z651,Z1490,(R Z2697 u114 114),Z3863⟩,⟨Z934,(R u98 Z1826 98),Z2948,(R Z3950 u43 43)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4060,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1191,(R Z2115 u97 97),(R u63 Z3271 63)⟩,⟨⟨(R Z510 u66 66),Z4167,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1369,Z2375,Z3684⟩,⟨(R (R Z718 u80 80) u94 94),(R u63 Z1557 63),Z2753,Z3886⟩,⟨(R u18 Z971 18),Z1893,Z2992,Z3969⟩⟩,⟨⟨⟨Z308,(R Z4081 u43 43),Z308,Z308⟩,Z1225,(R u112 (R u108 Z2250 108) 112),Z3465⟩,⟨Z555,Z1407,(R u34 (R u18 Z2551 18) 34),Z3784⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z1653 u80 80) u94 94) u95 95),(R Z2802 u114 114),Z3914⟩,⟨Z1032,(R u98 Z1944 98),Z3073,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4022,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1114 82),Z2011,Z3177⟩,⟨⟨Z349,(R Z4120 u43 43),Z349,Z349⟩,Z1280,Z2297,Z3574⟩,⟨Z630,Z1442,Z2652,Z3832⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1770 u43 43),(R Z2884 u55 55),Z3937⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u119 Z1162 119),(R Z2086 u43 43),(R u63 Z3236 63)⟩,⟨⟨(R u1 Z424 1),Z4155,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1341,(R u112 Z2356 112),Z3619⟩,⟨Z656,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2709,Z3873⟩,⟨Z948,(R u98 Z1837 98),(R (R Z2961 u123 123) u125 125),Z3956⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4064,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1202,(R u108 (R u98 Z2145 98) 108),Z3319⟩,⟨Z520,(R Z1388 u95 95),(R u63 Z2402 63),Z3706⟩,⟨(R (R Z723 u80 80) u94 94),(R u63 Z1566 63),Z2762,Z3898⟩,⟨(R u82 Z997 82),(R Z1903 u97 97),Z3004,Z3975⟩⟩,⟨⟨⟨Z317,Z4095,Z317,Z317⟩,Z1231,(R u112 (R u108 Z2255 108) 112),Z3495⟩,⟨Z560,Z1415,Z2594,Z3791⟩,⟨(R u16 Z780 16),(R (R (R Z1657 u80 80) u95 95) u128 128),(R u127 (R u119 Z2840 119) 127),Z3918⟩,⟨Z1051,Z1955,(R Z3094 u44 44),(R Z3996 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4028,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1130,(R u112 Z2039 112),Z3198⟩,⟨⟨Z389,Z4125,Z389,Z389⟩,Z1288,Z2309,Z3579⟩,⟨Z634,Z1452,Z2657,Z3839⟩,⟨(R u82 Z906 82),Z1789,(R Z2911 u128 128),Z3941⟩⟩,⟨⟨⟨Z173,Z4048,Z173,Z173⟩,(R u119 Z1174 119),Z2094,(R u63 Z3242 63)⟩,⟨⟨(R u65 Z446 65),Z4159,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1355,Z2361,Z3639⟩,⟨Z660,Z1503,(R Z2724 u55 55),Z3877⟩,⟨Z961,Z1852,Z2965,Z3960⟩⟩,⟨⟨⟨Z275,Z4069,Z275,Z275⟩,Z1213,(R u108 (R u98 Z2157 98) 108),Z3331⟩,⟨Z543,(R (R Z1393 u95 95) u123 123),Z2499,Z3738⟩,⟨Z739,(R u63 Z1572 63),Z2779,Z3902⟩,⟨(R u82 Z1008 82),(R u34 Z1911 34),(R Z3017 u114 114),Z3979⟩⟩,⟨⟨⟨Z330,(R Z4103 u43 43),Z330,Z330⟩,Z1247,(R u108 Z2259 108),Z3505⟩,⟨(R u108 Z595 108),Z1425,Z2608,Z3801⟩,⟨(R u16 Z788 16),(R u34 (R u1 Z1668 1) 34),(R u127 (R u119 Z2847 119) 127),Z3922⟩,⟨Z1063,(R Z1979 u55 55),(R u108 Z3117 108),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4032,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1151 u55 55),(R u112 Z2051 112),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z403 u80 80),Z4130,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u18 Z1303 18),(R Z2324 u111 111),Z3593⟩,⟨Z646,Z1469,Z2671,Z3859⟩,⟨Z917,(R Z1796 u97 97),Z2934,Z3945⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4053,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1186,Z2106,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z452 65),Z4163,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1363,(R u112 Z2368 112),Z3670⟩,⟨Z666,Z1509,(R u119 Z2730 119),Z3882⟩,⟨Z965,Z1882,Z2975,Z3964⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4076,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1217,(R u108 Z2198 108),Z3339⟩,⟨Z548,Z1400,Z2525,Z3763⟩,⟨(R (R Z771 u80 80) u95 95),(R u16 Z1620 16),Z2789,(R Z3907 u43 43)⟩,⟨Z1021,(R u98 Z1937 98),(R u63 Z3029 63),Z3983⟩⟩,⟨⟨⟨Z334,Z4110,Z334,Z334⟩,Z1262,(R u112 (R u108 Z2267 108) 112),Z3538⟩,⟨(R u108 Z611 108),Z1429,(R Z2620 u55 55),Z3808⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1735 98),(R u119 Z2855 119),Z3926⟩,⟨Z1072,(R u119 Z1987 119),(R u63 Z3127 63),Z4011⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
