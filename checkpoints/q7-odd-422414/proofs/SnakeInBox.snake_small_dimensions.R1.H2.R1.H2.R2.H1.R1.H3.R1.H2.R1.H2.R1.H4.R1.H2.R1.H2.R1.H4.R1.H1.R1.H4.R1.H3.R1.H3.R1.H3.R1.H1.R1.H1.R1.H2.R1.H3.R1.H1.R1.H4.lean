import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2521488 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 10469851164) (lf 548871) (lf 548871)) (lf 100616656707719) (lf 14564270217) (lf 1135039063399366828)) (node (node (lf 10671497359) (lf 12214681654) (lf 10671497359) (lf 10671497359)) (lf 62126769446959) (lf 120410819158163) (lf 2072701)) (node (node (lf 118207768879251) (lf 138554572243056) (lf 118207768879251) (lf 118207768879251)) (lf 66524279136297) (lf 136903762043033) (lf 3162419)) (node (lf 12684861589) (lf 106115557187757) (lf 139103053652125) (lf 3359091))) (node (node (node (lf 2617434119) (lf 10604068894) (lf 2617434119) (lf 2617434119)) (lf 12416524455) (lf 7315628109) (lf 16175169768)) (node (node (lf 1204243) (lf 117660629778496) (lf 1204243) (lf 1204243)) (lf 102816485367955) (lf 14564368595) (lf 1139548160517701820)) (node (lf 7896026205551489900690) (lf 136901614297257) (lf 1558296054712647754) (lf 3440961)) (node (lf 10671562897) (lf 9298023808194401632412) (lf 1859683) (lf 3391869))) (node (node (node (lf 900812294115631238) (lf 14631067738) (lf 900812294115631238) (lf 900812294115631238)) (lf 1417261) (lf 114362766901390) (lf 112434676557187076642734132)) (node (node (lf 14161240211) (lf 119861129461846) (lf 14161240211) (lf 14161240211)) (lf 12148170901) (lf 1540279456911376406) (lf 3383707)) (node (lf 32437673631771) (lf 32439015923739) (lf 1126020317460381850) (lf 3244369)) (node (lf 864778000343957648) (lf 11953940565911115726914) (lf 135255501324454) (lf 123154966773776))) (node (node (node (lf 11476885643) (lf 119858445107246) (lf 11476885643) (lf 11476885643)) (lf 26941189316623) (lf 16175079633) (lf 1693419988130267224)) (node (node (lf 954862087519273109) (lf 15033253984) (lf 954862087519273109) (lf 954862087519273109)) (lf 101717107957927) (lf 53332287348761) (lf 3440927)) (node (lf 120407060603019) (lf 1126003273486385306) (lf 105181121531399715324264476) (lf 3375457)) (node (lf 1384611) (lf 14430036103) (lf 7315742763) (lf 15369175064)))) (node (node (node (node (lf 1335431) (lf 10603487262) (lf 1335431) (lf 1335431)) (lf 11745419399) (lf 58829979623499) (lf 925743)) (node (node (lf 11745222795) (lf 105565599039546) (lf 11745222795) (lf 11745222795)) (lf 35737416572945) (lf 117661972979858) (lf 1711436585662906428)) (node (lf 100615582834823) (lf 35737953443865) (lf 136904298930377) (lf 3424567)) (node (lf 157232243359766) (lf 139100906021045) (lf 9298154428528259072156) (lf 3539315))) (node (node (node (lf 13355786375) (lf 11677319203) (lf 13355786375) (lf 13355786375)) (lf 15637749897) (lf 14832738507) (lf 203417436569682)) (node (node (lf 5570207763) (lf 15369502784) (lf 5570207763) (lf 5570207763)) (lf 837768498751226002) (lf 14832836821) (lf 3162371)) (node (lf 1253401) (lf 136901614280857) (lf 121510733439179) (lf 3178821)) (node (lf 15100797073) (lf 1441187618913452080) (lf 860261) (lf 3539325))) (node (node (node (lf 2885787659) (lf 1335402) (lf 2885787659) (lf 2885787659)) (lf 7315234859) (lf 1712209) (lf 1135043461982748884)) (node (node (lf 10182981059645284720658) (lf 14362165334) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 16443187381) (lf 118211661586583) (lf 3277077)) (node (lf 32437673615379) (lf 1414162721943142426) (lf 68725987057755) (lf 3408215)) (node (lf 1008911880251703440) (lf 1745101) (lf 1908841) (lf 138548129792016))) (node (node (node (lf 95117487743115) (lf 11677810734) (lf 95117487743115) (lf 95117487743115)) (lf 3154468879) (lf 123709085556881) (lf 136905641238745)) (node (node (lf 47830836387863) (lf 868453) (lf 47830836387863) (lf 47830836387863)) (lf 100617327796375) (lf 66526963769429) (lf 3195173)) (node (lf 102815008776331) (lf 35738222026805) (lf 123709890977949) (lf 3514795)) (node (lf 1482921) (lf 7047028807) (lf 7181262891) (lf 138548666662936)))) (node (node (node (node (lf 89070240874630) (lf 102265185058846) (lf 89070240874630) (lf 89070240874630)) (lf 3288670247) (lf 13758980235) (lf 7584194665)) (node (node (lf 11745353871) (lf 123157785346106) (lf 11745353871) (lf 11745353871)) (lf 1466419) (lf 5973385299) (lf 139105067180221)) (node (lf 118208171532435) (lf 94300641436780481642561560) (lf 9150593986187843240136) (lf 3359035)) (node (lf 10671579279) (lf 106115557138589) (lf 1585320401323098192) (lf 3408249))) (node (node (node (lf 11208417415) (lf 12482723875) (lf 11208417415) (lf 11208417415)) (lf 58827831894059) (lf 15906513101) (lf 2007157)) (node (node (lf 5570453523) (lf 138551351017536) (lf 5570453523) (lf 5570453523)) (lf 3557187605) (lf 14832803989) (lf 3260675)) (node (lf 10330573028832560988180) (lf 136901614182553) (lf 138003407855819) (lf 3293509)) (node (lf 15100780697) (lf 12953559225) (lf 1941733) (lf 86871082516496))) (node (node (node (lf 2885902347) (lf 16644333688) (lf 2885902347) (lf 2885902347)) (lf 7315234829) (lf 62128917192721) (lf 2040055)) (node (node (lf 99516339626131) (lf 123159932829786) (lf 99516339626131) (lf 99516339626131)) (lf 9002857885867424759956) (lf 1108004270019068054) (lf 3522841)) (node (lf 50031738707987) (lf 138001394393259) (lf 51133398229021) (lf 3293529)) (node (lf 417827) (lf 1630279) (lf 16175145129) (lf 95667712540696))) (node (node (node (lf 17043571204103) (lf 102266795671606) (lf 17043571204103) (lf 17043571204103)) (lf 11745444006) (lf 1728595) (lf 1121531563521933496)) (node (node (lf 47830836371475) (lf 16643981413) (lf 47830836371475) (lf 47830836371475)) (lf 1107986675685179542) (lf 123709622509781) (lf 3326245)) (node (lf 120409073868939) (lf 68723570860085) (lf 121510733389981) (lf 3309923)) (node (lf 1876149) (lf 7047028745) (lf 68726792478797) (lf 100066027552796)))) (node (node (node (node (lf 4764803079) (lf 119857371365406) (lf 4764803079) (lf 4764803079)) (lf 3288670217) (lf 6241755211) (lf 7584161841)) (node (node (lf 44533509398537) (lf 131953878499386) (lf 44533509398537) (lf 44533509398537)) (lf 3691405331) (lf 5973385237) (lf 139104127525053)) (node (lf 118209782210711) (lf 106115288719529) (lf 9150593986187843141784) (lf 3522875)) (node (lf 10671595673) (lf 139101174472861) (lf 15101305049) (lf 3539321))) (node (node (node (lf 22541666230281) (lf 1335363) (lf 22541666230281) (lf 22541666230281)) (lf 102816082649227) (lf 14027415695) (lf 8389566549)) (node (node (lf 10403111059) (lf 868419) (lf 10403111059) (lf 10403111059)) (lf 4094074901) (lf 48934106587159) (lf 3416479)) (node (lf 12416393353) (lf 9150418326558640242840) (lf 990912328639266970) (lf 3342663)) (node (lf 12953264273) (lf 680003) (lf 16577798311) (lf 102264245534736))) (node (node (node (lf 13624254603) (lf 102266258800686) (lf 13624254603) (lf 13624254603)) (lf 15906218125) (lf 14027432081) (lf 2023607)) (node (node (lf 117108525703317) (lf 136354072559706) (lf 117108525703317) (lf 117108525703317)) (lf 1396146674501828646) (lf 53332287348821) (lf 3490077)) (node (lf 120407194837147) (lf 138001260044443) (lf 68725987057741) (lf 3490139)) (node (lf 1466531) (lf 14430052551) (lf 136905372803241) (lf 10201096216))) (node (node (node (lf 9961448974183116652550) (lf 119858981978166) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 96218677297294) (lf 5839151123) (lf 16980599003)) (node (node (lf 47832447049751) (lf 16107044970) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136309) (lf 136904298930391) (lf 3309867)) (node (lf 51131384569877) (lf 68723839311925) (lf 139103322218701) (lf 3309929)) (node (lf 30239724199943) (lf 13490512009) (lf 139104396091565) (lf 117658213859356))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131951865233436) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12282306727) (lf 15638012041) (lf 1080994217999302828)) (node (node (lf 11745239183) (lf 131953610063926) (lf 11745239183) (lf 11745239183)) (lf 62125695688721) (lf 120410953375891) (lf 68727329235005)) (node (node (lf 87421443301511) (lf 138555109113976) (lf 87421443301511) (lf 87421443301511)) (lf 66524279136281) (lf 136904298930389) (lf 3277107)) (node (lf 14832607389) (lf 106115557187741) (lf 8265136760400524181660) (lf 3391859))) (node (node (node (lf 4764917767) (lf 131951999451166) (lf 4764917767) (lf 4764917767)) (lf 15637749927) (lf 7315496973) (lf 16175169744)) (node (node (lf 1543675923) (lf 119859653066816) (lf 1543675923) (lf 1543675923)) (lf 102816619585683) (lf 14832804051) (lf 1139544861982818492)) (node (lf 7896026202252887867526) (lf 136901614297241) (lf 1558296054712647706) (lf 3506497)) (node (lf 12953313433) (lf 9298023808193998979228) (lf 13060772240729089523746) (lf 3416479))) (node (node (node (lf 900812294652502150) (lf 15033172003) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288703019) (lf 13960298638) (lf 139104933028053)) (node (node (lf 14161436819) (lf 123159664394326) (lf 14161436819) (lf 14161436819)) (lf 16443154611) (lf 1540278906820018198) (lf 3211529)) (node (lf 50029859676187) (lf 1414163272303001642) (lf 1810525) (lf 3162451)) (node (lf 1008893188419813520) (lf 1679561) (lf 127558517047462) (lf 9664544784))) (node (node (node (lf 13624369291) (lf 123156980039726) (lf 13624369291) (lf 13624369291)) (lf 3288719399) (lf 15101206673) (lf 1693419988130267192)) (node (node (lf 1237015) (lf 131956428636256) (lf 1237015) (lf 1237015)) (lf 101717107957911) (lf 66526426882121) (lf 3490079)) (node (lf 120409073885339) (lf 9224218816401005428890) (lf 123709890978005) (lf 3408225)) (node (lf 1417379) (lf 1646665) (lf 59930565173323) (lf 10201415704)))) (node (node (node (node (lf 1204363) (lf 10940039198) (lf 1204363) (lf 1204363)) (lf 12282290311) (lf 58829979607051) (lf 876591)) (node (node (lf 96217938911367) (lf 12482797626) (lf 96217938911367) (lf 96217938911367)) (lf 62126769446953) (lf 119860996235410) (lf 1711436585126035516)) (node (lf 118207768879239) (lf 66524816023593) (lf 123709622395033) (lf 3506487)) (node (lf 157232243359758) (lf 103916399599773) (lf 9298167940976408625308) (lf 3342709))) (node (node (node (lf 10134610055) (lf 11678277678) (lf 10134610055) (lf 10134610055)) (lf 1400875) (lf 15906480331) (lf 203417436569650)) (node (node (lf 1812127763) (lf 12885770304) (lf 1812127763) (lf 1812127763)) (lf 837769598262853778) (lf 16443449557) (lf 3187075)) (node (lf 48932092846103) (lf 106115288604825) (lf 138003542139091) (lf 3195205)) (node (lf 15101075615) (lf 175926223011896) (lf 958565) (lf 3383707))) (node (node (node (lf 1812062219) (lf 16107044899) (lf 1812062219) (lf 1812062219)) (lf 4094042157) (lf 53331750395921) (lf 1135043461982748852)) (node (node (lf 10182981059645553156114) (lf 131955757547606) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12685058197) (lf 135804116164759) (lf 3375385)) (node (lf 32437673615371) (lf 103916399648939) (lf 53332555816989) (lf 3424599)) (node (lf 1008911880117485712) (lf 1876173) (lf 13282160193960214593576) (lf 85772107743256))) (node (node (node (lf 918828891648401546) (lf 131953073193006) (lf 918828891648401546) (lf 918828891648401546)) (lf 3154436111) (lf 132506252353737) (lf 136905641238713)) (node (node (lf 47830433718279) (lf 1876074) (lf 47830433718279) (lf 47830433718279)) (lf 828762948696850582) (lf 66526963769417) (lf 3227941)) (node (lf 120407194820747) (lf 35738222026797) (lf 139103053766869) (lf 3539297)) (node (lf 1876137) (lf 5973352521) (lf 58830516477995) (lf 86871887822876)))) (node (node (node (node (lf 1105927) (lf 105563719991326) (lf 1105927) (lf 1105927)) (lf 3825541159) (lf 14698504331) (lf 7584194641)) (node (node (lf 6420178585566483398790) (lf 12483076154) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 32439284441139) (lf 6241820755) (lf 139104664527069)) (node (lf 118209782145171) (lf 106115288719541) (lf 8265118743802991411352) (lf 3391803)) (node (lf 10671546511) (lf 139101174472885) (lf 193520556802136) (lf 3424633))) (node (node (node (lf 13355901063) (lf 12483584058) (lf 13355901063) (lf 13355901063)) (lf 90068884478223274941366282) (lf 15906611405) (lf 8389599349)) (node (node (lf 10403094675) (lf 14362001475) (lf 10403094675) (lf 10403094675)) (lf 7852171315) (lf 16443416725) (lf 3293443)) (node (lf 10330573028832560988168) (lf 7084382990303170461848) (lf 120410684874907) (lf 3342661)) (node (lf 12953297041) (lf 12953551032) (lf 2007269) (lf 10939924496))) (node (node (node (lf 5033385995) (lf 16912449571) (lf 5033385995) (lf 5033385995)) (lf 12684992683) (lf 12396716465226405969936) (lf 16712130775)) (node (node (lf 117108525670547) (lf 14630559834) (lf 117108525670547) (lf 117108525670547)) (lf 1499191) (lf 1108004270018969750) (lf 3244315)) (node (lf 85232590957988797898440714) (lf 138001394393243) (lf 68725718605853) (lf 3359067)) (node (lf 811043) (lf 1468213065706651654) (lf 16712016073) (lf 100065759117336))) (node (node (node (lf 25840603766799) (lf 105565330604086) (lf 25840603766799) (lf 25840603766799)) (lf 96218677297294) (lf 5839167571) (lf 1121531563521802424)) (node (node (lf 47832446984211) (lf 16644874360) (lf 47832446984211) (lf 47832446984211)) (lf 1107986125593821334) (lf 136903762043093) (lf 3162407)) (node (lf 8043492070650799079562) (lf 33539064438813) (lf 139103053766813) (lf 3342691)) (node (lf 1026919682631073954) (lf 14027399367) (lf 68726792478765) (lf 102265050841116)))) (node (node (node (node (lf 1543626759) (lf 123155906297886) (lf 1543626759) (lf 1543626759)) (lf 7046832169) (lf 6241787981) (lf 7583965233)) (node (node (lf 9731956873) (lf 136351925076026) (lf 9731956873) (lf 9731956873)) (lf 92484965266054652776169490) (lf 7852499029) (lf 1139548161054703836)) (node (lf 118209782145159) (lf 106115288719513) (lf 9150593986187708924056) (lf 3350935)) (node (lf 10671595665) (lf 139100905971869) (lf 15101305041) (lf 3187075))) (node (node (node (lf 40133852274697) (lf 14362001443) (lf 40133852274697) (lf 40133852274697)) (lf 837765199746654370) (lf 14027382927) (lf 8389566517)) (node (node (lf 12013723795) (lf 16107044931) (lf 12013723795) (lf 12013723795)) (lf 7852236853) (lf 1540279456911474758) (lf 3449251)) (node (lf 14564139161) (lf 9150449853405433495704) (lf 1126020867820241050) (lf 3342667)) (node (lf 15100747921) (lf 811075) (lf 15637995687) (lf 105562780467216))) (node (node (node (lf 10403045515) (lf 105564793733166) (lf 10403045515) (lf 10403045515)) (lf 1433647) (lf 15101206729) (lf 16577650871)) (node (node (lf 117110136316053) (lf 138553095848026) (lf 117110136316053) (lf 117110136316053)) (lf 1396146674501828630) (lf 48934106603545) (lf 3522845)) (node (lf 102814874558611) (lf 846779546229620890) (lf 53332555702301) (lf 3539291)) (node (lf 1859747) (lf 1761479) (lf 9150666052578913616040) (lf 117657945423896))) (node (node (node (lf 96216999387275) (lf 123157516910646) (lf 96216999387275) (lf 96216999387275)) (lf 35737416622125) (lf 102157552558725185994768402) (lf 16980598971)) (node (node (lf 47832446984199) (lf 16643981418) (lf 47832446984199) (lf 47832446984199)) (lf 35737953558569) (lf 123709622509721) (lf 3326251)) (node (lf 10478164998020038606868) (lf 68723839311917) (lf 123709890863261) (lf 3162479)) (node (lf 10846892702916925472774) (lf 14564335817) (lf 132507057627309) (lf 119857237147676))))) (node (node (node (node (node (lf 1138823) (lf 136349911810076) (lf 1138823) (lf 1138823)) (lf 100617059360903) (lf 8560262142083443769480) (lf 1135037413527748780)) (node (node (lf 96217938911371) (lf 136351656640566) (lf 96217938911371) (lf 96217938911371)) (lf 35737416605713) (lf 119861130461395) (lf 1711436585663037532)) (node (lf 100615985504407) (lf 35737953542169) (lf 123709622493337) (lf 3359031)) (node (lf 8117414155484147122316) (lf 139101174472891) (lf 9298167940976811344028) (lf 3424627))) (node (node (node (lf 4765048839) (lf 136350046027806) (lf 4765048839) (lf 4765048839)) (lf 12416524425) (lf 100344827939109294114947084) (lf 16175136976)) (node (node (lf 1812111379) (lf 123158187999296) (lf 1812111379) (lf 1812111379)) (lf 837769598330101922) (lf 16443416787) (lf 2056439)) (node (lf 7896026205551489900678) (lf 106115288703129) (lf 1558296054712582170) (lf 3522881)) (node (lf 15100797081) (lf 1581121) (lf 15302680738) (lf 3441021))) (node (node (node (lf 1138699) (lf 15033720928) (lf 1138699) (lf 1138699)) (lf 4094009387) (lf 13960265870) (lf 139104933028021)) (node (node (lf 7748434236364146507923) (lf 14362124374) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685090997) (lf 119311441748119) (lf 3244303)) (node (lf 32437539397643) (lf 1414163272303001626) (lf 53332555817045) (lf 3342675)) (node (lf 1008911880251736216) (lf 1745097) (lf 135255501095078) (lf 131951059927056))) (node (node (node (lf 13624500363) (lf 11677769774) (lf 13624500363) (lf 13624500363)) (lf 3288719375) (lf 16174948497) (lf 1693419988130136120)) (node (node (lf 17044108140563) (lf 136354475212896) (lf 17044108140563) (lf 17044108140563)) (lf 101717107859607) (lf 48934106505241) (lf 3522847)) (node (lf 102815008776339) (lf 1126002723126591642) (lf 123709890977997) (lf 3440993)) (node (lf 1482915) (lf 5436416071) (lf 7181459531) (lf 131951596797976)))) (node (node (node (node (lf 1335435) (lf 95668115193886) (lf 1335435) (lf 1335435)) (lf 6715398561535624495238) (lf 12175328511995280900106) (lf 201218144944174)) (node (node (lf 10671480967) (lf 117660227125306) (lf 10671480967) (lf 10671480967)) (lf 62126769446929) (lf 119861130453138) (lf 139105067245805)) (node (lf 118209782161559) (lf 66524816023577) (lf 136904298930329) (lf 3522871)) (node (lf 157232243326990) (lf 139100906021037) (lf 1843297) (lf 3252619))) (node (node (node (lf 11208351879) (lf 12214255651) (lf 11208351879) (lf 11208351879)) (lf 32438747504683) (lf 13758980237) (lf 203417436438578)) (node (node (lf 3422773267) (lf 131954281152576) (lf 3422773267) (lf 3422773267)) (lf 1482805) (lf 14564368533) (lf 3195139)) (node (lf 48932092846101) (lf 136902151184553) (lf 138003542139083) (lf 3227973)) (node (lf 10537345169) (lf 175926223011888) (lf 1876195) (lf 83572547584016))) (node (node (node (lf 2885804043) (lf 16107462768) (lf 2885804043) (lf 2885804043)) (lf 3288702989) (lf 62128917192777) (lf 1117027413064843444)) (node (node (lf 86321931657363) (lf 136353804124246) (lf 86321931657363) (lf 86321931657363)) (lf 16443220149) (lf 1108004270019068102) (lf 3424537)) (node (lf 50029859659787) (lf 138001394393267) (lf 51133398294557) (lf 3490135)) (node (lf 319523) (lf 1876181) (lf 16712081641) (lf 86871619387416))) (node (node (node (lf 1171471) (lf 136351119769646) (lf 1171471) (lf 1171471)) (lf 11142049619144025096206) (lf 123709085524113) (lf 136904835801273)) (node (node (lf 47832447000599) (lf 16107044965) (lf 47832447000599) (lf 47832447000599)) (lf 1107986675685277862) (lf 66526963769369) (lf 3260709)) (node (lf 120409073901723) (lf 35738222026781) (lf 121510733455517) (lf 3162467)) (node (lf 1482925) (lf 7047094345) (lf 1941613) (lf 10940022812)))) (node (node (node (node (lf 1006706695) (lf 10603749406) (lf 1006706695) (lf 1006706695)) (lf 7046766631) (lf 119860459298954) (lf 7584194609)) (node (node (lf 1187857) (lf 15369453626) (lf 1187857) (lf 1187857)) (lf 32439284424723) (lf 7852433491) (lf 139104664527037)) (node (lf 100615985488007) (lf 101717107974297) (lf 9150593986187843240088) (lf 3440955)) (node (lf 87421577519247) (lf 106115557073053) (lf 193520556802128) (lf 3449251))) (node (node (node (lf 13356032135) (lf 12885426211) (lf 13356032135) (lf 13356032135)) (lf 102816082665643) (lf 15906480269) (lf 8121131093)) (node (node (lf 12013707411) (lf 14630469699) (lf 12013707411) (lf 12013707411)) (lf 3825639445) (lf 9003002018649834406036) (lf 3326211)) (node (lf 12416393367) (lf 9150449853405433594024) (lf 138003407790235) (lf 3162439)) (node (lf 15100780689) (lf 581699) (lf 15638225063) (lf 95667175669776))) (node (node (node (lf 5033517067) (lf 16912769148) (lf 5033517067) (lf 5033517067)) (lf 15906218155) (lf 15101206733) (lf 16712130743)) (node (node (lf 117110136283283) (lf 14630600794) (lf 117110136283283) (lf 117110136283283)) (lf 31339772796951) (lf 1108003719927611542) (lf 3375389)) (node (lf 87421711769747) (lf 102816351084699) (lf 68725987057749) (lf 3391835)) (node (lf 1368227) (lf 14430052551) (lf 16712016041) (lf 102264782405656))) (node (node (node (lf 25840603750411) (lf 12214362166) (lf 25840603750411) (lf 25840603750411)) (lf 11745443982) (lf 6107603027) (lf 1121531562716496056)) (node (node (lf 30238650327047) (lf 16912449637) (lf 30238650327047) (lf 30238650327047)) (lf 1515577) (lf 119311441764505) (lf 3309863)) (node (lf 1286173) (lf 68723570860077) (lf 139103322218709) (lf 3178857)) (node (lf 1368103) (lf 14564270279) (lf 68726792233005) (lf 105563585773596)))) (node (node (node (node (lf 2617368583) (lf 10604027934) (lf 2617368583) (lf 2617368583)) (lf 7046897705) (lf 7315529805) (lf 132507057856721)) (node (node (lf 14026940553) (lf 138550948364346) (lf 14026940553) (lf 14026940553)) (lf 102816619602099) (lf 6241820693) (lf 1139548161054703804)) (node (lf 6715326495144419672198) (lf 136902151184567) (lf 1794139) (lf 3375425)) (node (lf 12953313437) (lf 139100905906333) (lf 15101272273) (lf 3219847))) (node (node (node (lf 9740205152083120300038) (lf 14362632278) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 783720904639398026) (lf 13624729743) (lf 68727597867093)) (node (node (lf 14161207443) (lf 16643981379) (lf 14161207443) (lf 14161207443)) (lf 12416622771) (lf 12617969311018801217558) (lf 3514795)) (node (lf 7969822186296669536392) (lf 9150449853405299277976) (lf 1126020867820175514) (lf 3375437)) (node (lf 15101075609) (lf 598083) (lf 16577519783) (lf 117657408552976))) (node (node (node (lf 11476787339) (lf 11677491246) (lf 11476787339) (lf 11476787339)) (lf 26941189349415) (lf 16174948553) (lf 2039929)) (node (node (lf 117110136348821) (lf 15033213024) (lf 117110136348821) (lf 117110136348821)) (lf 1396146674501730326) (lf 53332287348809) (lf 3359007)) (node (lf 120407060603027) (lf 1126003273486450858) (lf 68725987057693) (lf 3244381)) (node (lf 368681) (lf 14430036103) (lf 7315742819) (lf 119856968712216))) (node (node (node (lf 9731956875) (lf 12214640694) (lf 9731956875) (lf 9731956875)) (lf 35737416622121) (lf 120410953392339) (lf 16846119099)) (node (node (lf 87421443301523) (lf 16912449642) (lf 87421443301523) (lf 87421443301523)) (lf 35737953558553) (lf 136903762043081) (lf 3359023)) (node (lf 10478164998020038606860) (lf 68723839311901) (lf 139103322218653) (lf 3285391)) (node (lf 100617059377319) (lf 15638077641) (lf 139104127393965) (lf 123155772080156))))) (node (node (node (node (node (lf 1204359) (lf 138548935098396) (lf 1204359) (lf 1204359)) (lf 12282355879) (lf 1663051) (lf 925803)) (node (node (lf 10671480971) (lf 138550679928886) (lf 10671480971) (lf 10671480971)) (lf 62126769446957) (lf 981902380739747986) (lf 1711436585663037500)) (node (lf 118208171548823) (lf 66524816023605) (lf 136903762026649) (lf 3408183)) (node (lf 1302559) (lf 103916399665309) (lf 9298167940976811278492) (lf 3506547))) (node (node (node (lf 9597689991) (lf 138549069316126) (lf 9597689991) (lf 9597689991)) (lf 15637881001) (lf 14027432139) (lf 7852417075)) (node (node (lf 3422724115) (lf 12885729344) (lf 3422724115) (lf 3422724115)) (lf 819754100241744018) (lf 14295916693) (lf 2048246)) (node (lf 7896026205551422750854) (lf 136902151184565) (lf 1558295504352788506) (lf 3547567)) (node (lf 12953313425) (lf 35738222010417) (lf 827491) (lf 3506557))) (node (node (node (lf 1006739467) (lf 868387) (lf 1006739467) (lf 1006739467)) (lf 3020251149) (lf 13557612686) (lf 139104664330421)) (node (node (lf 1220629) (lf 15369683030) (lf 1220629) (lf 1220629)) (lf 12416622741) (lf 119311441649815) (lf 3178773)) (node (lf 50031738724379) (lf 1414163272302936090) (lf 53332555817037) (lf 3359063)) (node (lf 1008911880251736208) (lf 1876169) (lf 135255098441894) (lf 136349106503696))) (node (node (node (lf 42333143965709) (lf 15369355310) (lf 42333143965709) (lf 42333143965709)) (lf 3154468903) (lf 132506252353741) (lf 1693419987324829752)) (node (node (lf 30238650343447) (lf 138553498501216) (lf 30238650343447) (lf 30238650343447)) (lf 135802102669463) (lf 66526426882073) (lf 3178789)) (node (lf 120407194820755) (lf 1548349) (lf 139103322218715) (lf 3490145)) (node (lf 1417385) (lf 5973286983) (lf 7181459499) (lf 136349643374616)))) (node (node (node (node (lf 1335443) (lf 100066161770526) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 14698520779) (lf 1974385)) (node (node (lf 11745222791) (lf 119859250413626) (lf 11745222791) (lf 11745222791)) (lf 91882494582086001678942224) (lf 1744981) (lf 139105067180253)) (node (lf 100615985488019) (lf 66524279021593) (lf 136903761928345) (lf 3211577)) (node (lf 1288046537603203086) (lf 139100906021021) (lf 53332555800657) (lf 3375481))) (node (node (node (lf 13355835527) (lf 12215148598) (lf 13355835527) (lf 13355835527)) (lf 32438747488267) (lf 14832771277) (lf 203416228479026)) (node (node (lf 5570256915) (lf 136352327729216) (lf 5570256915) (lf 5570256915)) (lf 4094074931) (lf 16443482325) (lf 3227907)) (node (lf 10330573011789929414664) (lf 136902151184537) (lf 121510733373595) (lf 3260741)) (node (lf 12953297049) (lf 175926222979120) (lf 1908965) (lf 85771570872336))) (node (node (node (lf 5033287691) (lf 16643981347) (lf 5033287691) (lf 5033287691)) (lf 7315365933) (lf 53331750363153) (lf 1135041811574325428)) (node (node (lf 99516071190675) (lf 138552827412566) (lf 99516071190675) (lf 99516071190675)) (lf 16443154581) (lf 972895731106496662) (lf 3490073)) (node (lf 50031738740763) (lf 103916399583387) (lf 68725718605901) (lf 3539287)) (node (lf 352291) (lf 125358554317000) (lf 16175145161) (lf 10939990040))) (node (node (node (lf 17043571204107) (lf 138550143057966) (lf 17043571204107) (lf 17043571204107)) (lf 96218744414351) (lf 8855446076609772716176) (lf 1121531563521933528)) (node (node (lf 30238650327059) (lf 16108003440) (lf 30238650327059) (lf 30238650327059)) (lf 1107986675685277846) (lf 103972048106303450790821912) (lf 3309861)) (node (lf 120409073868947) (lf 68723839311931) (lf 139103053766861) (lf 3260771)) (node (lf 1876141) (lf 5436416009) (lf 68727060930667) (lf 95667980976156)))) (node (node (node (node (lf 2617319431) (lf 117658348077086) (lf 2617319431) (lf 2617319431)) (lf 3825606697) (lf 5436448843) (lf 7584161873)) (node (node (lf 26939175854093) (lf 12483117114) (lf 26939175854093) (lf 26939175854093)) (lf 3959873587) (lf 5704933397) (lf 139104664395965)) (node (lf 118208171532423) (lf 136901614297269) (lf 9150562459341049888920) (lf 3506491)) (node (lf 87421510402190) (lf 139101174472877) (lf 193520556769360) (lf 3506553))) (node (node (node (lf 13745036271623) (lf 12886237248) (lf 13745036271623) (lf 13745036271623)) (lf 96218878664843) (lf 14027415751) (lf 8121131061)) (node (node (lf 14161191059) (lf 15033172035) (lf 14161191059) (lf 14161191059)) (lf 7852204085) (lf 1761367) (lf 3350935)) (node (lf 14563877015) (lf 9150449853405433594008) (lf 1126020867820241098) (lf 3211591)) (node (lf 15101075613) (lf 614467) (lf 16577798343) (lf 100065222246416))) (node (node (node (lf 11476770955) (lf 100067235512366) (lf 11476770955) (lf 11476770955)) (lf 15906349229) (lf 16174948557) (lf 2023639)) (node (node (lf 99516339658901) (lf 131956025983066) (lf 99516339658901) (lf 99516339658901)) (lf 11437233557518980268054) (lf 1777753) (lf 3391773)) (node (lf 87421711769739) (lf 138001260109995) (lf 53332555767837) (lf 3440987)) (node (lf 1400995) (lf 1646791) (lf 136905372803273) (lf 105563317338136))) (node (node (node (lf 25840603750407) (lf 117659958689846) (lf 25840603750407) (lf 25840603750407)) (lf 11745411214) (lf 6107619411) (lf 1121530463204868280)) (node (node (lf 47830836371463) (lf 16913309820) (lf 47830836371463) (lf 47830836371463)) (lf 35737953558581) (lf 123709622509769) (lf 3244331)) (node (lf 51129237069845) (lf 68723570860061) (lf 123709890928797) (lf 3211625)) (node (lf 30239724216359) (lf 15638012103) (lf 139104396091597) (lf 10469531676)))) (node (node (node (node (lf 4764852231) (lf 15369224222) (lf 4764852231) (lf 4764852231)) (lf 7046766601) (lf 5436448781) (lf 132506990739664)) (node (node (lf 936828446616682632) (lf 12885450816) (lf 936828446616682632) (lf 936828446616682632)) (lf 100617462112403) (lf 7852433429) (lf 1139548161054572732)) (node (lf 7895918115861830975622) (lf 101717107875993) (lf 51133398212635) (lf 3408193)) (node (lf 15100797085) (lf 9298023808194401697948) (lf 123709823844560) (lf 3375485))) (node (node (node (lf 756688309946753158) (lf 14630469667) (lf 756688309946753158) (lf 756688309946753158)) (lf 837764100167843978) (lf 13960298694) (lf 68727597867061)) (node (node (lf 12013756563) (lf 16912449603) (lf 12013756563) (lf 12013756563)) (lf 12685058227) (lf 1540279456911474710) (lf 3547567)) (node (lf 1269787) (lf 1531963) (lf 9224362949183415074970) (lf 3211601)) (node (lf 15101075601) (lf 630857) (lf 135255501324486) (lf 119856431841296))) (node (node (node (lf 13624270987) (lf 117659421818926) (lf 13624270987) (lf 13624270987)) (lf 3288719403) (lf 14027399313) (lf 66528305946681)) (node (node (lf 954862087519248530) (lf 15369764960) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146124410372118) (lf 66526963769431) (lf 3408159)) (node (lf 102814874558603) (lf 1126003273486450842) (lf 105181121517887267174711324) (lf 3318163)) (node (lf 10773348927599370633250) (lf 1630343) (lf 7315742795) (lf 123155503644696))) (node (node (node (lf 96216999387271) (lf 15369420854) (lf 96216999387271) (lf 96216999387271)) (lf 35737416622097) (lf 118211795902611) (lf 138555311210682)) (node (node (lf 100615582834835) (lf 136355548954736) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023607) (lf 119311441666201) (lf 3211569)) (node (lf 14832345243) (lf 106115557187765) (lf 139103053717661) (lf 3309935)) (node (lf 11745435815) (lf 15638143177) (lf 1135039063399366860) (lf 15369207836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0e141828d10b5 0xa0c3da82810f75 0x24161fd83ce8507 0x241e22383f30885) (w 0x1c74484c7ab0db9 0x1c72486c1891217 0x242c1d6490f8f56 0x238c27687e49223)) (q (w 0x53c0c4491391fe 0x20c22c8442922b 0x1c9635f8724922f 0x1b8c1d786bd0e45) (w 0x246e3ca87929233 0x247e331891d8e42 0xf3a490c14f1121 0x1eac37e44ff89fe))) (q (q (w 0x248e3ca87648dfb 0x249e2cb89258f26 0x24243b049298cca 0x24b63d5878e9257) (w 0x1d84388c7ab0e21 0x24b64968704925f 0x176a498c2f505dd 0xac22249338446)) (q (w 0x24de2138904926b 0x117c1e74939888a 0x10441e7445988b2 0x117e35f86e48823) (w 0x1b9646b854b1005 0x200a49dc0f91229 0xf44222493d86da 0x25062288596927f)))) (q (q (q (w 0x111a4a1c14f0315 0xf6c46049399272 0x251e2318444928b 0x65a380c79b0e01) (w 0xbfc16c49498232 0x189421886209297 0xfcc1fd84d2929b 0x2546073818c929f)) (q (w 0x254e12982550d39 0x22c24aac7110e39 0x255e45188a50ace 0x1cb249bc4a1126d) (w 0x25661e0875d0f1a 0x17344adc2070b81 0x22b442d88730caa 0x196c353495d915e))) (q (q (w 0xeb4485818c92bf 0x258e19281f292c3 0x2596364877d0e5d 0x259e3d087a30ec5) (w 0x25a61c7867b06bd 0x424b5c6570d4d 0x24442b496d907a 0x25c6360879e92df)) (q (w 0x1c8c4b9c7690ecd 0x1c224bbc59512eb 0x25e616e87098d76 0x165236ec9710db9) (w 0x1e8c38f497b9256 0x25fe1d6897d8f42 0x26060ae81610021 0x1d843a9c7ab0ea5))))) (q (q (q (q (w 0x261635e87169307 0x1b7c389c7a30e25 0x26164c28758930f 0x26064198981111d) (w 0x56c0af88410021 0x1e7a420c98102c6 0x25dc1d649818ea6 0x262642a801092ef)) (q (w 0x4241bc8370021 0x20cc0084845908a 0x1b243be86ec9067 0x3224c5c0c903be) (w 0x1cca064c3c112ca 0x259637883c10d6e 0x10fa4c6c45b079d 0x15944c6498f87b6))) (q (q (w 0x15e42ba83ce931b 0x258e19589629323 0x19e42b7840f0a79 0x13fe27a84fe9327) (w 0x21124cac9750759 0x11541e74997810e 0x266e3d587049333 0x19924cec92d05b9)) (q (w 0x266c38e499f923a 0xbba4d1c2dd1343 0x1af438549a58cb6 0x26a637182dd134f) (w 0x1b844d5c7950e95 0x1d1a4d7c4c1135b 0x26ce3c789b18f56 0xb7a4dac7090dc1)))) (q (q (q (w 0x424dbc6e3134e 0xbfc466482f905e 0xbca4dcc8a110ee 0x15bc1e749bb840e) (w 0x26fe14b82de937b 0x21ec43b84df1109 0x270e4d887609383 0x1b8a4e2c7a30f41)) (q (w 0x243c3a346e38d7a 0x229417f88e48e8f 0x1e74374490f90f6 0x1652387c1df0e1e) (w 0x258a35ec6bd0ece 0xe041c288f710aa 0x271e04882748ecf 0x20f6463883d03e5))) (q (q (w 0xd724e4c7290781 0x1a724e5c1d703b2 0x258c4e6c5b10b66 0x7ca4b1c67b1396) (w 0x258c42ac8f710aa 0x172a4e5c3250656 0x1adc37849cf8c12 0xad439986b783be)) (q (w 0x22413c46f18782 0x1a9a4e9c23913a3 0x2f429d49d58cf6 0x27661c083b293af) (w 0xd824edc38506bd 0x21124eec3850cf6 0xbca4efc8630472 0x65a4f0c1d503b2)))))) (q (q (q (q (q (w 0x27960b489e3810a 0x279e0b481650021 0x1c1a4f4c091032d 0xa5c1a249eb8e26) (w 0x27be33c86a693db 0x1d244f8c7a30ea9 0x27d61ea844493e7 0x232a4fbc4770a45)) (q (w 0x17dc31149f98b9a 0x27f623b881893f7 0x111421f805f0125 0x28064d7818c93ff) (w 0x14da501c80d10be 0x181c4104a058826 0x9e2504c823140f 0x28360328a0b840e))) (q (q (w 0x201a507c0890886 0x9e2508c36f06da 0x19f44fe4a138472 0x19f423b88a293fb) (w 0x285e3058896942b 0xdf44374a1990b2 0xdf447e4a1b8fde 0x9541384a1d9002)) (q (w 0x63250fc4610c46 0x20ac0084a219232 0x196c4f080109057 0x37e16080de93c3) (w 0xb063fe814311a1 0x224511c23904e9 0x289e23f84d0944b 0x16cc3384a2989ea)))) (q (q (q (w 0xffc3124a2b8b5e 0x182c4354a2d87f6 0x181c4344a2f91f2 0x21b2517ca2f0c12) (w 0x2382518c85f09be 0x28d64318a338c16 0x1ff4473855311a1 0x11742e78404946f)) (q (w 0xf141e4846e9473 0x28f631986649477 0xd1a51fc3df0889 0xcda520c3770462) (w 0xce219bc33b03d2 0x28f219dc1e703da 0x9fc1d74a438f1e 0x1e163ca8784948b))) (q (q (w 0x109c20a4a478e2a 0x1eae3d587809493 0x189431084310c09 0xcd2525c1eb044e) (w 0x1a22526c1e703da 0x1ae43d08a4f8c66 0x1e861d5871f0d73 0x1a24528c97d0755)) (q (w 0x29564be868894a7 0x295e3c187a30e0d 0x199a3c0c9710f01 0x1aec3d249718f1e) (w 0x111235dc7930d12 0x16c430247938892 0xaf4162835e94b3 0x1e4252ec6a514b7))))) (q (q (q (q (w 0x198c3428a5f938a 0x298e11a827494c3 0xeac532c9550689 0x8f2534c29714cf) (w 0x279c1af836504a6 0x279e3528087011a 0x1b9c535c79b0d51 0x198a536c1df0006)) (q (w 0x18d43324a6f8b92 0x29ce276866494e3 0x1e0a53ac6331049 0xa8c4f347838f46) (w 0x194432b88cc93cf 0x23ec17f88aa94ef 0x29d653a882694f3 0x1aa635586a90005))) (q (q (w 0x1aae360870505b5 0x65a53dc0330889 0x275e352816713ae 0xa5c53ec6330c59) (w 0x2a0614b834294ff 0x2a0e1a189eb05bd 0xb74542c92d0ccd 0x2a2614b82da950f)) (q (w 0x1c74360c6c10e0a 0x2a2e1b783ab0e0b 0x2a3617e82ff0fcd 0x21b2547c955068d) (w 0x216a118c89b0462 0xf3a548c85705fe 0x1afc38c4a9388ba 0x1c661818a728d7f)))) (q (q (q (w 0x1f7a539c7110f3d 0xb4c48783030346 0xbfc1d74a9591ca 0x2a664928666952f) (w 0x2a6e0fa822b04f1 0x2a7631883670d3d 0x204a4f5c9eb05b1 0x15ac4de4a9f85fe)) (q (w 0x1502550c537137b 0x1932551c16f0906 0x268416d4aa58956 0x13fc08084ce954f) (w 0x2aae318869e9553 0x5bc29d4aad8a86 0x1a84166869a955f 0x2ace12a82749563))) (q (q (w 0x9e255ac25304e9 0x68c3ed4ab780c2 0x2ae616989b90606 0xeca55dc4a50911) (w 0x11742224abd8632 0x2b062f6861e957f 0x1d0a561c4af0d41 0x26323a1c7290f36)) (q (w 0x11842cf498d8ac6 0x234048882a958b 0x18942e48666958f 0x2b2e1c2869e9593) (w 0x2b36435827f0f89 0x2b32567c25b0502 0xc0c4574acd8506 0xf5427883ce95a3))))))) (q (q (q (q (q (q (w 0x134a569c4d509a2 0x65a56ac4f707aa 0xf6c2234ad78a66 0x2b6e2b283ce95b3) (w 0x198a56ec3770fe9 0xd426a499d933a 0x12a41e74adf8062 0x2b8e048844295c3)) (q (w 0x65a572c3d5087d 0x24dc2694ae782ce 0x13c427b83ce926f 0x2ba61ee84d489ef) (w 0xf3a575c509079d 0x79c19e4aed87ea 0x19d4164864e95df 0x158c56d4af18cde))) (q (q (w 0x2bd633e86a695e7 0x266257bc4e70cc9 0x244223499988b6 0x2bee230843e95f3) (w 0x1ca23e7c7cf0021 0x1ca61e0800314d6 0xa4e149829514d9 0xd0a0f0c1e10021)) (q (w 0x11ac1e7429594e6 0x19bc2d98af088d7 0x25964b281de94d7 0x1222539c4ab0d35) (w 0x51c3fc4afd8942 0xbf43e84aff9182 0x26542c94b0190ae 0x16141e48586932b)))) (q (q (q (w 0x161e2b3869e8b0b 0x2c0e33782270ce5 0x2c1642b80730f6d 0x127c211825112c9) (w 0x1a2434583070616 0x1e7c1d5817b02fa 0x164a128c71d0daa 0x1b560c484239256)) (q (w 0x2c1e2a084290a75 0xbba584c0e90311 0x1e8c36f4b0b853e 0xe41878132961b) (w 0xdf40a182508073 0xff41f985c484a3 0x2c3e4c38346861f 0x1342588c1411612))) (q (q (w 0x95c34d4b1389f2 0xb6c4da818c962b 0x2c661be83aa962f 0x18124cfc99f0755) (w 0x5b41af46058866 0xa41fc80429637 0x17343124029844a 0xfe64e18596844b)) (q (w 0x2c343aa4b1d8982 0x53c29289150eab 0x2c7e3288670961b 0x142e2858505079d) (w 0x2b22590c5c90c49 0x140c5754b23861a 0x11ae233846a95d7 0x7fc008823703e5))))) (q (q (q (q (w 0x17ec1e74b258412 0x165a593ca2d0c42 0x2cae0c58b299256 0x26ba596c1410311) (w 0x2cbe58480e909c2 0x27fa598c3db09a9 0x110a599c445005a 0x164a59ac06300b6)) (q (w 0x1e1a59bc5231306 0x2ce63ac86290ed2 0x103435a871b0e75 0x269c3a64b3b8006) (w 0xb6a59ec2db134f 0x2d060c48b3f936a 0x1d2e3a589230b25 0x12fc491c9ad0319))) (q (q (w 0x2ca659481889687 0x26be07c89af0311 0x2d1610185d10b81 0x1a2a399c7330781) (w 0x1b40c6497d92fa 0x2d262248594968f 0x1d325a5c0ed1639 0x1c9c386474d8ed2)) (q (w 0x2d360dd80928e1b 0x2d3e266803309a1 0x2d461e88449087d 0x2d4e221802f087d) (w 0x6225aac36f10b5 0x10c42cf4b5781f2 0x26ac25f4b598866 0x2d7605e82ee96b7)))) (q (q (q (w 0x17542e082210ce9 0x2d8610185c096bf 0x1cb41e04b638baa 0x2d961ef85c68e5b) (w 0x24ce2df89330b8d 0x1f425b3c5cd0cdd 0x215c5488303037a 0x2dae0a7852496d3)) (q (w 0x2db626089c30b21 0x133426a810d0a35 0x1cc639883c096df 0xeaa5b8c9250cc1) (w 0x1d0c1e04b739522 0x1d663b487588e87 0xb6a5bac1710a81 0x2dcc42d4b7781f2))) (q (q (w 0x2de606c84b496e7 0x21ba5bdc91d0755 0x3e442b4b7d8d36 0x2e061b383b296ff) (w 0xeca5c1c38306bd 0x17243304b85844e 0x2e262248596970f 0x187a5c5c3db0999)) (q (w 0x2d406f4b8d8b9a 0xaa60ec82a881bf 0x1922106c1d50419 0x16cc32646498b66) (w 0x193e2d9864e8c9b 0xa9a2d2c1db0b49 0x75c11d42a783b2 0x8fe0eb823e8477)))))) (q (q (q (q (q (w 0xaaa11ec1d70479 0x16cc32542ab83b2 0xa960ec82a48c97 0x176a301c5b10c05) (w 0x16c42ff45db8b5e 0x18062d886008bff 0x2b1a566c3a51599 0x16cc5524ac7810e)) (q (w 0x2d9e3288b66954b 0x8ca598c6571661 0x16a42e54233839e 0x10361db840c8b97) (w 0xa6a320c5ab0c81 0xee423d429b83a2 0x7ee0e681fa88f7 0x168a1e9c3b507a5))) (q (q (w 0x16a44e741d383a6 0x273e0808a288b47 0x161a514c3d71471 0x19545b145878cf2) (w 0x1d9e3b389ca9473 0x2d7a4e5cab91199 0x75c5924ab98ca2 0x2cee1db8b3a964b)) (q (w 0x2d2a4f3c00f13cd 0x1acc0014b4b89c2 0x1ad635a80028d67 0xa356c6ad0005) (w 0x1ac400146af8d5e 0x1ac637381de8007 0x77a373c6e903bd 0x1bb40ef46e98dd6)))) (q (q (q (w 0x77e37781de8dd7 0xf02376c72b0781 0x1cf421243c18e5e 0x1bbe3bf860c884b) (w 0x1b5a306c77b0c19 0x1e5436646d78f46 0x1b3e3b486ce8d9b 0x1b4236cc7690db1)) (q (w 0x1c9c36d46d18e4e 0x1c9e3cd876c8db7 0x1bca395c79b0e69 0x1e6c30646f38f36) (w 0x1ab63ce86ac8c1b 0x1bb2373c79d0dcd 0x1e3435746ed8f3a 0x1ba63c686e88d5f))) (q (q (w 0x1dba396c78d0e59 0x1df4001472f8efa 0x1bae3be86ea8007 0x1d421e0c77d0781) (w 0x1d7c35947358ebe 0x1cc63af87308d67 0x1ad237dc71b0df5 0x75400846b58e36)) (q (w 0x7960f2801083ab 0x420edc1db0021 0x76400841d783ae 0x78e0f1801083b3) (w 0x4238dc8390021 0x2134008473d9016 0x1d7e3f680108ea3 0x423b4c8510021))))) (q (q (q (q (w 0x1ecc008476d9092 0x2600481f28023 0x7ca006c00d03e5 0xeec0e9400f801e) (w 0x16b42d241d38b4e 0x16961c2896283e7 0x10fa3b7c09113cd 0x1c4c1a2477b87a2)) (q (w 0x3400481d88efb 0x20340a78b088eff 0x1e360d8819f0fa2 0x2c623cac36d0755) (w 0x10cc311479b861a 0x1e8e18683ae8f3b 0x8f23d9c0610479 0x1fb61b2835f04a6))) (q (q (w 0x62a405c00b0182 0x26cc25f48398eaa 0x2da407c88498cca 0x1df436f484d90ae) (w 0x21460a18b568efb 0x10524b1c18b1019 0x111421f89e780be 0x1a7c12b860296bf)) (q (w 0x3dc07886b496c7 0xdec35b4b8f831a 0x45408781da9723 0x2e562738b229727) (w 0x62a5cbc0bd090d 0x263a36ec68b0dba 0x24743334b99880e 0x244154b9b875e)))) (q (q (q (w 0x149a5cec00d001e 0x50c5844b9f827e 0x6f40db87d10fde 0x2e8e14889309743) (w 0x2d6e37084e716b5 0x20aa5d2c2f51701 0x1f425d3c1130236 0x148a5d4c80d1612)) (q (w 0x139c4264bab9302 0x6ac0de880d0fa2 0x286c52a8b18909b 0x2da423b884d10b6) (w 0x150c32b865910be 0x158c43085770fde 0x1a9c2ba886f0c66 0x213643383cf10da))) (q (q (w 0x1a9a424c0ed1091 0x21364268bad8ca2 0x219c193832d1739 0x2ec63aa8522975f) (w 0x20343e881431612 0x1a225d9c1ab037a 0x2eae1bb81471756 0x148431485e30d09)) (q (w 0x1d4c3d585e3938a 0x2ed6319878f0f22 0x9440a187530a45 0x6f40d2885b101a) (w 0x198427384e30fa2 0x118431285c9176a 0x219442f847710d2 0x1fbc2a1882910ba)))))))) (q (q (q (q (q (q (q (w 0x18cc2b188610aee 0xf3c2ba886f10da 0x12a45c58a2f10ce 0xf3c42686a50946) (w 0x2d9c517425190ce 0xf3c25484af04a2 0x189c344425190ce 0x12fc3a383ae909b)) (q (w 0x2034273830d01d2 0x67c141885b0fa2 0x1d1e0da81b70362 0x2d025dac4a50d3d) (w 0x25fc3444bb7852e 0x25fe319855306fa 0x1f425dcc1891019 0x1ea40dd87250f36))) (q (q (w 0xdf44bf86890506 0x1e6e319885b0aa6 0x2e845adc0e916b5 0x1f440d5880d08ee) (w 0x195c42f4ba1837a 0x12fa5decba11777 0x1f442738bbf81da 0x26c4428880d034a)) (q (w 0x2da41d7871d1212 0x118c141865910ae 0x216c23b87470fde 0x167c5dd886b177a) (w 0x2eee43682510d4e 0x21225e0c02d03a9 0x196442b48498606 0xdf435d86649787)))) (q (q (q (w 0x2f0a35dc6330aa6 0x1c744d884bf01da 0xc3434f83670756 0x2ef43cd885b10de) (w 0x11dc3a387ef0d4e 0x1414255885f0fa2 0x21ac5dd84d709e2 0x21b41288867079e)) (q (w 0x139c0748b428e8f 0x2eee1288ac48f37 0x26c440680e9097d 0xeac54e8664977b) (w 0x1d3c4d887250f1e 0x2f1632c86a6953b 0x2f1e37387770b95 0x295658c855314a9))) (q (q (w 0x18cc4248bc30d4d 0x203404384149787 0xf440748afb088a 0x21bc54e84bb097e) (w 0x2e8442d830d1786 0x167442f87d108ee 0x2eec26b84f10a0a 0x219c1e7851d0e8e)) (q (w 0x20aa3a3c86d04a2 0x1b449f4bbb80be 0x62c0368446927f 0x2e4031882a9787) (w 0x13445a785370a76 0x2d4c4154b4f88fa 0x19925e4c533166a 0x2da45e5c2db0c4e))))) (q (q (q (q (w 0x2b145174b6990ae 0x2da425f4bcd84a2 0x1c244d5891b178a 0x20340748b090dc2) (w 0x246c5914b698356 0x28fc4154bcf8dc2 0x2c244068167158e 0x11845b4885b179e)) (q (w 0x1f4409f8063145e 0x141442f85370a76 0x2f3426b84f10942 0x219c1e7874710c2) (w 0x2eaa128c86d04a2 0x118451747478aa6 0x5ac0b3882a96d3 0x1e3c0cf8bbc9757))) (q (q (w 0x18cc35d86650fde 0x149a35dc30d08ee 0x1c443a983470bd2 0xdb40a383ab0e3a) (w 0x28bc5e7878d0fde 0x21bc33d886910b2 0x2e8442d830d0d76 0x271434346bb88ee)) (q (w 0x2c440c485e10dbe 0x20341bb80e90282 0x1e360db81ab0fde 0xc34588c36f133d) (w 0x21bc319878d10b6 0x19f433c886910b2 0x1f442ce86bb10c2 0x135c278850510be)))) (q (q (q (w 0x21b443383cf179a 0x2d8c34d425184a2 0x2f3235dc6430a0b 0x94443383cf0a06) (w 0x50c2a9852284a3 0x18c43198b7c8f1b 0xa0c3d187d096c7 0x1e8e0db81b110b6)) (q (w 0x1e8a5bec2cd0c99 0x2ce429047a3836a 0x2e862e4861e9673 0x2df634d8b7d0d41) (w 0x17025cec8671739 0x172a5dec5c903ea 0x41c2684bcd843a 0x15fc2c083ce979f))) (q (q (w 0x16062548a728aff 0xc341d54a7396fa 0x1f441b3839910b6 0x2f4625584f50d46) (w 0x122a5e9c5ef0d09 0x2f5626984cd017a 0x195c5ebc5cf0b7d 0x17245604bd987b2)) (q (w 0x832560c6610d0a 0x74c3154bdb821a 0x2f7e0f985be97bb 0x2f861fb83f30c3d) (w 0x2f8e31183fd0c41 0x6743e880e91019 0x2f9e42d8be5835e 0x2f363308bcd0cc9)))))) (q (q (q (q (q (w 0xb545f28b550535 0x1ddc5e642af855e 0x5744154b558dda 0x1cb43ae855e97d3) (w 0x1d7632c82ee8abf 0x18b414882d510ae 0x11ea5f5c2f501c6 0x2fb631586290162)) (q (w 0x164a5f5cbeb097d 0x164a5f7c68912ce 0x2fb25f8c3ab12ea 0x18cc5e947438e86) (w 0x37e06f813c97a7 0x17025f6c6f503f5 0x187a5f9c5c707ee 0xf842694bf58892))) (q (q (w 0xafc1534bf78cae 0x6225fcc36506c2 0x57c1b0497b92f6 0x42c080882a97f7) (w 0x14f4060848897fb 0x300607484c097ff 0x2f52601c0c31015 0xf1432b83d987b2)) (q (w 0x301e2e78624980b 0x2b064e2891b1581 0x30262b8856d079d 0x1a2417a8631163d) (w 0x1d8c39289c50756 0x89422485950ed6 0x1ba437b82329817 0x1bde08b8bf68dd3)))) (q (q (q (w 0xeca605c5cd1815 0x259c3454c0d863a 0x15741bb89678b2a 0x16fc01a820c981f) (w 0xaf41544c118b82 0x82c609c2f305e2 0x13cc1e74c15822a 0x174c2df4c1789fa)) (q (w 0x306e08d8bf69833 0x143e2878507079d 0x2c7c17782c30c9d 0x3e43e888570646) (w 0x307632880e301d2 0x19445b384af15e1 0x10bc4824c1f8b9a 0x174c57849058952))) (q (q (w 0x2ffe5ff853695e3 0x216c610c36f0755 0x30960ae853a9847 0x19c2613c36f0759) (w 0x1a7a614c645062e 0xa9a615c6450712 0x30b61ae8361017e 0x2bc2617c0e91639)) (q (w 0x194c3534af18ca2 0x30ce15182f29863 0x94261ac2cd0c9d 0x2e7261bc3c50792) (w 0x2ee261cc39b073a 0x20325dcc0e30232 0x30e43514c3b829e 0x30fe2248624987b))))) (q (q (q (q (w 0x3042620c4490c45 0xdbc6054c439572 0x1a7c61c87ee988b 0x165a623c5430a96) (w 0x95c34f497592ea 0x312e07381889893 0xf3a626c9730b2d 0xc8c3394c4f885e)) (q (w 0x314e2fc869c98a3 0x1fba3bdc4070ef5 0x53c0a3880d0336 0x12ec3bd852098ab) (w 0x28ba3bdc9b10ea6 0xf6c2df4c578b9a 0x1d9461f859098b3 0x316e23b84bb1356))) (q (q (w 0x4fc5d585071751 0x115c21b8539079e 0x12ec2388625120a 0x1dac3b0845f1362) (w 0x28b426b88670b26 0x316c43083df07a2 0x16fc62c83d110be 0x218c62b81f3145e)) (q (w 0x164a5d4c65109ae 0x258a62dc77b0ec2 0x2ffa62ec06d158e 0xefc1e94c5f881e) (w 0x2ac35a8b3b0e72 0x1484291802300a6 0x258a029c4bf0976 0x11c42a0813f1756)))) (q (q (q (w 0x2d4c1e8806d0976 0x25921dfc43f0886 0x2b1c61d47398422 0x258e238847f0a46) (w 0xa3e14786e70dfd 0x1bfe1ee893509a5 0x24d60f98c5718b1 0x1f44270874b0975)) (q (w 0x16fc62183d10646 0x11dc0f98c570cea 0x2ea4431893510be 0x2efe2708bbe92cb) (w 0x30ee5178c570c49 0x318633a83231885 0x317a35dc6bb079d 0x311442c4c638792))) (q (q (w 0x1a9c18e867d10b6 0x28bc62b86751886 0x218c0f989ef10de 0x25964b288611752) (w 0x263c37f8bbb0889 0x2ec1af4ba987b6 0x310e09f8c5c9777 0xf4a4b2c65112c9)) (q (w 0x319625f84bb0046 0xf6c5d480bd09a5 0x11dc0294ba99716 0x1d8c560876480a7) (w 0xf661e283d89583 0x1f42633c05d0885 0x135c27684d317fa 0x199c30c83ae97fb))))))) (q (q (q (q (q (q (w 0x2f260608bc88c33 0x246c498c9310ccd 0x11c406185210eae 0x8341e48ba716de) (w 0x17c01684151056 0x11145cc84d707fe 0x25944368ba9131e 0xf6c2e382230b92)) (q (w 0x1d5e43081f318b2 0x13fc5e881190385 0x219c5c58b31120a 0x19ec42c89631733) (w 0x8324b1c02d041a 0x148400284711732 0x258c2238407082a 0x1984319886f0d4e))) (q (q (w 0x1d9439287531236 0x218c2c8876b0ec2 0x171c11185c910da 0x119430e844910c2) (w 0xf6c4998457079e 0x31643ab83fd12ca 0x2f6a3abc86703e6 0x2ff426987d1000a)) (q (w 0x2cc24b1c4d709da 0x20ac106847d0226 0x103c209802d079e 0x2ea44c7844507fe) (w 0x2e6611183db10ce 0x21bc5d3c6790b01 0x198423e86331716 0x187422b891b079e)))) (q (q (q (w 0xff42c889330eca 0x258c3ab8b990892 0x31642e385c90446 0x21b4431886707b6) (w 0x316a3abc1f312ca 0x8325e8c86108ee 0x172401682911262 0x16fc223862f0446)) (q (w 0x38c20385e50b8e 0x12ec25f852107a2 0x26c43a987ab1236 0x11242c887610eca) (w 0x21a4430847717a2 0x246c59086609263 0x2b042c947a58f4a 0x1a9c33c886f0c66))) (q (q (w 0x7cc42f8931145e 0x11e41578b6c97a3 0x18ac3f783d10e02 0xdc42df86b10c52) (w 0x8742f985dd06ee 0x1a1434486650b92 0x216443786330cc2 0x20a4432867d0cf2)) (q (w 0x2d8c4de886e843b 0x172430e86610c66 0x87435342af90ce 0x1d943d589c51236) (w 0x11242c887610ec6 0x217c518893117a2 0x259443688630eae 0x164a10ec86903e6))))) (q (q (q (q (w 0xe4c5ce4591924a 0xf142c14701872e 0xa1c14586b68eaf 0x249632b821c850f) (w 0x2efc498c62705b5 0x1dac38680ed0606 0x6325b1c7611362 0xfa45b64bd181f2)) (q (w 0x18ac5aa885705aa 0x17742f8848f0cb2 0x1a143308665079e 0x246c224845708ba) (w 0x1d9456087ab138a 0x219443387610ec6 0x164c319860f10ba 0x217c517886910de))) (q (q (w 0x2b060d1880c8be3 0x26f429d813f16ae 0x1a94433862508ba 0x11c423b886116db) (w 0x172454887d117d6 0x117c33086650e32 0x246c3d589b10ed6 0x1d8432c88570eca)) (q (w 0x27241f4866697b7 0x102c31786a905aa 0x8c07985e50812 0x11dc25d84bf0a42) (w 0x26f4380869e8047 0x1a9443385cf0ba2 0x12fc07c8ac081e7 0x2a440798b6d08e2)))) (q (q (q (w 0x18ba079c65910ae 0xd0c23882d58bce 0xe1442c829716da 0x1a7c1b383ab10b6) (w 0x1724312845d137a 0x1a9443380f30cce 0x2184434865910ae 0x18d45b187d10046)) (q (w 0x196442b8bdb0c62 0x26c43a987ab1236 0x1d94392845f0d7e 0x2174432876b0ec2) (w 0x164c51788691052 0x217c10e886d0be2 0x218c4b289251462 0x3ce016820c8047))) (q (q (w 0x187a10ec42915c1 0x115c2e6898f0856 0x1c064a1880c8be3 0x1892492c4571525) (w 0x25961e7845d0bae 0x1112549c45d15c9 0x279e1ed898f13ce 0x2b061e183c90a21)) (q (w 0x2b8617a831b1845 0x1882572c3d516bd 0xf442604b638ba2 0xd9c1c28b7296db) (w 0x26c43a9805296e7 0x148a029c5930ec2 0x1c0c14d48399072 0x308e148862e97fb)))))) (q (q (q (q (q (w 0x165a5a3c45f168d 0x173462c4c5b89be 0x31ae21e853898d3 0x1a9449a4c6d89aa) (w 0x19842248926926b 0x171c2e48b99124f 0x21b431983db18b2 0x152443081f3126a)) (q (w 0x1a94431802310de 0x171c2e8896298df 0x258e43683db18b2 0x1a9442f8c6f126a) (w 0x24d643181f3145e 0x3182637cc3f1639 0x3a460e87d10a0e 0x315c2df83d118de))) (q (q (w 0xf443c9450783e6 0x13042cb806d183b 0x117c4d88973031a 0x31c63cc878f0f2e) (w 0x19842e483e918dd 0x21744328c7116aa 0x6b45994c6f8c1e 0xbc2638c6a50b8e)) (q (w 0x112463885bb15c2 0x1e5c39289730b2e 0x1fbc2e486610f32 0x19f442c86a50aba) (w 0x8c437854910c2 0x2f9a570c86d10c6 0x18ac2ee868706de 0x199417a82ef0522)))) (q (q (q (w 0x1d943d589c51236 0x38c31987610ec6 0x30fe61f859697cf 0x215c3e88ae117ce) (w 0x31bc07180f901d2 0x1554283886d0c66 0x61c2ae87ef0ab2 0x21a433e88590d4a)) (q (w 0x152443081f3145e 0x24d443788630046 0x2b8662b8c608a0f 0x135c51884e10fa2) (w 0x7cc49a84b70a0e 0x111a283c8630d4a 0x18cc493493587be 0x171c2e4886d1732))) (q (q (w 0x195c1ed8c5918d2 0x218c011854910c2 0x258a493c85f10de 0x249c4b1c65718d2) (w 0x2d52493c86310be 0x1e3c2cb866107da 0x2fa429d4be78ec2 0x2fac1ef8471140a)) (q (w 0x198433285c90b7e 0x4fc240853a940b 0xb41e7818b1056 0x11142e385cf00da) (w 0x30925f4c8670b7e 0xf7c25d882b08e2 0x104c2078be907a2 0x25cc2cb8449077e))))) (q (q (q (q (w 0x1fbc2a18a050f2e 0x24242a488610aba 0x18cc5f387ab1362 0x8c2aa85590c1e) (w 0xefe432885d10c6 0xefc32c8b7f18dd 0x15545d6886d0c66 0x249c43180230ab2)) (q (w 0x141c517886f03e6 0x17345e28c10877f 0x135c5188ab90ca2 0x7cc49384b7077e) (w 0xefe4318507145e 0x2b1c088848318d9 0x215c5808a8a8a0f 0x664071811910b6))) (q (q (w 0x5642838197033a 0x141e33e88590d4a 0x38c0cb843b0c49 0x249e1e885cd0982) (w 0x1d942cb84491875 0x17342df89271356 0x56451781f30d4a 0xefc406850710be)) (q (w 0x21842a1855d0fde 0x218c43780230a92 0x14e421e8196924f 0x1304502c47101c6) (w 0x17241f48beb0b7e 0x21943308b550cca 0x192c25a4b0190ba 0x3140cc829f0a32)))) (q (q (q (w 0x8341e7810f01a6 0xb4298840f158e 0x171c21f84450ba2 0x1a940ac88670b7e) (w 0x12ea5aacc0703e6 0x2d541e884c1140a 0x1e5c4b985970892 0x2f9c4d887ab1602)) (q (w 0x2194493886d0c66 0x183c0f986a510ba 0x141c42f8159145e 0x15743f783bf101a) (w 0x15542ac88610a86 0x218c43780230a92 0x13840cc87d0924f 0x150c283885f124e))) (q (q (w 0x152443083bf101a 0x8c437855d0fde 0x11744fa450790c6 0x11f424183cf158e) (w 0x103c29d8867145e 0x20340ac85070a7a 0x150c2ae87ef077e 0x8c437854910c2)) (q (w 0x2c4442c492790c6 0x216c3e8880b061a 0x65c0ce8199158e 0x12fc31680e30522) (w 0x18cc5f389b10f56 0x21744328bad10da 0x249c42f8a2f0c1e 0x564283853b08e2))))))))) (q (q (q (q (q (q (q (q (w 0xefc40688610a86 0x15542ac855d0fde 0x218c43780230a92 0x5645d68a3082b3) (w 0x5664318507124e 0x17121dfc20b16c9 0x1b4380450787be 0x128424547018102)) (q (w 0x20ac015880b9662 0x263c5d4844500be 0x2e2a493c3db0cae 0xf6c32b84d3017a) (w 0x83405b8b6e93eb 0x10b401683c9030a 0x263c22289e7124e 0x7cc2df85c70446))) (q (q (w 0x2e2a502c3db0cae 0xf3c35184a50956 0x30e450284570c3a 0x16fc6348bd90446) (w 0x219c51781f30b8e 0x152c3f781590a86 0x195c431802310c2 0x2cc2502c85f07b6)) (q (w 0x2922580c0c10172 0x117c62e844700c6 0x249c22485970ed6 0xf6c502813f1602) (w 0x19ca493c85f10c6 0x88c018820d05ca 0x2f5426984a51266 0x30142e385bf12c6)))) (q (q (q (w 0x219c32b83db1716 0x217c49381f309ae 0xffc499492790c6 0x2dc42cb49638b7e) (w 0x27243958c64940b 0x2d563a687869623 0x12ec4d58765187d 0x19442e685bf07a2)) (q (w 0x17dc3188c3c96cb 0x16fc5af86610ba2 0x12ec58883d107d2 0x1d843b289b11236) (w 0x6125b7c85d10ca 0x2f9c1678753173e 0x30e435186310c9a 0xf242fb8407085a))) (q (q (w 0x16fc5af843f0ba2 0x7cc430885d10ca 0x110a216c86d0c1e 0x315429384070e02) (w 0x1a8c2e88c388e03 0x34c0c24b718c3e 0x2b1c043815500d6 0x34e0368943101a)) (q (w 0x1f440758037025d 0x54435a80c701b2 0x1642938045030a 0x110c203841500c6) (w 0x17dc34883cf01a6 0x113c3998b710bf2 0x2f9c31887010f6a 0x26c422f86d113e2))))) (q (q (q (q (w 0xf5c25d874f0e92 0x2dbc2cb842d07a2 0x219c352867b10b2 0x150c414885d10ca) (w 0x21b4307854b0fde 0x151c2a28a2f16ca 0x218423b81f30046 0xde4318159124e)) (q (w 0x34e1e485f716f9 0x311c06cc5d10c49 0x12ec4d88be70c62 0xdc0698b5f07a2) (w 0x183c2a1885d10ca 0x15145178b6510da 0x11dc0f980230a8e 0x218c0ac892710c2))) (q (q (w 0x80c30e8c3c806f 0x2a4432c85c70b7e 0x199c330863117ca 0x12ec58883d107d2) (w 0x1d944d8891b097e 0x219422485970ec2 0xdc5b2886d10ba 0x151c0ac8543145e)) (q (w 0x8c2a587ef0a8a 0x2184493847710c6 0xcc433a403783e6 0x2b82075c6510baa) (w 0x13843e8865103e6 0x12dc01b84d71462 0x83201bc863124e 0x2cc456f813f1772)))) (q (q (q (w 0x111a097c6570a76 0xf3c20789931886 0x219c097847d0906 0x111a097c3db0cf2) (w 0x103c4c9882b00b6 0x27d426983cf0062 0x1d842cb84d7169e 0x11241fe812f1212)) (q (w 0x31642e38b990446 0x219c32b83db03e6 0x19e4011854310c6 0x3062097c159006e) (w 0x27bc0ac415187ae 0x59c406442d806e 0x1b409f8c5d0316 0x2dcc1a288588e03))) (q (q (w 0x18c4313869f06ce 0x165c303841b17ce 0x2424389871d0ec2 0x218c42e88650dbe) (w 0x4bc42f847310d2 0x150c238853b027e 0x56401b86790046 0x10b4328886d0cb2)) (q (w 0xd9c5558bda8f6b 0x1dac35f8345145e 0x111414b84490b2e 0x2eac0b683df10b2) (w 0x1ed45ab8701101a 0x194432c886d10ae 0x4bc42f8863085a 0x150c238853b027e)))))) (q (q (q (q (q (w 0x56401b86790046 0x156c2ab8b108f6b 0x6641e787ef07c6 0x1f444068ac70902) (w 0x12fc5df853b01f2 0x219c48489b10e02 0x20a62a1885d10ca 0x2b1c2408c07079d)) (q (w 0x1c0429d8bd1101a 0x103c222806d10ce 0xd0a380c857087e 0x2dcc42c829705aa) (w 0x2f3216ac85706ce 0x1a7c39586310eea 0xb5407d83e507a6 0x1e0c4d584bf0976))) (q (q (w 0x1c0436f86e10e26 0x1c743b0878f0b2e 0x215c517860f1052 0x10b4328865910da) (w 0x218c222843f081e 0xdc33c80230a86 0x21a4097885f02b2 0x2f1416a442d8f6a)) (q (w 0x123c5f386310d3e 0x2d9443680d3079e 0x165c51786070836 0x1c9435f87830eca) (w 0x1d3c3a489ab1362 0x10b41e883d70976 0x218c42e886510ce 0xdc33c80230a86)))) (q (q (q (w 0x7cc097885f02b2 0x2aaa216c7b510d2 0x16fc32c8bdb05aa 0x2d9422e886d055e) (w 0x246c25d8a2f07a2 0x1c9435f89b10f56 0x165c3b587610eca 0x150c431842d0892)) (q (w 0x56401b86790046 0x21a40f9812f10be 0x19444f740238f6a 0x4bc0118a31055f) (w 0x8e01b815910c6 0x180a01bc431079d 0x10ac4c7412f8792 0x264c5e4853682b3))) (q (q (w 0x11dc25f42d5881e 0x1c0623b84ba885b 0x8a3dac4770a41 0x18cc4cf4829836a) (w 0xfd41ed851690c7 0x8c61b8999088a 0x315c30f486590ce 0x9442158865145e)) (q (w 0x2664221844507ea 0x21964338023186e 0x21a607484771685 0x28bc0acc1590c45) (w 0x21a442f892789ee 0x219c0118c371332 0x2184432806d09ae 0xf445014a318fa2))))) (q (q (q (q (w 0x103c42f843f01d2 0x135c4338aeb09f2 0x28b41284a03901a 0x14f4435840f1523) (w 0x1c9433e81630f46 0x19941b7879910b2 0x21b4186863310c6 0x67c2cf84d71406)) (q (w 0x6c43e881b710b6 0x1b44338c371332 0x6c44068a3110ca 0x30dc4cc859f033e) (w 0x1e8e43788670046 0x216629089f30985 0x217c074886588ee 0x111420383d107aa))) (q (q (w 0x219c61b89990886 0x21ae3e8802304a2 0x1c015848b099d 0x2bea267c3d513fe) (w 0x2bc44364a0387a2 0x133c42f84770f36 0x219c0118c371332 0x21ac036880d10c2)) (q (w 0x67c0d8880d0fa2 0x15a412888610b32 0x8c3d185430af6 0x10ac31144cf9052) (w 0x30dc4cc89268f47 0x28ba414c8670046 0x1a2c2f6886b8c46 0x1dec42d879f1436)))) (q (q (q (w 0x20a442f84771766 0x8c61b899909ae 0x21bc430855310ce 0x21aa3bdc4cf0fde) (w 0x1dec2cf858916b2 0x219c0118c371332 0x103c4c744cf899e 0x30dc4cc84f70b13)) (q (w 0x14e23bdc8670046 0x2c59a87ef8912 0x145c0d281bb0126 0x103c5a98443044a) (w 0x28bc54883c30aca 0x8c61b89990ef6 0x28ba3bdc4cf10ce 0x167c2b28251180e))) (q (q (w 0x30dc4cc84cf0ef6 0x2ffa267c8670046 0xfd45af477b8aca 0x26644fd82509053) (w 0x8c2678867186e 0x20a61e1882884a3 0x30dc4cc8a2f04a2 0xf62128c8670046)) (q (w 0xf5c5af43d98ca6 0x9442cf89910af2 0x133c4338c371332 0xb5454842518046) (w 0x19e42b3859f145e 0x30dc4cc84cf04a2 0x19ca011c02310ce 0x39c58b42518c8a))))))) (q (q (q (q (q (q (w 0xf3c219861e85ab 0x219e59985c6899f 0x1222435c5cd0b7d 0xcb433a486d8186) (w 0x249e2b38ac490df 0x1a6c4fdc6690c3d 0x1ae43b14a1b8bee 0x12ac3274a318b26)) (q (w 0x19543534a918ce2 0x2b1e2ae8bee9557 0x19d256fc1470a45 0x2f40ea4ae18caa) (w 0x2a44c54af18062 0x9340968499056a 0x5f40bd8523042e 0x1b6c3a983ab075a))) (q (q (w 0xdb43b587610e4a 0x107c24c86f08153 0x5f40bd8217049a 0xad60aa882e825b) (w 0x2cda24cc4fb09a5 0xc3444246f188ee 0x2c461be88869317 0x24e25a7c22b04e9)) (q (w 0x2ba41ee84d30942 0xad60ab82b496cb 0x22124bec97d184d 0xc345f84b6f8c66) (w 0x52c35a4b7189da 0xde41d546b58292 0xadc3444b73860e 0x1ac215bc3790756)))) (q (q (q (w 0x309a5bfc27b04fa 0xf3a5ccc36f151e 0x167c2bbc57b0aee 0xda418283aa973f) (w 0x9ec13e81de9753 0xd8415f836484f7 0x3c006882e84fb 0x2c443f84bab90fe)) (q (w 0x2ece31986289623 0x2ee644186071101 0x18944414bc9945a 0x2b1a5edc8810c0e) (w 0x6143f88be586ee 0x21c4319825904ae 0x19f429a888714b2 0x2d7c25484ad0cf2))) (q (q (w 0x188c353842b079e 0x10fc5e484d710fe 0x220c5ed85cd110a 0x2eaa5f3c8810c0e) (w 0x17e434f81c70726 0x198431988870b02 0x5740c586e11236 0x12845af853b027e)) (q (w 0x144456084a90956 0x21ec5f386a50cae 0x25bc407806d09ae 0x172421f805f105e) (w 0x2f6c2e885cd110a 0x20c5e486071106 0x182c42b8445011e 0x1e8c1e74be79102))))) (q (q (q (q (w 0x181c4418bc910fe 0x2fa611f82708f47 0x12845af853b02de 0x287c2cc87a30792) (w 0x23c41786a50b72 0x10fc02f860b10ae 0x181c4418bdb088a 0xa922cccbe71102)) (q (w 0x49452c80c503da 0x128433c867d0a6a 0x2d7c28584f7095a 0x188c353842b079e) (w 0x2f2443f8be70b32 0x20bc4b786071106 0x17c3058857011e 0x16664408445087e))) (q (q (w 0x2cda3d1c42b0881 0x19413a4bdb8a96 0x2eaa5f5c41517cf 0x1b42224bef8012) (w 0x30962dc82709833 0x149a03fc07f04ed 0x215a61bc4771676 0xe4c0e34c398c12)) (q (w 0x7fc1048bab0736 0x18742fc81f30b86 0x215c48285810d3e 0x115c1e784ab0c16) (w 0x11940c3887f1792 0x181c441859908c2 0x2fac22345819102 0x19ec438894300da)))) (q (q (q (w 0x115c30588570b02 0x165c3b5845f0a3a 0x220c230887b09ae 0x166422488810c0e) (w 0x2eae31986608b03 0x16fc2e485cd110a 0x2204303888303e6 0x30f62f483489877)) (q (w 0x221a2dac5b504ed 0x1d9448d85811876 0x118443d84490b2e 0x22042cc86071106) (w 0x17743144c4389ae 0x21dc31984770d0a 0x310c3288657110a 0x27142c088870a92))) (q (q (w 0x165c3b087630f56 0x118443d844909ae 0x22042cc86071106 0x25bc5f58af88b03) (w 0x215c28e8581101e 0x181c44184570c16 0x65a2c0c5991102 0x2f7a5f5c16701fa)) (q (w 0x2e9a5efc5cd0ca2 0x30ec2df88870c3a 0x165c3b2891b03e6 0x1124230887b09ae) (w 0x115c1e7858110f2 0x220430388831792 0x9da5d3c87f0b32 0x2acc3104c3b8b72)))))) (q (q (q (q (q (w 0x20bc13a816f047e 0x10e461d85c30412 0x1a9429b853b03e6 0x21e43058857174e) (w 0x115c1e784a10b02 0x220430388831792 0x166643f8599120a 0x104c559c089088d)) (q (w 0x215c2c088790b32 0x9d22c0c8810c16 0xf3c250853900c2 0x110c4828bc908ae) (w 0x16665dc887f0112 0x2e9e3b089b10e01 0xf6c43b83f90e01 0x21e42c083d109ae))) (q (q (w 0x2ee4230887b0892 0x166404484431887 0x311e11285108b33 0x1a7a62ac74d0e01) (w 0x16f43534c57857e 0x2245f3859898bb 0x318630588808b33 0x16662cc8c6d90ae)) (q (w 0x142c43b8c010fa5 0xf4426b887f09ee 0x1dec1e74c018b02 0x30044d68b088ef7) (w 0x14ec09f8167101e 0x142c25484a10fa6 0x21dc5e4887f079e 0x16041ef882f07b6)))) (q (q (q (w 0x103c3bd4c018b32 0x2f2443f8c010792 0x1f4a3bdc58107b6 0x50407487f10362) (w 0x1a1a600c18b031a 0x18cc1a38c6f8bc2 0x14343f8888506ee 0x14e43e9813f02ba)) (q (w 0x12ec260847101d2 0x1b8438989c51356 0xf4426b8c010dbe 0xf7c41783db10ee) (w 0x19e444385990b02 0x203c3bd867d10e2 0x1b4305885715c6 0x181c44184610886))) (q (q (w 0x12a456d477b9102 0x30062dd827695b7 0x1dec21e8c718c4a 0x2f2443f846115b6) (w 0x220c30588570b02 0x215a3bdc8810c0e 0x181c441860b18e2 0x160421b843d1102)) (q (w 0x2abe33e8aae95b7 0x31c629e80c10a6d 0xf3c28885cd1299 0x181c4418bc910fe) (w 0x1604440877b07b6 0x1d8c35c88848a23 0xddc3e985930a1e 0x203c3f88b2f0aba))))) (q (q (q (q (w 0x14e409f816702ba 0x21c428883c90942 0x31c433c867d110e 0xf4426b887f15b6) (w 0xf7c41783db10ee 0x1dec43d85990b02 0x12a44828c468a23 0x2f2443f877b0a22)) (q (w 0x22041ed86071106 0x19ec35045118b02 0xdf42a986dc8d73 0x17dc221888700da) (w 0x50c31185ed0856 0x6c440788730fe2 0x2b0428b81a5037a 0x181c4418bc90792))) (q (q (w 0x21e42c0888107b6 0x1e3c5ca46dd8a22 0x296433d823e8ef7 0x16ec13882550d4e) (w 0x220c31286230b6e 0x220430588570c0e 0x160636e85810b32 0x2802288c5111885)) (q (w 0x8942c0459981d2 0x220430388830a22 0x16060ff85c08a23 0x14ea36ec36f10c5) (w 0x280635284a90942 0x2e5a560c0910889 0x260c2904adb8942 0x27cc25d49838b26)))) (q (q (q (w 0x18c0cb49f38a4e 0xf1428c4b2f810a 0x21fc5f745158a2a 0x2e5661c88828a33) (w 0x110c222842915d9 0x2e5e041827695db 0x14625e4c1ff04e1 0xd725f7c38106fe)) (q (w 0x10b261cc361017e 0x62a621c7611362 0xf5c1e74c478286 0x193263ac99318e7) (w 0x7cc2e34c77894a 0x2a8633c8aa098f3 0x31ee33c89bd0a75 0x14e263ec37d0fd5))) (q (q (w 0x10fc223890500b6 0x117421f4c7f8826 0x320e16182a69903 0xbd43148a5705b9) (w 0x321633786750c62 0x13362668af109a5 0x171c2e481f5150d 0x19f45ba4c878b7e)) (q (w 0x2b9e0888ae696eb 0xeba547ca8f0759 0x2ec0ec49a39346 0x14f42518c4e9913) (w 0x29242224c4f8a82 0x1112645caf91493 0x2ba457c8937926e 0x246c3314ae987ba)))))))) (q (q (q (q (q (q (q (w 0x323e11c8bf8991b 0x14e2648c20705e1 0x75413c4c93885e 0x45c5744c9583ae) (w 0xf6c57c4ae98122 0x325e048827500ca 0x268a64ccbe70885 0x88c10649a385fa)) (q (w 0xb62106c5bf0b8e 0xdb41d64c9b852e 0x27ae4f58344993b 0x171a64fc4510f79) (w 0x15cc3fc4ca187b6 0x110c1f98c4e9947 0xf6c10643f3888e 0x329614b862c989f))) (q (q (w 0x11ba653ca2b11e5 0x16bc62c4ca9885e 0x24dc5984cab8b5a 0x134a49bc3db15b2) (w 0x30d2656c3ff07ee 0xbc2e346978d2e 0x18cc3314c35805a 0x19f41b04caf9236)) (q (w 0x32ce28d84d09963 0x32d61e1894f15c9 0x65a65bc27f184d 0x25b265cc167017a) (w 0x122265dc115021e 0x32fe29e8cbd8946 0x2c0914b7596ea 0x32fc2a04cc1800a)))) (q (q (q (w 0xbb408a8c88997f 0x297c3434cc385e2 0x18941fb844494bf 0x2ed463d43f788ba) (w 0x17025dac3c50ad6 0x11245904cc58b9a 0x331e0468a3e9643 0x31e2664c3d71321)) (q (w 0x175c30f4ccb87be 0x333e07c84be999b 0x2efa668c37d0ff9 0x5044014b3d967a) (w 0x164a669c8991046 0x3e458b4cd58aba 0x9c4129823e99af 0x34004883299b3))) (q (q (w 0x7541384cdb912a 0x3376006800903ae 0x9d4138805b1781 0x336e0078cda9783) (w 0x75a66fc2a706b5 0x30e45e04ce18472 0x33760078cdc99c7 0x8d4671cce306c1)) (q (w 0x24006873c99cb 0x339e40f800f103e 0x1a8434e84af0c99 0x297e52f866299d3) (w 0x8e4004800f106d 0x2962675c8a9046a 0x33b631086250862 0x33be07e8165032d))))) (q (q (q (q (w 0x19923a3c6330e8d 0xb8419a4cf18b22 0x1502170c221057a 0x1af43cb4cf38186) (w 0x33d6162835c8d7b 0x30b267bc22104e1 0x128c2434cf9871a 0x2b0e561864c99f7)) (q (w 0x192a67ac2bd19e9 0x152c4034ac39586 0x128428d4cfd8a92 0x22442a587f299ff) (w 0x340e04581969a03 0x2445734d05822e 0x8e40b68d0503ae 0x342608c89e09a0f))) (q (q (w 0x342e32d820505e5 0x34364fa866d18b1 0x72a23fc47f079d 0x5b46584d0f830a) (w 0xf342458cb29963 0x157446d4cb3878e 0x337a67eccfd0ff6 0x10b2688c35b0176)) (q (w 0x1bcc3ba474b8e96 0x344e21986028eeb 0x170a68ac69f0d3a 0x33f451b4d1783e6) (w 0x290e4d88a42946f 0x9da67ecd130d3d 0x346661a8d138412 0x11a6234846d079d)))) (q (q (q (w 0x11b6015803104ed 0x26f42c14d1b9912 0x12bc2bf842f1322 0x9dc02e823e9a3b) (w 0x347e11081e719ee 0x301a690c3850765 0x1a82691c3c508d6 0x188268ec69d1a3a)) (q (w 0xe2434e4d258b9a 0x2d9a693c67b0c8a 0x163428e85830952 0x1ecc52d458382ea) (w 0x160c4c8881a9a53 0x26f42bf88190fd6 0x191440f86250bae 0x349c33d8c2b0866))) (q (q (w 0x207c4828b668b07 0x19ec3228c2b0b06 0x2c0c34986208b07 0x176431246938bb2) (w 0x1944349881f120a 0x30ae1968d208d27 0xeac3918973187d 0xbd419683671026)) (q (w 0x176433d86710d3e 0x28b41e74c3f89ae 0x182c4064d27903e 0x18842fb8d269a57) (w 0x1a4c3288c3f0c86 0x119c50d4c3f8bb2 0x207c61f881b15d6 0x1892349c67b0d26)))))) (q (q (q (q (q (w 0x1a4c5818643124a 0x160c67385d90ca2 0x8842e04583903e 0x176433a81f30d27) (w 0x51c5344a1b8ca2 0x19145b34a6986da 0x189250dca1b19ce 0x173450d881f120a)) (q (w 0x30fe30588209607 0x347c695480d901a 0x349e41086a50ce2 0xbf43388655101d) (w 0x1dac39283ab05ea 0xcb458f4d2b8b2e 0x1a7c1b38d2b1026 0x1f3440d86431a4e))) (q (q (w 0x17dc2878aeb079e 0x112426b881f0c42 0x160c673862507f6 0x349e58185cd1436) (w 0x1a8c35282c50ce1 0x2cf2695c6450d36 0xbd423b80ed052e 0x30a43388819101e)) (q (w 0x191440886a50cf2 0x1a7c1628b1e967b 0x205c3e6881b167a 0x17dc60b850f15d6) (w 0x2c0c69386451a56 0x207c2c18a1b0b9a 0x2240478c888b07 0x286e13b82ed05e2)))) (q (q (q (w 0x19f429d4b038d4a 0xffc2ed4b3d82c6 0x34b633682271a4f 0x2122697c5d50b81) (w 0x20c221484989ce 0x7b41d04d3188c6 0xc744ec439f873e 0x15fc1ce86a28743)) (q (w 0x34d64c88ac49a67 0x1f5269bc31d05d9 0x1f4a69cc89b09ce 0x176a69dc88509ce) (w 0xc745704d3d87fa 0x137c27387de9a7f 0x1f9c27088e49a83 0x13b43ed4d439a82))) (q (q (w 0x5ac0ea4d459186 0x11dc2934d4782ce 0x350c6a288cc9a93 0x35364f0896c9a97) (w 0x1f8a3c0c7810d0d 0x7526a7c8e109c2 0xe5c1d94d51801a 0x355602e82709aa7)) (q (w 0xbb46abc0bb0551 0xe446734d5985e2 0x22464c4d5b872a 0x35566aa82769933) (w 0xbb26aec43500d5 0x357e3528d59069a 0x11dc2168b550c5d 0x3586111827696ab))))) (q (q (q (q (w 0x33b26b1c1111929 0x2445174d658bb2 0x35a60428a229acf 0xf342d785130cdd) (w 0x32226b5c3c70b66 0x35b61af83610472 0xf3a37dc6fb0e75 0xdb44bb473b8c8e)) (q (w 0x3f4081882e92ef 0x2b6e2628ada9adf 0x181234bc4af0d2d 0x195c62c46058b62) (w 0x30a632a8c2898b3 0x32ea0a8c65102a1 0x35046a24cbb8232 0x35160828d6e9a83))) (q (q (w 0x1dfa634c65118d1 0x1174666477f801e 0x342e08d8d0a999b 0x34321fdc3fb1051) (w 0x1c60a48298cae 0x30be2708c2e982b 0x2ed2576c4a915d9 0x7bc6994bb5879a)) (q (w 0x34ce0f38d649a1b 0x492593c1ef164d 0x2e2a090c121000e 0x195c65041258cae) (w 0xf6627e83d89717 0x2bb227ec6591829 0x2c6474aed920a 0x313e32b8c4e982b)))) (q (q (q (w 0x322a5dac6791769 0x51c0544c8b8122 0x323e12a86028153 0x1e635786c500f1) (w 0x1b16031852f0829 0x1c0244ac89519b5 0x51c3784a439486 0xcec1d94ca18a96)) (q (w 0x35964b9859299b7 0x35be18983930765 0x1946b8c255047d 0x9c46aa8d709ae7) (w 0x35d618983b29ae3 0x35de18c831319b9 0x9da6bcc10f1615 0x18cc5634d7b83ea))) (q (q (w 0x16bc2d886209afb 0x1d7615f875c9aff 0x27ca6c0c43b0b8d 0x360e22183d1080e) (w 0x176a6c2c0611781 0x3a6c3c5c117e6 0xddc6be4d799af2 0x362e1018d589b13)) (q (w 0x3636358872717b9 0x32525e9c9c517a5 0x19c26c7c10f022a 0x22439e4d91859a) (w 0x23c53d4d93811e 0x19c416182ee9b2b 0x19646484d978caa 0x3400787689923))))))) (q (q (q (q (q (q (w 0x65a6ccc8f30012 0x10b44614d9b821e 0x7cc6c34d9d91a2 0x368631988ce9b3f) (w 0x13422c8c5910ccd 0x2e408e4da3894a 0x1e344c086889b4b 0x119423081c29303)) (q (w 0xe041bf8cdc9b4f 0x36ae5488d3e9b53 0x33a26d6c10d1349 0x2b0c6294ce98cf6) (w 0x18cc47b4c538bf2 0x18cc4c448f791e6 0x24006800f0ed2 0x3c0ed48f791ee))) (q (q (w 0x16b62d68009001a 0x1dfa6d7c2071b0d 0x3c0ea4db1853a 0x193a6dac00d1b67) (w 0x18cc4804db7894a 0x20142a988d89b73 0x129c25282d09b77 0x36fe19683b29b7b)) (q (w 0x30e41b0806302e5 0x370e69d88769b83 0x33ce0b78cf306bd 0x192249ac08f1269) (w 0x358433b46498956 0xe1c14e835a8cef 0x8046d882ee853b 0x19ec34e42018062)))) (q (q (q (w 0x206a561cac31b8b 0x139c2164dc78b3e 0x33f667e8dc49b93 0x33f26e5ccf51859) (w 0x4bc3264cfd8cf6 0x4be67e867b1586 0x3702561ccfd0592 0x143408f4dc18a5e)) (q (w 0x81413c4dcd89f2 0x1a9405c82ee9b9f 0x3746151835d06b6 0xbb26e9c1131349) (w 0x375e32c8dd5840e 0xbbc17882031b61 0x17646d54dd98cb2 0x37760b78bc09bb7))) (q (q (w 0xc0c27380ed150d 0x377e0488276950f 0x1a944354de1840e 0x1e063c0862a90d7) (w 0x378e33d838906bd 0x379608781150f9d 0x1f84006800f0f9d 0x1a7a6f3c7e10012)) (q (w 0x19e458a8de98cf2 0x34004876c962b 0x75a6f5c8eb001e 0x1db26f6c00f0012) (w 0x20ae4158def8c16 0x1fea6f8c29f05d9 0x182c6f54df38282 0x37de33d835c9beb))))) (q (q (q (q (w 0x2e726fcc5cd1821 0x75c6f5860b04e2 0x3c006800903aa 0xe4c1cb865d194e) (w 0x1b825cec6510766 0x1a5431047858f0a 0xecc2ec86510ce2 0x53c6f94b9d973a)) (q (w 0x9c43058bae9be7 0x246f581d503ae 0x16c42fc800d001e 0x2ebe5ce832d064e) (w 0x9c26fbc3851bed 0x34926fdc1f50456 0xb5443b4baf975e 0x39c3ed4dfd8fb6))) (q (q (w 0x7cc6084dff81f2 0x30441898df49823 0x182c46a4c118046 0x3c00488449beb) (w 0x1a4c6084e01801a 0x1c0443b469383e6 0x21e42df8c5907a2 0x26c43b5870d1936)) (q (w 0x2232608c5970ec2 0x1c3416e80ed18b2 0x1f5443885970ed6 0x30460f982f51822) (w 0x3044701cc591a95 0x9d2608c1f503e6 0x3816002802d047e 0x31641e887011185)))) (q (q (q (w 0x1c2c3a68e030b7e 0x2244468887b1936 0x33740fa83251822 0x1a4c6bb8d1f1ae2) (w 0x16c417a81f30d4a 0x51c0a787ea8d27 0x35de0a187f29823 0x1f5440880e91119)) (q (w 0x1f4c07488769c07 0x11843494e079bfe 0x18842fc86250892 0x1a4e33c867b175e) (w 0x3802704c6910c41 0x38241d948df91be 0x182c47d46938d26 0x382623286249c03))) (q (q (w 0x312a705c0f905b9 0xa041d64e0d8282 0x383e17e83aa8503 0xd0c1a280510465) (w 0x384e30388e29c23 0x1d543c64e1591c2 0x329623b8ca49c2f 0x1fe470cc5731bd1)) (q (w 0x22b270dc8cf1182 0x2602141cacf0506 0x2bba4c0c37d0aa6 0x24240c44acf83da) (w 0x21dc7038bb695df 0x232430388ca9c3b 0x62a710c5f91c3f 0x38960a78e2380e6)))))) (q (q (q (q (q (w 0x1cc2713c073102d 0xde45c84e298aaa 0x38ae12b8ce29723 0x38b62ac85550e65) (w 0xd7a714c5591c51 0x7740fd4e2f8542 0xa5c64d80211c22 0x776388899b1512)) (q (w 0x361a708c02103f5 0x1ada718c5c11ac2 0x25b2719c30105f2 0x53c4604e3582b6) (w 0x38e637981fa9c6f 0x356271dc0210d62 0x1ec5114e3d9be2 0x288e044827480f7))) (q (q (w 0x9da71fc08f04ed 0x2bc2102c08f040a 0x1eac3a14e418826 0x13a427585490ab2) (w 0xeac4318a530e3a 0x390e20984428e87 0x52c3544e4580fa 0x39262e68b1e9c8f)) (q (w 0x34ba725c50d0ce5 0x5043fc4d2f83fe 0x349412a8cec9c9b 0x394646589f91c9f) (w 0x772729c70d1935 0x14435986f50df2 0x1d1431c847a83bb 0x53c35a862b0c5e)))) (q (q (q (w 0xd1407780f50bce 0x1c443d58a890686 0xdbc1d5871d1336 0x2eb44dc447b852e) (w 0x20ec459847b0df3 0x223446488771142 0x11ec4644745902e 0x205c43b883b1166)) (q (w 0xd4223447b9142 0x19d44a6850e9cab 0x232430388cb13f2 0x26e417a86a5118e) (w 0x223423d82fd0fb6 0x11ee3a288771142 0xd14071813f13d1 0xa5c4cd87111512))) (q (q (w 0x2ac01081dc8e8b 0x2a2464d83450686 0xeac38e899b0e22 0x1dd42e54021852e) (w 0x7d416f40ab83f6 0xeac3a2871c83bb 0x271a3a2c36f0b97 0x1a0446486071ca2)) (q (w 0x21dc45087451372 0x20f223dc88d08f6 0x1b45a74745872a 0x395e0c583470eeb) (w 0x395a72cc1f504e1 0x89272dc45f0d7e 0x181c4644e5d88c2 0x8ac0fa8a829cbf))))) (q (q (q (q (w 0x322541c27504ee 0x18e431d841d0146 0x1a2c0bd818907d6 0x1b8c2ca85930d12) (w 0x1c5c3b587a90db2 0x5042ae83451cb6 0x22cc09481af0ff2 0x159462f40c9918a)) (q (w 0xe443a246398792 0xecc4668d330386 0x20c58b82f50606 0x1f6c7038a8300da) (w 0x205c34088c30192 0x181c4658877052e 0x179c14a40c99192 0x17b46d087810d0e))) (q (q (w 0x118472e8623119a 0x232430388cb0192 0x223443b82970d02 0x23346a580388193) (w 0x9d43548e510d62 0x12c03881490d9e 0x38743de870b00da 0x6dc0d98a891bfa)) (q (w 0x232430383b305ea 0x1fe40d787db1c0e 0xd9c1bb837506e2 0x20ec46288b30192) (w 0x21dc14b88170d02 0x326a01cc47b111a 0x25cc38485930256 0x7d41a187170e2a)))) (q (q (w 0x9d413b8a830456 0x1f6c2ae83770122 0x6740d188c30ff2 0x21dc44682970356) (w 0x383a01cc03908f6 0x1f6c70382fd154e 0x3d435440c990ee 0x6c1f587288257)) (q (w 0x107c023849f0146 0x6242c985950d12 0x1e7c0be817b0316 0x1c4436c86e312e6) (w 0x5042ae83450e2e 0x1b86ee 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(13,2535548817783202240660741470543901),(16,2150098845719521178904432587685922),(17,1425454),(20,109413823348873),(27,1067478470241165512),(28,7896044233145682206806),(41,262472608174237058549099806754),(60,163421989087055435124835434502),(61,102816082436235),(63,96218408689799),(84,7159938205905548295122350609023005),(85,33853797089749560520400902),(100,529893348547132766998086696991),(105,9335178537559492624589),(108,16174940329),(111,534854176828931903333271257224),(117,136903694557337),(121,819750800968704143),(144,963870386419859607),(146,14497276114),(149,963137299869344482792256454666),(150,25942769225122153660684405521167855167062856146970),(151,76473708756653132450529452),(168,16711958729),(172,132505581256909),(233,23757406307),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(238,1396207697397170198),(239,14905419600110310195234),(240,92918531571846),(241,95117554827398),(242,99515601338502),(249,227),(253,1324083581899038726),(256,609135415000036175628993880199),(258,12282355847),(262,9076816006644751515782),(270,1026942225639629000),(274,16712081616),(280,9150422825756194070571),(281,10994736874783114616842),(285,102266259734699),(286,95669055742090),(287,102266125508746),(296,9335174032858675609781),(317,122105197422654854925770786),(318,1126002723327918234),(320,1441214007528095791),(321,8855301942176215605295),(323,123616834470152191827386402),(327,2271877479334687806636249575604240),(329,16616688732438838669006218255830958086),(333,11289668611578937106450),(334,6899906541816393212058),(338,102266796671155),(339,100067639189650),(340,102266662445202),(341,102266796662930),(343,16980582619),(346,6715331001493094449206),(347,14020966716625669070901),(352,8265123215508995563547),(362,2066283061724846432270),(368,1116998273120755879),(391,135253957615782),(411,1116998273120780440),(413,1116994424628682904),(463,1135012671898730652),(464,1121502422638190765),(479,135255098318983),(480,14794739153262386675778),(489,179225227747334),(492,136903829151945),(505,9224398977979896774798),(507,16174882958),(508,188572754444368),(509,14631510217),(518,1486246156249423882),(520,1026937276897755275),(529,157786428899416),(530,124523344331401877609070604),(534,1540281106246066198),(556,125358554357905),(559,3547423),(564,1026944424327389329),(565,1085492869623087313),(566,11745288327),(575,8412683687543608770707),(588,9076811512392046551190),(614,9076770979995400331402),(615,72846340947973834312122568),(635,1026944424662982860),(638,102266863607943),(639,1026940026482163865),(642,9335178535360402260172),(643,135255500832903),(645,1026944424662892697),(647,1121521666105114777),(648,14564114486),(650,1117015867454570648),(652,819754099772031030),(687,2515266406971510306941989988876316),(699,1026944424931295389),(703,1139536064882999453),(704,1108013066850001065),(705,9335174030106943537182),(706,1135030266232520860),(707,1139544861244612796),(708,120410953351373),(712,4464580493531446706232),(716,3247018808625449869326),(721,1621353595046060072),(722,9334921798841869369497),(726,124806650757288),(730,128108339781774),(741,52896370965522431118606391),(749,1117024664621220008),(753,8458680984928513353349666960007250),(760,136905372655821),(767,138554573168844),(768,138554573168812),(769,131957301805228),(770,138554371711148),(774,213862528663598),(780,113650833504979999760326712),(796,1126023616599343309),(800,13724936103172250435636),(804,138555110105305),(805,138555110105268),(806,136355885252788),(807,138554908508340),(827,75264635254997322713866382),(841,1139548710609158337),(843,16443482301),(852,14351864145614343323654),(853,1860017436120989718),(854,14499438098204019736582),(855,14647012050793696149510),(856,14315123789751604543522),(857,14942159955973048975366),(858,123615100291544634567647238),(859,15089887040847405711394),(860,1139540462862303419),(861,626473226929687871399392805064),(862,207264452149328),(863,3547451),(864,1860019085455581206),(866,121509726740635),(870,3449113),(871,3514649),(872,3547417),(874,3579082729845963309078),(875,3416349),(876,3514653),(877,3547421),(878,4612231002365173915704),(881,3514655),(882,8855419025868775497821),(883,14499591230488700059682),(884,2150183021712667094620374800023562),(885,14794739135668052885538),(886,14499591248083033849922),(887,222108865871918),(888,3579082731499056455706),(889,3186983),(891,118761685508231),(892,9224335912740363878457),(893,2711851),(894,3383599),(895,1108004270019051655),(896,1540281106246066246),(898,1445687919737495574),(900,3449143),(902,3547447),(903,11548112178695171801122),(904,3383611),(905,3416379),(908,13872496542762679066649),(909,80273610948675),(914,3547457),(915,3187043),(916,2028448957264014187361744988487686),(917,3187015),(918,14647165200672710262850),(919,3285347),(920,14942313105852063088706),(921,15052993570294320398402),(922,3318105),(924,16617053857906804222948496783695994914),(925,9335156008563756302517),(926,711649014735487006),(929,170161290386912610237977455285102453424184),(931,4612231004015582208029),(933,3579082731499056455702),(934,3514711),(936,1080944184179867760),(937,3383643),(938,2842911),(939,8265136760399987286172),(940,3514715),(942,851281496925184150),(943,702641815480746012),(947,7121285487298574753916),(948,1116972981198831736),(950,80273610948714),(951,9113533846158822236303),(954,11744403471),(957,124528251687765581784162329),(958,1292566082363998234),(959,1026919683100868776),(961,3416435),(962,3039519),(966,12765709898993713274909),(969,13288718417),(970,1441187618846343197),(973,4464503924087350042638),(974,132505983910093),(976,4612231004564197179448),(977,1067467474655035534),(978,14057504466034205032536),(981,3383667),(985,95669055742107),(986,1558296054712688714),(999,684627416971264024),(1014,9224214307853307166858),(1015,66499000716595771439530130),(1029,981904030208016530),(1030,11678236702),(1044,1121520566459113619),(1045,95667310641286),(1047,819735405792378934),(1049,837749804301860922),(1051,864771402066083904),(1052,3394610782210705539086),(1054,963869287847886934),(1056,707150362641645626),(1058,1008886590141939808),(1060,4464634531228745654297),(1062,14020088496555785945139),(1064,10551947485560401289245),(1066,1135006073687965820),(1068,27808651550416138681237526),(1073,4612231002365173923896),(1074,3394610784962370650134),(1075,74357276771478596784210064),(1076,3357703786013183385614),(1077,1130540411842740422),(1078,117661972979891),(1079,9187586561773535764649),(1098,837768498281513018),(1135,1008905284121591904),(1147,9298276004824792498293),(1154,125359158403281),(1155,13557637262),(1156,3383583),(1157,2629919),(1158,176473696845846),(1159,9150593972441799458873),(1160,157784281153584),(1161,9150666047626010296409),(1162,1288079525166702614),(1163,112713499271313),(1164,157784281120816),(1165,3449209),(1166,3088705),(1167,1445722008624889912),(1168,8264979067335235330075),(1169,188568324718606),(1170,132506453704913),(1171,1139543211977171160),(1172,4464634536726706651192),(1173,2892063),(1174,3088695),(1175,2892091),(1176,11437508292489815449622),(1177,74962477695180543993905350),(1178,13557424263),(1179,1108010867088343182),(1180,1026940026280788110),(1181,10551947485560669921311),(1182,8855139778499468304443),(1183,13959225359),(1184,1585329197751664657),(1185,1288079525166702606),(1186,119860122828886),(1187,123708346867854),(1188,968374535870169230),(1189,11437526296992653131814),(1190,16175136973),(1191,1108003719860527254),(1192,1288059732078305294),(1193,1139548161054187691),(1194,2629947),(1195,8154325639884241059904),(1196,12876277769596593307714),(1197,1108013066850066607),(1198,68311392898444385069744174),(1199,16778977463),(1200,2398346971950243561486),(1201,74962477695180543994044614),(1202,1121528813668958412),(1203,4612172460519632535612),(1204,1139513522008596634),(1205,2048215),(1206,963850593868234838),(1207,819742552952848430),(1208,1855549573910167608),(1209,3514721),(1210,176478126538832),(1211,29319845686888028321480733),(1212,1896046233139855382),(1213,3579082725447916797974),(1214,37782916774043986845720624),(1215,4612231004014441267229),(1216,37783211917454912755327005),(1217,3579082731499056414794),(1218,2842939),(1219,2580767),(1220,1134987379708313724),(1221,9150404751430072582169),(1222,1026944424931451089),(1223,14430109898),(1224,1139536065151606984),(1225,139102919434394),(1226,3579082729848245289008),(1227,8264857497636577525856),(1228,125359426797777),(1229,3383607),(1230,36574286156372784414244886),(1231,4464634531777360658488),(1232,2629943),(1233,2398324453952576495638),(1234,968375087236792470),(1235,2810167),(1236,1292563883072208918),(1237,3449175),(1238,2810143),(1239,3247018808627060531226),(1240,3383639),(1241,3088727),(1242,2547999),(1243,1292563332980850710),(1244,9150548936445525671993),(1245,1107986125593895062),(1246,1139536064883155144),(1247,1396148323769171990),(1248,9150593984536427307062),(1249,2892119),(1250,3416445),(1251,11745443999),(1252,14315123807345938333762),(1253,9150548918297141125175),(1254,139105000005820),(1255,1108003720128569491),(1256,96218677297291),(1257,102816082608267),(1258,16980558011),(1259,9113682484737734762638),(1260,106115422945453),(1261,9335178507319298637978),(1262,1139516821147566234),(1263,67706745750898610778406958),(1264,7932924192900087103622),(1265,788217356300238987),(1266,842269348257251467),(1267,119861197537484),(1268,96217939001494),(1269,18136064262251954405949466),(1270,1414163272303042586),(1271,16980558043),(1272,3416411),(1273,27506309415048039130251290),(1274,14497276051),(1275,1558296054712688666),(1276,1121524414682103894),(1277,9187582063123053093072),(1278,9261107784999770939422),(1279,7674737343057508827270),(1280,1112509519048122522),(1281,132506252296263),(1282,4464634540575601393744),(1283,10604126238),(1284,16107421726),(1285,100617059385486),(1286,914331341415366795),(1287,114361491644555),(1288,1134992872366907451),(1289,842269348726947979),(1290,9261130318940826394688),(1291,12482723887),(1292,12483674170),(1293,1107986675685253286),(1294,1134992875118403645),(1295,1085491216999882918),(1296,2398328957551734079502),(1297,11745443979),(1298,12550791307),(1299,9076770979996406825107),(1300,132505648308360),(1301,136905708314808),(1302,16175014089),(1303,1966254),(1304,4612231007314788417596),(1305,15033172015),(1306,15033811040),(1307,1135030266030686301),(1308,136904365760681),(1309,1080987070167130256),(1310,1693422187488935992),(1311,13959807111),(1312,94905289007684416478355482),(1313,37783396384898949862441016),(1314,1441187618644942865),(1315,3039547),(1316,981896332485705866),(1317,1135039609665061033),(1318,1116998273120780461),(1319,1711436585998450748),(1320,209461327659064),(1321,4612208486566060326968),(1322,37783211917445566571151389),(1323,3039543),(1324,138554371571884),(1325,1126002723596443802),(1326,1112491924714332314),(1327,37783396497499936803749944),(1328,37783396497499936804012088),(1329,102816082665614),(1330,1445688469694595098),(1331,2398346977999235465242),(1332,3357600187830269042717),(1333,9298280544712330510548),(1334,2028404384168011861222355525255174),(1335,1693481561117065272),(1336,1693419986251063352),(1337,9335178537559157080281),(1338,1135043456143368222),(1339,16576872534),(1340,1116998267818156087),(1341,114359343890567),(1342,1666400589724663858),(1343,13651153631024446398519),(1344,1414163272303042602),(1346,1400686011545747512),(1347,4464580488031405129753),(1348,1396148323836420118),(1349,4611978784842518552598),(1350,1116976274834137143),(1351,2398346977998698528794),(1352,76171514222283411609288884),(1353,132505581207753),(1354,9150593954294085918775),(1355,1441218405574565936),(1356,1589837195895308344),(1357,96216797241383),(1358,849303340732224389175256293432),(1359,7084261359569871495198),(1360,9335079442422691348680),(1361,9224358443384227455123),(1362,136355885293748),(1364,68916704763853643288092819),(1365,16779255991),(1366,1139548157295632477),(1367,990912328639144083),(1368,1139548160517701813),(1369,111063963394187),(1370,103915594293390),(1371,788221204657979531),(1372,136904366031017),(1373,134704537428114),(1374,106115490046121),(1375,132504641650830),(1376,114362498277535),(1377,76473708756653132450570412),(1378,132506252443864),(1379,4612208489316382900253),(1380,13873037025297109286968),(1381,9335178535359059861691),(1382,1080959577744744497),(1383,1116998273120706712),(1384,9150449786876590481433),(1385,74357350635025433552846998),(1386,1108009217821319318),(1387,8080624275417260540046),(1388,14430060686),(1389,119861331779735),(1390,7084252354570109820987),(1391,12765561280206010277917),(1392,1121523865061097655),(1393,114362766712991),(1394,981902930227069129),(1395,986406526565638286),(1396,9076825023189385207943),(1397,1121521666642092236),(1398,125359158403214),(1399,227051231723542),(1400,116009685147786),(1401,1026944424931451080),(1402,16510574779),(1403,13872496542762007986201),(1404,111063963394207),(1405,132506252296390),(1406,119311374639250),(1407,8043744272225300602907),(1408,14429675667),(1409,1130504673822105766),(1410,6715398548333900587023),(1411,1126020317460406426),(1412,1288077324264357913),(1413,9076626847213997441171),(1414,3394610777814538117142),(1415,1292566082363932698),(1416,9297978754048064987190),(1417,9187586557925178097814),(1418,1139544860909068461),(1419,2066283061724846407694),(1420,1441220604597829661),(1421,9224358428539813773471),(1422,3579064714900986707990),(1423,136905574121656),(1424,16174096465),(1425,113647919311233919278915609),(1426,8412526041763226640530),(1427,1085495068109471917),(1428,3579064711049407315990),(1429,3579064711049407315982),(1430,1288061931101593622),(1431,914326942295179403),(1432,14430126230),(1433,7674737343058112921744),(1434,13959913611),(1435,3579082731499056414746),(1436,4280086028447740739658),(1437,32039338462675541940060166),(1438,990912328639144093),(1439,1292563883072307222),(1440,2066283061724846440470),(1441,3247018815222519611406),(1442,1108018014652391593),(1443,238053864235030),(1444,193528073035868),(1445,3579060207452397428761),(1446,68008497531913405362946182),(1447,11745214507),(1448,13556654151),(1449,13960298631),(1450,3615971714397513334806),(1451,1288077325875011610),(1452,130307229155533),(1453,10588976081698453446681),(1454,9076748444953826705555),(1455,119860727742662),(1456,1108013066850066601),(1457,16175169705),(1458,9076825023187707347079),(1459,136905574195416),(1460,15101206702),(1461,12765561280205473407007),(1462,1540340479873966102),(1463,1116992771535577142),(1464,4464548965583463874585),(1465,1441220608355999797),(1466,619036216227430331883967365259),(1467,11437373169657520209951),(1468,73752592536779443454320793),(1469,207262304403512),(1470,9335178537559157080276),(1471,117269494144196338226946082),(1472,12953518141),(1473,9224241334399142174874),(1474,128106058186921),(1475,1693481561117065304),(1476,193528073035864),(1477,15168364710),(1478,136905372827856),(1479,1012721393541574235948121702410),(1480,123617277192009961460531234),(1481,1022417731398590602),(1482,131953610571830),(1483,11745411217),(1484,4611978784841981575194),(1485,4464580488581832179760),(1486,1139547611097211064),(1487,8412728726288929980573),(1488,132506990542953),(1489,1107986123713880115),(1490,12952510521),(1491,1589820702147141702),(1492,1441187618846318617),(1493,1693422187489067096),(1494,2048249),(1495,139104932995265),(1496,1292583676697788442),(1497,1666400589724794962),(1498,1139531116543705242),(1499,2176968032515510190102),(1500,16107618358),(1501,9224218816399394660499),(1502,135255097679911),(1503,12618009843415447429145),(1504,96218677207186),(1505,1288140557390176282),(1506,2048183),(1507,277330306792363168098576302114),(1508,11745444009),(1509,931024605758134528723592339478),(1510,113652309244507547402698824),(1511,9076770979996205572249),(1512,1288077325875011598),(1513,15385147573955225018460),(1514,9076779987745552105670),(1515,1108018014652539078),(1516,132506319511753),(1517,3579078226249758515226),(1518,1666526483470696498),(1519,16712081606),(1520,132506990485703),(1521,16175169737),(1522,4612208489316382892061),(1523,111612175433867),(1524,837765749502427274),(1525,986375739837407374),(1526,1819479540909793286),(1527,7121294495598012334134),(1528,3579082729848245289016),(1529,135255098466470),(1530,132506990739537),(1531,118761685434503),(1532,9224214310052061986962),(1533,9224218816400468451467),(1534,14757656497436332810258),(1535,9224362949183683592394),(1536,128106460733582),(1537,1126015917870137491),(1538,119861264703689),(1539,16174940361),(1540,1026942225773822109),(1541,75264524164657480039145532),(1542,136902151209143),(1543,4612172460518827057181),(1544,711654509138894875),(1545,9076635854412245549202),(1546,9224214310052397531275),(1547,1121521666105204940),(1548,13960265743),(1549,118761685704839),(1550,9530122311),(1551,9298280541963283046616),(1552,1441220604597854264),(1553,203421664428114),(1554,135805323829418),(1555,1441220604597854256),(1556,1139547610493149365),(1557,1139547607875936425),(1558,9224218816401273946282),(1559,3579060207452397232153),(1560,16779256023),(1561,9076640358011872919699),(1562,135255097991303),(1563,57491260978446982670728657867993333766),(1564,1126003273486385299),(1565,135805323829390),(1566,11585037204685372932122),(1567,10603585566),(1568,16175169617),(1569,1589820702147141654),(1570,75264524164657480039145531),(1571,1288079523287638030),(1572,9335178535360200933549),(1573,1288059732078313497),(1574,235851754438736),(1575,1017931725500956806),(1576,9187586568370605449369),(1577,76473782579687361432944813),(1578,1932094273827299398),(1579,9335178535359059763379),(1580,15571108055),(1581,1585333595798167632),(1582,16778846375),(1584,12214255663),(1585,1126020867820273869),(1586,12619041168280206852168),(1587,114362766680203),(1588,136905372745943),(1589,8117553796212673691791),(1590,12215238710),(1591,14020088509751536091179),(1592,1126020867820175507),(1593,125358554316999),(1594,9335079442422825541786),(1595,136355885244596),(1596,16510402726),(1597,9335079442422691332250),(1598,5829873757557927419934),(1599,8412701705241055772811),(1600,132504708784326),(1601,134702389682322),(1602,5050929127934261315144297748938774),(1603,609134810942670958924904456214),(1604,98416425255046),(1605,981893582163271818),(1606,1896081971361939512),(1607,131957301805227),(1608,101167352111254),(1609,8080619775119255486618),(1610,788210208669253766),(1611,118209245339787),(1612,13960077451),(1613,1396148323836420134),(1614,1441187618846277661),(1615,7895855044022946676817),(1616,3579078226250094305309),(1617,9335047917225567240220),(1618,13651113082135461191735),(1619,135255299653752),(1620,8855446083207178027152),(1621,16510656727),(1622,1108013615867830422),(1623,1896084170720739384),(1624,986391685037899935),(1625,5030646717424210968419637287633042),(1626,1108005369530622102),(1627,11806479192865622056977),(1628,986404327542382734),(1629,824246153117778006),(1630,121510397894802),(1631,9224358442834471370898),(1632,963870386017198219),(1633,9076626847212990881930),(1634,1121531563320557734),(1635,13959946375),(1636,1139536065151606983),(1637,16510140551),(1638,136905372827849),(1639,12617969311018801094687),(1640,8264843975289668640829),(1641,8855274911783164182555),(1642,1585335794821431325),(1643,3209985700644520189966),(1644,851282595899818122),(1645,9150454358654328348824),(1646,1026919682832433320),(1647,56826413423925238221193362),(1648,842269349062525062),(1649,1126003273486426282),(1650,1126003273486426285),(1651,810742502202261534),(1652,9335169523759611076788),(1653,58035339234529919429312576),(1654,138554640236716),(1655,842260551761551502),(1656,4464634536726975152184),(1657,9224358436236462350483),(1658,1126002723596443818),(1659,101716571013289),(1660,76473782304935348033396906),(1661,995415378779332754),(1662,9335151511560124850348),(1663,9150593986187641815192),(1664,8264979100320718872634),(1665,788217356300238983),(1666,968370137823658119),(1667,8080642281020750913695),(1668,7932924197847889428614),(1669,968374537145409671),(1670,9335151509361906786461),(1671,4543804502870635753196970512089228),(1672,56826413423925238221193367),(1673,11745214599),(1674,9335178535360401997996),(1675,15570878630),(1676,135255098253447),(1677,98418035974282),(1678,76473782525637020488368316),(1679,102266997956777),(1680,139101174456504),(1681,132506453811401),(1682,16712081644),(1683,1117024664621359272),(1684,75564763641463339335647403),(1685,9335174027362191507637),(1686,131957033476281),(1687,1121531562313506985),(1688,123708615549073),(1689,138555177181353),(1690,9335137994166656237768),(1691,9187586540330844307622),(1692,9150422813659485626426),(1693,9150404799260976144438),(1694,1117024664621293736),(1695,1121523865061171383),(1696,1008923974476701785),(1697,1117015863091470423),(1698,716156463526002742),(1699,986380138286637190),(1700,1558295504688332826),(1701,1117015867252736089),(1702,6752183951195412414550),(1703,1008889886528970839),(1704,68915413320611904489668742),(1705,139101174431917),(1706,11745411211),(1707,102266662445207),(1708,9076635854963142459558),(1709,7121294485151041167390),(1710,1067447679351627914),(1711,9261116806499120087206),(1712,128104850071694),(1713,64986219880867479893917830),(1714,235851754471512),(1715,16107430031),(1716,102816082550923),(1717,9187586560124805365912),(1718,75564800543955386132258950),(1719,139101174423733),(1720,130304611573926),(1721,130305752514731),(1722,106115490046133),(1723,6862891406993494630427),(1724,609135414889351201539526746259),(1725,11745214503),(1726,4612231007314519752733),(1727,1974501),(1728,1108009767174193295),(1729,515043205641529215043431448602),(1730,96217670500491),(1731,9150693078024834056358),(1732,4612231007314519744541),(1733,9076635854963142459561),(1734,7504778787480456067901345979760674),(1735,6752296548333794738314),(1736,9187586561771723751605),(1737,788216806007496734),(1738,114360954577031),(1739,9187523484988258820246),(1740,1116991675178483832),(1741,824246153319178382),(1742,103371422700298189270614038),(1743,1117027963625603238),(1744,1135024761962668118),(1745,9076901584935491117206),(1746,6715326496793754263686),(1747,1085482419765870744),(1748,8412584596256037658792),(1749,623997044508945694709155029172),(1750,968375087236792473),(1751,74962477695179441596391592),(1752,8412557571359201657000),(1753,68915413320611904489603206),(1754,8412526040113757872262),(1755,138554908500148),(1756,1135039055613829232),(1757,9150566931049000927325),(1758,7859263338288086687922),(1759,136902151209129),(1760,5071149631770203907549063053279387),(1761,9150548930945954291766),(1762,1139544861982556347),(1763,8117540284311528013854),(1764,12618117932005862875158),(1765,9224218816401475289258),(1766,75263934283211826116313222),(1767,824254950485901447),(1768,6936818046012461760659),(1769,968375087236792467),(1770,1107986675685277871),(1771,101167352135855),(1772,8412557571909225906326),(1773,5111783788617615172450724770906281),(1774,986391134476779675),(1775,11745411231),(1776,12282355871),(1777,1139513522210095258),(1778,6752224486891466080280),(1779,810742502202212376),(1780,1139544860909068476),(1781,98967590600810),(1782,8412526040113959207050),(1783,80273610948655),(1784,9076626847213997572243),(1785,981870484633411611),(1786,14630469679),(1787,1139516821147631786),(1788,75264709154586698450321576),(1789,11744403495),(1791,963853886832238615),(1792,16643981359),(1793,7896044219949998620695),(1794,837765749502435463),(1795,963870386016215063),(1796,16175136913),(1797,11437373169657520111647),(1798,10551803352778528759833),(1799,1441187618913443865),(1800,1324083581899038743),(1801,131956428595296),(1802,16107962464),(1803,10588994098295986184221),(1804,1139544860841705629),(1805,73752371049700833052246044),(1806,529893348547132763699283222554),(1807,16107880534),(1808,1139541012215341142),(1809,1288055334031802385),(1810,10551947470166701629457),(1811,7895918079570966880271),(1812,122408351372412926619615298),(1813,9224439492782545281194),(1814,123315045737123898500644930),(1815,9224218816401206624403),(1816,74962477695179441059446926),(1817,123617129618052973334986786),(1818,64684431138816591129526358),(1819,8043744233740581462043),(1820,1751925546499235846),(1821,247603725590029680316829155351),(1822,9076635854963142344851),(1823,11745411207),(1824,986404330495336599),(1825,120410483048587),(1826,120410483073163),(1827,963137300016918435382201303046),(1828,136905574195384),(1829,9187586568371209437337),(1830,7895909072372517560347),(1831,1135044011470160043),(1833,1950091078002991142),(1834,111061882749063),(1835,94911229165521476176306202),(1836,11745443879),(1837,15975668530756570046490),(1838,16712081633),(1839,14362222678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521488,get4 s2521488 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521488 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xafc051c2bd0765 0xe6c1ce883c82f7 0x24243888e56852b 0x1a845f1857e883f) (w 0x35c231dc5f908f7 0x231c23d874583fe 0x1e065f189bc88f7 0x2b7a541c9990b3d)) (q (w 0x1be40104aa78a96 0x228441d88b30c0e 0x1254320402190ee 0x2a2410a8e3a892b) (w 0x23344dc86631296 0x21dc14b883b118a 0x1906450836906d6 0x386c31d86451079))) (q (q (w 0x326c14a88cb1372 0x19e40fa81ff0042 0x53c11588c104e2 0x266c388841f0686) (w 0xa5c467825b118e 0xa52010c17510ee 0x107e34f869b0e8a 0x19c4464860713f1)) (q (w 0x188220fc41f0d4a 0xa5614a86950bb2 0xa5431d847b1079 0x349214ac645118e) (w 0x232c14ac2950d1a 0x26e420f847b9cbe 0x8438e83ab05ea 0x228401c88cf111a)))) (q (q (q (w 0xbd406b82d08043 0x7d40ff8c9b107a 0x22343518e211ae2 0x18c423d864081af) (w 0x1c844cd891b01ae 0xe4467825b0e3a 0x107e1b3888d10ee 0x53c4a187750691)) (q (w 0x1c1c46086e30e26 0x1a7c06b86790e16 0x189206bc88d052e 0x191c1e785cf08ba) (w 0x231c3a285f7107a 0x233c7108e1f08f7 0x151c2ca463b8072 0x13ac0ef89730e62))) (q (q (w 0x198c49482890f2e 0xebc46187bd091e 0x118423289250b92 0x188446689b90892) (w 0x181c46582950c46 0x1a8433c88c91182 0x107c06b86310c76 0x20ec46388c51166)) (q (w 0xd9c43b8039119e 0x2284010836906d6 0x392206bc817111a 0x181c4658d250d1a) (w 0x17e441e42959192 0x26e414a8bac883f 0x233c1d5829585ea 0xd14388871d0072))))) (q (q (q (q (w 0xdb40a08877052e 0x18ee44688a10ff2 0x18ea06bc81701ae 0x3572010c8170042) (w 0xb0c0c286a3035a 0x2c05f80b503da 0xdb43fc82ab054a 0x223406b802106ce)) (q (w 0x864508039119e 0x35e43b82971119 0x180a064c0c9102d 0x4fc29f842b08f6) (w 0x230433c8e211c3a 0x233c38586e3122a 0x18c431684710072 0x381c54487070f06))) (q (q (w 0x1a7c350888d10ee 0x1b8c48a88c10cf2 0x3241b38a890e16 0x843ed8e0705fa) (w 0xe44678877111a 0x8606b88171142 0x32624884170e51 0x165407780f5009e)) (q (w 0x250c5b585230b26 0x1b8c3ac8973122a 0x230c0a783450e2e 0x15fc2be88c107c6) (w 0x231c46288b30ae6 0x11ee2a188171076 0x1aa229fc14114c9 0x62c07780f5008e)))) (q (q (q (w 0x9343588141165a 0x1c5c36c86e302fa 0xeac17d82f7068a 0x20ec46288b3075a) (w 0x5042a188a110ee 0x21dc23d87f90a7e 0x1340644047902e 0x164c2ca80ef01ea)) (q (w 0x62c1a48b6b0a46 0x1c443a989730312 0x53c38e87231212 0xd244c28b6a8193) (w 0x3d4354804d009e 0x53c0c4818b01de 0x164c23a84ee849b 0x24244f887610a46))) (q (q (w 0x77c39a824d0dbe 0x22cc17f82fb0d62 0x4a443b883b118a 0x11ee450814f07c6) (w 0x1ac414481ad0f79 0x20ec46288b3049a 0x1cfc1448452849b 0x1ccc37681df050e)) (q (w 0x165424884170e62 0x1d845b585230b26 0x93436f890913e2 0x53c064847b075e) (w 0x15f446083e31186 0xda43fc85730afe 0x22cc023836b06da 0x21dc41d88c7118a)))))) (q (q (q (q (q (w 0x11e2a188171142 0x164c1b584910e71 0xebc20b852305ae 0x1c243b08e0f1752) (w 0x2424064897b13e2 0x245458686df0dc2 0x23041f188c3029e 0x22cc2b9857f0afa)) (q (w 0x150c41d88c7118a 0x1df470640c985fa 0x3243fc836d0282 0x8402387db1c0e) (w 0x233c43b888d01ae 0x8640b88a10072 0x112459140478332 0x1e3c4a085971196))) (q (q (w 0x326c385899b12e6 0x352c048827703ea 0x230c3ed82fd119a 0x3494710823e8193) (w 0xa340cb88cb1982 0x1c741a483af027e 0x326c383899b0e26 0x9d413b822b03ea)) (q (w 0x1ef406482970122 0x1f6c17e819f0336 0x233c4508021008e 0x11e44688770072) (w 0x27b2064c13f13d9 0xa542e540d795fe 0xdb40108039119e 0x21dc45080470ff2)))) (q (q (q (w 0x1afc4f64021911a 0x394c3b540478ed6 0x19e406b424d8b26 0x1c7438889ec81af) (w 0xb5e53b86a6852b 0x180a14ac2950759 0x32a4221447b8856 0x6f43ed4491920e)) (q (w 0x38dc70e44ef8606 0xbd4164869f0cf2 0x14fc68f883c8a7f 0xe640d783b30676) (w 0x8401c88cf111a 0xbd41928e1c8a7f 0x188a2e5c3930766 0x396c3a2876b1692))) (q (q (w 0x18ee44681410a96 0x3582320c7450d35 0x188431185370872 0x2304320869518ee) (w 0x20f41b388c30c76 0x327c2ca4671872e 0x396c0ff876b172e 0x172c3388e1e8db3)) (q (w 0x8429f87f90282 0x19c64468039119e 0x2304303863b1195 0x20f433886791192) (w 0x5042e58367072e 0x84461853f0ff2 0x19c64468039119e 0x387c20fcd1f083d))))) (q (q (q (q (w 0x1fe40a085cb0d42 0x223401c88cf0a7e 0x198a37cc0210766 0x18c422486bd8d7a) (w 0x17e42e486a30c46 0x152c30388cb0d26 0x232468f88c1107a 0xecc17a86f90cf2)) (q (w 0x1fe40a085cb0ce2 0xe4467888d0a7e 0x14fe46688c30042 0x7d42e48a851935) (w 0x232c6b886930b97 0x397c6a5869f0d46 0xecc0d189cb0592 0x19c6466888d0726))) (q (q (w 0x190601c8641119d 0x18c434a8c411251 0x68c4e58d4b0c82 0xe5c41e88cd1186) (w 0xe446780210ce2 0x11ec34d464190ee 0x2bfc29e853b18ee 0x11c4a0447b827e)) (q (w 0x69c0d187bd1a96 0xd9c43b847b1186 0x190446583970732 0x205c43b8671111a) (w 0x8401c88cf0a7e 0x1c5c2a58d6488f7 0x11ec33c80d71182 0xe643fc81a31a96)))) (q (q (q (w 0x205c461888d06ce 0xe446780210a7e 0x347c19c40d790ee 0x19c406b83b30346) (w 0x233c43b853f102e 0x387206bc0210072 0x6f443b88cd09de 0x840db87f90282)) (q (w 0x6ac446881701ae 0x230206bc02101ae 0x231c5f1863b137a 0x230c0a086d888f7) (w 0x20f43fc847b1196 0xe4c1cb83990d32 0xe4467888d06ce 0x8446180d70a86))) (q (q (w 0x383465188c088f7 0x164c3b5845f122a 0x21dc3ed8e071a96 0x2daa277c8c30a86) (w 0x1afc3a98297187a 0x16543b587611192 0x188c4de84491182 0x150c46385f917c6)) (q (w 0x1fe441e81411c3e 0x13bc0d783250656 0x21dc446847b0766 0x35c0108039119e) (w 0x7d4126432b9186 0x387c44686211ae2 0x1d9448d86670b92 0x68c4e58d4b0b26))))))) (q (q (q (q (q (q (w 0x21dc461832b102e 0x35c2a188cd0042 0x6ac70e8816849b 0x21dc0de87db0606) (w 0x159c57f88cd0042 0x233c126857d111a 0x387a06bc0d70072 0xe446780d7175e)) (q (w 0x182c46440218042 0x18c426b8b668073 0x17b422486870b2e 0x232c4fc8d250c4a) (w 0x19d42558b2681af 0x232c4fc8e4919da 0x217a126c65d14ee 0x86010832b8072))) (q (q (w 0x188c5168433079d 0x1c743888a808867 0x13be22f894288f7 0x14fe18081f705b1) (w 0x4aa31dc1491c8d 0x7dc149412b81de 0x7de116822f03f2 0x24920fcc72703a5)) (q (w 0x1254317422d8c86 0x1c9c3c581d30c56 0x205a117c6b10d6e 0x12a421942939c0e) (w 0x125626b859e8867 0x2ffa320c4610c49 0x17740e946718cf2 0x271471486870ee2)))) (q (q (q (w 0x218c3a1871f09d6 0x230c1b783ab14a6 0x368445988c5111a 0x32222eec8cd119e) (w 0x324417681091aaa 0xcac0108659040e 0x177417a830d0fb6 0xc8441e4109919a)) (q (w 0x25cc06b45dd862e 0x230c38f8723138a 0xbd412640d786de 0x233c1b780d70756) (w 0x35e3078109111a 0x387a084cde10041 0x81c50d40d781ae 0x35e06b88a0849b))) (q (q (w 0x17e4311843b04ed 0x1b665a382768d2b 0x352c07186670f32 0x20f415e831505e6) (w 0x256c2e385c90d2a 0xbd40f98d1f040e 0x93440b88cd0042 0x1a5601086590042)) (q (w 0x232a37ccd5517d1 0x42606b81090d2a 0x150c2a58b151181 0xeac39189730b2a) (w 0x112468687f906da 0x18843118be30cd6 0xbd418b85dd083e 0x93220fc021111a))))) (q (q (q (q (w 0x232c20f80210caa 0x35c45088c30212 0x2d8206bc85f1cbe 0x4f2084c659044e) (w 0x19645a2441f81c6 0x35e01c80d68bbb 0xbb234ac1fd1ab1 0x2fa2393c2bf058a)) (q (w 0x232c2308a1f141e 0x8410380d70c0e 0x142c2cf40d79192 0x1ce633f86a68e6b) (w 0x35e01c80d710bd 0xeaa39fc20704ed 0xbfc3f8474385fe 0x1dd623b8a7c8ee3))) (q (q (w 0x1df6481854911b1 0x1e3c1d586830cc9 0x217e11a8cec8f17 0x2fea316c4770c59) (w 0x26d4705497b8472 0x272e0478278936b 0x27e640086071005 0x54e35786d302a5)) (q (w 0x23f2357c60b1001 0x242c0c546d38c16 0xed41dc84c29437 0x294e13b8022943f) (w 0x98603681f504c2 0x8a532c08f1a25 0x9c40114a859782 0x2bfe14483ae95bf)))) (q (q (q (w 0x182c0114b0d85f6 0x3e459f8b56962b 0x1c7407c86aa964f 0x2d1622587308d57) (w 0x34925a3c07312c1 0x11dc3c64b4984ae 0x77638481dc96c3 0x1b825a3c27f168d)) (q (w 0x181c46b41dd83ba 0x2fa60368bd09753 0x164a495c92b188d 0x100c0204bfb89be) (w 0x1b560a186d48807 0x22aa5ffc5d50b89 0x15243a54c418c16 0x2a344c587d298bf))) (q (q (w 0x2a3456887d69317 0x16462a4859095a3 0x12dc70380ed0f99 0x327e23b88d898ef) (w 0x346f64ca3897e 0x16cc2d88dc49953 0x191419486729abb 0x3716005823c9acb)) (q (w 0x108e428854b0845 0x14a6f6c5f90c45 0x37d40114dfd8c16 0x211c2a580529c37) (w 0x387626f88011172 0x1b5270fc3d10e01 0x8f461c46d58a96 0x1eda710c2a70016)))))) (q (q (q (q (q (w 0x9fc71bc7c705fe 0xbb271dc3ad0756 0x16c0b94e4783aa 0x200c0a188d682e7) (w 0x156c2ab87329ca3 0xb7c13383489caf 0xeb272dc0f9052e 0x1c4c38e834704be)) (q (w 0x396a12fc6df1212 0x1b7c37087130e12 0x27b45238ca49cb7 0x137c17f8bf0948f) (w 0x396e72d8b569cc3 0x1f0a731c36d1001 0x398c12f4e659c4a 0x9941348b989cc7))) (q (q (w 0xdbc0a7825f1286 0x9a61348a8e9733 0x16a43304a8f84ca 0x1cc3e14e678b56) (w 0x39ae0118e698c16 0x21e2736c5cd0ce9 0x382a737c8c101f2 0x39ce1d78e719342)) (q (w 0x2884370826312f1 0x57c71a4979831a 0x23ec70e88d49c6b 0x39d65c88e2c9c3b) (w 0x19ca73bc2c30efd 0x7647234e798c86 0x1cb43a084529c8f 0x164c24983e50a8e)))) (q (q (q (w 0x399c50f84bf0982 0x242448d89ab0ec2 0x137c48a8b290dc2 0x8c447d4453829e) (w 0x1cb62e48bf48463 0x1d060af815b1089 0x2fd617f84df0ccd 0x201273dc3871079)) (q (w 0xbfc6cc47718ee2 0x137c5f84e7d8a32 0x24007875e97e3 0x3c3a84e7f801a) (w 0x18ba740c00d0012 0x2b22741c29708ee 0x95c6764ac98892 0x152446a4e858c42))) (q (q (w 0x11943114e8791fa 0x27ae14b89ea9d13 0x63a188c70f0621 0x1ca2387c78908be) (w 0x135c70f4e8b88e6 0x2e362fb8b8c9c3f 0x102e0a6840b0a4d 0x62a746c39718a5)) (q (w 0x16946904e8f8282 0x225c73288209d23 0x7b41c98d149ccb 0x43406f8dac9d27) (w 0x36b6726888c81bf 0x2322726ce6511a9 0x28ba732c60b1c3a 0x1cc4344e9584b6))))) (q (q (q (q (w 0x3a064778e809d2f 0x3a6646c814f1135 0x37da128c31704a1 0x1cc3dc4e9b9952) (w 0x2c243d64e9d831a 0x632712c14f1c4a 0x380c74e4e9f80e6 0x205a701c4b71c4a)) (q (w 0x188a711c7bd1c46 0x181c6f54e259b4e 0x3a86653877e9d3b 0x1cc2cc83d110cd) (w 0x7cc433c25b0f86 0x1abc0d986590c16 0x1abe2ae8449187e 0x28bc751c4650f85))) (q (q (w 0x1b403984450c16 0x3a4617818d07a2 0x165c3b5845f04b6 0x1112357c6af187e) (w 0x13041e88a2f1d46 0x1d844d8825b0c16 0x63403680730b26 0x164c3b5845f01d2)) (q (w 0x13843698c3f0d5e 0x1abc5ce8a2e8d5f 0x1efa5cec25b063a 0xf4422284651c06) (w 0x634260806d00e6 0x1dac3b0845f1362 0x380e0f68e8c985f 0x3a3621689ad1229)))) (q (q (q (w 0x114a751c6791789 0x225c32c8867012a 0x11240f988d511f6 0x183c61785970c16) (w 0x3a8c07484e10252 0x96c5ce86af145e 0x114c33e8bc488a7 0x2e76743874a8d5f)) (q (w 0x235a617c60b11aa 0x1abc6174ea598be 0x2f12357c0e909c2 0x114c3578c2f8cf6) (w 0xd7c5da886c88a7 0x19ec0b18573167a 0xecc1ca87f88d5f 0x22cc462888d0036))) (q (q (w 0x21b641e88cf1076 0x2532753c3950765 0x146c1e784d30b76 0x279a4a6c1ef17b2) (w 0x279e232815982b2 0x134a754c3911aa1 0x10042694eab92c6 0x27a014c0430052)) (q (w 0x2784014807d00d2 0x38941ca8ea88053 0x32ac4ff861d0766 0xe408983db18b2) (w 0x7cc229812904b6 0x103c21f40438062 0xecc2dd825714b2 0x10c2328e090c46)))))))) (q (q (q (q (q (q (q (w 0xbb45178bc50cfe 0x2e2c01c406984b6 0xe5622981f3013f 0x23ea034c06905ca) (w 0x58429c44018c0e 0x1a417483949d53 0xc746cb8daa80d3 0x36ae0618b30872b)) (q (w 0x2cc26bac2bf1ae9 0xaa44368ead8906 0xa44353867f1aea 0x21b6229806905de) (w 0x2ccc26984a11249 0x3abe59883db1956 0x14e2758c1f31715 0x16ec3124eb3886e))) (q (q (w 0x3ade12d8eae9d6b 0x119459884830051 0x19fc75b860b1bd6 0xc4c7588bc50416) (w 0x1a443680390252 0x32ac755402988a6 0xa4517406987b6 0x263a014c65904b6)) (q (w 0x34f40928c051c82 0x32ac62c89631266 0x362a436cd8707b6 0xc64602c1e90cb2) (w 0xb9402140298052 0xbbc1a683b28087 0x10c7574d8b978a 0x182c4648b8b13ce)))) (q (q (q (w 0x96c5e281f30cfa 0x16fa021c02908a6 0x10c74a4e418b5e 0x80c6af8bc48087) (w 0x3aae18c83b303d2 0x376e18c81e91bb5 0x1a9c70482231abd 0x16341d983830386)) (q (w 0x10c74a831903d2 0xa632c81290052 0xf6c09284a517a9 0x4a61ed84d28087) (w 0x36ca75bc60911fd 0x357c004c00d0012 0x3aac6a983b30726 0x36ce5e286930b5e))) (q (q (w 0x7cc6d982e5013d 0x2e2c4f38eae813f 0x19e404f80391b67 0xa40f9825b178a) (w 0x3802014c65908a6 0xfd428d409f975e 0x24e2229c4d109aa 0xa45174eaf87b6)) (q (w 0x3404447402984b6 0x2a946d1864c9a03 0x79c2e88cec9b47 0x2cce5998b8a9d73) (w 0x1a6a014c029187d 0x36b47114ebb8d4a 0x3af630587e29c47 0x173469f81370729))))) (q (q (q (q (w 0x36244004ebf8cb2 0x182c369889711f6 0x3af475f81af1d83 0x3b0e12d8a2f0052) (w 0x34fa585c0ff1615 0xa475e4d3f8b9a 0x10423e80de9d8b 0x43460d8bd909a2)) (q (w 0x1c4c52040df8cb2 0x233c6d6888d0dbe 0x137c71188c90ff2 0x6e40d780df1c02) (w 0x30140f9867f1d8a 0x3b0c26b8bc51a7e 0x3b1206fcc3f1d2a 0x3af206fc0df0636))) (q (q (w 0x6bc7624a418636 0x2cb448a87fa9b5b 0x37c04f8e949c47 0x23240868db2813f) (w 0x2f1433c860b1c3a 0x19747628dad04b6 0x37c32c81f3013e 0x380204fc25b145e)) (q (w 0x96c7628a2f1d7e 0x23240868d8a81bf 0x2f1433e860b1c3a 0x37c32e809f035e) (w 0x37e32c8ec50636 0x4f23ffc7ff1cfd 0x348404f4d8b894e 0xa60148a4101be)))) (q (q (q (w 0xe5425584c70a25 0x1734724886b145a 0x27e0f986591a7e 0x67406fcd4b1d81) (w 0x16345e2809f0052 0x35d424182a8872b 0xe5408c82ef1662 0x2f1401486590cfe)) (q (w 0x1f9427088ca872b 0x35d66a788c89483 0xe5612d8395145d 0x22644018db917c9) (w 0x2f9675b86091202 0x330e723820b1985 0xe5601481a30729 0xa40ce858d01bd))) (q (q (w 0x37e1ca831b063a 0x35426d6c47d1661 0x36b4229894d0906 0x46427e81f31d62) (w 0x35fc06f867f0cb2 0xc6c189858d178a 0xa41ca8319063a 0x16346a58be481bf)) (q (w 0x13f626b812888a7 0x37c229811917ca 0xc74014819d0cb2 0x2f1206fc3950636) (w 0x65a04fc31d013e 0x27c732431b810e 0x37c5e2867d0346 0xe56014819d0b1a)))))) (q (q (q (q (q (w 0x26946ec82a31965 0x2f1433e865913b2 0x23ec51e88fc88a7 0x164c3b2891b0c16) (w 0x46422982f509fa 0x2f1433e8a37072a 0x68c04f819d0cb2 0x27e2c680df0052)) (q (w 0x364a06fc4290d89 0x195469b43958122 0xa0e12d828288a7 0x31da27ec1051bc9) (w 0x195c49b46c585a6 0x25361e38d22926f 0x365a51ecbaf1c05 0x19f46794be5862e))) (q (q (w 0x32ce5d78dda98ef 0x314a3aec2c50eb9 0x19446fc4c5383da 0x7460e881f699e7) (w 0xd820fbc38f0d5d 0x19644ad46af9b82 0x93632c824c92b7 0x10a659c6551965)) (q (w 0x35fc21940438cae 0x1a632b80688867 0x75a436c65710d9 0x28ba691c115021e) (w 0x22ca04fc25b013e 0x330a69bc3b50e02 0x954654400d801a 0x35463bf8e9a9987)))) (q (q (q (w 0x39925edc14717b5 0xa40ce809f1d46 0x365e5d78a2e9b27 0x364a006cd790019) (w 0x35e612d809f1b2e 0xaa24afc67b12bd 0x1afc1a24d939b56 0x35bc0064d978eb6)) (q (w 0x16bc755865b1aa6 0x1352006cbc50d26 0xbcc2dd84d319fe 0x32b400683131b26) (w 0x3a546178bc50d26 0x196c08c809f0b1a 0x3601481a31af2 0xc744d2895f1b25))) (q (q (w 0x27c0068d6f0232 0x178a006c0291af2 0x28ca014c9f10f06 0x27e0d5800d801a) (w 0x7cc3f1846110cd 0x208432c84d58c16 0x3af22f1ce950c16 0x380401c85e309ce)) (q (w 0x27c00681bf037a 0x1f1c27387ac8073 0x178e0748b2c813f 0x232426a84d71a7d) (w 0x195412d8a2f1042 0xe40df860b037a 0x223201cc00d0356 0x128429c44d59a72))))) (q (q (q (q (w 0xe041bf8d9890cf 0x269650f88b292bf 0x32b646484e70fc5 0x8c0fe8d5f0d4d) (w 0xc6401c83b303d2 0xa8c0ec4cff8cb2 0x34e620088fe83b3 0x7cc69fc6591b5d)) (q (w 0x33fe01c802319fe 0x223644684df1121 0x357a001c00317f9 0x196410386a70e4e) (w 0x208c2f1880297fb 0x93401145e38fca 0x35be04181c29abf 0x9540f98d810c45))) (q (q (w 0x9c413b8d7f19ba 0x8c1d982070626 0x33fc01c8abd0cb2 0xe45fe8022957b) (w 0x9c201ccabd0762 0x178c44c4abd840e 0x137c46745e39196 0x355466c4bfd91ce)) (q (w 0x1a560f4869499b3 0x2e2c034822310d9 0xc64126406998b2 0xc660f98a2f1a7e) (w 0xddc436c1410689 0x36006802299ff 0x11845994d798356 0x340df81f307b6)))) (q (q (q (w 0x3618c80391af2 0x158c2b2894d079d 0x341038eb08633 0x137c46f400d8072) (w 0x238a01cc83d1b32 0x159647f88cb09be 0x2362599c88d1135 0x37cc40c4d798a96)) (q (w 0xa8c6e94d939822 0x47c05c8d6c9b57 0x36ce11a8ca89b5b 0x370617980c31825) (w 0x65a6e9c54b0e95 0x264c1e74dd98102 0xa8c0eb499387aa 0x13426edc36106be))) (q (q (w 0x135c26f80d70cb6 0x1c9448d86189bcb 0x2e6a30cc76b0eca 0x18642cb861b0c2e) (w 0x18662b9853a8c2f 0x2e6e33d838f1bb5 0x2d426edc10f13d1 0x149c25d8597080e)) (q (w 0x24244f889ab0ec2 0x2d464a186df0dc2 0x37e60b281690ed1 0x1f8a633c06518cd) (w 0xc2c57f4e038332 0x387621d827495ff 0xaa416182bf0d45 0x363e0c98d8e8553))))))) (q (q (q (q (q (q (w 0x2d7234cc6990f01 0xb0c62b47818186 0x25c63d5897096bb 0x361262bc925087d) (w 0x15743fa4d858016 0x137c5184e659162 0x3a6e13a80229cff 0x14e230cc6790c31)) (q (w 0x20c13a4eab881e 0x3afe23284449d6f 0x391223cc4791d15 0x2e8c1a24e4588ca) (w 0x2e8e39187170756 0x332a745c40f15d5 0x19e4069420b8416 0x3b060b5831a9997))) (q (q (w 0x1112761c0911929 0x5c45ba4ec580be 0x11fc5694b758016 0x2a942c3447f95aa) (w 0x19e453981ed04ae 0x39044b14ad38ace 0x13340ed8b8a92c7 0x2aba56ac3db13ea)) (q (w 0x4246024e418906 0x29465288686980b 0x2dd2763c40f09ed 0x1b141494ec98826) (w 0x1b1629484408527 0x221a765cd0706c9 0x7846c34ecd96de 0xdf43d04ecf83aa)))) (q (q (q (w 0x7ac1998a2a8f43 0x16f413b41eb83e2 0x3b4e6998cf29da3 0x3b560b281690ea1) (w 0x21ca76bc8ef079d 0xc0c3f14ad195a2 0x3b6e6b886229db3 0xbe017802b09a5)) (q (w 0x1d54269c14f0a45 0xc0c6434edd922a 0x383c073890c9dbf 0x10be217879c9dc3) (w 0x6223cec36f1159 0xf0c3ab4ee39352 0x3b9618386b08eaf 0xeba49ec93d1159))) (q (q (w 0x31f44134ee79316 0x3ba60a18c4a98fb 0x2f0203fc20900fd 0x3bae0af815b03ae) (w 0x171a5ffc1ff17fd 0xce21f0c3e10412 0xd9c6714eed835e 0x32343704eef8756)) (q (w 0xecc67285a4991b 0x7d413945a5870a 0x1c340c682dd00da 0x44c0eb427388be) (w 0x342e32d82f31a16 0xbcc17a829114cd 0x373a533c2071922 0x17644374dcf8056))))) (q (q (q (q (w 0x7a42ec832d1522 0x1d3426045d9975e 0x381c149880e90df 0x381e12b86228527) (w 0x33724d6c9ad0985 0x35da196c32d064e 0x1ef26bbc189122a 0xc9c6164e279c4e)) (q (w 0x3bc6690867b070a 0x3bc419389cd1b65 0x30ae69083851856 0x33e26d9c02f15a9) (w 0xb246db4cf98cf6 0x25aa6dbcb671cda 0xb241994ef18cf6 0x119e2338b8c8667))) (q (q (w 0xa041d582f51abd 0x50450d8c9c8503 0x289e0898a269437 0x6125c6c0b70309) (w 0x2c08f4ef384b2 0x2bc3944ef5800a 0x29439440af8926 0x190c5b34493893a)) (q (w 0x1ca64ba8a44893b 0x39409880a50311 0x3960428274814b 0x1c8448d8ba10ccd) (w 0x2e86276859292eb 0x378a77bc2111721 0x10b44514ef982de 0xa8c05c83649df7)))) (q (q (q (w 0x292652484469dfb 0x2bda77fc6590b8d 0x37266e486331366 0x2dd2780c1f31dfd) (w 0x81c77f4b758cfa 0xd601a8a489e07 0x3c1608b8111106d 0x63a765c67d1d95)) (q (w 0x5045934f07935a 0xa5c5934f09852e 0x3c364d384c09e17 0x149a2c1c5831049) (w 0x195462847558eaa 0x33266648b5e98a3 0xcc619883291951 0x1582787c9c71599))) (q (q (w 0x21422b0c4e512b2 0x14ea4acc1430eaa 0x8a5c6c15d171a 0x1945ba4f1184f2) (w 0x3b44394b75847a 0x9241a34f138fae 0x262c5684249849e 0x34e2bc80d2849f)) (q (w 0x8a568c4770985 0x3aec3374f1592b6 0x8ea2bac6430aea 0x7cc55c4b7596ea) (w 0x53c3aa89429d77 0x16cc49282249e2f 0x37a224ecb67093a 0x21c7214de9937a)))))) (q (q (q (q (q (w 0x79424084b49c87 0x1e543fe42cb8596 0x223a78cc8a51122 0x8b2711ce231aee) (w 0xb04770422d8b66 0x3b86452887b0fbe 0x94278dc54b1031 0x1bec11942518caa)) (q (w 0x15420c8233881a 0xd142698527048a 0x1e1c35f87590692 0x9160a7862f0f12) (w 0x38ba206c37f0765 0x164a269c96d1c6a 0x24640c546fb8a92 0x39ee1c58e7a9233))) (q (q (w 0x338a6c8c2c51b21 0x20f278ec2350702 0x19d278fc37f0702 0x3392199c66f0666) (w 0xc9c1d9466f9692 0x98613082dc864f 0x110c222840f18e5 0x30c1534c7388b2)) (q (w 0x372c12a8ce89e43 0x8244e54dcb8cf6 0x3c960c588169e47 0x3c9e0f686451a29) (w 0x3c9609f81651e49 0x9dc312843b0b85 0x20f4794c5d103fe 0x3cb64a689909e57)))) (q (q (q (w 0x24457c8c5d04ed 0x117c625881718bb 0xb245654f2f8ed6 0x19ec4638f2b1e5a) (w 0x164a798c3850766 0x2b2c2a180df1e5e 0xb244618d41027e 0x1f6c7958f3114b6)) (q (w 0x28f42d283850766 0x397c465867b10ee 0x19ec62e45a58042 0x35062de844698bb) (w 0x2e5c0e34f2f84de 0x289449a84d31e5e 0x1a9c01083890cf6 0xb2434f80df18ba))) (q (q (w 0x3cac1c48cf514b6 0x397c465867b149a 0x35416849358042 0x3cac1c482a10c8e) (w 0x189431089250bf2 0x231c10485b912da 0x134c0e340d5944a 0x2440478f2b0712)) (q (w 0x9c413b8b97046a 0x289433d893501aa 0x397c465865d13aa 0xe242c340d58042) (w 0x330c1e78b5f0956 0x173c61285b7158a 0x1904796862301b2 0x275406a80d308c2))))) (q (q (q (q (w 0x397c465867b118e 0x3562d2865d0042 0xb5a2c3c21b178d 0x356010867b01aa) (w 0x387216bc1ed19d9 0x16fc7958225046a 0xb5c46685cd14ee 0x35401088cd0b9a)) (q (w 0x33b216bce5f1196 0x134a2d2c6211c56 0x3bba269ce7b12f6 0x22844dc8663123a) (w 0x2f242d28f1f0b92 0x397c465802119c6 0x38d41ad48c78cba 0xb643fc83670522))) (q (q (w 0x1c943868b190756 0x22844dc86630f32 0x247632e88770042 0xa441ad8f251781) (w 0x7d413a806d05b2 0x1e6422f870d04e2 0x3c7c1d982f50cc6 0xb44678877123a)) (q (w 0x8413881f504ea 0x24d621d85be923b 0x2f2448e85c90c4a 0x1a9472f88cb04ea) (w 0x247c58c48c7918e 0x247632e88a11372 0xd7c17a8c8d1e49 0x1b448e8f1f0766)))) (q (q (q (w 0x1a9a48fc8cf0042 0x247c526c2770b72 0x172475c84d30ff2 0x232c532896d0542) (w 0x322a269c0211cbe 0x3ba248fc0911802 0x198c3ed879908be 0x24741d982f5064a)) (q (w 0x152467847db90ee 0x6dc17a88c31a96 0x247632e81af0766 0x165427584e91689) (w 0x230a274c54919e2 0x2c340ef84e90362 0x20ec46281ad0f7a 0x632274c8771166))) (q (q (w 0xdec274829304c2 0x1c344b983ab075e 0x1e643cb872508be 0x247445089b90cc6) (w 0x247c40b87db0ff2 0x134c33e83511182 0x8e4467865d10ee 0x20f41568ced0b92)) (q (w 0x8d472f88cb1d72 0xb5c6d088c70042 0x8619581f301aa 0x35633d8d2919e9) (w 0x9861af87b306b9 0x335216bc72f0e05 0x217c2d2432b9532 0xc9619283b289a7))))))))) (q (q (q (q (q (q (q (q (w 0x221443d89c11af9 0x3372274c7f1110e 0x10fa2d2c38b070e 0xf7c5e144298852) (w 0x4fc297882f101e 0x1a941b08c391962 0x1fc41bb84e88e07 0x136426e87328e5f)) (q (w 0x1ece3c78b2289b3 0x21cc5b886511109 0x2fbc33b84e88fb7 0x60c3ed83850762) (w 0x18c41af8d0706ce 0x1a9c297887b0a86 0x19445b746778a5a 0x18c411f8953110e))) (q (q (w 0x1f6c68d86768fb7 0x351435387d315da 0x14b443f89e90122 0x215a33bc0650a5e) (w 0x19de44086770c16 0xc433b8b870b85 0x14bc2968d6d0e06 0x1dac22f81f3110a)) (q (w 0x21ec2c987651236 0x195c3288d451b86 0x11640e546778a86 0x60c274856b070a) (w 0x11142cd867706ce 0x351432b865110fe 0x221c5e988828cef 0x13044de86250e92)))) (q (q (q (w 0xf4421b83d70b6e 0x1944442854310fe 0x1c0e44086570042 0x15b4438872f110d) (w 0x215c49286770ad6 0x166c303860b1106 0x35146e18703088a 0x14bc43f819701c6)) (q (w 0x1a9c44086510cae 0x182c4b7452f8a5a 0x14be20988810a5e 0x2b122b5c17b054d) (w 0x14bc1f9467789ee 0x165a297c6a510fe 0x344a381c4e11886 0x3b44222472f8122))) (q (q (w 0x24476847db8122 0x351c29789d69077 0x1944178277082a 0x24441d8447084e) (w 0x24413a872f0fb6 0x92c15c8a6c8a5f 0x2940988219002a 0x8660c68133075e)) (q (w 0xeac14282891dc9 0x113c4e44289875a 0x4e401f42b98896 0x1114110809b004e) (w 0xf5c33a84050b8a 0x9e32885090ba6 0x1d4204dc6591375 0x274a202c15b02be))))) (q (q (q (q (w 0x38fc3a8444b840e 0x112e103844b0546 0x142618a831f1d01 0xeaa225c44b0135) (w 0x35a43a842198432 0x20ee225810f022a 0xf4446584e70b31 0x33dc2e2806d1a16)) (q (w 0x20ec4118d5504ee 0xb941738e81044e 0x14243f2844b05c6 0xb9c6cf42e391fe) (w 0xb8c0f4844b05ca 0xc5c1908e8085c7 0x24341d542e385c6 0x112c172827085cf))) (q (q (w 0xd92171c2e3046a 0x14262258efd1782 0x112c28482e904e1 0x1d440448a0a8a13) (w 0x112c6e782e31ba2 0x17141a68dd48b8b 0x142617185090d4a 0x171628483511789)) (q (w 0x342c07f86a51b59 0xac644875105da 0x8e469182e304de 0x14242e282770896) (w 0x2a4457042e3840e 0x44c08d87508897 0x142623b8b5a8237 0x1c042608e6f1031)))) (q (q (q (w 0x226c17f88888b8b 0x235c0a788989077 0x217e3288e6c907b 0xd0a43bc6550019) (w 0x230638989c518de 0x230e17a83b3121d 0x33fa462ce171dd1 0xa5c70688c7930e)) (q (w 0xc4e189840c921b 0x1304206c9a71511 0x139c4a9c0ed123b 0x1f5407687029373) (w 0x27a24ddc88f1122 0x10524e9c0611982 0xda40ef4a6d8cf2 0x2a4605c8bba83bf))) (q (q (w 0x1aa094c6570251 0x2fc0b94aed835a 0x2d1617e82d482e7 0x2f425adc5ed19d1) (w 0x10ca5b8c0f9135a 0x19542254433920a 0x13e4725811e8897 0x2eee27087ac970f)) (q (w 0x76401982e91e01 0x2f1e77d88a09787 0xba432a81f31989 0x284e0438a1297a7) (w 0x28ba5f7ca4111c5 0xba44e84bd397a6 0x39e2174cbc30472 0x2e1c3394bc38a06)))))) (q (q (q (q (q (w 0x300666888a4970f 0x235a174c2e917a5 0x3a3c4134bd38e96 0x3b72621c89d100e) (w 0x335262ec4770a92 0x14345704c6f89be 0x11ac2894ae18646 0x217c11284ab145a)) (q (w 0x1302235cd7f1c92 0x323627084ab81da 0xd6a615c67b1855 0x1845054cd1956a) (w 0x2d740bf86ae99eb 0xe1433d8df713ba 0x3418e824c8d5f 0x111c213844493bb))) (q (q (w 0x2cb40d58822884f 0x33de40188e31132 0x28ba463c8c71659 0x1c9c60649dd93ba) (w 0xc7422982f11aae 0xb347244d07801a 0x36d268dc31d181a 0x34a617780311692)) (q (w 0x30346948b491d41 0x346c18e8a2b0cba 0x30364ee8d07001a 0x27e039809f1c4d) (w 0x32606c8771819 0x277460688770bb2 0xc4e1898db48bb3 0x114c174c2e905e1)))) (q (q (q (w 0xc4a229c31d0caa 0x114c1d082011966 0x176432a831d1456 0x318a006c00d13ba) (w 0x5b476542018ade 0xc765ae82a68627 0x180c1d0c1ed19f1 0x246c5fa4453991e)) (q (w 0x195417482ec8bb3 0x21de046819685d3 0x27761e2847d18f5 0x65a515c6511a5d) (w 0x16c46614c0d9522 0x2ffe3288bfe98c7 0x2b2a1f0c65707c1 0x116c0134acb8cf6))) (q (q (w 0x2c6e33e8b1a804f 0x332a585c3151615 0x8dc072456f8ade 0x289e32d8a2681cb) (w 0x36da100c6790401 0x140c2ba4cb38ca2 0x15d632b8db28a07 0x2772219cd7f0865)) (q (w 0x273468e49dd879a 0x73e0e786e8939b 0x3522c3c5a90b0d 0xc0c4dc40d583da) (w 0x26e602d8cf48dd3 0x17fa04fc187013d 0xb34165445388a6 0x2be1dc80ae8597))))) (q (q (q (q (w 0x11e22e2c4b70b89 0xe346e544798772 0x330e33e8ec88bff 0x17fa56ac65715a9) (w 0x196453345ff83da 0x9fc488818a94cf 0x2d5c010491180e6 0x95e12b8a589997)) (q (w 0x8a67ac1031a05 0x2a7425f4cf9938e 0x340e26f8cf0953b 0x206a54fca9f101d) (w 0x2b2a5f8c81317e2 0x3abc2664d078c62 0x2e2c61a83db000a 0xdc2214d1b989e))) (q (q (w 0x13b45184037920e 0x51c3fe4d1d8aba 0x17ee2fd86229a53 0x34be1c28d5d1aa1) (w 0x351640c87751049 0x1dfa2f7c5ef181d 0x298c0114b5d96ba 0x3126624869a981f)) (q (w 0x21c26a8ca9f1049 0xbfc47f483b9076 0x30826abc883115a 0xdf444e4d7d85fe) (w 0x25f26cfca110fe6 0x1b4783497d86de 0x2bec23083d10886 0x36ce2308c669b5b)))) (q (q (q (w 0x36d60b58167106d 0x45c0888c97106d 0x1ed26dbc02313d2 0x2b423dac8a1080e) (w 0x1d4c3da844707a2 0x15242ca87611362 0x228407180230122 0x22bc09a885e8f6b)) (q (w 0x135c27084df0fae 0x35ee6bd82dc95a3 0x2fac41b4dc3849e 0x2f7c6e14cf599ea) (w 0x104c6c7887319ea 0x1dac1e8870d15f2 0x228c5688597163a 0x22b46db88a10f6a))) (q (q (w 0x11244f480e30c0e 0x26fa3dac0230122 0x2cf4444827703ea 0x270c66a4ad18ada) (w 0x2b9c45084e1191a 0x2b046ca83d1106e 0x27a463d88b10f6a 0x2f7e048825b1152)) (q (w 0x33560488d131b69 0x1d346468ae71141 0x365438583d1106e 0x1fd43da8ad11582) (w 0x31ec5ef80e31162 0x96c4548cd513d2 0x22943eb88ab0122 0x11246634ad1878a))))))) (q (q (q (q (q (q (w 0x2efc4d887610b2e 0x11f441b88a109c2 0x1f5c56884710902 0x365456b4ad1914a) (w 0x122256bc0910886 0x363c08b887315a2 0x24465c883713d2 0x14cc72a827697bf)) (q (w 0x24465c883717be 0x72c5688c728a67 0x376c4398cf51152 0x19f40488c0d0306) (w 0x1cbc6da8837155e 0x1a9c2de8ac097bf 0x19f45578bdf131a 0x377c39788371152))) (q (q (w 0x26343ed86a697bf 0x3a2c56247db8a76 0x118418c88af0886 0x181c46088ad0c66) (w 0xa5c1bb82df0e0e 0x1fd43ed86791162 0x38c04888a9033e 0x21cc6da88ab13d2)) (q (w 0xf4443743779112 0x1ed416f8ac10e16 0x96c33c88b1052e 0x22b23edc9e901c6) (w 0xf3c30383d7157e 0x2b4427087db160e 0x2f7c4448377114a 0x21cc4508ddf03ea)))) (q (q (q (w 0x376c57387d71156 0x1cbc6da883719ea 0x22b21bbc0911152 0x21be23087db8c0e) (w 0x2b5c67a88ab0a66 0xddc0488cb9106e 0x1ed443788a486ef 0xfcc33c88ab1162)) (q (w 0x33541bb84131c86 0xdde048825b1152 0x14ce16f89a70985 0x18bc437c2910135) (w 0x4dc4f44abf8b42 0x12a448284ce95a3 0x35c00680208953 0x133e28084d081af))) (q (q (w 0xd0c0288243039d 0xfac0964ad7868a 0x24947628a92825b 0x2c643f543eb87aa) (w 0x307a573c8131527 0x28245efc5cd0952 0x2b9a60fc81f1322 0x2b9e40987cd061a)) (q (w 0x1ec4011827f12fd 0x204c08681bb1922 0xb5c14d4cb9801a 0x18a405685e503a6) (w 0x35143a385230a42 0x2b6412881908ee 0xc1c0568cb9102d 0x1d4c169881905ea))))) (q (q (q (q (w 0x2094527879f0f56 0xeac006881306fa 0x293c3d4872515ce 0x34409837d14ea) (w 0x307c41288270fd6 0x15dc4c88af30a86 0x26144f640ad903e 0xc0c0de87cc8537)) (q (w 0xb5e412880f1aa2 0x188c2e485ed14c1 0x11dc42449858c4a 0xb5c2cd898494c3) (w 0x28245ef882514ea 0x26444138543015a 0xc8c72540ad903e 0x181c44b42d78caa))) (q (q (w 0x2a5c47d481f9132 0xd7254bc8ab1102 0x1fca0b9c36102e6 0x37cc44781431822) (w 0x2ec65d8818895cf 0x1c4c5448ba513d9 0x2e9637087090dbe 0x30466238bd10fe1)) (q (w 0x32c1e9872b0d8d 0x4cc24b82b10076 0x1b8405886cd0262 0xee273818d0f36) (w 0x1b8400c86cd0265 0x39c16a818d0076 0x3a0a00cc30309ce 0x1e0c1a485270bd6)))) (q (q (q (w 0x11dc36f871313e2 0x1fac3fd8ae71c46 0xee3f982971002 0x263c222805f15a9) (w 0x312058c6570dfe 0x4b42c942b18242 0x1d841d683ab0b2a 0x1b7c48486d70e3a)) (q (w 0x24c425f412d86da 0x206a24bc9b11336 0x124a2f5c87b164e 0x42c41b46ff87de) (w 0x2cd418d410b8202 0x24c604780228f37 0x3292114c2290805 0x181c45544038c66))) (q (q (w 0x53c2934c1f915a 0x82e32c820a9973 0xefa66ac11510ed 0x82c41b43bf8cb2) (w 0x137c25d4cf5801a 0x1f1c3ba87c89a27 0x18cc68147758f7e 0x1f1403988228f93)) (q (w 0xbcc1138db09b1f 0x1f92178c5af05e2 0xbce411883d1612 0x16be610890b1229) (w 0x38c253dc02b14f5 0x361a6cacc350412 0x1e2a6d8c5c1044e 0x1e2e3a789b10e4a)))))) (q (q (q (q (q (w 0x1d7a6dac6071001 0x256a3afc10f022a 0x186c4b34db783e6 0x325c62746158c2a) (w 0xa344554967822e 0x16b46624dc38f86 0xc45b245ad8012 0x2d965c58c4f01e6)) (q (w 0xf6c6558427079d 0x372e55388009957 0x13526e7c6550ed1 0x38c0cb4dd5834a) (w 0x7cc21d886a9be7 0x19be11a82750cde 0x5cc35281f31269 0x19bc19d81a3035e))) (q (q (w 0x8d44ec838104ea 0x19be006862519da 0x35fc6d4832519b9 0x34cc19789d910d7) (w 0x206c68188249a67 0x147451b8c1114ea 0x27f453a80289bef 0x2212014c6811042)) (q (w 0x21ec3f889c10656 0x1b8438480291c16 0x4a40108df70dbe 0x4ec0b981f500da) (w 0x9c413a82f5026a 0x3411a89d90702 0x28dc0d1866f0b92 0x1a04699851d035e)))) (q (q (q (w 0x5cc75c886a82e7 0x24dc14941738d02 0x62c0c4806d01c6 0x39c16e432b827e) (w 0x7d410487cf105e 0x1f3c5d0876893fb 0x9dc047815b0e82 0x2424384876113fa)) (q (w 0xcae0ad832b0dc2 0xcaa3a0ca650e79 0x56c3a082f51afe 0x152453289de8657) (w 0xd744bd815b0656 0xce40bd825b1706 0xecc113800d02e6 0x1a0428e866f0706))) (q (q (w 0x56c1ac8bc08657 0x1646276859086bb 0x1f3a3a0ca650ed1 0x1d063a0859114ca) (w 0x26744bdc1f51715 0x39c6e486330042 0x7cc43d87df11ca 0x8426b89f493bf)) (q (w 0x18cc6818cf113fb 0x9bc5244ba18a92 0x1d2a699cb8b07b6 0x39c69980211a96) (w 0x1d045d087e7110a 0x7cc28e89df0a92 0x20942c887cc8e83 0xd6c11c87411036))))) (q (q (q (q (w 0xce40bd832b06ba 0xe0c1d982f5044e 0x19bc2e4800d0386 0x5ce34081730a3a) (w 0x19bc0b98d69123d 0x19bc2e686810a3a 0x1b820b9c6810a3a 0x23941608c4b195e)) (q (w 0xcae40d887b0fbe 0xd762c88ba10f9d 0x39c23b89fd0da9 0x20144128769118a) (w 0xcac1ae87e7110a 0x35fc006832d00fe 0x1ec0d381b30b92 0x19bc17a81730372))) (q (q (w 0xcea03dc6810a3a 0x6e4006807b0b9a 0x1a0428e866f02e6 0x36a40418d6080f7) (w 0x19bc0b9807b0766 0x1ee6bf851d0d02 0x36144e989670635 0x2444e3891f0b6a)) (q (w 0x8c411589c682e7 0x1c431d432b904a 0x276a1aec18d0312 0xc0c59f43838cf6) (w 0x2e0a2dac0e71896 0x4ca337c67d02c6 0x13b439447418132 0xc0c16e4729861a)))) (q (q (q (w 0x33fc4c38e8e8f9f 0x274e75a8444918b 0x91c02480670465 0x27c40be83470a4a) (w 0x12aa024c6d70e26 0xca4168423389ce 0xc8c32a82ee848f 0x111c0328a488957)) (q (w 0x276e2e68e4e8daf 0x30ca4efc3ed0b0d 0x11124fec2070cb2 0x189459fc2770b76) (w 0x81c56c81269707 0x2c6aa808900ca 0x173449a4ba194ca 0x320249ac651044a))) (q (q (w 0x30742cb4c4b87ae 0x24244d587610982 0xae42cb4c818dc2 0x1c8c4ca89730aaa) (w 0x349a2aacc2706de 0x290c451499589f2 0x32be21d86229487 0x9341038db11e06)) (q (w 0x3442d81f30cb2 0x1974303895c849b 0x22ac169824d12bb 0x81c6b8800d03e6) (w 0x2572126c00d10b6 0x340f988ab05a6 0x81c126827692bb 0x35b2126c00d10b6)))))))) (q (q (q (q (q (q (q (w 0xd2c1aa82f108da 0x1964126823506ae 0x216c0f9895b040e 0x290c458424d801a) (w 0x1f5c6f1867d09ce 0x228405c8d6d115e 0x7943938317062a 0x3411c8ceb1a16)) (q (w 0x3fc56748a185ea 0x290e006823f03c6 0xcc08488a11aaa 0xf44126809b1bae) (w 0x216c10381f31e06 0x9c44ae800d0cb2 0x426006885b040e 0x1a2126c1470fe9))) (q (q (w 0x13e40f9885b82b2 0x13c44cc898f081e 0x33b23f0c7e109ee 0x22860068e8519b6) (w 0x2c21e2c3c507d5 0x257623083eb87b6 0x257266dc2911bad 0x181c3f147e18fc2)) (q (w 0x1f84685c7e519d7 0xbc4fa8d4c8fc3 0x114a017c4b70cb6 0x3af43e849f596b2) (w 0x135c1998d428fa3 0x15142a389c896b3 0x326c12e83429a4f 0x3ca4097425d852e)))) (q (q (q (w 0x17fe0f985ff0672 0x35ba6a0cd4104ed 0x37c0bf8d410322 0x17fc52d82c91596) (w 0x19ec34087670d4e 0xe141d9800d1856 0x3cb41648aca81bf 0x37c32082271a5e)) (q (w 0x346158ac31aba 0xe8206fc3850766 0x37e00680df046a 0x37c33d8a3d145d) (w 0x2ebc1c28d1482ff 0x371464141918cf6 0x6443228c2d04c2 0x37c1c2867b001a))) (q (q (w 0x19442e0419182fe 0x32c4760823c8bff 0x1f9407688828ecf 0x89c06a8d2e9587) (w 0x30ae1c28e090766 0x6603980190b31 0x32c2641c5431a0d 0x374c43c8d0796ea)) (q (w 0x37c1c2819d0fe2 0x340108d3b02fe 0x2d741304d158322 0x220c2a1844901b2) (w 0x1d844a085930b2e 0x203c582818d1212 0x357433d87b71a2a 0x34ec0bf80df070a))))) (q (q (q (q (w 0x34560c8800d0042 0x98409782c319f9 0x30ac5ca4d418cf6 0x3406f817f1a2a) (w 0x2e560068b949857 0x21e457d8b750d5d 0x2c142cc886907a2 0x6ac06c880f1a5e)) (q (w 0x5fc06f8b9508c2 0x21ec3e980211a76 0x6fc0c8800d1856 0x16660068c2b10f6) (w 0x6ac43d854b1bf9 0x1d9c0ce88790fe2 0xe142cc80e30526 0x34ec43a882d02fe))) (q (q (w 0x37c42b80210322 0xf4468b4599801a 0xb6c385874d0982 0x89c33d82610522) (w 0xe141d982f50442 0x1abe24b8760844f 0xeca3b3c3851a81 0xa4c1138d2f01aa)) (q (w 0x840df81a71a96 0x6440bf80df070a 0x1d2a06ac599001a 0x2064113ca611906) (w 0x215e3e685831036 0x1efa582ce6910d1 0x236200ccb050032 0x6600c87c71d2e)))) (q (q (q (w 0x1eb421680731245 0x7dc42b80190fba 0x840e1802302ea 0x1664006817f01be) (w 0x660c88d4b01aa 0x35640282270ff5 0x374c4308dd31be9 0x1f7206ac19d01aa)) (q (w 0x67406a87cb1ba6 0xb6c148826081ab 0x2a546ce874f0e1a 0xe1433d802101aa) (w 0x1664006817f01be 0x341c00c81911a96 0x5fc06f83850032 0x6407687d08033))) (q (q (w 0x166400680df0042 0x3562b38cc88033 0x11dc3ee84e711b1 0x3520fbc4c10986) (w 0x35740f48b5d0b36 0x9840c8801901a6 0x19ec1c280df02fe 0x19ec00682611c42)) (q (w 0x660bf80df070a 0x640c8817f0ecd 0x3b46ce401981be 0x1b945e941918fbe) (w 0x2392113c8e31586 0x1d842e485930cce 0x24240fa85c31236 0x2d5c77183d10dc2)))))) (q (q (q (q (q (w 0x3a4400c4599935e 0x7cc769401982fe 0x16cc73b417f801a 0x16ce07387e08b37) (w 0x188a161c2c30549 0x159c29d4767939a 0x1f463898a808f5b 0x110a42bc0e70fa9)) (q (w 0x3bb46a9486188c2 0x2ebc00681ed03ce 0x27365d281889247 0x98633d8a3d04c1) (w 0x3e40a7870f1d05 0x2a064db8bd08e1f 0x25622d9c5b31bfd 0x26a40c6495988ee))) (q (q (w 0x2d762158afa9353 0x36b44724b7594b2 0x35245d884070a96 0x23ec30388ff08ee) (w 0x3e45ab86df13e2 0x2c0404d88cd110a 0x5bc412880511b2 0x2e405f816502b6)) (q (w 0x6344124b95827e 0x1e325d2c06d0122 0x240c46c8dbb109a 0xa441b2867b0cfa) (w 0x9c440281f505be 0x27c44e287090b4a 0x209436f86e1172a 0x2440478ba50ed2)))) (q (q (q (w 0x23cc44282750112 0xd6a3c6cabd06ce 0x23c3b48b950546 0x21363c68a0b0112) (w 0x1b843848e5905bd 0x21344428275174a 0x1e363c6835b0522 0xd604780351395)) (q (w 0x1e363c68b951781 0x562426c8cd01f2 0x23343f389cf124a 0x23fc3c680f901ce) (w 0xd346eb88850c0e 0x19f43528bc911e6 0x2cc4426434d91f6 0x221464480c3109b))) (q (q (w 0x2f241a68dd106b6 0xd365ca800b000e 0x1b45988cd71199 0x3224061888504ea) (w 0x2c00382910546 0x2af419a49cb85ea 0x272c1ad895f058a 0xd365ca8bc9069a)) (q (w 0x2440cb80e30f19 0x2e545e4834d104a 0x27a44268824869b 0xa8c64480c3110a) (w 0x2c5ca834d06ca 0x78a1a6cbc9000e 0x366455a8a23011e 0xd345e4827d06c2))))) (q (q (q (q (w 0x1da23c6c34d1782 0x1e3433e8a23006a 0xc546544035869a 0x1f9c15182eb063e) (w 0x23cc07c80e9110a 0x2e2c466431581c6 0x8d40488825062a 0x23c3b4803504de)) (q (w 0x23fa18ac1f30112 0x327a18fc6071e52 0xf4435384c30cfa 0x29621a6cafb0b6e) (w 0x10ac5af850b124e 0x1904311834d087a 0x29621a6c8f308c2 0x188c2158b5f1df2))) (q (q (w 0x1e36150843d0872 0x1694240842f0b15 0x31dc2a08c711bc6 0x2136150867d02de) (w 0x16542a18ab10ef9 0x170c35284490c3a 0x130c1e885c7087e 0x2e2c46688d908ee)) (q (w 0xd34472884d0efb 0x23fc3c68b8b119a 0x23ec18f8ca90c0e 0x23c3b481f311e6) (w 0xd411a826f0112 0x24243b086e11356 0x2c621a6c315174a 0xbac40288af049e)))) (q (q (q (w 0x16944af80bd1206 0x31dc2a08de314b6 0xa84479867d02de 0x7dc50188e485d7) (w 0x1d841a682eb0efa 0x1b8448489ab0e3a 0x1e345c588cd174a 0xc7c654860711fe)) (q (w 0x7cc47988fb062a 0x9bc044808f0ed2 0x352175c035046a 0x192416843158af2) (w 0x11dc4c0431f8276 0x53c1b78344869b 0xa5c17b8ad68efb 0x30247544217842e))) (q (q (w 0x38dc3dd478d8826 0x90e12183ac909b 0x24da466c93d1131 0x35e447248f38122) (w 0x141ee8c8a927b 0x292a1eecd0502da 0x28946b1495f83ce 0x272e1ee809113d2)) (q (w 0x5941ee81691d85 0xbfc3d043dd9396 0x272e684882e8f43 0x1f8c72486070fc9) (w 0x22924d1c9a31dce 0x2b6423080630f6a 0x22c412d8c1f1932 0x23ca031c0851156))))))) (q (q (q (q (q (w 0x18e45480631e0a 0x271a042c15713c5 0x24456c8ec300ca 0x1ed608883e102af) (w 0x1a8434f85f70e75 0x144425a41f183e2 0x1cee0058ad9091a 0x22a646884df11b1)) (q (w 0x612501c0d10309 0xc7c2cf40dd81ba 0x38c04d8c10863f 0x292e623818d0ff2) (w 0x137c04d859f10f5 0x1c045b880e309ae 0x1a12558c4770986 0x1fe44678da10aa6))) (q (q (w 0x1b844e289ab1562 0x371a3fcca4b0dbe 0x1d8c3308c6f09ae 0x205c2a980290f22) (w 0x1fe44138a750fd6 0x38c04d8e6e8053 0x28dc067831e8ff3 0x27144d5868503ee)) (q (w 0x1fe40c686df0dc2 0x236c4a288190c66 0xbac6318a030052 0x172469989db1d72) (w 0xd5c0488ced03e6 0x75c1ac867d06a2 0x8fc11e83d100da 0x319c62b844316a6)))) (q (q (q (w 0xf2422b842b086a 0x17b42d8860514b2 0x252c46c402984aa 0x36c3848247063f) (w 0x2d2c1a187dd0e2a 0x228c43c836d052e 0x91e44787fb11a2 0x152c5ed80a90b29)) (q (w 0x213c47288af100a 0x2fea054c89b11e2 0xd5e2a584df174e 0x21ec0a3836d13d5) (w 0xd5c44888c3114a 0x252c4d38700886b 0x1ff43fa829709be 0x2a421a87f30fe2))) (q (q (w 0x394c4dd443588ee 0xbd4380873b0e9e 0x392426b84ad0a1e 0x3741238435093a) (w 0x81c59280d70556 0x1a4433c822b15b2 0x2c2fb868d0d1e 0xdc6d9805700c2)) (q (w 0x111c1e884490b62 0x18743498d7300ba 0x8fc6338d5503ea 0x954014867b0476) (w 0x19ec633823e8053 0xa464786010862 0x326c28c402984aa 0x359444a82f50646))))) (q (q (q (w 0x19ec3528ab90ce6 0xb7c17a841e80af 0x245c14b8c9b0082 0x2c2c06780f31382) (w 0x1a9401c8d8703ca 0x2352030c4d70786 0x15c03040cf9752 0xc5c648405789ae)) (q (w 0x15c1498de71a96 0x26ac38084d70b3e 0x1b8407180e90e12 0x11dc0a789431e0e) (w 0x2445e48a09019e 0x263c06b8a2f103e 0x1a3c33c867b0052 0x2d4c2fe81f30d1a))) (q (q (w 0x16c41e4803700da 0x10c4215843f07a2 0x7d41388a2e806f 0x33a01bc029006e) (w 0x26dc0c740578cf2 0x32d44ca846e80c3 0x35c4c7812918b2 0xa5c03080e301f2)) (q (w 0x20c504814f1772 0x271c10381f500da 0x28bc40f827104ea 0x180c53681e700ae) (w 0x19ec01486a5006e 0x1bc1f30cf2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,1026919682631073959),(6,1581239),(7,1026919682631073939),(8,657604719695413264),(12,139102583791803),(13,2535548817783202240660741470543901),(16,14362787926),(17,1425454),(19,16711950537),(20,16846266539),(23,7969961814377792397450),(26,1116995523670524024),(27,1139548710542090378),(28,74961665921321318558793817),(29,539798078008911616779177132054),(33,134704805904599),(35,1589803657770491930),(36,69288159443515199456957111334787563537),(41,262472608174237058549099806754),(43,139105067204698),(49,9298127392634360291392),(52,136355549823191),(60,163421989087055435124835434502),(61,72846045642423973819949147),(63,11745239175),(66,788217356501565579),(77,100617260753046),(79,614082942625356764696279244815),(81,106115490029747),(82,86448526675474818955157523),(84,5030592236878516348427212140724304),(85,33853797089749560520400902),(86,1013431425616298014),(87,2028471242300489109506482273075206),(88,118761685909702),(100,1414215499172503607),(103,16107913306),(105,9335178537559492665549),(106,9335079445721964478668),(107,14362820694),(108,16174940329),(110,66498779238556251163148428),(111,139101174456495),(114,96218878566539),(117,136903694557337),(132,12281446446),(133,7932964726946336424000),(141,8855405529915917942896),(144,963870386419859607),(146,14497276114),(148,14497276054),(149,117570471175457090184601610),(150,47688082829932397457944366957449158682),(151,76473708756653132450529452),(168,16711958729),(169,1825580289944514897476308764278790),(171,968370137823592582),(172,132505782640848),(185,8597164623134721302680),(189,12953493683),(191,1135044011469840558),(200,6937138747480824195413878281789495),(231,262473513392659557448776220682),(232,247607957310063223079140941863),(233,23757406307),(234,91819019944070),(235,94018043199622),(236,842273747645841542),(237,124804368777350),(238,1292624905967648790),(239,1000285777286429109445917474850),(240,92918531571846),(241,95117554827398),(242,99515601338502),(245,9187586560122657620120),(248,76473782548150619974631605),(249,227),(251,103372308143979641864503318),(252,26106216547),(253,1324083581899038726),(256,139102919508173),(258,12282355847),(261,1499271),(262,9076816006644751515782),(267,52174349017583590204059190791487496238),(268,29233222134314316329596799643072931737703702249482),(270,1026942225639629000),(274,16712081616),(275,4868332967907173238595727684993111),(276,128102769434758),(278,1139547611366039761),(279,61479310120980861581227729059322331170),(280,1116994973847191595),(281,12618117929805699014681),(286,95669055742090),(287,102266125508746),(289,1441187618913361963),(290,262472910368757925716926251039),(292,1414190210337841178),(294,7084252335878412132379),(295,1116998272919207993),(296,1139547609419407541),(299,138554371571901),(302,777520038636113978410867761199),(303,10588723865274370351130),(304,76473450290566918030377134),(308,19647258443765338683424783),(313,130872677099352133174812694),(317,122105197422654854925770786),(318,1126002723327918234),(320,1441252493656334396),(321,1080969473349263407),(323,123616834470152191827386402),(324,960738189015586725194300145681),(327,2271877479334687806636249575604240),(329,963870386419859479),(330,2398346977999168339994),(333,1562782060006268954),(334,6899906541816393212058),(338,102266796671155),(339,100067639189650),(340,9335115471767855325330),(341,102266796662930),(343,16980582619),(344,4340955645010649875449451178524819),(346,6715331001493094449206),(347,14020966716625669070901),(348,117269494288329120636485649),(352,8265123215508995563547),(353,134702658142387),(357,544759813944144032382082695302),(362,2066283061724846432270),(363,1121530462734835865),(368,1116998273120755879),(369,1080966727188471920),(371,2398346976348290105366),(372,1121499123901980838),(373,1116995523670302840),(376,74357534931311790071791766),(377,708174246064032567532456902743),(391,135253957615782),(392,2434136759790973803798492227059736),(393,8080642281020952273055),(394,1139536065151606992),(396,1085492869623161051),(397,87421510402187),(398,9335178522162370076818),(399,767597785800937653287935950886),(402,106115490029721),(403,136902151209141),(405,1116994970222682142),(406,9187505475537685831852),(408,9187505471138766872729),(409,616568497062287809880083726488),(411,1116998273120780440),(413,1116994424628682904),(422,37783211917457661534396445),(427,4464548965035184537629),(430,963203791195364248658964037649),(443,986393883255758912),(449,1139516821147631770),(458,96217066496030),(463,1135012671898730652),(464,1139513522277163178),(479,15168102535),(480,14794739153262386675778),(482,1085492868951908491),(489,179225227747334),(492,136903829151945),(494,118210050777247),(496,124259243778183),(501,14497276112),(505,9224398977979896774798),(507,16174882958),(508,188572754444368),(509,14631510217),(512,16643981425),(513,111830250545357214578073655),(514,8855279414832968810608),(517,12765628834200420605963),(518,1544767111539646486),(520,1026937276897755275),(529,29319808829440772280672285),(530,124523344331401877609070604),(531,13758939278),(532,121509995192518),(534,1540281106246066198),(535,16175046861),(537,16175046873),(549,9298280537012527620276),(553,1080994216388550838),(556,125358554357905),(559,3547423),(563,1139547611097473229),(564,1026944424327389329),(565,1121528812729204888),(566,11745288327),(572,247614305056154502556540813318),(573,1445688469694636074),(575,74357350635025433149751443),(584,8855446083206707806350),(585,16617236399593237087901235419493253126),(586,123709823778905),(587,124825907809688310046449686),(588,9076811512392046551190),(590,139104932995288),(596,8892375604000712237256),(597,1121496924475826326),(614,9076770979995400331402),(615,9187586552427283947670),(617,9298285045563178573999),(618,9150548933144977547322),(620,123314123386405015691821122),(628,623996741465752980966154403894),(631,1950108670390165518),(635,1026944424662982860),(638,824246153117777944),(639,1026940026482163865),(641,9335174027362191548629),(642,9335178535360402260172),(643,135255500832903),(644,10588976083897812246553),(645,1026944424662892697),(647,1121521666105114777),(648,14564114486),(650,1117015867454570648),(663,1112489175263993910),(665,26297162157928486757777430),(671,11437526291494759424041),(682,64470093344386203849763575853694189585),(687,2515266406971510306941989988876316),(688,168796671290074395025922142542957067337753),(690,9150666047630171045977),(693,106115087360146),(695,1139547061341610189),(698,118761685377162),(699,1026944424931295389),(703,1139536064882999453),(704,1108013066850001065),(705,9335137963375833579550),(706,1135030266232520860),(707,33853797089752859659304994),(708,120410953351373),(712,37783396443450693088903193),(716,337597663219939438413857845279017801039894),(717,134702188298408),(721,1621353595046060072),(722,8412566580757211185309),(726,75264709154587797827715240),(727,37782289463144991978414102),(729,1013393482733314071),(730,4464359791307088150553),(738,103371201177208931308200006),(741,70426090750056705800208439),(748,127243907094933251748798519),(749,1117024664621220008),(750,132506319249577),(753,708174245916458614943049252976),(757,554652149554246349471216975898),(759,37783101309056311880015901),(760,136905372655821),(765,132505111470253),(767,136904768766118),(774,213862528663598),(778,4612194978517769224241),(779,4464621025927824416824),(780,1139531116342124698),(790,1666395639909113906),(796,1126023616599343309),(797,117570471193471488694116358),(800,16175136993),(804,138555110105305),(805,138555110105268),(806,136355885252788),(807,138554908508340),(823,986394433817034909),(824,9335043413625940902090),(827,8892357587952868188364),(841,1139548710609158337),(842,9076635854963142418601),(843,16443482301),(844,9335137994166387826877),(852,14351864145614343323654),(853,11843201539279130345503),(854,14499438098204019736582),(855,106692020515468872425857046),(856,14315123789751604543522),(857,14942159955973048975366),(858,123615100291544634567647238),(859,15089887040847405711394),(860,1139540462862303419),(861,626473226929687871399392805064),(862,36574286156395326885986360),(863,3547451),(864,1860019085455581206),(866,8154447284910452949134),(870,3449113),(871,3514649),(872,3547417),(873,16912449583),(874,3579078226246335963158),(875,119860056383630),(876,1950154857059180566),(877,3547421),(878,4612231002365173915704),(881,3514655),(882,8855419025868775497821),(883,14499591230488700059682),(884,4464503917492159569945),(885,14794739135668052885538),(886,14499591248083033849922),(887,222108865871918),(888,3579082731499056455706),(889,3186983),(891,118761685508231),(892,102266326843558),(893,1585335794821455960),(894,3383599),(895,136128400686889749762659555718424179056646),(896,1540281106246066246),(897,3579078225699868450838),(898,1445687919737495574),(900,3449143),(902,3547447),(903,29622040279825436784189454),(904,3383611),(905,3416379),(908,13872496542762679066649),(909,80273610948675),(914,3547457),(915,1107989424464371878),(916,36573585072016539659739153),(917,3187015),(918,132506989699153),(919,11745353863),(920,14942313105852063088706),(921,15052993570294320398402),(922,8412728728487953268889),(924,138554975666362),(926,711649014735487006),(927,12282355854),(928,693273021356469244245145993233),(929,1441218405574606903),(930,130304611573929),(931,4612231004015582208029),(933,3579082731499056455702),(934,3514711),(936,1080944184179867760),(937,3383643),(938,1292583126337929242),(939,1008927827197239452),(940,3514715),(942,103916131229846),(943,6752224489090489335836),(947,9335178533710866219196),(948,1116972981198831736),(950,80273610948714),(951,9113533846158822236303),(952,9150404801458388541468),(954,916151800548384049512738865168),(957,124528251687765581784162329),(958,94905288935630121780789279),(959,1026919683100868776),(960,1108001519159402643),(961,3416435),(962,3039519),(965,103670001262959567227592760),(966,8412701701392093651083),(969,13288718417),(970,1441187618846343197),(973,114359880827019),(974,8855301915236033339451),(976,4612231004564197138461),(977,1067467474655035534),(978,14057504466034205032536),(981,3383667),(982,9335178524913632428186),(985,124528251687765581851271193),(986,1017931725031071895),(996,4612231007314788409400),(999,11437526291493953937430),(1000,1878034033922203690),(1005,131954281111616),(1008,123709487775768),(1014,9224214307853307166858),(1015,66499000716595771439530130),(1023,810742502202245148),(1029,981904030208016530),(1030,11678236702),(1039,16107651130),(1044,1121520566459113619),(1045,95667310641286),(1047,819735405792378934),(1049,837749804301860922),(1051,864771402066083904),(1052,3394610782210705539086),(1053,9150449853955188408377),(1054,8855419042361449373723),(1056,707150362641645626),(1058,1008886590141939808),(1060,4464634531228745654297),(1062,9150449851753615007760),(1064,10551947485560401289245),(1066,1135006073687965820),(1067,6862873374452841963543),(1068,27808651550416138681237526),(1069,1117016967033315536),(1071,136905372663992),(1072,132506252296334),(1073,4612231002365173923896),(1074,3394610784962370650134),(1075,8117553800061904306330),(1076,3357703786013183385614),(1077,72844901917263208792785049),(1078,11584825526706189361181),(1079,100617059221555),(1083,87421510402183),(1094,8265105217604838694970),(1104,9298276038363923882136),(1108,9150593986729276547159),(1120,126035128903319903525101618),(1122,4611951758295274070030),(1123,4611951758295274070038),(1126,8855301948774091194429),(1135,1008905284121591904),(1145,1026938924285812886),(1147,9298276004824792498293),(1154,125359158403281),(1155,13557637262),(1156,3383583),(1157,2629919),(1158,4611951761044053139481),(1159,9150593972441799458873),(1160,2398346971400487780369),(1161,9150666047626010296409),(1162,1288079525166702614),(1163,112713499271313),(1164,2398328957551734112270),(1165,3449209),(1166,26599578080275080573018134),(1167,1049458571690107018),(1168,8264979067335235330075),(1169,1139543209829310621),(1170,132506453704913),(1171,1139543211977171160),(1172,4464634536726706651192),(1173,1589820698321461262),(1174,3088695),(1175,2892091),(1176,9597673518),(1177,74962477695180543993905350),(1178,136905372745871),(1179,125358755201166),(1180,1026940026280788110),(1181,10551947485560669921311),(1182,9150593986731289845789),(1183,13959225359),(1184,1585329197751664657),(1185,1288079525166702606),(1187,123708346867854),(1188,968374535870169230),(1189,11437526296992653131814),(1190,16175079625),(1191,1108003719860527254),(1192,1288059732078305294),(1193,26599578080275080573018137),(1194,2629947),(1195,8154325639884241059904),(1196,3357699275268341096477),(1197,127558516924591),(1198,132506252411095),(1199,138554639851689),(1200,2398346971950243561486),(1201,9150693078024834457798),(1202,1121528813668958412),(1203,8338896695302831661195),(1204,1139513522008596634),(1205,2048215),(1206,963850593868234838),(1207,819742552952848430),(1208,1670901989187977272),(1209,3514721),(1210,97025189417681388663668792),(1211,29319845686888028321480733),(1212,19647110851797799667941390),(1213,15168364583),(1214,4612172457769041354800),(1215,4612231004014441267229),(1216,37783211917454912755327005),(1217,3579082731499056414794),(1218,72845455040332552609693752),(1219,2580767),(1220,1134987379708313724),(1221,1116992773347090489),(1222,1026944424931451089),(1223,14430109898),(1224,1139536065151606984),(1225,76472970792329436978536602),(1227,8264857497636577525856),(1228,125359426797777),(1229,3383607),(1230,36574286156372784414244886),(1231,4464634531777360658488),(1232,2629943),(1233,53174069194956872113651094954128490518),(1234,188030850195478),(1235,2810167),(1236,2066283055127776641038),(1237,3449175),(1238,1292580927314640918),(1239,3247018808627060531226),(1240,3383639),(1241,3088727),(1242,10588822942266880737311),(1243,1292563332980850710),(1244,100617059262603),(1246,1139536064883155144),(1247,1396148323769171990),(1248,9150593984536427307062),(1249,2892119),(1250,3416445),(1251,11745443999),(1252,14315123807345938333762),(1253,7932816104309470052406),(1254,7120708955068552134678),(1255,1108003720128569491),(1256,96218677297291),(1257,132505111158926),(1258,16980558011),(1259,9113682484737734762638),(1260,106115422945453),(1261,138555177181355),(1262,1139531116678127770),(1263,33853797130285256305639458),(1264,7932924192900087103622),(1265,788217356300238987),(1266,842269348257251467),(1267,132505782640785),(1268,96217939001494),(1270,1414163272303042586),(1271,16980558043),(1272,3416411),(1273,27506309415048039130251290),(1274,8855504632201826754742),(1275,1558296054712688666),(1276,16107405340),(1277,9187582063123053093072),(1278,842273747377504403),(1279,7674737343057508827270),(1280,1112509519048122522),(1282,4464634540575601393744),(1283,10604126238),(1284,16107421726),(1285,100617059385486),(1286,914331341415366795),(1287,114361491644555),(1288,1134992872366907451),(1289,842269348727087243),(1290,9261130318940826394688),(1291,12482723887),(1292,12483674170),(1293,2398342468350616248334),(1294,1134992875118403645),(1295,188022327369750),(1296,2398328957551734079502),(1297,11745443979),(1298,12550791307),(1299,972895731307700371),(1300,132505648308360),(1301,136904365695145),(1302,16175014089),(1303,1966254),(1304,4612231007314788417596),(1305,15033172015),(1306,15033811040),(1307,1135030266030686301),(1308,136904365760681),(1309,1080987070167130256),(1310,1139548160853024941),(1311,13959807111),(1312,8855401009271242760281),(1313,614074481362280256629311094918),(1314,1441187618644942865),(1315,35062206468091818094813210),(1316,119860056146058),(1318,137454591271054),(1319,1711436585998450748),(1320,4612208495362153349176),(1321,11141234734),(1322,37783211917445566571151389),(1323,3039543),(1324,138554371571884),(1325,1126002723596443802),(1326,1112491924714332314),(1327,37783396497499936803749944),(1328,4464634533428104454169),(1329,102816082665614),(1330,1433735),(1331,55314813283370765346365466),(1332,3357600187830269042717),(1333,9298280544712330510548),(1335,1693481561117065272),(1336,1693419986251063352),(1337,9335178537559157080281),(1338,1135043456143368222),(1339,16576872534),(1340,1116998267818156087),(1341,13959880839),(1342,1666400589724663858),(1343,13651153631024446398519),(1344,26296165943667166770544654),(1345,1026944424864317652),(1346,93468891430958),(1347,4464580488031405129753),(1348,1396148323836420118),(1349,4611978784842518552598),(1350,1116976274834137143),(1351,2398346977998631288847),(1352,1126003273486229651),(1353,96719895442927891903873054),(1354,9150593954294085918775),(1355,11807033205447031865392),(1356,1589837195895308344),(1357,96216797241383),(1358,42041906513829067936818363807138512918),(1359,7084369466306188484638),(1360,9335079442422691348680),(1361,9224358443384227455123),(1362,136355885293748),(1363,12765583798204147130397),(1364,68916704763853643288092819),(1365,16779255991),(1366,1139548157295632477),(1367,990912328639144083),(1369,111063963394187),(1370,103915594293390),(1371,788221204657979531),(1373,134704537428114),(1375,13651613032277540520018),(1376,114362498277535),(1377,8855256894083166822423),(1378,132506252443864),(1379,4612208489316382900253),(1380,13873036977466138828856),(1381,1139544860908855483),(1382,1080959577744744497),(1383,1116998273120706712),(1384,977377337078399129),(1385,9335169517714377744557),(1386,118761685336198),(1388,14430060686),(1389,119861331779735),(1390,7084252354570109820987),(1391,11409866798),(1392,1121523865665069209),(1393,114362766712991),(1394,981902930227069129),(1395,8043618172539943247899),(1396,9076825023189385207943),(1397,1121521666642092236),(1398,7527046287531336376458),(1399,227051231723542),(1400,116009685147786),(1401,1026944424931451080),(1402,16510574779),(1403,13872496542762007986201),(1404,111063963394207),(1405,132506252296390),(1406,119311374639250),(1407,1441218405574451217),(1408,14429675667),(1409,1130504673822105766),(1410,43524687209912664546598937),(1411,1126020317460406426),(1412,1288077324264357913),(1414,1441187618577784849),(1415,1292566082363932698),(1416,9297978754048064987190),(1417,9187586557925178097814),(1418,1425515),(1419,2066283061724846407694),(1420,1441220604597829661),(1421,986391685037965471),(1422,3579064714900986707990),(1423,136905574121656),(1424,16174096465),(1425,113647919311233919278915609),(1426,8412526041763226640530),(1427,3209985700644520189978),(1428,3579064711049407315990),(1429,3579064711049407315982),(1430,1288061931101593622),(1431,914326942295179403),(1432,14430126230),(1433,9150593984536695742522),(1434,13959913611),(1435,3579082731499056414746),(1436,4280086028447740739658),(1437,32039338462675541940060166),(1438,990912328639144093),(1439,128107064713358),(1440,2066283061724846440470),(1441,3247018815222519611406),(1442,2398324455051618361358),(1443,2398346971400487747601),(1444,136905372442797),(1446,68008497531913405362946182),(1447,11745214507),(1448,1967619063240940104651189438857230),(1450,3615971714397513334806),(1451,1288077325875011610),(1452,4990047234383469608629616620806231),(1453,9335169497371264843885),(1454,1085497817425354950),(1455,119860727742662),(1456,12765709898994048819229),(1457,16175169705),(1458,74357350639529031300923560),(1459,136905574195416),(1460,15101206702),(1461,12765561280205473407007),(1462,1540340479873966102),(1463,1116992771535577142),(1464,3210102802481504575502),(1465,1441220608355999797),(1466,9298244510967039312044),(1467,11437373169657520209951),(1468,73752592536779443454320793),(1469,207262304403512),(1470,9335178537559157080276),(1471,117269494144196338226946082),(1472,12953518141),(1473,132505111224462),(1474,128106058186921),(1475,5050929131561371202732867884040326),(1476,193528073035864),(1477,15168364710),(1478,75565981279698438646292620),(1479,1012721393541574235948121702410),(1480,123617277192009961460531234),(1481,1022417731398590602),(1483,11745411217),(1484,4612095881731566329887),(1485,76471457997153916479946886),(1486,623987670168147298663145332758),(1487,8412728726288929980573),(1488,788223953638449291),(1489,1059751029318375721667851149338),(1493,1693422187489067096),(1494,2048249),(1495,139104932995265),(1496,3394610782210705539094),(1497,1666400589724794962),(1498,1139531116543705242),(1499,2176968032515510190102),(1500,16107618358),(1501,5608458770086332391440),(1502,135255097679911),(1503,12618009843415447429145),(1505,9335174032859279827128),(1506,2048183),(1507,103371201321342811081539606),(1508,11745444009),(1509,931024605758134528723592339478),(1510,113652309244507547402698824),(1511,9076770979996205572249),(1512,1288077325875011598),(1514,9076779987745552105670),(1515,1108018014652539078),(1516,132506319511753),(1517,3579078226249758760989),(1518,1666526483470696498),(1519,9298280541963283046600),(1520,132506990485703),(1521,16175169737),(1522,1121523862846480534),(1523,111612175433867),(1524,1288108114348269599),(1525,986375739837407374),(1526,1819479540909793286),(1527,8855446079355061403737),(1528,4543735167950094162212434165039134),(1529,135255098466470),(1530,113643491624268673533354039),(1531,118761685434503),(1532,9224214310052061986962),(1533,1585333595798208599),(1534,9298167937122211668057),(1535,136902486646953),(1536,8265006121920630620221),(1537,1126015917870137491),(1538,124257297686697),(1539,16174940361),(1540,1026942225773822109),(1541,75264524164657480039145532),(1542,75564800543946590039203982),(1543,102815948193838),(1545,9076635854412245549202),(1546,9224214310052397531275),(1547,1121521666105204940),(1548,13960265743),(1549,118761685704839),(1550,9530122311),(1551,16107700288),(1552,1441220604597854264),(1553,203421664428114),(1554,135805323829418),(1555,1441220604597854256),(1556,1139547610493149365),(1558,9224218816401273946282),(1559,16980074679),(1560,16779256023),(1561,9076640358011872919699),(1562,135255097991303),(1563,57491260978446982670728657867993333766),(1564,1126003273486385299),(1565,135805323829390),(1566,11585037204685372932122),(1567,10603585566),(1568,12885426223),(1569,86447494099215538185011214),(1570,75264524164657480039145531),(1572,1139548161054572717),(1573,16174891209),(1574,235851754438736),(1575,1017931725500956806),(1576,1121530462130856089),(1577,9335178537559492362413),(1578,1932094273827299398),(1579,1085492868750590150),(1580,15571108055),(1581,1585333595798167632),(1582,37782510941182860168781846),(1583,4612122917624928198678),(1584,12214255663),(1585,130304208887976),(1586,12619041168280206852168),(1588,136905372745943),(1589,8117553796212673691791),(1590,12215238710),(1591,12987070844371909402653),(1592,1126020867820175507),(1593,1026941125791981710),(1594,9335079442422825541786),(1596,16510402726),(1597,9335079442422691332250),(1598,9297870667657008095262),(1599,8412701705241055772811),(1600,10589070662788589477910),(1602,5050929127934261315144297748938774),(1603,609134810942670958924904456214),(1604,98416425255046),(1605,981893582163271818),(1606,12618009843414642122777),(1608,101167352111254),(1609,8080619775119255486618),(1610,788210208669253766),(1611,118209245339787),(1613,1396148323836420134),(1614,1441187618846277661),(1616,3579078226250094305309),(1617,103372308143962049745707030),(1618,13651113082135461191735),(1619,135255299653752),(1620,1026919682631098536),(1621,1108003720061845646),(1622,963853891262038105),(1623,132506990469263),(1624,986391685037899935),(1625,1135044011470029011),(1627,11806479192865622056977),(1628,12765556771658043711519),(1629,824246153117778006),(1630,121510397894802),(1631,9224358442834471370898),(1632,963870386017198219),(1633,120410886070411),(1634,1121531563320557734),(1635,13959946375),(1637,10552501480541370179610),(1638,136905372827849),(1639,12617969311018801094687),(1640,56523849896099208473297038),(1641,8855274911783164182555),(1642,100615985512583),(1643,3209985700644520189966),(1644,103916332507302),(1645,101167352111155),(1646,1026919682832433320),(1647,56826413423925238221193362),(1648,842269349062525062),(1649,1126003273486426282),(1650,1126003273486426285),(1651,810742502202261534),(1652,9335169523759611076788),(1653,10201473048),(1654,138554640236716),(1655,842260551761551502),(1656,4464634536726975152184),(1657,9187564040474582171816),(1658,100615112966208),(1659,708174245141695362744783208470),(1660,11409809454),(1661,995415378779332754),(1662,9335151511560124850348),(1663,11585118260681968443421),(1664,8265123232005697019962),(1665,4464634536726975143992),(1668,7932924197847889428614),(1669,16107372568),(1670,9335151509361906786461),(1671,4543804502870635753196970512089228),(1672,56826413423925238221193367),(1673,12618117935304398225478),(1675,15570878630),(1676,135255098253447),(1677,74357350639529033314255022),(1678,4612231007312640450585),(1679,102266997956777),(1680,139101174456504),(1681,824252750724522122),(1682,16712081644),(1683,117269494288334069109948482),(1684,8264843959346414444571),(1685,9335174027362191507637),(1686,131957033476281),(1688,123708615549073),(1690,9335137994166656237768),(1691,1540348726412509251),(1692,16644964472),(1693,9150404799260976144438),(1694,1117024664621293736),(1695,9150666048727602815144),(1697,1117015863091470423),(1698,916150590515489564037988368414),(1699,986380138286637190),(1700,1558295504688332826),(1701,1117015867252736089),(1703,1008889886528970839),(1704,9150449851754554531870),(1705,139101174431917),(1706,11745411211),(1707,9150666030035837517881),(1708,9076635854963142459558),(1709,7121294485151041167390),(1711,12349530158),(1712,128104850071694),(1715,16107430031),(1716,102816082550923),(1717,9187586560124805365912),(1718,75564800543955386132258950),(1720,130304611573926),(1722,1008923974476578905),(1723,10552375365460568563734),(1725,11437769533703795957782),(1726,11806479223652350386231),(1727,1974501),(1728,1108009767174193295),(1729,515043205641529215043431448602),(1730,11745321099),(1731,9150693078024834056358),(1732,4612231007314519744541),(1733,65289853522526062416937096),(1734,7504778787480456067901345979760674),(1735,8855148803294063091727),(1736,1121531562716274869),(1737,981871590654828571),(1738,9150693078024834113671),(1739,1562782060006227994),(1740,1116991675178483832),(1741,824246153319178382),(1743,1135009371148263485),(1745,9150693080772875026582),(1746,6715326496793754263686),(1747,1085482419765870744),(1748,8412584596256037658792),(1749,968376736571383955),(1751,74962477695179441596391592),(1752,9150693078024834195622),(1754,10469908508),(1755,15570755759),(1756,1135039055613829232),(1758,7859263338288086687922),(1759,136902151209129),(1760,9076748446053338235030),(1761,864770300876505137),(1764,37783396384898398025883670),(1765,104577839258251313914986555),(1766,75263934283211826116313222),(1767,9113515811417938247800),(1769,3579078226250094059542),(1770,74961702814812763639717946),(1771,101167352135855),(1772,87421510402193),(1773,824254949747802259),(1774,986391134476779675),(1775,11745411231),(1776,12282355871),(1777,1139513522210095258),(1778,519992851802214254281273122905),(1780,9335151504965135564988),(1781,98967590600810),(1782,139104395853997),(1783,80273610948655),(1784,9076626847213997572243),(1785,87421510336535),(1788,9150427321111833264248),(1789,11744403495),(1792,16643981359),(1793,87421711368216),(1794,837765749502435463),(1795,132505111339181),(1796,16175136913),(1797,11437373169657520111647),(1799,1441187618913443865),(1800,1324083581899038743),(1801,131956428595296),(1802,16107962464),(1804,1139544860841705629),(1805,14631157850),(1807,1540350382927732823),(1810,1085497263172845720),(1812,122408351372412926619615298),(1814,123315045737123898500644930),(1815,9224218816401206624403),(1817,123617129618052973334986786),(1820,1751925546499235846),(1821,96723215973965195295293487),(1822,9076635854963142344851),(1824,990912328974688403),(1825,120410483187851),(1826,132505849176203),(1827,9076626847211648532614),(1828,136905574195384),(1830,86446239720618525130047535),(1832,8855419025868774957083),(1835,123314123386407213708361757),(1837,3209999211443200974874),(1838,16712081633),(1840,36573585126071831024336951),(1841,86746183418917939254255642),(1842,9298023790046486437952),(1843,206716307021912),(1844,79167991570447),(1845,95667175546895),(1848,11843201539279130247199),(1849,26296534905579585715617823),(1850,20771215915288153484462613428554760226),(1854,74960116241692341310070841),(1855,4612231007314788409404),(1856,1080962878159519856),(1857,13651032017342168522807),(1858,138554640236733),(1859,1135026959979126877),(1860,16175169681),(1862,3357703786015062482966),(1863,1288061931101593614),(1865,9335178535360402038965),(1866,1966127),(1868,9150566947541339070491),(1869,11409670190),(1870,98967590600817),(1871,1288055334031769617),(1873,16980336823),(1874,594277109926342004159474753558),(1875,106115221528733),(1877,990912328639291546),(1878,120410952876179),(1880,1761446),(1881,8117553796213345149082),(1883,11745443985),(1884,16913408169),(1885,16711876777),(1886,10200932376),(1887,132504439890062),(1888,120407194779787),(1889,788217355763269766),(1891,8412728727938801524939),(1894,1135043457753980982),(1895,74962477695179439113060486),(1897,9298280541963148509358),(1898,8855279415932480438384),(1899,1080980472493310064),(1900,684613670927802423),(1901,1085481871889260710),(1902,3394610782212584628246),(1903,609134810942670958924837101590),(1904,4543799551110257259754182165364767),(1905,2066283055127776673814),(1907,11807033199947460124720),(1908,10551947467966604615705),(1909,842269348123074694),(1912,16980304059),(1913,71636972226331059042861204),(1914,963857191877664907),(1915,1012672734756945604285275889698),(1919,124258102993062),(1920,13289054374),(1921,124258102993071),(1924,3209999211993493659677),(1925,3209999211993493659674),(1926,1400667868462891030),(1927,8855202854738076377137),(1928,93469629595694),(1929,7084369463005371957271),(1930,127558516924462),(1931,3357676757270472679438),(1932,96722330575308749361905720),(1933,8043492038211044360221),(1934,1126006022265495725),(1936,116010692018355),(1937,11745443975),(1939,9335178538109181067445),(1940,132506319184041),(1942,1139543212178546909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521488 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c2030c67b0df1 0x19ec1728d551486 0x2c0c51740f388da 0x148c5718d92831f) (w 0x150c2bf8905043a 0x9e40488a088477 0xd0c4f6822b029e 0x207c14b8a2f00ae)) (q (w 0x274401b42478cf6 0x91c1b386a30052 0x28bc40f85110476 0x63c02b86790cf6) (w 0x1d3c3a486bf13e2 0x2fcc33483d10e02 0x135c0f985ff0b8e 0x15c33d80d708ee))) (q (q (w 0xde32e86a5194e 0x17020c7c06d0f25 0x7cc35280371a5a 0x2c2201bc1f31716) (w 0x6f4149423b8a12 0x69412742478356 0x27ec35143c38356 0x841498dc8883f)) (q (w 0x67c43c87d315ca 0x15ec2b4888708b6 0x221443f857d0aee 0x2b145dc4431849e) (w 0x6dc21844358a22 0x2e7c0d88027086a 0x2ee4230851110fe 0x16ec3d18a588863)))) (q (q (q (w 0x9dc2328e091d12 0x241424e44358106 0x7bc4de85d70c3e 0x19a424e446f8bf2) (w 0x17e42378c490c42 0x9741d4446f8cf2 0x1c94011823105fe 0xa5c35f83430e1a)) (q (w 0x97661286a68463 0x314c2fc862104a6 0x198a1d4c67908de 0x1a6417f8c490c62) (w 0x8c458a879911f6 0xe341b381ef0752 0x314c2fc86210b92 0x8a118c67908de))) (q (q (w 0x8c4455860b04ba 0x17e43108253147a 0x8c633c846f18a6 0x4943188b33133d) (w 0x312453984a508c2 0x222441d8699079e 0x7bc16982311136 0xe341b3856f147a)) (q (w 0x314c6f685f917c6 0x3432118c67908de 0x7b455285f9145a 0x7b41c68ce884bb) (w 0xea6666857e871b 0x190c0f78925083d 0xe7424e85f90d46 0xea62fc81ef0752))))) (q (q (q (q (w 0x2f845eb425d84ba 0x107c0f7857e883f 0xe7462986a503e6 0x24a2237c5f90752) (w 0x6c422488911666 0x12b641d87d50c46 0x137c2cb872d0cc1 0x1eac3c7878712e6)) (q (w 0x206c0cc87de8a13 0x117c49d8509158a 0x29842568ca50f12 0x974491838d05a6) (w 0x11bc35183a90c62 0x12b625b85f9073a 0x2b1446884df1251 0x228c17f86230892))) (q (q (w 0x9744918231095a 0xe7423786a30c62 0x49401044ad8bf2 0x129412e82d3095a) (w 0x1a8c1d481ed0c9a 0x12b62fc839d08de 0x2094284c0e5123d 0x2c5422f893b0c42)) (q (w 0x4940108ca50f12 0x12b446c889b11f6 0x1a8c318864d094a 0x8c40f682d308de) (w 0xea41ce85f9071a 0x1d5c3b3425d84ba 0x1a846a98339037a 0x2ebc2fc81e703da)))) (q (q (q (w 0x10bc351439d872e 0x7bc0f6864d079e 0x20121d4c5f917c6 0x10be412889b1e12) (w 0x2c9c26f86f11031 0xb4c14b8d930bd6 0x2234211881088df 0x843f9888f1122)) (q (w 0x3c6c3f544ad85a6 0x364c23785eb164e 0x8421784ad052e 0x128c1d4442f85a6) (w 0x10bc6d184d10d46 0x6f409d81a3026a 0x19ec6a982f50672 0x2ebc1cb839d0d4a))) (q (q (w 0x17e40f381ed05a6 0x13421cbc25d0462 0x71a1cec6a51b16 0xe5c12e85f91d12) (w 0x2fdc114839c8753 0x11be27d895c873b 0x8a409e43a98752 0x1bdc1ce848b016e)) (q (w 0xe7608386a5179e 0x18841ce845709fd 0x8c42fc81ef0c46 0xe5c0f382d3066a) (w 0x79e1d481a103da 0x225c23b84df17b5 0x2c5446a88fb1002 0xcd61698021146a)))))) (q (q (q (q (q (w 0x17e40f7841f1a69 0x8c419a81f30d4a 0xe760f3867b04ba 0xea67058c9b1021) (w 0x18842308509085d 0x97411885f90c46 0x188a20fc1e70cf6 0x107c19a839d0b3a)) (q (w 0x97411885f903ce 0x179c74141e78cf6 0xd241b688a31156 0x1b7c389878313da) (w 0xa5c07c8b570076 0x11bc010403b9b26 0x8c40d28d510076 0x19ec0f3883b04ba))) (q (q (w 0x71a01dc2d3072e 0x8c3108e890a12 0x79c01d8a790c16 0xe5c12e82310bf2) (w 0x18840b98da68077 0x8c42fc8b150c46 0x5ce169803b04ba 0x20044558a69112d)) (q (w 0x93c0b981e791aa 0x97411882d30076 0x288a01dc67b072e 0x349401d4173846e) (w 0x934451403b8bf2 0x9362fc8d24846f 0x150c79685951121 0x25cc33186310d36)))) (q (q (q (w 0xeac39087231236 0x172444d883b1112 0x34a446843358c42 0x25cc4f68595073b) (w 0x107e38e87230e22 0x1fd42ca8147008d 0x107c1d58f191146 0x107e0a388d8808f)) (q (w 0x27b411b877105fe 0x243c2ca876b0d7e 0x150c79682d3008e 0xd9c6f68449066a) (w 0x974126838d18a6 0x17e41cb803b0462 0x198a023c2d303de 0x11846f6442f96f6))) (q (q (w 0x228c2ec88d088df 0x27b4523871511b2 0x18b4133831e895b 0x266c38887ab0686) (w 0x271c0118e3b0e3a 0x842568d93046e 0x18c423780431d12 0xa5c0238a731892)) (q (w 0x188422485c9066a 0xe341b382531bda 0x7bc169824d18a6 0xe5c12e82310bf2) (w 0xbfc21740438076 0x7be20f8804808f 0x1b9c1ba85f50d15 0x941e987370dda))))) (q (q (q (q (w 0xb6211bc21507d2 0x1f0a126c2db1c22 0x3a74740425d962a 0x2dbc3bc8bcc84cf) (w 0x221443a887d1c52 0x1284242431f9236 0xafe15f82a4866b 0x21221c6ca41044d)) (q (w 0x3b4544441f8c66 0x326c52b8e82885f 0x1216251848488df 0x23ea256c1691829) (w 0x200445588810f42 0x2f6c40144d191fa 0x82413c45099132 0xa6c55342798116))) (q (q (w 0x22644018883119a 0x148e5dd87c08a33 0x1d344b985930321 0x15de75d83328323) (w 0x59461c826f1819 0x35fc3038ed68af7 0x37ac1e683cb078e 0x15ec1c483c78012)) (q (w 0x82433d84ad03aa 0x322a1e5cc2f03fe 0xf360b68df907be 0xf2e01183cb1bbd) (w 0x1f5c4588477083d 0x1d3c39287431146 0x15ee64583d103ee 0x1fa4273849715ed)))) (q (q (q (w 0x1c844e2891b149e 0x150c1d5871d0e3e 0x38c2bd837713ae 0x30340cb824f06ce) (w 0x14bc048816519de 0x3b0a2bdc6a5095a 0x12b4328857b14ca 0x35ea2bdc6a50cb2)) (q (w 0x93c1d5871d1336 0x32546b68cef06ce 0x65c07188af0a5e 0x19642568651079a) (w 0x15ec53280910d4a 0x2c6a1e6c6590042 0x1c740fb83ab06ce 0xb74385899b0e9a))) (q (q (w 0xa8467780e3049e 0x37e46cc8ce1032e 0x2444428035115e 0xb7417e8d0a895b) (w 0x1444260874f0e1a 0x7d44ed833309ae 0x7ac004459d83fe 0x307a004c35b1b22)) (q (w 0x3224004859d13b6 0x594677819701c6 0x7cc68c80910016 0x16ec1e881ff079a) (w 0x2b4409a86748013 0x3b0c4f281691982 0xf442dd84ad0012 0x7d41e681f31a32))))))) (q (q (q (q (q (q (w 0x2382004cddf03fe 0x7ae30388fd0c2a 0x246b48af51491 0x3382004c3cd0122) (w 0x282c5098d2313fa 0x12b604882070416 0x1d3c38682dd1771 0x18841e881f70b3b)) (q (w 0x19f40148c8b123e 0x377c0fa85b18d4e 0x38c32e8cef049e 0x2440b281970016) (w 0x241e6809104ea 0x3462004c4ad0042 0x35a476145d783e6 0x261e680090bae))) (q (q (w 0xf364f281a31981 0x21543ff8ac711bd 0xdfc13b81ff11ee 0x19446068d4b06ce) (w 0x6740d58cef0d4a 0x299476181650122 0x175e2568009079a 0xbd42d88d6b0659)) (q (w 0x24413b83b303ea 0x1302196c3cd0042 0xd44196459d8b3a 0x5940cb80e319de) (w 0x3b0c0d585d70d4e 0x2425683cd14ca 0xf2c04882750122 0x65e3198a6e8013)))) (q (q (q (w 0x22c2004c0090045 0x27da196cd9f15ba 0x181c47543cd8aa6 0x2cf2256cd7f11de) (w 0x135c33045b18ad2 0xbfc26f86168baf 0x76c5c58cbe8bb3 0x2f4015808715e2)) (q (w 0x12322fac5290a56 0x330c24645fd8826 0x2f41ca873e8c03 0x12fc4d98666872b) (w 0xe561ca880c8c07 0x19cc172c2e51d61 0xf142088c568c0b 0x1f456a43c5895a))) (q (q (w 0x10462628c1b088e 0x22457881d704e1 0x28bc2628c1b017a 0x72230ec4ad18ae) (w 0x2e1c47f461f801a 0x22b451082f5061a 0x182430f87e115f6 0x8c086800d01c6)) (q (w 0x132c2628c1b017a 0x129403683950822 0x72230ecab30c3a 0x8c30e828315f6) (w 0x1044086800d1566 0x75c13880928507 0x2f4141861d95e2 0x111c20884c51836))))) (q (q (q (q (w 0x10460a787548507 0x96c51784610391 0x4360868445001a 0x3252208c4111229) (w 0xa0c0868023141a 0x43605e84c51836 0x2f4086805f0c39 0x17e14184c51836)) (q (w 0x132c262860500d1 0x116423281f3094a 0x12b402f807d088a 0x306c26582e51c8e) (w 0x167a02fc0bd098a 0x2bc4780410d8d8a 0x22ac73188968507 0x17c24642e5962a))) (q (q (w 0x137c5a14605817a 0x2b140368a350c3b 0x2c54517844711f6 0x2aec25084a318a2) (w 0x3bd423880e30912 0x35c2098ab3072a 0x2f414186050c02 0x2e84505405f80be)) (q (w 0x38c0c6806d1cd6 0x31446028dae8507 0xa0c72281f3145e 0x130c3a7865908be) (w 0x35c2448abb0942 0xe5423880e30c02 0x2f4019811f07a2 0x2f4246805f0992)))) (q (q (q (w 0x1232141c05f0992 0x2f402f86058992 0x1b4505882a8c3f 0x7840eb80391686) (w 0xe60f281e312da 0xe432a83231c8d 0x2bcc541403988e2 0x2b8416b85d3094a)) (q (w 0xa0c30f80391b9a 0x17c2648033023e 0x12b407180bd072a 0x2bcc09b8ac483af) (w 0x12b432c83d71b0e 0x76c30f803903ae 0x47c1418af103c2 0xe5402f84c90066))) (q (q (w 0x1cd201cc0bd01c6 0x12b42208529081e 0x176c6b08a2e80bf 0x28fc68b845b08c2) (w 0x49c01580330062 0x19ca08fc039017a 0x266425281350ca2 0x48408f850d00be)) (q (w 0x2f4093802b0066 0x1f0a02fc4ad0072 0x240a08fc8211d3e 0x367c44441d797fa) (w 0xfe425f41e1865a 0x23ec47084df0507 0xcb461d8b14865b 0x345c32884490042)))))) (q (q (q (q (q (w 0x11c40718a7b18f2 0x49c01580330062 0x123402f8039017a 0xbf4545405f817a) (w 0xe565788b8a865b 0x28ba220c05f03e6 0x132462b84411566 0x1106256805f08fa)) (q (w 0x7cc22084130729 0xc3c655439580be 0x2c42658af10aea 0x288a058c4c9098a) (w 0x18cc4ce430f8dae 0x21e420888708883 0x313c044830e8a1b 0xe401884cd03e6))) (q (q (w 0x17c26584c50992 0x7cc02f8b8b072a 0x12b44928a7a8073 0x11f44cc810c80bf) (w 0x2f9c57c410d895a 0x2f408b84c9192a 0x48a187c0390122 0xc3c01c81a508da)) (q (w 0x48a187cb69017a 0x122a1cac0bd034a 0x167c0c984a3021a 0xe5405e84c50992) (w 0x43601c830f14f6 0x46405e8cbd0b3d 0x2f457e8039021a 0xc3e01c810d0232)))) (q (q (q (w 0x2f406b86011975 0x2da21cac0390232 0x43418781930e7e 0x378401c410d8072) (w 0x22242f788b08327 0x1fd445288ab115a 0x64e0c98a2e861f 0x11b62cb89c30979)) (q (w 0xbb2245ce430919 0x128e17a830d1b9e 0x440bc819b0ebd 0x164c1d58a450262) (w 0x26c439286d10ec2 0x38c1e884bd0e9e 0x1384761802308e2 0x33d464484a3072a))) (q (q (w 0xe408a8af109fa 0x2bc45c98eff017a 0x2d9c6a540118072 0x165c25084a50947) (w 0x13362568449124a 0x13f639189730916 0x33ec02c84a71a1d 0x390c59a8443090e)) (q (w 0x35d425f4059810e 0x13343b089b10c16 0x13f41d6836700b2 0x34238809504fe) (w 0x1194291828280b3 0x38c24584710892 0x464082810d017a 0xe40088193072a))))) (q (q (q (q (w 0x121e2fe8446812b 0x121c1e884a308d9 0x12842528a0f0892 0x38c02c80230912) (w 0xe54082810d08e2 0x46400880870326 0x16604a80bd0072 0x111c22483d108d9)) (q (w 0x1f5c27085fd0886 0x38c008808700b2 0x41400680bd08e2 0x461ca80390232) (w 0x291402ccde10045 0x12f4186874f0e4a 0x12945b38d4311ca 0x119449287c10942))) (q (q (w 0xe5423880e30886 0x3445289970326 0x45400881050fbe 0x12b405e8039021a) (w 0x10dc5078a34812b 0x45405e8011108a 0xf4404a810d0072 0x444cb8845090e)) (q (w 0xe405e81150232 0x2d6c4734011821a 0x5e404c84251e32 0xf403381751632) (w 0x1b2436187330196 0x1bac37386b705a2 0x31c24f8291014e 0xd9c12582bb07e2)))) (q (q (q (w 0x4cc09882db0436 0x1b443868ee70e86 0x1d3c4d886310e4a 0x239425f88490c06) (w 0x11c40718d43066e 0xbf446e88b71086 0x4c43d87df114a 0x4e05e84b70246)) (q (w 0x434250805f1c29 0x17c2528b66807b 0x434470860711c6 0x12dc0918013007a) (w 0x4340088407017a 0x7cc3da820c8027 0x8408b84cb0992 0x4e00880390026))) (q (q (w 0xe408b87b5189d 0x11241fc403d8022 0x48c6a58a7b097e 0x2f423880e30042) (w 0x3c4202fc011021a 0x7cc01e406783ea 0x2563288c78807b 0xcc018801300be)) (q (w 0xf405e80110246 0x43402f8a348027 0x234018827716ce 0xe405e80110246) (w 0xc451d84448063 0x23408684a1094a 0x4409180330072 0x2f40d38489017a)))))))) (q (q (q (q (q (q (q (w 0x2c2009c0390026 0x2f52018c47d0826 0xc426484cb098a 0x444b3403d8026) (w 0xf2420a81f30072 0x4e0098031007a 0xe400981070919 0x3b0c4154031817a)) (q (w 0x40c0188413007b 0x4e01c80bd0026 0x14f42fa84ad07e6 0x832018c0130072) (w 0xae00884470056 0x23ec44b8a7f11f9 0x2c543c18cb31102 0xf442618749145e))) (q (q (w 0x7cc23880e30056 0x122425080110042 0x3ca473e402b817a 0x1c941d58dbd01ca) (w 0xe7c1bb8a3b0ce6 0x68409a874f03c2 0x325426181990346 0x346457183d10246)) (q (w 0x12840158091088e 0x38c01084891576 0x4c086803908e2 0xaac0f986790d4a) (w 0x2f400880310cfa 0x132457c8c4e8057 0x4401c802b022e 0x111a008c1f30026)))) (q (q (q (w 0x4401c81950026 0xac019803c8057 0xe405e801102d6 0x4405e86048023) (w 0x111c04385748057 0x4456d802b091a 0x4601c80bd0026 0x12b426384f51271)) (q (w 0xae2568b9e8027 0x198c333863303ad 0x211c74380528063 0xf3a01cc8d51172) (w 0x12b44c8403d895a 0x26625684fe80bf 0x2aa2058c4ad1379 0x12b44cc40e5895a))) (q (q (w 0x41625684f68207 0x24ca083c4ad1649 0x12b449c410d895a 0x45e2568aea822b) (w 0x3a0c9c4ad0a15 0x12b44b2400f895a 0x86e2568c16832b 0x2412155c4ad0d75)) (q (w 0x12b460442bb895a 0xe56256850e866f 0x15fa1cfc4ad15d1 0x12b463f43cf895a) (w 0x11b62568936884b 0x1dfa1f9c4ad07e5 0x12b45504487895a 0x12362568c7a8917))))) (q (q (q (q (w 0x11a2251c4ad18e9 0x12b44c64469895a 0x12f62568924894f 0x337210ec4ad0439) (w 0x12b46d444c5895a 0x13262568ca8898f 0x315a18cc4ad0631 0x12b423f44cb895a)) (q (w 0x1336256899288ff 0x2bca27bc4ad1d8d 0x12b419844fd895a 0x13fe2568de88663) (w 0x1162285c4ad0b49 0x12b468d4459895a 0x12a625684a88a1f 0x2f7a291c4ad18e5))) (q (q (w 0x12b45b24575895a 0x169625685ac8aff 0x1e322d6c4ad1505 0x12b418a45ef895a) (w 0x35625680d4862b 0x19da2fac4ad11e5 0x3b43e744ad895a 0x18060488ab48bfb)) (q (w 0xe5c19d89db138d 0x181651a800d10f6 0x36144f18c970245 0x9dc11f8e050016) (w 0x181430fc091138e 0x181651a800d0346 0x276a316c9c71469 0x1f443834669975e)))) (q (q (q (w 0x7d43348a9505ba 0x36146aa805d1be6 0x21ec316822b047e 0xd9c4488a35001a) (w 0xecc30086050766 0x384c300ca350c0a 0x18b647080190c0b 0x238431683dd0c09)) (q (w 0x19f45268cec8c0b 0x1ec4e388d1046a 0x18144738e150c02 0x7d44d446058122) (w 0x276c13a827100da 0xbd419787df01ce 0x181440d800d10f6 0x1734742462d975e))) (q (q (w 0x18b65d7862d0766 0x19de03682971189 0x2ad447388910ffa 0x21ec1cb89d91d4e) (w 0xecc302881b001a 0x19de33b8274872f 0x1c5c56c86e31995 0x8fc1a3805d00ca)) (q (w 0x1ff40a086770456 0x131c46f88910722 0x206c43d88e71d72 0xecc1b3800d0c0a) (w 0x1d145b1405d872e 0x1741c98d2111be 0x234202ec3b3072e 0x5040a787fd1c32)))))) (q (q (q (q (q (w 0x39c37c81f51dc6 0x237c19282c90fbe 0x181440d88911a3e 0x10c02e83b105ea) (w 0x19606f800d10f6 0x5bc0e1807f19c1 0x21ac15e8a5b0cde 0x19f46728ce311be)) (q (w 0xec4302807b11a2 0x174032895f11ce 0x1f7c073844080ff 0x1be42e4832503ea) (w 0x206c43d8ced11be 0x18b4472800d0c0a 0x257c47383b105ea 0x19603f805d00ca))) (q (q (w 0x21ec0948f090041 0x6bc09a813b0ffa 0x1fc44880650676 0x3431686051036) (w 0x2384709805d05ea 0x1e544858b2c80bb 0x1bfc099406581f2 0x269203fc41b0262)) (q (w 0xeec5d940df81f2 0x96c58a42bd8772 0xe4677880188593 0x17b40de8a370d09) (w 0x188445081af0cfa 0xbd433185c909a6 0x131c1d9878f0f3e 0x18cc15e885d0f56)))) (q (q (q (w 0xe4445f8eb90592 0x397403d42c98cba 0x7cc33e8cf3116a 0x3ae432882d30d4e) (w 0xb2445e8baf117e 0x20540d2805c8593 0x269425d80f909be 0x1ba43c387d90e9a)) (q (w 0x194414b88bd0c5e 0xed44b586a71166 0x12ea1cbc3b90776 0x22f445b84df07f2) (w 0x2e0c334844908c2 0xee41da8091138e 0x1b42248b828763 0xfe607c8bd1163a))) (q (q (w 0x6bc1fc84e10fb1 0x117c1da8b2d0fee 0x222c07c8a1f0e9e 0x11845f48b8287f3) (w 0x1d3c22f83f900ba 0xec440a80f9143e 0x188c21580988763 0x4a21f5c3eb131e)) (q (w 0x22f2092c1250022 0x103c0f9821b1dbe 0x1f646d288b50a72 0x38c00881370822) (w 0x1a9416983b9076e 0x205409284d707b6 0x1c6c75688b487f3 0x11b403680891e2e))))) (q (q (q (q (w 0xee41db881507f2 0x17d4088815687f3 0x49421983f882af 0xe5c1d888b302ae) (w 0xb2458a8a651116 0xe5e10d81248593 0x1d3406f43b18be2 0xaf42bd8787102a)) (q (w 0x194445e88b30d02 0x410a80aa81bf 0x34c06a4001877a 0x135c45b8ac508c2) (w 0x382c000866717ea 0x1d3c4d8870d0f1e 0xf2c40a80f9143e 0xbfc06f88bf0086))) (q (q (w 0x25ac32888b3117a 0xb2444f860f0d4e 0x383c3ec400184b6 0x22dc31481b10d06) (w 0x152439287830fee 0x21643a787490aa6 0xedc1da80f9143e 0x22055c3b90776)) (q (w 0x2ac40a809114c6 0x96c164889f096e 0x19f445a867b117e 0x25c415e40ab8002) (w 0x135c2e488bd05fe 0x22cc0928c5918d2 0x433d88bf0156 0x2c540f982c9113e)))) (q (q (q (w 0x27b41b687f68003 0x1f644f4813f0332 0x38c07c80ed102a 0x1e1c35f874d143e) (w 0xeec14b862f0f12 0x222c164889f0772 0x22d2055c001162a 0x109c2c4806d1e2e)) (q (w 0xee41db809908ae 0x2d1206ac12507b6 0x3543ec806d052e 0x444580ab1166) (w 0x72206fc2c9113e 0xf6c06f844508ca 0x2ac45980d5030e 0x37e16480011116))) (q (q (w 0x22d406f84f715f5 0x3543ec80e70822 0x444583b9076e 0x2ac459812507b6) (w 0x20541cf81568003 0x2ac45986570002 0x32e2000c8b9162a 0x34da055c3b9076e)) (q (w 0x2b242cb40d589ae 0x1d840e4c78f01bf 0xed426f84bb1362 0x182442e42158772) (w 0x13e409242c99176 0xee41da8d12873f 0x22ec30388b8877b 0x67c3fb40018002))))))) (q (q (q (q (q (q (w 0x2ac2938815028e 0x167a055c3b9076e 0x2c5445c43cb862a 0x324442f82c887f3) (w 0x138445e87d90646 0x12ec1de80e309ae 0xee41da88b3134a 0x21b2164c00110ea)) (q (w 0xaec4c743b586da 0x96c1fc43bd824a 0x1e0c6118dd68867 0xb2410a874905ea) (w 0x17345c588bd1166 0x7cc4ad86071176 0x81c45b83b90776 0x443a843310ba))) (q (q (w 0x13c408a42159172 0x2b1208ac3db024a 0x35456242c989fa 0x22ec2a1874d07b6) (w 0xaf43038b390f0e 0x22d445f8f030c66 0x2bd44ea88b903e6 0x8541dc83bb076e)) (q (w 0x443a8659117a 0x175c56240d587f2 0x181c4ad88bb0b92 0x1a242a188b903e6) (w 0xdbc3d5878f0f3e 0x3444f8633057a 0x443a83f9042a 0x1e1c3ac80aa857b)))) (q (q (q (w 0x2ae10a8679116a 0xa4404d80f31bad 0xaf445f80ab0c5e 0x196406a888b0d4e) (w 0xfe41dc83bb117a 0x22ea055c00110ea 0x22e40f98cc50c0e 0x21d41fc82070caa)) (q (w 0x38c43740018002 0x600080aa81ab 0x9da055c3871c5d 0xb8c44c40f383fe) (w 0x199431b8586842b 0x11a42cf42bd8cce 0xee65878188876f 0xffc62c43bb829e))) (q (q (w 0x44c75643f9824a 0x23fc6be88988227 0xffe48088ad1106 0x31c429c86a51b81) (w 0x195419086948867 0x11a627085968883 0x150c2b38bfb11c5 0x13de1ed896289e3)) (q (w 0x149e092850100d1 0x16d448082af11fd 0xa5c4018823121a 0x3e44e6457b9132) (w 0x19e44b588cb0baf 0x17c609f88991046 0x1b8c5ab8ead1195 0x17c44808cff0e2e))))) (q (q (q (q (w 0xa5c40188230172 0x59c0b7815d1132 0x29dc26745f1827e 0x1e543a188cb1aae) (w 0x1c44371871d16ae 0x22b446683b50e2e 0x4fc2bd87e50be2 0x59c41180c10172)) (q (w 0x226414b815d1006 0x3a3a267c88302de 0x208c09f825f151e 0x5bc46688031132) (w 0x8c0ae8167115a 0x2e404d84ce8be3 0x396c46544cf817e 0x17c40068ead1106))) (q (q (w 0x2e409f84cf0046 0x5bc44c81671046 0x17c617187ec899f 0x23fc471891319e1) (w 0x130411b86668c0b 0x26c44e2891b0bfa 0x1d9431e863f0e1a 0x340c3b587610ec6)) (q (w 0x23b4425830317f6 0x441180f90a86 0x398430c88cc846f 0x1c9444188ad07fe) (w 0xffe47f8bfb0ed6 0x18b65bb892d0cc9 0x3ab231bc8c71005 0x18f6003800b1912)))) (q (q (q (w 0x18fe30c8e931199 0x1f9233bc60b11f1 0x159447f8237035e 0xcdc2b4815111c6) (w 0x18dc41142379196 0x5441ff88e28c6f 0x18dc19b8569046e 0x3e429d85431132)) (q (w 0x232c5e288831046 0x22b46ab82e6846f 0x3c9c749863f19a6 0x3e411b89010c32) (w 0x19dc01189e91046 0x2f1444182bf054a 0x1c0058c890522 0x232c06184cf03e6))) (q (q (w 0x299c44142378c7a 0x3224669863701f2 0x182c01180070016 0x226447c88ad06de) (w 0x31aa1ffc8230522 0x174c31bc277066e 0x256c1038f031a7e 0xffc31fc1f3180a)) (q (w 0x23e4305802313d2 0x2404003800b1912 0x232c28e823700ae 0x8de06184cf0c7a) (w 0x1b45e881dd0df1 0x9d40f6882301f2 0x220c15281ed047e 0x182c01189e9046e)))))) (q (q (q (q (q (w 0x1c0058c890522 0x18f446584cf11f2 0xafc05182a483bb 0x170a051c1dd001a) (w 0x7fc13b843d170a 0x7741a58bc883bb 0x15045178f1d1d02 0x7cc05182a10cfa)) (q (w 0x71a11bc0c3099e 0x20c0c183a30f5a 0x27a433e8c2d04ea 0x15941ea80e48307) (w 0xcdc471860519e2 0x2c1c3d088030b62 0x2abc2a184cf0cfa 0x24046dc82ff0cba))) (q (q (w 0x39451588fe81cb 0x3a040c1834b0d3a 0x7cc1508883155e 0x19f458382a308a6) (w 0x1c0058c89099e 0x30c0518237115a 0x3945d688fe8307 0x19f40c182350742)) (q (w 0x30c05182a31106 0x3965178237115a 0x208c33e8be907e5 0x8de33e8bac8307) (w 0x60e37184cf0305 0x135c0a885ad0ac9 0x12042948ccf007a 0x103c46582a588e2)))) (q (q (q (w 0x129c5f48444857f 0x63c5e843a39046 0x1b8c1d188e30b2a 0x63e2a1882312e6) (w 0x130427e82370ac9 0x2abc0c783d107ae 0x208c07c8183057e 0xd940f982350012)) (q (w 0x220c46584cf04b6 0xf56072867d0e9a 0xf425780e50fda 0x103c33e84cf0016) (w 0xe8c2b243ff955e 0x13041ff815107ae 0x208c07c874d0dc6 0x2abc0f988cb1106))) (q (q (w 0x19340a8803c8747 0xffe07282a1095e 0x2abc1d183d1031d 0x7cc15288831196) (w 0x220c411874d081e 0x220c46581831196 0x40c2ca88e28307 0x2443f6418f8892)) (q (w 0x2c2a083f30186 0xa960c1867d099e 0xe8e05e89e91805 0xf544f486971ad9) (w 0x60c1d18aaf000e 0x1fb21eac4cf0cfa 0xe8c55783d507fe 0x60c152840f03e6))))) (q (q (q (q (w 0x60e267800b0cfa 0xa9600582a30be1 0x3c0c103843d04ed 0x7cc2a08a2f0747) (w 0x7d42e143d5899e 0x18bc16f82290b42 0x135c3c18709027a 0x2d0c36f86e107a2)) (q (w 0x1c07c8bd116e2 0x120c46580b708e2 0x2f426789e91046 0x135c2d68bee816f) (w 0x335a114c8cb1686 0x11c411480b705ea 0x27a441180f90902 0x120c46580bd099e))) (q (q (w 0x8a60418522816f 0xf443b0818f087d 0x14a45e88b711212 0x232c23880b70a86) (w 0x2f44f488230906 0x2de26784810452 0x63e295852907e5 0xf4413b81f50a65)) (q (w 0x7d468b443d888e 0xf4c222853307fa 0x103c01e83e307ae 0x1bc3568737087a) (w 0x1f1405b806d00e2 0x11c442580a10452 0x27a441180f90902 0x120c46580bd099e)))) (q (q (q (w 0x2f1444140b78002 0x2f12114c531016e 0x15942cb43d38a62 0x1124081876111c6) (w 0xf5c15f84451362 0xf41e9888302a2 0x208c2408483081e 0x1b40f980bd13d2)) (q (w 0x3e421e43d3899e 0x22644418297087b 0xf4c29e867d0136 0x30c238806d031e) (w 0x27a441184831196 0x220a1e9c0bd099e 0x11c4114809b087a 0x208c24188cb0186))) (q (q (w 0x8a626780bd13d2 0xafc3a7845f17a1 0xa5c44c867d0a7a 0x27a441184831196) (w 0x7cc0c783d3017a 0x220a0c7c229099e 0x2f4061818f0136 0x2f4061809a831f)) (q (w 0x226414b80b68453 0x159205bc2291106 0xafc328843f0206 0x1b841e889ab0b8e) (w 0x9bc5e88b711686 0x2dc33e836503e6 0x63c114888301f2 0x133c4f4882307a6))))))))) (q (q (q (q (q (q (q (q (w 0x30c24080bd08e2 0x2de51784831196 0x11a205ecb4f0685 0x233467b8c8d183a) (w 0x24020c7c8cb01c6 0x63c30c819d0f3a 0x1d344b98713017a 0xb7c38587070dc6)) (q (w 0x3f413b87e503ea 0x27a404880e30222 0xa5c51784cf016e 0x18dc2e340bd9132) (w 0x7d46ab865102a2 0x7cc38382df1512 0xb4c51784cf016e 0x63e0718899052e))) (q (q (w 0x14e420783950ce5 0x19440a88631066e 0x23e417a8d571182 0x2404456836f05a6) (w 0x7cc54588990c32 0x186448088ad052e 0xcb43f242299132 0x22b4071818f0452)) (q (w 0x133c05b86191202 0x39c545418f9132 0x28e16180a28453 0x1f94114c2fd0451) (w 0x22b40c780c5019a 0x28c05e88231132 0x2dc30c890105a6 0x2fbc098418f899e)))) (q (q (q (w 0x1c2c75686cf036e 0x31c0c788991512 0x31406687e501ce 0x133c05b82d30146) (w 0x36fa063c0bd1046 0x23fc7538e810302 0x1f9406382f50606 0x133c06280d1019a)) (q (w 0x63c16980a3016e 0xcdc755821a8147 0x4841fc8ad500d2 0x1c0c780a3035e) (w 0x133c05b81f30016 0x15ea051c0bd05a6 0x13c447f40c799a6 0x1d8433c82af0a76))) (q (q (w 0x2d5c46389091202 0x7cc29388cb01f2 0x1f944018899052e 0x208c0518cd3018e) (w 0x28e26780b7017a 0x2ec17682f505cd 0x334c533820701c6 0x28bc6ed88230d4a)) (q (w 0x15c480836f099e 0x22b428e80b707aa 0x22640518883001a 0x28bc05188830c7e) (w 0x19ba051c4cf016e 0x15b4055864f01ca 0x2abc33e84cf0c32 0x166a05ec0b70146))))) (q (q (q (q (w 0x7cc072869703ba 0x133c05b8541155e 0x31e051867d1e3a 0x38406286570241) (w 0x162c35381bd0356 0x2abc05e8b07054a 0xd7c1bf8383016e 0x28c33e84cf018e)) (q (w 0x347461888fe81a3 0x23fa070c7e50242 0x60c51587a7149e 0x2abc2a182a503e6) (w 0xe0c4808367016e 0x31c1af837f1d02 0x28c33e8f1d099e 0xc4c08080e081cb))) (q (q (w 0x12c447180c501ca 0xd9c48080d10ac6 0x200c063835f0706 0x19f41528aaf017a) (w 0x2f605184cf016e 0x60c56a821b00d1 0x2c00383ab0e46 0x19f458382a503e6)) (q (w 0x22b405b84cf0146 0x8dc6ab40c7817a 0xa941af8367018e 0x2f405184cf0cfa) (w 0x2c1c55781f307fe 0x133c05b80a30cfa 0x261c1da40a3945e 0x1c143ca40b7965a)))) (q (q (q (w 0x31e4f48a2e817b 0x25cc5d140d181fa 0x1b946f286590b26 0x3446688ad1132) (w 0x69447140e191fe 0x4fc07e84ab01c2 0x1c76a80c1017e 0x30606881550146)) (q (w 0x3864658b0101a1 0x4fc46b84770a31 0x38405180071daa 0x3040d288e302aa) (w 0x2c72060c1a301a2 0xeba068c8cb1482 0xbf439286d10e82 0x10b438188ad0e9e))) (q (q (w 0x376c0718883033a 0x1f9405188d713d2 0x1f1451781550182 0x66c06088cb1482) (w 0x39617e8a4481c3 0x386070819f11c5 0x142407181651bb1 0x238c5f786e50e96)) (q (w 0x232c23b80c10352 0x3f607080a311ae 0x2fbc113800d0395 0x55606080a31196) (w 0x31a0c0c2e3145d 0xbf405e40c7821e 0x60c0d588ac8307 0x8d4668418f9106)))))) (q (q (q (q (q (w 0x27a404880bb0012 0x63c44c8a2f04b6 0x3043f280c71586 0x3f40aa88031196) (w 0x3b40c740bb81c2 0x26c51740c785a6 0x3b5444c80c71106 0x55405d80b9017e)) (q (w 0x232c070880301fa 0x2e606087e5000e 0x2e40888d6708d9 0x2ee17e87948173) (w 0x2fe3a1890b17a1 0x306051865b0e71 0x2e8c37181b105e5 0x28c05c8823107a))) (q (q (w 0x34456889906de 0x8ec0d887e4818f 0x232c063865511fe 0x2e4411883d0182) (w 0x31e34080a311ae 0xc1438e8243039d 0x242402a85e90612 0xeec17384110fca)) (q (w 0x31c07180ff0312 0x23b406088cb08ee 0x20f41b78b990d02 0x22b444c80b91046) (w 0x60405188d7001a 0x1c0ad8b9a80ab 0x363c48c40c78016 0x3864118023159a)))) (q (q (q (w 0xa7c68f8b130679 0xbd4070809b0186 0x208c41e800d115a 0x2c08d80a30172) (w 0x24c08a409b8cb6 0x2e4003809b1922 0x2404063800b0236 0x136c2b0409b80aa)) (q (w 0x10444d58419097e 0xbcc07486e11dba 0x208c46b88ed08ee 0x38600087e51132) (w 0x38446581b50135 0x5d42c680b90146 0x6c402a8901018e 0x26e3c18ca480ab))) (q (q (w 0x15f41c789f50d71 0x226441e8bb6818f 0x7cc27c806881c3 0x1b4410c40fd824a) (w 0x1d3c037872508be 0x446000842d10d2 0x27242a7840910c9 0x1c452486a907a2)) (q (w 0x2f440a688f900da 0x212c050800b1612 0x208c05188d711da 0x2520aac0010172) (w 0x382c26181f507a2 0x55437087091356 0x136c23b8dc911fe 0x1f1417e811109ca))))) (q (q (q (q (w 0x16cc0db88ad036a 0x2e441180551106 0x212c47680a311ae 0x3f446581b10fca) (w 0x135c0638900812b 0x3f44658111012a 0x22b43e282fd01c2 0x1f942d981b7036a)) (q (w 0x212c02a88830362 0x208c05188d711da 0x179437740558172 0x18c433d8504812b) (w 0x25438786291132 0x111c036809304b6 0x167c398845508c6 0x101c26b83d107ce))) (q (q (w 0x24042a1854d0aa2 0x27dc6a4842d0986 0x2c0038477079a 0x27c440188d711da) (w 0x1b844d586df0f06 0x28c02a8e510312 0x25600080b91046 0x2c00384f915a9)) (q (w 0x355c0de87e4818f 0x197477880e10606 0x2e441180a305a6 0x23fa07ec0951196) (w 0x232c07e80c7818e 0x177c47c40fd812a 0x1a146dc80c68223 0x24042a985250222)))) (q (q (q (w 0x27c440188d701fa 0x39440c486df138a 0x2e441180a300aa 0x2b5204ac0951196) (w 0x232c00585b309f6 0x2e4411809501f2 0x20a40344095800e 0x220c0608dab03e6)) (q (w 0xb5c47f40c1812a 0x3a43188db90fca 0x232c23b8bb11302 0x235c48085530182) (w 0x28c4118e511006 0x254441800d115a 0x5f2060c0b900aa 0x8544668c9d012e))) (q (q (w 0x1f146c7802305c6 0x1c9436d87e50376 0x2ec441c875b01d2 0x22b4401882313ee) (w 0x8a04bc477001a 0x2264466891114ce 0x254441800d115a 0x38c05180551ca2)) (q (w 0x3a43f281bb0f8a 0x220c61780b91046 0x3c0a063c0c1012a 0x70404980ff157e) (w 0xf442cf8463088e 0x10b4261840709ae 0x27c43c189ab1a92 0x31c0c486df0dc2))))))) (q (q (q (q (q (q (w 0x1c23b80970a86 0x208c72888d70016 0x254441800d0146 0x13da049c0b900aa) (w 0x232c32d84f903e6 0x25e04a88830126 0x2c08d857908fd 0x220c04988cb0cb6)) (q (w 0xedc060c0c1012a 0x2544418097144e 0x70204bc0931196 0x220c00680550172) (w 0x16b202ac097012a 0x15427d89cf0182 0x220c04988cb0cb6 0x43594055812a))) (q (q (w 0x25e0008b8e8127 0xf02060c0010abd 0x439840c78002 0x3fe00089c881fb) (w 0x1aa2088c0010dd9 0x4029411b8002 0x55600086b480a7 0x38b20bac0011c51)) (q (w 0x400d417d8002 0x4ae000812a8037 0x7420c0c0010c75 0x472b418f8002) (w 0x54e0008152839f 0x8620e8c0010925 0x426c41dd8002 0x86600082b8842b)))) (q (q (q (w 0x4b203cc00100f1 0x4001412d8002 0x90e000835c8007 0x39d214fc0010aa9) (w 0x469342a58002 0x6000807e855f 0x35a03fc0890ea1 0x194466242b9867e)) (q (w 0xb0e0c38ae6857f 0x169216bc6790f59 0x1a9463c42e38ca2 0x91e006824685db) (w 0x9820bfcbaf02fd 0x12dc0c84261870a 0xbce16989a28323 0x149a182c80b0249))) (q (q (w 0x442a0430983e6 0xc4e209816b1d82 0x20843e189111155 0xd761038d54865b) (w 0xd7458a43839432 0x23ec191885e870b 0x135c26f8d75071f 0x32dc39189730b2e)) (q (w 0x2b64470844901ae 0x3445588610886 0xd0425c862e876f 0x7d4470826d053e) (w 0x1dcc60981b103a6 0x3a404b81810fc6 0x23a442380d701ee 0x9fc50d88011222))))) (q (q (q (q (w 0x24241b78b4701c6 0x32dc38e87ab0dfa 0xf1204bc00d1156 0x25c1ed8b3108fa) (w 0x21c4108b4701c6 0x22ac1b783b700da 0x114005838511fa 0xd740118659001a)) (q (w 0x391412e83830826 0x1284212404586ba 0x25e1ed8125078a 0x11604b8cc30089) (w 0x116022835d145d 0x2c4266894f087d 0x14f432d89dd0022 0x104c0058cbf0a82))) (q (q (w 0x2b6204bc0450cf2 0x25c02d81d38826 0x391458a832c84bb 0x3434f83670a0a) (w 0x80409f80230626 0x19e429b8671094a 0x25c209825d008a 0x97448380b084bb)) (q (w 0x114209809700b6 0x2244dc83f2812f 0x104c0228679012e 0x25e04481d2808b) (w 0x1a942de8ab707e5 0x2c620980891566 0x2d5a12ec24f0b39 0xaaa136c0f9135a)))) (q (q (q (w 0x2fc4412427f8402 0x3e45dc429f9aa2 0x12443f742ab9412 0xc4e221800b1476) (w 0x361404b84130112 0x3443038d74865b 0x69c0dc8293163a 0x2acc1e8805d065a)) (q (w 0x22420984430892 0x34602280970042 0x117c2f18b2d1b69 0x130c40f8a090e9e) (w 0x14e414981b708e2 0x34427e81bd0356 0x19f455983d1120e 0x2242098d8507e6))) (q (q (w 0x34602280970042 0x5cc0d3c5bb19d9 0x19e455980d11aaa 0x2242098d8507e6) (w 0x69e0d38d5481a3 0x3e414b8a7d1049 0x130c4e08b3303ae 0x843a787890976)) (q (w 0x19e40d38ab28373 0x2242098d8507e6 0xaec433417382e6 0x2d64199825c834f) (w 0x840d6819b0526 0x207c23d8bb883af 0x27409e425d8756 0x27609381c501b6)))))) (q (q (q (q (q (w 0x19d404e81a11315 0x784187825d05ea 0x34c422c81a703ae 0x2c4221844907a2) (w 0x5cc068867d0cf2 0x2acc02285bb03ea 0x2c6aa810703fe 0x9d41158005012e)) (q (w 0x2242098d8507e6 0x14cc14b881e813b 0x2ee44f48a0901f2 0x13f429c84710022) (w 0x35540fa809d065a 0x36141f9867d02e6 0x241c1e880970042 0x11420980891566))) (q (q (w 0x104c4308a2e812f 0x104c189409d812e 0x34604b8a2e8163 0x4d442f8b1509a1) (w 0x25c0228ec10396 0x110c25e81a7013a 0x19e448383370a86 0x71c20980d107e6)) (q (w 0x104c483809d066e 0x225c6be88fa81b7 0x41e47e88811156 0x32cc0dc8725162a) (w 0x11c4008847d1d82 0x19f40d380db0a72 0xfcc1e884bd0cf2 0x104c06884470886)))) (q (q (q (w 0x34604e8097008a 0x2f4206dc41307e5 0x2c5444088211cd6 0x69c65981b908be) (w 0x74c01080b10912 0x19e404b800b08e2 0x111c1e884430cfa 0x27402280db0826)) (q (w 0xa5c73588c4813b 0x220444b88211002 0x17bc058cb1511fa 0x19f433c8097013a) (w 0x11406d8413120e 0x68c56c8122813b 0x14068809d1d82 0x27602284130016))) (q (q (w 0x25c04e8e45145d 0x140f98c4e813b 0x2dc2068c097008a 0x20842f780db88e2) (w 0xf4458a80b11102 0x19f40f9820d07ae 0x25c00286a50cf2 0x274043807d00da)) (q (w 0x32fc02280d10042 0x1f6209800b01a2 0x1f40b580971019 0x11c41368c6c813b) (w 0x241c09f80970916 0x8404e844707a2 0x11402d841315b2 0x3914058405b80fa))))) (q (q (q (q (w 0x58404b805b145e 0x11403e816b02e2 0x16e08d80fe808b 0x1f616d8a710532) (w 0x2d0a04ec2ff1795 0x81c5cb40b181c6 0xd0c028834481a3 0xbf407380e080a3)) (q (w 0x10443898c3c824f 0x2d5c23b81358dbe 0x7cc293802101f2 0x58614b82d311f2) (w 0x5ae071846d01ad 0x226414b80e1164e 0xc243f240e1907a 0x20f459380d7024e))) (q (q (w 0x4aa093c899052e 0x924345412b80de 0x540a9417386ea 0x6860258133014a) (w 0xfbc00a854703a1 0x4cc09885930b2e 0x12c38586cf12e6 0x39c16a82db1682)) (q (w 0x540a680008373 0x6244a885930b2e 0x1b3c37189730266 0x189c59b401581ce) (w 0x46c063814d0a8e 0x127c06586c70d92 0x4c41f88017014e 0x1f2053c2b30266)))) (q (q (q (w 0x53400e854707da 0x6244a885930b2e 0x1b2c36889090ed6 0x1c6433382dd014e) (w 0x6e400a87970e16 0x31200ac4ed01ce 0x38c16f407d866a 0x17f45de8666814f)) (q (w 0x1d3c4d8870d0f1e 0x7cc76f83d10982 0x3b7a063c30301da 0x34063802107b6) (w 0x172462c40cb83e6 0x7cc4cd878f0cce 0x2e2c75681d48373 0xf8406580e3012e))) (q (q (w 0x34063802103e6 0x252c54d8348812f 0x32e14b85b4818f 0x7164f689550e85) (w 0x1c5c4a58dfb0691 0x13ac02d41d18e16 0x165420b804f08ea 0x62c5b58aa70b26)) (q (w 0x152c371875912e6 0xbd40fa82d8809f 0xd9c11583b304e2 0x1c2c38b89ed0692) (w 0xf3c0f8405b852e 0x9ec6af41d38736 0x228c0a7888883af 0x8ae3f087de841b)))))))) (q (q (q (q (q (w 0x492124c53f1b19 0x492009c46d0026 0xbd416c425d89ae 0xa6604a875084f7) (w 0x8a159c2130621 0x20c01142bb9d6e 0xc3e03d802285b3 0x2352188c5010249)) (q (w 0x275433e88fd00f6 0x13c46a407b8d4e 0x23f407a80ef13de 0x5046c4805b139a) (w 0x23a442381af1002 0x68c410800d1102 0x49426b831111f6 0x13d40f9800d0a1e))) (q (q (w 0x1ec287404f824a 0x1634184804f112e 0x49427a81f3001a 0x6bc400404f8cae) (w 0x3a1c5d8814300f7 0x3444080f90032 0x235423b81a31042 0x1ea077c04f1192)) (q (w 0x3bc44b8edd0a96 0x232407c88d508ee 0x20840068881009e 0x2e044f640ef8346) (w 0x2c9c36f82f50e26 0x208402788c916ae 0x220444b82970346 0x50403d40f5801a)))) (q (q (q (w 0x225c0d1882101ea 0x2fec1b882b281eb 0x1d844f6817305be 0x242438989c50e12) (w 0x2d5c59386df0dc2 0x24720b9c29701f2 0x11242c7844507a2 0xf9400f80ae8567)) (q (w 0x3e448e8ccf0b2e 0x1d345938cd70096 0xa5c5bb870b12e6 0x13041f285968613) (w 0xc4e2ac817d042a 0x266c5e8801d05bd 0x23ea196c0f91212 0x232417a832f0f92))) (q (q (w 0x13c07a801911fa 0x137c5c08a30865f 0x3d400c88fd1192 0x3ba197c32f009e) (w 0x3d419788fb046e 0x3bc2ae807a81df 0x13c07a801911fa 0x1ee0928d74809f)) (q (w 0x3be26b858d009e 0x3d64ed893504e9 0x1b40fa89b712a1 0x271c13a82711042) (w 0x13c3f188c901da 0x2cfa11bc00d1102 0x16fc234826f0892 0x1c2c1e8897305da))))) (q (q (q (q (w 0xecc17a82db123a 0x3bc11b823f04a6 0x1f8c46480ed008a 0x225c14b81f3009e) (w 0x3444086a70cfa 0x2c0464942378ca2 0x1db42c4840f0906 0x194c0228d19072e)) (q (w 0x208211bc23703e6 0x195c04b427192a2 0x1f8c11b88fb01de 0xbb60068881009e) (w 0x59c44b80cb1041 0x59e29d8aaf027e 0x2b2c3868a89112d 0x107c318874f11fa))) (q (q (w 0x3b41818849177e 0x34440804f0fc6 0x32c0458820865f 0x22e09f889704ee) (w 0x20842cc855d1001 0x640b6816311fa 0x4fc3b682090116 0xcbc238853b02ce)) (q (w 0x3b418180450b1a 0x1a940f982ed1192 0x3bc11b88fb012e 0x34440804f0fc6) (w 0x164c3578d028117 0xc0c077808b0a86 0x2324076823711f6 0x220402787e305da)))) (w 0x8b801a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3122240456195116118808366857724225041658363910),(1,143617366974359995321851920390),(4,963873136138510382),(6,1581239),(7,98967590600851),(8,1728663),(9,14429659278),(10,20106601917395090494755535584776912921),(12,139102583791803),(13,309515236545769524621889232925),(16,14362787926),(17,1425454),(19,16711950537),(20,16846266539),(21,1013428677374443677),(23,7969961814377792397450),(24,931007081019835672894481694776),(26,1116995523670524024),(27,9335183041708808675494),(28,9298140856149007335511),(29,1139548710608674871),(30,14228750536),(33,139104395567159),(34,1794187),(35,4464634540573453680695),(36,69288159443515199456957111334787563537),(39,106113140605025),(40,1414163272303001611),(41,32040113302519172186169378),(42,131956496031856),(43,139105067204698),(44,12282224686),(45,15791282218034685992986),(46,123158255755360),(47,139103322218696),(48,1139548706179481766),(49,9298127392634360291392),(50,26296534919090934823247901),(51,93468018196519),(52,136355549823191),(60,13903901385238838151036934),(61,1008925073988206681),(62,539807449250148082442568892563),(63,8855225365589321105520),(66,788217356501565579),(69,986394433011138657),(73,1823976541990764550),(74,1080987615492964407),(75,609132695138262405110720552985),(76,119311441690777),(77,15385107025064159043639),(78,931024605758134528724196319254),(79,614082942625356764696279244815),(81,131956093378672),(82,86448526675474818955157523),(83,1396198901304148006),(84,5030592236878516348427212140724304),(85,9224214309501433757843),(86,1013431425616298014),(87,2028471242300489109506482273075206),(88,5571313074861752180750),(91,2398342469450127876118),(92,131952066846832),(93,11806208973589176360985),(94,2398342472750273372182),(95,36573216069578322816000014),(96,307039356319764441765379637276),(99,52178486814857015110190098567072727066),(100,1414215499172503607),(101,4464377808454376701977),(103,16107913306),(104,12282355857),(105,9335178537559492665549),(106,100617058410519),(107,14362820694),(108,16174940329),(109,7784917850759610228750),(110,66498779238556251163148428),(111,113652014637037071106768952),(112,594277112176979897385050628127),(114,11806208971389616201745),(117,136903694557337),(121,11745435790),(122,1135044011470110895),(126,1824012830304206920),(127,1747451636638908488),(129,15101231313),(130,123709622509772),(131,96723363845181756778397802),(132,12281446446),(133,7932964726946336424000),(134,9150693078024834318534),(136,1769969634775760968),(137,120410953146515),(138,15101255822),(139,136904298930380),(141,1751918947952836614),(143,10552249258074939187222),(144,963870386419859607),(146,1769687),(147,594277112176844763557706260511),(148,14497276054),(149,117570065252510226595323919),(150,5821299173575732107058574642094106),(151,76473708756653132450529452),(154,5821316502922524411052459508842518),(168,16711958729),(169,222846737750257574251306500102),(170,15089702383366206349318),(171,118209245339782),(172,132505782640848),(176,594257464402063324033826676762),(181,102264111546391),(185,1393932703973687967727920480254678324679491608),(186,14942425704640249831496),(189,12953493683),(190,15053106169082507141192),(191,136905372475566),(192,14351832620417824284678),(193,2398342472198772695062),(199,30225322453892447301099559),(200,1062220261596219708961398120503),(201,123709622419609),(202,136905372631244),(203,1693481561385541688),(208,26127463994133958726140578879988668452342176333839),(211,8080651302515938771098),(220,1400737689733103672),(226,4464404832802799280154),(228,124532347013568733679124536),(231,15052993577442286829597),(232,1059729568597298487592818720794),(233,9335178533708450144413),(234,91819019944070),(235,1000311169082248261738579763234),(236,842273747645841542),(237,124804368777350),(238,3568508561317665567577431767834423411974782986),(239,1000285777286429109445917474850),(240,1135012671697158205),(241,95117554827398),(242,99515601338502),(243,65893541556476894201184311),(245,9298167881594726481969),(247,9150566931048664883227),(248,76473782548150619974631605),(249,227),(251,103372308143979641864503318),(252,26106216547),(253,1324083581899038726),(256,139102919508173),(258,12282355847),(261,1499271),(262,8043645209524696244251),(266,15052993577442018517068),(267,52174349017583590204059190791487496238),(268,14315123814493300858897),(269,136903762043084),(270,121510599155912),(274,16712081616),(275,4868332967907173238595727684993111),(276,4611978784842451247129),(277,118207701319704),(278,1139547611366039761),(279,61479310120980861581227729059322331170),(280,1139543211574140983),(281,12618117929805699014681),(285,4464521941234638602265),(286,95669055742090),(287,102266125508746),(289,117578587760863920896786449),(290,262472910368757925716926251039),(291,123709421002775),(292,4126059831970073703113192139759468726679076898),(294,93702597957880921314410536),(295,1116998272919207993),(296,1139547609419407541),(299,138554371571901),(302,1761369),(303,10588723865274370351130),(304,9335137974922652303534),(307,131953476337832),(308,19647258443765338683424783),(310,3210102802481504575514),(312,10552249237180795527182),(313,130872677099352133174812694),(316,96218677239943),(317,1396217593001820198),(318,1126002723327918234),(319,626473226929687867001279267016),(320,1441252493656334396),(321,3579064714901121007638),(323,123616834470152191827386402),(324,960738189015586725194300145681),(327,2271877479334687806636249575604240),(329,963870386419859479),(330,2398346977999168339994),(332,8855450541172038959159),(333,1562782060006268954),(334,6899906541816393212058),(335,5030592236878368783466428287647774),(338,2535548817784198423395765091368994),(339,100067639189650),(340,9335115471767855325330),(341,1080963976730959895),(343,14315123814493904920648),(344,4340955645010649875449451178524819),(345,2880342352196893968306803055190038),(346,6715331001493094449206),(347,14020966716625669070901),(348,14362001467),(349,11409694766),(350,7626485626315705041887244629409826),(351,136905372745894),(352,8265123215508995563547),(353,981886983817388059),(356,1085491219953025224),(357,544759813944144032382082695302),(362,2066283061724846432270),(363,1139534415481421978),(364,9731956782),(368,1116998273120755879),(369,1121528810447405224),(370,86747511944839146424885274),(371,2398346976348290105366),(372,1121499123901980838),(373,1116995523670302840),(376,74357534931311790071791766),(377,6490975243523901606472836494704662),(386,119861197062290),(388,136129065544306274373769125449346232631327),(391,72846045642423970464227374),(392,16711868569),(393,8276094731445308154166524626264086),(394,139103322218704),(396,132506252452059),(397,87421510402187),(398,9335178522162370076818),(399,69955653766410860790076935498554212406),(402,106115490029721),(403,136902151209141),(405,1116994970222682142),(406,15237402448291596328967),(408,1121498023584948377),(409,616568497062287809880083726488),(410,119861331804371),(411,121510733349021),(413,1116994424628682904),(422,37783211917457661534396445),(427,4464548965035184537629),(443,986393883255758912),(454,39881383673105235536381846452110630999),(455,8892303521663098486890),(456,16980123835),(458,136903761952921),(459,16711868620),(462,8265123215508995792923),(463,16711950551),(464,1139513522277163178),(465,124258438537391),(468,93698613920545754631823398),(472,16712081623),(474,11584848044704326213661),(476,2213875024314985824278),(478,14832820426),(479,15168102535),(481,1117016414861123641),(483,98967590600871),(485,139103322177744),(486,12765709898994048802842),(487,139103053611165),(492,136903829151945),(494,118210050777247),(496,124259243778183),(501,132505581256857),(507,16174882958),(508,15168364745),(509,14631510217),(512,16643981425),(513,111830250545357214578073655),(514,8855279414832968810608),(517,12765628834200420605963),(518,1544767111539646486),(520,3357676757270472679446),(527,4612231001816558919705),(529,29319808829440772280672285),(531,13758939278),(532,121509995192518),(534,1540281106246066198),(535,11437373171306854801433),(536,123707273224246),(537,4462672391598191393412995985096851),(538,1135039608993972369),(544,1121498574078992553),(549,9298280537012527620276),(553,1080994216388550838),(559,3547423),(563,1139547611097473229),(564,1585320400987488281),(565,1121528812729204888),(566,14429634702),(567,29622040279825436851494950),(572,247614305056154502556540813318),(575,9076811512392449179795),(578,121510666354899),(579,98968060395688),(582,1139531116342476954),(586,123709823778905),(587,124825907809688310046449686),(588,9076811512392046551190),(590,139104932995288),(593,1139531116476686490),(596,1085495068377948360),(598,1085491220020125900),(606,16174973137),(610,98967791960232),(611,869298644482121896),(612,98967590625448),(613,132505379881158),(617,9298285045563178573999),(618,9150548933144977547322),(628,623996741465752980966154403894),(631,1950108670390165518),(635,9150693078024834457815),(638,123709890977992),(639,1139544860841803964),(641,9335174027362191548629),(643,135255500832903),(644,594267439663483219696270639186),(645,851283145655648413),(646,539798078894022058797917528086),(648,14564114486),(650,1117015867454570648),(659,131956563697817),(663,1112489175263993910),(665,26297162157928486757777430),(690,9150666047630171045977),(693,106115087360146),(695,1139547061341610189),(698,1135044011470069960),(699,75264709114048804917002392),(703,9076816015990600351912),(704,1108013066850001065),(705,9335137963375833579550),(706,1135030266232520860),(707,33853797089752859659304994),(708,120410953351373),(712,37783396443450693088903193),(721,1621353595046060072),(726,123709823844564),(727,37782289463144991978414102),(729,1013393482733314071),(730,4464359791307088150553),(738,103371201177208931308200006),(741,70426090750056705800208439),(747,7120835058058752417818),(748,4464621025927757307959),(749,1117024664621220008),(750,132506319249577),(757,554652149554246349471216975898),(762,118209245339798),(765,132505111470253),(766,11437526309087280939033),(767,136904768766118),(768,8892339555959890501728),(769,36573843362474465589395478),(774,213862528663598),(778,4612194978517769224241),(779,4464621025927824416824),(780,1139531116342124698),(782,36573585103551081826402318),(783,6863008546770946089112),(790,299616551602849651702133833759),(796,1126023616599343309),(800,16175136993),(804,138555110105305),(805,138555110105268),(820,136905372475563),(823,986394433817034909),(841,1139548710609158337),(853,11843201539279130345503),(856,14315123789751604543522),(859,15089887040847405711394),(862,36574286156395326885986360),(863,3547451),(864,1860019085455581206),(870,3449113),(871,3514649),(872,3547417),(873,16912449583),(874,3579078226246335963158),(875,119860056383630),(876,1950154857059180566),(878,4612231002365173915704),(881,3514655),(883,14499591230488700059682),(884,4464503917492159569945),(889,3186983),(892,102266326843558),(893,1585335794821455960),(896,1540281106246066246),(897,3579078225699868450838),(900,3449143),(902,3547447),(904,3383611),(905,3416379),(908,13872496542762679066649),(914,3547457),(915,1107989424464371878),(916,36573585072016539659739153),(917,3187015),(919,11745353863),(924,138554975666362),(926,711649014735487006),(927,12282355854),(929,1441218405574606903),(931,4612231004015582208029),(933,3579082731499056455702),(934,3514711),(936,1080944184179867760),(937,3383643),(942,103916131229846),(948,1116972981198831736),(950,80273610948714),(951,9113533846158822236303),(952,9150404801458388541468),(954,916151800548384049512738865168),(957,124528251687765581784162329),(958,94905288935630121780789279),(960,1108001519159402643),(961,3416435),(962,3039519),(965,103670001262959567227592760),(970,1441187618846343197),(973,114359880827019),(978,14057504466034205032536),(981,3383667),(985,124528251687765581851271193),(986,1017931725031071895),(1005,131954281111616),(1014,9224214307853307166858),(1039,16107651130),(1044,1121520566459113619),(1047,819735405792378934),(1049,837749804301860922),(1051,864771402066083904),(1052,3394610782210705539086),(1053,9150449853955188408377),(1054,8855419042361449373723),(1056,707150362641645626),(1062,9150449851753615007760),(1064,10551947485560401289245),(1067,6862873374452841963543),(1069,1117016967033315536),(1071,136905372663992),(1072,132506252296334),(1073,4612231002365173923896),(1074,3394610784962370650134),(1076,3357703786013183385614),(1083,87421510402183),(1104,9298276038363923882136),(1108,9150593986729276547159),(1120,126035128903319903525101618),(1123,4611951758295274070038),(1126,8855301948774091194429),(1135,1008905284121591904),(1156,3383583),(1159,9150593972441799458873),(1161,9150666047626010296409),(1162,1288079525166702614),(1163,112713499271313),(1164,2398328957551734112270),(1165,3449209),(1166,26599578080275080573018134),(1168,8264979067335235330075),(1171,1139543211977171160),(1172,4464634536726706651192),(1173,1589820698321461262),(1175,2892091),(1176,9597673518),(1178,136905372745871),(1181,10551947485560669921311),(1182,9150593986731289845789),(1183,13959225359),(1184,1585329197751664657),(1185,1288079525166702606),(1187,123708346867854),(1188,968374535870169230),(1189,11437526296992653131814),(1190,16175079625),(1193,26599578080275080573018137),(1195,8154325639884241059904),(1196,3357699275268341096477),(1197,127558516924591),(1200,2398346971950243561486),(1204,1139513522008596634),(1205,2048215),(1207,819742552952848430),(1209,3514721),(1210,97025189417681388663668792),(1211,29319845686888028321480733),(1212,19647110851797799667941390),(1213,15168364583),(1214,4612172457769041354800),(1215,4612231004014441267229),(1216,37783211917454912755327005),(1217,3579082731499056414794),(1218,72845455040332552609693752),(1219,2580767),(1220,1134987379708313724),(1221,1116992773347090489),(1229,3383607),(1231,4464634531777360658488),(1232,2629943),(1235,2810167),(1237,3449175),(1239,3247018808627060531226),(1240,3383639),(1242,10588822942266880737311),(1247,1396148323769171990),(1248,9150593984536427307062),(1250,3416445),(1251,11745443999),(1253,7932816104309470052406),(1254,7120708955068552134678),(1257,132505111158926),(1258,16980558011),(1260,106115422945453),(1261,138555177181355),(1263,33853797130285256305639458),(1264,7932924192900087103622),(1267,132505782640785),(1268,96217939001494),(1270,1414163272303042586),(1271,16980558043),(1272,3416411),(1273,27506309415048039130251290),(1275,1558296054712688666),(1276,16107405340),(1279,7674737343057508827270),(1280,1112509519048122522),(1282,4464634540575601393744),(1283,10604126238),(1284,16107421726),(1288,1134992872366907451),(1290,9261130318940826394688),(1291,12482723887),(1293,2398342468350616248334),(1294,1134992875118403645),(1298,12550791307),(1300,132505648308360),(1301,136904365695145),(1302,16175014089),(1303,1966254),(1304,4612231007314788417596),(1305,15033172015),(1306,15033811040),(1307,1135030266030686301),(1308,136904365760681),(1311,13959807111),(1316,119860056146058),(1319,1711436585998450748),(1320,4612208495362153349176),(1321,11141234734),(1322,37783211917445566571151389),(1324,138554371571884),(1326,1112491924714332314),(1327,37783396497499936803749944),(1328,4464634533428104454169),(1330,1433735),(1331,55314813283370765346365466),(1333,9298280544712330510548),(1338,1135043456143368222),(1340,1116998267818156087),(1342,1666400589724663858),(1344,26296165943667166770544654),(1346,93468891430958),(1347,4464580488031405129753),(1348,1396148323836420118),(1349,4611978784842518552598),(1350,1116976274834137143),(1352,1126003273486229651),(1353,96719895442927891903873054),(1355,11807033205447031865392),(1356,1589837195895308344),(1358,42041906513829067936818363807138512918),(1359,7084369466306188484638),(1361,9224358443384227455123),(1363,12765583798204147130397),(1365,16779255991),(1366,1139548157295632477),(1370,103915594293390),(1373,134704537428114),(1376,114362498277535),(1377,8855256894083166822423),(1378,132506252443864),(1380,13873036977466138828856),(1383,1116998273120706712),(1385,9335169517714377744557),(1391,11409866798),(1398,7527046287531336376458),(1399,227051231723542),(1402,16510574779),(1403,13872496542762007986201),(1404,111063963394207),(1405,132506252296390),(1407,1441218405574451217),(1408,14429675667),(1410,43524687209912664546598937),(1412,1288077324264357913),(1414,1441187618577784849),(1416,9297978754048064987190),(1418,1425515),(1419,2066283061724846407694),(1422,3579064714900986707990),(1423,136905574121656),(1424,16174096465),(1425,113647919311233919278915609),(1427,3209985700644520189978),(1428,3579064711049407315990),(1429,3579064711049407315982),(1430,1288061931101593622),(1431,914326942295179403),(1432,14430126230),(1433,9150593984536695742522),(1435,3579082731499056414746),(1437,32039338462675541940060166),(1440,2066283061724846440470),(1441,3247018815222519611406),(1442,2398324455051618361358),(1444,136905372442797),(1446,68008497531913405362946182),(1448,1967619063240940104651189438857230),(1450,3615971714397513334806),(1451,1288077325875011610),(1454,1085497817425354950),(1455,119860727742662),(1456,12765709898994048819229),(1459,136905574195416),(1462,1540340479873966102),(1463,1116992771535577142),(1464,3210102802481504575502),(1465,1441220608355999797),(1466,9298244510967039312044),(1467,11437373169657520209951),(1468,73752592536779443454320793),(1470,9335178537559157080276),(1471,117269494144196338226946082),(1473,132505111224462),(1476,193528073035864),(1477,15168364710),(1478,75565981279698438646292620),(1480,123617277192009961460531234),(1484,4612095881731566329887),(1486,623987670168147298663145332758),(1493,1693422187489067096),(1494,2048249),(1495,139104932995265),(1496,3394610782210705539094),(1498,1139531116543705242),(1499,2176968032515510190102),(1500,16107618358),(1505,9335174032859279827128),(1506,2048183),(1507,103371201321342811081539606),(1508,11745444009),(1512,1288077325875011598),(1515,1108018014652539078),(1516,132506319511753),(1517,3579078226249758760989),(1518,1666526483470696498),(1522,1121523862846480534),(1525,986375739837407374),(1526,1819479540909793286),(1527,8855446079355061403737),(1529,135255098466470),(1530,113643491624268673533354039),(1532,9224214310052061986962),(1533,1585333595798208599),(1535,136902486646953),(1536,8265006121920630620221),(1537,1126015917870137491),(1538,124257297686697),(1539,16174940361),(1541,75264524164657480039145532),(1543,102815948193838),(1548,13960265743),(1551,16107700288),(1552,1441220604597854264),(1554,135805323829418),(1555,1441220604597854256),(1556,1139547610493149365),(1559,16980074679),(1561,9076640358011872919699),(1562,135255097991303),(1563,57491260978446982670728657867993333766),(1565,135805323829390),(1567,10603585566),(1568,12885426223),(1569,86447494099215538185011214),(1570,75264524164657480039145531),(1573,16174891209),(1574,235851754438736),(1575,1017931725500956806),(1577,9335178537559492362413),(1578,1932094273827299398),(1580,15571108055),(1581,1585333595798167632),(1582,37782510941182860168781846),(1583,4612122917624928198678),(1584,12214255663),(1585,130304208887976),(1586,12619041168280206852168),(1591,12987070844371909402653),(1598,9297870667657008095262),(1600,10589070662788589477910),(1602,5050929127934261315144297748938774),(1603,609134810942670958924904456214),(1604,98416425255046),(1605,981893582163271818),(1606,12618009843414642122777),(1610,788210208669253766),(1613,1396148323836420134),(1616,3579078226250094305309),(1617,103372308143962049745707030),(1621,1108003720061845646),(1622,963853891262038105),(1623,132506990469263),(1624,986391685037899935),(1632,963870386017198219),(1635,13959946375),(1639,12617969311018801094687),(1642,100615985512583),(1643,3209985700644520189966),(1644,103916332507302),(1645,101167352111155),(1647,56826413423925238221193362),(1648,842269349062525062),(1649,1126003273486426282),(1650,1126003273486426285),(1651,810742502202261534),(1653,10201473048),(1654,138554640236716),(1656,4464634536726975152184),(1657,9187564040474582171816),(1660,11409809454),(1662,9335151511560124850348),(1664,8265123232005697019962),(1665,4464634536726975143992),(1668,7932924197847889428614),(1669,16107372568),(1670,9335151509361906786461),(1672,56826413423925238221193367),(1675,15570878630),(1676,135255098253447),(1682,16712081644),(1685,9335174027362191507637),(1692,16644964472),(1693,9150404799260976144438),(1694,1117024664621293736),(1695,9150666048727602815144),(1697,1117015863091470423),(1698,916150590515489564037988368414),(1699,986380138286637190),(1700,1558295504688332826),(1701,1117015867252736089),(1703,1008889886528970839),(1704,9150449851754554531870),(1707,9150666030035837517881),(1708,9076635854963142459558),(1709,7121294485151041167390),(1711,12349530158),(1712,128104850071694),(1720,130304611573926),(1722,1008923974476578905),(1723,10552375365460568563734),(1728,1108009767174193295),(1729,515043205641529215043431448602),(1731,9150693078024834056358),(1732,4612231007314519744541),(1736,1121531562716274869),(1737,981871590654828571),(1738,9150693078024834113671),(1739,1562782060006227994),(1741,824246153319178382),(1747,1085482419765870744),(1749,968376736571383955),(1752,9150693078024834195622),(1755,15570755759),(1761,864770300876505137),(1764,37783396384898398025883670),(1765,104577839258251313914986555),(1769,3579078226250094059542),(1770,74961702814812763639717946),(1771,101167352135855),(1774,986391134476779675),(1775,11745411231),(1777,1139513522210095258),(1781,98967590600810),(1783,80273610948655),(1784,9076626847213997572243),(1792,16643981359),(1793,87421711368216),(1795,132505111339181),(1796,16175136913),(1797,11437373169657520111647),(1805,14631157850),(1807,1540350382927732823),(1810,1085497263172845720),(1817,123617129618052973334986786),(1820,1751925546499235846),(1822,9076635854963142344851),(1824,990912328974688403),(1827,9076626847211648532614),(1828,136905574195384),(1830,86446239720618525130047535),(1838,16712081633),(1840,36573585126071831024336951),(1842,9298023790046486437952),(1843,206716307021912),(1844,79167991570447),(1845,95667175546895),(1848,11843201539279130247199),(1849,26296534905579585715617823),(1854,74960116241692341310070841),(1855,4612231007314788409404),(1858,138554640236733),(1859,1135026959979126877),(1862,3357703786015062482966),(1863,1288061931101593614),(1866,1966127),(1868,9150566947541339070491),(1869,11409670190),(1873,16980336823),(1874,594277109926342004159474753558),(1878,120410952876179),(1881,8117553796213345149082),(1884,16913408169),(1885,16711876777),(1886,10200932376),(1887,132504439890062),(1889,788217355763269766),(1894,1135043457753980982),(1895,74962477695179439113060486),(1897,9298280541963148509358),(1900,684613670927802423),(1901,1085481871889260710),(1904,4543799551110257259754182165364767),(1905,2066283055127776673814),(1908,10551947467966604615705),(1909,842269348123074694),(1913,71636972226331059042861204),(1915,1012672734756945604285275889698),(1921,124258102993071),(1924,3209999211993493659677),(1925,3209999211993493659674),(1926,1400667868462891030),(1927,8855202854738076377137),(1928,93469629595694),(1929,7084369463005371957271),(1930,127558516924462),(1932,96722330575308749361905720),(1934,1126006022265495725),(1936,116010692018355),(1937,11745443975),(1940,132506319184041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521488 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c46a8baf1739 0x220402787e301da 0x2cba077c8fb001a 0x59e6458af91982) (w 0x232404586810071 0x2d540fc82ae8073 0x1c0c14b874b089a 0xe447e8019112e)) (q (w 0x235447480ef11f2 0x1f8c46480ed0116 0xe60068881009e 0x5c10f8e39055d) (w 0x17f45fd866707de 0x1c343b0878f0266 0x2c743a789b10da2 0x3be18180ed0466))) (q (q (w 0x59c41084230029 0xe418180ef07a2 0x235412d88e9108e 0x13c3f188c90116) (w 0x86201cc00d1102 0x6cc3e184510c1a 0x235412d88e90a8a 0x24413840ef8116)) (q (w 0x1f8c006888100da 0xf6c2224167809e 0x164c3b5845f02ce 0x3be01c844901de) (w 0x59c13a83db0dad 0x3bc2cb876b08be 0x16a077c0390116 0x20841ee8897028e)))) (q (q (q (w 0x1dac4b9845f1dd2 0x3bc400854b0b26 0x13c3f1800d1102 0xe601c808b11aa) (w 0x163401c84d700f5 0x5fc5174039809e 0x54410405b8072 0xc0c4748847033a)) (q (w 0x16c47d800d1102 0x1ee400804f0fc6 0xfb420d86830181 0x1c6433385930936) (w 0x24241dc891b0ec2 0x3b8c0c4818f0dc2 0x13b41818b291682 0x6cc08f408b81ce))) (q (q (w 0x164c00b800081df 0x1d8409982dd0b2e 0x1b8448486cd0e12 0x52c07784ed0606) (w 0x8c47488470116 0x200402d88fb0072 0x220441080e700f6 0x602787e3001a)) (q (w 0x1b3c37180a502a5 0xb54385804b00ee 0x19bc14885b505b6 0x20840738001112e) (w 0xc0c01c8023108e 0x23ec276800d1102 0x200402787e300b6 0x20040ce807b11aa))))) (q (q (q (q (w 0x5e3bc85a28003 0x2cc42508a2d0a35 0xe42c68a2f0252 0x3b446480e300b6) (w 0x13c3f1800d1102 0xb744bd88c88097 0x1dac3b0870d092e 0x13b4181859319e2)) (q (w 0x1f8c02d88fb0096 0x7cc0068881009e 0x5dc0bc89ec80ef 0x1c1c36787130262) (w 0x28ba03dca890e16 0x64720831d04c2 0x23f433c807b112e 0x150c2a5855d11aa))) (q (q (w 0x13b4000804b00ee 0xe402d88fb0606 0x34440804f0fc6 0x1a7c1b387428003) (w 0x1dac31887250033 0x72201cc5971252 0x12e385899b12e6 0x22ac30b88f91512)) (q (w 0x25cc06f404f8002 0x23e439087231236 0x1de00088ab0c2e 0x98c03dcd710045) (w 0x1bcc126408b83ea 0x326c13182110d62 0x12c4748847052e 0x4455861711f2)))) (q (q (q (w 0x112460340a5855a 0x225c33d803903e2 0x22ac30b88f9014a 0x10ac29e40a58002) (w 0x24a4224862314b2 0x41c31981630cfa 0x29447e8e87143a 0x185c47c854303da)) (q (w 0x22ac3a1824b06ce 0x19741698077152e 0xa441b140a58002 0x1eac311824918c6) (w 0x33943c784490046 0x58c33e86651252 0x2874083863306f2 0x37ac02188fd1d0e))) (q (q (w 0x92c1b388e9108e 0x197403b8a970e86 0x22ac30b88f90096 0x29605282d30002) (w 0x19ec0458c9b112d 0x18cc47e80390d46 0x36422489290c62 0x23e42a1804b014a)) (q (w 0x19741698a970c2e 0x22ac03b874306ce 0x3c74011404b8002 0x22e11a802280ef) (w 0x29649d87850805 0x1dea06fcbff0045 0x83411d40ef9362 0x20c400a41079146)))))) (q (q (q (q (q (w 0x147c0a785a90a1a 0x1d2c6e9823b0c06 0x106c184411f88ee 0x1c2c4b9819108d2) (w 0x234c43c888f1512 0x10b208fc11f107e 0x6845e84129881a 0x3654011413196ae)) (q (w 0x26c422487b28267 0x41c4094153963a 0x21c46c9823a820f 0x342188879101e) (w 0x15240294107820e 0x26ac04e84be82c7 0x227204ec91b0e12 0x7720b3c88f18be))) (q (q (w 0x1b4417e8b09029a 0x20c4449872508be 0x3a343a788711112 0x7720a6c0e9085a) (w 0x52c36786e30e3a 0x2a245a0870b1336 0x21e444782fd052e 0x53441f88d31146)) (q (w 0x3a34438414d81d2 0x59c4484177901e 0x16e02d88e082f3 0x5fe0fd80930de9) (w 0x85a0c4c92111a1 0x646544818f874e 0xa5438e832d02a9 0xdbc14b8287184e)))) (q (q (q (w 0x5e6599817882ab 0x328a0d0c1431761 0x26ac5e389ab013a 0x159426f84008393) (w 0x7ee6028d3e83bb 0xabc5d8420d83e6 0x3e423b814f11e2 0x270445484df09ba)) (q (w 0x176446b42118572 0x1afc0c88c26842f 0x2aa0c8c7250e1a 0x3e44df40ab82b6) (w 0x8d60518750843f 0x20946a886171045 0x3e474642379026 0x71421887f08493))) (q (q (w 0x192125c36f0e8e 0x21e43fd88d905fe 0x1c740718aee80cb 0x238c1b6828114ce) (w 0x181c47e424d8ffa 0x152c14f42619202 0x98e40d881306da 0x2f42138c3d1190d)) (q (w 0x46c1444281936a 0xabe73388f0850f 0x27b215cc36d0389 0x22bc442890306de) (w 0xbb60718a6685ab 0x16bc3be82f519b5 0xc2648a86df0e26 0x375c6ac8df10551))))) (q (q (q (q (w 0xc22154c2070cb2 0xbb60a7836f05da 0x35a184c46102b1 0xbd4333425d84ba) (w 0x26c41e7878f0552 0x2ccc1ab87010fe6 0xf446b885c901ae 0x3c0c4ad8b8b17e6)) (q (w 0x225c4488b15040e 0xaa60f986591136 0x2cac22489e713fd 0x135c1ed814f030e) (w 0x3afc735431d824a 0x28d418e832f80da 0xc761df83db1e06 0x3c0c6b88caf0e7d))) (q (q (w 0x2d421a0c1f3040e 0x27ca1a2c477029e 0x1d41978b3b07a2 0x3c407b8547068a) (w 0x211c26f8e8d166e 0x8c51a8b1511f6 0xc7406b84770682 0x1d60f982a9029e)) (q (w 0xaa623082071db5 0x6ec0d882e51c99 0x35c0a7823b0fc6 0x2c54184889711f6) (w 0x61c03a82a90046 0xb960d88d7680eb 0x39c22b80990fa9 0xf6c26b8c8702b2)))) (q (q (q (w 0x21c444d8657024a 0xa0c5908602863b 0x3e444d88911666 0xb943ea428381ae) (w 0x135c04e814d0dc2 0x3e414184610796 0x20ec18e80d708ee 0x1d4444889b10e2)) (q (w 0x39c3f3414d83e6 0x135c4728b290132 0x1f5c62681d08507 0x32c26b80990fbe) (w 0x118422b857f0506 0x5642e882970892 0x195c0928c590a22 0x3e409a41d183e6))) (q (q (w 0x221447d893b052e 0x17aa09ac477029e 0x270426f829705fe 0xb966c184448507) (w 0xa2457f836b03bd 0x1bc392811b0126 0x119462d87b70ed6 0xd1403682e50892)) (q (w 0x21f441680f101ee 0xa0c1248e8d10f6 0x77e23b814f030e 0x2294144c4df0491) (w 0x4d609a81df10e6 0xf2c26b82490a21 0x74406b813508c2 0x1d603a814d029e))))))) (q (q (q (q (q (q (w 0x8a09ac6590e72 0x22ac47e8b9905da 0x1fcc0d88178829b 0x298407c89810faa) (w 0x7cc18e80d708ee 0x21c441d889d0c66 0x4d403a88891136 0x5ae036816a82f3)) (q (w 0x1b8c4a189151276 0x53c44282d50e2e 0xa5c17f8b2683a3 0x53c0ef824b110e) (w 0x29445841df88ee 0x29606b81df10e6 0x6e617f81b91295 0x198403684ef0f31))) (q (q (w 0x22c43eb86330026 0x31640fa85c90372 0x7cc14b80cb1716 0x29409284d70a22) (w 0x4d40bc814f03a2 0x7545c5407580ea 0x32e2148b5e814b 0x386a09ac9b10465)) (q (w 0x1a1a0bcc0750682 0xdbc31185ed0f4a 0x135c2e541b98c66 0x77e0928b8b18b2) (w 0x2fd462d83ed0579 0xbfc41f88d11152 0x1dec3ee424b91b2 0xdac12584610362)))) (q (q (q (w 0x1c743c78743075e 0x2ddc385899b12e6 0x7cc0ef80d700ca 0x228c46c82ff0c1e) (w 0x223c0bc8879052e 0x494599406580ea 0x19440f407589ae 0x8361068a2e82f3)) (q (w 0x135c26f812501ad 0x836032820c8497 0x1944418d57024d 0x185c4484127841a) (w 0xaf603a889b1076 0x117c4a1812b1229 0xa5c358822f0f12 0x2d040b589188257))) (q (q (w 0xda409582fb164e 0x53c146829506d6 0x7e4108412b852e 0x35c23b8249048a) (w 0x5ae442829711ca 0x30da0fcc401024d 0x1bc07885470ea6 0x3a34029876100e2)) (q (w 0x35c4e08c5b068a 0x20b42888451024a 0x53c17f890f109a 0x97430b4211857a) (w 0x1edc3e085d9048b 0x3e44a0887a84bb 0x38c23680d70506 0x1b44848973122a))))) (q (q (q (q (w 0xebc48c871d0e46 0x61c108825d051a 0x1fc2108c2bd029e 0x270423b8bdb035a) (w 0x262c487801301ae 0x38c5db425d85fe 0xb56092846d0a22 0xa0c124861710f5)) (q (w 0x20c12e82d501ae 0xaf40a781f90422 0x49c30486070046 0x9120fcc20d030e) (w 0x234443c85d905fe 0x1940fc88d911ae 0x181c09541f9841a 0x221444d884f11e2))) (q (q (w 0x9162d98b408423 0x8443e381bb049e 0x7440a782970d02 0x2ee20e8c89b110a) (w 0x9120e8c1d105fe 0x49428884fb052e 0x35242a88b3a8423 0x1c7c07887530092)) (q (w 0xb9c038806f0e3a 0xa341b68a1b075e 0x20b421887b70fe2 0x84406b8f0b029e) (w 0x53c304860703a2 0x9b40dd8d3a8093 0x35c1e8847705ca 0x8c0418115128e)))) (q (q (q (w 0x53c02484630c12 0x834032812702f2 0x12603280cf03f2 0x2c9c36f865f0135) (w 0x1be06b82491276 0x1260328049183d 0x852032c4f70249 0x23c03f40718d6e)) (q (w 0x63406a834280ff 0xeac38e89090e22 0xa942c386bc811f 0x26e49484eb06f2) (w 0x221a06ac1fb0045 0x49e26f8a311cc2 0x239c0bcc0f91515 0x74607c809c8377))) (q (q (w 0x1fc43b88179100d 0x255c46387f482f3 0x7e62c6851d0ad2 0x83644d8bfb1121) (w 0x2cb2108cf030045 0x1574533812d01c6 0x752096c36f0282 0xefc0228b8b0226)) (q (w 0x144417f81de8227 0x2bfc1524215824a 0x340c3cc844f0e4a 0xbd43308a0510c6) (w 0x172444e8e3d0c66 0x256c10389ef0f72 0x1d44198b1501a2 0x20c444d8891112e)))))) (q (q (q (q (q (w 0xefc32c80451126 0x4421940d183e6 0x20140ae83370a72 0xe8c1eb8903025a) (w 0x2c54781820713de 0x213c47288fb0ed2 0xefc32c804511e2 0x7cc08980d701a2)) (q (w 0x81c71e8e468023 0xf8c2d1412d8cb2 0x18c43bb81d30cc2 0x1a7c37388011bd6) (w 0xd9c1b5836d18a6 0xf42518bd6848b 0x2004060815d091e 0x3a3a12ec6810a3a))) (q (q (w 0xeb438e890904d2 0x3f40eb82698282 0x1db432c825d0aae 0x9a20ebc045077e) (w 0x97c0c5880104ca 0x1204246813f02ba 0x9140eb83e3007a 0x2fec62d85430836)) (q (w 0x137c2ee876b0f32 0x1140f983bf0eda 0x6020ebc56f0cf2 0x9940c5818d01ee) (w 0x2bb45c6424596fe 0xdb462988010ae6 0x117c12283ad06ce 0x19e42b781d70e4a)))) (q (q (q (w 0x1140f983bf0eda 0xfb40ba801683af 0x1dac3cc8c5b0cc2 0x914613401789be) (w 0x28c400b872508be 0x75c47e836f0c66 0x4b40118b150fc6 0xbd4185830d060e)) (q (w 0x35c26f83bf008a 0x10ca00bc1f30226 0x310c071815d066e 0x1e64036845f0db2) (w 0x17244c4803104ee 0x81c4f783a307ae 0x19640228f0312b6 0x7cc0c38113077e))) (q (q (w 0x1e645648c5a8063 0x9120bac4df0ed6 0x117c1d583af06d2 0xc401181750e4a) (w 0x137c06880170dba 0x440f9811301ae 0xc617a86dc802f 0x2c544f7812d11ea)) (q (w 0x214a0bac65911d2 0x2c544f7812d0062 0x137c0ba8017108e 0x3441df8659008a) (w 0x440f9811301ae 0x297c2f0808e802f 0xbd41b7863300da 0x4b42e488e704ee))))) (q (q (q (q (w 0x28d44ad820713de 0x344008801711c2 0x1964022811301ae 0x28ba008c1f3077e) (w 0x7cc008801783f6 0x93c54589028023 0x2c040718101091a 0xf840ea8ead0906)) (q (w 0x22140228bd91716 0x12f4603803c8063 0x23e0ae86190902 0x8fc0478f230ed1) (w 0x2214022856f0462 0x24c5f6821e81a3 0x1c740a5899b065a 0x24e14b83ad052a))) (q (q (w 0x1a2c20e85f300e1 0x1c63d4876b0b2a 0x90414284350f8d 0xc4c03885928203) (w 0x242422f89ab0ec2 0x1ac414782430dc2 0x23c430781010d6e 0xdbc07c88fb109e)) (q (w 0x221417b82fb1206 0xa540a4809280e3 0x221442782fb00e2 0x240c545890306de) (w 0x3e405b880501a2 0x2c5414b803101ae 0x239447d88850c16 0x12400881f31136)))) (q (q (q (w 0x26442b8c868063 0x1c632b812507b6 0x83433283671559 0x1c843b287990e86) (w 0x35c07c81d104e6 0x15bc118823f00e2 0x1d402281f30cf2 0x1c62c4807081a3)) (q (w 0x3e47058ef70625 0x25cc1d7807101ae 0x11243c587250e1a 0x24a467887990f2e) (w 0x227431988630cca 0x21c441d8b1501a2 0x20c4448889700ea 0x12400881f31126))) (q (q (w 0x3c8c41740d18062 0x314c3f8823f011e 0x19e4022836706da 0xb2c0f841018ade) (w 0x17e42e78e7d007a 0x112406c86230c4a 0x1145fd8c5b0a86 0xa1c03c40d98cf2)) (q (w 0x3a3c1a380f7009a 0x1c9422f86bf165a 0x1fc40a080d90ed6 0x11441780a1011e) (w 0x299417f882d10fa 0x14443058b150202 0x35c48782ff1102 0xc400880d1042a)))))))) (q (q (q (q (q (q (q (w 0x136024856f03e6 0x220426f80f9009d 0x189c63240d991c2 0x30408883b50e6e) (w 0x2fec62d83ed0836 0x26c448d89730cce 0x1c8439186350e22 0x4041d5899f0e3a)) (q (w 0x137c340851d10fa 0x3060f9821501ae 0x1b45fd82b318b5 0x3e40e88cd70eca) (w 0x137c0608101852e 0x3060f9821501ae 0x186438e8abb0031 0x4fc4cd8573011e))) (q (q (w 0x3c242f58b770ffa 0x8540c3887b052e 0x30458a40198cf2 0x15bc02680d90032) (w 0x44068821501ae 0x660f980310092 0x28143b283e9063d 0x6e42248c5b163a)) (q (w 0x13626f86330c1e 0x6e422e8eb90081 0x134071813d035a 0x1444022882f019a) (w 0x36243f8836f024e 0x2c5453284df110e 0x262c48782ff1102 0x34410a80d705ea)))) (q (q (q (w 0x7cc01880490022 0x40444340418032 0x21ea026c4df0dba 0x64020804d0376) (w 0xc4068821501ae 0x66024801103e6 0x364018c6070469 0x35c5328d3905fe)) (q (w 0x2ee4034881f145e 0x1140f980110032 0x20c5c140118092 0x22ac30581088033) (w 0x3ab4085824e8083 0x21cc457804503be 0xdcc71981ce809b 0x1c4c3b089ed17f6))) (q (q (w 0x2ca436f890907ca 0x5047848b2d135e 0x23a041c0f909be 0xcb40c0408f8ade) (w 0xa5c2c981730ec2 0x320421c86228183 0x120412182590a72 0x6b401e87bb00d6)) (q (w 0x150c0be818507c6 0xdd471986b10182 0x3e426f804506ce 0xc0c17c830102ba) (w 0x229c04187f5019a 0xfb423c40c1906a 0x333c260814b003e 0x19845ab8bd118b6))))) (q (q (q (q (w 0x1b7c3b187490ab2 0xa5c4608a310f22 0x33631980f909be 0x14e41e8806d01b5) (w 0x115c2b884cb0886 0x93a068c3c9081e 0x1fd40ae80d10182 0x20d445388af0106)) (q (w 0x18cc066862d10e6 0x20c3fa808f1162 0x20dc02680d709be 0x21cc14b8b1514ca) (w 0x12402281f30082 0x22bc44488a7106a 0x1f6c00888a51156 0x2002008c0111156))) (q (q (w 0x3a8c0244083836a 0x33615480108183 0x103c28b8b4d10c1 0x1b7206cc0450792) (w 0x225c47d88fd061a 0x3640c9860b1d7a 0x44c1df80cd0046 0x13f456284d703e6)) (q (w 0x61c02480c1129a 0x7cc00b80410022 0x9cc3cc8b22802f 0x226c44b87d5162a) (w 0x247449f8cd68083 0x16cc02082970183 0x64c06b823f049e 0x12b428884d715a6)))) (q (q (q (w 0x114230856f124e 0x5c00880490ace 0x2a5a066c81f0083 0x181c0da871d1b86) (w 0x2a2414c89f91336 0x28bc17f8a651e12 0x3345dc80f91a72 0x7cc020806901ae)) (q (w 0x4400b8049008a 0x1f5436881308083 0x3e40d887990dc2 0x7841be866503a2) (w 0x1c4431863301ae 0x20c444d883b113a 0x135c23081f30a3a 0x253427e8ac50a22))) (q (q (w 0x5c00880490082 0xb6c4d083aa80e3 0x26ba066c24f0b66 0x10fc0bc83d10282) (w 0x64c27d840f01ae 0x135c23081e1019a 0x2b142888071052e 0x124020894d09fa)) (q (w 0x1fa2066c0170022 0x2a2c4cd89030f66 0x6c412785b305b6 0x14440388297019a) (w 0x253427e8ac509ae 0x104008804908c2 0x5c5dc4071802e 0x1c440f40cd80e2)))))) (q (q (q (q (q (w 0x355c17f840081b3 0x36c545826081b7 0x35c06680f901b2 0x5c0f9807100d2) (w 0x16cc06040418082 0x135c0c980d7049e 0x11842b78927095a 0x1044398889052e)) (q (w 0x1240088567002e 0x1c602088ab0fb6 0x93c50082711239 0x6c4068803d09ae) (w 0x3e40f9894d158a 0x231c3fa815d0fb6 0x13406b80f903f2 0x182c0118a65106e))) (q (q (w 0x7cc14b80711162 0x222402480450022 0x10443988ab115e 0x372c4704011802e) (w 0x1c44063401791aa 0x17b452840419336 0x13624a81b88093 0x814011407188c2)) (q (w 0x31e321803c8183 0x35646b8866b1a19 0x174c3288207049a 0x3362ea88df1122) (w 0x36617d828b075d 0xbd431880491a49 0x221c42f8b6706de 0x181c42340498a22)))) (q (q (q (w 0x84c0e6817e8203 0x44602e80228217 0x2a240a4810b05bd 0x76c052410b852e) (w 0x6fc0de809e814b 0x4942798caa813f 0x6bc3f841318ca2 0x6347478293027b)) (q (w 0x3b320b9c187001a 0x17242dc866113de 0x165c22486251db6 0x1b84484891b0ec2) (w 0x22045dc8b1502e6 0x163400689c1110a 0x172417a8a9882e7 0x112431083b318b6))) (q (q (w 0x2e0c11f825504a6 0x22045dc8b1504ea 0x5cc0368175801a 0x11400688851382) (w 0x2fb20b9c58d01ae 0xf94012841b01fa 0x13042cb859308e6 0xeca012cb43055e)) (q (w 0x7d40008b1519b2 0x1b8417a8709043e 0xa5c06b8bd119ae 0x192c5bc40fd82e6) (w 0x7b426b8d430a86 0x16542408bb5100a 0x8fc1298c5b0b2e 0x12f44b9813f0282))))) (q (q (q (q (w 0x1c2c4e682750892 0x7d4051821f1706 0x181c5328277192a 0x16340228001162a) (w 0x5cc07e806d01f2 0x253416440fd81ae 0x3443d85111772 0x5ce02e8a348283)) (q (w 0x3b6a0bcced911f5 0x181c532829908c2 0x1140de8179162a 0x1c2410f817d83ea) (w 0xa5c5e88cd70dc2 0x3f40b980d70282 0x2c540418e6a82ff 0x11840db89f88107))) (q (q (w 0x1d3426083d1088a 0x9dc0fa821f0e16 0x50407c8b2d0106 0x2a22041c06d02e6) (w 0x1b84384821f02fa 0x35c0a080f90106 0x20e0bf80fd02e6 0x2cb440284e70f95)) (q (w 0x7d410f870b0dc6 0x6f401181b704ee 0x5fc0368083013e 0x3f40a080f902e6) (w 0x189c330408381ae 0x18940fa85c905be 0x1d8462d84491db6 0x1b84484891b0e12)))) (q (q (q (w 0x137c07c8bd11686 0x17243198a04813f 0x11241188621113a 0x9d44e9823f04aa) (w 0x137c04f806d04ee 0x207c0068871008a 0x1f5204fc897162a 0x6f42e481f5150e)) (q (w 0x224423086411db6 0x225c40f8b15013e 0x226c06b800d10e2 0x3ab405240838106) (w 0x2e2402e409f808a 0x634036811513a6 0x49426b86e312e6 0x226c5d5889c80bb))) (q (q (w 0x1e5c38582df052e 0x27bc04f80e300ba 0x1724111857f07c2 0x13dc5c58c5903ea) (w 0x144426b865703e6 0x1760068083024a 0x1d8410f82130049 0x242448d87091356)) (q (w 0x3e45e88b170dc2 0x25cc4a04025852e 0x52c08580790e16 0x3c3416f40798292) (w 0x2bda00ec01d003e 0x2c5c37086271236 0xc0c07c8bd11686 0x20e0068bb8803f))))))) (q (q (q (q (q (q (w 0x27e46b828911fd 0x20fc640807916ad 0x94124806d003a 0x5aa00ec29701f2) (w 0x182400e88a909be 0x35c041809f0c0e 0x1a200ec58d001a 0x207c02e801d03e6)) (q (w 0xa4c5ed813c803b 0x270443c817708ee 0x16340c3800d10e2 0xc0c08f402581ae) (w 0x53c26f81af0fba 0x344e68e990586 0x17401280f90b1a 0x2e0c58a407981ae))) (q (q (w 0x1d842cb8449112e 0x10b45a189b100da 0x1e4447807508ee 0x17406b802501f2) (w 0xeca012c01d0b1a 0x1dac1c9870d04f6 0x19fc01d8597078e 0x5640fa896b0892)) (q (w 0x7cc62c8b8b0446 0x34092851109ae 0x12f41f5851a8077 0x4945168b310942) (w 0x17414b803a80f3 0x940928511003a 0xc0c00a403b801a 0x1b543f981af0faa)))) (q (q (q (w 0x226c447807901c6 0x144401d88931062 0x34012812509ae 0x5600e858d00ba) (w 0x1f4a00ec3930649 0x49406b8107037a 0xe94288888510f6 0xa5c0374025801a)) (q (w 0x207c69c814f00d2 0x5401280cf03e6 0x62201dc18700ba 0x3e44e682c3036e) (w 0x20e18488d080df 0x39c03c84990455 0x20c0a789cd01c6 0x1bc06b865707b6))) (q (q (w 0x61c02e8015004a 0x56406b40258076 0x6dc3ea82c30476 0x223c4488461037a) (w 0x17401d80251136 0x29940184015802a 0x11400a8a2f00b6 0x6f42d988c6804b)) (q (w 0x98414b81b713f2 0x944f7881f1772 0x9600a8651001a 0x5843f280e71399) (w 0x207c5dc814f0c0e 0x3401280cf00b6 0x2f0c2d64031802a 0x2ee40a785d68077))))) (q (q (q (q (w 0x35c012800d019e 0x207c00a8031073e 0x7cc07a8ed2804b 0x94018cbaf001a) (w 0x44704015802a 0x6623280188003 0x58a012c3030ccd 0x180440d405b89be)) (q (w 0xf64098405d802a 0x20e00a8a0880df 0x35a04fca650ea1 0x2964898069044e) (w 0x294037838d01ad 0x24405c809f008a 0x340f98a2f0c0e 0x20c0ce81a30002))) (q (q (w 0x9444d406f82e6 0x377c01140258faa 0x3d60488b82814b 0xf3c0f885c90d25) (w 0x35c28a8a29150e 0xf1c0f981df007e 0x299437c81f503fe 0xe643e68303162a)) (q (w 0x2ebc00081af0366 0x10c00a85831022 0x740e1403f80de 0x1be400c81ff078e) (w 0x10c000803f162a 0x187c58a401d80de 0x4006801d0346 0x1faa00ec06f0086)))) (q (q (q (w 0x25a01fc8251b12 0x164437c88190b72 0xecc18185c90676 0x6bc6ad87cd1142) (w 0x3ae4412824b007e 0x1bc408801d104e 0x540068001162a 0x29a01fc06f0062)) (q (w 0x14d401289e9052e 0x2be436b870d1236 0x16ec3b587650d4e 0x22842cb85c91876) (w 0x276c22481f51a96 0x271c07a8ddf02ae 0x1cbc0d1801d0122 0x1bc01f8001162a))) (q (q (w 0x3b3a00ec06f00ba 0x7f4011402583b6 0x1761048022807f 0x8a037c25b0479) (w 0x81c01140978472 0x3d61378022814f 0x8a044c0890045 0x7fc01140918122)) (q (w 0x41e512802281fb 0x8a085cab50045 0x96c6014115922e 0x4f66128022823f) (w 0x8a0a0cc3b0045 0x96c62741499916 0x55e67180228297 0x8a0b1c4c50045)))))) (q (q (q (q (q (w 0x2b04011416b93d2 0x5de6b0802282e7 0x33ca0bec4c70045 0x3774011417f84b6) (w 0x61612d8ed28303 0x8a0c3ceeb0045 0x28ac01141899db6 0x6b612d87ec833b)) (q (w 0x8a0d9c3e10045 0x14bc01141b98a16 0x73e26980228377 0x8a0ebcbc90045) (w 0x160401141db9e46 0x7ee1bb802283f3 0x8a0fec25b0afd 0x346401141ff9e52))) (q (q (w 0x81e1758022840b 0x8a01ac0350045 0x338401142099706 0x1860308022841b) (w 0x8a109c5f50045 0x18c01142278f6a 0x8ae13c802280c7 0x8a118cec30045)) (q (w 0x214011423587ba 0x8e637c8022810b 0x8a11dc6d90045 0x36dc01140f381e6) (w 0x6600c8022847b 0x8a03fc07f0045 0x1cfc01142418882 0x91612d832e8487)))) (q (q (q (w 0x8a096c12d0045 0x2994011409f813e 0x1060208022849b 0x1992011c0cd0045) (w 0x31c33940cd8f32 0x3444040c78ba6 0x4940104253803a 0x5d212ac4d709c2)) (q (w 0x221422386d70826 0xa431086690b76 0x29467c86a70042 0x49412a896f0376) (w 0x21ec2888bb90c16 0x5440781a30fa6 0x76129800d003a 0x20e00e81ab0105))) (q (q (w 0x2a1c2158105102d 0x2b43e68afb158a 0x173c0de81f50b76 0x188c31281890b92) (w 0x54410860b08c2 0x544128083003a 0x20c018801d0356 0xc40d5880e8063)) (q (w 0x5600e800d002a 0x76071813f02d5 0x712018ca890082 0x201c50880bd003a) (w 0x169c315401d85fe 0x3240b540418b56 0x2a2c38e80e30e22 0x111a041c36f1842))))) (q (q (q (q (w 0x1b4064c3d1080e 0x1d4c0c684c30a42 0x1dac3b0845f1362 0x229462e88a2820b) (w 0x24ec4c3877c82eb 0x204c07c8174831b 0x3c4c270874a82eb 0x68e3fa81990fae)) (q (w 0x94e17e80ed1515 0x231a12ac6ab0755 0x7ec409425981f2 0x206c26f823683f7) (w 0x85c46c4237904a 0x2166608084842f 0xa5210bc21711a1 0x7bc054836d0c36))) (q (q (w 0x541258565100a 0xb4c010821708ee 0x2f6c2ec88048153 0x85c23b80a90a12) (w 0xae2054c2d30042 0x2a447287fd073a 0x1654497818e8153 0x269c16e418f92ee)) (q (w 0x36606c822e842f 0x19441ca80c70ce9 0x8be23b8b70818f 0xb8a12dc5491889) (w 0xe5442f80eb0652 0x1f8c05d880081d7 0x97600a8c1e8177 0xf2a08ac4070229)))) (q (q (q (w 0xf401084271c3e 0x5441cf80910206 0x1764470425f83e6 0x66404242698c0e) (w 0x27c02280a904db 0x34e440f82690172 0x8400a80111412 0x2a616981f300d2)) (q (w 0x3b40c1819f13f1 0x9be16980210fc6 0x27c0c1808513f1 0x181c04a87e51586) (w 0x8405481a504de 0x5400880691412 0x207c12e81f305a6 0x28245a28d0a810b))) (q (q (w 0x149c098806d0122 0x362054c1f302a2 0xda41b587830e3a 0x2ddc12a87071336) (w 0x4543e140d9852e 0x33c23b812b0822 0x282432e86810402 0x21405480210556)) (q (w 0xb4c12e881f052e 0x456303884711d2 0x45417e80c70fc5 0x23a442380d905ea) (w 0x8432e86810c0e 0x207c14b80850152 0x36650482d304ba 0x2fba08ac67904fd))))))))) (q (q (q (q (q (q (q (q (w 0x33c41e824902c2 0x2dc4fc83cf022a 0x54450482ab01b2 0x214054802103e6) (w 0xb4c12e881f052e 0x4ae0a3829a822b 0x5e4fc801706da 0x35d417e80ed0251)) (q (w 0x11dc00b81990fc6 0x2a9a00bc2d30042 0x544fc88cd0256 0x27c136812b903e) (w 0x5c30388e30172 0x1a9c02b867908ee 0x2a40108651022a 0x97440f8297010a))) (q (q (w 0x135c01d401785a6 0x33c070824905ea 0xa6402f807f008a 0x54450480d9012a) (w 0x840f98651040a 0x207c14b80850152 0xee00b82d304ba 0xa412f85bb0a05)) (q (w 0x3c3c3a68a530dae 0x51c4f682950e2e 0x19e40d489f906da 0x244353819f00ae) (w 0x21432880170076 0x5e12e82d3103e 0x1dac049831303d5 0x6440aa80a10e9e)))) (q (q (q (w 0x181c47488e10eda 0x95417d82f70202 0x27a01dc29706de 0x1f8a02fc0450146) (w 0x181c01d807f8362 0x27e4067804500be 0x841558259031a 0x194410280a90452)) (q (w 0x7cc1698a090022 0x207c14b801704c2 0x25f201dc015183e 0x157430a818f0c26) (w 0x23843f1819913f2 0xbf41b7860711d2 0x11dc09540858106 0x1f9402f8199019e))) (q (q (w 0x8417e808511c6 0xec04180db0152 0x5460f801704c2 0x216169881f052e) (w 0x19fc0d28ceb00bd 0x36c17e8085175a 0x207c60f803b0106 0x5c169801504c2)) (q (w 0x109c1cb40179d2a 0x3284010403b87b6 0x2440cc80130fea 0x8478981288107) (w 0x228c041824f03be 0x2224169824b03f6 0x540088813115e 0x20e00a88a503e6))))) (q (q (q (q (w 0x5cc01083d10dd1 0x93c3eb81df08c2 0x5c16981f3034a 0x4440988af1112) (w 0x182c041c083002a 0x8c2042c0151156 0x2440228beb049a 0xd5c06489828127)) (q (w 0x24c4478d0108ee 0x66400987f30042 0x256048889105a6 0x3a6a04fc2270425) (w 0x11468040a9847e 0x1d94054859304da 0x27c01080ed013a 0x1d404880950faa))) (q (q (w 0x5c02182d31122 0x204444d81f3010a 0x1eca05cc0150022 0x135401083d1026a) (w 0x69404f81730faa 0x226c40880b908c2 0x21400a801105a6 0x3fa05cc1f3002e)) (q (w 0xe408d866707da 0x156c24d81451236 0x267c39080fb0a86 0x1e5405e8e61038a) (w 0x28404787eb06da 0x19e4022824d0e7a 0x20744048d51002e 0x7cc10a80210496)))) (q (q (q (w 0x540088825010a 0x74a01cc2d30172 0x16e4673862508ba 0x10c11c86a703fe) (w 0x5400881f3002e 0xf941b58586811f 0x165c1a183af0cce 0x1c4c38e878f0b8a)) (q (w 0x266c2f3874d12e6 0x11bc156870b0e0e 0x7fc0fa8ce70752 0x10c307808f00c2) (w 0x20246a88297002e 0x854010824b1042 0x2e4412808503e6 0x4401c881905a6))) (q (q (w 0x206413187eb002a 0x209410a80210072 0x5400882d31036 0xe605c81f3010a) (w 0xbfc14b899b0061 0x316c78c40318122 0x82411f844904da 0x8438e876119f2)) (q (w 0x5410a80910062 0x7cc00b804305a6 0xe405c808505fe 0xdb46cb89f680c3) (w 0x201449e88d903de 0x2012047c1990126 0x3b405e80a904da 0x84047824f0fce)))))) (q (q (q (q (q (w 0x540308091013e 0x21400b804305a6 0xe405c829703e6 0xa4c36087b28073) (w 0x188c2fb81930f9a 0x118410a83cb09ae 0x2e40f98017010a 0x20941698d510072)) (q (w 0x822030c0150022 0x18400b84610122 0x4461f40398072 0x380a030c039002a) (w 0x13c10a802101da 0x23ec53c82d303e6 0x25cc0258592809f 0x13c40087950e46))) (q (q (w 0x225c53c88fb0496 0x21400a860b1466 0x82027c0610072 0x266c2fb84ad085e) (w 0x2ec26b871d12ea 0x67c18a83cb0fc6 0x182c44b8461034a 0x18401c808505fe)) (q (w 0x380400b82d3009e 0x86c23540398072 0x17dc75d8221018e 0x17342ff8d2502fe) (w 0x326c17a8e48809f 0x17fc17181f50c8a 0x173402181f3033a 0x3b410b8c8c80c3)))) (q (q (q (w 0x1f72042c8910faa 0x1844a9870b18aa 0x17dc10d8021010a 0xca427f84a91a56) (w 0x392426b83f505ea 0xb8c3228d9116ce 0x16fc0fc81f507a2 0xb4c0f985ff009e)) (q (w 0xe42e686510086 0x3ac2bb4061802e 0x19442e68467022e 0x10c169801500c2) (w 0x5ca01cc039002e 0x7cc0c2406187a2 0x842a481a2810b 0x7ec0318d891146))) (q (q (w 0x204c452860b0496 0x222445588b1115e 0x54008803905a6 0x1124030823280c7) (w 0x24a401087d50f16 0x27c04a863319e2 0x2244408860b00ea 0x225c44e889b1076)) (q (w 0x54008803905a6 0xaca030c06303e6 0x316c5fd87e901da 0xc401081990ec2) (w 0x27c00e809105fe 0xb4c4738903104e 0x65c2e0403183e6 0x326c1a181f50656))))) (q (q (q (q (w 0x1c844cd87111236 0x540088c210e3a 0x1d61b7829703e6 0x195c03a809f1aa1) (w 0x7cc00a801105a6 0x108427180ae80eb 0x293c36e8a7d14a2 0x1040e6832b0c66)) (q (w 0x326c4f6834300a2 0x266c38887ab138a 0x2a2c38e871f01f6 0xa5c00a80111842) (w 0x23c546404186de 0x840208d5105fe 0xe4169803100ea 0xa5c03180150022))) (q (q (w 0x92c36e403180c2 0x28cc47e88fb14f2 0x18c03080310c16 0x267a018c039002a) (w 0x67c31981e11baa 0x226c41d8811013e 0xe41698889113a 0x7cc01880150022)) (q (w 0x209c0cf801c80a3 0x4401c88b11206 0x760288031002a 0x209440980ad00e1) (w 0x841e1804080c3 0x74030808300ea 0x5400882d300a2 0x7600b8031129a)))) (q (q (q (w 0x25340f384fd0099 0x225c00a88ab002e 0x11840cf803911fa 0x182c41088fb14f2) (w 0xc400a8011003a 0x3acc312401d802e 0x1fd40ae853308e2 0x7d40ea83d10aea)) (q (w 0x16fc0a8801b008a 0xa5c0ba82bf040a 0x20d42e6865103e6 0x3e445288b1114e) (w 0xb4c1d880211026 0xc602e85068037 0xe400a801b1111 0x3aca00dc017003a))) (q (q (w 0x65431280418902 0x114420883301a2 0xb4c1d880210a3a 0x15d42e686510b7e) (w 0x7401c81f302a2 0x17946424051802e 0x135c2a4847710ca 0x3e40288167111e)) (q (w 0x225c44e88911022 0xb4c1d880210072 0x16fc1e882bf03ea 0x742e6865103e6) (w 0x3a147794051802e 0x29ac2598d2519da 0x130409f84d716ce 0x1c2c371874d16ae))))))) (q (q (q (q (q (q (w 0xafc0fa80f9043e 0x19440f985bf07a2 0x10425e40618b9a 0x11439e815d0083) (w 0x206c413825b1032 0xec4010805100c2 0x19442df801b0062 0x8940a885750b9a)) (q (w 0x5c01c801d03e6 0x1574605405185a6 0x5c44e88910fe6 0x5401c81e1003a) (w 0x201c07c80b680c3 0xe5442f4063904e 0x96412a87cb05ea 0x1fac2ae8c4480e3))) (q (q (w 0x18c12980711036 0x1440f08061052e 0xe400a822508ae 0x5c00e83b10042) (w 0x69a00dc01b05a6 0x8941998513086e 0xafc2df80931a8e 0xb4c00a81f30cfe)) (q (w 0x173401883b10d4e 0x2441fb80f30ca2 0x6c01c8017003a 0x7401c82d3010a) (w 0x397400e401b802e 0x2ee200bc01b002e 0x6e00b81f301aa 0x27e200ec0171771)))) (q (q (q (w 0x152c0b1807b1a1a 0x4240a788390046 0x29c6ac866b0482 0x207c5048651047a) (w 0x11dc128824300da 0x2e2c02b803701ae 0x6c0f98bc502a2 0x2582011c01d014e)) (q (w 0xdbc6e187e301d2 0x19fc02f82610c0e 0x207c0968323178a 0x1b416c80891412) (w 0x7cc5c580d70486 0x82c05381090046 0x8e00d8015003a 0x8c04882430039))) (q (q (w 0x19b401581c08047 0x22421d812d0646 0x90c1088f1505b2 0x74060801503e6) (w 0x294011801b004e 0x12200dc01d014e 0x130a00ec511093a 0x5ac1e880e302a6)) (q (w 0x9b415a87d30292 0x11dc5ed87f10332 0x93c36e402390f2 0x8c4f78093110e) (w 0x49406b887b1382 0x6ec10288850a22 0x21c400e8011101e 0x5c00a801b10e6))))) (q (q (q (q (w 0x14b433f402383e6 0x11844308ac50796 0x2440dd86a70046 0x144400e8011101e) (w 0x21c400a88730036 0x62400d401d802e 0x74108843b014e 0x7405381f314a6)) (q (w 0x540088c3f0037 0x1cac4d88c648023 0x2204305801a803b 0x3a5400d4017802e) (w 0x6c00a8c408047 0xc347018800804f 0x225c47e86dd1b12 0x92c4f780270c16))) (q (q (w 0x5c00886590036 0x1e2015c01b1c02 0x743d940318232 0x1ca42248219089e) (w 0x66c0cc87c30fc6 0x11dc2a585451002 0x6c01880d700a6 0x9c011824b0022)) (q (w 0x235442388e9002e 0x380400d860b0056 0x7600d8a330036 0x1e6c22280e316d9) (w 0x116c222402b810e 0x285c00d4031821a 0xc6402686d2806f 0x1964230801b13de)))) (q (q (q (w 0x5c0118037004e 0x3bc3804039803a 0xf4430588d50fc6 0x35c28b83c916be) (w 0xf2c26b83fb0612 0x9c01c867f034a 0x6c01184610d4e 0x5c32c801d0022)) (q (w 0x27ba008c01b1c02 0x8b4351401d8caa 0xf1c2fc82251692 0x7cc15f8a39004f) (w 0x30a400e83fb0952 0x189200ec5cd093a 0x1574400815d0082 0x28cc45588fd188a))) (q (q (w 0x7542ba80370c16 0x7cc15f81510b7e 0x173432a820b008a 0x5c011801b003a) (w 0x235201cc0150022 0xe401b860b029a 0x5c0088015003a 0x6c61f80230036)) (q (w 0x11841128010802b 0x2cc200ac023002a 0x20a43c0401b8232 0x6e328801b03e6) (w 0x28e461484a9004d 0xfec0f985cd057e 0x1954011849d13de 0x366a00ec011002e)))))) (q (q (q (q (q (w 0xafc6a381d5126a 0x82c0f9867f008a 0x5401180171556 0xcfc008c01d0022) (w 0x5e1508010802b 0x4200ec37f0021 0xe1c00840238712 0xde0b88010804f)) (q (w 0x4201cc16f0021 0x5a4008404182da 0x1361aa80108093 0x42028c3530021) (w 0xd64008405782be 0x1860b2801080bf 0x42031c15b0021 0xd7c008407186c2))) (q (q (w 0x1ee33d801080eb 0x42041c3650021 0x19f4008408586b6 0x23e1a88010810f) (w 0x42045c08b0021 0xe040084093812e 0x25e1518010812b 0x4204fc34b0021)) (q (w 0xd3c00840a18716 0x2a60838010814b 0x42056ca150021 0x297400840af8ede) (w 0x2e64ea8010816f 0x4205dc11f0021 0x55c00840bd9962 0x31e68880108183)))) (q (q (q (w 0x42064ccdf0021 0x276400840d19866 0x35e14e801081ab 0x4206cc17d0021) (w 0x378c00840db825e 0x3a667e801081c3 0x42075c1810021 0x36ac00840ef981e)) (q (w 0x3ee0c3801081e7 0x4207fc1ad0021 0x2bd40084101985e 0x4260dc8010820f) (w 0x42086c4050021 0x2a440084115839e 0x1de03b8010822f 0x4208dc4530021))) (q (q (w 0xba4008411f9c82 0x4ae5fc80108253 0x42096c3a10021 0xbc4008412f861e) (w 0xe00a80028263 0x4200ac27d0021 0xd40084135840e 0x5161068010806b)) (q (w 0x420a3c2350021 0xe4400840098012 0x5360ec80108293 0x42055c0ab0021) (w 0x25a4008414f9546 0xc8401f81288023 0x54632a80b8807f 0x4a2077c2d901dd))))) (q (q (q (q (w 0x22c07a84c9062e 0x1794317403f807e 0xadc20585210006 0x1eac4e280f101ee) (w 0x1d8c08287250ea6 0xe23b876b0ec2 0x7da04fc09f01b5 0xeb2078c0210526)) (q (w 0x10c43f8888706fa 0x2a4c41340f790e6 0x4164128a9f1026 0x2df2094cc7d1025) (w 0x21c2b382d70902 0x55612b862282a7 0x307a0abc7750f79 0x34e413486070002))) (q (q (w 0x7cc03480211772 0x77462f415b8146 0x44415580cf04c2 0x7cc03480210292) (w 0x1524008826082bb 0x1594211874b13f2 0x33c60f826911c6 0x8dc5dc8d390556)) (q (w 0x7cc034802102ba 0x7c3f1415b82b6 0x4d45038607195a 0x132407e8a5300da) (w 0x1d400e81bd1772 0x1a4010808b010e 0x5760ad805503e6 0x11dc20f81bd0fc5)))) (q (q (q (w 0x34e4067860704c2 0x840a4815d1772 0x56c02a81f300d2 0x2944308804682bb) (w 0x34e413082ff0c66 0x46c0a98bb9183e 0x21c03a863906ce 0x46e02a81f300d2)) (q (w 0x307c428874311b1 0x214445141539772 0x214446d415f90e6 0x54c0af837d110e) (w 0xb9a082c9f9020a 0x1d44fc83670286 0x27e2008c07b0022 0x18cc4c08dc900fe))) (q (q (w 0xbfc23b801104c2 0xaac0678c1f0c0e 0x46c5dc8d391412 0x7cc034802102ba) (w 0x176a008c15b00aa 0x11142e183fd02ee 0x1fe02e83df1262 0x460f98011028a)) (q (w 0x25600e8095078d 0x1c744cd8e0b1411 0x1943a182ff0042 0x75c6c381f5006a) (w 0x2ee46c38095183e 0x1a940f9836703ae 0x460088083010a 0x28fc0f48d3d1a2d)))))))) (q (q (q (q (q (w 0xa9c02e83df1262 0x28c7524065828a 0x44400081dd0c0e 0x1b40bc8b168147) (w 0x1540de8a530c0e 0x5c26480fd0146 0x2824155826100ca 0xa4403480211772)) (q (w 0x7cc0a4808b0022 0x33c1178bb88147 0x19400b809e8237 0x33204fc08b0022) (w 0xbfc31985650476 0xaac60f826104d2 0x8411b8bb91a72 0x2f72066c1f300d2))) (q (q (w 0x8ec5c887890ee6 0x18cc42388e904aa 0x307c130860705fe 0x2ee469c8a090556) (w 0x3f404f80cd00aa 0x8400b84c9041e 0x22c148806900ca 0x1960f980a30022)) (q (w 0x540958077001d 0x317c067407783ae 0x27e26f82ab04c2 0x1d3c38682df1771) (w 0xc412383d101e2 0x22404f8111037a 0x440438291004a 0x1a946c381f50266)))) (q (q (q (w 0x1a4010803500ee 0x1940a481d703e6 0x27c0de81108063 0x5c00780d50676) (w 0xd403480210062 0x21c0a481d703e6 0xc6008806500ee 0x25fa051c1c90dc1)) (q (w 0x221c43c87b7051a 0x2fc60f40cd90e6 0x3c60368a091772 0xd40388e9b06ce) (w 0x96054802481fb 0x2294471826910f5 0x6c414682f28223 0x1c740828157183e))) (q (q (w 0x1c1c4cd86e30f06 0x44407c82df0e16 0x1a40108a09013e 0x3343f8410583e6) (w 0x44402a81050862 0x192c00780ef013e 0x7d41708025002e 0x1ec04381d71b0e)) (q (w 0x1a401080fd0d4a 0x4414881db006a 0x460f9803100ca 0x1ec0968015090d) (w 0xef424282b0804b 0x12f420a806b01ba 0x22c00c8e2508ae 0x1d401480870126))))) (q (q (q (w 0xa43118205028a 0x5ec03a82c7016e 0x132406c83b3064a 0x22c00881491d72) (w 0x5042e1403183e6 0x1741ef8931040a 0x53c10e811e80ab 0x31ba032c12507f2)) (q (w 0x22c43fa88a50ec2 0x1ae5e880bf1212 0x1ac4098a75008d 0x16e4529806d026a) (w 0xd9c3538e850b92 0x22947328e7e808f 0x39c41d5406b9162 0x13240558046813f))) (w 0x13a404581f303fe 0x7cc0ff84c90156 0x11e01083670116 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033966698),(1,58654720880156846409305265561183469599),(4,117659288199214),(6,1581239),(7,98967590600851),(8,9150666024536669110318),(9,14429659278),(10,137451101569178),(11,12148170899),(12,16174424110),(13,1121514516997464211),(14,12953559221),(15,36573253062142911647522830),(16,14362787926),(17,16980091061),(18,9334872254846915117210),(19,12685058205),(20,16846266539),(21,12618509782560329629783),(23,7969961814377792397450),(24,74960522079068611748773934),(26,136350851334190),(27,14698111115),(28,14698111123),(29,16711868558),(30,14228750536),(31,1121496924005982254),(32,14698143899),(33,139104395567159),(34,1794187),(35,23021438718711692812334352016605724597828935901230),(36,10671579275),(37,36573917189986456011472951),(38,12013887643),(39,9335174030110567612463),(40,16845873307),(41,32040113302519172186169378),(42,15167709230),(43,10537361547),(44,12282224686),(45,37783396452457892343898146),(46,11208286254),(47,16845725851),(48,10671579283),(49,10537361555),(50,1126024166355165331),(51,93468018196519),(52,136355549823191),(53,623989486729982430155572248636),(55,94569476735023),(56,137451571331226),(58,137451571396762),(59,9224241331649826209838),(60,1117025213773176982),(61,2072827),(62,539807449250148082442568892563),(63,1117024664150925358),(65,137450900242586),(66,103366039781530),(67,2056411),(68,9597706286),(69,11611234350),(71,16845873323),(72,10671480878),(73,11476754478),(74,106115557032103),(75,12282388627),(76,119311441690777),(77,93547158688905786350829006434148986099348587759861794),(78,127243907022870158676254742),(79,26296534923594534450675743),(80,12684992669),(81,5821665640401868200489561599959062),(82,12684976283),(83,12282290222),(84,1138734),(86,1130509065425412160),(87,1112489723945967759),(88,5571313074861752180750),(92,2072822),(93,137453114646575),(94,120409141100703),(95,36573216069578322816000014),(96,137451571331118),(99,6936795525814429106327),(100,6936795525814429106322),(101,121510666305734),(103,16107913306),(104,1107986124788383891),(105,9335178537559492665549),(106,12953518253),(107,824258249020907674),(108,106115557031982),(109,9335169525958634274988),(111,136902486597678),(112,139100369076378),(114,11806208971389616201745),(116,1139544862250991788),(117,120407933018158),(120,594269254011650524346569121852),(121,118209849516179),(122,94019452526638),(123,96723363741598965079392304),(125,86322065752110),(127,1125997773713391663),(128,2072759),(129,15101231313),(131,2015451),(132,103915124400174),(133,103915459821614),(134,1080950232634671216),(137,124259512541367),(138,1135044561225973806),(139,137451571175571),(141,72543592776996853481988110),(144,963870386419859607),(146,1769687),(147,623976790389173089761548050492),(148,9298023791149957226526),(149,1125999973810520210),(150,139100436144298),(151,8892339555955796303918),(152,9076847523595134746774),(158,135805323788334),(162,94018043166766),(163,14429708334),(164,2072769),(165,1017931725500629039),(166,100617327558790),(168,16980582583),(170,1135039611208827069),(172,132505782640848),(177,98967590600750),(181,87421510402094),(189,12953493683),(194,9298280541963148509231),(206,136904365645870),(208,3394610782210705563670),(217,124259243450414),(228,8539508527291192037298493272285206),(232,127243907022870158676254751),(235,11409891374),(237,11409612846),(241,95117554827398),(242,99515601338502),(248,76473782548150619974631605),(249,227),(254,9076816015990600302639),(255,132506319134766),(258,135255097925678),(261,1499271),(264,124258102992942),(277,93469159776302),(290,1085476365001809935),(295,1116998272919207993),(299,138554371571901),(304,16913399932),(307,131953476337832),(308,8264686342705036927031),(320,3209985700643714883598),(335,5030592236878368783466428287647774),(339,100067639189650),(341,1080963976730959895),(349,11409694766),(352,8265123215508995563547),(363,1139534415481421978),(371,2398346976348290105366),(386,119861197062290),(388,132506252427479),(392,16711868569),(394,139103322218704),(397,87421510402187),(402,106115490029721),(403,136902151209141),(408,1121498023584948377),(409,616568497062287809880083726488),(410,119861331804371),(422,37783211917457661534396445),(455,8892303521663098486890),(463,16711950551),(472,16712081623),(485,139103322177744),(486,12765709898994048802842),(536,123707273224246),(549,9298280537012527620276),(575,9076811512392449179795),(579,98968060395688),(606,16174973137),(612,98967590625448),(628,623996741465752980966154403894),(638,123709890977992),(648,14564114486),(659,131956563697817),(690,9150666047630171045977),(693,106115087360146),(706,1135030266232520860),(750,132506319249577),(765,132505111470253),(782,36573585103551081826402318),(796,1126023616599343309),(800,16175136993),(804,138555110105305),(805,138555110105268),(875,119860056383630),(893,1585335794821455960),(914,3547457),(915,1107989424464371878),(929,1441218405574606903),(936,1080944184179867760),(942,103916131229846),(950,80273610948714),(957,124528251687765581784162329),(981,3383667),(1044,1121520566459113619),(1069,1117016967033315536),(1071,136905372663992),(1072,132506252296334),(1076,3357703786013183385614),(1083,87421510402183),(1108,9150593986729276547159),(1156,3383583),(1173,1589820698321461262),(1178,136905372745871),(1188,968374535870169230),(1190,16175079625),(1196,3357699275268341096477),(1209,3514721),(1212,19647110851797799667941390),(1216,37783211917454912755327005),(1218,72845455040332552609693752),(1240,3383639),(1248,9150593984536427307062),(1253,7932816104309470052406),(1261,138555177181355),(1263,33853797130285256305639458),(1264,7932924192900087103622),(1272,3416411),(1275,1558296054712688666),(1276,16107405340),(1284,16107421726),(1300,132505648308360),(1305,15033172015),(1307,1135030266030686301),(1311,13959807111),(1316,119860056146058),(1321,11141234734),(1322,37783211917445566571151389),(1328,4464634533428104454169),(1338,1135043456143368222),(1340,1116998267818156087),(1344,26296165943667166770544654),(1346,93468891430958),(1358,42041906513829067936818363807138512918),(1378,132506252443864),(1383,1116998273120706712),(1391,11409866798),(1408,14429675667),(1410,43524687209912664546598937),(1414,1441187618577784849),(1416,9297978754048064987190),(1419,2066283061724846407694),(1423,136905574121656),(1432,14430126230),(1451,1288077325875011610),(1454,1085497817425354950),(1456,12765709898994048819229),(1463,1116992771535577142),(1465,1441220608355999797),(1466,9298244510967039312044),(1477,15168364710),(1494,2048249),(1500,16107618358),(1512,1288077325875011598),(1522,1121523862846480534),(1536,8265006121920630620221),(1548,13960265743),(1551,16107700288),(1562,135255097991303),(1567,10603585566),(1573,16174891209),(1580,15571108055),(1584,12214255663),(1603,609134810942670958924904456214),(1604,98416425255046),(1622,963853891262038105),(1635,13959946375),(1642,100615985512583),(1654,138554640236716),(1665,4464634536726975143992),(1668,7932924197847889428614),(1692,16644964472),(1698,916150590515489564037988368414),(1703,1008889886528970839),(1704,9150449851754554531870),(1711,12349530158),(1722,1008923974476578905),(1728,1108009767174193295),(1741,824246153319178382),(1747,1085482419765870744),(1752,9150693078024834195622),(1783,80273610948655),(1795,132505111339181),(1796,16175136913),(1838,16712081633),(1840,36573585126071831024336951),(1844,79167991570447),(1849,26296534905579585715617823),(1858,138554640236733),(1859,1135026959979126877),(1866,1966127),(1869,11409670190),(1886,10200932376),(1904,4543799551110257259754182165364767),(1928,93469629595694),(1936,116010692018355)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521488 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x11c230863902a9 0x1540a2803100ca 0x1b5a032c01103e6 0x2ae1ed8b8b01ea) (w 0x49c17f82c105cd 0x1ae07c8a3700d6 0x11e0f980ab008d 0x188c2db8b5d04ad)) (q (w 0x2de35384610c82 0xc403a8065008e 0x13240708055028a 0x22c00881f303fe) (w 0x294c2dd86d68063 0x11c07a8d80808f 0xa40458ced0c46 0xc43528029810e))) (q (q (w 0x22c0ff84c901c2 0x51400b801103e6 0x440ff84c900aa 0x20a018c1f30116) (w 0x321a012c07b004a 0x1e404c80e3049e 0x144404a846108ae 0x4945c5815909ae)) (q (w 0x7cc0eb803507b6 0x8403584e880cb 0x2b42a981a080d7 0x21c45887f51146) (w 0x27c036806680eb 0x3e403a82ff017e 0x1fc45b7834c80cf 0x19c439888710f2)))) (q (q (q (w 0x29543f54067810e 0x354440c882714ea 0x19c01a40959026 0x1940108109012a) (w 0x1a94043836701b2 0x75c0128083010a 0xf2032c0310022 0x12d451484bd0bf6)) (q (w 0x6f40d7813b0b0a 0x121c32583390272 0xecc04380c3016a 0x1dc2b580d902f6) (w 0xc400881d7004a 0x150421c8e06807b 0x5474d8f21090e 0x560eb808700e2))) (q (q (w 0x1c4353813d1d09 0x1e2038c1d7004a 0x56405484611912 0x19400a81f30366) (w 0x187203bc0110062 0x21cc45280ad01f2 0x20e17f828080f3 0x21ec37d85490005)) (q (w 0x221c43c80039382 0x1e4041882d1102 0x93c14040798042 0x7d403c81b10862) (w 0x8474d8adf00da 0xc0104079806a 0x2a40f24003905a 0xdec4ef809a8107))))) (q (q (q (q (w 0xebc58686631036 0x1e3c0d88b730e86 0x1e243d587cd0e4a 0x29d43d88d4514c2) (w 0x204c6a88819104e 0x1e4404881d101e 0xd401082910c1e 0x3e403a40798576)) (q (w 0x1b474d407590e6 0x2c4407c82ff162e 0x25204cc06700ea 0x204c41387eb06fa) (w 0xd403c80990137 0x1c403b80210522 0x94032803d002a 0x46018801103ae))) (q (q (w 0x307c0e882690ac9 0x845dc8b570dc2 0x3e40518b56802b 0x40c1e584d70a22) (w 0x8400a80e90c8e 0x5650481f300d2 0xe4052808b027e 0x440f9807f028a)) (q (w 0x27c41e640258292 0x1b7c13080cf0063 0x28245dc803d96ae 0xe4012806593f2) (w 0x34e403f814500c6 0x4fc0f980690042 0x36c03240258022 0x51401c8063004a)))) (q (q (q (w 0x4fc034802100fe 0x7cc00880a50116 0xe402a8144804b 0x7c2038c1f30022) (w 0x118420a83151896 0x24c0a481c701a6 0x132400c805f014a 0x18c038808b03fe)) (q (w 0x940f98055028a 0x16dc5ba40778022 0x369c08a86230386 0x22a203cc6a7064a) (w 0x1b840e489f113ee 0x1fe5ab80f90dbe 0x221c43c800310e5 0x8451b807f1102))) (q (q (w 0x32c2db86248007 0x70409d82d080ff 0x1a9c03f8ac50c92 0x4a414f407f88c2) (w 0x1e403f8a370006 0x8403180b300ee 0x15405584c9028a 0x22c09f801903fe)) (q (w 0x44026805f014a 0x66038802503e6 0x76c3b686070ea1 0x4401c8037004b) (w 0x3c474d40378032 0x1a401080350292 0x92026c36703e6 0x192012c06300ae)))))) (q (q (q (q (q (w 0x7cc0348021009a 0x4b400a80da809b 0x9402680350292 0x4409f8019006e) (w 0x1a4010802500ca 0x7cc00c8011027e 0x8c0b14015806e 0x75c096807b0182)) (q (w 0x25405b806a8047 0x75c060836701b2 0x5401a802301d6 0x2a1458081db01f6) (w 0x1fc2012c0110032 0x1b7c44388790062 0x2612018c18b0502 0x1fac097855308c2))) (q (q (w 0xc440c882714ea 0x3da01bc3b305ea 0x24241d382ff0e3a 0xc4001806700ea) (w 0x26c01080350316 0x840128051006e 0x3ec0fa806d1602 0x4fc56f8e9b150a)) (q (w 0xd401180eb03b6 0xe0088019002a 0x357a008c6070ed9 0x7cc05386591b62) (w 0xa408b40158006 0x4c4019872703ca 0x17742e082110992 0x29c045809303e6)))) (q (q (q (w 0xc32c80150172 0xe00180a715be 0xcd406281370241 0x194458f8675059e) (w 0x1f41994015802e 0x5419882c70242 0x23c1938017008e 0x2ac045819d0992)) (q (w 0xc32886a7010e 0x46c504401583e6 0x1b407a85c707a2 0x21c0558021002a) (w 0xc0f986510d4e 0x50c01e4015828a 0x2ee406789f91412 0x8e03d8bac8033))) (q (q (w 0x7cc00186510409 0x17c5d64015802a 0x2eb200ac003002a 0xa60018025810e) (w 0xc618285270239 0x99c085808903c5 0x20c00a81d70192 0x31c7908b30806b)) (q (w 0x37c00780a1010a 0xaac540403787b6 0x3a6c0fa806d1772 0x2141488a0915be) (w 0xdc01081d70212 0xde01a80150006 0x164c067892b13f1 0x239c6008ee0807b))))) (q (q (q (q (w 0x1b406a8a09007a 0xc444148a3709ae 0x8c1cf81250076 0x82023c1f30006) (w 0x3c02380198032 0xc011801503ae 0x3e01a8029006e 0x1b4504803d1dc1)) (q (w 0xe7c01d8311146e 0x135c00c80030046 0x7416282cd0ce6 0x5c0428367004e) (w 0x8c3288035001e 0x3e01480150006 0x18c02b80110219 0x2c040184011801e))) (q (q (w 0x5c0328020802f 0x8c0f980250022 0x3e007813f0006 0x17478881f31869) (w 0xc00a800f0ca2 0x276c49a8e9a801f 0xc007802303e6 0x294c01f8ade801f)) (q (w 0xe001800f014e 0x2440b5810b018d 0x22c11581e2801f 0x3c00180610092) (w 0x51c00481ed0116 0x16400140098006 0x39cc01040038012 0x22ac02783db14f2)))) (q (q (q (w 0x9ac1328e95048a 0x5240f980030c16 0x3e74a80028013 0x4c5c5802d0295) (w 0x39c07c87e30042 0x182c4558a7912f2 0x24007804f0292 0xc61f81f30006)) (q (w 0x7f2004c00318c2 0x195c5c58c590446 0x22ac53c89788023 0x29e473940138c16) (w 0x182c13582651156 0x4401080f90026 0x3c00181f3030a 0x182c00040138012))) (q (q (w 0x3af400f88fa8003 0x2b1460c84d70c16 0x6f431284fd0b6e 0x1a9c0008461129a) (w 0x840048185010e 0x4c00181f30022 0x2d844004015801e 0x182c4f888fd11aa)) (q (w 0x1efa00bcbd10dbe 0x6fc3d7840712b2 0x5c036807310c2 0x4c00a8001036e) (w 0x3c0f980110042 0xc61f80090006 0x21a2004c00318c2 0xc8c3f18e5d1aea))))))) (q (q (q (q (q (w 0x2f92009c3b11192 0x217c22584d70162 0x232423b85cd0026 0x382473440138762) (w 0x173408388d50026 0xc3058655001e 0x3fa009c00902a2 0xc0438045029a)) (q (w 0x1bec1848a32802b 0x135c330879712e6 0x49431988d50b92 0x23ec47e811318b2) (w 0x2432d80b903e6 0x3c001860b0026 0x5401c876c802f 0x6d45824019808a))) (q (q (w 0x20040d887e3195a 0x11dc02d89811466 0x23f4319801911aa 0x211c45588c90202) (w 0x182c00b820b11f6 0x2400680030026 0x1ba004c003187e 0x3fc09582a703da)) (q (w 0x4e0438a48801b 0x46418d801b1a11 0x13c0c240178416 0x1d7404240198006) (w 0x7601980128037 0xf7c22b8415088d 0x7cc0a5401f947e 0x10c03740238006)))) (q (q (q (w 0x18cc05e804511fa 0x14c681836711aa 0x23ec26f804b1cc2 0x211c455801914f2) (w 0x840f98a331102 0x182c00780090046 0x1bc06b40238006 0x4ec567833d0396)) (q (w 0xbc06880f30406 0x252418d80811396 0xc00b865b0232 0xe3c6a7402585a6) (w 0x23f4029805b09ae 0x232446a81011d0e 0x945198015108e 0x182c00780090046))) (q (q (w 0x4c00640238006 0x23443b820b0066 0x240118005000e 0x1243b640138006) (w 0x7a011c00900c2 0x1240208023011a 0x24001860b0026 0x40014013801e)) (q (w 0x4400140018026 0xc6c6f7401183e6 0x2400180110246 0x23ec26b8a9c8027) (w 0x3b417e83cb062a 0x2204230801908ee 0x3a5445587e311aa 0x1ec05d82d70c16))))) (q (q (q (w 0x4c0f980010006 0x272009c0110042 0x39447d8721195a 0x1f0c440818501da) (w 0x182c74a88ab0fc6 0xc00880210026 0x2400081a903e6 0x11fc22a885a8023)) (q (w 0x196c00b831b13c2 0x2400081f30232 0x397474a4013802a 0x6a00ac0010006) (w 0x80c567833d00de 0x43c05780d105de 0x2e00580971b36 0x32b43bd89b10055))) (q (q (w 0x232447d876d08c2 0x182c74a88ab0fc6 0x4400980150016 0x2e00080090006) (w 0x34046801d10ed 0x1c00280090006 0x240058cd50016 0x160008009034a)) (q (w 0x1400081ab0011 0x37bc2308cc6800b 0x1240008003001e 0x4800500c2) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h80 h88 h95 h97 h103 h111 h115 h117 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u51 := (R u115 Z2594 115)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521488 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3956 u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,Z951,(R u98 Z1840 98),(R Z2801 u117 117)⟩,⟨⟨(R u103 Z335 103),(R Z4045 u117 117),(R u103 Z335 103),(R u103 Z335 103)⟩,Z1191,Z2097,Z3177⟩,⟨⟨Z542,Z4164,Z542,Z542⟩,Z1403,Z2259,Z3553⟩,⟨(R u80 Z709 80),Z1528,Z2375,Z3833⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3976 u117 117),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z998 82),(R u34 Z1922 34),(R (R (R Z2907 u88 88) u119 119) u128 128)⟩,⟨⟨Z406,Z4068,Z406,Z406⟩,Z1267,(R u98 Z2145 98),(R Z3227 u128 128)⟩,⟨Z561,Z1429,(R (R Z2297 u47 47) u61 61),Z3616⟩,⟨(R u80 Z808 80),Z1550,Z2488,Z3874⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3998,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1076,(R (R u103 Z2007 103) u119 119),Z2991⟩,⟨⟨(R u65 Z450 65),Z4114,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1322 82),(R (R Z2195 u47 47) u59 59),Z3341⟩,⟨Z621,Z1464,(R Z2328 u111 111),Z3691⟩,⟨(R u80 Z824 80),(R u34 (R Z1729 u2 2) 34),(R (R u115 Z2642 115) u119 119),Z3909⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4024,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1135,(R u103 Z2045 103),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z511 u66 66),(R Z4136 u117 117),(R Z511 u66 66),(R Z511 u66 66)⟩,Z1369,Z2230,Z3463⟩,⟨Z653,(R Z1497 u95 95),Z2355,Z3758⟩,⟨(R u82 Z901 82),(R u115 Z1792 115),(R u55 Z2704 55),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3961,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u115 Z962 115),Z1860,(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨(R u103 Z342 103),Z4050,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1199,(R (R Z2114 u97 97) u121 121),(R (R Z3200 u61 61) u64 64)⟩,⟨Z546,Z1411,Z2266,Z3575⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1533,Z2380,Z3841⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3981,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1012 82),(R u98 Z1936 98),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨(R u1 Z415 1),Z4072,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1286 u121 121),(R u98 Z2154 98),Z3317⟩,⟨Z565,Z1436,Z2307,Z3632⟩,⟨(R u80 Z812 80),(R (R Z1628 u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3879⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4008 u117 117),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1083 18),Z2011,(R Z3012 u121 121)⟩,⟨⟨(R Z483 u2 2),(R Z4119 u117 117),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1329 82),Z2211,Z3417⟩,⟨Z630,(R (R Z1473 u31 31) u61 61),Z2332,Z3718⟩,⟨(R u80 Z828 80),(R u98 Z1739 98),Z2647,Z3917⟩⟩,⟨⟨⟨Z276,(R Z4029 u117 117),Z276,Z276⟩,(R u55 Z1145 55),Z2052,Z3111⟩,⟨⟨Z519,(R Z4143 u117 117),Z519,Z519⟩,Z1381,Z2235,Z3489⟩,⟨Z658,Z1501,Z2359,Z3763⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),(R u55 Z2716 55),Z3939⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3965,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z971 18),(R u103 Z1882 103),(R u55 Z2860 55)⟩,⟨⟨(R u103 Z346 103),Z4056,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1235,(R u34 Z2119 34),Z3212⟩,⟨Z551,Z1420,Z2270,Z3589⟩,⟨(R u80 Z752 80),Z1538,(R (R Z2456 u47 47) u64 64),Z3859⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3985,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1038,(R u98 Z1943 98),Z2965⟩,⟨⟨(R u1 Z426 1),Z4078,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1296 18),(R u98 Z2161 98),Z3323⟩,⟨(R Z588 u16 16),Z1440,Z2319,Z3639⟩,⟨(R u80 Z816 80),(R u80 Z1644 80),(R u98 (R u82 Z2586 82) 98),Z3897⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4014,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1095 18),Z2031,(R u127 (R u115 Z3049 115) 127)⟩,⟨⟨Z491,Z4124,Z491,Z491⟩,Z1337,(R Z2219 u111 111),Z3439⟩,⟨Z637,Z1482,Z2338,Z3730⟩,⟨(R u18 (R u1 Z838 1) 18),Z1746,(R u115 Z2680 115),Z3922⟩⟩,⟨⟨⟨Z305,Z4034,Z305,Z305⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2064,(R Z3119 u128 128)⟩,⟨⟨Z525,Z4149,Z525,Z525⟩,(R Z1392 u95 95),Z2250,Z3496⟩,⟨Z664,Z1507,Z2364,Z3773⟩,⟨(R u82 Z914 82),(R u34 Z1815 34),Z2761,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3971,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z982 18),(R u34 Z1910 34),(R u55 Z2866 55)⟩,⟨⟨Z372,Z4061,Z372,Z372⟩,(R u57 Z1251 57),(R u34 Z2132 34),Z3223⟩,⟨Z557,Z1425,Z2274,Z3596⟩,⟨(R u80 Z804 80),Z1542,(R u80 Z2474 80),Z3864⟩⟩,⟨⟨⟨Z158,Z3991,Z158,Z158⟩,Z1063,(R u103 Z1988 103),(R u57 Z2971 57)⟩,⟨⟨(R u65 Z443 65),(R Z4093 u117 117),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1305 18),Z2174,Z3331⟩,⟨(R u80 Z608 80),Z1444,(R Z2324 u111 111),Z3651⟩,⟨(R u80 Z820 80),(R u34 (R u1 Z1668 1) 34),(R u115 Z2629 115),Z3902⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4018,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1121 82),(R u103 Z2041 103),(R u127 (R u115 Z3062 115) 127)⟩,⟨⟨Z498,Z4131,Z498,Z498⟩,(R (R Z1363 u31 31) u59 59),Z2224,Z3456⟩,⟨Z648,Z1493,Z2343,Z3739⟩,⟨(R u82 (R u65 Z864 65) 82),(R u115 Z1780 115),Z2691,Z3926⟩⟩,⟨⟨⟨(R Z323 u39 39),Z4040,(R Z323 u39 39),(R Z323 u39 39)⟩,(R (R Z1181 u95 95) u119 119),(R u57 Z2080 57),(R u127 Z3153 127)⟩,⟨⟨Z531,(R Z4158 u117 117),Z531,Z531⟩,Z1398,Z2255,Z3524⟩,⟨Z690,Z1513,Z2369,Z3799⟩,⟨Z934,(R u98 Z1829 98),Z2794,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3957,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u115 Z952 115),(R u98 Z1841 98),(R Z2802 u117 117)⟩,⟨⟨(R u103 Z336 103),Z4046,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1192,Z2103,Z3196⟩,⟨⟨Z543,Z4167,Z543,Z543⟩,Z1404,Z2261,Z3559⟩,⟨(R u80 Z713 80),Z1529,Z2377,Z3835⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3977,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1000 82),(R u34 Z1924 34),(R (R (R Z2909 u88 88) u119 119) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4069,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1273,(R u98 Z2148 98),(R Z3229 u128 128)⟩,⟨Z562,Z1430,(R (R Z2299 u47 47) u61 61),Z3618⟩,⟨(R u80 Z809 80),Z1552,(R Z2511 u51 51),Z3875⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3999,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1077 18),(R (R (R u103 Z2008 103) u111 111) u119 119),Z3003⟩,⟨⟨(R u65 Z452 65),Z4115,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1323 82),(R (R Z2196 u47 47) u59 59),Z3352⟩,⟨Z622,(R (R Z1469 u31 31) u61 61),Z2329,Z3697⟩,⟨(R u80 Z825 80),(R u98 Z1735 98),(R (R u115 Z2643 115) u119 119),(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4025,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u55 Z1136 55),(R u103 Z2046 103),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z512,Z4137,Z512,Z512⟩,Z1370,Z2231,Z3465⟩,⟨Z654,Z1498,Z2356,Z3759⟩,⟨(R u82 Z902 82),Z1799,Z2706,(R Z3935 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3962,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u115 Z963 115),Z1872,(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z343,Z4051,Z343,Z343⟩,Z1200,(R (R Z2115 u97 97) u121 121),(R (R Z3201 u61 61) u64 64)⟩,⟨Z547,Z1412,Z2267,Z3578⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1534,Z2381,Z3849⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3982,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1023,(R u98 Z1937 98),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),(R Z4074 u117 117),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1287 u121 121),(R u98 Z2157 98),Z3318⟩,⟨Z575,Z1437,Z2308,Z3633⟩,⟨(R u80 Z813 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3881⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4009,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1087 18),Z2026,(R Z3013 u121 121)⟩,⟨⟨(R Z484 u2 2),Z4120,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1331 82),Z2212,Z3432⟩,⟨Z632,Z1478,Z2333,Z3719⟩,⟨(R u80 Z829 80),(R u98 Z1740 98),(R Z2670 u51 51),Z3918⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4030,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u55 Z1148 55),Z2054,Z3112⟩,⟨⟨Z521,(R Z4144 u117 117),Z521,Z521⟩,(R Z1388 u95 95),Z2240,Z3491⟩,⟨Z659,Z1502,Z2361,Z3764⟩,⟨(R u82 Z909 82),(R u34 Z1810 34),Z2719,Z3940⟩⟩⟩,⟨⟨⟨⟨Z88,Z3966,Z88,Z88⟩,(R u18 Z972 18),(R u103 Z1893 103),(R u55 Z2862 55)⟩,⟨⟨Z347,Z4057,Z347,Z347⟩,Z1236,(R u34 Z2122 34),Z3220⟩,⟨Z554,Z1421,Z2271,Z3591⟩,⟨(R u80 Z755 80),Z1539,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3860⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3986,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1046,(R u98 Z1948 98),(R u57 Z2966 57)⟩,⟨⟨(R u65 Z437 65),Z4081,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1297 18),(R u98 Z2163 98),Z3325⟩,⟨(R Z590 u16 16),Z1441,Z2320,Z3641⟩,⟨(R u80 Z817 80),(R (R (R Z1654 u88 88) u95 95) u128 128),(R u98 (R u82 Z2587 82) 98),Z3899⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4015,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1107 82),(R Z2034 u39 39),(R u127 Z3050 127)⟩,⟨⟨Z492,Z4125,Z492,Z492⟩,Z1341,(R Z2221 u111 111),Z3445⟩,⟨Z643,Z1483,Z2339,Z3733⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1769 u39 39) u51 51),(R u115 Z2681 115),Z3923⟩⟩,⟨⟨⟨Z308,Z4035,Z308,Z308⟩,(R (R Z1178 u88 88) u119 119),(R u57 Z2067 57),(R Z3120 u128 128)⟩,⟨⟨Z528,Z4150,Z528,Z528⟩,(R Z1393 u95 95),Z2252,Z3498⟩,⟨Z666,Z1508,Z2365,Z3774⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1826 98),Z2762,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3972,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z983 18),(R u34 Z1916 34),(R u55 Z2869 55)⟩,⟨⟨(R u80 Z384 80),Z4063,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1256,(R u34 Z2134 34),(R Z3224 u128 128)⟩,⟨Z558,Z1426,Z2275,Z3613⟩,⟨(R u80 Z805 80),Z1545,(R u80 Z2476 80),Z3866⟩⟩,⟨⟨⟨Z159,Z3995,Z159,Z159⟩,(R Z1071 u117 117),(R u103 Z1991 103),(R u57 Z2972 57)⟩,⟨⟨(R u65 Z446 65),Z4095,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1306 18),(R (R Z2191 u47 47) u59 59),Z3333⟩,⟨(R u80 Z610 80),Z1445,(R Z2325 u111 111),Z3670⟩,⟨(R u80 Z821 80),(R u34 (R u1 Z1669 1) 34),(R u115 Z2630 115),Z3903⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4019,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1129,(R u103 Z2042 103),(R u127 Z3063 127)⟩,⟨⟨Z501,Z4132,Z501,Z501⟩,(R (R Z1364 u31 31) u59 59),Z2227,Z3458⟩,⟨Z650,(R Z1494 u95 95),Z2344,Z3741⟩,⟨(R u82 (R u65 Z866 65) 82),(R u115 (R u103 Z1789 103) 115),Z2699,Z3929⟩⟩,⟨⟨⟨Z329,Z4041,Z329,Z329⟩,Z1184,Z2086,(R u127 Z3154 127)⟩,⟨⟨Z532,(R Z4160 u117 117),Z532,Z532⟩,Z1399,Z2256,Z3525⟩,⟨(R Z694 u16 16),Z1515,Z2370,Z3818⟩,⟨(R Z940 u51 51),(R u98 Z1836 98),Z2795,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3959,(R u65 Z24 65),(R u65 Z24 65)⟩,Z960,Z1850,(R Z2804 u117 117)⟩,⟨⟨Z340,Z4048,Z340,Z340⟩,Z1196,(R (R Z2111 u97 97) u121 121),(R (R Z3198 u61 61) u64 64)⟩,⟨Z544,Z1406,Z2262,Z3572⟩,⟨Z722,Z1530,Z2378,Z3837⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3979,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1010 82),Z1929,(R (R (R Z2910 u88 88) u119 119) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4070,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1283 u121 121),(R u98 Z2151 98),(R u127 Z3253 127)⟩,⟨Z563,Z1432,(R (R Z2300 u47 47) u61 61),Z3619⟩,⟨(R u80 Z810 80),Z1606,(R (R (R Z2539 u97 97) u117 117) u121 121),Z3876⟩⟩,⟨⟨⟨Z194,Z4000,Z194,Z194⟩,(R u18 Z1081 18),(R (R (R u103 Z2009 103) u111 111) u119 119),Z3004⟩,⟨⟨Z455,Z4116,Z455,Z455⟩,(R u82 Z1325 82),Z2200,Z3385⟩,⟨Z626,(R (R Z1470 u31 31) u61 61),Z2330,Z3706⟩,⟨(R u80 Z826 80),(R u98 Z1736 98),(R (R u115 Z2645 115) u119 119),Z3914⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4026,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u55 Z1139 55),(R u103 Z2047 103),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z513,Z4139,Z513,Z513⟩,Z1375,Z2232,Z3467⟩,⟨Z656,(R Z1499 u95 95),Z2357,Z3760⟩,⟨(R u82 Z903 82),(R u34 Z1800 34),(R u55 Z2712 55),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3963,(R u65 Z29 65),(R u65 Z29 65)⟩,Z964,(R Z1875 u39 39),(R u55 (R (R Z2829 u39 39) u51 51) 55)⟩,⟨⟨(R u103 Z344 103),Z4054,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1202,(R (R Z2116 u97 97) u121 121),Z3208⟩,⟨Z548,Z1413,Z2268,Z3579⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1535,Z2435,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3983,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1025,(R u98 Z1938 98),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨(R u1 Z423 1),Z4075,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1288,(R u98 Z2158 98),Z3319⟩,⟨Z581,Z1438,Z2310,Z3635⟩,⟨(R u80 Z814 80),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3895⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4010,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1088 18),Z2028,(R Z3015 u121 121)⟩,⟨⟨Z486,Z4122,Z486,Z486⟩,(R u82 Z1332 82),(R Z2217 u111 111),Z3434⟩,⟨Z633,Z1480,Z2336,Z3722⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1742 98),(R u115 Z2678 115),Z3919⟩⟩,⟨⟨⟨Z300,Z4032,Z300,Z300⟩,(R Z1150 u31 31),Z2055,Z3117⟩,⟨⟨Z522,Z4145,Z522,Z522⟩,(R Z1389 u95 95),Z2242,Z3493⟩,⟨Z660,Z1503,Z2362,Z3765⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),Z2753,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3967,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z974 18),(R (R Z1903 u97 97) u117 117),(R u55 Z2863 55)⟩,⟨⟨Z353,Z4058,Z353,Z353⟩,Z1247,(R u34 Z2125 34),Z3221⟩,⟨Z555,Z1423,Z2272,Z3593⟩,⟨Z761,Z1540,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3987,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1051,(R u98 Z1950 98),(R u57 Z2968 57)⟩,⟨⟨(R u65 Z440 65),Z4083,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1302 18),Z2166,Z3327⟩,⟨(R u80 Z597 80),Z1442,Z2322,Z3642⟩,⟨(R u80 Z818 80),(R u34 (R u1 Z1663 1) 34),(R u115 Z2624 115),Z3900⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4016,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1109 82),(R u103 Z2039 103),(R u127 Z3051 127)⟩,⟨⟨Z495,(R Z4128 u117 117),Z495,Z495⟩,Z1344,(R Z2222 u111 111),Z3451⟩,⟨Z645,Z1490,Z2341,Z3735⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z1777 103),(R u115 Z2682 115),Z3924⟩⟩,⟨⟨⟨Z314,Z4036,Z314,Z314⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),(R u57 Z2070 57),(R Z3122 u128 128)⟩,⟨⟨Z529,Z4151,Z529,Z529⟩,Z1394,Z2253,Z3505⟩,⟨Z671,Z1509,Z2367,Z3793⟩,⟨Z917,(R u98 Z1827 98),Z2773,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3973,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z985 18),(R u34 Z1917 34),Z2897⟩,⟨⟨(R u80 Z397 80),Z4064,(R u80 Z397 80),(R u80 Z397 80)⟩,Z1262,(R u34 Z2135 34),(R Z3225 u128 128)⟩,⟨Z559,Z1427,Z2276,Z3614⟩,⟨(R u80 Z806 80),Z1546,(R u80 Z2479 80),Z3868⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3996,(R Z164 u2 2),(R Z164 u2 2)⟩,(R Z1072 u117 117),(R u103 Z1997 103),Z2977⟩,⟨⟨(R u65 Z447 65),Z4099,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1316 82),(R Z2192 u47 47),Z3337⟩,⟨Z615,Z1446,(R Z2326 u111 111),Z3671⟩,⟨(R u80 Z822 80),(R u34 Z1714 34),(R u115 Z2640 115),Z3907⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4020,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1130,(R u103 Z2043 103),Z3071⟩,⟨⟨Z504,Z4133,Z504,Z504⟩,(R (R Z1366 u31 31) u59 59),Z2228,Z3460⟩,⟨Z651,(R Z1495 u95 95),Z2345,Z3745⟩,⟨(R u18 Z890 18),(R u103 Z1790 103),(R u55 Z2701 55),Z3930⟩⟩,⟨⟨⟨(R u103 Z330 103),Z4042,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1187,Z2091,(R u127 Z3166 127)⟩,⟨⟨Z539,(R Z4161 u117 117),Z539,Z539⟩,Z1400,Z2257,Z3536⟩,⟨(R Z695 u16 16),Z1516,Z2371,Z3823⟩,⟨Z948,(R u98 Z1837 98),Z2799,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3960,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u115 Z961 115),Z1852,(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R u103 Z341 103),Z4049,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1197,(R Z2112 u97 97),(R (R Z3199 u61 61) u64 64)⟩,⟨Z545,Z1407,Z2265,Z3574⟩,⟨Z724,Z1532,Z2379,Z3840⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3980,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1011 82),(R u98 Z1932 98),(R u57 Z2922 57)⟩,⟨⟨(R u1 Z414 1),Z4071,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1285 u121 121),(R u98 Z2152 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128)⟩,⟨Z564,Z1433,(R (R Z2302 u47 47) u61 61),Z3620⟩,⟨(R u80 Z811 80),Z1617,(R u34 (R u18 Z2551 18) 34),Z3878⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4007 u117 117),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1082 18),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3010⟩,⟨⟨Z459,Z4117,Z459,Z459⟩,(R u82 Z1328 82),Z2205,Z3412⟩,⟨Z628,(R (R Z1471 u31 31) u61 61),Z2331,Z3716⟩,⟨(R u80 Z827 80),(R u98 Z1737 98),(R (R u115 Z2646 115) u119 119),Z3916⟩⟩,⟨⟨⟨Z262,Z4027,Z262,Z262⟩,(R u55 Z1142 55),Z2051,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z518,Z4140,Z518,Z518⟩,Z1377,Z2233,Z3488⟩,⟨Z657,Z1500,Z2358,Z3762⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),(R u55 Z2713 55),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3964,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,(R u103 Z1880 103),Z2859⟩,⟨⟨(R u103 Z345 103),Z4055,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1205,Z2117,Z3211⟩,⟨Z550,Z1414,Z2269,Z3582⟩,⟨(R (R Z750 u31 31) u47 47),Z1536,Z2446,Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3984,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1037,(R u98 Z1942 98),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4077,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1293 18),(R u98 Z2160 98),Z3321⟩,⟨(R Z587 u16 16),Z1439,Z2311,Z3637⟩,⟨(R u80 Z815 80),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3896⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4013,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1094 18),Z2029,(R Z3016 u121 121)⟩,⟨⟨Z488,Z4123,Z488,Z488⟩,(R u82 Z1334 82),(R Z2218 u111 111),Z3437⟩,⟨Z634,Z1481,Z2337,Z3724⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u115 Z2679 115),Z3921⟩⟩,⟨⟨⟨Z302,Z4033,Z302,Z302⟩,Z1167,Z2063,(R Z3118 u128 128)⟩,⟨⟨Z524,Z4146,Z524,Z524⟩,(R Z1390 u95 95),Z2247,Z3495⟩,⟨Z663,Z1504,Z2363,Z3771⟩,⟨(R u82 Z912 82),(R u34 Z1812 34),Z2755,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3970,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z981 18),(R u34 Z1906 34),(R u55 Z2865 55)⟩,⟨⟨Z356,(R Z4060 u117 117),Z356,Z356⟩,(R u57 Z1248 57),(R u34 Z2126 34),Z3222⟩,⟨Z556,Z1424,Z2273,Z3595⟩,⟨(R (R Z776 u95 95) u111 111),Z1541,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3863⟩⟩,⟨⟨⟨Z146,Z3988,Z146,Z146⟩,Z1052,(R u103 Z1985 103),(R u57 Z2969 57)⟩,⟨⟨(R u65 Z441 65),Z4085,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1303 18),Z2170,Z3328⟩,⟨(R u80 Z598 80),Z1443,(R Z2323 u111 111),Z3644⟩,⟨(R u80 Z819 80),(R u34 (R u1 Z1666 1) 34),(R u115 Z2628 115),Z3901⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4017,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1120 82),(R u103 Z2040 103),(R u127 (R u115 Z3061 115) 127)⟩,⟨⟨Z497,Z4129,Z497,Z497⟩,(R Z1362 u31 31),Z2223,Z3452⟩,⟨Z646,Z1491,Z2342,Z3737⟩,⟨(R u82 (R u65 Z862 65) 82),(R u115 (R u103 Z1778 103) 115),Z2690,Z3925⟩⟩,⟨⟨⟨Z317,Z4039,Z317,Z317⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),(R u57 Z2076 57),(R Z3123 u128 128)⟩,⟨⟨Z530,Z4152,Z530,Z530⟩,Z1395,Z2254,Z3521⟩,⟨Z678,Z1510,Z2368,Z3794⟩,⟨Z922,(R u98 Z1828 98),Z2793,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3974,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z986 18),(R u34 Z1918 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R Z402 u88 88),Z4065,(R Z402 u88 88),(R Z402 u88 88)⟩,Z1264,(R u34 Z2137 34),(R Z3226 u128 128)⟩,⟨Z560,Z1428,Z2285,Z3615⟩,⟨(R u80 Z807 80),Z1549,(R (R Z2482 u111 111) u128 128),Z3873⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3997,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1074 u117 117),(R (R (R u103 Z2005 103) u111 111) u119 119),Z2978⟩,⟨⟨(R u65 Z449 65),Z4101,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1319 82),(R (R Z2193 u47 47) u59 59),Z3339⟩,⟨Z618,Z1447,Z2327,Z3690⟩,⟨(R u80 Z823 80),(R u34 Z1719 34),(R (R u115 Z2641 115) u119 119),Z3908⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4023,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u55 Z1133 55),(R u103 Z2044 103),Z3087⟩,⟨⟨(R Z510 u66 66),Z4134,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1367 u31 31) u59 59),Z2229,Z3462⟩,⟨Z652,(R Z1496 u95 95),Z2354,Z3756⟩,⟨(R u18 (R Z900 u2 2) 18),(R u115 (R u103 Z1791 103) 115),(R u55 Z2703 55),Z3931⟩⟩,⟨⟨⟨Z332,Z4043,Z332,Z332⟩,Z1190,Z2094,(R (R Z3175 u117 117) u121 121)⟩,⟨⟨Z541,Z4163,Z541,Z541⟩,Z1401,Z2258,Z3546⟩,⟨(R u80 Z701 80),Z1527,Z2374,Z3824⟩,⟨(R u115 Z950 115),(R u98 Z1839 98),(R Z2800 u117 117),Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
