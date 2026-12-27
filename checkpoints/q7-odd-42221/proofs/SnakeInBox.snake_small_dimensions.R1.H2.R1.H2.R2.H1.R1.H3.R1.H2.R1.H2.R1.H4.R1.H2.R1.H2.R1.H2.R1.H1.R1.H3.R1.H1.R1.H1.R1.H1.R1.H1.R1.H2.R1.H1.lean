import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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
private def s2481618 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 125357211287616) (lf 286725) (lf 286725)) (lf 8707709974640019669132) (lf 139103322218709) (lf 141303956250849)) (node (node (lf 2214731785) (lf 16644833376) (lf 2214731785) (lf 2214731785)) (lf 68723839311917) (lf 108203214782563847118798918) (lf 3391797)) (node (lf 88521223397525) (lf 1026932878649892996) (lf 139104127639725) (lf 3408241)) (node (lf 55528894275619) (lf 62128917192777) (lf 974947) (lf 109961632350236))) (node (node (node (lf 13221568645) (lf 17046683715) (lf 13221568645) (lf 13221568645)) (lf 62125695688745) (lf 69825498701915) (lf 3350935)) (node (node (lf 46732801122323) (lf 17047683198) (lf 46732801122323) (lf 46732801122323)) (lf 106115557138605) (lf 62129454227497) (lf 3178821)) (node (lf 4228112411) (lf 128106595131529) (lf 1957999) (lf 3539325)) (node (lf 125905692565637) (lf 6241820693) (lf 8389615723) (lf 13422362664))) (node (node (node (lf 110511187370117) (lf 15033172047) (lf 110511187370117) (lf 110511187370117)) (lf 132504104607917) (lf 6510321697) (lf 3293455)) (node (lf 99516339626117) (lf 35738356162593) (lf 1117024664621465800) (lf 3342673)) (node (lf 35736342700049) (lf 1925339) (lf 140203773485287) (lf 14227767303)) (node (lf 1333122667527872520) (lf 6510256153) (lf 140754468700348) (lf 11543371820))) (node (node (node (lf 918820095555379332) (lf 125358553464916) (lf 918820095555379332) (lf 918820095555379332)) (lf 103915996881045) (lf 7181492323) (lf 3375401)) (node (lf 10805780617) (lf 55530505183301) (lf 68727060930661) (lf 3424613)) (node (lf 106113677861009) (lf 13758931085) (lf 13577312604388730732592) (lf 10201194520)) (node (lf 90673421238059478307651620) (lf 68725718605909) (lf 141304359002361) (lf 116560312827956)))) (node (node (node (node (lf 1089541) (lf 138551351017536) (lf 1089541) (lf 1089541)) (lf 7449468971) (lf 139103322218653) (lf 9482770506747171569856)) (node (node (lf 10805715085) (lf 131956697071716) (lf 10805715085) (lf 10805715085)) (lf 68723570810909) (lf 131407277777095) (lf 3522869)) (node (lf 103914386186389) (lf 98530627489893313900199942) (lf 139104396091597) (lf 3539313)) (node (lf 29139809902597) (lf 101553901283135817486237712) (lf 811059) (lf 10469687324))) (node (node (node (lf 13221666949) (lf 13422477384) (lf 13221666949) (lf 13221666949)) (lf 62125695672361) (lf 69825364418591) (lf 3547567)) (node (lf 46730922074117) (lf 139101174472877) (lf 136904835916005) (lf 3227975)) (node (lf 14966595743) (lf 1044949476249747592) (lf 62129856897071) (lf 3441023)) (node (lf 1026915284114751620) (lf 14832803989) (lf 2072701) (lf 704552))) (node (node (node (lf 1155085) (lf 15435874383) (lf 1155085) (lf 1155085)) (lf 1080961229026328720) (lf 141302345474257) (lf 3408153)) (node (lf 810733705035423876) (lf 1441187619047604256) (lf 7315742763) (lf 3539285)) (node (lf 88521357631641) (lf 7315529805) (lf 9372026984762365821102) (lf 15435874311)) (node (lf 1342130966160039970) (lf 6376104027) (lf 69826975096895) (lf 123156845821996))) (node (node (node (lf 647215) (lf 138552693194836) (lf 647215) (lf 647215)) (lf 12148048020) (lf 13134550210374361710628) (lf 3522857)) (node (lf 50029859659795) (lf 55531042021381) (lf 68727060930605) (lf 3359079)) (node (lf 8264866511433774596240) (lf 1695823) (lf 141303419347177) (lf 123155503644696)) (node (lf 103915728511147) (lf 68725987057693) (lf 141304358969585) (lf 126455917625396)))) (node (node (node (node (lf 4630585349) (lf 14227767363) (lf 4630585349) (lf 4630585349)) (lf 1433771) (lf 139103053652125) (lf 3162371)) (node (node (lf 14026940553) (lf 131956831289446) (lf 14026940553) (lf 14026940553)) (lf 12953559197) (lf 1908841) (lf 3350935)) (node (lf 8117288054694580748428) (lf 15436726471) (lf 139104127590573) (lf 3187075)) (node (lf 55528894341157) (lf 123709085556881) (lf 7986798679) (lf 131951865233436))) (node (node (node (lf 581639) (lf 131954818023496) (lf 581639) (lf 581639)) (lf 62126769446953) (lf 140202699612319) (lf 3178765)) (node (lf 46732801122309) (lf 139100905971869) (lf 136904835915977) (lf 3244363)) (node (lf 1318945) (lf 745551) (lf 110620845065368920025317422) (lf 10200743943)) (node (lf 1892515) (lf 1540295950055694406) (lf 1711436586065559612) (lf 16107044904))) (node (node (node (lf 9887797112474236461060) (lf 2031695) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3557187603) (lf 1013431976714698912) (lf 3195163)) (node (lf 1302681) (lf 140750441906352) (lf 16040943787) (lf 3359067)) (node (lf 123705863954585) (lf 5167947789) (lf 62129856913489) (lf 17046683655)) (node (lf 15772000427) (lf 1810651) (lf 14093884496544902398014) (lf 16644407340))) (node (node (node (lf 1695889) (lf 15435874390) (lf 1695889) (lf 1695889)) (lf 12617859226) (lf 130307766132901) (lf 3309867)) (node (lf 119857371906203) (lf 125908377215173) (lf 59930162339885) (lf 3539303)) (node (lf 8265006124671490523280) (lf 909391) (lf 141303419314353) (lf 16644243480)) (node (lf 130303739125925) (lf 105180088500219139439820828) (lf 141304358904001) (lf 139650057355316)))) (node (node (node (node (lf 4630683653) (lf 15435874371) (lf 4630683653) (lf 4630683653)) (lf 26941189365801) (lf 9298167940976811278492) (lf 3252619)) (node (node (lf 1220629) (lf 16644964464) (lf 1220629) (lf 1220629)) (lf 16980091061) (lf 62129454243913) (lf 3473729)) (node (lf 8117414157133615890572) (lf 5436416069) (lf 9298240007368016167084) (lf 3416479)) (node (lf 125905692565667) (lf 132506252353681) (lf 2040040) (lf 11543085096))) (node (node (node (lf 40134926016521) (lf 14227767375) (lf 40134926016521) (lf 40134926016521)) (lf 106114751783085) (lf 6510338141) (lf 3162383)) (node (lf 117108525703317) (lf 69823350956063) (lf 136905372803273) (lf 3178833)) (node (lf 35736342732825) (lf 1794253) (lf 132507192090799) (lf 12080021511)) (node (lf 1333091880732491784) (lf 6510272585) (lf 141304224522429) (lf 98967589650476))) (node (node (node (lf 95118293082253) (lf 17046683727) (lf 95118293082253) (lf 95118293082253)) (lf 1387141674136125460) (lf 1153045214430625952) (lf 3522845)) (node (lf 1677893641) (lf 565315) (lf 68727060930667) (lf 3490145)) (node (lf 123705863938201) (lf 14832771277) (lf 13577312605488510992432) (lf 98966247473176)) (node (lf 1053937981860438178) (lf 1794203) (lf 17181958382) (lf 12080144436))) (node (node (node (lf 1187857) (lf 17046683734) (lf 1187857) (lf 1187857)) (lf 35738221977645) (lf 129757741613220) (lf 3457325)) (node (lf 85837127537679366701088780) (lf 117111747289221) (lf 139104396091627) (lf 3211631)) (node (lf 1351717) (lf 1958095) (lf 9445818464107209818288) (lf 94568469331996)) (node (lf 6936768500368374268044) (lf 139103053766869) (lf 141304224751809) (lf 13893107776))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126456722931776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709976289488437388) (lf 123709890928797) (lf 141303956250817)) (node (node (lf 3288604689) (lf 138553498501216) (lf 3288604689) (lf 3288604689)) (lf 68723839311901) (lf 13208400242012188368994) (lf 3424565)) (node (lf 88521223397517) (lf 1026937276964839556) (lf 139104396091621) (lf 3441009)) (node (lf 29140078370853) (lf 62127843385361) (lf 974899) (lf 10469629980))) (node (node (node (lf 11074117765) (lf 13422420040) (lf 11074117765) (lf 11074117765)) (lf 62126769446959) (lf 69825498701911) (lf 3449251)) (node (node (lf 29139004497941) (lf 139654889193596) (lf 29139004497941) (lf 29139004497941)) (lf 106115557138589) (lf 57731139051561) (lf 3227973)) (node (lf 6375858207) (lf 1044949476249747652) (lf 62129856929895) (lf 3359103)) (node (lf 125906229436549) (lf 51132995510293) (lf 8389615707) (lf 647208))) (node (node (node (lf 110511187435657) (lf 15034081376) (lf 110511187435657) (lf 110511187435657)) (lf 132503030833297) (lf 53332555735073) (lf 3326223)) (node (lf 117108525670533) (lf 11806208975238779502624) (lf 1117024664621449416) (lf 3391829)) (node (lf 53330676293657) (lf 128657491869900) (lf 140203773452463) (lf 704519)) (node (lf 10920940892388331913224) (lf 5704851481) (lf 1153060608667254972) (lf 13892943916))) (node (node (node (lf 385041) (lf 126458065109076) (lf 385041) (lf 385041)) (lf 103366241058964) (lf 1876069) (lf 3408169)) (node (lf 88520954912905) (lf 55531042054213) (lf 62129722662989) (lf 3457381)) (node (lf 123705863905425) (lf 15906611405) (lf 132507192107217) (lf 13892780056)) (node (lf 90673421238057828838834188) (lf 68725718605853) (lf 141304359002353) (lf 12080300084)))) (node (node (node (node (lf 872488965) (lf 139650862661696) (lf 872488965) (lf 872488965)) (lf 7449600047) (lf 139103053717709) (lf 9482770506746634698944)) (node (node (lf 11879456909) (lf 16644866148) (lf 11879456909) (lf 11879456909)) (lf 68723570745373) (lf 16040927463) (lf 3244351)) (node (lf 121506572230797) (lf 98531217785703672605851654) (lf 139104396091565) (lf 3359091)) (node (lf 55528894308389) (lf 123709085556937) (lf 1666398940256026674) (lf 123155772080156))) (node (node (node (lf 13221798021) (lf 123158724870216) (lf 13221798021) (lf 13221798021)) (lf 35737416605713) (lf 105785658228184424664121374) (lf 3178761)) (node (lf 46732801155093) (lf 139101174472861) (lf 128108608659657) (lf 3342663)) (node (lf 1302683) (lf 1044949476249731208) (lf 69826572574767) (lf 3473791)) (node (lf 1026919682161262724) (lf 14295802005) (lf 68726792364093) (lf 15033172008))) (node (node (node (lf 24740152582149) (lf 15436734566) (lf 24740152582149) (lf 24740152582149)) (lf 1080969475564880016) (lf 141302345474209) (lf 3424537)) (node (lf 954848893111279748) (lf 1441187618913386528) (lf 109412288176133265261609002) (lf 3359063)) (node (lf 106113677910173) (lf 5436448781) (lf 9372026984762097385646) (lf 16107044871)) (node (lf 11745468587) (lf 6241869851) (lf 69826438225983) (lf 125355869110316))) (node (node (node (lf 9961593105864873607174) (lf 139652204838996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103366241058964) (lf 13134568224772871192612) (lf 3162411)) (node (lf 1270064574955216914) (lf 97926090784102505085681668) (lf 62129722466349) (lf 3408231)) (node (lf 8265006124671624773784) (lf 663631) (lf 141303419347153) (lf 125354526933016)) (node (lf 97318390292621) (lf 68725718556749) (lf 141304358969569) (lf 131953475846196)))) (node (node (node (node (lf 1409392645) (lf 704579) (lf 1409392645) (lf 1409392645)) (lf 16040452267) (lf 9298167940976811344076) (lf 3187075)) (node (node (lf 11879587985) (lf 16644882534) (lf 11879587985) (lf 11879587985)) (lf 16980123837) (lf 62129454243941) (lf 3375425)) (node (lf 8117414157133615939732) (lf 1646665) (lf 130307497500845) (lf 3219847)) (node (lf 55528894275589) (lf 132506252353737) (lf 17181909224) (lf 16644276252))) (node (node (node (lf 1122313) (lf 16644636744) (lf 1122313) (lf 1122313)) (lf 62125695639569) (lf 1008928926708908190) (lf 3195149)) (node (lf 83418980732527781374738436) (lf 139100905906333) (lf 136905372803301) (lf 3260747)) (node (lf 35736342749213) (lf 876623) (lf 110621361574202983892762670) (lf 10469212167)) (node (lf 1892527) (lf 6510272597) (lf 14020088513050138345532) (lf 2031656))) (node (node (node (lf 9887797121270329483268) (lf 2031823) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1482805) (lf 1153045214564941984) (lf 3391773)) (node (lf 1294488) (lf 140750441906336) (lf 130857723322538) (lf 3277149)) (node (lf 123708011454623) (lf 7315628109) (lf 62129856716849) (lf 85772107743256)) (node (lf 11745452195) (lf 14832853147) (lf 14093884496544365527102) (lf 138550008840236))) (node (node (node (lf 1433759) (lf 16107044950) (lf 1433759) (lf 1433759)) (lf 12617859226) (lf 129757943210180) (lf 3326251)) (node (lf 1286173) (lf 117111478853765) (lf 68726792233005) (lf 3359083)) (node (lf 1351843) (lf 1712335) (lf 9445818464107210014928) (lf 138548666662936)) (node (lf 130304812884139) (lf 123709890978005) (lf 141304358772929) (lf 12885450816)))) (node (node (node (node (lf 4630814725) (lf 16107044931) (lf 4630814725) (lf 4630814725)) (lf 35737416622125) (lf 9298154428528259072156) (lf 3285391)) (node (node (lf 29138736029715) (lf 138554572243056) (lf 29138736029715) (lf 29138736029715)) (lf 12684992669) (lf 62129454243881) (lf 3506497)) (node (lf 1302559) (lf 44535120437257) (lf 8855504637150434525356) (lf 3441021)) (node (lf 125906229436579) (lf 1794261) (lf 17181909224) (lf 12080021544))) (node (node (node (lf 40134926082057) (lf 14228774996) (lf 40134926082057) (lf 40134926082057)) (lf 132503030849709) (lf 53332690051153) (lf 3211535)) (node (lf 99516071190661) (lf 1432179870104141854) (lf 1117024664621465828) (lf 3211601)) (node (lf 53328528777241) (lf 1925325) (lf 140203907735783) (lf 12885426183)) (node (lf 1333122667527872548) (lf 6510272537) (lf 139104127525053) (lf 105564659515436))) (node (node (node (lf 95118293049477) (lf 17047347326) (lf 95118293049477) (lf 95118293049477)) (lf 1387137825643986964) (lf 6913040483) (lf 3178785)) (node (lf 2214797321) (lf 581699) (lf 68726792478821) (lf 3514795)) (node (lf 106113677893777) (lf 15906513101) (lf 111225344864161882050265136) (lf 105563317338136)) (node (lf 1417261) (lf 1810525) (lf 17181958366) (lf 109963242962996))) (node (node (node (lf 1140957193) (lf 125359358771296) (lf 1140957193) (lf 1140957193)) (lf 35738221977629) (lf 1062977070777794724) (lf 3522861)) (node (lf 85837127663781805736280084) (lf 125907840311429) (lf 132507057873069) (lf 3285391)) (node (lf 29139809902627) (lf 1712209) (lf 9445818464106941382832) (lf 98966515908636)) (node (lf 8707709976289488486564) (lf 121510733455517) (lf 141304224686305) (lf 116561118134336))))) (node (node (node (node (node (lf 1335429) (lf 131954281152576) (lf 1335429) (lf 1335429)) (lf 7449485359) (lf 139103322218701) (lf 141303956119745)) (node (node (lf 5436088337) (lf 139653010145376) (lf 5436088337) (lf 5436088337)) (lf 33538661785629) (lf 13208400238713586335814) (lf 3473717)) (node (lf 121506840682651) (lf 1630279) (lf 132507057823949) (lf 3457393)) (node (lf 24741763391493) (lf 62128917192721) (lf 1007715) (lf 13892812828))) (node (node (node (lf 13221601413) (lf 13893173320) (lf 13221601413) (lf 13221601413)) (lf 35737416605737) (lf 69825498701855) (lf 3482023)) (node (lf 46731190542357) (lf 139101174472885) (lf 62129453998121) (lf 3342661)) (node (lf 10805829787) (lf 936859236700815496) (lf 69826572574827) (lf 3383707)) (node (lf 810742502000967812) (lf 1531274456545656852) (lf 8523833451) (lf 1695784))) (node (node (node (lf 83572548509828) (lf 15301640271) (lf 83572548509828) (lf 83572548509828)) (lf 132504104607889) (lf 12986944728738600452128) (lf 3457297)) (node (lf 117110136348821) (lf 1441187619047702576) (lf 1925227) (lf 3424597)) (node (lf 53330676293649) (lf 1679437) (lf 9372026984762366017742) (lf 15033171975)) (node (lf 1400875) (lf 6510157849) (lf 139104060407996) (lf 116559775957036))) (node (node (node (lf 647185) (lf 131955623329876) (lf 647185) (lf 647185)) (lf 12617949348) (lf 13134568226422340206660) (lf 3424553)) (node (lf 87971199090824) (lf 55530236715013) (lf 62129722662957) (lf 3506533)) (node (lf 123708011454617) (lf 14832738445) (lf 141303419363561) (lf 116558433779736)) (node (lf 90673421238059478307602444) (lf 68725987057749) (lf 141304359002337) (lf 123157382692916)))) (node (node (node (node (lf 1409359877) (lf 13422362691) (lf 1409359877) (lf 1409359877)) (lf 1450159) (lf 121510330736797) (lf 9482770504547611443392)) (node (node (lf 10805715081) (lf 138553766936676) (lf 10805715081) (lf 10805715081)) (lf 12953559221) (lf 16040911047) (lf 3277119)) (node (lf 121508719763613) (lf 13826064583) (lf 132507057627309) (lf 3252619)) (node (lf 55528088969221) (lf 132505178579145) (lf 8523800679) (lf 125354795368476))) (node (node (node (lf 7231862348606289805445) (lf 125357748158536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62126769446957) (lf 140202833862875) (lf 3211529)) (node (lf 29139004465157) (lf 103915996946589) (lf 136905372803303) (lf 3162443)) (node (lf 14966579355) (lf 647245) (lf 69826438324327) (lf 3506559)) (node (lf 1026919682631049348) (lf 120960574849172) (lf 1711436586065690716) (lf 15301640232))) (node (node (node (lf 24740957921293) (lf 16107044943) (lf 24740957921293) (lf 24740957921293)) (lf 1080969475564863632) (lf 141302345375905) (lf 3490073)) (node (lf 954862087519273109) (lf 141300197728417) (lf 16040960235) (lf 3490135)) (node (lf 123705863954589) (lf 6241755205) (lf 1974385) (lf 2031623)) (node (lf 11611234467) (lf 12765696389844770185242) (lf 14093884496544902529118) (lf 126455380754476))) (node (node (node (lf 1302673) (lf 15033172054) (lf 1302673) (lf 1302673)) (lf 1540266) (lf 13134568226422339960868) (lf 3195179)) (node (lf 10671595675) (lf 117111747322053) (lf 68726792429645) (lf 3424615)) (node (lf 8265006124671624773776) (lf 647239) (lf 132507057660081) (lf 126454038577176)) (node (lf 130304007577771) (lf 68725718556701) (lf 141304358969537) (lf 16644472884)))) (node (node (node (node (lf 2483134469) (lf 15033172035) (lf 2483134469) (lf 2483134469)) (lf 1958063) (lf 8265136760400524181660) (lf 3195139)) (node (node (lf 14027071633) (lf 138553901154406) (lf 14027071633) (lf 14027071633)) (lf 12685058221) (lf 57731273498697) (lf 3408193)) (node (lf 8117414157133615939724) (lf 5436416071) (lf 139104127393965) (lf 3375485)) (node (lf 88255274378863047984037892) (lf 123709085524113) (lf 17181909224) (lf 138548935098396))) (node (node (node (lf 22541666164741) (lf 138551887888456) (lf 22541666164741) (lf 22541666164741)) (lf 62126769446929) (lf 1144036915530023070) (lf 3244301)) (node (lf 86321931657349) (lf 9298023808193998979228) (lf 132506789388489) (lf 3293515)) (node (lf 35736342749209) (lf 12175328519692063703106) (lf 132507192090855) (lf 327687)) (node (lf 15436464290) (lf 5839167561) (lf 1711436585126035516) (lf 16912449576))) (node (node (node (lf 9887797121271134789636) (lf 16912449615) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 33538661720085) (lf 9445746397716005126304) (lf 3440925)) (node (lf 1253401) (lf 1153027620096835744) (lf 1941613) (lf 3277151)) (node (lf 88521223381137) (lf 6241755149) (lf 62129722499121) (lf 10200875032)) (node (lf 15772016811) (lf 1827035) (lf 14093884494345342271550) (lf 139649520484396))) (node (node (node (lf 1695919) (lf 2031702) (lf 1695919) (lf 1695919)) (lf 1392794) (lf 129757943210148) (lf 3391789)) (node (lf 18143888187405) (lf 125907571875973) (lf 110016382146554406048989228) (lf 3309933)) (node (lf 11476967587) (lf 1695943) (lf 9445818464107210014896) (lf 139648178307096)) (node (lf 130303739125901) (lf 139103322218715) (lf 141304224751857) (lf 109964048269376)))) (node (node (node (node (lf 10000343173) (lf 2031683) (lf 10000343173) (lf 10000343173)) (lf 62125695688749) (lf 9298167940976408625308) (lf 3293443)) (node (node (lf 46730922074131) (lf 139654083887216) (lf 46730922074131) (lf 46730922074131)) (lf 16980091053) (lf 57731273269289) (lf 3522881)) (node (lf 4228128799) (lf 4899512329) (lf 9298240007368015970476) (lf 3473789)) (node (lf 99517413499013) (lf 1786068) (lf 17181909224) (lf 12885426216))) (node (node (node (lf 79791760533807327459983364) (lf 704591) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 132504104607919) (lf 6510338129) (lf 3244303)) (node (lf 117108257235077) (lf 1432213954964602910) (lf 1080992019110461640) (lf 3244369)) (node (lf 35736342732817) (lf 1794255) (lf 132507192058031) (lf 13422362631)) (node (lf 10920940892388331913224) (lf 5839069209) (lf 140754468831452) (lf 11543273516))) (node (node (node (lf 112710479093893) (lf 14227783764) (lf 112710479093893) (lf 112710479093893)) (lf 11363464594523139899412) (lf 7181475939) (lf 3277089)) (node (lf 1261025489527668744) (lf 811075) (lf 59930565189677) (lf 3375461)) (node (lf 123705863938193) (lf 14832738501) (lf 13577312605488510795824) (lf 10201096216)) (node (lf 26941055131685) (lf 53332555817045) (lf 140754603065566) (lf 12080242740))) (node (node (node (lf 2214731789) (lf 126458870415456) (lf 2214731789) (lf 2214731789)) (lf 68723839311925) (lf 1892455) (lf 3178801)) (node (lf 85837127663781805736280076) (lf 125908377182341) (lf 139104127639781) (lf 3342703)) (node (lf 55528088969251) (lf 62127843418185) (lf 9445818463007429755056) (lf 105563585773596)) (node (lf 8707655931444491223180) (lf 139103053766813) (lf 141304224686273) (lf 12885606464))))) (node (node (node (node (node (lf 1327236) (lf 16644571200) (lf 1327236) (lf 1327236)) (lf 4228243499) (lf 123709890863261) (lf 141303419248833)) (node (node (lf 82209907429036952849055752) (lf 126459138850916) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 68723570810925) (lf 13208400242012188368966) (lf 3506485)) (node (lf 86322065875085) (lf 56630687899719) (lf 132507057823917) (lf 3482023)) (node (lf 55528357437477) (lf 101553310987325458780586000) (lf 1007667) (lf 116558702215196))) (node (node (node (lf 11074183301) (lf 116561655005256) (lf 11074183301) (lf 11074183301)) (lf 26941055115281) (lf 69825364451415) (lf 3514795)) (node (lf 29138736029701) (lf 106115557073053) (lf 132506789404901) (lf 3211591)) (node (lf 1319071) (lf 1044945627757707400) (lf 69826572574823) (lf 3408255)) (node (lf 1026919682631049378) (lf 14832804037) (lf 8523833435) (lf 14227767336))) (node (node (node (lf 109960827576452) (lf 15302516836) (lf 109960827576452) (lf 109960827576452)) (lf 1080969475564880044) (lf 123710025212113) (lf 3178773)) (node (lf 117110136283269) (lf 1441187619047702560) (lf 7449976939) (lf 3490133)) (node (lf 87046200935750735069642768) (lf 5436448837) (lf 8855513644349823500462) (lf 15301640199)) (node (lf 1342097980676988962) (lf 1794139) (lf 2089087) (lf 11543429164))) (node (node (node (lf 647199) (lf 16644735060) (lf 647199) (lf 647199)) (lf 12617949332) (lf 13134568226422340206628) (lf 3457321)) (node (lf 1269787) (lf 55531042086981) (lf 68727060930637) (lf 3539301)) (node (lf 123708011454609) (lf 8707854109071898083468) (lf 132507192074449) (lf 10201251864)) (node (lf 97318390292645) (lf 68725987057741) (lf 141304359002305) (lf 125356405981236)))) (node (node (node (node (lf 2483101701) (lf 1695811) (lf 2483101701) (lf 2483101701)) (lf 16040468655) (lf 139103053717661) (lf 9482761497348356702400)) (node (node (lf 11879456905) (lf 139653278580836) (lf 11879456905) (lf 11879456905)) (lf 12953559213) (lf 130857454854342) (lf 3326271)) (node (lf 6936696433977169445004) (lf 126457663258823) (lf 139104127590605) (lf 3449251)) (node (lf 29140078338053) (lf 132506252353741) (lf 8523800663) (lf 126454307012636))) (node (node (node (lf 73735) (lf 126457259802696) (lf 73735) (lf 73735)) (lf 35737416572945) (lf 140202833862815) (lf 3227913)) (node (lf 46732801187861) (lf 139100905971885) (lf 132506789404873) (lf 3195211)) (node (lf 1826975) (lf 876621) (lf 69826438291503) (lf 3539327)) (node (lf 1433763) (lf 6376054855) (lf 1711436586065690684) (lf 15435874344))) (node (node (node (lf 24740957888517) (lf 16107823216) (lf 24740957888517) (lf 24740957888517)) (lf 3557187619) (lf 1153045214564942032) (lf 3522841)) (node (lf 954862087519248516) (lf 106115489988768) (lf 15906726059) (lf 3539287)) (node (lf 106113677910169) (lf 7315497029) (lf 62129856946281) (lf 16912449543)) (node (lf 129204227498147) (lf 14967087323) (lf 14093884496544902529086) (lf 131952938975276))) (node (node (node (lf 1433745) (lf 15301640278) (lf 1433745) (lf 1433745)) (lf 1540250) (lf 130307766132933) (lf 3244331)) (node (lf 14698127515) (lf 112713432342661) (lf 68726792429613) (lf 3457383)) (node (lf 8265006124671624741008) (lf 778319) (lf 141303419314385) (lf 131951596797976)) (node (lf 103915460059301) (lf 68725718491165) (lf 141304358904033) (lf 138550545711156)))) (node (node (node (node (lf 4630618117) (lf 15301640259) (lf 4630618117) (lf 4630618117)) (lf 1450033) (lf 9298167940976811344028) (lf 3227907)) (node (node (lf 7674638256168252833928) (lf 139653412798566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685058205) (lf 57731273498665) (lf 3440961)) (node (lf 8117414155484147122316) (lf 44535120453641) (lf 9298240007368016167116) (lf 3391869)) (node (lf 99517413499043) (lf 132505178546321) (lf 2097401) (lf 139648446742556))) (node (node (node (lf 22541666230281) (lf 139651399532616) (lf 22541666230281) (lf 22541666230281)) (lf 91880723694654925561987088) (lf 1843297) (lf 3326221)) (node (lf 99516339658901) (lf 69823350956079) (lf 136904835899593) (lf 3342667)) (node (lf 53330676293663) (lf 1695949) (lf 140203907735787) (lf 11543085063)) (node (lf 26940786647049) (lf 5839167513) (lf 141304224653501) (lf 17046683688))) (node (node (node (lf 95117487743109) (lf 16913129596) (lf 95117487743109) (lf 95117487743109)) (lf 1387141674136125476) (lf 1153045214564843680) (lf 3490077)) (node (lf 2214797333) (lf 140750441808032) (lf 62129722712165) (lf 3318163)) (node (lf 106113677893785) (lf 7315496973) (lf 13577312605488510992464) (lf 94568200896536)) (node (lf 15771984035) (lf 14967070875) (lf 140754603065566) (lf 105565196386356))) (node (node (node (lf 113261375897744) (lf 16912449622) (lf 113261375897744) (lf 113261375897744)) (lf 1548349) (lf 127558718357668) (lf 3440941)) (node (lf 85835946946058649289785356) (lf 125908377247941) (lf 132507057873125) (lf 3162479)) (node (lf 1400995) (lf 1827023) (lf 8892402629997261095088) (lf 10469310492)) (node (lf 130304812884133) (lf 123709890977949) (lf 141304224751841) (lf 12885549120)))) (node (node (node (node (lf 11074084997) (lf 16912449603) (lf 11074084997) (lf 11074084997)) (lf 35737416622121) (lf 1826911) (lf 3326211)) (node (node (lf 29139004465171) (lf 16913465468) (lf 29139004465171) (lf 29139004465171)) (lf 16980091037) (lf 62129454227529) (lf 3547567)) (node (lf 6375612447) (lf 5436416009) (lf 9298240007367613317292) (lf 3506557)) (node (lf 125906229502117) (lf 1744981) (lf 8523849851) (lf 548904))) (node (node (node (lf 84122371432581) (lf 1695830) (lf 84122371432581) (lf 84122371432581)) (lf 106114751766673) (lf 6510321745) (lf 3260687)) (node (lf 117110136316053) (lf 1581121) (lf 1117020816129425608) (lf 3293521)) (node (lf 53330676293661) (lf 1925327) (lf 140203907735727) (lf 1695751)) (node (lf 1333122667058069512) (lf 6510256201) (lf 140754468831420) (lf 109962706092076))) (node (node (node (lf 112711552966797) (lf 123159530176596) (lf 112711552966797) (lf 112711552966797)) (lf 1387141674136010772) (lf 6778806307) (lf 3178789)) (node (lf 10268876937) (lf 1613893) (lf 68726792478765) (lf 3391845)) (node (lf 123708011454621) (lf 15906480325) (lf 13577312605488242360368) (lf 109961363914776)) (node (lf 90671650296583557193433100) (lf 68725987057755) (lf 17114710238) (lf 13893009460))) (node (node (node (lf 5435957261) (lf 131956428636256) (lf 5435957261) (lf 5435957261)) (lf 35738221912093) (lf 61029942616135) (lf 3375413)) (node (lf 85837127663781805736230924) (lf 954875284611965060) (lf 130307900350637) (lf 3375473)) (node (lf 29140078338083) (lf 62128917192781) (lf 1007735) (lf 10469531676)) (node (lf 8707709976289488486540) (lf 123709890928845) (lf 141304224555201) (lf 123158187999296))))))
set_option maxRecDepth 65536 in
private def p2481618 : Prog := (q (q (q (q (q (q (q (q (q (q (q (q (w 0x1a452c22d0589 0x53403b48a782ea 0x1c4433e414d82ba 0x1c64340467d8c72) (w 0x22a631186828d03 0x16f2455c2a50b7d 0x1c3435848ad8802 0x22be00183350c2e)) (q (w 0x1a72361c7190d85 0x1c1c371469d8c52 0x119c459c6851163 0xc30c8616916b) (w 0x1854389863a8c2f 0x1a5a30cc00300d6 0x1c9437448b78e1e 0x115245dc6dd1173))) (q (q (w 0x1c6438b44558732 0x1a5245fc695117b 0x22fc16348c18e32 0x231631386c69187) (w 0x95a463c8a90e35 0x59c03b48c98316 0x64412b48cb82a6 0x25a467c287119b)) (q (w 0x234e0aa88d180b2 0x190a46ac18304ad 0x80a310c06b0c42 0x314135464380b2) (w 0x162e385858a91af 0x16c2385c16300ed 0x18a434448d987da 0x236e39286928d13)))) (q (q (q (w 0xd0a46ec4d50b7d 0x103c2e248df8a1e 0x238e0d1800691c3 0x4e416548e58336) (w 0x23a6293855891cf 0x1ca2475c027000d 0x1c8a476c6ed0e1e 0xa6413348ef8e4a)) (q (w 0x120a479c0bf11e3 0x239413248f58a4e 0x23e6248859891ef 0x2fc47dc8e504d1) (w 0x23fe152826691fb 0x1bb2480c29904c9 0x236c39146ed8e1e 0x992481c5cf11b7))) (q (q (w 0x23bc37f4905833e 0x24262ac85cd120f 0x1b62485c8bd0e01 0x22fc16546d98db6) (w 0x243e2548594921b 0x164a488c40f0b81 0xd0420c49138966 0x18ec38986ae922b)) (q (w 0x1bfa48bc06b066a 0x5cc47549198e4a 0x99448ec2671237 0x248609680f0923f) (w 0xb1246fc4fd11bd 0x1c3c37049239206 0x24961c984588dc3 0x19b22cec5f90b39))))) (q (q (q (q (w 0x1a0434a466d8e26 0x24a625b8598924f 0x1b7a495c5110b7d 0x1c3c33b48c19182) (w 0x1c6433a492d8d06 0x194638986508ceb 0x24be14483ed0b65 0x992498c50b0b7d)) (q (w 0x1c6436f4933854a 0x11b449bc701126b 0xbc423b49398ac2 0x79433a87009277) (w 0x19e63838678927b 0x18a432c493f8e3a 0xdcc1ba83288cb3 0x250e31286849283))) (q (q (w 0x16ba4a2c7070e39 0x13a449fc1e5127e 0x2526226816c928f 0x252e2cf84ef0b5d) (w 0x9924a6c53b0bb1 0xd742de494f855e 0x249c12f495186be 0x194a4aac2cb12a7)) (q (w 0x65c4a746538e32 0x255e0cb826a929f 0x256613c827d0fa5 0x164a4adc27d0ee5) (w 0x2464374495d8bc2 0x103c15585c08dd3 0x257e25c85929233 0x77c0f284c90391)))) (q (q (q (w 0x258614f85c08993 0x17024b1c12504dd 0x189c32b49658bc2 0x259e35783348caf) (w 0x11ca4b4c5270aad 0x72c136496b85e2 0x25be076826e92db 0x16c24b8c96d00ee)) (q (w 0x49c4a449738b0e 0x189c36383a49293 0x1b12363c6870c4f 0xe9438d86c58e1e) (w 0x9742c385b112eb 0x222a4bbc3e50d8e 0x95a4bcc7ed0316 0x25f6234897b9166))) (q (q (w 0x17424bfc5850b0e 0x174a4c0c5830b0e 0x5c22e9c5d50afe 0x1c6a0b5c16b00da) (w 0x231c2d741718e1e 0x260e2cf85ae8bab 0x261613783d70bbd 0x261e11a83850ac1)) (q (w 0x174a4c4c45b08cd 0xcd22e9c5270846 0x1da309c6130d5a 0xd0a4c5c093041e) (w 0x263e27c898d8a12 0x2646122823d00ed 0x11ca4c9c2930b81 0x1c9433f499589ee)))))) (q (q (q (q (q (w 0x34403b47238e46 0x266627c8572932f 0x17624cdc5030b79 0x12ac49d499d8a6e) (w 0x268615285c0933f 0x6844d1c199000d 0x18443888646934b 0x1a32059c0030166)) (q (w 0x1ac15e863f0df6 0x191e14682648c7f 0x6b237dc28704ad 0x1b2a0d3c1a7000a) (w 0x2ac12f41ad8e4a 0x1ab438886308d97 0xdfc1c2833500a2 0x50c48685ae8d5b))) (q (q (w 0x12cc3018594934f 0xe6c09580f09353 0x160c49149ab84ea 0x16142d749238b0e) (w 0x1b7c38b89ad88ce 0x1c5e45f82c48dbf 0x802385c1510e15 0x119a4d7c29d03a2)) (q (w 0x1b8c4d8c5b30b0a 0x1a1431186250e36 0x22dc32546238d06 0x26d617a84769367) (w 0x80a326c6db0c99 0x186c35949b780be 0x1ace369861b866a 0x11e20c2c1850385)))) (q (q (q (w 0x17e42e146d385ee 0x12dc2c949b98552 0x26f611889549377 0x26fe22d84e508cd) (w 0x11b24e0c0330385 0x198a4e1c2e3093e 0x1ac419a49c5926a 0x22de45b86648d63)) (q (w 0x11d24e3c5f71109 0x1c3c33249c9894e 0x272e45b81c28ccb 0x1ac35c87110c71) (w 0x18963128666939b 0x164a4e7c05f0401 0x31413349d18962 0x275605f826693a7))) (q (q (w 0xc1c4ebc45b0901 0x18ee31d806a93b3 0x192a314c6290c9d 0x13842d7464b8e1e) (w 0x1c3e15082648c9f 0x1aa371c9450dc5 0x1da11bc2370cfa 0x121233ec23f0472)) (q (w 0x242c2b04945860e 0x199a4eec5af13b7 0x135423c46679286 0x277e37184669287) (w 0x27862c385890b66 0x1b7a4f1c4030759 0x76413a46df8e32 0x62c25081c28e33))))) (q (q (q (q (w 0x165c25c860a93cb 0x9aa4f4c59913cf 0x1adc19a49eb852a 0x27b613e880a8d6f) (w 0x1824f7c3e90b61 0x22e4330406186ca 0x74071804493e3 0x14242de40e3811a)) (q (w 0x27d629d848e93e7 0x1a8a317c70d0c5d 0x184400146a38e1a 0x55408c46118e22) (w 0x167c2e849f780b2 0x27ee26881d893f3 0x5c634181710b61 0xce420b468384b2))) (q (q (w 0x12d42394417883a 0x27f61c08560883b 0x27fe27784e91111 0x15ea500c29104dd) (w 0x1eb2501c37906e6 0x95a502c1910306 0xc8a503c9e10c46 0x2d40724a0985be)) (q (w 0xd741ac83229417 0xd8c2668342941b 0x5c2507c57b0afa 0xc1450441718b3e) (w 0xb7c04c83a49413 0x284e33381ba9423 0x3cc20d4a1584b6 0x12bc29d857a8837)))) (q (q (q (w 0x286614782d4942f 0x9ba468c39711a1 0xd8c20943d387a6 0x28760c587ca9437) (w 0x16c250fc1cb04e1 0x2bc3414a218b3e 0x1c4432d46838512 0x245a32dc06b0c72)) (q (w 0x1762511c429084e 0x7340034a25899a 0x28a60c58888944f 0x28ae3aa818b0ed5) (w 0xa6c516c1d104d9 0x9544e080e4945f 0x231c12f42558132 0x7fa519c5b11463))) (q (q (w 0x176a1b2c36306ca 0xa3c1694a35879e 0x1abc38986f8946f 0xd0a357c3350a62) (w 0x234251cc51309fe 0x16c51348d18086 0x9b20fdc20303f6 0x28ee0038a27839a)) (q (w 0x28fe14d8a3d816a 0x8ee121823b00ed 0x1a2c5c7250b15 0x162412d4a4180b6) (w 0x291621685da9487 0x16ca523c58908cd 0xa6c4b84a498e36 0x292e290848292e3))))))) (q (q (q (q (q (q (w 0x185a30ac6150005 0x2936128824f0312 0x120a341c3ed0d05 0x27ea527c52708b6) (w 0xddc21949fb8426 0x10d61bb84348867 0x15222a5c3790a95 0xde42a2454986f2)) (q (w 0x151e1bc85468a8b 0x257a4c5c3791315 0xdac1c34a518c02 0xc260188308870f) (w 0xf2185c0310615 0xb64175403d805e 0x10ae1b7842a85d7 0x14c2299c3710a65))) (q (q (w 0xdac1c4453186e2 0x252604a89488713 0x1aba4d7c501135d 0xdac35646af86e2) (w 0x280e5018a0e8d5b 0xa30fc61f0005 0x18f403540038c3a 0x18e631c806a8c3b)) (q (w 0x21a035c64100d5 0x1ad419a40878c8a 0xf3636883cc866b 0xf32265c6f30995) (w 0x1c9426543cd8e4a 0x18f638386ee8997 0x21a320c7070e09 0x1b6c36640878e0e)))) (q (q (q (w 0x19ee34f867a8c8b 0x19aa334c69f0cd1 0x1c4437b466b8e22 0x18e638886388d3f) (w 0x1852319c7130c65 0x1c4c4b346158e26 0x1aa638686a88d6b 0xa35fc6d70d7d)) (q (w 0x1b5c03540038dae 0xcd636b833480d7 0x19ca31bc6910c6d 0x1a4434746738d22) (w 0x187e348861e8d1f 0xc2a184c2db0611 0xdb4184430b85b6 0xc2e1b6830a8613))) (q (q (w 0xc32187c375061d 0xdd4188430d86ea 0x7fc27d83428623 0x1ac427681948d23) (w 0x65630886170cbe 0x197e3bb818b0f19 0xf8c1f785a10d61 0x9c2366c5b50b5e)) (q (w 0x1ec2368c07701da 0x1b4236bc7ad09c2 0x1b461478239047e 0x1b6e12782510c2d) (w 0x25a377c0ef1401 0x19f2379c043072e 0x1bde14782cf01a2 0x190a382c54109a5))))) (q (q (q (q (w 0x1e7c30c47078536 0x4fc07d46198f46 0x1504247470d87d2 0x1c4e03682488e23) (w 0x17d4392c4ad0b25 0x11d41af82fe92cf 0x119a500c4a908ee 0x8b42b04a0f89aa)) (q (w 0x26fe0c389be94a7 0x29562b086650e05 0x1ffa52bc2290ac1 0x245a52cc5f90bee) (w 0x65c1324a5b86fe 0x297e27289c294bb 0x2352530c0ab04b1 0x1a531c6950d02))) (q (q (w 0xaa42e04a658182 0x17e42f0880a94cf 0x1f0c4c687ce94d3 0x89c02681e4931b) (w 0x29b601a81be94d7 0x29be01d84a50385 0x29c62108425122d 0x29ce2c685270b9d)) (q (w 0x11a246dc2c511b6 0xe0449c4a7585c6 0x22ba49cc22909ca 0x8542a44a778162) (w 0x12a423a4549891e 0x21bc0c387c694f3 0x29f649b855894f7 0x1e2a53fc8b70375)))) (q (q (q (w 0x119a540c1430272 0x1f7c1a14a83830e 0x2a1e33481c0950b 0x2a2622d849708cd) (w 0x2a2e15b82b90c39 0x29ba546c18312a9 0x60c50e4a8f8306 0x2a463fc8342943b)) (q (w 0x1762549c6a30c69 0x249c12b4a958a42 0x2a6627e85c4952f 0x21d254dc9070ab1) (w 0x149c4844a9d8b1e 0x135c2ac49098936 0x11742334a9f8a4a 0x16342e644d789ae))) (q (q (w 0x12c42cc4aa18a4e 0x2a9615482d29547 0x1732553c7a50685 0x1742554c37106de) (w 0xf32555c11d023e 0x17121eec3dd0842 0xdc42af4aad8a22 0x178c43f4aaf86d6)) (q (w 0x17ec4424ab18bca 0x6fa558cab1113a 0x3c0e04ab38076 0x4fc1634ab58376) (w 0x2ae60bc81ba956f 0x119a55dc6171515 0x1b6c358417d82fa 0x8a411887ba957b)))))) (q (q (q (q (q (w 0x2b064278342957f 0x70a561c50b0a2a 0xb7c23c4227844e 0x2b1e41d8342958b) (w 0xd0a564c143058d 0x27341c34acb90ae 0x1be637c8532939b 0x70a566c05b0059)) (q (w 0x1872567c035031a 0xd40c24ad18282 0x2b4e1168798830b 0x211440b8747122d) (w 0x2b5e255847495ab 0x16b20bec45f02f9 0xfc256cc3eb09ce 0xab43e443f18d66))) (q (q (w 0x50416546b38f16 0x206c48b4adb845e 0x208448b4add8e96 0xcd437a4adf8ea2) (w 0x8bc48b44f589ea 0x2b860cf870e8deb 0xfac09a820b122d 0xb2c16285a10b46)) (q (w 0x2b8e56d85af0b6a 0xb12572c66d0c75 0xb1a573c21f056e 0x2b9c48b81350572) (w 0x1ac422f861695d3 0x2bae10281ba88bf 0x2ba2576c45d1505 0x2b8c2ac4ae995b6)))) (q (q (q (w 0x8fc3214ae38462 0x190e11289a6847f 0x674577c197000d 0x1fa2579c26515e3) (w 0x165257ac7db0962 0x8c44734af78bda 0x2be61568af291cf 0x1e3a57dc5eb1375)) (q (w 0x8a44ee4afd94ca 0x18044924aff89d2 0x2c0e15182669603 0x95a582c4ef1505) (w 0x2c262d78b07918e 0x1732585c4e10316 0x16ba586c58f0846 0x13bc587c8b10e3a))) (q (q (w 0x1c6c5714b11960a 0x1a0445486410d2a 0x13840c586cb0d0a 0x2c4e485855895c7) (w 0x241c2ab4b159306 0x24342da4b178b9a 0x2bb626e8aec921b 0xcaa4cbc1b3132d)) (q (w 0x180c2cb4b198726 0x2c761e188349637 0x2c7e18486a90d61 0x48402986330c75) (w 0x114a590c0fb01fe 0x4bc0694b238262 0x2c9e11881c0964b 0x1192594c0270195))))) (q (q (q (q (w 0x12e41874b2b94fa 0x2cb63008593095a 0x96a597c17703b1 0x8445974b318326) (w 0x2cce1c68366965f 0x1a6259ac8bf0b5d 0x9943f04b378c82 0x39259cc27704fa)) (q (w 0x4dc1634b3b8262 0x9b414880f0967b 0x272c1654b3f84ea 0x2d0645b81c09397) (w 0x165a5a1c23114dd 0x17dc2e04b458bc2 0x17842ec4b478802 0x2d2e3348a6e9693))) (q (q (w 0x29ba5a6c66714dd 0x1ba42404b4f8452 0x2d461fc85c08dd3 0x9625a9c4e50ab1) (w 0x2bc1658b55924e 0x12942af4b57827e 0xc1c2404b598702 0x2d7601582fe96b7)) (q (w 0x296a544c18b1511 0x169c2e64a5b870a 0x2d8605b826696bf 0x71a5b1c0b901c9) (w 0x88c16441c782fa 0xac41334b65856e 0x2da6318805096cf 0x2d7423946398c72)))) (q (q (q (w 0xc1c2434b5d94f2 0x2db65aa8ac896d7 0x9a25b7c2810589 0x1b8c2da4b71817e) (w 0x5e413b846716e7 0xb1a5bac26904ce 0x35c36d8b779516 0x2de612f8257014e)) (q (w 0x26c06b861716ed 0x2a2c55582c681af 0x9642c186db0c3a 0x2de40c4817b01ae) (w 0x1a743448adb15ce 0x35e38a872111de 0xb2c2b08141070d 0x163c29389d896f3))) (q (q (w 0x2dee0cf826893b3 0x275a527c493149d 0x275e249858d0a4e 0xadc53988ed090d) (w 0x127c4ee48ed8a4e 0x12644b44b7d89c2 0x1a2412b4b7f8702 0x2e0e47789f89703)) (q (w 0x2e1612f8a4d04b1 0x2e1e2958525122d 0x2e2626c85a10b5d 0x2e2e24d85290abd) (w 0x2e3615b82b9122d 0x5e45c7c09904bd 0x2e46178899f075a 0x6240bd82510c29)))))))) (q (q (q (q (q (q (q (w 0x62c0dd4b938c76 0x2e5e1188b958942 0x62c236897f161d 0x2b8e2508ae29733) (w 0x16b25cdc4db0d61 0x276c2da4b9d8b0a 0x13840c5898893b7 0x2e7e52382569313)) (q (w 0x198c3408ba1926a 0x2e8e270818b13ca 0x185436d809b04b1 0x1b6a5d2c63b0c3a) (w 0x97c12b8ba7814e 0x2eae15c8ba49753 0x165a5d6c22913b5 0xcc0724baf8bda))) (q (q (w 0x2ece30089129763 0x2ed611781450595 0x1ac25dbc4a90b31 0x16c42d7835307be) (w 0x2eee2d185b09773 0x17ac2cb4bbd87be 0x2f062f48594977f 0xeb25e1c8bd0cc5)) (q (w 0xf8448b4bc58172 0x2740548614978f 0x2a62708b2a813b 0x280a54dca9b0b9d) (w 0x23c5808457079e 0xca40108045011a 0x2c0630083930646 0xfc2595c27704c9)))) (q (q (q (w 0x173c1e48353098e 0x260a5e4c5b113f2 0x4c416b4bcb8dc6 0x2f3e0a182ca979b) (w 0x2f462d084df0b5d 0x262a4fac4a713e9 0x2f4e16982d1024e 0x2f560ad814b00ed)) (q (w 0x11ca5ebc18b08d9 0x60430b4bd9894e 0x2f762c4846897b7 0x27c12c4bdf84ae) (w 0x64c36d861517c3 0x178c4a64be38302 0x3fc1e580ea97cb 0xf2e09380e481d7))) (q (q (w 0xbaa5f3c5430bb1 0x16ba350c6110d42 0x13bc37d8be98b0e 0xfbc5cd4beb8322) (w 0x25cc30b85af07c6 0x27c0568587049e 0x2e6e144825f04ae 0x1ac45ddc3e31775)) (q (w 0x2fbe4ef894a97db 0x16ba22fc45d08bd 0x96a5f8c5a109b6 0x2fce0c582510136) (w 0x9925fac5f105a1 0x214c4c74bf78336 0x237e42988de931f 0x9f45fcc2310589))))) (q (q (q (q (w 0x23bc51185d097f7 0x2df438a837d0706 0x2a6c292852b0b5e 0x167c2c784e1093e) (w 0x2ffe015800697fb 0x27ba3c2c7850685 0x9ec4044c018b3e 0xecc3d44c038512)) (q (w 0x301e3d387ab180b 0x1732604c0210605 0x124c2938969087a 0x1c74320871511de) (w 0x10e421f8b16887b 0x2c5e09580d2887f 0x302e52d85530995 0x1da4606c3b30ecd))) (q (q (w 0xedc4364c0f8eca 0x2172609c3c11823 0x3056609885f0776 0x124c2414c0f981e) (w 0x22e460cc45b182f 0x307629387151837 0x98a60fc52710c5 0x163460e4c21855a)) (q (w 0x180c4324c238b5a 0x180c43f4c258ff6 0x180c44e4c278ffe 0x16345274c298bda) (w 0x13842cf8c22949f 0x116c24984669847 0x1762616c4e11857 0x29644414c2f8a7e)))) (q (q (q (w 0x1fec2fc886894b3 0x1ff430188729863 0x180430288049867 0x202c2f48804986b) (w 0x17d44044c379852 0x17e444d4c39900a 0xb3a61ccc390c06 0x30b261dc29117aa)) (q (w 0x1f1261ec4e11796 0x1f5261fc7fb045a 0x2192620c7d30bc2 0x2272621c8690bea) (w 0x252a622c89b0bc2 0x17d443f4c478502 0xa641374c499106 0x313614b82669897))) (q (q (w 0x2c52627c5210ab9 0x14bc2e74c5189c2 0x1bfa297c58d056e 0x138424985591836) (w 0x260a629c58d0a4e 0x2c3c6164c5589d2 0x5e41344c5789c2 0x316e58b827498b3)) (q (w 0x1f1a374c6e90aad 0x1e3262ec789054e 0x167c2e64c5f94ca 0xb8417288ae98c3) (w 0x31965f88bb898c7 0x251624a845b1289 0x30aa633c277059d 0x1f8a634c19109ca)))))) (q (q (q (q (q (w 0x2c5c1374c6b8772 0x2d72637c29318db 0x123c2a4833b099a 0x31a449b896896bb) (w 0x13a44464c7189ca 0x31d627e85be98e7 0xd9a63bc3b90f51 0x30c0034095812a)) (q (w 0x108c2108b1e98f3 0x214041855c963f 0x31ee1dc88748107 0x31f613a812b167d) (w 0x25c1b3810501e1 0x7bc0f381f104de 0x15e02b802b003e 0x7be22d849508cd))) (q (q (w 0xb2263fc4e11731 0x240034c818d2e 0x15562aa8c0a9907 0xd0a605cc6b0fb5) (w 0x64c2344c8590b6 0xa642e04c8785ca 0x322e37185b29913 0x16fa646c3db01f5)) (q (w 0x29a42e04c8f8a02 0x324e00680b29923 0x6ea64ac1d104e5 0x32663788c978cd2) (w 0x95a59dc0331675 0xf3c21a4c9b8cce 0x24c62fa8930993b 0x126c64fc2310375)))) (q (q (q (w 0x328e0bb81b49943 0xd0a652ca410231 0x1f0c1a14ca790a6 0x2b0e2808ac29953) (w 0x309a5ecc50317b1 0x2b0c4c64c27986a 0x8fe153823e931b 0x1c321eec5a707b9)) (q (w 0x12e4580470d8506 0x276624989d89603 0x18625c5c2211715 0x213456e46198e6a) (w 0x2b7e42c8ade95bb 0x1a82655c29b1475 0x126c4c446a185b2 0x2c7e1b78b1e9313))) (q (q (w 0x288a538c36f14e1 0x1634484436f86de 0x288e1b58a5a9213 0x318a52dc371170d) (w 0x9f463f4b8785b2 0x24e6252893898c7 0x23b25abc27b16ad 0xdac2aa48ed8b1a)) (q (w 0x91c037824c8aab 0x146419d851e848f 0x146616d8b1e849b 0x2e8a28fc1871271) (w 0x9f45cc49398942 0x10f62c6843c963f 0x134a5ccc4cf04e9 0x2e8e0e884fb0a6a))))) (q (q (q (q (w 0x9ba63fc0ef022d 0x27144e14cad8536 0x32c60ce8006995f 0x51a659c173000d) (w 0x5ec30b465b8cb6 0x18142cb4cb58312 0x32e625c8598996f 0x1a626c0b71899)) (q (w 0x32f605d8cbb8362 0x97c12b8ba718c9 0x32fe13e8681117a 0x16c427683df122d) (w 0x33062cf8bf11306 0x13b4661c3e70b69 0x2ea613e8ba8998b 0x331e01a80a701b9))) (q (q (w 0x332613e80d70b61 0x205c3a3888d0f5a 0x1a4a665c76b108a 0x16fa5c1cac91706) (w 0x133c1364ccd89f2 0x3346077826e999f 0x70a669c4f708e9 0x82c2e64cd58cd2)) (q (w 0x61c49f45d18ba2 0x1b6c5dc4cd789de 0x336e171851e99b3 0x29f266ec4090b81) (w 0x19a40df4cdf8a4e 0x8cc1108a7099c3 0x8ce05686da8443 0x97c12b822f1516)))) (q (q (q (w 0x338e13d82cb058e 0x96248ac33b1229 0x339634088bd12e6 0x339e44785e91111) (w 0x228444085ef1131 0x202c2f587fe99d3 0x33b62bf85ae99d7 0x33be2df83630b81)) (q (w 0x4e44aa4cf18bc2 0x1b40694cf38146 0x33de270846c99eb 0x33e644484a31061) (w 0x33e425084a51059 0x1ec424987ae99f3 0x12844484cfb8f5a 0x126c4444cfd892e))) (q (q (w 0x33ee67d8cfd110e 0x1e8267ec27d1879 0x33fe3d58c7798ee 0x1a460ff850d0d21) (w 0x340628a85010685 0x1ff2681c3b90fe9 0x21bc438887919fa 0x341643b88730fc6)) (q (w 0x341e3d5823110fd 0x1b4a684c38116f9 0x289a369c1990a26 0x8c43cd4d0b8536) (w 0x12c41884d0d8fd6 0x1142687c32b064a 0x33f43ce4d118806 0x1ed43d887b70f5e))))))) (q (q (q (q (q (q (w 0x227a67ec79b0f5a 0x344e445889909c2 0x1faa68ac40d06cd 0x3142514c7b11452) (w 0x1b7c34a4d178a4e 0x346613e84a117f2 0x11268dc0ab0ee1 0x337c5444d1d811e)) (q (w 0x1b842334d1f8942 0x1f8a690c71b0b12 0x240c5fd4d238b1e 0x12c419549038b3e) (w 0x22c438d89ac9a4b 0x33da693c6851152 0x34a6250818d05d2 0x34ae443818b0fd1))) (q (q (w 0x30aa4d9c9b301b9 0x149c4504cdf99be 0x22fc4a54d2d9126 0x2432697c28116de) (w 0x29f2698c28107ca 0x29f62728c690926 0x17dc66e4d33845a 0xde41ba848e99bb)) (q (w 0x34de06380069a6b 0x78269cc8bf1305 0x216a69dc2250306 0xde42cf8d3d8bbe) (w 0x9f44c14d3f86ee 0x350e183883e9a83 0x99a6a2c15705a5 0x2c0a594c2651652)))) (q (q (q (w 0x321c0594d47818a 0xddc1bc85de990f 0x352e1128bce9a93 0x6ea6a6ca5d000d) (w 0x2ada6a7c183044a 0xa7c2e14ab784f6 0x60c12f4d518812 0x293652686ca9aa7)) (q (w 0x16626aac29910ad 0xa045884d578966 0x356e14a8af29ab3 0x20fa6aec4ad0b31) (w 0x213c30088430772 0x32e44124d5f90a6 0x165c429884f1abe 0x12a469a484f90a6))) (q (q (w 0x1a5c3328b949a6b 0x34ea6b0c2c51abf 0xb12275c27909d6 0x248e13c892314c6) (w 0xc8c4a082f50089 0x358e578870e9283 0x32ca6b2c2b116c1 0x2c0c6b3c2650182)) (q (w 0x35ae0bc89ca9ad3 0x6d26b6c1730351 0x35b46b7cd3517ee 0x1d41328267004e) (w 0x23a624888e89ae3 0x358e6b1828d1ae1 0x99413380271ad9 0x2bce03a8d6f15e6))))) (q (q (q (q (w 0x12c40de831b1049 0x19a4370848f08da 0x16bc57f87210e36 0x8c41ba83791a7e) (w 0x2bcc13b8d630ff2 0x61c42784e50942 0x2bcc6aa8d35108e 0x35bc14a87c29adf)) (q (w 0x352442d4d6f95e6 0x358c3fc82311a2e 0x212c24d8af304ee 0x216a68bc84f1ade) (w 0xfa429388430bd6 0x22f432085b50ab2 0x352642786950d32 0x19042ac85271a79))) (q (q (w 0x20ec1f685b50e3a 0x3524473876311fa 0xa543c287c309d2 0xde468b8847052e) (w 0xcf419f8377066e 0x358c3fc82310b2e 0x212c24d8af304ee 0x2bcc6aa884f1ade)) (q (w 0x16942d38a228f87 0x174c58682b70572 0x126c293855f107e 0x178442d880f0e7e) (w 0x1a64320869311de 0x4fc42782310596 0x1f7c13d85f71086 0xcf419f87850f86)))) (q (q (q (w 0x165c2fc87f9066e 0x34d45ca88469077 0x1a5c332883b1096 0x4fc118827b0596) (w 0x17dc2fc88430ff2 0x1f0c3ef8597109e 0xcdc19e833f0f0a 0x2e6c69082569077)) (q (w 0x12840c584e11a4e 0x213c407873f06d2 0x1e1441d88570512 0x1f7c19b833d067e) (w 0x19946504a238f86 0x288c4238d351096 0xf6c5104af3909e 0x210c2f5845110b6))) (q (q (w 0x1c6c1658131027e 0xddc5798d178d2e 0x215c144859706e6 0xcf419f87851076) (w 0x1f7c4278231066e 0xddc68b4af38f86 0x215c144859706e6 0xcf419f87851076)) (q (w 0x1f7c4278231066e 0x350c4124d178f86 0x212c2cc84b7090e 0x149c2c68d219a6a) (w 0x211c69a884b0936 0x345c376884f1446 0x350e65a86b09a2f 0x22f46728bbb013e)))))) (q (q (q (q (q (w 0x243434a84d909ce 0x210c1f4813f0596 0x2bcc68b885b0bd6 0x203c39f83690462) (w 0x215c1448597109e 0xcf419f87851076 0x2bce3e187df066e 0x212c2938b0d107d)) (q (w 0x213c51188471a6a 0x288438a88ef0b3e 0xa24302884307d2 0xcdc19e833f0f0a) (w 0x2bcc3fc85ed10b6 0x1f7c41d88570b2e 0x278412e43378f86 0xcfe1dc8824867b))) (q (q (w 0x30f4425883b8962 0x12dc19f4a23909e 0x211c0c58a2295e7 0x1814421859915e6) (w 0x288e3e187df0b2e 0x212c24885271a41 0x2e544238d350b32 0x1c5439088b90cd2)) (q (w 0x56422883db1442 0x288c3fc860b0462 0x213c2a6837306ee 0x163c2e383370b2e) (w 0x288e3e187df0b52 0xcfa68bcaf30b31 0x1c05a80e50082 0x211c629884b0362)))) (q (q (q (w 0x210c16782171a2e 0x9f43fc860502ae 0x165c4278a2304ee 0xcfe19b87c30fbe) (w 0xa7c136883b1945 0x215c2fb85991086 0xcdc2cb8075067e 0x1d61bb83791a7a)) (q (w 0x332219fc2b30b89 0x215c42d87f91a7e 0xda42fb85eb0c0a 0x1d8c2cb880f0e7e) (w 0xde63e187df00ea 0xee457989411049 0x1c41b983791086 0x210a038c07506ea))) (q (q (w 0x138442b85f70776 0x165c4278071108e 0x1c82038c0750ec6 0x1d8a1bac5ad192e) (w 0x35a1bcc0750776 0x1fe469f85ad04fa 0x17ac302885710b6 0x1c41bc88430bee)) (q (w 0x165c407873f06d2 0x1f0c3ef80750ec6 0x109c1db83f080e3 0x211c69a884b1542) (w 0x2e244c1835309c2 0x1a4c34a88ef117a 0xddc22881310596 0x3cc407836906e6))))) (q (q (q (q (w 0x17ac42d83db066e 0x1fe413e884f0462 0x210c2fb88570c0a 0x34fc3e187df0b2e) (w 0x165c42185f710ae 0xeec03880750ec6 0x1c641f80750ec6 0x3c203ac23304bd)) (q (w 0x2040e040d781e6 0xcde06a8b168467 0x214a1b4c0d518d9 0x55c167407180e2) (w 0xdde0c181ba86e7 0xa0c47343798452 0x1d8e27485ae8e7f 0x1f0e27383ef0b69))) (q (q (w 0x9c57888e51ad9 0x139c2da47df84ca 0x203e2738cc28ff3 0x2c52038c0710f49) (w 0x187a3d2c22d09d2 0xb2a30fc09b014e 0x20ee0a28825846a 0x171241fc2791149)) (q (w 0x17dc2cb4843853a 0x212e14985be908f 0x24443c9484f8bf2 0x9dc13e827b113e) (w 0x226428585c490a7 0x1e1242bc89f0fa2 0x216e20783f90816 0x1e5420683fb1595)))) (q (q (q (w 0x1a7c35c48a590d2 0x1e4c207889e8d3f 0xbc41d6494190ce 0x160c13e8b0a9447) (w 0x2a5c1654af38afe 0x103c3c44a978b06 0x1f141cd8ca89987 0xd7c43b851109fa)) (q (w 0x5e42548a7908ee 0x21c2654c86f0306 0x33262c7858d176e 0x332c390818b1701) (w 0x16a42bf85830b62 0x62c4374b8184fa 0x2ba2665c58304ae 0x2fc44098743107a))) (q (q (w 0x22a434b871b10de 0x2e041f383df1996 0x9f42c780d51992 0x1f1a5c0c58f10ea) (w 0x9dc13c85c51a02 0x32a2680c07110ee 0x8c46808a970316 0x21c443b896710e6)) (q (w 0x2e0443a81430736 0x32a62c6858f0782 0x1aec3198cc700a5 0x3fc222834b0712) (w 0x8bc32686570db2 0x2a5c34382250462 0x17241e2814304b6 0x160c051827b16da))))))))) (q (q (q (q (q (q (q (q (w 0xb2c0db80dc8697 0x1a1c454864d0d2e 0x28c13d834b04b2 0x21da1a5c1430b06) (w 0x32a41ed834b1986 0xf0442e8b810b1e 0x2d54473434b8b1e 0xe262c180a304f6)) (q (w 0x17262c18c9b0385 0x20c235dc3c310c9 0x1f425aac9670962 0x2db613b8279155a) (w 0x24425c0c9c51685 0xf0c2e4885d04ee 0x1e240c588290076 0xe2443784910962))) (q (q (w 0x17dc118890f0b26 0xd2c2c7886d10e6 0x163454e887112ce 0x326e2c788770b1e) (w 0x20a2574c3e115d1 0x21b42c7887314a2 0x326c1a5858f15e6 0x2e2456c8ae89953)) (q (w 0x22a434b871b1442 0x9f42bf858314c2 0x1c6c6a04ae99936 0x2e444b588a909aa) (w 0x2ba43c4885d0806 0x12c452888730712 0x1d0c41e882910de 0x163c654886d1026)))) (q (q (q (w 0x21c464d827d0696 0x21c21a5c58f0b1a 0x2172574c58f0b1a 0x2bcc4394b918786) (w 0x32a459388889953 0x163c66586850c4a 0x33e401d8c9b04fa 0x12a4256834b0626)) (q (w 0x163c2c688710b32 0x1121a5c58f10ea 0x1c433e4b27811a 0x326e25084668cfb) (w 0x20c2654c72510e5 0x2e4441446bb8d76 0x330e2c787fc9723 0x33843734cc78696))) (q (q (w 0x62c2c084e108ce 0x33266648a9c9997 0x21da670caa31051 0x354663858f18de) (w 0x332c01d8ce0998f 0x1634438886f0942 0x331e2c78cc9198e 0x21c20b8c17104ad)) (q (w 0x16346638c331952 0x163c43a834b0b1e 0x32a625887a08697 0xd2e1a5858f0f51) (w 0x331e1e083c31055 0x33261fc840b194d 0x1f42665c29f1221 0x1e45454d01853a))))) (q (q (q (q (w 0x11ac16f83ac9a2f 0x1e5c0778c849a43 0x178462085010a2a 0x34d62d485c10b8a) (w 0x34f667884110f2d 0x34fe0388a2d0685 0x31044fd85d90fa9 0x34d41e98d3d1a7e)) (q (w 0x9e413d826f04da 0x9dc51385a904ee 0x1e1428087789a6b 0x33bc2df8cdd07ea) (w 0xf4c1a14cdd8b82 0x27b44514d3d80e2 0x1e5413e877c93db 0xbe41d64d3f9806))) (q (q (w 0x1eea6aac0c31a93 0x358e4ac8809050e 0x7e41b280270231 0x1384233436580be) (w 0xa1c4514d6d8316 0x14046424d6f8faa 0x225413e88029ae3 0x22d645a82569ae7)) (q (w 0x5326bac50712d5 0x1c403b414d80e2 0x25c6038897080ef 0x1c2a465c0711195) (w 0x1c44c8470b80e2 0x8ee038823a9323 0xd0a37bc0710ded 0x1c4368434380e2)))) (q (q (q (w 0x265e03889968da3 0x30ea5eac07117a9 0x1c43484c3b80e2 0x1c60388a388d23) (w 0x2ee24f7c57f13dd 0x2f3c26c8695117a 0x20c465a8231134e 0x15fc411873d101a)) (q (w 0x35de1d384789473 0x1e626bcc3db0889 0x2252502ca05143a 0x16443e64d7b8b22) (w 0x35ec43b4d7d8f8e 0x21bc2c888869af7 0x21f42c8886c9aff 0x1ebc2c887a89b03))) (q (q (w 0x22442c888729b07 0x128c24b882e9b0b 0x1e8424a87ae9b0f 0xf1451c44959b0e) (w 0x1a5434082590136 0x160c0a18bcf152e 0x157a51cc2310a9a 0x2a563428641152a)) (q (w 0x362641783bd10e1 0x362e6c18af31afd 0x363641785911051 0x363e3c485910f1d) (w 0x200a6c8c3db0759 0x2f3a6c9c7fd0b22 0x160c5854d95845a 0x17844344d978afe)))))) (q (q (q (q (q (w 0x164443c4d9990d6 0x36761a58d9b912e 0x12c46ce85e11af5 0x16443fe4d9f8b32) (w 0x36862d48d7304fa 0x360c6bf8b0b1b09 0x17b46d0857f0b06 0x12dc25884b91b3a)) (q (w 0x31b26bfcd9f0b32 0x33d44b84c6d84ee 0x17842f5888299eb 0x36744e388a29b3b) (w 0x36761e28836938f 0x367e1a589c71afe 0x17846d0c3c51069 0x35fc1a589c71b3e))) (q (q (w 0x368e1a58d9c9b3f 0x36962068d55000d 0x369e4478bb71b35 0x368a6d4c89d1616) (w 0xf144184da39afe 0xf143d04a399472 0x2edc6c94a399472 0x30dc3ce8b0b1002)) (q (w 0x15fc2c18c6d1472 0x17a46cf8d7f0696 0x28e606a8da30bda 0x181430089ed1b51) (w 0x15fc2c187b7110a 0x28e46cf85a90696 0x7045e18cec9b47 0x21ec6c08a7909aa)))) (q (q (q (w 0x5e42bf85831616 0x21fc252827d0b92 0x1eac683882b0076 0x17b42f485eb19d6) (w 0x35fc6cf8a391b46 0x17b44424a398696 0x33ae6758d7f8c0a 0x2b1a6cfc48b0bb1)) (q (w 0x368e2e0850107fa 0x36a644284090f2d 0x32a44188d971059 0x36ae25884ad106a) (w 0x31b25e9cbd30bb1 0x28e42cb4c6d81aa 0x35ec6c58d849473 0xd2c51c88a09b17))) (q (q (w 0x36be1cd88de9b5b 0x329a6d8c4ab12d6 0x2f9444c4db38736 0x2afc5b68a9697cb) (w 0x237c288889907f2 0x267c4b58bd902f2 0x36d640384ab05e2 0x14046dbccd1194d)) (q (w 0x9e42e287d10a2a 0x2a5c3c9894104ee 0x16a451c82310712 0x36d44bc8be50286) (w 0x21d40a185911126 0x28e412988071102 0x28e43d98dad073e 0x9ec4a08b6c8713))))) (q (q (q (q (w 0x178c4cd4db58b52 0x36ee1e288329b73 0xe261c48a391102 0x25ac0bc84d51611) (w 0x15fc2c184ab133e 0x36f62c888749613 0x2c265848dbf9126 0x1c17980c30759)) (q (w 0xf6c3c98d0b1b83 0x1c6c3e885b113de 0x95c54b88a9044a 0x15fc2c18b0912f2) (w 0x9f40a18a3904a6 0x201c440889f1b76 0xeb21c4c3891472 0xe243d94dbb85e6))) (q (q (w 0x28b465343899472 0x1e4c3e8841107fa 0x9ec13c8b6d1b87 0xf044334dc584ee) (w 0xe2451c88811b8f 0x22b452288de8713 0xedc43a4dc98bca 0x37246e6c8671b97)) (q (w 0x373e1c48dad1472 0x22646e8c39b131d 0x1a1445884670942 0x214c456825709aa) (w 0x17026e9c5810b06 0x18945cb4dd584ee 0x2ac12d8685172f 0x160c4458dd310ce)))) (q (q (q (w 0x17941298dcf12f2 0x1ecc40383891b5a 0x10b44c74dd79472 0x224c29d85d70ae6) (w 0x37662f28491092e 0x376e29d84af0ae5 0x377623384d51b7e 0x375c44c83931bb2)) (q (w 0x22c41e188330b02 0x219c055825b0d0a 0x36b42f2888b1ba6 0x373c4bc8389100e) (w 0x160c1298a390f66 0x10141fa8ca69b9f 0x144c27f8db29baf 0x378617e8cba9bbf))) (q (q (w 0xcaa6f1c30d13e9 0xb7c49283ad01c6 0x13542d9846b07b6 0x124424b88931bb6) (w 0xe4c3d985810afe 0x219c2c083931bba 0x37761de887481c7 0x222c5848de59066)) (q (w 0x28e4433827d1b2e 0x285c00f8d1c9bcf 0xcac1918311133e 0x37941788393096a) (w 0x379268ec86701aa 0x22a4458871b01c6 0x222c4bc82570d0a 0x379c44c8ce91a3a))))))) (q (q (q (q (q (q (w 0x36b4129834b0b06 0x9f43d98389086e 0x28e44038dcf113e 0x95a071ca391b96) (w 0xfe4653434b9a4e 0x9b21c4c5c119de 0x25ac3e881f183e2 0x267c2558277050e)) (q (w 0x10346aa4b099612 0x35561dd88749a3b 0x379e51c8dcf9102 0x35b211fc23f12e1) (w 0x143c2de4d6d8b02 0xd0a6f5c40b1bd3 0x10146f44ded85ee 0x11641c880769bd3))) (q (q (w 0x329c465886707fe 0x2f9c2ed8541085e 0x29142c888930bb2 0x28e443a85f31472) (w 0x379c6d68a391b96 0xfe464240e381c6 0x9ba465c40b0723 0x143c1a14a39853e)) (q (w 0x22926d6c39b09fa 0xd0a42dc39f10b6 0xfec6534de781de 0xff42088ca69bdf) (w 0x1fec13e88689be3 0x37d62f38bd29be7 0x329a6fbc501194d 0x2a4c1754df98a82)))) (q (q (q (w 0x145420885c49527 0x28b407783431bf7 0x1dcc3ab8dfd9472 0x9ec13e82790ea6) (w 0x32d26ffc75b04ee 0x96412b8a8b0142 0x1a643428bf91076 0x163c3b34e018b06)) (q (w 0x38c702c7751c07 0x1dd42c6876c9c0f 0x2ba65748d9a9c13 0x38c6ff4d9b976e) (w 0x382e4fb89709bff 0x1f1c706c0b9081e 0x1ff413d82790f12 0x38343ea4e0f84ee))) (q (q (w 0x202c13d82790f2e 0x163c7074e0d84ee 0x95412d4e0d9c1a 0x11a437386890cd2) (w 0x1664258882905c6 0x1ff411885810b06 0x55443984a10316 0x9e43c487c712e2)) (q (w 0x1ea43fe886f04f6 0x34d43ea425590ba 0x9542c7880b04f2 0x366c2fa8dff1c1a) (w 0xcc5b1878884ab 0x2a5c2e48131027e 0x21cc43782310316 0x34d63d4886d0ffa))))) (q (q (q (q (w 0x4fc0198b630f2d 0x62c54b85c90262 0x221444e888f0462 0x34d42c7880b0f6e) (w 0x38025b1c5990922 0x204c439886f172e 0x21b43fe8743107a 0x2e5e2c7885d0f52)) (q (w 0x37fe34286251729 0x8c40c58e0184ae 0x202c3db889d111e 0x381c2c18b63172e) (w 0x2ba42fa8d9b04aa 0x256e4ad875a84ab 0x62c17184a312f9 0x160c434888d106a))) (q (q (w 0x35743054b638b02 0x9562cb8ae904aa 0x9525cbccc31015 0x18043924cc3908e) (w 0x366e2c788769abb 0x21ba703c9ed04fa 0x21dc3d48bb71b2e 0x18042c78ae910e6)) (q (w 0x383612a8cc31c0e 0x271c44e8d971b4d 0x10dc7038e0d0f6e 0x2e5c12a86011986) (w 0x2d40d542558b2e 0x7446f88b6d13ee 0x90c02c870703fe 0x1f44685850b12e2)))) (q (q (q (w 0x9dc13d82790f26 0x128c53a41ab84a6 0x9e449587d094eb 0x160453a492b84ee) (w 0x2db654e88a094eb 0x4fc54b425584aa 0x365c3b54a9784f6 0x1d543b9895b0ede)) (q (w 0xee43af495b81c6 0x8c45ac4cc38ece 0x381e25281ba9b4f 0x1ed2706cb130b5d) (w 0x5540724b6396c6 0x384e02180769c23 0x39270ac0d100ed 0x386605a8e17807e))) (q (q (w 0x386e42e83b9104d 0x38761d983bf1051 0x2c2c43f4e1f9c36 0x301c70f887b1c43) (w 0x2d8e2bf858316c6 0x25f2603c5e91225 0x367a4bec5810b06 0x367e2cc82550bc2)) (q (w 0x2d4711c03f1c21 0x34fc6b18cab132e 0x21ec71088829c4b 0x15fc2c18dab0772) (w 0x1e826d5c4ad0952 0x34d46d587ab0772 0x12c42488e2516c6 0x12a42568d9f12b6)))))) (q (q (q (q (q (w 0x340c3fe495b8b32 0x2a5269ac7ff16c7 0x2a561188381094a 0x367e3b385910ed9) (w 0xe6c2ef80d10865 0x1a143208da70a42 0x36ae6c080e31b3e 0xeb46c782fd1955)) (q (w 0x7026c7c3db07d2 0x1a7433482cb1676 0x8c46c785b10e42 0x15fc1c08aff1afa) (w 0x160c6d582590132 0x12dc6c6849104fa 0x367c2cc84b31b0a 0x12dc70f8d8101c6))) (q (q (w 0x165a59dcd810b32 0x2cec6c58d7d8bd2 0x360c6c98b451af6 0x9545df825512b6) (w 0x1f4417a89a292b7 0x1354274847315ae 0x9f4454871b0b5e 0xbd465d49a38afe)) (q (w 0x268c12b817908ee 0x329a4d1c58304fa 0x382c3e84b3b885a 0x1a6bdc27704f2) (w 0x37c44fb8d81816a 0x1f446858a2d12e2 0x38046c1c27704f2 0x222c07187710b06)))) (q (q (q (w 0x25e41188a970f26 0x220444c8a9784a6 0x382a6c2c5e50bc6 0x219c05c8d8b8536) (w 0x13bc1ed83e50fa2 0x27bc2d785b10f26 0x95c67488a90e36 0x361444f827d15e6)) (q (w 0x15fc2c1888b12f2 0x38c3b885c704a6 0x160c509825693df 0x361613e8af38462) (w 0x2bca6c6cddf08f1 0x36c444c8833094a 0x363e6df8dc50bc6 0x227c3078b091bc5))) (q (q (w 0x364e4ad8dbf04aa 0x363c0bc8de108ed 0x95440389ef1b26 0x363e21b895b1b7e) (w 0x363c6c9c3b310cd 0x363e4ad87b310ea 0x12ac6cfc3b91065 0x1ecc4f788751b1e)) (q (w 0x256c6df8255100e 0x36ae6c687d09b1f 0x36146f081790306 0x36fc5848833094a) (w 0x37161da88329b0b 0x361443388751346 0x12ac6e249a39b7e 0x361443389a39346))))) (q (q (q (q (w 0x220467485e5113e 0x9542e389ef1b1e 0x36fc43a88070f66 0x144423c49ef92b6) (w 0x23540bc87d11b1f 0x226454a84a515e6 0x20cc18689f51bc2 0x214c6df85831b62)) (q (w 0x27740bc8942952b 0x8c4252838115e6 0xc344fa8de11132 0x2a5444f8b091066) (w 0x364c6df857f10a6 0x1040d2494390ea 0xbc449d8d751632 0x129c4fa81b1061a))) (q (q (w 0x372444f8d851132 0x36fc071877104a6 0x2a563d989431102 0x29165228df90bb1) (w 0x250c4408dbf1bd2 0x141427b8b3a95e7 0xe4c3858ddb08ae 0x22644fa830d0366)) (q (w 0x219c579889f1346 0x1dc44a18881152a 0x21d46df87b301c6 0x36fc54b8be49287) (w 0x1e4a4d1c7b31286 0x291254ac27b1b06 0x12242ec4a458716 0x20cc52283250656)))) (q (q (q (w 0x172416f82e30066 0x219c11884a112fa 0x38c3b88a951ba6 0x37645078dda8913) (w 0x29d444c88330726 0x95c34288b10912 0x22046e98867152a 0x1dc42c085831346)) (q (w 0x25e44458dbf01c6 0x122612987b31286 0x9f46cb894d1131 0x250c4458489113e) (w 0x1ecc12a8dbf13de 0x234212ac95b100e 0x2f12244c24302aa 0xa742df45c9881e))) (q (q (w 0x17a42f5887e91a3 0x256e0aa80769287 0x25f628984ff194d 0x329a4d1c0b51599) (w 0x329a4f7c50509ee 0x283e3e8850d09f6 0x1f1a522cd9b1145 0x58437b8d6f0b1e)) (q (w 0x38c7028287132e 0x29d62f685f9148a 0x21bc6b684e11795 0x2c3a54ac8790f52) (w 0x223c3db8d6d09c2 0x16642488a950b1e 0x17e45228bb70afe 0x30ca522c5ed14ea)))))))) (q (q (q (q (q (q (q (w 0xafc5228c290b1e 0x163444a4a4584aa 0x29145744a759146 0x21ca522c2550bda) (w 0x165a54ac89d0b1e 0x53c03b4a45948a 0x29145b64a9782c2 0x2bce0d08478959b)) (q (w 0x5844cb4b0985fa 0x2f2e01f89969677 0x2f9665d80bd01ca 0x1dc2614c9df0b5d) (w 0x291443380e317ca 0x38c3b882551676 0xecc43a4b3b948a 0x29144408a4517cb))) (q (q (w 0x95456685f31676 0x2f4a59dca451b7e 0x9545668b3b0526 0x2a765228a9c959b) (w 0x1e4c45483ed1491 0x2f405a825d10ce 0x3940c184e90132 0x2f2c3e887b31132)) (q (w 0x34465d867d1322 0x38c3b8857f0b06 0x9dc16b8acd113e 0x2cec12a8a4505a6) (w 0x160c5f38a968b07 0x1dc412a8a9d1142 0x36fc59d80e3148a 0x12244b840e3948a)))) (q (q (q (w 0xcfe207833e84ab 0x12263e982a70f29 0x160e0718d230fe1 0x29163cb858f0f11) (w 0x2926435858f10b9 0x16642cb84ad0c15 0x2b3657887d4953b 0xb259dc27b04bd)) (q (w 0x89454642fb85f6 0x13bc2c4834a951b 0x128c5e5c27d1ab2 0x37442e24bd38306) (w 0x2f9e20789110c1a 0x8c45168cc910ad 0x348e3e8889f0596 0x35045e884e90a61))) (q (q (w 0x22a4477871b18c2 0x1bf436d86fb0cfe 0xae40a286210c3a 0x8945738b6f0596) (w 0x2f4466c45318306 0x2d762548b5c8dfb 0x173266cc93517bd 0x2baa6b6c5d10d5e)) (q (w 0x1abe3578ae7116e 0x2bae3d483b30f4d 0x1a6bac6e308d9 0xa541324d838176) (w 0x365e13b82669b0b 0xac4e44d9b816e 0x2f665ec850305fe 0x1ed26d8c05d0231))))) (q (q (q (q (w 0x1ee26dfc79b04fa 0x25664ac87ef0502 0x342c6e2cd811949 0x1d603a82569b93) (w 0x2cf26e8c29d0f71 0xf40dc4b3d8572 0x93c1288a769ba7 0x23545e8825f14ef)) (q (w 0xa745564dd98306 0x377e65a80749bb7 0x3786099813d0c39 0x99a6f1c22f1515) (w 0x37c614c8de99b06 0xb126fcc2250595 0x44a700c279044a 0x9e469d4e0587fa))) (q (q (w 0x38862088c849a77 0x37f2712c0810cb5 0x28bc1a14dfd8566 0x38a60a4810e9c4f) (w 0x196a715c29b1b91 0xb141638e2d845e 0x38c603c89709c5f 0x347a719c1d109a5)) (q (w 0x8c4495888b11ba 0x9dc0d588990c1a 0x84465148dd9126 0x2352651c26d1257) (w 0x1a5447786811302 0x38d614f8ca29a3f 0x8941628d1f0d25 0x38de14e8ca29a3f)))) (q (q (q (w 0x8ec34881d1194d 0x46407680ef081a 0xa6c003805b021e 0x38dc3e446919a16) (w 0xa0c6cd87929c73 0x38ee14a87d29b37 0x169e2d285a71719 0x9a24adc14912b5)) (q (w 0x360c1344e3d8176 0x1f8c13d87889c7f 0x390e1b78aa09c83 0x391644e8c690fa9) (w 0x1a6fcc2791bf1 0x12d449d4e47807e 0x9440178c929c93 0x23540e1825f049e))) (q (q (w 0x1eca649c2250306 0xa7c5f348dd91ba 0x37e46808d2297cf 0x161c5504d018b52) (w 0x5e425a82571132 0xe6c46f8d7708e6 0x1a82691c2f1075a 0x2b4127834f869e)) (q (w 0x97c12b8469013e 0x222c4bc845b1512 0x1d3463d88331a46 0x21d421188670fda) (w 0x20cc691888a9c97 0x1fb4725849d092e 0x348e43a842310ce 0x37e2725c4b512d5)))))) (q (q (q (q (q (w 0xf7c27a8917028a 0x167c51085af07ce 0xec20a2cb3d15ce 0x19a423fcc9308fe) (w 0x1c5439081ad0d12 0x393462381449c9b 0x14b444c86910fa2 0x20744288c611542)) (q (w 0x108c43387b30e9a 0x5163c987ed0b3e 0xbc441983070761 0x116c24b84689c9b) (w 0xb7c726888b12f2 0x191451083db075a 0x1c9c3968935117a 0x11fc3e846458846))) (q (q (w 0x1a440d686810cca 0x51434986950d2e 0x219c3d9881d0f26 0x2a8444c8c610fda) (w 0x289a0a2c4230b3e 0x26454687d1053a 0x8bc5c9447f8fda 0x391a348c25f04b2)) (q (w 0x32aa396c9711a16 0x3925c9c9711c46 0x2f944334e239c8e 0x393e13c8d529c9b) (w 0x23bc34089351a45 0x4fc68086930d2a 0x2f9c3f6879311ba 0x39341cf847d11e2)))) (q (q (q (w 0x19140a248dd8f66 0x9f43d9839f01aa 0x392c44541458fda 0x260c623889909aa) (w 0x1a5447788bd1542 0x25c43e88df90d26 0x4c40aa8c7b1066 0x21d421180f3028a)) (q (w 0x1fb413e87b30b3e 0x5e47248978828b 0x1a245508ce31132 0x1c5439088ef0d3a) (w 0x4fc1dc8c011066 0x1fb413e81450f26 0x1ecc3a6881d10a2 0x5162cf88750846))) (q (q (w 0x191617884b50645 0x338e22d84971609 0x22641bd86451116 0x1b8436c8aa1088a) (w 0x1c5438d871f11de 0x392c44c4d238b3e 0x16d444584d509d2 0x31ec4198d23188e)) (q (w 0x1e4c3e8813f07d2 0x99c6268277052a 0x108c46e889f028a 0x11f418887b310ea) (w 0x2cf434841459c9a 0x1a5434482cb15ce 0xfa46008ce50e42 0x4fc13d847f113e))))) (q (q (q (q (w 0x1ecc3f68793000e 0x2f4428881d0e9a 0x51404c80bf0172 0x9dc65141459c9a) (w 0x5160a2880688ff 0xb2a348c3e919c9 0x2b9c6f082c71bc6 0x377c1288be091bb)) (q (w 0x348e13d88dd17c3 0x22026efc29504cd 0x3b47144145828a 0x38a61fd83429bc7) (w 0x1d2440c88491a45 0x348a728c6890d3a 0x1a7441c87411022 0x204c6914e538d12))) (q (q (w 0x1dda72ac83d0e86 0x254c7004e57852e 0x1bea72cc2790306 0x1a5434088bd0dfa) (w 0x14c60c1859f0a62 0x214429880091975 0x14c6449874d103a 0x25c45168def13ed)) (q (w 0x342c0038d1d0536 0x108c29887d10172 0x182444f885310ea 0x1322298c7ed17ce) (w 0xadc545824f009a 0x8940c18d1f11aa 0x19bc340867504f6 0x18342a68856809b)))) (q (q (q (w 0xa7451683891992 0x21445f0804d0fa2 0x1a042d4874d103a 0x9ec09f8d010d2a) (w 0x13643a84230fda 0x182634e86891a45 0x9ec600860d8e42 0x1bf4026889e8dfb)) (q (w 0x1fb472685310f26 0x1ecc3a6881d10a2 0xf641ce404d828a 0x9940ba82730a63) (w 0x26aa139cdf10532 0xac1d6891503b2 0xa540d981b1000e 0x99c14c8269189a))) (q (q (w 0x224c0268e4d017e 0xd0a026c807028a 0x13444041458736 0x214e1dc87be809b) (w 0x39543c448578f8e 0x1f8a48ac6890d3a 0x1f1a5f3c7e10766 0x2bc5468def9c6e)) (q (w 0x1e2442e8e41027e 0xe141a485a69be3 0x15642af85d3161a 0x8c472987090e5e) (w 0x20e462187870a4e 0x37c41d987411022 0x38d45f384910b52 0x21c21a4c5970b32))))))) (q (q (q (q (q (q (w 0xd242d3c8630766 0x16642588e1e8693 0xd26575804d0692 0x314a5f3c60b0b2d) (w 0x279c70f4c438462 0x1342cc804d0692 0x279e1188d088693 0x4fc651829f0f11)) (q (w 0x369c384869d0596 0x383c41482310a4e 0x165c2fa887110e6 0x172423785c49a13) (w 0xee43c04df1881e 0x9dc13d8df11c83 0x37c614f8df09ca7 0x2f842af83851515))) (q (q (w 0x23bc34086410ba6 0xb2c34986950d32 0x8c429385d3827e 0x208c4188781101a) (w 0x37c41dc882f0e7a 0x12f468484911ca6 0x34262cb85f50b32 0x8c42938a7d1bdd)) (q (w 0x17d4438886f10e6 0x174c3c64def8b2e 0x8c44228747102e 0x27c460c45d38a4e) (w 0x149c2e9818b1942 0x5b468b89808ba7 0x3941e58be104ae 0x1a5404c80330d02)))) (q (q (q (w 0xb2c4aa89cb0e5e 0x34ac3c7813f1ca2 0x174c3a488191092 0x95a1e5c4230462) (w 0x1a5447786811302 0x37e22e9c2c70d26 0xa743e7822514fe 0x28a43c8813f1946)) (q (w 0x37bc71a847f0796 0x12dc2cb85f50922 0x306a1e5c5991a12 0x3744651447f8a4e) (w 0x11fc37f855909ca 0x1fac2938d0d0922 0x1fa460584b70fce 0xf2c2cc85970bea))) (q (q (w 0x2e4c28f87c68797 0x147e05c85c905be 0x29c403a8a8b0ba5 0xe429584e30d02) (w 0x135c2af85610d2a 0x1b9c38482cb1396 0x147c3c48915027e 0x20a40c582310702)) (q (w 0x204c43788731c1e 0x1664248883d0e86 0xd0a28fc5970bea 0x17141cd835f199e) (w 0x3c248ac40f0b92 0x3c613780d10736 0x24524c0c277122a 0xee44164915853e))))) (q (q (q (q (w 0x4fc6af82ca9837 0x8c44c08c1b1c82 0x2edc2cc84b10a3e 0x3c24c0c04d122a) (w 0xee45aa40f1853a 0x12c45db851f1302 0x1341a485990796 0x16646358af48a3f)) (q (w 0xd241e5851f08fa 0x38dc3cc43cb809a 0x1ec423f86dd18d2 0x17d467f84b70f5a) (w 0x1ebc02685990b2e 0x32a228fc3cb0f36 0x1343d485990772 0x1da1e5c3cb0a3e))) (q (q (w 0x80c0e5801f1c22 0x1c02d80d103fe 0x1f1c05c8d0b0536 0x167c37e8bd30f12) (w 0x1d0c409886f1052 0x25a28fc877107a 0x80c4b8801f02aa 0x2564685800700b6)) (q (w 0x391c4b8498184ee 0x1d3c643883496ab 0x16241278251103e 0x22f446a825f17d6) (w 0x6ec3318681126a 0x62c06a8853044a 0x25c45aa88d290a7 0x306c4c088531a16)))) (q (q (q (w 0x1664248839f01e6 0x208c40686fc90a7 0x39041dc88350e7a 0x31dc605851f10a6) (w 0x32e42b8856f0ad2 0x16641e5860b0966 0xd2602683490b2e 0x1fd21e5c3b30ff9)) (q (w 0x38dc3dd451f877e 0x200c23f86dd18d2 0x1f5c69a84b71002 0x16642cb85a91872) (w 0x2a4223fc349009a 0x1eec1fc840b145a 0x15be1cd8a908ad3 0x15c62cc84b11a05))) (q (q (w 0xd24026847f0ffa 0x214e05c8b9288ff 0x2d8a469c3b90ff9 0x11fc2cb860b1972) (w 0x9ca1a4c04d0692 0x26061a4847f91e6 0x1f1c5aac45b1621 0x21dc3d4887110de)) (q (w 0x20d25c9c8770b3e 0x2d543df4c0b8772 0x306c1dc87a1105e 0x9dc5c98c0b0b3e) (w 0x166424880bf04ce 0x387c05f8267052a 0x2a7430584b30972 0xd242cc85971302)))))) (q (q (q (q (q (w 0x38cc1a14349809a 0x25b41fc840b0a96 0x260614e8511155a 0x32845aac9f1090d) (w 0x217c4c087c90306 0x12f42938307076a 0x166424885f510fa 0x1eac2d485971892)) (q (w 0xed442f49819056 0x22d25c9c86d1056 0x34ea45ac5870b0a 0x26ac33181c50cea) (w 0x302e11884e5172a 0x245460580f10f91 0x26045db887b1726 0x16a42cb8c4910da))) (q (q (w 0x1eac3ff87e5009a 0x29f471c40f18692 0x12dc43e887b0a4e 0x16643f280f10962) (w 0x16a42cb8c490462 0xd243d587ff009a 0x214c42f40f188fe 0x1824378894490a7)) (q (w 0xed43e488530f16 0x12cc43d818b1796 0x1342cb85990c16 0x167c3a288151082) (w 0x3c444187e50ffe 0x21b41a487ab093a 0x27a41a4887d1056 0x196a429c0f1009a)))) (q (q (q (w 0xadc34e82cb00fa 0x24fc69787210572 0x167c1128c4709de 0x13454e8852922b) (w 0x2fc6ef485381e2 0x1f241da885f1303 0x21ec436845b1ab2 0x2f9c43e882b0966)) (q (w 0x166454e89e90922 0x3c4441859f10a6 0x1341a487ab0ffe 0x3c605e8006809b) (w 0x2a821a4c5271a65 0x22e447784830b0a 0xbd40d089a290a7 0x2e4e0c8825e9347))) (q (q (w 0x1f546fc88c118d1 0x2f9e098815512e2 0x221443583b310f1 0x1344504c0b809a) (w 0x1341dc88849837 0x22745f3888e9893 0x312441b8cb9096e 0x202c2cc87f101ca)) (q (w 0x2f9e60580b9009a 0x21e444283b9106d 0xc842e44c49809a 0x21e45f38c4913d2) (w 0x306c60585990f6e 0x21e22e4c04d112e 0x1a825f3c8370772 0x30ac234824f09c6))))) (q (q (q (q (w 0x27c340893504ae 0x272c4aa8695001a 0x8c422d818b0596 0x32e425b889d111e) (w 0x4fc13d8c490626 0x1d4444b85c90f2e 0x221440587b7073e 0x306c60585990922)) (q (w 0x2f9a006c04d0fe2 0x306c2cc800d0962 0x1f52006c04d110a 0xa5c3cb45c9852a) (w 0x116c2778b7507d2 0x2a7414a88970faa 0x23cc248888f1146 0x99c450859911fa))) (q (q (w 0x134442800d017e 0xba4234400d9816 0x2dd628888d0809b 0x368a605c2791a3d) (w 0x16fa60dc8d10a2a 0x21432d4c4988e2 0x33fe0778e04990f 0x2dba684c35308d9)) (q (w 0x12744194d17844a 0x3802699c8931a3f 0xc02531c27914c6 0x230c5104301804a) (w 0x9fc16248c38506 0x4f41644da3844a 0x1044d14dd1845e 0x70455a803c9347)))) (q (q (q (w 0x1360c6804c9bdf 0x19bc35881c909d5 0x1b6c29585250cea 0x248c34a80b1049e) (w 0x8c47008e5914c6 0x6844d783429247 0x2ab41fe841100b6 0x259c3f549af853e)) (q (w 0x26bc0034df18fd2 0x13e456349af9a16 0x170467785bf07fa 0x221c2cf8b0a9c0b) (w 0x2822707c8951ae6 0x2ec5774a0986f6 0x244a708c26704ca 0x149c4294e358bea))) (q (q (w 0x4fc14182c690a7 0x38e625b896a9c6f 0x9b468e81d10685 0x342c14d839b000e) (w 0x16b43718bd69a3b 0x2352723c4e10942 0x13e41a14e5184f2 0x39562938a7c9ca7)) (q (w 0x294a67fc29f19fd 0x294e24f84e50702 0x18ec30e8be300e9 0x396e0e881fe97c7) (w 0x252a720ce410f11 0x394a72ec8cf118e 0xfb43c54e538a12 0x3986472899e9cbf)))))))))) (q (q (q (q (q (q (q (q (q (w 0x1c05d81a304c5 0x5e42364e6397ee 0x365c05b87969ccb 0x2dc6104e678506) (w 0xd361a68d089843 0x1eca684c6db04ad 0x7d41384e6992f2 0x14041a180ef022e)) (q (w 0x1712735c5c50a2a 0x161c12e4e6d8a2a 0x77c27586389cdf 0x1b6c72886850cf2) (w 0x8b415b82b91516 0x3460744eb8306 0x39c635182ea981f 0x2f1a702c29f1c09))) (q (q (w 0x1c6c5108ad91712 0x1b2c4aa88a90282 0x2f1e13e859f0156 0x339412c83e11579) (w 0x1c6c5104e738d02 0x2e9448b88a907c2 0x1364739869515b6 0x39d613e80ab09ce)) (q (w 0x1a743448adb1749 0x62473a8d410e42 0x1ad273bcbc702f6 0x18ec1a984c707c2) (w 0x2b6c6a08a21026a 0x1c6c2e782c715ce 0x19fc45488ef0d2e 0x1c1a73cc27d0b3e)))) (q (q (q (w 0xd0a121c9710486 0x10ec043470799a2 0x2f4426380550b9a 0x22f45108bb907ce) (w 0x1a5434c89a711de 0x2b6c11780370d26 0x97c31a8a8b014e 0x1562cf81431752)) (q (w 0x1712043c02b114d 0x8a45ca4e7b8a1e 0x39fe28a8a909cfb 0x23c2740c4e714b5) (w 0x1d643efc2990fbe 0x3a0e0b9826491e3 0x205a742cb2f04d9 0x3a1e16e82d908d6))) (q (q (w 0x18e2744c1c504d9 0x3cc06546398016 0x3a366858a649d17 0x39ea747c7770f32) (w 0x3a343ab44118822 0xa0c3a982811b2e 0xa5c6b382669cf7 0x1e3465587ca9d23)) (q (w 0x23ae47582669d27 0xa041418e8f1b2d 0x241614a89049d1f 0x1e4a74ac3c10ee5) (w 0x1e4a746c7d11d1a 0x9417f4e9794ca 0x12cc23d89b70406 0x29943ca40258a0e))))) (q (q (q (q (w 0xafc1cf8c0e85ff 0x66c23a4e998b8e 0x3a760a0863a9d37 0x1e6274fcaf10fa1) (w 0xa543ab4ea195e2 0x343c1ca80769d47 0x1c3df82df035e 0x2ec06f83b5074a)) (q (w 0x16c438d86c50132 0x37e3e380d107da 0x38ea752c7df0ee5 0x3a440654e3b8532) (w 0x32e1328267004e 0x7840e4802f15c9 0x61c576817d037a 0xf418e83a495cb))) (q (q (w 0x3a9e0178a8b0c5e 0x6a425e802b1a1d 0x1c2c0d988e31d53 0x6f401980e5089a) (w 0x5cc0bc87210cd2 0x166424885970c02 0x116c24b8a829d57 0x61c2728cde9d5b)) (q (w 0x20d4494888d1d5f 0x6c444a87b5076a 0x124443b80071136 0x165c2cc80bb0c02) (w 0x3ac613282690532 0x9b2759c2990f69 0x6cc75448a7914e 0x7c072844d0e16)))) (q (q (q (w 0x180400380bb0346 0x3aa62cb859902e6 0x3ad66c1817504d9 0x10475bc3b50fb5) (w 0x3aee2938b149d73 0x6c46514ebd89d2 0x124c6284ebf800e 0x13a43ab4ec18a4e)) (q (w 0x18042cb4ec3920a 0x3b1e4238e989d8b 0x1202764c3e10b61 0x2362765c2db05ba) (w 0xa0462a48d98506 0x3b3624e87b298ab 0x253e157894f1bd1 0x33da65eccbd04d1))) (q (q (w 0x21cc17188d90dc6 0xed46f4c86f0f12 0xa5c6f44ecf816e 0x13845878cf69da3) (w 0xed47684b0f85c6 0x12442cf8ecf04ce 0x180425e8cbd02f2 0x3a6418985990b2e)) (q (w 0x13bc0c38d749d9f 0x2edc44a4d75988e 0xed44384ed1908e 0x338667088749da7) (w 0x3b563d98ca90b31 0x3b5e4498929105d 0x12f276cc8e51979 0x3b6e2cc85970c02)))))) (q (q (q (q (q (w 0x382a76eca510fd5 0x2d4a705cd0b1b02 0x7c0724edf845a 0x6c438581a91dc3) (w 0x24143cc4ee38366 0x3b963d886d709d2 0xc0a587c49f161d 0x310c3b5430392a2)) (q (w 0x310e3b9876f0eda 0x126c2938ec31629 0x1db4761ce7b0462 0x3a9a773c7730ede) (w 0xb2c0e08ab5027a 0x19a43628aa91a2e 0x1c8438d88ef0d3a 0x124446c83ed0e2a))) (q (q (w 0x345e112859f0b32 0x89468b8ebd0f21 0x37a68bc5990922 0x37e74c859f120a) (w 0x345c06f89050ef1 0x345e76980b70132 0x226c1188eb11c75 0x3b9c13b82611a2e)) (q (w 0x2fdc0034d179d32 0x345e77380bb1a2e 0x1ddc58a822d01bd 0x3a3c2938ee50932) (w 0x1ed43d887af016e 0xc4c76d8d170eaa 0xa543e540df9d32 0x149c7608b1509d2)))) (q (q (q (w 0xa543e74d178462 0x345c444845b1622 0x32cc1324ea78b3e 0x32cc5954ea79d4e) (w 0x19a43178dee9d63 0x14ac39080851bc2 0xfb446c89dd121a 0x1e3c11884e118a2)) (q (w 0x1d244248891110e 0x3a9e2cf8eb11d4e 0x3abc0b98d850fa5 0x225444680070462) (w 0x236a6c2cea71136 0x2ec6c248db8462 0x33ec06f8c43016e 0x1ddc1f68c229b0b))) (q (q (w 0x1ec43d787ad016e 0x36166c287550f6a 0x2c5448284e90f7d 0x126c29387810506) (w 0x20c43d080b70462 0x24a476b875f106a 0x1f3a06fc0df1b0a 0x222422d8b1115e2)) (q (w 0x2bc62cf82771a2e 0x13842d782951d55 0x2bc444888870462 0x9dc1348e990b3e) (w 0x38ea578ccfb04ce 0x225444682311d5e 0x99c6218af11136 0x1eb2578ccfb01be))))) (q (q (q (q (w 0x1ed43d887af187a 0x9dc134817915e2 0x9a447280df04ce 0x1c8446c40df81be) (w 0x282a578c59f0c12 0x1c0ac8a0b8082 0x20b4578878d1a16 0x13a43e5886f076a)) (q (w 0x205c422827d162a 0x310c62987e70e8e 0x345e74c82310a4e 0x28fe3c88a3f0edd) (w 0xed441880411955 0x56451f80e51a0a 0x2bc45e587910f9e 0x206c3f588891452))) (q (q (w 0x345c3b7874b109a 0x37c74c85c7057e 0x97a51fc59f19f6 0x13844f08d270746) (w 0x34ac6b98c631c1e 0x28fc3f48891110e 0xe8e67d80df057e 0x28fe60c89f11729)) (q (w 0x345e44682310a4e 0xe8c3f7889b112a 0x30746a043a381be 0x1ec43d787ad0dae) (w 0x37c1d1879b0f6a 0x1efc1da87c68747 0x383e14d8ca29b0b 0x204c3a18af10f11)))) (q (q (q (w 0x1e02753c7e3107a 0x208c406873d15e2 0x383c7538eb7076a 0x8c458a84e91b0a) (w 0x1f8a6c2c5270936 0x12dc6c2827d1d6e 0x36161d180df0b32 0x8940c18a1304bd)) (q (w 0x20c41da88729d4f 0xe8c6c28599096e 0x3a9c68587cc9b0b 0x3a9e04c80b5000e) (w 0x31540c18cd50e41 0x101c08c4cd58462 0x335439687cc9d57 0x56475380e50066))) (q (q (w 0x35cc2cc878f0922 0x20643f4889115e2 0x36143b687491092 0x37e06f82bf1d32) (w 0x196a396c3b510ed 0x2b9c5fc82cb0572 0x1cb441a4d858462 0x37c396c599096e)) (q (w 0xed43d440df8746 0x166425b8ea78f42 0x236206fc3a301be 0xe8e14188e7117e) (w 0x99a3d2c2810f49 0x1f2c14b8d0b18be 0xa5c47b4c5f8f1a 0x317c48287791d63))))))) (q (q (q (q (q (q (w 0x1e3470787ca9da7 0x167c1d1823118a6 0x3b9e24d85270f4a 0x2f1c0c4817b1ce9) (w 0x2c5415b82b902f7 0x1e0c3bf827d1206 0xe8c118877b0e66 0x383c3dc47838b3e)) (q (w 0x2f1e24d85270f4a 0x208c406873d02f5 0x2c5415b82b90786 0x24a45e3827d1206) (w 0x1e947698ee70f06 0x8c42cf8c530746 0x2ca20bdc5270936 0x1e0e3e98e3b15f2))) (q (q (w 0x22325e3c49b1d5d 0xe7c3c18bc70e5a 0x24a458e472d81aa 0x5ec39687ef1a2e) (w 0x2ca20bdc0df0462 0x3562396caf9052a 0x33ec444878388b6 0x345e75887909653)) (q (w 0xec543872111b2 0x2ca44948831093a 0xe7c39687cf044a 0x2b72396c59f01aa) (w 0xae456d85b107c2 0x1c6c26d84ed056e 0x22a46938e790d2e 0x33ec4448a2904be)))) (q (q (q (w 0x167c40d884d0e96 0x2a1e3f5827d0156 0x24a46acc3c31061 0x5ec44d872d150e) (w 0x5cc57e417b81be 0xa5c396c26504ce 0x2e247394a878f1e 0xf0c4174e0f917a)) (q (w 0x35cc57188871252 0x167c1d18a870fd2 0x212440c88951122 0x37c15f817b0e92) (w 0x1e6424c87a482f7 0x1eb449489050f42 0x16bc38a88b91832 0x149c2cf8ee51d1e))) (q (q (w 0x2eac5394ae38f62 0x1c5439088ef0d12 0x64c0c082350446 0x1eb467e8b151a82) (w 0x171c15f8cfb0dae 0x167c3d1879f0e6a 0x1ebc3d885270f6a 0x1e825d5cdbf0f36)) (q (w 0x2b8c5d589290786 0x37c0bd87b50f5e 0x337c0bc8b2a81bf 0x38420bdc4e11d82) (w 0x47c7174ae3852a 0x992595cae7058e 0x32c44f54bab9d42 0x70257ecd0b15fa))))) (q (q (q (q (w 0x2d56018802f16aa 0x241e5548907155d 0x273601b803b1399 0x39da125c1cb0495) (w 0x2abe11882b70572 0x255434a81891ce5 0x26ca0c4c27d0596 0x5060a08adb006e)) (q (w 0x2b2a526ca4d14c1 0xed43b34cb199a2 0x3b8a67ecaa30ebe 0x247c1308e2f852a) (w 0x33f4739ccbd176e 0xa46878eb699fb 0x3ae44ee80e506f6 0x1f8c00384e10942))) (q (q (w 0x1d645db870b0fce 0x3a640d981b119fa 0xa6118859f01be 0x16c45c483e11719) (w 0x167c6c28695117a 0x8cc1654cfd95e2 0x442119c6950cc6 0x2643ab83db00b6)) (q (w 0x22f47078c550b62 0x383e004875d0b3e 0x12943b589290ebd 0x198c1198b951ceb) (w 0x1dc07680071c1e 0x8c421b8cfd00f2 0x1d745788753029a 0x8cc49c8e749c1f)))) (q (q (q (w 0x243445e865b0102 0x383c1f584e715b2 0x167c21b875d15e2 0x20615c82b70462) (w 0xb6440b84a118c5 0xfac273890c8467 0x8cc5788cfd0cb6 0x2edc068807700f2)) (q (w 0x10dc0d981b10102 0xa415c82b70462 0x2af2014c0df1d32 0x1a0445e82571712) (w 0x32e06587588103 0x2af63f38c4d0f19 0x7042b0831f0079 0x1c743348641156a))) (q (q (w 0xc7e27085ad0e42 0x1c042658935038d 0x296c54f845d0dfe 0x18ec3368231171a) (w 0x1dfa0e3c2b70572 0x71a265c7d9189a 0x128418f83eb07c2 0x18bc55e84e10996)) (q (w 0x6cc03b80791516 0xe7c0658bb701a2 0xa0414182310b3e 0x37c014827704fa) (w 0x22f446c87328053 0x7040728663016a 0x1dc38584a1007e 0x6cc0d88747000e)))))) (q (q (q (q (q (w 0xbc3988bb701a2 0x167c06f8e990052 0x2ae453c40298462 0x13842a7876b0197) (w 0x19942e7898309aa 0x1a5434b88ef117a 0x8c42cf82c50d26 0x1d5c57c87528997)) (q (w 0x9f414082830eb2 0xdbc43744cb8996 0x1f2c71888170e8e 0x13842a780cb0f1a) (w 0x260c5c4852b09aa 0x27e462a88d915b2 0x23bc45e86650b9e 0xb1434986950d2e))) (q (q (w 0x70252dc2310b3e 0x2aac042865b005e 0x19a432082c90ac2 0x1c8438e88ef0d3a) (w 0x8c454d852b0e2a 0x2af254fc59f0b5a 0x1de255ac4e1176e 0x329255cc77b1c22)) (q (w 0x268c3ed4c639a16 0x1c25084a5157a 0x360463183db153e 0x56462687b91a16) (w 0xa041418ab51572 0x132c52d827704fa 0x37c74c84370052 0x1ddc36d86828053)))) (q (q (q (w 0x39405d80b50f36 0x2403c803f1516 0x6c400380770e16 0x1cd42cf80d10366) (w 0x2edc76744cb8f3e 0x18624d1c79b1daa 0x97c1d282230036 0x1a5434486c5058a)) (q (w 0x1c8438d813d0266 0x230c672824f04a2 0x2bc1f6868311b2 0x196a099c27d0b3e) (w 0xb1c295811f046a 0x1a742e789f9058a 0x167c38a872111de 0x260c5db86d68c33))) (q (q (w 0x268c13e81330c32 0xa439a87550996 0xa606f8e99086e 0x241c2508bb71089) (w 0x37c01487a30462 0x36c0e040298b3e 0x1a7416586690942 0x8c42cf85af0e42)) (q (w 0x99c0d88a6481b7 0x4ce3f3878d052e 0x4ca06dc4e101b5 0x167c1d18133976e) (w 0x9c65d44cb81b6 0x186613b8d9704ca 0xfac173809d0749 0x158401b89cd0c76))))) (q (q (q (q (w 0x1b8432081c102fa 0x1c6c38e86690d8a 0x71a04ec4a10e42 0x2b642d683e11c62) (w 0x1ce44ac877b013a 0x10dc25086190fb2 0x167c1d182311d32 0x4cc14082b9056e)) (q (w 0x4ca0e3c59f0746 0x167c1d181c709c2 0x4ce01480df0996 0x32c0e3cc5f0fcd) (w 0x260c2a784d509c2 0x22f433285cf18aa 0x1a4c34a869711de 0x167c1d18231058a))) (q (q (w 0x18666578b428997 0x18643c08cab0f7d 0x2a8c0bc80271d26 0x27230cc26504ce) (w 0x1c8434e82c9026a 0x2cdc164409d8462 0x245c1c381350ac2 0x1ae439c82311c62)) (q (w 0xf841e187d90c26 0x14ac04e8ad90b5a 0x1f9c2508a9b0a4a 0x1f6439c89590ef6) (w 0x8c474c84370c32 0xa0413b859f0746 0x13840e3409d8996 0xa042cf83a3013a)))) (q (q (q (w 0xa40998bb70996 0xb74232409d81be 0x1d1c557413385b2 0x36c5db827d0466) (w 0x1d1c6a140db84fa 0x62c26a8a790466 0x260c1f0825102f2 0x339453086cb15b2)) (q (w 0x149434a8681117a 0x2ac06d890317f6 0x167c06f809d04fa 0x9f4365409d8052) (w 0x11d40bc819f0fba 0x31542ae87c109aa 0x1a2445e8641108a 0x1c9c39584910942))) (q (q (w 0xdc455489070e5e 0x167c118809d06d6 0xedc3d4409d8052 0x1f3a014c029013a) (w 0xb8c6ba809d95c6 0x2a8c44484911062 0x1a06dcbb70b32 0x6c406880771c32)) (q (w 0x2cac4fc41c78366 0x1c5439088ef0d3a 0x132e14d8c628593 0x2bc43c88159038d) (w 0x3a643b780db0fd6 0x206c426874b0f62 0x71e5518d5881b7 0x36c2aec3b710e5)))))))) (q (q (q (q (q (q (q (w 0x3aa2014c0df0052 0x39cc3f740db9ab6 0x186674c802901be 0x39469180b50f29) (w 0x199401f86810d2e 0x1c2c00380770cc6 0x6c444680d1172a 0x207c3a78bb70366)) (q (w 0x3a643e0c23110aa 0x1ed406f87730c32 0x2c7230cc0291136 0x19940e048c39546) (w 0x27360c381ba9347 0x128434b86650462 0xa446180de94b7 0x4d456840298c32))) (q (q (w 0x185c2958c8101bf 0x162412785cf009a 0x24d45f9825b0b0e 0x198c33288ef0d02) (w 0x128405582310cc2 0x3b1474c404d8316 0x2bf43e640298052 0x6744f546198f1e)) (q (w 0x298633181be9187 0x121a532cb2d1601 0x2f4453b4a9b9932 0x29de13e8e5914c6) (w 0x162438d86e108d1 0x2a7e2cf81710b62 0x2b6c57384290c39 0x1c84477869d13f2)))) (q (q (q (w 0xedc41444298e2a 0x3b1c0144ab58786 0x2ae620489608053 0x240648082991891) (w 0x18246c2803913c9 0x2af6118869d0cd2 0x9dc13d827919b9 0xacc2e14ad18bee)) (q (w 0x14542e14afd8812 0x333c28d4b1d880a 0x17041fa8aa69657 0xa744688b1d0a02) (w 0x28141168cf29893 0x2ae462487770f32 0x1dcc73d864e9893 0x138460e89829903))) (q (q (w 0x2e9406f8824983b 0x4d474e48258db6 0x32660388474974b 0x1ecc445823102f5) (w 0x11f467d88990fda 0x2bbc3bc417b8052 0x99c5b082650176 0xa0c14082771cf6)) (q (w 0xa40bd889e95df 0x3296014889e82f7 0x1e943f689050fa1 0x1ecc29380290936) (w 0x5ec01488990052 0x2dea0bdc029113e 0x32be3f687d11d1a 0x2a2c1f6862f063d))))) (q (q (q (q (w 0xb2c15c8085190e 0x14ac390869d058a 0x167c628898313ba 0x1284428874d0462) (w 0x222c68987711b36 0xa474c84370fda 0xa041418cae810b 0x1dc476c8892863f)) (q (w 0x3892643c0290fda 0x2aac0e08caf805e 0x5ec64380849557 0x372a042c0290f66) (w 0x2262042c0850052 0x21665280850052 0x2843588cb50101 0x2b640c483e10162))) (q (q (w 0x1a5445e8b891442 0x8c413e859f0596 0x17c6c081188103 0x1f440c1894682f7) (w 0x196c03e807912e2 0x214457887930102 0x3a6421b881d0e9a 0xadc13e859f0052)) (q (w 0x2aba0c4c2310572 0x9f440e874d10a2 0x1eca0c4c0290312 0x2aaa0c4c1890052) (w 0x1d343588081149a 0x2b642a783e1103a 0x19946a088d91442 0x14ac4778681117a)))) (q (q (q (w 0x1a5434b83710a4a 0x2fe448182310d26 0x167c0148e99086e 0xa40c487b304fa) (w 0x329401480851132 0x8b438b8c548103 0x16c75540858502 0x744003814d194e)) (q (w 0x342c668826d0396 0x9642c484828313 0x33440bd8ca68a9f 0xf6c0ac829b145e) (w 0x167c46c8a210f26 0x1c5e127882482f7 0x992412c4d50ab1 0x1f42481c2671d6a))) (q (q (w 0x8c46f749479bb6 0x2b5c28887d0949b 0x374a555c1790306 0xf6c4a34aaf8c5e) (w 0x4400583a50992 0x2aac55780010372 0x126c25088931116 0x182436480af149a)) (q (w 0x19e431288dd0c5e 0x19b440e8d230d0a 0x9ec165813d0c76 0x8c43b8847f0fda) (w 0x1d3415c82b710a2 0x21d401483b51066 0x39c64640018052 0x1f4414e826f155a)))))) (q (q (q (q (q (w 0x97c6f0818312f2 0x1a54329868117c2 0xadc13d80af0002 0x1fb4428874d103a) (w 0x6014877108fe 0x36040038db1194d 0x1f420e9c1d303aa 0x75613c8d7b147a)) (q (w 0x2c44fb84eb0fa1 0x1a543408b850132 0x1e454581d51b0a 0x9b40e281d300ee) (w 0x56414f80ed01de 0x43c984091472 0x1d3440e8e99086e 0x1dc423f87ed10a2))) (q (q (w 0x5436d40018052 0x196403a825901ee 0x4f416540758d12 0x1eca275c23503a7) (w 0x604080290002 0x284364c25104b1 0x28f601487708143 0x1ecc3f680af1cb1)) (q (w 0xa743e88a4d8052 0x2932555c0290532 0x2b141d24a4d88fe 0x25e4556851107b6) (w 0x1fb4057825f02f2 0x1a5434086c3129e 0x1ecc3e88231058a 0x2045558029149a)))) (q (q (q (w 0x1f444a787ec949b 0xa4526827b04fe 0x253e0008a3d0102 0xb1434b866506ed) (w 0x382c3e882790462 0x10246b2829f0fda 0x3a6451e87b30f26 0x253c04080010052)) (q (w 0xc061b08300949b 0x37ea1b0c5911289 0x332c7024aab8566 0x23b624d88ec958b) (w 0x33ca56cc49318e1 0x9e45464c7184f6 0xb7616e845e951b 0x214a03dc07b0c71))) (q (q (w 0x6445e5445f8b1a 0x214e2498cde8c73 0x62251fc0e3147d 0x1b402b41898536) (w 0x2de65e78b7880af 0x1ea5e5c1991b1d 0xa1c5f5407b805e 0x321e0c58d1897d7)) (q (w 0x15a5e3c229178d 0xa1c6ec40578672 0x253e2a6894e991b 0x1f4465383c71245) (w 0x1fb454c8e0b0822 0x3594204829f1116 0x207442887930942 0x3a6452687b30e9a))))) (q (q (q (q (w 0x153400080810052 0x1de2000c94f147a 0x21d21e3c29f053a 0x380c00049238b32) (w 0x32f40bc8de8929f 0x15fc1cf830d16ba 0x2ba467088770626 0x248a51ecc4d0a9a)) (q (w 0xc92491ca3d0922 0xe7c1394a3d9c26 0x163c2e38922949b 0x171c2c1894f0002) (w 0x42e38b6d0002 0x42c1894f149a 0xe8c54340018b8e 0x16342bf85c714ea))) (q (q (w 0x248e000854d0102 0x291414b88eb04c9 0x15fc43b81b10746 0x1534040858f0b8e) (w 0x163c3d489230002 0x2042c1854d0102 0x329a040c54d0b8e 0x102466884111532)) (q (w 0x312c19b80008747 0x76c59743378102 0xb2a2c7cccf0aff 0x23ae09c88e715a6) (w 0x1fb43d98a8d0fa1 0x253e2c180289247 0x2042e3829d1246 0x419b80a50272)))) (q (q (q (w 0x248c1b480009247 0x2403c8aba9247 0x32ec03b824f04a2 0x12844958211142a) (w 0x1fb43d9823112f2 0x222c428881d0e9a 0xa7c4b7826d0746 0xa43f687930156)) (q (w 0x20419b80011d32 0xcdc2e385831246 0x21440268b948747 0x222c118874d103a) (w 0x1ecc72c87d1155a 0xcdc3f680ab0746 0x1e4c204829f0002 0xa40408e991246))) (q (q (w 0x619b85c70b06 0x1363b78d5d0ee1 0x2ba45b68d5d1529 0xafc54e8b6c8103) (w 0x3a7c132433795d2 0x23ea1d1c7d1052a 0xc8c16f83a50132 0xed44198393096a)) (q (w 0xc443d98ce31116 0x444c8e991126 0x1b141f683a310ea 0x167c46c871b0dc2) (w 0xa43b8847f113e 0x6e41da803c9247 0x61c3178a6b009e 0x237411284ef19ae))))))) (q (q (q (q (q (q (w 0x248c76c87b31116 0x1c8434e867b0cd2 0x21443a6828311b2 0x21d423f889f0b3e) (w 0xe8e01487710746 0x1dc41d18c4d0f25 0xcda1d1c0290fda 0x171c4788e09009a)) (q (w 0x9cc19b404d8002 0x171c1cf804d0102 0xe8c2e385830002 0x101c1fb8ca6809b) (w 0xc424240819b8a 0x9ce65781c28063 0xcde15c8caf0371 0xe8e05d81a304d1))) (q (q (w 0x1dba23fc5270f49 0x11f42d48c431d86 0x1d5c7518a5c8c5f 0x1c6ab876b0f06) (w 0x3a8a46cc59f018e 0x1664259876b0f06 0x1d7c24e88d904ce 0x18be2cf862f1972)) (q (w 0x274a46cc49b08fd 0x23c63a988dd852e 0x1343b2862f0ee1 0x24143e2462f84a6) (w 0x8c462988d910c2 0x2ca2491c0bf10ca 0x285623e859f11b2 0x8c46288ddf0f95)))) (q (q (q (w 0x11f467d809d0a4e 0x29166ef87ce813b 0x248c1418a150139 0x23ec129804d0c5e) (w 0x18bc129804d1246 0x8c46298c5e813b 0x248c04e8a15148a 0x23ec129804d0c5e)) (q (w 0x18bc129804d1246 0x1e0e24b8782813b 0x1f443c188e51115 0x248e05f82691302) (w 0x116c23486e30b61 0x248c4334a15892e 0x18bc006809d1d8a 0x1342e382bf0b1a))) (q (q (w 0x32ea04ec59f04a6 0xc6467b462f818e 0x1b84317826902f2 0x1dac5be8c810e36) (w 0x2a8c3af8bb7094a 0x8c473d859f0b52 0x357454e49238ede 0x1d943b8876d1246)) (q (w 0x94c02685c7057e 0x6f2491c09d0b52 0x19a43708cf70636 0x32f4390871b02f2) (w 0x2a8c4ee85af104e 0x2184431823109c2 0x1664248859f10ca 0x65c12684d2948b))))) (q (q (q (q (w 0xffc00381750686 0x343c1d680410736 0x1c6c370846d05be 0x27742d7852106f6) (w 0x3b6c11884e118a2 0x12442cf85a91122 0x2fc13481790b32 0x2fc13482671c5e)) (q (w 0x29347178886949b 0x291405f826704d2 0x3b8c1344a4595de 0x219c4498981017e) (w 0x274129804d148a 0x23f44314a459246 0x23f44334a4d976e 0x94c0268a45149a))) (q (q (w 0x2db2522c923013a 0x2914006860b0b2e 0x248c2d485c7057e 0x3454e8ae8948b) (w 0x224a526c5c71d8a 0x9a44c088e51dc6 0x2db40064981817e 0x291452688671302)) (q (w 0xafc2d4809d1246 0x276129804d0b8e 0x18f6395863d149d 0x9a2491c09d1d49) (w 0x211c43480bf01b6 0x171c15f858d001a 0x9a4717860a81b7 0x2fc2cb88fd04ce)))) (q (q (q (w 0xafc4348a4d112a 0x27449180db0b8e 0x292206dc253009a 0x36c423800d11e6) (w 0x94c02685c7057e 0x23cc44f40db9246 0x27449180db10ce 0x307204ec253009a)) (q (w 0x2743aa40db8b1a 0x36c71787ae9247 0x1eb452687b10c16 0x165c133826911fa) (w 0x16a474787a7017e 0x248c04e85c7057e 0x1ed24c0c253009a 0x1344c087a711e6))) (q (q (w 0x1ecc491809d04a6 0x84072409d813a 0x70c18d85609247 0x24d4332864108da) (w 0x61c34a86970d32 0x13a42da431b89ca 0x17ec4c788ac9303 0x167c4f34a458736)) (q (w 0x49c06949e784fa 0xbe404a816e9493 0x45c08c800701da 0xa6c286840d00be) (w 0x1c1a04acd0b18f2 0x1d5c04a829b145e 0x1dac4f38bd30ede 0x1bf43a9859f057e)))))) (q (q (q (q (q (w 0x1da4398875d0ec2 0x2e545e18d40812b 0x1d4a286c23109c2 0x121c14d86f10c12) (w 0x1d5c3b383071946 0x1db43af852708fe 0x14343b58bb7096e 0x12443b0875d0e62)) (q (w 0x38c762876f0b32 0x12cc04a49e78eb2 0x279c4f4860b0ebe 0x171c15f85970b32) (w 0x16a407180290eca 0x277c6a040958eb2 0x128458584e10b12 0x2e324efc59f04fa))) (q (q (w 0x1c842af8bbb0706 0x136427386090e12 0x279e13e8231162a 0x1d7c4f4c4d51c71) (w 0xe46b58a78949b 0x350474084d5027a 0x18244f387211776 0x129415c823104fa)) (q (w 0x24fc1be807a94eb 0x13a40c18aff19aa 0x1294118859f04fa 0x2a2c07a82c2952b) (w 0x2f841128a6b03ca 0xa7412f87530eae 0x1a74344867b1996 0x16f426a8a890dce)))) (q (q (q (w 0x17043b0875d0e62 0x348a07ac76b1456 0x1d5c52d8d4f0cce 0x1dbc665829d0ea6) (w 0x1dac07a876d12ce 0x2b443b0875d0e62 0x1d942fb84010b82 0x51254ec0e30052)) (q (w 0x36b42de4abb89fa 0x164c2488a9d15a3 0xa43b285f70802 0x13544214a9d81c6) (w 0xd244298ad38eae 0x1dac515876f0462 0x17d46ea80f495df 0x38c014876515de))) (q (q (w 0x2bbe1dc876681eb 0x1dbc2fa895f1985 0x1d4c30486f1149e 0x1cc43b680f5081e) (w 0xa43b287610eba 0x1dac54e876901c6 0xc6c569856081eb 0x4fc30482cb0e12)) (q (w 0x8c43b0875d0e62 0x1da43b783810942 0x1c043448ba08637 0x171426a85610e12) (w 0xe0418d8753053e 0x1dbc25082310ed2 0x95c16f8bdc8637 0x1a5404c8681075a))))) (q (q (q (q (w 0x182416589550dce 0x6c46e04a4f827e 0xc6c3af8a4f0ea6 0x1d943b0875d0e62) (w 0x2a743b480e30052 0x259c3b784a10462 0xc6e3b58a2b01ea 0x1d4c6858c791cd5)) (q (w 0x9dc13c827b0eae 0x38c01487650636 0x1d5c14e8a2c8637 0x4fc13d82cb14b6) (w 0xfe420783430ea6 0x1dbc118831b0816 0x1d943b580f512ce 0x2a743b480e30052))) (q (q (w 0x2d64526855881eb 0x2a6420887068637 0xb2c09f8753053e 0x149c18d87090d3a) (w 0xa43b282310936 0x26bc3a9431b81c6 0x1d8613c827b0eae 0x1da418d8bb70ed9)) (q (w 0x1d8471a876f153a 0x32c3b6431b81ea 0x1d7c6d384a50a4e 0x1a6433286411c72) (w 0x13f409f82cb0d2e 0xfe420783430ea6 0x8c43b0831b0816 0x1da407a8e350ede)))) (q (q (q (w 0x38c0148765153a 0x1d543ac80950ee6 0x1343f04095813a 0x3b14432404d813a) (w 0x21a43d3818b13be 0x171c15f800d108e 0x2b1a07ac0e30052 0x3344003820d06ca)) (q (w 0x342c14d892b036a 0x1f143c38a2f02b2 0x149c46d87a513ce 0x218c248882710ca) (w 0x16644948bb30f4e 0x167c07a8861176e 0x3442388691be6 0x20e43a085c7057e))) (q (q (w 0x13407180291022 0xc541d8404d812a 0x2ff42e58715035a 0x1ce462885af13ba) (w 0x13842cf87dd0fb2 0x2e42018d8a81eb 0x3d44ac82830ef6 0x314c57a85830fc6)) (q (w 0x166468687eb0922 0x3d62d485c71d8a 0x1fba0d6c5c70b05 0x3407a8315908e) (w 0x1f9c2e382bf035a 0xc6e68e89aa81eb 0x1d8623e85cb9256 0x22a41b786971ba1))))))))) (q (q (q (q (q (q (q (q (w 0x2e6c4fc852f09da 0x1c843978a8917e2 0x9f407186090dce 0x18343c849af8b3e) (w 0x27761ed84030b62 0x1ec43c187610f9d 0x167c13e80e3183a 0xafc0068ec501ea)) (q (w 0x13407a80e30b8e 0x385a3b0c09d012a 0x1c2c03b8a2b817a 0x3440d881b3000e) (w 0x13b45f886ae949b 0x1cbc6a08bbb0b9e 0x9f407186090e42 0x1abe0c589df0b3e))) (q (q (w 0x62c4ef8a4d1121 0x38c2e382bf001a 0x29340064a4f81ea 0x293607185c7057e) (w 0x3b1407a8a4f0f5e 0x171c15f800d0ec2 0x25402680f501c6 0x172c3e54761813a)) (q (w 0x222467d85270f4a 0x172e23e85970c02 0x1d842e58a4d110d 0x38c2e382bf001a) (w 0x27404a804d01ea 0x8c42938a3e8b97 0x17dc30087b51136 0x171c15f800d0b2e)))) (q (q (q (w 0x25402680f501c6 0x226a3b0c5cb013a 0x18043da88950f82 0xafc00685970bee) (w 0x172c3b080e30b8e 0x27404a804d01ea 0x172c423888c8ec3 0x38c2e382bf001a)) (q (w 0x27404a804d01ea 0xe0c1b740f58ec2 0x157c55084d909ce 0x1bb437f87290ab2) (w 0xdbe293859f1172 0x1f8c18388ed090e 0x8c424d89290fb6 0x6b43ec87390a4e))) (q (q (w 0x3b143f545cb8b3e 0x6b4006879b0b96 0x3418a85c7057e 0x6b62e382bf035a) (w 0x6b60d68bb70fd1 0x1ef43df836f16d5 0x24ac18d85270f8e 0x236c5aa87a5056e)) (q (w 0x9f407185270462 0xc5623e84910b3e 0x1a04242858904ad 0x6ec33086631172) (w 0x9f407182250306 0xdbc18d87ce86df 0x172e248847d1256 0x2f400386d30685))))) (q (q (q (q (w 0x19861cd8ded075a 0x1bb633084ff1c65 0x21342cf827d13b9 0xc6a394c74b1036) (w 0xc6e376854509a2 0x20c443983070b95 0x24a45d98599062a 0x38c2e382bf001a)) (q (w 0x25402680f5035a 0x26946bb4315813a 0xffc553854589fe 0x1e943cc831b07e6) (w 0x16643d884910a4e 0x171c15f800d1766 0x6b418a847d01c6 0x27404a804d01ea))) (q (q (w 0x38c0c18a9a862b 0xffc2a28aca8b97 0x172c3e9831b07e6 0x149c1188877060e) (w 0x166441a889b0922 0xafc00689291766 0x1ed423e80e30b8e 0x13407a81ad062a)) (q (w 0x2e3a18ac09d012a 0x211c18a45458d12 0x38c2e382bf001a 0x27404a80f5035a) (w 0xad40798a94862b 0xadc18d8ca30f9a 0x22442e382bf0572 0x1f322e5c8490f5e)))) (q (q (q (w 0x171c2e580850636 0x18343c7431b9122 0xc6c1ed84031442 0x1ebc3a488491032) (w 0x3b445db882f04fa 0x165c4948bb30bee 0x38c2e382bf001a 0x27404a8315035a)) (q (w 0x389a026c0f5009a 0xa6c6e283f7080e 0x1e4c3e881591a16 0x9f42cf8af11622) (w 0x34428874d103a 0x219c2e382bf0ee2 0x27402687ed01c6 0x354467f898e812b))) (q (q (w 0x264057879302b2 0x329a07ac5fb04be 0x2c741fa80611cb6 0x1f446a8829d0b86) (w 0x10c0e18217044a 0xc4419280330082 0x444c83930bf6 0xafc3b8800d10ce)) (q (w 0x1343f680e30b8e 0xb7c1718833013a 0x22c4544846909aa 0x6ac07a86850c4a) (w 0x444c8095113e 0x62c24b845b08fa 0xafc00688670f66 0x2743f680e30b8e)))))) (q (q (q (q (q (w 0x2bf2030c04d0ee2 0x9ec3e887930a16 0x222a04ac5fb04f2 0x202030c04d00c2) (w 0x1f445d1829b1a16 0x2bc43c9891502b2 0x21443a6881d04fa 0xafc3b8800d086e)) (q (w 0x444c80e30b8e 0x62c030889310ce 0x27402687ed1116 0x6ae1da88748103) (w 0xc5602681ad90ce 0x8942be850b0fa1 0x375c22c431b842e 0x17ec29a853d0e16))) (q (q (w 0x13c5578a8a8b97 0x564161879314d6 0x1f4449281e50262 0x13544c7850b07ea) (w 0x12bc18d85cb0ae6 0x1a5c18a88330726 0x1a1445486250cf2 0x227c2fd809501ea)) (q (w 0x21443a6818b0102 0x171c15f8771001a 0x226404e87ed01c6 0x224c44588670002) (w 0x1343d9804d00c2 0x1341da886680c3 0x206026883310ea 0x37e2161cd0b0fa1)))) (q (q (q (w 0x298c5738225066e 0x22a434b86850c4a 0xc5613e858904ae 0x1e4c3e885070485) (w 0x1d3440e8af10306 0x219c000889910a2 0x27402687ed00c2 0x90e02687b302f2)) (q (w 0x1f42648cab0fa1 0x19c4545822f0596 0x97c05880030db6 0x94434e86890cf6) (w 0x28840b88721049e 0x1d34578879304fa 0x1fb4433881d10a2 0xe15b809d009a))) (q (q (w 0x93c36d804b0991 0x19fc342858b0cf2 0x13d4339822f191a 0x38c35886b7171a) (w 0xadc2cf827d0002 0x9543e8404b9a82 0x10417a8b1884ab 0xe8412f431b896a)) (q (w 0x5ea19bc7210d12 0x2f443e8817b9a16 0x9f423183370096 0xc6c00183eb07c2) (w 0x1d34578879300c2 0x2264040881d10a2 0x1dc400688670002 0x1fb407185c7057e))))) (q (q (q (q (w 0x1343d9809d009a 0x1f4438d817a8007 0x1e4c12b83151152 0x1ecc0018af10b12) (w 0x10dc433827d103a 0x171c15f8771001a 0x1fb43a6885101c6 0x952001c04d013a)) (q (w 0x16c41f083eb14ee 0x207457882c90f26 0x167c13e80011132 0x3421b88670102) (w 0x38c2e382bf0ee2 0x2743f6874d10a2 0x1343d98003009a 0x2bc1d240038486))) (q (q (w 0x24941ed84090f26 0x15cc16f820f0e16 0x12d41c984730afa 0x3d434388c50102) (w 0x342fd8503012a 0x38c2e382bf0ee2 0x444c809d0fda 0xc44f806110ce)) (q (w 0x2dd43e8404b809a 0x17ec02587b30306 0x22640308003113e 0x1dc400688670002) (w 0x1fb407185c7057e 0xb2a001c09d009a 0x1a74334860904e6 0x272a025c2b70572)))) (q (q (q (w 0x2eec48b8039027a 0x1e4c05c81888073 0x139c3e8803900c3 0x1c846a08b8918aa) (w 0x207411884a50096 0xc21b88510e9a 0x38c2e382bf001a 0x227c3f6827d0ee2)) (q (w 0xadc15c809d0f66 0x2cc12f4081809a 0x93c12886890c12 0x2a7c0b8872105ca) (w 0x3d6251827d1442 0x1c845f886f50071 0x9f430483e307de 0x4f625182b70572))) (q (q (w 0x2f4c3e880f500c2 0x21443a6881d1116 0xafc0068003073e 0x1fb43b880e30b8e) (w 0x1ecc419889f0b3e 0x34ca030c04d013a 0x1c3e88c930362 0x26405980090312)) (q (w 0x19a4304825f0f26 0x1c8412782510d12 0x1d3440e8a2102e2 0xafc006839f10a2) (w 0x9f43b880e30b8e 0x2743d987ed113e 0xe2004c003009a 0x14b401cc4f5044a))))))) (q (q (q (q (q (q (w 0x224c69983070902 0xadc15c827d01c6 0x18423188330102 0x1bc400483ef07c6) (w 0x207430487211a82 0x227c3d9874d10a2 0x2ce04e804d0fda 0x272423981b117fd)) (q (w 0x118401c417b894e 0x5ec4498d330166 0xadc15c827d10ea 0x118c41980811132) (w 0x241f783e300c2 0x18243908d4109aa 0x1ecc3a68851103a 0x27402687ed113e))) (q (q (w 0x1dc1cc8d108073 0x134c0768539086a 0x329c27b81d704ea 0xbdc17e80070736) (w 0x1e4c0ac80b9075a 0x18400483db0072 0x3400180811132 0x1fb407185c7057e)) (q (w 0x1344198771013a 0x1abc4d788748013 0x1d3404e87ed103a 0x13441984a310a2) (w 0x1e4c0ac8e2a8073 0x3d43e883db0072 0x21443a6881d17a6 0x171c15f8771001a)))) (q (q (q (w 0x1fb4001839f01c6 0x1ecc419889f0b3e 0xe6004809d009a 0x1a5c5fd8da309e9) (w 0x131c3588be11152 0x16c45dd85cf06a6 0x1824390872f1a82 0x1862cf827d01c6)) (q (w 0x1f441f884271815 0x21d46538d1d098a 0xeb41a982f70736 0x2e42018d410b62) (w 0x222c03087930592 0x20743d980090072 0xe7c21b88510e9a 0x171c15f800d0006))) (q (q (w 0x1fb413e877101c6 0x13444f859f013a 0x149c24c84808013 0x20605e83ac8073) (w 0xb1a059c22f03a5 0x2e3448b89f9023e 0x22a434b8ae70166 0x9f40718bf11736)) (q (w 0x2f4659847881eb 0x3d444582f1075a 0x2eec26a835307b6 0x1c843978d410b62) (w 0x21443a6881d0c12 0x1fb413e87710006 0x1ecc004889f0b3e 0xb0a07ac09d009a))))) (q (q (q (q (w 0xbcc4458007122a 0x1e4c05c89e305e2 0x21443a687b301ea 0xafc3b8800d086e) (w 0x9f400180e30b8e 0x27402687ed113e 0x38b468040098012 0x207434e86090096)) (q (w 0x3421b88510e9a 0x38c2e382bf0ee2 0x1ecc00480030fda 0xadc15c809d009a) (w 0x13542fd88ac81eb 0x1b9c4ec8a891132 0x1c2c491411f8de2 0x32ec05e81b3075a))) (q (q (w 0x100443a811f1126 0x7543c9411f9066 0x2af4304818984ee 0x20745228899023e) (w 0x100421b88510e9a 0x171c15f8771001a 0x20cc3d9800301c6 0x27402687ed1116)) (q (w 0x1f447058792823f 0x74e13b827904f6 0x390a08fc11f0011 0xdf41c1858508c2) (w 0x34b4183855f0072 0x1d3440e85c71126 0xbf40404039894a 0x7562fd899a8103)))) (q (q (q (w 0x1bc4384872f0071 0xe7c6da883301ea 0x6c46998875056e 0x22641188081000e) (w 0xc200811f03aa 0xafc3b8800d0012 0x2743f680e30b8e 0x2fe201cc04d0f66)) (q (w 0x226411884a514fe 0x36d441987b303aa 0x24200811f073e 0x38c2e382bf001a) (w 0x1dc4001809d0fda 0x11a201cc039009a 0x116c4eb855f1412 0x171c4498d2d0976))) (q (q (w 0x1ecc44584a10a9a 0x3d638486f10dce 0x3d208fc0bd1b75 0x3d608f80070362) (w 0x3d430481890095 0x1d3440e82310942 0x34200843710a2 0x38c2e382bf0ee2)) (q (w 0x222c01c87b30006 0x2404e804d0fda 0x3d652288988097 0x1dc400680090096) (w 0x1fb407185c7057e 0x12e001809d009a 0x8c404e8d610fd9 0x74c02687b31116)))))) (q (q (q (q (q (w 0x1dc400680090802 0xc07185c7057e 0x12c04e804d0fda 0x4c420f85d28313) (w 0x17ec04a8925089e 0x10040c488990726 0xafc3b8800d0012 0xe400180e30b8e)) (q (w 0x12c04e804d0fda 0x237c0b984788097 0x1c02582f10736 0x242008039023e) (w 0x38c2e382bf001a 0x1dc4001809d0fda 0x2747344009809a 0x279a01cc009009a))) (q (q (w 0x6c43c988930a4e 0x207404080071a16 0xe43b888510e9a 0x1f4441984a50006) (w 0x2743f680090306 0x18343c9404b809a 0x20741ed84031442 0x1dc400688510e9a)) (q (w 0xc07185c7057e 0x1343f6889f04fa 0x12c0304095813a 0x1d3440e8d0b0f26) (w 0x1f4444f846310a2 0x20400380090306 0x2743f687b3012a 0x1343b880030072)))) (q (q (q (w 0x62604080068097 0x10040048183128d 0xafc00680390096 0x2743f680e30b8e) (w 0x1ecc02687710006 0xbc46d5404b809a 0x1fb400189790306 0x240bc804d013a)) (q (w 0x12e02687b30096 0x2eec23083ef09e9 0x1c842428d410b62 0x342c3c986090de2) (w 0x62c2cf827d0e9a 0x141c4e488930312 0x22640bc81830fa2 0x25e4428881d0096))) (q (q (w 0x38c44f80950012 0x1dc4001809d0fda 0x34cc43a8307009a 0x1f4428389c91126) (w 0x5e43d989790306 0x1fb402588990012 0x2560268833013a 0xc04a8e490071)) (q (w 0x12c44c800902f2 0x12c44c8a45009a 0x1dc4071800d0006 0xafc04e804d0fda) (w 0x2be43c340038b8e 0x260c62382830f8a 0x13845a18663117a 0x21a443087a710ca))))) (q (q (q (q (w 0x2601487e1104e 0x1e9c2708b811935 0x4413886910c2 0x12e0e388908073) (w 0x16042c6803910ca 0x2cd447340098012 0x1f1457c8b390f0e 0x21942cf818709c2)) (q (w 0x1f8443488610f4e 0x46ac403982f2 0x260048039012b 0x218c3c18d5b0f89) (w 0xa43d3859f1aba 0xa43f0886910c2 0x2ba201cc0030012 0x242e380391aba))) (q (q (w 0x13bc5f740098006 0x2761e288268073 0x13bc32141898006 0x62442f41c78502) (w 0x62466380028313 0x2c7a004c0090313 0x74e25182e109da 0x7566a086e31511)) (q (w 0x14bc56d8ba516ed 0x185430b88ef0d3a 0x94417287150e42 0x5c454f8a21049e) (w 0x83e251818b0b3e 0xa441383bd1721 0x26004800301c6 0x21b2121c47d1db5)))) (q (q (q (w 0x9ce1e28255877a 0x1f943c586b313a5 0xb261dd88288587 0x90c179c2731056) (w 0x34e447342f78006 0x3b14139431589c2 0xef418a88730637 0x23743c443378006)) (q (w 0x2f0c4c143998fc6 0x9a45ff83ac8743 0xa240c0c50806 0xef41cc4485877a) (w 0xcde00483370006 0x20c418a84810f01 0xeec41544819aba 0xc41481b10902))) (q (q (w 0xcdc41787db0012 0x9cc00142f785ee 0xcde69b8dde84e7 0x274a240c3bd0f51) (w 0xa263c7771cae 0x1e8417b84c98902 0x53422a42f785ee 0x25bc4b68971086a)) (q (w 0x365c317861888ab 0x132a27ac2830502 0x1c4b680c3029a 0x1dec6858403029b) (w 0x90c27a850b92b2 0x32ca121c28304ee 0xb0a27ac265018e 0x241cc82430776)))))))) (q (q (q (q (q (q (q (w 0xbdc00182830502 0xb0e5a088e68487 0xc17bc3bd10dd 0x272a121c243105a) (w 0x121443b4399844a 0x13d41334485906a 0x90e121848489eb 0x204c3a1813d041d)) (q (w 0x9f46c483bd107a 0x34743c4413d8316 0x2f4c09e83bd0f8e 0xef4439413d8b3e) (w 0x277c09e8d5d0a5b 0xb1a09ec0030316 0x14be09c80a312a6 0xf2421a8b230ba5))) (q (q (w 0xe6c1f8829b12de 0x100c30081d509b6 0x1e246828871041e 0x20f440987430f8e) (w 0x94c1cf85c7057e 0x167c5e981d3086e 0xc13e818b0a5e 0x5320e9c003077a)) (q (w 0x1e440a6c29b1a16 0x74c6ae87290f9e 0xc5e9813d0a5e 0x62c4ef859f04fa) (w 0x2e3209ec0090486 0x182411787211776 0x1e020e9c27d18e2 0x62c00181d31a3a)))) (q (q (q (w 0x1efc39e880d1046 0x13b42cf8d870c72 0x75641781d509b6 0x100c1cd829b08a9) (w 0x1efc0ea852f0f02 0x35743008d870c72 0x242e3813d1062 0x277c2cf827d0006)) (q (w 0x3302004c2430316 0x2b9c59e8055118e 0x1bf434a8b8315b6 0x20a44158cbf0846) (w 0x9cc411880d0e7a 0xc071818b0012 0x26121859f04fa 0x37c33186811751))) (q (q (w 0x15613e89cb0386 0xc00482f71059 0x1e44201814c8013 0x9440ca413d8f9e) (w 0x9646a08bf11776 0xb1c34a8681117a 0x64413e81390146 0x1e820cac1810326)) (q (w 0x2ea2004c0090992 0x8ac390861d0d12 0x30c08c41d5988e 0x260048484841f) (w 0x29ba115c94f0fc1 0x8c44738827116e 0x90e5d986bb0002 0x1cb2139cd170fd5))))) (q (q (q (q (w 0xa5c5db8ed311b2 0x9cc00087e10f0e 0x26ca17bc4631766 0xec13488e70132) (w 0x25441387e110ca 0x4e412181791766 0x1e9a04ac2f70506 0x279a04ac0951d4e)) (q (w 0x20e43a08a75183e 0x129407180291022 0x273c53c892a8487 0xa6c6688ac70a26) (w 0x1f141218787145e 0x129402a8cd502f2 0x20e43a088650462 0xa43d3803b1022))) (q (q (w 0x2e1202ac2b701c6 0x90e5d48cb50136 0x1a743448adb1516 0x2ecc02a42f784fa) (w 0x1560718029104e 0x19946a084d50195 0x1a5434b8863117a 0x8c45fd84a511b6)) (q (w 0x38c014827d0b3e 0x2ea40bc80248197 0x1f1406f82170536 0x380457382c7058a) (w 0x1d0413e869d0d12 0x32c43288111072 0x960718029104e 0x1c843978bc91a81)))) (q (q (q (w 0x118c0308787004a 0x20e43a0827d0b3e 0x15407180291022 0x38c01484370f4e) (w 0x16340254025812a 0xa025c0010052 0x960c48009004a 0x1e6202ac0e3181d)) (q (w 0x2a1a04ac7af08fe 0x1a5c4738ed311b2 0x32e11881c10cca 0x4e41128b410595) (w 0x118c06582730f9e 0x23643df40cb920a 0x32c01d8ed71062 0x1ec2065c9050006))) (q (q (w 0x241424880cb012a 0x2565d98599176e 0x2543ed83bd0fc5 0x23dc28540958006) (w 0x2404a82770506 0xf245504095804a 0x2e34390872f1442 0x1dfc27384d905ee)) (q (w 0x2b6c5aa8907162a 0x38c2cf823111ce 0x1e82065c52704fa 0x32e06581898902) (w 0xf241f880a30a9d 0x35045108b8909ce 0x22f47658aa91542 0x1a5445c88ef0d02)))))) (q (q (q (q (q (w 0x167c29380cb0d26 0x32e13e80e3073e 0x1a54545868117c1 0x1e3c05188e70282) (w 0x1ebc42488190e92 0x1f1a065c27d0196 0x149c3d287bf077a 0x126424d87a08283)) (q (w 0x1ebc252882e84e7 0x2a543e643c984e6 0x5043d7882f1092 0xadc06580f31a3a) (w 0xf2421b80030572 0x4e434e82c68197 0x236c53987770e5e 0x1e3a0a0c27d0b3e))) (q (q (w 0x212440c874900c2 0x622030c1410f5e 0x50613e859f11b6 0x100c0a0814d0f99) (w 0x118c065808500c2 0x14b441840618006 0x2edc5d9800300c2 0x2604a80250012)) (q (w 0x37b2012c27d0485 0xbcc00140618736 0x141423940098012 0x32e68e8d3e812b) (w 0x50641a83bd10ed 0xa004c0090909 0x240a6c8331bba 0x90e0c383988013)))) (q (q (q (w 0x37a1ccc6810049 0x1a2416583c99752 0x64439081d50d3a 0xadc15c827d188e) (w 0xe60c8803888ab 0x65613e81950a5d 0x11fe14d8a2f1b6d 0x75434e8135058d)) (q (w 0x64469787210436 0x36920eac27d188e 0xa10dc47f1a16 0x235a23fc875076e) (w 0x1ada240c29711ca 0xc7a242c4f309be 0xf7c242431f84fa 0x332c2fb886c890b))) (q (q (w 0x31c412187890286 0x29ec251803b044a 0x217443787a90fc6 0x2c5c51c44c983b6) (w 0xa41de84c88a0b 0x13263ef85c70b06 0x28742828c710f01 0x13243d087db044a)) (q (w 0x13260ed87df01aa 0x160c01483bd10b9 0xa745a3450b8b8e 0xf141de87c710da) (w 0x8c4638450b8a16 0xa7449887811062 0x20b43df818b0a0a 0x132428587a10fb6))))) (q (q (q (q (w 0x132663680d50fbe 0x1416116819118e1 0x4e4285c0a31519 0x2ae45ba87870f8a) (w 0x1e9c3f08c0f0bee 0x14b601485c7057e 0xbcc2fb8dad1159 0x1f7c2e385830a5a)) (q (w 0x2600180090992 0x14ba179c68904bd 0xfe454244c984f6 0x33bc2df85c109f2) (w 0x38c2c68df08a5b 0x53229cc0010052 0xc5443240098012 0x12c43487a710c2))) (q (q (w 0x2413b800314a2 0x29440258786829b 0x8ac0048003052e 0x22025c5c7029a) (w 0x1de2025c04b1252 0x1ee20a6c297052a 0x8ae0a6877b0536 0x12c14c85390fc1)) (q (w 0x236455188868097 0x14e6004894b0f5a 0x149c16f8d251129 0x3b7c236803306f6) (w 0x12840c382430ac2 0x14e444687b509ca 0x190434a88bd126a 0x2411682cb0d32)))) (q (q (q (w 0x1ec459488908a73 0x14e444d859f1546 0x1e6229cc00914a2 0x38ec3e587cf062a) (w 0x2452881390a72 0xc5614a82770006 0x8b47608aa30f1d 0x5343c687950f22)) (q (w 0x245288297062a 0x12dc49d414d84ee 0x24494814c862b 0x347457287b8829b) (w 0x2b9c162877b0572 0x343447384a115b6 0x15343ee80030f36 0x19a433d869d09c2))) (q (q (w 0x193c38d86e10e42 0x3b743f7859f0fce 0x5cc49d45398012 0x12dc4f180c3000e) (w 0x5e4650454f85e2 0x126c2ac84d508f6 0x190434b86650a4e 0x7dc239457d8d32)) (q (w 0x1fa20fbc2f1133e 0xad447381f70afa 0x9dc00182bf0ef6 0x34343cd800905e2) (w 0x14e425b854f0a9a 0x2413b804b029a 0xe4c59686448a9f 0x53429c854f0fd6))))))) (q (q (q (q (q (q (w 0x211c025800904ee 0x1a7417b8bf88097 0x1a541cc86b0829b 0xe665c488e71776) (w 0x1f141cc829b0f0d 0x1c846a08c5509ce 0x1d0413b8003029a 0xa43d388111072)) (q (w 0x74a29cc04b01c6 0x294443241d389da 0xa400488690a72 0x1e3229cc04b01c6) (w 0x139c3e583990536 0x5343908d4118aa 0x8cc2868747108a 0x8d45f1414d84ee))) (q (q (w 0x6541658b650572 0x1c84344869d0272 0x212119c59f0c9e 0x1ddc14d879908aa) (w 0x1cd43cf87ad0466 0xc13b814d0f46 0x6141278614829b 0x1a243348bf304ae)) (q (w 0xd1c5bc41858316 0x1b9c3848bd70ac2 0x18ec31086c1030a 0x2fe456d8ae70572) (w 0xa6c3e984e514b6 0x12841188c710f2a 0x1d3c44687b50316 0xc4c0a68855103e)))) (q (q (q (w 0x24001804b04ee 0x35045f881d2829b 0x1154390813d030b 0x206c3a5884d05ee) (w 0x14bc0ea813c83a7 0x206c3a5884d03a6 0x226c3d888891452 0x12c1298277029a)) (q (w 0xc06a853914ca 0x15144f1413d8012 0x31540c182b50e42 0x94c13b82bf03b6) (w 0x74e4f48d40829b 0x8ce3bf8d1d0f79 0xbdc39b8d1d0e65 0x5345fc88e70466))) (q (q (w 0x53634e800304ee 0x37c5d481791275 0x12dc13b822d0596 0x1d432880ea8467) (w 0x1c5c545863b002a 0x97c12c823504a2 0x1ddc09c80a30596 0xadc11987990536)) (q (w 0x1964344869d0572 0x2aa40a6879f0e6a 0x38c2cf871511de 0xbc413b81d30e42) (w 0x12c29c8003027a 0x7dc3d740158012 0x167c0428a730f32 0x23bc554814d002a))))) (q (q (q (q (w 0x167c0e987150e42 0xbc425b804b01c6 0x5629c8009027a 0x9d400381751275) (w 0x12dc4f180c30212 0x209423d407585e2 0x5e4293849b0c82 0x239c63888950d32)) (q (w 0xafc15a879503ee 0xbc412982770006 0x1ed403a82310012 0x12dc29c804b002a) (w 0x10a200ac009027a 0x1a2417b8873004a 0x21343d881d30e42 0x5444d881b0e96))) (q (q (w 0x2406a8a65027a 0xc02580e304ee 0xd243c740158a72 0x8c463883c70f1a) (w 0xa7c6248a0500eb 0xc0258277053a 0x2400a85f713a2 0x2400a85f71376)) (q (w 0x1b9c05182f281d7 0x135414f8a890f22 0x21944448891115a 0x3545328a290f62) (w 0xa4001825304ee 0x17dc4e8804b01c6 0x26ec0758009002a 0x5600480150bee)))) (q (q (q (w 0x182a014c59f0c9d 0x242e382bf1972 0x37e2025c597002a 0x28c51840eb924e) (w 0x305400141099802 0x8b43d8413d802a 0x74e14c804a829b 0x21f46388e55078d)) (q (w 0x12e4258887f1a0e 0x62c02580090006 0x1e2a0fbc0150f56 0x17d46838c71053e) (w 0x1f940c581f70b26 0x5400187ab10f6 0xeec3f140158096 0x7de0e980150006))) (q (q (w 0x8ce3e3850b0f11 0x1d43e7850b0f21 0x50c14e829f140a 0xa743cc40758006) (w 0x1eb43d787b10692 0x12c25c84b100ea 0x7dc00481d3002a 0xa7c1dd823280eb)) (q (w 0x8ce0018143053a 0xa7c3cc85050eed 0x8cc3d687b1053a 0x7dc03a85930bea) (w 0x12c00181d3002a 0x164c2db8e38802b 0x2409e8015096e 0xda400140158096)))))) (q (q (q (q (q (w 0x32c6b14015802a 0x1d64b780d28097 0x244022801f1275 0x11617883270646) (w 0x112065c18b04bd 0x5423f413d896e 0x4620e9c01510ce 0x1e4c0628403052e)) (q (w 0xb2c02481310272 0x1ecc140822519ae 0x1a740e9859f0006 0x227c140894b0e42) (w 0x289c19b41f7802a 0x1f4415ac2950467 0x7de0e9801503ee 0xae62e38b6d0b9d))) (q (q (w 0x7de00a81f71115 0x6120eac45503a9 0xc4bc82f70e42 0x222c428874d103a) (w 0x61600a87ed04fa 0x1e4c0c280150f65 0x7543e881d30436 0x222c44f81f70fda)) (q (w 0xc40e874d10a2 0x86c3c94185802a 0x74c4bc852f0437 0x1fb40ea87d104fa) (w 0x2144445889f03ee 0x54001881d0e9a 0x65410d42f3830a 0x1f440e9818505e6)))) (q (q (q (w 0x227c0fb87ed03aa 0x20743a688511116 0x10720c2c0150006 0x31544c1889909aa) (w 0xbc400a889f063e 0x6560e98009030a 0x267c49d88e91125 0xc420eac4e911ca)) (q (w 0x22641c986451cc2 0xb2c34c864103aa 0x1e4c09c87b3044a 0xc15a84810fa2) (w 0x61418f800903a6 0x1eca0eac015113e 0xc0ca872105ee 0x227c428874d103a))) (q (q (w 0x107444c41f7802a 0x288426a83530732 0xc17b87211a82 0xc7c428874d103a) (w 0x34743c982f1113e 0x240c281f70fa2 0x543d9801503a6 0x5e410283c883ef)) (q (w 0x11dc15c82c7058a 0x12d4477869d0d12 0x65444c87150e42 0x21443a6881d010a) (w 0xbc444f831f0b3e 0xc00481d3030a 0x3632042c1f7002a 0xbc404287d1134a))))) (q (q (q (q (w 0x2400a81d3030a 0x2140ea87ec810b 0x540018dcf002a 0x71433a81e0810b) (w 0x239c0c2c26d0d2a 0x9fc11684e5030e 0xad414c87d10f66 0x74c04280150006)) (q (w 0x75614c85c4832b 0x65600a81951115 0x210c28085151b65 0x6543f685050fa2) (w 0x74c20080031116 0x74c07a8015010a 0xa07ac015010a 0x3d400a88811aaa))) (q (q (w 0x65614f808481eb 0x1d20fbc58908d5 0x1e4c0ca800301aa 0x11e203ac01501ea) (w 0xeb41cd88df1236 0x1d46e782f10802 0xc004808503a6 0x2bc59d4003802a)) (q (w 0x1b6c0bf86fa8013 0x63c12f40158c2e 0x3d600a80b100eb 0x1fe20bfc5a31d91) (w 0x13cc2da419587d6 0x8160bb800683a7 0x176210dc4d1165d 0xfac0e942b993f6)))) (q (q (q (w 0x204c3a1891683a7 0xbde1eb892085e7 0x1f42193c53104dd 0x325c373433792fa) (w 0xbce41e82f28693 0xe7c06a8b011721 0x17bc2ec853b0622 0xe66672869486a7)) (q (w 0x13441e4c53104e9 0x4b41eb843287d7 0x10a66688c84883b 0x101c44144558536) (w 0x12844e6447f8f2a 0x178459285da8a0b 0x14be381855a8a1b 0x134626882130a8d))) (q (q (w 0xd0a29ccaab0685 0x28d467785bf099a 0x11ca2a2c5d90b82 0x16fa2a7c9510a1e) (w 0x2a343db455b853e 0x1606373846c8afb 0x26fa2c1c4b91781 0x12b45e045b78936)) (q (w 0xedc1a98dca8b97 0x151c1098c5a86a7 0xe7c06a85d907d6 0x84e6e583530bd6) (w 0x17ac10989d11569 0xf1c2e042139b96 0xfae14f854486a7 0x1da109c2131825))))))))))) (q (q (q (q (q (q (q (q (q (q (w 0xedc43c4545985e 0x1f52109c2130006 0x161464d4547853a 0x174e5ce84668b9f) (w 0x2b0c4c684f90f9d 0x183603884788c13 0x15620c9c19317b5 0x18561168edf18e6)) (q (w 0x186612c809b0029 0x16d42c383e70d62 0x9640538bd10b5e 0x161c2d18681117a) (w 0x8b46ca89a70d2a 0x1862317c28109d2 0x168c5dc46198db6 0x81c06f46398d62))) (q (q (w 0x19ec1658b6f03c2 0x2fac5d487210d3a 0x37e0c884ef0502 0x37a31dc40d1c51) (w 0x12043cd40df9a4e 0x1ec45df87ab0c5e 0x1cd43cf87a3180e 0x1e9a317c2130f4e)) (q (w 0x622321c21311ba 0x37a0c4c5eb12be 0x12440c487b1045a 0x1e7c3d185eb0b26) (w 0x1eb427782810e6a 0x37e321879b0c5e 0x37c3d583bb0f51 0x18bc321879b140a)))) (q (q (q (w 0x37e3cc87b30f6a 0x1ecc06f85e107d5 0x365445f85b481bf 0xd8c28e418989d2) (w 0xe26666838887d7 0x62204acded0129 0x84c3d3418987d2 0x62613f81888a3b)) (q (w 0x257c317c3bd0f41 0x19462cb87b28c87 0x1ed43d581890f61 0x17ac2f487770f32) (w 0x37c3d986510bc2 0x3dc1f7805281bf 0x1844090863101f6 0x93c128800f0c7e))) (q (q (w 0x96406e8223046a 0x18a432c82cb04be 0x28c13e869d0d12 0x3dc0058052801f) (w 0x88c11a863f0242 0x62628a8df681ef 0x31fa11ac4e110c1 0xeec3d5462987f6)) (q (w 0x1a7400782c68ca3 0x2bec317400f8272 0x18be3d487b30ca2 0x19460ed82951755) (w 0x372321c5e90c85 0x1a5c16382cb01ee 0x22a431b864d0cae 0xfbc12c86b70d0e))))) (q (q (q (q (w 0x2e242da8bbb0b0e 0x28c00787210c9e 0x1b5c67a87770272 0x36fc3cd86430f62) (w 0x1ea431787ad0ca2 0x37c0ed85c701aa 0x1cd43cf87a30f66 0xacc60d400f8f6a)) (q (w 0x14041fc8aa681ef 0x178467885bf0b82 0x1ecc00787a7053a 0x9d2007c21301be) (w 0x63c5d440df8572 0x62c0e1418f8c32 0x8c153810e8573 0x10ca0d3c1a7004e))) (q (q (w 0x32163c5df0bd6 0x5321fcc163152e 0x2a640a2414d844a 0x190e15884110c5f) (w 0x161434a893508d5 0x61c27781c71a96 0x19464e2846c8c9b 0x1e72088cb170221)) (q (w 0x1a4e40087bb030e 0x1eea357c4ef1359 0x1ace00187d10bf2 0x2ee2360c4a31609) (w 0xeec3fe46e397a2 0x3407187d68ddb 0x141611485048de3 0x1bd619c83410a35)))) (q (q (q (w 0x1b8437ec5891935 0x349c737470b84ba 0x1784006471798ae 0x1cb601380c88e53) (w 0xc43582130ee9 0x257448084bc8e6f 0x244a39cc3130bc2 0x2ba23b0c8051872)) (q (w 0x1dfe186800d16ba 0x1dfc2f0890f0e71 0x1d842a6839f0fea 0x1ce649488470b52) (w 0x1d863dd8abf151d 0x1dc23bfc50f0289 0x7dc12b4783801e 0x1c8438d86890dc2))) (q (q (w 0xb2a0fbc4ef1296 0x2f523cfc13f04fe 0x7fa3d1c29b143e 0x29023d2c1d10da2) (w 0x162469047bd9a16 0x1f0612f82570132 0x17623eecd0b0ead 0x328a3efc26d09a2)) (q (w 0x1a8c35e47f988fa 0x13a414585b48d7b 0x20e6626877c904b 0x20e2422c7bb0516) (w 0x211241cc5b507d2 0x20e641c884595c6 0x20e44058bbf0ffd 0x288241cc8451306)))))) (q (q (q (q (q (w 0x202442283ed12ea 0xb8c5df880b108e 0x2dc3be80991002 0x220e57187ba90c7) (w 0x1ffa456cb970019 0x218e43188b7877e 0x2c3a45bc8b70fe9 0x167c2cb8c3518b2)) (q (w 0x22dc5df880b108a 0x218e40087f510c6 0x22dc43188471011 0x1634423800c90c7) (w 0x2a8c4018b451016 0x36c40248b790c6 0x200c5df8a511016 0x32462c8451546))) (q (q (w 0x220a46bc80b0b1a 0x20e438d86e1160a 0x235c2c1880509c2 0x116c45b8809118a) (w 0x2a8c3ce8803092e 0x24a4431c80110c6 0x1ff228fc7ff0a3e 0x288438a88b916d6)) (q (w 0x1664248858d108a 0x200c5d988050a4e 0x24a43fa8bbf1016 0x220e431851f176e) (w 0x383245bc19f1841 0x22dc3dd8abf09d2 0x149c44183ed0efa 0x20142cf84910f3a)))) (q (q (q (w 0x2ecc40585991006 0x211428f8bbf176e 0x1ce4404451f90c6 0x22b228fc8630a3e) (w 0x2bfa39ccb45108e 0x15c440148478702 0x9a43fe8179185a 0x138441c871b0dc2)) (q (w 0x165c47e8c371002 0x2fc3ff88ad0b8e 0x1ce4404851f0ff6 0x200c6ef8ee28ae3) (w 0x23f40bc8801187a 0x2fc7628269100a 0x2024422851f0ff6 0x15c45df880b0e72))) (q (q (w 0x15c614b877c8a3f 0x1d6a378c51f0de1 0x309c37887398dda 0x1bc661a88050bd2) (w 0x9d241cc0ef021d 0x39fa0f4c26f03d2 0x27c40df48458a02 0x152431c49d06c2)) (q (w 0x165a02ac5f70bc2 0x2afc1bb46f18de2 0x13fc54848838f76 0x12dc69a48ad8a26) (w 0x13f42b748b78b32 0x10042fb85bd0a1e 0xe0467548b7916e 0x23162ac85610a4e))))) (q (q (q (q (w 0xb1a46bc529090d 0x236629085df07ae 0x344495848304ea 0x22d42c48c2891b7) (w 0xa7c3be434b8696 0x23a613b825f0146 0x13c40f2835108d9 0x23b6512834289e3)) (q (w 0xbac0e486730d49 0x1a9642287ba8ce7 0x321a422c2f704e9 0xbb41a1490189c2) (w 0xd8445d81ee85db 0x241e2fc859683df 0x165a489cc270b2d 0x13bc64549159872))) (q (q (w 0x213e26a884e9243 0x2092490c92119c5 0x24b40f2492387d2 0x24960c1822904ba) (w 0x2f440e9817f0d61 0x249e378880683a7 0x1b22496ce2b1ac5 0x22f44d846c98136)) (q (w 0x19a42824931926a 0x12842c48a830dce 0x1294441494789ca 0x251c40089290fea) (w 0x1a240c181db0df6 0xa1c2d787210cd2 0x1bc4274880b0b3e 0x64c5d448839012)))) (q (q (q (w 0x251e09080fc8327 0x22f449a81870d5d 0x16c424285ae8d5f 0x2a642088342890b) (w 0x10461cd840f053e 0x17e42fb89650019 0xa6c3d18114929f 0x83e02d820e92a7)) (q (w 0xb2a4b7cd0b000e 0x1f324bec13f04f6 0x13842748887120a 0x24161f4813f121a) (w 0x26362de84d508d9 0x23743c782311209 0x24146be8890920b 0x225413b8003112e))) (q (q (w 0xa3440149058f5e 0xc4014905920a 0x2d1444b498f912e 0x241415288030006) (w 0x2efc4c749058b4e 0x247c482887d196e 0xe6c1d5860c920b 0x241648288929337)) (q (w 0xd0a11ec23d05a1 0x13a452b49af89fa 0x168c1ef85ac9363 0x10ce21b84329367) (w 0x224c0018d7d112d 0x225c4d48802912f 0x29c03a49a99126 0x221a03ac6e30c32))))))) (q (q (q (q (q (q (w 0x40c0ff46199352 0x1b8e5ea87a30396 0x97a1b9c29106e5 0xb4440149a9974e) (w 0xa2408449bf912e 0x264409382d28213 0x26fe4df88971006 0x23524e2c95f1125)) (q (w 0x12544e6c9e10c46 0x1fa43d7818b138a 0x186427783e9120a 0xa4c14788950f9a) (w 0x200c3c789bf04ee 0xa446a24495912e 0xa445ea82d28c33 0x26fe44b8803092a))) (q (q (w 0x26fa4e2c2871cb9 0x200c24a8291047a 0x8f45ea4495912e 0x224a11ec29105a6) (w 0x225c40184950c06 0x225e1dd8870892b 0x253c2e049bf8eda 0x24ac4d549d9853a)) (q (w 0x17e42e049dd8172 0x26fa4f1c29313bf 0x8c45e749bf93ba 0x1ca62fc872893bb) (w 0x2eb24dfc9bf0b4d 0x27a614389e789d2 0x25f2080c1010f45 0x140447049f18462)))) (q (q (q (w 0xd2a504c2b30a72 0x1fa43d78cfb1a56 0x21c250ec463120a 0x4ac33e48718772) (w 0x1f340ab82cf0226 0x9dc14482870f1e 0x44e48287e9143a 0x125408989071129)) (q (w 0x2872089c893137e 0x345a288951ae6 0x24143f480e30226 0x44e4498495086e) (w 0x221c095ca230b4d 0x21c441789bf0226 0x20bc4df812a8227 0x1ca42de412b90e2))) (q (q (w 0x4ac44384e1112a 0x1fa4071811309aa 0x12544488437120a 0x44e44b876d1126) (w 0x2872095c28f1945 0x2f522d3c89109c2 0xaa4647487192da 0x10dc3948596937f)) (q (w 0x224c48287e901c6 0x1da394c8970eda 0x1bdc3e64a1d812e 0xa243c78157050e) (w 0x1fa43948d73112a 0x1db644b876d120a 0x23340c884e5148d 0x22f45f08bec912f))))) (q (q (q (q (w 0x139c4f886950d02 0xa6c3c74a1f89b2 0x8c44ed8ca3143e 0x27a43e6812b1006) (w 0x166425b882f0702 0x22542d3888711f2 0x1db43d788930e52 0x1fa442488190e92)) (q (w 0xf6c24a8891120a 0x26bc2de41138226 0x18142f5898e892b 0x224c2cb811310fa) (w 0x169e5f086b08227 0x1ef433e80ed12a5 0x1d2605e8d488e53 0x169a3b6c8bf1049))) (q (q (w 0x2eec5c487c30d02 0x1e3e27789cc8b4f 0x26420fbc19103ed 0xa1c03a47af825e) (w 0x1f360538b3080eb 0x13023f4c90f0225 0x12b408944c188fa 0x129e2538112895b)) (q (w 0x12ea187c47d061d 0x11f418844bb88fa 0x152e23e854a8623 0x44a29dc53b0225) (w 0x11f40da448f891e 0x12be2578112836b 0x44a255c4ab0225 0x11f425f44b18962)))) (q (q (q (w 0x12a62548112897f 0x44a25ec47d0979 0x150408945358a6a 0x150e2a181128a83) (w 0x44a245c48b0225 0x6c4089453d8a7a 0x123624681128363 0x44a0d9c1b30225)) (q (w 0x285c0894803933e 0x20be4b381129033 0x44a388c7110225 0x29e408947058e0a) (w 0x21f656b81129093 0x44a443c9970225 0x2edc089489193ea 0x22564a681129127))) (q (q (w 0x44a45fc9d10225 0x152408949059392 0x243e50081128a93 0x33ea4a6cba30225) (w 0x11f4495495388fa 0x259e65481129257 0x44a4c7ccbb0225 0x2d74089499797b2)) (q (w 0x26be7308112933f 0x44a0bdc17b0225 0x172c08947258e4a 0x236e23e88da8b97) (w 0x44a3efc47d0fbd 0x11f426841139546 0x4ae23e812a89a3 0x1da23ec2f91a29)))))) (q (q (q (q (q (w 0xd9410181cb00ae 0x16c07681050cfa 0x41614d835906c6 0x354a11ac23510c9) (w 0x12a423b49c9850a 0xd8c1e98ac0939b 0x1d261b1874893a3 0x2cbc52481ed059d)) (q (w 0x2f61d680bd099e 0x27a617e835f0a2d 0x133c4f489d10179 0x145459740bd900a) (w 0xe6c56049d1899e 0x9b426780bd13a2 0x9360ed824c817b 0x19f205ec0bd1d7d))) (q (q (w 0x274616982d1029e 0x834093809300ed 0x1a4f4c2d105a6 0xa2460049f59456) (w 0x285e4e385969403 0x165a50fc4fd1c71 0x289650b800314b2 0x225a514c3b51055)) (q (w 0x60c64b4a3f84f2 0x144319862c9483 0x2894440462d807a 0x28961428b928c67) (w 0x27ca522c29f11c1 0x140c4824a478bfa 0xb440a789908a07 0x29360c38a5e829f)))) (q (q (q (w 0x2a0434b82830595 0xec46e89a30f16 0x126c188813d1056 0x301c683863310fe) (w 0x2ebc3ff80d50f56 0x8a475e49a39126 0x12cc3d5887f149f 0xa2c44286330922)) (q (w 0x351c570878b0f92 0x1ffc44986330b32 0x268e4d188850006 0x29465a186af0cc5) (w 0x296635786630379 0x1ffa52dc03b0379 0x6743e48a51051a 0x9a40bc863310fe))) (q (q (w 0x272a528c26704ee 0xab43ff8a811a0e 0x9dc52881a90542 0x34dc134826702f2) (w 0x1eac01d89a310f6 0x297e001888494a3 0x20ac256849114a1 0x1e2a528c5990962)) (q (w 0x18cc13b828b13a6 0xec319849114b2 0x21ec0c384b11056 0x12b443f82291346) (w 0x29724e9c7ab0b32 0x274c3e48a51052a 0x1b345678e7093a7 0x24d445e866508ca))))) (q (q (q (q (w 0x243434a869707de 0xa0c11884e111ce 0x1e2c54083130d9b 0x15342cc88dd097a) (w 0xe7c31988151082 0x1ffc3d5849708b6 0x268c43d89d3175e 0x12f44a18596897b)) (q (w 0x239e0018912897b 0x8ca489c4bd110a 0x1eac5e387c90542 0x221400187ff1226) (w 0x274c4d1887b097a 0x12f614684f48467 0x8ce1198c1110bd 0x17640ba81e713f5))) (q (q (w 0xa34132826d05a2 0x250c52f41759afe 0x5e40f744f5984e 0x21fc392895f1056) (w 0x1f220f7c4f510da 0x7bc2778913852a 0x7be471887b0c66 0x1c6c2cb8ced11b5)) (q (w 0x221436e86e11172 0x116c2498c3d185a 0x5e413b82330ed2 0x21ec31981ef09c2) (w 0xd0438c48db91c6 0x177c2ec82c7083a 0x1abc38086150a42 0x9dc31985a90ffe)))) (q (q (q (w 0x1f24036806f10f6 0x127c0ce81750f56 0x21ec0f781131056 0x1da4442888711c6) (w 0x3920bac8db0466 0xc3ff888702c2 0x984003801f02ea 0x5d6119876911b6)) (q (w 0x38fa0f7c2971cbd 0x5d6119876902ea 0x16d2130c4f50b2d 0x7be319827703de) (w 0x1c6c3708ce31225 0x98431984e103de 0x12dc415441d90f6 0x1b141d285990632))) (q (q (w 0x13a441289db0e36 0x1ffc68382950f92 0x2dc3c583ed051a 0x10740cd82690132) (w 0x9dc11987690c66 0x5d4130849b0a9a 0x2fc0b982688633 0x1da418c841d90be)) (q (w 0xc663d581750466 0x185643f84f50e49 0x26405b8e5f0749 0x1b844e1817904d2) (w 0xb8c0f7871b0d8a 0x1da4089882b09c2 0x18cc18c86150466 0x21ec0cd890e83df)))))))) (q (q (q (q (q (q (q (w 0x5d4002839f03de 0x5d420e83190226 0x99a0bac2330ed2 0x8cc3b481750176) (w 0x11b431386e483df 0x44a18cc2e30946 0x13bc18c882b0ff2 0x26443d87c907da)) (q (w 0x99c5fb8a5d0f16 0x5e40f7800716c2 0x275442f87ab0c66 0x994119876902ea) (w 0x188c12e417582ea 0xa241f685b483df 0x3aec11487aa8467 0xa1c47c834a8633))) (q (q (w 0x1f240c8863309d2 0x1eac183836e883b 0x16643ff84910952 0x21b431987c9175e) (w 0x185620e887b110a 0x166444984910631 0x185431984e9050e 0x107443d89291056)) (q (w 0x28a443643198f92 0x98618c8260883b 0x220218cc30710d9 0x584443426184c2) (w 0x189e0ba88808c2b 0xe1a130c2610fca 0xd1e1a382eb0d7a 0x8060e884ff0401)))) (q (q (q (w 0x10720f7c9e103dd 0x22042a684f512be 0x9045fa441d90be 0x43c3d28de68d7b) (w 0x1ef413046e584c2 0x1c96130828f0406 0x286c394896d1875 0xa3c31985a919a2)) (q (w 0x21fc00087ff04c2 0x23d23dec85f083a 0xb7c43d89cd0936 0x97c1d281790316) (w 0x1c6c37586890d8a 0x16243e4cce50e42 0x1a0c14480af125e 0x13543de878b07da))) (q (q (w 0x21fc319859f0f56 0x1f94071885f083a 0x28823dec88102ea 0xa2405785890f92) (w 0x167c3d583ed0d06 0x217c20e887f0c66 0x22040ba87e501c6 0x1ffc49586d08d07)) (q (w 0x217c20e887f0002 0x1f26341878b04c2 0x1384250818b06e9 0xf6c3e4884910f6) (w 0x1eac39282170e52 0x5d43f286330b3e 0x9843c587bd1102 0x21fc00087ff0d06))))) (q (q (q (q (w 0x1b421bac85f083a 0x1b8c16741e783ce 0x1e2c1ba872583ce 0x1ffc14787bd0d06) (w 0x21fc42f82610002 0x4143724001883a 0xa3c3718119034e 0x9c0f3819d00b6)) (q (w 0x1c0f882610342 0x69e130828f144e 0x79e14786d103f1 0x79c0e581ed1875) (w 0x289c003805b034e 0x69c11f8261051e 0x28dc13041a784c2 0x7b62f6888083cf))) (q (q (w 0x258c000888503ce 0x79e130828f0cfa 0xd7c28b82f5198d 0x10742d4802d0406) (w 0x79c13081d1051e 0x188a0f8c85f0c66 0x1b2c43d84e10942 0x2240f881790342)) (q (w 0x3344b18169011a 0x1eac50c8a970ed2 0xfb4147841d10fe 0x79c13081cb10be) (w 0x69c3c587e50512 0x444281ed0c66 0x984147826d0c4e 0x9841478a27000e)))) (q (q (q (w 0x21ec4948a28819b 0x21fc3d58669172a 0x5d43f2841d1a0e 0x217c06687ff10da) (w 0x2e2c18541699102 0x18c1d883b5070e 0x69e08e82bd0856 0x2844158cb51c0d)) (q (w 0x21ec34086651252 0x2fe448086950d2e 0x1ac468387ab0e8a 0x1c840bf81951712) (w 0x9f420e887f02d2 0x18cc44081750fca 0x210442f80cd0ffe 0x2c468441e7902a))) (q (q (w 0x1a040508b85196a 0x79c0d382cb0d2a 0x1aa434786d50d72 0x1ac435b861b0c26) (w 0x1c840bf81951712 0x21b40b486cf0e12 0x1eac42088150e8a 0x1074683887f0002)) (q (w 0x1f9413e80e310be 0x1ffc319888102ea 0x22f42d34001819a 0x468e82608163) (w 0x5a6183882a819b 0x21ec4498929090e 0x16644368b950922 0x2cc08e863f0416)))))) (q (q (q (q (q (w 0x1bac3318bf90596 0x3343c580b10d2a 0xc3f280e304fa 0x20543a2888102ea) (w 0x341c3d586331082 0x95441540b18a9a 0x33600084d51c72 0x413080811475)) (q (w 0x21b418a816882eb 0x121c2c4817102f2 0x288438a88b90906 0xa3c071817507b6) (w 0x18cc3d5849b04c2 0x45d788850a4e 0x30f20b4c0b10ffe 0x5a443d81718316))) (q (q (w 0x1eac3198baf110a 0x20aa0b4c0b10ffe 0x4182813d0632 0x22f406685ae82eb) (w 0x21ec0ba84870dd6 0x38c2cf852702e2 0x1da43d5849b0c66 0x33ac3ef40cd82d2)) (q (w 0xa3c2a680cd110a 0x220405887ff04c2 0x3344498880819b 0x12840c5834a819b) (w 0x33443d416989c2 0x3363d5863302d2 0x9dc0008a2d0c75 0x18cc06682890f16)))) (q (q (q (w 0x21c4107417184c2 0x342c0b8800702eb 0x33413b82890f16 0x1ffc00082610c66) (w 0xa846a640cd8162 0x1ffc06687e504c2 0x31c46140b18162 0x69e49a85ce82e3)) (q (w 0x3343f281710161 0x2202000c2610002 0x14dc2ef40b18b2e 0x427a8880819b) (w 0xa3c4e840018162 0x38c00687388163 0x27b40b441718002 0x1e5c66581e79146))) (q (q (w 0x223c0c5823118e2 0x257c44e89bb0f6e 0x1dd46ce80031142 0x4071800d0e6e) (w 0xe420f6c1710006 0x7c667785c10a02 0x1e5a0fcc0030f6d 0x9dc13d89ed1222)) (q (w 0x95611887b6847f 0x9861f480a31465 0x1dd2182c7030aad 0x34001830b878a) (w 0xc66000817101c6 0xdd650f877f1c71 0xdfc00d81810d41 0x116c2b084651856))))) (q (q (q (q (w 0x32c3db41818926 0x135419f87970146 0x31a43648c410302 0x1a6434089350c82) (w 0xe7c3a882cb0d2a 0x223c12a85a90286 0x1dd42a6860b06ea 0xc6441b81ed0002)) (q (w 0x2284071800d0e6e 0xd2a065c1710006 0x22720c0c18b092e 0xc6441b80cb1972) (w 0x32e0b880031142 0x291455585010851 0x27b412acc410f2e 0x9dc13e827904f6))) (q (q (w 0xc45081ed0196 0x38c00681710e6e 0x27b412a823e8197 0x9dc13e827904f6) (w 0x5c439b80031142 0x1f520f6c0e3001a 0x2641cd8a090afa 0x8fe00188a30286)) (q (w 0x24d40c884e50f81 0x9566ca86950d02 0xc6619f8aab1ae1 0x123c2a484cd08e5) (w 0xdd425482fd061a 0x18a418c433f8bea 0x95462082b300b6 0x8fc4c7833f111e)))) (q (q (q (w 0x1cdc3ba8001081e 0x7b406580e3001a 0x228c45085f5113a 0x26f211fc1710006) (w 0x1e5c05187b70316 0x6c419f800684ab 0x223c00188a10e6e 0x22743ba814304aa)) (q (w 0x8fc00188a10bea 0x32c071800d0002 0x5c400188a303da 0xec0c589ca847f) (w 0x12443db888f0462 0x20bc2c987e9113a 0x8fc45f88370286 0x3400087751146))) (q (q (w 0x5c400188a101c6 0x21e2065c1ed0196 0x38c00687750776 0x360b880030002) (w 0x1d20b8c169111d 0x1d640d874b109a 0x23320f6cc3f10c9 0xa1c2ea423f850a)) (q (w 0x165c42842558df6 0xc661dc883c8567 0x121a19fc45b0dd1 0x17dc06543758936) (w 0x32e4ae859d0b2a 0x25aa1c8c4ad0b31 0x17ec00643b189fa 0x14d44cc400d8bc6))))))) (q (q (q (q (q (q (w 0x10ae2ff8000883b 0x227ac5eb0001 0x57c00045178bee 0x15262f9800082bf) (w 0x22bec6050001 0x17ec00045938bca 0x100620080008b4f 0x22e7c6010001)) (q (w 0x102400045d58c0e 0x5760ae80008813 0x20acc1590001 0x17bc00044038806) (w 0xe2e1c580008bcb 0x2202c4050001 0xffc0004407880e 0xe3e1c7800087ff))) (q (q (w 0x2216c42d0001 0x111c000442f885e 0xe4e1c98000888f 0x21cac3950001) (w 0x1124000444d889a 0x5960b280008893 0x21f9c3f30001 0xfd4000444b8896)) (q (w 0xfde1fb800087eb 0x20a9c1530001 0x59c000415182a2 0x58e0b1800082cf) (w 0x222cc4590001 0x114c000444f889e 0x1146228800088a7 0x105a000c4570001)))) (q (q (q (w 0x10dc0b54417886e 0x115e21b860e82d7 0x1052209c4370825 0x10dc20c4415886e) (w 0x5be21b816e8833 0x182a0b6c43702d9 0x17f40064437886e 0xfe603783f8801b)) (q (w 0x352a065c5a90195 0x126c46b45eb8502 0x17ce2f087e88bdf 0x25201cc2870071) (w 0xa0432640958672 0x17de20786428673 0x7da2fdc4991189 0x60c3c741f7850e))) (q (q (w 0x18060b284588bff 0x1dc4c8853d0af5 0x116409481670a7b 0x12bc1c98605889e) (w 0x182e20085c08c0f 0x182a307c3f50685 0x31c4c746238532 0xc48387f68c4f)) (q (w 0x2d1442c463390a2 0xcfa319c8510c66 0xdc41b6836b09c2 0x25aa19fc63310aa) (w 0x21442c436b8956 0x59416b40858fee 0x15f427a808486db 0x216159863310a2))))) (q (q (q (q (w 0x44a159c30d1121 0x19c03282f30b22 0xccc198832d00d2 0xcfc42642f390a2) (w 0x21442cc8cb90922 0xbce428811305e6 0x194179892915a9 0xcc4196806900ce)) (q (w 0x208a032c8510666 0x19604280650632 0x2a82033c14f05a5 0x2d344e440698846) (w 0x97a042c2290306 0x3220a7c229169a 0x1cc38940c981e6 0x1562fc805485e7))) (q (q (w 0x6d218cc38f08b1 0x346c433432d82e6 0xcce032863e8663 0x1ac219fc0650c39) (w 0x194035437180ca 0x1876032862080d7 0x1ad2310c0650d6d 0x19430d463380ca)) (q (w 0x184e03286128c37 0xfc219ac0650669 0x19448b43f180ca 0x18fe0328b208c77) (w 0x2e6a321c0651771 0x1945c3464d80ca 0x1a3e0328c648d07 0x196a11bc065046d)))) (q (q (q (w 0x19416e465b80ca 0x1ee032807a85bb 0x74a354c065115d 0x19424241d380ca) (w 0x1ac603286cc890b 0x1252032c0650c71 0x111224acdeb0802 0xfc01646398db2)) (q (w 0xbac35183708d6b 0x1ae61df85ce8d6f 0x1c6c3db86e11499 0xefc4e383ed104a) (w 0x1e5a35cc6b9113a 0x1b3e35c86cd989a 0x392368cd65086d 0x2ffc01983ad0896))) (q (q (w 0x1abc3318173037a 0x2fc13481790f6e 0x271c73386cf10d6 0x223c44e849f045a) (w 0x399413441bd906e 0x2fc2dc83ad05be 0x24d435c886b13aa 0x294c36887010f2e)) (q (w 0x127c27281bd086e 0x223c41b82bf113a 0x1edc3708ce2837b 0x16d42cc871b095a) (w 0x13bc626879707d2 0x173c2fa88a31cce 0x21aa0dec88f037a 0xed443c444b877e)))))) (q (q (q (q (q (w 0x12b641b88fd10d6 0x3212042c0a30109 0xa3466746b987a2 0x59c0a9853c8d9f) (w 0x6cc03b453d8baa 0x1b8e02188868dab 0xa344ea46e581ca 0xbc42018bc48dd3)) (q (w 0x13dc04384d28e27 0x21e29a8cd3132a 0x1ce61fa84050685 0x9ec3e280f70f0d) (w 0x17843fd8df304f2 0x1fec001886b1be6 0x1da606889908e8b 0x33323bfc28d1cc5))) (q (q (w 0x59c03b478b8526 0xf442e0416782a6 0xb44093867c8f1f 0x123a3d5c29505a6) (w 0x82c19947bd861a 0x4b609684328f83 0x219a3e4c6af0d29 0x2f1c3d347df8b2e)) (q (w 0x10142de47e58962 0xfd42028ac68fef 0x205615280668fff 0x6ea411c28d00cd) (w 0x894357882b8cc6 0x2642417c281030e 0xa3416982d1024e 0x20f651a8ac6824f)))) (q (q (q (w 0x1582420c28d05a5 0x1904458846d068e 0x21366f98168868f 0x16f2428ca4b0bb1) (w 0x28407a48558802 0x6c00c825e8143 0x3d627785b48037 0x170242cc2931015)) (q (w 0xff4710485f9196 0x13e42de486d92c2 0x21b427c855a90f7 0x13e42fa88a089f3) (w 0x156e0c8834a89f3 0x217a0c6c18d14d9 0x217e4058a69137e 0x32120f8c1f10b7d))) (q (q (w 0x1a436c40d07f6 0x1c9243fcd0b020a 0x21fc6424725851e 0x1c044fe487f81de) (w 0x11541e084069103 0x7ac0878d810eea 0xa3c39281fb04e2 0x1e8c436886b1a16)) (q (w 0xd8c35c41fb90fe 0xf0443541fb83f6 0x57c3ba800702ea 0x342c14784cb02ae) (w 0xd6c50e417583f6 0xd9400e82030396 0x4540768007004e 0x4042148d0b00be))))) (q (q (q (q (w 0xa3c0fd872902ea 0x392080c28f145a 0x4043cb4175952e 0x4062d482891ade) (w 0x1a5418e868119b1 0x4fc13d89f11396 0x1dd44a7840f0f2e 0x2274118849f078a)) (q (w 0x29a40c580e30bea 0x28fc1e341fb8896 0x1a74344893513e2 0x151a101c7090e02) (w 0x29a40fd820314a6 0x7ee2fa889d093e 0x1f541e281bd0ee9 0x29a41898463055e))) (q (q (w 0x1dd2101c1fb0fe2 0x1c244ea86691686 0x336c529818710d6 0x1fc44ea830a855f) (w 0xc2c70887368617 0x80c3f882af0faa 0x17d444e8a6903f6 0x13bc2ad41fb8f6e)) (q (w 0x228c0fd89c68407 0xabe2588af683f7 0x1faa185c5d506d9 0x15c21b2c89b0562) (w 0x23c43b2436d851a 0x1d4c3ee8c788853 0x11561c985728897 0x176a265c39308b1)))) (q (q (q (w 0x2441254547885a 0x144c23e89cf136e 0xb431482010686 0x80614d82fd00b6) (w 0x74a125c39508b1 0x1da050c8bd0142 0x6c20a8c16302a2 0xd1435041638982)) (q (w 0xd16078886683a7 0x16d223ec3cf0865 0x1e1c43484e107d2 0x22622adc86510c2) (w 0xecc1a245718baa 0x18a60b280e4868b 0x165a392ce450fe1 0x24dc76f472989ea))) (q (q (w 0x12b23d1c4e51856 0x6f456644ad9252 0x343c08689488fbb 0x3840038bff023e) (w 0x1f744ea82bf02e6 0x12b42cb80bf04d2 0x3940208cb281c3 0x165c13487dd01c2)) (q (w 0x1b32070c4ad017e 0x43673385b507da 0x1c6c08683b3138d 0x4362db84e50dc2) (w 0x1b3643c81970faa 0x1b34132810d0b91 0x165c256888f0226 0x21e42cc84b9113a))))))))) (q (q (q (q (q (q (q (q (w 0x11343688948821b 0x38f401580e51a1e 0x4340038d830082 0x165c2cc84b9057e) (w 0xae3db80e110d6 0x12b40de8ae30fa9 0x14ba015c02b0b2e 0x367c43a40e186f6)) (q (w 0x6f60068388821b 0x11363ea80030f75 0x1f42256c5e90c06 0x15f422644b98b2e) (w 0x27544ac444d89ea 0xe644f8452f84ee 0xc3ea84f507d2 0x1f1a1ccc2890fa2))) (q (q (w 0x17263ea8527161a 0x1f2c50284e10679 0x166424885c91126 0x1c5439088ef0d12) (w 0x1f541f4859f1802 0xe643dd85ed0afa 0xa2404c87d10f32 0x2e43bc80bf0f72)) (q (w 0xe6625687d0867b 0x1f443e986b31881 0x16642588856895b 0x171c47785c88bd3) (w 0x1ace25b88568b93 0x26243e585990afa 0x1e642f485c90dba 0x1ee22e4c57d0b3e)))) (q (q (q (w 0xc3dd85c90dd2 0xe643e784ad0fa2 0x17a61f4822a8b93 0xe043dc89db13aa) (w 0x1f2c3df816909c2 0x2afc27a88930962 0x14bc3cc83990f9e 0x17243ea8baf0f76)) (q (w 0x1f4424884ad0b52 0x1c6c2f485b48d9b 0x9a40bc8c2b0dc2 0x5a427087b913aa) (w 0xe643e7833d0f32 0x2ebc3dd852f09ea 0x12b42d485c90faa 0x1f2a19ec6cd0fa2))) (q (q (w 0x1f5427a833d0d66 0x16643e887570b92 0xcf63e885970fa2 0x1f1a1ccc2a51be9) (w 0x113419e87c50766 0x383219ec7d10972 0x1f52226c5a10a46 0x1f443dd80030e52)) (q (w 0x12e62be8596895b 0x11ca256c7d1095a 0x26cc341452f8952 0x2fcc0be8bd709ae) (w 0x12943408935117a 0x17a653085c989c2 0x12b419e83bb0f8d 0x12b63fc8892867b))))) (q (q (q (q (w 0x5f435085890f99 0x24d42e48c9b08da 0x22522e4cbf30942 0x6bc00346838bca) (w 0xd3a359c0411c26 0x2e7c12782510036 0x1c621a7c25717be 0x1ce0698b1700e6)) (q (w 0x2b12069c5e51031 0x2e241b846cd801a 0x1b461448bbb17c2 0x10ca2e4c4e10b91) (w 0x1f0c3684719825e 0x1d5e215860a8da3 0x1de6200842b1325 0x1fe2261c4c30f79))) (q (q (w 0x2394323479984ee 0x1da63b4830a8f73 0xdc23ddc28d13d1 0x37aa3dfc5a10b46) (w 0x15042ef47c38b26 0x1f1e05f83ac8f8b 0x5d21ebc3d70259 0x155a0bac0bf0086)) (q (w 0xd7c1d647cb8876 0x244428b880686bf 0x64423647cd8eae 0x1f4646987cc8f9f) (w 0x1dc23e9c3c50eb5 0x278c3e680b9078a 0x2caa3e6c7d1081e 0xd7a3eac9190bfa)))) (q (q (q (w 0x103c317435f881e 0x23841af87d50c5f 0x29ba1afc7d10f9a 0x1f4627287cd94aa) (w 0x219a1afc29f06bd 0x1f563fd87df0bf2 0x2cac470435f86be 0x215e19d8e848fbb)) (q (w 0x1f72436c8dd0fa9 0x215c3ea862f0bfa 0x1f5442b87dc90ff 0x21fc3eb800d0c5e) (w 0x332c42b87d510da 0x1a006c29f0faa 0x11e417882fd02c6 0x120a0b1c8e508ea))) (q (q (w 0x10a43ac462f8416 0x10862108b5e8853 0x2892392c725111d 0xaa419e47d58146) (w 0x1f76301895e8553 0x149c3f1863d1619 0x17b42be87f10b3e 0x1f9c2cb89070fde)) (q (w 0x1f6c2cc8af5096e 0x18f63ed87dd0fd6 0x1f761f4813f1219 0x13943f1c8d10679) (w 0x18dc310485789aa 0x344359486d80a6 0x8aa359c7db1a1e 0x276c38083e90d5e)))))) (q (q (q (q (q (w 0x8ae13b84e10ac2 0x1acc16f88d90151 0x34413a822b06f6 0x126c68687f91256) (w 0x1f6c3cd85830fd6 0x165c2f087ef09ea 0x1f5c00187f108b6 0x1f242f540a98c7a)) (q (w 0x1dec68e833d12b2 0x84c0a187e10d62 0x1f6422d80a90eb2 0x1e6c2c187eb0936) (w 0x17843f784f50fb6 0x1f5c00187f10b2e 0x24a43f340a98c7a 0x1f6c08987db0152))) (q (q (w 0x1f5c00187f08153 0x165c635857d09ea 0xa3c19e40a98152 0xa3e533833c8457) (w 0x123a120c2410679 0x13844fe45838952 0x1ac61f285ac8c7b 0xcf2359c4cd091d)) (q (w 0x2bcc19e477b954a 0x1f6605487ec8f93 0x1e123edc1510001 0x11fa3c2cacb0812) (w 0x1d6a23fc785080a 0x22b46bb47858a3e 0x3c3aa47eb8736 0x8a41c087d08fdb)))) (q (q (q (w 0x21da3e8c1870946 0xd5c316487f8772 0x18b60ef81e10016 0xbc16280030665) (w 0x2ed411282cb026e 0x168c242488584fa 0x172c41044858c26 0x12122e5c81d1036)) (q (w 0x18dc2e586db160e 0x137c02886350c62 0x2d6424e800b06ae 0x6ec0ef81e10c5a) (w 0x60c31286790c82 0x11044b9400b805e 0x2c38e868504ae 0x60c10382b70416))) (q (q (w 0x2f3c5da82c50f3e 0x2214112827d0596 0x19a40c181b90017 0x1daa0dcc2250d3a) (w 0xad419e41df8426 0x1d7c252876e856b 0xe6c1b18342856f 0x66419e42c59446)) (q (w 0x219425288268333 0x956274825486af 0x11061fa8405194d 0x12162cf84ef0b65) (w 0x20022e5c3930c01 0x18b644786018006 0x221644e80030de1 0x99a448cb1b10c9))))) (q (q (q (q (w 0x9142bb48af86da 0x172c1e780009187 0x11fe1fb847e918b 0x16fa131cd8304c5) (w 0x14642f748cd899a 0xdfc241846114e2 0x126c2938381070a 0x126c45c845f08c3)) (q (w 0x14661c987da88bf 0x1f6e1cb80430655 0x1d7a468c28b0d5d 0x16d426a8aef1c72) (w 0xb2c34a88bd07d2 0x1d6c141813f0462 0x12dc508847a91af 0x2a43af819f16f6))) (q (q (w 0x25cc3618b57077e 0xcf41f485b509aa 0xb2c34a88bd1246 0x1d920cfc283027e) (w 0x1d6c118819f11ae 0xc5e08774833f 0x1d6c0cf876f0966 0x141c19e419f8eaa)) (q (w 0xa7614e833c8967 0x26d2283caad0679 0x291a361c1a30956 0x267246bc343080a) (w 0xd0a39cc7390b4e 0x169c39c842d13e6 0x1ce443d85a70bb6 0x12bc29e47398b4e)))) (q (q (q (w 0x145c2cb453d8726 0xc286877490f7 0x14363b889070eb6 0x23663ba80030eb5) (w 0x295a46dc2930ff1 0x8a45a948dd89ca 0x8540bb81b491c3 0x2362471c5d918b6)) (q (w 0x35e246cc5e10bf2 0x13542eb85bd083e 0x1b646d389fd0a42 0x27c434c869b0c82) (w 0xe042528231027e 0x261409685de883f 0x4b6137826d09a2 0x1a6e4d08cef0829))) (q (q (w 0xc0a368c8bd0da1 0x183419e430385de 0x23c668e833c8c1b 0x4062d4810113d9) (w 0x21ca0e5c1cb0679 0x15743b748f58766 0x240625c88988abb 0xcf2487c80511ea)) (q (w 0x246c47f470f8e1e 0xdc11349119266 0xcf41508e10844f 0x22142be87ba9227) (w 0x245e44c87291132 0x245a14ac2950679 0x2466432891791ea 0x2476146891d0c8d))))))) (q (q (q (q (q (q (w 0xcf2150c2a10679 0xa6c19e42ad855a 0xa9e153833c8537 0xcf20d0c1a10679) (w 0x65c19e419d833a 0x1446288833c832f 0xcf227dc4fb0679 0x144c19e45158a2a)) (q (w 0x17e02f833c8a27 0xcf20ffc1ff0679 0x76c0ec41fd83fa 0x9260ed824883b3) (w 0x6a20d2c1db0349 0x73419e41a983b6 0x16e02d833c839b 0xcf228dc1db0a35))) (q (q (w 0x140419e44ff89fe 0x7ce0f9833c8a03 0xcf20e7c1cf0679 0x8e419e41d183a2) (w 0x7ae0f5833c8473 0xcf20fac1f50679 0x25c419e405980b2 0x24de4b6833c925f)) (q (w 0xcf24a1c9b90679 0x27dc19e494993d6 0x2576517833c92b3 0xcf24afca2d0679) (w 0x1bdc19e423b8476 0x19f633e833c8def 0xcf24b1c1db157d 0x269419e496b9956)))) (q (q (q (w 0x91e0ed824692db 0xcf2369c6d30679 0x289c19e405780ae 0x1c6038833c92e3) (w 0xcf24c2cd0b0679 0x76c6b149999b16 0x268e5e5833c9343 0xcf24d2cdfd0679)) (q (w 0x326419e48439086 0x26de5ba833c936b 0x23aa330c6610679 0x76c10d48eb83b6) (w 0x26e664a833c8437 0xcf24deccf50679 0x14e419e40f781ee 0x6260c4833c8a73))) (q (q (w 0x1a4a06fc1db01bd 0x255c19e469383b6 0x1d860ed876092af 0xcf2456c8ad0679) (w 0x32b419e47a58f4a 0x416082833c9387 0xcf21f5c1db07d5 0x4ac19e420f841e)) (q (w 0x25364a6833c8257 0xcf24e7c9d90679 0x297419e49bf937e 0x266e4cd833c93a3) (w 0x7b235ec6bd0679 0x7a419e41ed83b6 0x2c6058833c83d3 0xcf2179c1db05e5))))) (q (q (q (q (w 0x80419e47ab8f56 0x7c60f8833c8403 0xcf24e9cb090679 0x318c19e49d99c22) (w 0x27ce736833c93d7 0xcf242fc85f0679 0x76c39249f79b92 0xd7e0ed835e8e4b)) (q (w 0x1bd2006c1db0019 0x76c03946f583b6 0x76e3f5833c80e7 0xcf23f5c96f0679) (w 0xf4434d433d90e2 0x171c44282a50b82 0x21c6079839f1132 0x21c43c882a51ad1))) (q (q (w 0x171c00188851872 0x10522e3c8991136 0xa644b28cf1146a 0x2d8220ac39f1132) (w 0x227420a825306ca 0x22642e38c451136 0x84c1cc880486cb 0x171c44e83650ede)) (q (w 0xa544b843659136 0xa5448f43999a6e 0x6760ce8006882b 0x36ea0efc1df1001) (w 0x1a2e3c0071a6e 0x6741354197832e 0x25c4003487192ae 0xab40628870910b)))) (q (q (q (w 0x269c0d38694855b 0x1d4a0d3c23113ba 0x2182438c773033e 0x17e441a41df83be) (w 0xc01549578fea 0x27440ce870e8057 0x14343b9419d8542 0x73e0e784d292cb)) (q (w 0x7f6495832d03f9 0x1bac49a831d08d1 0x62c22d836110c6 0x1d7c1098826863b) (w 0xd8624e8b5a865b 0x24c19483111031 0x84c4344819811a 0x28c34848638ee6))) (q (q (w 0x25be30b80648d23 0x70a459c8b308d1 0x189434b800b8016 0x89437d86851152) (w 0x19a400549a78306 0x269c4b987210d3a 0x162a4e8c2250306 0x162e12b867f01c6)) (q (w 0x32e441b894510f1 0x18fc55b49459afa 0x251645c89448c7f 0x62c07182570cfe) (w 0x35f42fa860313da 0x16c44a2871484af 0x228c30189ed01c6 0x25162c38d7d0bea)))))) (q (q (q (q (q (w 0xfa44358bc50f2d 0x95c4a283db07ca 0x35f42fa88a305be 0x1aa44c28c8284af) (w 0xf7c12782510f2e 0x25fc50a858b07d2 0x80c26d84ed04ae 0x17d44f688a30302)) (q (w 0x35f441087510c06 0x165c0c5849708b6 0x165a0c0cd7d111e 0x604054802b186e) (w 0x1bc20c0cd7d0a9a 0x60400182519636 0x7e437841818a9a 0x6046be854d1636))) (q (q (w 0x173c2cb41818722 0x264418541818302 0x6066ab818083f3 0x1efa0c7c281031d) (w 0x20da12bc68f198a 0xc3ba8cb90636 0x153412881811afa 0x946164875e8303)) (q (w 0x95a164c3b90f11 0x26c34088bd0326 0x50c5e789550d2a 0x257414d87068327) (w 0x1954454825e84af 0x48406e870d036e 0xc2e0c088a0836f 0x65a18dc935069d)))) (q (q (q (w 0xa84133870f018e 0x49e2ea8126832f 0x1a150c1990c19 0xa2c498420f841e) (w 0x17221c8c18709de 0x2f1c095458b8316 0x1bdc09586148b93 0x27d22fac2870b9f)) (q (w 0x180e44381b102c2 0xb340b98e170351 0x10541338269110e 0x23c1b942cd8b2e) (w 0x6c40b08e22811f 0x185437b4161910e 0x183624f87a086e7 0x1e9230ac4671936))) (q (q (w 0x3bc082834309f6 0x3604003805b021e 0x4160ab898513ee 0x12643208c4f0b05) (w 0x13a42da89db0e3a 0x1aba24cc281045a 0x61c0d344fb8502 0x5a20d3c28109c2)) (q (w 0x6043c887951a7e 0x1a0418d45838eee 0x27744e586950076 0x12840a182130462) (w 0x24d451f431b8316 0x66400346558d02 0x1e0416487288d1f 0x390425c42c99252))))) (q (q (q (q (w 0x1e5c001877d1252 0x1e6462b42c98592 0x167c164878d0cbe 0x1aa60c087910f2e) (w 0x44c3c0803b0bd1 0x197c39989e90afa 0x1aa42d485830942 0xb243c6816904ee)) (q (w 0x1d4c0c087910eee 0x17a42fa81688bd3 0x1e342d485830eee 0x17a60c087910592) (w 0x116c36e88b910a1 0x17b425080e31312 0x17642458af68cbf 0x160c2f485ed0cbe))) (q (q (w 0x6043c882c90f1a 0x1df2164c5a90eee 0x1c0c140863d0afa 0x29bc33186650d5e) (w 0x6043c884a10452 0xb240548415030e 0x1e022c1c5970eee 0x27522c1c5830226)) (q (w 0x15f41df878706da 0x44c3c08597057e 0xb2405485830ea6 0x1abc44084f48b07) (w 0x1df400182810f2e 0x165c08987810b06 0x2a420a84e90452 0x6043c884a10592)))) (q (q (q (w 0x71442245838eee 0xa0429081e10bbe 0x165c2f6877d0f46 0x1b9c33d8bc70f2e) (w 0x12840c38583185a 0x105427487770452 0x6043c882c90152 0xf941c084988b07)) (q (w 0x1df43c38781061e 0x1e442f688fd1252 0xb2405484150302 0x1e22187c5830f1a) (w 0x12662cf89090846 0x1ddc114830f0f2e 0xb24054841509d2 0x1262187c1810f22))) (q (q (w 0x105427487770452 0x6043c882c90152 0x27f449487808933 0x1df42f586990c82) (w 0x1d4c24c87970bda 0x10542748229061e 0x160c3c682c90152 0x6043c887770936)) (q (w 0x1e5c001877c8593 0xb2427a857d061f 0x160c3c688930b2e 0x17e42f0830e8593) (w 0xb262cb82c90f2a 0x1dec54b823905a1 0xafc1b6430f8552 0xb26164879286db)))))))) (q (q (q (q (q (q (q (w 0x1bda24cc5d50b95 0x13bc5ce458382ca 0x17a645e8935160a 0x1a05dc0bb131d) (w 0x164c42a465f93a6 0x196c0c7833e8d53 0x5e41cc8948831f 0x3d614080f48733)) (q (w 0x1a20bac06f02e9 0x8ac4b840698b3e 0x10ac42a465f8cbe 0x1c3e149826c8e0f) (w 0x338c31e8113106d 0x60444e82290942 0x27f2399c4150f6e 0x24a441b8753894a))) (q (q (w 0x1b843208733111e 0x13a4491871b0e3a 0x1edc0c0889d0452 0x11c41314733882a) (w 0x16fc34d86f517ee 0xa94534859d13aa 0x60415f87331146 0xb22131c0f3082a)) (q (w 0x98e25c8263189a 0xa8c6b38b030591 0x338c08942a38592 0xf1438d88370dc2) (w 0x22742fc88a31246 0x165c3db84150302 0x20da151c2a31142 0x1a6e1e284719252)))) (q (q (q (w 0xa8e45082a3111e 0x1e7c34b86650a09 0x1a6c31647338452 0x60444e84150e66) (w 0xa8c40587b71142 0x17ac59b89fc8d37 0x12942fb88a309d2 0x22741148929106e)) (q (w 0x17de20a87b70302 0x223c0d38b671145 0x1a6c16480c50bee 0x1edc151880b0e6e) (w 0x22840c0889d082a 0x13ec41542a381aa 0xa8c114887b1146 0x1edc2508415030e))) (q (q (w 0x17de4508181113a 0x17dc34dcceb0b2d 0x1eea2fbc2a31142 0xb0a3bbc80b19d6) (w 0x8a441b84a50076 0x9fc3db8181113a 0x1ddc24082c9082a 0x223c3bb87371252)) (q (w 0x228406a82a30bee 0x98c015851e8547 0xae45082a30eea 0x27ca131c2ad0591) (w 0x57c16442a3880a 0xab60b981a882bf 0x3a22161cc750d71 0x21a202c1e10526))))) (q (q (q (q (w 0x23044f84087894e 0x9ec0fd89c7069e 0x16a43a8885f03e2 0x62c0c0889d0942) (w 0x12061cf802b0fe2 0x29ac4f281fb0079 0x19ec334862b0b2e 0x28c12786e70c22)) (q (w 0x139444b809f015a 0x8a414289c911aa 0x16a441087510902 0x62c0c0889d0942) (w 0x227201ec02b0fe2 0x1fc444781811cfa 0x27c44e344818056 0x1a5c240885f03e2))) (q (q (w 0xf434288a90c4a 0x60444e802b0fe2 0x228201ec88f0b52 0xf402a81f18b2e) (w 0xf6450802b0fe2 0x120649483bf106d 0xac3f880551141 0x184609f8a8c8bef)) (q (w 0x17dc67782c30b81 0x31d446542c3807a 0x287c5f345f78b82 0x142c3ba462b9196) (w 0x4fc315894f0a0e 0xb0c2fb8a69138e 0x1fc407185a9007a 0x1b4201ec8a10056)))) (q (q (q (w 0x2282161c2890d02 0x2bc0f744ad895a 0x5c2283c28907da 0xf44518289095a) (w 0x60444e802b0fe2 0x5a444e403d9142 0x5c601587f10302 0xcca256c3b919d5)) (q (w 0x2fe4165850b823a 0x17bc25682310166 0x224c41b8879060e 0x38c3a885971252) (w 0x60444e802b0fe2 0xf413b8171111e 0x1a7438a88b91142 0xf413b85b50e42))) (q (q (w 0xf4115880a895b 0x22840c0889d09d2 0x157c18b84868bdf 0x82c44988370382) (w 0xb2c08e83331252 0x198c38080b317f2 0x2ce16186950dd6 0x1d4425685ef0462)) (q (w 0xac3f880e31042 0x5c44478181113a 0x23e4450803d04ee 0x23e405941c19142) (w 0x7041f4869b0462 0x20843a88171111e 0x227401587f101c6 0xf413b88a10302)))))) (q (q (q (q (q (w 0x24d4057834e8167 0x4fc34a89550d02 0x165c0fd89c713e2 0x1fc43a884a10316) (w 0x60444e82310056 0x24a45f389c682e3 0x9dc0b8888f0b2e 0x228c42c88a1007a)) (q (w 0x7c201ec03d0166 0x13a43a940b394d2 0xa443fc41718452 0x223c01e82c91126) (w 0x4040c0889d02d2 0x2cc451802b0fe2 0x24422840b39016 0x1c4c1cd8047086a))) (q (q (w 0x24620183ad0042 0x2902059c0b31141 0x12044504101844a 0x17044e388a08383) (w 0xa7c2d481c11b52 0x11c445041c18592 0x1b9c39241f1894a 0x32c41b84b10202)) (q (w 0x1284450859703f6 0x1fc405981c1111e 0x13e444e85a90056 0x253a0e0c03d0592) (w 0x38c4508597053e 0x21ac207802b0fe2 0x70601e82c90382 0x298c728811d01d5)))) (q (q (q (w 0x14a42c385a315be 0x15642d7838306fa 0x290438487210ac2 0x7c44498837089a) (w 0x13a4450888f1252 0x228c112827902d2 0x22720f8c02b0fe2 0x7040f881fb8616)) (q (w 0x26940f341c18166 0x1fc405982bf03f6 0x70401e82c90056 0x2441da886a83e3) (w 0x56405a80e510f2 0x153421b80d112d6 0xafc2cb82c903f6 0x26944508929106e))) (q (q (w 0xb240e081f1111e 0x192048c0b3007a 0x22f40128b89101e 0x8c45e786950d02) (w 0x84c478886a804b 0x145c4b040658592 0x79c18d840f1142 0x21ac15f82c90ea2)) (q (w 0x9e4185889d0426 0xf4048877500ca 0x70601587f10166 0x1dd4109841110d5) (w 0x16d41aa83f083cf 0x168433c871b03ca 0x95434288a90b46 0x63a0f8c4e90df6))))) (q (q (q (q (w 0x2b6c69d8135040e 0x1a2433d883f1bf2 0x161c2d787210d3a 0x228c274802503e2) (w 0x9e40e0888f03ce 0x227411880650306 0x2443ba830b0426 0x1d4401e82c90166)) (q (w 0xae01587f11042 0x1c5a01ec0a30591 0xb22032c49309c2 0xac3db40918806) (w 0xa1400682c88057 0xa9c164400d84f2 0x4d605c82c88167 0x63e1ed83e9075a))) (q (q (w 0x16b20e0c2df1846 0x1c6c38185cd0f96 0x119436e86e111de 0x138422d84930382) (w 0x706293858d0b3e 0x22e432084610abd 0x149c2c687150e3a 0xcf437b41e78936)) (q (w 0xf6c4f541fb84ee 0x7ec62e81571442 0x79c50082c90172 0x136420a82210152) (w 0x1d0c40984e909ce 0x1904230855683cf 0x16b438a871d1172 0x204c2cf81e70872)))) (q (q (q (w 0x126c293858d0e86 0xbc441441e79126 0x167c2d68b7f031e 0x38e44ac804684ab) (w 0x7ec51083db0102 0x317405c815701ca 0x10540548a010592 0x190412a84d509d2)) (q (w 0x2a84393872b117a 0x1ea4437889303ce 0x79e2cf80031866 0xb240ab82a70fd5) (w 0xd0a0fdc3db07d2 0xfec4b5805b0f4a 0x13540ab87eb081a 0x44c416425589d2))) (q (q (w 0x1a41dc88930617 0xc5e015871511de 0x16c4164827704a9 0x2a40fd83171402) (w 0xac2cf84e9082a 0x167c18b85ac83f7 0x23c02342558056 0x39401085990642)) (q (w 0xb22010c0b902ae 0x63c010804787d2 0x840fd82548043 0xee44948830811f) (w 0x79c04788890302 0x16a40c084370056 0x79e05f82cc811f 0x58404c85f503dd))))))) (q (q (q (q (q (q (w 0x79c0548c770316 0x70408985990922 0x10dc010802b09c2 0x23c23185a90302) (w 0x319c143867c8043 0xb240ab86f682c3 0x20c41dc88728383 0xe409541e78302)) (q (w 0x125c01586e90152 0x44c22d81810f62 0x10dc047802103ce 0x386c010c5a90302) (w 0x190431e88268073 0x1c7408982290942 0x20941458c3d0f4e 0x2184164817907d2))) (q (q (w 0x10543bf8c4d0c8e 0x11c222408f8152 0x884167813102ae 0x18f4170822b042e) (w 0x1b6426b8bd702e2 0x1c7438f86e10c82 0xe04250818b0e36 0xf6c0ab89f6808f)) (q (w 0x16b413b82870592 0x79e2cf864f1402 0x11c0f7c113104d 0x224c430823503ce) (w 0x23c40887410302 0x1a442e40478f4e 0x79a034c71511de 0x1a44948861046a)))) (q (q (q (w 0x309404780470072 0x60421b80210006 0x862cb802b0b52 0xe622c8c9d0001) (w 0x73a023c0210971 0x19840d788ad0a96 0x60404080070736 0x35da034c02b0006)) (q (w 0xfcc45689d30d1e 0x16a4441889300d2 0xac001851f0fae 0x1a601580030f3a) (w 0xaea047c0030f39 0x1a2c4fc85d10242 0x185c1ed8427079a 0x26404f83ad05ba))) (q (q (w 0x9743fe82e105ca 0x44c2c482df0fea 0x262464d8cf702fa 0x1b84047818b0942) (w 0x1c8438d88ef0d12 0x200427080290e2a 0x16a41648d3f00d2 0x38c39d87f30b3e)) (q (w 0xac001851f0fae 0x23c2508bd680d3 0x1384014871b0dc2 0xa6001851f0fae) (w 0x73c42482150a95 0x1e7444188ad12da 0x18b40408ded000e 0xeb41cd82df0052))))) (q (q (q (q (w 0x100c05c8159125a 0x147c3fd87d700d2 0x60401088e7008e 0x862d4802b0006) (w 0x35405486e90f09 0x843da40298006 0xac001879d120e 0xc6188596808f)) (q (w 0xaa034c0210056 0x15a205cc0470b92 0x20245e389cf053a 0x11c03480e30172) (w 0x245401580030042 0x11e010802b0006 0x11c2cb811312ad 0x11e010802b0006))) (q (q (w 0xc40488b70c59 0x24a444640b98056 0x11c05c8907106a 0x12e2023c0690042) (w 0xc46940b990fe 0xac48385970a2e 0x2e440441e7808e 0xac001802103ce)) (q (w 0xac0348029008e 0x1fd2014ce1d0043 0x11e01580030972 0x11c1da84b90ff9) (w 0xa4010802b0006 0x11e1d9886e8053 0x1a601080291252 0x26fc151860f0b81)))) (q (q (q (w 0x1a425c40b98552 0x1a4494862c80d3 0x336c3da40298052 0x2f1c3da4069906a) (w 0x21da034c0690226 0x10942aa41e78766 0x18bc210855903ba 0x2a8453980311d96)) (q (w 0x116c2938c2b12d2 0x387408989530b1a 0x22e447786e10c82 0x1ac438a871b0e3a) (w 0x118c0c081e70b3e 0x1e1425c841509ca 0x20220eec00301aa 0x7ee01580030972))) (q (q (w 0x141c164829113d1 0x6442be859b0922 0x564164422189ca 0x884441879c846b) (w 0x840ee80a90006 0x7ee014802b03f6 0x1fd41718e470f39 0x25ac4968a0b07b6)) (q (w 0x1e720accd3f02b2 0xc0ac822182d2 0x7ec2cf81dd0152 0x56601580210052) (w 0x56412ac57d0161 0x954404415983f6 0xac00181fb02b2 0xc095880882b3)))))) (q (q (q (q (q (w 0xac001880906e6 0x564010802900d2 0xa4413640698056 0x9560e281fb8592) (w 0xe7c2cc84b11c3d 0x8da12ec1590042 0x1564212862f070a 0xc45508a7312d2)) (q (w 0x124c2938c691312 0x1b84320825d08b6 0x1c6c38e88b911de 0x167c27086b10e2a) (w 0x2a4071815900d2 0x84015800303ba 0x147c05440298052 0xa42cb80550bf2))) (q (q (w 0x841cf802b0006 0xa448b80208053 0x186416440558302 0xc0c0890e80d3) (w 0x8601580210052 0xaa014c517117d 0xe4c0694159912a 0x776341802a81a7)) (q (w 0x2a9a02acbaf00a9 0xf5402481d706ce 0x1c17b80ff04ea 0x9a471e85df0132) (w 0x1964079813f082e 0x1ec427485b50e42 0x60420a82770f6a 0x1ecc3ce80030056)))) (q (q (q (w 0x11940bc82df1cae 0xdec290845b185a 0x15842ac87ad049a 0x16640898491096e) (w 0x1e74109814d0eaa 0x19041df87a1051a 0x16d438d871d0dc2 0x13a41cf827707ca)) (q (w 0x6043d882990f6a 0xaa07fc7b3082a 0x1ecc00181d78e52 0x8dc146879c846f) (w 0xc0c60440ff81fe 0xa8211bc3230652 0x221a12ec2f10736 0x4bc163417582ea))) (q (q (w 0x86c2ef80df0682 0x316c58b81770afe 0x1e74001802b082a 0x259a06fc7b3051a) (w 0x1c6c1c086e1185a 0xfa4491817913b6 0x53413b8e5716e2 0x10540c087b109d2)) (q (w 0x1664248802b0e52 0x1e9c06f88fd0f5a 0xa343ce800301fe 0x3a0c06fceb30f66) (w 0x99c1328027000e 0x31416440ff81be 0xa8e0c087b0818b 0xc40342cd8f66))))) (q (q (q (q (w 0x3ae07588d485bb 0x201202ec05d05f5 0x258c40242e182e2 0xb8440442e5844a) (w 0x3cc23f42e18fea 0x6e60dc872085f7 0xc0e27483e50b6a 0x196c041807d1279)) (q (w 0x161c59a407d823a 0x282041c0eb0596 0x18c15e40a18d02 0xf9432e868d028e) (w 0x6540bf82330c36 0x13a40018b890b6a 0x1a545b782cb023a 0x8b4398875d0142))) (q (q (w 0x81c290807c80c7 0x19ec0048d3b0bb2 0x1a543908b6f0d12 0x1dc4050806309ea) (w 0x1d540c183030106 0xc015822d09d2 0x1dcc3ae87311342 0x1dbc0c0877080c7)) (q (w 0x2f7a031c06300fb 0x1e720a3c18b05c6 0x10043ff417f8a3a 0x117426e8466832b) (w 0x169c3c588d68467 0x1ce4015818105ba 0xac0c082dc857b 0xa7c16443178e72)))) (q (q (q (w 0x4465248110853f 0xfd418b85a71325 0x28c3f042bd857a 0x1bbc16440a5814a) (w 0x20cc0c081aa8643 0xb7467443298302 0xcf60c0854d0baa 0xb741b3c5470055)) (q (w 0xaa1bec181067a 0xe0e0c082dd0a8a 0xc9412f82df1165 0xb2422d83110146) (w 0x57404680d30922 0x4a41c180931032 0xcf41c984cb089e 0x227c13e82dd0056))) (q (q (w 0x201c3b8818b057a 0x30bc015408d8302 0x20cc6ee877081a7 0xb740158783011a) (w 0x329a046c181100e 0x219c04683ff133a 0xac19e87710426 0xdf40c0880705ba)) (q (w 0x57619e85d8811b 0x60416e802b0a6e 0xb740ae802a8707 0xd7451e415d8302) (w 0x54428c8319085e 0xac19e815d0a7e 0x329c1c7808d05ba 0xc441be81810706)))))))))) (q (q (q (q (q (q (q (q (q (w 0x57418e883282bb 0x6043d98875092e 0xb74015833d112a 0x29c00a415d8302) (w 0x5614386c904be 0x1f2218cc8631011 0x28ac443431d85ea 0xe0e1fd82c886fb)) (q (w 0xaa17dc2fb0591 0xff4164438f8006 0xfc62fe8814876b 0xff6000812f0071) (w 0x412208c3971185 0x33441644105854e 0xb242ea823c854f 0x105e2ea8606847b))) (q (q (w 0x2bc1f6828919c9 0xdf61be898e884f 0x9ce24e82731061 0x60441984a31115) (w 0xe6c4f7443599f2 0x18221bc4350302 0x10dc3de84730a6a 0x10d424881811a3e)) (q (w 0x20cc2528898886f 0x113e27f89d28873 0x10dc13988930871 0xa446674437886a) (w 0x16a41b18419194e 0x17f4149838888a3 0x11861c788f9100e 0x12844458daf06d5)))) (q (q (q (w 0x23e421b84611132 0xd140988ee088c3 0x15440d88445000e 0x1c7c47786d9161a) (w 0x1f6414389830e2a 0xeec3b888fd031e 0x227c2cf839b066e 0xdac26a880308c2)) (q (w 0x222c17888750846 0x23e421b88990942 0x424190418f8056 0xb22190c7d912f2) (w 0x35543b843459a8e 0x414403446391f2 0x221a082c38f11f2 0x2c3429084118822))) (q (q (w 0xb24500871511de 0x118c2cf8491020a 0xe3c403802b10ea 0x63c21b839b141e) (w 0x41647c8461113e 0x201c08289130fb1 0x41647c8463071e 0x1a232c9ef06d5)) (q (w 0x14842088451023e 0x252c38a88ef161a 0x1244232888b0362 0x1f64143818f0b3e) (w 0x118c1cd887502ea 0xac21b838f100e 0x23e4230889f020a 0x2264250888a820b))))) (q (q (q (q (w 0xcac19e82f1023f 0x1b41ca80430072 0x59421b8491110e 0x4141c788f9100e) (w 0xcac00f898e8073 0x128444582f11006 0x10dc47c84911132 0x10463ea87d8831f)) (q (w 0x63c2ea853d07f9 0x10dc082838f100e 0xf412f418f91f2 0x1c8466786890522) (w 0x227c143859f0b5e 0xec40bc84d50fb2 0x200c1b589af066e 0x226465384a11116))) (q (q (w 0xe6c0c783930716 0x124408280390ee2 0x23e440384370056 0x66c49d4039871e) (w 0xe6c4f78e4a807b 0x126c4458899020b 0x10dc47c8039092e 0x16cc46389c88073)) (q (w 0x1dc20c7c4d50966 0xff643383b19b96 0x1ebc50144378072 0x5942e58001079e) (w 0x10dc5f285d50726 0x219c1c789270922 0x10de01c849b1132 0x604010855d1121)))) (q (q (q (w 0xe3c24d8927086e 0x15f445f44378072 0x224a230c3c108a3 0x6c45ff4463886e) (w 0x260a232c47508e6 0x227a238c2871462 0x135419884710e1e 0x18a2198c47702f2)) (q (w 0x15fa23ac8750766 0x9c23a8331099e 0x11dc3ec81a1003e 0x6c400382f50d86) (w 0x219c1c788070056 0x118c24884370072 0xcc621b849108ca 0x9b221bc4e908e1))) (q (q (w 0x91416744638456 0x1dc4071888707f2 0xfe643388330786 0x347c1fc88f70fb1) (w 0xcc421c838f100e 0x1b1c12f43f98072 0x2414239817905be 0x2bc0c780af07da)) (q (w 0x63e015859f07da 0x63c148c2910591 0xa343ec886704ee 0xe3c403843907f2) (w 0x124401c83311a3e 0x17f42a78996831f 0xe4248818f113e 0x10e41c788071a3e)))))) (q (q (q (q (q (w 0xc344cf418f8662 0xcc40c7818104e6 0x1284400418f8072 0xcc60c7838f100a) (w 0xfe63b584a10edd 0xe425083b310c1 0x63c250886f031e 0xcc44a9843508a2)) (q (w 0x2242232c18f0302 0xfe4232803908c2 0x840c089530662 0x3732198c18f086a) (w 0x7e2230c3310072 0x201c43a80d10766 0x226401c8867071e 0x1dc40c7888b0942))) (q (q (w 0x47a01cc33108c2 0xa2c40386bd0f72 0x47e01c82770506 0x2641f689750b69) (w 0x9a443384d505be 0x66c01e8e9b08ee 0x1b0c08f8491000e 0x47e44c84a11116)) (q (w 0x9a44438bff0fb5 0x124408f81b11b06 0x63e0688432823f 0x10d20cdc1190591) (w 0x218208fc497023e 0x28c4e44047808e 0x2ac1af82c883f3 0xbc0df43318146)))) (q (q (q (w 0x265404a8342805f 0xd7e1cd82f1096a 0xd0a1c7c5e50055 0x29412f446192ba) (w 0xb246ff825304f6 0xc6c43489c701ee 0x1d14118818b02d2 0x105405488650fda)) (q (w 0xafc06a88670302 0x2184001802b0e82 0x2334678883c814b 0x2a4071829d139e) (w 0xac5a485e1082a 0x18e207bc8670006 0x16d44ed871f0582 0x21a442687a68583))) (q (q (w 0x1d9443080f708cb 0x2a40c08865014a 0x29643382bf082a 0xc07bcd990b2d) (w 0x2fc4662886c88e3 0xa544ec44759776 0x1c0431e81ee852b 0xafc0f684a109f6)) (q (w 0x2940c0886510c2 0xc01587df09ea 0x1c020f7c7a710ce 0x1394529849f0dbe) (w 0x7bc434447f8502 0x7bc2d4847083df 0x119443241ef90ce 0x219c15f88610302))))) (q (q (q (q (w 0x1ab2232c86710f6 0x2ef449180138026 0x1584291847100ca 0x1c0c0f2846514fa) (w 0x1b9c370867b0e36 0x20443a2819118d2 0x29427282bf03da 0x60443281ef0926)) (q (w 0x156a232c86110ce 0x3ab4370871b1d22 0x21840c0886509ca 0x13d42f087e103de) (w 0x1f7c6cc82810056 0x294433800308ca 0x24a441340a58f4e 0x2194052870102e2))) (q (q (w 0x2920f7c7a70302 0x60c00544659252 0xafc0f68c4d0fc2 0x7bc45e89230592) (w 0x17ac3b2866906ae 0x209c0b887090d3a 0x1e9c0c0886508ca 0x4b2005c00301ee)) (q (w 0x366420f40f78536 0x27c434a82c310d2 0xc01588110e82 0x1f843d3818110ca) (w 0xaa096c00b082a 0x4b4164818101ee 0x3de001800b104e 0x27c4096c2c30d29)))) (q (q (q (w 0x29449480f683db 0x21a46cc89b681ef 0x2944088741004a 0x10543f087450006) (w 0x21943d382bf0016 0x20e44da41ef8302 0x24dc0d0805b12b6 0x261414d80071b02)) (q (w 0x17cc43481ed0592 0x7bc3b280f70952 0x2c20a87e10f4e 0xac05288110e82) (w 0x75c0c088650006 0x134462d400b8006 0x176401540a58bb2 0x7be29889c281ef))) (q (q (w 0xb2214bc2970591 0xa6c3fc43578536 0x2e0058866883f 0x252232c5db0055) (w 0x126c4d740958676 0xaca238c8990872 0x11c408282b39a3e 0xacc01c41058072)) (q (w 0xf5c5cc42b386be 0x76413a44718f8a 0x126c238807283b3 0x115a039c8990072) (w 0xb1447684cf18fa 0x9c46f80730e92 0xdac4018337034a 0xacc21c88990936))))))) (q (q (q (q (q (q (w 0x175a039c039020a 0x288c2a08449088e 0xdac17882c50656 0x69400f802700e6) (w 0x200c01c81050922 0x226424d836b066e 0x200c0b982b30872 0xacc21c88990936)) (q (w 0x59446240398736 0x6ea039c33d0726 0x20cc21a82e30ca2 0x16c08841059116) (w 0x26144318c79000e 0x9f413d82c904f2 0x8060d082008223 0x2292159c93700ed))) (q (q (w 0x9dc1cf811112be 0x9f413c827b10c6 0xb2413c895c8223 0xd74016443984f6) (w 0xfc658835900ae 0x16c497899904da 0xb244c28d81000e 0x9dc0888439005b)) (q (w 0x44613d827d04f2 0x9f613d82c91472 0x9e413e80ef0a71 0x257413d82c90222) (w 0x44613d82c904f2 0x27ca13cc5930055 0x257c1a1427b8816 0x10e614e827b04fb)))) (q (q (q (w 0x111e40e81811035 0x2c21cc39b0871 0x10b401544718426 0x271c1dd8876885b) (w 0x504001889f1376 0x223418d8a168283 0x1d3c0c0889b0282 0xac0078111113e)) (q (w 0x30c4b541418006 0x1a5434884818592 0x13d40a18bcf151a 0x8c404c81110b2e) (w 0x2c001802b001e 0x4b439f44878426 0x4b6001802b001e 0xac0078e4f1379))) (q (q (w 0x261224ec0d50006 0x1274342862506ee 0xe409682c918f2 0x121c40e874d1116) (w 0x2c08881690462 0xc015800f0426 0xd7c6f243778132 0x35415f808d1116)) (q (w 0x121e44c82130016 0x22a42438697179d 0x4444c282251c9e 0x264001802b001e) (w 0x84c0058c7906ee 0x3314090863a890f 0x168c32b871b0e1a 0x1324117821f0b42))))) (q (q (q (q (w 0x64c13086871152 0x222c4bc808d04be 0x3540888253057e 0x1d34001802b001e) (w 0x12d4396847a811b 0x184425983c51066 0xac00780d504a6 0x121c164808d0006)) (q (w 0x2641bb84471132 0x3544718682811b 0x226404681938bca 0x2361bb80030056) (w 0x3a130c00303ae 0x50c001802b036e 0x1a545648bcf0c92 0xccc0dbc1110d22))) (q (q (w 0x2f3c5648adb043e 0x3c08886910d2a 0x120423dc0030056 0x3c54682130016) (w 0x2640a180030056 0x23413081810e96 0x3644672408d86ee 0x2c08889dd0d2a)) (q (w 0xac007808d0426 0x26f416442618006 0x3543a5847b06ef 0xc015800f151a) (w 0xb22130c2610286 0x50c546847b083e 0xac00781810e9a 0x200c4bc441f8006)))) (q (q (q (w 0xf1412f883302f2 0x2c08882531152 0xc015800f0426 0xccc0db8376890f) (w 0x4bc0d9807700f2 0x1d340a18a8d0bbe 0x2f3c10f8ac901aa 0x3c08884870d2e)) (q (w 0x107c29d80030056 0xc01582610302 0x6de0c98898825f 0xb24130c4030759) (w 0x1d340db812d06ef 0x2c09781d7103a 0x234001802b0426 0x84c130800a825b))) (q (q (w 0x4b405182c9011a 0x2c04683ac825f 0x22f44b9408d8426 0x103423041b78d2a) (w 0x986109800b07f6 0x9842f581b701d5 0x4bc0a1808d07b6 0x44409680a30592)) (q (w 0x236001802b001e 0x4b63a681810e95 0x4be00181930055 0x1c4423782050e09) (w 0xbc46f2419385fa 0x5a4109800b1116 0xac00781111132 0x1ca4097808d0006)))))) (q (q (q (q (q (w 0x4be0a080030056 0x2c2ed839b0865 0xc015812f0426 0x95c17c8006836f) (w 0x13a46734205930a 0x89419c80831116 0xc015800f0222 0x50c0a0808d05be)) (q (w 0x2c0db8205025e 0x5ac0a0808d0426 0x6de09782bf01aa 0x205c0c080251111) (w 0x9212bc88b0e8e 0x4441e2880d0e7a 0x4bc001802b001e 0x1840db40258282))) (q (q (w 0x50404682130016 0xd0403881fc80c3 0x22f4066807480e3 0x3ac34a85870d02) (w 0x10cc0c980710bd6 0x50c0078111061a 0xc0158341025e 0x84c00582f1004a)) (q (w 0x24c0378141011a 0xafc06a816f0112 0x95a030c061025e 0xc015800f0222) (w 0x812038c141025e 0x2c03080710672 0xc015800f0426 0x5ac0a0808d05be)))) (q (q (q (w 0x18609782bf01aa 0xac0078339125d 0x50404682df0006 0x4bc15f80d502d6) (w 0x26e2036c06100da 0x22f432140758536 0x1a5405385870db6 0x4442f58a8d01d6)) (q (w 0x37b42628143001e 0xc015812f0736 0xbc4012812d088e 0x84c005806d00e2) (w 0x37b403a8141011a 0x4941cd806d00e2 0x35415f816b00c2 0x4bc04682130016))) (q (q (w 0x60441840258282 0x2614130820e80c3 0x94109800b0536 0x111c096896e804b) (w 0x13cc26f84e9117a 0x1a54053809b049e 0x17ac54680eb0106 0xac0078111044a)) (q (w 0x4bc0a181410006 0x2774096847a80db 0xb2405186910d2a 0x504097806d004a) (w 0xc015800f0222 0x1860308832804b 0x11c416480a30c21 0xc015800f004a))))) (q (q (q (q (w 0x1b42078ad080db 0x1c601282130016 0x178444c803906f1 0x1b42078db900e2) (w 0x1a5c33282130016 0x94238800f1bf2 0x1c60a180030056 0x4443a6831b1115)) (q (w 0x1c4001802b001e 0x1d62f0896080e3 0x2c036840f00e2 0xc01580250426) (w 0x1b4207807480e3 0xac01282130016 0x1b3444c40758006 0x84c036807100ea))) (q (q (w 0x165c44c406d804a 0x164c15f831700e3 0xc015802500da 0xac2c9859680eb) (w 0x226012806d0006 0x8940c18a1303f1 0x222c250802508e2 0xc015800f0112)) (q (w 0x332c164400f80ea 0x1b42c9800f00eb 0xac01282130016 0x1f0c55d400f8006) (w 0x9403686a9001e 0x84c00580030056 0x965a2802a801f 0x11da036c00f009a)))) (q (q (q (w 0x1c25b82f50342 0x21c44c283bf065a 0x1b415f8063073e 0x8040034063801e) (w 0x21c40c089850896 0x1b43b982bf033e 0x18e031800b001e 0x269c221858715fd)) (q (w 0x8b4274808313a2 0x44400781810ede 0x126c08982b68107 0x6043b787ed0106) (w 0xac031806d0ee6 0x1fa2031c00f009a 0x13d4052408389ea 0x3c0c0804d0056))) (q (q (w 0x13401580630106 0x1340eb4063801e 0x7bc1644083801e 0x23c449589aa8113) (w 0x224c43983b30016 0xc1c1b780830302 0x24a4418827310e6 0x6043d8806d1136)) (q (w 0x174209408d9126 0x46403b80ef007e 0x16c05a8de3021e 0x24dc003895b0342) (w 0xfe478829b130a 0x15641c084e91069 0x1d8c3da405d8abe 0x120c2c485851ca2)))))))) (q (q (q (q (q (q (q (w 0x1c0445c8689117a 0x148402e86ff0e12 0x24ac13a80ef058e 0x38c2cb889311f2) (w 0x8b406889290222 0x1b40318083007e 0x234007804d0056 0x1bc0da8892807f)) (q (w 0xbdc2ef4005800a 0x1dc495821504ea 0x1600280d1110e 0x1c0bb89ab0791) (w 0x3c026802b000a 0x1fea002c03f00c6 0x2ebc010403f8016 0x176448803e809b))) (q (q (w 0x1222031c00b1861 0x2d14010406d8552 0x23615780208107 0x27ba010c7290041) (w 0x60450740938302 0x3360c08388814b 0x6f2075c11102d1 0xa3c01f41198302)) (q (w 0x4be0888bf8824b 0x26d20a0c2870405 0x1284470416b8332 0x5de25088dc82df) (w 0xd820c9c2d90d6d 0x4444aa419f8b22 0x6d600787608343 0x293a0dbc2870bfd)))) (q (q (q (w 0x10ac05c41bd8936 0x7be13f88ea8173 0x11320fec00f11d1 0xa0c3ee420189b2) (w 0x81624987a28407 0x117a050c2870141 0xf042c5420f8b1a 0x7c614381f0842b)) (q (w 0xaa12bc5ed0055 0x179c01542618bc2 0xa3e2f1802a84e7 0xaa14dc5f10055) (w 0x14dc01542af8a76 0xb1e29f802a856f 0xaa16cc5430055 0x150401542f78862))) (q (q (w 0xc6e27a802a862f 0xaa196c5490055 0x17740154341885e 0xae2ef802a86c3) (w 0xb22081c1030591 0x42c16440ed81da 0x41e08382c88217 0xb22077c0ef0591)) (q (w 0x17c1644389881a 0x2de05b82c880bf 0xb22155c2ab0591 0x103c16442b18562) (w 0x55e0ab82c88793 0xb220aac1550591 0x304164415b82b6 0x30e06182c88183))))) (q (q (q (q (w 0xb2205ac0b50591 0x164164405b80b6 0x52e0a582c880b3 0xb220a4c1490591) (w 0x101c16443f787ee 0x100e20482c887f7 0xb2208bc1170591 0x43c1644115822a)) (q (w 0x33e07980ce821f 0x5b2164c0f30831 0x2d400340f381e6 0x101e1db87fc82db) (w 0x101e20380210eb5 0x10602080b501c9 0xf2c20340b5931e 0x101e13b83268797))) (q (q (w 0x7f2204c52101ed 0x7f60c181b50cce 0x246c1d684491375 0xfc25b82f11276) (w 0xc44191440d8796 0xf2c01f82f1081a 0xd8c164440d896e 0x24ec48d83ad07a2)) (q (w 0xbc425b840d1c72 0xf461e5803f116e 0x38c22d8c170de1 0x29a407b440f8dd6) (w 0x1bc420785210a4e 0xf245e38c90881f 0x1bc414f83cb007e 0x107e1cd86a48833)))) (q (q (q (w 0xf2414f85c50832 0x3e220cc3cb007e 0x26e435080e7002e 0x4ec12d83c5049e) (w 0x20c3ad80a317e6 0x17141cd8a9107b6 0x1354271851704f6 0x31a42348857053a)) (q (w 0x194c34089351936 0x124c39d8419081e 0xfc0c5845b0de2 0x1be207cc79d0796) (w 0x165a14ec1c90cda 0xef43c2440f94d2 0x1bc45e3879c8833 0x44c4008415081e))) (q (q (w 0x22dc3fe84190fea 0x32a207c3cb007e 0x106620787d70952 0x12c43fa80830fa5) (w 0x10bc28b8854885f 0x182a217c3cb007e 0x7f63e881fd0a2e 0x1d6c0fe841f085d)) (q (w 0x12c43ce87f50106 0x1f5c1e5803f0de2 0x32c20c8801081e 0x2002065c40f0fae) (w 0x1f5c06588b701f2 0x32e1e5803f081e 0x22ba07cc3d70055 0x29620fec923018a)))))) (q (q (q (q (q (w 0x1a4c48f803b04ee 0x44c44987f51002 0xb9406588090f0a 0x1412207c4150302) (w 0x23e420744198cc6 0x165c75d8cea881f 0x13a43c2828b078a 0x60417280cb1012)) (q (w 0x1fd4378849b082a 0x31447d441f881e 0x24a41e5803f083e 0x165c0fe8cea883f) (w 0x338c5e386e10e36 0x1bc4207841f1002 0x32c40483cb007e 0x25c20fec79d082a))) (q (q (w 0x9dc0b4440f86ae 0x7f43eb879d0ff2 0x107e37880cb1012 0xdda0edc96d03b5) (w 0x149c07b4377826a 0x35c13a442f8a42 0x110e1de87fc8863 0xeb2224c44f1109)) (q (w 0x11245488ded0712 0x20041e5803f0736 0x26846018277083e 0x120406581fd0fae) (w 0xf2c01f8c031342 0x11260fe87d70196 0xf4620f83d11001 0x842fd890b1245)))) (q (q (q (w 0xb94042875b0b2e 0x11e426a88ad0f3a 0x20240fe87d70302 0x1fd420f88010196) (w 0x246c1d586f107a2 0x1fd21e8c3cb007e 0x200420684438886 0xf4409a875b083e)) (q (w 0x1c22206c3cb007e 0x60c17287f51696 0xa843ce84b705c2 0x32c378818108ee) (w 0xeac3ad81fd0fae 0x4d40618007081a 0x246c20f880107a2 0x1a170c3cb007e))) (q (q (w 0xe6c17042e58186 0x2d8a170c3cb007e 0x107c40080211252 0xfc18a844287a3) (w 0x1d6c20f88010796 0x4f43fa431587a2 0x1bc44b68311036a 0x107c40083cb007e)) (q (w 0x7f43eb875b0f3a 0xc54390866907a2 0xf6c4c081da827b 0xf2c01f86f1075a) (w 0x107c40080cb1012 0x110a0dac2e10892 0x1d6c09e81b505e2 0x20041e5803f07a2))))) (q (q (q (q (w 0x26844af413d883e 0x7f43eb80cb04ee 0x76e09e8112836b 0x32c40481690de1) (w 0x6d43ce81fd0fae 0x4f44c741b59002 0xfc0da82fd05c3 0x25ec5eb41b58796)) (q (w 0xbe42b742fd8316 0x6d41e5803f05c2 0xf2c025803e836b 0x12e0fe87d70196) (w 0x200425486b30a5d 0x1ff40ed8d0285c3 0xc5618b80f685f3 0x12c0fe82210fad))) (q (q (w 0xb8437880cb1012 0x4f417c83ff1522 0x6d4186839b075a 0x76e0ed83cb007e) (w 0x246c4e682211001 0x4f40da804b03b6 0x32c40481fd0fae 0x133407b404b8de2)) (q (w 0x6d60258806827b 0x103c0edc05b000d 0x4540f5827083fb 0x12bc22a411581da) (w 0x32e4f180ca83d7 0xaf2110c2ab0b85 0x60443342e1877e 0xb862a6806105c2)))) (q (q (q (w 0x46617082930231 0x46414988ab0a59 0x2d4472985fd05c2 0x4662fe82e10526) (w 0xbbc2b9848d0645 0x17f420e83430a12 0x1e2c1a142e1895e 0x1c2fe82e1071a)) (q (w 0x1e3a08cc1b10232 0x3a2a08cc1190bfa 0x99613288ff004e 0x1f208cc2930231) (w 0x201a170c875076e 0x6042a6807d0426 0xfcc194886685df 0x1c6c24242f98302))) (q (q (w 0x104400088a90682 0x1f41db88670122 0x264429e88750ed2 0x12443d9857b092e) (w 0x64414384cd140e 0xf6c2a680a5194e 0xe4c2ea836309aa 0xaf444f81270fb2)) (q (w 0x219a191c1811116 0xfcc039c07305c2 0xb860c0854d0646 0xb84049835f00e5) (w 0x1192039c1810a9a 0xbe2170c3cf067a 0x60417082dd00e6 0x281c25187b285c3))))))) (q (q (q (q (q (q (w 0x49c3ec82870322 0xf6c16e80731066 0x24c44580a509aa 0xaf40c0889f05c2) (w 0xb8465384cd01ee 0x1ce1b18181067a 0x1192170c191140d 0x84c00542f9879e)) (q (w 0xca63708b9e8647 0xd8e390871b0d12 0x66a194c8a90651 0xa5c13343018602) (w 0xf2e0628266876f 0xa7c2e043d18562 0xc061808376881b 0x22120fec1fd0335))) (q (q (w 0xb5a02dc06d00b6 0xa6c07b406d865a 0xa6c16b441d855e 0x3c3ec4245848a) (w 0x222c24f8832883f 0xadc07b44439132 0x1136039824c8893 0x60b285d50001)) (q (w 0x11561ab80ed04dd 0x66a22fc0b704cd 0x3140ef41db83b6 0xa540ef4461816e) (w 0x16fa0efc2b5057e 0x104156429584c2 0xafc23083b68083 0xede14b89d4855b)))) (q (q (q (w 0x2a230c58f04d9 0x840b98b710766 0x714218400b9116 0x218433d81e10736) (w 0x27fc49183b30e42 0x38f40bc8025111a 0x84068800b000e 0x8b400182ad04fe)) (q (w 0x222c0ef81811112 0x1dac1dd81d68017 0x21bc44580030016 0x77e09e83428017) (w 0x33bc37a86cf0685 0x60420a85bf055b 0x2c40085f9054a 0x11a61c087cc8863))) (q (q (w 0x165a237c5f91155 0x1564293847184ae 0x5c441681130936 0x2004491871d0c82) (w 0x1eb411489ff0016 0x22340c08889082a 0xf2c02344318862 0x2c400843106da)) (q (w 0x2e00588010972 0xb44169823902cd 0x8e60ad8076808f 0x66a005c00b1115) (w 0xb4a1c4c38900be 0xa6c1b6843182ae 0x120614d882288f7 0x23fa22fc36d08bd))))) (q (q (q (q (w 0x27a2242c1a9004e 0x9cc4f44487854a 0x100c1104489854a 0x14543c783428443) (w 0x1236154884b137e 0xb4c54b820d05a1 0xd0a106cc6f0526 0x7d4138449d96a2)) (q (w 0x8342fc888a83eb 0xc012888a841b 0x1032012c20d1002 0xb4a106c40304f2) (w 0x12961ab880102be 0x166c13684d10915 0xd5c252800301ee 0x1802252c88b0302))) (q (q (w 0x222c252831b0afa 0xb5422a867c894b 0xc0216ac15f0166 0x76a180c091026a) (w 0x45433e41db86ae 0x12b617281da822b 0x95c16944b392e2 0x21841e084a4896f)) (q (w 0x131640081c10ed6 0xace0ad814b0565 0x25c4256838304f9 0x200405984c50712) (w 0x2004059897105ca 0x200405982b3098a 0x13161ab826e895b 0x9b403b80570d69)))) (q (q (q (w 0x1c1ae8359126e 0x3bc076810b0826 0x1dac01281db098a 0x12b400587e7001e) (w 0x5b42078357094a 0x12b4007876b081e 0x9f202bc00b0fce 0x4d41cd83570712)) (q (w 0x12b4007876b00ae 0x24da02bc00b0fce 0x5540a4807706ae 0x3c3b5805701db) (w 0x15e00587e7095a 0xcb4085c29105a5 0x27fc4c1414982be 0x1f9c012888d050e))) (q (q (w 0x75c44541558016 0x55c14884b682db 0x6044448303036a 0xa1c1e0876b1116) (w 0x1eb40b68025111a 0x76e02b800b0fce 0x34429084330055 0x12444d385871c1a)) (q (w 0x166444489ff0736 0x9444682870302 0x1eb402b822502da 0x2c3f3800f0ed6) (w 0x76e44581db10c2 0x76e0ed84711001 0x19e14d829100cd 0x18040edc1db1115)))))) (q (q (q (q (q (w 0x57c2be810a84fb 0xc2a085c27d1116 0x6f438e864102e2 0xa1c0c0888902aa) (w 0x1eb4012888d03b6 0x42c02b800b0fce 0x1cc30240579116 0x42e1c984af03d6)) (q (w 0x165a0aac22b008d 0x12e44454171865a 0x5b60b680031002 0x7b444481811115) (w 0x5b43d688010e8e 0x1f9c012888d00ae 0x2e02688170016 0x2c3b583bb10dd))) (q (q (w 0x1ec2005c88b02da 0x9600584350c1a 0x201c3d980eb1131 0x15e005815d0042) (w 0x226425086af0831 0x13bc082416d8502 0x201c3d98225030e 0x15c3ec84150042)) (q (w 0x125c1a441058016 0x329c15b81eb19c6 0x11641fb83fb00e6 0x8940c382350726) (w 0xc02039c16d067a 0x1cc08287df052e 0x201c3d9816d067a 0x15c3ec84150042)))) (q (q (q (w 0x1da02bc2350016 0xd4a039c93708aa 0x226c55881058806 0x76e1188a1282db) (w 0x51c419887b1069 0x44464b86e703b6 0x51e11884a10316 0x1640cd895f05f5)) (q (w 0x26449b845500ee 0xd5c0c5811104be 0x8d40c584a103b6 0x1f640ae816d036a) (w 0x5b602b800b082a 0x5b43da82790209 0xb8c4c6410580ae 0x226c55880610806))) (q (q (w 0x61c64b81470dce 0xac42e04147844a 0x227c13c840302db 0x2ec20edc7d90042) (w 0x19a412f81c30132 0x8940c381110d12 0x31a418b84d28387 0x34ec0e281c30dce)) (q (w 0x226c27283290cee 0x8d420182fb089a 0x2c0c381db0222 0xc5c10884d283d7) (w 0x10b46348acb00ee 0x1b9c1c583950682 0xc6c0e1845908a6 0x2c44f889b049a))))) (q (q (q (q (w 0x8340f581db046a 0x51e00581db028e 0x128444d80291131 0xa60058953086a) (w 0x226c0e184e50b01 0x9e403a41c3830e 0xfc1bb82df0386 0x41411a8029028e)) (q (w 0x15c0ed800b02ba 0x21ec3d94075836a 0x15e02b80750f6a 0x1f420a80eb0fb1) (w 0x6d41cf82130632 0x3c075807c80eb 0x1d4131803e820b 0x4143b940758016))) (q (q (w 0x2c03a87d9001e 0x5b420f4075836a 0x51e13c84030a1a 0x1d20b6c2630fb1) (w 0x1d602b81b5028e 0x20ba0e1c2630fdd 0x76e005821307f2 0x66c1358023114d)) (q (w 0x4c40c282ca8047 0x8940c382970046 0x244140800b09de 0x1d40ed803f018a) (w 0x15c0da81050fb2 0xf2c01f40238016 0x8c14b805705de 0x15c00581050fb2)))) (q (q (q (w 0x75c44f4023836a 0x15c0da81470046 0x1e6c263817e8047 0x1e7402b8755001e) (w 0x10413440238046 0x15e216839c8083 0x86c13a407588ca 0x8444c414781ee)) (q (w 0x5fe3ec815d01d6 0x18940108c9f1131 0x240ae80290d0a 0x8c3ec800b0316) (w 0x62c0044185836a 0x2c0bf81848013 0x20aa0bfc1b5007e 0x61c1f684a10bd2))) (q (q (w 0xe444154185844a 0x2c20a818707da 0x76c08f800a83b7 0x8c0108415044a) (w 0x47e0bf803f036a 0x92a02bc05706c1 0xc5c0a880770882 0x38411b41db85b2)) (q (w 0x16dc25d83110dc2 0x34402b852103b6 0xaf444c84e5044a 0x20cc20a800b0042) (w 0xaf401480210356 0x8401f81b5113e 0x227a014c11f02fe 0x24640108415030a))))))))) (q (q (q (q (q (q (q (q (w 0x8c0148279071e 0x5fc005803f036a 0xe1c34f85328053 0x2bb452685b70412) (w 0x1b8453581e109e2 0x3d4390871b0cf6 0xe444f387011dbe 0x9fc112818707da)) (q (w 0x1d6202bc4e50942 0x25940758057082a 0x84c014807d0426 0x6d4011800b007e) (w 0x15e27d84188053 0x128407587d9082a 0x5740eb889881c3 0x51a08fc0e10fb2))) (q (q (w 0x33a41cd80d101ae 0x38408f8021082a 0xa40da80230016 0x47e204855881c3) (w 0x215426a83290e06 0x4440eb889f04f2 0x77a0aec2310316 0x5743ec417f92a2)) (q (w 0x2c250802901c2 0x5fc3e3415d836a 0xe6c13c840110aa 0x3840ae8021113e) (w 0xaf444c415d8052 0x3840ae8021113e 0x57608287d881c3 0x5fe0ae841f12c9)))) (q (q (q (w 0x1cfc34c8641023d 0x12842cb82310ee2 0xe644d6411f89c2 0x1a5449a88bd09f6) (w 0x47c18d87710e7e 0xa0c0bf84a109c2 0x61618d8ce8823f 0x6d4005841502fd)) (q (w 0x36f424141ab81c2 0x6140ac807083b7 0x6d400580e1023e 0x76a0acc0290046) (w 0x1b7445c80f70a42 0x56424b845b19c6 0x6140d580710302 0xa400580e1023e))) (q (q (w 0x1a62038c023036a 0xdc01d8035068e 0x8940c382430596 0xc6c67484e50942) (w 0x165c311889e823f 0xe7c20a827f023e 0x4e4014800b02fe 0x6d4070807112ca)) (q (w 0x843aa40238046 0x1e7407f80a9001e 0x37c4ea40218046 0x8c01087b28053) (w 0x8e1ab80728043 0x184c1138b691249 0xf0c1f082e90f42 0x8cc3e786250156))))) (q (q (q (q (w 0x13bc14382e1069a 0x64446786851162 0x1e9c5a7882680e3 0x189401286bb00e2) (w 0x233c34288b11d0e 0x9600584ef0322 0x782038c2af0215 0x524010407384aa)) (q (w 0x942c486148157 0x2c27781910d76 0x1a144588ce3117e 0x2c0c882870d96) (w 0x107444c40258302 0x42e0b8802081c3 0x1a8c36d82eb05f9 0x7941aa80510c6a))) (q (q (w 0x19dc01b803b006a 0x8a417083291272 0x13bc14381910942 0x128427085068077) (w 0x526487811f8316 0x1b20acc08d0ea9 0x1dc40b288990482 0x125c03841718042)) (q (w 0x2c2778507086a 0x5c2038c021065a 0x47c44c80711b96 0x1ecc00587d912f2) (w 0x42c44f88670f76 0x1c60558021065a 0x1b408fc0d10cf9 0x42c010877102ca)))) (q (q (q (w 0x2acc0c6819280db 0x18944588bd709ae 0x97c1f183ef0d0a 0x25e414480a3140e) (w 0x1ecc00584a10fb2 0x2c0b8ca8901c2 0x28c12f86851162 0x1eac4bc87d90512)) (q (w 0x5fe3d98021065a 0x15d4290819f10e9 0x841968833097e 0x616005845b0f66) (w 0x11641ff83f3194d 0x15e416382b702ce 0x90420e81850726 0x22e40bf84d51a26))) (q (q (w 0xa24051825f0cfe 0x1b43d587d912f2 0xe7c0558021065a 0x42c44f87b300e2) (w 0x51c1b380d680db 0x59416b876905e6 0x843b88167865a 0x5fe036810b0156)) (q (w 0x5c20c2c28d04d9 0x1f6420886851162 0x2c27787b3073e 0x1c444f806d02fe) (w 0x1eec010810b0156 0x262a036c021065a 0x1c616982d102a6 0x16fc67784cd0a35)))))) (q (q (q (q (q (w 0x1f6404288328157 0x3da042c7b31132 0x1c6010832d00e2 0x2c22d895308cd) (w 0x8414980708217 0x128402b402180da 0x60447a4057882a 0x8ec02c86f280db)) (q (w 0x18fa02cc4550046 0xba410f822f0cae 0x684343869505ce 0x2bc004842712ee) (w 0x226402c813f00e3 0x62c1f2810500da 0x4b408883bf00c2 0x6e407a405981d6))) (q (q (w 0x2c0f383e500b2 0x1660da803f0042 0x15c48c818117c9 0x1e7c05b804080af) (w 0x44c2db86e70d3a 0x60448c8cdb106a 0x89402b8319113e 0x2c02c87d9082a)) (q (w 0x1060da803f0042 0x10402ccc050041 0x5bc48c4041807e 0xa72036c521055e) (w 0x384c04b41058412 0x13bc698409780ee 0x1c40764153844a 0x4440c580eb025a)))) (q (q (q (w 0x54c1f287d902ba 0x15e01f80570262 0x2c02b81e70041 0x6d4020803f0042) (w 0x8a020c03f00b2 0x8e20780ed13ea 0x44029894715b9 0x6fc5da8e37043e)) (q (w 0x195c31286970376 0x1a14454897f0c6e 0x19342d886210d0e 0x136c0a080eb177a) (w 0x4440c5834b09da 0xd3a008c13f07d2 0x1c6c34486e10772 0x50401180110e42))) (q (q (w 0x6042cc88730922 0x3ac0c58111073e 0xe240778ca68023 0x3b44af802384de) (w 0x2faa029c13506ae 0x19dc33c88a90e3a 0xf5c13a81c51a76 0x13bc24b82af0056)) (q (w 0x15e010800b0282 0x1c3407e801908e9 0x25f410f863b0242 0x195c34b8bb51c6e) (w 0x16c434388a912fe 0x4fc1f48bbd0c9a 0x62c1a584ed09b6 0x48c1e640198222))))) (q (q (q (q (w 0x161c19f83710242 0x25f44648be1043e 0x1a743448bb51c6e 0x13b400c87150e42) (w 0x62c088834b09b6 0xbdc03b401987d2 0x15dc1c68ca7072e 0x7a413a81f30396)) (q (w 0xabc01583d704de 0x124421a8497129a 0x226402b80530032 0x4b422380210022) (w 0x5743ec800b01d6 0x460da80410016 0x35a00cc71b1245 0x7840e2827507b2))) (q (q (w 0xfa407a87210cf6 0x15e2778225052e 0x16643a818110e5 0x8400580570829) (w 0x6d46cb826701a2 0x10405f826902f2 0x6421440578022 0x1d7c0898ead0dc2)) (q (w 0x1f40c384ef08fe 0x94c1cf84150ee2 0x84005801100ae 0xb2008c1b50082) (w 0x25f200cc35712be 0x1f02016c2311abe 0xb2c0b78057826e 0x1a5c3818bb5025e)))) (q (q (q (w 0xb400c84e50652 0x60444d84a10462 0x4443b9874f113e 0x2c01087ef0316) (w 0xcec03781d88033 0xe6c16480f301ae 0x2ffc00f83ad01ca 0x9a41db81730352)) (q (w 0x2fc010841501a2 0x1dcc02081b50032 0xe2455340118022 0xd5c09a895f01da) (w 0x10400887550736 0x148438c802a8033 0x11fc3d08113040a 0x2c1cd80190322))) (q (q (w 0xa8c3cd81b50042 0x443da87b30082 0x154c60c89668033 0xccc09182c10702) (w 0x38c1018e370446 0x1c8434e87151172 0x190424889870e6a 0xa8c1f485b50e3a)) (q (w 0x1e6c0c086d70b32 0x2c01087b51b7e 0x440da87b30032 0x10400887550052) (w 0x4437680208023 0xfc007816c8033 0x5c175401f8426 0x1efc0f286c10d46))))))) (q (q (q (q (q (q (w 0x1a541f38675126a 0xce42c2890d088e 0x13bc14081a70bd6 0x7c0e38225030e) (w 0x840a182130016 0x1f6200bc0110032 0x84c01f800f056a 0x8942778202803f)) (q (w 0x2c00c8017003e 0x70a00bc0110042 0x202406a8319001e 0x13c454980508033) (w 0x19d449a81e508da 0x272c34a8037006a 0x11a4133827713ba 0x60444d84a109ca))) (q (q (w 0x1fbc06281430426 0x227c0c38225001e 0x35418c800b0032 0x5c00888090042) (w 0x3c15a87ee8033 0x4440480d50632 0x60444f401f802e 0x7c39980299136)) (q (w 0x2c00b88090032 0x3fc3cd40178042 0x5c00cc79d001e 0xed430440118022) (w 0x5e1e385bf0b82 0x7e130828f1131 0x17041da85970311 0x156201ac3c70b7e)))) (q (q (q (w 0x20ec09782cb00ae 0x135419486970e06 0x12843ec818b0222 0x171201bc74d0462) (w 0xd413080371b86 0xd60058021078e 0x4401a801f002d 0x165c43a4017836a)) (q (w 0x1a5c1d989f1003e 0x1f6400b80091152 0x6d400880210016 0x10e401f4009882a) (w 0x198a004c0110012 0x82c03d82b90caa 0x5bc0f2813706fe 0x19dc70082cb02ee))) (q (q (w 0x139419486970e06 0x4440c382250942 0xd605580f6802f 0xde00f8e530b76) (w 0xed401b829f0b7d 0x6d40048017003e 0x1034008800b0042 0x6d40048017003e)) (q (w 0x1f64008800b0042 0xde0578610802f 0x3322020c39b1ca5 0x226402085bd0892) (w 0xb403e801f0106 0x2c3ec8037007e 0x2400880170042 0x11f42324017836a))))) (q (q (q (q (w 0x4428680d1005b 0x63c23240418042 0x1042de86f500af 0x24008850d0a9a) (w 0x16e448140418042 0xe7437a81d480df 0x5c020806f0a9a 0x23cc00880090a1a)) (q (w 0x10600880170a1a 0x344644802d0041 0x10400f807d002e 0xa6406640178022) (w 0xe6c0c4402d9132 0x3c1e887d88083 0x1ccc0da8213007e 0x84008800b0012))) (q (q (w 0x165a004c017036a 0x2400f802d003e 0x3c10987d9007e 0x2600b8011036a) (w 0x1ecc00880830ea9 0x2600480190012 0x19c008c4711131 0x9cc15582d2802f)) (q (w 0x7e0a0889a8033 0x1eca00bc0170011 0x4c0f2402d809a 0x19410089b302ee) (w 0x207444f8229050e 0x1c0c23887b30032 0x1b9c370867b0e36 0x55c3ec819118d2)))) (q (q (q (w 0x2c00b849309ca 0x3852009c0090042 0xa6c0698a97048a 0x662388899002f) (w 0x9cc07b85211831 0x1c6c4918471113e 0x31a436e86e11172 0x4c3ec80e30032)) (q (w 0x4e00480210016 0x2402a847b1131 0x2424087b08033 0x2dcc671403f8026) (w 0x226c277828b07d2 0x6401f84890902 0x4c00480210016 0x22ac15282ac8033))) (q (q (w 0x4c00c854d04e6 0x2dc457403f8012 0x30b4370871b1246 0x1ecc0c3803f113e) (w 0x4c02a82bf0042 0x4e00580190012 0xd200cc02d0011 0xed4729402d8302)) (q (w 0x262a01ac5bf0b82 0x119416982d10252 0x2aa01fc29101ee 0x95c0c080f70526) (w 0x1fe202ac7b30012 0x1543da89230522 0xb3463486e10e36 0x2c3ec80090042)))))) (q (q (q (q (q (w 0x9cc01a889880cb 0x13440fd40678556 0x9cc033854d01ee 0x2413982ab005a) (w 0x22e452580f6805b 0x116c3b881f90cfe 0x19e139849701c6 0x1a14458884f1505)) (q (w 0x125c22d876f03f2 0x1432037c1810fb2 0x31a4373868903f2 0x2c016806700de) (w 0x1943ec80130012 0x125c0a0889e805b 0x7e0c0801e80cf 0x19c037c257007d))) (q (q (w 0x227c1f481b680cf 0x7e4491877280e3 0x1b9c37086890e36 0x19c038801f18d2) (w 0x1f640328497005a 0x4c00480210016 0x2449581848027 0x25042e040138026)) (q (w 0x165424580f6805b 0x19e026800880cb 0x1c6004806f0f65 0x196407d80e7028d) (w 0x1d54390813b0146 0x95c03383e91246 0xa143d982cd0f6a 0x24010805500e2)))) (q (q (q (w 0x16a401640558fb2 0x24139803e805b 0x10cc10d802a80e3 0xbcc153826d0057) (w 0x84148841d059e 0x1ee00481570026 0x107444c83c10075 0x20743a6889f0ee2)) (q (w 0x7c45f84348077 0x1bc01d40838016 0x24010807100f6 0x15400587d90026) (w 0x71438780088077 0x1284194867703c2 0x2264037c4e50452 0x64400980090232))) (q (q (w 0xec14280550016 0x128407040718fb2 0xa14009800905c2 0x841f4800b09de) (w 0x1543ec8071113e 0x243c02e40718076 0x19c038407b8302 0xf1445f80608157)) (q (w 0x4c010806f00fa 0xa1402a800b0322 0x2412b87d90076 0x20d2037c0ab00e2) (w 0x248c3b983c5117e 0x1394142819106c6 0x1bc03380830942 0x15401d807104ae))))) (q (q (q (q (w 0x24010800b0fb2 0x1074004403b8026 0x3fc01d40558026 0x1be026889880cf) (w 0x4600480550021 0x15612b8273113d 0x1c601d84870011 0x1540388065113d)) (q (w 0x3da032c0130012 0xf942f4870100da 0x128401d80130fbe 0x84032800b00ce) (w 0x3a5c133406d8022 0x4c03682570362 0xf2c01d800906da 0xee01d800906da))) (q (q (w 0x78426b817d0209 0x1c0433d86e102de 0x248c46887210e36 0x84032803b0516) (w 0x128427281870026 0x19c00882290016 0x24139830f0023 0x17041da8ac68027)) (q (w 0xee05989bf19de 0x19600480110381 0x19e01083c10a19 0x140409282f9158d) (w 0x19c43382950a2a 0x4400482a904e6 0x15405840138026 0x21a474a802080cf)))) (q (q (q (w 0x44004801300ce 0x26fc13d849c8027 0x4400482730552 0x1542cb889e80cf) (w 0x4e00980670012 0x1d5202ac5cf0ee5 0x5c00440198032 0x5e004804d1132)) (q (w 0x262400883730011 0xa242da871b0dc2 0x4c270802107d2 0x1f6403280170016) (w 0x5c2388770802f 0x174a00bc0190012 0x2b0200cc8bd126a 0x40c13840658706))) (q (q (w 0x24059836880cf 0x9ba036c0170022 0x1c607d80e70456 0x13842da87210cb2) (w 0xa2409d83e9059a 0x195c03840838146 0x20c0c5825f0d0e 0x4ec00580090022)) (q (w 0x4c144802107d2 0x1f6400b806d0146 0xd2004c011082a 0x219a008c5fd0556) (w 0x4444c401380ba 0x2400189270052 0x30e42188c6e8023 0xc49380290556)))))))) (q (q (q (q (q (q (q (w 0x332008c0110012 0x5e44c88670bfa 0x249c44c8be50479 0x182010c0090006) (w 0xefc03e8921011a 0x249c00583c107ca 0xa1c004859f0006 0x94034807c806b)) (q (w 0x4401a857d073e 0x249c01087d9059a 0x1b92010c0090006 0x96433813502ae) (w 0xc493815706f9 0x1c6c3708ce310ce 0x2c14380091296 0x78c10c81c8806b))) (q (q (w 0x1a84197835103ca 0x19bc127801b0946 0x544e281f70282 0x19ec01a807d17e6) (w 0x244a587210d12 0x13bc0c8812d088e 0x4416682870016 0x7a00ac0210fb2)) (q (w 0x5400585a911f2 0xaf2008c7d90022 0xe7c03d889917ca 0x5601480090006) (w 0xc4938293002d 0x245400a80290012 0x1dc200ac0090006 0xfa434481f90ed2)))) (q (q (q (w 0x249c67189210dce 0x167c00582850006 0x8fa00bc8990012 0x2c50087210d12) (w 0xb7c195401b8012 0x124421a8043072e 0x16244f0888708d6 0x1b840fc87710036)) (q (w 0xfa4390871b0d12 0xa140c880091402 0x5c44c800b09de 0x5416687690037) (w 0x249c44c87d90022 0x2aca00fc0090006 0xf6c20b8061086a 0x22a4312871b0b66))) (q (q (w 0x7c03e84110d0a 0x226416680170036 0xa140c88003124e 0x2c27787d90022) (w 0x5e00480150b3e 0x12e200dc04d124d 0x5c00d807d0212 0x1f640c88011002a)) (q (w 0x240058003124e 0xc22f89268023 0x4200ac0110012 0x24001892707e2) (w 0x5d463d8060802f 0x1ecc4908be510ce 0xa42cf828b07d2 0x2c0c08015002e))))) (q (q (q (q (w 0x2400189270022 0x24001892700de 0x1f40c08d54802b 0xf2c48c4017802a) (w 0x24001892706da 0x1f7a00dc011002e 0x30e4152846f017a 0x4444c802906ca)) (q (w 0x5c0048003124e 0x44c1e28060803f 0x167c14583e91242 0x22643d8801b003e) (w 0x2c00a807d002e 0xb7400440158012 0x4400a81270302 0xc48081b48023))) (q (q (w 0x4600880150012 0x18742d284251541 0x5635386ab0c66 0xecc148806305a1) (w 0x108400a83090f66 0x23bc4eb80311d96 0x1b7410b821d1172 0x30ac72a838506fe)) (q (w 0x139456c852708b6 0x240088003036a 0x2c3ec819101c6 0x6e0ac87b2802f) (w 0x5a00fc4a10926 0x24008800b178e 0x5c0468e4c802f 0x6d4189800b003e)))) (q (q (q (w 0x259400880090006 0x165200fc3c1002f 0x371c00f80630fca 0x24008800b002e) (w 0x7e46c8772802f 0x2f1c47f81b11d2d 0x6d400b889f01fe 0x2c00880090006)) (q (w 0x99c0d882fe8043 0xdb45e384b10b3a 0x5c01080ff0016 0x2400181b50022) (w 0x861cf8024802f 0x45a012c0c3131d 0x7940248025162e 0x2f1c01083290cee))) (q (q (w 0x343d982290942 0x139444f89410556 0x240088003036a 0x1f640c88017073e) (w 0x7c16840218016 0x5418483bb0522 0xc44eb8ecb0842 0x87436e88b911de)) (q (w 0x31a41c2837f042e 0x149c22d84931caa 0xc4c005811315b2 0x1343ec80e30022) (w 0x2400181b50042 0xc0da8017068a 0x118411040178012 0xc0da82ab0856)))))) (q (q (q (q (q (w 0x12e400b889f0012 0x2400181b5002e 0x7e1438168802f 0xa4400f83cb0fb1) (w 0x6d472680218f66 0x2400b800b0006 0xf0400d40358022 0x6441438c570f4e)) (q (w 0x2c00181b50fb2 0x3fc00880090b3e 0x7c005401b802e 0x6c40d4401f8022) (w 0x22bc32380c10087 0x6c5e3801f0fb2 0x5c00181b50016 0x44a00dc0110012))) (q (q (w 0x7e0c8828718ae 0x6c00f83450fb1 0x2c00181b5006a 0x4400480170b3e) (w 0x72433586308037 0x13c4295807f00a2 0x26c40b7893f03c2 0x1284694817d15da)) (q (w 0x1b8432087b30452 0x1c8438d871d0cf6 0x1f640c882870c9e 0x5c2cf800b09ca) (w 0x43a00fc0090022 0x3a5c124808b162e 0x117c0d881b3059e 0x7c1b687b3178e)))) (q (q (q (w 0x442a6800b10ce 0xc0da801b02be 0x5c00580210012 0x2400181b50022) (w 0xa1c62b88be803f 0x8607f87d90322 0x15f40108bc708a1 0x5c2cf801b003e)) (q (w 0xc0da80110016 0x22a438540178012 0x6c33b84048037 0x6d42728867015e) (w 0x61c44f80090006 0x443d982290016 0x7e00b87d9050a 0x27c0bb837f0d41))) (q (q (w 0x1c040be8bd7015a 0x19dc33a86e10036 0xa4c13681c503c2 0x2400181b509ca) (w 0x12841148187113e 0xe7c142800b0022 0x1d343d987d9003e 0x7c3bc8313002e)) (q (w 0x227c0048003036a 0x23fc05d82648037 0x61c00b84e510a6 0x443d982290016) (w 0x6d444f801b054a 0x2a00fc0090006 0x443d98021978e 0x189c47f40358012))))) (q (q (q (q (w 0x227c00d801f006a 0x6e0048003036a 0xcd407483dd070d 0x19c430b86bf00d6) (w 0x8cc29581c90cde 0x5f40b781e109e2 0x128457f8a6b1a52 0x219c3d981870452)) (q (w 0x1d3440e831309ca 0x1b84390867b0e2a 0x193c38e86410e36 0x4400580170516) (w 0x7e00d80090b3e 0x13c4295804f0ce5 0x335c0f08aed08da 0x8a4250817d02de))) (q (q (w 0x7c1cf87b3030e 0x1c7433d86e10c82 0xa2c32787210e36 0x1394004801b0b3e) (w 0x5c189800b0022 0xc2445a8b0c8037 0x275c7658421002a 0x87445c88ef0062)) (q (w 0x395436e838506fe 0x6441428c6915b2 0x5c18984e50fb2 0x2c249845b0a4e) (w 0x3fc00480110b1a 0x6d425c801b0226 0x5600d80090006 0x5e00480210021)))) (q (q (q (w 0x5400b81130035 0x540d68832802b 0x6e155802c802f 0x227c3bc80150219) (w 0x2400181b5002e 0x314429084c2803f 0x542a68443050e 0x2c3d98229178e)) (q (w 0x7e00f80110012 0x5c00f84bd0fb1 0x5e0048003036a 0x2400181b5120e) (w 0x127c0a0401f8f6a 0x1f6400880150f42 0x7e07f800b003e 0xc4ab8597002d))) (q (q (w 0x860048017002a 0x1c0c016c00d0651 0xe0466d817710d2 0x12840c384e50042) (w 0x4400f800b0fb2 0x61c272802c8063 0xb6008800b0942 0x1c0c01687d10ee5)) (q (w 0x134010838102ee 0x2c3ec8031073e 0x7c00b8003036a 0x1212010c0090022) (w 0x20d442989330362 0x2c0c3801509ca 0x84008801f0452 0x560048003036a))))))) (q (q (q (q (q (q (w 0x8a40c38a5b0a19 0xc0da804d0942 0x5dc3848669002e 0x7c00880090702) (w 0x296c3b940218016 0x5dc38486690042 0x6d402680150702 0x61c00b80090006)) (q (w 0x2c00f84a10452 0x6d400b84b90022 0x1f6200ac0090006 0x2c00f84a10282) (w 0x10a00ac011002a 0x191c1468267004e 0x7c008800b178e 0x540048003036a))) (q (q (w 0x5625c87b28023 0x6d200bc3890289 0x54047401f8006 0xaa43ab40158012) (w 0x4425c8021913e 0x2c00a8169005b 0xc62be8570802b 0x5601682890029)) (q (w 0x1f6400a803102a9 0x12ca00ac011032e 0x57c00880b30122 0x56004801f002a) (w 0x7fa016c9bf0685 0x15f4023403180ce 0x6d4008822b0762 0x118a01ac0090006)))) (q (q (q (w 0x452021cca703a2 0x1bf412d40478166 0x1c8438d86890dc2 0x167c00584e10b5a) (w 0x160c0da404f8012 0x4401a80090006 0x5a414482d4806b 0xc0da857d0016)) (q (w 0x2400884150152 0x5401a886700ba 0x14601a80150f4e 0x21a409289bf0329) (w 0xd4433857d00a2 0x2400a8003036a 0xd65f280158022 0x1461cf8aeb0029))) (q (q (w 0x12c02ec0110381 0x30340048003006a 0x5400480030292 0xd420a80a90302) (w 0xf0400580510022 0x1540da4051802a 0x4402880090006 0x17e4187850c80a3)) (q (w 0xc0da801100a2 0x541e080350012 0x219c031803a806b 0xee2d480350022) (w 0x1b52028c3730ec9 0x5a02ac14b02b6 0x44059895f0566 0x1743b280110896))))) (q (q (q (q (w 0x440fe4017806a 0x1741c4806480bb 0xc202ec1810022 0x56c33e80770396) (w 0x7fa018c0b30296 0x66c02382e5039a 0x16e059805b0062 0x5c1e289670b31)) (q (w 0x19e3d98065802a 0x19c2498527087d 0x2a407180090b3e 0x13840088015082a) (w 0x19e00587b30546 0x19c2d6843d00c9 0x2c3d982a309c2 0x19600a80090b3e))) (q (q (w 0x54004842300b1 0x62c4d488c880b3 0xbb402f8b3280cf 0x226419080a5194e) (w 0x10d400a80110012 0xd400584a10026 0x35b4391806680bf 0x2c26d85ab06e2)) (q (w 0xf9c1ef80090b3e 0x17a033c0e3002a 0x65c2cc8899129a 0x2c24884a10026) (w 0x19400b80350022 0x164033405f87b6 0x187c5214067825a 0x1a2449a817d08ce)))) (q (q (q (w 0x1646b6872f0e4e 0x62c07180090c42 0xe2202cc12d0016 0x29465382e50062) (w 0x2444c83210362 0x2cc4af8197002a 0x182034c1130022 0x1b9c33480691566)) (q (w 0x19c02c845d08ce 0xf9c1ef80090b3e 0x62c00b805f002a 0x19400881970fb2) (w 0x29545ca40598016 0x85c02a82ce80c3 0x2cc21d806100cf 0x194270805f0022))) (q (q (w 0x582030c0150016 0x174415d811b00aa 0x186c346806113f2 0xf9c1ef859f057e) (w 0x2402c816901c6 0x65c3ec8065002a 0xc1202ac00b0022 0x135c63086e10876)) (q (w 0x5400480550a4a 0x1f640c580e300be 0x13840328011032e 0x85202ac00b00b2) (w 0x1c9c3448669005e 0x62c02c80550e5e 0x4400581970fb2 0x541f38065002e)))))) (q (q (q (q (q (w 0x8e40b0402f80be 0x52c0238c6680ab 0x62c1a581b300aa 0x4c20a80a909c2) (w 0xd4008800b10ce 0xf6c02f802f008f 0x41c0ff402f80ca 0x90417281cd04e2)) (q (w 0xc405988990046 0x8c012805c8047 0x44059895f0062 0x60419080a48047) (w 0x540048023017a 0x440cb80b3057e 0x198c06c81be8047 0x1384250804f0032))) (q (q (w 0x65c3ec818b0046 0x19400580170022 0x74c5634019805e 0x1b841e9895f02fa) (w 0x13c38d809b014e 0x391c0c585ad008e 0x105405484e10942 0x1d044338013078a)) (q (w 0x2cc01a802f0032 0x167c00580170022 0x6603280150012 0x6400880b30ff1) (w 0x8e03384688033 0x1b84381820f12d1 0x216a012c10b0dba 0x1354059805b12be)))) (q (q (q (w 0x64008803510d2 0x44c41a8023005f 0x62c25080150166 0x2a400b80290f6a) (w 0x644348197113e 0x5e0058011006a 0x62c00b802f0049 0x60405487b50942)) (q (w 0x1d3c44f8029032e 0x24005801910d2 0x5e01a80150022 0xb9407781f5022d) (w 0x32c421840f0312 0xec1e480b3057e 0x277a00bc011002e 0x203200cc0b30792))) (q (q (w 0x1d7400a8113078a 0x22ec0994023809a 0x1384011849313ae 0x20742238019103e) (w 0x2c00b82db1022 0x7c01a80110012 0x102c4a140178012 0x2400f80110a2a)) (q (w 0x1e841e280148033 0x1ecc02681130eaa 0xb2011c009003e 0x17e4154801916a2) (w 0x2400f80110033 0x1ed414480da804b 0x1ecc1518023004a 0x65c3ec80170016))))) (q (q (q (q (w 0x8e0088009003e 0x210c4af827b1a79 0x44004801f0552 0x54084889f0082) (w 0x1f64011818b002e 0x44004801f032e 0xdcc3b840258016 0x44004801f004a)) (q (w 0x540848da0804b 0x1f64011818b002e 0x44004801f032e 0x13400a8cc30016) (w 0x2400f80250226 0x2400f80250032 0x42400440198022 0x2c0c58017002a))) (q (q (w 0x64008812a8047 0x14200cc009003e 0x2bac004801f0046 0x219c20a80a9002a) (w 0x8e00880350032 0xc3c258809d0ec9 0x8c43480630b3a 0x2400f8011002a)) (q (w 0x8e01a801910ce 0x5c2cf828918ad 0x2bac0c580090026 0x219c20a80a9002a) (w 0x2c00880350032 0x18c246400b8046 0x64433800b10d2 0x2400f80350022)))) (q (q (q (w 0xd9a005c65f0013 0x26541624011865a 0x2425382f106d6 0x5647280088027) (w 0x2200bc2f10011 0x11cc004401988f2 0x9628780088047 0x22014c5130011)) (q (w 0x12d4004402d85ea 0xc60d18008805f 0x2201ac4770011 0x13fc004403b89fa) (w 0x11e27b80088083 0x22027ca990011 0x1b4c004405191be 0x1666f6800880ab))) (q (q (w 0x2202dc9a30011 0x1914004405d9c96 0x186040800880bf 0x22031c31f0011) (w 0x5ec0044045808a 0x19e254800880cb 0x22034c2a10011 0x288c004406b894e)) (q (w 0x1be401800880db 0x22038c4ab0011 0x266c004407b90fa 0x1fe47e800880fb) (w 0x22040c5030011 0x21c00440838746 0x22e1af8008810f 0x22046c1630011)))))))))))) (q (q (q (q (q (q (q (w 0x24a4004408f86d6 0x27616280088137 0x2204fc1990011 0x274c00440a582d6) (w 0x2ae19b8008814f 0x22056c5110011 0x24c00440b192da 0x2ce12e80088127)) (q (w 0x2205bc8fb0011 0x14004403d807a 0xe601c8008800b 0x2205dc31d0011) (w 0x125400440bf889e 0x2604a80088183 0x1f640d88d37016d 0x19e0338598812b))) (q (q (w 0x201a061c183169d 0x2a2065c771001e 0x12e0258005800a 0x142054c2730919) (w 0x1a066c08f0736 0x29c4c740d3813e 0xa4020814481ab 0x21c1a1402981aa)) (q (w 0x2603580090736 0x2aa005c00b05b9 0x2e00580418736 0x20cc03288471131) (w 0xa1c3d98039011e 0x24c1bc80bc810f 0x1c84334839b0522 0x42404384d51306)))) (q (q (q (w 0xe42cf82dd0006 0x21e3d98183050e 0x226427483a10185 0x1ecc047883300ca) (w 0xe6c04940bd850e 0xa440cd40d79132 0x24fc048815f0092 0x10dc11480990146)) (q (w 0x21c05e84d501ae 0x167c00582870306 0x227c3d982dd0ee2 0x2c400c400b812a) (w 0x540404087874e 0xec0a24081811a 0xf14010403b804a 0x60c0a740218b52))) (q (q (w 0x22640108331001a 0x244408c88330fb2 0x1ecc00182dd019a 0xe1cf800b0a1a) (w 0x9c064815f08b1 0xd0c1f5806d06b6 0x352005c06f0116 0x8a4234400d8082)) (q (w 0x20cc032889909d2 0x1ecc0c18039011e 0xc5c07c8b988043 0x19ec0fc8072811b) (w 0x7ea058c1830d12 0x2c439089230afe 0x107444c8229011a 0x1ecc143802109aa))))) (q (q (q (q (w 0x198c33a80728043 0x30c274822900e7 0x19441980851132 0x60c1438253011e) (w 0x1cc06140658f66 0x2c1148833010a 0x19426a80d70126 0x84008832d062a)) (q (w 0x32c00682870306 0x94c44f87b30ee2 0x2152005c003012a 0x202006c2790076) (w 0x2c3ec839b00a2 0xee01283428043 0x2a406680850035 0x3c0da811904e6))) (q (q (w 0x2c286802104a6 0xe033839f0006 0x180c001400b86e6 0x9c0d2400f85ba) (w 0x3440158c7c8037 0x3c00580030736 0x59c08f80028017 0xc5416b805906ee)) (q (w 0x2c008832d02ca 0x15a005c00f0006 0xc1cd800908ae 0x4a001c00b001e) (w 0x123c186806f0036 0x26157806b0362 0x4040f8872117d1 0xde2008c18309d2)))) (q (q (q (w 0xe400882c30cc6 0x207444f87b31132 0x240a680030e9a 0x25412989a1036a) (w 0xe7c007800b0052 0x1714027803a8007 0x21d40668d9e8013 0xb7413c400b8006)) (q (w 0x14400580c10e0e 0xe03380030736 0x1fda005c0df1205 0x20c4c7400f804a) (w 0x1ec04f8bfe8027 0x6e03880ad0046 0x86001829f064d 0x8e0018293064d))) (q (q (w 0x3732012c0bb01a5 0x222014c7710006 0xc726402b8006 0x1b1438d89728077) (w 0xfb436383a504b2 0xcac16f802b015e 0x3447098077072a 0x227c3ec81b3080e)) (q (w 0x219c014803b00e2 0x59405a402b8006 0xb40138034809f 0x1c4001804f019e) (w 0xa401d86e30c52 0x161c4548e50804f 0x1240f0893f0cee 0xe541998097040e)))))) (q (q (q (q (q (w 0xa1c0c1807700f2 0x4740688151044a 0x13a434a8b6f1bf2 0x89444c82470142) (w 0xb7440381dd0366 0xa4015803b004e 0x1ecc433881d0e9a 0x9e44f80030fb2)) (q (w 0x9c41980030359 0x20ca00dc01b004f 0xc433801b077e 0xb7413c87e28037) (w 0x9c056801b0172 0x8e01180268037 0x201c01b8021004d 0x1ecc00188670046))) (q (q (w 0x14200dc01b0fb2 0x862df85c107ea 0xc54232842d194d 0x8c16e8279001e) (w 0x263a007c0270036 0x6e00786470062 0x201c10980130ee1 0x3c00188670036)) (q (w 0xa443fc800380ce 0xc9433489c0801f 0x1b2009c37b0e42 0xd8200dc091018a) (w 0x17c049856307aa 0x1112011c29b00ba 0xdec2b5856d179a 0x2a8444c805d00be)))) (q (q (q (w 0x1c5438f88ef0db2 0xfa42cf8a210846 0x9e00187d90512 0x10400b80250031) (w 0x8a400989e6804b 0x226401281831246 0x5c01c80270046 0x1f643d9828907d2)) (q (w 0x3c43a891d1b26 0x26c44f80030622 0x1a244e480428027 0x8e14485b10e42) (w 0x2c4a012c08b1131 0x2262013c8250452 0xd0c05f828b037a 0x32400e83250716))) (q (q (w 0x22c1cd801700da 0x28c3b8401d8006 0xf6c1ff87d90046 0xe6c007859f003a) (w 0xc18880130f66 0xd042688b3e803b 0x22c1cd846501ee 0x4c00e8003065a)) (q (w 0x6f2011c0ff003b 0x2cc01280298516 0x8c00e800f0b8e 0x13a401340258006) (w 0xf6c44c8527033a 0x1244045800f004a 0x8c188801d008a 0x2c9c22c40238006))))) (q (q (q (q (w 0xe2c1a14025864a 0x31c00c813d004a 0xe6c00b806d002a 0xea405b4015865a) (w 0xc4400e8023002a 0x561fe80030026 0x283400083cf0835 0x3c24c8393005e)) (q (w 0x2ec00340018026 0x22640de80b30156 0xc1cd808b0f66 0x618880008033) (w 0x1eca00ec0031132 0x2a8443a83af06ea 0x288438a88b911de 0x219c1f6801d0a4e))) (q (q (w 0x167c3ec82890032 0xc00a800f0b1a 0x5940b386f68033 0x5400c8013003b) (w 0x448c4019801e 0x672000c00300fe 0x3c000800b0052 0x600a80190006)) (q (w 0x64000832d1081 0x227c009801502ca 0x82000c0130972 0x236c000400b8526) (w 0x16c00340018006 0x5c1cd8051014e 0x4e000810c801f 0x379200ac01d007d)))) (q (q (q (w 0x6f200cc7710002 0x226200ec003050e 0x8600c80130ed2 0x2a00ec01d113d) (w 0x842c1801d0856 0x1f6400980190f66 0xcb400a80188017 0x942005c0130016)) (q (w 0xf143b340018002 0x2a000c0010772 0x2a000c0010972 0x648e8001009a) (w 0x40da400b803e 0x1406587d88027 0x1054002c0010026 0x355404d8828802b))) (q (q (w 0x330a00cc3c50776 0x6600c87710136 0x2c00c81d70ee1 0x7bc1ed876c803b) (w 0x22c00d806d1132 0x5443a83bd1066 0x75c00c8013000a 0x379200dc0190016)) (q (w 0x372010c8990116 0x26c41bd83250066 0xf407f84910622 0x192c69b8099002e) (w 0xb2c34c86410d2e 0x4c140822d0272 0x6c0628021002a 0x75c6f28003000a))))))) (q (q (q (q (w 0x5600e80190016 0x2c44f82790c45 0x75c00c8015000a 0x1d2002c0190016) (w 0x1419187710636 0x16009800b0032 0x43402e80470139 0x27c03e400b9132)) (q (w 0x3c416686110027 0x26409a87d9100e 0x4005c0050016 0x5e0298004802b) (w 0x13a42c3842f1c19 0x16a42a68457134e 0x201c118849b00c6 0x5a00cc0010006))) (q (q (w 0x543d9801903da 0x20743a688070fb2 0x56002807f0002 0x4002807f0095) (w 0x2e000800b002f 0x43200cc0170f65 0x5c00a889f001e 0xa7c1538008801f)) (q (w 0x5444f839f1282 0x19941bc4009802e 0x6401c89f10d2e 0x24403800b001e) (w 0x1fc00080170fb2 0x2940034009800a 0x5c03680610982 0x2e00280030736)))) (q (q (q (w 0x5442b2856708b1 0x240d780a5039e 0xd0c1d38005008e 0x29c003805500d2) (w 0xe6c00b88990126 0xc1c3d98ecd06de 0x2264045883310ea 0xc3ec8017100e)) (q (w 0x21c00540078002 0x2e00b839b0156 0x13ac2ac820b0a15 0x1a54380812f0596) (w 0x2c27480110586 0x15343d980390462 0x7c004839f000e 0x201c088881d0e9a))) (q (q (w 0x43ec8017113e 0x1c00980f0800f 0x3b341b7400b800a 0x21d4183800b0f66) (w 0x201c44c808b1066 0xc00b889f0fb2 0xde4034400b8002 0xb0c1cd86630756)) (q (w 0x3c400587b30072 0x1d3444f8007026a 0x1400b87d9103a 0x7c004800c800f) (w 0x1fc00340018002 0xa000c0050002 0x429840039256 0x304ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2481618 : (runProg 6 (evenMask 217) (s2481618,get4 s2481618 0) p2481618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h60 h64 h84 h89 h91 h92 h93 h95 h105 h107 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u83 := (R (R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95) u123 123)
  have u75 := (R (R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95) u123 123)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u73 := (R u105 (R u75 (R u65 Z428 65) 75) 105)
  have u11 := (R u75 Z493 75)
  have u19 := (R u83 Z917 83)
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have good : Claims4 f s2481618 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4073,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1127,Z2367,Z3307⟩,⟨⟨(R u7 Z339 7),(R Z4150 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1515,Z2615,Z3564⟩,⟨Z679,(R Z1761 u97 97),Z2788,Z3827⟩,⟨Z873,Z2028,(R u57 Z2920 57),Z3968⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4101,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1189,Z2385,Z3328⟩,⟨⟨Z450,(R Z4166 u60 60),Z450,Z450⟩,Z1537,Z2660,Z3632⟩,⟨(R u7 Z719 7),Z1860,Z2806,Z3879⟩,⟨Z909,(R u44 Z2130 44),(R u57 Z3110 57),(R Z3987 u84 84)⟩⟩,⟨⟨⟨Z182,Z4118,Z182,Z182⟩,Z1223,(R u44 Z2448 44),Z3388⟩,⟨Z483,Z1614,(R Z2698 u84 84),Z3696⟩,⟨Z775,(R u101 Z1901 101),Z2843,Z3921⟩,⟨(R (R Z995 u19 19) u28 28),(R u44 Z2236 44),(R (R Z3207 u122 122) u125 125),Z4006⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4134,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1331,(R u57 Z2499 57),Z3508⟩,⟨(R u75 Z577 75),Z1724,Z2764,Z3778⟩,⟨Z801,(R u101 Z1938 101),(R Z2885 u64 64),Z3949⟩,⟨Z1098,Z2335,Z3291,Z4025⟩⟩⟩,⟨⟨⟨⟨Z35,Z4077,Z35,Z35⟩,(R u7 Z1145 7),Z2371,Z3313⟩,⟨⟨(R u71 Z362 71),Z4154,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1519,Z2626,Z3570⟩,⟨Z684,Z1787,Z2793,Z3832⟩,⟨Z878,Z2034,(R u57 Z2927 57),(R Z3972 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4106 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1195,Z2401,Z3339⟩,⟨Z455,Z1541,Z2675,Z3645⟩,⟨(R u71 Z740 71),(R Z1869 u108 108),Z2813,Z3883⟩,⟨(R Z913 u84 84),(R u105 Z2150 105),Z3158,(R (R Z3991 u84 84) u107 107)⟩⟩,⟨⟨⟨Z247,Z4122,Z247,Z247⟩,(R Z1231 u84 84),Z2475,Z3433⟩,⟨(R Z487 u73 73),(R (R Z1631 u28 28) u64 64),(R u37 Z2710 37),Z3715⟩,⟨Z785,(R u37 Z1908 37),Z2856,Z3929⟩,⟨(R (R Z1049 u5 5) u29 29),(R u37 Z2278 37),Z3230,Z4010⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4138,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2565 u58 58),Z3515⟩,⟨Z612,Z1732,Z2768,Z3784⟩,⟨Z806,Z1958,Z2896,Z3953⟩,⟨Z1104,Z2345,Z3295,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4085,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u83 (R u71 Z1167 71) 83),Z2375,Z3317⟩,⟨⟨(R u71 Z367 71),Z4158,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u93 Z1529 93),Z2647,Z3613⟩,⟨Z700,(R (R (R Z1817 u67 67) u97 97) u107 107),Z2797,Z3866⟩,⟨Z882,Z2052,(R u57 Z3013 57),Z3976⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4110,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1200,Z2424,Z3372⟩,⟨Z460,Z1545,Z2681,Z3665⟩,⟨Z758,(R u37 Z1879 37),Z2829,Z3895⟩,⟨(R u91 (R u83 Z958 83) 91),(R (R Z2196 u11 11) u41 41),(R (R Z3181 u58 58) u64 64),(R Z3995 u84 84)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4126 u60 60),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u57 Z1245 57),(R Z2483 u108 108),Z3443⟩,⟨(R u91 (R u75 Z525 75) 91),(R (R Z1654 u92 92) u95 95),(R u101 Z2742 101),Z3733⟩,⟨Z791,(R u37 Z1912 37),Z2865,Z3937⟩,⟨(R u93 Z1058 93),(R u105 (R u101 Z2307 101) 105),(R Z3234 u64 64),(R Z4014 u60 60)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4142 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R u93 Z1497 93) u95 95) u125 125),Z2580,Z3524⟩,⟨(R (R Z647 u69 69) u73 73),Z1752,Z2772,Z3792⟩,⟨Z810,(R u37 (R u7 Z1974 7) 37),Z2903,(R Z3957 u60 60)⟩,⟨Z1109,Z2351,Z3299,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4093,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1183,Z2379,Z3322⟩,⟨⟨Z440,(R Z4162 u60 60),Z440,Z440⟩,(R u93 Z1533 93),Z2653,Z3617⟩,⟨Z704,(R u44 Z1829 44),Z2801,Z3875⟩,⟨Z897,Z2057,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),(R Z3980 u84 84)⟩⟩,⟨⟨⟨Z160,Z4114,Z160,Z160⟩,Z1210,(R u44 Z2436 44),Z3382⟩,⟨Z479,Z1563,Z2690,Z3689⟩,⟨Z770,(R u101 Z1891 101),Z2836,Z3903⟩,⟨(R (R Z991 u19 19) u28 28),(R u44 Z2228 44),Z3200,Z3999⟩⟩,⟨⟨⟨Z287,Z4130,Z287,Z287⟩,(R (R Z1311 u28 28) u58 58),(R Z2487 u108 108),Z3458⟩,⟨(R u44 Z561 44),(R u37 (R u1 Z1666 1) 37),Z2755,Z3762⟩,⟨Z797,(R u101 Z1933 101),(R Z2881 u64 64),Z3942⟩,⟨(R Z1072 u69 69),(R u105 (R u101 Z2320 101) 105),(R (R (R Z3259 u95 95) u123 123) u125 125),Z4020⟩⟩,⟨⟨⟨Z334,(R Z4146 u107 107),Z334,Z334⟩,Z1511,(R (R Z2592 u113 113) u122 122),Z3531⟩,⟨Z674,Z1756,Z2781,Z3820⟩,⟨Z864,(R u101 (R u71 Z2000 71) 101),Z2909,Z3961⟩,⟨Z1123,Z2361,Z3303,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4074,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1128,Z2368,Z3308⟩,⟨⟨(R u7 Z342 7),Z4151,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1516,(R Z2616 u19 19),Z3566⟩,⟨Z680,(R Z1763 u97 97),Z2790,Z3828⟩,⟨Z875,Z2030,(R u57 Z2922 57),Z3969⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4103,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1191,Z2388,Z3333⟩,⟨⟨Z452,Z4167,Z452,Z452⟩,Z1538,Z2663,Z3635⟩,⟨(R u7 Z725 7),(R Z1865 u108 108),Z2807,Z3880⟩,⟨Z910,Z2135,(R u57 Z3111 57),(R Z3988 u84 84)⟩⟩,⟨⟨⟨Z185,Z4119,Z185,Z185⟩,Z1224,Z2450,Z3390⟩,⟨Z484,(R Z1627 u28 28),(R Z2699 u84 84),Z3708⟩,⟨Z777,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2850,(R Z3923 u107 107)⟩,⟨(R Z996 u28 28),(R u44 Z2238 44),(R Z3208 u125 125),Z4007⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4135,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1335 u89 89) u92 92),Z2541,Z3509⟩,⟨Z583,Z1726,Z2765,Z3780⟩,⟨Z802,(R u101 Z1939 101),Z2888,Z3950⟩,⟨Z1101,Z2339,Z3292,(R Z4026 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4078,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1149 7),Z2372,Z3314⟩,⟨⟨(R u71 Z363 71),(R Z4155 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1520,(R u83 Z2627 83),Z3609⟩,⟨Z687,Z1788,Z2794,Z3833⟩,⟨Z879,Z2048,(R (R u57 (R Z2929 u41 41) 57) u58 58),Z3973⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4107,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1196,Z2406,Z3351⟩,⟨Z456,Z1542,Z2676,Z3651⟩,⟨(R u75 (R u71 Z742 71) 75),(R Z1870 u108 108),Z2815,Z3884⟩,⟨(R Z914 u84 84),(R u105 Z2152 105),Z3178,(R Z3992 u84 84)⟩⟩,⟨⟨⟨Z259,Z4123,Z259,Z259⟩,(R Z1233 u84 84),Z2477,Z3434⟩,⟨(R Z488 u73 73),(R (R Z1632 u28 28) u64 64),Z2722,Z3716⟩,⟨Z787,(R u37 Z1909 37),Z2857,Z3931⟩,⟨(R u93 Z1051 93),(R u37 Z2285 37),Z3231,Z4011⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4139,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1339 u89 89) u122 122),(R Z2566 u58 58),Z3517⟩,⟨(R (R Z625 u5 5) u29 29),Z1734,Z2769,Z3786⟩,⟨Z807,(R u37 (R u7 Z1962 7) 37),Z2899,Z3954⟩,⟨Z1105,Z2346,Z3296,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4087 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1171 71),Z2376,Z3318⟩,⟨⟨(R u71 Z368 71),(R Z4159 u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u93 Z1530 93),Z2648,Z3614⟩,⟨Z701,Z1818,Z2798,Z3868⟩,⟨Z884,Z2054,(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z3977 u60 60)⟩⟩,⟨⟨⟨Z141,(R Z4111 u60 60),Z141,Z141⟩,Z1201,(R Z2430 u107 107),Z3373⟩,⟨Z462,Z1546,Z2684,Z3666⟩,⟨Z761,(R u37 Z1880 37),Z2832,Z3897⟩,⟨(R u91 (R u83 Z961 83) 91),(R u44 Z2224 44),(R Z3183 u58 58),(R (R Z3996 u60 60) u84 84)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4127 u60 60),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1288,(R Z2484 u108 108),Z3452⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107),(R (R Z1655 u92 92) u95 95),(R (R Z2748 u113 113) u125 125),Z3746⟩,⟨Z794,(R u37 Z1913 37),Z2869,Z3939⟩,⟨(R u93 Z1060 93),(R u101 Z2311 101),(R Z3235 u64 64),Z4015⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4143 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R Z2588 u113 113) u122 122),Z3525⟩,⟨Z652,Z1753,Z2773,Z3801⟩,⟨(R u83 (R u65 Z840 65) 83),(R u101 (R u71 Z1988 71) 101),Z2906,Z3958⟩,⟨Z1111,Z2356,Z3300,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4095,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1184,Z2380,Z3324⟩,⟨⟨Z443,Z4163,Z443,Z443⟩,(R u93 Z1534 93),Z2654,Z3618⟩,⟨Z705,Z1831,Z2802,Z3876⟩,⟨Z899,(R u121 (R u105 Z2096 105) 121),(R (R (R Z3103 u92 92) u108 108) u123 123),(R Z3981 u84 84)⟩⟩,⟨⟨⟨Z161,Z4115,Z161,Z161⟩,Z1212,Z2437,Z3384⟩,⟨Z480,(R (R Z1574 u27 27) u29 29),(R Z2695 u84 84),Z3690⟩,⟨Z771,(R u101 Z1892 101),Z2837,Z3909⟩,⟨(R (R Z992 u19 19) u28 28),(R u44 Z2230 44),Z3204,Z4002⟩⟩,⟨⟨⟨Z290,Z4131,Z290,Z290⟩,(R (R Z1312 u28 28) u58 58),(R u57 Z2490 57),Z3469⟩,⟨(R u44 Z564 44),(R u37 (R u1 Z1672 1) 37),Z2758,Z3763⟩,⟨Z798,(R u101 Z1934 101),Z2882,Z3945⟩,⟨Z1076,Z2329,(R (R (R Z3260 u95 95) u123 123) u125 125),Z4022⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4147,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1512,(R Z2593 u122 122),Z3534⟩,⟨Z675,Z1757,Z2783,Z3823⟩,⟨Z866,Z2011,Z2910,Z3962⟩,⟨Z1124,Z2362,Z3304,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4075,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1139 7),Z2369,Z3309⟩,⟨⟨(R u7 Z343 7),Z4152,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1517,(R Z2618 u19 19),Z3568⟩,⟨Z682,Z1765,Z2791,Z3829⟩,⟨Z876,Z2031,(R u57 Z2923 57),Z3970⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4104,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1193,Z2392,Z3335⟩,⟨Z453,Z1539,Z2666,Z3641⟩,⟨(R u71 Z733 71),(R Z1866 u108 108),Z2808,Z3881⟩,⟨(R Z911 u84 84),(R (R Z2142 u41 41) u58 58),(R u57 Z3116 57),(R Z3989 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4120,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,Z1228,(R Z2459 u64 64),Z3395⟩,⟨Z485,(R (R Z1628 u28 28) u64 64),Z2700,Z3710⟩,⟨Z778,Z1905,Z2853,Z3925⟩,⟨Z1023,(R u44 Z2241 44),(R (R Z3209 u122 122) u125 125),Z4008⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4136,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2562 u58 58),Z3510⟩,⟨(R (R Z598 u92 92) u108 108),Z1728,Z2766,Z3782⟩,⟨Z803,(R u101 Z1940 101),Z2890,Z3951⟩,⟨Z1102,Z2341,Z3293,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4079,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u83 (R u71 Z1161 71) 83),Z2373,Z3315⟩,⟨⟨(R u71 Z365 71),Z4156,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u93 Z1527 93),(R u83 Z2639 83),Z3610⟩,⟨Z694,(R (R (R Z1813 u67 67) u97 97) u107 107),Z2795,Z3854⟩,⟨Z880,Z2049,(R u57 Z3010 57),Z3974⟩⟩,⟨⟨⟨Z87,Z4108,Z87,Z87⟩,Z1197,Z2411,Z3352⟩,⟨Z457,Z1543,Z2678,Z3661⟩,⟨(R u71 Z746 71),(R u37 Z1873 37),Z2817,Z3885⟩,⟨(R Z916 u84 84),(R (R Z2169 u108 108) u122 122),(R (R Z3179 u58 58) u64 64),(R Z3993 u84 84)⟩⟩,⟨⟨⟨Z261,Z4124,Z261,Z261⟩,(R Z1234 u84 84),Z2481,Z3437⟩,⟨(R Z489 u73 73),Z1648,(R u101 Z2729 101),Z3722⟩,⟨Z788,(R u37 Z1910 37),Z2859,(R Z3933 u60 60)⟩,⟨(R u93 Z1054 93),(R Z2299 u41 41),(R Z3232 u64 64),Z4012⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4140 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),(R Z2567 u58 58),Z3519⟩,⟨(R u93 Z628 93),Z1749,Z2770,Z3787⟩,⟨Z808,(R u37 (R u7 Z1971 7) 37),Z2901,Z3955⟩,⟨Z1106,Z2348,Z3297,(R Z4031 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4089,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u83 (R u71 Z1174 71) 83),Z2377,Z3319⟩,⟨⟨(R u71 Z369 71),Z4160,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u93 Z1531 93),Z2650,Z3615⟩,⟨Z702,(R u44 Z1823 44),Z2799,Z3873⟩,⟨Z887,Z2055,(R (R (R Z3100 u92 92) u122 122) u123 123),Z3978⟩⟩,⟨⟨⟨Z155,Z4112,Z155,Z155⟩,Z1202,(R Z2434 u107 107),Z3375⟩,⟨Z477,Z1552,Z2685,Z3668⟩,⟨Z764,(R u37 (R Z1888 u5 5) 37),Z2833,(R Z3899 u84 84)⟩,⟨(R (R u83 (R Z966 u67 67) 83) u84 84),(R u44 Z2225 44),(R (R Z3184 u58 58) u64 64),(R Z3997 u84 84)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4128,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1305,Z2485,Z3454⟩,⟨Z546,(R Z1656 u95 95),Z2753,Z3754⟩,⟨Z795,(R u37 Z1914 37),Z2875,(R Z3940 u84 84)⟩,⟨(R u93 Z1064 93),(R u105 (R u101 Z2313 101) 105),(R Z3236 u64 64),Z4016⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z4144 u60 60) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),(R (R Z2589 u113 113) u122 122),Z3528⟩,⟨Z663,Z1754,Z2776,Z3816⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z1997 71) 101),Z2907,Z3959⟩,⟨Z1112,Z2358,Z3301,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4097 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1186,Z2381,Z3325⟩,⟨⟨Z444,Z4164,Z444,Z444⟩,(R u93 Z1535 93),Z2657,Z3619⟩,⟨(R u7 Z713 7),(R u44 Z1833 44),Z2803,Z3877⟩,⟨Z907,(R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107),(R (R (R Z3104 u92 92) u108 108) u122 122),(R Z3984 u84 84)⟩⟩,⟨⟨⟨Z163,(R Z4116 u107 107),Z163,Z163⟩,Z1217,(R u44 Z2440 44),Z3385⟩,⟨Z481,(R (R Z1579 u27 27) u29 29),(R Z2696 u84 84),Z3691⟩,⟨Z772,(R u101 Z1895 101),Z2839,Z3915⟩,⟨(R Z993 u19 19),(R u44 Z2232 44),(R (R Z3205 u122 122) u125 125),Z4003⟩⟩,⟨⟨⟨Z291,(R Z4132 u107 107),Z291,Z291⟩,(R Z1313 u58 58),(R u57 Z2493 57),Z3472⟩,⟨(R (R Z567 u11 11) u28 28),(R u37 (R u1 Z1678 1) 37),Z2760,Z3775⟩,⟨Z799,(R u101 Z1936 101),(R Z2883 u64 64),Z3946⟩,⟨Z1077,Z2330,(R (R Z3262 u95 95) u123 123),Z4023⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4148,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1513,Z2594,Z3545⟩,⟨Z676,Z1758,Z2784,Z3825⟩,⟨Z868,Z2023,Z2911,Z3965⟩,⟨Z1125,Z2365,Z3305,(R Z4071 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R Z4076 u60 60),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,(R u7 Z1143 7),Z2370,Z3310⟩,⟨⟨Z360,Z4153,Z360,Z360⟩,Z1518,(R Z2619 u19 19),Z3569⟩,⟨Z683,Z1773,Z2792,Z3830⟩,⟨Z877,Z2033,(R u57 Z2925 57),Z3971⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4105,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1194,Z2394,Z3337⟩,⟨Z454,Z1540,Z2674,Z3644⟩,⟨(R u75 (R u71 Z736 71) 75),(R Z1868 u108 108),Z2811,Z3882⟩,⟨(R Z912 u84 84),(R u105 Z2148 105),(R u57 Z3117 57),(R Z3990 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4121,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R Z1230 u84 84),Z2463,Z3412⟩,⟨Z486,(R (R Z1629 u28 28) u64 64),(R u37 Z2703 37),Z3713⟩,⟨Z780,(R u37 Z1906 37),Z2855,Z3927⟩,⟨(R (R Z1044 u5 5) u29 29),Z2276,Z3211,(R Z4009 u107 107)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4137 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2563 u58 58),Z3512⟩,⟨Z599,Z1729,Z2767,Z3783⟩,⟨Z804,Z1957,Z2891,(R Z3952 u107 107)⟩,⟨Z1103,Z2343,Z3294,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4082,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1165 71),Z2374,Z3316⟩,⟨⟨(R u71 Z366 71),Z4157,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u93 Z1528 93),(R (R Z2641 u113 113) u123 123),Z3612⟩,⟨Z699,(R (R Z1814 u67 67) u97 97),Z2796,Z3861⟩,⟨Z881,Z2051,(R u57 Z3011 57),Z3975⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4109,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1199,Z2418,Z3353⟩,⟨Z459,Z1544,Z2679,Z3663⟩,⟨(R u75 (R u71 Z749 71) 75),(R u37 Z1876 37),Z2824,Z3886⟩,⟨(R u91 (R u83 Z954 83) 91),(R u44 Z2175 44),(R (R Z3180 u58 58) u64 64),(R Z3994 u84 84)⟩⟩,⟨⟨⟨Z264,Z4125,Z264,Z264⟩,(R u57 Z1244 57),(R Z2482 u108 108),Z3439⟩,⟨(R Z491 u73 73),(R (R Z1653 u92 92) u95 95),(R u101 Z2736 101),Z3724⟩,⟨Z790,(R u37 Z1911 37),Z2860,Z3935⟩,⟨Z1056,(R u101 Z2304 101),(R Z3233 u64 64),Z4013⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4141 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),Z2579,Z3521⟩,⟨(R u93 Z635 93),Z1751,Z2771,Z3789⟩,⟨Z809,(R u37 (R u7 Z1973 7) 37),Z2902,Z3956⟩,⟨Z1107,Z2349,Z3298,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4091,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1182,Z2378,Z3321⟩,⟨⟨Z386,Z4161,Z386,Z386⟩,(R u93 Z1532 93),Z2651,Z3616⟩,⟨Z703,Z1825,Z2800,Z3874⟩,⟨Z895,Z2056,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z3979⟩⟩,⟨⟨⟨Z158,Z4113,Z158,Z158⟩,Z1203,Z2435,Z3380⟩,⟨Z478,Z1562,Z2687,Z3670⟩,⟨Z768,(R u101 Z1889 101),Z2834,Z3901⟩,⟨Z982,(R u44 Z2227 44),Z3199,(R Z3998 u84 84)⟩⟩,⟨⟨⟨Z285,Z4129,Z285,Z285⟩,(R (R Z1310 u28 28) u58 58),(R Z2486 u108 108),Z3456⟩,⟨(R u44 Z559 44),(R (R Z1657 u92 92) u95 95),Z2754,Z3756⟩,⟨Z796,(R u37 Z1915 37),(R Z2880 u64 64),Z3941⟩,⟨(R u93 Z1067 93),(R u101 Z2317 101),(R (R Z3258 u123 123) u125 125),Z4019⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4145 u107 107),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1500,(R (R Z2591 u113 113) u122 122),Z3530⟩,⟨Z673,Z1755,Z2780,Z3818⟩,⟨(R u83 (R u65 Z849 65) 83),(R u101 (R u71 Z1999 71) 101),Z2908,(R Z3960 u84 84)⟩,⟨Z1120,Z2359,Z3302,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4099,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1187,Z2382,Z3327⟩,⟨⟨Z446,(R Z4165 u60 60),Z446,Z446⟩,(R u93 Z1536 93),Z2659,Z3620⟩,⟨(R u7 Z714 7),(R u44 Z1836 44),Z2805,Z3878⟩,⟨Z908,Z2117,(R u57 Z3106 57),(R Z3985 u84 84)⟩⟩,⟨⟨⟨Z178,(R Z4117 u107 107),Z178,Z178⟩,Z1222,(R u44 Z2446 44),Z3386⟩,⟨Z482,Z1606,(R Z2697 u84 84),Z3694⟩,⟨Z774,(R u101 Z1896 101),Z2841,Z3918⟩,⟨(R (R Z994 u19 19) u28 28),(R u44 Z2234 44),(R (R Z3206 u122 122) u125 125),Z4005⟩⟩,⟨⟨⟨Z293,Z4133,Z293,Z293⟩,(R (R Z1314 u28 28) u58 58),(R u57 Z2497 57),Z3488⟩,⟨(R u75 Z574 75),Z1712,Z2762,Z3776⟩,⟨Z800,(R u101 Z1937 101),(R Z2884 u64 64),Z3948⟩,⟨Z1097,Z2332,(R (R (R Z3263 u95 95) u123 123) u125 125),Z4024⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4149,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1514,Z2600,Z3563⟩,⟨Z678,(R Z1760 u97 97),Z2786,Z3826⟩,⟨Z869,Z2025,(R u57 Z2919 57),Z3966⟩,⟨Z1126,Z2366,Z3306,Z4072⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2481618 ok2481618)
