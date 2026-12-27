import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2474121 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3211559) (lf 286725) (lf 286725)) (node (lf 4228259887) (lf 128658296356966) (lf 4228259887) (lf 4228259887)) (lf 128107132035269) (lf 132506789404841)) (node (node (lf 663569) (lf 3539285) (lf 663569) (lf 663569)) (lf 846777897163571364) (lf 14027448523) (lf 69826572574827)) (node (node (lf 14832345237) (lf 3473789) (lf 14832345237) (lf 14832345237)) (lf 68723570860061) (lf 1794139) (lf 811059)) (node (node (lf 31339370061863) (lf 14630920282) (lf 31339370061863) (lf 31339370061863)) (lf 1153024871049330848) (lf 140202699612319) (lf 141304358969585))) (node (node (node (lf 303109) (lf 3178801) (lf 303109) (lf 303109)) (lf 16040452263) (lf 113813212455107) (lf 61030211084363)) (node (node (lf 10182981059645553156100) (lf 3514795) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 1515577) (lf 114912858317001) (lf 132507192090831)) (node (node (lf 2885984291) (lf 11275378728) (lf 2885984291) (lf 2885984291)) (lf 16980091061) (lf 122610245066907) (lf 25233924152)) (node (node (lf 8560118009301034123400) (lf 116559507521576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 14564335777) (lf 3162371))) (node (node (node (lf 237573) (lf 3244351) (lf 237573) (lf 237573)) (lf 16174686381) (lf 6241755211) (lf 1071986469458493610)) (node (node (lf 155037179543579) (lf 3309933) (lf 155037179543579) (lf 155037179543579)) (lf 34638710399019) (lf 14698586323) (lf 8855513644349823500462)) (node (node (lf 1351717) (lf 16107217008) (lf 1351717) (lf 1351717)) (lf 17114325167) (lf 12839352759550854397980) (lf 208915598770236)) (node (node (lf 129205167022243) (lf 138550545711156) (lf 129205167022243) (lf 129205167022243)) (lf 14295867589) (lf 15906414757) (lf 3227913))) (node (node (node (lf 647215) (lf 3457353) (lf 647215) (lf 647215)) (lf 1482805) (lf 14832738501) (lf 132507057873069)) (node (node (lf 1946378261) (lf 3506547) (lf 1946378261) (lf 1946378261)) (lf 103916399648923) (lf 119311307415701) (lf 132507192107185)) (node (node (lf 56627600613411) (lf 15704580202) (lf 56627600613411) (lf 56627600613411)) (lf 17248542881) (lf 16980353181) (lf 1720444884026638398)) (node (node (lf 7315365933) (lf 136352864600136) (lf 7315365933) (lf 7315365933)) (lf 927851487757353094) (lf 131407277777095) (lf 3424537)))) (node (node (node (node (lf 1335429) (lf 3408169) (lf 1335429) (lf 1335429)) (node (lf 7449468971) (lf 139653412798566) (lf 7449468971) (lf 7449468971)) (lf 8560226109437932765320) (lf 16712081641)) (node (node (lf 1712273) (lf 3473751) (lf 1712273) (lf 1712273)) (lf 846777897163456660) (lf 13893198023) (lf 69826572574799)) (node (node (lf 14966595743) (lf 3383707) (lf 14966595743) (lf 14966595743)) (lf 11658900734477227884572) (lf 51133398278171) (lf 2023603)) (node (node (lf 10920724715757726105608) (lf 15704662122) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 5570601027) (lf 17248805085) (lf 17249067249))) (node (node (node (lf 1351813) (lf 3391797) (lf 1351813) (lf 1351813)) (lf 62125695688745) (lf 129206375243971) (lf 61030076801067)) (node (node (lf 117110136348821) (lf 3359079) (lf 117110136348821) (lf 117110136348821)) (lf 8120639529) (lf 14027432137) (lf 132507192058031)) (node (node (lf 3422871587) (lf 12483338298) (lf 3422871587) (lf 3422871587)) (lf 139100905971869) (lf 999920078253867162) (lf 141303956300009)) (node (node (lf 58827831894059) (lf 131952670539816) (lf 58827831894059) (lf 58827831894059)) (lf 11953832472922519257092) (lf 1153043565163184288) (lf 3227907))) (node (node (node (lf 1286289) (lf 3547567) (lf 1286289) (lf 1286289)) (lf 3959857203) (lf 7315529805) (lf 68727060930667)) (node (node (lf 102814874558611) (lf 3342703) (lf 102814874558611) (lf 102814874558611)) (lf 33539064422427) (lf 14698569875) (lf 1974385)) (node (node (lf 10773132750418740527108) (lf 16912523388) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 17114325179) (lf 14832853197) (lf 140754468831452)) (node (node (lf 1053944578930204834) (lf 119859250413626) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 4899528771) (lf 15839297700) (lf 3244301))) (node (node (node (lf 1695889) (lf 3342667) (lf 1695889) (lf 1695889)) (lf 93089501971846011145191444) (lf 1695823) (lf 139104127639757)) (node (node (lf 6241394717) (lf 3408249) (lf 6241394717) (lf 6241394717)) (lf 105015911211163) (lf 972894631594852500) (lf 132507191877809)) (node (node (lf 1324114368627269666) (lf 17046757502) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 12685025441) (lf 1826911) (lf 140204310388927)) (node (node (lf 12684992683) (lf 126458065109076) (lf 12684992683) (lf 12684992683)) (lf 44535120453701) (lf 131407143297191) (lf 3162395)))) (node (node (node (node (lf 1597575) (lf 3522857) (lf 1597575) (lf 1597575)) (node (lf 11879702699) (lf 139653681234026) (lf 11879702699) (lf 11879702699)) (lf 1663051) (lf 16712016041)) (node (node (lf 12013756563) (lf 3440987) (lf 12013756563) (lf 12013756563)) (lf 16577405095) (lf 16040714439) (lf 61030076833839)) (node (node (lf 999903581619609754) (lf 3539327) (lf 999903581619609754) (lf 999903581619609754)) (lf 16980091067) (lf 12765570287955625000986) (lf 16712130791)) (node (node (lf 101716168335525) (lf 16644186232) (lf 101716168335525) (lf 101716168335525)) (lf 97322144410151951708749891) (lf 14967054497) (lf 17249050873))) (node (node (node (lf 1630343) (lf 3522869) (lf 1630343) (lf 1630343)) (lf 11216124826914660876304) (lf 129207314800843) (lf 13355938164705535279146)) (node (node (lf 954862087519248516) (lf 3506535) (lf 954862087519248516) (lf 954862087519248516)) (lf 1515689) (lf 8855378520966094717072) (lf 131407411994831)) (node (node (lf 87650737709102135901454371) (lf 14228168788) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 174826577149998) (lf 1810525) (lf 1153058410315186392)) (node (node (lf 102816082665643) (lf 102266661453876) (lf 102816082665643) (lf 102816082665643)) (lf 117111478853827) (lf 6913024067) (lf 3326211))) (node (node (node (lf 1417349) (lf 3227973) (lf 1417349) (lf 1417349)) (lf 12550840499) (lf 100344827939109294114947140) (lf 68726792478765)) (node (node (lf 120407194820755) (lf 3457393) (lf 120407194820755) (lf 120407194820755)) (lf 32439015923739) (lf 51132995624981) (lf 1657386792662171728)) (node (node (lf 12148056227) (lf 1187975) (lf 12148056227) (lf 12148056227)) (lf 17114325151) (lf 139103053766869) (lf 139104060407996)) (node (node (lf 3020251173) (lf 136351925076026) (lf 3020251173) (lf 3020251173)) (lf 6912811079) (lf 56631493189671) (lf 3162383))) (node (node (node (lf 1433759) (lf 3178833) (lf 1433759) (lf 1433759)) (lf 11363464594523139899412) (lf 7449747535) (lf 16175177901)) (node (node (lf 10805813403) (lf 3506553) (lf 10805813403) (lf 10805813403)) (lf 855787295844155546) (lf 680007) (lf 132506789224625)) (node (node (lf 15503532199) (lf 12080783412) (lf 15503532199) (lf 15503532199)) (lf 17248493745) (lf 8523604047) (lf 1153061708850118846)) (node (node (lf 15906250925) (lf 138552693194836) (lf 15906250925) (lf 15906250925)) (lf 1477220814650114056) (lf 1108013067185733798) (lf 3211553)))) (node (node (node (node (lf 873787397950718084) (lf 3260715) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745452199) (lf 138555109113976) (lf 11745452199) (lf 11745452199)) (lf 58829979639883) (lf 136904835670185)) (node (node (lf 3557007381) (lf 3342685) (lf 3557007381) (lf 3557007381)) (lf 135252682408114) (lf 62127843434569) (lf 69826438291503)) (node (node (lf 1319071) (lf 1187845) (lf 1319071) (lf 1319071)) (lf 139100906021037) (lf 122610379350171) (lf 2023655)) (node (node (lf 128105521160357) (lf 17046839422) (lf 128105521160357) (lf 128105521160357)) (lf 13624729795) (lf 14832836769) (lf 17249018097))) (node (node (node (lf 900799099506311300) (lf 3522875) (lf 900799099506311300) (lf 900799099506311300)) (lf 11879702697) (lf 1053962173398221003) (lf 131407546245291)) (node (node (lf 1261038684136964104) (lf 3441003) (lf 1261038684136964104) (lf 1261038684136964104)) (lf 16711622837) (lf 5704933443) (lf 140203773452495)) (node (node (lf 11476983971) (lf 15436128358) (lf 11476983971) (lf 11476983971)) (lf 17114325179) (lf 68725718605901) (lf 1153058409375531192)) (node (node (lf 129205167038635) (lf 126455917625396) (lf 129205167038635) (lf 129205167038635)) (lf 14295802051) (lf 13060772241828601151522) (lf 3482023))) (node (node (node (lf 1679533) (lf 3227975) (lf 1679533) (lf 1679533)) (lf 1466531) (lf 15906480331) (lf 13429734148749316948012)) (node (node (lf 981871590655615122) (lf 3359091) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584825526706189451290) (lf 1531270608053633044) (lf 1657386792661942320)) (node (node (lf 12148121765) (lf 13422878792) (lf 12148121765) (lf 12148121765)) (lf 17248542909) (lf 14832804045) (lf 210015244632158)) (node (node (lf 4094042157) (lf 119860189937736) (lf 4094042157) (lf 4094042157)) (lf 113812943986883) (lf 1612345298024710182) (lf 3293455))) (node (node (node (lf 1187857) (lf 3375445) (lf 1187857) (lf 1187857)) (lf 103916265447589) (lf 6375989319) (lf 16980484269)) (node (node (lf 10805813397) (lf 3375485) (lf 10805813397) (lf 10805813397)) (lf 33539064504365) (lf 16711885013) (lf 9445818464107209818288)) (node (node (lf 15503581351) (lf 13422960712) (lf 15503581351) (lf 15503581351)) (lf 1153025970829459632) (lf 14967070879) (lf 141304359002361)) (node (node (lf 8707709976289488486564) (lf 131956025983066) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119310502125765) (lf 15638257865) (lf 3178789))))) (node (node (node (node (node (lf 548869) (lf 3227943) (lf 548869) (lf 548869)) (node (lf 7449485359) (lf 131956831289446) (lf 7449485359) (lf 7449485359)) (lf 128107668906181) (lf 136904835915977)) (node (node (lf 1187977) (lf 3359063) (lf 1187977) (lf 1187977)) (lf 846777897163571348) (lf 14027448519) (lf 69826572574823)) (node (node (lf 14832607389) (lf 3506557) (lf 14832607389) (lf 14832607389)) (lf 68723570810925) (lf 52233044189259) (lf 679987)) (node (node (lf 89462576903014139050622984) (lf 15435874321) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1597507) (lf 1144036915530023070) (lf 17249067257))) (node (node (node (lf 565253) (lf 3211569) (lf 565253) (lf 565253)) (lf 16040583343) (lf 120410416455883) (lf 61030211084331)) (node (node (lf 99516339626131) (lf 3195235) (lf 99516339626131) (lf 99516339626131)) (lf 3825639465) (lf 14027448525) (lf 132507192090799)) (node (node (lf 3422855203) (lf 12080021509) (lf 3422855203) (lf 3422855203)) (lf 16980091053) (lf 122610245001371) (lf 25233924152)) (node (node (lf 8560118009301034107016) (lf 119858042454056) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 42336097181763) (lf 1153043565163249872) (lf 3187075))) (node (node (node (lf 368645) (lf 3277119) (lf 368645) (lf 368645)) (lf 16174686377) (lf 7315497035) (lf 129758144315562)) (node (node (lf 87421711769747) (lf 3342701) (lf 87421711769747) (lf 87421711769747)) (lf 34638710399003) (lf 14295916739) (lf 9372026984762365821102)) (node (node (lf 29139809902627) (lf 16643981317) (lf 29139809902627) (lf 29139809902627)) (lf 17114325151) (lf 12839492372788973043740) (lf 208915598639164)) (node (node (lf 837765199746654370) (lf 139650057355316) (lf 837765199746654370) (lf 837765199746654370)) (lf 7822338331541218279556) (lf 15839592644) (lf 3326217))) (node (node (node (lf 148439304618000) (lf 3490121) (lf 148439304618000) (lf 148439304618000)) (lf 33538661834789) (lf 15906480325) (lf 16980484331)) (node (node (lf 4093878299) (lf 3539315) (lf 4093878299) (lf 4093878299)) (lf 103916399583387) (lf 121510330671253) (lf 141303419363561)) (node (node (lf 56628003282983) (lf 16107233392) (lf 56628003282983) (lf 56628003282983)) (lf 12685090993) (lf 139103053717709) (lf 141304358953199)) (node (node (lf 90673421238059478307651620) (lf 138551887888456) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1035937878814244998) (lf 131407277777063) (lf 3473689)))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 1597573) (lf 1597573)) (node (lf 4228243495) (lf 131957099724906) (lf 4228243495) (lf 4228243495)) (lf 8560262138234951729288) (lf 16175145161)) (node (node (lf 10403094675) (lf 3490135) (lf 10403094675) (lf 10403094675)) (lf 12819308723) (lf 14966972619) (lf 69826572574767)) (node (node (lf 12819095707) (lf 3408255) (lf 12819095707) (lf 12819095707)) (lf 12685107381) (lf 52232909905995) (lf 1728691)) (node (node (lf 10920724719606218145800) (lf 16107044881) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 6644342851) (lf 14967087265) (lf 2105599))) (node (node (node (lf 1613957) (lf 3424565) (lf 1613957) (lf 1613957)) (lf 62125695672361) (lf 129207314784459) (lf 58830516477995)) (node (node (lf 810733704834072708) (lf 3408231) (lf 810733704834072708) (lf 810733704834072708)) (lf 1515701) (lf 132505178579145) (lf 140203907735759)) (node (node (lf 6644097059) (lf 13422362629) (lf 6644097059) (lf 6644097059)) (lf 9298010295745849426076) (lf 999920078253801626) (lf 136905775456473)) (node (node (lf 58827831861283) (lf 136350717116456) (lf 58827831861283) (lf 58827831861283)) (lf 11953868501719538221060) (lf 1153043564894748832) (lf 3252619))) (node (node (node (lf 1417361) (lf 3424579) (lf 1417361) (lf 1417361)) (lf 3557187619) (lf 6241755205) (lf 62129722712141)) (node (node (lf 120407060603027) (lf 3375473) (lf 120407060603027) (lf 120407060603027)) (lf 34638576115755) (lf 981901281160872082) (lf 62129856946257)) (node (node (lf 11342749859) (lf 17046683653) (lf 11342749859) (lf 11342749859)) (lf 140200551866543) (lf 16980353243) (lf 140754468831420)) (node (node (lf 1053944579064422562) (lf 126456320278586) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56629748359235) (lf 129757942939812) (lf 3260685))) (node (node (node (lf 1302663) (lf 3457357) (lf 1302663) (lf 1302663)) (lf 11363464596172608782372) (lf 5436465227) (lf 139104127639725)) (node (node (lf 4093878293) (lf 3424633) (lf 4093878293) (lf 4093878293)) (lf 102816351084699) (lf 990909030104334484) (lf 141303419347177)) (node (node (lf 96218610196643) (lf 11274616849) (lf 96218610196643) (lf 96218610196643)) (lf 17248526513) (lf 6376087631) (lf 140204310257855)) (node (node (lf 15906218155) (lf 128657088397396) (lf 15906218155) (lf 15906218155)) (lf 1477224663142154308) (lf 1108016365787996358) (lf 3195163)))) (node (node (node (node (lf 1335443) (lf 3162411) (lf 1335443) (lf 1335443)) (node (lf 11879702695) (lf 136355548954736) (lf 11879702695) (lf 11879702695)) (lf 50032947060803) (lf 15638012073)) (node (node (lf 14161240211) (lf 3178845) (lf 14161240211) (lf 14161240211)) (lf 16577454247) (lf 16040845519) (lf 69826438324303)) (node (node (lf 1318945) (lf 1105925) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 12765570287405265141786) (lf 2040055)) (node (node (lf 128104447402149) (lf 16912449553) (lf 128104447402149) (lf 128104447402149)) (lf 13356277955) (lf 17248805073) (lf 17249050865))) (node (node (node (lf 4899282953) (lf 3359035) (lf 4899282953) (lf 4899282953)) (lf 97318524526761) (lf 129207314768067) (lf 13355929156955920744490)) (node (node (lf 172041) (lf 3539303) (lf 172041) (lf 172041)) (lf 2039993) (lf 1728595) (lf 131407411994799)) (node (node (lf 11208532131) (lf 14630469637) (lf 11208532131) (lf 11208532131)) (lf 1564859) (lf 51133398294605) (lf 1153058410315186360)) (node (node (lf 129204361732267) (lf 109963242962996) (lf 129204361732267) (lf 129204361732267)) (lf 13490495683) (lf 6913024035) (lf 3350935))) (node (node (node (lf 1679493) (lf 3260741) (lf 1679493) (lf 1679493)) (lf 12148170915) (lf 14027432139) (lf 68727060930637)) (node (node (lf 120409073901723) (lf 3482023) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051498) (lf 51132995510293) (lf 1657386792662171696)) (node (node (lf 99517413531813) (lf 11275395112) (lf 99517413531813) (lf 99517413531813)) (lf 12819341497) (lf 121510733455517) (lf 1153060608667254972)) (node (node (lf 4094009387) (lf 138550948364346) (lf 4094009387) (lf 4094009387)) (lf 6912794691) (lf 61029808136231) (lf 3211535))) (node (node (node (lf 1695903) (lf 3211601) (lf 1695903) (lf 1695903)) (lf 11363464596172608667668) (lf 5302214727) (lf 139104396091597)) (node (node (lf 10537361557) (lf 3539321) (lf 10537361557) (lf 10537361557)) (lf 846779546229620890) (lf 778311) (lf 9445818464107210014928)) (node (node (lf 11745419427) (lf 12482723857) (lf 11745419427) (lf 11745419427)) (lf 17248493729) (lf 1576329145188302926) (lf 1153061708849987774)) (node (node (lf 12684992677) (lf 139652204838996) (lf 12684992677) (lf 12684992677)) (lf 1477224663142154248) (lf 1108016365720617126) (lf 3277089)))) (node (node (node (node (lf 1089541) (lf 3309867) (lf 1089541) (lf 1089541)) (node (lf 12819226795) (lf 139654620758136) (lf 12819226795) (lf 12819226795)) (lf 58829979607107) (lf 9150666052579047833768)) (node (node (lf 5704491029) (lf 3162463) (lf 5704491029) (lf 5704491029)) (lf 135252279705766) (lf 62127843418185) (lf 110620845065368920025317422)) (node (node (lf 1319069) (lf 1089553) (lf 1319069) (lf 1319069)) (lf 139100906021021) (lf 121510733439179) (lf 2039929)) (node (node (lf 6789194545579406164104) (lf 98967321215016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14161600707) (lf 17248788689) (lf 17249018097))) (node (node (node (lf 237585) (lf 3277117) (lf 237585) (lf 237585)) (lf 132503030849705) (lf 1679437) (lf 130307900137643)) (node (node (lf 1269787) (lf 3457387) (lf 1269787) (lf 1269787)) (lf 16711622825) (lf 745555) (lf 140203773452463)) (node (node (lf 12013854883) (lf 15704342533) (lf 12013854883) (lf 12013854883)) (lf 1564847) (lf 68725718605853) (lf 2072701)) (node (node (lf 102816082649251) (lf 128654940913716) (lf 102816082649251) (lf 102816082649251)) (lf 117111747322053) (lf 15906709701) (lf 3514795))) (node (node (node (lf 918828892453732484) (lf 3375433) (lf 918828892453732484) (lf 918828892453732484)) (lf 1466515) (lf 14027432133) (lf 16175177963)) (node (node (lf 981886983952629915) (lf 3391859) (lf 981886983952629915) (lf 981886983952629915)) (lf 105016045559987) (lf 1531274456545656852) (lf 1657386792527724592)) (node (node (lf 6641602578041397330052) (lf 14228185172) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819308721) (lf 16980353237) (lf 210015244632126)) (node (node (lf 7315267629) (lf 126457259802696) (lf 7315267629) (lf 7315267629)) (lf 127007083520195) (lf 1612349146650951718) (lf 3326223))) (node (node (node (lf 139273) (lf 3391829) (lf 139273) (lf 139273)) (lf 103916265447573) (lf 7449731143) (lf 9298240007368015970476)) (node (node (lf 12684894365) (lf 3391869) (lf 12684894365) (lf 12684894365)) (lf 33539064504349) (lf 136903762026697) (lf 9445818464106941382832)) (node (node (lf 8486285992611741450374) (lf 14227767313) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1153025970829459616) (lf 17114587343) (lf 141304359002353)) (node (node (lf 1433647) (lf 136354072559706) (lf 1433647) (lf 1433647)) (lf 128106595147973) (lf 15638257833) (lf 3227941))))) (node (node (node (node (node (lf 141841429446660) (lf 3309863) (lf 141841429446660) (lf 141841429446660)) (node (lf 3154468903) (lf 136354877866086) (lf 3154468903) (lf 3154468903)) (lf 128107668971721) (lf 136904835915945)) (node (node (lf 1319057) (lf 3408215) (lf 1319057) (lf 1319057)) (lf 828761849185206420) (lf 14966989007) (lf 62129856897103)) (node (node (lf 8117414157133615939732) (lf 3539325) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810909) (lf 52233044189211) (lf 203416228479026)) (node (node (lf 10920724719606218145828) (lf 15436226662) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 4765294659) (lf 14967087321) (lf 17249067257))) (node (node (node (lf 1122437) (lf 3309873) (lf 1122437) (lf 1122437)) (lf 8781505959783715651750) (lf 129206509478091) (lf 59930565173291)) (node (node (lf 117108525670547) (lf 3309923) (lf 117108525670547) (lf 117108525670547)) (lf 66524279119913) (lf 132505178595529) (lf 140203907735783)) (node (node (lf 6644080675) (lf 12080685108) (lf 6644080675) (lf 6644080675)) (lf 16980091037) (lf 120410684874907) (lf 25233924152)) (node (node (lf 1400875) (lf 126455112319016) (lf 1400875) (lf 1400875)) (lf 46734143692867) (lf 999920078052524192) (lf 3195139))) (node (node (node (lf 368669) (lf 3309887) (lf 368669) (lf 368669)) (lf 8855234388183685070992) (lf 5436448837) (lf 130857655943338)) (node (node (lf 102815008792731) (lf 3285391) (lf 102815008792731) (lf 102815008792731)) (lf 33539064487979) (lf 14295916691) (lf 9372026984762097385646)) (node (node (lf 29140078370853) (lf 16644087928) (lf 29140078370853) (lf 29140078370853)) (lf 12819325103) (lf 12839492372788972978204) (lf 1711436585126035516)) (node (node (lf 1053937981860438178) (lf 109963645616186) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1630279) (lf 15839592612) (lf 3178765))) (node (node (node (lf 1302673) (lf 3162443) (lf 1302673) (lf 1302673)) (lf 29140480991253) (lf 15906611405) (lf 15906726093)) (node (node (lf 6241361947) (lf 3252619) (lf 6241361947) (lf 6241361947)) (lf 105015911276715) (lf 990910679573217476) (lf 132507192074449)) (node (node (lf 1324083581899038754) (lf 16644104312) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 12685090977) (lf 139103053717661) (lf 141304358887615)) (node (node (lf 11879686315) (lf 139651399532616) (lf 11879686315) (lf 11879686315)) (lf 1035941177349128326) (lf 135805324288167) (lf 3490073)))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 1204359) (lf 1204359)) (node (lf 7449468967) (lf 136355146301546) (lf 7449468967) (lf 7449468967)) (lf 8560262142083443769480) (lf 16175145129)) (node (node (lf 12013707411) (lf 3359067) (lf 12013707411) (lf 12013707411)) (lf 12416606375) (lf 16040714443) (lf 69826438324327)) (node (node (lf 14966579355) (lf 3441023) (lf 14966579355) (lf 14966579355)) (lf 12685107373) (lf 52232909905947) (lf 16510501042)) (node (node (lf 10920724719606218129416) (lf 16107315312) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5033746499) (lf 14967054545) (lf 141304224751857))) (node (node (node (lf 1122439) (lf 3473717) (lf 1122439) (lf 1122439)) (lf 11215841098488869093392) (lf 120410416439491) (lf 13355938164705535475786)) (node (node (lf 954848892909928580) (lf 3424615) (lf 954848892909928580) (lf 954848892909928580)) (lf 12416622761) (lf 16174948557) (lf 140203907735727)) (node (node (lf 3422904355) (lf 13422862408) (lf 3422904355) (lf 3422904355)) (lf 1564735) (lf 990912328639266970) (lf 141303956185305)) (node (node (lf 10994520702001000833058) (lf 138549740404776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11953868503918561476612) (lf 1153042465383121056) (lf 3260675))) (node (node (node (lf 1679505) (lf 3178821) (lf 1679505) (lf 1679505)) (lf 3959840803) (lf 7315497029) (lf 62129722712109)) (node (node (lf 120409073885339) (lf 3408241) (lf 120409073885339) (lf 120409073885339)) (lf 34638576115739) (lf 1744981) (lf 62129856946225)) (node (node (lf 99517413499043) (lf 17046741118) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866527) (lf 14832853149) (lf 140754468700348)) (node (node (lf 1417261) (lf 128655343566906) (lf 1417261) (lf 1417261)) (lf 5302198343) (lf 1892455) (lf 3293453))) (node (node (node (lf 1433735) (lf 3359055) (lf 1433735) (lf 1433735)) (lf 11363464596172608782356) (lf 5436465223) (lf 16980517101)) (node (node (lf 6241361941) (lf 3449251) (lf 6241361941) (lf 6241361941)) (lf 855787295844221098) (lf 990910679573102740) (lf 132507057856689)) (node (node (lf 11342766243) (lf 11275477032) (lf 11342766243) (lf 11342766243)) (lf 17248526497) (lf 8523604059) (lf 140203773386943)) (node (node (lf 11879686309) (lf 131955623329876) (lf 11879686309) (lf 11879686309)) (lf 12101424440460528091144) (lf 1108016365787996326) (lf 3277083)))) (node (node (node (node (lf 1597587) (lf 3195179) (lf 1597587) (lf 1597587)) (node (lf 12819243183) (lf 138554572243056) (lf 12819243183) (lf 12819243183)) (lf 58829979623499) (lf 136905372803241)) (node (node (lf 945853788618653843) (lf 3195229) (lf 945853788618653843) (lf 945853788618653843)) (lf 104465954128038) (lf 8781650092566125297862) (lf 69826438324271)) (node (node (lf 158331889221648) (lf 1106053) (lf 158331889221648) (lf 158331889221648)) (lf 103916399665309) (lf 122610379350227) (lf 17114783975)) (node (node (lf 128104984289447) (lf 16912621692) (lf 128104984289447) (lf 128104984289447)) (lf 13624713411) (lf 14966988961) (lf 17249050865))) (node (node (node (lf 9740205152083120300036) (lf 3391803) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 11879702701) (lf 981897982156300482) (lf 13355938164155175485482)) (node (node (lf 466965) (lf 3359083) (lf 466965) (lf 466965)) (lf 16711622825) (lf 696403) (lf 140203773485263)) (node (node (lf 11476967587) (lf 14630821978) (lf 11476967587) (lf 11476967587)) (lf 12819325103) (lf 68725718605909) (lf 1153058410315055288)) (node (node (lf 102815948431523) (lf 116560312827956) (lf 102815948431523) (lf 102815948431523)) (lf 117111747289283) (lf 7181459523) (lf 3416479))) (node (node (node (lf 1417373) (lf 3293509) (lf 1417373) (lf 1417373)) (lf 12148170899) (lf 13758980293) (lf 68727060930605)) (node (node (lf 120409073868947) (lf 3506545) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455804051482) (lf 1531274456545771588) (lf 13577312605488510795824)) (node (node (lf 11611218085) (lf 12080701492) (lf 11611218085) (lf 11611218085)) (lf 12819341489) (lf 139103053766861) (lf 2089087)) (node (node (lf 7315234859) (lf 139650460008506) (lf 7315234859) (lf 7315234859)) (lf 6912860231) (lf 1612349146651181126) (lf 3244303))) (node (node (node (lf 1695919) (lf 3293521) (lf 1695919) (lf 1695919)) (lf 103916265447603) (lf 6375989323) (lf 139104396091565)) (node (node (lf 12684861595) (lf 3187075) (lf 12684861595) (lf 12684861595)) (lf 855786745484361882) (lf 188022797254726) (lf 9445818464107210014896)) (node (node (lf 127005338427555) (lf 12483436602) (lf 127005338427555) (lf 127005338427555)) (lf 17248428193) (lf 14967070927) (lf 1153061708313116862)) (node (node (lf 15906218149) (lf 126458467762266) (lf 15906218149) (lf 15906218149)) (lf 1477224663142137864) (lf 16175145191) (lf 3326241)))) (node (node (node (node (lf 73733) (lf 3326251) (lf 73733) (lf 73733)) (node (lf 16040452267) (lf 139654889193596) (lf 16040452267) (lf 16040452267)) (lf 12175256455500821782594) (lf 1925227)) (node (node (lf 5704687637) (lf 3318163) (lf 5704687637) (lf 5704687637)) (lf 135252682408102) (lf 12396576851988690042896) (lf 132507192090855)) (node (node (lf 1335331) (lf 1187973) (lf 1335331) (lf 1335331)) (lf 12685058221) (lf 121510733373595) (lf 3080313)) (node (node (lf 8560118009301034123428) (lf 102265856147496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14161633475) (lf 14832771233) (lf 2105593))) (node (node (node (lf 368657) (lf 3162431) (lf 368657) (lf 368657)) (lf 16174686383) (lf 5436448843) (lf 130857723322570)) (node (node (lf 50031738724379) (lf 3178861) (lf 50031738724379) (lf 50031738724379)) (lf 1531963) (lf 680003) (lf 9372026984762366017742)) (node (node (lf 12013887651) (lf 15704563818) (lf 12013887651) (lf 12013887651)) (lf 1564831) (lf 68725718556749) (lf 68726792364093)) (node (node (lf 129204361715875) (lf 131953475846196) (lf 129204361715875) (lf 129204361715875)) (lf 13758963909) (lf 15906709669) (lf 3547567))) (node (node (node (lf 385041) (lf 3408201) (lf 385041) (lf 385041)) (lf 12550824099) (lf 14832771277) (lf 139104396091627)) (node (node (lf 981886983818403986) (lf 3424627) (lf 981886983818403986) (lf 981886983818403986)) (lf 105016045559963) (lf 119311307530437) (lf 141303419363565)) (node (node (lf 1368103) (lf 14630838362) (lf 1368103) (lf 1368103)) (lf 12819243169) (lf 14832803997) (lf 210015244501054)) (node (node (lf 4094009381) (lf 128656283091016) (lf 4094009381) (lf 4094009381)) (lf 127007486189767) (lf 13208364209366475784230) (lf 3227925))) (node (node (node (lf 270353) (lf 3424597) (lf 270353) (lf 270353)) (lf 101716973625493) (lf 7449862223) (lf 1957999)) (node (node (lf 14832378013) (lf 3416479) (lf 14832378013) (lf 14832378013)) (lf 68723570860085) (lf 16711885001) (lf 9445818463007429755056)) (node (node (lf 1384489) (lf 14228267092) (lf 1384489) (lf 1384489)) (lf 1153025970829394080) (lf 17114587295) (lf 17249067261)) (node (node (lf 3288719403) (lf 138553095848026) (lf 3288719403) (lf 3288719403)) (lf 128107668906183) (lf 136905372803303) (lf 3309861))))) (node (node (node (node (node (lf 1204357) (lf 3375401) (lf 1204357) (lf 1204357)) (node (lf 4228243499) (lf 138553901154406) (lf 4228243499) (lf 4228243499)) (lf 7969930299079227113608) (lf 128108608430249)) (node (node (lf 1450129) (lf 3424599) (lf 1450129) (lf 1450129)) (lf 846776247694688404) (lf 16040730831) (lf 62129856897071)) (node (node (lf 10805829787) (lf 3359103) (lf 10805829787) (lf 10805829787)) (lf 11658617006051033448476) (lf 51133398278219) (lf 2023635)) (node (node (lf 10920688686960707141640) (lf 15704342545) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5033730115) (lf 14967087313) (lf 17249067249))) (node (node (node (lf 1220741) (lf 3375413) (lf 1220741) (lf 1220741)) (lf 1450033) (lf 120410282221763) (lf 61030076801099)) (node (node (lf 117110136283283) (lf 3342691) (lf 117110136283283) (lf 117110136283283)) (lf 8120639541) (lf 16174948559) (lf 132507192058063)) (node (node (lf 2886000675) (lf 12482723845) (lf 2886000675) (lf 2886000675)) (lf 139100905971885) (lf 999920078253867210) (lf 25233924152)) (node (node (lf 58827831877675) (lf 128654135607336) (lf 58827831877675) (lf 58827831877675)) (lf 46734412161093) (lf 1153043565163249824) (lf 3219847))) (node (node (node (lf 9887797121271134814212) (lf 3350935) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1466419) (lf 6241787981) (lf 1941613)) (node (node (lf 120407194837147) (lf 3309935) (lf 120407194837147) (lf 120407194837147)) (lf 33539064487963) (lf 14698569923) (lf 9372022478413690945710)) (node (node (lf 10773096719422698307588) (lf 16912449541) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 12819325087) (lf 14832853205) (lf 139104127525053)) (node (node (lf 1053944579064430763) (lf 116560715481146) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 43435608825923) (lf 15570862244) (lf 3195149))) (node (node (node (lf 1433745) (lf 3195211) (lf 1433745) (lf 1433745)) (lf 33538661720085) (lf 8707854109071898132676) (lf 15906726061)) (node (node (lf 4093911069) (lf 3375481) (lf 4093911069) (lf 4093911069)) (lf 105015911276699) (lf 990910679573217428) (lf 132507192074417)) (node (node (lf 1324114368224616482) (lf 16912539772) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 17248526521) (lf 9298154428528259072156) (lf 140204310388959)) (node (node (lf 11611234469) (lf 119860995244116) (lf 11611234469) (lf 11611234469)) (lf 1646665) (lf 128108608413863) (lf 3522841)))) (node (node (node (node (lf 1335431) (lf 3506473) (lf 1335431) (lf 1335431)) (node (lf 7449600047) (lf 138554169589866) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443753096) (lf 16712016073)) (node (node (lf 14161191059) (lf 3391835) (lf 14161191059) (lf 14161191059)) (lf 16577454265) (lf 14966972615) (lf 61030076833871)) (node (node (lf 14966841503) (lf 3473791) (lf 14966841503) (lf 14966841503)) (lf 12685107357) (lf 12765570287955625001034) (lf 17114800375)) (node (node (lf 97318121824421) (lf 16643981329) (lf 97318121824421) (lf 97318121824421)) (lf 6644359235) (lf 17248805081) (lf 17249050873))) (node (node (node (lf 1368199) (lf 3506485) (lf 1368199) (lf 1368199)) (lf 11216124826914795126800) (lf 129206509461699) (lf 13355938164705535475754)) (node (node (lf 954862087049461892) (lf 3457383) (lf 954862087049461892) (lf 954862087049461892)) (lf 16711622837) (lf 16174948553) (lf 140203773485287)) (node (node (lf 6644129827) (lf 14227767301) (lf 6644129827) (lf 6644129827)) (lf 69823216705583) (lf 999919527894007962) (lf 136904835801273)) (node (node (lf 10994736874783114616866) (lf 139649252048936) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 112713432342723) (lf 7181492323) (lf 3285391))) (node (node (node (lf 1286277) (lf 3195205) (lf 1286277) (lf 1286277)) (lf 1482931) (lf 7315628109) (lf 68726792478797)) (node (node (lf 102815008776339) (lf 3441009) (lf 102815008776339) (lf 102815008776339)) (lf 34638576050203) (lf 51132995625029) (lf 62129722499121)) (node (node (lf 11611185315) (lf 1105937) (lf 11611185315) (lf 11611185315)) (lf 17114325167) (lf 121510733455565) (lf 1153060608667254972)) (node (node (lf 3288703019) (lf 131953878499386) (lf 3288703019) (lf 3288703019)) (lf 56630151028807) (lf 61029808365639) (lf 3326221))) (node (node (node (lf 1695879) (lf 3457359) (lf 1695879) (lf 1695879)) (lf 11363446580124630417428) (lf 6376005711) (lf 16175177933)) (node (node (lf 6241624093) (lf 3473785) (lf 6241624093) (lf 6241624093)) (lf 855787295844221082) (lf 6376022087) (lf 132507057660081)) (node (node (lf 11745435815) (lf 12080021521) (lf 11745435815) (lf 11745435815)) (lf 12416589985) (lf 69825364451407) (lf 1153061708850118878)) (node (node (lf 12685025453) (lf 136353669906516) (lf 12685025453) (lf 12685025453)) (lf 12101424440460528091144) (lf 1071984270166769830) (lf 3178785)))) (node (node (node (node (lf 1597603) (lf 3244331) (lf 1597603) (lf 1597603)) (node (lf 16040468655) (lf 139654083887216) (lf 16040468655) (lf 16040468655)) (lf 50033081278531) (lf 132506789159081)) (node (node (lf 1220629) (lf 3277149) (lf 1220629) (lf 1220629)) (lf 1107989974287270054) (lf 1712209) (lf 69826438291535)) (node (node (lf 10805829789) (lf 139269) (lf 10805829789) (lf 10805829789)) (lf 139100906021045) (lf 122610379350219) (lf 2089207)) (node (node (lf 128105521160359) (lf 17046683665) (lf 128105521160359) (lf 128105521160359)) (lf 14161584323) (lf 17248788697) (lf 2105597))) (node (node (node (lf 756683911430455428) (lf 3440955) (lf 756683911430455428) (lf 756683911430455428)) (lf 132503030849709) (lf 1053955576194228418) (lf 131407546245323)) (node (node (lf 466977) (lf 3391851) (lf 466977) (lf 466977)) (lf 12416622761) (lf 6107603027) (lf 140203773485231)) (node (node (lf 12013838499) (lf 15435874309) (lf 12013838499) (lf 12013838499)) (lf 12819325087) (lf 51133398294557) (lf 1121531562716496056)) (node (node (lf 129204227498147) (lf 119858847760436) (lf 129204227498147) (lf 129204227498147)) (lf 13758931139) (lf 7181459491) (lf 3449251))) (node (node (node (lf 1679517) (lf 3342661) (lf 1679517) (lf 1679517)) (lf 1532083) (lf 14832738507) (lf 13429788193594314407980)) (node (node (lf 837756402579759250) (lf 3539313) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455803985946) (lf 1531274456545771540) (lf 13577312605488510795824)) (node (node (lf 12148088997) (lf 12483354682) (lf 12148088997) (lf 12148088997)) (lf 12819341473) (lf 139103053766813) (lf 69826438225983)) (node (node (lf 3288703013) (lf 116561655005256) (lf 3288703013) (lf 3288703013)) (lf 12027736546106405347394) (lf 1612349146651181094) (lf 3260687))) (node (node (node (lf 927837191354318982) (lf 3342673) (lf 927837191354318982) (lf 927837191354318982)) (lf 101716973740197) (lf 7449731147) (lf 16980484301)) (node (node (lf 14832345243) (lf 3219847) (lf 14832345243) (lf 14832345243)) (lf 1548349) (lf 14564368585) (lf 8892402629997261095088)) (node (node (lf 15503515811) (lf 13422362641) (lf 15503515811) (lf 15503515811)) (lf 855787295642878112) (lf 17114587355) (lf 1148553160883421374)) (node (node (lf 15906349229) (lf 128657491050586) (lf 15906349229) (lf 15906349229)) (lf 114912455614661) (lf 16712016103) (lf 3391779)))) (node (node (node (node (lf 172037) (lf 3522861) (lf 172037) (lf 172037)) (lf 12819226791) (lf 12175328513094859710530) (lf 61030211084387)) (node (node (lf 46732801187861) (lf 3342687) (lf 46732801187861) (lf 46732801187861)) (lf 135252682358950) (lf 12396716465226540220432) (lf 140203907735787)) (node (node (lf 2617548835) (lf 11274616837) (lf 2617548835) (lf 2617548835)) (lf 12685058205) (lf 122610245066955) (lf 25233924152)) (node (node (lf 8560081976655523119240) (lf 109962437656616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 945866985711370435) (lf 17248755921) (lf 2105585))) (node (node (node (lf 630801) (lf 3211583) (lf 630801) (lf 630801)) (lf 11879686313) (lf 5167996997) (lf 130857723322538)) (node (node (lf 155035032059931) (lf 3244397) (lf 155035032059931) (lf 155035032059931)) (lf 34638710399027) (lf 6107586627) (lf 9372026984762366017710)) (node (node (lf 801734203301724323) (lf 16107044869) (lf 801734203301724323) (lf 801734203301724323)) (lf 2089151) (lf 68725718556701) (lf 208915598770268)) (node (node (lf 129205167055019) (lf 136351522422836) (lf 129205167055019) (lf 129205167055019)) (lf 14295834821) (lf 15637979301) (lf 3383707))) (node (node (node (lf 647185) (lf 3424585) (lf 647185) (lf 647185)) (lf 12550824083) (lf 15906513101) (lf 132507057873101)) (node (node (lf 1286173) (lf 3473779) (lf 1286173) (lf 1286173)) (lf 103916399648939) (lf 121510599237829) (lf 132507192107217)) (node (node (lf 25841275035683) (lf 15436144742) (lf 25841275035683) (lf 25841275035683)) (lf 17248542897) (lf 16980353229) (lf 1720444884026638398)) (node (node (lf 7315234853) (lf 131954818023496) (lf 7315234853) (lf 7315234853)) (lf 127007486173379) (lf 135805726957799) (lf 3408153))) (node (node (node (lf 401425) (lf 3490133) (lf 401425) (lf 401425)) (lf 103915996881045) (lf 100949364644900102929465414) (lf 62129856929895)) (node (node (lf 12684861589) (lf 3441021) (lf 12684861589) (lf 12684861589)) (lf 68723570860077) (lf 136354006204616) (lf 811091)) (node (node (lf 22542605918217) (lf 14630469649) (lf 22542605918217) (lf 22542605918217)) (lf 1153025970560958624) (lf 140202699612367) (lf 17249067261)) (node (node (lf 3288719399) (lf 139652607492186) (lf 3288719399) (lf 3288719399)) (lf 119311039013061) (lf 132506789404873) (lf 3162407))))))
set_option maxRecDepth 524288 in
private def p2474121 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa6258bc189123d2c56011801f161d2c4e38980230042007c00e8a97055e1cd427c84fd125e24ac25a84d910f61ed4404885d03122c461f8891f07a205c449b4b0d8e26008c00f882f0f7621fc586891f056a1cd427c892f161f12d426c4b0d90521ed44048021003a0622585c713049e0abc14c4b098f722032574c7171232244c3b987710af615f403b8221053e2bb41238ae9123d0ed61da84e4960f19e402d4b058c0a2c0e15d873296031a943b84aff8ac61d2257ec74315f723a457cc8fd11f52bde3da88fb0e852bd63ce873095e72b344134af185721cca577c24f05560a62576c021003a2bae559818895872b0c4064ac1922e1c8447387bf120e1d743ad847d15d5010e1218380800302dc0218000952b13045774803952609aa3d5c7b502cf23a43904001923e05740898021003e059c4a182b50e262a5c14d829d1246091c12b832d124e1eac13988290f6a21744018001126d200e5608023003a181451683c507b60fc449547ab9232006c17b82fd128e1e443a5874d0702119411f819d8ac2016a000c041122e008400f800104e6209c3df883311060b4c10281651002200c3d387ab0fd61f540608a9900c5059e0b3891f02ba0104000832d0416059440087a70fd602fc16682c3152a248c12782ad0529059e48f815d00820004574819d02ce24dc40087190f4e2b843f58923049202fa0cecae90e061c8c47387bf120e22a44418701048e1ebc576871712962b5449f860d0562090c14a819d0666248c124892695df151c2944aed848e010448b8ae1053e248c1248927017e0d243f5894b0f4e1d6c3e98aeb8d32018a574c021003e2ba449b871915c22b8c49148318f7a20c2574c91900362b94491824f055a2b840ab82850e2e0a044a580ff15aa24fc3068a7c95cf0c8c02d4ae58042007c571c72311d223f4414826e95c3093c156829a95bf1eec43f4add90fe2b6e450882e95b323f443d4ad7959a216a0cec2b702ae067256ac68315a71c9c568c75b159f239c566c909120d2b2e2ea8ac99516239a563c8eb158b23b44674ac391a623ba55ccab9120d2b06489801b1563096c12c80188fff2394401426985661cca021c04302ba02dc0208917004200743ff89430e2609a40c6880710121efc3da890710522b0449380bf04ae2ac43f5829f08d21e9c19683490fa6252c031820d0eb52b0654b89231577008400f8aad849209ba134c15d155a07fc54b89230082245c55d80630fa61e9c3f580bf04922aac1348abf85a62af63df8832955b1c4c5564ab184ae2ac414f4abb88d21c4c48c891305660a7419e833b00ed1ffe05b8021003a1ffc0c68ab3901a1ee45504ab19232244c1a3834500ed1ffe0ff80b7122e1ffc0318ab10fa11ffe3ff8ab315731efc55bc8e70e452ad612782ab05352ace020891711062a6406087e90f461fbc08a47ff83fe00040b487ff15631e8c3f78041122e0452557c2b30e692ab619682b305392aae113811305ee0bf44a382b30f220e02554c60b154f0efc2074aa587e22a3c4074aa38bee1cc2550c8ef0e452a7e4788a9187e22a3e3dd886290b3198c3a547af87aa13d423e85d485a3221c476890c859f0ae43cd873285931f5447288588087081454782c905a20b3c0ae80b70086010448b80010f5e030425d8a9104d21efc44188d91532018c3e987a7102a06bc2d78704953b24ac1e883f0953312ec2b583d509e909a6010801f104e239c1348a9912452a6e1558818952312ec102815d122e008400f8001126e05a438c88030f561f5403184690ad62a6c4a18a97124609a441388290f7e1ed4441885d1522180c27a83c50be12a6e48c8913152a248c393824f11ce0a7c3df89070eba2a6a548ca9112552a6e4a58351069e01da54ac021003e09a4549c72314d329a44144a9180460074549481986420e023d7c20502ba02dc021891700021fac3f687a70f5e1f4c400881900c606bc54a8923152222a43df88e715332a5c3938942952f093c38982af05352a5605b8021003e09a441387bf11522a42549c3f108da0fd2548c00102d20f542d7868f0ba92a3e0218041000202fc0d687ed118a2062546c24905fa09aa545c90911512a26230805a950f194c32a8046950b0f042708287063e2a0e18e805a94db115c5364a8183fa06b253fc387087e10741d4886511ea213253ec5c70b8a118c338805a94f7171c2e28463078529c62488a7094f3088c353807694ef1c443864a7591f229ce48488b494e3088c03b4a6f83760bd2536c4590e9129ae355877b0edd29a647e88e894cf234c4574a2b94560012532ca4d0a5d298e0a085c894c303542944a5f866e0bba52ec34905dd295652a888294b70d243bb4a5984ae0bba52bc7150e191e963d2800494ab1efc43c4a53813a09b2528c5d7149f057414f4a4d8992131c00c45558aaa016a525c63f0c8a07dc22c805a949323dc3f84a478fa6291602387a70f8d290e33f85d694831e8c3d08004947f10cc3214a3d800a011c3d088f50f8928d651a87d09477095c17647798e1e1de43b84a3991061efc51bc8e70e3928d647a887094670d24176466b8cd619a402d4a31886215fc2934a2f84a20c2c1774a2d8e12287a216c3d9085a0e7a515c0630f4a23dc3e94a298fa6018a513c73f144b1edc47f4a2391b224244734a21872a18f250fc1710be1) (ReplayFast.packedGroup 6 0x20a61ee85ea8fcb1f944144b1b849e0a6258bc5ff0bd92c463918ac116292bce4868ae98f6e1c72430c8d310c12b8632385c295832b644744a9d83e6016a548ca910ba929560ae829a91531efc44184f4910f2b3447c480995e61d623f2c8fd10110b4616884f48f7723b444347b994aa13d2020c90911050006000894300820aa4153891f1246093c1508b5b0bbb0bdc0ab8280808300044a187b912462a7438c89370e2e252c02089170042007c00e872111ce23a447887bf0f6a1eec454890710521f941378abb01721c0408a87ef0f461f4441e8ac10662082c10785dd09e61d62406c06306621f5c46288428f73000454e82ab0e3224dc38b894b0e12250c00f801d0e42239c47887bf0f7622a448387e501722ba449f879f02261c8447787b9101a0aac0208917022a1fbc3d187d115820cb4570837f0486247a574c68315aa1d6419684f3052a05742ed4a9d8002250c54e894b0e460cfc57789230042007c00e88e911de1ed43dc8829101a09bc1238299053e0ac40ae8b169493292444a4a9d8042007c00e872111d223c43da87bb10521f9405c8a9d124609bc55d8247124e2c6419982b115d20a7a54ec72111de1ee440688e70f7e241c0208917004200741278aef05560cb414d875d0eb605742b881150fde1e8c3e88a9d00c624dc101817116352c162d78aed87a21752574c15d15d92ab632e854b0e9d2aae2378b36953b093c560832d053e0a640ae8b1c80870adc021489b91ea226a431c49707d920ce128830b05011f6e03187b30fb50006389800105421e745a6800105421e7454e87bf1066241c27e892b09f224bc585833f12960cb4011801d162a21ec3da885d16bd20ce3898734900f0bf416a44fb9152242442d4001803a007c000879d05661c4c58c8927155a02e427d892305661c4c58c89270492008400f801d04de209c414882f0f7e1ed43dd88331012217443f8ae9160a057448f829d031a0cb455582d489f71e745a182b30e261ccc00e802115de2a5c127832d067e0cec0ae894b168a247c0c4880f0f76218c27d89370c06201c4954aad8042007c3ef87e30f6a1ee4414880d10c22c445568922900f008c00e8807101e1efc3dd890710c62d7e3ae84f307e12d7606a852e969f1a5c3ac4aa581aa0bd251bc66f00b52046190874c8f7b1ef4408480b91da202a000c00101762a944a18a37065a2d3c15482a7123e248c1278a2f124e0b0c5adc2a10e3a23a43da887b11f6246400d8b15125e055c140831d063e016c19083c1128e2d662e486470e812b86010801d049e0aac14a815d031129961df85c2946f02ec5a782a9054e247c4918a650e321c5c49b894b0082245c51b87bf120e1d6c3ae86990d2e15b40c74a659232244c5778ae106760cfc19e816d02e2252c03b89371226006c38e88e70f7e241c3ad875d0d1a15a42b6893b126610c45324b578cde1bf25aac66d0e952d4e19982ee965f19cc5974b518e2e0cfc5774b4f803e00745a3c0b9167f1f943dd88f10e452a960008713154a0cb4585892305662c64493879d05861ccc59f82a3169d2a963898001168e0a84552894b0f0a0cfc5858b4c969f184448f4a91952222c2512ca2510f92a960008b4705421c4c3ce8a9d0f7e241c5528b4d92460a8c48f8b458c221cca552c713049e2a5c5858b3302ba0cec3998611123e2d3449b86031256008c010801d0eba2d142798aa5030d2d3648f815d0042007427d88630f76203c5a28186953b0a84389885b153a248c151891f160b2c143994a9d90b61c4c1278a9716162ccc19d8733160a13ec2fb893689f7244c011801d003617340bd801302660a04142831f015a13ec54e4b05804600745828619153a24da5a5c60f0e6d2d2658a892e968f007400f80b90fc61ee440688610f3a2c444918b3f0fbe1ed4414871300420acc58c8927058e09ba58cc33316312cd60b885ec96231c4c0118021003a2a5c157815d0e662cd40c48b111255297612b8a5c968b010448b875d0eb615c42b68203031d2d0e3898aae9683124437d4b3f8042007c00e80b904e62cf659887de9677087c03b4b398bfa1cc259bc4710eb12cd6010801d0c322c5a599c2b90e692cc647e8828965f19d402d4b2d91421f92595c68d0bb92ca62ac8b2787761392591c71f0f6f1edc47547e991ea1fa2589c75d08fa1d6a586c25105dd063e03180c10fa602de47b87ea800302dc000818e95c7095c5714ae98046008400e8b150e6a24bc27d81891256247c1f883d1160a24da571c31105dd063e0898041122e04543f787a30fa21fa405f80c115c60cfc4a5856d15d2250c3ce818f128e00845868b13151a248a0c7c79d0e26008400f818f12460924586826e95d30cfc4a5832d14f31c84567875c831f1e5c48c891306760cf403b8321049e0aac1c08281053607b4099818f048a05ec33684a70bea29e43794ae38042007c571894305661e74585837b12460bdc586827295c712ec48b8ae3128e2ba4591856d065e018c39088e70f7e220c4838b2589ea11ec3ac4b238042252c38b8aef12462a4c5464b218d121d62574cae90f161c844a588e70ada1efc483875c95c7008400f879715c60c84155837a95d32ba44a58b210e322b0449b4b218042007c5778ae3924609245714b1f8aea10c42954b1d855a2bb6576891e9637060c48f4b1984ae)) (q (ReplayFast.packedGroup 6 0x1246184c378cfe175261ac2b107012ac648e8951156130ce032804904ae30c612d80d6985f19f431f4c2d98062612615c68317f53086044808312a201a4206840f07620f9260ccacf0eb12ce63888b38981b2fcc3ac4c038d061752543c2f715f923ae33e875a8acf17dc2f642cd8f6a02242b380850b560b343c58998859b1ed40448567010a2a1c2d58531059a0bdc4ca874311fe23b44758bf98e3a2fbe3ce899097cb1c642f542cd8f6a02242b38085150e16ac4ca89810a621e744c8871d11d20b3447e864711f61cfa5efc4bb17090b362b684bb11d223ac47388fd11da2424447890d05992f6e27a8b8397b61c9a166cbef0a221d7412380bb065a0b345fc4b7b811202142d54aa78112020c5534aaf8e261e445574adb921e1b64468c8d311a12b2e3c78730950f159c3da8089010a1e5c2d548838e3a2b0426a487f8bf2299240cc66d0112021c3c686090df91fae2fd85c68fab21fc56d826c8f431a0c1e8862785a21d622b3c6271322013402484f90ace13f44bc897d130212ec2cb85310faa26642b687eb0f4225c23f5c09d17762f7c43c89091106241c27a83c507a21c4c4c28bcb0bd51f563138c188f43021c04282b91031132e00980170995189e4c087b500920134313856d13321e8461085668fa7182c37e47c58faa018a3d0c9810c4e15b44cc85970f6a14c426f84f70ab626544bc8089010e1f143d08b7b0df11f1638e88e911fa23ec39f86470b8617243e287c78e2e1dba3e2c98d16fa262438e88e911fa23ec38d86af0c3606645c147bf8e2e1dca3d0c67d0d4a30344c283d115961c72313c9810976165c03c89190a621e844cc87c50e4623a447588e711fa23b4484887b11f6223c46d890d1106143c28887590eba13d4107847b071a018c3e988f70fd61f1c433862712fa156c4ca87bf0e7e1d0c4c680e3150d189e5dd84d501c210fc05f841f059a189c3824a9b8bea170a3e2c7a11332165c3e28865854e2a6c4b847c58542165c2988c0313291e862cb8b7f0b2e14c439187a10ab62f944be47a1930212ec4738909110613d447488fd11b6223c47d8079123214c44ca873f0e86143c288844305ee038c0f08473071a02ec02387c514ba23d44ba87a110ca0b1c002841f0b6e1c12614c3d1184f13d44448c2591a622bc2ea4c218e2e3082611c60d12d92f1e1548bc712d930863bf8b1c983f192439f4bbf802a03545df4c1d880e25e260dc2570e19302e38b877694eb29d431745e18772170c2f0839e8f6b302c3da8c19982a264260bc6470b8930563c28087010a0cfc5f3c2b306fd1ed66058b5112e2302c2988be7132a1c7447487b511f630444ba8339010e02142c4837d18270bdc3a14c1185fa1d0a5bdc64716f5303e57e8722981b1a9434f89850b5e26225f3c55b17cd302e5f3806900ca151c2c14c098d061d623dfc089010e1c7c47388e90f7e1ed448388fb0eb21cfc33e86470df1301e54588f8980b1b44465c9071212232a601c087010a0dfc1c0832d05ee1d74600c8870e852c8e59188fe9707021c0428b830e852ffe199897497fb19fc2d785d497f72bcc3ac4bf985de25d25fbc5f70d890b26164806297eb02741374bf3921a22b647688ac97e302745c0cb810e452fbe44688d9120e143c38287590822189c33e863d13112a6e043808515352fb6025891d026e056a5f5c88511fa236a5f4c09d12e12f9e2c2858912fa2f844c885310e3a2f96043808511d21ed443d88fb177602744b882ab07020bdc190874313292f8e5dd809d16a225c25bfc087010a0a845bf4be18b122d0a5efc4b50c1e17dc4bc898507a21ee63dc8bba97bb1c4c5994bdb8082239a5eccbbb0f571eac43d4bd7812e0274141897097ab0e842e44bd3849e1c325e8c5770b512f3e25a84d496df021c04182b516dd2f363408758979719f43ac47d185ee1d423d1c7a30fa2018a5e4c047083a2dcc3e24bc7810e020c1508b6e94471c145118722978b05dc2f94bc382ee17c25e0c54b0e992efe21b852e977b25f45ddc4b509ad2ee634685d4944b28943a24bb78d1a175a5dac2ab07012ece15487269763093c1434baf849e0a025d6c7930e912eae29f8a3c9753178c14f4ba7849e0a125d2c91900f2026c51e4ac5958a1f82523c67d0bd5207652380628f67207420e87b310d12e8e31a862f088610725d0c32112e12e7e04c826c961f02745874b9d8e2e2e4a3d3c3d10bb11e963d387a497370d2414f4b99865a0a7a5cbc09d04e52e563e2804697270cfc3b84b918ad216a25c7c2b112d92e3651388ea971712d404e84d697130a9c3904b87865a0bdc1be4b8587a213d25bbcb7710f52e0e17b8380970323c456f84d696ff0cfc1bf4b7d8c922dee39f8b7991f62dde3da8b7591d21c72463c0630d361f6444e88c68357069c0d585110a1e02f420d841514792dce47a886496e313042944aff8f2a2dc4573867315fd2dc63a6874b0aca2cba5abc4ad16ad2dbe0b881a095cf0c945734b6d88be116c2e14b6b85620a5a5b3cb6716d3157c33b874896cf2c1c5b14b65823615842d34b638e921d2c2b08ae696c311841e14b5b8d521bea5a6cb4d0cee19e45ad4b5f969a19d43398b5b8aaa016c192874c969b1d243a583230aa92cde15188b5806602e22aac5570aa9142e3a288f90f7e22d446c862d0a161c1258ec33f0ee5) (q (ReplayFast.packedGroup 6 0x1ec23d6c8c50f59214e46288528f5323943d447fb91ca1fea3eec8e50fb91f0647287c08b7323dc2dc488d91ee2252433c8f710cd205647b8814907b23d441e481391ea204a425c8ed10950e464768390911723f446d413191fa04c2437c8fd111d20d647e8834903f242440f47cf92121f3a424c9091119078e42481e29073212441c47e790921f9a436c8a1111511fe469847e88a3234c228470591c61c12435c8e10e09212e46e8704903f236438247f791be1c122dcc8a30b711f6645385b88faf22942dc447f90de11fa3e7c86d08fd114643584508723212c1c841e3903e078a098c7f70261018e3ec80628f971f5c03140478f9e011a3e4c7c9008d1ec63e58046800b1ec400247ad8f5a00123d4c7a900092a160158a8499870a9c5f84bbf89922efa5afc79516bd330633f8b04965716bc595429d8bf20a72581c61116050bae12c82ea997f1c6465f4c5b8e32316a5b7c71917a52d963cb8b64845f01fc117423180fe08c208ac07d0229028600f80a0845b01fc1164149804205220a3c021028d0ea601183a894ff008c53f43ad80460eb21d5c02307551276040849c893f020424f4035803a00d25aec2b716b92d860158b60950318145b743e580620f921f0c03107c10f8e01883e28963022425840ab804e02aa057c027015d02b601380ac848b021c1224037805a00da01cc02d0071073e0e78a8094e300c453843c380560f0a058c027016105ee017817a82b700a40ad4c3b88aa30ea39bc6110e6d32fe12b8c5a997b10c42934cbb8862190a457c333115d32e627f85a29197232c3ad4cb78926121437d44878dea121c37e48bb91a622ea47dc8fb0e4132d60aa81a2996718e42e24cb191ce32be5668bcc905723b441548b791fa22da656c0f106f532ae38a877099531c3c3b84ca78cca18f422a85c291f723ec4744ca5821a0bba651c4ad0b51328632f866100b5327e0768742993b07ac0e24c9b88c2172264cc3f307ea0e141d64c97860a1d0a64ac099060a09b2649c0ed04d91f36023889d0f9932462b68c8f897613d2646c6470b91322e324874099132be44424c87979a221c60f4c8582360df242ac89d10a92146472885098f3050463c484f91ee213a641c13b02720bb2640c3c50bd531fe46586d291f723f447d874098fb079c1764c7b8d5e1dda63cc6470b9531de3468758946b28d40314c7583820bb2639c5690eb131c61d985c296bb055c41948af85620a540ae8c6b0e2627bc38b89f30e3227a45ae89d707a21c7447788d3115e17642ed85af0cfa1a0c4f589ed0cb6090c306879f0de92d76158829502da05bc635871313de1c5c4f9871913d21c1c3098b5d0cfa1a0c4f68c69848631925aec71d11de234c457829502ba256c4be85d717f6176c2b4856d078a279c5ae80770232034c0884b5d8b5e27ac4ad893118d210c45ae801898df2b2438e4c6d85ee1d02635c2b1163131a62d789eb076610bc1cf4c678976279a632c79f095e1bea631c6d30e822be44664c61877a170a62fc15d0529292e17a82ed01ea292a62ec6470db528de3388a3698b705c414b4c598a4e07dc07a8a6d00b50a761ee85f0852b0a743848294966b1c6459a4bc38e322f0a612c701184a1d6a62bc21d038931562b2856300b506762af819c98a711b427a4c51850a0a0407f80ac94f729ec627c02b0b8d3136123870c91b7236c3824c4b8296171259dc02f167531261a48906988f1ab41a58770988b009c01584e8873b14a4295839d086d30ee1ca843697d71c145f584f4983b009c01584ea982b0924135412d988204b25d2c6470e7d04b60968a4d8a8e0b3243dc08901060f141e88c1c84ef00cc1f9412d932a09dc4c282cd0f6a0224042853112fa1e742d584fd12f20f44096898d149a30ec2ed85d50b6216cc389887b120730544cc487d813a240c56f8bba90f7057461d84b5011202142d584fd12f221f4397887b11fa242c3ad832d053921ee43d88fb09aa135c39f83a70caa2e9261dc67d0d062664387876e949b12d40338951115623f443d84d7012e02744b88713152e093c1578733050a18440a8817a825b261425a83d10112021c30486fd0df6191c32d867d131216bc09688fd11561752096c87b11f622dc46d84d509ae1d143178705074e0e9409681d31749241e12b829e85d705dc14f42778f6a0224042827712f213f43ce85aa84ef1ed413b82cd187626642a589950a8e25f425a85f70e22019c025895100d214c41f382eb0cfa1e7443ec087010a1ccc526887910fa2424476890711fe1d6c5c38742949b24744a884d709aa02741d08a4d12e1310e476887c85d71c442f583e1002e131c21986450a5e070c175870c98771c443c18c3a944f1354513887c98771abc3b742778bee09da5f4c4f307e509de13b871115e909de2fb82770f3609dc3c28c3a84ef3104388804b009a1ccc5f4867b059a1c44025891d12a2013462184fd0b8617141e18277002e0e4c0ad81910be130ee026804b188219ec388806700d21b0c61d85ea9887137c2e14c3b92a201a427e83e10726170a5f4c7110e66265416685311876151c4be84b50e7e23fc476887d17d2135a620c54b059929362e3827784ee0544526870c97d30abc5f447e191da1f82612cc25121d30fe3c28734987b23fc42fc8ed10bd30ee04480870c8e17d437e4c3980ca) (ReplayFast.packedGroup 6 0xa5a164c5cf0591379e079808b015537962608551183a13942738b710a4e025c079808b01ae0e5422a826d00e6019417b84370cd61d42649c2491925063e124818e9bc337546f084471489378e331875099270bec6494de18eae3754368844f1489377e5148815902a06ba6eec14304dd2e7e12482fb173d376e4778a670bb5376616c81a50c7d36261528d889baf0bfc3a081d505a533b63458cec9bab0cbc5144dd3955611ec1f94dd1814a04126e7c971001a004400788a691ef23dc3864dcd8826143a6e5c8e911ce20d456682d50a0a1d726e4c24905fa14d46088dc791fe20ac5294dc5964630426e1c7130e193706100818a9b7f092417e8c110e82113c55f8dbb01ca03b416a826d105620da6dec24905fa30443a0844f0fca36ec07480ed192a2cf405c4dbb8a821ec444b47e5828a344c0ed87e5031936e60768db7952609b26dac44f04920bf46d0c541112622643f48da1008d36ce00788a29b63003c46d4abf84922afa6d7c60904d136b612086fc9b571a345024da98c4a06ba6d3c7cd1b4b230432c4da3948a36860ea8d409b3f1c844c74d9d877e172a6cdc9ef0982139a6ccc07b01021c8447488ef16622184136809709d60e841df8d9787ea25da6cac3bf09c9364e60a8d131b23050c51e4d8f877213926c6cd131b171ec43f680c09b132a4c6934d8384920bf46c38b13121a242c4158af9106a35346898c1105aa14f46c187e91729361e12482fd0f961e8c3f68d8718221d0429e853f172a2afe68981d5157e209a6c3c24911fe23e44158abd1b060b526c2c09f04e1360e6a680c09b03299c3fb4b258ae22c92168c57105a22d3a43ec87d182135fe67988fe9a870a9412482fd11d2239c57c8b31106a30443a08d27182a3534136844f028613445ca87c90f52207c3f488130b6a350a6bec1af05b131662a887490e9a130462c4d7b8e2217ca6bcc9bd0d0626e26bbc9bb0d0226f26bac47b09e935ce05b80c09ae3112c26c4d6f89721e926b6c139038535ae3ea8bba82ff222c42e88ab07e605fc2ec4d6981820b526b3c25904b623626b2c07b00fe06326b1c0bb0a513586101820d0309357e48d8079169935761c5888a9a6325146984d5b85ee1d326accd55035d063e16a818f05a5355e331866d127a1a044a04d558972354e2da884a9aa306dc31f4d4f896a212a6a6c24905f6027c136410982120df26a5c011001a00ba6a4c0330315351e31784430c6934562e385c3026634526a2c0b7102a350e0d78d4181820b6269fc65b1a6d34f633385c89a7700cc1fa4d3984b6025269bc5f50b8934c64c88b4c98b331641928ae714da118c2968d3109d534d650a8683140d063e104818e98b31d343a48c590a5134ce2458c3a9a63022c4b14d2f8b6e1e94514832f1a5b1a543ad4d2b8d3a17aa694c8391221349e1528d138492344a3f1c8610fc534962fb85c69a47260c40e4d218b6a347e25f888a9a3b1a3460ccc190e3d346e0a085ca9a330e8468bc5c70b8634560fa815a9a270be40a2826a9a2306340c5811f02d1343e00f802104dd34361e2867d17c922a645488e69a1709a430485f70c1e285450387a113c534262d78c2884d31c4c1344d079a0a34044d24d058b5e1a344458d0392161d62680c5f70e2209a267fc133178617b467ec49107c133ee49c89850ac6280267cc5f70e2217aa67bc229103933d64868cf38f6e2e22678c4c307720e7a640c719190133be4458b7499db08a436c4ceb865e2072674c2a50e3d33764a289910ac628325b1c5fd0e650f5e38886030e610b26197875908f60b241eb456399ba15942b1866b16c5339e0b18161145533964c08011001a003c44e4ce38752001442b4ce18492222a66fc70f0ee533763a4874d064a19aa66dc88b121533664358adf1715335e56c8b8a99ab07045254cd38152334618f8282999f043406c4ccd855200cc0c64ccb946e016c1e085c899930874110813e998f05d42f94cc58382328431f4c4f994218f25dbc0750916191447681c296cf17fc2f54ae3891e0f924b4c5af176d259e5088a171412259633f862c92c7043406b49618052313a4afc029004e0a124aec2530e19256e261870c92b30eec2034957928a264402d495589d204042724953848a07c44a8c1e50c7d253e0178294923b00a40138288922b00c401785f29227236c09c8296921318fc47ec5c911cb04d447248f78c7e171409e88e491eb10cc1cf48ed8c7a07ac32248e583ce056a471c79716cd00664a0801891bf24c446f48dd9292237246dc94511b523664a688d891a724f446948c5925a2312453c925114d229649c88a49147248445148a19252228244ec93511390bae38c82ea91c30ccc5714077923a01da44ac91d1129223e48d888e805b009401648478036211a01bc025006d00e60128038806b01ec01a4077922a01da008c01100ed003e0078076801b003403b401992c6006246fc95b003123764b3801891b7259400c48d992d20062469c961003123164ac8018914f255400c48a592be0062451c953003122864ab8018913b257400c489592a20062447c94f003101b6036801880d701ac00c403180620062017c02f003100b60168018908f244c00c406f80de0062023c847008d001642380048feb211c3fa47c3908e1f0a031c89d00c521d644e88748f9723143e547b1918a)))) (q (q (ReplayFast.packedGroup 6 0x361459b4e559a023942725c79d1c96198c09687489ca31d645e686831401391e50a8249057a1e7472a8941131a21fc5058d051a02280a67ac79d03c713f45a14005800a26b43cb89ab19ea078a698c871093933d6490896d135a214e2b68b4d1345078e4d48797124225b443f89a719ea2f32002c0051c8e214c0f18e511431078e0f18e571a61399646886d09cc7020403f86d89cc30cbc72fc68b0eb52c1e33b8b069caf15a42b68981054a092438f88e91662343c4738acd11de218446888971cae2d345f4892c9caf0a9438f88e7159a15b444b88e91662092468788ef10c223445f489d89303021404489810a9616a2727ce4b13ee24f45a64d858fe20452315c0f90b59078e6c289e1131e26444a28943049221fc5a68a0d13f62f3434084bb121a242c4878911109620d44378d2111a2078c2db864b147a092417d80bd05b218ac2894e4d874e0faa725c87f1beb198c014802b0b913616152871f11ce2b343ac86890eba0cbc02088ef10c22c244748d85054a09245988d0f00f239344bc4d85854a1c7c4738acd0eb236146abc0290056355c2e44b7b9bea2dea717c027005624c42ad84ec9beb021404487b50b593616152871f11ce2b343ac86890eba0cbc5e6824911d22cc4687804111de2184584887f13ba261c7264853942a04c450982a50e3e239c566804111d209243ac867d13be262c49f82bd1caa13d444583c507920f4423d8a031cae34bc50540059c8e00146c28853143234c62b68d3113f5214e152871f11d223bc4738ad916622b344298e4a926b156c3a648538ad20f9c2b68935054a1c7c4748249096a222c5988d4d0ada2b644294d5f8d021d6a44bcd5f12fd214e25a809d171613641c5844b075215144298896926b0a9438f88e91662092415e89349bcb11146754935926a25f44988b4d13cd24d627b8de516ca24d44c088e29b0b04c450a4cfb831a06240ff822e859316bc4454131928226342b68b4d13f1001672382c9000a264c50c8df511d2239c0208acd0eba1d64197867d0d061a245148a070e3204c266ec5130a1e02f42998a3c83c70be40a2822b034e19340f14c5984920bec6c2487f90b21f6619288e2800b00141518249057a1f643ac890d1216310c4158d13173e263c4a182a310fe27bc04e8b8b096a09bc26c888b02860e2c2258a3c90ff26444a2855b19ba31644fd84bb1a0a281443f867715ce1d323ecc67d0d021a0c5068e2f14090016151871f11d2239c5668759179a19f43418cfb04920a8c5988d0f15b2393c04e84b504de13644458143071600143ec4cfb89ee156c67d83bf1b2a17e42e38d170e0e04cc2f642c9942628541648e5d8eba243472dc7b719d10b261648e5991d233a2164c3e71316092415e8ce911ce010456687591caa13d4445838f059139564a0898d096a12ec4f68c5913f1391e7238e549caf1c642f9817902ee198c31f88e50386172402c81e91442378c2ad83c29cab1e5c50c8a151ca337d44f188e911de239c59888d110c22b3472882a5128e264c5f44e53955611e41f94be9973e00cc68985711ca61d6c3458a291c12126c5f44e538eae33ac24d86d1089a34ea728cdf511ce2b3402088ef10c22c2447489e3142a28644a389930eba1d6419786891c9b28a459882a5049200cc704849b07e637ac2788143111604ac0c44e479c9a391a727c9eb1c5e27a26f2c4f71bc939363cb8a19142a37d447488ef11ce2b645988acd1c973934589875b0d160a945cf8947132615b43ed8a2911323824725844b161e150a726cb311a4e234456c82a5128e264c5cf85711bc2392e2b689fd171627c4724c4f70a8e13046ca4e479c8e39243ae4e479c8e392648687b70f2e37d2723c7590cfa1e5c4c98a19142a0a9434186890e3e281c6ea88e911ce1c640208131928e17e42f685eb02ba0f1459882a5049213d437f8deb028604c4160826a9c8b0f44721c5d50dfe13d256dc68b04522b6a720c3010e8537a612c8de89c7f0bfc71ec6550e81080e101820d031538e63d187c510421ffc71c8d109c77077c3a04e39845e076c17f87409c6f0cbc3ed8ceb11920bfc34d8e358ca21d0256dcadb0eb538ce2fb85c49c6316cc0b085d69c5f198c2fc8dfb0c7d38b66f384ea9c570f2427a47c18f821f2264dcc9b1c552f5613784db02822f52715c5c90b8a1b8c3058a21078538a62da87a89c4f0f2470a4551898215442734e258b6e1ea26c5c5350a7a14fc6c54da9825e36a2711c57119d538861248e1f85fa294a706c7cd10360bf41248e0c9c3b0bf44138831159a24143ac8c110e821a2429e853f0caa33aa70dc32f04920a8c7048c95151a37546dd87c9028612643d483c7082d20565148681102938662e285c90c1e0f0a70bc8ff1056294e1518a529c1b2a346c68e0c9c2b12f427a4e13845619543694e11803e00841384e0f834a19f434581af10361f3431f89869c1b0b640a181ae9c1712d427a4e0985462e7c6898a449c0f122421b4def9bde149a702c65b0b85380e3d28dd49c032bec6084dff8b9237f647286429bf723942e24df98992096c3864df78bea19b42e2447f8c8e2f5220bca45172a28a45208689082e11fa6facce91431192e24d864b0da137ce12c870c9be300cc1f84def821a14b26e9c0331ba537b6598826f028637ae3d284bd11160e3c27a4de982e6) (q (ReplayFast.packedGroup 6 0xe8e4c08417131e250c56d88ff11f220ac5668d43151a398458989ef02860e8c5144adb9302361c20bc56d05460bf41248c3d11fe20ac546814315b615c420b4c3d931e250c61e8da58ae2341a59ec09d14a62cf459b4c3d931e250c4f784f713c200cc6de4911854630f42dc8981131e250c17e82491b4a15bc282881591fe23e44158abd159a2a3468982d31cc21d6c0a188148a0b15bc17e8249182238fc28285390a760b545228839145224447304da58b7226044c7894305fa09244fd8da511fe23e44158d4304da27bc04b87e29b4b16e44c08d87931e250c17e82491b7e350c6bec82714a5350e5668e611626361a61ec2a30b7226044c78943187a20c44828c111c7e350c4fd856f0d95350e298898f128615a46a185711151350e4f78d9b1bce2dc261ec98105fa15b4124826d012e27ec3f18adb94a627ba4c0c2fd04920a9438f88e911de239c57c8b31106a23445668c110e8238fc708826b1cc2324c32386530c92050c4c082d31c1e1d6a4c0cc9304920bf470887571cc62e5470688130a0a35f22dcc2fd0492284c49f898b054a33a46c488e911ce2be45988835159a30443a08c93089e1f3446086590826137616986230eb5104e4748af918220bf43a0844f16620a946498835065e33ac2b78d431b6905a609882fd049216e46d281690eba2434485880b10561edc57c883518221d0471f82d305aa194c32482a315b505a615181691b9a2a340a1841309ee278401984170d1212641e6875915ae0fca20bc32f131e37541d1c7c5131e250c17e84f713c238243d4865309360e8c3a08c3d1a7505a617e8249054a1c7c6e688e911ce2a3457c8acd028230443a0875d0eb22f3473085310c8e1a0c4c08169082e172426e8d989b4b0bf4509893f13160a946748d8911d2239c57c8b31159a30443a0875d0eb2324c2278ceb0f9a1a4c6d24adb81ca092417e8e11151a1c7c0a1898f148a2e544398813035e01841148adb040a352424e49818d12344c1248d0f05fa1c7c4748af918221d04649865319d516e60988981054616e2683cc111c7e22a629f853d19d51b2e29c853b19d516e617e82491b9a343c6898d0708261d74486890b0f6e2be441a871f18220b544c78d8b13dd104e45484bb082e104c486890b0f6e2be438f8c110a6a27ba20bc98f12f61c7c29a8e0088271d643448a8d0286344c1248d0f1baa105c38f89ef1a9a14d467587a51822104c47c88490a1d105e3ac86891baa1a0c5e6832f04920bf468788e911de2be44458c110e8216e41c78c930a721b2c20b48a9865e344c1248d0f05fa22a4486890b0f6e2be441a871f18221d044c789ef0a7e14f43248e0c91530cbc3ac8bcd1c361a0c0b44801896a22a20b4ca8d0286344c4c78dc50e3e05a44748dd91001386e3ac8689179a0cbc54681431a2637546ec88e90e3e38844f74dd984920bf457c88351822324c6a24dcd85fa09244138831157a2b3448288f30eba1d645e68c110e8238fc38f867d0d12283432386531286263c67580e51bb1341e17e82491a1e09b404b87e31a0e1d74486890b0f6e2be441a871f18221d0416982d5131e27ec2988c930a72191c32481a50a12139c2768a0d1b26212c26183c10b62190c31f8a050d6210d2683c24905fa09b404b8d131a1e1334683890d1216243c3db8af90e3e30444c789fb0a6214e427683bf1c3627826e2c07b00fe263c6c2c71f1586062a683c7590d122f341978a8d0286344c12482fd1a1e325468384bb1b0a23fc47c87b710921c7c4c787c519d61ea429c8dcc9b0b092464a86890d0619f419782fd04da025c6898d0f182214c429c84e709da348c38384c5098600ac48a8d13065e09246878d23065a0baa683c32f13f625fc38f8dd511d220d46a2498194260bf4124898113da33a44748b3114a526061528d07130229e2683c2a51525260615282fd131624fc124826d012e1f8c4fc898113be0efc682c4ed0a6237124c0c4bb054a1c7c47488e715f201045668c1109ea1d64076853907a2214e1e68e368263001409889ad12da24843c7885313012abe56f886a93031e3c490896d049221fc4d38aaf09f2268425a8d06912f12d44d04131800a04c4682417f8b62222a098c131142a1e740bf8b428fc713042a384e682ff251c4c984f909fa27c44f18e55013a15c44868e6114521f2c3f9817f105e2b7c5968b8b166e03a408a417f813a0a8c6a68e09022a126c1d38b370fc634ea098c1310546392c27e84f90f3a15a42b8856d1302393c34082690bee225c4558a671662243c0bf875a912f225c5a68939160a24b244bc9d9160a27d20bfc8971c9e09240bf854b1b0a2d320bfc2491a1e344c4ec89e713ea2e7c25a809d0b5e0f44675826f093605fa551c711154504c63ce81309cab12d404e82a30492310c415884b09b209bc5cf8d13074e0e2c6c84e478ac21d32722c5a70b5a12142584d0b915a1eec7224d05800a391c682879d168613e44f884b51a1538966aa84b51c4a212a725c79d168534163ce82491c963954486882b1a0a04b45bd84f912fa356c5294d858e9a24c417b8a529a0b243472b88ad0f76392c67a879d04922d0c27c8e670d02361468285af177212d41e889d69b0b243c4688e63121a20ac3f089db126e27a432582a31b09399e4ee8e4f17be280272bc79d1a01361604e8b9f1c12) (ReplayFast.packedGroup 6 0x14c43a947d999d637542258d6f09b11d4e196809d049209bc0a181410f3e26544a482091a6e281c3a987590ad2168c2d384af02262cdc4f14753928e264c124869719d637546b78d7117a908263cf8a370236082232bc79316a91416120837c882f12dc2884131825e04c44a2899114322bfc4f74131825e04c42b4841713e225f44988b6511c5105e15284170a0a1c7c152824911d22cc432b826c882f0cbc17d82f9082d195e04b87e30a8715b44fe441785ee0a9436484171326265401b845113c600cc38f88ef11ce23c45848861159a2cb472987cb00c61fcc4128115045e02e41338ccc826304bc098891b00f2264c57f897a82630a94196812f0262150c4f8897d126219b43ec87930ea60674120837d0b3a1be4313c67d1831150e0978505054a251c124871f11d2239c5988041159a09b41358759012e050c3f183ab13f914163c98e2f16f62bfa23dc2410df111462578aa8882f1e4c49a43ab897613d46f5847b1ba904c612483ab1cb604c21d5c2a515c908261be86ef0b5904c6674890d0eb2224416182f905f6239c0208131097613d4289851108f61104675413185f20bec17b82a5049204c46ea8209012e0eac4f8897d12622d7c4f343ab87561f8c4fe87930e99082647380411bda23a2098c8e7008223bc43087590d921a4c238847708f6374c27a84b3097a04c44f889e713d61e4c556413191d22cc447782a502620824137809709ce0eae2ad854713f908260a187a9148222fc3e4884d0cae0eac228413191d22cc42988543112629040a1826f012e139a097c24902620bf40b4896b123e26a4104812f0c4e14143ae8e610eb62c4c2b68681013a018c20b881b11fe23e44158abd04e207441694627923e25ac4d084f90c4e26aa097c96b05fa09240978815135614143ae8e610eb62c4c33e86810d06269c4d288f711fe23e44158abd05a60b543e580630fda206c0e88c590ada030247bc2fd0e82191c31f85f71bf5141648f896b05fa09242824815825e35fc48f896b182238fc29e853f148a33cc4868e61162628a23ebc09d1b6d14164858af9106a304471f8d8b05a904be48f896b05fa09244d087d7135604bc40a890b1cc21d6c589867d0d021a0c4d389a50e22141447f88f910562af416980631036074454682a10f3a1cd20e8c12103a206ba282c711123e25ac17e87410a0a191c4d184c10bee23da097c91f12d60bf4124875d121a242c4158af9106a30443a08e3f05a60b5407286531b761f3428487fd109604bc0a38911951a232e05a82708faf247c4b586278c4e1d7440a86cd91d22e22313c2fd04922434485882b15f220d460887411c7e0b4c16a865301ca1f346dd87fd0a12212c0978147054e09aa104c9a9123e25ac17e82490412392c27c84fd1342267c04e86270eae15c468388ff188620ac5c58271115219540eb8c628c4f12d404e832f05fa092470e827107461f140318d0711fe310c3dd8e251096136427a812507160f443eb43a38d120f34313420993560e8c4d482a705fa09241048dc7123e25ac6d242099646247c4b582fd18221d0471f86530412173a1d1c9ab13520a9c1d145b9824a051a1d1cb23123e25ac17e8c110e8238fc60c86530d1233ac104c71f14d2324a0b4c13102d20e8c10489810d9a13e427e80010546092417e85b91222385c17e824915ae35f2366c2a30d99205617e824915f220d460887411c7e141416a865301ca36ea366c8cb0d9a000417e824915462054366800115ae209c55f4ad7982214d46a14abf9c421b32551c0610ade360a366c0010d9a232e46589830f3a2a8a465c6831196398a366c2fd04922afc40a86cc957f15bc58988871b7d260610483a31c9613e427e82a304920bf42dc8001122215c47108831120a341a488c24905fa16e44eb856d006636f447f890111f220ac42f88d1159a2fa22e7cdbb0ade33aa104c3a3127e262c2e7891109f208244f64911931624fc488820985460bf4124898111fe23e44158abd159a2a3468982d30eb62c4c0a182090f8a018c3d4881b1ab1260617e8c110e8214f429f8abf0f9a230432c824909ba20ac6aa8d9289bb20dc48684dc92230a8c4f6898b127e0bf4124891111fe23e44158abd159a2a341368d1305a60b543ad8b130286025c10487c500c61ea43f1881b13f206bc2868d529223262c49f86cd8ada36fa2e7c98b127e0e8c17e8249065e392c27c84fd13da277c529809d0ae2395441787a311fe2cb43f78c11166e14fc08a43a385fa092472584f909fa173c2dc83a30eba2434485882b0f762be441a8c110e8238fc16a86530546092417e8e1101ca1f2454681431b1a1ea429a85091c56275a1d1c2a304920bf42dc8001074623fc47c882b159a1d643418a531cae27a22dcc07d12f62cf44bb43a385fa1d0432486531c7e30441d186cd182214d42dc46cd925e275c3e48ceb0066214434484990eb22b5c64c45cf85fa092449f898b13da277c1518a53096a3954019882d104e207c47f890d161201043ae875909ea0cbc2e7847b1c7116e617e8c110e8238fc32483a30ca60cbc4548e1d0d123834694875887470cbc1248c9301ca20b44138b09157a2b3416c87590d121b346ef8143024e06120b4c13102d216e4488856d05460e8a20bc2fd0492304471f853f0a7a1ec452287ed1452398448588351ad1))) (q (ReplayFast.packedGroup 6 0x104e2278da0878f03a408a87ef0fe21e8c4468571079a323c2a043ab85fa1d0460882a3151a2e7c0a083c684130bf467488e915f21d043238249166238444738acd1b120a943eb8209095e13dc30586f312f619f42098758823b04bc098879f16f60bf41978249054600dc08e87d7013a294c4c78827105e20c40208b2d120a30441d585310a7e278459b8113022a169c3f785690f460f34705411d825e04c408e879f16f600dc15182fd049214344f7845113c2173c47f88f910561eec546826d0286025c3f189fb1286187e56684bb0ada2a8c3ac84f50bea34322e7c79f16f600dc4f78451131e250c30f882700820bf43a086470f3e2dec01b89ef08a22784019898f12860a8c1968629140a1f942e746299a6e07cc175815a8c3f304417e8741089e191c1518b9f151a344c5ca8141028636ec5208d370a0212fc4c0450d825e04c428682098412362449789488a1b04bc3cf8b7b006e0a8c59183ab85fa04bc60887410a62191c286411d826204bc08e83ab099a0bf412482a30fae02745298827105e20c456f890518221d0429e864709fe13c6566879f131e0f9c257860b0de612d433e84d9103e1d641c583a90ae2213c6ea43ab823a04c417e812f04920a8c3eb809d14a626444188037120a30443a085310c8e143453489e0823b04c4097811d05fa092415184f113de25ec4978ce91b12104c47488e715f22cc441a8041159a30443a08b9f151a1d646da8143075513c6151879f05fa13dc10489e1006613c441889050e821f94418890518220bf43a0844f0c8e209c5668041131e250c19686c90492173c5028d3710c602646dd861f0976207a2e7cc1100660a8c5548dbc89e300cc4c7894305460bf41248b9f151a344c13681410286025c3148c1111fe23e442f8acd0b9e26444a28a370aba13c2314c24905fa09b404b8a8d02860504689898f128614c41e3874111fe23e442f8acd09e2173e69b8a0507a22022278cacd157a263c4c8894512861e7c196865b146e283408d837d020a1bbc05d85a905b215a43ac86930c52375440f84bd0f490f1e689898f1286191c2278d371b76364c6758a0509760f1c168420985460bf419786c9049233a46c488e911de239c57c8b3110c22b3460887411c222e7c5468647089e05040a18d37041200cc27887591ca6173c25984c11301173e12482fd19d223a45988af918221d0422785311c2236246cc8cea89e300cc6e98d230d1a1964460885510ea127c64c420992ee276c67585cf169d047609882a3023a009c01589451a0a24c208ec2a3041220c4479811d0e4e27ba08ec12f0f3e2dec01b8131041220c44828c110a620bf43a086470a1a23cc15184f1023a213230fc44f0f9a173c46087590c3e196208ec03305fa20c44828741182223cc413804105460004674898f023a17d43f28dbd140a2aa654c86ca823b20c44798ce90002209c3238531008217142e183b914d2025c3f184e713f61c1c262856d11b613d408e8133078a17c45514a69906223cc674898f054620bc59680010066113c59b80e9022a1fc43f28a4490c720bc5968b3702260df4175824102b513c60988831120a304429884b309ce13941d08097026220c44828c110a6223cc4178b2d105a2184151884d00662cdc08984f110c616b2426c72513c114363cf8b7b095e182c20685ad0dfa1bcc2e28491023208f4120800f02b50826097879f16f600dc151813105fa0cb41248c95151a3844689826d0282050c04b884d12921f8c28682091a6e260615182fd130223e44738c110e821c7c227898f13c2281467583d105a126061248041103e26040198a69154715b427a83d107920f344c18e0294d30a8c4fd897f164636f24c0c9d912ee276c2d88a991c0508263cf8b7b146e15741044949854627bc4bd89d700661c8447488ef11ce104c57c8861159a1d646088dbd1ba61b2a286c4b30f3e2dec17e82490fc6139c298855d0ab2304451b805b11fe23e412087b7157a2b341be81f90b3a069437c82d90cfa1c7c3ac850d13f521363cf8b7b065a12bc305845112f61714323865b146e0824426874113d6153408d853111fe23e44f385ab1096212456685690b6a143c3ac84771a5d21364bd879f16f60cb4323865b146e08243a089eb0a9a046c47c89e70b562b3425f85690f4a1d643498dd4826304bc32b81308ea713e45a146578f3236ba192c2b3053104c609786c9049204c432b82f7064a286415287530fae27c23a9cce911ce2b344778861161223a45988d89054a2e7c42643258ea60c944c8894511c524d61e08a9a8ea70bdc12482a519d223a4598826d013a1d4a47bc08100f6365a3a9c7530f2619b43a447d98ade1d623a9c55b0abe152c166893115cd195e36482490cae264c4a38a19054a33a46c488e911de239c56c8b31116e2c244308acd173e21344f8809d0fae09bc160814317161f643a981411a6e281c45fc571169d1d4e323865b0ea6283a426c94713260cbc27b89e3006620241e883cd0f8a018c3ff8825045e3442404c3f307e22aac6f247538d261d6423a8630826304bc12481310ea625144c88a190f26195c17b8ae70abe12b433985a30b5a15a41b486f90cfa2024529475384920a943a982f70fad205625685ac8ea70a9412487d7054a0bec17c865719d223a447388f115b22cc45668b2d1716) (q (ReplayFast.packedGroup 6 0x89c3cb88c1065a0cfc3ad894c91830bdc145837d022600cc05c8267149e0622417c67d0d0223044a646eb9bea29a21f4c17b053d006e0058009000e009445187eb123a229c38f88ef14ce1bac71883e9128223a445b8af9005600a42e485c7105e191c336860b127a237449685af0e7e23ec2ea862d06060c141e5844100351bae1f48941005600a433e85c90b8e20bc375893d0d1a2e744a649258f122e4a1f4c3e91a5e290c492800b0012001c01288a30fd62474453871f11de299c19f83e9005600a42e48647154623746fa893d0b5e24c2521c92500160024003802511461fac38f88ef14ce0cfc46883e90516013c4508a890da6089c38689310b5e234c6fa88dd11f60bdc3c5837d05de1dcc08c852101b124c61458a50924b002c0048007004a228c3f5891d114e1c7c4738acd11de2344364802b005225343418169124a01dc64685ce924b002c0048007004a228c01580290452323436943e98d920024003800b123a229c01288a30fd600ac01487170b92253432386830e4e239c56685cf02d20fa248ec28b004e00a415582848fd70a2c15082a512490fa6341807704521b4c0cdcae9119d01de48d875b15562032012c02b0016002400380290fd6229448e80190e3a23a44778af911a2299c4b08613125a01dc1e88cc111a637d42e488dd0c8e00943838c1d0a621cfa012c2b1004a00a4694819b02ba34bc2ed407792c2184c38d893109fe002c0048007123a00641588d07114e1fac45280531712027447488ef11ce2b644688a670082290c49684b5170a2e2c66085690a62234c6fa8a9d11ba318c44e83e90e0e149c21884b100ee350e08c85a4923b0ac448e43e98012002c0038d07114e1fac4528b8911de299c46888e915b20a9c04e82b1148624b44b08d2f15120ac401280291a52066c0ae85d70b9e176c37f83e909b134be33e8683129a1e2c5c94d298516089c0ca86d316d61a0c686c33f1299290e01580250052184c2e581a3081e191c5214d078516009c01482ad0509006e48d801b14791fae01580290fd53416236849e99e70e9451e482f805600a44174cd98a6a1d0a631c4b70a6a135a59cc799167131663fd8146988b11e42ea4c3d843218fa5f4c1451b212f562b883cd09e92d9604e8d6a967b1a4c3d14b3395561272580c3031c792b96603896895bf14c46614add898213aa56dc0bb05dd00160058009000e229c002894c95af14f439f4353850a0d4c1434abf870e1072183c7b110760c1a4afc321050d24964af892492430c2c17648c18efe2e4a145c00b0012001c14588db049e229c4608247124224c455f8ad70e9a0bdc3ebc2a70fad2b5e3cb88c0957f2484498800b0012001c14588db049e229c46082a7013a1c9c5608abe924324844604abf8016002400385310a96227425b84d6955b11142238bce920b03bc0758bba9183002c004800711ba241446043a38ae20e8a554c1150171290e11384970db524160058009000e0a2c46d8a4316462a24482874095470bf447d4a438012001c005824f1486229a54ec16f06760a52544c02b00523232482c2fd12092a0e0df863e94d70cfc580491d8c1a2472534c74111b9247601280291239290e14582a711b526062bd8a6a92431c2c01580270ab613aa48ec243034520be32d85c88e6b1e7459946cf8d06318a145c009000e002c12788a70d9e24c414588dd048e00ac01485c70c1e17dc308892d114a228c416873514a520b61e88033013a12d44168827105e21840208adf165a0fcc5c284d7166e125c2b4853102261d1e2d4872d0b491cd617e88c08d9f1c2c27c8c4485171c24123870b00160024003878f051630743a4874d12620bdc15987330e6a13f4496824f114e1b3c1518b4512411b3e04e800b0012001c136882d14ce17dc3048663114a0064660893c85171e3c0058009000e156c2a5889d0d9e24c425a87090056002c0048053000e00a470c85c70c1e17dc3048663125a229400c893d07a216bc33f8c270ad215b44a6828b0ee51b3e2ad8931096a001c00580090a621e3c384824700a600a43998e190bee1d1c33188a5123a24f445385af19b10636367818c92931e443994905849e2492301c60307c123ce19c87850ee5230612b88a090eb339c2ec4863891614b242ac6670cca016a429c3d10066176427dc4fb07e521361e983d514552026193832900b51f963a58749064e0ca454447d58e961d242e28103153918a625a809d0faa13621f2c39307c9102e1e283d10816279230fc2ef03d20bd22e7c6d10a1b2b1c38f41ad840a049c0d644f182ae1712135c70104d511461b285ac8827055c333866505020a1407f805a87db29141d543c784da2b7426b43ab88f228a21c8ccd3150508262d78a42826316f42df8466823b04c4097811d0f3e08244c7894305fa09241c8809d14a6209c4178831157a2b7c596890518221d0429a853d0a7e191c27889e1166e04543f787f10fd2368a1c8c2a3131e250c17e832f049227bc27b89e100660eac47f88f91056217c3dd8abd159a2a34689826d173e050c04b861f13f613042a384eb07420f1c1f68aab1baa33ac6a287a5087a12f42da8390878f0f241e68e028757263c4a182fd065e1b241248c110e82113c1d58827105e2af40208acd165a0f1c59b8099082612ec30f856d103e13d42d988530eb1) (ReplayFast.packedGroup 6 0x24641e88b851ade1bfc25e867d0d061a3434b85d9131a262432d8ce718461bda43dc5cd1842182c1df898d10f61a0c6b74db58e3a239c5458acd00ca019c034856d19ca02142b480890b4a151c4be84b50a962654298857100f2246438e888311d20e8456c8af910f6135c39f874301d611340f08a4514521a642ed820b0eb536be20683e5081d36960318805900a05926d1c3331b4203cc5174da185560a0a6ccc2430de924b638a892c804f0a6c01382989b2f04045b08015015936460e086429b130a1414080ff1b113636128828106270c4c18a805a9b17094c14282810b8a171c07f84631b1307dc02d4d87837e0bb4111863e9b07080472f4d7f8e7e1d0c3298301172935f638482ef05ea040c0f4805a9ae32a2c0208d6f09ea1a5c37f84bd10e935be54580411c8535ae232810300b512fe25f87a89ad335a42b0819d165e0c643a54d698e9a1d2418d8b2e9ab719ac194874c9ab313ac2e082869aaf12bc27b85a2907b0bf41818331107a2e526aac3430ee5354e257879f0b59352e38c85ed0bd60f6c0bb803090c713044318b709a8b1c2c697c7070535023e04780ae9a5319fc4dd4cd588062d824abc77d12ad1f961c28e14800b00143f24391800a0e42404c00510112c1e0028b0690ab001442a4563800a158a209c00508251f5600287d4999700146a54cc5800a332a650c005198931560028cd480db00140364c4f800a313a035c00500d5253e002894e80df0014037402f800a00ba018c00500612456002891498a3001462a4a37800a28da0cec0050339292e0028a4a97a300146504b83800a3142597c005165d2bfe0028afe969b00145a648e3800a238a573c00515cd2d7e0028b5e8aab00142aa4a7d800a29f202dc00500b519ae002866a92af02240428bd08f6b1334026804b0092255c034806500ce339425d87b50ad22dfc27f8b8309ea02741f384bb16fe1c8c66188e90a662b6459884d9070a356c48c826d0496338a5edc06900ca019c67284bb0ad22dfc1e28bda9a4b040c07b82f09a1b02ac2754d079cca23ba667c8ef0e3932fe27b8d94991b15b43ac4c3d88aa10d260ec0f501ad2eb6579875c9753072c0fc4b9d8ab62eb2408c79710212e6e0f381c294a300145284811855600145cd8b55064201b444a88110e9607c4232824500b604040ab828897370c843a68b9b06420aac12782830ab602b25cdc321176a0c8407e874c96ab1e541908b54958311bc5144aab85420a52544c7190be529a638a85f294a319f43418915114921fe002887e949f12bc2ff840890ff1e5c43f4a4385620ccc65f4961800a00bc12382491142253638b8b9a928b0cfc4a0c2b105290f5e27e83d6927b2b0426c46158c2a1ce23a9c79d0ea524e6591873e92631acc541492d8d5e1dc23bdc77b0ee124a60198d3b1a0a0fc248ec56d1799246e36f85a89183180459a482f860a026413946eb8dd605ea3f5c21306fd1bae1108c3c864b1a343ad428b894e1bca03bcaab093d014e196829880a315b43ae404f8ef61dca015c6a10c7900a62d987a88037149c005c4930c7900263bb86e30ee5001e04e8c62800b00144a280070e2600244a4800505662512004c005128a0acc0048005128a006c0058611004e1c4c145829a804f087c0bd401b805600a4692400b800a2514389828b0649001e0048007001600144a28027114e1c4c14580510056014c014801b129a013c4b086110bee228c0b488a105660ccc14b817b00ea088410c85c90cf61c3432282f50a4a10d2027c0050cae251200dc33f001200144a289610bee006c389828b05661e1414b8771044205ea013c28b004e00a4012c2af0509006e38982b50f0a2d12002c00b0012001c03b80051a1a002c0048007004a228c3f5801b127200a401585c70e4e239c5668df5127a001419685f51abe0062002c02b0052006c49c85c70e320a2c5d4800b0012001c03b801b127200a401585c7009e24a42fa8719004a1c6c14580270e7620bc00286eb050920be3bf87708dd70aac00240dd82f20a7a027c04f005600a400d89390b8e17e438c828b00a2002c00482f501ba071403a821907c217ca06ec00b0012001c6fa807791ba20bc01580290b92191c0058009000e009445187eb11f5013e417802b0052006c49c85c90c8e171c2fa871900160024003802511461fac145870d118201dc3bb871f11d22be402786eb00a2014c188867a809f191c00480070e36014402780531252037406b852500e2070c32287410cf60c8400240778012001c005828b004e00a414388a7105e00ac00d89390b92191c2e385f500321c6401288a30fd601444608777129a05a438f88a111d223bc47382ed15f22344566874111ba37d46ab81c50da207ec03b482f80160024003802511461fac38f8ac3105d230602780070a42333a417c00b0012001c01288a30fd6006c49c8719005200ac2e385f5003217e4496828b004e0bdc14388a70b9220bc4698df511ba0bf4450833305da01440df824511820c143c5894d0e3e239c4788acd165a0024005800711420ccc38c828b123600cc14f815d03160624114826715521fbc41e87a306622c4a460c71f11de23c45848b2d118120be004800700160a2c013802905ee0a1c453864700321c643f5805100a6187433d872711de239c47888d116122b34596882f0da6))))) (q (q (q (ReplayFast.packedGroup 6 0x264438e88e7164a2b344748af915b20634044808500f224645c58b010a6214fc29e8a450b5228a42b4868b0eb12ffe25a8191132a2a044c8871d11ce2c944748af915b213340c68b7b09fe0f9c0448085187215a42d4853117fe1cfc3a189850ca607844828683185930e65668087010a1d7419682ab06fd2ffe298873f09aa17e450f4a818d9206345bd84b50112021409684fd0b5225e42b487a1130a1c4454082b917df17dc3994a8180d2019c0328dcf010e021454082b3025e2ffc1bf418d97de063438e489f8fb6227c2b9418d91ce2b3447788d111d22be438d8191132a063429e853f096a133403c89190f3e1e2c4c6899901062c9427f83e718721a2c51487a3148a21c432a8b330e82076436d4c3991de23444748af9032226546168c378caa1d040ec86d2985b239c56688ef11a201e448c8047148a21dc5148b331b061b62611c2b118b52fe623e8d74964b01045668b2494c313245304bed8b621ea25edc151050d06360c6879f131906365fc84b5032226542668079123223a44778ad915f22c244308a6709ae13545c587430e7e026c1d0844d12e20784323804710ae17242e1814102ae25b43c5899917b60f9c0c683d1130a17dc4c884ff0105063601983f3016a06325edc979075217e41c5838518592e86486890b18862be426a873f143f0e845704957812230e412e889490cb02b414347b588de11f436841918f2e064213ac4330a4d06460c8899110ca06444c88275133236fc0448085188216a42b4866d0cc626344c48ab9179909d6620874d04ea1c546df80691882255c0c88991011202142d4804d0cc610e43da8bdb19e20cfc55882eb184520662fd8a1e8f6b06446208957011202142d48b7b12fa1ed45d042759b7e019403380691882255c67284bb032226443238089010a16a42b48b7b00f224644c2866d0cc626344c485af0cfe309c614897909ee25f43da886512e21c8c18b88e911de25d445b888b11a218bc12686d303fa21320c8cdbf0112021462085a90ad22dec27c84fd12fa25e425a819112ae1d346e38275130a2e144448a6707a22064331898d186e262213ac2f70e1e2fb42fb82750e652fb64be806900ce01946e785f70e660a845f685c714f60e841cb8c4d0c512fb62fb85c117d9371e17b870f12fa019c03280690e02198c4c485af130a17dc39982a104ea373c31483a10b8e2fb65408d1717da132c386427584f209d42e38a7b072e1c320c8cb7b09f225f425a84fd1b7e02240428c410b5215a403280690b0606445e04dc5854618a20c8c99912f2019c03488190cc6263436189890d023714684898519f21c442f683e10e66131c1c9870d0b8e09d40c88bec9b8b17dc68489849b7f31043a44dbd95e61d6a4adc71905d6256a6dac74906b21d42688c29f032e0a62637cc6f1981327e38e8990990303541794be58a721cfa5ebcb3115f20c1464f8272977b143c3108758954f019c03280690a6a15dc6724a278c92289a523c5350e7d21ee06a852c8ebf15a40208b84859b12d4614415f854e3052041c87b130a020c4bc82cd0bf625b4154872711d223c456c886d02be389c5538bd71779057e166887b130a17ec4b682a90e4e1edc48688e711de218458485f5131a020c4bc807900ce019448c806917ca025c0198bd7178e1d7c3ff8a470f52373c0af8099013a1e8c688897d045629342768b950742126c69d495b84ae256c611c70d098a22523afc87b130a0b342fd896d05521c9c4738be50ebe2f5e166887b130a17ec4b682a90e4e23a457c8ad900ce0194034856d154e33942988a4d0a9625f44ca8b8b0e8625c417b824f05562f5a5f2c2cd10f626142fd896d05521c9c47388e915b22f94166887b130a17ec4b682a90e4e23a4598806700ca24640348acd0ebe291c6e78c210f51291e523898482bf08a40af818a9843092c6ee475f90f6261416685fb12da0aa4041897910f6261416685f5131a2f1c56685fb12da01e439388ef161200cc3e2868b04521d7c105818a97cb2a9c5dec531149a2ef25e3cacd1641291e38c875d0aa30cb457742cd810621ec4c28bc70e42239c5668041059a2a9c3ac867d0aa225f425a8c8109e915462a887d18986363a2a8c06907c22f92166c551132a21ec4c28bc70e42239c56688e915f22b64044808700f22464298873f0e86191c0f082cd0eba1d6433e820f0dee26343448a4d0ca628a44be890514890b362a8899510f626145e3872111ce23a457c85310e7e191c166804109e6151c4be8c210742170a2a8c87b130a2f1c39088e7159a019c03280690aa2198c3368989131a2f342b68aa70a9633922a8c08310f626145e3872111ce2b344778b0911d22cc456c806700ca01a42e185c5074205046118dcf161e25f41dc83e10aa2025c27187d104e51546033806500d2154467282cd0ada139c3ac8707148d308e2e281410b862f1c4bc804d09e205444b68c2307860e4c01981890e3205742f84c238772225426280a709ce15441664c098e321c32553c089010a15a42d2408390f6261404480830bf22a9c206840f12fa0f141d08c2110da23c46044c21896a21ec4c28089010a13d42b485a50a62135456c88e918132f1c390487b8112020c6da871d11de239c5338acd008230844bc887b12fa12d427a83c5081a182c604898c98430104044808700f2) (ReplayFast.packedGroup 6 0x1241c8480980922022583c049160d38860248e4e90ab012442a45638092158a209c04908251f5602487d4998b01246624ca18092328262ac04918a9313e0248c4e801f0124007400d80920032008c049002131460248c50946f012451b419d80920672525c04914952f460248bd0965f01245974aff80922bfa5a6c0491699238e02488e295cf01245734b5f80922d7a2aac0490aa92a160248a8494fb012453e4037809200da01cc049007129c60248a7080b7012402d466b809219aa70ec1e1060d386e25a8a229c2f17fc35383dd0bdd38560248a6b001a004400780310bdd154e02485530a9e016a6d8c049002236c2708c7711c1f30cc14f4e0d8092055c27885c708c63622704c70712a911762d385ab08ba12c248dcab900a10c4e02483128dbb1b7448d4db3809200446d94e038e320a6a652c10f1949380602485590aba016a6fdc6430c7a08740e14df58092003c0068011114137b610d81c29ab701246ad874892ab01241df8d950b86171c4aa846503ea016a61fc70f187d185615d879b0c2937ae24483990869379600b842f03893786024842b00b6153406385289bbf17d42f64ddd8bf217b26ecc1b90c7d374e34689ba9997043c6654dcd835a204c5ca4dc78d561dba6dfc6170df936a612083809aeb012437a86f3048212b40ce8ae70e9d35b608080949a530f842f54d2382f217b2678c88b12161d8266ec1f305d9332e2ba8dce918f2b34424875d0eb2143c1078477118d327e25a89b4993714bc29380f701ad31b64de8d2913712ff66c08bfc98830d3c6204c4d8d6a1dba620c6b70ee130e6024800f0022003446e4c33844229ae0248a6a985b00bc14f411d84c204720b4c17d02d11afe02480f300b51af635e80750d7d2ffe25b8cdc907b0c1441e411d82fa0472097c261025d2ee632d8c9a976f24dc69149358cde24d25cdc493176d2e3e2d78bb8958302045604a698d5e29a254ec2b1153928ce12b8a3296ff07546d44b7b843235b259dc13517352c5e024800f001a0044452482990522ac6024800d0022003c48a45e98bd20a7a543c049167529ae0078cca8fcf1f9c4404a4d82820e842e549999c621ea44cac5b107a617524c8c2ab067e0a5a4c6c01302a22e0a4c4c3d11be1261656c8bce92fb299c57640659b0601924bcc8e505d925d62ed85b119cd02ae00980aa92db005406b495b948a2b024abc0971775246617e8740912b0adc14045e183ba07640c24439854a2a8a0c8c3170ea104b60e0863e811321845504087867e2daa041c7150d4a2c5a03cc3110ea101a6543871c80cf005405540658d161b62026c4bb0ada2e12025c53b0a722912024c04d0f3e26343c589990f3a264438e88e7159a2934096897d00ce019403480830b1e02242b68ce5098201243ad86810d0626244c28527010e2dc2024c12d12fa01940338069009a1e2c4cc80890ada339426085710f3a2644041858f0f3e1c745268757009225d42938b7101aa25d419688e7159a23bc468804d0f1626640c889950f3e2634096897d00ce01a40258d830da6191c3248989086622544ad81c10311012e03c880c809304b44be84c111de23444748af9032226544cc898d149a01e403380650096012448c8069057a0cbc71f87a31afe378407787410c8e19244c48b711866035c38680130e32070c0c4c6c50c7d0226026878b13321e744c880830b1e1e7c4c68191132a1c744738acd11d22be403c806700ca246403487590eba2f1c345808919ca1e8c0318845066238fc3658d7e811301343c589990f3e26344738acd0eb21a0c4c28bcd13122934096897d098214a429380878866255c60440858026035a026ca4d025a25f40c889950112021c0428b7b0b5213e42b48991009a15dc4cc8189131a1c7447488e715f22b343ac875d0cfa0cb437c837d0c8e31b20c4c191132a02240428a4d0b5201342bb8999025a25f45bd84f9132215a438e88e7159a1d7419688f1165a23a457c850109ee25e4043807912322dfc1bf837d05420bdc3a086530caa36ec07680e9017200cc5c7404d825a25f45bd84f9132213dc4bc8089010a29342d4856900f2019c032891900d233942c184bb14d6263438e88ef11ce2c240208b8509ea389c4c283cd009a05740b8896d055200cc0c4818b04522d445148dcf02861e92026c12d12fa2dec0448085149a16a403480650b06019c67284bb0ad2064427c899114d61c7447380410e2e13d41e284f712f22e144c2804b009a17cc3b686af053e19ec21c870b0bc22ac2535c12d12fa2dec032806700d2339425d8089010a29342d4858309f2264427b89790ad21c74473804114d529360968a4d12f929ae5c289850e2e29aa5f1c32d0eb52dfe043808511d2239c57c8acd0e862e1c3ae4b1d896a220a553c53f0e852a0629e83a709a925c62e185c90332186a481c50f0e7e1044323863c831b1c5c58e412d825a26640c68971120626445bf8722920704b4481497191d22b640968999031a022404289710b5214c45f1497195b204b44cc8191132a2a9c5f1412d831a2dec2668089010e02144b8898d025a16a42b48a810eb219f437d86090c1613fa540c971131a24343db8657193d04b6266818d16f604b427f8971131a06444ca8c9f0a62022404388e915f21cfc32387d292e32a045ff8970950312d40c889951502)) (q (ReplayFast.packedGroup 6 0x16bc34683d100662a4254fca1b13ca26bc4e18a0907a22e240198a9e9a133c0c38e88e911de239c3db8af9106a21845338acd1a121d6c6e98989064a3aa4503498993ba269c4c48a009d530c944e5824905fa137448c4d0993aa284450e89e51386282412482fd0e8216bc1e885d50c460b4a665c8e911ce2be4566875d195f27547878a1c952f12d4684428f867e3b7c2df832d06762a5c38387090e261c641478caf1d52184c1de860b1d9a332a754cf1d0a5a02ec1498ba70ad23c0c38e88e911ce20d4566875d13aa287440389c2995f3b642934a9786760cfc76f81c7195e18242fb861102f63aa454b8cca9d5317dc308817b05660a6c3858090995f0cec19f8edf065a3c5c2b48f1f1e463c9c66586131e061c7475488e7141e28746578a149d531c7478388e71e262b34636875d1d51332e2ba8ccb1d2204bc6fa4f278aea3c963618ab09e470cfc78b81c70ad2182c2fa8f230966131c2648e6f11b2234c68488c49e473c7419d8edf0e1a096c29680d700ae0f0c2ba80109e3f15d455a4f079e0e1c7278bcedf0b7e071c78f870b098e132478b88a111b6237c46e88a71e430bf412487d69e3f071c0484ed99876120476c8f1c9aef35dc4e14f1d88aa0e541e14f1b943a281c50c8a1513820a9c56a4f1993961a0c4e74f179d9a0aac22a8ba7052614aa78ac9d1143604bc4df4f1391d2239c57c8acd0eb63c464ea8f0f9422285c74d89c29e1b39e41434f0b93a6287409789c09e1328444f28a1714120f4425a85af0cfe309a783c8e911ce2be456687410eba3bfa782c0a301293c0e50d8a0d13c2281419283d117e62e3a780c9cd0c92273a77fca110c92285a76fc07318763b7a66dc9ef13a2283450289bf049212d42d78cdb06492aee55d892681231c34294852701223bea77ec68d0ec13bee61d839500dd374e6e989b89a17342c4864ef987f63bda2c6c58d0b1e1be277bc39307c13bd6507868d140d3bce00680189de31c4c60d47298e521c32777c4c7099201ba776c7950df13b9660e87508527022c149421f898e1324036414d829a07e20e3c1c7043e3b1c007821b150e16fc7724ee993c6283c5038c6f14293b1e087810b16e1087e0e380171d8e16fc774821f001e034c087852b187610ac0e083c30c7e17e430586c4843f097410f8eeb837604fa774c34b069a003a773c345001d3b1e0e385bf1d8e30ec771833d001d3b8e111821b0c7d3b1e7638ee3021e003c543821b1dcb096409f4ee38a56031c0078a87043604fc38585269dc31e7c37c4ec79d8e3b7e087810b0a553b1e009800f150e035c10d852d0e1604fa431c2591d9a02a40a6805a852703cc06b41c780e60ccc03a82591d8e130400985bf0526122c249863d038d0a4e2608cbd098201cc03a82590026071e43180d700aa071c14947a794121e9c4f248078492201a76eccc113993b6e4dc89bb198226ca763c0171d8e108c240848b07863b6620183609daf092472d493d927a1c7276ac5af0bad3b4e25a89ec9da327b458789bc9d8f0ccc2ba8ec69d9f2b9c3a84ecd9cf23b2e15582809d9312d44e34ec384b2005c1e18e531d853b1e0398017002614ac762c0d700ae03c41e1840308021692761c13f00b2071a760c57f0a553afe1e88b8e9b5736ac5064ebd8e3a281275dc5db07a2277275cca0307a2277a149c13f05261c3275bcd910d7a12521b0c5a306c2169275ac5e7027d3ace2238dba98730694280888f108e01bc0368c9d038a234c0e6805903d21a0421b87510a4e30e42b486490eb2242c57c88b70c621d0439f80ef088236ea627c05b0856313a758ca070a6a27d2757c05700b20caa756cac90e3d09d626382749d57055c15b82889d530bf44ea4e478f2e238e72388e28d23058c34885d69d23003c74848158f3e20525fec5af17f93a9e11c833b06fd3a96121860103413a8e2608863187614b250fc8d110c21b4450f83ea9d4317ec2f64e9f817a28f274ec25900d51dee356877a9d370bf46454e9982de0a7a74bc34f06a20042516c60707b628b274acc330be132660198c989d27085437c4e91801a004446c4ab5867a2a1c55a4e8f8ff61f22746c6a50f121dd262dc24f055a316a745c24f055a39ea682c3f11a0a0fd2744c03708193a1e02d83c109c92bae154803315d520a62f6817910513a160f682449d07120c1f04e8182b236242e44de18af2378273fc25504a6236273ec4b517d52cf634a8b3c9c9b2ab47264d098d1a342273dc1711c0539e618f831d00b539d673a85289cef13045b88e758a4e0334739c42b00b539c632288ed16f539be26384c9114939b66a2816d005d39ae0a585c69cd31a34606896899fb17b467e85f09ccf05442e44e6591d22be417e82491b963042365c90d121622dc42582c50c5d012e47488e715f22b34730804b0d961a243ec46cb9c7e1b2c3d18d7e8097239c5668e6111d22be471f8b130f4628a40258d7e9cbf06f40074e5b8b5e288a72ac5f30bda17e41f046bb8d761dc2729c17702da186a727c30f061a016a721c5f9105138f620a881c9ad31e4c6b44e398e0e1ae43bb848f0be538de19982969c5f15b46144e2b836a0bb2712c6a10d4600326b5c63d0c8608743508db2809301246b54d7d809235f26c4c0491b1136360248d8c9ad301246b44d8b8092362a43fc04910fd001602480048723) (q (ReplayFast.packedGroup 6 0x3a663cc3b08a215fc3ba4ab1927a03b444149159562331c48a4f618f2e1d2279dc5791e753d7e06b8e5f092614aa7aec63d043a190a7adc16b027d3d660b782249eaf27c458789c09eab01c43628d509ea71ffc0b24e9d84b63a7263dc71518f53cee29585a5020e035a74cce991e753d463bb84510a4d054e0a9828088a3123461d4285850a0a1c1b384509e9f04646a94f4d93aa28744e18f4b85fa0b627a4ce5f0c7d3d1e12a80949aa3031c0688d5100b53d1602d81c3014a01b27a1c5271e7e14b26a8cd5100d5249634f871712493d06383829e9e7f04341494f3d8d5208f47704f3b94d60a7a79cc4030802168a79bc9a5139604744dc4f358e161c1c0b9829e9e6708f437c4f31801a035a796cf2d0d061a045004f2f9406277c5828a0a9e5b280c3468a0a9e570ae41414f29898e3bc266ac5750929289e4f78a0d1426289c50c4ccb898e2fde12b8c0897bb06e43214bc18f5627ca5cdca0d13c228145098a19183e2bf66038cc08c5709447944091866602422efcee303720c6631f864308621b12172cb1d11bd071e2aa83191781024604884610b7e0b94771833f038e2bf470c84e30aa6130430886091dc61c4c2ef8bd30e1a2fdc6b3862b04b622840978dce838f005c0e38b9b021e004257ec0910a8e024419f85bf08c214c41d08b610c26182c6368a8b9a722c7478a44df89be33523b4c9d1182226fa1a9cafd0e39071e26380150866071a172c0910a620cb41d0835319960ecc1dc82e50ed218242fb86110b12152c2c28bdd15153b1e3c88b4c997726bc52989c28ed30b9466583b907660d4c04885bf07423cac2a580150a620cb43b48ec719751da608785750b12161c3b480109d8f14c41278eab1d8d3cae1728ccb077202441a98531074217d42fd8f2b0a963bb2795c51516dd3c8e2a6805a85cb332c1728352999702442a38cca9e333c64780873e99970d4c04885bf08c22d8470c86130c1615dc2a58569065a31b46658f1b8e3a3c52394c4b513e10d4e0488353002a131c3944a8b9e1634e478d8bcf10f2310c5668a8b11fe3a4c78c8ea913993c6e5088a17144f12d45134cbb9e062de465d8ecd1e3330444de8c1f13753bb678a8439197604bc58e89b4955f27bc4e88a0d140a26fc25a8bcf0b5e09245574ec79e0602b47634ecd963a27c2763cba7050e0a8438f88e911ce2be45668c13141e281c1928a1c9d570404081828686a702442a383529d2f0ab45d34e939db626f273bca0f13c6281c6608a149bdb39e475543538b7e02442308b611c320fec20085f90c26182c19f854b06a532ee4e38ec911050d4e2308353020202c4636c24f1d990d8609f806c86a71af419d833d06a61c2c28d8cba86a70cec298832d06c218ac1a98c6d1e2934e64e389f3025e26d2636cf1b0e3a23a47898af918da1cfc6088f191dfd32ee1a984951bea373c0978e908eff1dfc5a647ab8f562f3a3b5c62b0e19177e03980710ed609646a885df0e192fde0db8cbb001d1dae0858d3900d51da61118e928ecb39e46d04729872a071a315c25904b601ba1b0c361187600340e3c1c70a5d0d86039810b187614ba173c2411dd90b962bf8e96838f03dc08580d681230cb40e3809106c216fc77187650772130476383bf07821da4173887b00de3c9c30485f709621b1431f81b905ca016c38687290e5618ac27342e78ed213047718a611cee2dc403781b905ba0b9c31f81f90e1a1b9c2efc5df0d891da626087690eda1dac31f82e50e191da62608e7716e206e4173863f0ed21c323b2c0911dc60d840e3832d1bda1d94087887b17ee183c1d98ede97ef1d9408780911dc637b40e3832d1e3a18f4249801117ee3c9a3b2cded01223b8c2df8361038e0cb413a8a610eca3c8c03788d908563c7470c85f90c1636c458b80190d0636f2794c313050d37b61a483608ecb14ac174864286c30d841dc81c7077e3b1c0488ee30b7e0f043b28b9b065a37b43a98f27801a3b7a6f6c3611d8e02440e385bf07720efc1e085770ecb1304771832d16e2149c65e80bb01ae10c4450805501ea03c46f687510c7e237433e876511b20e446e78807106a242c3ad4bf78c122fda3b2c52708621d9434f84b10b510d860488ee3038e0d840878b9b00223c3c307810f001a00442b4832d0aee36d21b0c091038e09d4787840308020d8265ec4c9197a0032791c10b00d613242944f0f9e3a3c3c1e14f1f8a4e14a478e80d70806100407885a49e2f11ec02d4f0f80b237ea76fc8d90ad22eb446d4bf397e60c92048c333012136d646d8bad11b12a5e5308efb0a4d21ee006848b0903132443d428f91b2237c46988c5152e2292048cdb5051e1d4c147833f038e12040484e9b93a2283450c8a131d3626fa048c3bf07723b7c196833b012215a47878f031db21d742ba890d001a2c5c456801911a633044624f0f86761c6479340918b7e0f041c883bf065a02447818ed91e361c7447488e70f6e3c4c57c8acd18da3aa4500868314153b6650889e5142e31bc504409189821c64048443993aa28744d789c31dfe10e2240c33f0bea0a3c1df8edf065a0cec24085691db21d7448687b7065a3c1e38e8f029db315d47484391849e0aac1c882808903071c19d81cb051e0f0426085bf0a4e3a8c61d848d09023bec065805b08f609041ac81f8952328344f08a051356) (ReplayFast.packedGroup 6 0x3cec79a44df816a17dc26f472d856630fa26fc0b51a121304048870f0e1a1e145a1878509be1cbc3968b7d195a14b2396c70f0e5a1cbc3b98771198e16042bf86b715a5342605a870f012216fc304860f1c322d8478e805716fa1c343c287730ee216042bf8f6b1ec61b02618c72f05312df6385852d1bde30c254fc01914632df446940b5816a28c43058a9e963b0f145c74a318f7e02d42308a31153e16fc3098c6d1e2928c63df80b514622a7e2a38b609463118429885bf07420efc3098c6d163a34e23dfc0910aee1e2c3df497d939a27144e5880591de1a342d7897c851f1c1c3858d10816b3d8405a417980c616cc40240d181660fc205aca3102f202d406883a10b7e182c2fa860d078231b454f8e9d0742182c2fa860d0a0216fc1e08c6d153e133438e88ef11ce21845338acd11ee0a3c68488439e6e1f2e34685af171e25a43ac820b08f21f2c421833115da267c08e89b2851f1c74477886111ee23a45988af9127627345078a01134e27744dd8d27054a0f445518c1107d611247af42858a56389406b40d182f2182c1e1845b1e3a28c42fa860d01a202d42df8091050a3abc3cf8cb90ad215d4572828f1d3b27444d58f031ca704744df428f8f3e0a3c11e8ee106f219f41508c18851f003c006828e9c4b13242934ae593aa286c5088a09135e04f44e18249054a396a142c285052614ac2ba82ab15a608f47ba8ee095a729ac14a4285849e0a121bac6490da50a1627f8284832b3cb460c4179812216fc51880b501a20dd40bc85fb15a60f041c881b30742140454e89411d4605740ca8e53005e072c065805b039a07e417b8ae5099a3892572ca0d140a2b9474d4e258e3a23a44778af91662218453388f71cee3a4c3a18741089e30ec15380011ebd30ee4e6896913952b4e1f186bd0786116c78e8a9d128233545354895939e04bc4de476b939a04bc4dd4179812228c405a80d106ea225430d84c10e3205e43b58f2491ab2a3c46a48958786116c30d871902f222545778f251ef215d414c84ff06e6169244ac71902f23c942ba8cb882f30bac38c817900da096c14f43759462034405a85bf077e17e430983bd0d7a31b47858f1b11d2239c57c8acd1e223cb43ac856908020fec2018091112a3ce429585a5092a3b14078837306da0dd4006805b052a08640fc48958802100c61d807509163ce42d2811b06e60db41ba805b03f2072c09c829481a3034405a80731876182c56988948f4f286c5088a090e3a16bc4778a670f4d22560398c3b0786116c44a4d438e0e37ba44ac79f112932f627f85a481a302d40398c3b01220344569c4c11bdd1b9647788611a7506ce76c8a1a827b12d44f940d180e630ec03885bf01a2184c761806b099237ba068ce9d00e216fc09e861b07863b0c38c805700d61324068809515de02c209ec4030802350a05ac13d078228c405a860d0b7e024437284c100361e7c6368ad30c7e3d240d98b71197a11ec0f482411bb716541be4cbd83863d1411e858d09cd2b4e33e86a31c4a003c6fa8e911b66373c46d82a5023a2b4a0d9cf69198a06cc79846e5827a0f0437280b49563286c50489e50e3a0f446ed46e58af22dc46a881070dc61b942d4413d816a182c0488f1d1e1e18f432181390d42397c09e8f411bdd22562bc852b020e16a200dc431003513d611a81f8816b28c42df8091016a13d45b584c10782186c7bb8f551ece31ec12c8e531cbe04fa27ac0b5146202442fd871909ea13045b78b1e801710c400544f585d63c3a1b0c24f112902d61b08a310b7e184c1de8c6d1e163c5430983bd0b7e31b47bc83bf1a7217e420084030742350c65e85690aea1c7425a8b1d11d2239c49e8ab10a7a2cc4020801f012e13d405a8f1f13aa270c17e8f6c9e3f15a460c867d0c7a3d2428f8523012a22943418018997b10042018d43077a0efc2df80911e72169408d837500b607e40d981b7197a01bc79a8f1e9edb265c4ea8a09138626bc1e98d929ebf324c6dd4b6b9e3a0f0c787863d0c863d7402b80131ebe01cc3624361946202441b085f90bf61c645b58e79049e0aac22a82970bc618f25b5ceaf0786130458fcf790e190d8651885bf01222c7c30d8b6b1d5e0f0c2608f771eaa3d9c1b082591ed93d9e54e800c9eab3ddc2bc8f550a512dae73c831d049e3a5c22a8f430c8637ec383813916d52c7e51883bf0c260ef473c8d391e2a184c1de8e791ef2100c2008d4301220e8458f8f77096a24f404b8f669ef3359c12c825b114204bc4534f77886215d42934f678122100c2008d43163e184c2df8361002600343758f5d012202542918f3906ce0a521b0c3611cbe07a47b343618c7e30cc1b086c4963f132460e8b1f1e69350e2bc8d429eeb30cc14a4f7384b601b279ac70b0e0e0a7c5358f35005d11463bb84510a55383e36c81db0da128c60488a310b02383c3838f718f161dca7b7c2d905aa081c0d74e0f8e2e383a7a8c3d10bb5383e5188e9d0e1928c60488e0f09820efc2bb85271ede3d4438b8a309ea315dc38b8f509edf15dc3c38cc70d3e1dd27b6c25b18f70ac44a74a31898228c43bb8c7b1866250430d4cad81ea32b2707c0910aee3db4383870b09921ddc762852b091a383a7b6c5770a4e3c743c58f389ed71c2c664821e9ed301540658f6780da070a7b2c09d12793d8e78e8f0f1eba)))) (q (q (ReplayFast.packedGroup 6 0x256c0b5801b012231d41ca84c7002a0ecc1db8075096214b43ce8963108603c439785ac98eb15d42bc8010989f0bb41088378983b16fc1db84f59c9e13d402d4ae5847a0df24adc6090035210e65689628f0305ac794801b82d60e54263801b0a4d1aee2588cbc88731b4c3688d8303b2256a11cc79f06fa1bc42d4401b82d60e5426380150f02006c2968def1dc907262bc8569039239e4572823913a2336c72989aa84732b9438e88ef11ce21845338acd008223dc3ae88431795065e38a86ba803715dc0b583950f02006c048819683931e7c2ba837d047a00420cbc017002a0e54263852d12c601540e480f11bde30742b483b3189e065c2fd823914362dbc21c423996de3c6c44a8cb10ed5065e35e861b0aea004411c8377032e0892627c017002a0e54263852d12c601540e480f11bde30742ba8011047a0df41bb86e3044a0a44146870c97972f2c4ee47818aee1e0261fc21303f10b86170870c8f0305ac6658780980f0c4c17644f5836213d23c0c16b072a006c3c086bd098e14b40668def01220ecc1db861b0aea016c008823303623d625e5c9eb14022aae25a8b848f0305ac1ca84c70a5a37bc3c04485890a124c37c4781819a16fc1db805b0aea00440d88237061a07e200dc4c71bde006c7ae801088b71c3c3c08c4682d702d422d816b1de1294661f8c4f17963a42432c25d18e9116e71c8cc708b605ac05a80910b7e006c432860d14a23adc22a857705bf3adc2918b1f003615a40c482f50372016c07f809511b6229400c88d915561a0c60c418984be0b7c036818894a335ac2bb88a78ad22dac29182ef0e12097c46d801911b22aac60348658b7e38e4663816b016a21940488eb514a2229c6b5c25d0382320c09f48a79d8215a4453852314b1229e2408def0c7a35ac46d88a711b219f463e4ec18d3e18f42918a5c94a3331c75a816b003638e42b4845b016a2194048857716d6148c1778b1f0e12294275ace39198e05ac05a80911d6e115412b8eb70a463ad275bc52d05c6190a58fc25d163d3ad617a81b91d8938e605a8cc702d639d40dc80911476331c05a816b061a39d2715c9a50d1a269a70fc16d052e066409f4d779e5a1d62664c6ad0f123cca663c5bf199202d40b580911aee34cc6f7825d0aea331a6bbc25d1c56149c29484551a3b033402d4cc988b605ac05a8091152e15a4699848111b622944698aab0aee347446c4aab805e2aaa654c0d305e92946528825f0e19294646d88a7003223644518a5118fb0a9460c4c0794a230625e4cbcd0d0231fa537c1b5027d116e05a816b17ed1146384825d080505ae260816b09921c2c38380b50122183c78e845102d613042df8e1908b617dc30783e31e3a182405a8091122629bc35e870b180e33546634a6f8c1216fc38587070f0a29ba53ac64914ea322a537c773195215fc66486c0922713243858707185914862b48c1888a33644616440380da01bc0358f2483772c44497416b82d6100c0dd43738f3e32e20ddc4c109fd05ae26484c1096621941d08c7d10ca05ac77584c10bf20f0c22d843b1e3a17d42df84c90e161c1c05a8091074214046c881bb180e387c23485750b4a168c228837305da0694489871d11d223bc56c8af9116e23444308f5711ee000429089eb161e26ea290ced10a4235dc3408b0f13e514866458c1f0c9203bc369862f0c6207642da8bc888a31144385852b092a0b8c75a44518e16178c249813f05c614aa0ddc70b0e0e11440dd8c831c7238920ddc70b0e0e06ec17a813f0a42178c3bb416b8b7e13243858707012229bc61680b509823c7460383c308b61c2c0b5879f197215d4760416b89823c7405a8c070786116c1f1861b02d615d42d1878b1d6d3be645b862e82d71c2c0b54eeb80f202d2537c4c114dd3b16187805a9c570c347154a6f899212cc43283a114de31f646d88df1eca229a537c3bd0e1602d40488c7d0aea15e42908a6f001d31f6200870b016a02442d285a306da046c7624c39836a016a58fc1c105e9219605a809104a2219458f846109c6154c1898c7d0c552c7e58f8865187202d427085bf078218aa762ce2b00b530e604880b510ca130427380a70152130426682510b7e0f046c6831300b60a841768b0d037206d406988db11a62a5c2b4857711b230e460c80190d1a17d44524865816a0944048886508c20c4c2df8b0d050e3aac761c0d50159201650789e3100a1c720b5c00f02d63892228c0d30b021142760c00f1c4a332410986f89d47148417a4d09909a2e3a603c0d316c315e4295486581222c2c43241bb85c606ec2288ec11a112d0e6038c8a90cb16fc05a8091168612045b085f910c9387e2df8ef91c3d3896775800e9c3f1c1c48a8f6b1e4934262c0800e96c316fc05a8091168612045b0860b10cb0f0c02b8864998f003c0dd8173027d2196128830b10c930fe34f8c4e96c302d40488b4309022d845ae861a986336440378b6b8c7a3d743624b618b7e0ef4189862b161a03340564b4384a2115418985bf05da2c3431580d50d7e06e40da8efa963f024458544df9e1227ca05acb61168602d4308860909be13043898b1e96c3024458580b4968702d430785f70c1216fc26f80911c322d845b58b4296fb20b470f4b4388b6015c3078f1d16c22df46e18b7d0c1217dc35e860f0e0e13241f18cd51862) (q (ReplayFast.packedGroup 6 0x19f4291859b021e095c17a459b8ad2003c0068dcf18fa228a13bc0690a3600ac306801b04ee137c2cd855784a217240ac81510aad166e015851b09be172406988e5147e166c0ad8347163d166e0f9814f05e6097c46d44df801a36c213bc0690c16183400d84df0b9205640a8825104ee155e2ab858d898e1324035455781a61c3473a852f08560d1c6be42778a3605ec128802b0d922c5c008800d111e228c46283d10e3a23a447788e715b2218456688bf0b0a1c1c260855711be1a6472687db10ee01dc13b45898232044226fc0690a3600ac306801b0e3a137c2e445858a2a39d22abcb9915a1137e472863f0c8619f4568832d0aae137c069870b05e9137e47284df0aaf2394007815b03e628ea28dc6a3150514562a48f228a0b33740ad402b886200aa26fc0d302d63782258cde705e901a6258860b13ca18344d78a1b142228244a5899700d215a43d383d10e3a239c0208d6f1c4e1a3c67344b180d215a4305860d0036137c25844f5866a2b9226fc56909be08e42b4871d11ce2b343ac867d0982151c2ba857909ca2c5c11e858c89bf15a415e85750af208e44f48ebd162e12d447381fb164a2b343ae8983101912c650289e1141a1a346068b0484731c7447788e714ce2b340208759169e1a344c3893b13ba269c71383d104722e12238c3031c6911760ac85c884731bfc43a406980d21304266860b0c1a1b2400d8547152a298429384eb0822379c13d8239132e282450889af13ca16bc1e882a900661c8c477886114ce0fcc1f885d50d2211c42228a35093d09ee2e4815902a21afc21388da8473182c30680970d921c744788b2d04f626944ed82a9006602e4089830b066608e213dc8e7159a23bc533886104f6261c4ee89a7131222fc1e8803307e6111403b887110e6213c1d687a307161a642ea427b91ce2b344778a6711d222dc12885af0d1a25a4192863502ba0cb40d2829504f60bb2228c30b04a20ccc1558da3145e3b0c141440184320a521cec68d184d07be29784570626072658682f304360712034c1ef0c16183400d8373095a129c0e4839d019a01a402d41c99c9e1c1c0e48d1d0a510fee3e5832483f31c342e484c702a2236a0f7c5490a9a016c306801b1c9e0724034c3331c9e095c03441c98e121724199815912f101a617681e705da06d4034416b83e60bc2048ca05171e283200dc0090bee0244004816b00361c547b840b5898e0044069852e8037006c2a5816b003602440e484c10aa60ee405a81ef0a3a16140dc84de83df006c0e48009077202d426085530bea16fc0b585310a5e2f7406a84510e1a179453788dd153e236a0e4c0090bea17ec2fc801b08c214c41d083c3098e332c5b78a8a80d30a7c0e4817a8013006c230816b001202d42638395076601a43048015012214bc07b80d700b601cc083879d08ba1cbc1bd81ef06fd01a6034877f001202d400a801b00d2155c1ca84c702d614bc06b807100e615541d980170b7e11845af8ae70c362dac11f8ba88397141402d4069801202d41ca84c7002a05ac00d8461012214bc07b80d700b601cc038810700d20fec0e58a3f03d207943c5837c83971b046054069801202d41ca84c702d614bc00a801b01ee035c038807308c2016c2c483b3002e16fc29883a107f6186c5b581cb1736145411f806903f10fee00480b5072a131c0b5852f002a006c07b80d7020e1624230805b002e16fc04883fb1772288451f86e703d20df21fdc52f01ee035c083807108c2016c29883a103961e7c120837f03f20a8473c8aaf0e4623a456c8af918263d5a004c7bf00110b963c5818c801316fc2c4801b08c200247948e18801316240b5801b08c214c404883a10012016c06681031a4a0bbc385825d04be14bc77d8433086206fc03582e4801300240b5801b0122166c1fd84010766062435e84b1092a146c28e85848963024400d80090b360ecc0c480550b1216fc0b584610a620e845df84f505ca034c258806a85cb36c400782e48b37162400d8461001205ac0488f1d0786186c5ee84c70d7a1614069839300aa11847278c1d047e004424a859b0c5716741be400982d6024430480090b1205ac00d84610c163c741e18015098e14bc07b87810b7e02b431547818b12182c78e801b08c205ac1e184c70a5e03dc02d8bdd01a602443c049639daa3aea3c0c46100b6182c1e183931e3a183429883a10f3e09047278c1d06fa0de4008859d054212543c0867d15221c9c47788e710c2299c566898911ee1d6c3e587ab13d1256e315825103ce301a421ce4f05d916262a3801a80131c5c004418997ba06e428e84310962187c0c482f08b0b14bc258861f04be3bea26fc5530c8614744ad423783d2190a11ace4f05e105ae0b5801b0b0a2f82119caf31aed05ae00d854b02d5072610c8c3e82d70e8400d85310aee258c0e484610a9a016c2c5858902d631d4421856901220ecc5138bc1046617ec77682351cf20df2119c4df0c363cb460c823305420dfa0e4c16b18ea006c2c4858708c2153402d82370df21aa442185770b16258c04883a1076618340e48bc1803611842a6805b0a3202444ad4963877205aa4adc2570c3d210e0b5801b0a2e3d7463a47819782286a28acecd143112c612e81b505e905ae00d8091016a095c23085191afa1454386401b82d6131c1ca85270f02) (ReplayFast.packedGroup 6 0x264c5038a19141e26b44e082a503f21c7a0d6ce9d035a25bc4dd89b913362ecc0fcc8ef11ce299c56683fa835b2e2428088e911de239c3db8af9166220d45338acd12fa30440d681f912d60fec4d341f985fa047415283250eb62c4c6498987031d06b64d28a01023a3aa2005c00b035a0666332819910a9073e5bc8740835b002c2de81ad055620ca0e3cf2d0eb506b60e386bd001616ec32381cf0c26095c19981eb0cf6015c21d845908ca117c240877f035a250c4c78a051426286c50c8a0d135627bc0fc85691ca22f24734890d121608ac0b088ad15f2024460f83d3175507e6240833304ae14ac29380d30e0e131c14f8f3511b6320c24a83fd06d906b600581cf038e095c19981eb0cf6119422c845f0d7a0af40fc8569046606b20fcc4810666095c295852701a61c1c2638f35092a3bbc1fe829f06da320a0f5c30d03d60bb20e7c1c70016186c19981cf036619ec22c846508be146412b81f90a4e1c1c2638e1f122507e612b86bd0a56149c0698707098e0ba41f18cd51d31073e0f581f7039d06b650e81ad1385073e12b82ed03660cb479685e4838f002c3378a37033303340c8ce4f0313095c5a9416b95922c120a7c57f1b8d01e61e889e280d31aac37c400b8036002c03485c9032201e40a7840502d615546f1831b00b610ac2408c3082d707cc2ef81891bc5053e30686e311ca18fa03cc1c70e9101a603c806903f2184c0d940798016006c2e4807902aa082203cc1990016006c2e4819100d2186c47280790aaa07cc0a781cf02d6236a16dc3471dcd0666005801b0b9201a479681f902aa064c0cc85550ea20a5416e82db05be15a45fd42df9a5e14a20fcc00b003617240fc814f0413155403c41f98b9206440ad81f30a961d420b5c8e502b607cc0e784c7085a05ac19b83350021073e12f8c80832306440ac855482d7056c0f988e51475002e00d806902d6073c18981f9080a2364264820900160b7c771810f1d21101626381ee86270c4c00582df1dc6043c26f41cf84ba36440e081cf085610c431f814f00b61b140668ee3163d0c4e18984c70992236a189c1ef0412236a0fcc16b00d2006c0fc82510b9205640a8840503de16142b4800b16d610ac28b85230626361c6528b0d10f60cb46da4405898e13247378c3100321c7421585250d06239c1898acd17c62c320fcc16b00d207e40058b6b08660b7c1968ee3021e003c79342df80162dac21985230a3e145c2158b1f05be229a0fcc71d02d601a400d88e7159a17240fc84c7099230c42188525080a070458f863f1dc61b12202c4c7099230c4218870b0e0e01b445280190d8a1a0c31f875b11ca0cb468841f9803601a40b585c903de082461881f9085610c40e0814f0c7e39d402d86c51dc63492104c25f01aa09dc530852f0bbe10ac6b6805a83f3006c0f7806f00da1b1431f81b90b0907be219839f0c7a12445b541cf9b22070409f84310c7e0884362416b80d205ac50e82bd143606b44e1801b0b92055c4d7871d1422282450b867f0b5e3bfc4a5899711d223bc57c88b711a2299c60f8c8b12ce18bc70985d701de11046e641ad9422282450b867f0b5e3bfc4a5899716ea2be445b8c1f19162c044b3862f01de11043e6881b104a06b41048a67115a23bc467871f0da60a940fe822c82d705ac0348f2d057a006c28085c902ae07bc2b48d77121a242c48788ad0f6e22dc468871d140a26ac5098a19141a024471886490b5e2f24316862f0da2073c235843d071a1eca0f7c16b003617240a8815904a201a42028a131432283432481ef0e0e13240fc41ef94321e0446d85570f02236c128853103de147439f839f11fe0f144568090880b3cb420284508f7f154c275478184a203540f78a6088a3054412884510e0e131c2648c2c88a3055c30d815104a209dc216815908a214a429380cd01a6016c213806d038a0bb413c8ad288a3154c2284405865a36f20b5c16b0c2601a47968519080a0cb42f2c75b121a1edc78345198ad235dc48688ad0f6e1c7450289e114263304506440584ae05ac00d8519080a17240a5851514c2236c26385578a52149c066842700b514660b5861300d210142ab814b0a320bd417680d5019a0bdc02d8c7b098e17947744519838a087c38682770a3214a429784571af914660e2821f0a31179621385270a620d4a28cc0cd00b6071403684270a2a149a202c16b003605542e4427781aa298430f851482d701a430d801b02d6172447283330bca056c12e82f505da14642918e4f0952119a0b5c333003609dc06985c911ca05ac12e82f484ef155c03485e502b6097447282ed05ea03d402d815b0266239430d86bd080a003c112836b06d209da3bfc4c10aa6343213bc51504ed101600d84048bcb23940f9859b866628ea216c42d00dd155e00d85c88a372be4645436d8b460db42d244058942108c28a846684ef16a420285a680d3006c30680690056146c13b8e910af200ac28d8e910aae00ac28d8e9101a60d1c58f85e484ef01a428d802b0c1a006c13b859b09be034c0878b1f02f61e04586877f0b911e0608785e58b9205ae472816b02b5166e13b80690a36183400d859b04a217240ac815102f617940878ca50eff09e414a45e58ad2146c0158011001a3b7c196871d11ce2b3452880cd062a2c322cdc51b005623f451f863f0c86))) (q (ReplayFast.packedGroup 6 0x93c15581ef04aa0a52147c8e7159a23bc5338f2d038e0cbc16989471326281c4d6828f141d0b4e4738acd1aee0cbc79688ef11a20f9c1698e630626192416f8a00862723a457c88ef11a2398c4738acd0e7e1b443da8447146a2cca16fc8e915f238fc19788e7159a194c324893b117e1e8c6758e491afe14fc4f542d39e5a23bc533898b127e26a45018a0b051f38c4684421f8016011410f86130625087e00589d302f201144ce8bb31396273c34180090a0223a447788e715f222dc5338acd0eb215a410f828f057f16f43328c6c851f10142e4815902a237ec28a88a108561324169805a843f272c3418973187627340b185af0c922e3c60f862d0756064c1c6844110ce10720f7c5bd0cca36220c9c7b508f2233c4568b8e82f3002c022819302f2184c78581ef1c9234e4097892312de3c2c44a8f1b11d2239c10f84b515f20cbc5928e3f0f4622a46bf41ef8c2600240f742558dd60b7c0b9831883df22544e58683133a26c4152871f11ce2b343ad88ef11a223a457c8973124e22fc7248d3903de191c3a0873f0da614f4114883c83df1724472863f0c8610c436281fb101905e638e800b008a064c30d831302fa087c1968179051e07ba0bcc8e7159a264c50389e3142a1a0c45f8178843f239c566875b043e09246bc41ef8012002c02281930c360c4c4738acd11d207bc3ac8d79054e0eb20f7c32d11d22be40be85690eae07bc15f891918220eb43238531054217242938529029605542158255129d0afe4b789b9057e26ca1d6cb3115f22464546864714c50c4e0be89c50e3a273c4e5868312e623bc4738a67159a1d6c3ac83d115da15c42ed85b3041636920f7c27503de14c45d242bf8ae205e212ac0cb00b5087e4738acd0eb635e469a88e915f21edc17e89190c8e09ea0c9c00b008a087c30982330e3a184c79688e911de2b4457c8a67065a3a4c73b89190c8e00242e48193128108ce4e289cb139e31bc4e6421f9e5a186c44a8f0b0ed6087c09789b91c9234e47858f1b096a23a478982c915f20afc645421f8ed622543248f2d124e25cc4e5899d136216bc152871f0b9e23a44778f1315f2299c6458c1f0d22111c41e404580160024022865b043e08cc2e4815902a237ec215843300b639fc18988d8846728744ea860d0cb600244e1824905fa172450d89af13860a940a08802843f011432d800b001208cc2e4815902a237ec215843300b6087c46d84c904aa0ba210fc0090466011432d85c902b2002c0a88dfb0856016c219860d049e087c18988a2843f0aa412781590cb605446fd842b00b610cc38f83ad15a219f431f8b3b1ed2087c782806c875b093c32d8dfb0856016c219802b065a0c4c18dc06b00da0aac569431389920ba60658f0485af130405487be85a7032c29442338016011432d860d001208cc1698a18835b1f6c43b81ac85a726fc4e8824905fa26ac08e827b054620ac5318a8c84f720dc48682d30eb6069461742338016011432d860b0c1a002428082330e3a23a44738af9166220d4566827b1306281c4d289b905fa304408e82a515a22c4c649818e84f71c744738acd11d220d457c850104f625ac4d6899f13360bf46088249117e05e433e863f034a0b7416c8dd501ca35ca0bcc3d111de299c5688aed0bb60cbc0bc427b8e3a09ec16b42df82721baa16ec2fd04920b4a16bc8ef11ce2b445338acd023a25bc49189b307a22bb445f89748467249c4b989c5139626744d8823304f719f44844233854a1c7c4738acd117e23bc53383d112ea2bb2117c1631b8106b61f883f3088a127a022c1ad0016182c30686c9008a265c4a58a091436275450e8a11135e27943d381630e3a23a44778af9106a2c245338b050d1e08cc11787430e82113c328862305ae08e6072881c845f093c17b82ff05560a040a08997045d08ce196815d05560a52022c60b008a281c4028a18808b06b4005860b001201144a1898f140a28344f089d10d1a16bc7818b051156299c57c88b7121e1d6445f8569041227444c789430e861d042988647089e1944675853f13de130454a84eb0a4e029c13d420985fe0c041608d4719d5011638e860b0c1a23bc5338045134a01de4d38ebf133d0116305897d11ce010456688ef10c223a441a8af9049e1834364804513b6280415582330d261a5410487430e82113c328862300ee0b5c0728bb680ef1a4c49b89830eae37546758b3d1c4e213c29f8871075a01dc69d420985ee0bfc1808281050605640a88e6f04121d742b48bb70a2a10ec35f852884130cb43cf8208846724dc4c186c90eb61d64196832f0ae21e7c3ed885710ee08243a18741089e19445db80770a7e3262104c2f705fe0c04140837b176e056408d843b00b501164be88e7159a23bc533886111d220d457c85010412261c49d89dd07a222fc11c82dd0e861d0422782330d321d5c3ed88771132230c03b865907d601146eb85410e020e9443a4233855608ca16ec9dd130e23bc584824f05ee0bfc1558281028208cc34c822f80c620941178ccc8467239c56688ef14ce1d6c4b1832d18bd08263468b8f12d21d6423c8b0507a624ac4bb8ce6801316ec00441ad801618343058501035a265c4a58a091436275450e8a11135e270c12482fd054a36dc38f88e915f22cc41648c111232349c2688c9303f3113c6dd41ad835a) (q (ReplayFast.packedGroup 6 0x1e74134482d8e262bc23b5c53116c91d1e0f9805a8c1f093c26484c71a8a253c5c140ad811603cc05642558e0a20c465d4027863e0404367400980123b1c4524009914a009c0048a20804f28d40138989137223d40138a0913962294029c611025d009e4528975114a002451088a50c22009c47a8f0b11ea009c45287470c1e18443ce876b05661c4c0048d39096a014c46a899d138a0f4404e882d054625945fe826f05ee27340a082551a7a215408d896786f60e0419d824491ab0bf40978cbb13ca20b44d74053849227544e2868307a2014a3b5c9cf13da26a44b389de8e8f229415987130c22183c00489c3137a35e44cd89b513660f4425a803300a62ff43b582550c8e199c42a851502361d1c24b86d1080b23541f942558b92101412a88e50c8618fc21886c5067637a47b98296947736045764053848e014c6124a3592ea2292513c33b05310e4644a8a16843f28543418a1c82ff3cb433f8a10804f262445280090c22093c157821f0aa605fc16b805b004e05442e484590721009e12782af0e26009a510c4c10a8e13e4272498d801e3bca27dc4fb0ba92626452861112f925e6127897892fb093c157871312f3263401348a384a62632142c05700b210ac2a488a3050925d63c2818c92e304cc6a2496784922df24b2c82d14a5253e099802e8473093c11c492b849e009a1c8c3910a9e14ac06b810b1615244e58589c09223374c4e1490993ba1a344f248fd93d61a344f948f58c1222920f6c1ed03e60df2476c3d117f9236e1248bfc8f870d043e148d9891a10da461c9cb139e3b744e248a982ae3a5a360c07300e21b02453c78b1aa92296172800a9133215431b854d1131228e28a8de10a4d2266063852a90f7055469e483d8b5e259241bc973060d201621888ec900727c45c589c08f971ab41a087748f870d4426f4045808a2dc23dfcdcf05fa37d23d9cee30c7e2cec2e4414f8e2e0d441a7814f09bd1b2e19c86ca892b260c24a89768f4f1c5c70847938e2e095c70847818e2e296a3bfc9cb138a3b245c24765823616a23a8c3410d951bae38b8c408dc71c2404a42d780aa0b5a367c70905051b2e38b87708d7b131c47a469395d222e2347cf4315b9188e3e188568bcb338468145df8c7604fa2abc4c7099239b22aac2a7137903e607c80fb050514be15883330529148e0908d408a3709741794109821e042210dc21b05dd1466124881e8a2f393c19a837c8967004c05644ab93b631dc4ee4495810201ec1e883f2871b393c1c644818a7e390223cc0c11edd114633e8aec80871e7c021443d84be0252216c25d18a909de12f827688271a5c1ea85d4836f01c4209414d836e0532209c17b05290fee727833307f50ff632f842b09560eec2a7846687f7095c1c643e3801a36ca1c6c2ef05da03341c643ab9ac21d6c100820b03090e360dc805a8633113439f4313860a2a9a174c53f120a1d0a16fc3110e9d0b4e3c9874e857f2ad4577428f92161b2c28d4239956a0a6210fc0591d01075e4e5868d139905fe0538adc81230c840ac85551bc5002e0058797169901162608e2c801700240228091143605fc309800b049e0ab415f8ed8801702440bf8613143a002c4ea8045142e286c504894b132e00244e181d704921c7447488e715f220d471f89191822191c329853112e210146b3821f0cfa1a1c342863f034a08e47a6421f93ca28241e88ab11ade05742b4829505360cb43838d63100d05fe048800b008a286c504861b051e05fc155824f001207bc20285c902b205446fd821f11b105fe4d78a1d13aa285c50d894b132e270c12482a505fa36dc724871f1a7223a404f8af916621d04608865309a205fc6c9428f935e28744ea8a171412284477f81d70cfe093c155828f15f2322c60f82f70a620b4c141428f8cfe22ac1478ed485a716bc45b862d0c5e10441628f4309660b22147c8cd11d20dd40c0872483af2de465741798a7e14f45ca4091801202441478179049e06be15682be82f305e4147861313c228140228a130d06002c15883d103ae243448588ad15f220d457685db0b6605740d7832d0529075e0bc828f140a00240228a19001627445098683012226fc0be898f12861d6c73088bf1baa018c41282d305fa09243a086cf11fe08b441581d712210b4e32386550ca61724522814b02aa037c7398dfa851f002c0bc89d1008a04bc4df82ab02f2011400589d1025e26fc1278091001207bc20285c902b205446fd88db043f10ac26482e900b502460bc8a05008a284c50c800b141a024430989e1043e055c12782ad05020bdc5a18cc0843f27845068a0514262bf474d4091808a05e450c800b13a204bc4df824f1356284c5068649140a16bc34182ab0122242c57c88b7183e322c316853105ee1b2c208828309663d0a048ca13141a28142d78683131e250c3ad8e61117e08244558e31109a0242104caf9116e082464541af93a22864509898f12863a6c4df87691c7e187448c880705ba113c32380e5034a18fc32187cd0862206c36281fb035d05e60bc824f008a002410f82ad057e0a3c38e42bf82ae104c2e4428f91de299c4748af902ae0d8417b861300122d6473b421f843e05e400580450c361c74147824f00120b4c33e82bf080a172431f863d02b2054459d842b00b601b4051876485a7239c566875b065a) (ReplayFast.packedGroup 6 0x17b253bcb990eb502c601580b114ee2d0c2fb879d00561c4455e8731026613f45284b4396fa29de0588eef1de1100e5c589f2816300ac38880b10bfa1e6420180170e6213f41f08bc2880700ac38880b10bfa2dd460d42db8372198431f40b1805602c416d80170f3a17dc20148fd84ba005c0098071066e1b0c5a244038e222d6439884fd07c10b6e05880b580561c442018b42816300ac05882db016910f612e8a7684ef0fdc2d240b591fa2d4a058c02b0bee00ac3888b750b0a2da402a8277016a01ac058843c84ef2dc4333827696fb097453b802a8807131c264840296eb131c264802e96e32ccc5438a710bd900be01780310be12da61288a7684ef09dc47e89310022003c0188b4c96b317c42f582210d852d4e21686b3001d2d3674a8914969717b40ba8139195238525a2c7111af6245409c8ca896872fdc0154b338be230cc2f54ad3891a12242f54abd8bda12442f8438d957a0e32484c90913b52af602c85491ce92a9601b840e953b16bc3174a9184be2a92015c71b0f7200aa526cc85146d104e38483e5837e292a15dc0171a2d00ae01583e50aea15e420982ba944f06e442a8642929b08fc0aa8039034507d62e381f50b8523f605a80d304ee2c7c03540b580e201cc05a48c582b20a1a43ec3390ee521b6110864490d723f44f448399276261c40e423b847605bc0d0421b84360bca3f5cbf3171d1ee638982b316311ece25a87b88ed319bc630473980ae015433d473780aa056453e46238b92006c2e2461f94d6312230cc61f0389185615a87368c2300d431183a8869b0d343b945e584ae253205ac433016912ae3ae8759065a19f4216441385721e743898e4b049e2ad414b85910fd62b4a15dc3e50aee15a44dc89b51386195c6bc8759121a1eec5558cf51365078e27e8b4a8013002401589ef140a27442bc85750aee137c50d800b03c616bc50682bb04ab1e7c11e865b0d461bd20f1c577001609245028d4f117223fc23e8577143615e42ba84df096a15a450c81e30bca284a0f1c2fd096a33844428aab13c2242c455898f12861e7c11e84af18ca1bf433e86a30c8e1d8450687450c5e14f429f81a7082633aa015c0090ad209842bb825503c6272c4e389d50b5e273401589cf0d061d6448687bb155633d44e2402b8c1200aa0f1c5770aea15e42b481e3162e282432b82bb953a04ba0f1c1e30cae1e74382812e83c7098476387690b5e1e743808a1d1d22284417e81e313ca2aac4428b310576215408d8aaf19750aee3ce81e30e0209847ae8f1d0b86184465d425584aa0aec7638a0685771e744f484b51396092440f882705fa0274529826d0e2626941508b4484ab00242ba85790ad209544e38df519ea27141e88e7d048e0aea12acec704a90aee38982b3144d095612480090aee15a4130876904aa12d4435886d155633d44f1425584c215d42bb85690ed212ac15d82550c32185215dc79d0ad2095415d873909fa185612484b517d60f4475c85e513c9095617e824904c204bc09e8254895709843b482490c12185425a888b17d6242c1e889e5005612aa30ac4fd095e185401b8dae8ed31e7432b8d390e0b184413445578cae273a142c2b3052909ee19f8ad2829f0034008800f118902de25e83d317d500261f28009140a053c05b85010b5e2a4450c8a0d13de0b941308f15056227442ab887d050a14c413a8f770a522a7436284df1aa2031c42a40b78b5e28343d98a1b0cb61e7c4e885011522286417e824913de263c4a18261016e209c4158acd11fe09ec45f876906260cb408e8dd50a7a26ac52282b1048607341bc8b5706fe03ec02d40b78b5e28343d98a1b0cb627442808a9114320bf412489ef03aa21e46218abd11fe02da0a7c47d07ca274412489ef096a281450c82fd103e1c1442588f91072053c52682e514361d0432380b6949b098474d414f87ca27bc4e88249096a207c413887905fa00240a7865b03ab02745878a4d04e102de48689d105fa09244c7894304c214043a08769062622fc13d853d19d637540ea80b71a81053e1f289ef13a2092425a884b121a207c47c8a05131e250c506814f14360bf43a08313064a22fc328864f19d5053e3cf83e5029d2c3645d87f68f67196c3c3869f0eea1bcc31e87b3095e3c720a7c717029e1dca2f2c6830bc90a3e324828e95fb38fc6bf417f8d9205fa54fc71917890c5618a8a9e88fb1e5c7238b6915cd063e23e818e887b035421e4ae58e2e0a7a568c571178d0b461ea82d0906f249c41b4ac9866a313a0e4c251039105a61308168913315e444c431b80de0c6a4adc05912b52afe12e8e248d2316bc34848a78f3e35d233ac57d114d05fe2e6817e85cf19d41734ab184923d2a557c2b11d4d021e38b8086954f0a946104a9f849e368a548c7971c411f2e3c487ca9517123c1f048198e322062537c0751bc910fe21f8abe94c7138c6cb4a61872a30f2024c1f70091296e33185c48d0b1a1451448f591ea1712528c4c714f528d61368519104d0d860ab8360931305446c5497582ae38342e383b31cfd259623085c287ff1c3c3c2873287cb0024452402b8cb6259401585c309fa12bc1f28e890f36185412183ff0df925964b2865b0b86171478e8dfc92cb196c2e185c51e3a05540a58dfa91af1ef446b494f82a229ea47acf1d11ab3d7459d8642914b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44007800d03f2035c199831b055231240a7804d07a200cc44e83f100163462070c70104961ea467387c50d32175a06bc011001a003c0fc8709099a00bc26f861f1d221c744738acd1142035c6e7824901c1035e008800f001a0aac18d8cd3065a035c3ae80510ad22a5444e40e18022003400788a1005e137c01683e30c3e3a4438e88e9106a2cc457c888f108e373c3df82a501c107e6008800d001e0fec266802f09be00b41f1861f1d221c74474883516622be4447884714d60afc6e782a518c21c041fe88a10f7e038608e8e65100e344c6088aa31b6e03840fc43fd8666241a1fdc4bd005e137c30f8e910e3a239c566887518562d3c3ae898d065a00bc26f802d07c61c744778a6711ce2b3451c88d30dfe187c7488011001e003444788470636373c25d8b33023a22740a788a107fa0fea43ac02f09be00b41f1861f1d221c744738acd11de299c008800f001a223c42386ff117e13bc43a4b3387a221d251cc61f1d2231dc2778b8e928b29ac4a249618cc637fa30fc00f0022003430b861f0aee339425d857719ca28e429d85390022003400788a1005e137c38e88e9166200b41f1888f108e29ac4a28b511b9e25846898a8d11161f240a18bec94730044006800f114200bc26f871d11d22be46088c5e928b0a8462748939126113c5ca854103be2e5a397c05119c91cae0178dbd09bd00b6535802d128a3a42016c011001e0034016861788fa237211fc2430c2e3192016c02f09be1c744738acd005a1cac397823f117e2c5a395c613005e137c38e88ef11a2003c008800d11a61cac113824300321a041ba423f805a184c01784df0e3a239c566872f162e08fc672856d0eb230ac33e8c69131908fe58b8613005e137c38e88ef11a223a457c83e70eaa0044007800d111e211c72488df0e56089c121823f00321b143418ad70db2329c369849d00b6195443980df14891cbe0078011001a00c440c402d801e004400680311032053c01784df162e00b467281a194720132016cb17005e137c3aa8011001e00340168a6b00161c744738acd0e5e263412181a08e5f1a0c3ad832d18f51cae008800f001a00b453581a185620682017c02f1c9509ee25d8c66805f003c008800d006200bc395827b1d222ccc637427b805e1cbc13d402f94d63154008800f001a3a446378711005d31be0078011001a13e446f84b509fa053c32b8019162e00ac6728c678ada1e82630cce1111622841238333053d317e5a88dce98ab0acc627c33f052925662548958989301bc035806d0e322c5c62480190d061c9c4738acd0eb215b4724889c9893182c27b8e08987f199c6ec4c3d897a16d44454c3b849e3832618c703054e09b230ac7090e0e02a46ac43958e26185211bc049020617242308395046e016a617c97f0aee265a510c01b144130b627c87e295a705dc701458d8b1a2b4c6944c258ada382a09ec13d0aee2d6a610c56d0ec12d6e25a8c668427084c5ad42cf8bfa1c4416747e78fce02e20a9c15300b52b2e27c8aca983b056402d4c13828209ca399c53508050f2e1e583cf1455181638886050e6530361fc83e090db2dec4364c0b93e604f426c4a71966a206419e8a7089430f6c1d98408875f0ebc00883d90941301e2bb800a894312842044c018bf2170a404c78f0e961d242af880897f71c442fb8abd1ca92fce29a8b6492a3272448c89b6827704ec384870b157a17b435986371bde003a22bc8550b9205640a88dfb08ae016a330c66112a21bd25f5c1f103ee0df24c6c01113192f8e55685cf089a113c3d544f18bf613c25f0c1a5153915de2bb82e4978f193c32887c8978b1c5c43e48d38022003400788d2978312743684bbf84521e8a57ec7b518a61b4256bc65315ad1d463568750900b17d42f5416f88621c1c402864502de004c0e141799c7e05e457e4bb9854e26e2518c0111461079e0f381c4975705c4750464d8c9a08ac3694ba9815a0a0a5d2ca7d02aa016a599c5f7166528c6006800f14612006400871c97370de41bf8e4f1cf207dc07d832a973320043914b839866241a5bec9ed13ae33044f44b75819637421a7c717069e05cc12c829e82df01cc2188c9a810f05bc0434b598c2639aa5a9ca0713722a8c4e547778bf207d2085c6c102161dda5a5ca15137a0bf44e745bb8b76272a5a2c39915c52a4601b840891fb056469e40b78b6202da30fc7170c3d23ce11f8cb4918b05642e247319cf223122ddc9b905fa281a00dc5bb0035180e683871c8b1b0e642f545818cce17122bfc341032d0f0e1f08b32869729ec68b815b00b20f0a170c6b30c8902c6015871101620b842c088f285c302c401587110f0a0ce447981970afe187a12fc34b032d02c601580b10bfa1e6c13440b580e201ac12f8618816302c417080d3021e02d458f858d1de109766008758816b02c4170810f005602d403880730d861c4400b825d11fa180c5a5443d83ca0712170c2e1016200ac38885f70aea2dc45998b530aea2d645a242e1805617dc058802b0e222da47928b7116860b843858ea285c300ac21e802b0e2202c45b48b711e4a2d0c5488213166600c41cc879d05c20df42c8873085c300ac3888e4f0a920b842964b69891e124c2f546198c320bd25acc6b3037e1914548843300612d162bc8c75001a00ba109c217042617b25a1c219043a) (ReplayFast.packedGroup 6 0x39542f787090b7a04fa00dc01b0b8204ec09f43d78cce14540cc885507ae13047248f77073a01ac06580a50a5a2b746f0801b0dc60f0a1cec4c108660ee41ce43d78cb615dc13b86670a2a06641eb806b098e09d42198c750ad221b435984c9078a2dbc38c8bab1e2a200469c44c98d7a006c2f743d78e3237e213bc6670a2a215413b8013002a132406585291eee211c2bc802b0e2217dc1e1879d07ad09de333851504ee01ac2638275086631d4423802b0e2217dc5a182e084ef09dc33385150332215433286bf018e30b401587110bee04ec3868525156a1ac47388abc84ef199c28a885514da1c1c260802b0bee147c29584310c6e16342b38cf9151213f4099800f0b8e045c13b451f8af215d428f8ab5805e2a8e72f82e09513005c0ba8bfa94db1c4c6f94a6b8c8e073a534c4b5164928e615489a894630854742406d80da13c2512c71117dd0dde18f8376931b043c5b8498189fa2ce24b0c1710bdd253e1a48cde8ef71ad435b800c8833106471e43238b320c8a3a8c99f170a2692027c07300e21b1a016c981009e1d440164095812a01aa027c77b11ba013a3c6c34306f900c633686090f1a00c23b4c60b0ed125163a8818c88cb07c40ce436b8dee0dac37940f788ca012407b4669854e266a191c19d064636a20c6c717031a19d433441298b66222c09485d885a7156c16948e3877a00e2404c3210f2e1d3a334c57b0019115e219806a846f19a411b43b7802e253a194c3b700b500663c7880911c60ca458340058032198c6ad8859000a040c22b4915814601aa46ec57b11b9237e3ce8af0846f198c42c87490206016c0f982371c3119a6334874914da11844b048dd8afa00321f0c3e11d062d02050c0a101710aee55e85f119fa3bdc15d46a38d421a8c00648d39bc237ba361c0131786352c24886c291431c445b1489d90962434610488f8c7e123432148758d06323207bc2ef03d603dc02d484789f21d5c2738d8f108b029403548418b8e17142318d8889ab12dc63184d51502026c679451b8382146a408c699065e1d6a3b2c79f0ec91f562d88d1e846708cc4e847bf898a130c03583bf16b11d5e7008e868e5f17142e181590e570f0402d466188b237ac33046a998c614d4512468f866e0bb233cc6b10d6600321cfc4c9098e01aa0a9c681142501b6127806f08c611940a982b700da005c7368c0882a7029c26284ea80db093c037846308b201ac261839f07be1c6455a8c5a80d701ac036406f856e334c73c815280db01bc036800c8cc318dc2f5445388a618f230fc0c70a59185e727833706f916164f9853513fd154e4f7853513f5137e35486a7001912f62d485a7095e13fa1fec3dd16cd0fee50c825d143509163c5857e83cb079412243e391ce2b34474886f17790e762a9868e871b1d64107875c863700342bd8c4c862f12dc71741f98ada0e720a7c66300631d242e184610fa900b61a8800c8033094418b874b0e9a2164583867901ee3aac0a881c8802333f41cd85f0801b003c008800d0c2e002e0058b170022035c7488715001a003c0188b4d0bf2053c48a867d03f200645358a6911a6251401683e3005e137c44788470e3a192451885cf11f623bc0778447093223447098cf706e907e606b8e91001e0044006803100162c5c38a86a51009035e3aa800b162e035c38c800b162e003c008800d00622d342fa8f24831f14f4327873e81af063c53583fd005e137c38e88e7159a035c3ac85690e560cb40c78011001e00343838709191a0e3444e418f805e00b41f18011001e0034450818f065a047418d8dce831f0044006800f005e137c38e88e7159a002c58b80310eb619f438c891481af19f40058b17001a29ac007801100622a22031c0330359002e031800d0022003c005887f11b9018e008800d001e035c450802f09be00b41f1800b11ba20446e782a50e46239c56688ef14ce187c74888d30d1a1a4460c80630649035e01784df005a0f8c0068011001e002c46e88111b9e0a9439188e7159a23bc53388e90c3e3a4443f88d30b5e2e3c670811d0c3e3a4434684ef0ec1002e30f8e91005e137c2e68011001e003438e88e7159a035c46f81f9031e0c6c196872b064a19f434188d300a2263444e879f001619840e1865b0c7d07e601784df0c3e3a4438e88e7159a07e439583250cfa1a0c469898d0eba15a4008800d06663cd416d85850e5d07e60078011001a035c46f802f09be00b41f1861f1d221c744738041159a23a4598888f108e0cb40fc87590d320c6c6e7809d154e213470541f98c3e3a443ab81f900c70af4008800f001a223c19888450ae2018a0fcc02f09be00b41f1871d11de299c71881f9001e0044006884702c62fb42eb41f9801e004400680d711be00bc26f802d07c6187c748871d11ce2b344778a67161223a457c888f108e0fec6e782a50626063c15e84bd03f21efc0b182010bae061437f81450f9214f466147bf90820cc20fcc61f1d22003c008800d111e1a5c0fc418f805e23a457c8dcf062600b41f188e7159a20d4008800f001a223c45087bf023a3994395818f0eb90fee01784df0c3e3a4438e88e7159a003c008800d111e0fec008800f001a0cb418d44bd8c3e3a44008800f001a223c1fdc72b162607e634c87c481af00bc26f802d07c6187c748871d11ce010447788610b9a)) (q (ReplayFast.packedGroup 6 0x7e62d781f8821b1c6c08e410b821a042a05ac0cf016909de1cf8a96814b094c052425b945a029a057c4c304b5029e12c80ae80d7029c03540c9819201aa061c0c300d5033e067806a81ab0354035408d811a01aa049c09300d5096e262806a8117022c03540af84b601aa00ac015015d036600a80d88027004c06c427590aa223a0f1c8dd05c906f63c581998dd606320bac79d0e0905ce4db812f139104fe38981e282570d2c1cb8d16822f2e144ec40cb81461bac1a8831a814b054409f40a38f061c3c66f87710d6e2372022ceb113d1006e1c08a3106f5003e50e821f1b79002633185770332199c42a865b0c8e145413b800f00121304724839d1eee028c08b8175001a07ec00d89bf1432286c4a1898f13a228144f089190d060f4447f88f9115a2b444ca85db15da28a409587a48037199c28a800909823ddc0ba800d04ee198c08b865b10aa0664007839d014615dc323801b00d6032c0528a950fc615a42c7859116ea0bdc02282a9155e19a2022cb5311f630ac50e401b84b221543338515001213047bb817302ea0034386801b008905d628a88d282e718ec30f8e5e822f199c0cc8009073a130413b800f180e145442a82d70152170408b806b04a626244ae828701ea0a442ef852c822f02a426080cb1e8d028e2608647142a284c4e7871d11d22be448c8741137a0bdc08d861516ea2574035400984ee003c603865b01460024509855505420aa461d89a88013028c15082770aee003c60386630cce14540cc885501be199408b8a191436250c4c789d113de28140048683137e39e461d89ab037a1d64485890f15f238fc5338ad713321f220a5ce61045231fa08bc0a304ee15dc0078c070cc6066442a80df0cce199408b89cb13d2281c5048ebd11d2239c57c8acd14d205d208bc5150a02191c08b82a10aee275450e871d11d22be448c89c3055226bc0ab8ded12ea171c5288f1d1e85045e15080df0c8e1a0c5bc814b13a627c438e88e911de239c08b8ad911a22b3444686d10da61d6c5568227065a046c2a283771005052e34180df0c8e1d040a5892712e6271c38e8ad711de239c61588d1159a10e20a5c6470e7e1a0c71f814b088e180a0a5c68301be191c0b9814b0337066c7314173925e2ddc58a414b948a1c7408bc8ef11ce234456686d11cc22b043ac40a384ee15dc00786630cb60664280885501be191c0a580a313de271c4f889f3125e25ec08b89e88147191c32d866310aa037c2bb819904ee003c051814b180e199c28a85010cca12d40b98a191436250c4c789d1140a002434189bf1cf206f43ac890d1216243c3dd8af911a22aac56b8e3f148a21cc36882d1093906f62b48275049e0aac0b741738e4623a447788e715b22be44688041162a05cc4ea8a1d185e282456b8e3f02f2291444d8873037a1ed42b941bd9c162aac1ea85d3178105ce39188e911ce2b3457c84b5164a05cc4e58a0702eb398456b8e3f176d05ce39188e7096a2c944748ad9162a23bc53388d10d062b547318be30da21b4c10587a30f8a21c45ca87ff093a08ac1e8812902c9028e13b8577001e198c32d819910aa037c32380a3029724fc4c58a15142e27b45098a03139e2c8c3a0873f05fe14f45ca872311ce2b344088a690f4504ee065806a8147003c13b80a3140a27a4591800f0cc6281c0cc89cb04ee281442a80df15ae38fc55b857714122b34730813b0d122eda09dc937130615dc50487591c461d6a051c6630aee09dc0cc850110aa037c32380a313de271c4f889f3125e25ec08bc71f0d0623a42e78af90e7e38fc75940a384ee15dc331819910aa037c32380a3124e25cc4e889d313aa1c7c34188e911de239c60c8af911a2299c566874115ae1b4c2ed81d91b060fb2051c6470cb6198c42a8577033209dc0078c070cce145408b813b14361c7c4748af90e82246417b80a3138504ee323865b0cc615dc0cc8277001e045c42a8c070cce1454341813b0eb6243448587b715f21c7c3a0891905ee26fc051c24f05562624141860f0146115c7a1413b84ee15dc00786470cb6198c0cc81170d06215406f8c070cce1454332813b029623e456687590ad209d400489bf049e0aac73c816f93122454141414b931e250c06f8ad71c7e33ac25a82d082770cbc341871f11d223bc60c85cf15f2299c0408ad71c7e176c58883ec822f28744c98a19043e1c7c2e788e911de239c60c8ad911a2299c56687b50bb639843d18aad07a234c2022c1bd04ee15dc0078c070cc6196c333851503322154323870702e604fc2e081511e163c54022867d0c6e088c10b85270a5a0e442b480f501e2073c2dd837d0e3a30ac2c7803711ce102c6b740458aee0cec1128295044e0a8439288fb16a623a44778b4b11a21b4c34189d5075a270a00dc14b1eb5003e1eb8045086218dc00d800f02ea005c38c8e548037011431b843100360f5c00b82770cce145442a86650cb6045c2bc8de10e0e3954099813b14f6171c2f583f707f2169209dc5f90d75011600d83d704ee199c28a819910aa011409d864516f60b8403985750a5605bc07885f31c86120c65e42e1802e003c6a18e5482770f5c3588899001d01160de82e080370f5c333851510aa13047bb801b0c3e2a8c007401b8cce14542608f7710aa39241eb80171bc218ec31b800f02ea006c16b80451516) (q (ReplayFast.packedGroup 6 0x24643a1853b129d2576714888a929f2f1c227888f106a0bf412488a111a6222a450c5b70ca2228248ec3791d5e2e6a489c943145523b650288ed13f516962d2828a903b18346cc40bd8e5a250c447883505ba201c0d480bd103923b625d82c891bf183412182b10345228641a8d210c4a2282469c509097e048455848a19d3e0b623c1c1df1d1e16e2396c72d11a61e0c27c802a8f07234c2bb88a10e221e0c00248db96d22632399c73313e5234e39688a115f20bf400c89ff19b213e44f9472d91420e54396800491431d4c45088c39cae00aa450cb3105fa092445089e70f3a294c38289a29143098415e88990cae1d540ba8d3891332b64003488f9132263c447875312f513ee1e8868d09f52266153888f12f60eb41d083bf0e4a23bc43088f687e321841f8488f99ae2cc429a897f1e42263c04e82fd049209b4266802b0e220a8c3c1896a827f0efc27b84ed0a6204fc2e4438987123572226c44d08961d12446c0331a76341422484470e89221e29d8c0e910724c4006486d800a26bc1528a1a908f0aa44d74277873e09dc699852c905b17d460347d981a6297a3c9c3210f1f093c7654785958e1b6a0fac5c303ea19ea075c5f9180d039e07380eb01710fb632783ec8ef307cc07f805a8bfb029c6e145658e22237a2b1c91d064f221c523426993ee14d44f5412b812e0c9a002c75313e6001450b8799135e04ac01589ff04d2270c304882c84d3285c0188563143904ae67a8005142e1e6438885fd059e289415d8177051a04ac386413f8c8e1d12002c79d0ea627cc4d786c9027e001450e871304d20acc2fb802b13fe158c4bc89c28ac70acc38982a31b921592002c78f0ac60012362c1190c2d159658c80ca886b18fc321848d08690d1e1768345868e0d14006413f827e1b1447f88ad1886284450b875313e615946608a090e261de43c1c79d16051de62fb83e713860aec68a83a1161d159667a89e4827f15ec50886c511fe22b4389813f13ca237c5828564827f0abc09f477191562bb2362c6c50ea627ca39ac3a1078a1b02362c6c50e1f11f450e46c59422285c324873b099a1cfc29a89ff005602c43888caf0bee237a360ce0b130a22122f7c48f0bdd15ee3ce857b04d11a1e4fc868113ed15ee2fb857a8d0b13e439a457f82fe28222bdc57b1e5a15fc00c8a088aff00640bf457b9e5a285c33e870f067e1e143b845658bee282210fc21f140d138e2fb85c289ab1a7431f426b860638ec13543918e2a1e2c2bf839087931e8c59e87d881a30f241c580d088b71a242b78c18864f093c79542e198a20c9c170445194aa2baa170cc5102b20b845d8434d87721722170cc5102b2159458384e30b9109d646e834d0019097e13a86c4849b14ec3e4401980321cb211bc6870d09006619f8018800b001411b40a396fa27aa00cc7830e1e028c00c825f0ee2116c66f86c1032f15ec3c9401981461d5427c813d09fa1e0c2bb80cb0032114458581970ef209344dc82a30e0a2692126c84705c226ec76d892312de26d412689b285c3211c39d824905fa13544ee89d70b5e192429a809d103e0b8226ac3d117fa1c1426a4847936e211c4ec47798ef221b41e8888d110626dc423c249108d22364f588db1369220e6e489bb1db6248c4b7824d849a22aa436c9b913ea37244f4484793ea23b44fb477993b226cc6e489d689ab27dc4f589bb134e0a8c6e4445180321b2406580a30eaa13e409e84fd032e114426a8e77141e22ac1648249122513563c1877919be23742c8821717cd11460cb83ff88fa281a0cbc783032d0066065878307fe00640cb8a028033028c50585af09fa277c4c5893f0aee27e427c89ed0eaa04f43c18451059209341248a15003226f2228c9df110a22ac5c2856908a21dd2126c53515b22be4164824d09aa0bfc328874487ff0acc1ff4801813a279a1ffc60907fd116e3c1845b1001065e0cb880191ba337a12fc783129e097c46e41ad806622ac0d647e79bce13a23f1c4910d8d08362ec820d0ba91e6e3cf89448ee71e7c121877287db194463b83ed171d1df67008d568ee712bc6df476f8a76325a375c4a70aa91b8e25d8a228d7b0ac41bf4069894e01a235dc787188e23743b7463b82321e7c37484ad0c2d16962be85a48c6f03a405c461f8c022582307c725159e3232301c4df150e17ba2efc2b104b639ea2ddc2b102e200e475240698f1201a22b3c6f5090e1b1a148c03305210a2e3cf84df0516159a2d2c3431d19159e26f800b047a1bd22abc79b1141155619d833d001915163cf8e7906f60de408d85258482016a28fc8dd0ee914561558b1889932d3c34b8c44898f17ec60344c58e3a2bec18944c389f22ce2241c4f915e9115e099815a8197395c06544398ae22c82065ccf5019506b634881ac8197155c4e589c507a21d4c4e3802b1392032c6128aab13aa15a417240cb8f3a272c36487530056272444487bb14ce243446180cb10ea2752065c713019506b61e8885d110a2a640d6440b90f2135a016c77d00590fe625b888287ef0cfc1ebc2b106f10e765ab866d15ce34dc3a78155033900b638b802c813714fc04d8b8086331c8c4748af90a7a0c643d5439191ba1dca1a8c8550e5d0d2e33f8a9c8637030c04a42e190f223e426b874513e10b5e057870c85231f9c26b42098d020822095c0af0255) (ReplayFast.packedGroup 6 0x1fc03d80810e4623bc4688b0910c235941fa8141074231742e442d583861094320408980f6020404483f2845b360c11642718da62bf45df424d817a39620ccc24f1b4105a61538c0e828704642ce86a31dc104764ea89c3017a1b32075c00901d62992086c4f70e0e2ca2072c05b1c022c9a002c79d0e0a001205ecb31033202f4086886d173e2cc417e8249033202f4086886d04da025c3968a1b135e03940a18d27018200840a0888f106a2be408e81690f9a1f2440d84bf111609343a2853513e604fc4f2872311de21841388f6f01a23a7a138c021049234845f4424d9142369a0b4c86d04da025c130844d0a721d142248169135e04fc4f281df8dca2eca08ecb3105fa09240cc80bd021a21b413680970e5a286c4d780c1142e03940a08af913fe047422681df0e8a14f422389f3027e2794372872283bf193c1388a1082d332ec4f9411d833202f439680c1142e27fc41682fd01ca050457c811d182e1d1208ec0e500422cc40cc872d017a286c08689af1a4e223c3d887ed0f9a206c17e824910da09b40a188351b760b5423c410d833202f43968a1b054e066406080bd142e03940a08b3115f20bf4124826d021a00e446f410d812e027409f89f281af13dc6a940bd81ca0084060872d111e20d45988af905fa092405e8a1302d224643a1824d054e32540ef844f0f621f243f687fb0a46051a05ec0e501821cb444782fd049202f416e810d01ae2be40a08b3114a627bc151826d012e04fc4f08033192a047421d8c170e8a14c429c844713f6366c56e83b9181a09c450684370b8a28dc1c78a0517861c6409d8b6107850e3e2d784fa84e3196c311411d828a00840a08af917d204746dd8745187a369a08ec7d51a42281469f8a0c81af1cb408682dd017a1cec13082bd13561e7c15880d6821b2cc457c82fd0e8604341538c930492223c072802115f20bf43a18919089e1e0c44581df166209b4268824d1b7504360728af91232077c17e8743089e0084060888f106a2cc4124810d054a201c1368c931b4e0474268827085bb039401080c1111e2cc457c82fd04920b7448c8743089e077c1c7810d054a324c38f8da70f6e1372126c0e515f224640ef82fd0e86113c010888f075a09321c7c0e515f224640ef82fd0e86113c010888f1662092415387d7192a36ec1d687c885bb1cb416e860d13550b7639680e5105a27ec4478b3115f20bf412482a3192a182c2fa838f13c22814226853900661d14224844305ba0f3c2b786970f9e216c1f742dd8e5a03944168b3104920bf457c89fb111e0a8c64a838f0042050c2fa8a050faa20d452088710f4a182c4f08033089a03046ea8ce712260b740fe818b101e2a3c446438f80422fa42fa87d5140902f61c783f10e5a11a407280210182223c57c82fd12321d0c22781df105a27ec29d8ceb017a369a1f8c4690e5a20b426384cd01ca2be448c81df05fa1d0c2278021111e2cc412482a7192a1c7c1f88dba898f039457c891903be0bf43a1844f0042223c5988249054e1f5c64a871f13ce0fc66758dca871f129c3cf80e502821cb457c82fd12321d0c3238531090e1bcc12084930eca0e3c2e5805b077a32e21c7c4a70f3e0e3c24385cb04820f04700876500b50e3e3388a371c021d9216ac01f0a7a13444ae87c884e314246dd40d7848615541bf891d02321dcc06b80390475012625384870df632dc02486dc823b2be448c872d106a0924445811d0c4a0b720e8c0a701290396598824905fa03920afc6a30c7d030659882fd04920304072c8cb18290306072883515f20bf439681990d92322c58087431232113c447853b00421f3440d81d10a121ff40a080c11662092413082bd111616e40be81691e2a21b46c9826d0e4a0e3c1c4809711de04fc4308df113c9039606084cd15f20bf43a18919089e2c044478b3104e2057c01080e5054a3d7a072c27102be2be417e87431602322c41a80e484e30af41308af90e5a066436489190c8e0bf43a180c1099a113c580888f166209244a189fb1e2a131c2e2814104e203b46dd40c195f2223c39686b5128606644f7817910261fa41898a1b07e20bf43a18919106a2cc412480c104e21344357888b0aa60b5235ac3f115f206643648b0105fa322c3a1883502be1ad44f9816901cb03040728ab103a2048462c88168183008457c891905fa1d0c2278b011916223c41a87b10f9a1fb440d80c08d6b057c0108af905fa322c4478835062605e43f48813018303040e846af95f20c4c060415f85fa2cc40af4553865e2dfc6a043f195f20bf439681990d921d0c48c844f1602223c598850119b214ec2a989f3125e1f240b4815f075b2be417e87430a762464227888f106a092446983ac83a30bf412482d51562081c0e843ad8f06222a005c78b1882002a0ccc2490e5a06342bb819911da1c543c5839117261ae43e14199831a1e2c396819914190b663c587150d5e2e4a0c6c78b05b20632005c78b172619d435a800a85b32cc417e824915f21e6c4a782a704da025c54681411a1e15dc447883503f60eb450589f712321d0c580844f192609a43e687c9027e206c46989dd03a2222c16c81250f061c9474f803311de0e3c1c483f0875b01d415386b70aee2be448c86470c7a29841d6494f854e15dc3cd82fd15f2322c4fc893f16622a344478af905fa)))) (q (q (ReplayFast.packedGroup 6 0x21c28f407f8cfa00244b5807b01021a0c4c181710e3217cc59a83c50c0e0fcc4bb40318c2630ea004c031131e0aa4018898f05c2050416c809700120aac5d340098106017401e805f007600fc0048bb70062263c38f88e7008201fc03d88ef1612062c04885d3192225fc16c8861092a1a344c3896f013a03ac4bd40b184ae38da048c05d007a017c01d803f00122edc018898f010602c404889930e3e23bc5338995183201fc03d8b090316058417086c9122e0b642798a41171e1fe445e86590292099c47d40b18106017401e805f007600fc0048bb70062263c4c586830a1a398a048c031131e2acc048896f064201ec018898f049e35940a0807d050e025604b8b46812301fc03d809111d223bc4738b090082062c041805d007a017c01d803f00122edc5af8d6912fe25cc25d8c910ba23382048c0311b3d020e04889930106262c0168996812300c44c78bb30062263c154809112de23bc584899700fe01ec0c5815d0e2e093c4c8409191de2c244cb8031131e01fc03d82a5049a062c0ae85e512e5020e23e8993132e00c44c782a90062263c16e81bd130d00c632b898b00ba00f402f803b007e00245db807f010200c446786d90d0600644cb4031801233d442f8494804b027459b40098106262c018896f1cae263c004870b004a19b44c9824d17ee25ca012c0831316395c4c780250651020e72b898f004a01fc04081c30e4a0b842fc88ef0282234443086db08fe23da018c24f001100be1d884e4804b0024151824f12dd00260128141001201fc03d8081005e25dc048898f0e2217dc018898b0af6020c0c3815d0be20f142028e62806302444c78031059e264c4b780b10542155a048c2a903d20092017c719005e009404889810bf217c45b3867d02661a944cb815d0d4e02544c7418383da056a04ac141012a15b44bf839f0e19025603f807b0eb2243440587b7030633a4150823912dd02460a0898b0bf21c6403f807b0be217ac0ae867d030e020e46b8e62805f00940a0803d00be00fc02e803b001220e403f808107ba00bc4c58cf5131e2ba4467871d0db223bc3408b09132e1c5403f807b1aca061c150815d0aaa0a5a017c719005e26044c7402f804a1da41ed814100fe01ec017896f02b2054402d891501221c8c47788e716122b340c1815d010502461508cd081070f6c6ef80830cfa137c4cb80c3191a02541cf897e805f00940a0807f00f60a945c488ef11ce2c24566818302ba377c041867d14ee265a012c03d00be00fc02e803b001220e4048898f004a25bc152802f13260b744c585f514fa34dc2e38091131e00944b782a515420e84323803d00be00fc02e803b001220e4048898f004a25bc152802f13260b744c5807f00f62c240c5815d06b225dc1df8e1712f61c7c474888f12e62be449c87410a620bdc29a897f0fb2033455f827686b302040ef42dd80fe020432483f4805f00944b78091131e0a9401e805f007e017401d8009107201fc03d808105ba37dc4c585f912ee1c9c47788d1161221840c5815d07e623dc1e283a10b92191c36a867d0d0200bc2f942dd85ba37dc4c542dd854a070a048c09100120b744c980310af6262c388802512de01fc03d807d010217dc4a48acb054225ec04e83ac85bb00944b7800901220a8c388807f010202c44c5857b0dae233c62185f70b8e120c1d08b0f12f502c603d807d098625ec04e80b90fbe2b644478c6312e602c44bf40918c8e38ca012c091131e0094048898f00120b741ac82cf13150d66364857b1cc50b7604b8091131e1c4403d807d119e1f8405c82a105022bbc1ac8a248123024404b82d985522cfc03d807d055202e2048c09112be264a048c2a900121c8c4748af9007a017c01f805d007620e414382f711f6322c3238d371315002638c82dd001215944c782d9132e1c7447788e711a2010404883c5049e32444bf870d073e0fbc0bb85ec87df01fc040867d0d3a1b644c540919a5617ac048898a865334dc0f4c14105c1070e03f808105c21c940a088ef0b8a234462e402f8e2a265a004c02f05ba0fe40e183ef131e00242e2832903d221542f6830f16f50fbe1f7898b12de0b741f843f987de262c017896f05ba01fc04087110b8a263c32382a507eb1e1439241c387de262c4b782dd038600244c783f1854a1c941fa88ef02ba23442f680918cfa398a004c3ef131600bc048899305ba01fc04083f10b8a19f4323800912fe1b5c4668af9148e120c4bd43f580fe01ec1528d8487e300bc16e85c50012198432241c385ba0ca40e185ec865300bc16e8cb283870b745a1802f0272070c0dc818907e21ac431c8c330b96033c062832887e317ac1f88855019203141ef800c87e3172c31e839308aa03546f541c3827216040e143ef9a7e00be0be88e5005e262c0a7c65b09a900be4b7817d11ca053c0a0809113260b7403f808107de263c3888d1709c6345409b86470bda2af433e86b3005e1b5c4668af90e5a1d044b982f70d1d053e0a085c107de263c0a78a3f0c8617f42608cf51e39053e31f86430d622982048c2dd14b6198c0a781410b860e843c8898f012225bc1f7c2a505c31c7c5618d6481230c840488de312fe14c417083f912f50f3e33e815d0e3217b21e1c861199d0eb636a8ac501710b762fb85f912ee17d416e85f70552263a16ec98b131e) (q (ReplayFast.packedGroup 6 0xa9c5988b0104ce21443fd823f0fe208e4090826d02462902090cb8911e22cb404e8ad909ae14fc29e84d904c6222c09283a90242051a1d3c2a7013a2fd4139824b14820c0c11c4121822a2cda08fc8b7166224cc4f3817313f6027415386ff0e0612e46188c9504de0c0c08f89f9087e0e9c09083db0c1a268a21fcad90bb104860a0893307420e9c2e58267008e191c32d87a910d227dc090862f0c6611dc21f411f9662279c04e817313f60a9c381826f028230c41818c9509721bfc57c8ad912661c7456b88ef0bb20f6c11f826714ce0e8426789a30f521cfc08f86470b9617ec4fa82370bad17664f3809d0ba72d6c26c45d18caa17843a045cd855235222e0c8e90182012c4db45b98f0e08f4370851e8b5b1c245c945a18ee613fa034c4af09ee332446e877d0b56090408c80690019167e30583bf09ee12bc044840f02aa00da044c60b077e13dc2578e0101122a92288c4150a66143a173c2ab095a129c2aa854485730b9c0ce41e18f3e18341218a4d1b3104ae4d28c77134d014e0298019000a133438982b90f3a28940158173025623e45668051065a2c6a095c4cd00a60ae43ce8a25005605cc66c82f7099a014c15c879d144a00ac0b98019000a15b40f08c430256318a080c1010b59078629a84b70032001444888ff121a078439f40538a2205cc67a8019000a22942fb860900a626cc4de827b1371014e00c88a50c12014c2cf4511899a230a26ec4dd0751110e47282f083c3078428880e30c8e143c22184110eb20e3433e862108ee18f441c459f8f72032a2c0c30105b1014e0298004850b11f4142457b82ba380a067c0cf05dd150e24e8483808e21da142c2850ea627c2142ce5700322294304821f19ea278c5038079090628742a18aab11121eec533890d0ec2176c196815d0509120e46183f18e2628842414133826605ea0fec1fd07e115be50c8a0d142628142d7867f14e9094e1298bda8acb19bc4b24557919e23fc1ba864b183e322c0ec84788aa7027c1d6452384160fba286cd791919142613a8824894b0f74252840c82971a2c0a545059dc2129c25686c50019140e34482ce82e71e740b944fd885a02ba159c8e50a0905ce00c871b0ea605cc27e89f482e727ec3898b0302e61c4c15c88a30b9a24aa0b9c9fb0e262c0c32b82b3163205cc00244fd9a0227ea27dc25112410ad67a982b489f333fc2e244f38b3e168400d406f835e0f0403744e981da18da0b0c93502c1138e1e881f8835306a40d383f089bb011c42b429b84b20a6a26acb730471134603584e688e71c640578177002111ae239846b07e5131e60e8c6c898708442ec445d8152117402d444d9cce02ba0ffc60b1b39074e0bb829a83270f042334181849e2a120b2c4630b8231b2001c003024f16bc34181930eb2243448588ad116e1754239883c80072bcc5e6869303fe0ad43ff829710d20b3c341883d153a000c47f8901115a1edc46889690e3e1b4c093818102c9000e3a0873f01de074c2208503047e000c20e41ff8b5e1a0c0ff890f1abe360c103844d06e907fe34188d114ce1b4c0ff8968897f1a0c47788e711a22b3424acd830da5054e2bd815288ff1c645d5447981de0b4a0a9c153141911563c487c6889f19443278238889b3be44664117822e27d221bc2ad047109c672783788013002413844198012244a202c0091b4d0fe60048eb287eb002451543ed80120fb20d6c00903590f2600483c8846f002411b43f1801210621f7c00910190f6e0048be8879700241e540e1801203821e1c0091125018e00480628763002444f4179801205e21d6c00914790c1e004830684130024104439d80123a7a1cac0091679012e004804a872700244634359801235c2194c00917fd0b86004884c85bb00246ea42d9801233aa169c0091b750b3e0048a28856b00243e242ad80121e8a14bc0090fb509de00487b084eb00243e640478012011a133c0090f9108fe0048a44847300245ca42118012339a0d5c009035507a61e887b283cb124c2c141c386161a3a0d1c21103c905be0048b1502dd066e5ec89f082df241470e4109870207c44b34087821216aa03dc24f02dd017e121860107390176350842c807f0adc04382b70c1a055c12181a31cf219bc47185ca807b0ee4053403b838206e406780c50852016a01ac5c7072629ea00ec009003a1f0401a4009801225fc03d898f033600ac27c81c28013017401e805f007600fc0cd8bb700f6263c004896b0032265c0f484fd12ee09ec4c587990e0907a603d898f038700241ca896a833700244b5807b131e0ad43ce8604830f23a44738af9159a1d045c3875a82c319b457382d28293156440a40958f0e1aec62386ab04e902263df8d94810f055c5d7407f85de01f6064805a80f7021c4b7807f001225ac03d807d01121c8c4788b2d0172025c04e897b0f7e0efc27b84e8811300244b5807f12ee02544c18819078a022204ac07f07a20222048c0bd02cd021e004896b00fe01ec03e8095115100c6156803080ff0a84153896f00fe021c04840eb8cee2022048c19b1315021e03f800912d61e7c4a289970e3a020e3cf824311ce2b343ad832d0a8a02063068b5680ff00244b5807f131619f411f897700f6020438e88ef10c20fcc1e2861f092901fe004896b049e19f40418997078601fa041c78b067e) (ReplayFast.packedGroup 6 0x13340d7432395f21cfc12286830d121a2c4fa83230a7a279c0578bf6864724cc21b424582e627ec02289330eb2091424a8322848b111c368422f803626dc4fb8245010623a457c8b0119160c141174323847e2b042e742698c5e18c42da844108ea135420e424593ee1924037801b13fe1e2c2d6808311d22be445b8c8b12a20bdc65582ed13ea06941a5422f93ee1924364801b136e24cc041868711d223bc57c88d1183e085426683f90da108564f381af896a0072086c45f08a502ce08f801c810701140a4406f82e627ec00d89b7054e020c03786eb13f101be19f89ff016601ba041c33f016627fc04189f900df05244fe801b12661704037408382e627ec05989fd0106006c770864704d102ce19f89ff01060cb40b989fb0f2e04340d789f91dc21bec15c865d165e27dc3b2856901661c8c4d188e70c022b3477e89f4835f043419f89ff065a05cc4fd821502e627ec55b8797035d08563cb832d15ce0d5c2af85a90ad229e2086c33f13fe0cb42aa879702e627ec25384a313f22b9c117408382e627ec00d89b706be08541aa8083021a0ce41a189c9001a129c4fc8245018227f2086c9ff01060c8c4fc8215065a0432191c215003626dc0b989fb0486129c37886ef13460034453833713fa09344e442698e4a23a457c833312a109163a684650e9508be38f88e7035f2b346af885913ed020e1c2808313f2006c4db817313f606bc19c89c9018303040b341af810627e410a832d13fe0436086817313f62b5423f89f4821b05cc4fd872511ce2b343ad89530d0d020e10a832d0486268c041856911ba27fc059c17313f6006c72e89b68107090c4d1835d06b60d7c0b989fb003626dc2d585a9064627f467488e9017a01be19989c88037006c0d740438f3e129c256800d1cf21f2c1a0823d1bb5006e03789f90f3e006c022817313f60b9c38f88e911ce2be456680b30486020c77086fb048a180414d804313ea0cb408d832517a227da059c17313f6006c022871f11e22cb44738acd11de299c4308b0911d22be456c806f13f20b9c4d1810d13ce00dc13489f516b629a417483bb13b2182c11780b3127a0e842048e05163a27da117c22f055a1fbc08a80b9012e06643b48e78877700cc1e88063045f1a64117875a876b10fc08a42698036268c0b989fb008a1c7c4738acd0556093c03789f90bea21040a0826913b215ec5754269855609a43b48544856f0cf42a2429b84860adc1bc4083856e020a122c2f71cf21d0425686471dc101be03789f50e32091428a89c8848b2d444ff801b02e627ec03789f5048a011438f88e7159a0a6c4748af91266135c4f38e8b02190a6e0228b13121a1edc0a442458e321542037c01b16a227fc0b989fb008a24cc38f868311d2239c3db8c1915f22b341278245139215c426b89e7021a00c403789d90aae27da122c01b06162d740cc810d03b702b40c440eb8e2a1e2c122867517261ae4006401b93fa1e5c190879302b2055c0ce80eb1012046c33682ab003503ae02d819d01d505260b9872513f50436155824f19a6268c08681990502025c2638141008a05cc4fd89330876052427b84d113b200cc5d988ef11e22c245968ccd01ce02e40ec811504ee1fca0a4c55902a20ed2086c9a3006e39e418e8e0105ee10ec0ed809709a20ed400b830b13920aac0a489d9077612a40868959081e0db414d85e715c5052621d84d1099a01140b989fb12662ecc01988e911e22be459680b9022605244fc8e3f181e03a416944d1899a01140b989fb09ee27645d9803311e22cb405c8c0f01d21504524811483b710ec70084cd055601140b989fb12662e9c0a084d109ee27645d9803311d223bc4788af916122cb46668741181e076c27482d289a32e9c1da897109cd01160b989fb09a2133c150817313f61c744748af9049e01142ee8740808b16144fc84cf008a279c324806f13ed1616267817313f60aa401f89a2876b02bc1da8120835f2d444ff4045899a133c150817313f6093c15489a302ae0a0401f82f713f21c744748ad915f2322c02289f7074206ba26bce61055a05e2041c67d0105134615489a286a705cc1a989fa899f05cc4fd82a7136d11de130815b04861e7c27a8617090e003222bc44708f110fe3d687f2875705cc0e789fa8723239c02088ef11a22fe43da8c530b9d065e2bb89c906721e2c43e8675032d0e263878577070b11f44fe4309941215dc4fa429d84ee101441d89390611098e39188e7164a0c6421b425b8e320a74131825b0e190bce6f3877905e50a762fc83bf053a093c12c8d16853b1c6438682638e1617e43df8707077e1ddc2e3826308ae0a742aa829e84db02bc5b742698e320cb419e833b0eb619f47214263877e02bc0a885c6824702bc27284e70776211402d4121815e1342022c8a9012e174a00ec17313f6279c04e8ad909b20a9c59884d70a7e14f405e89c9116e2be44998b01171208fc47788e711e21fc45848a67165a04845fa8273074e1c0439e83a5070a0e1c022801d15510116199873b13ce048c0228acd072227fc53483ab059d048e2ea883d0d0609a40de8584824305cc4fd89e7171223bc533809d15b2135c4998af9054e13641d0873b028204841d2838507120e2c4ec8263191623ec1348647037a172c4ff85f918060112090c09d15b2135c29f853d15f2))) (q (ReplayFast.packedGroup 6 0x194417f88fa80fb03d400940698e3209640e9406791ce2b344778a670d0610e41e88aed00bf176c2d982b4808b112c0ef402f815e00bc091401d815e00bc090401b8dea164c37b400b82e627ec02289ff001600742b4867d003626dc3ac890d0f6e020a022c01d00be27e4005817313f6006c4db87550f161db446e8767042e1adc4fb818d0e4623a457c804506fa162c3a689fd017a065a022c2f719160e2200ec01d05ca27fa00ec07d021e27f403480b302e627ec00d89b70016017c4fc80450c9227dc08b807f0ca61954499811f00ce0bdc72783530292279c5c487d711d21c0c00e4149899a0f0416985c902822a4c417411f8016006c4db85310b2e052408f88651c0202bc0dc8bdd05e2123453087e68167006c4db800b00be27e408789fd008a01a432489f7022e01fc329865500fa02cc2988149023e38042ae855903722f741788435091a298406c887b1a7a01c408c8e850c2d047e022817313f624cc4f3880117122e0447484b9023e2b6457c84db062613720a4c53102e627ec00d89b705ee05a2059c10f13fa01a403e814900cf05cc4fd801b136e002c02f89f9008a19244fb811700fe194c32a893300ce279c4008b8911d22b6457c8b31003a02cc18984b91862011c39e88570752136a033c17313f6006c4db8a9300cd01fe0b989fb065a0d1456a86b113e9019e43280af00ce05841dc843504ae06e403f41618b9213ac0a080971bce09bc12382ee80cf02bc02b83c109d6019c6f3808d05dd052608789fd0036017c4fc8069022e393c0a488e902c227644db82f715f21d0c3298655008a01f449980b3099a0f0416985c902822f5a0b0c05f13f2006c4db84a90b4613dc10a4149821e08ba08bc04513f205cc4fd89331392170438f410f80fa1e5c3a4817313f6006c4db82a70a62156c4f3880116b62e0203ec17313f6006c4db807d01070a9c0a4407d8c8e01a44fe807d02362c1a03ec64700d227f43cb805f13f2002c33e88ef11ce2344566807d0b52125c368407d8f2e017c4fc8561033a19ac5f589f7065a357a034c05f13f2002c33e801b136e01140b989fb12721c9447488ef11ce2be44688acd16021d04182824480bf002c02f86df00fa27f403485310106035e3b28a368107002c2b4808313fe1ab446e40838016017c03e89fd008a19f40b98c1913f501f636f86e10f3e19cc5978ae70ac2046c1be85a90446043c249800c80d3011402f864702e624e44fd405f80d214c402f89d9095e1e7c00d89b7010601f4700408393ce05cc4fd8b5b198501a60b989fb003626dc02f89d90ee6268c152871f022e27d402f89d90f3e020c4fe87731346002c0b0806901ae355c08c81e482c3006c4db880102e627ec4f388ef14ce23a4598801b136e0a94005867d126626545ec853d0a7e0f6c1d3411782e627ec00d89b700be27643b989a3054a12bc3cf800b0cfa1a9426f89ff023214842d4408382e627ec00d89b700be27643b989a3054a1e7c041874f05ee0c4457f89c913ce09245498a528107017c4ec84af0f3e067403ec2410fa501be3cf8ca31d9d017e03789f702e627ec00d89b7010627f402f807d13e90206121808080bf006c4db8d69139209243cf817313f6017c6fb816113460504152872111d22cc4400826e810701bc4fb879f001619f40b989fb003626dc4998045010627d435285f5051627fc08c8c190e3e15a447488f115f202f45968471139218ec2d486fd0a62090c12089390e86268c700864f060a279c11f87f1018b04540124083803626dc0b989fb00fb2e24005867d02d501be3cf86c9001619f40b989fb003626dc499861d10fe1a7c35189fd13fe04640228725183223a42b48af9017a272419b863b0b5214c43a182f7060a0c0c14e837d10ca10ec373824108ee1712005c01b136e01bc00589f908fa27f408b80c513ee196c04188e9017a2724432807d0c7d031623e89fd018a020a0f0c4af0c161bca062c2b9018a27d4037800b13f2045c0f089a308fa27f43cf801b136e23a447788e7017a299c56689c9064627fc3ba851f1992165427a43238d2216bc26483ef06490316037800b13f2045c0f089a308fa27f43cf801b136e05cc4fd85f505161bcc37a84ad0482016c12689c9018a110c69b42b982e627ec23e89fd00de002c4fc879f022e28dc08d837d0b7227fc37686ef047a191c30e81e11346011400d89b70e3e093449c88e7139214c456685a90ad231dc4fa825705da329464e800d190617ba03ec07d0c7908be04189fc822f006c4db847d13fa002c4fc8117095a393c4e480bd11d205cc5c489fa822f0bdc08b864708fa0eac4fe411785ee002c4fc847d13fa01143cf806f02e627ec37986f904860da411e89a30a3e27fc38f8c0f11de239c2988a67159a01042d485691266182c2fa89d913ea045c7138b4f07a21bfc26141af8f3e0ae43a78765165d063600d84ce80170e1400d89b7126608bc00589ff010623a42e08af9166227240c68b01035d063602280df060a1d0c3a0831301da191c4f382730282172461f872a801708bc037817313f6006c4db878b0a3e002c041841311d206344e441af845e01bc00d8933010623a447788e70b822be44688acd139210b419186470c7a18fc0d7874305ee01f652c803b837e06e401d800d084a29bc03e41af9266194c00d89b705a6) (q (ReplayFast.packedGroup 6 0xaac25786f100b6042c0b58dc9017a052444284631d06030c0268bc30195072e3cf82990232031c0e542998f3e0034253876500b602144b6847b043223641fd41b58f3e05d4323825706660b7c0b8807d0ca2193c08b84a107d20a6425c818905da033414f805b048206c40da8505001a0864249848d07f50a7e199825705320bb4264810b05be05c43cf817500b212b4040821d032e071426a8c83053d0a66264810b05be01f40b8833304ae05d47278081032e1354256879f05320a7c1b183650442133c2d444d585461b240c687190ed2032c0b585af07a200cc57688ab116222cc5988a8f0f7a37c41d085c9028220bc2848cfa81031e7c04043e98c8e0b7c0b8807d022e12840ba83e91c9e135438c8769088e032a110c23d04421be226ace4f095a0b7c03e81170f3e05d425d856d09aa08f479e8b570997032c30585af0995135672784ad05be01f43cf84d50b520d9458c44d59c9e1e7c2678363163113462fa828a899f12b45ab86f9090a17d4363421d847a087437c43e98c8e0b7c264817100fa045c250833304ae05d40c482ed07d2090c120823d11ca071464184cf053d0fa6199879f06fa0de408d81190562004c47283e9099f1c642e280cb0c1616bc25d856d099730a40b543e986661e7c1bc82b1032e0df408c811b07d2132c77084ad00b606c4112815d0dea125c2fa860b019605ac2d78852899701d45c143e98666095c3cf8505001a1a9c1f444c986661e7c155830b10660de40ac8151047a071427d44b387120e9c29284c8839302b425981c889931e7c24386fd068a18aa261c79f0786130608c81e6897b129c1d585a88973034c1e182ef0e160fe2252c4f50019128e25787d285230524148816a894310d43cf8175031a191c33e80050bea1bd43798241095a0e5402d80df089d1256306879f048604645ab861688ff2e2c08543998732381a23bc56907f1067e3cf860d0486207401c85670442067a23ac5f50b490bc66e4810a8447183437e85670dea088c10e82f1019a2db41a54465877a0ecc73c807b098d118e1dc85c288bf05ec5fb445384322dba224c07d023d111e1a9816a887b10441fd40b186660bb40588ac906f2320c21e444395b6105a16fc79505bd11061fd8f3f001510fe10885d6886f1e1c28f443582ea19240b9443396a2078a0ffc59f011219c40ff44318c26172a215c535096e2be44378902869f0d3c38e44278b86172430988e4869f14d45c641e3837a26ec3cd89bd02161c7423e89c111d22be40b48c1f0a6214d44da81e30d9223bc533861d01d63a4a0f1ccbf015e0d3c0f144238d56115220ec2491469106e38e88e915b22ab2118c6d308921b62116c22d046100ee096803a80071924001441980aa289a20ac5010b05004e280801281b3140406c43fd8a02132a06dc50101b5002e296800a87f7149c00543f98a52002a06ac0d5001504ee09d800a87eb153c00543f18a3a002a063c0c700150336066800a81a7034c00543db884e002a1e1c57900150eae2ba800a874f1534005439f8a96002a1c4c54900150e162a3800a86e710c400543678846002a1afc43300150bd6215800a84330e7c005417b8982002a09cc717163206241b3833918d6095c14f82f5027208640bd88e1125a01f2091c1230785003e0078170802f005c27c435585fe16021a9c4bb09c5066e0cd817083f312ec0fc40e589ee03921a5c60d17490d2625b8510868f0aa445a401f803e154a18dc0a706350d0e00083f4804300841ed40238046338a1a0c5ff0949070e12881c280231c1c00842e584ae0d1a171c7191a450b4e35383fc857317e425042b589ee2562157c5fb14e10a7633388c4837706ec0c642858cd2065a13ccacd07aa16bc63b832509de14641f7425989be2302122c92500f908ce295800a800b00146d5422f800a168210bc0050add0856002841883cf001425e41e5800a0fea0e9c005046506ce0028372835b001478a41a9800a06ca0cbc00513550636002894282eb00145064173800a284a0b8c005143105ae00289e0829300144f7410b800a26fa067c0050c35032e0028a04812b001427f40838952102203ec34904ae1c5c14f807d190628cc52e8219193a04d4041817b14ae17241cb809280fb095c1a48717053e01f409c821905c6186203ec71704ae0d2414c829f012a033c0fb867b08c601f4175817102d6032c2e3407d8aee095c1a48717012a0bd4085807d01ea0364049870c819f033c0a4816b8e2e095c1a48299053e178c1b386ca8293025412b83490e2e033c68882f505320a7c2bb810b00fa05ec03a816a819f1c5c635809504ae0d2417a871705320a7c0678149021605ae1b387a68293095c1a4871705320bac06585c4819f0d2412b87170aee01cc03a807d02f61ae45b48780819709e415940958e2e025203ec2ed00fa0bd2029c257019d00ee31f803b0c7900ae14b88c8800b1c4c0028685000a1e740a4800502ea25f2002c79d1a0200141f8802a803302f40d6400580a600143a989b4800b014c002875313d100160058019000a1ee40658285017a2214026875319ea275c029c053050905a62bb800a82c318bc0d4862c82930abc5124135826a079a091c01f004209ca090cd0b0eb1047e06589d0822f001450d410f883610541d640e182e22502059ca6701c1020e38b8c6a80ff) (ReplayFast.packedGroup 6 0x321c2b6838482672be4153873f1381030650580c11399040e03e89d281b715fc50b40c3802e10d405fc47d02e101be06a83f8805b01340b5401b8ada2aaa00cc38d0791005e0168149002e156c0b880190f36128408b4019805a052400b8e01048215741c281750c8e12ec3cd81170ada036c00d81f314f9005e01681490032191c0da801700de0cec2aa835706ba129c770867d091a064c061406f805a05243238b9d00de05d43238017023205c426880cb0b5e00b40a4879f036a047c05f800d0f3608f408b837905320aac08540bf80de05d43238017023205c426880cb0b5e00b40a480190f3e06d408f80750846045c14c810b05561e3c14d808982660a52037c1750c8e005c08c817109a2032c2d7802d029200643cf8d5702d60da40378ee10112108c246811706a605ec1fd406f82ea191c00b811902e2134406585af094e022200bc02d029200643cf81b51aae05d432385a900de0b9c25381710aaa1e6c08b84a1017e02242d780cb0e3217d454d8d37002e3bdc40c8182817f1e7c2d484a70aaa12b41be823d018500b600c879f099a00b40f381030c8e1e7c016874f02e2133400c8119036a047c26880bf067e0cec2aa835d0ace129c30580950b4502fe08d84cd017e042c17384c70ed206ca05fc175019616bc3cf874f02e2133405e82fd0fbe02fc2d1822f032e12d40ea40bf8236044c3cf84af095a05ac02d802504820f5c0cb402d8206133400c879f02ea191c29880bf073e067425b82410036091c089859d035e00b41bc82a105620aac0cb810b013a182c148402d8232137c06585af005a19f408b832d0666047c1498b5502150a4e25b82491139091e05f819d04820e7c25b853102061e7c0ba837d176a0ccc2aa810b023e0a7c065809d0b5e1464205401b8f3e1bf4243859d003502fe29881030f3e191c0b880bf053e17d423a828b0aaa045c08c837d06f6090415082ab059a042c2b68b8b1b9221e408f884904ae110a05fc1710206006432380bf02d605d406585af0a620a4c12382dd0cfa1b9c57688ab15b20bc419f8333022e047c1a980bd07120e9c263810a85e31e7c1bc82ab08fd0b763cf845508f6045c1a982cd87120e9c02d42938f3e12b4253859d0aaa0df412086e900b611541d38353022d091e06584b502ea16bc298879f0dfa1bcc121823d0cfa2bb451d88ab048e2b645e783a10b9604cc1498423022e0b341a983a68527155457286c6817f032c0b8810300321e7c0ba8647095e182c3b981e10dfa00dc11e82930b3202fc2aa86c706f605a45e28b5105420bc408f40bf8cfa191c3b984af0b5e05c432786510a62063423484230922045c54882cd0742037c1d38bcf089e08fc2b688790fd22b344248761082e0b7405f4293881a12446d74039807223cc02d423b8ee600e411d856683ab0274151841c8207133400c864703aa129c16f8647003213340ea84a70526108c08b8103053e032c0028311059b129c3cf84870de6090c120849100b60e24230856d15220b340b54311896a182c0b58aed062e22ac1c48e4f1cf2047c670810a853f129c3cf86470d4e17d4379429382ea16bc16f829301950756266801902ea191c04485af01960754149c1030bea34dc2b2874683ab17d43cf82df095a3b3c0b884c10515022604484b503a9022600c879f02ea191c0a4879b022e0a7c18882e71cf20c740448559126a0f040b585a90196113408c84eb06a60a4c1fc431182920a7c08f86470f36045c08583110ab6380414c81f31a6d0c460858149053e047c32380190f36045c3cf8d5706223b3c14c85f50e322a6c69b80171dee07cc40c815a86232e74757429f9c9e15640da4299800a032c0b881ff017a1dc40b541d580321e7c14c8bc516a2047c0ea810a8533133400c8647022e0a64085832105ce39e40b884a1053e0b7e3cf85a903660da43e9429f822e1e7c0ba838908c215b454d80db16ae1bcc11e86c68533045c17b81750c8e075408f8e4f062205c404084a1032e06d404e82a30a620e242308b8b0ada220406d88311826172a0eac2f70c8e092428c8879104e075452982458c1a065a038c09d0839006e2aa837c803311f4364817502e2006c2fa860d0c16032c0cb816b00e205a41228b51023e0064085407182e2006c30585f50196183414c8197022e12840b5833b006601c403a81750b5e15a43cf8647082a2bb4166838f1156052424b8385044206d414a811f055602f4085429982ea05ac46e8117053200341a983aa85330d4c1e1401b82e21e7c0ba86470532032c16f8555053e19f4346801b022e08f421b429f8c8e1e7c16f817502e20a6406585af053e003411e86fd095e0b9c2c3816b021606d408f80bd0ee10b7e25384930de50a7e0ba80cb0f3e15f41e1804f022e078422342998f3e0a2c38c88db02322bbc17580e10306171206dc5f50995030e3cf874f02e2047c0ba818d01860cfc2aa8117094e1d942d484c700b60d74085847b090e02f4353860d0c1622ac0658ed5171e065c0b58e3102c60f2a061c11f02ea030c06d41cb8f3e129c24687651e2d036e3cf874f02e2162400684a70eca131c02d810b048211ec05e84870d4e22ac30580cb160a05aa061c11f0f3e072c06d811901860df42d481170dd210da06dc00d01b6129c3b240c38f3e1d3c0b8811906fa0dec2d482410542))))) (q (q (q (ReplayFast.packedGroup 6 0x127a0f8c09113a9002e0ff86c900721c9447788e710c22b340d8800b138626e44d889b31336204445f81f0801707fc39288e9017a2754005851083631e7c237838502f61034006823d00a20ccc12b879f146e06c425683c1043a12c427541b19c9e016c0d882e488df0e140bd84a707561d941fd8a3706ce072a005c1ff0d92002c1ddc72311d223bc47380bd1612218456689cb138a267445f83ba8447090c040879f1c9e088c51b811b097a11ba288c8e911de02f453389cb138a075c58289cc84f31834040838502f607dc13c834a8073090c3068081070a07fc1588511023600e2288c79f097a15541bf41f78cb607da00cc4710032113e2278be50471143629a84b717e10f8e0a788e51a7d0dce12d85ba85e3135405e89c6853309ac58f863f0c7a0a6417881bf06e60c3c1f142ef8cb61d64177875c88fb11f426e44ab91de239c5338acd06450bbe255832d0cfa0b6c01d815b198a095c18782ee8193183432d8e051896118c1e0834b0192064223ec3250a4625a2209c17b070a103409b8679001a0d142098c1a80170e1400541438f3e3804120830d028504ce23e813280fb11f403e421788fa085a03cc47d00f1066e23e819a83eb11f40fa421f88fa087a007c47d001d079623e81e48a1311f4394450388fa2e6a280c47d100513fe23e8ef489f311f47ab44ef88fa3c2a274c47d1d5d138e23e894689bb11f450744db88fa270226ac47d13e1133e23e8a14899711f44f1432b88fa0caa264c47d13590d0623e89d2805326541c78028862f0e141a0831705ea06fc264434182f60e141fd433b959a101a16ec79f0681002e0bd826b06760b74005433b867609ac7278a5886770fd432f833a8993095c421434195061412107c301110d07de3cf86a30de61bd425380a083e30f44031408789ee17fc257820f068238040fb81f10df6137c08c8086820711f44738519020512863298539127112660f9888287c7014c006439391ce12ec2b683e307250d063cf85ff041e12bc6d68e0084f30f0c13c4051823611ba015c03300a1006656680190055083e2ff84f71e9e00dc26f834118ca028611e800c80a323c4596823f04ce1fc43ee8115014100ae0208acd097601446468bd5041e00aa249c4af0bfe1bca248c75b04163d42246c0611b0608c2224c72311de23444748ad911ce12d4534840b19da098a1e3c47d0492112204fc3050a7e027c1e342e1971e25a4192820b05c10d0e1828db9181d0bce29a8cc284d703345e882f282470a9c38e88e916622b642628a8119863d9467783a504960e3c52082670606048c47d420d82521c744748ad9096a2a041e888ef14ce2cc457c84c5054e3d941d28a41068608e4135820c852b14c414a448787f60d7c037446f861e11ba12cc79f04860ac423a8258890b04541a342df895a025416f881502320da424284148287050c1be41ab82ea032c00285af035511fe485845a88f70a9c4dd447582320cf41bf446f868a0df220cc3b9027508d611a8373083111b615389b4862f0c5c1fc80d30019064e0c989b888d3082c2e6445b8ada01441c6832d07de308c097445785520a121dac3b5068d1156586862e80e316bc03840298faa00a4445444395a6086221bc56d1795057e1e1815e884719f40f08908881b034c1e183f888172ab42a142cb85962e8a1f8c4a9077a0fc21e6c46d08de2e62118c2310799101e1f7805087e30bd423340198ada0062008c21902ee00421f4c0cd00b50f5e1e1800c879b150c36c43cb8382014a015c02b0d3501be10c806e879316cc1a1439f97be27721c7c24b0f510d9639288e7008201321b1c31b09bd05860c680c302ea19fc0b0435781762c7a19dc2f500160bce17980d30d4506562b68194863b3cb45798c8c81ff14344e140f582f603fc07a831d09d50c8639388e70082116c4f283cd0ad6323a18ec00b1a660fe2157c3db00d506ae0a484b70c3a030c0c687f7109622ec448862f02c214dc0d540e1855e038218bc37307f5040602d8283012a0402144c8d508820a22188c03b145d0bce06682f119420352178c35f0c7908d60dc8bdd068a0fc411a42dd86e60d12152cf5d1b22003410c83c307f506d61b984191b2206d2096c931025a18f41b9835f05ea0d14006829f9c9e014a14dc68b0a0507ce35881f2853318f416d82f500b50a5629a84bc852712643448c0508710a4610c83f884f3031c1fc42478ada14d464341f386e618f20dac2cd043204de1b983ab07f502ae0da819d015605c412d83bf09ee11f439288e7159a04dc5088f2d191a07561c2817b197d04de0b8872511ce2b344778a67006e07cc2d781370baa0f14203849703aa05c439288ef14ce16bc2ea88d111ce192436c89ad143a08a413c41f39406192450341b5833a02ac0b8803704b60efc26684f708fa1c9447788e711a22b340da81f3141224dc50189a5140e3cb447d864d0b9e323422b893883e705c439288e7159a23bc53388d10b5e04dc2ea83c5080e125c36881d5942e26a40978322836b05c439288e7159a28445058a011aee071c0978571035f12fc1f7417184c20a9414241378d1a036a055c261077e02ac23e817109ee13b2055c3bf08fa05c465f80af01561ce42e4819d11ca015c02a815b026e0bcc0d6419d8c261efc27b8954832715b461541718a6205d40b98171022e) (ReplayFast.packedGroup 6 0x52429a81f702ea030c00281ab0b5e142a030c71f1272303c47788e70602299c566881107d90096005802500c2270c4dc81a113650186030807f01af0ffc063c365099501fe0488071939606844e2406183e21c3a012c1ff0c16002c0fb801113862444307401180221c3c4ea8dc913e5004625d80110492024427183ff09aa13fc26e856d013a16bc73e841d109633c41ea82fb05f222441a482d88023075c307400b80160184012810b017e047c12482fd002214c41c28b650291004603f83c3018e002c012810b00fe035c38c8011078617d43cf801700e2046419e82bb0b4e05dc68b81830772138418d8a7c81af02fc08f82fd0492096c0a4876b04b6130a063c79f098101fe01280bf001617d403f80c7074e28dc14540c78016137c2fa82e3002200342fa83ab0e3216341fd407f89be17d403cc719105100960058061004900462fa801080c3018408c83c3066e034c08840618f3e17d426f8061023601e2030c79f0bea137c0308079946e1bcc37a84ad0a4901863cf83a7061e12f42524025804a1c3c0f889c2804b002c01289b10bea1e7c00b89bb0e4a23a447788e715b22be4584871904b2266c030825b02f626cc15d815d02ee17345758d17044e05041dc83e114fa21141b185ea80c32b3426d807f124626d464f831914d20ba413182d91a5900960058017004a138c1a084dd00c2135428480c7099601e404e8249176623a44788cc3166230f45968c93154e0ed2063c79f0bea12bc38c82d30426003408c83c30b520e9c1668a371b5901e62dd84c880e30e143cf89350696046c25e824302f617d407a83f907f60df406383990c05018612d84cb02f617d438c8259057613240ae817715d6345c0a083b914fa211409d81d0804b059c038801715b22be445b80bd05e22c5418989cd1d92063c2388723008e09dc13188e711e2215c3f980610d2a2b3459681150eb6081c12c899d161e0094095407182ce02f439188ef1612096c4e2879f0bea1c6412c899d057605740bb8d170742173457581df044e050424b8d3714fa1bec323811b0cfa061a00bc5f5029e196c12a8b3b1a6d002e00580d70292032c08b810b00e2044c0ba8017000a01e42d784b5036205ac1e88aed184e22ac2b488b7153a06942cd830d1c9e025416684ad06d906c60a4811302ea005c1f384af0c1600dc01188ab034e2c7420441a7877a0ecc72781910b36033461c80d4804712d42d78ad9116e0b245878b8b0c5a092c22583870045066e57c88b70e7e18b4298843c81af01c400580d7138627cc5048113142201e42d789af027a1c8c47488ef11ce2b641648a670082092c34887af033627941d88aaa83371c3c4f983e708062c3c29e802307621f9206bc07101ae1c8c47788e714ce2b344dc82bd022626ec03c83231335035e038800b022601e406b893707fe28044d289e9096a0c6439188e911ce23c456c8af9116e2b345348b2d062611c411f8239008e098c3f8839510ae04543ad8207033600944ed419b87ce2c3c095ca7f075216d431a40d780e2044c03c800b01ae04ac756803882570af40af872511d223bc4738ad914ce2b3458a80770646277425a83d114d2083206bc00b00e20af4089807902be0f9c06b84c909fe02740cd872311d223bc56c8b3114ce13e455389950896008a06bc071022601e401b800b0c1612bc1f382bd02be1e7c0b38ad9166222dc39188ef013a299c0958aa706322eec5878531074210241e28023173226542b480d7084504ae39188e7159a057c0958e2b112e269c2b8875b09b216bc1f78a7f040e18d20afc9a113d612ac38f41138cb609ac0da834505322c7c3518219081a0e2404fc235059901e6040860d0446393c1d38a37096501c603889c313aa045c048870e80e3002c03c80bf031a042c0658149023e092405e8885115601c40b584b507a22f5404f811302ea005c00285af1656115440f8205034e21e41678a81047d044e0a480bf021602f4442807102d6032c55585690f3e1f7c17e8249012a2d9429885a702260464012824503ed04a63cf860d048611d40fb4071817e0bf406581ed02ea12d40384079801609e409484db07fe13542658509068201e439188e911de239c56c8b3110c2299c56680411c9a353401c8bd50682138c40881b1059e1324693823e82531b2439188e911de239c4308a67159a057c49189b5137226c464f89b310220c641e882d1059e0a5c0948877093e0fac1d287a482bf1c8c364851102be18341dd4279801609e426d83ff0a120d040f68ed709b909e63cf860b095e059c56c8af904f2248c4da89b91362327c39182e911ce2b344088263039a01fc16689bb03ee04641e185a884f302f43cf872311ce2b340f681d704f21d6c04082430ee60ac4196850283db1e7c30584af0cb607dc2e2811907860cf40f682cd0b5109e647488ef11ce02f45338acd1396267419189cc8363196c3cf860d048636640fb867d02321d6c19686bc82bf196c47a8e0480730ffc26584ff160a1372005c1ff0362002c08f80bf0216045c065816b017a0f4442e88ab00722e3c0ba865b032e07fc0b5838502f637c41d084eb0b92379c472815f07f1002e0d881ff0d92002c271870f09b60ffc265834100f21c8c47488ef11ce2cc44308a67171e137413c84c91a4e00cc1ac8b9f1be20fcc2b884450906)) (q (ReplayFast.packedGroup 6 0x20410c8865085a0704187825e8103103409b800c80f30af40fd83e507de23aa031c007137a0a9c0be8007127e26f4501872311d223bc47388f115b22be405e8a67159a010459689cf00c622bc04e8899062605a450b8ed3171622fc18c8b0f0a6201e404083d1041902061d4861110ae02e43fa811480f30e0c3f2856900de05b42974063800e26f439188e9017a273c0318a1700ef06f403e4063800e1c8c4738acd11de299c4de88e9017a280c45f805d080e1a64307405d800e273c501817b070a32fc2068eb9171e282c09b8345001a0c5c0fd856907de2eb2029c9cf049a26a2024c33304ae292c0dc80350cca0fd41e082f5021a119a01ac3e9032100961548048800f001c0128259050a00d4024c2a3021500d6003802504b2115a012c007004a078c01a82a3050900d600382a10f120cfc492807d04860fdc1bf84e901f60d2a012c0070542009408582a3032e090c3cf81290102183411d879f146e140c08d855500920e02012c007054200944e189b908ae090c3cf81290102183423d8911006a014c192832d06fe0de4281811b06561dcc4a64053800e0a8422b82430f3e0204094847b09b6243448588ad160a26cc0ff877308da191c51b85030266046c14a8554806b0ccc1384025854e001a00bc2ed0c32393c06983af01a900460b484dd07fe12ec2d78102800f1e6c003400b85e226d2003c00b004a001c3cf803d067a046412c87190bea0aec0bb81831a2e34dc53d8035072e17ac38686e1051a11d2005c007004a1e7c01e833d04b200dc25782b900160f8c17580b4801712bc0038259006e0ae405380250f3e00f419e81190e32002c00b805d01be12bc01b82b90bea1c341fe80931a2e04441d0856900c60044029811e80c712ec27184db0682135426e84c909f209246e28879103e0be442485b50b6e043c1944011802226d429a87aa80bb001c012879f007a12bc12c80370572029c19e8719146e124c251824100b60ef42f48a4e80a7042c6e48148807b1c642fa84df00f20b8c4028095001a0f7c2478e830b4616ac37980fd146d009601280070bea00ee12d871908e637cc386803d1a2d00961b980068023024407a4007800e032c08b810b017e0044005856d004a052429a803b02d602740f4403b817e052429a81170ada1e7c085860b013a2e2c01d88790cb607dc42487730232105c05d83370c16196c58f81830b960ef41d9829e809b0c9c3ac40258016001c25d81170ada032c00886c903fe05ac1e8804d110a22244378b0910c2299c0128495066e065c01983531be200b40ba83a108d6095c32d85c90a260d5c159402583fe05ac08b80cb009a222443083d10166065c1a98df102ea0e8412b83330cb600942e4805d056500ee05f8c6310f229cc25b80cb031a05d406180050b5e1aa440f862d06060c14125810e8033051413940078022002c36480071412270c01d8495135e0064027c9e507a21c8c47788e7161221845338041153200b201dc70f1412006439188e911de239c56c8b0910c2299c0208a990e6628244f283d10d9202cc4d7802d80c600cc0b182030bb5006625d870f03fe0bcc4f940078022002c00384db13720d944d9804f0059001e008800b00a6035c003872511d2239c0208019018e013444c89d68033035c24a872511d22be43b788e700822b344778a67057a1b240008019066e125408c879f0cb60bbc0a1803b1721001e005805301ae004403b872311d2001c063c89913d101de005805301ae004405982bd0d921c8c47488ef11ce2be45338acd00821dbc00080c7003301dc4ed8019140101de03b83230ada0e7a063c65b0d460bbc01282db0c7a15a47008425039502ce3cf80810192090c063855d0236145c05940c7810228dc02d8155033d02ce121860d01021e7c006834b094e32dc3b2403b895a18ec01d8190800f001c35180250cb618f401d842503210096351879f001a08f40288a3705b9001e39188e915b2001c01240538f3e004400584af0c1607fc02983ff0ada02cc32d877303c219f439188e911ce2b646b783c515220e8427c40b383fe135425b83ff09c6137406384c91cb61c8c0fc88ef07aa0f4c05940c78f3e02043b982431c9e28dc08d8c3480a707fc008800b023a031c027c337092a0464305879f057a04ac39188e915f2336452382f70c8e0df40f08241009e2194029815b0766172a095c1ff0f3e057c2b6865b0c4e078208ec1ff005a031e28689e8805b182c0fb81ff07ce1e7c012872311d2239c57c8acd148e191c2118c8c804b0af4457815e8023004408f80bf021602f444280cb022e002c016811f017e042c17e824903fe2fcc0a440118022047438740118016004449184db137226c4012807f136902de17f8301080901fe25b853506321c8c48d82d111d20d5457b4025937207fc1b289b280230094005807f01220ffc063812b0122135425b856d15be09240a782f905f604641ff80b709aa138c6a980110c3a196c04e822f09922f64391853311d2239c11c8b3110de01045b98aa706522a6420f414f89aa1dac3cf8119095e182c26a8d530b52004432d8629045e0e8401b84090b962d1446a412b83fe024406b407f868201fc07ac50d138d01fe0ff8070804b009408f800b021601fc0b580bf017a2214065804d022d01fe05f82fd0492032c08b860b03fe) (q (ReplayFast.packedGroup 6 0x2c27182570666007c26a800f09f2140404e844b0a622a9c01084cb166e0e9407483b480430e841f385f900421a2c6c1875b0da6082c3238d1b0309008616783ef109e1d746af875b075215a426e867d070610b4037401f800e004401484ef04ae133c387872511ce2b3421c800b09b6003c22f4011802200a422b4011800e002c014801f1386285c4a589af0e4a093447488e711e2275456c8af900822cb4580801113e6100c286805d161e131456b85310fe2011c062885707520e0c3f2833305d615a40374011800e007c50b89c30e4a23a457c8b0111e22cb44778861161200a44d7824d13aa252c005825b13ca004422f83210ede08fc3f882cf022a08a459b8ccd04ca008406886e2803f00a40058007008a248c4de899b0e4a23a44778ad915f22344584801f1366096c2fc89b505d2112470983cf0ba1007e39288f1165a23bc58488e915f2007c019806301ce1d0c07480ed068d0116014800b00a6011425d872511ce2c9412b800e808b002c01480530132001c39288e915f2024458088f1165a00044738acd11de23445988ad9025e002c032809b008a029c182834317ae1d0c1328078814f0004031c8e7159a10e4008823f00c5011602289d68137267c4d0889702462c3c18c84c50e020e2c5fa81250759019657c8b0100022b642fc81a7014e0f9c04d8064814f2be41828bd718f21d0204dc4390892026c345848c81370ccc12b83ef059e357c3ad823f13d619f421d812d03d600d2032c4391342225c262826308160192048c0070e4a23c4596800111ce2b344748b3115b2002c4d48ed313da2fc4587809d0632026c29883330032098c11f8047071a1fc442b856905d603141d4838300dd0066181801880a7014c04840998052002c12d845f01231c8c4788b2d0002239c56688e915f2001c0978895133a271458084390022018c11f830501321d0c03cc0e9068d018e4738acd11de2c2414d82cf0eb6360c2344053800e2254097899d0e4a23a457c8b01124e0f9c12d8d39008b1314224402981c2002a00fc65504561d040ee8ccc8023194c24d80451271003e566800b000e116a005c01100ee0044005800e8023002c00f800709b60a9c38f801109dd007e00f80770016007c007c007099e0ffc26d82a70e3e239c566870f001e21d421c870f057a239c56688ef14ce133c1ff802908f9007e00584db054e1c7c00f8011837a004200fc00b09b60a9c00384cf07fe1c7c1a0817d11ce2b3447788d1043e1c3c408843900ce0ab4265882110e2067400f84d508361272005c00b1772018c02981e3000e270c00189bb00f235e438e8c2b0326239c2b88acd00521d6a03cc06303c6014c4e1800b1362115c491817d00ce26cc0ce846d193e1c7416888e911ce2be456684d680cf1c744738acd1022019a031c2a70015007e707822d0db1002e003801f03c61c7c4738acd01fe007c4dc805303c6270c56a80071af2306438f80031376002c2b8802991ce2b3419682bd04ae01e41f784bf0c8e018a00fc00b003e00a403b8a08805300a42b68c1900a600a400582bd0d121a2c38e833b11cd00a600f8309001605a415e8053000e095c19980290e4a23bc47388d1159a10e43ad83ef040207ec36983750c8e2804031c1b516d6003417a80d3032100a633e8f2d085a0f9410c8a4b010206e4166401f8016014c00f80490e3e23a457c876f1602128403b894b04ce08fc25d88ef14ce08dc01440498e3e239c5668874803f05a400f894b012226bc029871f11d22be458088e711de299c005804913e60c4c56b805d04ce08dc4cc401f8122014c38f800b15aa1a0c00188ef14ce23a45988af9057a018c00f81bb11ce2b3434188ef14ce029c1a18701117e265421f40a791ce2b344748af9160223bc53388d1012608fc32988bf035d024e341883f0662082c7a8848c803f2c044d0891f06262b5c4ca801e80c7239c56686830eb215a419688ef14ce05ec1c28063062e32fc49d8963117e2654108409182d2014c0058091129605f438f88e915f22c044778a6716622b644738257066601244f98ad701262654174801f84ea099c3fe838f1c3616cc00f814704dd024e0b4867d02fe10b41f28219010214c42014049866605a4003817b070a32fc0d489e5062e01241e885690cfa35ba048c71f15aa239c56686830eb2000c0be88e915f22c044778a6711a22b6415e8063115e2c5402e8823107e08b4198857109220ba4118406391ce2b3434187590ad20cb44778a6702f60e1418b8cbf13ba258c105806680bb2c0456b8313047d002e02980070016248c0f189b9138626c438f8d7915aa012c47488ef11ce30641978af914ce2b342b8899509ae26d40bd8385197e26cc1e48aec8017014c005872511d223bc4738af9166202f446880411576272c4ce8b01000e01740b481bd0ede12ec25080c10472192433f80088017018c0488053000e1c7c02e88e9037a2be405e81d31e32067429a800a8123014c0b4805d00c702444e5405d8e3e23a447788e715f22cc405e88d114ce2b345808abb13aa10e43418ad507de360c10585d70bb61c041e883430461014e0038a03137a018c0b887251352014c47488ef11ce0af456c8a67159a01dc50b8323117e282c02e84070d32323202ec007140601dc50b88bf0666095c15e89bd00ba27b45c5853100f2) (ReplayFast.packedGroup 6 0x131c21d838900c61c7c47488ef11ce2b6457c8a671692019400bc01705ea01bc42a8b6a80df01cc1d58085046501965668f2d1e5e028c0e38e3f090229a416c40638712017c0148f2d00c6191c22c8521000e08cc056819905ee23ea031c007077a00a41c4805f1cce018455c80071e5a35dc2b4872311d223bc56c8af914ce2d24031819905ee15c40328a031352282c71882e080cb322c26b89ea80c7086405683f880c3001c0ab843080bf001c26681d50076131c38f843b078223a457c800100a6191c39f874105fe11e2029c0070e5e17240ab80ce806700540198045000e1e7c12782ab05ce011c029805d800e015c02a811b063e0402029c0070e3e239c566804705ce0aac127879f146e131c0298461036615a43ac867d0de616fc16f828080a7001c2638a370e3e23a456c8b4911ce010402382e7007e1b247338053086e0174298893900c20e4a02ec8e7159a23a443784bb0366119c2b484110eb2143c29a886a80a710ec364861d00a614c460780b71271014e00382e7055606cc233848b0aaa06dc20a4047800e0b9c155803f0c1600dc0238057063e01ec2a283b30aaa0f642044047800e00fc01b860b05ce1e7c51b84c703c2128c1de823d081238143f14045800e1e7c12782ab05ce334c51b84c7078215642268e6709d6119c03584210b92155413f837b06f204640504025805a009200cc00707820ee42df80188077001c1c2817b02360c7c054810509d6094c20c4033800e1c7c4738acd0f3e0b9c011802d146e131c0128389036615a41d583c30eb21554006867d047a088410e8224805b001c3cf82ab00ae046c1d38545097a1552012c007007e00dc0f6860b05ce1e7c51b84c7094607841c483bd047a020c23384890d8d008e00382e70556093c0bd8cd3070a28dc26383c11cce119c15784ea8043001c00b84c6803f0d7c09d401d800e0aac1278055063e03e41b08966802f016442a82f51bf50056004871f11d22b6457c801d138e0c6400a834f02de336200ac71f11ce2b3400e89c711d22be456c82e9063223bc53388d1124e272c00a89cf15aa005c11f8092802b001c4e388e915f22b6417488e700822b344778a67139600fc00a899d039a0c8c16689cd03da1dfc2b482e7036500764e588e7159a22fc4778a6710c22c2400e887500e207fc4e7401d939607544e283d1003a273c3418ad50a46176a00ec00713961b2401f802d13390066127806b1e19005e3418c36802b002400388e915f2249c183874111ce2b344778a6713961b2401f840506462672008c5690365003e00384f70039002e1a384d3125100261308007800e0024005802501c2065a003c007001605cc08580bf0196003c0b481bd00ee10d40ba83c7023e16bc17e84bb0a32212c47c88b90e8a14ec0b04009801203ac0048077001205a400580cb0976001c0b9810b017e047c05e82fd1156004421a81750b5e107428c8cc1012e23e4413816b0e8a2a3429a8141027e0522008c1bd0013002c0078009004600440a4800b022e001c05f8173048e05d42b6810b04ae007c33e8689085611fa008c0090016045c2b68045032e008c007800702e6042c0c680bf04b605ac00a8c8d12162be4580876f002210d40ba82931792113c11482ac80231c6419980110076178c4834015801e002c08b8023000e19f400881528013002c08b801702d6001c0238149096a05cc1d18045032e003c00a815300420af40ba80bf086a042c0c6809d0066014c486890b121e310c41587bb15f22344540801900120c4c11c40539abe0fbc6c1820b0da6235c0c54017808a003c003801500421c6412b8333006e03740d3833304ae17e43618017193a170a023c00f08be0082022c00f14860086003800b004100560078023082601147278015036a12641a2809f097100560228e4f0cce215416680148047002c0078007004303840d6400f800e002c08b81730216032c341800f0292008408f80230ada007a011c00b0216001c0b98117001e0524010811f096a032c34180bf004605ac1e883a3008e10d40ba8cc10fd622ac1f788b7040e2a72023c035008b0e2433282f5036a0a92011c00b0216001c0b98117001e05240108045001605d400380bf086a0f9c0a484b502e6032c341810b031a008c16888cd12161d6c1f78d83040e1b5c10b8a9d060a0c0c45c8c4308150116005810b000e05cc08b800f0292008408f8029006b393c01a81b90b3500a61c48028802b046c06681050a36023c00a808d04360202014c66507e10086065818d017e092405e890b1cc210e426b88ff1a9e16c42d98214803f02fc29a81170eb2079448582f710de062405d8416801f002c08b800702e6032c341810b017e003c21a8175015616bc0b58aed04f60484455817b0ad2066a007c00b003e045c003817301961a0c007816b04f604840bd856906660c5a007c00b003e032c003811702e6075443a856d12162be40058007077e13dc08b817301961a0c199800f0a6232fc27680af1bce2c7a00fc117000e05cc0658683021602fc0d6811f02fa067405e816b1156242c1e88aed1cc210e402f4011866613f45fb400f801602fc0f2873f05ee191c213859a8017003c075800a801f004426d82a7000e0044267870f0052132439288e7159a10e44788b2d11de2c2446888e916622b6426d812f09de)))) (q (q (ReplayFast.packedGroup 6 0x23445338acd00ae01a41364057801a0f0421d80cf00ae074c79681c71aee3cbc1978e3f15c2073c3da8301058220e454e8bb6801f001c2ac84f704b612a415a800f0fa22b8c0a8836d0f1d014e03a86b105a900c60038e8b000e05f4006805307fe0d0438784cf00ce00c42654053800e014c1b08e7905ee016c1de8a6b00c1016e21d800d0e3a23a447788e700be2b6457c8a67002e2d240d4806503a5014e00383611cf20c7c17b817d001a067403983c100a6191c0d481cf07fe0d042658067099d01060188006801b001c127800d0e32002c150879f05ce01042fa803d00ba28dc04986f28083001c127800d00160a846698935098d00fe15484c8801b003401f800b108e011c38e88e7008212ec154856d0ea10036003803f00160a84173802d108e011c38e88e7159a01140068a37098e3b841c4867d18e606ca006c007005a093c3cf823d048201b4166805b03ce130c1b4800d06ce2ea4119406d87560f5a013c0070432093c32d802117a60c7c013828300de245201fc03f000d00ee15f8006802b182c638400b8072002c00a80870e1e001c38c8551123500ae034803a801700e403c802b0e4623a457c800b0c8e1cfc04680070056005415588a300c70864040400b800e018c03c801509e21c9447788d111d22be40158719049e0aac02f807f00161d0439f82f701de0a040a0806d05fe000404c8077012203bc4738acd11d222dc0414077800e093c4ef8451135101b600489d5139e271c4e6818f0d0230dc41b400b800e018c03c802b0e4a23c459688ef10c223a457c8eff013e3c04036893f13be282c4f689a900161944240874304ee0bdc3f98097033101b639288e7159a23a457c86490caa398449d89eb090212d4131400b813e24fc4ef8a0b13da26a43288481047e1fc443981150015017e4748af915b201dc03d402b8056191c00a872311d22be43a082f7000e1e3c0a8803b815e0202015c007002a1c8c4748af900561d0417b8199000e02a402f8007089a0202015c0090866001c004801500c601e40368723000200ec26680a1013e3bfc780804b13be282c4d48651041e00aa050c007013a0f0412780a11c02298c39840a1800e0f0473c8199000e0f0473c83b9049e02a4270806b00b605440a6828106e20dbc722409d800e399c2e185c9089a23f470084eb09ca01ac22e827d04fe10a4050403b800e028c0b2800700f2018c00a806d0146191c49c872511d22be43a082f70076215400088ef1612133404e85c703ea050421d847905fe07644e28ccd1339028e003817b070a005403c806d00761cbc051800709d6139c2df81808147028c73383c110c5028e003838500d600641a687d108ba09f413f83db014313cc0984097812e121204fc6530c9e282a04ec5bd0f1d01e6004872511d22be403c801504b2018c04e809f12721d0429d85350a72275c49789c713420bfc015409f802a191c3cf809b89a2046400382ab01360cf41bd409d80f2005403180070bea0edc229409b800e1c642fa8e7916da0dac049c6a7057d01e60038015126a39e42fa80790126016a04cc007049e277422889a680f724bc03d409381520662048c9e508a226ba047c0070bf21c64040821902ee05446ee8cb3014902065b7800680c700e400a825b010e020432380630e4623a457c873f011b000429a807a810f001c00a824f010b001c155844316dd01ee4f9807b138d020e3408bcd1abe0b041344081800e005415585f908ca300203fc0070e3207cc15f407b809627b203cc737000d018e00a803d800e1e7c2ef8087055600f43b482b680bf0f042634049800e0d843c78199019e0544231806a802b005401ccb51000d00ce21c82d8802b0054387803300720ffc02484ce80730054019870f008e035a019c007002a1c3c1a083ff0066087c26780390e4a306456a88ef11ce15a4196832f1612299c1558509164a0b3c4ca886700be137400b804f098e31b4265811b06ee050403382271999017e39288e9116e16bc1658e5a809f001c0148e79098e31b40cc83a701e605441484039802a00cc38781d50e4e23bc5338073007100ce003801500460ffc1738047005a132c26385090065005600a89d500be013c38f88e915b22be403189f300ef336417b80070a6a255c0cc406380c601ce003824f0556334c02b84c680c7282450b871f11d222dc57c8eff1422036c39f8741153a20f42d782c50a0e288a027c00700be0054504803f135e1b24023804e80bf001c02f8015142e2754504871f11d22be471f88e7008223bc4a5806313e6120456b8179047e226c03983e707a22aac0d48017046e15cc73c83cd06c2033c50f4073802a017c03189f3142e275438f88e915f212044a58e3f15ae099c09e885111de234456c8073002e3bfc06d86d10722102a039c0071cf2131c636819902a2025c48a8c0b07060ea2031c00703aa00ec0d48017098d017e00380151412008c01282e7005a04f44f284c700671c841c488e70ebe06ca00ac05f00660054031872511d22b645a4804b140601fc4f64063800e0aac1278cd3098e065402bc007078201643328053089a039200bc38900ae005a02fc00700660054155805f00c6015c02a831f074e066445186bf122a1c9410c88e7159a01c6038835f088101c623b8d7680df001c1af828880c7001c00a803300be) (q (ReplayFast.packedGroup 5 0x3c00180230196004c0ba85af022e00140018149096a032c0168025016a02ac0b58389002230a2009c02300c601ec013400f822600fc025879f00c6062405880ad0119002e05f8003818e002c0368003067202a400781a300fa0ce409c803f0096219416b8013016e1dec3b181070f19004e025803f10ca0b5c42a80f70121003e0058003067202a409c803f009624943c4800f015a029402b808318ae04d43ba8075047a13d42ca8051146e3322007c0030f1224940058339015204e40b4800f01e2041c51b801301b2010c10e81c500d6020a007c03f00960df427a8241026a015c0308cc48007031c06180030e1e0114005806d009200dc1ff807900e602ac26e800f06a6132a024c04502f6002c036803f00c601e40ea807700661d5c02485910b1e0422001c0c700160304001805b008a002c036884701120c7202dc00b08be002c150803f00da019c199859b0112100409a40038186032402d872511de234447488b715f20314001808b129628240d48eff1422285c06d8939153a1b4c41e81d5186e14ec0fe408b80b60314001872511ce2b340058d771e5a15a4646807782f600fc03c80a7014202ac0c4803101160fd41ed83fa8007000c4f6403380b200cc03b405b80b6032626680c7801600fc0ed80a680b7002c03680c5008a016a062c00b00da022600580bd007e028403183330111030638c80c081871c6400580c180c62c6202dc00b057a016c4f9815f13d1027e01f809f066e0f2a05ec335037e02a2001c9e913e6000c4f540078392001a05dc101000d02e67338006816f0c4400340b585ce001a021c043000d02ce47e8006815f059400340ab898e001a054c4fb000d029e0cc8006814b094c00340a386c2001a050c78f000d027e0e1800681330a74003409786a2001a049c915000d01ae035800681231854003400980120c1a046c6cf000d021e0f780068107256c003408198da001a03fce79000d01ee451800680f30c5400340779b1a001a038c989000d01be669800680db2d7400340679066001a032caef000d018e155800680c302a4003405f849e001a02bc287000d012e1288006807f0c2c003403382b2001a018c151000d00360ab80068017001c5a88007001a002c150803100ae211c51c88a300be00cc38e803f11d22b645a4804b00c500ce0038057001600c402d805f0542228c0068a39007e211c38e88e911ce2b6457c8acd169238fc2408ad70096015400b8033038d01560038219098e39e402a83a703321afc038891480bf002c154899c80b70aa44d04057800e00c400582a1108e00dc01f824f19a6131c007871d11d223bc4738af9116e) (ReplayFast.packedGroup 4 0x1cc0a484b50f4215a424383f907f6007c0104009800a003403680170101001e007800b0006001c08b800902ea004412381488023018c02f819d09ee01bc01b80ab00b212a415a855901ca00bc1cd803115c60db40504009800a000c005800f000e032c08b868300e601040a481970a6a15b4646804d04ba243448586550ca622b44378e310011001e00881d500c6004c01f80790066001c0534013800600140058001001e0754031807b022e004c00881750196010409381970b5e052425a83e70d06047c147814b038e015414b8209087621dc4668bc080230014014807f0146075402780ab0102004400e80370b7a02bc2c78593081d004e002800b0006075432384350052004603f8063014e02ac040803500f623541af80928013003c0008683096e105c071800905860e7416385b119e1003e002800302e50016005879f000a011402f803d00c602d402e8a370135001601c8003000a045c0658011001e00fc022804b0cb61e7c00986a3013e046431d8ca5002a02542d540138f3e02f432d803f009618f416d80b70a0a07841a2835d06b6129c21280ba801f000c00281170196003c008c175008e111a007c00b0006001408b856d008a052429a84b70196196c023816b00360f4444286c110de0e8428780b3017210446fd40058046))) (q (ReplayFast.packedGroup 3 0x20403f8b3b014e190421780928003001c007800b000214d425a8ba10bd60f1426b8c8919210036003805f01090026003800500c6017c004800d00d2021c00c809c8027000c0058007022e17e412d808f029212dc29a80130cfa2e846464013800e1c642f583dd00750046003805900a5002607080078072000c0078009000e05ac08b827b01950036031805f00de025a004c00b000a003c001800902ea10d4003816b0196045c3418cc1001a22ac08f88b7007e2f842cd400d800a000c005800f000210d40ba81270b5e0f4466087eb041222aa004c0050006003c0038009019e02640b581170196018c0388219059a) (q (ReplayFast.packedGroup 2 0x3408b80090ac60522004c02b000d0006000800302e90016000800b000a000c21a4001800e030401c8003001e001c009816b0e32045c0048149096a0e8c00086b1007500060058003000e00342b681490a6a018c38c805f023e0004043801101721cd454f4011800e018c02f80870e3200ec03a80110156) (ReplayFast.packedGroup 0 0x18001067e0192001c0010e2a001a000c063000a002c00780010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474121 : (runProg 6 (evenMask 217) (s2474121,get4 s2474121 0) p2474121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h32 h43 h44 h52 h58 h59 h61 h64 h91 h96 h112 h113 h114 h122 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2474121 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3500,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1118 7),Z4153,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1837,Z2680⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3715,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1317 u122 122),(R u71 Z1988 71),Z2808⟩,⟨⟨(R u70 Z677 70),Z3877,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1491,Z2276,(R u57 Z2927 57)⟩,⟨⟨Z956,Z3998,Z956,Z956⟩,(R u96 Z1639 96),Z2424,Z3295⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3545,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1155 71),Z1879,Z2703⟩,⟨⟨(R Z446 u9 9),Z3763,(R Z446 u9 9),(R Z446 u9 9)⟩,Z1375,Z2038,Z2835⟩,⟨⟨(R u1 Z798 1),Z3906,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1520 96),Z2315,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z1002,Z4037,Z1002,Z1002⟩,Z1693,(R u112 Z2479 112),Z3317⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3609,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u96 Z1204 96),(R u6 Z1914 6),(R Z2750 u125 125)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3816,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,Z1430,(R u121 Z2096 121),Z2855⟩,⟨⟨Z845,Z3932,Z845,Z845⟩,(R u96 Z1569 96),(R Z2351 u48 48),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z1048,Z4061,Z1048,Z1048⟩,(R u114 Z1736 114),(R u114 Z2586 114),Z3353⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3656,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1269,(R u70 Z1949 70),Z2783⟩,⟨⟨(R u6 Z638 6),Z3840,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1460,Z2158,Z2889⟩,⟨⟨Z902,Z3970,Z902,Z902⟩,(R u96 Z1623 96),(R u112 Z2371 112),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u6 Z1077 6),Z4110,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1794 u107 107),Z2626,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3509,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1126 7),Z4157,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1848,(R u114 Z2684 114)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3721,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1321 u122 122),(R u71 Z1997 71),Z2814⟩,⟨⟨(R u71 Z721 71),Z3881,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1505 u32 32),Z2283,(R u121 Z2938 121)⟩,⟨⟨(R Z975 u52 52),Z4006,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1649 1),(R u112 Z2464 112),(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3564,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1170,Z1884,Z2713⟩,⟨⟨Z466,Z3784,Z466,Z466⟩,(R u12 Z1395 12),(R u112 Z2048 112),Z2839⟩,⟨⟨(R u1 Z806 1),Z3912,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1526,(R Z2325 u125 125),Z3083⟩,⟨⟨Z1019,Z4044,Z1019,Z1019⟩,(R Z1716 u50 50),(R u112 Z2485 112),Z3321⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3620,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 Z1223 57),(R u6 Z1921 6),Z2755⟩,⟨⟨Z612,Z3825,Z612,Z612⟩,Z1436,(R u121 Z2109 121),Z2859⟩,⟨⟨(R Z870 u50 50),Z3936,(R Z870 u50 50),(R Z870 u50 50)⟩,(R u91 Z1573 91),(R u112 Z2357 112),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z1055 u69 69),Z4081,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u43 Z1748 43),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3375⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3670,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1290,Z1958,Z2787⟩,⟨⟨(R u6 Z648 6),Z3859,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1468,(R Z2167 u122 122),Z2895⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3978,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u96 Z1627 96),Z2382,Z3255⟩,⟨⟨(R u70 Z1091 70),Z4117,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1800,Z2639,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3515,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1139 71),Z4161,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1852,(R u114 Z2688 114)⟩,⟨⟨(R u65 Z411 65),Z3737,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u91 Z1357 91),(R u71 Z2003 71),Z2819⟩,⟨⟨(R Z735 u75 75),Z3886,(R Z735 u75 75),(R Z735 u75 75)⟩,(R u96 Z1511 96),(R Z2299 u61 61),(R u121 Z3027 121)⟩,⟨⟨Z979,Z4010,Z979,Z979⟩,Z1661,(R u112 Z2468 112),(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3570,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1189 u32 32),Z1892,(R Z2724 u61 61)⟩,⟨⟨(R Z473 u76 76),Z3791,(R Z473 u76 76),(R Z473 u76 76)⟩,(R u96 (R u91 Z1406 91) 96),Z2060,Z2844⟩,⟨⟨Z814,Z3918,Z814,Z814⟩,(R (R (R Z1555 u15 15) u27 27) u32 32),Z2329,(R Z3099 u122 122)⟩,⟨⟨Z1032,Z4049,Z1032,Z1032⟩,Z1721,(R u57 Z2502 57),Z3327⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3635,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u121 Z1249 121),Z1926,Z2762⟩,⟨⟨Z619,Z3829,Z619,Z619⟩,Z1445,Z2124,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u114 Z880 114),Z3942,(R u114 Z880 114),(R u114 Z880 114)⟩,(R u91 Z1579 91),Z2361,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u6 Z1063 6),Z4087,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u43 Z1754 43),Z2610,Z3382⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3689,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1294 u58 58),(R u7 Z1968 7),(R u114 Z2792 114)⟩,⟨⟨(R u70 Z661 70),Z3863,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1478 u125 125),(R u43 (R u11 Z2185 11) 43),Z2904⟩,⟨⟨(R u91 Z933 91),Z3984,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u96 Z1631 96),(R u43 Z2399 43),(R Z3259 u125 125)⟩,⟨⟨(R u70 Z1099 70),Z4121,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1823 u44 44) u52 52),(R Z2644 u113 113),Z3470⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3522,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z1148 71),Z4165,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1866,Z2693⟩,⟨⟨(R u12 Z433 12),Z3749,(R u12 Z433 12),(R u12 Z433 12)⟩,(R u91 (R Z1371 u75 75) 91),Z2017,Z2824⟩,⟨⟨(R u112 (R u96 Z775 96) 112),Z3900,(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,Z1516,Z2306,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z992,Z4014,Z992,Z992⟩,(R u65 Z1679 65),(R u112 Z2474 112),(R u112 Z3307 112)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3596,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u96 Z1194 96),(R Z1902 u69 69),Z2730⟩,⟨⟨(R (R u12 Z553 12) u44 44),Z3805,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,(R u96 Z1414 96),(R u57 Z2072 57),Z2849⟩,⟨⟨(R u65 Z830 65),Z3928,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1564 96),Z2337,(R Z3104 u122 122)⟩,⟨⟨Z1039,Z4057,Z1039,Z1039⟩,(R u114 Z1727 114),(R Z2511 u50 50),Z3335⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3645,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 (R u91 Z1257 91) 121),(R u70 Z1941 70),(R Z2776 u50 50)⟩,⟨⟨(R Z628 u69 69),Z3833,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1453 u61 61),(R (R Z2141 u44 44) u58 58),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u114 Z889 114),Z3956,(R u114 Z889 114),(R u114 Z889 114)⟩,(R u96 Z1617 96),(R u112 Z2366 112),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z1071 6),Z4104,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1773,(R (R Z2618 u52 52) u59 59),Z3388⟩⟩,⟨⟨⟨Z315,Z3707,Z315,Z315⟩,Z1306,(R u7 Z1976 7),(R u114 Z2797 114)⟩,⟨⟨(R u70 Z670 70),Z3873,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1486,(R u112 Z2261 112),Z2909⟩,⟨⟨(R u91 Z942 91),Z3992,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u96 Z1635 96),(R u112 Z2412 112),Z3291⟩,⟨⟨Z1105,Z4136,Z1105,Z1105⟩,Z1827,(R u114 Z2676 114),Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3501,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1120 7),Z4154,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1839,Z2681⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3716,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1318 u122 122),(R u71 Z1991 71),Z2811⟩,⟨⟨(R u70 Z679 70),Z3878,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1499,Z2278,(R u57 Z2928 57)⟩,⟨⟨Z972,Z4003,Z972,Z972⟩,Z1640,(R Z2434 u107 107),(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3546,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1156 71),Z1880,Z2704⟩,⟨⟨Z453,Z3767,Z453,Z453⟩,(R u12 Z1389 12),(R u112 Z2039 112),Z2836⟩,⟨⟨(R u1 Z800 1),Z3907,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1522 96),Z2317,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z1003,Z4039,Z1003,Z1003⟩,Z1694,(R u112 Z2482 112),Z3318⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3610,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u96 Z1207 96),(R u6 Z1915 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z607,Z3817,Z607,Z607⟩,Z1431,(R u121 Z2098 121),Z2856⟩,⟨⟨Z847,Z3933,Z847,Z847⟩,(R u96 Z1570 96),(R Z2352 u48 48),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z1051 u69 69),Z4062,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1741,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3359⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3658,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,Z1274,(R u70 Z1950 70),(R u114 Z2784 114)⟩,⟨⟨(R u6 Z641 6),Z3841,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1462,Z2161,Z2890⟩,⟨⟨Z905,Z3972,Z905,Z905⟩,(R u96 Z1624 96),Z2372,Z3242⟩,⟨⟨Z1079,Z4111,Z1079,Z1079⟩,(R Z1796 u107 107),Z2627,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1127 7),Z4158,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1849,(R u114 Z2685 114)⟩,⟨⟨(R u65 Z399 65),Z3722,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u91 Z1349 91),(R u71 Z1999 71),Z2815⟩,⟨⟨(R u71 Z726 71),Z3882,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1508 96),Z2287,(R u121 Z2944 121)⟩,⟨⟨(R Z976 u52 52),Z4007,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1650 1),(R u112 Z2465 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3566,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1176,Z1886,Z2719⟩,⟨⟨(R Z468 u76 76),Z3786,(R Z468 u76 76),(R Z468 u76 76)⟩,(R u96 (R u91 Z1402 91) 96),Z2049,Z2840⟩,⟨⟨(R u1 Z808 1),Z3915,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1532,(R Z2326 u125 125),Z3086⟩,⟨⟨Z1022,Z4045,Z1022,Z1022⟩,(R Z1717 u50 50),(R u112 Z2486 112),Z3322⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3625,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u57 Z1225 57),(R u6 Z1923 6),Z2756⟩,⟨⟨Z613,Z3826,Z613,Z613⟩,Z1439,(R Z2112 u107 107),Z2862⟩,⟨⟨(R u114 Z875 114),Z3937,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1575,(R u112 Z2358 112),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z1056 u69 69),Z4084,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1749,(R (R u114 Z2593 114) u122 122),Z3376⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3675,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1291 u58 58),(R u7 Z1962 7),Z2788⟩,⟨⟨(R u6 Z650 6),Z3860,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1471,(R Z2168 u122 122),Z2896⟩,⟨⟨Z925,Z3981,Z925,Z925⟩,(R u96 Z1628 96),(R u43 Z2393 43),Z3256⟩,⟨⟨(R u70 Z1093 70),Z4118,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1820 u44 44) u52 52),(R Z2641 u113 113),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3517,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1142 71),Z4162,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1857,(R u114 Z2689 114)⟩,⟨⟨(R u65 Z412 65),Z3742,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u91 Z1366 91),(R u71 Z2004 71),Z2820⟩,⟨⟨Z739,Z3896,Z739,Z739⟩,Z1512,(R Z2302 u61 61),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z981,Z4011,Z981,Z981⟩,(R u65 Z1670 65),(R u112 Z2469 112),(R u112 Z3304 112)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3589,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1190,Z1895,(R Z2725 u61 61)⟩,⟨⟨(R u12 (R u11 Z529 11) 12),Z3792,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,(R u96 (R u91 Z1408 91) 96),Z2064,Z2845⟩,⟨⟨(R u65 Z821 65),Z3921,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 (R u91 Z1561 91) 96),Z2334,(R Z3100 u122 122)⟩,⟨⟨Z1034,Z4051,Z1034,Z1034⟩,(R u114 Z1722 114),(R u57 Z2503 57),Z3328⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3637,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u121 Z1251 121),(R u70 Z1935 70),Z2767⟩,⟨⟨Z622,Z3830,Z622,Z622⟩,(R Z1450 u61 61),Z2135,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z882,Z3946,Z882,Z882⟩,(R u96 Z1614 96),Z2362,(R Z3210 u122 122)⟩,⟨⟨(R u6 Z1065 6),Z4088,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u43 Z1760 43),Z2613,Z3384⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3690,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1295 u58 58),(R u7 Z1971 7),Z2793⟩,⟨⟨(R u70 Z664 70),Z3864,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1479 u125 125),(R u43 (R u11 Z2188 11) 43),Z2906⟩,⟨⟨(R u91 Z935 91),Z3987,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u96 Z1632 96),(R (R Z2406 u15 15) u48 48),(R Z3260 u125 125)⟩,⟨⟨(R u70 Z1100 70),Z4122,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1824 u44 44) u52 52),(R Z2646 u113 113),Z3472⟩⟩⟩,⟨⟨⟨⟨Z35,Z3524,Z35,Z35⟩,⟨(R u71 Z1150 71),Z4166,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1869,Z2698⟩,⟨⟨(R u12 Z434 12),Z3750,(R u12 Z434 12),(R u12 Z434 12)⟩,(R u91 (R Z1372 u75 75) 91),Z2023,Z2829⟩,⟨⟨(R u112 (R u96 Z781 96) 112),Z3901,(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,Z1517,Z2307,Z3052⟩,⟨⟨Z998,Z4032,Z998,Z998⟩,(R u65 Z1681 65),(R u112 Z2475 112),(R u96 Z3308 96)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3602,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1196,Z1905,Z2736⟩,⟨⟨Z580,Z3806,Z580,Z580⟩,(R u96 Z1419 96),(R u57 (R u43 Z2076 43) 57),Z2850⟩,⟨⟨(R u65 Z832 65),Z3929,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 (R u91 Z1565 91) 96),Z2339,Z3158⟩,⟨⟨Z1041,Z4058,Z1041,Z1041⟩,Z1730,(R u114 Z2579 114),Z3337⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3652,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u121 (R u91 Z1258 91) 121),(R u70 Z1944 70),(R u114 Z2780 114)⟩,⟨⟨(R Z630 u69 69),Z3835,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1455,(R (R Z2143 u44 44) u58 58),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z892,Z3958,Z892,Z892⟩,(R u96 Z1618 96),(R u112 Z2367 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z1073 6),Z4107,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1775,(R (R Z2619 u52 52) u59 59),Z3390⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3708,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1307,(R u7 Z1977 7),Z2803⟩,⟨⟨(R u70 Z673 70),Z3874,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1487,Z2263,Z2910⟩,⟨⟨Z947,Z3993,Z947,Z947⟩,(R u96 Z1636 96),(R u112 Z2416 112),Z3292⟩,⟨⟨Z1110,Z4137,Z1110,Z1110⟩,Z1828,(R u114 Z2677 114),Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3505,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u7 Z1122 7),Z4155,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1842,Z2682⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3718,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1319 u122 122),(R u71 Z1993 71),Z2812⟩,⟨⟨Z682,Z3879,Z682,Z682⟩,Z1500,Z2280,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z973 u52 52),Z4004,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1644 1),(R u112 Z2462 112),(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3550,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1158,Z1881,Z2707⟩,⟨⟨Z454,Z3773,Z454,Z454⟩,Z1390,Z2043,Z2837⟩,⟨⟨(R u1 Z802 1),Z3908,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1523 96),Z2320,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z1004,Z4042,Z1004,Z1004⟩,Z1695,(R u112 Z2483 112),Z3319⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3611,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1212,(R u6 Z1918 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z609,Z3823,Z609,Z609⟩,Z1433,(R u121 Z2100 121),Z2857⟩,⟨⟨Z856,Z3934,Z856,Z856⟩,(R u91 Z1571 91),(R Z2353 u48 48),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z1053 u69 69),Z4078,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1746,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3372⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3661,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1277,(R u70 Z1951 70),(R u114 Z2785 114)⟩,⟨⟨(R u6 Z642 6),Z3854,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1465,(R Z2164 u122 122),Z2891⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3974,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u96 Z1625 96),Z2374,Z3246⟩,⟨⟨(R u70 Z1086 70),Z4112,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1798 u107 107),Z2629,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1129 7),Z4159,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1850,(R u114 Z2686 114)⟩,⟨⟨(R u65 Z402 65),Z3733,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u91 Z1350 91),(R u71 Z2000 71),Z2817⟩,⟨⟨(R u71 Z727 71),Z3883,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1509 96),Z2289,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125)⟩,⟨⟨(R Z977 u52 52),Z4008,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1653 1),(R u112 Z2466 112),Z3301⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3568,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1184 u32 32),Z1889,(R Z2721 u61 61)⟩,⟨⟨(R Z469 u76 76),Z3787,(R Z469 u76 76),(R Z469 u76 76)⟩,(R u91 Z1403 91),(R u112 Z2051 112),Z2841⟩,⟨⟨(R u1 Z809 1),Z3916,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1534,(R Z2327 u125 125),Z3095⟩,⟨⟨(R Z1025 u5 5),Z4046,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1718 u50 50),(R u112 Z2487 112),Z3323⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3632,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 Z1234 57),(R u6 Z1924 6),Z2757⟩,⟨⟨Z616,Z3827,Z616,Z616⟩,Z1440,Z2117,Z2863⟩,⟨⟨Z876,Z3938,Z876,Z876⟩,Z1576,(R u112 Z2359 112),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z1057,Z4085,Z1057,Z1057⟩,(R u43 Z1751 43),Z2594,Z3378⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3680,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1292 u58 58),(R u7 Z1965 7),(R u114 Z2790 114)⟩,⟨⟨(R u6 Z651 6),Z3861,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1476 u125 125),(R Z2169 u122 122),Z2898⟩,⟨⟨(R u91 Z926 91),Z3982,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u96 Z1629 96),(R u43 Z2394 43),Z3257⟩,⟨⟨(R u70 Z1095 70),Z4119,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1821 u44 44),(R Z2642 u113 113),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3519,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1144 71),Z4163,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1860,Z2691⟩,⟨⟨(R Z417 u75 75),Z3743,(R Z417 u75 75),(R Z417 u75 75)⟩,(R u91 (R Z1369 u75 75) 91),Z2005,Z2821⟩,⟨⟨(R (R (R Z763 u15 15) u32 32) u48 48),Z3898,(R (R (R Z763 u15 15) u32 32) u48 48),(R (R (R Z763 u15 15) u32 32) u48 48)⟩,Z1513,Z2303,(R u121 Z3036 121)⟩,⟨⟨Z984,Z4012,Z984,Z984⟩,(R u65 Z1673 65),(R u112 Z2470 112),(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3591,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u96 Z1191 96),(R Z1900 u69 69),(R Z2726 u61 61)⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z3801,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,(R u91 Z1410 91),(R u57 (R u43 Z2067 43) 57),Z2846⟩,⟨⟨(R u65 Z824 65),Z3922,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1562 96),Z2335,(R Z3101 u122 122)⟩,⟨⟨Z1035,Z4052,Z1035,Z1035⟩,Z1724,(R u57 Z2505 57),Z3331⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3639,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1252 121),(R u70 Z1938 70),Z2768⟩,⟨⟨Z625,Z3831,Z625,Z625⟩,(R Z1451 u61 61),(R (R Z2138 u44 44) u58 58),(R Z2882 u52 52)⟩,⟨⟨(R u114 Z884 114),Z3948,(R u114 Z884 114),(R u114 Z884 114)⟩,(R u96 Z1615 96),Z2363,Z3211⟩,⟨⟨(R u6 Z1067 6),Z4089,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u43 Z1763 43),(R (R Z2615 u52 52) u59 59),Z3385⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3694,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1296,(R u7 Z1973 7),Z2794⟩,⟨⟨(R u70 Z667 70),Z3866,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1480 u125 125),(R (R (R u43 Z2191 43) u44 44) u59 59),Z2907⟩,⟨⟨Z937,Z3988,Z937,Z937⟩,(R u96 Z1633 96),(R u112 Z2410 112),(R Z3261 u125 125)⟩,⟨⟨(R u70 Z1102 70),Z4134,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1825 u44 44) u52 52),(R u114 Z2674 114),Z3475⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3525,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u71 Z1152 71),Z4167,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1874 u5 5),Z2700⟩,⟨⟨(R u12 Z437 12),Z3756,(R u12 Z437 12),(R u12 Z437 12)⟩,(R u91 (R Z1373 u75 75) 91),(R Z2033 u48 48),Z2833⟩,⟨⟨Z792,Z3902,Z792,Z792⟩,(R u96 Z1518 96),Z2311,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z999,Z4034,Z999,Z999⟩,(R u65 Z1684 65),(R u112 Z2476 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3606,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u96 Z1198 96),(R u6 Z1909 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z590,Z3810,Z590,Z590⟩,Z1428,(R u57 (R u43 Z2078 43) 57),Z2853⟩,⟨⟨(R u65 Z835 65),Z3930,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 (R u91 Z1566 91) 96),Z2346,Z3178⟩,⟨⟨Z1043,Z4059,Z1043,Z1043⟩,(R u114 Z1731 114),(R u114 Z2580 114),Z3339⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3653,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u121 Z1260 121),(R u70 Z1946 70),Z2781⟩,⟨⟨(R Z631 u69 69),Z3837,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1457,Z2145,Z2887⟩,⟨⟨Z898,Z3962,Z898,Z898⟩,(R u96 Z1621 96),(R u112 Z2368 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z1074 6),Z4108,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1778,(R Z2620 u59 59),Z3415⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3710,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1309,(R u7 Z1978 7),Z2806⟩,⟨⟨(R u70 Z674 70),Z3875,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1488,(R u112 Z2266 112),Z2911⟩,⟨⟨Z951,Z3994,Z951,Z951⟩,(R u96 Z1637 96),(R u112 Z2418 112),(R u112 Z3293 112)⟩,⟨⟨(R u7 Z1113 7),Z4138,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1833,Z2678,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3508,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1124 7),Z4156,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1847,Z2683⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3719,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1320 u122 122),(R u71 Z1994 71),Z2813⟩,⟨⟨(R u71 Z714 71),Z3880,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1502 u32 32),Z2281,(R u121 Z2937 121)⟩,⟨⟨(R Z974 u52 52),Z4005,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u1 Z1647 1),(R u112 Z2463 112),(R u112 Z3298 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3563,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1163,Z1883,Z2712⟩,⟨⟨Z457,Z3774,Z457,Z457⟩,(R u12 Z1391 12),(R u112 Z2045 112),Z2838⟩,⟨⟨(R u1 Z804 1),Z3911,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1525,(R Z2323 u125 125),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z1013,Z4043,Z1013,Z1013⟩,Z1704,(R u112 Z2484 112),Z3320⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3613,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1216,(R u6 Z1920 6),Z2753⟩,⟨⟨Z610,Z3824,Z610,Z610⟩,Z1434,(R u121 Z2107 121),Z2858⟩,⟨⟨(R Z868 u50 50),Z3935,(R Z868 u50 50),(R Z868 u50 50)⟩,(R u91 Z1572 91),(R u112 Z2356 112),Z3204⟩,⟨⟨(R Z1054 u69 69),Z4079,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1747,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3373⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3663,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1286,Z1952,(R u114 Z2786 114)⟩,⟨⟨(R u6 Z647 6),Z3858,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1466,(R Z2166 u122 122),Z2892⟩,⟨⟨(R (R Z922 u3 3) u27 27),Z3976,(R (R Z922 u3 3) u27 27),(R (R Z922 u3 3) u27 27)⟩,(R u96 Z1626 96),Z2380,Z3254⟩,⟨⟨(R u70 Z1089 70),Z4114,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1799,Z2630,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3514,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1130 7),Z4160,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1851,(R u114 Z2687 114)⟩,⟨⟨(R u65 Z403 65),Z3735,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u91 Z1355 91),(R u71 Z2002 71),Z2818⟩,⟨⟨(R u71 Z732 71),Z3884,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1510 96),(R Z2297 u61 61),(R u121 Z3026 121)⟩,⟨⟨Z978,Z4009,Z978,Z978⟩,(R u1 Z1656 1),(R u112 Z2467 112),(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3569,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1187 u32 32),Z1890,(R Z2722 u61 61)⟩,⟨⟨(R Z471 u76 76),Z3789,(R Z471 u76 76),(R Z471 u76 76)⟩,(R u91 Z1405 91),(R u112 Z2054 112),Z2843⟩,⟨⟨(R u1 Z811 1),Z3917,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1549,(R Z2328 u125 125),Z3098⟩,⟨⟨(R Z1027 u5 5),Z4047,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1720,(R u57 Z2499 57),Z3324⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3633,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u121 (R u91 Z1246 91) 121),(R u6 Z1925 6),Z2761⟩,⟨⟨Z618,Z3828,Z618,Z618⟩,Z1442,Z2122,Z2875⟩,⟨⟨(R u114 Z878 114),Z3941,(R u114 Z878 114),(R u114 Z878 114)⟩,(R u91 Z1578 91),Z2360,(R Z3208 u125 125)⟩,⟨⟨(R u6 Z1060 6),Z4086,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1752,Z2606,Z3380⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3684,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1293 u58 58),(R u7 Z1967 7),(R u114 Z2791 114)⟩,⟨⟨(R u6 Z653 6),Z3862,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1477 u125 125),(R u43 Z2181 43),Z2901⟩,⟨⟨(R u91 Z929 91),Z3983,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u96 Z1630 96),Z2396,(R Z3258 u125 125)⟩,⟨⟨(R u70 Z1097 70),Z4120,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1822 u52 52),(R Z2643 u113 113),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3521,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1146 71),Z4164,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1863,Z2692⟩,⟨⟨Z421,Z3746,Z421,Z421⟩,(R u91 Z1370 91),Z2011,Z2823⟩,⟨⟨(R u112 Z769 112),Z3899,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1514,Z2304,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z986,Z4013,Z986,Z986⟩,(R u65 Z1675 65),(R u112 Z2473 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3593,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1193,(R Z1901 u69 69),Z2729⟩,⟨⟨(R u12 (R u11 Z533 11) 12),Z3803,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,(R u96 Z1412 96),(R u57 Z2070 57),Z2847⟩,⟨⟨(R u65 Z826 65),Z3927,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1563 96),Z2336,(R Z3102 u122 122)⟩,⟨⟨Z1037,Z4054,Z1037,Z1037⟩,(R u114 Z1725 114),(R u57 Z2506 57),Z3333⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3641,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 (R u91 Z1255 91) 121),(R u70 Z1940 70),(R Z2775 u50 50)⟩,⟨⟨(R Z627 u69 69),Z3832,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1452 u61 61),(R (R Z2140 u44 44) u58 58),(R Z2883 u64 64)⟩,⟨⟨(R u114 Z886 114),Z3952,(R u114 Z886 114),(R u114 Z886 114)⟩,(R u96 Z1616 96),Z2365,Z3231⟩,⟨⟨(R u6 Z1069 6),Z4102,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1769 u3 3),(R (R Z2616 u52 52) u59 59),Z3386⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3696,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1297,(R u7 Z1974 7),(R u114 Z2796 114)⟩,⟨⟨(R u70 Z668 70),Z3868,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1481,(R u112 Z2260 112),Z2908⟩,⟨⟨(R u91 Z939 91),Z3991,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u96 Z1634 96),(R u112 Z2411 112),(R Z3263 u125 125)⟩,⟨⟨(R u70 Z1103 70),Z4135,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1826,(R u114 Z2675 114),Z3479⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3534,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1153 71),(R Z1875 u5 5),Z2701⟩,⟨⟨Z440,Z3757,Z440,Z440⟩,(R u91 (R Z1374 u75 75) 91),(R Z2035 u48 48),Z2834⟩,⟨⟨(R u1 Z795 1),Z3905,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1519 96),Z2313,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z1000,Z4036,Z1000,Z1000⟩,(R Z1687 u113 113),(R u112 Z2478 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3608,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u96 Z1200 96),(R u6 Z1912 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3813,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,Z1429,(R u57 Z2081 57),Z2854⟩,⟨⟨(R Z840 u113 113),Z3931,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u96 (R u91 Z1567 91) 96),Z2348,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z1045,Z4060,Z1045,Z1045⟩,(R u114 Z1733 114),(R u114 Z2583 114),Z3341⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3654,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u121 Z1261 121),(R u70 Z1947 70),Z2782⟩,⟨⟨Z633,Z3839,Z633,Z633⟩,Z1459,Z2154,Z2888⟩,⟨⟨Z899,Z3968,Z899,Z899⟩,(R u96 Z1622 96),(R u112 Z2369 112),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u6 Z1076 6),Z4109,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1784,Z2625,Z3433⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3713,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1312,Z1979,Z2807⟩,⟨⟨(R u70 Z676 70),Z3876,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1490,(R (R Z2273 u76 76) u107 107),(R u57 Z2926 57)⟩,⟨⟨Z954,Z3997,Z954,Z954⟩,(R u96 Z1638 96),Z2422,(R u96 Z3294 96)⟩,⟨⟨(R u7 Z1116 7),Z4139,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1836,Z2679,Z3498⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474121 ok2474121)
