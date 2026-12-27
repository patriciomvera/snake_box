import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1187973) (lf 155653) (lf 155653)) (lf 127005875364007) (lf 141300197728441) (lf 132506789404901)) (node (node (lf 1433735) (lf 16644104312) (lf 1433735) (lf 1433735)) (lf 15906218149) (lf 3837319128084159954952) (lf 140203907735759)) (node (node (lf 3246879176145877778452) (lf 12215287862) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 34638307581975) (lf 132506252353737) (lf 8188166204)) (node (node (lf 106113677910173) (lf 15302606948) (lf 106113677910173) (lf 106113677910173)) (lf 103916399665325) (lf 123709555343520) (lf 3244321))) (node (node (node (lf 73733) (lf 14362386518) (lf 73733) (lf 73733)) (lf 3837174995301750325256) (lf 13624713411) (lf 9150666052579048063144)) (node (node (lf 1543675923) (lf 13422960712) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 113813212455107) (lf 508967238281003088)) (node (node (lf 7969714099905612644488) (lf 117659958689846) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558569) (lf 47834326425623) (lf 141304358969537)) (node (node (lf 2886000675) (lf 139653278580836) (lf 2886000675) (lf 2886000675)) (lf 69823350956063) (lf 486445941139456068) (lf 3162419))) (node (node (node (lf 1630343) (lf 17046741118) (lf 1630343) (lf 1630343)) (lf 8560118009301034123400) (lf 47833655337027) (lf 7584194605)) (node (node (lf 99516339658901) (lf 16644186232) (lf 99516339658901) (lf 99516339658901)) (lf 91880723694654925561987088) (lf 14027432133) (lf 141303419314353)) (node (node (lf 120409073868947) (lf 15704997946) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719513) (lf 66526426882121) (lf 3252619)) (node (lf 99517145063587) (lf 140200686117047) (lf 468430992672604198) (lf 3162439))) (node (node (node (lf 1679493) (lf 13422362631) (lf 1679493) (lf 1679493)) (lf 3020251173) (lf 118211393151171) (lf 62129856897103)) (node (node (lf 118207768879251) (lf 136349643374616) (lf 118207768879251) (lf 118207768879251)) (lf 3959873587) (lf 16040714443) (lf 1876149)) (node (node (lf 6375596059) (lf 15034024008) (lf 6375596059) (lf 6375596059)) (lf 4501284809600976371738) (lf 1117015867454570696) (lf 3211535)) (node (lf 56628540153895) (lf 35738222010417) (lf 57731273498665) (lf 3309933)))) (node (node (node (node (lf 9518817198302440767492) (lf 11275378728) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486322024707295297670) (lf 141300197630113) (lf 132506789404873)) (node (node (lf 1695919) (lf 10201735192) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 128107668906183) (lf 131407411994799)) (node (node (lf 88520954929301) (lf 14362771542) (lf 88520954929301) (lf 88520954929301)) (lf 279253966913847318) (lf 8855446076609906933904) (lf 69827176546366)) (node (node (lf 123708011454623) (lf 16644784248) (lf 123708011454623) (lf 123708011454623)) (lf 864795044787683500) (lf 1153045214162190496) (lf 3227941))) (node (node (node (lf 1122437) (lf 1835141) (lf 1122437) (lf 1122437)) (lf 97318121824393) (lf 4899512387) (lf 131407546245323)) (node (node (lf 5570224147) (lf 1786001) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 129206375243971) (lf 508966138500743216)) (node (node (lf 7969822190145161560200) (lf 126456051843126) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136297) (lf 396364601467912214) (lf 141303956250849)) (node (node (lf 6644129827) (lf 139653412798566) (lf 6644129827) (lf 6644129827)) (lf 69823216705583) (lf 486445941139210276) (lf 3211577))) (node (node (node (lf 79791760533807327459983364) (lf 1187975) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102816082665643) (lf 56630687899719) (lf 132507057873101)) (node (node (lf 30238247673875) (lf 12080840728) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783085) (lf 1695823) (lf 9445818464107209818288)) (node (node (lf 10537361557) (lf 109964048269376) (lf 10537361557) (lf 10537361557)) (lf 106115288703129) (lf 8120901657) (lf 3350935)) (node (lf 99517413531813) (lf 105015911309471) (lf 128108608413863) (lf 3162443))) (node (node (node (lf 918828892453732484) (lf 1785991) (lf 918828892453732484) (lf 918828892453732484)) (lf 4094042157) (lf 7896134315035445444742) (lf 69826438291535)) (node (node (lf 100615985488019) (lf 102265856147496) (lf 100615985488019) (lf 100615985488019)) (lf 3959840787) (lf 62127843434569) (lf 17249018073)) (node (node (lf 10805829787) (lf 131954818023496) (lf 10805829787) (lf 10805829787)) (lf 104466222637226) (lf 1794250) (lf 3326223)) (node (lf 88858040197222780681601030) (lf 292768064666468384) (lf 66527500755017) (lf 3309935)))) (node (node (node (node (lf 1204359) (lf 12214902838) (lf 1204359) (lf 1204359)) (lf 26940786663433) (lf 9445602264933595480224) (lf 128108608430249)) (node (node (lf 270353) (lf 1474705) (lf 270353) (lf 270353)) (lf 4228243499) (lf 8560262142083443769540) (lf 140203773452463)) (node (node (lf 88520954929289) (lf 15436513382) (lf 88520954929289) (lf 88520954929289)) (lf 101717107859607) (lf 5839151171) (lf 17181958382)) (node (node (lf 123708011454617) (lf 1917152) (lf 123708011454617) (lf 123708011454617)) (lf 1564735) (lf 6913024067) (lf 3227943))) (node (node (node (lf 1105927) (lf 15436128358) (lf 1105927) (lf 1105927)) (lf 97318121808009) (lf 11953940559313576148996) (lf 130857723322570)) (node (node (lf 10403111059) (lf 15302008932) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 129207314800843) (lf 141303419363561)) (node (node (lf 102815008792731) (lf 139650191573046) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023577) (lf 14497276054) (lf 1157564758855909568)) (node (node (lf 93469629776035) (lf 136355548954736) (lf 93469629776035) (lf 93469629776035)) (lf 96111964126363120197550110) (lf 15906676901) (lf 3162431))) (node (node (node (lf 7379382255801213173892) (lf 1474567) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129205167038635) (lf 98530627489893313900199942) (lf 132507057823949)) (node (node (lf 47832447000599) (lf 109961363914776) (lf 47832447000599) (lf 47832447000599)) (lf 106114751766697) (lf 7449731147) (lf 1007699)) (node (node (lf 12684861589) (lf 125357211287616) (lf 12684861589) (lf 12684861589)) (lf 136902151184537) (lf 123709622509721) (lf 3326217)) (node (lf 8412526040113556504708) (lf 140200551833775) (lf 1071984270166769830) (lf 3211601))) (node (node (node (lf 385055) (lf 15301927012) (lf 385055) (lf 385055)) (lf 7315365933) (lf 1646665) (lf 13503584176538181550126)) (node (node (lf 6715326495144419672198) (lf 14631108648) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103915996881045) (lf 114912858317001) (lf 1153058409375531192)) (node (node (lf 12819095707) (lf 15034138710) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 14698496154) (lf 3162391)) (node (lf 100616656707747) (lf 106115691421873) (lf 62129454227529) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 12885991488) (lf 1597587) (lf 1597587)) (lf 26940786647049) (lf 5570601027) (lf 136905372803273)) (node (node (lf 1319057) (lf 12483436602) (lf 1319057) (lf 1319057)) (lf 7449600047) (lf 8560262142083443769480) (lf 1974385)) (node (node (lf 119307817394325) (lf 17047126142) (lf 119307817394325) (lf 119307817394325)) (lf 101167352037526) (lf 565269) (lf 140754603065534)) (node (node (lf 2617548835) (lf 126459138850916) (lf 2617548835) (lf 2617548835)) (lf 35738356211759) (lf 59930162520101) (lf 3309867))) (node (node (node (lf 581639) (lf 16107217008) (lf 581639) (lf 581639)) (lf 6789194545579406164104) (lf 1026930679425286276) (lf 130857655943338)) (node (node (lf 1243006692703223812) (lf 1917073) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 35737416605737) (lf 1053962173398221003) (lf 132507057856721)) (node (node (lf 120409073885339) (lf 14631256122) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974313) (lf 1777753) (lf 3187075)) (node (lf 55528357437477) (lf 106115691405471) (lf 56631493189671) (lf 3178821))) (node (node (node (lf 1417361) (lf 12482723847) (lf 1417361) (lf 1417361)) (lf 129205167022243) (lf 127007083520195) (lf 1067481769849749676)) (node (node (lf 84023517438318590189256710) (lf 125354526933016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7084346957107568115856) (lf 14027448523) (lf 679987)) (node (node (lf 2214846487) (lf 136352327729216) (lf 2214846487) (lf 2214846487)) (lf 4501284810151336230954) (lf 136904298930377) (lf 3260685)) (node (lf 30239321546787) (lf 9371810785588483047582) (lf 1908841) (lf 3211615))) (node (node (node (lf 1302673) (lf 1917063) (lf 1302673) (lf 1302673)) (lf 15906218155) (lf 3837319128084159971396) (lf 132507192090799)) (node (node (lf 18143619768341) (lf 15704850472) (lf 18143619768341) (lf 18143619768341)) (lf 1499191) (lf 132506252353743) (lf 1007725)) (node (node (lf 35736342749209) (lf 131955757547606) (lf 35736342749209) (lf 35736342749209)) (lf 1423172670715281452) (lf 1576329145188204574) (lf 3195163)) (node (lf 127005875314855) (lf 141300197744825) (lf 57731139051561) (lf 1106053))))) (node (node (node (node (node (lf 286739) (lf 10200743941) (lf 286739) (lf 286739)) (lf 6715398561535624495238) (lf 106115557105825) (lf 128108608659657)) (node (node (lf 1695879) (lf 17046683655) (lf 1695879) (lf 1695879)) (lf 15906349229) (lf 128106595147973) (lf 140203907735727)) (node (node (lf 3246879172297385738248) (lf 12483723322) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 279253966913945638) (lf 8265082710607389065360) (lf 2089087)) (node (node (lf 123705863954589) (lf 15436824678) (lf 123705863954589) (lf 123705863954589)) (lf 103916399665309) (lf 140752589619360) (lf 3277089))) (node (node (node (lf 172037) (lf 1785861) (lf 172037) (lf 172037)) (lf 3837174995301750308872) (lf 13624729795) (lf 9150634525732254580904)) (node (node (lf 3422724115) (lf 14362001425) (lf 3422724115) (lf 3422724115)) (lf 11745452199) (lf 120410416455883) (lf 508967238281003056)) (node (node (lf 7969822190145161576596) (lf 14631223350) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558553) (lf 52232641372183) (lf 141304358904033)) (node (node (lf 3422871587) (lf 15705358438) (lf 3422871587) (lf 3422871587)) (lf 34638576148527) (lf 486445941139456036) (lf 3227955))) (node (node (node (lf 1122313) (lf 139271) (lf 1122313) (lf 1122313)) (lf 8560118009301034107016) (lf 56629748359235) (lf 7315693613)) (node (node (lf 702645114753925252) (lf 17046683665) (lf 702645114753925252) (lf 702645114753925252)) (lf 91882494582086001678942224) (lf 15906513101) (lf 9445818464107210014928)) (node (node (lf 837756402579759250) (lf 131953878499386) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184567) (lf 66526426882073) (lf 3260675)) (node (lf 125905424130211) (lf 140200686117039) (lf 495453140528185382) (lf 3211591))) (node (node (node (lf 1417373) (lf 13422878792) (lf 1417373) (lf 1417373)) (lf 4094009387) (lf 127007486173379) (lf 62129856897071)) (node (node (lf 100615985504407) (lf 139648178307096) (lf 100615985504407) (lf 100615985504407)) (lf 3691405347) (lf 16040714439) (lf 16644866228)) (node (node (lf 4228112407) (lf 125357748158536) (lf 4228112407) (lf 4228112407)) (lf 105016045559979) (lf 1117015867454570648) (lf 3244303)) (node (lf 56628003266595) (lf 35738221944865) (lf 66528037642343) (lf 3162479)))) (node (node (node (node (lf 1204357) (lf 1474565) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 7121298999747529801888) (lf 132506789404841)) (node (node (lf 927837191354318982) (lf 11274616849) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 128107132035269) (lf 140203773485263)) (node (node (lf 84122774184073) (lf 1786036) (lf 84122774184073) (lf 84122774184073)) (lf 279253416822489110) (lf 712787) (lf 69827176415294)) (node (node (lf 106113677893785) (lf 17047437438) (lf 106113677893785) (lf 106113677893785)) (lf 864795044787683484) (lf 6913040483) (lf 3309861))) (node (node (node (lf 1220741) (lf 15301640197) (lf 1220741) (lf 1220741)) (lf 128104984289447) (lf 55530236715075) (lf 131407546245291)) (node (node (lf 3025491222364862709779) (lf 1835025) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16040452263) (lf 129207314784459) (lf 132507192107241)) (node (node (lf 1269787) (lf 15704965174) (lf 1269787) (lf 1269787)) (lf 66524279136281) (lf 423386749323493398) (lf 141303956119745)) (node (node (lf 11208532131) (lf 16108044400) (lf 11208532131) (lf 11208532131)) (lf 69823216705567) (lf 15906709733) (lf 3309881))) (node (node (node (lf 79791760605864921497911300) (lf 10201653272) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129204361732267) (lf 56630151012419) (lf 132507057873069)) (node (node (lf 47830433718291) (lf 100065759117336) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783081) (lf 5436465223) (lf 9445818464106941382832)) (node (node (lf 12684861595) (lf 117660629778496) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 66526426767385) (lf 3178761)) (node (lf 125906229469349) (lf 140200551866551) (lf 131407143297191) (lf 3195211))) (node (node (node (lf 253969) (lf 1835015) (lf 253969) (lf 253969)) (lf 7315267629) (lf 8486430125394151096454) (lf 69826438291503)) (node (node (lf 118208171532435) (lf 105564391079976) (lf 118208171532435) (lf 118208171532435)) (lf 11289668611578869858322) (lf 1513254010252492816) (lf 17249018041)) (node (node (lf 10805829783) (lf 136352864600136) (lf 10805829783) (lf 10805829783)) (lf 104466222637210) (lf 14698496154) (lf 3178773)) (node (lf 88859811084653856798556166) (lf 292768064398032928) (lf 66527500754985) (lf 3342703)))) (node (node (node (node (lf 1335431) (lf 12482723845) (lf 1335431) (lf 1335431)) (lf 57727649128487) (lf 9445602264933327044768) (lf 132506789388489)) (node (node (lf 401425) (lf 12214255633) (lf 401425) (lf 401425)) (lf 7449468971) (lf 7969930299079227113608) (lf 9372026984762365821102)) (node (node (lf 119307817394327) (lf 1917108) (lf 119307817394327) (lf 119307817394327)) (lf 105015642742935) (lf 5839151123) (lf 140754603065534)) (node (node (lf 7084274890716363292816) (lf 16107962480) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356244535) (lf 6913024035) (lf 3309863))) (node (node (node (lf 73735) (lf 1916933) (lf 73735) (lf 73735)) (lf 128104984289445) (lf 112713432342723) (lf 130857723322538)) (node (node (lf 84672462880915) (lf 15435874321) (lf 84672462880915) (lf 84672462880915)) (lf 35737416622121) (lf 129207314768067) (lf 132507192074417)) (node (node (lf 120407194837147) (lf 105565599039546) (lf 120407194837147) (lf 120407194837147)) (lf 66524279021593) (lf 118761685827734) (lf 1157564758855778496)) (node (node (lf 1351717) (lf 139654083887216) (lf 1351717) (lf 1351717)) (lf 96114251522628260181950494) (lf 15369543845) (lf 3277119))) (node (node (node (lf 7379454313395251101828) (lf 1474695) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 102816082649251) (lf 98531217785703672605851654) (lf 132507057823917)) (node (node (lf 47832446984211) (lf 117657945423896) (lf 47832446984211) (lf 47832446984211)) (lf 132503030833321) (lf 6375989319) (lf 1007667)) (node (node (lf 846764701413228692) (lf 126456722931776) (lf 846764701413228692) (lf 846764701413228692)) (lf 9150449853405433495704) (lf 136903762043081) (lf 3178765)) (node (lf 8412526040113757855876) (lf 140200551833759) (lf 127558852591782) (lf 3244369))) (node (node (node (lf 647199) (lf 15435874311) (lf 647199) (lf 647199)) (lf 11879686315) (lf 44535120453701) (lf 132507192090855)) (node (node (lf 7895918115861830975622) (lf 15033761832) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12685058213) (lf 132505178595533) (lf 1040507)) (node (node (lf 12819095703) (lf 125358687682646) (lf 12819095703) (lf 12819095703)) (lf 4362575931) (lf 69825364418639) (lf 3227927)) (node (lf 127004935774371) (lf 106115691421857) (lf 62129454227497) (lf 57349)))) (node (node (node (node (lf 1597603) (lf 13422362629) (lf 1597603) (lf 1597603)) (lf 57727649128457) (lf 6644342851) (lf 132506789159081)) (node (node (lf 1450129) (lf 12885426193) (lf 1450129) (lf 1450129)) (lf 11879702699) (lf 8560262142083443753096) (lf 62129856946257)) (node (node (lf 119307280490633) (lf 102266795671606) (lf 119307280490633) (lf 119307280490633)) (lf 855785096552431766) (lf 48384015106068) (lf 17114710206)) (node (node (lf 2885984291) (lf 15705342052) (lf 2885984291) (lf 2885984291)) (lf 35738356211743) (lf 55531981545509) (lf 3178801))) (node (node (node (lf 1122439) (lf 16643981317) (lf 1122439) (lf 1122439)) (lf 8560118009301034123428) (lf 1026932878448541828) (lf 1941613)) (node (node (lf 86321931657363) (lf 16107044881) (lf 86321931657363) (lf 86321931657363)) (lf 62125695672361) (lf 14027432139) (lf 132507057856689)) (node (node (lf 102815008776339) (lf 15033909306) (lf 102815008776339) (lf 102815008776339)) (lf 101717107974297) (lf 5973401673) (lf 3195139)) (node (lf 10773096719422698307588) (lf 140200686117051) (lf 61029808136231) (lf 3195205))) (node (node (node (lf 1679505) (lf 12483354682) (lf 1679505) (lf 1679505)) (lf 837765199746654370) (lf 118211393167559) (lf 1080994217999302828)) (node (node (lf 84023517546408279781031942) (lf 126454038577176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8855234388183685070992) (lf 14027448519) (lf 67076786634802)) (node (node (lf 4228128799) (lf 139650862661696) (lf 4228128799) (lf 4228128799)) (lf 4501284810151336230938) (lf 123709622395033) (lf 3293453)) (node (lf 56627600613411) (lf 9371806279240076607646) (lf 62129454243941) (lf 3244383))) (node (node (node (lf 1433745) (lf 16107044871) (lf 1433745) (lf 1433745)) (lf 11879686309) (lf 3246987285079943315464) (lf 140203907735783)) (node (node (lf 18143619768329) (lf 131952670539816) (lf 18143619768329) (lf 18143619768329)) (lf 34638307680295) (lf 123709085556937) (lf 8255283261)) (node (node (lf 1297054836638023696) (lf 136353804124246) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 106115557187765) (lf 141302345441489) (lf 3277083)) (node (lf 100617059360931) (lf 106115691323553) (lf 66528037642313) (lf 139269))))) (node (node (node (node (node (lf 548883) (lf 10201636888) (lf 548883) (lf 548883)) (lf 8486285992611741450374) (lf 141300197728433) (lf 128108608659625)) (node (node (lf 1433759) (lf 17046757502) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 128107132035271) (lf 140203773485287)) (node (node (lf 3246879176145877778440) (lf 12886376512) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 279253966913945622) (lf 8855378520966094717072) (lf 69826438225983)) (node (node (lf 106113677910169) (lf 1917146) (lf 106113677910169) (lf 106113677910169)) (lf 106115557138605) (lf 140752589553824) (lf 3178789))) (node (node (node (lf 303109) (lf 1785989) (lf 303109) (lf 303109)) (lf 97318121824421) (lf 111063963566275) (lf 9150666052579047833768)) (node (node (lf 1812127763) (lf 14362484822) (lf 1812127763) (lf 1812127763)) (lf 12819226795) (lf 129206509478091) (lf 508967238280806448)) (node (node (lf 7969822186296669536392) (lf 15033876534) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023607) (lf 423386749323591750) (lf 141304358904001)) (node (node (lf 6644097059) (lf 131956831289446) (lf 6644097059) (lf 6644097059)) (lf 34638576148511) (lf 468429893160960036) (lf 3277107))) (node (node (node (lf 40134926082057) (lf 1187847) (lf 40134926082057) (lf 40134926082057)) (lf 1400875) (lf 47834058006599) (lf 1639371844329701420)) (node (node (lf 810733704834072708) (lf 17046839422) (lf 810733704834072708) (lf 810733704834072708)) (lf 91882494649641645491191824) (lf 15906480325) (lf 9445818464107210014896)) (node (node (lf 981871590655615122) (lf 136351925076026) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107875993) (lf 8120901705) (lf 3285391)) (node (lf 99517413499043) (lf 140200686117023) (lf 131407277777095) (lf 3227975))) (node (node (node (lf 1679517) (lf 14362001415) (lf 1679517) (lf 1679517)) (lf 7315234859) (lf 127008023044291) (lf 69826572574799)) (node (node (lf 118208171548823) (lf 12080971816) (lf 118208171548823) (lf 118208171548823)) (lf 3691405331) (lf 1071971074416656582) (lf 2039929)) (node (node (lf 6375596055) (lf 126457259802696) (lf 6375596055) (lf 6375596055)) (lf 103916399583387) (lf 1117012018962432152) (lf 3260687)) (node (lf 56628540137507) (lf 292768064666533936) (lf 62129454243913) (lf 3211631)))) (node (node (node (node (lf 1335429) (lf 1474693) (lf 1335429) (lf 1335429)) (lf 26940786663461) (lf 9445602264933595545776) (lf 136904835915977)) (node (node (lf 1187857) (lf 11275477032) (lf 1187857) (lf 1187857)) (lf 4228259887) (lf 128107668906181) (lf 140203773485231)) (node (node (lf 101715094462613) (lf 1835188) (lf 101715094462613) (lf 101715094462613)) (lf 105015777091751) (lf 680003) (lf 69826371108926)) (node (node (lf 123705863938201) (lf 15302656100) (lf 123705863938201) (lf 123705863938201)) (lf 864795044787617948) (lf 6778806339) (lf 3162407))) (node (node (node (lf 1351813) (lf 15301910628) (lf 1351813) (lf 1351813)) (lf 128105521160359) (lf 6778560579) (lf 130307900137643)) (node (node (lf 10134659219) (lf 1835153) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 120410416439491) (lf 141303419363565)) (node (node (lf 32437673615379) (lf 131953610063926) (lf 32437673615379) (lf 32437673615379)) (lf 35737953443865) (lf 119311441649815) (lf 141303419248833)) (node (node (lf 11476967587) (lf 16644915320) (lf 11476967587) (lf 11476967587)) (lf 69823216672815) (lf 15638241477) (lf 3178813))) (node (node (node (lf 110512261243017) (lf 11274616839) (lf 110512261243017) (lf 110512261243017)) (lf 102815948431523) (lf 56630687883331) (lf 130307900350669)) (node (node (lf 30238650343447) (lf 102264782405656) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849705) (lf 6376005711) (lf 9445818463007429755056)) (node (node (lf 10805813397) (lf 14631305280) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 123709622509769) (lf 3211529)) (node (lf 125906229502117) (lf 140200551866543) (lf 130857454854342) (lf 3342667))) (node (node (node (lf 385041) (lf 1835143) (lf 385041) (lf 385041)) (lf 4094009381) (lf 8486466157489772093574) (lf 13503521126143398363182)) (node (node (lf 118209782145171) (lf 109962437656616) (lf 118209782145171) (lf 118209782145171)) (lf 12685090997) (lf 1513271052884099088) (lf 16712016089)) (node (node (lf 12819112095) (lf 139651399532616) (lf 12819112095) (lf 12819112095)) (lf 103366643761306) (lf 1794202) (lf 3227925)) (node (lf 88859811120685952352403462) (lf 292766964886405152) (lf 57731273269289) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 12483338298) (lf 1597575) (lf 1597575)) (lf 31338833174537) (lf 9445602263833815416992) (lf 132506789388457)) (node (node (lf 663569) (lf 12215001142) (lf 663569) (lf 663569)) (lf 4228243495) (lf 8560226109437932765320) (lf 9372026984762097385646)) (node (node (lf 119309428007063) (lf 16107602032) (lf 119309428007063) (lf 119309428007063)) (lf 104465954168998) (lf 680005) (lf 17181958334)) (node (node (lf 8264866511433774596240) (lf 16644833400) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356244511) (lf 1876069) (lf 3162411))) (node (node (node (lf 188423) (lf 1917061) (lf 188423) (lf 188423)) (lf 128105521160357) (lf 125907571876035) (lf 1071986469458493610)) (node (node (lf 1220629) (lf 15436226662) (lf 1220629) (lf 1220629)) (lf 62125695688745) (lf 981897982156300482) (lf 132507191877809)) (node (node (lf 102814874558611) (lf 109963645616186) (lf 102814874558611) (lf 102814874558611)) (lf 11511056563710617518104) (lf 118761685827734) (lf 1157561459784024256)) (node (node (lf 55528088969251) (lf 139654620758136) (lf 55528088969251) (lf 55528088969251)) (lf 106115691405495) (lf 1892455) (lf 3309887))) (node (node (node (lf 368657) (lf 12214255623) (lf 368657) (lf 368657)) (lf 129204361715875) (lf 113812943986883) (lf 1080994218402152652)) (node (node (lf 47832447049751) (lf 14630977560) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607917) (lf 7449731143) (lf 811091)) (node (node (lf 1302559) (lf 15705047104) (lf 1302559) (lf 1302559)) (lf 9150449853405299277976) (lf 119311441666201) (lf 3195149)) (node (lf 1368103) (lf 7084410014100092207262) (lf 1071984270166769830) (lf 3342673))) (node (node (node (lf 647215) (lf 15436144742) (lf 647215) (lf 647215)) (lf 11611234469) (lf 44535120453641) (lf 140203907735787)) (node (node (lf 7896026205551422750854) (lf 125355600674856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12148056213) (lf 123709085573321) (lf 1007675)) (node (node (lf 855771900802187414) (lf 126458199326806) (lf 855771900802187414) (lf 855771900802187414)) (lf 4094124077) (lf 69825364418591) (lf 3277079)) (node (lf 100617059377319) (lf 141300197744829) (lf 66527500738633) (lf 1105925)))) (node (node (node (node (lf 873787397950718084) (lf 13422862408) (lf 873787397950718084) (lf 873787397950718084)) (lf 3837174995301750325284) (lf 3615931174303144902723) (lf 136904835670185)) (node (node (lf 1712273) (lf 12886089792) (lf 1712273) (lf 1712273)) (lf 11879702695) (lf 1663051) (lf 62129856946225)) (node (node (lf 119309428007061) (lf 105565330604086) (lf 119309428007061) (lf 119309428007061)) (lf 104465886920854) (lf 1761367) (lf 141304358969585)) (node (node (lf 3422855203) (lf 131956697071716) (lf 3422855203) (lf 3422855203)) (lf 69823350956087) (lf 59930430971941) (lf 3211569))) (node (node (node (lf 1237127) (lf 16644087928) (lf 1237127) (lf 1237127)) (lf 8560081976655523119240) (lf 1026932878649892996) (lf 7584194661)) (node (node (lf 99516071190675) (lf 16107315312) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446957) (lf 13758980293) (lf 141303419347121)) (node (node (lf 120407194820755) (lf 125356808634426) (lf 120407194820755) (lf 120407194820755)) (lf 136901614297269) (lf 8120901719) (lf 3219847)) (node (lf 10773348923200854310916) (lf 106115691372719) (lf 495453140528414790) (lf 3227973))) (node (node (node (lf 1286277) (lf 12885426183) (lf 1286277) (lf 1286277)) (lf 1053937981860438178) (lf 127007486189767) (lf 1957999)) (node (node (lf 87421443301523) (lf 15704719384) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827497320592) (lf 16040730831) (lf 2040037)) (node (node (lf 6375612447) (lf 117661166649416) (lf 6375612447) (lf 6375612447)) (lf 4501284810151336165402) (lf 136904298930329) (lf 3326221)) (node (lf 30239724216359) (lf 1581121) (lf 66527500755045) (lf 3318163))) (node (node (node (lf 1695889) (lf 16107233392) (lf 1695889) (lf 1695889)) (lf 15906250925) (lf 3837319124235667931144) (lf 132507192058063)) (node (node (lf 18143619751945) (lf 136350717116456) (lf 18143619751945) (lf 18143619751945)) (lf 34638307680279) (lf 132505178579145) (lf 1007677)) (node (node (lf 1297071879269629968) (lf 139652339056726) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 106115557187757) (lf 123709622460577) (lf 3178785)) (node (lf 127005338427555) (lf 141300197744817) (lf 66528037642281) (lf 1187845))))) (node (node (node (node (node (lf 548899) (lf 11274616837) (lf 548899) (lf 548899)) (lf 8486322024707362447494) (lf 141300197695649) (lf 136905372803303)) (node (node (lf 1695903) (lf 10200743953) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 114912455614601) (lf 131407411994831)) (node (node (lf 3246879176145877762056) (lf 13423247432) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 252231819058266134) (lf 8855446076609906966672) (lf 69827176546398)) (node (node (lf 123705863954585) (lf 16107913328) (lf 123705863954585) (lf 123705863954585)) (lf 106115557138589) (lf 1153045214162190496) (lf 3195173))) (node (node (node (lf 565253) (lf 1835013) (lf 565253) (lf 565253)) (lf 128104447402149) (lf 1613893) (lf 9150666052578913616040)) (node (node (lf 3422740499) (lf 1785873) (lf 3422740499) (lf 3422740499)) (lf 16040452267) (lf 120410282221763) (lf 508967238012370992)) (node (node (lf 7969822190145161576584) (lf 125356540198966) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772715033) (lf 423386749323591702) (lf 141304358772929)) (node (node (lf 3422904355) (lf 136354877866086) (lf 3422904355) (lf 3422904355)) (lf 69823216705591) (lf 486444291670442020) (lf 3309875))) (node (node (node (lf 79790579942186610048679940) (lf 1105937) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1342097980676988962) (lf 56630151028807) (lf 132507057873125)) (node (node (lf 1237015) (lf 92369177608216) (lf 1237015) (lf 1237015)) (lf 97318524526761) (lf 1062963875027697860) (lf 8892402629997261095088)) (node (node (lf 10805813403) (lf 139650460008506) (lf 10805813403) (lf 10805813403)) (lf 106115288703145) (lf 5973286937) (lf 3326211)) (node (lf 125905692565667) (lf 105015911309487) (lf 131407277777063) (lf 3342663))) (node (node (node (lf 1679533) (lf 14362402902) (lf 1679533) (lf 1679533)) (lf 3288703013) (lf 127008023109831) (lf 69826572574767)) (node (node (lf 118209782161559) (lf 100066832859176) (lf 118209782161559) (lf 118209782161559)) (lf 3959840803) (lf 1712209) (lf 17249018089)) (node (node (lf 6375858207) (lf 15705112648) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 1117015867454455960) (lf 3293455)) (node (lf 56628540203047) (lf 292768064666533920) (lf 62129454243881) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 12214255621) (lf 1597573) (lf 1597573)) (lf 22542605918217) (lf 9445602264933595545760) (lf 136904835915945)) (node (node (lf 139273) (lf 1474577) (lf 139273) (lf 139273)) (lf 7449485359) (lf 128107668971721) (lf 140203773452495)) (node (node (lf 119307280507029) (lf 15302295652) (lf 119307280507029) (lf 119307280507029)) (lf 105015777091735) (lf 679955) (lf 141304358887615)) (node (node (lf 123708011454621) (lf 15436873830) (lf 123708011454621) (lf 123708011454621)) (lf 864795044384964764) (lf 6778806307) (lf 3211559))) (node (node (node (lf 1613957) (lf 15435874309) (lf 1613957) (lf 1613957)) (lf 128104447402121) (lf 6778593349) (lf 131407411765419)) (node (node (lf 10403094675) (lf 15301640209) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715651750) (lf 129206509461699) (lf 132507192107217)) (node (node (lf 155033153003538) (lf 136351656640566) (lf 155033153003538) (lf 155033153003538)) (lf 66524816023593) (lf 14497276102) (lf 1157564758855909600)) (node (node (lf 11476983971) (lf 17047568510) (lf 11476983971) (lf 11476983971)) (lf 69823216672799) (lf 15638241445) (lf 3277117))) (node (node (node (lf 6198790635083801870468) (lf 11275395112) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129204227498147) (lf 56630687948871) (lf 130307900350637)) (node (node (lf 47830836387863) (lf 105563317338136) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607919) (lf 7449747535) (lf 1007715)) (node (node (lf 12684894365) (lf 15033958464) (lf 12684894365) (lf 12684894365)) (lf 106115288604825) (lf 136904298930391) (lf 3227913)) (node (lf 8412490009117514285188) (lf 140200551866527) (lf 130857454854310) (lf 3178833))) (node (node (node (lf 647185) (lf 15301640199) (lf 647185) (lf 647185)) (lf 7315234853) (lf 8486466157489704943750) (lf 13503584177088541343790)) (node (node (lf 118209782210711) (lf 117659019165736) (lf 118209782210711) (lf 118209782210711)) (lf 12416622757) (lf 1513271052884049936) (lf 16711884985)) (node (node (lf 10671579287) (lf 14631485526) (lf 10671579287) (lf 10671579287)) (lf 104466155389082) (lf 14698496154) (lf 3277077)) (node (lf 96218610196643) (lf 106115691421881) (lf 66528037642341) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 12885426181) (lf 1335443) (lf 1335443)) (lf 31339370061861) (lf 4765294659) (lf 128108474212521)) (node (node (lf 1187977) (lf 12482723857) (lf 1187977) (lf 1187977)) (lf 7449468967) (lf 8560262138234951729288) (lf 9372022478413690945710)) (node (node (lf 88520954912905) (lf 16644472952) (lf 88520954912905) (lf 88520954912905)) (lf 104465954168982) (lf 679957) (lf 140754603065534)) (node (node (lf 1335331) (lf 17047486590) (lf 1335331) (lf 1335331)) (lf 69823350956091) (lf 59930162520133) (lf 3260715))) (node (node (node (lf 319495) (lf 16107044869) (lf 319495) (lf 319495)) (lf 128104984289417) (lf 125907840344261) (lf 129758144315562)) (node (node (lf 1677893651) (lf 1916945) (lf 1677893651) (lf 1677893651)) (lf 62126769446959) (lf 1053955576194228418) (lf 141303419347177)) (node (node (lf 120407060603027) (lf 117660227125306) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719541) (lf 14430027926) (lf 3162371)) (node (lf 55528357404707) (lf 106115691405487) (lf 61029808365607) (lf 3350935))) (node (node (node (lf 147337511043076) (lf 12214919222) (lf 147337511043076) (lf 147337511043076)) (lf 129205167055019) (lf 118210990497987) (lf 1080994218402152620)) (node (node (lf 84022336846697872777953286) (lf 15033630744) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132504104607913) (lf 7449862223) (lf 811059)) (node (node (lf 2214846491) (lf 131954281152576) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 136903762043033) (lf 3244301)) (node (lf 25841275035683) (lf 9371810785588751483038) (lf 130857387475110) (lf 3162463))) (node (node (node (lf 9961593105864873607174) (lf 1916935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12684992683) (lf 48933703852041) (lf 132507192090831)) (node (node (lf 1253401) (lf 126455112319016) (lf 1253401) (lf 1253401)) (lf 846777897163456660) (lf 132505178595529) (lf 8523833403)) (node (node (lf 1318945) (lf 15705227350) (lf 1318945) (lf 1318945)) (lf 4362575917) (lf 1576312102153994270) (lf 3162395)) (node (lf 127005338443943) (lf 106115691389105) (lf 66527500738601) (lf 1089543)))) (node (node (node (node (lf 1089541) (lf 14362001413) (lf 1089541) (lf 1089541)) (lf 3837174991453258285064) (lf 13356277955) (lf 9150666052579048063176)) (node (node (lf 1204243) (lf 13422362641) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 22146564171) (lf 62129722695729)) (node (node (lf 6789122479188201341064) (lf 109963377180726) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 52232641470487) (lf 141304358969569)) (node (node (lf 6644080675) (lf 136354743648356) (lf 6644080675) (lf 6644080675)) (lf 69823350956079) (lf 59930162274341) (lf 3309873))) (node (node (node (lf 1368199) (lf 17046683653) (lf 1368199) (lf 1368199)) (lf 8560118005452542083208) (lf 1630279) (lf 62129722662957)) (node (node (lf 99516339626131) (lf 16643981329) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446953) (lf 15906480331) (lf 132507057660081)) (node (node (lf 120409073901723) (lf 126456320278586) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719529) (lf 5973401625) (lf 3227907)) (node (lf 95119098552483) (lf 106115691372703) (lf 495453140528414758) (lf 3342661))) (node (node (node (lf 1417349) (lf 12886007872) (lf 1417349) (lf 1417349)) (lf 1417261) (lf 127008023060679) (lf 69826572574823)) (node (node (lf 100615582834835) (lf 131951596797976) (lf 100615582834835) (lf 100615582834835)) (lf 8855301943827497287824) (lf 13893198023) (lf 2039989)) (node (node (lf 2080595991) (lf 14631370824) (lf 2080595991) (lf 2080595991)) (lf 4501275802401721630746) (lf 136903761928345) (lf 3162383)) (node (lf 56628003282983) (lf 35738356260913) (lf 57731273498697) (lf 3342687))) (node (node (node (lf 1302663) (lf 16643981319) (lf 1302663) (lf 1302663)) (lf 12684992677) (lf 3837319128084159971336) (lf 132507192058031)) (node (node (lf 31337759285257) (lf 139649252048936) (lf 31337759285257) (lf 31337759285257)) (lf 30239992635415) (lf 132506252353741) (lf 892989)) (node (node (lf 88521357631641) (lf 1835226) (lf 88521357631641) (lf 88521357631641)) (lf 106115557187741) (lf 140752589619408) (lf 3211553)) (node (lf 127005875298467) (lf 141300197744801) (lf 66527500509225) (lf 1089553))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bfe224852895fb031c08f4afb8d0a22e257cc63d0b412bde4468ab111692bd63048613116a162c4584af38d2a18c2578c3731131284e2288a1300ed2bbe0738341024d2bb62858ab695d70afc1104ae98dbe2242573c6df11812b9637088b095c714f4570c50b0a4d2b7e068852695bb0afc3514adb8cba16f256cc43f09292b5e0ff85d695ab07fc2e94ad385c20c12568c33708292b3e2888736959b0e4c1824acb85d21b6a564c1e10b812b1e286850f13c12b1642287fd011a2b0e05b89e08e771fc439d47618ec201da560c26d04ce0fb255fc1d50b7d1d4e3a98056957b07e455547398bea2ad239bc7390e6d2aee1c8837108212ae63708890956f11242924ab5885e1682559c0770cda1d9c3ee87e88f931fbc3e4438b884212f421d43898716018c1c44a8189fe2a02558c33f155f07e41204aad8cfe07f42e74aab867e0c52544c46715112aa62328aa90b9a14dc33f867d01de022a554c01b08ca17342e9867f04052a9e33f86ca954b0114083471987861a0c38c4aa387821c52550c34f0322049a54fc55b0b0d2a7622e85cc953718242e74a9985ae103254bc81f152b299450d4a9383822a460f7823e951f07c418c4a8b88b614d2544c67d0b992a0e32e870694df07542eb4a658a7a293a531c43f0bad28f614783ea9477031c2984a35873a1c22516c1d50b9d28ae0ea8318940b19d450247f38cbe1c1a3cbc39d0e151dc60e5823e8e8301dc1d887650fce1eca23dc4490b7900065448001150628ea000c79710762994407847b102e031c405833706320004199880703f220bc5158a2c80032994407847b102e031c4058a45078220fc1c88a830ff6008c01080010fe61c2c083816501b605f43b887ef0ef911ee23d879710760cc440f8a83018e2a2a23dc7971076207c54180c708f620fc4138723106e1d044178a6f0a6d1d0601380210bc614c42a68a35103511ee3cb883b0662202c532880f103e2a0c06387fb004e008c01080010fe6041c0ac80db104e1dc43b987390e821f3c3b18a3d105e14c42a6881b0a6e10fc23d8a4114de13b2520c4cd14c528f651e8391063a0c5c0ea8339148129960638a830f2e20ec532832b1516207a546c34714a128fe1a38a3e8faf1fbc3eb4a8b804e008c010810702ee209c298854d103614dc2c2843f09ce11ea532c81f1516205c532883f0e4e209a537c027004210fc22f8a8f1035299601080230f2e20ec1958a83020e205c06680c70ff6009c3f9882702fa1cb43be88370e721d7c53287090e0e0eb403b853109a613342a68a6e94cb1fec3f98a6495171e5c0668a83018e20ec195881f004e008c01088271516153440d851b0db22a3441f87230a6e20dc21f8a8f8bf611f2546c7fb0fe60e74384870b0606135c2bb82970ed31f7c3a4c0770e921da2545c531103d2a265278a838f2e2a0a328c65100d12a1e32386c6950b19a43834a838a9220ea540c6510d9929fe1e08a4494fb162c36d4a7b8cbe29e62c585bc94ef162c2e04a75876a0c5a539c1f90b9d29c6347871094df11ec40d4a6d88be1732535c66b0e1128ae2ee8a2a94d307e451c4a678552022a532c6650cce01da531c4cf0e0d298622f853494bf0b8418147778fde1dda52ec70b09ae1c223bcc7f10ef1296e31e85db141929661c8870a94af149452ac4d50e0d294e332870694a30b5c2094a4f804e008c285851a949b12c42b84a4b867e0c6a524c4650a6d291e0fc8318948b0cdc18b4a438a02161a520c8070bd60094010821e947b1fec3f9870b0e12135c51e4a3f85ae105251ec66b00ed28ee36880270046146a51cc339063128de4158a25105d28d623e8a33887e14da518c347039608ea517c65f0e1128b65128a2b8dc220aa512c58b144928a631e882a944f1b5428d4a25804e00942d247458e8a04ba511c4470b79288639c8795048d287e14b8708943b0e4418e47918fda1e4250dc79710752866227852509ae16f250bc45f0ba5285601280210445284e3b187c58fda1f12508c54d0b0d1e5e36f880a8e8b1dec3a28797048d283e21785a4941b162c2d14a0789c6281a505c2590c7128263398638940f0ab40454a058e3a1c424f3c9e71321280e25f856e940307842df49ff81aa034c4e849fd82620daa4f3c9f313ce0964436882912fe12cc00e89fb828215b24fcc42d0b4127de068830493eb078418149f38ad225fa4f5c57112fd27a633a871293cf21b445686f3132e27ac4f3863913d225fc258808b13e30f341b749eb8de6265c4f483cf06dd27a6456886d105227ac0a5897f027e27b44f389e893db18cc31c8283097e01a24f5c8ad10da25fc09f836913d618e4258808b0de627b24f7c2a9036127b61e6899693d705c4456886d055a022c34589e98de6265a4f3c68d0d16022a3aac05702f61d543f8877e8ec31d844f2c0570e7b1cf43aa47378e6e00224f1c4b30c6d278600480570e6e1fbc3a949df8ebe1fbc3e749dd896215a24edc37b06d527661d3870893af117c29749d5885e25824e9c4ad084927460f281e7139f002403b873b0fe21d824e6c76100ed272e0fc85d2939324442f18914938f24744e2c32f11cd270e4b8854112c1270648089bf864a24124dec9bd133e269c2ed89b0937b26f44cc85e3133926f62ee85ef134926ee4ca89b98a7a25c24dbc02b015e05240a1807900d1) (ReplayFast.packedGroup 6 0x2f4e37b893897a30e4c5e7c37307c92f3612c8b5a97972f2c473833311952f2e1958329118d1086210856e97930ccc0228222978f26842fb88fe978b0a9c15581b0978707f42eb4bc184b22e3c3194bbf971e18c25dec6090b992eee37a894096f7010401e8532969f2d3c5bd4bb9872e0e9c48e4b4f8e162d2c5a74b7b92661e5c48d4881910226aa5a5c3a70e152b264d088ff135224c42c58ac895db1bd4442c6f3128d17ce2f985fd133d014e04b8052910318f44cd487d91aa0344491487981da0c5a43ac6f5127121c6139863290db173c2eb84890c4d21a6020803f0bad14862c581e10db61704290830690cf12cc21248638c6209e431c485f85c20e4c19089f490b706e450648578a762bb200ec8390039214e410885a909f206442b484b9022214a424c829109d211e41e884a904b21044244801906a211a3fac81d0fe91fc640687f08fdf20143f747ed90621fb23f3c82d0fcd1f7640487dc8f9720543e547b7904a1eda045c80101151ec640087b08f4f1ffc3d3403b805200ea018c7f700611e9600f87a48ff300b45bd40538052014a027c029009d014601480508093023c0244047811e011a025c08f009501260198048808f00cc023404b8066012a045c7f90115005600a808a8027004c04540118022022a00ec87d0039216e433801c90af217c00e485390ae0072427c86d0039212e440801c9093221400e484790f200723fac86300391fc6429801c8fdf212c00e47ed90ea00723f3c87100391f76427801c8f97216c00e47b790d200723d8c84900391e9e423801c8103020400e407f80fe0072020c041003900fe01f801c807700ec00e4031806200723d2c7f50039020e041801c807b00f400e40578f6e015a004c7b700111d463db875080ef1f7403b47598fce1d623a3c7e70e8d1d0e3f387428ecb1fb43b2473f8fda1cfa3c4c7ed0f111dce3f687728edb1fb43b6474f8fda1d3a3d1c7f10f951e1e3f887868ecf1fbc3b347a18fde1ec23cac7ef0f291e363f7878c85d71e9417547678f420baa3b2c7a305d51d763d382ea80ef1d9c03b47598eca01da02bc75d00ad1d5e3ab80568e8f1d6402b40098e8e00223a1c74300111cfe39f8008962b15045a54ab58bbe2ad2554c0151551274601b89d08bcb179458a4b19802a2c625a0c58b16812d662ed8b58968b01045a24b3f86822cfa38cc7250e31036601a80d8858b024c16242c381260b0a0bec09102f905ee048817a93b31bdc4ec42c181260b020dec025037906ee01281ba81b700d406d40d7806a035a0f5c03703d507a601b81e883db00dc0f6445180721142229c03908a510c6013843089d70254275404980420122023c021008d13b604a84ec89df0254277404b8042012a05cc02301712dee13a8b7a9677027459d4a878c022a1a284c09d0a1111be020846e88d30104234446d808211b2235c04108d510e6017843880a700ec0294503813a140a283c09d0a0d141604e8504818700ac06140c58056031216dc09b05b50b6604d82d885bf026c16f41938132064a027c03b009d014601d8050832b02640ca4a078082281a078c03d01e103ce01e80f2840f00fc1034203807e080a07ac03d01e90b7604d82dc83a700b40e94209807e0822102c03f040910ee017843a887b00bc21e41d1805a07420e7c02d039d2cae25e8b2a871700bc1c54bb78a862b7a5dac6d705c606ec2d14bb3809a049a5d8c4b10c6d2ebe2788492975b119c2eb4bab8b0a15fc0c88564975312c43184ba7831610525d2c6c509ba1b325d1c4b10d0e18c25d0c04d09312e7e25884e4973b0e445cc4b9b8cbe2e663798708972f15342974b95809a04a25c9c4e30a6d2e4609f836a971f19243258068971b09441b4475f8ebe01da5afc44916bd2e2e2dd830297130a6414b83028eb7015c3ee875a970f1b1426186ca970b18f43504b838de61c0239dc73b00112e06063843f0a691cf616080570e7a1e723dec7ed0f792dfe146828b06052df61b883688f771fc43dd4b7b835a07425bcc04d023d2dde26786a896eb06bc1b44b738d0a1c6a5b8c65d0e352dbe0f285930b7d277e4ef807696db09641b44b6b86f61b8a5afcb5f0b792da61b8870096cf18f43804b658c7a1a8a5b1c4610a5d2d86257842496bf1b542944b5d8e5a14043654b5b86de0da40a589ec8caf0dec20546538d5218ec31946518ca6194232ac65500ce195a3e0c7ef0f812d662c5865f0b7d2d5e0fc831496ab17cc56e4b5385c20e9c1ad4b5193b21c245a7c39712392d360ff831c969711242954b49875e2d1e2ba870a968b0f245034b43899614925a0c5dd0b812cfe1df80e3062d2cf64a0837312a92cee2618502956b162c55a4b3985c22cde1c98302966b10bc4af4a67807e299a599c683079a1c4a598c2cd0d061b2a597c3d30e292cb62c589a28ebf1fbc3af4b2b884212da3f1c7ef0fc51dd603b80d70eca1f9c3ba4b2987221c6a593c3cb06392c9615f86a8950f027404d8673150d2c8e291847e96430afc1f54b1f8b162b9258ec0c70a6d2c6e21784789633006423280f10a6d2c5e3428710962b162c31e8ab49627162c56dcadb0c612c4631d8b0f8cba18ca586c34f08152c2e1c883ea961310fc2974a7b8bb629ea583c1f30b9d2c16022821e96070e5c3844b018602170a4ffc30513fe0c0a3b1c76300ed)) (q (ReplayFast.packedGroup 6 0x139c2bf4d218a6214dc2a6843f184e2072687c7ff0fee335e3858a5d0ed1277e2a7853087ef0034005800f07ee216e41e86df0fe10fde68783571022335c42083dd0056003c006800b005a20341bd82f70de61b841a3882d0fba17dc1fb87ed0b16078442d85bf0c8618ec3ff87f7001e003400f800b0cba19a433588010c6618c412b87b713ca12c44e681550115216e2fb870110b6348a1fbc81107ba335c4208d0f06ae002c006800f101a00b4015837b05ee0c7c370882d068e1f741a487ef13be20e42fb85491a420fda4efc5f70de61ffc3fb863d0e02348c0dc82690fc230342d186a91792199436b84eb1a36277a691c7ff003e344a690c05f001e00340058d210fea1824691825d0cfe0a8c2e74d2384ae19cc10185ce9a43003c006800b0fba20b4217804508fa10fc41a82570ce6080c2eb43f799ae2104006880d005a00ac687837b05ee0d1c37086f30dca017c030836907220edc1dc83f907ee1c24101808b0cba173c2eb845d09be136c3138a090cb21b2268fcb7d0e01347652084ea9a370ebc18281650e1534661d780cd0609345e01780290a02153424d4d0f902a20a44068d0f1a2b1b7c41e4d0f9022335c420802b0052003c006800b1a1e0c7c1958805032232ac08f855101ea05bc6744d0f8dee0e9c17087ff0fee007c6218b99169629741828b8902ca1d82655c02b005232aa1f9c55d19550fbe015802907e60fbc08f4cd799ae0034005800f0fe200ac016871b0e220fd41fc82f699af335c1e28d0f1051344e3a387af06f1344609f856c9a1f1c9c38a4cd9801e003400586e10fe1335e66c8cd69a1b0dec1b44d0b863e08e2684cb7f0d4d341e022881c9a0b105c2294d03856e2e243514a538ae6294a680c1f705960aba67fc1910b0616142ad8c9699fb0eb45c4870899f7095c3194cf9873a0c0a581c6f7160533de24a87f4958f1b543ff87f7003e14542d085a50c8606d45634cf58b36146a588cb11100133b6014802d19d933ce22f883099e305cc08f4cef82ee047a676c2d7048533ae3418681011533a62b687b699cf2fdc3c281ba99cb173c14e82d899c716342c7873699c3017c014802d047e090c14e82dc99bf197c3514cdd803a11cc3f64cdb8a1614fc56f4cd98d1a20d266bc08b0d1620d266ac63d0039334e21689e099a305bc2b64ccf805600a40c280e3023d33360b883d49997064c0b687149993193c3268068998f01940318658939f113422789ce998b0e441b54cc3883e11ba13bc36b04ee0dba660c2bf0bfa1a9a65fc3050a220e6c3af4cbd8e020ddc64149e78dea279c49d4cbb915a004c008884888e7162c2ed865f08e616f265cc039197511ce379865f0e0e134c23980390e1232e40b385db0c7a3234350875f0f9e134c2754cbb93ca32ca239c65f0bb6162c31e86a108e6168265cc29516b132de347871a996b05bc0784cb389a632c60b389cc8a230c1414a8306888314442208528995f185c0268496995b004c00a803c995706440944ca98ce6173a653c095011e120444f4ca589fe1622651c54b1801328616a86c8993f114c2944c9d8bde23d264dc63d0d5119163ad864496cf2d9c4cf4c998a7a314a64bc4d90a091da63b48576992b108c26f846899271c1c32f89a299231f3c2754c8f816a146a646c09501261a9a645c099013a1612644c6f7075231ca577c1910aa22bba643c039006a14a2642c74b0091320e2758c8180ae1f5263fc55117d9008e2a0802298fb134c23f4b239646041263dc54d13ad31e64828c77872e315a63ac5bd0daa1492639c6670e1131c63208c6f85761aa2636c37518d719043804c69851e0a5c1104c678cba2e62632c3750e01318e3f5866c98c315545f64c5f8b26076c2df4c5d8e9e1d5a62dc58b135131661468220989b31340bd4c578dee1c2a3f0c2bb0c821a8a322c7e10c89315632189e498a7142c2924c518c1a29b2531c1d514c5313e022847c989b1d643c14c418bfe01146204c4b8402175a624c1fb0629311e3018a6c988b163c2c689e0848b09143194c4386ea1c04132835897c3199c5f04c419482135423f4c3f8c86216a5f2c2e117c930f625d850298772244008801500261fc20afc15f014a04ba61cc16302b6041261bc58b0bc21692148c291048d30d600987dc84c3004c42340a98336098412340238a56149405480d68003008c0108001020530ce07381249863144c052852694af15cc52b4c2f89aa1492616c573150930ae48a865f122130a60f08900984f10bc23e4c258c1229b2611c45f0a6d308622f85d6983f163c2c6873a983b1434287873a983706bc12d4c198a1625f260bc95b072624c260acc130a6d29862aa8a60982707fc2338c049823023c0498222981f04ac2b64c0d851e0a5c10e441b88361b6a5edc30517122f6c06c4c0b885e16a2604c65f12a5301e1278632980b0054008803e980701141104c01808a12025ffc45f0c122ff633985cc97f70ac43534bf98cbe27625fbc50d0a1e1cda5fac5f9141d2fce1cb870a97e322cc439876097df17fc4b14bed81ce14c25f5c1df03b6273a5f4c2bf07c92f9e073831683db088c110819903d92f961d3830497c7138c2344be1856a1a9a5efc3ab07521d82454c8a9002a004400987b697bb10b42294bdb8ee61d8a5ecc58b13052f5e482832f11c92f5647283291201) (q (ReplayFast.packedGroup 6 0xc7c015802d065e0cc44068809100a0bdc1b88cab0c3620742178cef0b7a11e423e84cf09da011c3a887d499df099c007800d001610fc224885301ce15442994cab99b220b42c58267005e00a4007800d001600b4121823f05620b340ea85c1087e32ac18b80e701c62084045844909f233da655c267005600a41c8831319de0fa21f7c31f04ce00a401683ef10320cbc404860b03f208fa1f7c31f04ce32ac1de83bf011619f41f788090c1633b21f7c267077a0efc045831f005600b4199880d100a35b417b831307dd32ae39682670dca0c7c014800f001a002c18a8b5704021f741998805199e2bbc655808b0ab6359e27c8baa976f3364416831f005600b434c8d6710622edc6b44d6d84ce0c642eb80c7087e119c4108d6b8a1614a26b4c31f04ce017c014802d10320cbc40481f916ae0b7411c4d6799b220b418f826700be0174015800f001a002c0168d67101a0bdc1c684731002350e42083cb1a85359e66c882d063e00ac0168bb7901a0bdc1b8837b0c7a2edc40a4ad984ce00a45778cab0ab62b626b2c68b0e35358e0ad815d0e1535862eb83130a6d0b7614f82dc8d631c6c35887149abf039c53a4d558852146a6a9c3cb0e35353e1e883d3011534c615482049a5b1c846704d258d0a210268ac3410322102a5dbc6f50e012bf6102831c95b320740158029104215942b0850b0892064457e852890230f04389449d878221021fbc29505160f92133c80d1aa6003c006800b1a6220e469288111a2a20341fb8819005200b456c83e50562099c3fa8d5f1042127430d8d55048607541a58d4e893b0fdc40c8d151a4a003c006800b093a2b641f382670fea357c41083e51a5a09ac3ee82b3176e20142ad8828976f142c408800f001a002c69f8847093a14e41fb88190ffe1fdc00f80d102f22edc29484d30ec1357e24e8d5d8a9a20a26abc2e50a1e1b6a696c00f0016003413387f51a2a0fdc40c8d2515b20f941588d311072355c0ea8d2d1aaa1f741068d5b8b46356636787009aab00a4016861b0479099e6ac800f001a002c69f884715b235546ab81d50bea34541fb88191a4a0f941588d31107200a401682670572283440488310c1608f26accd1507ee2064692800f001a002c69f884715b20f946aa8d57051617d469887ff003e27943ce82c3041a302a6abc8111a2a349418186d30e013556007800d001634fc42385f507ee206468a8d251022127429c8ad907ce0f943ff87f7003e09ac3ab87530f123554184830302b21b5c17282e30e7e10ac2d281bb04320acc240847d09961d7a6aac7ff003e34541fb88191a4a003c006800b1a7e211c24e853915b20f9413589e50fa21e742fa8d3105160b0c108842f1aa312046a2c47d099613b256cc6ff07ee2064005800d001e0dc41bb88111a7e211c24e85391a2a34943ff87f7003e20a43ab8ad9103a289c39c86d70b1e163418280a10e7d2b66406802b005a002c006800f05ee34c441c88111a7e127429c83f7005e00a42a6855b0a0220843f783530a16034430d8ad90a5134c66928811001e00340058d3f108e127429c8d15101a0fdc40c87ff003e20a469887f50a9a156c41087ef0a162edc06883050a521b4c36b84d30dc220b42f7863d0e0232f42d086a90a320f8c0804d31901a354c005800d001e18f469f884707ee2064408849d0a72349468a87ff0fee007c69487390d9e1b5c2c7858d0e020c141bb80a113c134a631e8a27885e289c39c4d25801e003400583f7103220441c987cb073a3514420449d9052002c006800f101a349436f86e1108e20b469888391a52204417182e50db21b5c1fb881906ee1bfc3ff87f7005e00a4007800d003e002c39c87f50f6e1d5c28084930ad21cfc21f849d085a1072698c00f001a002c40686df108e1b8441688111a4a0b8c17286d707ee20643ff87f7003e18f42f78d290b420ddc6694d29902234941fb88191a5221041ce86d31a2a1ffc3fb801f0e021c2452e870b07ce0f94147815d04d61d82694cd25105234a41b88d511aaa20e43918d309aab34944068d2906e21b4c380863d1aa535464068d511aa71b844164d2980160034007880d1022349417087cb10521edc17182e50dae0fdc40c87ff0fee007c36f86e10ada211c416813f1a5235441bb86ff0eae1e2439f842d0b42169c2fb81ba9aa31b4c68a83f710321c041f3863d02ee20e439185829a9f1fbc6a6c0d10611352e3918d498cea1c426a3c7350e2934961fb8819102234941ce88410016003c00683930f9635161c888011a87003c006800b0e361a2c34687b71a22022a692cd251a2b20341fb881910220c9468a4d418ffe1fdc00f85c10b7e13543b04d3f8dbe2032692c80d0dc220b4005800d001e204418280c706060fdc40c87ff0fee00ac00f802d1a7e0f9c1f5837106ee34b417b853110420344069880506961f740ec820d19a6349269fc0c7005600a4007800d001605dc09087ef01a214c44294d3d84ce0f922eac1f70ba934ee33a87349a73095c1b74d3789a616f2694c3f71032204402f800f001a002c1c883930f960da4694871a9a6b0a8c3194d33855a0f624f8c25713e134c61c887149a5f1c8c3884d2d85620754014802d0bb2084c11e88089a5715cc22285249a530a9c045868b04b9349e217881c9a4b1ffc3fb801f188a1692691c44908f2) (ReplayFast.packedGroup 6 0xd8c133800f001a002c1b2802d10820f0418a849d0e3a211c2e3871503aa099c1e08cd9105a00bc014800f001a018400587250e4e2b643f682051682022421f883c95b300bc01480610e36172c347883d8a0e12522e3c36304ce00b442083c1093a1c7418a8cd9107a1c9431085c70e3520f61b18267005a21041e0800d06ca127438e831515b220e4304883c95b3099c1e0831519b21a6431085c70e2520f610282ab0e251c763908aa304cd12761338363005a21041e08365093a20f430e871d0e291276007800b001a0d8c133802d10820f045ab87ed06ca2b6400e849d06292b6630d8cec893b336441685dd1ad900b666c882d06ca0d8c007800d001600b424e861b0c22337242dc473003900b6007800d00163364416885b003a18f4379802b005a1c041b88b1090b7003c006800b0de60d9442d86090fe20d8c133802b001e0034005802d05ee0dc4380863b10021edc4ee8ac7062a0ef41df808a958f2b1c102485b8de60d941b1802b001e0034005802d101a0bdc1b88701100218ec414872d1ad1127666c882d04ce00a4007800d001600b411f8ced03f2075400e8b590fd90d96414800f001a002c1b1826706ca333c24e87f09013050c2b6449d80ba00ac007800d001600b417b837b028633a21b2ccd9105a2074217800f001a002c69f884706ca1764404882106c6099c02f802b005a159424e880d05ee0dec1b888351ab218ec31e88390e5a348c41882010b8e096c3194809903a003c006800b1a7e211c133885b062e0c540778cd9105a0d8c02e802b001600b440682f706f60dc40a1883510123564045863b158f0aac69a485b80160d8c133805d076a0ef41df814301162026007800d001620d452687b6893b099c005831506320efc0794365801e0034005885b103a0d8c66c882d04ce00a4007800d001600b42fa8365101208fc0fc8ced03aa1fb400e8b590b1612744208a2b96e216fa1b2ccd9105a20742fa86e506c61ffc3fb802b001e003400f800b005a0d9440682f706f60dc440a86f51ab210bc4148ac70c76190c400851b0ea628ac3f6858b186e2b6436d81b50fde028c0228d6f0e6d28ae133805f001a19cc2e786330402096a2bdc4e7071b0ac43634365801e0034005801d19b220b4015802d07190d8e66c882d0056003c006800b005a34fc4238363003a0d9440e838d901a0bdc1b8863d1ab10d9640c800f001a002c69f884706ca0d8c67087dd04ce0e344208cf31042142c2bd843f0a5228ac0638831062e11746a7457b801e0034005801d057e336441685ef005e00a40308495092e139c3548cc10c7619744008d5d1a9e141c2bd87129abb099c02f800d0112136438d86350796096a679c02f005233cc6ae849699e733644168267001e0034005843f08b6117c6a787ed062a07545a0438d9032003c006800b1a7e211c1b28363003a33843ee8cd9105a35cc21f838d14f633cc4294d73805e00a424a84e71982197432f85cd10610e36285800f001a002c1b1801d19b220b4133843f14f614a441880c708ba0c5c6b9838c86c70d8c1c6c00d0016003c1c687f09a9f353c133438d80be0174015802d071a0bda1b1c02b001e0034005802d06c62c426b9c26707920f1c0454a2b99b220b413385291682031c5154d69805e00a400785011a2e125436184e30ce611ba6a1c43f168133be27c86c286c733bc4208363106933be6a1882886c7003c005800d06e233bc3fa836504ce00bc01486f30e0218ec41487b70a02345c4ee8495104210fc237850b0a5219cc063863306c60c5a677c69906ca003c006800b1a7e211c66c882d04ce1ffc014801f005a17d42178d590c861be441487b700ae350c4ee87d510822c3c2408479087e2ff43f6844919de214c3f780450ada14dc404816f047e07d40454b0f948213b21b2c00f001a002c66c882d1032099c3ff87f700be0174015801f005a176440682f706e20e344008365161e1c0431d863d0c8620e441487b70ea627746a188411ad220742178a0f0daa163c2c6858b0a361cdc41880b70ce62014319836304ae0c5c071808a9ad3176466c882d0ffe003c006801f0016186c30487ed0b1635a4319865d173216f4383839f197135a6133800d06c6095c10283149a871c8c6b44b0f8bb2336441686cf0df2168a1b2c00f001a002c69f8847005a00ac40682f706e2200402e805f071a0d5c13383650fea2c3c3798d42961f336441685d904ce0be43ff800f001a007c00587010c7a190c2cc859f10721d4c30d8d730fba2b1c28d436599b220b42ec837106ae099c17c87ff0fee003c006801f001610bc6ac863b0c7a166441c86f90f6e190c3a98d730a362b1c5fb88090332182c3f6856d0b7e0d945874d738a2e1b6c051819d0ecd35666ac87389ae31d2c0234d6f888611f26b6ccd9105a162c0ea85bf16b2197438d88409ad3099c696c3cb0e2933de1d0876099570f2c3e543ef801a002c00783ef10b52ede25886770c611c7638e8d2c893b00a4016823f03aa33644168267001e0034005801d19c22d6424e43ef87de20a2588c2f70fe11d4628586da87df1b9418f8cd9105a099c02f802b0052003c006800b005a2edc41c83ef0fda17742c58751109e2b643f783331012203416b8ced05ee08e430d837b03aa07d440e825b0b7e2c4439c475199b220b42c585dd1072)))) (q (q (ReplayFast.packedGroup 6 0x3d266ec63b0d8d336619d8c3a999f22b4664c09d01321602661c4991986126a658c0770f2607a232bc09b0132195a656c63109c61092655c3b5195605244ed4cab8dc2018c1da833705ee0c541b4836b035e051c0e78225081532061b9891a98ab0b5c3624c33863234c418b4c158032030a609c2590c6d30161c0838300d12f363a487ea93df18a414089ef10192f0612b8369055a18ca5dfc28d18e52e3e0a3814296f719f42724b7185ce1b6a5adc60b16b307dc2e74b11878a1c5257ec69107861c4a56cc8950026004400a884a95871c2452e8d63051e273254dc6f718860d641ad8a5d07ce0f944f2828902ae2732513c545144d1626280872d0b1129be01380250b5127b62e785cd08b207fc02048699aae0b8c39f4841874e2764181865d14dd1fbe4448013002a00443f7483d857a1d82005c00b195920e60058cc8906b002c609483180163012416c00b182920a60058bc09043002c5e640818016020240ec00b177d01fe005807e807b002c01e40838016020a01fc00b007d20660058b7a8083002c0204815801621a2328c00b0ca120360058b5a900b002c5c74069801601a23ffc00b13d91fde30885d28e3b19742eb44ef84ea096a19ec00b06790fbe2668cb0867b197432f88690fd9099e0d081ea843f15d41d0870c8117286402fc44d00bb127c20e402f8a02182424a402b8a52134c2934029819e149c0ae8100803f06e40da89e0801f0cfc1da8b56801b0344080400b84ce003c006800b003e2034014833d0676211c2a487ee8053203400f853904ce00ac014800f001a002c36f88470a9214f44028c3310a500b63448cfa803f002c007800d04ce00b400f805d1009007e41a800f001600341f787f5043e203402f8371005a099c19b881906e61f2c38e833d108e336441683390fba17dc01788310ffe007c37e87b713ca1f442778b25107219cc3048bbd0b9e117418682011722022a277ccd9105a1ffc00f84ef197a133c5aa43ef843e2034005800d001e00b4133871d067a211c66c882d0ffe1fdc00f8739144e163c2c68ac2843f1bfc02fc00b001a003c38e802d04ce203419e884719b220b419c87dd0bee00bc41887ff003e200410f83ef0c7a167c02f89e5103a165e3e8847d808a351460043ef8e020fbc3798d2480bf00bc4188267005a203419c833719b220b402f863b0c7a20e4339860919ca11f21f7c267001e003400587010de61bd44208d530f95087e0178831001e0034005802d04ce20341f7833d108e336441683390fba17dc4008d5b0c7618f441c8673102a0ac410f85a51a4e11f601788310c121b1c2808828843f0fbc0178831001e0034005802d04ce203419e884706721f7466c882d0bee20046ad863d107219cc40a82b10c76165c414847d043e01143fa86090a021b1a23ec1d50422175c2e7843f0c1211f440e481599b220b42fb800f001a002c5e4821d0fea075454d471d801e0034005802d04ce203419e884719b220b419c87dd0bee0cdc40c81b90c860ddc6ad46c182de03ca357c6af0b090d963058a7286c71974516402f805a099c007800d001600bc19c87f0861f11ac29b4115818e0c72017c829001e0034005802d04ce00bc02ec33b0fe100be02e88210a163364416800f001a002c3ee85e106c620642c5802d07de099c3f78115067a211c50c8365061e16fc36080cf102a00bc0da871d0439205632e883c8d83336441683ef06c62064007800d00161f742f0802d04ce045419e88470fde0c3c40a805d1042162c2df865d15c21b046a0883d8cd6198c4208d2f1071205615c81b904391c763ff87f7003e0ae415987608d83099c007800d001605e42ba816710820f9c38d837319550c3e1b2805d1042142c66c882d001e003400587dd0bc2162c50c836310320fbc0ef81db005e2b84187817902ce171e082821107d50c3e0ef81db19b220b42f087ff0fee007c4e689cf016e0c3c1078c55141900be3ff87f7003e00ba1b2c05d1042142c66c882d001e003400587dd0bc2162c50c87ff0fee007c2948b41019e032c0ef8beb139a10b420e87a3093d0c3e66c882d0a16146c21685e10b161ffc3fb801f0206033c0658beb043e08840dc82b31a8101862178c4e80bb3364416800f001a002c133882918fe1fbc3ee85e100ba14c4690854d1a0d017666c882d001e0034005802d04ce0d8c2e38841105231fc08a833d108e0d9423988390de61fbc3ee85e10b1616d43ff805d003e0c3c18880ef00c2064c360881d085e283c39c8c0104de320458746c1801e0034005854d1a2e1404297858708b61b0404582af04ae2002176c6f30e0d0456006800b001e1fc2030c06100be003438e80890cee138c12e852f0a6e0da408a86ef05da0d5238ec05f00ba022c153836905da0e3a2e3c36504ce003c006800b0fba16d41e580610e361974675801d06c6206466c882d0c7a2d521b2c2670a3a003c006800b06c6206401683ef102a203419d87ef0b8e0d9442045c786e60e5c37b8b0307ce19ac0bc8d0e86cb003c006800b005a099c3ee8365101a0cec3f78cd9105a178402e85c71052153440e80451a4203bc40445c784ce3364416858b0a5e14c421f830f16e216f224ec0451add0d96005800f001a1eda1b1c02d04ce003c006800b066e1fc2030c267001a02140778afc805f033c06589ce805b) (ReplayFast.packedGroup 6 0x171c04d869f0e3e230439188bd013202742c0855b114217ec2858727113a1c0c07b808d0ffa01643a987570e8e1f5c3a7878300b6149421f8445012e03540b18159112a087c15f888d03f21a9657d85d6843f1a8c37f83e8812f2114046817b0ebe0adc57d86a30e361bfc1c883e880b717ec0b285230af213a423f8cc1008d016632082bd0d45002664585c701361a7c38f88c10e4622f404c809d0b02156c45085fb0a161c9c44e8703108a1ff42248ab70a52059402d85bd00b2164c2c8851b08f202842668009043d016622485fb0b7a1b3c2858529018e211404687fd0852016444a80d316de1cdc635875280b721140468a9b0cc60f8a02cc07900f601f44548059111a0afc197805b19b20c5a02dc39115e1016604c8097068a047c590805900b626dc2b6469f914a154466445c78a72332204dc09b191503e632e8708813701e403d807d18762b9c44480f906620cac44e809b112903e63728c830f62142c444853f0a3a211404e8099011a1ff407c889501a22b7c294802b0b021594238869f0dfe1a941bb80570ea61d5c3ef8cbf0dae21a422685c700e20e642bc8309052e2e622e3c08d108a1ff43a98cbf05c61d6c3c989e51972273418481790b8e07aa352c0d100562114046889d0e5a1c9c45e88c5185e1a9413487bf0ec61d243ac874f0faa1e0c275817d0d5204142fe804a8f7f199c1d68b988d4b211404687fd00ae27943ea89cd09d6199c5df86a48d3f03440158adf0e021a7c3df889c8d3f02343fe869f04d6015c4f287df139615e40bc839b07cd272e422808d073a2b0c1f347bf91221cb455c88bc8d3f211404683e507320e741cd83e38e92087e3ef857881f31ec4444853f0dca320c285851d013a026404687fd0136227410f86d713da00ac52b8a9b018e231439188bd0b0231ac2b280570eae1efc1f189cb07ca0fb41c8869f01f222e418b851b06aa109c6ae49cb8056031c54d86ff11221a9457a84cd0a491a7e1c88317067222421f1c4710dae14fc15f888d07c61c0431e869f19ca22c457b843f0c2e272a1f1c3df07c6333a672c63d0d3e22c445c85bd0c2e22d43428a72999f0f9c1b9889111320ce4590c3cb062d27b63d888890a7e026c44e86e51906142c28e809d013202343fe89ed0e4622f42c0856508e231ac4f2874d199e033c0bc8527020a059c590804a98d70ddc6354ccf8e06211404687d10fb227342758579056e149421f8ccf19821a9c44685d90bc6272e4e588b4999f197414c871b15e30f941e58af093db1ec4444853f013622743728c8300f201ec03e88a90a161474422808d118a1cc46678c2f0aca33946a08d29139a2e6445a828f0cba18241f289ed06e627ec44c4ce581362274641808d00f601e43fe807d13ca0ddc380864319ca22c257bc6d70a1621143fe85bd0b7e11340d184310e7e028c28d409b8dca320c3d8850b111214fc28e8845011a1ff43968727117a23146678a570aca11c404d8af70cce30bc4e6875f13ca1f3c3208d1d0e02353e13486a8985f033c2ba852695ef1c1c2ba8af70c821c0458fc2690d452bde422808d0ffa015c4f287d5139a34745df86a68137026c04b85d90bc617f457b421f8f62222429f8c830a16224410f802b018e295c4628723117a2a6c57a8525099a33044468a3903aa07e445a85e30b852bd622784cb116a3304534888c9537135c617421f8f6222441ee850b19061b6c372807900f601f4454851d011a1ff458f88c50e62333c2b28af51536226410f837713ca35045cc870b0cba15d469488b513f627b26a0c845011a0e7c1d089cc843f1b943d8851d199e159457a8c83108a027404d808d0ffa1c046a086c70cba2e6410f839f139a27943218ae49537211404687fd06e60e5c54d4b1f9122320c39188bd163e22641b98ab90e012c7e3d888891122142c64186db1a9e22e438d8685163e22d2641c7b10a16222429f851d013a026404687fd0d9e1b4c37986f50df2231444c88b90e461c9c38f88bd0b0222744608565066211c46a7871b0cba1a1445a85e314321a8c35082bd1905357646088bd013a025c38d865d0d0a22d42f185bf0b7a075421f8449062a228419c84950dc218826a7c391079627dc44a4d29908a023461689cd19f70e7c562c66b17312ae631e8ae48f63027404c88a50f6223042a785808f63222455c88b10a92322c6a788a5013a026403d807900fa16042a688a10bea10bc69488c51aba190c5628d211152229404c809d0b021534450842f0c862b1445c863d108a02343fe856d0ad204ac2598d690a361bfc36c850d0a1e1d5c39f819703361ec41af8cfa9ad302343fe80570eb61f543c58b0f180206ec0ce85170db52b1636a858d0b1e2b1428d4d5d885e17d439c8a270e0216a42c6858f04da2b12694c5490e461c9c45e889d0c7a34a439c87010b1a163c1bb8ac49a9f229404e80990d9e1bcc46287230b0222f42a6863d0e7222826a2c0570fbd350631d87009a7f1bd41b987009a6b0ddc1f24d2b899a135c3504d27896615a2692c6051395348e2fe8adc9a4317d45074d178d3a0fa2687c26b07c908b618e822d062d341e0a0836c99f7050444c4cf3828215ba676c53d1ad50ad604d809703f20d1412041d7856a075c1104ceb869230ea674cd2b0cca1b4438347438e860baa672c6e1187533860948127015a)) (q (ReplayFast.packedGroup 6 0x183636f89131aea243448584b1095612cc5c743518dbe1b744878699122614742858d75121a242c25884ab096615b46b986f1123211cc48886e70c1a15646bb85cd087e3574482872b06a233fc464853f0a51357636f86dd121e18f448589131aea15b46b98d5c9aef1b7c37889191aea242c489856d1ae6240c25886dd121e19746c28d771876362438fc9d912011b9e2b684690a0a1b9c2e98b8f16a605a42c286e90b011bc636f890d0e3e1c446bb871486a31cac378834306a2240406888c89b1f0e9c4804d8d874e0b841854d8b81ba01fa5c7c56d0a0a1b9c2e684690a9e14c42c0816f01622e3a373c6ed0dce15fa6c4c6df122635d4485856d096605bc09e8b4d00fd361e37987969b0b1a243468679122224646c1c4731229360613982d89aff07d45554d7d8c762ad2521c729148535ee0f9823e9af308042e74d77855a1b7c6ba890b09c215b40b88c3a9793154c5e44d758dbe15a44854d738012050409c813f096212ac2598c3b00d21fc412a8d6d0c660ab45e2827f06d135be0d382469ad31b7c38889190de61c2c1c88d689adb002425984ab0272050403489ef010135a600486df1906240c55c8c77120224141a1831505460a742068413029e1ffa6aecd3f1205350636f89129a5318cc4894d1d8892177c53c4d17878a336661d868b1225333e48182e112012f264eb81d2871f05cc1ea41d38dba1b7c297853119b21b9c4bf8cb3199215a426f807d0846126c1c7871b02e622e45e4800b054a345c070804d103206c40e980670502333c25b4d178a621c864f6856c871f14bc2988cd912fe15a421184df0e421b7c3878cd1071d33ae4a1863d12790e3e005868d054e12dc0328067071e15b41b48ce58162050a66cc0090e2a2f343884ccf8e3618cc0b982a500170024008800a999315a465ac4d90976141a659c38b0ad1322e0fa83149907002412b880c98db0f443894c438d161c42389c68d0e2530fe22d852e983711bc5f8c4970932130421d4beb8e3e1c54004854f0a621c442978bcd82e6281a5e4c00907a60f4445c8013002a004440c800b0dde0c625cec04d04852d6e026824096a70aac4184b5181de14c2418c009106114862f0852090830b844204b4b8012052403448698dae21a200fc025003d2c862f58a00939f00e44e74afb8dea310a57bc03717d52bd64178bf095e31bdc5a84ae98dea31b2573c5ff17912b962f08c3e95bf19fc5ad43ef812a0fba569c03919652ae637b8b4a953b1bdc5a94a878d0a175a533c2a3183501f626f807c89df06b427749ed816232d24e5c0090026004400a87ec936f18f469f48c58012004c0088015109d230654e88bc8d8302c436048bd8012004400a8013102922e60048a669063004c41848b5874e297a458c3cb062922b6073833b0631229600c8142914327941f7489d84da09a410e4899835a073a44ac2590c6522460fc80e7063122360f883149113005c062484587262b4a41ec0cd020901ee2c7807a8f632f3433846a58cd62e6414a80968caf09b43b045c78366168a2aec3910e11027631d85a281371ccc3644009801222b204cc2690585025e2c585be811b06ac0e7407d884611aa03dc1990b4501e63f1875280b7005c0a140098012026c04e80990a1622942a885808013171c00488c5013633242ae88c10aa22294379805b113a156c4508a5700f601e403e86a5117a025c3d88895107a023444c865718751ff6385852782c6149a046c7fd011a27944228bdf19121c2c2ba89cc907b31b444888990caf0ed432b47b18bf61bcc52b8845011a1ff45a487bf139a279432088910e0209b46058ae48d4b016c44e809b199215742ad8551013a1a7e3968baa856b19745ce409780f601e403e8cea80b7026c6648551114a14e42858009118a2ba446086f314ae016c07b8845011a1ff404b869f0e8e27943af87831a8234a40bd8b99116a199c14788bd07d60cbc192888d112a182c15a469f86ee1bcc422808d14ae1c043af86430c820e7c45888b9117a2e64543866b1169025e04b809b1992156c4508551114a14e400488c515d2230402d86f301ee02343fe874b0efa1f3c3a9817b06ee0fa41978325111a011c44a869f116a2d5c15a83910c1622f415e87b08d3f1bcc2f484490e0211fc3208b0e87d30ddc380826b07d9025e04d8cc90aa22294285855b114214e400488c515d2230402d86f301ee211404687fd063e295c04b839d173222441a5888d0bfe0fa44e6875f13ca0ae43d843e9811a1ff41598c0d07d60f941368754812f026c03d807900fa336444a405b801223141d086f30e160024462809b0aea1a7a004c09b01ee322c39187270e3e22f444e88c10b8e1a7c2858009116a016c5718529005610fc04b816702ba0fa415f888d0d4a07540fc8895088b0c9418443e995f60fa41f588890e35025e38184450af22bec3eb871b07221ec202dc009116a322c2e3809b0d3e1c7c4608723117a026404e85810ab622842858727113a1c0c07b808d0ffa016c32e8a9b0e360e4404b84450f621f5c2bc8525087e173441e87470f0605ec1f483eb11130dcc19288990796225241ec3770c8235641f288b1065e181444647b1811a1ff43be875302f60ddc1f44445908a02343fe821f856e20f204bc39101aa056444a83cb11321bd41b98d170e01016e00488b51916) (q (ReplayFast.packedGroup 6 0x291a6fac3b506d537ce0fc833f0c162f3455e4df18d9218ec39c4def802200544124ded81da14da6f5c3bf11720cdc1de800b063137a60098dd69bcf1a24343800a9bcb19f433f800a9bc71b2c361827d05b137863c487569bbf19ec6eec7250e2d376e2598d909bb30ce45ab4dd788ca119c0088040829f053c0c94dd5825615aa429c0150022004c429482d840220b2250c4a109ca13042124c0f981e0d6a6e9c33919153746199804502052c161998b049b9f173c10088c09b9b1cd43884dcb8dc226826e4c2cd0d8d371e14e82da9b8b0d0453a4a8b8ab622b40738be7167e2a2c45c4dc3870e0e140344dc18ada15a409c8dbf895601a26decdbd119e0c944654dbd86620cac48e4dbb8bfa1a824f0c36106ba0b9c174837513c12f8e2e78be30ba536e602784928d3b0f9415b82bf0d3a07a412385bf0dae0d62374c3930dd1095612a80129b6f175c2e7860308d136d61bf837d00d136ce1da83149a1f23bc197894a95671c2452e8ab284e309c46874d3d84da34f26d8c32105c6076467c436786ce35da6d7c6770cf200424f7c9ef11ea17ac4cc49ef8bba17dc47b4009801227ba41cc009107120d60048834905b00244164829801220a2410c00910412076004881c8027002400940118012004200ac009002919460048650968b00245a2480d80122032402c00910092aa60048aa8809f0024027405180120142503c009140d01a600480688fff00243ff4dad84e2344a6d5c1d3122e1b844cf4da98a1a143c4e84da780120da41b58251027201a26d2c6090cfa368e22e85d09b43162c2ee85a095ff150457f427f84fe07426cfc7230e290986004801504c136764d9839d12ad1ba619286e8980b002460246af85060a0417b46ad8d5a1aba61ac009002a30d25e6c0090632174c5e685ce9b3713842b44d99879a0da4153871a9b2f0aac10148698da621a26cac6f31315364e37989b29b2318dc31882a704b536260048013002200543e54d85864a27fa6bbc2a504b512d626f8423096935d600d84af04b935ce00484ab0aae01a250bc611142d35a6076831c9abb070c5e24d29803203ca68bc6910e3533fe2c185850a9a1412672c16f19c92dee23384f916f533662c5873897d7244c5f589dd121530f630085ce963715142fa8b1a97d730f448581d30ada05c461d88b9054a1b8c6948beb0b56173c4884c518de61c2a61ec6ef056a2462614c13906d92fae37789190722244c3238bc9973624525c7c1d30dc52d6e0738a8a9627186c5ad4adb8656240255ac1710ad929ae3968c549487198c4e746ef8dde0f441e98a428ddf1bbc48183cf079a290e61d89bf9216277448946ef937e240437787110c1a24541c8888f10161ba45218904937f2404377871103a6245c4df8a438e4e2432510c377057a0f92502c7530eae1d7c3c48bb51a051bbe1568d170ddd1cae0c885868ddf074c48b860d137e241415689150722223c40586e912060f3c66c46e98dea0dcc1708ae914be0d643a983f703422882306c60d0e221c8c48646e78d021c4230cc61b0d99183633a891286a3142c2a741d38dbe074c48a860d06a1136e075807e86a31b7c0e9891506a2181c48986730b9e136c365829d0dce186461d46e780121b7c0e9891512260d44339860709b61b0c40285571215136e3738d7500121b7c48981d3122a192440283510c0e2ff426d8423096a15b4099813718762ab43f846e78dbe074c48a83510c0e244c5fe84db0ce6173c31886330d8a108c25d827314ce1b9c25a43518dbe074c48a890d0e520d4448385590aa714042bf43518dbe243448886dd121e154c3748c3b02aa2ad436f863b06a21bbc48543518dbe0d44484891108921b7448785df1626244a377c6dd0dbe243c32189111226074c48a8a0512321bcc1a88909185a223c40588510ada1d4c6b9875f12061bb61d48a6a8dd31b7c488891303a6245436e890f0cee2ad431d8ba91215186636f89131aea12c448545538dbe244448981d3122a281448c86f306a224246168729111e214414386791ad215d43af86df1222223c40586dd121e2ad4321875286a31b7c1a885530a6214bc22d86190dda30ea30cc6df0aa6074c48a86190a5e116c37480090dbe074c48a89130aa619e431988050c7214bc22d84570c921bbc25a46f19a7e2412377c6df0ada051c521890c8dd31b7c48981d3122a1ba43778c3b053635d4316860d0d891bbe29886df0ddb05bc2b6890a8dd31b7c489862f1ae91836394890c8aaf04cc2b6454f85c21b6a1a8c0090dbe24440e989150dba243c48385df06a218ec2a7860d0dda1ba4377855700a21bc403e85370e561b0c3fcc4d918791cae36f86dd121e177c48981d3122a281448c858b0de6223c405865d1b0a19dc61d85bd012e05540778447088624046ab89d08de31b7c48981d3122a1b74487858b0c6218dc32e8d850cee1fe461d85bd012e10fc0ea8537047e03bc61488e48c1b1b7c48389110dba243c2ef89130b1618322a7c6df12221b7448789070bbe244c2c5854f0c1b14bc21f807d15b50d4636f89110dba183448741d38dbe1b7448786990c7a0d4448481d3122211cc48c8beb1792183655a890683a735dc30686df06a2242434c86dd121e2444239891917d61c4437481d28c1b1b7c1a889090d32244c6288d750c1a242c373cd730ad9) (ReplayFast.packedGroup 6 0x2b1a57bcb9907220eac1cb888f1016241c48289090892150423d8c2d16be170c2c880c703aa2bdc18d80cb0682232262cc91111ca2f546678d8f13ea240238fc9110e3e14745768903121a31fc4728c590cba18c4259807d1bda14dc0778ea1007931663848c59120d3cb619988c898b30ea41d5888f10a223242a580450e0e1da4520844708fd28ce0ef8c588e3f1c7c519893e8e3f2f5438f865d0c6201f429b80c717ca2402519cccf17aa23a448d81e1060e031c519865d1e5928ce0638a330b853d3e0ae81049e9b13b423f4f4b91d20ca448d41c78b56071a7a4cdb51be93cde2b7862d06d93c9e73c87089d5b1cc42bf855b1d593c2e78589b4855f0b3c1574cad9e4e15a23eec3c9078e004a0e3c6e10b5a1f7478f8cad13f63cdc0e38dc09e6f16b43f88e878966109431884e31dd932b674389fb19593a1e6098259036212c431982ab0d2932b674384b1195a020a743ceed096601fc79b8e869e8f115c2124f45832216027a1cc7f119d129e2b685690272129c0344f4199663b1279fc585091e160a3eec7dd1e7b1b8448c4f3b8dc2245a79cc01104c13ca62858afe8fbb3c7c78a8bb70c2618542ec8f291a221f7279ac65d180d1f764e5883100260054005801110a61f743fa84491e6a19743198f3784a2370279acb990b860e440f08f33863a212a798c5511c653ca630986f31e513cbe29b80e50acd3c5672a8f149e532edc79483911caa1c24187865d02e63cb63188f2b80fa14da794cf151a220c3a78ac67919050c3e00a800b061d1e6e1db8f14858b1d7c3cd82c49e4f12b40414f25895a0052791c36b06da0a9412e4f218282276a78fc6e112253c766e182849e373bcc00a4b198a5e154458c4bb99772305a78cc54512c93c5e1b4829b08193c5616784109e272204788cbbb167a1c02787c37312b53c360638ae29e1724bc1ce89589e1315144b049c7938e3c1e192832911d53c1613983689e07197c1764f018e0a170a77fc5690ada12f409c80689dfb04fc1b74efb9cb207f40094ef992a60e744944ef784b20dba77ac92b073a2552779c13f0ad53bc672c81ef10b5396672c80129ddf19d471d4eed8c623b0c34a4eeb8102020c03f885a9dd311cc49e4ee784020c52772c9031dc724544888bf912012bce76189dd15e5200e40185309dc314bc38d84e308d53a0674089029dbf038c0054c098dee31dc60487069dbb2c0c482410d862a043418e4edb9062002c18d4ed9816200f260bcc17128d3b5e49f839712a53b561ce89329da705bc2b542c984960b241424ed185c23a8e1948ea29d9f09547434ecd84aa06c2525c03d007e292a604cc0912ad3a1e3198b531d0e1a52135c6a704d61a82742ce8512f614fc470429186be0a441ad4ecb80c604dc040825a9d93217c4974de19bc206ea763c957072624b25e1c2e1125d205645e8bc3102902b6056803c9d8b39e43834ec38c620a9c31b4ec1927a27644934ebf98b6197c4968ab91285316e49f8ab91251216e008885a95f3268462d8af890b7272c009885b1bdd3af612580811d7707bc0d84eb98c7a368275bc1bf03613ad604286949d671a34758c24b0c653abe09e807e9d5b1cc42c2816903253aae493847312593aa623989569d4f24cc1ce891a9d4b06242c44ea3874e27d2750c2550c653a7e12786369d3704cc09e8e9b00d13a760f08e309d37301c03f4e99862e0c5401e81fb0015123633f82cf1ca5122e246848b0afd3a5e49e839712a13a564a0839712a9050e00881429d270a9414f828495f3268457c89b29d2314bc50387109d1f05cc0054e8d865227d273fc0871cfd3a2e49b80d111993a2615687109d0f06c40404e858a9214f4469472b8e4e1caa5d8c24f1762004a741c17302e202cc03f4e8186e6241273fc08907b539b600a80131cd939f64ee80109cc7267c4da8e63134d39ee493832b11b139e64d1865f135539de29e88529ceb24fc32f8942900733942b540018002200a739c7330d92187a738c44914f139be008801c9cdb00444004e6b836608e2734c0af1c91399e05889ed1c9204a2732c8810e01398e23989b09cc315144b34e5f8916130421e4e5d838a0a1272dc2a91cb3094c0d84e57879a0f3c0094e55855a0a943194e538e5a1b22728cd3f12b5393e0b8856a9c9b0f4c1e880129c97251c49e893f08e6250a724c1490285270e4e189949c8f14f44bb4e45824a049c0a680c49c87142c4bc4dcd87823732720c50b126d120e24684830a5d38fe391857e81370b6404d4b2d965a266a659c6f3135d16b62d68cb29c7b2744181485b90b61f9a71dc069103b12ac40e4e398c6619244028c29980a30a271bc2a907b138d60b780b101e938ce396872a9c63177404b43a587460e944e64e2f83960d1c17b4def802637ba652c72d194938b631e85a29c570ef42094e2985ae182c1204e278cee19e40054e2588661254711c4bb084938860e08d7a953f140454f4e1f83e637ea70ec5cd0bae18141014e1b83920bda70cc7b50765385e30285ce9c2b0cbc5f44e1387161252708c3d30e35383e18985d69c1b0f441e980149c170b2c11c4e098c22173a703c3d301d20c726d1c68f1b4538160fc8a169c07038c18d4e01896618c26ffc5490a8a23426fec467168a0f1c1e488bc9bf718142e94de988ce0efc1de8de89bf311942eb4df7867e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bcc445884d100e0c945cf88e70b6e0fa452e8f6911dd3d96280888b109a201c34c85d90b5a3dac6f68f6391d61cb47b68f670cba097c2db8b989bdb1a943798b9f0b6e1d6c4f28a5d0f3e2734161815d07d52e7e321837717050fa6280854d0a6203bc7138f6f0d6e15fa04ec09d05de071c17586230bb216b41f4832906663d5457288ab0de6162c5848a250b6e2e7c52e8f6912e12e7e4928c6111ad0fa67b188ab15ca1bcc2ec8f550b162c24512894f0b6e2e6452e8f650cba3da41f4892512e205544868d8f0a5e123c5cf4d8f866e116c22b8deb1b1d2e7e19b8b9f1bda37ac4338e989edf14bc298845b08ae03b475088189ec70f7439988ab15ca1bcc2ec8f550b162c2451285b71ec62974242848f1ed214bc4b84f6395ca1bcc7aa858b161228944f285b71732297432e89cd02ba0fac1f382b106e61b2449d87bd8c96370204ec1c70c46140417782eb0b5a1ef47b58edb01393d560ef866b012d3d0e6028da6813b14047b5809c9db71404359832f0666226c7b188868d67024c04785d9044207844498edb11361cb419b8dc31eda1acc33b8f549db7024c0488edb07d502762ec86a515ca1bcc2c58b09144a16dc3848a5d0cba3da41f48d631eda027419783290666252c3b3cf43123902767b685d90b162c247b28767013a252a7b6c5010e5a3d9c3258ca09ecf01a40c78f3e841f0944034409d82aa162c2a68f5f123a31fc2978531119e10fc22d845701da15242e0884f15ee3a84107809c8ecf2b942ec858b1612289423883eb07ce27943a983730f863d9c5fb86db0ece001422885c1041a1bfc2d14f6b8c9234d276dc09301220e441cb83ed112e0dc45b6836b0282349c3d347bd911e17642c587bd161300e401b85c08f7b1bcc57285b714ba162c3528a2507d23da46b1816512123d7c5eb8f650b163d7c2a689050f7a2c242e047bd87d624041088c7f11921eee2a481048b6f162c3528a250e0a059c04b85bd006e134c1f4cf690ed10bbe0e382eb0c46266447a86e30bb21eec4c686f30f7a164c2c886d50b6e0bbc1f447bd850e19ac384839107520e7c1d6893d12a2249c1bd89db19560cdc09f8805176e3b6a177c4c914ba30b426b84d3072225cc2e1854d03aa0784493852f1ad214c418a8457008203bc1778ecc8b6f1b5c37981551ac6059c2ba81650e1225cc32e85b70a9a3d7c1858951124e0cbc1f3852f06e614c422d8457127a03b401e82551c710fa628086f310de22bc41584710ed21d8c3ac853d183a1ef439f87830862146c05b88d902f6156c7198951065e0fa23ddc98d0a021eec197833312a223647b1c55b1c651eee37985d908e220ac457886f0f761c243358a5d0a023d8c60e825f057225443968f3f0916063c40280691a6b12ac26342b9857234d27b1c7090cd6297443788af12e61da42a68f5f1ac63d8c4a883eb124e31fc29788d9087e15242e0821115ed307643788af10563da23ddc6f30e0a059c62f85bf0b7a077c2698ad30ed21eec60e853d139e113436d80a30862146a175c1c70c460bac47c89a313362cb47b5489984ea22627b5ccb3132222dc43b8833150a1c2c383866b15ca33dc4aa8f5f12ee0bf6571853d0ea2142c0b180a70a4a0bf403b89cf0f6a0b9c1d842eb9346071c4cd8b2d0c4632cc47c85d905d53d8e0f085c117020c22175c6a515ca20cc43b88b705d60c7c1948333125623747b18a5d1ed231844bb4f63906621dc45b83910e0a2f9c2de897709a63da2175c6a515ca20cc43b88b708e20bac4aa8f6314ba3da44bb8f5f13213da62ba87609ec72b947b142eb8d4a2b944198877116e3d8c02b89e514ba1f1c4e68f650aea25dc1758f67800e076c22885c085d724ac52e883310ee22dc3a389e50ea627345fb8d6302ca1b6c1f3899106e631fc17588dd014615240804f6583c21704184852302ca1da27b1c833116e1c1465c85bc9ec31cb454fc191153d064e0b4814703253d7e3968f5d8a023d6e2a6857e9eb30ed41b44f57818e04127aacdeb08193d4e6f583169dc713fc0344edd8a8a24d2463c32f0662231a767cedd1205284e18f8a1317953a1e4a189d91259071e0e38f3c9b1f21e474c41c7838e3cea5afc0df0079071e37081c69427030417b471f8b2216f20e3c1c715da1c7c2d685d912262d7c23886171426240c76785ab0b5e3a1c6c74ecf90a2202c447891515da24247aa853d0a16295c5748bde9b1f3b3c658c537091214c2509c915199e2f547718859112e24fc474891b0cbe2c840f087bf1a361c1c2c883070b86148c2698a1296bf244c38f81c70b5a18946c78b5f0b5616bc743862515da17647aa8391045a3b3c615820b05f232c43834ecf81da03bc767803c9963223c4288911120e32c44844b5f95da16b42ec8935127e250c32f85ab0b5e3a1c2a28709072208b40638b5f126e03b407787cb1d9f15a42588ece9b1f1c7c0e38aed1ea6363c7aa4cb18ae632c27aacc2b0e113d4e0e38902960315042248b0116bd1c7e38f8f3c9ea338cc471471f8dc21c7a7a7c07f109e020419b8eda9e9b04dc2b6471f8e3e245a62cc7490faa3d3238fc1c71e3e191c5db86130c2a176438f4af782ca3d3a38fcaed0e3e240c62c891115ee2392658c449173211ec2e183a90756164c6584af795ee19743198f51120e2fac4848449063a031c6764f51835e) (ReplayFast.packedGroup 6 0x186c49a89610d7231dc385894907221ef616b83470e5a370c20646b989fe35122abc6f3013602740a587070e1619741c88e5d1e85052e0a589ad0296245c0a589950d72052c3de8995186a069c2d68556986b052c3de8995013625146938ded12b2342c4238c070cba2c0a3dec14b186a245a35cc6b70d721ef44024d7d852a1c2261ac14b0136186c4b581c7133e269c6be8c3501350276325809c8aaf1aac03485571e9a211a66cc0c305ed200632183751705052e0a581c71336052c0e38b2d0136186c400863b1bb520060e3814b0136186c2ec8cd9100232cc59689671a421ce41378dbe9003052c0e38b2d0136186c10589fb116e20cc4b38d210e7209bc3ab87890376065c253880099b30b4c66c825f196636fe596820b1b7e376e39c89669b7f1bfc45b88331346259c4a087530eae16dc3528a0f0f2a1e2405481bb05ce0d6266cc24d0dc51fb63a687d1008e3542126c06707020724142824d049227ec2b68569027e3c9404184b68297071c0a586b70d7220143f687bd13191fb60a588050d721adc31d809b0c361ef44b08cd9131d1ef62c2835d828e15b20a5c14b0f7a1fb40d381c7131a16b435580690aae3d343f3414b8f7a1fb40d3809b0c36082c2ec814b1bb636fc1ae4ddb834e16b435580691e9a155c3f8414b8fda1ef4576809b0296376c6dfc56d0ad204dc6df4ddb8bb2186c0d3820b06b9155e2ab884f976e2026739801286bb263c4b08827115621242c581970e72283c3218de0834f006c6ed414b8b5a186c10585d90d5601a469388091e9a16b435580691a4e15a44ee856d1ae604ac0a581471b5e213c1cb8373173e2c0c1ae835b0cba0a4c0d382471d421e643d387a50eb5213e42788c51ce719e47504daf8e5a28fa404c9351026225c49f842f0b1616946d0826f0eb61e2c0dd81971e9a1f2a3f6c7bd038e026c3f68809038e36bc4874809921e24f46938ded12a2342c5818f350fcd1fb63de87ed0136349c0318e731a162022739c24f180e197449d89d9124a07c475b4daf9a4e026c1698067038e186c0e48f650ada15a409e84b11b5e39f4281824b1e3a39ca7b2c93b1092093c6038edb1d6e19740f8838515e11fb63de81c701361fb4371480980fe202276dc1bf049e0a123f6c7ed1bdb0724169806300ce0d1c3968dc31db63d8c16482f71cfa030a3f6c1c91a4e0b4c34c85d91a161fb41278c071d6e19740ea8b99012e3b5a685c56d13ba04f40088daf1d611fb6105803b109e1fb401887a70f4a00fc6858dec9ec70d3c0c884149e6f12cc4314f15903203842984edb8e5a062451f4da7827a2edc0a147bd8f7a369a72ec0651c7538067358d20985330a40344da7838e026c61a86e29adf19740ea8e30986b02746e046ab89fe3daa04ec38105a609440e48284813702744d6809d186a071c04d86ab0c76188c3248995128a3db469f8958986b02744d6809d013620143248139122e301479b409b813a026c4d64bf390423804423409b8136071c3714bdd98262db42558db495070e7c67b4a598cd2113c2de420f866e0c5204dc09d134e071c4cf88fd0c46162c04d820f132909860ea8314841f14046a28dc30e5a17647b38f6d05aa197433b86791e7206245688a01125d026e47e8959041e026c63b894481371bcc1308a591e86019c25584fd15061ccc04d4a598de62962426c3c9078e3ce2130c5011a8a0982107c5ad041e09844a28373072e1bcc45f887f10762974384866b15ca1d6c4f28799139a05841ae8d6f06b5098660289fb1a4e15a442384b104b23c541b6813f04c120761278e5c8ecf12cc7a342eb9b6a369a06bc09101260faa04ec2eb038e188c04e80d70ece192425584fd0b5a131a3b3c76712a63d8c4c747678de62fcc49f870b0722369c602891085df004461a428d899616f2107c4ab09fa131a06bc09d038e0bac31180d7131a1bcc2808d45041e0a344a8420f8de62fcc49e870b0722369c602890e81af02740e382eb0c46035c47986f3041e23ac146c5011a8a1c1c32e8f6c841f222c42688070de61c1c334866b173e0a3206bc0d711561bcc04e87070cba0bac10780651039083e2ec809d01ae0bbc4a787070cd20bac38583910b162c245128ae5121a083c359cbdf12750bbe06b809d0bb222ac177409b81361b2414d863481af02740e382eb0c461acc1978329066614046a280d71db6223a06bc58b0bb22c247aa86f30a0235143838a850e1619747b6876712962b8c28581630db61d8c053877301ad083e6e1820f13b50bbe3798ae505dd1ace0e382eb0c4602743598bdd0de617647aa858b161228942808d450e0e2a14385865d1eda3d9417e894a9ecb1c2c1c885011a8a0fa45a78f431209083e1b48139041d1ace2808d450d66223a5eecae50bb21bcc177cf550b162c245128a85051b33dc385409d85de071c1758623013a23dc5ee898e843b30345cc828d052a08725eecf6312a60cbc5ee4f638a0235143968f6d0cee19e44e58ef9831216126a2c5ad1ed52f76379882f116611c434c85d907ba2e7c5ee851d07d23be45cc8a5d1ec601c46a285769ec701e43364bdd973e20bc43988b312ea15cc2ba853d0a1627947b4877f0f860acc1cf83eb173205ec14b822101fa03ec28d8bdd19d9027617781c705d6188c04e88f31eca140444585d90b5a3dac7b185d90d4a)) (q (ReplayFast.packedGroup 6 0x1e240dd424d8156093448c42fd87222df2126c1c70136187c2a680ab134226a44d98a5b0b16176457c863d110620fc4618621049a0f7417e83e915da22841dc83b7187e37ba1f4c70104da344c1f4875285fb06442a68ead0b0109360e3809b0c3e1cc477540ab838e0934055898c849b026c055899308e6263a055c09b038e0bf44ce89990cbe1bcc38382fd038e243c17e81c70136188430f8e63049a217c4b98999133a197c2ec85b713322674731897311b215d42b980ab094e24f46448ae91839129e1a3837b1956129c4fd8cd88157142c32f8b99072222bc41589271d8203445b787bf06f60dac67689cf02560b9405b80aa8b6f0d1c2ec81910ab6013409481270a7a142c05a80c70a3633b4213843f1732124c2db839109f608ac6e1840a90bf1bcc4cc899d0cbe1c1c48783470a9a26644ce865f07ba2e641c8885f11423b04297887908b6115c4468f4e91430d1c1bd84a706d627ec6f682f690bf2e640b38391068e153428e886f115e06440268c7f024e249c76080e50f7e0dec1b5876910be132400542fd85fa24440e3809b0c42093417e861f1cc626944508a4d12ea1bcc2ec87070e16199c3328c9311b625d4417887311662b8c0b180cb15ea273460f8c7899270d1c0c8855b009a3c340934a4d922226941a386f30e0e324c38583910ad20e2c52648a1934a11c42ec8dbf12ea15cc45988730aea20bc31e8b831142199c3af87cf1ed2353e2758d4e9b7f269431e882f10e622cc2ec8b83114236fc48848a18de61a8c3508b9904d22efc4504dbf868e269431e8b8306e21bcc2ec8d2b0a9a147443988b31cf2199c4ee87690ada05540b2815d1396217c46d8e0b1b7e24a2705c5490656346c08086d70a32168242fc2cb03220134094840b076e39a20f7c1ef1c1516de2ad83470322013409484930182139c27d86a700d20ac467b42fd849a026c0e38e630c3e18842db86f307ba17642d686a50e0e3b143858a850cba0e4417e8a4d0ece0cfc42f8ebe85fb11cc43d883711761bcc2c582fd0505293632e854d0ece217c75f852f10f22234020485f9042217a2dbc09b08e622ec12681c71cc6187c31085d9135616b435285b7149a1b8a2dbc58b173231e42db4a4d88e621ec41b88bb0b1619743348705149a0a0c63c8f68949b21ec45d851d0a9a1d9c3b4815502ca3c7452688df065636fc4964a4d8a9a0d1c0c8804d15162a84094892d01c202b40e08ef1128639246c68a4d03aa3b32778ca0b09623bc278ec165106e22ec238820b1e3a237c2a48af718f2317662e804a9e3b15341a38191009a2a2c5508129125a02b45f283090382250c0ea8d8384b206c2126c1c7013609344c7898d058f11cc4c9424d849a244412681c7121e093404d8d82849b026c39881c71cc6187c23885d9049a26944cc89531dd61bcc31e882f10e622cc4ba850b0a7a295c5cf8b83197a1a84354866707be3da4385424d81361cc40e38e630c3e1764163824d01361cc40e3861f0b1617645128b0908e61a9445d894312ae30244008b030cd23da477582829d5b121429742c7933a254432f82c71dd625ca163c6f30a1614f452b80590e0e2e641cf8c1c849b026c0e3861f0c42129c4fd85690ada04e409f8ead09f613d40348ebd0caa093425b82c71e493af66938ebd10b53bae2a6852f090a15fa6f6c1390185129e0e481c1094e217e4fd8eea8d7313ec2bf428388e625e204dc09b132e026c48c809b038e26841418f1d15da251c42f89b51352162c4d0861b12da1ce44d7863b0d7237b46e18069031e36ba42fc72d134226a44da8883107e230c2ec862311fe14042bf885f0a9a25f460c8ae50b161b6c17382e90ea61f241f4808b0e6d2b2e5fb8acb0e6d3c8621f8a769e3b026c48c828306f63c7242fc5390a923d421f4c42d0a2a1b6c17482e70e6d0a0e04d885f07d226bc79082831b813c864d78d2713f62094688884e90bf3c741f4c1c7013626844ad89471a7e190c4d7837315da26a42c589b5107e230c3a98757132e1ddc3c483e90c4625b41058d210376000c173819b06b20d7c1ca812e87d31f244ad858b110620fc2ec861b11fe217c49883e912fa306429e875114320ba4173849f0e6e10b4226841c9e3b026c4d789fb1a4e209412c8b6d06da05c409c8805109d39ce14d86c89cbb0a941b54dbf9b1e14ba6a2c0151975342e6da83b7082133de1a381c9047130d630d89668aaf0cfc44688791495026e2ab809b1359052e19c89128137155c0a5809b0c36071c61a4c798c86168c1368b82986b266c65989a3165a1c1c3858a850cba19ac1c888b710ee20cc4b389910e72244c2b4863b0c8633dc4aa82d70f7a12ec7294bf398f2240a359c095011e228c224847e8aaf052c0e3809b0aae269c4cf89170d662514379870b18ee0e444ac8c3513291ace2ec861b12d61bcc2c58a85085e283c2d0826f0c761bcc45f887f10761c1c385865d0cd60e4467b8bf31e4225622abc1c70dc6155c576814b038e026c68586b30e160e4476b8c35131d342e38583911d2e263461ac6b90f791ace2ab8aed029617642c58c35150a342c5128b0911561c2c2c587390c861aca685cc350aae2bb40a5809b0c36176435c8a850e0e1c2c33583910f7a162c2a2842f1a42009439c8ca71612190c5ef881310b2225c67b8932986b155c576814b0136) (q (ReplayFast.packedGroup 6 0x8b403c809b028627742d585af0dc21c3c3468c3b090606fc16f8389050a11b63178568837f1c9c588414381361c3c346822d0b5615ac370861700f2081c2d68c3b0906019c28287f108da219c53e862f0ada050c09e8727037d29f62b88e9f1d5d1fc6312876780fa15a2312ccd10a6d15ae3458ba8890735cc2b4435d826615aa103c22d0dc2081c489430f816215b2103c70f045a16b403c809b0d161a3418786170b5e33241ae8d2708de1894346868b1a8a1d9c10385690ada18bc09e84828ecf0f4c59f8d468c4b158c6dc435d8ece32c4005816f01d603bc01e8571040e18bc0d8430f845a16b4387809b0d161a3403c8625061e11b443386e10b561764284865d06ba24244b0898f0ad215b469a84490c5e04cc09e85c300d201fc0ea8eb6861f026c1878af91a4e11ac7978ee08e1f026c11686e117d61c6a1fccf1f04590d7600987f086a3225c68942358962218a116c09b00f2187c11683f90c421c3c6cd835108e2082c2ec8c35046a324c3468a7d03123cfa11ac35d046929f66c489cb002a004c429801115b21bd43f382e10a1629f261acaa30e2a0ab470683d319a90d461a887148e1f08b4388809a890706c403f43f9845a01e430f84710c42082c04d85d90e2a1c44156835113221a2c1fc8483078a3512241c35d131d0fe670683e987a632ea1a8c2ad15f232c46cd800a845b026c1fc872700f208d41168f12846b26944cc8953136e24fa116c09b07f21c9c1a880790c3e18841f4870f0d1a1974238820b0e061764241835d046a20ac457899d127a25cc574850b0a7a015c69387df19aa055411680c715c622860158578846b1a3432e85d90b16025c2d685bd03aa10fc4338cd5062a08b47038235007a06c43178ed289071764241854d0ece32c42978cd501de10fc53c8a2486bb2894450835c944b20ac457899d127a2544374892686bb162c5128b0906b9228636786d10da61bd4584893d1026250c44b893319d624dc48d88a11b4214f450c8325085a36141cd87490faa13ac35482bd14090fa604d83f90e4e0d4403c86210416176438d8c3507d11c860b68173024d0fa638d8c7907d220ac457899d127a254437489271a4e38441e88cd487d3162c5128b091a4e2ad466a83d106bb0d74390863d14b6368469f889b07d10d762c58943112e33ac52d870106ba368266acd89118a30a469f4c7987221b3c36886d30dea2c2449e8813112e24cc67589371b4214f450c842d1b0a246c70883d11b1130d603c861f0136153457c8cb10a5e002c24283d10ada1604672818d13d90fe603c83f90cba1cd41ee85d9131e24ec37a8993131a32342c58a250c7a296c58483e91b4130a6008801319aa1f9a60ec34703820bda390ce430a9e24b21fcc07906a2188404d85d907f21c6a0dfc07f071206fc0d8822b1db51bbe168840a87f31cd41e183c507fa0fe400a8011139620c400987e7007600742c58e6b1c590d4604d807906a21c9c4ee8f128d63250c69f895686a301e44ee809b0d620d446cd871a86a32eec596870f1b9a0d42358c0790c3e026c658845b0ad214bc27085550e36373439042459d92269a0b4c9fb00fd01e604d80790d61050e2b6858502d2051c0a14079813601e437086ee80f3026c614872300f235244d641a786e61bd469f83590c76091203cc09b00f21c9463c81a7165a341c1dd87250e2e19742ec89a312ee307423d8c3511f1341e04d80790e4a2a8c63c81a719272cb45dd835192ee25041a8892a983b2a8c38b892b0cba2802253c8b30d66227a1aec26d1a2614542534079813630a460e8c79034e2cb434c87030bb2266c4d188b7106625dc285853d143201e41ae896680f3112473887390b820a5c337864300f131e66498c7899b3035c44d4ccb8b820bfc36d4c938e2232c437386b10d063a3a63cc7110dce1ac43418af9061d0d762808f3f1c7e156c1ae8cca9853069c4c84af982e605c457c8570983b069c04d872313212df657b804505852be66588f2a949b063c2c249e3879a208404041a7834e1b8a3f8c0110fe1069e04d8675034e1adc38841a793c6018c04d86750c6629340d3806515f2213c74d856c95f33b2c2b64ac18db214824f1ca4d13c6026c7778675180e18c475984b31092369c2b64a4d93c6026c33a8a4d00ca018c614863104b227ec2598848949b026c33a8eef04a238e2521c0e1007927fe1b3857093c7352c04d48a18cc6025c14586a28b6f09442db89e31049217e0ac817a8d730c941cd89fe8b6f0944683424d854606bc10441c78282020a055c55b069603040c68b94813702ac4cb80ab123202ac0e389a11352026c4d98a5b0366176457c863d0b16220c41f88c30c3e188412683dd068e16dc1f48cb315da0dec17b89fb1b82018c06145b7868e0f740d98883107e230c0c8855b009a04a405e83e919662bb41bd8d270b02209427a856d16da396c09f8dee849b02ac126897d038e26844d4809b1366296c0d9858b0c7a220c41f88c31cc6187c2388621041617644ad87311a7e251c60c853d1432129c65985b711c60cc435c8ae10a4a033c065885f00b206dc521485f8ea627943af87d10cc61d3627586a08d7311c435c8ac102ee3cfa35cc75313ca1f5c3a6857900962bda2dbc55b06961ae460282f7017a030403489dd0b06061c75e44a78e021b6c1bb8757033a) (ReplayFast.packedGroup 6 0x3f7e0d782029acb2dcc34283d311792c9e17c83cb1aca3ab45934f6b932227747b583cf0d0635127b5c9911d5a1a0c6b28d4493ff2dcc34283cf117a12c47b5823513fd3f765ce81ab04113f6e6888e6c9fb31d5c3a9873f10ca034c2884e578dc22542706c3d31c1a004472b4fd787a63e327eac6e112213eb641988b712aa24ac374894084eb09d412e4f9b843e0f92737cc8d149e087c3514e4d87a639347068e6e9c2f07e470b4f8d81c63e6a7c5c2e7159521963af873701a600aa01ac039006a33b44324c9d8be626c47d6899c8be717cc64e88fc8e331c644d8899d0bea25a238cc7191f1625aa7c4c96b085e267a4eac9d513191a0e0e98682981f0b844e2c373181d1c662f78f8c8d0727147c486830e320fe449d8925129e0b841c981a713213f4e67685bb060d153e4c7850b0a9d3f4619289509f133e244c8454f93ce24ec4c689250b16153a7c4c68d1f113f3e2ee899a9f9b09b42d149c593c6264217fc52905fe1702187c32513890b7e16f830f06390b7e18a82df0639384e65a8e129f97175c21185689f9330ec51c82ee9f8f00d43ba4fc58c1e2d627e1c63d1b553f064b986e112113efe49e8fbd8dc2240a7ddc32514bd3ee67cb89651f6f17d44cc4fb58dc2266a2eac6110ba93ece04280891ece2dca7d8c4f70d8d368e0fc8da280f3182403c4faf87760baa7d6c5f711f53eae31e88fa9f133e2438d4fa99382245a56dcadb11913e9e1a78bb29f4b26ac2f7899a9f4709cc2054fa188b210927cfc9150bde243a7cec9f11e713a6e69385690ada12ac09988051d353e6e19d83169f330b4c0e482429f2f17742f489629f2b0f3438d4f9385a6090c14086c69f23259c2fa899a9f1f27b429b4f8d8bf6258a7c5c5f1133d3e2638883c30e69274e4e98014961b061458648ed8bea17dc4764f8783ee385a7c2c45909212d663448b589f072f345ab4f819e7e108c7a14f7f8d1218e27bec94314be24b27bdc3cd1a2d3de623185cc9eef08042e84277810a09da556caad00253dd6139825c84ef09dc1b74f7385420a742e74f7185460a9c2e74f6f84a2192c3194f6d973224627b5c4b10d0e282a7b4c4e109be2b5a7b3cf431172281c2e74f65855a1a4a7aac03f0082174a4e9c46313a53d4600a80131db53d3e60589669e87174c5a985cc9e7f138426f85cc9e77173c27185d29e6b0bac797c0671b81389e71388050c693cae4d4896d1d5326cc2f289a0946b28d47544f258bce2b72754cea912a53c760c781529e2f142c4904283850625d2786c8db11be11cc46c4e679cce254a73ccd6307cd28d673c8a349d5724c475589289d5b3ab409f89fb1dee01fa756c085010e3ab2778c3bb0e293bbe4d9863d1341341e68389109dd70194031865a9dd320cc43b88b70ec13b86415886f115e1d8276dc041007a14da76ac2cd1d9707d41204e5d9cba0db2764c0ef00153b1616682408a0f126424b84c10a0d3b061828be51da9322e1e38c8a9d7f27b42b84a8f81ce2a3a75ec4c50879395e01e803f063133ce05e80dd016505a64f180131cae05a2501ca030cb520966798824964f20c40058b2715b127fe4ff863884ef09dc12e471f889a1c7a75ac3cf0e293ace15b86a293e30f3c0b449e393c605044f84169827e3bdc04281691d5b12cc78d49e38d1a095c4f184b30c713a7e01584529d331c2c38383910cba2082738cb2d0db50a0e14189729cd720147294e679d522542310c7150c421c4272dc243047e0a741044e4983a62652722cd3f129d2cee3658b3b0d891c4e1e187128feb004400a80130fe938f62ad81870b052e862ad85011741374637b854e960317a45804cab8a963742582c5ff16090e0e1c18caa9c730c1406a80d31c791a76138869c940b29bc5024cbd812a32f2620c54b1881278637a89e09587024c5614ce98ae633a25daca6f1769211e19b884686a3204c1a842c581260b12673c02519cd2c662328b189c5b0edc78b4e0b82de399a42dc01510b535b63168d6c8013096400445ed8bba1a9224ec5ed093930a600a8c289c0f17847aa4a1394262f526f6c0831e9d2a2e19d8a8a9b9b17bc71649e38d1a278a67bc2d119ed2d6e2aa8b5a906b080441a4bb986ae2ee26bac0891ae936fe3818aec83c727943a989cd03c61cda5cec34f173936e6048809307d9078e33181e30b7d369e33183f70b7d351e33089cc825f1ddc0974acf8a262b3a277c4eb0d4d0b1e76184ef0c6d030e4c6898f058e265a057c0af0292030a69ac00b00223912683c915123211cc4874cd585520822664c99d0cbe268265dc0871d6932c60098e6e9927136463cc4bb0a0930d6217896c97530af45b24b69928e3ba44a14b118dbe246209ec1d302792be60d5803e94fb142c47748479bd63a623b3c7670a5d1fc625185688c431a2c3f841438b1616f42df844f03ce1d8209ec1431e76050c4d68af90136050c53e868b0d1a3ce44cf80790c4225144d886f50c7a349c2b68569027a04cc2558629108e01a41688b691db52be60a18959133e01e44a289b7136129f60a189ad0286267c03c89b10c7a251404d871b13ba15b40b88d3f1e720f0c4ac47f187860f1479c474592ee27dc46e470f92aa0c9449545af8ea2252a1fcc3d10e350e261f283e70512055c3a242df867603ca0a1c14307f108b63938aa2840f15440784143840e)))) (q (q (ReplayFast.packedGroup 6 0x2ba459b8acd06b20d6c0d080a5071104ae19287031026216444b89371c8224fc17f853d0bc61b3c50c812b06060c1471c81e701aa11341f18c52825724fc2f18e41126e14f444b881310b20bfc3678a190e060e441cd839907c62b8c1808a2a8153081c0f187230e4e05a45b98685072202a44a1892d1fc6255a054c20703c61c8c393816916e60e4434282890516078c391872702d22dcc63d81a71266226c40b894905c2153c5748795015218f41f48950815324cc37a8b7307221bc42b6812b199a0d841438247015206a46908e56834f078c63d8723034e1b5c1708ccf126a1b8467587391279069e5b983910d0a069c0f18c7b064a2dcc1c887271026216444b8935060a288406385310aa223342b680c9199a240c72a86e10c7624f462287388513081c0f187230e4e05a45b983910d0a0a24145c91d1236069c69f8ccf0c7a32fa144c1e3040e1c9c391816916e60e4469386850b6a1c0c1d2894b126611a418f89c11b7a3c1c194828b051218f472b428b96e617642fd8fb31ece25241c7816d0ab62eca144c53d0a160b8437a88171136153c57487770fc627943ce89c50d460b0414582890d21279e0af8360938b0b8454d867105260a5c348c36102be0c2a234c94b0a7a142c17086f5102e217444d85af0a9e297c53181d501a636dc6718950874b2dcc1c88685064a0e9436986d905c20b941718ccf1026216444b89370a7a31ac53187530eae034439b876d0172146c21686e112790e965b983910d0a0e940d38936874b0c945b98d2707221a14285853d14c60c0c4fb80d503aa069c64380d7150e36dc67585cf087e11a42ec85250c2234ac59088e882d3278c4ff816913e2005400580111396231456c87a70f4a00c400e80410a6e214c17f86f90bc6142c29e82ff0d9e286436983251a060e941c8839b0e361d7c32e87cf0d4211ec27543a594420c1406a876085ff31ac17f415782ae3132103c20713590b7e2dc83a50615081e10382df1b361c4216fc6911776081c16f81e31cda250459781bf12560b844aa839313891b9e0f1822d165e231235cc853037e252a348c20705be078c75a8d2d0d221c543888a4f140e3a4427085370aa23afa348c2070d223bc44aa4691840e0b7c75a8e6d14e2268c4bb8d2d12560c9437389ab0d22190435c8c6a8d2325dc78f869085ff178c19282fe8d23268c4d585e3064a22dc43b883311021ae417f420785be078c3918727181e1a440f18723135615b40a0813f149e32dc4f389a3040e116c4b385e51e3e266a65bc467196e0f2c1034c0f83c61c9c3918c0f0d232eec59e86909b0b23ac19988ce997f1b844934cad9b12240c4668fd712352d0e6958b430d41303e0f187270e46303c6c289ab1346178c656831f0e1e22c46a9891303aa197404b8fb4995b078c39189ab0e4e25547898f510d9e25dc2f180870d7224ac1e58d5313f619742df8f2503aa23e4458831d068a03ca35cc6d30d9e178c45b88771066132468186fd13f632b465f86b9032e28847e9839b01a60c044e785c0997f22dc43b88330ea63ba406a8cbe9e2725dc0f187231356178c3938955116e21dc41984c918d60bfc4958d530cba3c4c7a8cf1f11013a2642b8e891e513c4e29e85e31e2639bc42b81651e510bfe29e850b0eae34ec43486d7089a0bfa789ccbd0d413a260b285789b0b391c607868f03c6354c3938723106621dc45b89ab125625dc4aa870f0d1e1c6c1c8850b099228844f2877f1b09366665e8b249b0b035c53180d501a2087c68bc17b07d5298e2948a630611303e16f8fda96430afc0ee8c4d07d50b7e16f8acf9d121c5235cc5e30e3e2dbc02c850b0a7a1c0436786d3143236141cd8fd885bf26b40f187231356078c39182df07a2345c1fc865d0e4e25544d189131ba61b8447c88811e491a4678f8e6485bf078c393872305be2eec7d683cd92863b1c4a18957181e24b216fc2df03c61c8c04283cd1ef627ec38d865d040e10fc4d589a30bc616f478f8b2c840f078c29b82070a5d0b7e348891307f20aac1e8808505bd1a464d681e30e4e1c8c34886b9103e228c49b8979159e252a35cc92b14ca22dc4d589410dd22552348c97703c61c8c39386911f2a197478f89bd006a24ac29e8a65165a22042858d9906e2399436988b71356266c4aa870f13462c8402c871f14321ae45024d3b8a1614f43a885910b263f6403986b88d23078c393872301123dec3488d1705523f2c6db8f12959f1ba449049e9884611a20f1c1d303c627744c849e79b36354a341c6010b99078e4f381e28c4b152446b41e383c626443418a4f159e34ec1e289e90e3619744de8f51087e18927a8c98f0b7a162c4c64d3b83c61a0c5278991156a34ea567c9910d06078c5278ab516e5293e0088f5083c726544c889dd03c6279e370890c90cb2804474454f95d21d4a1d1c2e116de1c7c56788650e6e079c1d180d306150fa63708bea83c73dac4c886830a9e35941f483c113d21c6c32e8971137a26ec4c780350e3e24ec2858a4f1156279c4c68d451326162c0aa8ae90db6286417481e287d31a0c4c8854f1a76349c1f44d3b8e3634ec38a454f92e23eec7b5854e93d31c944f44fbb9ed626443418b730d0a22f43888391078a349c39a8fe10b9e253c0ea893b1f7624927f1c2e1034d3f8634286090c161adc2348633150e) (ReplayFast.packedGroup 6 0x376058834f009a18441fc80dd001611741608499017a13745398a6d01e90376308834f009a388405880dd02e6061403f8b9508b2030424c84970982043e6e186ef00d102c61a7804d0396184471080b1010e0fa41fb8dc2816301341a781cb0c220fe41d2810f022615542ad855f001611740588dc308d20f8c17b44699b8618441fc800b08ba1b8455880f5003210ec20a849509ee1cba058c1cb0c22013405883cc87f307dc165824087ef037403f84591c490fa608781cb0c220d3c0268e2102260bdc173800b01ba05cc03f840b08b20f8e11285d2879b117427884948163072c3708611069e0134710855b086600f4058838b13d5072e0e583a580560e8e2ad897e851300ac4bf41cb8dc2156c0618113069e013416b861b16262e740d583231b8607040e5855b074600f421980c3009a186c27e828909290e8e0e5855b069e013406f80c30c3613f414481c1039612541c584c507460b5c3638241055608221d1c99115e625fa191c2e70482102c189820885cf022404282cb048222e420542c1869e01345ca8499092e062c26082919b86386c0344289869e013414480e108b6115c072803d1526002a144c34f009a0a241208b9d0356071c59f80df03ea002c22a8206838f08240448085038d0a2621f80c70dbe0b5c37082839cc633b410fc28312f9081e01e80f503cf07040f8823e83c70e2c2628d911321071e237801901e906a60b983da834f03740c28b7882d32d5c0fc8bcc82b314c40728a4e8287056c0ac8304825714f44a540eb9a42259a054cc35134100ae0e98207005602a4075894503c61a2c388872703522562054c02b0152081c58b81a712f61884388871512b21a3433a8f3907a624bc0958916815300ac0f180a9128a1c9c39189170dc225641b986f516ce26c2096c32311c104ae0aa89b10cba1b844cf89bd1752269c45f887f1076267c4de8142815300ac10389e31f3900ae10380a91886081c054802b025635240f18713037e0a2a095c207015200ac0958c6d165e1c4433a828a82572c5c09581a71a9204b209ec64b10e21b12096c8bb10f620dc4ab8979134a250c4968ec70dea0b84192813c8257278c5938d4902d100ae10380a903c62c5c0e381a70056079c09587110e2a1c4c35c81bf0cba0e44693850b0a7a3624008801313962b6437a87a70f4a00c42f182e10db616442c98ae90a9e1e541d1873700e204b412389e083cf31b437341a783c61c545678a4f02e605c40f3402b838e0f7458b812b18da2cbc01587150026272c42981a70a161b5c1738e0d063e0b020f3c5310a6e15c42a6807c838f1a644f18b2702d23cbc7d740a9840e277405441a99a7e18ec2b540eb89621a2c5058dc10ae23cdc0e340a983c61c9c3918207015203ac14482910352079c4bc8943117621ec4d289571c9a14f41b9871b0cba0a2c1e683a50dae245437089bd0b7e0fdc10f43cd866224547c688de874b1bd43a8858b133a0e5637089148517005465841e7840e02a40d481e3052203ac14487270516252c499889b10ba205c4a988c50dea178c708865d0a9e1c7c0f386d71f15079e28586f50db6162c0f341a985220a2476481a88517081c054829101d600ac14585e3034e1b5c36c82e705820c7c197838f1c220f4c32e8abf06290e3e00588311f910b0601a83730dea0be469f8ae90c7a3f046dc85e31b4e14f45328a190eae1d6c3a987910f321d7c1ca869c834f00d4148870305820cc40d3885312123f5c46941a786e61bd428586db0b16069c17dc8af05bf1b8444742c1806a0dcc3818d3f1b7218f47e081a795d21bd4285853d14ca069c2a7428b851234fc31e8fd51331087e708865d07a605542858703143216fc1f181d5022a2b8a015c29105120be44098859112e24dc720893f1b1214f42f1828b02aa384432e8059058200ac36b8a1908f6279410f87d109dd0b061988cac8057178c29e871f00b236240aa889710b2204c01586cf143239bc37d8f9a805714f46c48155112e216440987030db61d4c2c987d70e6e0b04015857915c10b060658cac85231a341fc428b912e204c38183910e3619743468d8902aa178c02c875313ca1e843eb87d1076601d415b8e8909dd0a265b983d11ac903ae4f18b268153078c3938723040e05a405480eb12861bd41e6413d95f634ea075c1e30e461c9c0b4812b035215a425980eb123a246c668800b0d1a34fc31d856d1d4202c442540eb83c61c8c3938169027a04ac0d485690966031c075893312a60b84668800b0d1a1c6c1c888b9053e3a344758305063e27046de8241047603840e0803a83cf395c48240eb83c61c8c3938169025606a40638325108a078c391872702d204ac0d480c7064a204c44b893f0bc603ac1718ccf03ce0c2451081e11bc2296c3708a2483cf1b5c1c882fb145503ae19285690966031c1828307072207540f0871b11d21a343178d891ae603ac75b8eda8353078c29885370a9a349c235412b8e0604ac490891d123624a442a880f11263c5c29e86f506e634fc574854f0c7a249c0d386e1199d069e3eb87950eee1b6c2c885930e6e0a440af8c31025a2282095c12b129624cc44d885d102e254c285853d0dea0b8436d8ae90a9e16442c9873701a633b44f2802b05bd04ae09586d305c2204c42c8897126e0bfc49f412b864a04ac37a83730726)) (q (ReplayFast.packedGroup 6 0x20c42e98df70c16181456c801d19d21bcc5a48620847b004c00a8011008200ec418823d0fee18ba11ec2d70e5a140430d823d092a1b342d9843a8c5f272c00a8013002200743798e6d0cbe005400980110e120e443db8a4b15b22764317465785ae186c5ae443b898a10ea317cf350f951886005801500260044310884b14d230ea310c1d31e72005400980110fce17d437987a70f4a00c400e8c290f7e1c0432b8c0a8a7f09041a38c3a869b188429c8013002a004401d862f10a614fc3f7834d0dbe34d21a6c6210c5e214c29f87ef069a30ea317c0150a72004400988188c43004c00880150a72206473b8f388c3b1404249456b908e212a0e5c555009a0d2c07280e10396010225ccb3b0972378a2afc0e501c22ab401e45259b2e174a283ca61184a03946f245039a4a11940fc86051e76385c6b48f55169a357476444f19a4e2092277c8a70056230a260c9310056248a25cc50300ce0b62242cbfd0ce612d4318447b9b4a002a237c7d51aa111a6285897088ab30640158206888f18ec5c1442799022472204c50b1ba10fde1b6836902e234ca1f1cc1717723a9a1d2ca5f1d160c221d1c87d12dd0b067b98aa682ff038c0bf80c1023d0a0e0f084470cc2170a0f7c943127a29ec49f41d195e23a9c38441a78e921f1c2858ae10a4a1dd400284528227090411f82d103a1043e5398d25077e281a06ec459086a1252058c34f009a02c41fb80dd0c220fe4710811300d2043c16b8e29173a069c4188185023e02f40f7845915f1069e27e83cd0cfa1314363410f809a0374308834f07f20b0405e81a70022043c2ad845d0dc20a0a160c3f7022601a406e834f009a1844710810f0ab60e8c160845910910e8e2198848858303741a7804d0c223884087855b1092043c02680dd0c22156c3708e131f41044e06e86110225046604b8a0d0cba337206ec10f0ab6157c1a780dd087e1b8419182d7162607544ca811903c726342ee898e8233263453b898e81bb1b8408781e3023202f41fb83a501ba02242ad855f01620d3c02683e3074609041608b9d035629fc17881ef0e5e2b420f1c3f7074a0374044810f0ab6157c058834f009a1b8414883e30746019c278824105822e7424a8dc50356078a1fbc0b1069e03040c58b78874b1b84058804d069e061408f8085021e156c2af83e307462e7416082f1077e2c321d1c2d7064725fc01580c285830d3c0268fdd04810376087855b0abe0d3c02680dd017a0044370829105960f8c1208b53050613f436384c509290a0e141897e81bb01341a780dd021e157c16083230056026c0f783a310621dc442d43a3816201341a7811f05960b9c1788b9c86470e8c08741ef869e01347cc81ef00d10b06026834f01ba043c2ad81190dc20a444bf855b0abe013404d81ef0507384c2b441ef869e013416b84fd16261254219803e821f02c41a7804d024a2a841fb8fa7017a061408780dd03de0a0c191897f03a6026c16043238506043c0588fa7030a01341a786110dc20fe400a8bf08583330c24b850709823e640344283816201341a78125017a3e9c0c2810f01ba2a84020842313e507be29a84571031043e1fb810f03de0b443f8806883df07bc058804d069e04940e9809b017a0fdc1208b9d035600fc0e484551c4a01a20f7c3f7009a184422e849909e201a4089c1c905a22e72087c0b1009a2a844bf40dd838207bc00940b1821e0c8c14180e501c20374089861d013602c41fb814501ce0d3c02682c1074a0b2c154823919ee0704034803d086612a47a343a580160f6c22d837b06da094412c8069007a10cc5d742c187860b02191c10f0162044c141861701ca038430d834f009a195419180b107ee0a0c07380dd0226187404d8617009a006c22b83a5092610cc6e18069039233dc749820887ef0d3c060818b17290e9672f84250976136425c410f8506039407080b1069e01341d2832308ae124c71180b1069e043c5ca818b0521043e1a780c10212043a191c32300790e9614180e501c202c41a7804d074a04240c58c3f00160a44219803d038207ba1f4ccf700d10e9614180e501620d3c0268b950182043c21980ad064707040f782c1987e002a141c0dd0226187404d861b0c2e02c41a7832301c60e9405a80c102120fa41fb8283084e1cac731821f0a7a0b021fbc4f509f6002c1de810e85070134058811307d2187430d861701ba031c249843f05050fa606e81130c3a0f8e04d897e874b0374089861d013602c41a783a517290c8e06e81130c3a026c058834f009a0c8c67083a5832225fa04dc02b01350c8e08980dd01620d3c0268087030a2e540608323090a11bc21183a485071cac14143a58b020e92191c0b502e6043c30e86170c36071c1918493196a0e96769897e8647109c1c58ed313760b0628d82078a1625ba0e3c4fb0b01044e06e80b1009a044c04380e50dc2071c00d8c1a838f02c41a78113030a2e5406e80e3009a0bd472d411381ba02c41a7804d02262e5416086e10322071c005845b08aa138c103801701be082412082d708120fec38b80c2838f02c416080dd069e01341658b9d048207040fa81c701c2115c76d411381ba02c41a7804d017a030408481cb015a044c24b845508ae002c07a82cb1d95072e00d81c10dc22a44009820708b62fc2089c0ad0866370c03482d10645) (q (ReplayFast.packedGroup 6 0x130c08d846704aa08a42a8897e84530394298411b897e14e47a289c2822f038417a803f08c6108c07086bf10720d1c08b86890b8a172c005823f0476061408d82d10cb6130c2b4858112fd045e1a3803f08c6020421184650036038405a86bf107202c411485cf0c72218c37d8117059608dc005825b030a15a41b58207045508a601f846303ee002c0c280810846119400d80e1016a1afc41c80b1068e18e443186fb14ce15a4205836b040e08a4115ce35024e14e41f9403f81c202f405886bf10723af411586870bae07cc5b0803e8457038405e80b501621afc41c8ebd068e0d9c2e685d70c1e07dc0f9822b045e00fc35c800b0e42219c0c283c50a7210543978551097f081c1f9c51b166a26021b3c0e101621afc41c8ebd0c5218ac05e82f5084a01fc0f981b084630ee41b440e1868e0bdc070818504621ddc119c6870d12002a118c0e1030a06441a386bf052212fc3578c1d04620224231807f1cfa25fa118cc1d068e002c3b882cb1f8a10345b9872e81c30d1c35f8291097e0bdc41c86af01623af407082cb0466089411885d31e76047c094843f0016031c769852d0eea0fcc4bf40e1868e0bdc60e840b0dce1b7c39587710d0e18e46bb836713f602cc06380e10eee10fc3bac77513111dde2e682270bad1dd6676896e8ee31bec7bf800a8e5705c467946e7868e102c1c88c1d00fe109423186fb0c72197450383b91c9e1a1457686e68df735dc15286f18772002a373c70913151afe0328063070e0304717865a822f102c08b82388d7307dc1158b0d00151a46471832b12611a36496832b11bd12d629b853108be159a242cbd30e0d0d762f789868107182c16b823a810337ac6ec407f80fe020c040800a859b05c4205414f829e265a0c1c6730c921b1c25d8630829f182c339814f03060b3432484ff0d8d0b360a7860b03062b7c166864b100a19cc2e6835d001627744c5435d896a0d744c542cd8ce61b1c27c800b1d3612120c1c6bd05a619cc0c18e3b1315060e169860b0ce601940c186910c61060e166800b174601943058484829f16fc498860b0ce626d434682b105ae0b4c166895b064a1a74034818300160f6427c8bd1128e16140c6814f03260daa34ec64909fe1b0a0c1c68d05a6182c34e88050d7e060c2c2469d8ce618c436184bb0d211a363058673136a1b145c386cb09f22b7c005868d0c9619cc31c8691896a2ff2346c60b0ce61b2c27c86c50c762014280864713422b7c005896d0c962e1c2df89310b9e060c0ea81f314ce1a34098895b064a1ce436786d70e020c0c1b88cc48d1b021412d868b9b6a0ee4208462f877227f225acd73096918860c8855b1f4d16fe0fc860b195116ce33f867d001515ae2c285830a02159229fc1e11681134e22e8bbc892b1c9c57e427384e60b6a21dc9a5125a3a7447d438f8036019c2628d9086c324dc1708920867b0cec5f342ef9572147c5f2428b94762f9211ec55b009a12520e5c4570395055e1e883d31b46002a020ce170a0607e46928a0702e60c6201dc70705321c2a018c34f14a10076621800a802310bc468400b8876004c00a8011001620c400e83610479007661d86e102ae197401d82ef0062272c4188013002a0044020828b1cda174c2ec8673003a1f841ab87a70f4a30a46898b828517005400980110f9608f41c883a7071d08f600a801100261bcc01889cb00821c2432e881482af00c445e89ca806300540098011001620c4145884b143a08f46f786f303a63ce401d82ef02ae2314197823d1bde005400880130e1219ac52e870b0f4e1e940188a4f10a615d44e682b913c90a2e0e98f3900760bbc0ab88c5065e17ac11e8def0026005400880410f4e1e94018800b03c20e746d8830919f21b4c36b82e50f2e0d3438485c10a4605943358853139a14d439d84430fea15346a24157847a37bc01d82ef03a63ce400a80130022055c3e58c3b1da215aa0abc013002a00440e98f3900760bbc2f5823d1bde1bcc3d387a500620a2c5cc870b14ba19ac19e832903c23a3418481570dae0b941718ccb02ca273c3b4428b847a37bc37984d30e0e005400980111cda1fcc145865d1ede18ba269c013002a00440e98f3900760bbc2f5823d1bde1bcc3d387a500621c140b384d3067a078404e834d0ed10cf600a80130022002c418833c89a708f46f783910026005400883dd075a0e3e4258ded18750cf619e884a869b2a1433484d30b850cf61da831c82af1b6436a85eb14021c14746409d83c20ca42f585bf0dae0c1c18181630b22170c62f8b0101a2034c4e78737190a28ca01dc43b0076231400a80130022002c4188361002600540088b99067a00ec381820b013a0e3c1ec409d83a63ce401d88c5173216cc4e5866b0de62974385834d002a004c00887a70f4a00c429f8ad9064a02743e582e106e6346c1f3835b0ed218840ab409d802a004c0088c3b1cda0274317cdc10f6d18864fb80d10db20b9417189cf0a5114fe005883106360ce461d436187220e74799403b80763512131c361153a098c123433d867a007201dc015007614fc42945b38026005400880411062182c2e9453f8026004476d44958a02186c24c403b807610ee6f7823d805622a201dc0150026004401d8831047a18bc16b853f03a608f404d88a8847b08f43fa834d0026005400880410016) (ReplayFast.packedGroup 6 0x2312460c5010e5a0b042d988c08ecf074c4a2891b117a23a448186e1127a17dc19b83dd10ea204c44b894319d61c0468989390fc21d9c32e8ee7118122a649d89370ab639044548fbd118b074c371891b12721d9c52286c10ad91d9e48d8337179a0c4c3b348bd83f22af419f8bcc915324ec2ad88cd0a7200747de81d3128a24cc43a85b51026225c42c893d114e251c3988c2f10aa2e7c34c8a8312822acc339828712723a6c46048a7805624e2079c17301e522862f389f50dae28022dcc6d70b720c1a442ca71037e362243acaed005621d243dc53d126d1e0654d8b428c7f135c147875e8be317c431f81b9181500364a288cd06561474745889710b236fc57185750ae600344e683ad143e0e92006c51d1d1625144668813112e21640068fbe8b4f0e741bb82710e0100364f28ae30ae615d43218b9f0e0209b400680b70a32307c2d3400d865614f4285851b001a10b40be877d0f021d7c43485108ecf246c3b38a4512051d9e48d83bd077e1d9c2b4485d8e062bb40e9894510aa21ec00e83dd112e216442e874090f7074c4a281630aea2b8a42ec39103a6251449c8287003a246c7de893d0dc617b45228337127e25042b48315096212cc0ff803d1b1100767de888510f624fc0e98945126600744a3885d1026225c42c893d10aa2e7c42b89410ce624e43a989dd0ebe0a1c74d8d888ecb17dc42b8b9f10aa14f43a8875313ca1d5c54187c10ebe1dfc384828f052e30341f58221036a05ec022876501f6001464f4885803a221243dc1d3128a24cc00e887b12052066335881890f7251c409889710b21b84576887b127921f64a38813112e216418f832f120623a43708aed127a219c49f887b985a21e65cf885710c5219e6ec81f90c162f32431c5ed0ec121760e9801d126625144a189471026225c42c8aed18d62154423876110af0e845a348478cce20661cf8708803b246c38a801d12811dc60e989448ecf36242588940821f18140878abc8e9b249c2f7892c8ddb1bcc51a428d8b160a3236ec7031e8113c601584f08b6f00ac2db427780563bb2074c2e101d1050637b86ec826b04ec13b407f826a01fa09dc13b00fd03b6076807e817702ec03f40bd817a01fa062c14100fd027e04f807e8033006406241458032051200bc017028903c600b80f081e7005c07940f5802e03d2327c45b0aaa14d22e1c3470ee116ae06a8ae28af31c1c6048e74889f2064480401d98da0f4c00e43959c8a24ea009c6e1002507f65ac88468027004c486414783a6245a00dc879111a01fa009c0130dba00ac0fe864710ba2bb431d801b006e051c1ca881f12fa228c4bd8975126e178c32f87071a562ba45ef8708872b18ec323802b10ba07f4009801b006e051c2ca8dab0a162bb429e8a65072a251c27789a915d2153c2f189e50fae1f442278d2b0af205942948f290b55113e6298857089e16ae2dd874c872b299429e850b006e295c1ca893f116632245748af517be2d1a1cac53d0a16295c53280370bc6197c51787f3191a1a843518167052a1d7c3b187cf0ea61e4427582bb160211243d081e8828f2bb441b88bb136626944a18979185a1c041ba86ed028e1d4a00dc64700360e520a3cbdf168e1d7a009c8390ad2004c2b684b3026f04dc03f401b803607f47ea401b8dba00ac42e8aed0c76006c4098897128a251c2f1865f0e0e1c0435185c3173209a45df8cb8803700ac79e802b10ba2bb432f8709005618ec42e8aed003616546d5401b87520eac32f85e30e0e1a84695809515d2170c65c803914ca1da2009c6dd03fa193c42e802b10721934323863b0ad227746b9862d0ada004c0a38cff0e6216ac2b6801b00561b8423589ed0aa21d9c297858109ce121c705834f122e245448c8ccf10c623a449f865f1b75218e48088e51d462442235c5310a6e153423545ab83f616c40d841fd90c615a4258862910ce004c0fe85ab0b9d219e2b4864f1ae5218e4318d2700fd218e7a6883890bb20e442dc1390ad92156285853d14ad214e21a8f8490970644424c55b0b01211e0058687118120ee1f283e713ca2b0a28ac6d50a2a168240ace1f1c39037e07180df102920c66c9802b130d20966f483bf0ba60c4c4164771870e102a089c77102252066482839d123120564e9807e8fef11942e643cf879e002a3facf0d11c51fc63208cde8fdf07cc50b42a5854a312c4f48f7e8fcf10bc4b240e9874e27da059c0b300fd00f6074803c8f97064439684148f6f22b40738b3f10591e9e2058f051b8e0c523d2c2cf1c551e862c986db03461702292c5250b991e566218c6d165e002a05fc0bf00fd0b6e2078415053e0b6a3bbc1f90c163e0a3bac3451c051dc600d8be28bb719dc33c800a851b176c330828d0d411cae2c5858f03d51bee51089e48dcf1a1c5d646bf867e29d235cc3c71a711956043808907ad18ae6698de10b4918964b4896308e62592307c36d06d205c41ec45c5920e215c48445479a4e27ec03f452d84b20db225fc925157224ea1f9c72d14990d9e0fe8bc50b9d0d76232852e85eb152446f422b9d0a08ac29c852e84b718944ca42378502073a117c6e10ca908ae742845f045337fc470854712d5046e3518e871365045e1ae898081c329bc415403f8d7e20e405880e1016a02f401f811700fe1b7c0f981c1036209e4316865b0ad2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37c304863b0ab226b444886c30d8e1cb439182b112aa26bc2a1850b0a523264067857307ea0e7c4cac6ff07c9224639488810cba19ec2e589af196615762ae831c8e53193c4bb88810c12224421f845d08b2265446e89c1135a26442acc5590a021ca42bf49c1818e150c6b5499581c62ab45af489182962244071804f11022644017838b1da62612448c8810b662ef2327c8810c12117c56a8c2301de193a2eaca451225052e440863b0296175243ec365110117560fc8da50c122d5c5238173001616cc14f8ed50baa121c36348799f2e3eda34bc6c5174a1a5a392c3491b860304678840e8abf1cb42d98cef0abd0f161e28dde8c9f16cc3fb80ec8abf16cc00582cf0d8913ce232846701de2ab407640838382020a1ffc34511210ff623284670abd0fd64cd86431dd10fc639684f909ca3284251814483571cb42638ca1028b0fcc03440df91020c7c43c887d11f2244c0e989ad065224ac0d58b3f0b6605145228ee7062a002c0ff8b5f08c617344c285ad01bd05160d5887911f2074c4d68329125621f448987b70c76220443e8913035621e447c81d3135a0ca44958b3f0b6637ac1f88145063e0fd40c8899087eb359c1fa43f190fa23e40e989ad065224ac48981ab1bd6220443c8b3f0b660c7c31d872d07fe0ff41f883f50c123ec21fac9770a1626ec0298561025202d44ea851a87e321e448988f903a626b4194892b10fa1edc0d5c91311f2074c4d68329125621f443c831f110218ec392833d115a22141c883c11a6232cc4d781ab035e0fc41fa83fd05ee0a140608b5b00d2188c27980f90d8d0fc6456833d1a6206ac44280e70c9e0b541f882f701822d6c034862309e62e4c361464f974a193c311472591f2074c4d68329125621f444089950e4a2a8a4cac977132a074c4d68cb3135e142c42a87fd006a25dc53288c0932b074c29e89ac9183266c454c643116e218c4d147fd8aea1ff2453c3bd077e002a442cdeb067921f647c8955065e219243cc8dd11f20ccc432c1d3135921763968dc3081e10340c782d500d1051630484f70d85005e1c18337076a29d44ed814502de005a0a2ced902de051242cc4670a5d20ee54286691a6d1aae5e68314801b003448140479ac605f2006c87503a6251400689350a8a204c44b88590dc224f42fa842f127200ac4a380470a36289c36a850d1c82143c31e86430b4a15a400f805712823784259856d0faa065c76c8b0f0a6e03fe21f8b1a808f24e401589471276074c4a2800d126a1514370893d0bea10bc43a8813112e216428b885d1ab218ec31e8ceb0c86250469387570ea6015c4f284390e9e1db43c487d50d562c3c6a88b1b0086011c4998dc301fe02dc6008ce30b4a1b6c0ce81ba81ff1cb405a88cd01720d240c8809f081e047c0b9884e808f20ec19780ff008d20ee41d8a83073e2b4c52a485d816a24e40158947001a24d4370893d085e074c4a285f51026225c42c83710dfe302c2d081b304da067c36b858d05ee1d5c1a8831f0e7e0f7405080b71d82233419d891a8ecb19a451145a78ce632a409e8a6683df182c16b8c550d8e1cb43fc400d83de24fc2d381d3128a24dc00681ef127e18244a1861111d2180c2ec84711026240c43a8ceb114e251c42a8d99126621f448d8765066e2334199885c8ecb24cc4818765069221764818875001a07bc49f86030c1233ac38089430c2223a42ec8813112e24cc689889d0fc2075432e85d7062a11746f5476590ea00340f7893f0c06182467587011286074c4a2893b0c2223a42ec8813112e0cbc4998d1304d21aa4273884a83df074c00685b5013624e2006c1ef126e003449f81d3128a204c44b885910ea229c4a389030dc224f46168879120607bc49b800d127e1b8449e88a7128e24ec5b4850112661d94432872d0c76217463386c28c5719ac6be8e3083df24ec006893f114e251c0e989451026225c42c854d03de007444289331f7a24f42c585dd0a5e14c421f80c716823b040f081e505ca2e7c31548859f7a2212018c1910e5a00c2442c8a703de2196006893f03a6251449e85dd0b160f744a38b690e5a14043b2863b0d861b3432e82d710c91d960e989450bba28345c1826d06a107be0f7891a83f715345cb853101de363a0f7c54d001a229c0f789430a9a003449f81d3128a30fc297853108ae03bc0768d8903f61d942ee8fbe8ecb250476685db03663a8431d85b1141a24f20f7c9470d3214bc21f8fbd03dd00760e98945064a0074499400d801a169e63d893a803b0be40e9894506563d2c48180b1119900367de88750eca00742d383dd126e11c4006887d83a6251449e89430bde251c5a48813112e216467587bf170621543a48d130faa353a3b3c4eb0d51003649d8765128e00742d389370e5a074c54f800c8ecb00742d3893b0e4e125444245a783a6251449b8933064a0be4409889710b221d449c802b128e0f8c00685a7169207445a780f70e8e1d4c3c1863f1a2d007649b8767003a229c4a3401d803a24cc48d81d3128a21d4381873110fa21544548b990eca19741b288e89153204c44b885915062e7c7df4765923621d40e989450a1616d4409889710b22e6415c865d12061d4c2e785cd0dc207fc22c893d013e338c3b24767927622a43b385010e5a23040c48586918b058c38547679236240c3b386e1167e) (ReplayFast.packedGroup 6 0x20ec39686e50c76077c1e283430e0d0f16372863b02ce1c241a1c9850cba026c36141df819e2cb41e18b091066230207fc0cf13de037c6598b2d135e0f0c41d88f901fe2374440872d0dca18ec238854b008a188c1a182b1059e2b9c11081df078a1b0c32e87070e12059c1fa43c584de139c27c8c010016167c0aa8ee08687033c59683c311021cb431d86cd0d8a1a5c27f865d055a28044958913066e2172186c8810e5a18ec16b830d0312063c1a183d1078a259a1e8c5010c310f161c8888105ae32cc4d780ff0c7611c402887090cba394c27f84f900d222e467b8912868722041a184ff0f7a244a1e1c0cf13450d0e44082d70e5a1b94067863b05861b32186c8810e5a0c345468912861b0e444408cb3135e1cb437280cf0c761c2432e8c550587026c4c240ff832222043968a9f130a00ac65989af12ce151406788330b0615444bb80351336142c42a87fd1151033e4328881019e26bc33d88811a5e264206dc2c307d5033e06d80cf1dea1bcc52e80ff00d601b41fa40ff81b6033c77a895512560c94186827101fd0c3606d80cf1dea2e6432e8881061a259c6128e46861b11c473040ff81b62554067892b1dea2e6419280ff051e2652100c5f5090103fe067892b01b6255437987971dea29744c883250b6a20cc440869907ea215c6b181651a3625dc1f5844505ca0b8c07f8c7b12cd03fe01b875313ca1e3439b87d103d62c3c2ff821108fe105c24040db9322220406d867b135e03fc067892b03122204396865d13b22504089c58503121cb435a84ff0d15036e07f815501b6033c49585b511021a6431d89910e5a315436186c511f2037c280899b09fe0b544b385f500d221dc45b83c5135e32cc0898ab307220e9c4a08db513f906ae1dc8b9082972b7c00540ff8c76220406d855f1321036e440863b01b626142d680ff0b66002c0a5899081ff22dc067892b0bb22204304860b11f2037c4c2802b196626bc08985b50d32055407f83a71a222502089ccfd075a0b845cc81131281052e27c83f109be06aa089c99b12ce33f40ee821d051e1b6411081b30b3e244c022837b11ba0d2417b8e61191d036e440860b01be033c495828701b60e441db83c3177626bc52e894105c2346c1fa40db9102033c31d8113135e036c4bb898513220214044848d09fe2c6425b85688227377c44040ff90ee2aca06dc8810c161bcc143860912ce23e4067892b0c7626445a4848d09fe0fd42b988810e5a1bcc1678ab90e0e310446e89410322342a067c8810c76033c08980db12ee04d44d78cb3029635044d68541132203fc0aa85750e16058c2958985087e0fc4625800a81ff036c09a89af12ee03fc659820081ff2204067811301b6052c1b280df11f204d44d78cb31a8226b44bb85ff0a8200ec4c28991050e01b41ee88810d3220cc4cd864313ca1dfc3e8817d161e03fc46e8045164503fe440863b167e002c07f83f08297036c4bb8135135e32cc0678955029623e406f8d41135a17fc42b830d00da0acc1cf83eb17320ae414b8221106601143aa430d90ae080642a83f48297044c43e41358056261206dc11301b604d438d89ae826b04d406d814b01de0c740fc88f90b920c5c0428467087e044c067847111020804077831d03aa0c5c18f88810c7626b418688dd067a244a186c5ff0a960114110857b08fd052e0a586f301b604d4233843f019e220441a800b063a0c5414384f301ce0c7c2ec86070c1623744d688f90a96011423f8c3914820fd20a5c6f301b604d423380cf1102052c41a800b063a0c5414384f301ce0c7c303860b11ba26b447c854b008a29743858af707e908061a189df0dd612e20a5c6f301b603bc18e81f911f20c5c18f8a5d02aa17544aa86ff0619036e09a846711020e446f489550402002c1e989af1966036c30588f901be052c159899481b704d46f484670402002c1e989af196605c4077839108ca044c067847111020f440fc81ff11f2027c05980b501b612e42acc1d30e65036e07781550a3a0be463f89df11ba26b465580db0ee6297438587db0aed0f4608985ce840304d46f4839102260a1c10083d1135e32cc2e7814b9102182c06f895514ba1bfc73c83f4826b14dc440811313222b5c07780ed1896002c5bd84ad1309044e440867b135e16cc089897701de32cc32e85370b961572089cd41110219ec4d7851d0b660554659865d019e11c42da89ad1336190c2fa8877116e1c243838391130a15cc688894107521d8c3c881351d2a182c0fc87751bb20cfc0288112826b0ea41c8815505f2220434c88f901be17441ee8913058a3e3446e804503d9033e4408967019e03e633e84d2819f259c067888108b218247a180f911ba2644280855b026a12445958ef3130904d644084590ab63a9432740f99102116430485cd0cf626bc33f865d1e861ca40a580f7009e26145cc8991072200bc5958f1b0baa193a067c88112ce182406780f90b663ddc00540f9922622043048ad50ab20cdc07c81350c9f055432789770296037c47c88810ba226bc33d8bbc8ba31bfc4aa894118ee0e5c2b9830d87ca0acc1fa40f987220f241e9830d177626bc07c85d08ab31ca418b81710ada2612067c967019e156419d89128ab322044c8855b0a021ca418b83191172061c2c040cf92ce264444085010296237421f864f12ee)) (q (ReplayFast.packedGroup 6 0x1b403782df1dc2074c45f85d9113e15140b7c42f194d046e04980951935027e2eb8de70631026e3808a0d0a2a0dd42e58de08027004c48c4063883e17bc4d9401380c6004c69382eb013e046c0e482c70956026c034411b8026027c4ee8063068e349c13c8def1d8612ac6e182f7059202fc034409f80c6004c0e0811b13ba027a08dc11b070a120a08dc48305a2207204fcea1178a37ba031c0131a4e265c48c80630c6218cc25584b10406370c1664063813e018c00989971232277434a82a1054e349c13b84ab1b86046c1428bc50501046e48c8dcb0366027c0318b11136a26cc4d4858b1b99027e0098d2705d623fc03189191746027c32e868900160e1c31b84ab1b86120c13c856d103a05bc0b882b1162226d44d985fd12321b844d08a450c7a046a1c3c46d013d0b3613c8def04960a02101cc070906095204fc203162226d4175894711fe018c4d98919002618c42558dc30c662e8c4cb8d2709e220fc44188c30dc2268444c862718f625f422a853d0b962ba42a782cd12620b8419486db0b1a338c7ec809f02aa0952166c3371bd6291417b8315035e02b2101c0130c662e8c48c8d270b9e3dc40d7800b04062ad401e8a44850301a405f81371e39018e48c8063002619cc3198ba30502092c74d800a8503018c00982810ce638ec31884ab1a4e0b34427809b826e15b2031c0630026349c588891901360a042b484ab096201a46e182cd1bde213c2ed82cf026e073c362840702a50b360348dc3026606040a942818ad212ac5a5856c80c72464009806700c60b546e1881d0026349c5db857b001609e6757856c8363317c0ed8a7709aa1142064c3490f95004e48c80c9100a004c4d08b11136a107c325863b05d6251c2b484b10362120c6f741b1859e0a1c1c384f1107e230c28a87010b96265c1ba875b0e8e1cb40c78daf0f321dec56884110c32091c498839105c2279c18240c98ada004c064865b095615a2064c2eb128e16b449882e112322c444da8013134226cc2f789970c7613c441f88831186018c1408279059a0c7c1a480c900b6229404f85150cf2153a064cb11136a004c4d088e312620b842f7863b107e220c4618d271d5e06c40ea83070a2a153c0648678859b09f41c286af1cd2062416645ad9232265c175833713ba15b42e3838504fa1abc2d680ae8b8f229c009865b00ca16de6728a4485d70bac31d84f10b6e095c1db8d1e8b6f151c12c872907723bf2175c54717ba304c17583b9096237ba278caed1966365438985c70b6e13c22e3caed19661c4c6ca870f0d9e1c5458889b50026268440289b30bde171c5b683b70e5327746f745c784b218ec3ff89dd16a6171c72c471596223654659801315da2dac6ca8cb300262bb438988051a4e03141b6827914051c4e42d8d948e1f0ee475645b7895636d403482eb03562ec42db44f1982613c2375cda113511b3627c8e328d6b047c091855b00a51ab627c8ba50d5a1b2a359c7270e261c9c62181bf00151a5e2c5867f930a191c4c0467999c61b6a327c1bf0bb61c4220dc8af021e22ca20cc419083518ae2ed89ae839f0bdc37081ce8c332c444da88ff063e0cbc20a895a8c0f00b400545d580563cf22e8c931065223fa249c5550926126c22f809a819709b46f08753003e1f040658e9f0a510bae1db8ec309560baa2e5c58f16e117267738edf062d16b64538d148af719e4319824b1c7515762398982886f13ec21b849a87eb0fd431944f383121a2a1fbc36907ee183c15485ce89bf0da41e483c70015055e0ab8dd8897329d43608df4891b19cc319442b817e02ca20fc5950dca2f1c2ee814f1351105e3088aae87eb3dc46c086c687e3155429743d18aaa275a1e7c30903aa1b9a1e2c44f17310f0e4db89a0871b198c6a342c3855a3a3a0efc189001504d60738aef14c2014a06fc3cf0e29033e43283f10dca033c161813512ce22044c885010de60d0c4aa83c3019e2cb431d83c501be27bc41d81df0742358c5cc83eb0cba0e321e2c991068625541e88331078a23721e8c3c31f9e082c1e1834312aa1bcc40c80cf165a20ec1e883c30686255437988191066220434c80d704e227941fa879d01b7358c06d43d187420fd21e2c13512ce0d0c4aa8881063e0c94495891303cf01340f385010ab62e8424d841f017a2d7c092413587a204d465989af1a8226b41a18955082e0e846b18991078a237463f870f0dfe0f9a1e2c135135e266c3218cb30789105e1e1834312aa35044d68135196626bc40c8471019e21e4596876507e90f4609a8cb3135e0f4423880cf1a8226b443c834312aa0f0c596883312ee15042248c870db630b435987a107a6266c42b8aff139a029c3d1873b093e10ac20e43d187a20fc21e9c5c1052e16f21e8c4170da20f4c4c88c7f07a22372240c3a11cf1105e3688471019e35044d68879068625541e18b2d106625dc2a0898500561acc58489af13361d9442b864310c50fc609a89ae87a70d0c4aa8d41135a11c4067887912560c9436c86d107862cb477a87651a3633f41388ee887a3266c32183c5878611c40678d41135a21e4596834312aa0cc43b28b090a9620cc4408699116e266c4f288630c561e741d081790e162df41f5434390ca03fe4c8813501fd0c3639682d707a103fe440830d01fe259c28080cf13de32cc59689af0786) (q (ReplayFast.packedGroup 6 0x1541648ee10bea129c23f843f0ba6182c45d871d05990b2607f889f0a821474047806f00da01ac04a805505d60b2423f85e90bf622cc163c2c711750b26046888b087e11246fd88b282df05bc07fc2c9117603fc32e82fb059b17bc64640ff811a222c07f8e0911650b2602a806f00da01ac046888b01fe22cc30882c799523ba2112c61b0a022cc432b86811df2002a07fc0ff044a22aa140c10711260e7406b42259136089c11240df8e4634bc599868101bd089e0838893022a024c04883eb07220e746cf88c2844b024c04a8225117503fe049809501fe225c11388bb0bc61a9c32e865f11860eec38d4227911e023444582d70c3601bc036806b00aa1b841a38ee1047617740d98a0d0c760c3445540ff811a222c11388bb0c3603fc39688aa81ff023444582d7020e224c037806d00d601544478347146208ec77081b30bba283431d80ff18aa197433a89d91185089e0498095044b178c44786a90c7a0a0206bc11501ad080e04980950bd20b1a03fc07f00d1041e083888e8403046c7704107811a222c19c82c9020e0b344554119867207e46ec86111799041e45582c900de01b4035805502321b84770811b113e153408380ef187e0e1a08dc08f012a10bc10041198502107c44382c9022a023c0488f57020f221c164808d11160ce408a808f00de01b4035809100aa29a457a85dd0b16041c05a811b05ee06cc51c8dcd03aa089411388bb0a02046208dc11505921774046888b06720dc408d88bb0822080a20fc88705920454046888b011e024420f8f5714d1107e44f82c900de01b4035805515ea17a42534387822a0234445800b1ba60e444538cd885930b242a4888685930b2463f88aa822b22ac046888b022a224c1958325111e221c44d8191070e0b5c39680c91b8613fc2c2440789fe1cb42c24387811a222c058889f117617ec037806d00d60154370838582363b8208ac115063e101c4438331111e226c1c3841111760e1464688ba88230e1c046888b0e5a2a8c46183430821106e33e808086871bcc39682d70e120e44546885d081a06241b885db17060d0c30a8a8088231cb4046888b1546230c37982d7070e1c241c8885d081a13fc1b884470d910e1e046888b0cba0e1c45d82d70cae227c02884110bb217a455888b28823023444583871176197432b889f00de01b40358055194e1b842178ee0870f197420888c3070a0e1a208c7271021101e08a831f059a223a1c3c65d011a222c04780950cbe22cc0fc85d714e610fc308847f113d0e16046888b0bde178c20d42cd859a05bc14042eb811a222c2ec8605094d0b36046888b00de01b40358055059a1b8477083850c360baa1c2c05500d601b4037808d11161b8477081e705d7046c45d42cd811a222c2ec81e7117617bc140416f913e17d40b74115822a226c1988325110e224c63f82c98a7a228a08ac1150a8a227a08ac08d11160454449832b111e02c444341158a7a228c046888b0a92221c0268aee811b074c45f82cd114614f445584ef00d601b402a806f011a2bd40e988bf0bd60b2416681d3117e04541998887065e226c035806d00aa01bc0468af50bd61cb454f84a6859b074c45f81150666221c197889b0652224c447831f09de01ac036805500de023457a833d110a357c1c888970dea1c2432f88ab117609de2a886cc822b01ac036805500de023457a81d3117e17ac049808f012208840ea81e11126045444382cd11360fac1c8827706390b36035806d00aa01bc0468af50126023c0e988bf0bd608840f08893059a0cdc44742cd822a221c035806d00aa01bc0468af50126023c0e988bf0bd608840f0889303aa024418c8277818e1eea08ac06b00da0154037808d15ea024c04781d3117e17ac11081e11126075408a82eb114504560e988bf059a01ac036805500de023457a85eb022a024404983eb113614741c288aa822b01ac036805500de023457a8093011e074c45f85eb09de088408a85bb03c2224c0ea870505d63264451411580d601b402a806f011a2bd4049808f03a622fc2f584ef0442078444981d51732045413b8886870b1cb454f853d094d09de1c8888f06760c5208ac06b00da0154037808d15ea074c45f85eb09de045438f86f30e0e024c047822103b6304442180910ff6150c13b81050142148c39b85bd0f0a162c0de411589de01ac036805500de023457a81d3117e17ac5cc83910126023c11081e11126075445182eb110e152408a42eb915a223a08ac06b00da0154037808d15ea024c04781d3117e17ac11081e111260754048811502090b36277806b00da0154037808d15ea074c45f85eb059322ec32f8c8c858f197c353408d80de01b40358055011a3ba213bc08f01220ccc08342039b72226a046c88f0dbe22fc455808d0a7a15144518c7b113d023602a806b00da01bc44786e11dc2080c13b82c704161b7c45f88ab0126023c04a811b117619cc6548bfd0e5a1a740ea843f027a370c034822108fe02340c7831f1426227c26988a7081d0b1e16382a1854222fa163c88f0bee0a0213bc88f04ee0a0637088ae84ef0a8445f8093012a17dc13b809311360a8445f832f011e17dc101828085431b7c44742858c8e1232140c22104f30754654420380aa01ac036806f05be3b842ec8093012a080c3048277993622ea101c05500d6) (ReplayFast.packedGroup 6 0x370c03482f70d5e07140e6800d148627bc09284870d8e19744ec8ac88223001437282270316155427e85310222124c25e8802846b01e41138555046a13f424c81110a6508d60c585550692370c034823505ee0714299811119ca290c2108496846b15540848532844f06141f8822586f6115c22d800b076e39741b482530189045600283f1000a00ac22f86e101850016002802b022a25fa104c29b04e5004e29e8978800b0824009816f006a02c41a480f7132e264400283711b860dec2558dbf12760b841d38dd506b5001637984710dca26ec4b888551692299428586e1000a146c11282e1127606ac113828713ba002a113c05500661d8c434842d1319089602a803310aa2d24532850b19fa1d4420c875f0e9227343dc87c70862307c2c580d3193d001602a80330dc225c437289bb10aa2d2428580b505ee22641128cfd0ea21d7c3a487630ed61f1c3c880b9000a034c4c68529060e1cac2908452844b0b8449d81ab06d20e441db87090016197411a8dc08413004c4bf41a780aa29946d64013802605bc05884711ec21b844c5896f006601546ca8b4914ca215447889871302045c3df863d0ebe1f3c3a984eb18dd010e5f289388027156c0c881c71ec205bc01a80b108e2010c009800b09ea1602009cdc302aa06ac019805515da004c4a38937102623a44a187bf10aa17f43a489cd0faa13ac113401380aa00cc1a482e100262f9467e83a7048e22d2021c55b032205bc01a8349010a338402183490322156c0e38dc3034e3d84058847115da004c02a80330692370c0d38287041208941708be5116a0e9c68d8247818e297466b81230eb201dc17780c10ef61e6436d8069034a097c12389e6844b0154019828707ba24dc4748943169221542fe87490faa13ac11087090cba2504112840b1caa18ec38086a905760d42112c2b10536194a110c3910e0a2fec205420995721c2c1c881a7081624dc474894305622b8c2fe83010441069e1db83690536102a009c013135d05be49189250ab606442c4816f0162239c0158931041200cc02a855b032216244968225101e03dc2388921034e15cc2ba884b09ce2f844e6822798e22792112c6f3098105be05888e70bee32fa01ac035065224940198055006a0ca40b7872d125a17f42ad811512621bcc0c8880f01620f741128923038e370c10489210ae615d442584e709ea2f843ac875f0f66153c7a583b103561c24005865d12560edc41085468413156c1044225806a0ca40b7872d125a045449886f301ee11c40d38035065205bc396855b022a08264eb82018dc23aaa0d3c0550066248478b80d70fe6215401d87fd034d05be2ad8148822b156c0c881148083105413e82da806b02c401a85390a7a23bc4798191022a23fc2c4804111f611cc63d88f6829306442c141158e4e160a020c6e111e900d63708035016200cc02a88f511e200ac47f86f311ce201c23886e511e606442ad8c7b0b1223bc53e88fb1f5617cc5c188550ffa1efc3a489cd0faa353c4f24035816223d447b88f1005623fc239803511f500de2808e32806b3d844794033806e21cc435803510a21b84437803318f6218201cc33f008100ce0e9887f0a8a00cc01c8114806b074c01a887e82632cfc08dc5b31b9d04562fa8c26820f0d14547403783a621fc01b803916822144370886e81ff182416040d78a7a248204ac65507ae0ab415240938a7a15144ae408f8d9e16f44c1408d84b2094409d8131095201a2037c085010e137c307406d880a090412181f304fd01ae31e898c804301540108c5c80ab0a84455805500d601b403782df1dc2023c2f788bb0bba22cc2fa889f011a222c049889b05ae1cb41128657061a230c32e85b30c760624048409380aa01ac036806f05be3b8404785ef044e22ea047c05500d601b40378ee9012a22ec08a805500d601b403782df1dc2023c0ea81071126024c57a8e310cba035c44d80ff112e22d452f88c30722377207fc0d711360154035806d00de0b7c770808f03aa024c57a8e310cba041c12680951176023444580ff19aa20a41bf888f06da052460e40ff80aa01ac036806f05be3b8404781d501262bd4718865d020e2084641820881af045404781d50126041c1268893167236e406b82fd112d024e04a88bb0ce6024c44d828101ae2ca44614093811e07540838893022a024c44b88b514be230c1c88dde81270234445860b05ae060c339808f03ee3dbc03488ab0e5a063c365868b0125025602a806b00da01bc16f838481232e0c55d8b98811f024407f889f011a222c047806f00da01ac04a80550a8a046c45786051bf610fc23f85fb058d024e27c800a812303fc44f854500d601b402a806f15ea22ac0838893012222ec049816f1186037c44b82c907220e4c100889a8593041c44988ab012222ec0b788c301be225c17082c9114603fc44f85e9012a023c08a847f087e2c74182416f812222ec455808d111601bc036806b00aa0a0444d872d04020e4445b86f30e12197462a864702de3b82101c70b0e1a1b4c5c5420181fe22ac046888b00620b5c0288241068e223a049c06b00da01540378af5012222ec07f889f011a222c30a8200812303fc44f85e9022a22ac0498091191a080c32e88c3116e1acc38d8b0b11350b2607f889f0a821474046888b011e01bc036806b012a)))) (q (q (ReplayFast.packedGroup 6 0x76c2f281bc87670a641c8832f057e17f439d8077044e08d412387b50f061f5420f81ab0c820ddc5928b8307da13ac22383b302f6078438a473b8cc219944c1873793162dcc4c24733865e17f415f83e50dfe2b7459284cf0dfa0fac51088231b32071c0fe85450efe1db4395817902861b6417282db01723552395c2bf0bfa05ec34d82970e291a6e34d84cf0e021ca6123837703551c76320889d0e011c561998c028e27064419d837b076a103c39687a68e1f117c3048ad506ba03b4299470d91aa24e419580e9074e0b8468c84928df70cc4379885710aa091c1d886ff00762e6424883e48deb0d3c5d346e9866e13fc27c88a710b91b964cd8b2d0e71076645a81d902211af620586bd081d1b7e2ee82711a7a283236ecf3f13d11b3615e87f08143028418246978c6636043644695830e038c093427784ee002a00cc019148511be02b846e8d1704ec1b5468183e2360a33cc0b704e5198e27580570fa911761518fde88a32c6c34d87388573255c192892c84f708843cf42418ee6093210dc45d09ee126210cc23f04f60902109c65f1141083633181a39b2a262c0e98989065e0e846b1870b0e120fac1f386ff02ca19740d18309060a075410981e1041a1b5c4c185a3187a26020d1c1d313120cbc4c583a10572208c6ca885700e608943b781c70f86358c1f3837304420fac15887090cba1c2c0b286ff12de248c2288c7f11aa2bdc080821b008a086428c81a312be16a436d8501184a26044c186130d2e1b1a228c51718fe040446a41a392de074c4c486d701461d7405c80070346067457b8b050436257c22885c1184a260a331c1d313120cbc4c588230cc615dc1dd87df073e0ae402b46639b2a262c01d82471216262c41184c10ca71b844c046458dc2242a0f3c61b03cd18fe304867b01fe378a30cc94d03220d2447881d31312262c30c8923000a257c029842f0a8a010c2a88129016a146c36a850d0a1e007c690404383a626244af8545085e23c419481910692081c28d80b50d6a2eac06384f909fe010c6e1885d0f361bc230cc1d3131225340c887a50c32257c029842f0a8a2bbc103851b016a1ad40718d670015186654f894c8be71c446ca44f39ca613e427f84f30015174e33282628b8f0eb463945bd96fe10422ddc42308c23bb22d6c0b7003d1626126879103d104860c38d8b024115ee19389f48adf12440d5455d81da30ca2a7c34b1c35151e13880ca86230c44059453f848e3242291cbf31231148670a88f489fb197c5df86a289e326d44d08e31135113be2fb88f889af198c75944d580f21b6a269cbd5122d13065cf81aa8953093c03444a784fa093204dc1e101a20c9c04d8307075e0eb417182e5058e14a224bc42f141e1684137843081370344193830880ab015404d40cb80aa1912019c03300aa032a249c03300aa335a1c6c03300aa0e32248c055006618fa246c03300aa1d02243c0550066218a241c0550df511b601980550ec1027601980550139111e02a80330f6110ee019805519a510c602a8de0884300cc02a8fd8883f01542a742ff80aa00cc17f441980aa3f1a208c0550e7910160198aca87e3015468942c580660b121f7c03319cd0eee02a80330ed10ec6019805515050e1e02a803318b10e1602a803315650d4602a803313c10bf60198ce285f7015437442ef80aa36b2175c0550066281216fc0551b510b6e0198868859b00cc561401f8066015400f42c980660fba163c055139d0b060198bf6854b00cc60f42a180aa00cc5ef4281806601545ed427f80661cea13ec0330e7d09ce019873684c700cc02a89cc849b00cc02a8762848f0154019875e846b00cc02a8748844f00cc02a875880ef00cc02a8076844b01543a3422180aa1d6a02bc05500ad07f602a8756838f01544f241ab80aa1d4a0b7c05513a1052647b88f508e623ea08ac0330e8504264768bef11e903ce18c80f3062901e65e18944806f316c4d440358c2207f2002c00507a2001403c81910aaa00d40e38dc3022a2e5a01ac079000a06442aa81c700f200141a48037006a0dec0a487271b2a064405886e11316212c273810902de261c517855d133105be4f782210e0a10ec4ce410986f60d2436e870b1d320e440d58fa306d100de2aa8036806b001403c85550a3a05bc01a80b101ee1b840a487271316392c0848b8117c905262aa814880f301e44bf410b821614c20c2c18501ca049a03cc0791b8600142aa81150a5d06ae03480c1039d045601580050a3a05bc01a80b101ee10fc22f86e1021206ac112410995da045203cc1090dca00ac00285550a3a05bc01a80b1069203dc03380790e5e0b6c1bd8aed0a5e10fc22f8234839b02f4521812280f3019c00285550dca01e427e81cd06f606ac1128eff09210736002850700562bb427e86e500f200ac00285550a3a05bc01a80b1069203dc0e68123044e124421f82358dc20452113c06519ca12f42b741cd89fa1b9403c802b0aaa147407b86e1022a10fc24c810b0a65045602a803313de2b2408a82e113b22ae41d381111a36135c0018bda822b24fc49e853f11d1044602a803305c2276455c83a717ca33f468d84d717b601dc052879904c5042637280050aaa045411a8111021214c2088c185000a116c00582cf08ae117c21f86e500f2089c0c5802b0aaa05bc05883490222) (ReplayFast.packedGroup 6 0x23c41c689870e5a0b5c3748aa3131601542ec85dd0d96106c4c1405591e20b5c4bf872d036e21d449c890b063e208c1a186cb0d92182c31d805513050d0e32e8342871b23c40e98989104617bc31e8ae900aa14544c185cb1bb210c41df8985181600d44af419f837606dc43a893912fe242c0e98989104623541c688f1045a17dc4c5839b130e18f4644841f0a2a1c040cf8c0b12be2a2c4b788550ffa091a1cdc3dd0e5a18621c6c1bb07ba0be40db88751272082c19a87a907da190c63241bb836e21d449c897f12160c7c0e9898910462534197833111e2235439e82070dc22604359898703ce257c2fa89850b9616fc5ec8496836f242c329890b12fe06ec1ab831f03a6262441181b711aa0cc4195894d12460dec1da800f0e82260c1c689870e5a2a621c6c63d14b61c0415bc26d07e106de485897f0376074c4c482b712460c940db894d12be06441bd85f51b5e261c172c63d0e36302a15bc0f7121625fc0dd820b063e074c4c4882318fe25bc29e82b7129a1acc4c381e712be10bc2fa86a113162e7c15ec1c70fd90ade0e98989121625fc0dd80b103220dec007895f1b5e260c2178eb9130d06ee0e9898911e20ccc197832911aa25343898922836f074c4c483250656253405888d4811f0b5c3e5407581be262a02cc1d313120c9441185ef0c7a016403a81e505c628345b781b706060e6c0e3838c80f70e6c131407583a6262402c83df064a1bf4047890a80b301d4367805880eb074c4c485ef0c7a260c03d83de80b3074c4c485ef0c7a260c03a86a300f60b9415b805909160c942d183df130a365434281ba80f7074c4c4832500f60b8c24f8cf907221cda03ac1d3131217bc192863d088e01d424f83910e7501d60e989890bde18f422384cf0d520af4332898b00ea1974245832505ca0f7c36785a3037706ec3c2878d03d62ca418143df9046074c4c485ef0c7a1c041bb832505ca340c0e3878f0932283424581eb06060f7c1cd86a30d361aa2245c1d3131217bc31e8b55164a133c22342e583a626242f7863d0da61b5c1728700888f074c4c485ef10460c9431e844706ee122c379884709a21b5c172c2e50b45134637983251a3611b224fc07b05c60c0a245c5ef064a111c1bb863d09161b5c17185a3093301cc218448b8c7a340c33881c70fc9112e03d81ea85cb074c4c4826d0c7a17bc41186d7033a0b9421d85a0888f18f43808b830da6340c0a18446883b2a2c002427383a626242fb85dd11e216fc4c140cb904609bc112876f038e1f440d587c90b3e167437c89850b32261c21882c104161bfc28d86db12fe028c04580b904e625bc07b847d009e257c2a6850117fe260c065843f0896126430e841d0e5a122a20ec94d0afe1c8c10640cb883a29e4268849e8117074c4c4898707661c041378823044a1dbc0e387d103561f2431d850b01961d0c2ce85990a36261436d819d014610c413980b90116260c339847d12be182428086c30e461cb44c586fb1299032e13780ca8e87208c380826f0b3e032a3a0c22d1b291cfe4c186e10bba260239ec1d313120c94399cc7f12451cae63d895e8b3710b42cd82db0db5067e0e98989104618f42f7871b0a2a257c3958923000a2534039826d04421e2c2188bb5033e1bf436d472b83a626242f7863d0a2a1c6c4af826d06e206cc411833b05ee02d428d842d0b3625fc37e86db0ab606ac112819d17da1ebc20286b306f11c6e31e81d3131206cc4118d59144e1ce41b8826d016a163c2c6890b0862007c17b8073016e25341a488d48d8f0be410381d3131225bc2f7863d1046302c6e68d5b12be1b1c195832512162354002894c8d8f163c36b85ef0a7a1e0436380d504d21aa43518b890a7d1b1e29e86d70b1a035421046b383a6262403981d3131218f42f7896f1a7e24e441188f10d8e06ac359890b03a6262437e86a11316211c42b870f90aa091a359c8f11a7e24e45c186b28d8f34fc49c8b9f0d67262c48586a18e060f2c19c831516ae0754330871b0cba025c37083048ceb1acc4c24661935200ac4c14305930200ac4d040d581aa0c140b38ae2817302e428d45f38de6295c23645e58b6630f2295cf7104b913a6301845f01de03b421a8f810849135e31b8633197613845a944cd838618146bd44cb8ce61b1a244c0771c3111de4638d8488eb23c401588fe87db208c0e3408f87da074c4c485e309ae208c38086d30286023c0e38059057a198435482470f9e13ac2f28652811f16d41c682630d42132c04741438736050c1f343ed8c7a0fa63228980876736544c287230cea17ca111c4f909fe1cb43de8dc3147e05b40c788b907d107b640285db0d8632842448069094a13920edc54d0e1d058e37983b10356071c38484910efe345a0adc1e1088901ce19785fd057e285403983e514420fac39986ff0dfa0dcc0e3892315ba2c943bf87d10cba133c275872b1ac6262c6a9893880e70cbc15f85fd142a25fc03987e119822b740d581c709ce1bfc3bf87d107da05dc0ad817b03b615240b184cb09d2314c4af896f0a9a16020b1c163048d076e3e882c9099a058e14a871509d501ce14c83910bfa0cbc15f8a15076601cc0b1815b02ce0e6c1f689230dfe1bf41bb8b251b3206ac0fe878d0f12076c022847508ee2354295890b067a25ba0edc32f057e17f4575822303da)) (q (ReplayFast.packedGroup 6 0x1e5c52e80a506ee01c428e8b49011a058c06dc2971a9901c600b894d03a6262419289871216067c03a839d076602941bb8a5d0f2e1c0c411820d0356071c3eb879d0aee01c406d40a587ce2e0c1f2827107da0b3203ac1d31312005c4a6832510460ecc03a893906e60e4c170884515f60d6c0a181ab014a04ba0ddc50113161c8c7ad419f83a6262429c854512be14040cf8e3f1315067e1d981d3131215144af853d12de005c4a6854911aa0c941ce8b990f2e197461289831032124c6b1816507d6056c22282b111e207541a58b1282fb112408bc2471ae20e1a089c54b1549026e28087230c7d02360e9898912de208c103808b8a7a17ca044c23518c501fe1a085c8802f005c48540678c62095c128808d001612946ba807e80870edc3784017930a005c4c3872d0086193c4c54043802e261c1d9804312461ba403382d702fa394c0448daf031e0c22033c6530116260c0218923033e08b446a88f10136005c5728e07022e019c089895e822f208c4b78207185e17ca045c0431246067c11688d511e2074c4c480550136005c4c383b307ba208c2da86e11302044c4af806712de081c6178855006608742f9838510021232019c823011606d437f80330b1a27e2089c19f045a235447881d31312208c21782c50a3611f405b87cf0fa20bf40e3873904de169204dc1d3131206ec00b898703a6262416b811708361cfa021c017130e1cb4021865d13b224e404d81890225077616b8347081905f61a383428137176c4c2404385f2005c4c3872d076601540e9898907ba208c14e80430112032446a838d06ae05f4273850112be01442a5822311e2011423f843f013618ec279879b02ee15f408280c70a6a0e8a04dcb8307e209b404d417d80aa0a7400b898707660224064838d06ae235439683dd0d96394c31d8b830cfe208c15b81d31312208c50689830c12182c1f8895f11e2026e1348ae681130dc46e1870109fe18ec729404380aa0a740448017130e1cb41d982b105ae23c404d895f06020abc4b7817d11aa010c329417d83a626242a083dd008a1c5406881dd020a05f4387877c8603005c4c382d70136014c16782d500aa1cb41d984f909fe002c6e1806903121c94317838c855f005c4c3851d0136257c16b88f10562074c4c48055053a022439683b31e6223542a580450e2a07742498301020a05dc2c2409b802e261c16782d50e5a140404d854d0b0e063c0c4806900162614252845b09c9026e0e9898900aa005c4c383b305f2001446a850105ae23c4396882312de150c15786c30c12184c4c189811582026a157c017130e0abc184c80513090abe28083f2853b005c4c381d31312045c16b81bb91e217dc32941178bb2005c4c3872d03a626243658b8716ba370c4af80c90bfe014411188f08113005c4c383b3075e1c2c0b28b990cba055402a8be5061224e40ea89850112002c1db8257055d022600b898707660ebc3858b4912de13e479888d50112059402a8be512720dec1848b990cba1cb41e0898303c223c416b8daf09e6063c402401780aa19d44c58d950736260c00b8923053a24e44c2811707220edc1dc870b001606ec5a4816506f106ee33a898b1b2a005c491829d022e0e440cf87bf1046124c28e850b0be619040dd8b8287832d240668379879e25ba14ec017124619d44c580551b2a208c1d382e114ba346c0db411787ba19d44c5801712461efc6ca81170a3a294c5a482470f5a0a7431e8652853b248c5c18379037709b43638652822f19d44c58117002e1a644b7829d12be1b840dd40178782005c49c43c183a619d44c580550736260c6ca83c117321c2c32e83df0aea25bc033895f080e376419e88f111aa01141158af6880f37a46b043df8cea262c6ca839b13060f0452e8823036d045e34c81d313121b8408b43c1866e208c1c883ab1dce29140db84c914a6002c077896e873719d41cd898a837f1c9c24a81bf0e221a3c005429d930e0a744c1839b88e6194a14ec54d053a074c4c4800508be276c4f68532853b1bcc0e989891246001446a832b0719019e28e86f3066e31ec4c1829d002e019c49c8987145e0ea41cd429d8a9a30fc45340678dd20cdc18a8a45002e2174077806714ce261403285db0c92389c72984a5053a002a1cdc3570de6074c4c48a2f0cbe178c1c883ab090a0c541dd81d506990e3649c81d313121c341708cfc858b067c0e98989071a0b141e0898a858b0e4402286d100aa0b1457b870a871b2914063851719550b1602281d3131217fc287850d0db21b441ee805510460e441da8a5d173224e40db8c6915f60934162827d15ce066438a422d83a62624478838d12be17fc11686d5040e22b407381d5167e14dc416843f0b82260a116c38d00a6074c4c4819f104625fc3a0822d0e262bbc4c5893912de21543fe81b7130e1ba434f438d871a081c5ad8884871b074c4c4819f104625fc3a0822d0e262a2c7b0898b127225bc4c388550ffa06da0cfc19f12fd01564bf890b03a6262402a8923064a0cac194894d11aa23c40c8838d130e36bc2038dc2871b074c4c4805512460cac46a890b064a2534002895f0bf619140ddc2e5130101564bf890b0376067c02a8652836f3224123841e833f074c4c4853d0a8a15244b7895f083a235202ac1bb036e21d449c897f1216074c4c4819f0666) (q (ReplayFast.packedGroup 6 0x1a8c3df85e784d210422f2c4a308f5178609c80148bab083423d45bb896211ea2dcc5810a0a136409786348b3f15441ae459d900a244a2ccc40108f5006644480188b2f12c4318427d84fa1f4a2c4cee71d920c5a2c3c0c5002915f65b884048ae317e4627456d88ca10922b5c1890b6515a609f80148acf13e42c245659b8613fc7984563831e160a292c5251e8603bc25e436f80162ab47b8836e8ac307946c6436f818a0dba29ac3b506d236cc716840d16ea3dd20a1c36d1cba050a037c085028601ba299c13f06d50fbe2ce8b6f07dd145e391871689e718f44a8852105110c8656d803108fd0c3e187831d06420e32278c8b90bc9138630486aa89bb07fc35544af895e002a154c8ad05520cf226ac18d0b01134e2ba88c51629000e2e083d30b12000c20c41bb8daa06ea0d8c5e10361019e44a806688633e1c218417f867605fa00ac56d002912ce7578014818b031400a4137826e0052256c4ad002904ce0998014827304e400a413f827e0052258c4b10029128e2518014895712cc00a4401895600520ddc6d7037506c600381b080db1004036426784ce1dc2268c375054104c63048130899f2894144422d845a066221dc5ff0e29044e1998112846317fc651406f846201ba0f3c33b03cd10c670b88148507179c1414027804e10ea012c02508610ef61de8d7e80ff229c03f421b8c12086a0abc61102ad130630888bc897b0cdc7a944b58c06214a1c7c4bd071d0a461a3829081bb180c06e44af8a9a30fa15cc2b90621035e06b831c80c7018c06f44a58e9a0c7217ac2f50621053e103814e89333e7c0a3412b82560de224acf4b0ee1124676e87708917398443244859392051a21ac435195d105e026855b0d2a105a1b2c5b306c9105e0fc804d082d08660268611043111ee2b48014882f184452382191daa11ea120c5710029008e2f4844918ea008c334866b04810c6e0f8831a87130f2418b42dd9b82005210cc1f9082e086416e8b56834306841c44315862a0cdc48641d383a63ea223fc1d309a511360e98c9c888f074c278444583a6135203cc1d300f110860e984b48837074c2b5414f83a6053a1f6c1d30e3108ae0e9822a8453074c11443e983a63e221efc1d3109909160e98244879f074c78543c183a61a7a1d9c1d31cc50eb60e98e848747074c436439b83a615821a9c1d306a50d560e983548727074c398438d83a623f21bcc1d312b10d0e0e98562863b074c497431183a626c2184c1d30e5d0c060e9873485fb074c4b542e583a625ea166c1d30ac90b160e98566856f074c47042af83a6269a14ec1d30c3d0a260e9899e8503074c313427583a6188a139c1d31379099e49f8b411279096e0e08eba83b711340ed871e845b074c12d8c611e11083636e85cc817f074c05f86e2840f352c14441db87a619ba0ddc58d0b1e10820d6c61b009a156c661412d83a636f4497812d12b1068e27c857f07e607b20ccc1d3137500ae0cc8985005632ca0ccc1990029067e5b6868a80cf019c319419980562bb42b6813f1a4e031412c81990c72203444a8d6d0962010c3ee83d8833300ac576856d027e176c4188d27018a1bcc2ea8199033e1b3c4ee800b178a06cc6e6419f8de6037a0ccc6f30609065e23285ba832b0cc4471416b92b6254c5cd895682c700ac00a4143835a09d209dc2db03f904be26e8580823b05ac0ca40df962226d2065cbc10c6e18cc30784e109bd02e606a8262816f039c5f6853708ca37f45f3831d169a0474188813b1069028605180a0814b2974170811100060a02046c6d519e901d60fe843b0eda02e2039c5b90a51016613389e680ab07e437388a71579005e1d68ac4802b25fc485805503a6262400a8017129a01cc478405580aa260c0e98989002e253400a86e1130201644db8473124624e44c583391aa635bc458405580aa31ec4af8653002a0b9402a801503a626242f185fb0e56260a038c5a30e7234f43314055802a005c4a6864513021acc02c8922806714fc354401587d2261c1d98055002e074c03889231312253441180150a3a02944c58b9f0982215442b83b100ea0234385870913060a5c4c2849102c609cc2df88f10e2a00ca052c017130e01c44918595129a1c8c06f87951272025e0678d3e80eb215c243403383a6262447885f712be01d400b898700aa0054285851d0766253441185b50136262c0d18b9f10aa023401d821d0066058a00ac1d31312261c038892300ea208c4b780a511aa00544c181db12be10bc2fa80970daa146c4c280b70b7e0a942cb88f0812f074c4c480711246261c4b780151306076c4af80751a421ce44c280cb0b7e06d4478401592de01d4038892303a6262448585dd0b16066421f814312be26146908739025e18ec0658097032e06d432e88f10a6e03bc0768631095e005472a8dd28287162c0e989890bba25bc05288d500ea005c4a6898707660154411847103761c0c5cf84c1107620640a141998b16074c4c485dd12de029446a8075002e25344c383b300aa208c5a083d3025e257c0dd8703173e130441d81438762091c106870b00422bda097c1d31312348439c819901950296038873280eb242c0e9898700e2248c4c485390a7a15242a2896f11aa257c45680e703b6075429a8d43130501c600b894d130e01d41ce81d313120c9441183b31732) (ReplayFast.packedGroup 6 0x14047ae8581002a1cb40c946dd8cba394a2d2c58b1076121a0c0c02b05c61b6a048c72d061a0b5c32b863b100a19742ed8181012109be2d28da104de18722a9c7230ab6154a177c6730c160bba36bc0d503751b5601587fd0be51b4e23d84ab0b0d15b6255856c8d3b1cb433986090a021a7409e814486cb1cb416b833f0d8e0d92368c189081d1b3e07487708d8f06241df84128d770d240c580c102511ade45385888a1b229c2e440d985c21bdc2c581410db6355c28680d880b31bdc5fc88b517ca0b841d380588d671fbc611803513da155426d46ab8b761912350cddb1335109649e87391269065e25581970849029637b851d13b20e9c052469f8a5e01f423d46959e5a2392349c01305ea15141e88968886b0d3c21a4295852a10ea347c9ed08d5149e55e851f8b76229a287c50b12110a966448d1b074e2ae44ec8be50926067c069851f05490e664208c9508f501c6192839917121b5c038448998ee037a0d8c1b1036a3482160c50f0a1a06ac00f87c10582283c0d84447915a039c0ea8f210a6d02965f280a5018e03dc2104169863e05a214cc52709120a64223468582ca045a33fc42f08f919d618f862317ae291c07183648c230c9449843e798fe188a16fc943106e24b47be82e11a360b7a04cc3eb01320f9a16fc2df0db505a630881688cdf16ec00546698802131a253c42d094d11462c58d1d08921142329c7e30ce1193e35c800a8c9b04dc00a46458ad2002a31fc331064a236463f89268c6f21d4249463590ea215a317cdd914d205cc04a43618b5624dc1b086f71a3516ae2ba85aa811303545c4808885c71b5c1718496854b0a9436d4447852a111a30fc61f129d189e20080670481152e483854b1191188e4828331119108661a2821882eb0f240ba462185d209fa30fc997072e24ea30ec19d004918661f283e7132e1c2c3848a5d1ac60a3c1dd461793660e5c4a145ff895a11ea2fcc6eb134108e60e08238853f2344198894883e3256c19788fe81e707c4079423983e2223418c823902e60a7c1eb45f59c92179e4a7832512490c3e18789c706f1149e0b385268ba707fc079407b873201ea2e3c18f07f639aa11dc2390476186c02845a9880218da2cbc6bb0d6e1032153cf650d260a9c68644cd86f613320b7c1ef0c6103660b7824d1b1a1dcc06c4533895618c2266c1a7005a1a1c0218532803300640a342ef8b9e07cc177447f8aa20562164c5c70e0e0b2438441c3838607cc11d432183e6360a177c5510b3e3c520e9c1910b76010c0e9837d0ddd074e0c8847b080236d42f08068834f00b444a8631096212ac2008043001636d4345419f8cce174a00cc019121905462d985cc80db1a1c2cb401980320dc423f815103a60c7c047815103a60644266890712020c84481847f02c600ac177801906e201b410583dd122a069c4848551122600b442c804300160d740cf458f8a5e11ec2c0846718f1069e48c890306e2202c0d383f10bea097c32e89130bc2163c31844cd88fe0bbc0a881d307a224343108e3500290c86486815108fe0bbc266890707a224240268321122a058c48c802b1016074c18f81910ab633840aa8855036d13362d482b106422454480801906ea058c48c83a7005605440e985fb0e161bfc3548d2b099916a61908915003224041ba847f02c6246401582ef06e2202c0a8820b03a60f7418f86ff121a064420585a9120e17ec2fa86670cca104426686a88b5301341e8855b0e42338221ac1910ab610d2177c90103a6058c48c8321122a30ac24289110032202c1ee8bf905de2c7c1f8459d8c623dbc2c7c40100d1019e09f85db00cd0066480816312320c8448a880b0de60064484850b0a7a295c38087bf16921904236401982a2074c48681910aa2160427380190bb211fc480816312321bcc19089151016082c0e983dd0e021efc31e8641121e10443028c2b0d4d00660a881d3120224340c8847f02c624643798321122a202c18f870112261efc32081c709f624242a880190b0211ec2008c9689f721545a48262803306442fb8018864324340e98beb064101b60e9815100da0c7c015863b0e020dc42ce818b17d61af224cc5a10b52163c1368024840f081c432415195b6051a036c14702a2074c23f831f02c61264683890d07a201340c8855b19c21c8430885830b0201b427d86ef0cb5178609c852d02a602ec2aac4ab048112664838901101611fc0b18919122a18ec10581d307ba00ac2fa8907122a11fc0b189190cce00ac4058151093218ec10581d307ba1c042f386a90c7624040b18919122a00ac0a887010cca074c4878499099a09b460544cd89ce24340c8891910160f741f883a70aaa16020a8c901028e058c48c81511226191c61589150cca00ac56d88390c9a202c4df84cd121a15444848b49036e178448145558056202c48c870b121a154448485058aea06da266c47f03a62b6c0c5831f0a0a10d60268b951f4e133405684590869141656d850509aa2432173c3fd0a5d05464808147101611fc0b1891915b626fc31d820b03a60f7418f89130c8e193441c8915031600ac2fa8907009a185c0a88391074e240c6da82e70a6714cc005415182c63db200cc555009a17e42ff8129001600640a882e68c1f0dc45c145ff81ca17e62aa8fa68987130c28245f789ea21222fac5fb0e02))))) (q (q (q (ReplayFast.packedGroup 6 0x62069c16303a6246448180d31212202c38385051e05034e28e890d02c6008c0e98919122630ac2f18031003231fc34a8f03173205041c883ab0aae0eec25584c91a5618ec776409d8a9a0d1429740738c821a8c134827a806324440e9890d02c624645cd8023090a30ac17681671226202c01882650a3a15cc38f81ad1202005c5b7809d04c60934472827f05b6057c28980d30db60eb403941ad87220d5c1ee82f9035a123427e863b067d09965cd82ed02ce244c13588e50422240400b81e104c909ae5cd891305da24240b3880b07ba082c1b28901002e0eec37d826b01750d962dd873c867f16ec776800b080204fc7a442c999061aaa108c01502721aac2cc85bb09bd040e37d8c7c8063074c011880b02c6244448c890318562e6c17683ab006224242b981b68063074c488890d02c624644898023090a30ac176880b12062e6c1d483ab072200c428e83bb18fe132437d8d2b0e6a0d3446486a70c7616442c98eed0956155c23588e5018e08442a4841f0cf2040a132c34d077508562f1865f0f7e02ea0e9c023122906b61ab828719061234633415f869e074a06ec5750756315a05dc1c708220b2435340319dca008e0a380dd0062006433a80228063243401180dd00320d9447280311e5a051a018c0dd0032008c48680bb171d008e3068147121a037400c831f00461a541328622804724641f389091222243406e801905f21a6407b8031120a2f5c1978b8f035a241c22485e90a82134c011857319f6045a018c0f712320f9c48489111016243406e801905f21a6401888e50bd62e3c287853d0e0e0cfc39989030282098c3bc84371ec2241c2248f29070e071c20c815f042a0dd41748f0106b510de488890d07ce17143a089128047150401140318e5a0b5c06e80190062064445386ad0c2a2e3a011c4d300450f9e0a3890d01ba006418f83e718fe1a54132cb8f04ca244a1f3c3e700310d1622b845b114e155a06ec60d01b902ee1b2872d03220d043d280bb010e01fa05dc6010b66002c2e7868309f207fc23186c316be194405d86b4835b184c280855b035a08f4026834509c610dc7c98069031a17da1c4c0ef07110a160c4872d0a02284211ac5471a7d03765c78235121a0a142b484b501ba11e21b7c1f71d89037628084ed009e03741b744ed829636942ff81f30b0d12d62b484b508f316cc23c86010ba912d6280855b096a0dbe07c836e88f318045448479155215a41b7c60109e20dba23cc60115122b7c3224285923208d44868b8f0b2a1a644818285120a3a041cb880b0e7d0a165c78285122510a64818ccf12020e9c39d8d1909250b9e1738228850b1cb430085a7050908d611a835f12250cfe19f891286ff12041dd41758d72002c0c380e302e906b628081ac86bf019c00a433f8c8e16ec021837f0ad2176a11ac919046a051a132c72d0c2a0b5c363864e846b0cfc3a180930d32202c48889031212143c483814108921c1c3998aff0bd2089c13182350daa1c9c3bd87d506ea057c276827b08f20994214862106bd1d0e19f890d0e863a044058911120a240c484850f072e14f413d814104e21b523a0c72d0c2614043a047438e5a2e3c309850112261d0677c864e867f2e3c2ca8699067e3a04405890512060e5c39fc54704f50cfe489890d171e191c7af891112060cfc4728ed11202104e2dd847b00fa12ac29b80ef101203b219fc9030c8e1cb430a82d718aa193c32e818917d62764209833f1201137e6da80690492137a345c72d0ace229c209464f8c8e0b1a1e2c65d07890dfe0338ef70c6618c42ce853304ae12c41bf868a889715a403385bb0c9d0c0e333819f08960ebc181473d8d7e0ef476441ef900a07ba015c02b1ce10a9601582a485bf00ac16f42c980560b2227dc02b09f515f6015857c8c3300ac30c45af805616ba34dc02b0d351c76015871c8b3700ac2cd41d98056076227ec02b09f9111601584448b9700ac2e541118056044239dc02b19f91cde0158d98892700ac2494735805620ea399c02b0ff91cc601588568e5f00ac423472b805621522bcc02b0af11c9e01587a0869b00ac1a6403b805600ea0e8c02b03a10bfe01582fe8e4b00ac793440580561012390c02b1cc90e1601583848e3700ac3a84719805631aa38bc02b14ad1c560158bbe8e2300ac6ab470f8056346a386c02b1ac51c2e0158a528e1300ac65e4707805630b2381c02b14b91c060158b4e8dfb00ac5a446db80561b6a37dc02b14810d6e015835a86bf00ac1af435980560d62379c643038d1b66033836b00861a96258824084f700ac380409980561774352858b0d2e1b646b183a104f6026236cc5dd0b491a5e01586431f9a1c02163c72d0bb61b0c36284f90de5017601586d905d21ff4163823504c61f3402e827e8ce3308414045bd8ce216f4351467184421fa45c4841116ee19c2173c2e70a61181e2b4829b80da181a09ec63b019e19cc3198631027a18243fc8e730d2d04f6319813d0d8a0a6c16c46f9895618e237bc60b0c76033c3398a6a8d171a2c00543f58ce6140430483f48de70b3c005448180561202378c02b04c6067c5208b8483d3164c66081e88b4b00ac2d240478056011a377c02b0a1621543318be10da91bae01587bf170616ac42a86d5048e09a43e7876689a700ac26940678272201403346e38a9a) (ReplayFast.packedGroup 6 0x8d2018c031008e26a441f8947013218ec067863d013a26ca023c03b008e0406417893f12a63b5c051c373100231dc58184810ade0f92023c03b006214742c585dd146e17b439a80470132033c0518e670af21bfc1bf40a3813218ec04ec4130a9a2d4429785310bb6116c22b8ea101d9011e01d858b0bba1cd42f68697146e00c417c851d1266008c1d88c7f18a2124c0fe8221058223340bc81650f8a1b6c2a481010362028c3ae403b803200c428e809d007626644d0893d0282011c4ce8cc917360bb41c883ab028e083a023c0191332011c47a882b0d3231fc39686e911b21524048827b02060dd42c2805712c605dc3ea81130a3211f2023c1410a3a011c4ce8b9b1e060e441d58aab028f0eec0ea834c808f00641de83370e5a0b5c363800b0b76266a01dc031013a011c49f803b1351027613989ef1f720ef414284ae807720bc1ee82f91002027447b8147134a322463f8103038e236c78c89650de2011457b803a828f20bc34c8c7f11b615240818965008a10bc237409d813a18f44d282d702690276105827b013a1f9c24c40478062177451b8047128e026431e8091136504d600c86e90e5a0cdc363810f8c76033c2ed86c8808f177451b858b006211cc023800d18fe02640488fab05ea1fd40818625008a10bc5fa8d51093a06d4082c4050f9d040e0fd801881231cb47ae8090808f00642ee8a370b160cdc0188c7f008e027402880990c76033c048829d0c4a34840d98243047e0b4453384d6813317742c586970205024631d8413019d011e00c858b066e392c39686e905ae250436380910bb637c449a40318062147449d894f0c3e0dcc30c4031931a265c02389ef146e24ec4c788010b1600c432e8991013218ec081cda10a2a10b42be81aa8133006419b85330aba18c431984b1035e229c18a40478416011c4c7898d0bba0e544c6863d131e28dc4cb8099129d011e0f18997018626344c7801905ae0ef4018865d1322111c023852f0a6e0b14077800b09ee012e25884e4808f00642c58339087e0d142e0805112c2075470040319c622e640ea83910629008e725893f1026251c49e8699013100660a38047004600c448a804b00322f5c311821907fe241c48485fb02062e3a025c1631232008c48a8031120a202c02589090a1e14f405bc71900b31cbc36a404b808e008c0188163171e245402585fb120e17f447289191c0a0f14623404b80962424011891502c6246401889050e5e202c287853d0e321b52025c031120a008c48a805911ca0afc0b189190e5e1474025844f0e0631441f5870d0775012e011803100b223940828047120a245415f804b120e2fac05b88c906aa098421d410582c624640118915006224142918ecf1d021c1470a4059804624540b18919006224143978b8f1016016448487310e16098c081844f0905040e0118031122a058c48c870b120a202c0238e170cba2e6403983b080b3011c011803102c62e3c302891512322414397851d00b2113c5cc870318a219747c38431160e375c0aa83ba80b3058c48c80470062385c02c865d1d9d034e4d9883f12620bec4a340599c2e34945a285028097011c0b38b8e808f058c0a38919008e246417c80230062202c2428911120a245461586cd17360e7c1d881fd0df61cd41a6879103d1011e01880231222113c5e4403986fa2e32018c147006200e40df890c8073246402380190072242402c804b0d2901de27a884a80b300c40878b8e808f246402c804700622e3c01c80231016245448488c911ca150c2fe8077120e180c37787e106c61c7203bc54303861c2c0228077038e067c1318b990e2a0a5203bc575035901664868191008e00c45c780390046202c48a8919121223942fe870b00ee241c2a0804b12021efc37e82470a1e107c36a89030c821f8413d865d12260dc402c404b80462454385880b0062012c481807f81ba06da03bc023122a23942fe8909101600c4238850f0a7a1bbc574864112061bac025890080b3069c2f0883880970d0453a807f1b6607fc2ff8b5e808f00e402c89190046245448488c90e16150c4058031171e082c2da83dd021e24043df86fd01a201dc1268793008e241c22082db060e07ac0d2871a808f008c48a87bf0e161bf4123877d0e960344238804b008e041202cc023122a00c401c8b8f121a10d408789011232241c48487bf0a8233a437e82270ef609343c8820b00b2240c0af89128177071c0cf4039921a00c401c801901761a5409a8b8e8177034c018403982b2074c01c8031121a31ec114880b1232240448388c90f7e17ec05d88e5008a06f408181c70387190415d827b04da2b9a0dec70d107902ee018890d171e056463d851d00722464464842903a6241c2fd890110160f7410580bb006219744898f870d5502ee3df80730175040e0cf826302060bb20acc90d0aa203dc01c8031171e1474297853108ca119c0728a4302b206f448c88e5120207644818efb0b620a6c48941bd869e181416581c2807300c45c7890d07ba0be401c81d3026a246447285fd101623245c785950a3a31ec2a58907008a00ec57b81030aee0eec3ec8667043a075c3c387e1037900ee01d82ed18a2199461c81b7091904d601c813484232e2468441ad987231420b3c45f0c062b54274853681a701544894031922200c448980d30422)) (q (ReplayFast.packedGroup 6 0xd4066822b017200042388721098211344a089ab135e0dd44bb86ef11f102e663d8990806b006437080cd004608ac04d800102da11c401a844d030231ec0d880e912fa26844d98455126218f457487810cc60b840e38211017103a601b80dd01d2076e38581b681d3237c074892c8303008c4cb893b0302117c0e8c841124900d606680348363026c2388947128633ac48d8937127a39042f786ea806b008c01a818f8032005423d80af02661004148416d804603340abc019066e01b445384bd041e3b9c2c486c103fe03fe00585550079033600c8023000a0d2428680cd0032001401183490a1a01dc4c840cd80da008a04dc01900460334280818f036219ec391809b01fe31ec0ab85530a2e0f540b6841a8363063c0e8863b04f62cf40c781d10c76008c0ed81b104f6109c1f1860917fe09e41d241db80320334280818f03a2156c0e984d51009075e0958d3f10f5074e37081c283a3008c066818f03a20fd402e81c283a3063c0e9863b03a23c420eac0190a02156c370834b009a3e6424d84c50cb1074600c81d30c76063c0d883e3019a1a6401185b517fe053c40280ab04f6074421383a5052e0d841c241d38032063c37081d50385048600c85010c12156c1a5804d047a388410d845903a602f409041d5819a1404011860909960b4c339863314ce32a20e9c5b31b92002a0d8c0190dc2063c01181b10387033c78841bf9ca2251a0d8c609195207fc08d8bfd08b206be2598014835b00640fc833909c1063e00c86e10032008c066818f000a1a7463d80cf04f60dc40cc804f034a069e30485b30abe2d7466382cf05aa01a400584c5079906963968189083506860dc83f08333006432b856b1b5d063e066802300ba0064396833702b21824067827b06e2046c1df86d0819b058c0118609019a063c1ca863b12760f8c2ac8023132219cc36282b1179e253a0c7c0cd0ab2008c1ca863b1322182433985bf1af21b1443882d882f32ffc4c840cd8032008c0bc8005019a060649d88d712e2265c0748924819b00640118179000a02960118997127624945f288d7019a02920bcc0190262051c1a18609117a013c10d815f897a056e360801482b30064304833709ba2ff407c811b08b200f425e41478032182419b84dd08be381400c8a890a4903ce00c833901e501ae03589928047058c01141458d2e0fc2080c1930b09027628e81d10e021c0c32e866b0a6618cc31883bb080212c40aa800b04aa092c3268068804700643708022811700640c883490aa2049a039c08700b60902032c0190e5a0cdc032818f10ba159c453405d8dc20062013c65f00e5008e013802300ba26a441f897d128e26844ad858b0bba26dc69f869708aa172c29e8a190de606ac3f281db08090176013805d013a266202ec0270202009c011858b0bba28dc34b85ed0116017404cc0dd0b49022e49b89331c821cc4045405d92960dcc1cb84810c6d011e36d85cb0bba162c52c82e90e660504253805c804f00640118027008e26644d0893d12e6249c4c682e1074e3a345cd88f5133a0b5c39680e911b200147b1805f9b8613fc1e04047804e008c02389a912fa251c498858b05c21c6a023c0270046011c417893f125225d42d582e1074e0a9439d8384808f009c011858b0bba28dc34b85ed0e6a011c01b80dd090d011e49b891b02be39042d585f2806f041449040278032008c0138999134224f44b9882b0a7a142c4c687070282037436a81b704be0dd44ce827b13361ba431d81450e5a100431884c70bb60e3c21c81891c7a106a013c01900460034013882f135225d429e850b131e1c5c40080dd0daa06dc14389a513461cb4374857f0b0a0f041f9818903da002a013c00d0046162c2ee8a370d2e00dc4be84550b961b6c29e82e90356009c50c87c900be15f201bc5dd0b161a5c51b800d004611cc2f68037043e004c72186d4806f17742c586970bda00c404c80cf026a0b3c2c585dd0d2e16940aa866e806325c40cc84690da9008e018803707c6008c4cc89a112a224f44158046804700c401b83e3004626a44a3895b1262162c2ee837305c21c4434b835906b6068452f4023806200dc1f18023028e20bc0518952828f00c401b802307c614742ee8a37020a028c48e402387c624fc4098933123617740118ae503c2056c13385a502ca080a01bc0310a3a00dc4d0893d124e04161d382e1028e2ae201bc159006200dc4d4883f128e24c42c585dd013218f44d987111ebe059c114896d0152238c0288d21021e05e447f403780621474082893f12520e9c1708037028f1cec3818146820b0564018858b0bba11cc39a8181020a0b7c1d38eaa820b177451b8099019e18ec2f684730a3a3d7c0b3822900a206940878275058e055408283a7092504162ee858b123e10bc69088e7036a1274082847c821f006439682d704463be408741a5919604440f288b48303162c2ee8697146e05641ee80311c96246c388815f03020fc413d4181803218ec2ee858b1ebe24d42178d2102ce2334028817911d2060416b82230dba0fba0bcc1b5093a09f423e41678e5a06442a8858282bf00642488549000a23320acc98d132e263c018851d0b1617742f687351276249425f82e1028f1c3c1dd41138206104a01dcc7f0dc500c601d80311332268404ec951127a20ac74b80479736) (q (ReplayFast.packedGroup 6 0x16140c485b3080e162442e84a316f504761b8827a8233182c29c82e681a7011401185b50147046449540619452038202cc019066e13744128a450b1203b434387f6808b00d40b1804507da018408e863b0d62038403180d30126028c4a380591265034e0118035008a058c1f68061023a018c31d827b01c21ac4105806d099e109c069813d0135018e0b1839300c616ec00a84c3029904760228163006a018408e815701262a5c05189471266250c02cc937127a39045cf80588147028c4ad83c31365028e01a83ed152e024c05186b11a7e2ba464489511296145436a40a38dfe028c4ce8e970a422542051c63d0145055e0b1839302ae018a08ec04502c600d403080230b6a082c020806d152e026c01b80d381a6256a04dcceb023901b63178018808301b40b183930136133c0208157802a11ec649814d8b0a15fc2a88192813700646ec8a691caa3b22030c045006a008c030809b029a0a0423d8629041905360b18045006a0fb404d863b04f6038403080230b6a082c293811d006e26840548498823b09ec1f68935127a03462178498813701840b18045006a0fb401185b5014a024c54b809b01a200dc4d989a1015225f44988ae90c7a168417086d6806f00dc06e81db023904f617082a4823b046449640d1806a2a5c0498947128624d4675891b126e24f421288e906c217c40dd409b8416058c02283dd00c2008c052803507da2a5c2da800d013626cc4d0896d126218f457482e30b79026e01b839901ba24b439581b680c30064022803507da008c04d8eeb001a047406885bb002a018467284bc81a3006402280350046058c04d8ebd0ada003408e828101a20cdc28f831709ba03b208ec0190c7609ec1b88eeb007e00542cc80af0521026e0118163008a00d41f680a501360034068801500c3014c011851d02c6044411589ed0a6e10fc03081050239044600c83490aa20644705808a81a3147401a83ed132e034407b8925131a07641d381111f56127a04dc023008a00d404d843900da04cc0c780150b3208cc0a6863281a303444cb413380da04cc23f8551032200542cc8689029a16e2099c01902c60c2428486691b8604f437a818b01820b2c0a98133001504f600c8dc300d20a44168881d0179026e0b18197071e10f2022c045006a026c0b6863b04f61a64011813d01262a5c0ab842702c600341cc8f0e82af003400c837102120dcc1ba894912a223ac2178a271816015c05a81b30faa0bdc23e833b119d04f601180450ce61a640b185b5027a055c31d827b084e003469f816e82af055c011416f8232256a09ec023008a026c01a8109027a31fc006816d0c7634fc4a48951119e0604475416d804619cc0abc06d0c6218cc200814f802a0536299814d00d23ac412784b30015053629981331d4204da09ec1630ab204f41ca40f580320cf445681ff117202f4741409b804619cc01a860b01361752074c6730c16175204dc60b0ce617343fb8adf160e06bc6eb40458032058c01a8023013603a4029814f0c761924402864b1b86053407a803501262a5c13d8157128e26844b688ff11c625f449883750e72011466d8af70375055e01a82cd0d32055c396856282af008c2da8925023224ea07ac0190692062c060811f0d7a073c0b980f4829b00643248dc30c962014029833700ca0e6c35d85d3039e147c0a686bc829f026c01a802301d219cc3188633014a325422e85d681d3006404d8035004619cc1a385bf0c160b5c0a781831b8602fc32580e900a238a4533820d141103a600c803505ae008c0648925073224ea05fc67302dd026e01a8023013604240b185b5017e03a431d880502ae00340b689a112da23fc47181818e72289c605858d0b5905b634c80d10232247c473892711960fcc21784e70461055e011869902c616d40b3800d132e046449240e98046026c08486730d32058c2da86310c6614cc200889908ba175c21f800d01d208ac0308119023b25b447f80a9189e238a08cc2e1074e1cec387838481d300646e1834905ee02f406084a880c3247c473892700c2232a068c925058a0a2a05fc019066e02943248dc30a3e165c5448588814b006419b815700da143204dc6730c162b7c5838bfd0fee375c26d84b30166090405f81ee806b0064370816301d2026c01a8a97014a0464267863d01a10466074809b006a2a5c052827b03ae109c0d882e11a7e255c4a882a512b503a6011845f014a31ec4cb81d1127502de1e886b2814b026c01a8023014a033422680e901c203440df803503ae09ec23880b71a7e0dd447586ef129502de01a8933126e390405b40d1813603444a140e98136008c06680a5006a33ac37f8a9701a218f42798e971341034604d803513662674051c9570c2e028a066c1190031029604d8035004631ec031c98d00830e5431e8992806b058c01a809b008208bc00c404180321b8400c80350c76026c0118041000a08ac13d8001014a06c41ba80e912fa26844d9845511c624c4031878101a20b840e380d50a22098a020c019013600d477580230c760cdc260827b06e202e402085d3046e0bdc60a847b015a12c425e40418032130419b8c7b0612147c020811d148902e600c83370b76143201ac019006a033405c86e1004608ac04d8001014a06c407489ae814b008c63d80a48173006437080230136) (ReplayFast.packedGroup 6 0x6a023c0190d6e19f42338ad7023e101c07684a110b9006e0038df30046034c003801b00460c7c00c8df30262014c1cd86bb0a1a2cfc0238f6900b627aa023c0190d762cfc2868047024a2d7c67284ad0481011e00c80bd1cd212b44f5401b800e008c18f801b008e0b140258de90a5d012e00c8589041e29145b181ff01d9011e0a3800680371edc00c40078032008c00d804b07c603ac00386e10046025c04e8325123624a44078921124e3c5c2c58046813b24cc4a98951123a162c17085ae812f035c192812a800f00643708023000e0c9448d89291a7e025c31d809c800f00640118157138e04b42a8820b102e254c4a885dd000e08f430d81cb0a61055e2f3802281d718444ad404b8036008c075804b08ee07c463f8d0f00321b84011815b152a055a0adc8f7065e254a0abc0230e0e055c197873119f623a447a82630de634fa0abc70712662544400814101ba11b209ac53d1a1d012e00c801b0046056c0be8135026e012c2ee86e102ad012e00c86e1152e008c0b7833112662544025894a82df2a5c46688d3119e2364400816e82fb00640ad820b01d6006c34c80f703ce01747dc817d01262a5c49f89a9133225d44a98ed706e62c0c400850b0e5618d457a85cb00ea0a4c174835882fb024c0be897d134225b422a84491e52162c55b8a1907a61a120bec093152e001c67d818112e6258c395817c830333ec049858b0e6a00341cb837318ee06040be8637085e0584137835a82fb18d40be4181973e2a5c4ae816f8c6a1692003c0071291056e00c86e10046006c0758c7f026a056c011801b01d631fc09b802318fe04d428e820b146e00ec14f8007066218fc67d88cd0b1610bc63b839706e61d9413783bb02c20d6a003c93312a2162c50788010eca169424b82a1000e066c628816106a1056e2ee815791b20cc44a84137832a256a09ac8db0662254a075c22d01d600644c78997026a1b844c64135952e162c49d897108d2011a075c01b004603ac4a7833111ad03ae00c801b18c20aa419e80e707ae14dc0b8807d048102462ed88050d91006e00c80eb0122006c011813517960014064c05300bf006402f80c8826b006407580910036008c18f810f0206055c03986e100321ba43968275026a04da0abc02301d60c7c00d810f012201741d6807302ae23d419988d880e7006408780650e5a0b3c16a806908360694201800b0946090403980af039d055e4f78a370e5a008c18f81350d8e09ec1b8840d0a2a229c0d18b2d128223e434b86db0b960ccc1748074821f0064374872d03221612075c01901d61b8416b801b0e5a008c18f81570d22043c0ad85010c3604da0b6c0191b861ef46d78e7f055a077a0adc01900361b840ab810f004603ac16b872d063e3ee4028822304f60dc46d781dd031239fc1ed88b9055a08ec2e381b3165a168c4cd410f8c760c34028810e82af006407580910036008c18f8005027b017c04740eb80321b8400d82d7026a03ac09e80a90bf104f600d80eb05ae008c18f872d0d8e18ac32b40eb8032008c18f86e105ae04d400c80eb0e5a183c0ee813d114d04de13d8371026d03ae16b81910d15024600c801b0e5a008c18f80eb01222f2c00285510322014c093c12701ca09dc1678415194a370a048c0eb0036008c63f8091020723fc19988e28123006402e8091020609d403286e90e5a008c18f827b06e2161409b82cf05aa0fec02c8069041e128c0398204826f1b2c15a840c81d7006409b86e10036008c18f814d1ebe014408780190036014411186e105ae1cb4011831f04f60dc42c281dd031239fc1ed88b9055a08ec2e381b3165a03ac4cd414d80321594047413d80ca179400c8291015e005209bc01b00320ef402c86e105ae04d408185bb02232cb43504107919a0cac48d40999002169200dc01900361b844c7898d132e24ec41389710bba012e40080988037008c00d804b01df23cc19489248097006c011804b01b3249419588d680970064370820b0036003428e80f7000a3ee451b898f131a27544cb8961124a12fc2c5873501b209bc24b83a702ca0794185401b8036008c18f8019009616ec4c840d391e60ccc46b404b914e016410782a318920aac2ae86f91321006e00c802300960ef402c82d7063e034c162852f0a62118400d80ed0626070411d40d380320ef402c80e7020e14dc23080bd016604dc14885991321016600c8ec90979012e1a283bd0a6e03bc00584f7132219dc025405580b2015414040a580320ce40fc8a6907fe37e4028823901d9028e00c8337014a18ec7758c0b144e06cc05a82f71b86100428f85b7048101160c88551022216046498240806f142c36a4035827a0532011c0190dc2058c02280a30e422cf40518045006a0fb44d787211282033c07080230b6a034c0828281006e05b40ad8157114d056e00c815b148905b600c83370a1a055e79f847a820b082c068c3ed019e266c068896681a700644d780230a3a0414495833701a60a0426e811f01de03b47c0847a823f006419b8319148a14dc1df883481a700646ec839118ce101a051c045038600d40698045135e250401186990b6a26440a680a28193006439683490192064416782d50ace103c0058173023e0f040608ee2829b006437483c081a7008c0228941135e1a644c880d3027b006439683370dd2)))) (q (q (ReplayFast.packedGroup 6 0x8247ac401782c6006400d80b1041602cc00c80b10036001c011803507da082c1ee80f7003a0a7402c8a370072087c285809d0e2e1ccc05f84491e52031c35f8eab002e045c0138214807300641a4837b0aa20b740e482d10a9e042c12140358032001c0c880b100360d2429c80930a8a0164297801d10b2119423f8043054e07341298d008047006c0038991003a006c061401d80320dec01f84cc80370064003801b06920dec00e805300220644396879b081e0ee413b805e803b0064003801b06920dec1ee8005076a0e0c098871313de007401c8b6d100a073c563810c803b28dc0038357019e2cb413d81451319006e00c800706920dec04780119322003600c800706f61b62003c16300ba008c008801b138e07c423b8007063e007401a8023000e004400d81f1005e04d46878a950a161c5c39981b7001900be4ab832f11f50076733832f0291006e00c86e10032008c008801b025a001c00e8dd914d219541618041014a00ba020c0230022006c096800702d2007609b8e6706621fd200dc0190dc2008c008801b000e0ae407b820b0082018c267801d0c7a09ec21383250135018e15c84a50bde3f4200ec023002203ac1f180070572133c628863d04f6109c0308d2b064a007403f894a80830044003806d07a2070c031804080db0064011801100360f8c003816b064a080200dc011000e006c1ff8219005f0064370801100da070a00dc0190dc2082c0038e4b003631fc04c401180321b84008402591ce13ec4774011803200440038023063e00bc03b810317960094043800d0116057c54b84c9036e03742dd89768117237c19988fa810f1adc63d8281023e13742ff80ec80ef0064003801107ba008c07b8077092a17440028087017a024c194880f125a247c4908ce900fd021e00c8007002201dc002828100a6008c18f8087005e06442a8859f011604a40e680e5012a028e00c800b1ece3dcc1b382f1081502561408467025e173203bc023063e021c28680770b7626ba03bc02f18fe001c008844d152e021c011831f0a1a132403b8095001a06dc06e895d12e6028c4bb4095800e00442268969133a028c4d54087803200bc00880070046392c043821f18fe10742e88eab0c4a0ca40554087889a2a54285853d010e26a447f89a11366114452d858b15ca18f410b8a190103198c354402f8022008c0698023000e004407780c301722642012cf0d06660522008c3dd000e008c1058081004a1a44017868d00ba39ec008863d0bde11c413d837501c2322420881c70d461aa43e8866509d5004634683ed1cf618f413d8499085e025400840258032082c1ee80f701620174012809b800e008c1f6809b015202f60498a9707da02f45748c890442071c3d58335074e2ae427d849312ba25cc0b0842f0c7a126454e40bd87da25a44ce842f10020af2012c0190dc20092054c9a1015202f44d940b381a21c82012c0190162001c01280d7003202c405940818032009400384c10dc202042dd80d7820a1c82041cc67135d00be0838022804b017400c802f0416001c0118e4b1d56020c0588059004a02ae1398a37017e02ac75440bf84e626944cc842f017b18f424c827a8157276455c83a702823324249858b02ca158424b40598c4a25b2017c0190dc200bc10580071c96016404cc21f004b142c1398087135226844d98a5b0b161a5c2e58024810f09cc51b872b01ba06dc4d28099133901661de8059010e12bc79584c904e628dc2dd872509a21c8204ec9a9134225b422889b2805f0064370809d005e001c4cb893b124a2a5c1d38ab90e06264c2828970805f027401180d9000e02ac01789910167166400c8dc3087a00fc2b681328157027401780b71321027600c802f1bb2147c4c840839d560cac3fa402f80321b8400dc0c3000f00643708023005e006c00380830156271c096809d01d2070a055c0190046271c09682ef03a5027600c860b0156048440281d48107008c00d85f5005f0064017801b0046020c5e580050192020c00d80ef0045020e00c802f0036001c011831f0c160b5c041872d012e027402882230d9616cc0b68189059a329204ec05d0dee04740cc4097803202c409e40838046006c04180d8812b0cac48f4083800e020c011831f003600bc1cd899100320b5c30580bf100a03040c585c302462d640d440838032006c002802300360362025c42b003100be00c801b00460c7c0178bcb000a014c025872d03221544093404b8046006c077802f8032001c30582d7005e012c3968c7b00a2088c02dc6cb1df216ca025c023005e001c18f803d0c16012c028836f058a2a24005842106ba136a025c179000d00be003860b005e03941fe8150805f008c18f802f007b00640f98082805f00bc0a58a49003202f425980b2805f182c544401b80321b8400c802300360c7c003802f0eee00f423b81f10096014c0e186730b76172404a818701c605fc18c86b5100a07fc29980bc8097006418f86090ab603e408d84dd0b92061c0718391024602f422c8c670b9900f6011801b063e001c3bb88f3065e253a017c01b000e008c18f802f08ee00d65f3865501ce292407a402f803206b46ec8a69014a1954161401b80321b840038023063e006c0238df30096174c0278035003205640d38087077e12f442e803d08661164017404b821e) (q (ReplayFast.packedGroup 6 0x1efc134842f0065030603685b500c200144b9894b103e2484192839d090609ec5cf8b990f1e12640fe80c10605022604a808100da017410581630b6a018400280171366255c41b892d1b3a0ae44bc899d18a209ec2b9837703fa12645cc8089018310b416d409580ba058c0308005002e3bbc04a863d0c8220ac05fc95112e614f43978036812b001c00b806d00ba030c0aa81631dde0204030800501ee255c41b892d1b3a0ae44bc8e430d26267432186f30be61dfc0bd8a3d173102060368007003a01741058023000a005c20b809b078e0f24061827b0d560342036c05d010202540368061000a005c0b1821f152a02fc063830512b6198423a8451018102fe0368005002e018410f853d04f6142c54a89b312ae26944ce872b0e660ddc243408180ba0184002801702c6020405f821f152a031c4ad82ff0cc102060b180bf041602540368061000a005c10f8a9504f6034c063830512b61984228828d06ee0f8404040d78e5e1ca2069c005002e02540b18061043e01b429e850b000e0d5c3c080c7060a256c33082990b16296c36f861d0e35031e0368005002e14f413d850b018e399a05fc09500da018400280171366255c41b89a512f209ec1bb805d0e6216944ce4095802e017413940858e5e1efc48e406d80ba0184002801702c6087c777853d152a142c733872b0e6201b4320872f0be501b64ce89a50c86121a035c7831a2d018602e80230aa2005c002800702c631fc0358c7b0a5e14c442c846501ca002c5218efb04a60184033828107ed01ae00b802318fe058c75580050726001c2a8847b0ad2160c2bf818d097613640498069001609241b48e3700d6266c37689ae80d71b4c0368d828063058c31d888105ba094403f80ca804701740358017000a058c4cb802313262494042897104f62a543df894f06ee00c2042c01700d600140b18997000e008c05f809517060dc44c886ab010a095c3448c8307ee38dc338409580d6001c05f89910d5609ec12b868906e202f437c80c506d901ae00b806a8047017400380bf014a00140118095002e0c0469689971372113401c80c304f6264c4b8894f08d2031e39783770da9030e31d829b110102961e480a4812b00d4003809501ce0e244164023817e00d4003809b013a322c0fc839107960f244cb800b173219742eb899108c6008c5af40c1851a1cda05fc05d002e0c8a00cc2a7003102f612d80188173088c00c40b38dd20062058cd0d003102ae0e78018815312f400c40a783ce0062052cf8d0031028e7cc80188143388400c409d94d2006204dcdd9003102663578018812b22b400c4093980a0062047c3370031023606080188117276c00c408785ee006203fc381003101de1bd801880db071400c406783820062030c2f30031017e1a3801880b30ce400c40358676006200ec34b0031006e1a48018802f058c02e800700b2007400d805f002e001c1af899b021200144e3800706be033c245801f01c203dc4aa851500823d3c5cf81b3036a01d403080351256289c1ce80a080c3154423d852f002a15a4298842308ce3bec76c405f80320cec00e801b02120126003844b019e09ec4cd801906e23d3c0d982f7016a289c4b3402b8056001c22580cf0dc9006e00e80070036012402cc35f135d0126238801f0a0e00d654b801f0b6a1a64003835f006a00fe277899a806b266c00289c701ee25545cf81fd00ae1d3c3f5804912560e745cc870311f231a4336401f93de28dc003835f1336033c59685150b46168434b81fd0b3624aa00dc00708e2005c00e8c7f003e00ac00d89ae80570be4003844b133627bc067827b165a28dc00383570b4614542d08697005610b41f881fd033a1f1408a80a712ee1cac3988ced0b4a114a00fc0190c12046c1e48f8c803b007c01a800706be3e44003835f019e082c00e803f01c2012e4cd804184f6126428a8f4f085e10b428c808d04da247c09d86da807f0464049401d800e0d7c00e4035802e013430d855b0a02009e24d838b08f5007e00c8007002e079c00d801d00320d2c433401d819e044200dc0670b7605d200bc0050036265c4c88007002e0064033801c802f001c033801706da39741b5839107b22e6412081730cba007a00dc01b1321008e00c81c10d01006e00380670d72005c00d401f895618b4025859c803b09642968c050c9216a200dc00700ce0dac1e486a50015005e00c8007180a26443248626800b00643708163003e266c00c83dd000e006c00b801d0e26007c4938005134226743df88f50652258c226803905020d5c011827b07e21f84013889d0cba28b44cc4023803218ec32084cd1332084c14183af1dc1007e00c801b002e1134003801d0e26001401180390322007c01a403980c220da00fc44d085e0f740038357003e033c39080391e9d007e21783dd000e0d5c00f863d04f6302c01cc1a10931007e00c83dd000e0d5c47d892d003e2694266863b04f60684605401f885e07842c58c3716821c44221801e806b11344b680591036247c4b4863d0a2a1bac4ae85510b1d008e00c8007002e006c38980050502014c0c883490a72024c2a28129030a016458c88590146073200ec0190036005c0038309003a00144c88961131a006422683dd000e0d5c06184cd0c7609ec0708c0b07e206e4479401d80320d241bd83b5081a) (ReplayFast.packedGroup 6 0x1132000c05d0002003c0128fa4800301740b1801d00023e440074001803a033c0038005002208ac1058471035a04b413d800112aa0ddc02b81ab00421f7c4d7800512560e746c38b990e0623740de857701b6091a003c01705ae003c2ec805f000a014412180a300220fe401e800700ee0034791825d00de031405885b31ef23d9a00bc007002203e456f8043001604fc045401180ba003c139801d1f9e003c139801d1345003e02e8163000a007c00b8011000e00a41ee8005001e007c008822b002e1c841b88023003200e4003835707e2266c01589ae804700640038023000a00a64c88569002a064c1c9847b005e160c64984bb09b2123c7c084b68033001c002899118f611ec2b48281192600547c0802f018a00a40788f3f1ece14c400c8b75074500be1c98100805300140038df51eb2023c0578899010d005e0078005003e004400b802906a6001c00280150d5611ec057802d0802026432d4029800e00d413d83710da616ec3ee8b6c8047001c03b8005011e12e2007c005003e08ac00880330e42003c01180311336033c096820b0a2a126428c802f11c625f44d9893112b600a43c0837705d500be002812d005e2552019c007003e00cc3694035800e007c31d86068067019c1904031800a001c02c809d013603cc36083c91a5202b4018872106e2050c043403183f2001c0028059013a026c1e486c1019a027c64a8240801f008c0088005003e08ac01c800706ae0f740078017019e1c841f8826d133614546058977135624ac37589ae80571c8413680cf00721454605897713561bac4954023841600ac011899b000a007c1158011019e00e44c88c7b0081008e0188011003e001c011827b06e21aac34481f704ae02f472e8df9018900c61058011003e005c390899118f60342015c01f000e01640fc809d0136322c1c483910016119c37380831c1d004600e80cf000a007c115827b01c2004434c802b12aa0ddc0e387d1006600c400e8005003e08ac008802b12aa11dc4d780cf01c2007c4cd847104f60ddc0e387c30b6a145400288dd11f225dc01b872b073e0acc5cc83eb18d203ec07e8ced1a0a146a018c01d019e001400f822b01c209ec0188011005625541bb81c70fa21a6463d80339336001446e88f90cfe259a018c01d132100ae00e80cf000a007c11580e1041600ac0258059009100ae00e8005003e082c4c8801118f606b4096802b135e00be067827b01c20ddc0fe878912560e744cd8005176a1d12015c011003a2552008c005001a00ac027801f019e09ec07083dd000e0d5c008856907e209a413681a71e9e236447a8ae712c500ae00f80cf04f60384003807707ba0d5c305805f007a0fc412f8f23027e03142d985cd0a56173c23188b90161007e0b1800706ae00c4596801f13361c8451b8697038e0fc44d7872507420e7c37889aa803f00c44d78033005e00ac00f40338062264401880cf000a266c59686e31bb500c6003801705ba01fc12880cb0d5611ec00486d2805f009459680cf0416266c28a86970b46187436d4025800e1aac12b80bd0da5008e0188006803b0d7c0034017800e004e35583b704ae02c2002c017003a001402e844c800b00740b18061000a03dc01a89c7152e004c017827b0046256c23a893112fa11541bb8d23057e14f411281c715361e0c03d83eb02f6217c0ae8ae28047001c0118005003a00d44e3802f00c209ec1b8806300262a5c034872f06ee071c0128d23057e1994019819e80d30d5c1f8825f00d216644aa4063827202340c68152805f004c0308005003a00d454b89c7000e058c03680f70c761904017895b08ea26bc15f8599053608940498155027e1e0c1b5817b161500be0028061006a004c3208a97005e14f40428036805f18ec009800500c200d40368007129625dc490839d0e5e0a6c0aa84928027004c2ca8061002e001400e8035152e271c0b18957125a36742a3802e80270184002801d006a2a5c0b1806d0b6a004c035806304f60c144ad8475126225f422a837716aa2c9429e81ab153601c4329406b80c2005c0028a9702c63bbc31e8641017d004e0308017000a007401a8a97138e058c07b89b312ae23ec4968d9d12f2390c009899d005e1ccc1388db103761c4403a403580ba001c03680a5006a00740b18061000a005c061802f00c60c144ad847512fa20fc22a82bf0a7a1aa413d87810e120dc42388a27050226bc05a84dd053602640554063805e00740318a950a7a142c13d872b0e66035c031853d000a142c399827b0e56001c1ab895111d60fc42f882bb0fc21aa4333853e80c7018400289731296207c68788ef057e2e7c6918b250e5e199434d803387621c341f5402f803a058c0308005002e03dc4d9895711f600bc41b8979002609ec1bb872b006e08941d88731056601aa00ec06d002e001c00e805d006617641f6804d0142018c2f786d31335018e00b806d000e017401983ed000a058c1c9802300c202042ad80630112160c0bb827b152e12944d989571b3a25e4349837707d62e641478036811318ec30388808067020402e820b02c601840028095011200cc182895b01d624c44be883f08aa14f413d87190f0212640fe82eb085a0b6c06a403381822a5429e850b04f61cac39980d7018214f428580050e6609ec395800706ae254448e83f10932))) (q (ReplayFast.packedGroup 5 0xb2432e8b64800b001c0008289000a1dc406f863d001e0b9400a801d0035005600380010ee21c2c00b831c801f001c0008e4900221dc41c6800f06f20e5c1b98be9061e0cb463f82b6801f0004001800b05120bf4724801100a60fa41c68055001e08a400a400f80060112002c005000e0004007400580021dc406f801905ca007418e8005000e1bf40ed401d8016023c2dd88a70a1a02a477385d30d8203fa00cc00b000231ec724401182c6017400080190022037a00dcd3f06f10046001800107d20fb400082890022082c24c8b828033002c00080df019a00641e78b990016000406680df00320de405b82e5063a0a240028007173e1bf405d400f86f2003c14440198026000400580cd063a02dc3b889d9000e00041728665002f001c00286fd036d004600380011f85002e02e800a801f26dc3b8400b800600040b183b2800f000c000831080070174000800706f22194000835f0ee234fc001867308f61004258863b029e18ca003c00102c6037c005800700220b9400b82b70032014400d838d001e000418e83270d9d006e39680030c160b5c05c86cb034a16ca00cc001000e000c34e8864802f0044003801b012e3d8406440118002001c0018c7b0512002c1f4800100220e340018167045631ec17e8015802a000415b89ed0a6e10fc2b84011800631ec0b380510e5a182c16b80b900b5002e0008003011e001c396801700ca011c0598df300e61b1c00c40038002081c02e80030002003a001c001003a000c1c6801100160a2200ec00100060e3400883790ee20074122400b80020de43b88001000a0abc06f82e51c0e2b940e3801f0aea15cc131400380021dc415782890b16037c005831d0006102417240038006002c00386e308f6005403e8f8e8017000c006801d00b216ec23d801509561b04010800b03ea0c62010c05902e20c6c259401f8002122200ec001000e00441bc8771001a00ec69f863b0825000e000800701be00441bc8771055e0a242c5801d05ca142c22280010a1603dc105828905f2029c17e85df089214ec3838c770aea0004144858b000614a200ec0070aa200742a8869e803b140430d804d004d00660488864802300040078010802f0d7c03b872d011e14d2008c001000e0abc144858b01be1dc4008831d00f2005c1c680190e360b9200cc001055e00041d381670af60ada00bc00110ca00040088007055e0a242c5801705ca142c222401780be053423d85bb002a12ac34740118002001c432808f021e02cc032872d100a044c0d2809105ae01ca007c35f10c900360008864800f000472440059436000602e8001001e00fc000800f003a) (q (ReplayFast.packedGroup 1 0x4c1bc800f072216ec1ef830f0d562fa41b8800b0d12002c001802d04ae397437c8639018a1004004865a801f000c000800700220e3415f844d0512) (ReplayFast.packedGroup 0 0x3402e81630002001c0028011071a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h42 h46 h53 h58 h59 h62 h64 h111 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u46 (R u42 Z2335 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2341 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2346 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2348 42) 46) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3902,(R u1 Z5 1),(R u1 Z5 1)⟩,Z942,Z1626,Z2674⟩,⟨⟨(R u71 Z309 71),Z3974,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1102 70),(R Z1825 u164 164),Z2840⟩,⟨⟨(R Z550 u140 140),(R Z4048 u26 26),(R Z550 u140 140),(R Z550 u140 140)⟩,Z1339,Z2054,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨⟨Z768,(R Z4133 u45 45),Z768,Z768⟩,Z1512,(R (R Z2483 u110 110) u111 111),Z3471⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3920,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z976 u148 148),(R u65 Z1673 65),Z2695⟩,⟨⟨(R u1 Z370 1),Z3992,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1146 71),Z1879,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z575,Z4067,Z575,Z575⟩,Z1380,Z2185,Z3297⟩,⟨⟨(R u1 Z804 1),Z4152,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1544,(R (R Z2562 u58 58) u178 178),Z3553⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3938,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1002,Z1748,(R u62 Z2768 62)⟩,⟨⟨Z459,Z4010,Z459,Z459⟩,Z1184,(R u70 Z1944 70),Z2903⟩,⟨⟨Z625,(R Z4085 u53 53),Z625,Z625⟩,Z1407,Z2231,Z3322⟩,⟨Z873,Z1567,(R (R Z2618 u59 59) u179 179),Z3642⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3955,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1063 6),Z1783,Z2812⟩,⟨⟨Z504,Z4029,Z504,Z504⟩,(R u57 Z1229 57),(R u71 Z2000 71),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u7 Z701 7),(R Z4105 u48 48),(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1454 u157 157),(R Z2270 u106 106),Z3384⟩,⟨Z907,Z1598,Z2651,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3906,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z950,Z1633,Z2679⟩,⟨⟨(R u71 Z313 71),Z3980,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1113 7),Z1833,Z2845⟩,⟨⟨Z554,(R Z4053 u26 26),Z554,Z554⟩,(R (R Z1347 u59 59) u155 155),Z2062,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨Z775,(R Z4137 u45 45),Z775,Z775⟩,(R Z1529 u126 126),(R Z2487 u110 110),Z3491⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3924 u48 48),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z983,(R u42 Z1695 42),Z2729⟩,⟨⟨(R u1 Z383 1),(R Z3998 u45 45),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1153 71),Z1884,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z579,Z4071,Z579,Z579⟩,Z1384,(R (R Z2194 u59 59) u171 171),Z3307⟩,⟨⟨(R u1 Z811 1),Z4157,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1549,(R (R Z2567 u58 58) u178 178),Z3582⟩⟩,⟨⟨⟨Z163,Z3942,Z163,Z163⟩,Z1032,Z1754,Z2782⟩,⟨⟨Z477,(R Z4016 u26 26),Z477,Z477⟩,Z1191,Z1958,Z2909⟩,⟨⟨(R u70 Z664 70),Z4090,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1413,(R u42 Z2239 42),Z3328⟩,⟨Z882,Z1572,Z2630,Z3661⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3962 u45 45),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1071 6),Z1794,Z2823⟩,⟨⟨Z512,Z4034,Z512,Z512⟩,(R u57 Z1235 57),Z2017,(R u122 Z3090 122)⟩,⟨⟨(R u71 Z714 71),Z4109,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1476 u89 89) u125 125),(R (R (R (R Z2323 u105 105) u110 110) u111 111) u125 125),Z3390⟩,⟨Z919,(R (R Z1611 u64 64) u160 160),Z2655,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3910,(R u65 Z25 65),(R u65 Z25 65)⟩,Z957,Z1637,Z2683⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3984 u26 26),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1124 7),Z1846,Z2850⟩,⟨⟨Z558,(R Z4057 u26 26),Z558,Z558⟩,Z1356,(R u57 Z2078 57),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨Z784,(R (R Z4142 u48 48) u53 53),Z784,Z784⟩,Z1534,(R u57 Z2502 57),Z3501⟩⟩,⟨⟨⟨Z88,Z3928,Z88,Z88⟩,Z989,(R Z1716 u38 38),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u65 Z405 65),Z4002,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1163,Z1892,Z2890⟩,⟨⟨Z609,Z4076,Z609,Z609⟩,Z1394,(R (R (R Z2219 u105 105) u111 111) u123 123),(R Z3312 u126 126)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4162,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1555,(R u122 Z2585 122),Z3606⟩⟩,⟨⟨⟨Z189,(R Z3947 u26 26),Z189,Z189⟩,Z1039,Z1768,Z2791⟩,⟨⟨Z484,Z4020,Z484,Z484⟩,Z1200,(R u7 Z1974 7),(R u57 Z2924 57)⟩,⟨⟨(R u70 Z676 70),Z4095,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1420,Z2256,Z3359⟩,⟨Z896,Z1578,(R Z2643 u113 113),Z3690⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3966,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1077 6),Z1799,(R Z2832 u53 53)⟩,⟨⟨Z521,(R Z4039 u45 45),Z521,Z521⟩,Z1312,Z2038,(R Z3103 u123 123)⟩,⟨⟨(R u71 Z726 71),(R Z4124 u48 48),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,(R (R (R Z2328 u105 105) u111 111) u125 125),Z3422⟩,⟨Z926,Z1615,Z2659,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3914,(R u65 Z32 65),(R u65 Z32 65)⟩,Z963,(R u1 Z1649 1),Z2690⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3988,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1130 7),Z1850,Z2859⟩,⟨⟨Z566,(R Z4062 u26 26),Z566,Z566⟩,(R (R Z1372 u89 89) u123 123),(R u46 (R u42 Z2135 42) 46),(R (R Z3262 u111 111) u123 123)⟩,⟨⟨(R u1 Z795 1),Z4147,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1539,Z2548,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3932,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z998,(R Z1743 u106 106),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R (R Z442 u14 14) u26 26),(R Z4006 u53 53),(R (R Z442 u14 14) u26 26),(R (R Z442 u14 14) u26 26)⟩,Z1174,(R Z1902 u69 69),Z2897⟩,⟨⟨Z616,(R Z4081 u45 45),Z616,Z616⟩,Z1403,Z2223,Z3318⟩,⟨Z858,Z1563,Z2610,Z3632⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3951,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1048,Z1775,(R Z2804 u126 126)⟩,⟨⟨Z496,Z4025,Z496,Z496⟩,Z1210,(R u71 Z1988 71),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z691 7),Z4099,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1450 u157 157),Z2266,Z3376⟩,⟨Z900,Z1585,Z2647,Z3752⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3970 u53 53),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1093 70),(R Z1820 u164 164),Z2836⟩,⟨⟨Z528,(R Z4043 u53 53),Z528,Z528⟩,Z1322,Z2045,(R u62 (R u46 Z3166 46) 62)⟩,⟨⟨Z745,Z4128,Z745,Z745⟩,(R (R Z1502 u14 14) u26 26),(R (R Z2406 u45 45) u48 48),Z3443⟩,⟨Z933,Z1620,Z2663,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3903,(R u1 Z15 1),(R u1 Z15 1)⟩,Z945,Z1627,Z2676⟩,⟨⟨(R u71 Z310 71),Z3977,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1103 70),Z1828,Z2841⟩,⟨⟨(R Z551 u140 140),(R Z4049 u26 26),(R Z551 u140 140),(R Z551 u140 140)⟩,(R (R Z1344 u59 59) u155 155),Z2059,Z3211⟩,⟨⟨Z769,(R Z4134 u45 45),Z769,Z769⟩,Z1513,(R (R Z2484 u110 110) u111 111),Z3472⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3921 u45 45),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z977 u148 148),(R u65 Z1679 65),Z2697⟩,⟨⟨(R u1 Z376 1),Z3995,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1148 71),Z1880,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z576,(R Z4068 u45 45),Z576,Z576⟩,Z1381,Z2188,Z3298⟩,⟨⟨(R u1 Z806 1),(R Z4153 u53 53),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1545,(R (R Z2563 u58 58) u178 178),Z3557⟩⟩,⟨⟨⟨Z141,Z3939,Z141,Z141⟩,Z1003,Z1749,(R u62 Z2771 62)⟩,⟨⟨(R Z469 u106 106),Z4013,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1186,(R u70 Z1947 70),Z2906⟩,⟨⟨(R Z627 u69 69),Z4086,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1408,Z2233,Z3323⟩,⟨Z875,Z1569,(R (R Z2619 u59 59) u179 179),Z3644⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3956,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1065 6),Z1784,Z2813⟩,⟨⟨Z506,Z4031,Z506,Z506⟩,(R u57 Z1231 57),(R u71 Z2003 71),(R (R u122 (R Z2998 u106 106) 122) u126 126)⟩,⟨⟨(R u7 Z703 7),Z4106,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1456,(R Z2272 u106 106),Z3385⟩,⟨Z911,Z1601,Z2652,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3907 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,Z951,Z1634,Z2680⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3981,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1116 7),Z1837,Z2846⟩,⟨⟨Z555,(R (R Z4054 u26 26) u45 45),Z555,Z555⟩,(R (R Z1348 u59 59) u155 155),(R u57 (R u42 Z2067 42) 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨Z777,(R Z4139 u45 45),Z777,Z777⟩,(R Z1530 u126 126),(R u57 Z2490 57),Z3495⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3925,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z984,Z1696,Z2730⟩,⟨⟨(R Z391 u137 137),(R Z3999 u48 48),(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1155 71),Z1886,Z2886⟩,⟨⟨Z580,(R Z4072 u53 53),Z580,Z580⟩,Z1385,(R (R Z2195 u59 59) u171 171),Z3309⟩,⟨⟨(R u65 Z821 65),(R Z4158 u53 53),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1550,(R u122 Z2578 122),Z3586⟩⟩,⟨⟨⟨Z164,Z3944,Z164,Z164⟩,Z1034,Z1758,Z2783⟩,⟨⟨Z478,Z4017,Z478,Z478⟩,Z1194,(R u7 Z1965 7),Z2910⟩,⟨⟨(R u70 Z667 70),Z4092,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,Z2243,Z3351⟩,⟨Z886,Z1573,Z2639,Z3663⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3963 u48 48),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1073 6),Z1795,Z2824⟩,⟨⟨Z513,Z4035,Z513,Z513⟩,(R Z1237 u26 26),(R (R Z2033 u38 38) u48 48),(R u122 Z3091 122)⟩,⟨⟨(R u71 Z717 71),Z4110,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1477 u89 89) u125 125),(R (R (R Z2324 u105 105) u110 110) u111 111),Z3412⟩,⟨Z921,(R (R Z1612 u64 64) u160 160),Z2656,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3911,(R u65 Z26 65),(R u65 Z26 65)⟩,Z958,Z1638,Z2685⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3985,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1126 7),Z1847,Z2856⟩,⟨⟨Z560,(R (R Z4058 u26 26) u53 53),Z560,Z560⟩,Z1365,(R u57 Z2080 57),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z786,(R Z4143 u48 48),Z786,Z786⟩,Z1535,(R u57 Z2503 57),Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3929 u53 53),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z990,Z1720,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4003,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1168,Z1895,Z2892⟩,⟨⟨Z610,Z4077,Z610,Z610⟩,Z1395,(R (R Z2220 u105 105) u123 123),(R Z3313 u126 126)⟩,⟨⟨Z845,Z4164,Z845,Z845⟩,Z1560,(R u122 Z2587 122),Z3610⟩⟩,⟨⟨⟨Z190,(R Z3948 u26 26),Z190,Z190⟩,Z1041,Z1769,Z2792⟩,⟨⟨Z490,Z4022,Z490,Z490⟩,Z1202,(R u7 Z1976 7),(R u57 Z2925 57)⟩,⟨⟨(R Z682 u110 110),Z4096,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1426,Z2257,Z3372⟩,⟨Z897,Z1579,(R (R Z2644 u113 113) u123 123),Z3691⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3967,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1086 70),Z1800,Z2833⟩,⟨⟨Z522,(R Z4040 u48 48),Z522,Z522⟩,(R u122 Z1313 122),Z2040,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u71 Z729 71),Z4125,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u62 Z1485 62),Z2399,Z3425⟩,⟨Z928,Z1616,Z2660,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3915,(R u65 Z33 65),(R u65 Z33 65)⟩,Z970,(R u1 Z1650 1),Z2692⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3989,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1139 71),Z1851,Z2862⟩,⟨⟨Z568,Z4063,Z568,Z568⟩,(R Z1373 u123 123),(R (R (R u42 Z2141 42) u58 58) u170 170),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u1 Z798 1),(R Z4148 u53 53),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1540,Z2551,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3933,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z999,(R Z1744 u106 106),Z2753⟩,⟨⟨Z448,Z4007,Z448,Z448⟩,Z1176,(R u70 Z1935 70),Z2898⟩,⟨⟨Z618,(R Z4082 u48 48),Z618,Z618⟩,Z1404,(R u42 Z2225 42),Z3319⟩,⟨(R Z866 u26 26),Z1564,Z2613,Z3633⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3952,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1051 u69 69),Z1777,(R Z2805 u126 126)⟩,⟨⟨Z500,Z4026,Z500,Z500⟩,Z1212,(R u71 Z1991 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u7 Z694 7),Z4101,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1451 u157 157),Z2267,Z3378⟩,⟨Z902,Z1586,Z2648,Z3753⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3971,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1095 70),(R Z1821 u164 164),Z2837⟩,⟨⟨Z532,Z4044,Z532,Z532⟩,Z1333,Z2048,(R u62 Z3167 62)⟩,⟨⟨(R (R Z761 u14 14) u48 48),Z4129,(R (R Z761 u14 14) u48 48),(R (R Z761 u14 14) u48 48)⟩,Z1508,Z2478,Z3446⟩,⟨Z935,Z1621,Z2664,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3904,(R u1 Z16 1),(R u1 Z16 1)⟩,Z947,Z1628,Z2677⟩,⟨⟨(R u71 Z311 71),Z3978,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1105,Z1831,Z2843⟩,⟨⟨(R Z552 u140 140),(R Z4050 u26 26),(R Z552 u140 140),(R Z552 u140 140)⟩,(R (R Z1345 u59 59) u155 155),Z2060,Z3231⟩,⟨⟨Z771,(R (R Z4135 u45 45) u53 53),Z771,Z771⟩,Z1518,(R (R Z2485 u110 110) u111 111),Z3488⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3922 u45 45),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z978,(R (R Z1687 u105 105) u113 113),Z2698⟩,⟨⟨(R u1 Z379 1),Z3996,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1150 71),Z1881,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z577,(R Z4069 u48 48),Z577,Z577⟩,Z1382,(R (R Z2191 u59 59) u171 171),Z3299⟩,⟨⟨(R u1 Z808 1),Z4154,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1546,(R (R Z2565 u58 58) u178 178),Z3559⟩⟩,⟨⟨⟨Z161,Z3940,Z161,Z161⟩,Z1004,Z1751,(R (R Z2776 u38 38) u53 53)⟩,⟨⟨(R Z472 u106 106),Z4014,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1187,(R u70 Z1950 70),Z2907⟩,⟨⟨(R Z628 u69 69),Z4087,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1409,(R u42 Z2237 42),Z3324⟩,⟨Z876,Z1570,Z2626,Z3645⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3959,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1067 6),Z1786,Z2814⟩,⟨⟨Z507,(R Z4032 u26 26),Z507,Z507⟩,(R u57 Z1232 57),(R Z2005 u111 111),Z3052⟩,⟨⟨(R u7 Z704 7),Z4107,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1462,(R Z2273 u106 106),Z3386⟩,⟨Z913,(R (R Z1609 u64 64) u160 160),Z2653,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3908 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,Z952,Z1635,Z2681⟩,⟨⟨Z315,Z3982,Z315,Z315⟩,(R u7 Z1118 7),Z1839,Z2847⟩,⟨⟨Z556,(R (R Z4055 u26 26) u48 48),Z556,Z556⟩,Z1353,(R u57 (R u42 Z2072 42) 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨Z778,(R Z4140 u48 48),Z778,Z778⟩,(R Z1531 u126 126),(R u57 Z2496 57),Z3498⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3926,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z986,(R u42 Z1701 42),Z2736⟩,⟨⟨(R u65 Z396 65),(R Z4000 u48 48),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1156 71),Z1889,Z2887⟩,⟨⟨Z592,Z4073,Z592,Z592⟩,Z1392,Z2205,Z3310⟩,⟨⟨(R u65 Z824 65),(R Z4159 u53 53),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1552,(R u122 Z2581 122),Z3598⟩⟩,⟨⟨⟨Z187,Z3945,Z187,Z187⟩,Z1035,Z1760,Z2785⟩,⟨⟨Z480,Z4018,Z480,Z480⟩,Z1196,(R u7 Z1967 7),Z2911⟩,⟨⟨(R u70 Z670 70),(R Z4093 u45 45),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,Z2254,Z3352⟩,⟨Z889,Z1575,(R (R Z2641 u113 113) u123 123),Z3670⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3964 u48 48),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1074 6),Z1797,(R Z2829 u53 53)⟩,⟨⟨Z516,Z4036,Z516,Z516⟩,(R u122 Z1308 122),(R (R Z2035 u38 38) u48 48),(R u122 Z3092 122)⟩,⟨⟨(R u71 Z720 71),Z4112,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R (R Z2325 u105 105) u110 110) u111 111) u125 125),Z3415⟩,⟨Z924,(R (R Z1613 u64 64) u160 160),Z2657,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3912,(R u65 Z27 65),(R u65 Z27 65)⟩,Z959,Z1639,Z2686⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3986,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1127 7),Z1848,Z2857⟩,⟨⟨Z563,(R Z4059 u26 26),Z563,Z563⟩,(R (R Z1370 u89 89) u123 123),(R u46 (R u42 Z2122 42) 46),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨Z787,(R Z4144 u48 48),Z787,Z787⟩,Z1537,Z2541,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3930 u53 53),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z992,Z1722,(R Z2750 u125 125)⟩,⟨⟨Z421,Z4004,Z421,Z421⟩,Z1170,(R Z1900 u69 69),Z2895⟩,⟨⟨Z612,Z4078,Z612,Z612⟩,(R Z1396 u26 26),(R (R Z2221 u111 111) u123 123),(R Z3316 u126 126)⟩,⟨⟨Z849,Z4166,Z849,Z849⟩,Z1561,Z2594,Z3611⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3949,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1043,Z1773,(R Z2800 u126 126)⟩,⟨⟨Z493,(R Z4023 u45 45),Z493,Z493⟩,Z1204,(R u7 Z1977 7),(R u57 Z2926 57)⟩,⟨⟨Z686,(R Z4097 u53 53),Z686,Z686⟩,Z1427,Z2258,Z3373⟩,⟨Z898,Z1581,(R Z2645 u123 123),Z3696⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3968,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1089 70),Z1806,Z2834⟩,⟨⟨Z526,Z4041,Z526,Z526⟩,(R u122 Z1315 122),Z2042,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R Z735 u111 111),Z4126,(R Z735 u111 111),(R Z735 u111 111)⟩,(R u62 Z1490 62),Z2401,Z3427⟩,⟨Z929,Z1617,Z2661,Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3916,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z973 u148 148),(R Z1661 u161 161),Z2693⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3990,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1142 71),Z1852,Z2863⟩,⟨⟨Z569,Z4064,Z569,Z569⟩,(R (R Z1374 u89 89) u123 123),Z2170,Z3295⟩,⟨⟨(R u1 Z800 1),Z4149,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1541,Z2554,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3934,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1000,(R Z1745 u106 106),(R u62 Z2764 62)⟩,⟨⟨Z450,Z4008,Z450,Z450⟩,Z1178,(R u70 Z1938 70),Z2900⟩,⟨⟨Z619,Z4083,Z619,Z619⟩,Z1405,(R u42 Z2226 42),Z3320⟩,⟨(R Z870 u26 26),Z1565,(R (R Z2615 u59 59) u179 179),Z3635⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3953,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1053 u69 69),Z1778,Z2806⟩,⟨⟨Z501,(R Z4027 u53 53),Z501,Z501⟩,Z1213,(R u71 Z1994 71),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u7 Z695 7),Z4103,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1452 u157 157),Z2268,Z3380⟩,⟨Z903,Z1587,Z2649,Z3756⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3972,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1099 70),(R Z1823 u164 164),Z2838⟩,⟨⟨Z538,Z4045,Z538,Z538⟩,Z1334,Z2049,(R u62 (R u46 Z3168 46) 62)⟩,⟨⟨(R (R Z763 u14 14) u48 48),Z4131,(R (R Z763 u14 14) u48 48),(R (R Z763 u14 14) u48 48)⟩,Z1509,Z2479,Z3469⟩,⟨Z937,Z1622,Z2665,Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3905,(R u1 Z17 1),(R u1 Z17 1)⟩,Z949,Z1632,Z2678⟩,⟨⟨(R u71 Z312 71),Z3979,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1110,Z1832,Z2844⟩,⟨⟨(R Z553 u140 140),(R Z4051 u26 26),(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R Z1346 u59 59) u155 155),Z2061,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨Z772,(R Z4136 u45 45),Z772,Z772⟩,Z1519,(R Z2486 u111 111),Z3489⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3923 u48 48),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z981,Z1693,Z2699⟩,⟨⟨(R u1 Z382 1),(R Z3997 u45 45),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1152 71),Z1883,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z578,Z4070,Z578,Z578⟩,Z1383,(R (R Z2193 u59 59) u171 171),Z3300⟩,⟨⟨(R u1 Z809 1),Z4155,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1547,(R (R Z2566 u58 58) u178 178),Z3560⟩⟩,⟨⟨⟨Z162,Z3941,Z162,Z162⟩,(R (R Z1027 u5 5) u53 53),Z1752,Z2780⟩,⟨⟨Z474,Z4015,Z474,Z474⟩,Z1190,(R Z1952 u110 110),Z2908⟩,⟨⟨(R u70 Z661 70),Z4089,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1412,(R u42 Z2238 42),Z3327⟩,⟨Z878,Z1571,Z2627,Z3651⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3960,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1069 6),Z1789,Z2815⟩,⟨⟨Z510,Z4033,Z510,Z510⟩,(R u57 Z1234 57),Z2011,(R u122 Z3089 122)⟩,⟨⟨(R u7 Z706 7),(R Z4108 u53 53),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,(R Z2275 u106 106),Z3388⟩,⟨Z916,(R (R Z1610 u64 64) u160 160),Z2654,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3909,(R u65 Z23 65),(R u65 Z23 65)⟩,Z954,Z1636,Z2682⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3983 u26 26),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1120 7),Z1842,Z2849⟩,⟨⟨Z557,(R Z4056 u26 26),Z557,Z557⟩,Z1354,(R u57 (R u42 Z2074 42) 57),Z3246⟩,⟨⟨Z781,(R Z4141 u48 48),Z781,Z781⟩,(R Z1533 u126 126),(R u57 Z2497 57),Z3500⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3927,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z987,(R u42 Z1707 42),Z2742⟩,⟨⟨(R u65 Z399 65),Z4001,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1158,Z1890,Z2888⟩,⟨⟨(R (R (R Z602 u5 5) u14 14) u45 45),Z4074,(R (R (R Z602 u5 5) u14 14) u45 45),(R (R (R Z602 u5 5) u14 14) u45 45)⟩,Z1393,(R (R (R Z2217 u105 105) u111 111) u123 123),(R Z3311 u126 126)⟩,⟨⟨(R u65 Z830 65),(R Z4161 u53 53),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1553,(R u122 Z2582 122),Z3602⟩⟩,⟨⟨⟨Z188,Z3946,Z188,Z188⟩,Z1037,Z1763,Z2786⟩,⟨⟨Z481,Z4019,Z481,Z481⟩,Z1198,(R u7 Z1968 7),(R u57 Z2923 57)⟩,⟨⟨(R u70 Z673 70),(R Z4094 u48 48),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1418,Z2255,Z3353⟩,⟨Z894,Z1576,(R (R Z2642 u113 113) u123 123),Z3689⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3965,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1076 6),Z1798,(R Z2830 u53 53)⟩,⟨⟨Z519,Z4038,Z519,Z519⟩,(R u122 Z1310 122),(R (R Z2037 u38 38) u48 48),(R u122 Z3094 122)⟩,⟨⟨(R u71 Z723 71),(R Z4123 u45 45),(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3417⟩,⟨Z925,Z1614,Z2658,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3913,(R u65 Z31 65),(R u65 Z31 65)⟩,Z962,(R u1 Z1644 1),Z2689⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3987,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1129 7),Z1849,Z2858⟩,⟨⟨Z564,(R Z4060 u26 26),Z564,Z564⟩,(R (R Z1371 u89 89) u123 123),(R u46 (R u42 Z2124 42) 46),(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z792,(R Z4146 u48 48),Z792,Z792⟩,Z1538,Z2547,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3931,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z996,Z1731,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u42 Z425 42),(R Z4005 u53 53),(R u42 Z425 42),(R u42 Z425 42)⟩,Z1172,(R Z1901 u69 69),Z2896⟩,⟨⟨Z613,Z4080,Z613,Z613⟩,Z1402,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3317⟩,⟨Z852,Z1562,Z2607,Z3613⟩⟩,⟨⟨⟨(R (R (R u6 (R Z264 u5 5) 6) u14 14) u38 38),Z3950,(R (R (R u6 (R Z264 u5 5) 6) u14 14) u38 38),(R (R (R u6 (R Z264 u5 5) 6) u14 14) u38 38)⟩,Z1045,Z1774,(R Z2801 u126 126)⟩,⟨⟨Z495,(R Z4024 u48 48),Z495,Z495⟩,Z1207,(R u7 Z1978 7),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z688 7),Z4098,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1428,Z2259,Z3375⟩,⟨Z899,Z1584,(R (R Z2646 u113 113) u123 123),Z3750⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3969 u53 53),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1091 70),Z1817,Z2835⟩,⟨⟨Z527,Z4042,Z527,Z527⟩,(R Z1316 u89 89),Z2043,(R u57 Z3118 57)⟩,⟨⟨Z739,(R Z4127 u53 53),Z739,Z739⟩,(R u62 Z1496 62),(R (R Z2404 u45 45) u48 48),Z3441⟩,⟨Z931,Z1618,Z2662,Z3897⟩⟩⟩,⟨⟨⟨⟨Z35,Z3919,Z35,Z35⟩,(R Z975 u148 148),(R u65 Z1670 65),Z2694⟩,⟨⟨Z368,Z3991,Z368,Z368⟩,(R u71 Z1144 71),(R (R (R (R Z1876 u5 5) u38 38) u45 45) u53 53),Z2872⟩,⟨⟨Z574,Z4065,Z574,Z574⟩,Z1375,Z2183,Z3296⟩,⟨⟨(R u1 Z802 1),Z4150,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1543,Z2560,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3937,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1001,Z1746,Z2766⟩,⟨⟨Z453,Z4009,Z453,Z453⟩,Z1181,(R u70 Z1941 70),Z2901⟩,⟨⟨Z622,Z4084,Z622,Z622⟩,Z1406,(R u42 Z2227 42),Z3321⟩,⟨Z872,Z1566,(R (R Z2616 u59 59) u179 179),Z3641⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3954,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1057,Z1780,Z2811⟩,⟨⟨Z503,Z4028,Z503,Z503⟩,Z1214,(R u71 Z1997 71),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u7 Z697 7),(R Z4104 u45 45),(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1453 u157 157),Z2269,Z3382⟩,⟨Z905,Z1589,Z2650,Z3757⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3973,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1100 70),(R Z1824 u164 164),Z2839⟩,⟨⟨Z541,Z4047,Z541,Z541⟩,Z1336,Z2051,(R u62 (R u46 Z3178 46) 62)⟩,⟨⟨Z766,(R (R Z4132 u45 45) u48 48),Z766,Z766⟩,Z1510,(R (R Z2482 u110 110) u111 111),Z3470⟩,⟨Z939,Z1623,Z2667,Z3901⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
