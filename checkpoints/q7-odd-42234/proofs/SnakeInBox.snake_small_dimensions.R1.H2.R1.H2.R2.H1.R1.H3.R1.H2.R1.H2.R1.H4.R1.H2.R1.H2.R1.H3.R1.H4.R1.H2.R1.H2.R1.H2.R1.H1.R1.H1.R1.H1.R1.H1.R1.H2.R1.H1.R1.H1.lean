import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2474338 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 140204310388959) (lf 548899) (lf 548899)) (node (lf 8781505959783715651750) (lf 1884262) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5167996997) (lf 1603340847750348836)) (node (node (lf 120409073901723) (lf 3195173) (lf 120409073901723) (lf 120409073901723)) (lf 135252682358950) (lf 132506252353737) (lf 13355938164705535279146)) (node (node (lf 55528357437477) (lf 3473749) (lf 55528357437477) (lf 55528357437477)) (lf 174826577149998) (lf 12765570287955624935450) (lf 69826438324327)) (node (node (lf 1400875) (lf 3449251) (lf 1400875) (lf 1400875)) (lf 6912860231) (lf 6510338127) (lf 2023635))) (node (node (node (lf 1679533) (lf 141304224751841) (lf 1679533) (lf 1679533)) (node (lf 3959857203) (lf 119860995244116) (lf 3959857203) (lf 3959857203)) (lf 15906513101) (lf 1612349146650951718)) (node (node (lf 6241624093) (lf 3178801) (lf 6241624093) (lf 6241624093)) (lf 33539064487963) (lf 14698569923) (lf 62129722712109)) (node (node (lf 1026915284316102818) (lf 3162463) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 5570617411) (lf 990912328639266970) (lf 140203907735759)) (node (node (lf 837765199746654370) (lf 3441023) (lf 837765199746654370) (lf 837765199746654370)) (lf 1477224663142154248) (lf 1008928926708908190) (lf 25233924152))) (node (node (node (lf 5704491029) (lf 3326211) (lf 5704491029) (lf 5704491029)) (node (lf 33538661834773) (lf 139652607492186) (lf 33538661834773) (lf 33538661834773)) (lf 100949364644900102929465414) (lf 128108608659625)) (node (node (lf 14966579355) (lf 3211583) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 121510330785941) (lf 132507057873125)) (node (node (lf 11745419427) (lf 3408231) (lf 11745419427) (lf 11745419427)) (lf 55531042021443) (lf 68725987057693) (lf 62129856946257)) (node (node (lf 11879686315) (lf 138549740404776) (lf 11879686315) (lf 11879686315)) (lf 8560262142083443769540) (lf 123710025179297) (lf 2072701))) (node (node (node (lf 466977) (lf 3162383) (lf 466977) (lf 466977)) (node (lf 846777897163571364) (lf 136354877866086) (lf 846777897163571364) (lf 846777897163571364)) (lf 53331750395977) (lf 136904835670185)) (node (node (lf 6644097059) (lf 3408201) (lf 6644097059) (lf 6644097059)) (lf 11658617006051033448476) (lf 188022797254726) (lf 9298240007368016167116)) (node (node (lf 128104447402149) (lf 3342703) (lf 128104447402149) (lf 128104447402149)) (lf 125907840344261) (lf 123709890928845) (lf 132507057856721)) (node (node (lf 3154468903) (lf 109963645616186) (lf 3154468903) (lf 3154468903)) (lf 113813212455107) (lf 7181475939) (lf 139104060407996)))) (node (node (node (node (lf 1597603) (lf 1153061708850118878) (lf 1597603) (lf 1597603)) (node (lf 1369121227842879528) (lf 2064508) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 6241787981) (lf 130307497435301)) (node (node (lf 981886983818403986) (lf 3227943) (lf 981886983818403986) (lf 981886983818403986)) (lf 8120639541) (lf 1080987069898670280) (lf 131407546245291)) (node (node (lf 10773348923201055662114) (lf 3408215) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 17114325179) (lf 122610379350219) (lf 69826438324271)) (node (node (lf 10994520702001000833058) (lf 3187075) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007486189767) (lf 8523604059) (lf 17114800375))) (node (node (node (lf 1433759) (lf 1157564759124410608) (lf 1433759) (lf 1433759)) (node (lf 1482931) (lf 128657088397396) (lf 1482931) (lf 1482931)) (lf 8707854109071898132676) (lf 131407277777063)) (node (node (lf 14832345243) (lf 3375413) (lf 14832345243) (lf 14832345243)) (lf 11584834534455804051498) (lf 51132995625029) (lf 68726792478797)) (node (node (lf 1368103) (lf 3440993) (lf 1368103) (lf 1368103)) (lf 13356277955) (lf 53332555817037) (lf 131407411994799)) (node (node (lf 1053944579064422562) (lf 98967321215016) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128106595147973) (lf 1843297) (lf 136905775456473))) (node (node (node (lf 99516339626131) (lf 3482023) (lf 99516339626131) (lf 99516339626131)) (node (lf 11363464596172608782356) (lf 131956428636256) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040730831) (lf 136904835915977)) (node (node (lf 6509830173) (lf 3547567) (lf 6509830173) (lf 6509830173)) (lf 855787295844221082) (lf 119311307415701) (lf 139104127639781)) (node (node (lf 1035923583082487970) (lf 3359083) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 55531042086981) (lf 105181121531399715726983196) (lf 1657386792662171696)) (node (node (lf 11879686309) (lf 109963242962996) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443769480) (lf 141302345474265) (lf 208915598639164))) (node (node (node (lf 1269787) (lf 3293455) (lf 1269787) (lf 1269787)) (node (lf 846777897163456660) (lf 136355146301546) (lf 846777897163456660) (lf 846777897163456660)) (lf 12396644407632502292552) (lf 9150634525732254580904)) (node (node (lf 11476967587) (lf 3162443) (lf 11476967587) (lf 11476967587)) (lf 139100906021045) (lf 136904298930377) (lf 9298226494919463764140)) (node (node (lf 101716705222821) (lf 3457393) (lf 101716705222821) (lf 101716705222821)) (lf 1026932878649893058) (lf 139103322218653) (lf 141303419314353)) (node (node (lf 7449468967) (lf 125356808634426) (lf 7449468967) (lf 7449468967)) (lf 129206375243971) (lf 6913024067) (lf 210015244632158)))) (node (node (node (node (lf 145140367032329) (lf 1148553160883421374) (lf 145140367032329) (lf 145140367032329)) (node (lf 132503030849709) (lf 123158724870216) (lf 132503030849709) (lf 132503030849709)) (lf 7315628109) (lf 129757741613220)) (node (node (lf 1946378261) (lf 3408169) (lf 1946378261) (lf 1946378261)) (lf 16711622825) (lf 6107603027) (lf 130857723322538)) (node (node (lf 99517413499043) (lf 3359067) (lf 99517413499043) (lf 99517413499043)) (lf 17114325151) (lf 121510733373595) (lf 110621361578709332567638062)) (node (node (lf 129204361732267) (lf 3416479) (lf 129204361732267) (lf 129204361732267)) (lf 126457663258823) (lf 123710025195727) (lf 2089207))) (node (node (node (lf 10403094675) (lf 1157563659344281824) (lf 10403094675) (lf 10403094675)) (node (lf 1532083) (lf 139652204838996) (lf 1532083) (lf 1532083)) (lf 6376005711) (lf 1108016365787996358)) (node (node (lf 12684861589) (lf 3506485) (lf 12684861589) (lf 12684861589)) (lf 11584834533905444192282) (lf 1531274456545771588) (lf 62129722662957)) (node (node (lf 1324083581899038754) (lf 3195235) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 14161600707) (lf 68725718605909) (lf 140203773452463)) (node (node (lf 4094009387) (lf 116559507521576) (lf 4094009387) (lf 4094009387)) (lf 128107668906183) (lf 1585320401457348640) (lf 141303956185273))) (node (node (node (lf 98966516703378) (lf 3211529) (lf 98966516703378) (lf 98966516703378)) (node (lf 103916265447603) (lf 126459138850916) (lf 103916265447603) (lf 103916265447603)) (lf 14966972615) (lf 132506789388489)) (node (node (lf 15033704606) (lf 3195205) (lf 15033704606) (lf 15033704606)) (lf 1548349) (lf 990910679573217428) (lf 139104127639725)) (node (node (lf 22542605918217) (lf 3178861) (lf 22542605918217) (lf 22542605918217)) (lf 11953940565911115702338) (lf 123709890977997) (lf 132507192107241)) (node (node (lf 15906218149) (lf 125356405981236) (lf 15906218149) (lf 15906218149)) (lf 58829040083011) (lf 141302345375905) (lf 141304224653533))) (node (node (node (lf 87421711769747) (lf 3490073) (lf 87421711769747) (lf 87421711769747)) (node (lf 16577405095) (lf 138554572243056) (lf 16577405095) (lf 16577405095)) (lf 123709085573325) (lf 61030211084363)) (node (node (lf 12013887651) (lf 3457357) (lf 12013887651) (lf 12013887651)) (lf 139100905971869) (lf 136354476007624) (lf 69826572574827)) (node (node (lf 101716705222793) (lf 3424627) (lf 101716705222793) (lf 101716705222793)) (lf 1630279) (lf 8265136760400524181660) (lf 8892402629997261095088)) (node (node (lf 12819243183) (lf 136351925076026) (lf 12819243183) (lf 12819243183)) (lf 129207314800843) (lf 106993846205060452603936802) (lf 1720444884026638398)))) (node (node (node (node (lf 630813) (lf 141304358969585) (lf 630813) (lf 630813)) (node (lf 131953275027628) (lf 131954818023496) (lf 131953275027628) (lf 131953275027628)) (lf 14832738507) (lf 61029808136231)) (node (node (lf 4093911069) (lf 3195179) (lf 4093911069) (lf 4093911069)) (lf 34638710399027) (lf 6107586627) (lf 1941613)) (node (node (lf 125905692598437) (lf 3178845) (lf 125905692598437) (lf 125905692598437)) (lf 5033730115) (lf 120410684874907) (lf 132507192090799)) (node (node (lf 102816082649251) (lf 3539325) (lf 102816082649251) (lf 102816082649251)) (lf 44535120437257) (lf 140202833862815) (lf 25233924152))) (node (node (node (lf 14161240211) (lf 3219847) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 128657491050586) (lf 12550824083) (lf 12550824083)) (lf 7449731147) (lf 1108016365720617126)) (node (node (lf 10805829787) (lf 3440955) (lf 10805829787) (lf 10805829787)) (lf 103916399648939) (lf 1531274456545656852) (lf 68726792429613)) (node (node (lf 127004935774371) (lf 3424613) (lf 127004935774371) (lf 127004935774371)) (lf 42336097181763) (lf 53332555767885) (lf 9372026984762365821102)) (node (node (lf 7315267629) (lf 126455112319016) (lf 7315267629) (lf 7315267629)) (lf 128107668906181) (lf 123710025212113) (lf 1153058410315186360))) (node (node (node (lf 270357) (lf 3244301) (lf 270357) (lf 270357)) (node (lf 103916265447589) (lf 138553766936676) (lf 103916265447589) (lf 103916265447589)) (lf 1712209) (lf 128108474212521)) (node (node (lf 2885984291) (lf 3162439) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 6376022087) (lf 139104396091597)) (node (node (lf 10920724715757726105608) (lf 3342701) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 117111747289283) (lf 139103053766869) (lf 141303419363561)) (node (node (lf 3288719403) (lf 136351522422836) (lf 3288719403) (lf 3288719403)) (lf 58829979607107) (lf 9445746397716005126304) (lf 140754468831452))) (node (node (node (lf 120407060603027) (lf 3277083) (lf 120407060603027) (lf 120407060603027)) (node (lf 1107989974287270054) (lf 139654889193596) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 132506252353743) (lf 59930564976683)) (node (node (lf 55528088969251) (lf 3342673) (lf 55528088969251) (lf 55528088969251)) (lf 1135011022429847708) (lf 51133398278219) (lf 62129856897103)) (node (node (lf 8560081976655523119240) (lf 3252619) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5302198343) (lf 1826911) (lf 811091)) (node (node (lf 16040452267) (lf 1736788) (lf 16040452267) (lf 16040452267)) (lf 1053962173263995074) (lf 55531981545509) (lf 141304358953151))))) (node (node (node (node (node (lf 17314627618) (lf 140204310388927) (lf 17314627618) (lf 17314627618)) (node (lf 1450033) (lf 1917034) (lf 1450033) (lf 1450033)) (lf 6241755211) (lf 130307766132933)) (node (node (lf 120409073868947) (lf 3227941) (lf 120409073868947) (lf 120409073868947)) (lf 1515577) (lf 1008921229322191048) (lf 13355929156955920744490)) (node (node (lf 55528894308389) (lf 3490133) (lf 55528894308389) (lf 55528894308389)) (lf 174830805049390) (lf 12765561280206010400794) (lf 61030076833871)) (node (node (lf 58827831877675) (lf 3473785) (lf 58827831877675) (lf 58827831877675)) (lf 12027736546106405347394) (lf 8523620447) (lf 2023603))) (node (node (node (lf 13691617436) (lf 141304224686305) (lf 13691617436) (lf 13691617436)) (node (lf 3557187619) (lf 123159530176596) (lf 3557187619) (lf 3557187619)) (lf 14832738501) (lf 13208364209366475784230)) (node (node (lf 10805813403) (lf 3211569) (lf 10805813403) (lf 10805813403)) (lf 34638576115755) (lf 14698569875) (lf 68726792478821)) (node (node (lf 1026919682362613922) (lf 3318163) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 6644359235) (lf 999919527894007962) (lf 140203907735727)) (node (node (lf 1053937981860438178) (lf 3473791) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1477224663142137864) (lf 1144037465621479582) (lf 141303956300009))) (node (node (node (lf 5704687637) (lf 3350935) (lf 5704687637) (lf 5704687637)) (node (lf 29140480991253) (lf 125359358771296) (lf 29140480991253) (lf 29140480991253)) (lf 14027448523) (lf 136905372803303)) (node (node (lf 14966841503) (lf 3277119) (lf 14966841503) (lf 14966841503)) (lf 105015911211163) (lf 117112149942421) (lf 139104396091627)) (node (node (lf 127005338427555) (lf 3424615) (lf 127005338427555) (lf 127005338427555)) (lf 46734412161093) (lf 68725718556749) (lf 62129856946225)) (node (node (lf 11611234469) (lf 139649252048936) (lf 11611234469) (lf 11611234469)) (lf 7969930299079227113608) (lf 141302345490641) (lf 68726792364093))) (node (node (node (lf 466953) (lf 3211535) (lf 466953) (lf 466953)) (node (lf 846777897163571348) (lf 138553901154406) (lf 846777897163571348) (lf 846777897163571348)) (lf 62127843418185) (lf 9150666052579048063176)) (node (node (lf 3422904355) (lf 3424585) (lf 3422904355) (lf 3422904355)) (lf 11658900734477227884572) (lf 123709622493385) (lf 9298240007368016167084)) (node (node (lf 101716705222823) (lf 3375473) (lf 101716705222823) (lf 101716705222823)) (lf 125908377215173) (lf 139103322218709) (lf 141303419347153)) (node (node (lf 4228243499) (lf 116560715481146) (lf 4228243499) (lf 4228243499)) (lf 120410416455883) (lf 6778806339) (lf 1153060608667254972)))) (node (node (node (node (lf 13020446866) (lf 1153061708850118846) (lf 13020446866) (lf 13020446866)) (node (lf 1369155862660497452) (lf 2080894) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 7315529805) (lf 129757943210180)) (node (node (lf 981886983952621714) (lf 3309863) (lf 981886983952621714) (lf 981886983952621714)) (lf 8120639529) (lf 1080987069898653896) (lf 130307900137643)) (node (node (lf 95119098552483) (lf 3424599) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866543) (lf 122610379350171) (lf 69826438291535)) (node (node (lf 10994736874783114616866) (lf 3219847) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127007486173379) (lf 69825364451407) (lf 16712130791))) (node (node (node (lf 1695903) (lf 1157564759124410592) (lf 1695903) (lf 1695903)) (node (lf 12550840499) (lf 131955623329876) (lf 12550840499) (lf 12550840499)) (lf 1695823) (lf 135805324288167)) (node (node (lf 10805813397) (lf 3391797) (lf 10805813397) (lf 10805813397)) (lf 11584834534455804051482) (lf 51132995624981) (lf 68726792478765)) (node (node (lf 56627600613411) (lf 3473761) (lf 56627600613411) (lf 56627600613411)) (lf 13624713411) (lf 68725987057755) (lf 140203773485263)) (node (node (lf 1417261) (lf 102265856147496) (lf 1417261) (lf 1417261)) (lf 119311039013063) (lf 53332690051153) (lf 136905775456441))) (node (node (node (lf 117108525670547) (lf 3514795) (lf 117108525670547) (lf 117108525670547)) (node (lf 11363446580124630417428) (lf 136354475212896) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 13893198023) (lf 136904835915945)) (node (node (lf 158336117121052) (lf 3391811) (lf 158336117121052) (lf 158336117121052)) (lf 855787295844155546) (lf 121510330671253) (lf 130307900350669)) (node (node (lf 1384489) (lf 3391851) (lf 1384489) (lf 1384489)) (lf 11953868503918762827842) (lf 105181121531399715726917660) (lf 13577312605488510795824)) (node (node (lf 12685025453) (lf 116560312827956) (lf 12685025453) (lf 12685025453)) (lf 8560262142083443753096) (lf 141302345474257) (lf 1711436585126035516))) (node (node (node (lf 50031738724379) (lf 3326223) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416606375) (lf 138554169589866) (lf 12416606375) (lf 12416606375)) (lf 12396716465226540220488) (lf 9150666052579047833768)) (node (node (lf 12013838499) (lf 3195211) (lf 12013838499) (lf 12013838499)) (lf 139100906021037) (lf 123159866671304) (lf 9298240007367613317292)) (node (node (lf 128104984289445) (lf 3482023) (lf 128104984289445) (lf 128104984289445)) (lf 1026937276696404162) (lf 139103053717709) (lf 132506789224625)) (node (node (lf 7449600047) (lf 126456320278586) (lf 7449600047) (lf 7449600047)) (lf 129207314784459) (lf 6913024035) (lf 210015244632126)))) (node (node (node (node (lf 1376393) (lf 141304359002361) (lf 1376393) (lf 1376393)) (node (lf 132503030849705) (lf 125357748158536) (lf 132503030849705) (lf 132503030849705)) (lf 100344827939109294114947140) (lf 1062977070777794724)) (node (node (lf 4093878299) (lf 3424553) (lf 4093878299) (lf 4093878299)) (lf 136901614280873) (lf 5704933443) (lf 1071986469458493610)) (node (node (lf 125905692565667) (lf 3391835) (lf 125905692565667) (lf 125905692565667)) (lf 1144019321196232862) (lf 122610245066955) (lf 132507192090855)) (node (node (lf 102815948431523) (lf 3441021) (lf 102815948431523) (lf 102815948431523)) (lf 126457663250626) (lf 140202833862875) (lf 2023655))) (node (node (node (lf 12013707411) (lf 3162371) (lf 12013707411) (lf 12013707411)) (node (lf 1466531) (lf 123159932829786) (lf 1466531) (lf 1466531)) (lf 7449747535) (lf 1108016365787996326)) (node (node (lf 14832345237) (lf 3522869) (lf 14832345237) (lf 14832345237)) (lf 105016045559987) (lf 1531274456545771540) (lf 68727060930637)) (node (node (lf 1324114368627269666) (lf 3309923) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 14161633475) (lf 51133398294557) (lf 9372026984762366017742)) (node (node (lf 7315234859) (lf 119858042454056) (lf 7315234859) (lf 7315234859)) (lf 119310502125705) (lf 1585320401457250336) (lf 141303956054201))) (node (node (node (lf 116558702747794) (lf 3326217) (lf 116558702747794) (lf 116558702747794)) (node (lf 101716973740181) (lf 128658162139236) (lf 101716973740181) (lf 101716973740181)) (lf 16040714439) (lf 132506789388457)) (node (node (lf 15033704604) (lf 3227973) (lf 15033704604) (lf 15033704604)) (lf 33539064504365) (lf 972894631594852500) (lf 139104396091621)) (node (node (lf 31339370061863) (lf 3195245) (lf 31339370061863) (lf 31339370061863)) (lf 112713432342723) (lf 139103322218715) (lf 141303419363565)) (node (node (lf 15906349229) (lf 126455917625396) (lf 15906349229) (lf 15906349229)) (lf 58829979623499) (lf 9445746397716005191888) (lf 141304224653501))) (node (node (node (lf 102815008792731) (lf 3162395) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819259559) (lf 139654083887216) (lf 12819259559) (lf 12819259559)) (lf 132505178595533) (lf 61030211084331)) (node (node (lf 801734203301724323) (lf 3457359) (lf 801734203301724323) (lf 801734203301724323)) (lf 851282596235411612) (lf 1794139) (lf 62129856929871)) (node (node (lf 128105521225897) (lf 3473779) (lf 128105521225897) (lf 128105521225897)) (lf 43435608825923) (lf 9298167940976811344028) (lf 9445818464107209818288)) (node (node (lf 16040468655) (lf 138550948364346) (lf 16040468655) (lf 16040468655)) (lf 129207314768067) (lf 1876069) (lf 1720444884026638398)))) (node (node (node (node (lf 147339658756124) (lf 141304358969569) (lf 147339658756124) (lf 147339658756124)) (node (lf 131953275027624) (lf 136352864600136) (lf 131953275027624) (lf 131953275027624)) (lf 15906480331) (lf 1612349146651181126)) (node (node (lf 6241394717) (lf 3244331) (lf 6241394717) (lf 6241394717)) (lf 34638710399019) (lf 14698586323) (lf 62129722712165)) (node (node (lf 125906229469349) (lf 3195229) (lf 125906229469349) (lf 125906229469349)) (lf 5570601027) (lf 999920078253867210) (lf 140203907735783)) (node (node (lf 129204361715875) (lf 3359103) (lf 129204361715875) (lf 129204361715875)) (lf 1477224663142154308) (lf 140202699612367) (lf 25233924152))) (node (node (node (lf 945853788618653843) (lf 3227907) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1482805) (lf 131956025983066) (lf 1482805) (lf 1482805)) (lf 6375989319) (lf 132506789404901)) (node (node (lf 12819112095) (lf 3522875) (lf 12819112095) (lf 12819112095)) (lf 103916399648923) (lf 119311307530437) (lf 110016824881924623630630956)) (node (node (lf 11745435815) (lf 3457381) (lf 11745435815) (lf 11745435815)) (lf 46734143692867) (lf 68725987057749) (lf 9372026984762097385646)) (node (node (lf 4094009381) (lf 128654135607336) (lf 4094009381) (lf 4094009381)) (lf 119310502109321) (lf 141302345490653) (lf 1153058410315055288))) (node (node (node (lf 172041) (lf 3260685) (lf 172041) (lf 172041)) (node (lf 103916265447573) (lf 139653278580836) (lf 103916265447573) (lf 103916265447573)) (lf 53331750412361) (lf 136905372803273)) (node (node (lf 6644080675) (lf 3227975) (lf 6644080675) (lf 6644080675)) (lf 68723570860061) (lf 778323) (lf 139104396091565)) (node (node (lf 10920724719606218145800) (lf 3162479) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 125907840311491) (lf 121510733455517) (lf 132507192074449)) (node (node (lf 3288719399) (lf 138550545711156) (lf 3288719399) (lf 3288719399)) (lf 12175256455500821782594) (lf 9445746397715736690848) (lf 140754468831420))) (node (node (node (lf 120409073885339) (lf 3211553) (lf 120409073885339) (lf 120409073885339)) (lf 135252682408114) (lf 123709085556937) (lf 61030076801099)) (node (node (lf 29140078338083) (lf 3375445) (lf 29140078338083) (lf 29140078338083)) (lf 1135011022027194524) (lf 51133398278171) (lf 62129856897071)) (node (node (lf 8560118005452542083208) (lf 3375481) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630151028807) (lf 6510338139) (lf 811059)) (node (node (lf 12819226791) (lf 1785946) (lf 12819226791) (lf 12819226791)) (lf 1053962173398212802) (lf 1603340847750594628) (lf 141304358887647))))) (node (node (node (node (node (lf 1335443) (lf 140204310257855) (lf 1335443) (lf 1335443)) (node (lf 62125695688745) (lf 1966192) (lf 62125695688745) (lf 62125695688745)) (lf 7315497035) (lf 130307766132901)) (node (node (lf 837756402579759250) (lf 3309861) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825639465) (lf 1080978823360118984) (lf 13355938164155175485482)) (node (node (lf 55528894341157) (lf 3539285) (lf 55528894341157) (lf 55528894341157)) (lf 12819325103) (lf 12765570287405265141786) (lf 61030076833839)) (node (node (lf 58827831894059) (lf 3506553) (lf 58827831894059) (lf 58827831894059)) (lf 113812943986883) (lf 69825498701903) (lf 1728691))) (node (node (node (lf 647215) (lf 141303956250849) (lf 647215) (lf 647215)) (node (lf 3959840803) (lf 125358553464916) (lf 3959840803) (lf 3959840803)) (lf 15906480325) (lf 135805726957799)) (node (node (lf 10537361557) (lf 3309873) (lf 10537361557) (lf 10537361557)) (lf 34638576115739) (lf 981901281160872082) (lf 59930565189709)) (node (node (lf 1026919682631049378) (lf 3375457) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 6644392003) (lf 1810525) (lf 140203773485287)) (node (node (lf 1053944579064430763) (lf 3506559) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 114912455614661) (lf 1144037465621381278) (lf 141303956299993))) (node (node (node (lf 46732801187861) (lf 3416479) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661720085) (lf 126458870415456) (lf 33538661720085) (lf 33538661720085)) (lf 14027448519) (lf 132506789404873)) (node (node (lf 999903581619609754) (lf 3309887) (lf 999903581619609754) (lf 999903581619609754)) (lf 102816351084699) (lf 121510599237829) (lf 132507057873101)) (node (node (lf 15503515811) (lf 3457383) (lf 15503515811) (lf 15503515811)) (lf 55530505183301) (lf 68725718556701) (lf 62129722499121)) (node (node (lf 12684992683) (lf 102266661453876) (lf 12684992683) (lf 12684992683)) (lf 8560226109437932765320) (lf 141302345490593) (lf 208915598770268))) (node (node (node (lf 2214764553) (lf 3244303) (lf 2214764553) (lf 2214764553)) (node (lf 828761849185206420) (lf 139653412798566) (lf 828761849185206420) (lf 828761849185206420)) (lf 62128917192781) (lf 9150666052579048063144)) (node (node (lf 6644129827) (lf 3457353) (lf 6644129827) (lf 6644129827)) (lf 103916399665325) (lf 136904298930389) (lf 8855504637150434525356)) (node (node (lf 128104984289447) (lf 3408241) (lf 128104984289447) (lf 128104984289447)) (lf 125908377247941) (lf 123709890928797) (lf 141303419347121)) (node (node (lf 7449468971) (lf 119859250413626) (lf 7449468971) (lf 7449468971)) (lf 129206509478091) (lf 6778806307) (lf 2089087)))) (node (node (node (node (lf 1122313) (lf 1153061708849987774) (lf 1122313) (lf 1122313)) (node (lf 1369155862660481064) (lf 116561655005256) (lf 1369155862660481064) (lf 1369155862660481064)) (lf 6241755205) (lf 129757943210148)) (node (node (lf 1286173) (lf 3326247) (lf 1286173) (lf 1286173)) (lf 12416622761) (lf 1728595) (lf 131407411765419)) (node (node (lf 99517145063587) (lf 3473751) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866527) (lf 121510733439179) (lf 69826438291503)) (node (node (lf 96218878664867) (lf 3375485) (lf 96218878664867) (lf 96218878664867)) (lf 113263121064130) (lf 8523604047) (lf 2040055))) (node (node (node (lf 1695919) (lf 1157564759124345056) (lf 1695919) (lf 1695919)) (node (lf 12148170915) (lf 136353669906516) (lf 12148170915) (lf 12148170915)) (lf 5436465227) (lf 128108608413863)) (node (node (lf 12684894365) (lf 3424565) (lf 12684894365) (lf 12684894365)) (lf 11584834534455803985946) (lf 46734814781461) (lf 68727060930661)) (node (node (lf 56628003282983) (lf 3490145) (lf 56628003282983) (lf 56628003282983)) (lf 14161584323) (lf 53332555816989) (lf 140203773485231)) (node (node (lf 3288703019) (lf 1376296) (lf 3288703019) (lf 3288703019)) (lf 128107132035271) (lf 53332555735073) (lf 136905775325369))) (node (node (node (lf 117110136283283) (lf 3547567) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363464594523139899412) (lf 138553498501216) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966972619) (lf 128108608430249)) (node (node (lf 123705863954589) (lf 3490115) (lf 123705863954589) (lf 123705863954589)) (lf 846779546229620890) (lf 990910679573217476) (lf 130307900350637)) (node (node (lf 26940786663461) (lf 3441003) (lf 26940786663461) (lf 26940786663461)) (lf 11953940561512800755778) (lf 105181121517887267174711324) (lf 1657386792661942320)) (node (node (lf 15906250925) (lf 119858847760436) (lf 15906250925) (lf 15906250925)) (lf 1663051) (lf 141302345441489) (lf 1711436585126035516))) (node (node (node (lf 155035032059931) (lf 3227925) (lf 155035032059931) (lf 155035032059931)) (node (lf 12819308711) (lf 139653681234026) (lf 12819308711) (lf 12819308711)) (lf 12396716473473078771788) (lf 9150666052578913616040)) (node (node (lf 11476983971) (lf 3244363) (lf 11476983971) (lf 11476983971)) (lf 139100906021021) (lf 136354476007636) (lf 1957999)) (node (node (lf 101716168319113) (lf 3359091) (lf 101716168319113) (lf 101716168319113)) (lf 1026937276964839618) (lf 139103053717661) (lf 9445818464107210014928)) (node (node (lf 11879702699) (lf 128655343566906) (lf 11879702699) (lf 11879702699)) (lf 120410416439491) (lf 7181459523) (lf 210015244501054)))) (node (node (node (node (lf 1638537) (lf 141304359002353) (lf 1638537) (lf 1638537)) (node (lf 132503030833321) (lf 126457259802696) (lf 132503030833321) (lf 132503030833321)) (lf 14027432139) (lf 1892455)) (node (node (lf 6241361947) (lf 3457321) (lf 6241361947) (lf 6241361947)) (lf 136351858458792) (lf 745555) (lf 129758144315562)) (node (node (lf 125906229436579) (lf 3440987) (lf 125906229436579) (lf 125906229436579)) (lf 1597507) (lf 122610245066907) (lf 140203907735787)) (node (node (lf 129204227498147) (lf 3473789) (lf 129204227498147) (lf 129204227498147)) (lf 1646665) (lf 123710025195679) (lf 2039929))) (node (node (node (lf 14161191059) (lf 3187075) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 125358956118106) (lf 1466515) (lf 1466515)) (lf 5302214727) (lf 1071984270166769830)) (node (node (lf 14832607389) (lf 3359035) (lf 14832607389) (lf 14832607389)) (lf 105016045559979) (lf 1531270608053633044) (lf 68727060930605)) (node (node (lf 96218610196643) (lf 3375461) (lf 96218610196643) (lf 96218610196643)) (lf 945866985711370435) (lf 68725718605901) (lf 9372026984762366017710)) (node (node (lf 3288703013) (lf 123156577386536) (lf 3288703013) (lf 3288703013)) (lf 119311039013061) (lf 1585320401323032608) (lf 136904835801273))) (node (node (node (lf 116560313360530) (lf 3178765) (lf 116560313360530) (lf 116560313360530)) (node (lf 103915996995733) (lf 131956697071716) (lf 103915996995733) (lf 103915996995733)) (lf 16040845519) (lf 136904835899593)) (node (node (lf 1335331) (lf 3293509) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 990909030104334484) (lf 132507057823949)) (node (node (lf 89462576903014139050622984) (lf 3244397) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 117111478853827) (lf 123709890977949) (lf 132507192107217)) (node (node (lf 8707709976289488486564) (lf 128654940913716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 50033081278531) (lf 8302034753247350751392) (lf 141304224522429))) (node (node (node (lf 120407194837147) (lf 3195163) (lf 120407194837147) (lf 120407194837147)) (node (lf 16577454247) (lf 138555109113976) (lf 16577454247) (lf 16577454247)) (lf 123709085573321) (lf 59930565173323)) (node (node (lf 1351717) (lf 3178833) (lf 1351717) (lf 1351717)) (lf 1135011022429913260) (lf 52233044189259) (lf 62129856929839)) (node (node (lf 6789194545579406164104) (lf 3506547) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4899528771) (lf 9298167940976811278492) (lf 9445818464106941382832)) (node (node (lf 11745452199) (lf 139650460008506) (lf 11745452199) (lf 11745452199)) (lf 981897982156300482) (lf 59930162520133) (lf 141304358953199)))) (node (node (node (node (lf 1417373) (lf 141304358904033) (lf 1417373) (lf 1417373)) (node (lf 131953275011240) (lf 138551887888456) (lf 131953275011240) (lf 131953275011240)) (lf 14027432133) (lf 1612349146651181094)) (node (node (lf 4093878293) (lf 3309867) (lf 4093878293) (lf 4093878293)) (lf 34638710399003) (lf 14295916739) (lf 68727060930667)) (node (node (lf 125906229502117) (lf 3277149) (lf 125906229502117) (lf 125906229502117)) (lf 6644342851) (lf 999920078253867162) (lf 132507192058063)) (node (node (lf 129205167055019) (lf 3383707) (lf 129205167055019) (lf 129205167055019)) (lf 12101424440460528091144) (lf 140202699612319) (lf 25233924152))) (node (node (node (lf 1220629) (lf 3260675) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 136354072559706) (lf 31339638579237) (lf 31339638579237)) (lf 7449731143) (lf 136904835916005)) (node (node (lf 14966595743) (lf 3277117) (lf 14966595743) (lf 14966595743)) (lf 103916399583387) (lf 119311307530389) (lf 110016382146554406048989228)) (node (node (lf 127005338443943) (lf 3506533) (lf 127005338443943) (lf 127005338443943)) (lf 55530236715075) (lf 53332555767837) (lf 9372022478413690945710)) (node (node (lf 7315234853) (lf 131952670539816) (lf 7315234853) (lf 7315234853)) (lf 128106595131529) (lf 123710025179345) (lf 1121531562716496056))) (node (node (node (lf 466965) (lf 3293453) (lf 466965) (lf 466965)) (node (lf 101716973625493) (lf 128658296356966) (lf 101716973625493) (lf 101716973625493)) (lf 62127843434569) (lf 136905372803241)) (node (node (lf 2886000675) (lf 3342663) (lf 2886000675) (lf 2886000675)) (lf 68723570810925) (lf 680007) (lf 139104127590605)) (node (node (lf 10920724719606218129416) (lf 3285391) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 125908377182403) (lf 139103053766861) (lf 132507192074417)) (node (node (lf 4228259887) (lf 139650057355316) (lf 4228259887) (lf 4228259887)) (lf 12175328513094859710530) (lf 9445746396616225063072) (lf 140754468700348))) (node (node (node (lf 102815008776339) (lf 3277089) (lf 102815008776339) (lf 102815008776339)) (lf 135252279705766) (lf 132505178579145) (lf 13355938164705535475786)) (node (node (lf 55528894275619) (lf 3391829) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 12765570287955625001034) (lf 69826572574799)) (node (node (lf 8560118009301034123400) (lf 3408249) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6912811079) (lf 53332690034767) (lf 679987)) (node (node (lf 16040452263) (lf 1835104) (lf 16040452263) (lf 16040452263)) (lf 1679437) (lf 1603340847750594596) (lf 141304358887615))))) (node (node (node (node (node (lf 1597587) (lf 140203773386943) (lf 1597587) (lf 1597587)) (node (lf 62125695672361) (lf 2031736) (lf 62125695672361) (lf 62125695672361)) (lf 5436448837) (lf 128108474179749)) (node (node (lf 981871590655615122) (lf 3211559) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119913) (lf 1080987069898670284) (lf 131407546245323)) (node (node (lf 10773132750418941878306) (lf 3359063) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 12819325087) (lf 122610379350227) (lf 69826438324303)) (node (node (lf 58827831861283) (lf 3539321) (lf 58827831861283) (lf 58827831861283)) (lf 127007083520195) (lf 6376087631) (lf 16510501042))) (node (node (node (lf 18120032302) (lf 9482770506747171700960) (lf 18120032302) (lf 18120032302)) (node (lf 1378133375302656034) (lf 126458065109076) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 15906611405) (lf 131407277777095)) (node (node (lf 12684861595) (lf 3277107) (lf 12684861595) (lf 12684861595)) (lf 32439015923739) (lf 1744981) (lf 59930565189677)) (node (node (lf 1026919682631073957) (lf 3408225) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 97322144410151951708749891) (lf 53332555817045) (lf 131407411994831)) (node (node (lf 1053944578930204834) (lf 3539327) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 119310502125765) (lf 1144036915530023070) (lf 141303956299961))) (node (node (node (lf 1243039680132513813) (lf 3449251) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 11363464596172608782372) (lf 128657893703776) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14966989007) (lf 132506789404841)) (node (node (lf 1318945) (lf 3350935) (lf 1318945) (lf 1318945)) (lf 855787295844221098) (lf 121510599237781) (lf 132507057873069)) (node (node (lf 15503581351) (lf 3506535) (lf 15503581351) (lf 15503581351)) (lf 55531042054213) (lf 105180088500219139439820828) (lf 1657386792662171728)) (node (node (lf 15906218155) (lf 1474612) (lf 15906218155) (lf 15906218155)) (lf 8560262138234951729288) (lf 123709890961617) (lf 208915598770236))) (node (node (node (lf 1261038684136964104) (lf 3260687) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 846776247694688404) (lf 131957099724906) (lf 846776247694688404) (lf 846776247694688404)) (lf 62128917192777) (lf 8855486620552901755048)) (node (node (lf 11208532131) (lf 3490121) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 136903762026697) (lf 9298240007368015970476)) (node (node (lf 128105521160359) (lf 3441009) (lf 128105521160359) (lf 128105521160359)) (lf 954875284611965122) (lf 139103322218701) (lf 141303419314385)) (node (node (lf 4228243495) (lf 123157785346106) (lf 4228243495) (lf 4228243495)) (lf 120410282221763) (lf 7181492323) (lf 69826438225983)))) (node (node (node (node (lf 4899282953) (lf 1153061708313116862) (lf 4899282953) (lf 4899282953)) (node (lf 97318524526761) (lf 119860189937736) (lf 97318524526761) (lf 97318524526761)) (lf 7315497029) (lf 127558718357668)) (node (node (lf 2214830107) (lf 3375401) (lf 2214830107) (lf 2214830107)) (lf 16711622837) (lf 696403) (lf 130857723322570)) (node (node (lf 125905424130211) (lf 3490135) (lf 125905424130211) (lf 125905424130211)) (lf 17114325167) (lf 121510733439131) (lf 110620845065368920025317422)) (node (node (lf 102816082665643) (lf 3391869) (lf 102816082665643) (lf 102816082665643)) (lf 126457260597442) (lf 12913288357932669026382) (lf 17114783975))) (node (node (node (lf 13825851550) (lf 1157564758855909600) (lf 13825851550) (lf 13825851550)) (node (lf 12148170899) (lf 138552693194836) (lf 12148170899) (lf 12148170899)) (lf 5436465223) (lf 131407143297191)) (node (node (lf 14832378013) (lf 3473717) (lf 14832378013) (lf 14832378013)) (lf 11584825526706189451290) (lf 51132995510293) (lf 62129722662989)) (node (node (lf 56628003266595) (lf 3514795) (lf 56628003266595) (lf 56628003266595)) (lf 13624729795) (lf 51133398294605) (lf 140203773452495)) (node (node (lf 3020251173) (lf 109962437656616) (lf 3020251173) (lf 3020251173)) (lf 114912455614601) (lf 1585320401457348688) (lf 141303956185305))) (node (node (node (lf 117110136348821) (lf 3383707) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363464596172608667668) (lf 139653010145376) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040714443) (lf 136905372803301)) (node (node (lf 10805821596) (lf 3178821) (lf 10805821596) (lf 10805821596)) (lf 855786745484361882) (lf 8117540287063797563540) (lf 139104127639757)) (node (node (lf 31338833174565) (lf 3457387) (lf 31338833174565) (lf 31338833174565)) (lf 11953940565910847266882) (lf 123709890978005) (lf 1657386792527724592)) (node (node (lf 12684992677) (lf 123157382692916) (lf 12684992677) (lf 12684992677)) (lf 50032947060803) (lf 141302345441441) (lf 1711436585126035516))) (node (node (node (lf 155037179543579) (lf 3408153) (lf 155037179543579) (lf 155037179543579)) (node (lf 16577454265) (lf 136355548954736) (lf 16577454265) (lf 16577454265)) (lf 114912858317001) (lf 1925227)) (node (node (lf 12013854883) (lf 3342667) (lf 12013854883) (lf 12013854883)) (lf 139100905971885) (lf 136354006204616) (lf 62129856929895)) (node (node (lf 128105521160357) (lf 3391859) (lf 128105521160357) (lf 128105521160357)) (lf 1026937276964864197) (lf 9298167940976811344076) (lf 9445818464107210014896)) (node (node (lf 11879702695) (lf 131953878499386) (lf 11879702695) (lf 11879702695)) (lf 129206509461699) (lf 7181459491) (lf 1720444884026638398)))) (node (node (node (node (lf 368669) (lf 141304359002337) (lf 368669) (lf 368669)) (node (lf 97318457409704) (lf 128656283091016) (lf 97318457409704) (lf 97318457409704)) (lf 13758980293) (lf 61029808365639)) (node (node (lf 2214830101) (lf 3162411) (lf 2214830101) (lf 2214830101)) (lf 1531963) (lf 680003) (lf 130857655943338)) (node (node (lf 99517413531813) (lf 3490139) (lf 99517413531813) (lf 99517413531813)) (lf 4765294659) (lf 122610245001371) (lf 132507192090831)) (node (node (lf 129205167038635) (lf 3506557) (lf 129205167038635) (lf 129205167038635)) (lf 44535120453701) (lf 140202833862863) (lf 3080313))) (node (node (node (lf 12013756563) (lf 3195139) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 126458467762266) (lf 12550824099) (lf 12550824099)) (lf 6375989323) (lf 1108013067185733798)) (node (node (lf 8117414157133615939732) (lf 3391803) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559963) (lf 12544200348022960848916) (lf 68726792429645)) (node (node (lf 11342766243) (lf 3391845) (lf 11342766243) (lf 11342766243)) (lf 1613893) (lf 68725718605853) (lf 8855513644349823500462)) (node (node (lf 4094042157) (lf 125355600674856) (lf 4094042157) (lf 4094042157)) (lf 128107132035269) (lf 123710025212121) (lf 1153058410315186392))) (node (node (node (lf 116560313417877) (lf 3195149) (lf 116560313417877) (lf 116560313417877)) (node (lf 99517816152213) (lf 136354743648356) (lf 99517816152213) (lf 99517816152213)) (lf 8781650092566125297862) (lf 136904835899561)) (node (node (lf 2617548835) (lf 3342661) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 990910679573102740) (lf 132507057823917)) (node (node (lf 10920724719606218145828) (lf 3309933) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 125907571876035) (lf 121510733455565) (lf 132507192107185)) (node (node (lf 1433647) (lf 131953475846196) (lf 1433647) (lf 1433647)) (lf 58829979639883) (lf 9445746397716005191840) (lf 139104127525053))) (node (node (node (lf 102814874558611) (lf 3244315) (lf 102814874558611) (lf 102814874558611)) (node (lf 104465954128038) (lf 139654620758136) (lf 104465954128038) (lf 104465954128038)) (lf 132505178595529) (lf 59930565173291)) (node (node (lf 29139809902627) (lf 3211601) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022429913244) (lf 52233044189211) (lf 69826572574823)) (node (node (lf 8560118009301034123428) (lf 3539315) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56629748359235) (lf 9298167940976408625308) (lf 9445818463007429755056)) (node (node (lf 12819226795) (lf 1638472) (lf 12819226795) (lf 12819226795)) (lf 1053955576194228418) (lf 59930162520101) (lf 141304358953183)))) (node (node (node (node (lf 1679517) (lf 141304224751857) (lf 1679517) (lf 1679517)) (node (lf 1466419) (lf 139651399532616) (lf 1466419) (lf 1466419)) (lf 14832771277) (lf 1612345298024710182)) (node (node (lf 6241361941) (lf 3326251) (lf 6241361941) (lf 6241361941)) (lf 33539064487979) (lf 14295916691) (lf 62129722712141)) (node (node (lf 810742502202319010) (lf 3342685) (lf 810742502202319010) (lf 810742502202319010)) (lf 5033746499) (lf 999920078253801626) (lf 132507192058031)) (node (node (lf 129205167022243) (lf 3408255) (lf 129205167022243) (lf 129205167022243)) (lf 1477220814650114056) (lf 1144037465621479630) (lf 25233924152))) (node (node (node (lf 3557007381) (lf 3293443) (lf 3557007381) (lf 3557007381)) (node (lf 33538661834789) (lf 138553095848026) (lf 33538661834789) (lf 33538661834789)) (lf 7449862223) (lf 128108608659657)) (node (node (lf 12819095707) (lf 3162431) (lf 12819095707) (lf 12819095707)) (lf 105015911276715) (lf 121510330785989) (lf 110016824881924623630434348)) (node (node (lf 15503532199) (lf 3359079) (lf 15503532199) (lf 15503532199)) (lf 46734412128323) (lf 68725987057741) (lf 1974385)) (node (node (lf 7315365933) (lf 136350717116456) (lf 7315365933) (lf 7315365933)) (lf 128107668971721) (lf 141302345490649) (lf 1153058409375531192))) (node (node (node (lf 270345) (lf 3326221) (lf 270345) (lf 270345)) (node (lf 103915996881045) (lf 131956831289446) (lf 103915996881045) (lf 103915996881045)) (lf 62128917192783) (lf 132506789159081)) (node (node (lf 3422871587) (lf 3375433) (lf 3422871587) (lf 3422871587)) (lf 68723570810909) (lf 778311) (lf 139104127590573)) (node (node (lf 101716168335525) (lf 3309935) (lf 101716168335525) (lf 101716168335525)) (lf 117111747322053) (lf 139103053766813) (lf 141303419347177)) (node (node (lf 7449485359) (lf 1523770) (lf 7449485359) (lf 7449485359)) (lf 12175328519692063703115) (lf 6913040483) (lf 1153060608667254972))) (node (node (node (lf 120407194820755) (lf 3178789) (lf 120407194820755) (lf 120407194820755)) (lf 135252682408102) (lf 132506252353741) (lf 13355938164705535475754)) (node (node (lf 29140078370853) (lf 3424597) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705583) (lf 12765570287955625000986) (lf 69826572574767)) (node (node (lf 8560118009301034107016) (lf 3424633) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6912794691) (lf 69825498701915) (lf 203416228479026)) (node (node (lf 16040583343) (lf 1867876) (lf 16040583343) (lf 16040583343)) (lf 5436448843) (lf 1603336999258325028) (lf 141304358756543))))))
set_option maxRecDepth 524288 in
private def p2474338 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x327e17e8280993b124429384b09937215400d4c9985062b1264bca8712fd325642388ff1927123c648c0430965323e1a385fa991b0a243cd4aab906a03f45554c8b80862dec2fd4c89866e0f12643c37d09c1321635187c49907261442584b2952f2a5c4bd4c818d3a31fe3e28c7d931e211463dc97d0f2d31e61a385fb127612c263bc0270e1e21a4491895e98eb060c0c384ff09fa01ac639c3d907a62a92474c98911d10bde195841706d90bd617b801d05e931c624d851c98df1f743ed856d179931b609f817c98d7108420e860a98d31c7c633c1430c65319657c83f498c7109c01185690dd13186211836698bf108c1b64c5d8e3e1dd262dc28518b3003c0334c578afe28f2560c55f1581315622784430ee9314e39084770ee930b61c48630915730b44554c518c8a18ca627caef0f2d3136109877498971ddc0f9876c98932684623cbc50f2d23964b588e4988b1a643054c43825218e2620c56306c6135a61fcb6f12f930f60e7802296832d0430d4c3b926a1bdc427899b0fe530e6094827c986f213c48384e0986b1f14619cb5f131930c638a8b04985f213c4cd8be4985b26444484c2b8b062f94614cb3709c1242e4c0890a984f2b5c2704c25933a241a611cb2b12693086013830110ce25744614c1f8236194c3064c1d88e210a260dc5e718330df430d4c178d86154c3ef4c158236194c360860c97a710c45e9492193122482435c027108621aa609c2d7055530465fe87e8981f24fc4ce88de981b020c2914c0b85fa2252604c8fd1322249a603c77d0969301638587e898070a3c3de4c0181060b3a5ffc6d50045224e4c0889297fb2d7c49a4bfb96f62c9a5fcc12902b12fde1b1860a97eb1b4c3ed4bcd8db22f325f9ca8511592d065a0894697e32a1447f4bef8dee2fb62ef861a97d7177c30f4be98bbe1bdc30e4be7827e18ca56fc23115bd2f962c187ec97c71cbc4044be18fd22d7c492486f97a221ba5efc1fb005d2f76423892895932b244cd4bdb8c861eda5ecc28f0f752f5e0948b3097ab16142d98bd388661fa25e8c99111552f3e4c88936979b1b6c0114871925e21c2311c7010c452f2e2b08bc986be13325e3c799178b211c4bf4873931221ca5e1c66116d52f063f6843f0fd52efe11582c8977b009c037886310eb262c43a4bbb8d5a2c925dcc583176f1e6c5dacb610fd92ece270843d0fd12ec637e87e8975f213c4cd87ec975b0ba41644bab85222ea6118827a974f097c3084ba58bce2e8e4c18ae90c392e861b28022973f123c25a48958f1a08a4147827a9093212444a4b9d8efe22a44ce896c97370d642664b998dbe008a5cbc71b10152e563e48b9392fa2e464c8898e971f21144c787c8971b0a3413d4b8b8afe1fb25a2cb4502b122ce24d88b297132ccc1234b87908a2e164be879a97070fcc29148b38a9e1472426c84d11652e061148b7f851a09f25bec4b51097212c4814b7b896a24ee49d896b12012de625a8b7784962dd64818b73925e22c25b8c8e116df264447e4b6d96be237a5b5c2930f792da656d88ae96cf1bdc5b2c7a116c71fac5b0c97b16bf26744cd4b5d8c362d6e595897a96b32bbc3ce4b5792fe26044b34b558a561f225a9c37b0c352d462ef85fe969b2d344cd488992f222225a7c2a9116b213c45a4b45912a21245a24b4d909e2d2e4bd879c969319441b183ca968f18f43db4b4593061e725a1c98516830e7c473c84b11cd2cfe36487da967b139c3db4b3b8702138421f861a967313843f98b37921626044d04b3590ca236e4bc88da8b0f12542c3838109c12cce3ce8aed95da22aa598c2290f1a0a3c13e4b2f904a1eda596c22105ae091a595c99d127d2ca62118022964f0d1c2ff4b258bbe17f2591c0b50aea1064213869495f3106457c4b2183b2062258fc8e91312233a58ec60f0c1a109436b80229637183c306842506cd2c662298b06962f1cc4229802e962b067c34b4b138bc21a6c33f4b118272192c31b4b0f8e261a5a586c78b0f0d2c2e2f086a30cf92c264c68949933a2522583c1ff005d2c163c4881910112c0e2f086849603106c0e3802295ff04a40794afd83320b3a57dc6ef14892be620d87d895ef1e1415d851c95eb063c1654af38d36290a578c721102a2022577c93715db26444be4aeb8086273a574c96b12892a2e545800295cf01cc1644ae581ea1842571c0b505912b86041851c95bf0c241644add86e2115a56dc84912752b661a384b095af2b244834aa381fa2a8a56ac7910f0d2b4e3ed87f50f0d2b46184880e959f0c244084acd84620b22565c78f0f0d20de41b80029593213c47d4ac78c22182c32b811e958b010c1244ac382520a02551c003020a2a8a560c55d00452afe1768a92957b1a4434b81d31577106c0114ab98f12204c4064ab781ea03ca55ac8631567006c558c83910ad2abe377861c955b20d4555c83300052aa61f98694954f0114552c0031547006c419898910a92a8600188f5131220ca54cca9910c12a7e11882c6953b1e24409880a9537241c427897b0f2d2a664c488f4952f213c1be893f0c352a5618482c695271b44367802295230fc42cd851a951f1e0c53f4385870a2a361f683349517009c41b898b10c52a264318026950f1f14542c84713252a0e4b6899d12f52a06195868e94ff04fc31b4a7d8236183a53dc0a50045) (ReplayFast.packedGroup 6 0xb2273ec0c1059139ee36286c7004539e60cb82c69cef027c3e44e7587ca1a3a739c1c7034539c61d083a3062e0d42737c5411cdb0b7c3e44e6b8f8e1f1416f82dd0a7e006a734c03f05be0922733c09f0491217600d892310b939962c48e63892a1382730c7790bf5397e3c282c89cbb1a643084e5b8d3a1f1a72cc52b144135162338d45194125a64b4896b1255395e47283a09c4f389c3a34e559a16394e6198d5c9ca3177c51248d592462352727c2091563006c55888a291a725e446948d193162342726c69b1451392e07481249c9303bc07682c69c8f350c3a44e458a561f12721cc330f8d263e4c8898f0f8d39060e182c69c7f1c944084e3d88f6175271dc7010fd138e62358a999532009a71bc19f058d38d609481749c672d6c3cb4e318a4a3572717c6570f7138b616887c692c71d1c49fc963127d38ae24a8a209c531d24713c7c71c4b2e444b24e2386c2182a710c9a10fd1387e16782c7014e2af25ffc6c90d211b8e36b8bfe8dc31b8401086e29c3b00e43c34e1b841221860138861114123664c488d89c3317f430085e30695385e09f82789c2b007c00e86e49c27126c2ac87dd18e2384628d81d31c1f029c706caf90045382e2bd89cc84ff0e2431b427784fe1e0c13b4be78f262f9a704c993125215043e480990b6133d63c98cf49c0f0c1c58c4e0583f2068a701c56d0ad6008a700c5670ad2008a6ffc42f09c137f600f802105e537ee06183129bf3119c377869d0e8d37de13282610162014a6fac421090531e62ef8c789be7197467f496f92de1dfa6f8c10f0c1937be391830b101537b64f189e113ca2b662488ad89bd7193c3094de9862220326f0c1031bc234ca6f3c51d0a3e0ccc1fb4de58bbe178452e4de3814e1482430c98910c137865b482469bbf0cac1fb4c238c36308c2fd4ddd81622f325eec77f17ba13826edc8311011256e4c4895a9bb308841234dd7896224ec2ff4c95992a26826eac4b3133701642d848ff8fd226844cd8981133a23fc4928dd38b62374602c8cec9b8f204c6e34dcf8f1220643db4a878d321f1249cc5fb150e24e26e6c00f0741372e11482629b93010c4cb884b19d9371e3c488089b8b14343c34dc38f1a370611882809b7f05141404db98d5a36e26decbf1096136ee4c088fe9b730d1c6dbc4b1150e23fa6dac7471b1225926d9c7251011137e26f83a0908f211c3e24db1930224e26d7c371185136b648584e0928b25144d14dab8d5a2fbc6a387c49b53264c471c98111c5369e377861a9b4b08d40424da38bbe1ab46474da18dda1a426c4c9911b11367e37b8d309b3b205438d8d649b372ba44864d9996c21fa25edc78b17b5365e69487e89b2b1ab463f4d9385a22e526c8c6ed0fd5363e17e82789b1b18f43194d8b8f2618c26c4c98f0f89361e24a8c869a3f347c3d04d8593461d346c1c96b12d136061be8d7f88ce0e6a6bec3371af71e5c61f84b09af319445fb4b738afe34c2481c90316e609226bbc37d17d935d634d8cf09ae71bdc1be8d7198521fa26b7c00500121292432c865004d35b63c888089ad71e444064d6986fa2d765ae87969acf18ec3054d658f1e20226b1c37d1ac31384486894592d6251430d4d5f8da633ba496c92f1259357634e87c49ab708c43c34b09961219fa3e7cb930f9d35661ae86278c16189c19a4d578d5a17ea6aac2d10f91354e16b87c89aa30c244054d4f984a24926a6cb950f39352e37b87e89a931e643568c969a8f2cac4c64d458e8e350e4cd8963933a258a6a0cc330f9134fe61987e89a7b2f1c4c94d3b9722249a69cc6ef0bce186a69ac03d1a6934de02682669a6b0cdc2694d3382062c92698cc490fd134be34c85fa966b2cd4013497f9a5625fc3cb4d2d8086092a695c4670b5d34a64d089439302250a693c0431a4b320c3ce490786fa213e23384e1120e213c49285ae9a470dc461b4bdd921226444b74ad7891e0df41a384e115ae12c24bfcbdd12fd34860818b5097b31e345ec4d1f984a25ea5c3cced11fb2e1c47e4d1d84521e1a68dc6ed0ee1346616882469a2f14943ec4d158a761f12689c48f096134462338d0f8af616ba686c29118d9342e37887e89a131bb43f44d0786e20f12682c27b1a070bf43f64d01852209f267fc2930f7120d641a8861004d33f62f08cfb989e17f242ac01b07b623a442a4a838efe2a0c3ce4cf9828a2cc267bc1450c7133d60a28636926f154c3ee48458f3625f442289370bf933ce37287e099e317842fe4cef902a1f6a676c48f096533ae40a87d899d3323c1a38b7a99cf1c0430d48479326211c49c85fc99cb123c29d84b317e21f32671c6f1194133863c687b899bf05343a44a85950a24e266ec28f1991336e233874699b3119c3a74cd78e02187266ac28b0f41334e114826699a30d142fd4ccf867a0dd41cf4ccd892e2ab2665c5790a3533261148260998f00f465c4cc590461f62661c6290501330635187c6997f124c5524cbd8bc21a941a485fa9977190c40f87b8997308a41324cb7903e1f6265ac8130fb12ad62f088398d3617ea41bc839068220da44fcab5004d210e44f83db108623ba659cc0f073532c6342867f080a0f6a54bca970f3932be01f8248973f010c5cf4cad86fa187a655c131110e32a641c8836994f04a430e4ca586120a02651c0f50d322c92650c5830fd1)) (q (ReplayFast.packedGroup 6 0x33b427f84fd072a0d04022887711e226943f687e9087207ac789cf1300d921de2708f49122201b4111883b10ed3d364f189e713ca12442938909124e267c27085af0b621fb43f4842f03d621ac42d88dd11f221e47a784ff122a36ec6f684b11e9a0e541a486f708d53d3e047806c9e9b278c4f2849113ce149c6f684b1072a0d041c14f3d9e7a271a7a5cbcf086a3d24488822510763cbc476885907ba1a9c4914f498bbe17947974f3d9e7a27e27a3c4351e5e0f741a284050c013cf679e89fe9e8b10d47a1c34d119e236455685eb07053cf64fd8f3d13593d0611981489e7f24444cf4f3d9e123ccc4fe4f3984422f3c5b78bd11222177c2f185e5148a1e2c79c82830f7219245088347096218042928f3b8d321f6279cc2210496376402282d105a620ec3ee88590a4a3c9a799c4910a4e3ccc484892709c216bc142842f0206124479c85e30bca3cb447d89051192213427f84fd1bb201ac1ff8f189e5b17942f185df09620d1c7964f3989223cde1108f35919a212c6494f338a4e3cc65b78c929e5f10d4796c38300062372795c22116de2f44488824b1bb2178c2f2804505a62ab464d8f298a723c9e1a484b09e4b0f74791c83b11d93c86110828702061e6c6bd897d06920d045b78bd1122233b412385e5008a3c62785cd6b1e153c7e511857b14413c765228725148d3c2e78d8f091e153c6e7848a7714b6293c4e189f5146229044ee8103092a1e5c2938287044225f46bd8b6f17a2243c4888349068212cc12384ff0bca024478cc2d315493c2e7858a069e2f268478acdbb19213c2e78589e713c6279429384910f2e2dcc4be897b130a2dbc4878b5f125a12cc27f84fd0fda16bc2d8809700da10b40f58f1390ea2a22787c2870f2e25f44c28b6f125a3c3a788c5e515153c3e4e589cf139a149c2488dd49e173c2c786c9ad050e271a785c79b12fa25ec5e8890f16be1fb44fc89ad138e27f44ff89fb091e088408182470a4e0a7427f4f099e12160c2c48a329e13293c2bd8a409e0f06443494f05949614ac51e4f03888e11441e44f01833e387a77fc46508be227a1dac3b507721dc277ec28b001e057277dca4f0a56290277cc6e300463bde1b286109deb07e40fe80f29de7050c31c4ef1833e39ec3484eef9cf61a3a776c35d1dd6134c2ad84f10dc619443054eeb89a213541aa84f09dd300b42268ee78d2e24cc0d04ee58c8a18c2771c451089a0cd2770c4510725335e2f38cd69dbf291c2958a389dab3b5476eca6d0d46296a76dca6d14e6299476cc6ef0cf93b5e06080849dab29b47678a5a9da73794768c6a30bf53b3e2f085fa9d873b0c53386a314a93b064c08ec09b9b119c6e645a388aa1cec01485a48b3f168c015859e9d9b1d643af868e9d9712743c34ec986be0f0a57dcafb148d3b1e11687869d8b098c134822d02413b0e34e86ad14a53b0624d835d07e6135434789330a421b2c53d4ebf937e27c44ec8ead14ad3ade00480f107ea1a5a497c92f1d6e1f1275ecebb0aea133275dc4d30166133275cc22f093e1e1a4c0c55713013ade3e382d7139e14ac4e64eb583821a42759c32b06b226724bcc005045e25e2758cd530f8a1ab44e84eaf8c6618e41d8866c9d5b0b5c35689891b7f2fcc3e34b11803e02124cec68f12661baa4c8c69113171844498c0e9126126260818b2c930314242ad8933004525e6026897784ca098c0e7812092eb126c1f983eb0a120da4266492f925e1f124b9c4e70c921ef24b8c23312df08d4005496d89360d744b5c3f30669257627389538caa1ef2499c68f038e1a5a498c1c3023d24be4f3852b13c9248e0808b2492371e4c6df48c78f162c4200dc8c70035000e4638002911b231c4464853918e214a013c923004d20fe491883e90b7257442d484192ba210241ec95d107920ee4bc883a910725e4441486d92f221b22f8c98b0be1245e4c589529227262c48d48eb931623aa44cc98b113122064c58880917f262445f48979312225a465c981119524464c8896e864f2644193490f9322244a45bc991116d229e4ce88a69193267448848bb919222ea42fc92f10bd23ce497891691e324bc487444192d61102209c96b08251dfe4bb877e919b25d43bf48cb92e21dfa453c96d0efd21a64b9877e8be324c42f84867926617c2220c8f30881104e4788412864f232c193485f919a0c9a113c8a7044d009e434802690b7219c013401b90be006a42cc8590035210642d801a80072104001483f907e000a41ec83d000520ee41d8002908f1ab44234c238bbe308a755c79b1495387601b8e1c9d530a246934ea78dde306a311c5e70c452e5e3c78b9684ff18fc13f4dbf846636fa751c7931d45385e3c98e16975b08ac5d64e4b8f263472590c1c31c9506b60d68b209bbf105c6ef4ea58cae1ef2419c5df0bd217ac00181091066262443f4ea38462385a750c0b50aee3a7e01082fa9d3b0fc428d4e9b87e21a5274cc4ef0ba53a5e1f8868e9d2b115422387749d271dbc22487769d230fc4393868e9d1f0fc422b494f92d6253a4c7c98f0f353a365af87e89d171a243064e8992f62d7c6854e878d161482456c98111593a1624a8c28929726444a54e6b8f1e202a431c7891015215e7378707004e218c4c588571cd61aac354801a9d070d843094e818d961a3c20b860a931f263c4be4e7f8152) (ReplayFast.packedGroup 6 0x1f8e3f18a0a9a2f193c31e865514e6299450f837d09c22f7461285e7124a29b469586c91a2d1f8e3f189c69f1318f432a89d306fa27227bcc5e71ac51f8e3f189fc9e8b18f432a8a148fc73c243f14f398f1a1eda3f1c9fb0fc626b272bc5e70e022444479c99f0fd11f8e4798e570bce17b42f78f450c7a1e2c3db84e71e721b4c7bc860b06ba13143f181cf023e3e1e0738cf50c663e16229838c9e7319bc24a8f3909c223c44d28f839a16281279cc63d0f160dc47bd86370dda07f43f487391342269421588ad125a3ce45024f4591e6179c5004e57892a395c50286d30c9e182c7a28bdb098a1f627a2c64f0da6182c19b8a011e8a0df4270890d11e223944d2839b0fd21164376876c9caf125472b89a1134626944858d83125a13841b88f4508ce0de41be8d2b140214b42948f7b0dda1d341028f81840e227a7a2c9f714060d8c32a86c90c15395e3f486ed0f1a1bdc500863d1ef61edc1b884e709c227dc4868467001e395a479c49504422f7448888a7119a0dc44cf88a911e61fb43f48f450dda03d47bd8f791eff28047bec6f714093dee31e878b0c613de63698f778c9e18327b1cf63138d3dd65b986f10e02275c31d89d29ec73d8c5054f3980062ab446e83831a5614b42948f3901fe326a7b9c205113d3dc637a8a8a9ec73d8c4d64f6f93423d9e5e28c8c9ec73c247b38f631ec326845e28f609edb12741ae83349ec73d8c4878bd1140e27ec4fe8f0b850e1fb417f87e90ef21e744bd8c2509c20c8c21e8f0a9ecf08847b389bf13663dae24a8f69922231ea7b3c2211ec624447b2c49513f53d8e4be8f619eb2281a04bc09713fd3d4e102874c9e1721947a280f71075025e2cf8297012e3c2c7a94f5d8bfa2a243528ab29ea7271c78489fd1ea63d744fd4f5f85fe227a7aec221092a229c4bd8f5d14ee3d644e14f5d84421254453897b1eba1e5c4df4f5d82063d6e11084951222267c3f688cd11e6229c4548f4517b93d6614387989ea727f47848a0b13f626b43bc8103140e0a1c3cc897d12f62f444878c2516be13847a287ec9e173c2478589fa95632ac41054f338c861ee278cc78b1e653c2e4fe89c7135a3c2c78c8221092a3d4c488899f1e953d4e0818f471e971fb45054f478bc217942f185df092a26844cf8db11216243c27084fd1e463d1a78cc221092a3c644538911126a267c3f68f529e3314a429685250206178c2f28f4b14f22f944d088ad050a3c646ec4f4b9416040c5f289a1115a3d2a785c1030442125478588a7119a24445ee8935124a22a4479899f1e8a3d647a9cf5314f13d660818221092a13fc2d8829d00b209327a9c1030a4a3cec2fe4f4585fe1fa421e88351e8a3ce6296852919360b4c79c4f0b9412040c24a8f0b17a2243c7a98f459e8a13fa7a9c52502063d2e3ee82d11e713d1614e8f39850a3762785c495121213844cf85e30bbe1e347858f2b14ca287c2738f338c921eda795c2ff0fd210f459a83829e170de450585e50bc637b617f8a8a812f3c2c17e8ded012e277a790c12d02562a2a04bc09713fa3c762bd89fa812f3c7404b8a2514ae26dc52189d1146a3c6e1438221091e149c3cd897d12f626145b78911184a3c3e49684e11acb3cf42d74097812e26c451089cb145a125411082870f3625f448885df1e7235945134097891e3c3c78d89d9139a1e5c4be897b130a2dbc612892d012e138278dc48f1e3626cc51e8103050e1e6c795897c9e3708842478f33137e3c6c453897b19193c6e79985270bbe3c6c6b2848f14c23c844dc4f0f936a292c4e7828704421e6c4be89110bbe3c3c6b28a449e3b3c745128a591486274451a8dc70a4e08842478f5316de243c48884b109fa0c942008f4509c2309449285af085a3d647a58a509eb336743928a5514a634ac2f78f57869a3d5600188d69e8b149c2588401064a3d1479e84351256360c7a586ed14a236743928a5514a619d43a34f53891e08842938909124e138479a8f458a4e16bc21783231e7a23ec46484fd07fe3d147a5c5eb0bce3c927a2c32314a236743928a5514a634ac7a1c5ef1e5d3cf6191842f09620e5c2038f429e3b3c744fc4f398bbe1784513872514513c764fd89fd138e149c24782211e6627046e38f351e37177c2f089b90e4a26ea787c5df0bc23c726f6cf091bda3ce478d87ed1342267c4d28dbb12162f144968f3d1e8a3d4c24a84e1012e26c47878a2c812f243c29384b309fa12c42d88097063e10041a38f4a9ea7295c78789b69e973d2c7a489a91e9b08844884f45936628f4787cf0f0f313cf64da8a4b1e1e3aaa6f6cf0913ce278c4fa89e9138a279429387ed1e9a12444d08b6f121e242c6f68d1319da13fc27e83950682011443b4f3993f23c242478f39148228cc51a89b3139a1fb4081899f050a3caa79cc48f1e72290c4e88a5b0a4e08843f689a1133e26946dd890b1196243c49684b109c20c8c27e85af08020e5c7a24f39891e3ce44ee89a9139e1fb429389a1133e26946dd890b121e24b42588ced09c213f42d8834706920d0404b8f4a9e733ce43f68a4f1e66270a79cc221091e26844cf8dbb1216232c48784e11e72149c27e84351e593ce652689b502063ce2785cf0b1e7a3d463c4880c9e9f23244a48c750cfd3cf67848f3d13ce278c4fa89e9138a279429384911e9a2dbc4878ded0962))) (q (q (ReplayFast.packedGroup 6 0x405c80cc6c90da63e0e7c18a02a02f1f6c3ec82d10a4a405a7bec9ff1f5e193c7be501780860924458884b125a324425c85b10b5e3ecc06484071935405652a86f114a5403e2c1810313fe403c36486d32027280c808c6f11409403e0818221201d40362c1900ca01f1f642928d22a01b1fa44d088ad044240341688ac4a01b26b43f489a1115a08843ee85251a5a08840818d22a0171d243a382051dfd402634c855f15822a4c36f8a0313fe178408185fca00f065434850058a7a01146765003891e232a7ebc22105aa01141244e13812e384c7eb8a08a003092404882aa9fff003c0ad4ffd8cfe10143424c43988605627a1c60f0c16039c7a14ffb90ea22647fcc18b1fef01bc1574ff591322a227f9c6ed0936270407a824b007a3fcc53589310d2e1a441f586cd0c12008c2ad84d49fe71bb468587010e0e29c453188350c761e4c4508633041604a40ab4ff18d823f827f5cfeb145d3f8e3768d0b0e023f8c5388a63009618ec3c986330c1e05147f7c35d00153fb636686109fd70cdc1b18a1d1fd311847f3c00f07453f9611a803a9fc7342c3808a7114c61b8c7f0c63b0c193f5e7eb89f89fbf1abc23287469f57040c2ef8d330e1a3eaa7aec5e10e123d727ebc9ad1fae3f761438a069fb71b246ef4fd7935a0a5c7eb4fd982062ccc6ec4fd78ab21f743ec81d30d32126c50382f31c22029c058852109aa113419b8ddf0f361b244be89ff179e3f5608186009fa726845e38a069fa33c345e34e13812e384c5044fcf94e21bdc5314fcd8b6216cc204854d8036247c2a64e139c2627e25dec1e5177938463ee87d91c2214727e5ccf114513f2654987da9c270a5c6f1c5590fba1f640e9849b1c26378c36486dd0046029c058852109aa3f1e2268dde9bc715643ee87d903a6126c7098de30162008c57c852100623b5a6f1c1d30936156426884d509ce10941b480230656378a7e1c58b1f3e17bc6548fc315113f16248879b12fa25ec5b7890f16be12c427e87ed0fd2100421c8f5e9f870bfc38487ea9f831c4c3184fbf8c7a193c7deca450dee29227ddc53d0a722aca7dcc2871e1f08847874fb7849612b63bc84ad0bfd32fe07b80ff197d2416293849104420a140218c9111f62414464884d09fe0a741244b7780862ddc6484fb581d218427d9c49315593ec629c8f949f5f27fc31e8a009f5b040c2ef8d33180a3eae2ff8a89081e2aca7d4ca031f4f1f6c3ee856d15253e9635f801b12b13e8e23386f10e8d3e861cb85ae9a6b2f3c5e885ff1a6a092a7cfc5ed1f3b12644884f9b906a233a7ccc7011b3336643cc4f978a523e5623085ae9eeb0cdc7b1c60f0c163d0e0e8811e9e3731ac2414f0f85a603fc1234e7182ba056c06b81329caf16bc2948e7091b32364467484f8d92213c6eace030fb1362e24c8a8a9acb27dc2338a0498cb299c2338a16909f1b7c3ed81cf038a1844348869506ba113c63247e391d2326a04bc0970fc6213c5044d23891e26844d28dbb12163c3c465484f8be63c244278d2314ee293c4e18a3114823c6c4ee4d23938e3c244278dd51f1e08846c584951a4626d45258a47050e395c7558d651489362e1108a21136628f451c848f050e395c3cd8a371acb25ec6128b5f09c21fa41b886ed1b15348e11085f3092a359469186151cae3d0a6b2c495134226946dd890b178a232c49684e11f2a1e741438d651361348e24a82210fd21bb47b18d0b1eea27e42938a071a461b4c3b6860b08b20cdc2d78f93981212c2691c7e90dda348c4de4c37986e25ea7baca611f2626e452f82870a4e1b4c3b6879b08b2261449685ae9ec71fa437689bb14d22974691c2870f261e6c3188d2312f537567b189cf13b227347ba8b7313aa1bb46ea4f6384423e5c24a8f6314961e5c4be897b122230945af84e10fd21bb430b8dd5148a291c31d8d0b14913e5e5108a3d091e1e5c4be897b122230945af84e10fd21bb430b8dd5146e28e431d8d0b14753d8e11085f3092a3e5c3f48f630dda185472b8dd51e873e4c7a18a689f2f12544d089a51b76242c5e288cb125a13843cb8f95945a35962938d649ec7125411087e90dda37547b1863b1f2a149c7cc863f0de23e5a7ccc5271d5229ba7cbca69142e25fc5334f959452342c5154f63892a29847c98f438a4e3aa26eac6c90d1e1f6468bc7db15f23e22427cf09109e293c5188a4113ba149c24782211a2e3e3c5368f430bce2444453892711f637527a1c2211462123c527852714ca1e2c3db84eb00860e5467688fb184a232445384e109fa17b47a14be18dee2f84695484f9e12213c7b189c69f2728845138a29092a395a7b1c9fb13fa08847c78f09092a3d8c7c8ce5714053e3e36487d90fb6182c2118f89816a15c27b1c4951e123e244848b6f1ec53e26500849509c20dc47bd86ed0fd226846dd8f639f1a27e278ac4eb0f6d213e32786551e2a272c4e789cd1f12275c4e4848f0a4e213a6a7cd4f1a553c5632a863d0c9e3c545108a0f147628dc2478d729e2b195431e864f092a3c545248a451ae6284278ac4950442195432785f31e2a3e3c7b184e09f1f24244788b6f134a1fa437b8a2b1f1b010c29384b29ec712541be8a0d1432149c37b87e9134226946dd88cb125a359278ac4950c7a193c5138f4514be149c6958f1512511f8e04b8f630fc628227c5cd731439) (ReplayFast.packedGroup 6 0x242c1ce85ab09c119e60f1818b20f619e442f88cc864334f46a98e6f0a4a14fc59982d714623f6452d8221049200f426a833706c61e6c50f897d13062394832800f073e0c8c190891082ab05544fe491d84420b5c6a987c708222d3c2a38095013e0aac12488ad117121be11082d71aa61f1c20888ab0a8e026c04f8e6910de019a2a3c54710822472455c0ff1e1e06e4455815ca12734f416b82211aa61f1c5e388b920ee424604f908f9666092283bc41104420b5c2a38919123e21cc83b801a82ab13cc110809705ae05542c187ed133e2e4445b8d531cde1f1c15582a9211b14fc0d9905ca1134224800c22105ae4002617cc2f09e6422611082d71aa614fc2c190890fd940067378993131a22b445a9000a11739bc5f98e68977b161411082d7210a263445a8b5f05560aa45de87eaa10b161411082d71aa61f1c29f8b4f156621745448957210a1fac844c9a1133e22b445b9087a0be0aaa842c22105ae1c240f286ff05521af445c88ad13112d3e1108b4ea10728b414390818f36088416b897d17222f4445b8d531cde0aac29f905e82ab05544d6507f932e24b42d84f958a7e3e52839c2ff04420b5c3cd897d12f62e445e888b716be354c73787c71bb214fc0de85831566210464d885d0fd22a2443c889712ae215c37e806f0d7a0abc07e818a82ab025c1428154a0e31c04530415589e605541e8c2d7044222b41248e691bb203dc787889305fe41fc4ca898d132e253c45a8b5f125a0f443f4907120be326c157889720e620d2838c7e905fe088416b853f201e16c42d780271512019477f888b114a41c47fd43d185fe088416b85850fce2194544883b15663fec1e886a90bda19f283fc2d7044222b473489891e1e376417f8d530f8e14fc82f8c9b10ba419441a89570b0a41fc15788bb134e1fa442b86fd0d7941fe4568e690a7e326c44b80f720f641f624b88caa0f719dc0c5415589e622e44948993134241b445788a91092160c3f48c2505ae1f1c6a9853f1cde0bfc279885720f22f4c21e86fd0b660bfc16b815501fe06e402f815c82ab088464d885d10b221cc452895704161af408184e100be125c037815510760374157507985fe216c54488791aa614fc16b87c71cde0884559907783663fda836c99320d141ae8358993115a265c496898d16be22d45e288e3112641b283ac3630c2541ce383818aa0db088473482d71bb203dc11082491e1e13cc83985250a7e41b2839c2ff04420b5c80780271512222c4528ffb0b0616c43f48d0b00ca41c6380820b0266056a835cd531cde149429f906b115a238c5e2906ca0df28b424d84d0a0db088478782d7049200f4559898905fe1e6c5168a5709362a2426a833706c6286c22d800f20ca0dcc1ce506b93420b5c3e386991aa614fc73782ff09e641a4457884d1092261c3cd858319421bb442b8a6920d603fc35c86b50372295c537869112621834328815d001e286a835c9a10fd21bb445c869909e6088442088790d2206047fb5069934222e46a9853f1cde0bfc11082d71bb23c3c82f80f7156621741578a89113a16140c588570fd1419e1b184cca0cb3764787906381ee2a92830c35d0999417e787905d9082416e43c806ea0b32ccc7dc505384420b5c82b8bc11342267c4568b91116e3f5c7878d530556150c82988731935415e11082d710b620d443c90571aa61f1c2a1854519362d3e78781b3169e22a282bc2211326263445688b520a60aaa82ac9b504420b5c52582871d5625f44bd8b91116e2d7c3e382a90fd61a6433981810dda1a445234c2f985e263243ac5850a76354c4c98bc510ea32344df487589e621d2829cfd700dd21d629d8d53132622b46dd822105ae2a2443a806f008a093425980f72055414629d8d53132636ec4cb892d131a2d7c45682d71bb23f5c787904381ee410a827c097209b37244fe504b95d221a25d9c58d176541262c68c291809372629d8dc91aa53d9e7b389929ff30a1c11082d712fa25ec5c88bd1116e354c3e38fb91bb23f5c124841101ee12ac64d88591076229c43988970bda3fe2823c18b055d411629d8d53132622b411082d71589410e19f900f8b0a403a19fc835067e2a2204bc097138d410664d903f86822ab281ec78b0c7140ee2f089d4a073275c37b89d2a06f1f743ed86df158140d641a8a891f7640d48158d24a06b010419fcc9b067e32a2819c43d09c120de81888a70bfe089441b50318bca178c6544097812e27f2817c701148d40b643a806e812f025c504502b892632a26a5c5831a9516b662d85ad07453cae19b860e9c2703b40d040979c26025c7958a0aa053240c67650278de229a2812c3470969408e034851ca043077c0f4815690cf244425a831d10cd405e3cd897d16de405a80cc31d1221405e41a88651512326c7dd883b067f124c19f84b0a01f2f4c2d7500d8f36281a804c2ab177a0aa2795c9ad050a40342c189ad201e405c80489a1203a157c795901913fd3cae3ee82d11bb222a461288af15b626b480489a10fda1a641108de1091e138445385e31e56407e1a38600a03b2f345499012a01336c44568dd905a240243ee50178dda0a5c3ed87d905a214942af8dd905e622a445881ab03962d7c49687ed05fe16c42d780c908b23bfc3b98a04a01f403c07f80f70206160c80b501b8dee280280bc22113fe)) (q (ReplayFast.packedGroup 6 0x41ac80084a720d630ba861c4a70fda41ac1ce904ea183184485fc9310d2942ee498860c997f32fc25484650b5d42d625c84b50a7232fa854c4a31fe708d43c34feb8c761b4c3064eeb8a5a3baa7f1cab319362a2455686fd07aa11027e6ca690bc2295a7b7c4671a56026c2d9454d88221532413c8271ede281a413c82713f93c2e231869f0e8d3bb611987869dd701ac27f4827904e281a4afc79309361564433c7872176146a413c95f1382025c413858310ce3bac7768f0b147d3bb64e08287191a25f45e88caf094e2614496905909e63f344bd8c25130623944248bcf0fda0bfc3f482211dda0a1c5e886ed04423f8c53587072136016485a4fe38f26126c3c382350466002c1f9851b0ab63bba775ceeb0b3d3eb6007839e9dd7257c4e08287191a25f45e88caf130623944248bcf20b2160c04b88270fda0bfc3f48867094e08847758eed94c630143808fad213629ac52c8ab30d823fac7f986109dd7126c14386ed0f263bac5358fe32152296431d8eed0c6618c40a2814708a2002c0178235018200ea854c70721513f8e01e824b01ea040c7f18a589dd71e4c24d89810f0e08d4119800b07e63bac858852092bf257c4d64fab818214827aec1471d5d257e4338583012e3d747d5895f0b3d42f60079098a17708d411983f3001542e60a3863892bf15646468985125a25f45e882870fda1fa4110895f0e0e2f5402c824904960b4408187e121721b0c50150b994ce40d452a495f8ab2126c646828712fa2f44657898311ca416484d8ab312be27dc2788461099a0cdc7f3495fa136156424d8287191a25f45e88caf12f630945e7905905fe08844af836309aa00f485a50b797a242d612580f7216732a424b891121570c8c2704f5d8b06219c04b8f5d13f63c2e646897d121e2f4411084951e1624427aec28704420a5c24d85590a3631c4646897d17a242bc7ae8fab8e7e20ba7aec7ed2162135420b832b191a2614496828712fa2f446578bcf20b20bfc3f4822109e20d8c4af842b17aa0fdc02c824904960b4408187e10d8629524afc02712be42ac52a81031f563d7438750ab850e42ac4ff87e105a23f62858c0a500620142857c49b0ab213342688c710a3600f40528031010a0cac20b824900560b441fb90ad95261f82733c2211ccd42ae36986c313fe280c854c1031eb9219e43389fca013088480450a3a13642a42048ab290cf428c2c189ad10ce27e281ac6c90fc1219e29e8539140e010c14287ed05fe1fa41108c8d20b225f45b78bd10496040c07b903510ba30143838cbf10cd399e16a8e66a1531f9c84d874708222aca853ca89214b22640c550a38b0626b44fc87ed05fe281c6469035130a24b480750a18d921842657c22105aa32ba821c22116de2f447879043049540d602182850442323482c897d16de2f4412580f72069427e15781810d211e6e143879b15da3f5a82cc28720b1427637f8f52a1370bfc544509997a610f41d050978d72248a04bc097138d423602580b6a10b1fb417f87c90f8a16bc80782d90816227a1e8c4150905025e04b8a0a81d70f3c27e409781d6025c1e89085136a26cc295857f1aa6265c49680610b61421614283d09cb314ec72c43d181d6088404b82d707a226d44d9852b0afe354c4c98997115a24b44cd824887a30f444fe4bbd9466292c5de898d16be3c243f64bbd85ae08846a9879912fa25ec45b8b5f055613dc3f645ad84420b5c29885ac925f292c5998a4b1a7a0b5c1108f0f14963f6451982ff052e24bc6a984110a6e2acc42e8a8912ae162c5c290651f3e1af437e8d9887a303ac04b83d120023fa45de88a9109a2d7c4cc90850fd92ef67f4900104420b5c14b8bbd0fda267c5c888b7125e354c155841120bd0f461e8884d1332354c83ec52b13f50f4617f822105ae376478780f707a214ac6a9898d132e23245af892d20f90f461e8906ca10f3c3c07b907da11641462bf900f0b5e2a245598ca907fe126427e504f947a34f45998bc720d13fa6295857f1aa6315e61987ec8cf314ec6a98993131a2f145af879b18ae1fb22d6cd53132622b4562415582aa2884516839d8a560c820aac2ff20a103ae0aa89c3050a413c0aa8a310936270c52784f30442025c16b80eb20020e74454884d116a266415582a91aa642343e3439d9462420453b900104420b5c124898914b60e744c9898d132e238c45a892d055616b482f439d85ae0884124803d2002354c292853f09a213542738337143e003c832849706ea0e741109086864334f46a940eba09e0554518849b1386293c2798221012e0b5c1908a7701d6264c4c68997115a238c45a892d0492262452d85ad211619e22d6c53f0b5919e611088ad1386376407b8f0f20be217483282af113a078c0c585ed20f916b601e8a310b5a139c50f846100b216d22d6c4d3066e0d8c7f48a1e81d728c44e1849b064229dc27982d71aa639bc3e3853f0d3219e445788b115b6212447288710b5a06ac35a86b914e6296c327860d023e03ac84ac78d0f0d16b65188ab30b5a139c50f800f1a42079c0ee815a9a432a245a7c45b06f20e822d6c52509a213345a7803d066e287c00785ac969f133419b90671e32296c6908a648cf314941108dd91e1e092407b885d007a227426884d509ce0cdc50f800f20ca125c1ba867920be0abc1cec8b911c6) (q (ReplayFast.packedGroup 6 0x43b64d08bc521d7281c874cf0d0f31410e3f486ed1412281c7868a051a161bdc37e87991406280484d897d21762f3c5e889ff1f723f6416a8f5f02061abc82150e786fa439630d877909c1438e3c586430f79361637f82051b09438686c90df193614fc35987c4a1bf150486ec2db0f91436e4948e091f2a326a86cc2d921af1ad43e350d58b6237466dd8dd099bf2fa43568cdf1649434e6dd90d1925a374a867cd3b0f8943360ef81e902b5432e0de87c68373082c0dc82d90f8d258617f886b1ebe258416c870f21931aac3e34d859b0a1faa863c63d0c1943162f5812b0c3942ee364863f21761a42861c32b082e0da2468c8d11566040470c50b5a1621352841d083138d429631f8bf6a0ff41fc6a9509986fa0e6a7edcfdb0735424e232840f0e8d422e37a8a88a1131244258508780d20aba841c097141542061ba906ca0f7177c5325079a1621472839c49b0ab21342835c5310a86151482e505f81ca41ea821d0310bf93fa616b8221158a21344cc8d530f8e150c2a286b51f5716347af4f918442348616b8ac482ab217444e82d70442055204bc09713f90dce17f8221050a34d47348b2d2136151c42c80f708ba20ec1b98fe28a9b2a2437890a4812f26b42a680971a413d1e30686110caa0d9a5f9cbf31aa5348616b822113f214ec6a98993115a2b161428ac482ab2cb482f8f90812f15343e08155012e20b42c18d20928b126c784437b8e160dec4a28c049a430a146908fe90fda267c5c890889a430884142908b05fe34844fd852b2086354a690c78d050a13cc7d58f470fd226844cf88ad172226244ff895d1a4227da7a3c78d04420a1484582d720d61ef427389f71e8e264c4cb88ad121624b47878f951ebe419421e906d892e13827a3c00f050a348445488ad16be3d1a690cd530a7e003c17f828520da34d44718d20a0d70b5c11086431efa28046f086b90e161adc7af4fab89360b5c11087b30f623eac1248b2d131200f407a89ff09a2156c58e506996be41565008e3b14053eae4548e8d0dda13cc454884d116a2d7c4cc9079180a3eac5005051840e1ad43a4504f9aa634ec2d750458a56354a821c993131a265c45688c916be24b45968f0f01ee4142800c85d11393f6e61288de9f230abc07b818a9e8f22e44c99069115e239484c90788a9b15344d648ab892a24422a6c155012e15344558a089e2f123c2704905846a09ea455c81f115627e44fd84910a4e3c5c2bf89050fd932fe1918382915708841428a05115626844d288ad125a32bc4fc858300860a144568dbb049642d419b810313fe03d412482d1197e3244292860f206a3e447d748ab9e8e22ac5f24f5b8d1e1f4428d48ab85fe27e44fb8467115616143f3909b1fb6119c02182851252259c3a682071f7616d40649043156623847ad48ab88ce003c14287e90dfa426c4558fdb915a238c69a8f5b86863f9a455c4671252259c6958fbb040e22ac3a74f478b061e343f486ed0dee280432486330c6205141c38c43a152002a2a6c54d188628224b9c78b12e53aae46489249a6b0a146578f0f1565310e04b8155103e0a1462189a1134a22b44968caf1e1e27ec0098fdb13f615fc5028285134222b47878caf134a24b44d18d8311c634d44fb800f08ce3e5c1d0874d156608141bc8a889a6b267c142822109ce3aac32486551a6a2802755ca051346360c4d08db11d561a647a34d3593fe040c2ef8911091a34d2755c74708b20f2c19b83631d553d1e4fd857f050a26844568bf713fe040c6ec82d10fc214947a38f5a9fb71e342bf881f140a1bb437e86ff0dee28047d5897313ee3e5c44f4e57888a121a621cc430fda15fc4fd4c438f1a0a1440f84a705fe27ec502857f0fd21bb437e86f7213628044688fab12e627dc0078fdb08ce22bc458884911ca24b41d08e5706e2040c6214fdb801e1bdc50086ed0afe0a146578f0f15663bfc7cb892911c63f9c1d0834506e23df43184fab8f1a1ec4319826b1e0b051443ac7871d96209e24f800a8a9b282443a8155012e207c41387eb1342268c4d288ad1b0624b42a68a049d573f544ff454d89e6129c1108297050a32bc7878eab09ce27dc2c184671a5615343a34eab850a156424d84d1099a42bc01e90b104960924290810305a211344ff8fdb0fc130be76b8520904f025c0aa881f052e209c5024875850a025c0aa88751346360c4d088e3115a282417f881f140a126c2ac8f0f04420a5c6578eff104e402c34c87e105a2092401e84d109aa139c19b8fe713ed2ef62739066904f1e342ac849b0dda1bc44134875852e160c43a495f88960fda43ac875125f156450448758fd21bb424d8a09103e1e345028d0b104f1bdc5018a0112be1e1c11a823300163ba41f98521018216921cecfab0a350556413839d137e0a140aa46798d82182a0aaca4b137e0b5c110892f02aa28b433c853b1aa6263445a8b5f05560aa43f588750fd924be52589bf044230bc51e8f051fd2354c17f8993131a265c45688c916be24b48438b2c873b209c1ce89b5050e24bc279900114463aac82a82ff1ff124be4978bbca003129c14384f321250e76144839c90eb079443a439d969a209c8009045073a26ca822c4f320e62f92800c827208a40040aa8fe92105411629d832082ab0554822906aa003209c861857f185e413c8404c2f894e) (ReplayFast.packedGroup 6 0x411c51e858b0be1411e2928579208e16345db5047945a41bc8588c709b0b2ccc16b85891b093fe623187469b0b0884124803d147a40945b6cac514592cce16b8221050e1e644be897b17222f4445b8b5f1aa61f1c86c824722061acc34e80f71cce088416b8c9b02aa225c27b904688bb0b5c11085a914de0a1c7ec8f5920b225f44bd8b9117a222dc5af8d530f8e399c208885d12ae1af41b983cf855219cc3f5437392fa2e446a982d70f8e10445e882871cce22dc17f8f5f0b163fe483b432181c20b5c11090830b520c8489383730fda26844cf8893115a2e4445b8d530f8e436415482ab0d661a741428d8486e70a141b98b33165a03dc1e784e31436003c6d486fd08ba0de43f48b6d074136a617f909b0673219416b84e3143634d441d86b308c60ce43e38da91fcd0dce1438799166625ec5af87ed06e61fa2893c2d714de0a1c7ec8f5920b225f44bd8b9117a22d7c6a987c70fda1fa473384111ebe217438389570d79361604a8b2d01ee2acc64d88f7112e062c01282051b0a078484fcfff08d10dce37e8f0f05ae1e644be8b911aa61f1c73386b31ebd0c8684180e106420a141b9506b9aa643645dbc5450a863d7a2f8c5350a6e3d7a1b9c2d704422ccc7878373079e1fb44d0899f178a2e4445b87991aa60aac8358a2c879f2edc24a83cf1342267c5e28b910f32354c2988a2c879f1fa437e8b2d01ee3c3c756909b0be21e645168fd70a623d7c6548d53079e3f8e4c688c909f917c63f486fd21361bdc68582ff04420b5c4be8983172224446a987c70be20c8c73385350e823f8a5dbc2ff1e1e0b5c5db89a1133e2f145c888b70f32354c3e38a2d0a8a150c34e8154986f123c61b4bb78fd21bf468582ff165a03dc787909b176e25f43cc8f9114593afe6a98e69917626625dbc22105ae2e4445b8d531cce3fea599c2d7044222a442688b516be26644c387ed0fd2342c6a987c721b21e6437686fd14d21a643598f5f012a427a1b9c2d7044216a414b8249007a40941b987ed1342267c5e28b91116e1e646a987c705520aac75f8a3d0a4a399c29a86990d3a060427d84d109ae29a483288cb093a0d942f486950d22298439383f486e7088416b8249007a3c3c2538297166626844cf89a3178a2e443cc8d531d7e28f4292853509ae0d8c1b98a1a96671fa437e8d0b05fe2cb407b8f0f04420b5c7348b33092a2edc4c688c910ca3d7c41d853501d52ede1108e690dfa0bfc7878d530a6a227a599c2ff147a1e6484d897d116e3fea190ca6f05ae08841908a2b1eb225f45e88ac486430a1c5998321176d2cce1438b3286430a1c16b8fd914aa0884124803d204a28ec4b08a1906c6135c292832092c31254143879912fa25ec5c88c2516be354c27087e9013e14d41be837912c1038607089aca24b212c466511f9042158c26b84d10bba175c3c08447083a1edc1db8484863b123c4d840e181c2420c18e8a090af20a5c410911f09d244842a987d90fba37f40e982f3014e02b428f85d92247110c242511f904215e414b911f224316244fd511f8aa6175c3ec87dd223b02b488dc1d305e543c61d4832906d1409624d854f09a14076247804320492d1e3c58b46863b03848418a09140a407427284e913f227dc1428043091e0c744d087ed0fd2446c37e89ff21360d1c88790f0863b123c0218285044236ec45688cb096a092c6578f0f06860c74831511b8fd2342c37686f7140628043648f7b0d1e444e197844b07194076502911313fe040c4108221052e0a1480e89a11b6222b46ba8dd904960b440218fa913f14076142810310421fa468586f714023c644fb800f203a27e40218347049622bc56d88491faa1d0c0ae501d8ac63ea43ec8dfd203a02b42eb85dd088e1212889c821222a17cc88989a10f1a1edc7d789f71efa44664a191179216439a88ac6551e71444e3f48f7d1e712de61a38b78a223123c4884d75820635d2887cb75096944363f48d0b0dee2972070c0e11359442e47a8468a2132ad47b0cbfd1a1503867b080e0a1e308847878fd7156643c4818910795b621a2882cd830e8d440e17f91018dfe1faa5ccc6dd173142ee1a38ab4a01b02ac2ee4f619ec2420c504900d140e3f74502879912fa25ec5e78bd116be3ee43f687e91a161bb437b86fd1406280485d89ff1fb20b4416a8fa91ebe43c44fc50ff8ac61f7287ec6f10fd543ee2038f5ea1f3179c48850f788d243d600d88f8a1e711642ee50f186921abc7ea50af978a3d627b0cf6101c303845028fdd140e1e644be898312f62f446c188e516be137c4fb40e19fba2814503879912fa260c4bd89f7109223946128b5f01c1428e5e9843b0741137e657800f1e1e163485187eb0dfe2a2469a846309bd428e3f38f5f08c61d1c2078fe681c31fb43f482ff0dfa2a245e882870442003c69a8463074242cc26e80f7122203840ac4f61a1063d84414900d940a0a14851900d0af225f44bd8bd116be1fac37686f10dee16241428221052e43c44fd90af13f2010c125810313fd43c61428221052e43c42a990af21e62b141689035140543ce51490bb144d43c651c90bb146d428e1428a070f3225f44c18b6f17a2360c7dc8caf0af2088414b858d0b12428c4fd8c9313f242be27190ae9883138c62050ef81ba062a821c4e30a9e126c8334f61a0863d843f65043a086))))) (q (q (q (ReplayFast.packedGroup 6 0x8842d48285053a138c0dc89891e1e092452b8a131eb2003c4be83731722258443743398b52281c4fc84e30671104e389863286730a1416b82ff1eb241644be898312f62e445e888e516be354c3e38caf165a1a6420880f51fc20ce400784130fd2428c16b8f5912fa2e446a987c7082241647af4413a17a227a19cca151ebe0ce4602420b82660f3c8418fdd140e0b5c7ec89ff13f216a4009844113ee003c3cc897d130625ec82c820a83730a1416b8221115e22a44268849116a26644c38d530f8e10443cc8a1b14ae003c0818cc10d7205640ae81b91142228c44b8ab3012a43bc157429d945a3f64512420b86e62e444728b5f0fd2354c43790bd0be104ce1e7908302662824110841305a2082c14e84e913ee010c562848f1162212c25a8337068e27fc369864f0c15082e209820b0a920b44412822117b628043c687b7050a193c4ff8f3b1bc1104e11084df053a13a44fb82850086123c20989ff02062de214ec82504422f6c500878d0f6e0a14021864f0cb627fc4fb8103068e092c5b48b50841713944fc4133879e1cfc1109083053a04cc168874314ea0a1c1058321145d082e7ac897b16be260c472884912fa2f4482c8287195e082a3a1c743140d1e6e1b28d668e870b4411082871eb225f45e8824900860b441438fd913fe152441186d30fb11aee2c587e88a93158c4fc413385fe1cfc11086bb14ea0a1c7ac905912fa260c4bd8b6f17a2252c42488e516be32bc1058a2f00860c84099824b0536296407b8c930a921d0c07a8fe114c61d162c68c048e871a64360874314d5082e17f84e3143a003c3a2837d06f221940138889114a082c738474587420e7c5e990fa8d77281c35d84de8e871c1c3f484370d011aee82c879b050e08847ac897d12f62d7c411845d0a4a154c2b489fb09223f147e489111f86280a2a6c6990d863f2a26fc82318de27e214ec3cf21060a745038221050e137c168832089bf0a1c110832109be28222a4cf5f2136103481584b489bf1cfc17f82d309be04ce143822102061e644be898312f62f3c5e88849049612b441b8911110e228c2f285df0265137e20989fe89b7162451a441390462fd21a7c49109fd0a7650383cf21060a744fc8287069e3f6426d8799050e08844be8bd109be09221a7c28705fe0b4416a82d3069e040c3cc897d082608845e8824b09bf00f48128589147d0d3e16882870e7e16a42098a590026110450e800f0f32260c4bd8985109223945af88712146216c013887d114a032c1058067048a3bf214ec3cf21060a744fc82871fb20f3c84184db050e08843cc897d12f62f446128b5f0492091c3f4803d01ee40941a78a3e89b7208c2b187d90da627fa220c4811691104e41190fe869f125427090b3087a426a14ed0af1eb226843f48915053a0b4c16a897b184a0d3c24a84e10a0a13fc21e84031ebd04ce099820b02ad0d3e16982d505a20a1c110834f2136110401e89f90826409451f845d90461f72220c97b184a42dc4be434f92f630944c188e50fd21cfc3838433087210f485e84e1091a125c1a78a2f144228a44118c16869f25f45e88983050e16a4220834f049600f426884138ac6153c51f434f81ee040c41d8aad12aa216446786bb069e104a220c97d17a214942a48919155a03dc125803d09a10f3e07089ac8643010c84741af95da09220aac0d9035e062a02ec05d049903ae37e83791ae1039606d810881c30384841832101d62814072828502aa0b5c11083cf0a9a055422e88a9088111766a9853120ad11067c88154879f00942c5905282ab0b5c11085a9079e15340aa43cf8b162f04619891c81cb281407585a901ca139427482851fd228342c4800f10de264c4ca898d115a238c6c18b5f09bd03960758a051fd20a140758a0505ae08844fc80e5132622b4124803d204a4482072c2ff05ae08842d48d530f8e4364359869d0672399c04a88a9116a0abc2c6909b1132062c07284db114d0ce62a3858b1ebd056e45c89a1079d05562c4891c81d70b5c1108a0501d61fb44d0899f13462e4445b8d831aa61f1c86c82a905561acc34e8285115a2cb407b8095112616a442e8ab3113a23dc0c580250dfe08140f0909f0e9903ae502828505fe0b5c11081551326263445688b511922d7c59682491e1e1fa468580f70dfa2a2444c818b055e02445598ffb195214d46c580ea82ab0b5c3e3869d0d66354c86c82ff04420ce47af88590dfa22243f489a1133e268c44988ad116e2cb4124815501ee20ec24c83d511960c8c2f4844102661d1402d815a86730bfc1108e67012a22bc4548849116a2d7c15787e90dfa1d0c85380f701ba055a190c0e121060c8422e89a70b120a145998b6d1b0a264c4c688ad16be415c5969103178228b407b833915113616599907716db162414282d7044236144c988ad165a03dc5b6858d1b5136166c2858d20d536162d48a2d09c6286c007886e934f0a146c2845d05ae0884893858b134e15364c9898d115a22d45af8b2d1e1e0aa488187eb01ee15324d3c58b05ae08846a990d909ee14d429b82ab156622ec54489a72205449e22e8b3305ae088451e9127132626344569057049228b401e9024a24f117483bc2d7044216a448e905711522b1282bcb5f22062f0482b4d85850a3612823c6ad0e8d361622e8b331b0a21344cc8d5321b2) (ReplayFast.packedGroup 6 0x1b41128910a47b15fc3cb897b130a2dcc6bd8b5f125a0d241a387ed201e16bc0f58e38a47748d42b48e01179a48e617587da9e27141427e80951e2548de43c806ca46b1f743ec82ed179948ce54982f10fb948c626a860904cd48be6d888ad16f217fa916c48109c6174a915c647245304f43194cd18d6e3342913c2d705ba0c0445f8c9a88b73e542d785b108b6026444f52258f2618cc31883872447051400546bd8036256435e52218f322bbc55a509f8936427c638521f981233b290ec4650a72478290dc78524331e0413e50538796414c1e34055806a015290bc0b100a148564e489d706fa3584909c6ef13a948461dc8c60a41f099401a8df6a0db0c5c836520d8f223b1a905c0b501520b2a904c05109a942be8578ceca40f10941b45205a20a260a901c6ef1ef1369e2f3837d1966369a900c5890fd147fe2f08f68a3fb105c1fa51fb839608628fcc0a7010947de62487eca3eb06a40ea51f38ac633128f8c1c3034147be0e18266a3db02a404351eb88622a228f4c28304ed479e3c98638a3cb1e3c31c51e384c6099c1498120a3c3160c2d751df902e1f62551c34906822a8a8b6c1e722d9217e59d837f07be217a8eec10101f22a928edc7911949476607e82230495475e32d91c2a3ab13a478c4c3f987e12d28e9c48f16f7010c5bd51d19a7a1f125f9cbf31659473e394913ca39b1c9440551cb902a202a8c5c8f7001e3f9c8c5839ea393162468551c78eaa17628e2c64717cd2dee1a38b7b18b5470e27487b6a3830df48dfc4950af613828dec37d068e3eb28ddc48120ad46e629b87c8a36f3fec27051b585be00fc1275173829207f48b94c5b8206316c3bd8b26a3671c043f551b1867a178c2ff51af85fa09ea8d6c79104f546ae2c487eca353205440651a78a76344a8d2c7170d1d468e27483c686e7192c1b95199827e385c8cc8174a34317ac41d519f8a36467622a868ea3371cac2cd8810a33307c410c519790221d64406519583fa0a028c9c1fb029146460a38280a31f0dfc790518d81be035c123518b885e11b28c4c33b1549461e1748266a30b02ec06751838a621f228c0c4910a6212ca8bfc82517b545f616882c8a2f71c544185179833a0b3a8bbc883021145d621d861aa2e707d43485171833a0c2c167506383460b3207fc0ff20c50de62c6837909c145be32587bca2db32a4220516b83f20b3a814c0432051316e0818c5aa2d31c1c41a516797a611a28b2c6b71faa458e20687c4a1af0b7486b51618ab2457e24d84d4a2bb15fc3f684ff05fa22f603482c885c70b8c42088bca2b70d1c48151598a861f128abc43922ab0c641ed51538f022022170c841117a0b828a8c59d0a35453e1418174a29b0a24190514b892212ca8a4c8171011451e20384091a254516050809d19d9450e07e902a81d7163407551418b26203289fc2d7131d44f60ce86908beb2e442fa87c4895f12bc12545f596de24442fa84b0a277125427e5139850e040c2f08844a26f040c42251358186030416551338b2e2bc2898cfb310fe041a887c5e30bca2ab262dc347164e092c3bc910e818f0df40078043091e22bc45488b111ca309442588710742321c2598c5b08b215e429280c7225f17643d785d49b7f36fc124512d93261f1a895c543154944a62f38f34920f123c48351278d861a3a890c26b0c65447e1e38e570795441e1a381031bad43fe3148276a1f718cc31c8649071943be8678d2aa17b3c8430f50b7861e202a859c6610f7942be08280fd008a41061a49040a14f229c4c650a38bce358284fc44d0a4141de06980cf0b8202ec4064cf1820a33c2835c6cd0d96008a374c01f003a1ba26cdcd9b0c3d416660783a0a0af196c1e55053866211141c94ffb86fe0e045454fe985de0bc40114b298fb61f6417782f116513f663ed87d90c1a02d461e4fcb85d60bb47018023084a1f627e2cde30ab21f743ec82eb05da10940114fc380f61482481c48f0086240c25a4f9186520e4a7acc4810bb939c63c182c9059e071417d4de1859207141674dab8e8e2d5c3cc4da9817217520f0c1e101ba06226c2cbbf059a07dc7394d718236183266fcbcf12c9305e2f091071ae9234623488d111ed2fd66d888ad0bfa2de63bd824696eb126c812854f216214744ba85209693158c3ec87dd03a62d24011842116db174c2ee80bd019d2d2605680b1223d2cce200834a95db046c557c6cd0d96098413289a78162008a4c3c5e50446232a4b0c2dd10fb1ae43e3486f8bca088c48847438d5a177c37b886f0fd61d0c43e861b184636ac4a08943081a2f3c5c88967164a1f1c3a380a10376326c5e9883490fb1bdc43787eb0e861fa42ef86ad10fa259c4b28db117222c942fd87c50f8e255620680a1037620da48ec28f04f121f637b886f0fd210ec1be87eb0e86177c3568747106a23d443e85fb15b626543e284090b5611a243ec43b080e160c234486f8dee177c35689a1133e268c6d889431722360c59285fb17d2337c3e287c70e9206ec20681db0142393a41bcab308811d0e37b86ad03ce07745f4893f0e91152616b853104922dd425944df8e5e2042220c43b15110dce09f829102f50ce62f38aae8417181430384288373162c6024133837204cc16b8221050a0c8450341b982660f3c39f908304160ce40dc429d850e3f620dcc2d705fe)) (q (ReplayFast.packedGroup 6 0x30c05f851ca77f117c3a353bd86224eee187802ea00340040f053b980da140a9dbc597276b1c8440453b384221dca9d8c12925e54ebe2f08a82a75b02cc01d53ab8d3211643b650f58a76160c56b848f1342267c4d28dbb12162e444968d1319da13843e287c923c20d2404e83810d7243d282bd05702e305c400953a988860f429d3c38d0c614e9624285d2a7470dc46b053a180fe4e7e48d800aa73b1d0c4eb539b8382085a9ccc0b9019d4e5e4c98dbb1a254e563808ca0a727051c31953919222267c3f94d3f9a7e32129c7c53b190a26544a78b131b06264c6d886a30bc224e42fe87470e920d0406c845f03b22a2a43fcaad10fd4e360e782c681c7038c0c5538b86fa4e263808c22a70f2d7c46487ed0fd213f40f5843918ed3b462f08ed0a70b0fc49c1c3f307194e061a3927c98f3123c63c537f88320fda9beca0113fa28144ff89f90bbe14ec356937b891e429c3e2537993d2040c4d553778a46146c0548084a6eb00742bb537393de1ab44f44d7f868e35fa9b8c5df0bf5484e4eb921313a5396672c8a230a6228ca9b7c49301fa2a9a9b6d36b0a46146c054841f0aed4dae2218415090d4da617b85230a3602a42118576a6cf412c69c5365827609e29b1c0b105f54d8614882cf01da05229aec30f26b94d7e3958808a6bb1cb44054fdb891e0df41a384671fb6321a9adc1ff0e6d4d661e383c9083a0db279ec1fd005d3cb672c87c49da71de479e4cf1891e3cb2099c23b026503860a580e08a9312442a443cf8fca0f3a04bc23b012d1cd63378ed28e671a9c67845738e6600b439a456f8ade007c2b9522785be489a099c14b026503863f280e08a9308842a443cf84760f3a04bc7e5012d44de1439136a4c31784930479b8daa1e6a797c31f1e5d3d261928f489dd311547744ce78bce339a6acc49d1ab148ae38f922aa3cb1c948f24b3386322cca54ac2311529417e0d9905e9c2707d470951f181d247c2616cc2d005d4d5e1888280a6ab047c30853538e7248929a8c5e906fe186a9a7c36309a94d3600281151bed4d2e1be8faca693245c54453478b060df41cd90e511bd4d1611b8786a6871f240df845aa6832dbc689533f95d2306299ec5eb15594b8688092e0a677039c31b528588ce1bbc94253399306335299bc6210bd23c8299ac33307e94cce29d848f1d514cc63c88231061209e2997c00500a14cb61148df7000a497a995c58517614ca60038084a1a7264c8698996a64f2acc8f55325807a33b2991c53b192536fe16b8dbea6431614602531f873616ac643531d851a098298dc52518fd4c6616b87c6a27f0a1c89f53178f1a1ef293cc5df24f14c560748120a6270ba43f05311833e1a42730cb6f179e3982987c13704f14c3614787b8a6171e5c984c97d17223452982c00526093d567aa834aa60f13b41e1530581ce37da730ce6109614c0e1a3853b12714c062f280d70bf94bfe2f0869b19f531463c7871b18a14bf64628300a5f71c343f581e725e521f616c887c9b27364c3cb48d591aa229297cc00700a14bde69487f09a8335043f55057a0ae3e441e452f58822102c2da527f8f2e49fc4bd52f38bbe1872978c12701e54bbe16780ed05014bb6114891ca5d70b4407a8260a5d3039c09052e78d62326a972c17f02fa039c09252e38d861f62970c6ff0e994b7e24a8589190d4b7629b853515653ace1ae8eb2a5b71cec34852d9800a021296bc2fd0fd54b562478d7aa5a715143e443438a860d0c2584f4184f63d0413b52d18c1618440b7866aa59f0c2444a52cd86fa492446f52cb85fa3642964c4a10f0d4b1e35a87c7036e1d22819c43f20652ece6128b5f17652b862518ae0a58b045413352c39342267c6dd8b9109624b063e28c45866e31125f8cbf123014afe0298266a57b10c421f8746a5770fcc28d52b983421a5a53fc64114fd094612c82510c1e2c6c95bc32d0f0d4ad61428902a56725f45b78320a56331243f54c07868e4aaa190c2890642010c60352af902e1f72956c28102ce09ea955c79715de17fa954c6c319894a9e7198ea6a54b13c426952a381060b32950c6a30bf94a7e29a87c4a53b04ac41d4e7797a22e4416f8e77049d4a6e2df85a4a53313c426650f5a1ea11aa49cc6ad12714a5e62785faa52b14ec6dbc69d1b6d4a169428746a5274a146fc52918a621f12947c9931286186a946c5831b2d4a2e29d8d5ca513020c290528787260f22942c96712863a9a941cdf90a7625945c88d5ca503119c1a3874719be17ea93fcb5f194149f61be8c22a4f7309464352798a760d1c49c52778af249d62478d62a4e70a246ec483d96be2ec2113c83d044d49c624e9060a4df0cdc305526d8f261e1a935c02724d3222c09852678f1a1974932c2910f71498e174822b058d47363c791cca4c31a6c33e525f84fa464c13d525d8166318492dc00700a549660cf8694a4a3099413080b124a1495e115826124ab0b941738022a4a708b413282610c1a183c058842524a3074c011524f8b061fa4270843d070544060ee910096d71e343258b6aa49b1f143e486b305b6326a925c78305920b3c05a81c5004549265958c2521ca13843858779092e42f2872cb2b184a4392923c2930025491600983c4a487109c05a8022a483126441d523f921e13f41a787ed087202440f5885b10ca2a2443c883b2062) (q (ReplayFast.packedGroup 6 0x8dca91851f2a220b0c15b86ed0ae6193431480f301ea049ca9c954b9052174aa9cd53914e2552653a953b94d64bfc52c553985fa54dca9c89352a762d7c51895479942288aa9ccec32a72551676a86012a87160c521553b927a212ca93552da4b2146c290859105860adca9687e10af254bc33285792a560bf4a9a954101ea28044ff8de5255654eaaa0c137046e03caa9fc53b148554f610c8175050627fc2fd8adb130628043d0953b8e8629daa9aca7314be295452490f50fd954b62bc823705fa1934a9a80f5024e4c4ca9b952d2a7354dca959529091e549e25a84b1007a14ec13182832a4d54de5338a5514de17849555535846e54ce07995318c561e1aa97ca712a5b29e4535910914b154ae5128a3114524424515552991f624045af8adb0fda3b52a93ca43148e488452555259af636dc5345523aa460f8ca2455238a3e0adc3f0552193a627644eb89d5254e2722a8fc53b19015476303823700120d9c20b841d0a3e115c161838f2a3718b407955199d862e44a8bc7c513f2545629d89fc97c71e3c5f15513819e1752a88c51b09360db41b5841d0752115aa87c3e3046e0024a85851d056e1f84414950d8f461e1aa85c49b06da1954a248828aa130bb401155078b2a02ec2ea5505883a0d9aa81c4090a8d540601183eb1ddd4f1692a93c4a9ff298c2988a36a9fb0df4247839b11ce2332a7dd2f316b61e6295dc4a1257553e633f94f792962502382c12d0e0a18729b3c5e726cd53d63568cfaa6df2c9c25c936f096153ce17786db0fb5461e1159186a9e3126c84f8ddf0a4153be26a803d211d53b62ac849b206e1f643648b99014e02c484f85211bbe1352a75c7730eda07b40e08653042d53a63299410a9cf19040878b1aa9cb360c4728747188b31141cd54e38c8218ca035c06b1549538640a9486a9bf0c442cc8810a9bb18fc9f254db818208c41678e7d038a068aa6cc87300d9535e0fa8280a3971c8c8e554d585ae396aa69c13b050153462698ebb00a1533e09d8276a99716fca6554cd8c9a0e1c54754cb8b761332a64c5972291508639794208a93010c4ef85491411531e0f88772a8df1f64a37845c960f11540618b06956f060455b54c58eea1db40e68216a987220c42c54c187e64fd2a5fc229051a385aa5ec0ad019d52ee114828d293d52e6418880ca047149481154b782fa05ec0e48218a96b1cac40854b384520a349b254b180460d9426654af942628746608a16a95b00740904b458516003c5a254ab8c66051c61654a9828e0c3c13c54a7823a494430853db8b2a4f6aa52c22f294708b400554a1891e2f728b4c70922d13de63808f78a93f04fc9ff549d8a62140aa4dc7690ebe0752a4bd4970a39526624d8c71292f146c03d83eb0045525634b89331c25524e25094918946002aa47c291002539e61758e78a55f158c957548d8cc2139c14887bca9170a341149250a913486c09b800aa90f31bca379482a90b139c32d8dcea9071f6c3ec856b1fd13e4e29383471f26343aa40cd7516d22622a3fc0f304c251f60e281a4a8f71e4c18793d6a8f30ac4156822505b60b645525477821e183aa3ac7011b2e335aa39c10d04c151c63ee87d928df1b647f44f858c663e1431b546d822a184296ec29f0cfd17c64be897b17222d7c88192dd0be21bf435d45f1a1b217c441a924ca5bb25ec5af910312fa2e4486c8bc1106a2a2496e924ca8d718442618266a8d3004c1e15467833600baa32c1c70fb5518e2d08810a8c31e1408882ef04cd517e2f38a82a8bb03b40d2802d1dea516e31c86330c7e0e32a2cc78128af1cc44055455828a04dc3354ef7a8aa0bbc1788ef6a8ab1e14133944f09822e643f054538ece175aa28c2cd017e021aa27c785009e099aa26c63f1859512e3088365097e51263f0944785da51161758022a8871f743ec82ed173151061e9889e9def008c5cc8ef6a87f205491a523b904648eaa1ec5e119821a8c584543b8f021cbc40884510c71137e3c0859709bd50e61be8bdca86f021c01180bf05d6064c1635435901620340fc943388aa00baa18c2c327d950be38b942d8e3200baa15c68f0d2a07e4a14c717005d509e0df82e0a3db0b3416380bf23d950962478a82a847191438e9421871218d2a0fc55b0aae008a950c5e1254150767f487db2837074413354198b36505e2ce802ea82b202ca09cf3d0501504608d8d710c1e1094928540f8f024f92a06c5d70bb6107c242540b969a46aaa04c0b505f1501e0e981d104d1501629d8c84a48b1924922540395261a42a00c2ed05d60adc0118ac107d6147a8e3c753238d4ffe3c9827c9cfb030c73e53fd89a213542718368a7f715842b28022a7f31fc469492f2a5ef1bdc97b8be8a7ef155c29053f58d2a1a3c0fc81a0a7e735bc76353f18e564fbe188802ea7db07dc0d053eb8aba157c9f4cfe91f9148ce91987d8a7cf02cc13153e586c6419c305860f1d76109c9f1c1d1004545be3c5916e9a972ba44d18d4aa7c3160c6b953df88960cbc1fa53dd80120fbc0d153db87d6008c2aa80750a394f663c5864b0c654f5e3988810a47b2dcc29384910dee48f29eac0f503a94f4e05580cea7a31a744ea53cf8c7618ca9e6c2fd23554f2e1a3839aa793178466086a3190a1c242fe8cd1014206ec44f53c78c7e18ca9e2c07b05994f0e38089d4a783) (ReplayFast.packedGroup 6 0x1e446ed558f976a00b4015958f062556665149475144d565eaa490832b2b123c4f15593846600241b3945501e600840d255918f2e29a2ac7d58b0c0e2ed4016802b0012001419b859b204e146c042848d0f0a007c00e80a5014e028c3f08f4706ce099c1dc83a9076e18fc32c86510baa115c376872b034a03cc0948a09252a43a44c18ae914021874ac6c5e71405562e5da802d00560024002836d05ee007c0429027062554fe2fd87c52a3354fc51250278b36147a5dac237176a427c24d82c3204e181c13a5027976a409c24d9518ab1336c44a195852b05561e3d8827cab0b3794abf558394a62944509958186fa339aabfc5ff0e6a275408189baa04f2ed484f82b70fc2409c2269259066e0c24ab0857905fa1fb44d08db1178a1f8419b92592af71e5c768ca6914ae3b4453a5027a04e2ed484f82b7061201ec24d802b0012146c1f183f1089e110c1b483b90c8a197ca898023066e1f8417e882b0ee60724ab08bfd2af62ff4874897d12f62f3c5af957f14d646cc531557f8fd6547439a8a02aaf7495c14195770f412ff65348a5714c229d48d98bfd0e6955de4bd957396be280c8d995350fd9558653b8a790f2e2bbc76a50719bca55fca8e92ab20e229a2a8eca530e022942a88c81d0ba52ed68138009176a196c327836a976b409c11b800905fa544432886070ca618ec1b38021082e107492c95732a3a15e42c884552ac24c4c3f082b501e604a45058bb52aea43a4a3a8a68aac300b4ab8554594ee29e45189545149d547681395112ae600243288367082e496431d8607046e0bf428f951d05861bb4079812914161fac4d08943178a5584abac79714c155ce328859b0e425472a88d027005a002419b836d05ee0dac010841d24b2191432f95792a22164422a9573024e4c4cab8557388aa00b4ab985791bca08dc17e82b501e604a4ab893132a462ed43cb8a6928ea2982a91d57513b95446004902705ee55e419b836d003e10741b586450cbe49646f283b905fa548c28f951105860adc37687590ba655ec07a95772aff1fac4d08db1178a17fcabec79714ad55ee6f28237000a0bf495f80f3025244e4abd8ae90c3a55b6ab68a62aaf7268c3f55139a27229e2abcc59b0e425442abbca772556296aabaca771386296c08192aaaae71f84ab8c2172adf20ac3b9556d948a2984513933313a544e653b89c314b63b7489b89dca04f08dc813913909364252ab5c29328e5557650e955d14e155a66f28ec32712337c88689a11b62250c2fd8a5314a23a9c50955678526098266fca4f143e29b45328ed519be37e29c4cec314e6297c5338a552a6e4e22ab2ca790b062932ab1d5350e86550aa9ac5831489543e5398583149144e68138309001244e432a83672a1e105c92c9519091a54d2ab0ccd72abf18841be8a16aa6b15e432a863d2a69557653c8a6b149a298caadcd4b1d4d55665398a5f14ce54dc38090a2aaaf29cc52f947514cd54d617e95350fda2684485955589c2554e500953986fa27daa9bca5f06fa2862a9aca1f14e629b49018a64a273409c184823700120bf419b836d05ee0dac010841d24b20ea432486612a5a15e42c88de5227254a498987e1024e0ad40798129141654d4a9b8a5328ea2942a9bd2f7140154d652f8a6714aa1c049fc552994e229e45358a59149a1a6c2fd8bfd19c544e62bc91389bcb379452985e714a1546611b9094a2730bf489c427581e609d43c35139aa3244e44cf9529221a553a89cd5351455409e11b90270c0e44e484f8363058651540795139a04e181c184823705fa0cdc89c8451089a164422a92592a9a54e4aa4848d0f0e54dc2905539aa721e0467b5295a52a29baa9cc2370f0e148431582c301e544e6813860706120bf419b95232a1e0ee41d483b70c7e54b41f89539091a44e4aa4d54914e229e453a8a6b149a1e5c5b08ce2aa93552494a879712fa25ec5b78b5f2a9e1fac5f28afaaa9f293c8d38a30a52b29a45169295149555265158a6f1492551629d8d7aaa7308dc3c3851d2a6f0b0c13a80f2aa5b49642b98456aa1f181c184823700120d9ca8e841724b2147c2b982c30c5203ca813c309001254b484f953707c6145c22183690772409c89cd50f0ba5409e184952d0936427c16182b72a6e00241f1836900f6008c1f887e1046e0cdc8138665021607540b280f2a04f1934a99902714e229d45358a5913b6270434d9138aa63160c52550279d86552417e90272a6203cc07a95392a89552653389bd14aa29bc89c89d6aa6f54b484f82b70fc201ec161849b061208dc17e833724b2146c2bc85912a6e0d7c011952f05fa15e4761954f2a9155464be897b179e2d7c8868ed4aa9f3b0c2bc82fd204f409c07a95391daa18048fb8a56a04f075410195391daa1fb44d089a3178a360c3cb90270e9154ce0889532aa9329cc5338a550bc21fb45fe85faaa6f198c336813901e603d4a9b95492a6e54e47618ed50c02294c5098a432a7b1bc46a25539926a2b6c5af89830f2e29a487e8a76aa5b0c24004833706da0bdc1b5801f004249641de83a92a5a1e04a9c85790a2a164422a953d2a9b20bc3ec553daa5e54ac11b802d05fa3b0c67b86652a6a04dcaa682cd01d254f49bec77b26f9553617d82b5046e043409b80f2aa730cdc18482f700120dac1b68021077254b42469259083a)))) (q (q (ReplayFast.packedGroup 6 0x56fe5da879129261e1c28e851b006e591241cc839093656fc5da94f10106591428d82b70fc20b04b23564990561dcc33156478612126c84a857905fa0cdcabd56458656002aadfc8392bc6126cadf94f10fb257fc83983b92186146c3ff85bf2c8757dc1894cdf94f2337c5395641a6f22712b1fc6011426294c5218fa314a92ff65fe95f12ac14f0e9e189d2ac7b295c5348a75143658ee530938b8d464e2a76eca5b14f2287c76e927d14c9446688c89a0ac730a144c4557baac21fb44d08db1178a55eab1ad0c30a3558beaff95e789e21342adfd5bf1072578c17e831303fe07ecb1785792c6a00b4b1b83372a5e479c6f295e6ac6f0ea4b1556359072578cadf831303fe07c4b17802d0b4a58c4b19d4f12bfe4092b18c5bd0b7e1dcab17c839093600b4b16cddf0a3558ae194838cac53260cae2562794d658963808a62ac4757443b987af105556fe41c94f1017e56fcb0ec59b2775582e1dc84f0aba30edc20e8482ab7f20e4a7880bf2bfe126c28d8417065656fa41cc83905ee582c5da961d09425742b10c12303a9587e3809274aa47296c53685e12a45587617b961ba9221484b09c0830015582eb058839176a584cb0cd4932c2f1e346ad5615842e1dcab09c30905ee56cc17e83372c263d2c017561395c2584628d960f8942002ab06caef0e69582e1828838ab8329b453995ef14ca287c49a8b2b1d4d3b46ae095ef0fda26845e287991da120e65da883905ee56cc18982f7005e58262cd9605a926146aa94ca5914d61784a94530394b628c45368a1f14f229cc52785e1260558061be94a09e9715e42c895610fda26844cf8bc517221e5c5168a5714d229d4a028a4a90730bdc5da94930a423d2c01488390f1a3874afad1f90fc120e601482f7176a524c7a5851b2bea15e40f881fb03fe00b4af582fd066e5804b028de52c0e1fb44d08db1178a1e5c52b8a69107229bab03ca77189e580ab02d4bd23cd580e52d8a6d156a29cab00c77310461692afac7ff0fb13d2e17b8bb52926148428d8f4b2be957fe01895b8abeb0bdca4985210a360c3c0148b110af200b417e83372bea19246f28a0b0fda26846d895e72bf957d617b852116220ee428d95eb105216942ee953f8146033a94aca2d14ea123c94a4f4b80522c440f881ff2bd60cdc3b986450cbe196c17e87ff17fa15e4af68a0b1e9608a43f680f513422f143cc828312ee00c46fb4ec39bca57d43f689a1133e36c45c895fd1d8654faafeca5914d620e453855fb9d861f1aafcc0292bef00b42d255f594b628c450f8a7914ca3b7493c8a4eabe71d0c53755f19892572aaf7ced514f157b65fe8de51e1a44e43cc897d12f62f3c5af87eb2a3a56145044b1186d60dbc0038b10abd70edc20e836eabd310743b955c9803e008417c54bd87520ca41b54bb5ab922ed4a5e95e32a0d579e7618a0b0fda26846d895dd8bf627faae4cbb5297a578c01781f717be577430395c8abcb28745358a63254e29c2af1c0c3017e31c2af0c38d1de5574e76195d314b1577e3e389e905ae2742aeed5c7005252f424d8009000a53c404295b9003e56fead78368a97b2ed400494bd2b7e181caeb95db005e0204061851f1bbe0fac0cf83670d2218fc328873aabb708dc0fd95d9833203caaebc30b2bab0c3401755bfa97a2ed417b95bf0186541aae9ca6b0d3629c2ae8c7e1056e1482ae7c7ed2b9b26845e295c58f2e281aadfc51f0102541e182802ea97b2ed4adf83b707720cdcae286070c7e195432894bd1bbe571c01795070186571c01780bf0a3a12343c08785277a1cec34880ed05fa09f441782830fb255147e995cb8fda1faca8786f72a69571e0ff81f70d2152f6a5e95c7018600bc5ef81f72b9308cc07955c78a3e01d40178bdf03ee03cc3c2851aab8b2ed4adf83a900120cdc1b682f72b66007ca5e80f5000a00bc04281ff0a3e1a3c2bc93bd0a421e047798de505fa282c3f689a11b6217fc4ff55c39bca2ff495595c297fb2ff453b4f4b9bca15e4ae185ff126a2d7c7a555c3a0e2296aae0c93515b62d7c4c187ed0f3229daadfc00906d60d9c303801f082e52f6a5e95b3818602fc28f54bd800a00bc5ef808503ee14843c280f2976b2ed4a5e95b3077200ac24d8005213e56e426855bdab6a56ee84189f513d227ac3a189eeab73029404255b380562ed40168233297a126c00295b30c0e56ec22684550d1e56e2aadc64f0cae556aaddc49b1d3a126c015802d04660014adcd09f010a00740d28274aab7420c4f089f513d627b44f3955b13dd56de4e989cf13ba275c6a595a2ab6b420c4f955b380562ed4a5e8009000a0da400f8085213d32b65328cad143d56c653c8a6b28ea298aad7c3b909a156ae52c95ab14e156b61108c12ab572ad453555a79d864c644d58fd513d1369e2338da6927f24fc6fc55a393a6275475389c8ab1f1e3c31c80ef0f0d562e1198ad4a97b2ed4016802b0012562c303958f07c60fc42278443089a3d1c1b383b90c7e196432883132b46174c2ea91df0ff208cc3c3848d297a569450295a7140e56a63cb897d1722277c50194d5138d569e53a89f314d6276c5318f0d0442517aad2d3d304cd30fe61f8796ab47566c3f08fe9046651f40798129140a43ac4c18ae914020ce450155a18bce1872acfc48f1455567651485e7144d549629d9524ab37) (ReplayFast.packedGroup 6 0xba61dc4232dae0dba5fec8391876153cb698bfd2c87030cb2156e1aba654bc3e28993131a36c45af87ed2bdd5b7e189882b298f07fca6356dd905a2f62b6dc9a11286560a5fecbfd1876126cb6996c506255b5e24d90c32dae0da2b6cc13f0c7133f684189ed13d227cc4f896410d4633f25fec8391876126c0168ddf17fa5b5e00396c697fb20e461d854f005a574421190f1098a5b4ca0f85590a4a0cdc1b48bfd0cb619843248de503e207dc17e882d14162f64ae582f52b7626840ea8a591b6203d42ff4bfd83e207ec0ff82fd10561dccb668bfd0f265b5ab69d68b2da55b5e31c8de4ada730ec24d88392da6001cb6ac32b2d8d5b4e61d96d189365b0ab67c1d516620bd2b66d6bd18f6578eae995e2ad9758a456d8734ad931e5c4be8b910f922822b63cbb50a455b1601580bf1bbe148ab61c7912d8325c43c356bd94ae29d449c8a6e987720e417b8c5f000e12845da8c3b2d7a148ab5fc02d06255af6b4580c32d770c4c06185532bed5aae51292d514ad5a3e49e8adb1096260c768c79718af344c5164c3b9072108c1b78c5f2bd60bdc29282fd066e5a3cb5580c3187600bc7a585910cb61924a9495d32d3530ee2bc852505fa053c32d86491416379462b8a712bfa30ec5314c57aba60bf4b4d414f8af20bf462b8a5914d629e453a952f0bc2191432f8a63138251d4768814f2555315e0f881ff005a030c2bc852505fa16942dd87732ba61f1462b9606ad5720e4b51c2f718be001c5da84a10a455a6e6f287c5132626346d88b5f2bde17eca8e87eaad1f001c5da84a10a465a2e2cd93bcabc72f3c5c887c52bf92ed605480bf010920e65da88392d465a2cae3969b06ba578cb4796aaad73189439d56ada06a0bac17682b50046105c34a569b90725a2cae396a3176a5a6c061968d2d5a5ad61ab800aad5b5a6c06188392b8e59ccb5656a9a4aa099ab45d6a92bc65a8cb4d968b2d1a20e45da96b52d6f0d5400556b5a1862c1c34756b393425ac64a18c18ad5f4aecb55cae100154ce656d9338ad535a8c41c8bb505ee56cc94496a92d565ab6a19868ead5707fc540800aad53147c1618694ad4f0fc401756a5906a1acc64d56a39072571c5da969b2d43030cb4fcee9005d5a76061802ead3720e4ae38bb525765a66b4c800b1d3b128c74e802ead3302fcb4bc00b09461472b08d6732c220d9ab4aca91005d5a4e24d851b0a3a430caff95aead17571c41c41af93ea27743cc8221035d5a2652b8a772be729d4af98a60ac2300849fa4f3f83fe1a3a41ccbb510723cfcb0887e1056e0bac17694f100460d841ad9688ac232ed441c8f3f2c220d74b0994f0ac232ed441c8f3f2c221954b3992892d155a4669491b2ad1708c43c6960f0f0d58465da88392c223cfab2acae12c8a146ab08c3092c22595417e83052d160d5cb47c00b2d1b00bc2269288ad1708c42bc83372d12128401787870b221e4cb2e879712fa25ec5b78baf2a9e29e2b44d6732c355a1e11884a106b65a163c3826f24ad4a262519288ac232b84b229610a9ab27c45348a7514de53544ec568394da287c53992a714c95a06b2f913f21061e5c4f689f313de1bc4adf513f93ea29e44e189dd2c3a44fa69bc22f1a6d59fe3cb965c968329a450d8a61137e179c380837d001e2d025a1ca77143e270c4ee8a6506fa32340078b428ce759743cb897d130625ec5e28b91116e23945748b5f0ce61fac9e1934b2366056c531534b942e26ec9a58a5c82b746cc4f5822105ae056c98c467393ea29b453c8a1f13ba299411082d70f8e179c1be861b0ce60aa2b3ec7c90a7659ee5148e5b145559e65368a791462287c5398a652506293a7f9c97d12f62e445af87ed13ea3fcc53c5665945a29a4b328a74aa3f547c53c5677891e3de2a8fca6d146229dc539951f149d59d62478c3eacdb59b44f95673882e0cac1b3567194f2298c53a8a7113b60a245b3566393d61bdc4f74b5b96b60ce2b2fc9f114ee0f3c4ec55bf92fa25ec5c88b5f0fd627d47f9ca6d14e653544ee4f3facaa20e43038bb505fa56fc189802d2926377cb2f85791e7e1f643f0852105a2029c03495ff010a001c11a87872a1a169413785bf197241cc6fe8a0b06ce1fb432c89a1133e2f1445b90e913e2276411082aa9e7f5954adf8313005a377c5da949303e207dc41c86071e7e0d741b2800b2cd63fcc1378521197201e4b31566b809a012cb31c2f503aa008a79fd65f0af25954adf8313005a377c5da94931072181c17e96630f1a1e4c13785212bfe32e479f5663acbe15e4b2a95bf062607ec41c82fd2cc6193c31e86570caa2cc4b35566f93e629e4b36c3cf13b559ae4fc96690fda268424795591216250c27095a314020df41e789e0acd329b450f8a7314ca0df424785e70dde3582b33c97d12f62e445af87c70fda5872b31d65f0af25954adf831303f607fc01682fd2cc658dc31c8f3f941647dc79f56659436292c530928314dd598e5da94931a395986024803aacbf5954adf8313005a377c5da9604acbb29dc5348a1b14c246cc1be965b9a52339ab2cc9ed0d3a27bab0eca6d0d3a29caadfd5bf2caa5872b2bc9f714023a9c50256558056377cad94f3f945a27c45348a6113b2088424785e71e7e46cab29c5e7284959464eb89d31392273c4ea92831395593e84189f4ac9b280cb25d1b31401)) (q (ReplayFast.packedGroup 6 0xbf450595f12be6295ab87c6530cbe0da2af6c583148d32065368a7314ee320453c4e9b9d363fccaf68274ad8b030cb6255ed893608c4af683630f0e1e4c33555ed846249b43324e9b90723fcc2ac842304ea132caf68607280218ec1b1854f2dba507c19b882b2e1e0bf41838b431d365c46b2e8797130625ec4728b5f175e4d2c8d99534ae1f00b4ae894c6abdb20e421183690c8a0edcb6e8ff3283e1564265854f04ea0cdc41594c72e1e0bf418395ed1d37065c74d570fa83e08ac92a940103860444b0982ccad5329a450d8a6114de29d46ae8d471d4d3a3e2cd872b1d1d552638a8690a80308acb544ff3907209d42118525066e317c63086070c7e196432896dd1fe61554011970d28021e14251954924aa4afab86d5c7032e5c2e34886952e130fc439d54018a4a5004aa45685808612e2aa4c2fd140e3c343cc897b16be4b54712540184565a127f9cc5f08460cdc7f99401091a128c28695492e0f4964005554985fa5524560970585d659c64179036a80359c4ae396b90462086ca0085771d4201ec05982cd00765c0e0cf800a9fe7108c1158bfd1fe615dab38c2fd04621e1c417826f24ae59c4b7ecac105d640dab38d549252a567c78690e912fa59c45008b6f16ce553ab6ec30904e950065609401032e0752908cd5d14092ee615f82b303a919ce3fc878684eb20e421182750c0e19ccae3921117723d1cb50c49b2d3f1e34b60521180125a846fc4bb9adba19cc13a86071072108c19b8bb90936143463086950cb21944a49819500461554b7a4bb9907248442a78bb8a42320e490896dd0ce609d4ae386070a4a0cdc63083b70c7e196432896b92dfa154cb4f96ffacc64b54b2f569fad3e5bfab5cc5090d1e115439d5211898a48425dcd6dd0ce609d430388392dfa132ca0f95c72dfe2ee432996b906255c06233934697730bf484189e713e226ac4fa89c5050e2ee2b7fcd1d04de32e2b7ec60708460cdc63086590ca25bd629296c7adca08a45fe882f2d8d5b7633988392dea5b72b7dc49b2d8139a6b748e691aa55bd628488070d1d5b8e4f88d5313b15b7641c86731bf25b725cacb950f2d37e62508df8adbb19ccae388392d8614349f8868ead8f4fac2bb568b8f0e3b1c117800a9e7f1e4468e4df9800e0fccb63467384ea20e429282fd066e19cc2838f3f06ae0d74b458df90c9e18f432b96dd0b76154c2db8bd92de95b7631e878d1a3a556ab64c9c3158a2772b5dca0d144634ac5154df9ad1609d479f835d06ae19cc06188390c0e0cdcb6e96bb000e149417e96c91bf25b8ab64c00701860bf43298df92d925be62c885bb0b725be26fcc52504522ff46fc56ddad1609d479f835d107219cc29283370c761904b7d96dd0aa65b92b7dc5071c955bbe2aa8022ad175a2c33956438d3a54da79fd6ef10723cfc2a796430ce55bbe41c86730a0e2014b605659adde59643e256f9a98e00ba79fc673107209d430384230a4a0cdc6308f470cb21944b458f3f0aa65b947f9c82f16513cfe2bc82fd1e7e3fccb33c7972cbd3cfe28385790a4a08a417e878704de098465c82d1007a3cfcb3396f7891e28bab33c2d11aaa599c4c68b5f0fda1e5c53b56d59a2628ba339c8390ce6001c25096d4adeb59bcb3196f51a2623ec6dd8b5f1656264c87696ef02b627b2b7aca6d14e65bce2478db6ade30a3c9964e259452389451856e3acba31f4b7195972ddf354c4eb8d5d13a95b76b2f913f2dc60f3c96a89caad0328b44f88a6914c227642478d130bce08848924df9acba014c6fc5597a5aa28ba712d1b3144d37e665c826705061e644be897b17222d7c6aa8a6b14c646cc53c4bfd816602d4133467384ea20e45fe854f098a156471286731bf218f41b196dd2ab537e62ac854f09960d8c303852505fa5a0433596eb2b2e37e2b75c28d19715a0632085590a9e0bf4b4096d18936392a339ce2510722ff413a86070ca618ec3278672ad93420c4f689eb13e226ac4fa89c50e020a1c5b246738ab20d8c26582fd066e597433985590a4a08a413382d12d913896b688bfc9bf329a453a8a4b1436298453794d51c4a37e2876d5a313ad3f965358a1d14c63a9c5384bfd84ea181c41c842305fa31849088f47076e18fc32c865117fa3f942a990ecadcb597c84196e393c656546bd50ed905e2ca450590ed2b953f962118fe5016615dcb4fc8290bb602ec9e9518581e6002a7f2c42305fa0cdc7f285552309598e4f18a31079e272aacbd6710f2e25f4adf8b9124261f146a996632c39461641491850bb53f962bb9597016a334a5fec4231e8e149419b879117fa5b0247ec8fd1a252ff62468bfd140d3cfe79f8a2f1af629d279fc7c9132636ec25b89f897fb35ec4fc427590722ff413a80c30a123cfc7f2943315013f965fe883904ea142479f80c32d3e507cb7184cb0a16141c7f256df81865a8e2cd802ead3f317c004969e84eb2ff441c842321e230ec1db96a30936132ca0f83552dca09d4b6f96b9805600a4b758233200e5ae43c356dfadbe07fc18956e3832a3a6e74d802eadbf571cb714275a83e15642a7849b0cb6197cb6f96eb032a08cc13a81112ddb420c4ef56eb817e3f967f2800aadcb20e45fe8c3b076e108c87896e49cd339a415456e985ae271ab73c03b00155b96188830f2da65b8e747802eadaf177c49c56d38e56) (q (ReplayFast.packedGroup 6 0x5dbe84189f113ea5db67868d98aed75cbcbb357698b063662bb3ca072ecb1e5c4bd8b5f2ec7282cbb0cca113f95d5619b97470b2a5d54bafd08313e227a4b2089eb1e1a1e645778b50aebb3044ba883b92e9e1344ba983f106be50b434894672eb25d6e0c8802eaeb3008cbabc04b00155d56027804d2e8b5d1401157538a365cd42905751a18619a4389868eae9f0db417b801f0042146cba6c5211dae5d2e00293f4ae93384c14057478a3a29ec0189745a00e002aba1d5ff04cd5d068b98280ae77034405b5721809a002a99cca63190e287286dcaad21b530460a783372e4230443c087850936128c62f836d06d657ac17b83b90c8a197c99c87d91046282cb9d81292e7f1e14b9ec78105015ceeb9d8a69149629842c19474ae771e5c4c18ae9140657be66b8a00a673008400f95ef267215e4b9d827aabdf147c042802b005202e439e85d52ae1304660897192e5a57bc32297212e73282cb998a06ae6f53c48399735818257fab99c5792e571e5c834d06912f558ce50196258e022802af7cc112e325cb40a790c306d2148400f87e11dae37f401880371dbb49b4334828d2dd633f60b0827698235c84b958cfd1dba0ee4322865f066e4ce42bc95ef14ae29a453a8a610e6a1c0460855efae2e1654b1983372e2e16542c893391bbe0db42908021003e15e476b95ff000a0484af74bc78fd22f1c13b55efab925cd414182691e192f1e4d08283178d57364be897b179e2d7c39a96250fd14ce653b95ef2672270a76ed7212e5633f4b8b814f06d2007c01085911bbe16542bc83372e6619a42908ed7005e0014109813b034e08043768edd2b9a1fa2684cb5f1a115cce3c985211b4a46440174cfdae565c840a79733076e191432f8579066e5cdcb9c8cfd2e775cec5034cfd92e233f44bc800b04ee039c13284cb009e3b5ca78573b85065cd63cc897d12f62f3c5af87e92a3a5cd45015739866e5582b9bcc5f06da0bdc29080210182169401684552ae15cce2bc833721860da41b59561003e0ff49fb8ed72e6619a43c98eb919f95cd6380873514c55cce323963d1bca1e5c4be897b178a2f3c5af87ed0fd2547495585fb037a589c39a89ed14ba291c3a28e091ebd5cc652d8a6d14f257bc5428c84ae5f0ee41db85d2ae575cacb8b972d8a365c5417b572ba6d2281cb8a85252e4d5ca686183690846146ab93c7972e4b25f4b91cb912d0e2822b90c14f2d861e048cb941929265c7e3c287812e3b0504140571b8206276ab8cc55918bd5c5e2a78c5eae2b146cb49802b1bbd5c4e6d88bc50e6a5642b88ca57144a546496a56f995b658a2b79c7f71c395b866d28786ad0f27fc6428a02907320e437b86f114b920e652f870114cd09d669589f6829f09d441c814f1fe71284b0b4bb98b22115a41cc14f04ea20e42118c811fe65a1c303863d0cae3d1c24d941f17725c32b43cff31072108c0a78c8104ea43c41b68369283e0edc32496872e195aae1f8969b860e541a606cc0d00155a1e185830d28673a3c0174ff39072108c0a782751fe6181c7a394298936585a5dcc30b0f12086c5dc87869fe720e4211814f190209d4292833706da0da42a785590c920c246f295d305fa578c4cf95cb2d3629e2640c64f0cb60da20a7c2751072108c64084a106560ca4a1996c5029e181c1ab8ff31582154c17590372dba00bca14848b105e41c43fe8456a853320413a9433029e181c41c8ff315820bac2a9835d06ae149417e83370ca618ec67796872cba3c34b8894289fe732040a7827528663fcc18496aaadbb07dc0f881d4ad7b28b45348a6f2de629d2b55c4a106ae0bf474d965d2d061e5cb54c97b16be5932b51ca030d3a28127f9c14f0c0e09d464084a128665b14194832b1072108cb51855500465be4250852305860adc0ea876b1fe55a8e0a78839084609d4640943306ba00242bb801d00f602d4831c3050462418aaf9c523015215da0a7c27519021284a1996c506520cac41c84230a4a0bf419b814f2d46153c2ac83552ba6122c33195f32dc25584ae7879712fa160c5c887c5149950ce19584a10d2a571c54082c30a46030ca1956a39072053c29283372c8f5a3cb238a2514562ad45145647ad1e5aac96a8a69156a29baaf9c30b005e166c3978456ab9f295c53485e12d794f562fd8adb179e26544b2874914e23214533507186165a8a0a7cc81065609d441c814f283e531c41c814f283e32041aa95cf0cd2085419b827506561564250830905fa08c4b2395610a4641c416182b727a9573e13a8c812b87128474dc23124d9053e640832b04ea20e40a78ac11d36531e0cb86949d37053c13a88391582157c211836f0cbe57ac640832906560cdc1758e9b09420c140038307046200bc17e87db0f0e1d6413784570af2014c13195cf2a45053e41c842306de191413a8c8106560ca4af58e9b09420bf419b814f26d2148c2aa808105860adc0118aa91fe603d4ae1542991fa28c27f9d49b03aa531c3ae8f4b88ae00ba0a7c27519020cac19495eb1d3620e4211836f066e030c0a795c728522a020a7c0c305fa3d2c0a7802e9d370c2c186802f0b361c8422b4c8184ea20e4211852505fa3fcc2a78559283e5b7474d970f2be60d8c320970d2d5257c464055f390723fccb6e84231d365c3c1b4864d2be5355e52d8a731aae29e2af9c5590a9e) (ReplayFast.packedGroup 6 0x549ca9591ef2afa1f843ec969305a216fc2bc8591204a00f4ba980b107d6430c0118fe9077a072c0e781c52c161994a0186ed1e7a05d41418a071b3206bab05cd572e3255f4a93952b2d261f642df90252ea60fac2c897acaafb549cabe8d56aa57549c6ab9719182254ac33183b92afa1f841af90730fb25a4c7f480b1105e0bcc3fd9776aafb5c641b682f7003e0084290974b010954aea938d572e3230440a78e912a5655f43369693075254cc2d255279aae5c64608814f2e5a549c2c88ddf0a42588c1b6802f2c16007c01086650fc20bccb70c28d299d588eb9b85bf0fb1582eb11836caa4f355cb8c972d1822549c33183b92e6e0db417b801f0a42553404296f30fb1549ea938d572e323044aa655279aae5c64b96859b1bbe1484ba995272c1641caa93c78f06da007cb704d57829e549c6ab849b06da0bdc010869527ea5ee6076973eaeff1654bbf57558b3a5c5ebaa851ea4ff14ec522507b810a519c22a851e9aaf355cb8b907b0b2a5ca428e83b9076e36a283dcc112a4e355c8f7814f24fe15e42c897b90cc60ee40179717066e5eec17b802f2d121344bde86ed03fa41ec8f48798af7b5eec1f596a70d220644bac57bb8d1e07e434a57b9aa4e355c93f859118225c5ca95957d0cda0ee41af97ad805e1ca4b53869103225d64268527f9aae5c5c28d969305ed47beb8b85932e52146c28e83b9076e0bdc2ea80b92d25355ea938c11066e47bcabe927f2d121e5c4be8bcf2f26355a83dc97d12f62f3c5af87e91aaf296c83d8d56ae9b0644bd9800aa4ff3044a9391ef2afa198c93f83a9076e3a3cba6859d2f5a5edea0f97b58a1200bcbd8c72d1e0d5eb6608952723de55f433183b907520edc747927f0b3a5d341af84d12f5a5ec401157b3826a03cabd8c14f005e1cb410781912f5f04ec10057ad809600bc39697a5ad4e002aba6cc5f06da0bdc00f80212e995e865178b9f13b549fe608952723de55f4bd2866326d20d7c1dc97470a4a132ca0f97ad2d125e845388a63149a29e437b927eaf5b045cb7557ab821603cabd4c0290e765d72ba3c51b07e21344b4997472f4f00a439d57a59822053cbd1c79129715e863cb897d17225e7c7588d9513d15e7e4f78d5313ad5e76396979b83221a42bccc07f00155d163569318aafb1934748952b21860da4b94868f27ee1ca4060802ea3df549c608814f066e19b433283a92a5655f4265941f23de54cebcd8e3ea3df1994bcc9533001608bc75c86250d2207148f74e3f8f1e38faabed527182219b433283b9075254ac1af814f066e55f4bcd979909a25a2c026804f0c4a5d12bcdce91239a16743fd91e50d2207d40175799acde420cb2f89e9135659044e293730c020a1c5ac557daa4e1474608866d0cca0ee4a95814f09a200c49cf552b9d22317c1b682f700421a541ce946727e9549e608814f066e574ca95849b0946317c1b6836b2bd60bdc00f83b92a4e19346f295a72efe15e42c9957caeff147c2ea80b90109569eae9977eaa4f128c24d8785091a1994ad395270b2a1644017949302865cfaa93d5d32a4d569eae9851f010a02e42ea9527a52a591c3cb897d179e2dbc5c895ab0f8e5464ad382d11d9e299c514952713a95e5ea69802eaf1b27b498c89d4abbf574c3cb897d179e2e44ad585fb2bbd5d7e398813d0c715c5640897830a355496ae9833705ee146c2c992952c8e1e5c4be8bcf2b5654642fd8ecf0ef2299c5149525148d54ae608814f066e5d7cbc6952b2e2a53c4bc280c107720da43319623803e588abcac11704c14e6641493990bb15e4e50089ff2f232824bc7c74314095e0698c89ceaa575e0419b836d06d657ac17b801f0772193428d952b2aa320a45b6552b8af254aca978de5252a5b343cb853b2aa22922abed60710721fa44d08db1178a17ecabe5781866e5e04bc6c52508460da4326978b9bca5b32bc0d7812e2a5dec2c983b92832198c39897898f1e5e1e418880aaf03574c19b8c5f06d60bdc326851b1bca164cbbfd2952d9a1e5c4be8bcf2bfa17eca8c575f98220cdc33683b92efe5d7cbc285250996507cb8b9781210659bc4f489ed13de178449c57818cca54cc00587931d7154ce116953302225e02bc2d71529e25cd42685783889e377abc0c1c504cd5dfe60886652efb1e3cb60577bae2a53c4268859d2bfd5d7e3328c5f06da0bdc00f8521073a588e6d2926c98233044b1197192ef65d7cb878417073a50aabbdc49b25c60bdc766575f98225d441dc96232e324b8c3f087592ebe0d7c8398fe901625de61799777838a500abafc2f70d1d588e60883372c461e1424d84a318be0db41b582f70042191432f868f0d2a3b349fa87150e2e03a4a33975f2eeb1654b97575faebe5dbe00f95c9257d5dae16b82aead4f519c3485623ad86304419b96230846317c265941f2e2e0da4b8783b70c8a5a9cbb586ed2ede1444346975f2d165dd43c196e6aeeb08b408880f304e20992bb7d771001601fc29185792ede5dce117803aaee3065434a576b90565d3e75a8772ad4f20aca17877303820844b538692ac475b0c608974f2e1e197c00f8021082e0dacb9485212ea60e7476b8005285e1a4c0d084d1005a084cb189622aebb01d403f9744aeab01fc14080ed00155d3eb618c112ea219141dc974f06be1344bae97550dda1d64bb585952ecd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5fa2bf6c78107395fae4f989e70a76278aaa2d7672a895fa6014802100561cf4ab885950a3e02e4bf3c4ef0ba9564e96d802b1bbe1a340d7814f2b265f5624d839caf7b260c4728fe6aeeb54c453b561192f62d7cb088a0aad075a0c53b5767891e28c2b08ca030de25d8aac9c02b1bbe00a430396110cb2564c00584a3073958464b8802b1bbe00a430383372c2219acac98793001601fc28f827b0b2a0a0cbea9294ac2320a419b9775285b5f4c94a52db835e584424d919f0d1a4b6c30397672f7a5744a16882b2fcd5ef624d919f285a1a44b5397e918e25fac26897bd005d5fae2df85bd2fcd5fa68f7975b1df15d9e0d796110936467c1b2868d25b65f74ae897dd10565d9cbf3d4eb0d215d9e3769766afcb32844f357dd8b2a31c4bae80b90eb21d6c2ec5611835e4b6c328814f2ce65844347869501da1c5ca3380f12e7b5cf41ce57d78b2a147c05c85d8a33f0fc48cf52dba5b65f5c9a3c14f2fb94b6e96d97d70d1a06bc19b907b06ca13c49a3519d87e24672bd4c58313cd4d1e24d84d12ea60fc4bd48c710af25f9450d8a4b14c229dc53784670dee4d1abf2c79712f62d7cbf1ca0b2fc33dfc3f457a9af5257fa96dd7d7029e4b6cbeec7932df6246cb0852db8d1a20a4beb92db035e181c335907b09360d94ba697d9090a5f7426497df0b8200bcbdd8517016e008c0c8820f03a95f7e4148c710bb2028c9cc57dd89a24f4c2ee531d84524c72bebd2db0d1a06bc303833707720edc1b1863f0cb25f74b76822904c20a0cbeb57dd905217742e985950b225694b31966f12e2597c96a85431e1a123c2bc879712fa25ec5e88c2509c230fca93803d2fbe27d4b7497dcafbf15e46cc86ed0d1e5a9c28985172dcd5f764fa8a6513ba270c1bf9064ab4b08a4ad2507bace60d9cb08868f0d2a5eec00f800520f600ac39d57db814e3692becd74d0b2a5ea428e574d87e2164428d545d80f200ea8c2c6911e7a461296dc1af2b920bd496d863f1c96126c1b352db85ea08a4ae4868d035e181ca2e97d906ce19ac24d96eb2ea602c402683f105f20714ba692daafb30cdc1b18a072fa75f4c3cb57d7940e5f563d097d392fa2dbcbe7c9f91412469c4fe545d85ea57243468829035e181ca2e83670cd6126cb7584c92ea602c41f8848516d951761dc83b70bba41e60568b6c92df3cf413b468d835e053c34687e119d641e44b7945d2f9d426652e8a1718ca4262be8c51d0a42166c6ef57cf8f221e1c11982352c8a47e4290496fa0f21a343ec8a912f9e16743fb87fb0f0e5a9c4b757cfa0f21a343f087d90a3a146c053841700460714a0197778fea5b02abeca451832284283cc68d0fc2053c3c084a32afa41e48fc97772e2f2044bc1851ea0f31e040a7919b20f21a3c2898810aafb06bc346849b0f0a1e04675814f0b3a517471f97170f021f840a7865906c23fa4abe57cb8442240aabec029052a3d0282eca23173e273a346c1af0c0e053c279957d005216748a8945d0cde38fcb6187810f0a126c251880d1022002c37680d510625f2c1dc83b70cb20d842ea821b0d1a03340798023025206ac0ea827b05a20a0c5048a0713be1e5c4c18ae912fa22dc5c8898f0f92104482e8a010c3a18843bd8381055e0aac0c581e31fe9062e15782ab03c6062a82ec09520b91a3634681950a3e01d401157cda34e278c16b90df13c6289c4d88d5326320dfc145841120c95f2e0a79717ace65c5c34a57c588ce0df48d38b71073532ce50d8a4b14c229bc233837d19661882b96c37d0c4158be4e591a7139d51762ce80290056181c6ef851b0f021e1424d84a31022002c39b863f0c520d9c079802128b945462ce802b029e465c3c091510a3a105c6ef87152eb955f60a7972d093655f42c9962f0f225f12be4c02f00f25f1ebce8022af8b126c54888112f831cb4017562f8b261e44b8a557d8f2255f4b17814f10622034405872d283155f6b96849b2c5e2a44ae881af0c0e1c5434897c12afa31c43fb94eaaafb1c54b5391ef2afa3be2be0d6fb2e5958be0d7972d06c6126cb1794f0af7f321c4f5572d829e5cb42c997bf0f021e1425188112f82147cbe1c44f28255f06042801f01460d9c1dc83b70ba95efeb9685930a361474b3983b9076e5eb6a9f85d4ae5b053cb6184a32e5a5dde2cd975580165c7c017574b944e321c5065737949628b429d9680ae5b1e04406919710615bce52383391489582e3c28ef5292555f6bce802ea3df01e40054da9808630fa6abc0b100753046bdd802e835f30446ab9719035e126c25187d906da0dacaf582f7003e0ee46d4977f105e36a46ab81af09360bdc8f786952e321e143c0814f2ea954aea618106aa4f30fc04f8d7aa3df355cb8c81af0946126caf582f706da007c1b583b91b525dfc005878118225534014802b029e1674408891b0e6d36a66ab81af09360bdcb8c84a306da007c042851f297a1f843c287811822053c6d485911bfa47bc5c68664a3df128c3c083bd20f33cf4b9f4da99aae5c643ec8c11105e355c0d7849b05ee5c64251836d003e021428f87d9297a1e143c08c11029e166c3fd83bd255a19921dec02f1de6002a0d7cd572e3230440d7839d21860ee41db87d9077a20bc2ca8da90a390ef66ab9719035e0e7417b90c3077241cc0158ddf07d61f847f4859d20f106be6ab97191822) (ReplayFast.packedGroup 6 0x268c6d88b911b0658fc07a8e2d04c13e8e7d18a52aac7337caae93892ac655a2c09c49b2ea61342c08c74313d1603e1e789d0b003430cba955bd835e5a8483d8901035e0dac32d86610c925f14ade81af20f60dac1dc836d003e0bdcaf58c5f029e1e34c00914104f560360a78894a0f706bc83d980d09361564a7687e106ca54343d78fe909a202c40198050b01b41ec0d786550c0e053c7a38c61003e00843f0889505e559a6b348a308f571e0c3d58264a0f741ecb5081aeb017126cba994f11bbe602601595feb00b1ec413d57c5829e22540d7507b835e195431e864f0c0e24040a78f4718c241ecbe24d21818e3482c00c7b116d95f1620e86552ce63184303801f22825724be290952282193c31e85730caa1e04251955b071e2ee4c00977f2ea95f168a092bf04ce128cba94901835e1e24be289010c7a1924861836906d6007c211849b22821e1abe2c1af1026378c3ec87db0846317c56081cf1e8d5dbe405859d0b362476391802e920306bc3c496fb029e06bc19b890118be0db41b582f70cb61984be2891d2daf5dbc5128a2f144e5b5c515576faede296453189c113b6177c0818dd7891e375abb7d3972a71247600f914100421e243c384a32ede0484073891caf8b1a34b68c9f913fa14ec5044901866e053c0d7868d0c9e19543c48c612ce6181c7a3801f22821e1c251976f2e92123401096d112015d264f089f313ce27ac4f197c513dd240648084b12e9124064808dbb11ca264ca9c8d80ada306bc0a7868d2da25faac01d27f144d5b460d786071e8e007c0a7864f0caa3184b3991410f121e1c251976f091a0084b689748b0031ed413d5749941a289c51589cb06fa08849b38a292e921a52bbeca710a76292293fd27f14c55b46346833713fa14ec6c088e116de5e828a0c7850a420e746d2468d8f12206c8a041af8d1a06bc19b8a070ab21494bf4483385de20ca0d7ca072efa06bcc01868d0c7e318431d86410a4a5b44c00577d835e600c346863f18c2126cbbe58038d1a06bc30398030ca231842659805140d601e66b8a68b00b14943cb897d17222824a9c8d5519a5600e503868d0a4a06bc303833730063184335854f0f2e25f44c18b9111ca36046aa931d2a71600e292833706c65fa2c00cf0d0f3225f45c895392cdd5fa696a89f8952f28445228a47136a273c2f38a96ac47298c50e8c1b14d536065318a71149a360450e55398f9241e6b7489de9fa324647f24b8d9fa2264a48cd6a30f8920ce3c882291a3a128c95f468d835e1a3483c87d9106618ec41781af10661a3483c87e12a721f04bf4863b066e0d9c1fe8dfd140e277c72584f30b52282c246879712f62d7c50289f713f24b540759103106a549c48c854a9067281c3468833035e41e43ec87e12a722e34b1183651fd220bc3298f0d2c9e420c3cc97d993da27844f5933f93061c042f3933eac4754e419b931f1ef3280c7bc848f13f13de64fe8a011ef227da98fca65143e293c518879712f630944c188e52ece4b541be931ea68f1e043c292ac971b1a3441981af20f21f643f09539029e208c3358b8d0936588c28d83cd14161e5c4be898312f6252c5748b5f140660045004b8d8c0e59cc1b38dfd04525bacba98781171920ce41981af0d1a41e43f09539268d20ce0d7868d20f21f84a9c814f3006194c83d8365140e282c41989dea4d3009c2f592689067126c3ec87e1105e5f64500849b0f2e3fa48cf814b05a225f44c1897b17a22ba45af97e10af21474053802f299e008c0c882830356500c37689f7138e30644198dd8b0071f643f095390c0e19ac3ac88231d9a1a4420b9673038a3fa424d8ef9014e147450390e9130625ec5748c25210627844d589eb13ea15e464390e721020df43bc870b217954e619b83630cb20d843288fe92cbe598c5058f0d0f3225f45b792db173e271296dc3cf138d41e634681af20f24b6ca9c4f798b063de254bc287152d54e619b86510c76194ca9c48c38e02179c6738cd70fd2079c21d885b11860c0460c89af02662722a9cca0b140e1e5c4c188e515d24d2c500953919cd60066738cd70e02179c8d9868503ce03747fd57f58a3e5fd404257ffaff655d43cb8a692ffb286cb3b8a2caff725f44bd8b6f16be1fa4bfc870114c6289c8d38a44aff329ac52391a714515fde4f889bf2cba04cc4ec57f58946146aad2c9f514ee29b453289c32ece2774110828728bd49ee5328a31143e5d9c25a927b11f5564eb3e8e5b149147a634e8748a2474f4c2eb5079835e053c34692db2b2641e4ad2864123d20d9489157df93da335c4f55123ad0620e4503849b0f2e25ec5af97630fd215e4bef91230a3547a6b398367083a5a0c41c838f0ae6281c698857908ae5fcc28d8579005e366409d91e8afe7128cbaa57f193de0f3c4eb57ef93da0f3c4ea55a5829e1a3496d959320f2569433597e9893658463c996c0a7a34f444eb55a5866e20a4ad292950f2e25f4b088b6f14e228ac8d38a48ab4b0d9c20e866b2b4a00bc2c88e98ab4b246c3c98147001608d414050798d1a564c96d81af0c0e0cdc1dc83b706c618fc32c8829285a174c2ee8579141620e43f489a1178a599c83c95a4afab05040175593835e564c329863b0d1a4b6c0158ddf0ca25f54bf44cad94ee29b453287970bce260c5748cacafd300ac6ef8367083a)) (q (ReplayFast.packedGroup 6 0x289a1d4c49b035e0d84a24860702ca06bc0a783a9076e19445ad84a300161e1419b8edd2a8a55b47209259252a542c3cb85792ff5542e28f952d259b0204c0d4e41866e55143c283cd0a3239041678f0103024a5441c879712fa280c4a585e70d093b763c287811dba144c28a925905925d1c1674edd8f0252e25adc4a3001619441b086590f0a181c0b281af029e2d6c76e85910b2a58fa76ec3b7035e542c2e94b5b8f0a1e042c988110dda390492c851f00f6008c0c982c701e60b440948edd14ea298c5388a6b16b61e5a76eca071e1a1e644be898317222ba45018e5b2b42297a720c7852f06146426fc19f059d05960d7814f0456137c0b284230996507c92a8e4128011e8e50b8a5d13764b349a54165b01a137c24d8165077206bc26487a30456053c76e557993fe1a8c50147a38c0e0d94a004165835e137c24d8e9b09be126c268804d001606bc26f849b029e4c4c268804f009a60743d19717082e146c1af80150cd20e7420e981504560434c19957908aa059413081732c910596334825b2c92059413b571784565c5a3d1d8150456181c1b28ef924aa1e8ac0ac22b302a60bac0ec14f035e137cc0e849b045649b2c0ec49b09a260740269831305a430c33480152e520e742c8800b306708ac086802f033204d410982c704b605d2c16c49b09a20134027822b305960c6c0e804d009e08acc17c663305b0d7cb8b581d809a013cc0ac22b06ca5c5e92a80230f470b1c0c9800a89bf06bc115814f09be108c62f92550c0e2efc1338bfd0106014a26fc4df07720dac30381af029e1e8c944822b2e2e1ed46fb571789be0ee4277545994ea29e4531933f94d6287499f879689bf06bc0a787a325124c4c19b945906da0dac00f84df0cb6192400592592e2e0b446f295d313fe17ec56d89952bf62822b8bc22b058e03a495f57118a7628a2ad3c0810b3a5c5a8a8c21d0282080226fd45906d606bc0a787a325124c4c19b91510c8a137c00592592a2327fc94a95a70f2e17844be8b6f2ff150ae015802901025fb439c82cf01da18e226fd45906d64544322836d004206bc989814f0f464a24c12942b09be1934322821d10525cbc2c8800b045600bc0a1819904020b3c31285150f0d137e26f9524a85706bc0a787a3303d4546a2c81af2bd60dac0a787a32856544432f91512e212a1639a8a8519815c46989833725120db400592590042007cc0e931324b2605441583372a8e4a24115982d2e224afac16c02f2bb23bd40f78772ae230b4492c9561005a55c43768a092e265c444d08ca1148d605601580290e7a55c28a8d459029e06bc3d1833726264a24a159511001649646f2957922a260ac07a9814b057551c2ff92ab2d1e28b453a853b14956056017822b30595c46b8989931981551eb888a58aa2350aca2c81af2626053c3d19289066e002c92c8de52b4d50aea2c836d004206bc98995eb06d6053c3d18337304a605432f95112856551cc0ecde5251208ac07a812125d203a416382d104b260ac50585ff126a2b6c5af8995303a146c2bc87e914061c046608a62b03b1e0413c5547835e053c3d1945906da6054af5801f297a6094944822b2a8e146c2c8981cb05b0504aec5547a51208ac95f954700155f5697d889eaa8f08acaa398250a3e174c15e875901e62ee4bea582b9bca295c52889b714b6002c52980d50f2e260c574870530533fec6735815835e053c3d1982528b20db400f94bd2bd64a241158665302a002c92c810d0ae62ee4bdc58258102165428f57b9abb204d40175459829e2254a2c5747857a0664b8b9027282d554652f8a2714ba547e93f8db69a8f351c72d54598c0e06bc0a787a3262608acaa88fe10c7e0d9c20e94593042609411587a328b2547c74d822b2926551e28a97b9059d547e31f951f2512181c1b3801f083a08ac19b851b0a3e1234a498081252a1e5c4be897b16de2d7cbfc98273052115c31680f3057a099c01e9747187e1bc4aa35829845618a407982bd257d609e30396372fa5609634792590c4a608ea498786b043181c7f08829035e4a242e997d70b2258dcbe98e9aabb3576401757d38f020ef4b05802ea8b31e3c56584df106239ac40694590e5e505a26fc78f0b26137c28f93d72f8b02040175551835e053c3d1931304560cdcaa8865130325f14c0f95452ffe5f4cbba581fa5125c1abe2c1af0456053c3d195512512181c3288367003e1074be285910b2a6076005981b805e06640a080f2b03345443288367083a181c0d79289029e60643c3851b1002166c3fb800b0ee653ac01781ef01e560663c09493232e166cb1fc51515fa00baa88c5932a21564e38a9500aaa306bc9898607029e1e8c944822b066e58fc1b3801f083a4afc16895932aa25c1cb32951f2aba5ffc3cb950f12fa2dbc5c88e5b2ff1605e34797bb0e75564e0d7814f0f464a24989963f0c0e08ac1b3801f257e0b4420e8337302e5c1cb32879712fa260c5b78b9111ca5fe4ac98d80b02f053c3d198158b265f1628f85d50102033aba3ca6f187e28aab1fc60706c24954a008bbf2b7b01ec02947a38456105c17b92550c0e0b1c5df9401010629ec0c99644835f06bc480907b2b7a5c643ec87e10f461ebc3d8881f10425f146fe836d06d2126c83997850cc2192405897470046168c803956992e2497a716c9a1133e) (q (ReplayFast.packedGroup 6 0x146c28e82f700f6198c1dc800500a21342af7c7912f2d55be5348a75150a295a5d2ccb5075206bc0b283370c0e58fc11b8ba50ca61944b3c956f0fc20b4417582ed1df25cf4b3985790a420af40798b4382522d0c5a0879712fa260c5b788e5269651d4acc832113a555be65a86072c7e2e9432996790ca206bc1d4823702ca053caf78fc70a420e74ba38193058e072cc0d844708aa1644ab7574780f60cdc77c82372fa65764ba38e48afa715e42c897b9affe5512ba3c579046e0af40798129303632b42c897feabdf08dcb9e90990252281c6568a031e1a1e644c18ae92bdd59e60d783a92cf12e960d783a92c7e08dc3038cb502ca5c5c5d2954d0fc20bacb9e85910b2a606a5d2c2370c0e0cdc5d286592e365cf42bc8fc70a420e7403d802306ca5154aec85912ffe5a0ab9ec51b0a3a105c03d8022ae3708dca2a9098974b181c335836306c22e942bc8a0b10725db45034ba58cd608dc19b851d00f6008c84c81291052282cb9788392ada4a545018ba50f2d5c5e0d783a92c7e59e611b8ad4a53b4a7442c563f835e0ea4b2a8fc72c35569e9178022aaa30204167554b8c8a191cba8552d84721e1aa8fc79308a233daa85cd0b0de2391aa5ec45108aa18e29f0c2372bb2050c017522f85d61f8284cc19301e532d60d783a91d352c2611b800a875306bc24d84a316120bdcb8383a90f0a1e040a7922f09360ea45ad8cb516120db4010816506d61984093865b003e52f417b95eb09461e140d7814f00160bec16480812a5932d61d4849b16120dac330865b06da008400f8b5b035e05940a78cb5024e128c3c287812132002a584c49b0752128c0d786552ce65c1c1d487850f02053c584922fb00a1f62584c3a90936181c7a3841d0042007c5ad8655071e59cc32781af02ca053c19b94912a3e15cc24d8785091a552cb3c955d107255449f0922f2a160204164851f059e0b442bc8181161255629f0ca1714ce4f84523550baa5a0b44246849b2aba59e441c8785245e542c2bc85152ab20b3c0c08b08aa5b1e141648e490a2a54b4aec554b8f0a60945dc981aaa3f193c30387850f02426684c87b105f639249984b71a6962dc4bfc4b098d3a2c2472d543b9b02303c7f2522fab3a179c52f951f14c5426640688630b363bd439b4b5b8c7a19241b543a98946126c3c281af02ca053c1d4836d06d657ac17b94bd004242643ec8b5b0cbe1d64093800b2876020416780ed2e793f760818fdd0e0248bc710543b8f0a1e04a1d84570a2a4bbaa1dc78530352d6e0d7849b07520bdc251970716b60ea433281af2132126ca5e82f72bd6128c0b2814f001650ecaa68573304a2ee4659802f164205aca99c161040150ee3c0878509460ea45ad81af2132002c33287e109360bdc0a79747287603cca7cc16f266150ee09b8664a133126c1d482f7094606bcb83814f035e0ea45ad909909360db4010816506d6197c09383b9003e52f417b95eb091a0cdca48963f1bca551cc15942b2b0a24d449e88a710965fe4b17823f150950aeb8d89c0a1332d6c24d83a906d60ee4a5e82f72bd6128c0b281af029e0cdc332909900165c1c2b99511304a2ee40178cb3033204d494bc16b0401426624d82f709465c1c3c0849b06da008400f83372b4e52446f2849b213232cc2cd8a072ba6544c94b9546a1331e1459082fb058d2d6e24d83a906da0084a5e82f72bd60dac0d781650c8a193409390990fc22d6caa698250946002cbe98591287542661d4849b06da00840b2836b0c9a049c32283b9297a0bdcaf584a3035e053c19b90992e0e128c3c2800b28565f4c24d95110b22552a84cc3a916b7059424d836d00420dac3268127297a0bdc25181af029e54cc5ad800a87530ea41dc849b09dd0ea6251800b0752426424d863f06ce1074b39863b0c0e06bc0a7833724b22d6cc1094f8aa375df4515543ba8761e1428f8457057a546aa1dc7850c52115407982bd0a3d2d6e3c287812b4e2d6c724943b2bb153e624d942ca133128c00581af0fc2126c31f8367083a59cc31d860709461e140a7925916b65534c1298270b22147c15e80f30c5a18a45dc4b5b8f0a1e04ba382cf01e6145431488108753181c25183a916b6426400581af093659cc1b3841d0042007c1c78165029e53e4b1fc2fb304a1e141648e490a2a57642e98759177153e624d9673035e4964c12816506ce1074010801f071e1e140a7866b19662ee437682fb058e0604b1f8a75143629845378a690bce3a9c34e94f8ac87252c33f563f8f2e25f44c1894b15d23f945018a010bce186cb21867ea133128c005849b02ca2d6c1d49673091a06bc19b92591dba194c84c95452ada5ffcbba879712fa25ec5b78b5f2ff24b363808a9799422a5a84cc49b075259cc3c298189dbb59943cb897d13062dbc47297f91b023b745138a2b254e283276ec79712fa2dbc6bd91a72efa49fc9538a1096b7126c1d48367083a0e3cb398607094606bc5ad923b23be609433597070ae62ee4720c00b19671e14bdc4b5b8946002c24d81af0fb205941d48367083a59cc30387850f02053c5ad86530eb232cc28a82cf01da0a5413c4cb3871e1e1428f845725992d6e24d9673035e49643f082d102ca1e143c0814f066e5534ba382cf01e6145409488110dda32cc3cb897d13062dbc4728ae920ba43b484c95a10642) (ReplayFast.packedGroup 6 0x2d0e1d484a10656148403d8c111682164c1ce859b005e5744194814f0e462d0c3c790b896873b742bc83371bca2d0cc1580f52a220d4cab08a75145e1e5c247897b184a4ce2ab0d5472ac229a45308a1b145a57a452555618f2e583454d55118e46008c0c7951096873b74391835506b219a45a180229dbb0ca419b860706ae0d741ad8023031e558476e8acb0f1e1cc415d86392adf07bc0ea4edda52a1e5c4be8b6f2ff22e4476e866b2876567c1078e5b05a20752ab0c18f0c0e1c8ca88c2110ee607543fb82bb0f0d2d061d495c316814ace92a82c6a27329a452b8a6f1ec23b3a895ca2b2a364b525a0cb4107520cac6088579066e44acb448c4713425d1cb03512b87520cac6088b410ae61284290807b073a053c19b835706ba0d6c33597d3004600bc5a1c20f031e5eba5a0c3a906563044250839d0a422d04ae187690eb201ec2bc814f066e44ac16882bd168655bcbff913924aa0d4c1ac97d3005e2a6c100962502522a14ad85139866e0b443b48759029e55bc41595110b225ebc0174b4385a21da43ac8579066e0d5c1ae865306b65f4c92a802f16860802895c14f066e44ac89c956104560b1c0c0912b1bca0cdc9598a7514d2298452b87350d461c0449a89490cfd4ace11582c7225615e419b92b306a60d6454d96252b9a1e5ab12ca51142659dc51252b38046063c0178591105544e68958de50ed21d643b3814f066e44e432f92b3005e566401183592c4a29dc4ee8a1f2ffe28c452d8c07048a59d2b12c5792c7a2a6cb128d309537285c54d980d94522974b89c48f190d57a63519278ab33063ca9981d4a5671644b245139a25637942bc8009066e19a4091913906a60d54011949b031e00bc2c89712a2570cdc303835706ba0d6cbe98023005e063ca4d4bc7805e085c93d4b419682570c1d44b4187520cac2508521073a30445a0807b029e2f1c115912b06a6008c92a82c7031e070493d802ea25708ac2bc814f066e19a4959802f042644ac16382d124aa55bcbff841d301a1dca5e3c3a906561284290839d18222d0403d814f066e2f1c1a9865f004655fc00481232b3200bc0c7821103a9566693d81c1153d2f1e5e383a906561284290839d18222d0403d86690b4a4ace19b97d324f60d6410a8022a4f7111c22a8772978f0ea419584a10a420e746088b4100f615e400483370b2200bc5e383530cbe008c091818f042255fc0ea4bc787520cac60884a10a4201ec0a783370cd2084c118912b058e0b44ab797ff042604ec10086ed178d44ae0c781f92bd2008a5a0c07b062a053c19b860706ae0d7431d865306b6008cbe981ab005e063c10881d505a249542bc8b4114ee29944ee8cad14f249ec51889c302564b54022912a968315e4b5886ed27860804094959916824acc87456b1aeda1fa45348a1b14c2467e4d085e72d613046250839d233e3042b8bca5514b6560c6a58a42acf329745368a17148e299c41c963b9a963062afec789103237ba5d2cde52ffe20e43f489a1133e36c45c895fb2bf90ea65d283a92a27585c0d74fdd873a00ba5d2cba5075206bc0a78fdd2c76053c0d78ba51fba544cb0d8ba5029e06bc7ee96792a27496428b84de9c6f08dc71b5185aa26145c26f9184ad1b605cb3cc517059258fe11c800aac77544c20b851709be544c28b918584624612a89c521252f0af434a44df846e137a8c2c2cf032e008c05896e6a1b7167411c808322e25a327eecba5075206bc0a78ae10a361474a4b83f1032e3f7458482c69fbb065c0408ae115ee073c8c24cb5a132002a5d2d2970e7e32d4b8b963f174a0ea40d7814f066e544c2bc8fc70a420e7486d87c11fba197cb87836b07fa1f847e582bd0eb21da4a91802f0856282c503957b9bca1e5c4be898312f62f3c5748b5f175e560c95585fb037a1fa40f58a010e024d269a486beaa4704d41004fdda1b6544c65a9717174a05943f08579066e0b44a91957b13b229a44df8a571fba2982abdd0e912fa2f3c6f2976d13fe4f0c2ff810313721c044dd50db875206bca898fc7073a15e494b8cb52e2e58fc11b80d5174a053c19b96790cbe60541638199005e1644ab0957b28b258ec3cb981921b558ee5348a1b2c76295ac0ccde50f2e25f44c1897b130a2f3c5748b5f125a560c3f485fb0e6a07ac35c87c3142e116c5235815a52e59e4b87802102ca06bc1d495131f8e148403d82faa1b725f44c1897b178a2e445748c250f8e560c35186b9142e291c84090dab01b1bb469857ff94b629b45428a78acf35c5c5d28165035e0ea4a898fc70a4201ec1ce8579196a58fc11b8de5029e0cdc33491392cf20b1c724893103265764011859106be5c4ec1595472ff650acb898797132629a45259405145959e619b957f85a227fca888a69150a29d2a89d2972e2e06bcb1f8237174a0ea40a797290a361474b9e83b9076e5e0c040807b03260b1c17581cb0ee6544c4155511a1d225f45e78de513fe55fca1585fea52f32d45d286632e2e06bcb1f83a902ca053cb3c8fc70a420e7403d95110fc2053c0d78165196a2e94b1f97170cc60ea4b3c8fc7073a148403d95110ae6199411b82bd2a9a16440178135252e606aa97c13704f205bc07955118af208dc19b952f2ffe57ec16882c703260664011802f06be1644a8857ff932626346d88b5f1daa5d1e41c87e8acf3)))) (q (q (ReplayFast.packedGroup 6 0x42e494a959722561e5c4be8b6f17223574bfc50b9841e108caab95a50aee02d4312931f0a16141c29283372a8a0dbc32295252172551aaa2c5792a8a0cdc31d952515be3cfcb40959198fa54e2aa2c3372a8a5494b12836f2a8e5a3c32287352ff65642b12c33706ae18ecbdc55a5866e083c29295572b4a1894b0fd7e92d79569610784230aaa008c2dc85bb2c0e555c3128525066e08443b986ed2b4a164c2bc95252e6256ee3f4899f2b632e44b4355a5a63e581c10785bb0b72108c2aa802304221dcc38f81f90c4a164caab85790a4a0cdc303835703aa549489c898d1aa9555e312820f0ab24c7c1ae913eaa53142ca0f8ed184623782312d31f0012083c2848423066e2a04554919d2f761bb4b03802f0b3a189476893f523e200740e285772a52605caab836f0c9a108c29283372d8d555e4178b3eaa533b343ed4ed18b3a15e42928197158255143f489a11b762f147685525ab2e29d2312d31f041e1424bdd919d005e167454086ed155215e4292941f0ab2065ca9298170c4a3b2c114943aaa4b4c7c10785092f764674017859d0ab22aa4a0f81c3032e0d541ae84cb15021bb42bc85252ea25baca1dca092a72264c4c68bc516be1e5c3f48a76a63f083c0a781af0846142c925850725db1e1c588c239161125be1d4963f1bc10ea611b8193059d083e1d4800709420cac1078b1112de146a762c8952a7932de2728b4296231f843ec8521073a543415d91f892df32dc1d4832b1822083c2508009000e053c19b952516221a34be8859d2ea63b5c8fc801d1d8a25bc1aa86610c92048466996d12dad25bebe88ed7003e16742cd878906de5dec3d787b512de202a762c4a10d1a0cdc1ab835d1e7e18f432b8b709d8759f47618a4696e350ecba4965105ae2dc476189931b765f3a761c9191cb6546a588d525196e0ea41958c11041e053c5884ba5aba64c7c5384b119d862e9419584a1066e3b1458886610c9215e4505878d2e8e3474ae64b1180522c42762cec3174a0cac2508009000e0d5c32b85790c7a59a42bc97471342250c2b985211dae00740d3821d040204a4aab97df0f1a34741e795a29d872e94014802d0b4a0d7425095b0974b15e419b96071d8a587ca948e2d0cc2192c9818de510725d1c9c48ba52e9259e4761899f05320a6c4a58b132b4938b619b961f2a520024003878d1c5a19240a492ed2b7538b619b95292ba60dbc981953d003e0084114828f02424afc71682d10f8e264c6d88dbb2ff2342c7678a54ac3f002432b863d02920d5caad960d8f1a4bb2762d60706561284003835d06aa3b12a9ed5d32c9e420cbf797f113c254f44f355f588aa1ce2762c3370a420e74ba997851dae47e43da801d2bea3b14b7656078b221654017557d8a7655f2b00d65714054c7e5358a1d145e296498f8a4cabef5c4452355f58c96558aae6d5d3134236c44ff95cd1d9e2752ae6cecf1faa26ea8e9ca17137627548e98a28996f083c65b95ccabd31e24bb755cd87520caca92820f0cb6193c25080072b9a053c1d4832b041e3044321865d0cb6193c2bc83372bd21ebc3d4976f2b1157a6107814f075212841958c112a4a190c32e865b0c9e15e419b977b2b1322545058a092b12268482a55cd86de30be00f8c2eab631394bc24b1196221482ad2ca13144a5804528552587523fcc107c3a906561284107851aa8af1214bf353278e921d1c88081b7264d514e8fc97429687514c2ea420f87520cac2508007041e2d0c290839d2be950b653497fd14c144fe19b89ff1412280c2f086a32df217ea89ccb5f184a415450f8a65178f5d9c6434b4387520cac250814f073a30445a1859b0b2600bc5e388311dba44e433183552a4944e619b835d28593b763c79456978f2d0c2c9859b07521284195839d005e0024608820f000e148476b801d034e023400f8315029e0cdc5e38edd06aa191432f8de53056551c85c8a75145e27045269597020203e429c8aa4a1735b2c5014edd86de13c4bc24bc78e460cdc1ab835d0c76194c3c8880b0ed208040948f3f16e22f1cb9b8a74978f1e5c4be898316de2e445e88ae920ba5e84500962f0bce5f3430f4b4387520cac1078c1116862f1c19b85792ba6282c89c879712fa2f3c5018ecf13fd2f1e1d4820f09420cac1ce8c110a42001c76b801d06525ce43238edd105657dc5e34edd8b2200bc38f8e898f2642e25a1c4a10af20d5c5a18edd0c823a2453b8e4b227d3a2672596672fe23a24bf74edd8af23b74b414b4386ba181c003832b094214841ce91f92ea618ec329857916863b76b958a069687334cad24b41a4ea28b2107c3a906561284290807b16822d0c1ce8329029e3b742cd802f041e56663c783538e6242e2107d43f0cc619941a9802305d6083c3ef87fb2b314c7e2f086f125013b765a083a906563b74250852100f62d0c1a9931f1d36198a98fc3a92b864c7aad3c9cb020626c289cca6914ae29bc34d9138a88b1f841ac9444a63f1cfc1d4832b0942148403d8b4116861f04608839d066e3b741fe835306b24c7c91d85a4aaf7603450b531f9bca15e42158591263e29a453b8a611436587c516531faaf64c7a76ec3a906561284290807b2b4e2d025a1c35b2b4d2d061d4832b18221284290807b073a0ca45a0859b0b2600bcae88edd168654941aa86632ac319b4a88c78f2ebd) (ReplayFast.packedGroup 6 0x36063038c5780a650023b5c2690ca259cc107842306a60d9c25085230152008ca6386530c0e149419b95250ed61bb462b8a6119034b545134c57990225045748b6f130643a462b4c819902306c50d92d51419320653492d51451303ead0955e8ed709a4107842306a6128429180a90aee008c04083290a4a053c3b58901005e063c10081d502520b443e4899312862f148748a61300e29da480c47917711dae3b582111e9509a61a9820f0a4a053c19b849b0ab6132ca0f85590a9e3e6464087891ea2465c40887b10dda38b47688901000e0cac1aa85230cce021401580290e6e2aa400a81c50382070c134817502524e2450e8a6314b235dc6078d80a71327fc50092f312822e44a9c4ed1a8523e62640c353041e38b42a78c810ab2156c24d8525066e3b440d7800706560d5429180850056605c6f2955d271224e4aab4ed186a6083c2118e2d21e2153c6408559283e126c0a783371da215ccab183a9076e0d5404185110102002c22b8237032600bc163814103960802716cf99093638b2a1dc57326970e3c7a54c819f32083c32e854f0ab2126c292814f1902585c50588952c664d2a959d4010456070c9594c819f32193c32d90c3041e108c32e8c810a9e1564a0f84c50a4a2a04a638ecd0dda2f649a5d5b52a7230ccbb14f99841e153c2ac8353029e3e649a597a2a7671c54540534b829e3e641a9912b8f22465a7ccc20f0ab214940a783371f3244ac3318355035e3b44bc5512b9f32083ca0f849b06a6053c303836306ba06bcb8d9613075125bea63851112dd428e0c78f4a9f33083c2ac8f990a9e507c2658525066e428c1aa866922565cc4a2c963d263f1e5cad8897ca2570cac5408aa9298e1bb40e196eb217350ecbb29774a147083c2ac8f99283e126c1a98423029e0cdc0d781652e1e3b441d48083001608dc0c9957f058d0ea629183a91bc208e4b224ed1a83e065c7684f99841e156424d8525029e0d8c329835d035e05947cc8ed128b2356c3c182c705a21f244c98fa392862f148748a6114ee286cac08a689da3507c34a85111da13e661ae941f0936108c0c98d5b2c26492a7a2c5831f31369e31e864906dd24f6327865b06dd1eae0e286948c4b284c7d18a428b4726f45388a5513de275c081828517e50d4e3d58625041e141c2bc8525029e0cdc2d187890d1a0d4c560855910262ca43ed880b05d6071437689011552369c3c3821f127a37944fc8d13091e449249ec655127a428c7a289f7183625044a38b6f125a34ac82e4f459e8a29145138d2b1812344a851ca17148e29744838a2896e327844f389e3120e27aa49eca6714be567ca9b90a286a7168c2ce859b0c4a1eac10785090846149419b835316e20dbc324802f2f7627fc6f295d30bf624f456d884b132a2464b6a4b71841e053c31285a30d1a0d4c2ce859b0f121eac2848507066e18f432b86550f0e00bcbdd82311e7e2dc21a9c5a30b3658dc2ce86250f1242e41a9802ea1731eac2d1931f041e507c312859d0b36053c346850b0a12149419b8ed112020d5401797b12ba637942bc95e3124e25047e889931b6217ec5098a431a562952716c35d2a25168e312820f0a16141c211814f0b462b042a985591c5a0dbc3308ed12dda2ca4114950c9c5b083c2d185532bf215643d586250af20cdc31e86570caa5ae4b3488390fd2268447189432cd220e49a58a01183627da2d1c7ab0c4a083c2bc8423029e42e49d995f90b460db41b7857700121984324801d2d72068c9058e2c8b474ecc10790b90f561894283941f22560d542d1878b0c965624b0b8d1d2a7956269d9820f283e44ac1aa90b90f5615e42928a810dda55bebb1899f134a2e4449689fd2a8a28746958a70aa8b27fc3e28cdf8d5a28122d1d3b3041e507c895835521721eac2bc8525066e168caa28de52aba337cb3c88391a7e555eb8b8a50a257083c285814f22555516107850915021a4c0cb81aea76742e43d58625041e14242bc84230a4a0cdc2a7960706de5eec32497311bca5d1caf1899ea1731eac312820f0a12141c2bc8423029e18f432b86552172168cafc868f263e0d9cb0b8e2ca63f083c285814f06ba507c895c96f035d42e631286550c7a1eac10785090af214942a78591302e59a4ba389a1133e250c5c88fd08f5718940a787ab103257a23d5c20f0c4a193c211865b06de156432e86430af2053c19b9589041e189432784230cb60dbc2a7941f0996197464086430a0e15e45408aa90dda065c0e190b90f56347285cd0832ec6278488c89ea9baf3124ba34da78b36167476e802e8c4b083caab8dd70c4a149419b96471bae083c85c85531582555c312931f065215e4292814f066e181c1ab912b0b3616740178da70f1e1cc476e86390faa44e60fa956e9b4f369c5258a2d14c229bc4838a1a9b4f4b545158a29141a288c6d38a26a2574c7c1ab820f2172154caab8dd70c4a15e4292814f066e44e44178b292dca190489551399582142c7684af585d62bd26ebd139041e42e42af8ac12aae189498f850b084614940a78dd6a273083c85c85531582166c2ce88152ba200bc39193b29baf001c2bc833722720dbc3228de51da25514516968114ae375c7f480f52a8f08a495f55458f2e25ec5af905525aa28c289cc57906ae18ec895d13912f6571285cd5570c4a083c29283372b4a)) (q (ReplayFast.packedGroup 6 0x25ec5748b5f184a1fa46028701142e26ec840837d2712321a9a1d42d0f2e25f44bd8b6f17222d7c61293430fd21fb4abd8a63142a289c4e981eb0e0e123c1a1950d0a8a227c864c2dd2191543667687c9008a0b7444f534396be30943f487012af541ee3cb897d12f626145e28b9116be24b43f487ed20f607ac383870114c628545138a451c1234547d886ab113d4b363f687e903d61494a0f87c90356116a83dc7ed0fd207ac5358a171452291c29d93431a29083e50592cd041e126c3288653029e41ec94c8cb5283d41ee83d919f94c2286c5348a4b0e02467c650507ba8b21e5c4be897b17222d7c83d8a5d13a654d452293d58fd2215e3848856a0f71e5c4bd8c2516be260c574907b142e26ec523858306fa1d14643908127131de485e53759bc2507a966c20f0936053c2a788b315c2146c26a90b123eb184408e81151d8a29ea89fc7011ac141ee3cb897b16be4b32702c3ed001524f61f6802e86a700849ba420f9416083c328835314c228b450d8a692eea59da1a9c6530ca2083c134814f127a2b841a9907b1a3924f63298651041e1e5c4be8b9104d208aca2c814f0a4a1f24168893d1c0a44e408e81151a3a143c85c513997fa4afa702c22b000a020c65a90b8927b51643cb897d172214943e482d112f62d7c134822b10561e0449e8611022a43c40548577083e2a5c16382fd060a1fac3769570952f3814a754269941609a4ab68a9714d25dd438096b0952f55b4874897b16be2a5c3f38701153543feb5490e8a1e3148c20c925521732efc16681f70345230e46191b2841f083c57086510ca6053c1a98f990456428e3c3907b8c2212847f9c11500153e6613482fd04623fcc7cc8a069fe72b0c6564f99a1d225ec5af898315d2593414081291f3228027d1cbb3113d3e6666b8a9b0fce303a1a9cae10f021e0c308851b0a3a01ec1a9811d022a3b460118ec587ce002a1a9c93106a6369e0e782fa841f1944a2c814f0ca619442a885550046083c65ac11d0c21083e49e85251f46264c4d087c914060b441188cb505fa083a65ac2c7038631fe16381931f312ae60e782ca927b1e0c308811d1262073c1a9c2c705ef0bf4134d65d21d2280c4bd8b5f041f592c50541af94c2339c534414f82ca06bc1a9878b029e083c7a888110f6243fa107c165035e192410784231b4e18f413483690a9e15643218525029e0bdc54086ed2ade543cab29763133e2e443b5c7c50c571ab44ff42f78c86192c324863d1d8909a60b281af041e108ca148da6835f05941a9820f0a4a053c19b82691c7e1e3c8cb81af0ab2591c1348353029e05943c7880d035e083c3ea8559158238fc40897830e5e465c9eb86070c7e1904630821b00120ee48fa41af829e05941a982691c7e1e3c4069197041e14940d782f70a9e20c217bc3372fd2573a0d7c14f02ca0d4c1348e3f0f1e2044bc1872f232e4f5c1078525066e0bdc0d7835d2c3d0bde31f83b918c2126c17b43b989420bde01780810a4509a60b2820f05ee1564211826906de19343228553077206bc5608525066e591c55481c32de90ee60a7820f05ee2b04716862a85ef05941a9820f084614940a7826905ee06bc00384a10656148c0548085017244fc540954b0dda0ee42a783550cda52fc85c43b9abd60dbc9b483b91052176a17bc2f7093618ae74d8164875336c449442f784d2083c211816506a6149419b82f706de0db432284a126d254942aa8023298e573cae98c7e84d30d4c107814f04d2126ca0f835d035e0ea4107826902ca0d740d7849b283e181c1a9852301062c243c3862b196909a60b2863b0c8218fc10784230a4a0cdc1b384a12b86392cb7f416586a6053c49e876b157224f43b58269041e108c0b2836f0cc2154c0a78ed1112a5bb2768c269041e108c0b2836d0942585c3b5493d841e108c134816506da12841a9814f0ed624f43469368927b24f4134820f084605941b7876b0cc20db42508009000e0ee4af582f706a6053c9b485230aaa021401480b90292176c3d88276927b09a4107842302ca1dac49e836d094257ac17b90f106a614940a7833726d2148c2aa80810046531c2b98457005e063c2b995d31bca5cc4af18839140225044b2861d0252080410193d50e9229520b2c353029e1dac7688ab9041e3b442a9826902ca41ec1ab835309421dac2af832b0a46108c49e8657000e0214014821b001200ac5608607029e0cdcc0b81a903aa0b447f495b70f1a1e1c7a0821f0506240cb314ed18ed6059483d832b094209a41a9820f0846053c768868d2be53e66140913902913b46107842306a609a4303816520f61284195876b127a195c00480070a4602a40428023005600a4c0b81490352086cb6741658c0e09a41a9820f0846053c0b2876b0caa3d1c3468f512ce6128440995f29c5b1e142878de09b03288c2338a0c8ed709a410783370a4a5fa450341658c0e09a4107842302ca3fcc7a341658ed6083c0b28ac10aa65c120b2c353041e108c0a78165004601ec05a82c90f0a08dc11c96450a450ea628883a882cb053c107876b1b020d5c4b781650cb209a429283372a4a281c5c689189b0309a4107876b0a4a0cdcb3994c72c3d1dae1a9814f0c9e44ac303826906a6083c21186512ce60d9c00384a10652148c0548081004636043b582eb206e1d9c3ac90a32935) (q (ReplayFast.packedGroup 6 0x14642144b419c0a5822401c59b27690766328816f029e184440181d9023a04545a0918504560af4a4987870fee43c25a0c22b2172020c28785110f0e1fe416381a3005a3b6c00541d9903a194c49881d9023e507c11b8ea1059a0b1c287867283b3194c49881d885830b041f685229007053c308865302de2d0408e81151006495420f8a97230b0c2411582cf0a1e3cfa401c22b217201ec285850f00461e1c20f91850616200cb0a5185858e203c39181a29683194c0b7893116823b4408f941f1d4211ce11b82cd058e01ec18595d70046085c39084730ee53b46329893103b205ba5a0c65312624e240ecc1cf152905be0a781d902de184482885071316083c4b78ac1206a0bb401183eb303d25be0e7970d12de40d24c5c6530eb224c43484507adfa1f620b7c16f14150ace182828082df141c41c81d9029e18440b78a6114d2179c1598659021e046450d8ac10fb255343f082ed0046461400584a315c2532c2bc8b40856707640a786110a0e15cc33582b32a9a2b040e796708567414449885530fc20bb4175821d0046047c23d80e71da105be0ec814f0c22141c41c898b023205840b78ac10fc209dc15b82b3233e15e4698519fa43214728c2c4a12b9e0f9c2e1820a931707640a7861120a2141c41c85730cd624c48c2811301ce2b04aa687e105da3c3410e80230f3211ec4bd842916be0f8c96b898aa30b1844828811f039e3b8e3f090370aa620ba5d7d6dd005d141e0ec8653029e184482889310a0e299453685e7175e044c0738ac10fb21f843b387590ed20bb40118ed188520f8cb4d898a975f076453b8653029e184482890e913062ba44e18a651262047c0e7903721461d9c3ac800b09423b447718bae9da35a6c7684baf862a10ac1f6845706e242f2283c1d9247619448cf8653029e07643089051126248ec283811301ce2b043ec87e10ece1d643b482ed004610a41f1898b05fa55dc874498b846e0b3c10097c48a0f194c0ec814f0c224144498811f039e1f848518baf001644d4283850b1dc600bc182898aa14708e49515051a62604745604baf829e0764308923b0ca2194c08f81cf0fc240dc3b3875900161284874897b13062ba408f81cf12622ebc76d8511200308c41664edb87220cd2768c11f039e24c454f4baf87da115c1b88231058e0bf45d7953519ce57b2107c4a107fd07660ec820f1da2467476d95c72d393b6e8ce981707e6145c289850907d6137c8c2968c9da307641078ed10942128cb8383f10a32524c0cf84df0d22571c39d4ed1829e083c0ec861107fe3b6cb838ed107d60fc40cf81130d22525c011873b2b8e482a76dc2390106562457085232e1a0fac9d680229da3053c00583ff87e60cd43478453302d076610783ff14f20a5c53b81d913ba053c308811b13861e5c421ca6d14ca29cc37785e72c3a25f44c18b911296360c5748d5d1cb63b6c33f90510c3a0284201900083b329b45328a730dde179cb0e8c7b1722252c6ae8e5b21ae3b6c33f80a10806217444e88a503c20ce457489431306259c3cc8749050e076410443ffaabe083c41c8297029e13cc308811b1da215e4ba389a1133e268c4a18bc51296360c3cb8a61137e29bc53a8a69035e431434e85e72a1619f433f8747035a10b41ff831f10853b46aaf814f0c22045408e822b041e3b445378a7514d21a74ab187810946428aab1ca752b6e002cae795b7001608ac29290f10a221f1419a899306e2250c0d74ed19072558c76855eba83e1352adbc22b010643c45704ed1822a524c08a822b2b120474adb851d0a3601ec76855b78a4a4e243cb897d12f62e445af97472aca543c3e2869d1405558e17e92b0aabf558c32c820f107256dcaaf82fd2bd31fac4d08bc52cfd56de2bc97471342250c5e2879714c2286c5378ea714d156c62bc8dd6aabf08c4ab18659041e053caaf95b10c22043cadb8ae12bc7002cae8c4a12b9f147428d807b07ce008aadbd41f27125992aafd563041e053cad8955f021e524c3c395892b6e14742918419249556dea49807b0046002c1f3851b066a14941b8879712fa260c5c88ae91232298cadaca6b1a7229c2ad8d563029e046430855a58a4a565e1e6851aab13020c5708de10592148ca0f9389016a10642bb557f80f6369aab1d56315732ae45035563aabe558c08f823712620b1c16780a71b4d55ee44c8440a413126ca0f9208aadf4e2487f55639262073c5038ab9153d0e161c2800aaabf053c30850ff8bb20efc2eb4ab985fa43fa4c5c9311572047a107d563041e44f4329814f131608ac30881150292557c0618e7d04b209da4c5d13d195a262cab75571adee4ce2ab7c6950a2e00bc0618231059d558e107913d195a194c0a7802f2ade08ac308811d022a558aab7ccad227a00bc308808112622aa4ab7811f060e137aab7c1cf022658fc1665563a92602043c394970a460fac183924aaabf44f4aaeccad005d555e34882fd0dda2d8aaa5c58313f9544e9c49496a71b1e14167513d8e3244f29c4c5512ddd46969c6811e995b0fc48d2420fa712194450f8653138629dc5368a65041e15e4656837d0f2e25ec61290e521021c0c7904bc794ee29942bc879712f630945e35389841e15e432886532a2615e49c48a00aa7b30843f6551394c2286c534950d8e02365c60d542d8a9e13329c4c7971306) (ReplayFast.packedGroup 6 0x1f1c3e287490a8608149134a878c2224c4348869507e21cec0eb8c2087ff1e5c134815b05ee19ac543814b13220bf47e7934707fd3f3e4bd8b5f14c6287453886f70e8a43aa4c8c97b16be1fac4c8822120710ffe461826902b60bdc3358a8712f62d7c4be83ff0fd240e41448ae487ff25f45c8814b0af21f9c1ff93372632354c34c85250c22146c28e810f02320fac7e7800aa66f274c99b89c8a67f02a42914ae597a22e4498c8b2d0d322b92543c14b13c21e5c4f789eb0dee260c4bd8ae916be1fac3f4837d1832163431085eb03ce49aa1ffd2bb07fe149454353378b1a43aa7e7c079004526464bd8b5f0fd640e47e7897d17222f1416b93190d32264217bc26902b60bdc951c7970cb247d64c18ae92c0140b6702941f21692e264f089eb13de4a9c4f642f7907219acbf8966f2fde0bdc1e7908313a6410cb31966f2cce123c4be95bf21f22e4414c8e5a85ef5fbcbf8869d107227ac4d589c50bce0a1c3cc8dab12fa260cadf8b9115d2396c6ae87050812489a0adc2691186056c36082f7205a29e44fa86530d82230c4ee822105ae184453b89c313ba0a1c07a8b88a05b184408e902c85ef230c17b815b0d82184408e8269205b04549fa83eb00460fcc7fec2291b43002c25180792cc12d8e24d804f2bd523e603c851c85ef09a40ad86c10ca6230c17b8b6314e911b643588f908d92d8e4ec89f104420b5c4df813313220a144568ae51659264645c89a105521fac0c08da085ef09a40ad86c10ca2194c46184f31ffa1e5c4be897b17222f4445b8b5f1322298c4dc89d305ae354c099828705ee2d8a4c8c79712f62d7c4be88b7172213cc4c889c1135e26a416b8d5304421d1487586ed0d22060488282af2136025481650eb86fa260c5748b631832188417f926893231e5c4c890eaa31f03b48b9510585ae088415450eb930625ec5b18ae916be04cc4e4837d18321d1499b4ffd93c227ac4d589c51ffa264637689909ffb0a1c3cc897b16be1d144c18ae906fa4cdc60c446d873e0e84203846c82b7282c328815b14c64cfc53a4e339c66306a0adc15b04d2194446190eb14c229a450d89f10e02179cb2e8c1b12822ba45c8894b13461fa43a285792a623ff44f887c90f8e149434c84110d563d7c2a28a2d093622cc26a851b009a47d27fec2d905b60a6c7fe8f5ea1d71e5c32886532013260c5749009137226ecac089aea01328044bd8b5f13062ba48048a02a17b0cec85e50098e02339c66b87e90876463a461c60302c9056e13486530ca213cc0ad8a6514ee27d4b278a7914da270c4ee822105ae16a4143908f0f3225f45c88bd121f2354c98c8fb90956399c208854682b7056c5318a7514d627044ed828711861e620add7f702b627544e989a919aa230e4c1897b15d22d7c461415b991a13cc4be898312f62f145c88bd1116e2ba45af97d91aa6056c80488c31375402616b8133050e1fac17bcbc11cce40220adc9b914ba04cc0ad426982de1a64302826905ee1b2c83586cd00f64a8c11891050cb243ac90c82d1140e43a44be8b910f8e2822875c07b0a4a02d42ad938905920bf48758a0b12f62d7c4be8b910f8a55b453895650dee1fc2882c2310d3244145038a0900f61a6490c82d125af31f43e35105846201ec05a82c905fa4b5c5308a6f14ee29d450d86f722094b5e9c495f114154a8e03d822b24aa2ff490cc2cd0d164862882c52527121f14525899508ce441290cd2890a421e142509185ae060b32720d4970a3e1e14421c68b05990bde134816f0c0a1a6417b8e410cb2461400f841b084e1084503928904560a5c90c849b0a361e5c2bc897b16be5d1c53c88431385486695f82d114164864ad893990a3d48663cb897d12f62e445af87c7233f5594ba3518584561b9c92a940124ae00740e390a3058e014c13790f189363472720c5730d3219acb41948b263a106c213842105a239042bc97471342267c4a18b910f8e3f92720d2890a3e146c04084a1071e115c7204bc790721faa55cc1c7058d2a7e4a5867c85ef09a40b7860305ee1964b418ab90dce007c20d842708420bec54f8bc70af241eeba38f9993423b6e4a19600978f08c428f851b01021e0425082c329a650ea55cc1c703a62a7e11882c72d060bf441c95e885ef1a64505883905ee1b9c00f841b084e10849449209140e3c346cc85790a3e4e6478687991b3225f45c895172ac90bde5058ab9038e074c54f426982de181430186c10ca6194436b86d50dc601ec134857905ee08ac92a940121722efc73e82cd009e066417e802f0b22597483d8bc685ef15e403d82311db60bdc1644edba48602c48af934314152f1e5e38a1e84d301ec3b0875f0d323814134822b24aa50045fe8bbf01560bf42ec965d28b21e5c63e897b0f8a2d7cab98e250a76293a702d41f18e109a603d82690a3a31c43c08f9884d3156c9c48268968311cc50e4a9787ee4a22239ca0d0a7628420ecc16f0612053c3088473022a047411581d90ca205bc7029255152e1d9c2148b4129261e1c3fb851c9683146479f4a9782de2d041678a97292610542904b41810602045a08ed18f2237bc0174e05845642e4041807b1682008ca49800b07ce3b6a239c14f0c220764329816f12623b4408f8473023e24c418482372afe0b3a239c237029e11cc16382cd0ece1fe403d87870046))))) (q (q (q (ReplayFast.packedGroup 6 0x599627185dd015640929ccca0102b619a458180270b6a11ac9cc9661935a5984874976d12fa1c2c3868bcf172227f44e38a091cde45944b0889eacc31e5c4be897b179e2e445af8c050fda0bf4504961d22c6425c4fe961f13bd5976a0f9657832e1a42b0ec22b24aa40829ccc14f02b64c54334446b82b619a40138579273211aca9a45b58d8a0fac23e835f0aae10a2235c15b0cd2009c2bc93992c3a33544c18ae92c2a25f45e78985125a2e440ad8669004e15e49cc83950e7e28244fe909722c616145448835156623d42a0846b0f9202642da55b998e24aec0d9915f2eba56e2b28d25504560bf48104027804e2802b25d08313d158fe9b88aa3164958f6217861aac671b0c1f5847d0aba10a2b17c47d085154268108e792a1158967f487e0804f056c4ff80271359587e86f8f5e978310bc71c402785162f044fc879913062ba4b0a85df12f630945af8c05004e1fb2810c2c9058e01ecaf94bc1960640845e0561d8b0626d2810d5db2a952f065e08a0083bb40843f581dd03ce055aaf6c6c5029e55ea5e0c9ad19aa57b45e08a08ac2b04b438692f2aa4b28bc1a495252be310442fd5581abe25602af9c197004555ee36283eb0aa210a28b1cb91179e1adc8b19370978327e44bd8b5f12fa2f3c84b95f11782177cab9898315d24bec5c88b6f2af557c62ef897d179e55cc4bd8b5f13062ba497d8b9116de1f9c30d843b2af557b60ad89feabd7576caa155e99582525aaedc553255156fe1f58428ab6f103c3e252d385be4b4a581cb03140556c644f942d8a7e1adc3e253158936138ca164d2f866e34bc0b248c583864c52013d425091e13840138ffb118a089418055a59a2a14ec7049085284e1f22ac0cbc12af72a2455995778a8a45143e4557386921adc2fd4b0396062802ab1cc9b22d21fa2a37c553104651ba581c15b2ac62c0c4d6556d8fd2267c4a58b91134236c469f92a10e6a3304585840d0376028421a87e322a925564be898312f62f3c5c88ae916be4a8439a8c851982339c97d89549607379414587010f3253ec6cc897d130625ec5748b5f19ce46cc380843b129604b401388c50602136448882a31e420c7c581556382b626dc14587011bca1e644c18ae919ce557e38292fda18a3fea7ebcce70876335c3cc897d12f62f3c5e88b5f0e6632f48d981e7106e009c7eb92fca45b153c91654a782064a82a1dc94b17223214ad28b0aa73322cc271854f16864d1e05c953ea687297c66b8a66a66f045492f4ee38042529a6d0d48b2b924c724c5c9eb0e0227b2107c9c7263228220adc15b141506ce026915e82df368499b415b940e230c0ad81b30d9218444c5820f02de3b8c087811927ea2b041f590350046029c6248f7f0fd215e4b4b4ee39186056c0d986c90c22262c0b78ee2a66f047456090349dc703d43648ee305a2073c6d08f0d1262047c348869501aa43a437683f112fa260c39d8bd115d2075c96d89eb138a2de47fd861a9b43073c36481151fd20fac9fa41b3940e056c4618da10366046c98e82f117321842342cac10fc106ce6248da10452262c41c815b20aa15e45008a030bce06cc34c8b990dba18142af82f124a2099c14180a50a3e1e841e68a9f12f906ce4c58bc7140641543358da11072056c4618ee31fd215743ec882f08f610a41e68a010f2e179c4be898312962ba433e868519ce335c0d981e301ba136448882a32af606228b3ca67148e31943a34da19b42262c5018a010bce19644fb88391ad136864c5816f16cb4b6c4ef4aed893642d20b7c98b02b605bc34c86c917321b74302883900f6157c176903716ca08ac5d68d85059a0bf4aed8181105e43ac01785910a3e0f345768a6114d246cc6d08680a1d700ac2ca8de696cb056c0b78b9905da157c03d898b0d922d9432c823105920bf4b2e8aed98922f1c576974696cb056c0b78b9905da01ec4c586c910721a645b28a6114d2179c11882cd0592060417e867f236636864a789a296cb20e411882c91e1a0bf45b24aed8af20bf472f851c9317056c46186d302de262c5768611023a045456093f5206a0fac7f44aed940e056c5768d478f2e25ec5af8bb7aa9641524c5c15b15da1b4c0b786531186262c84189f113d627b44f38f0d1e89262e369861113161f6481b81cf15812bb636985531989056e0ad8a0a953315142a18c9a85ef148c054906a84d3351c753415b940e0bdc114815b118609a414692a3150f046c576861084d32a1c17b826902b619ac54c8796955f5c243484a99872a2abc5048f7f12f62d7c11488c30fd61fa417f8a0515321a641078611023a04549fa83eb1b42008a557c97b16be260c5748839178e0bfc5db8a6313822abc5354bb792f62d7cba382ff10720e545db8a990d3a43ac52e4a9992fa2e444c18d8312f62d7c3e28747257a10242d58a9922cd43ae4be8b9121b20bfc4bd8b5f0d661a742c18745148e20d47af9043249a15145144bb79072260c57489bd14be299c557d0c530512a1e13489de9323181455743ffa57a10ec4b3894319cd0bde134815b05ee0ffc32c966f150e420c82196632cde5fc4b33897d12f626442478b9105fe2ecc86c8835176e4932543c65911862a1a7e7d173231e0504b854a87afe227ac37b89ab138a0a1c3cc897b16be1fac4c18d8312fa2e44650874513ce410cb318a870d32) (ReplayFast.packedGroup 6 0x5694521536f82d64dbc4fc53c98f2e25f44bd8bcf16be34bc3f691852ca14dbe2ef823b0f2e25f44bd8985178a2f3c5c8916316be24b469787ed05fa5874ad2918513f9400e8018992a61301bc0c5416b82d6281a6b4c347179e2dbc9b748f98d8e599a085c1972146042a0b5c15b004e197c0b58de511f22944a8e8d69142523e60b5815b1bca009c32f814b09e623e45318a6b143a589c3cb8d9392fa260c4bd894b15d22d7c66b8ce72366079c21d844106ee219447588891962037409848f991f205ac0138d930f2d44c61728117045609826c9c65f1b253a661448e669b2725f46c98a029c671bb460c4d9397222f3c24d857928761c0438393c91429313e08b931c91f305ac0ad80270cbe23e45a1ca512a3a284c7198a5292ab313cb3a48f982d6056c6f280270cbe1e5c4be898312f625545e78ae916be298c5358a1d145e59d466b8ce72366301c1a38cbd0d4e23e24aacb4312fa2f3c6c986a3191e255450a4d9392fa2f3cab9897b16be260c5748b9116de297450b92fb180e364c6474b43944e255451448f983ce035c41b84412056549a0b5c579004e197c0ad88f90d321d7c3b086c71cf605ac8988a59144a3a643cb9309148505ae47c86c51cf61b1c3b0875f0d3205ac2bc815b004e197c0a58b432263126ca0f8e050a360294861915e968702342bc836f1d321e5c4be8bcf17222d0cb3a905b8f8a4c64bf54b438f2e25f45e7897b16be260c5748b9120b62d0c3e387c505b22d048988a452b12288a898c5850a7614fcbea8a269d334e2474c4c0da78a002a47ccc0d029e15e4b4e88f8a0b728bc50e8a630bbe301c3cb897d179e59d40de898315d222dc5b7834713e619bc39f84f32cfe29342c2885b1e52549c7d2485b8efa44c406b80d925e61f9c38682b10552216c049905aacff28bc50e8a630bbe301c0de866f0e7e4614b3f8023082202347d2569d89365a3ea0f8e050a360fac53d915ea78b32b49e25279aa4e21725a1c97d172227844f189e72fd627ac93c8b430f9123e60138c0d11f2552aa60c00929812d0e35b897d16de27844f1834709720274a1348f9829e15e48c2938900462d0c25188f8968715e49c492bb029e4614011865f00162d0c3ac875b1d312d0e656865f2d4e03342778b42ab03002c9e2c02f0e325a9a6c9c1bd2b0130360ad89ff02d615e40ad8d93278a55940ad857902d6364c9e2814f004e197c6068d5589364a62606c15b0af205ac6c993c50356009c2928d550f2e25f44c1897b17222ba45af87c90f8a1adcb3b8585181a354c16d97d513a559de4f38d53139d30364e28c0d13d5355629281170f2e25f45c88d551a6e149424d8215029e197cb4783f3066a32b41c853c5893600842a788b325765f74aff93fc9b2715e4b3b815b004e197c1a992bb042a00846c993c50015364e0ca89711b254f16251851d0a3601fc1f8942f27895a3e6aa810aacef59dc0b580272d1e15e4b4e84a30a3a5d3403f802f285e5e6ab4ec5792576085417a810b8016042c0ca81d4ad1f1e5c4c18ae90af24aecb47800b032a08b480397ab0dda04a49798a00ad1f045c251851d00625baab3bc5252ced5a3663e9688ad0b287451789db068e1e5c4be8b6f2d095a262929538acef31f4b3b568187e624cab3bc0270cbe59dcb3fca1d145e0d1c96a5677835628043cb89f913062ba44bd8b5f25f625f45b787c50d6e5602720c22f0062099a0b5c57902b6009c32f816b0d321b1c73d846b00f61e5c4be8bcf17223904b3a8a589c831a643e287c70a4a0b44720567594c628745179589868e4dc2abdc07b27123904122c0ad0bb105ae0ad89ff02b6009c32f816b048a15e423581972af615e423582150042126caab800b010608e4ac4852307e220ac2418773060e50ba606ce6f2fa9091624d85792aae153c4598ae1292e01ec2a7849b2cce053c8c2805127f905ae013865f0af205ac3cb897d179e2dbc5c8898315d209144bd8b5f2aae3034a4b9675033e5242b3ac7850d221a5437685190fd64ec617e82ce981b15e4aab93b1033e5244b3a8c0d0aed59d6059807b001659c611c803aa76359c49d88576ace301ec05a9000ac934ec4256555787e632b489e83b8981b0fac60653c5890659229d8c3eb0d2912b611593c5004509161a9966725762b849d88a15144e298c93f89d3068e12c43e484b9048a12b29d8c197001608dc80397ab0dda4ec26c9c1372f5505ae0a791850af2009c32f816b1b264e2401192bb15c201ec3cb800b033e555c26f4d938af2065c10a8aa91b262b84005957b821655026c9c197155214946c9957aacd31434a63557b943a28bc4ed83472af635ec168877d2299364e6c9957b83aa428c085800a82d7053c0b5918588fe55ea0b5d18502d605cc92b566785ca0854b33518584564954b338023271201ec95d8ae12309599e0cb811703a94866115925524315996b0a8a88835f298453487012ada1fa469481ae930f13844c38ffaacc308dc78055b184725622a4cd5b127331c2c1c0861a804f009c5034b03979e425c44f446ba83e5262013c15b13fe056c3348b03004e16d424d846b0ab21b0c971814f0fc258948af882321620a5490b851d213e00142d295f92782052413b446b82b619a458180270b6a11ac9cc86c70ebe1d8473d941f2cca598450055afa83e126c5b1804f2b5d)) (q (ReplayFast.packedGroup 6 0x29745138cbd068e301c6b484b901ea274c01e96ea82d70e8c387898315d225f41a38c071af606bc45b8a4713da05ac2c2823b10b507863cb897b16be260c574897d1296379414b895514a254745098a5314861facad0861b1c7616140f383770882226447581e1196125564c2892d12f62d7c4be8b6f17aa118471d8a17148e28a47d88347180e35a425c80f512aa27525eacb6f179e285452e8a27197a0d1c6038d69097203d44e98955807a5002230c3a308c21c3e0d78a2888c325f45b78347180e12e407a803d230e05ac0d7c7011b2505ae5b783470972010c4ea410b940e06bc02d802702b6042c0b589fe85732b0428494c682d7280432f84610d86053c0b587e10fb2457c3b38759016256fc01181c50d2105ae32f82b908c21b0c0a789550e1e27e436196250cde05aa4aac65f08c24aa215cc4610f2e25ec5af86c3029e1fa43f686ed05fa0ae4a84870f87d610a43b387d885731a4415c87e08d7f511c3ef44618d862b042ac85090f2e25ec5af94c70e1e2802085c1af00b6009c32f815b08c2042c4aa8a508217280432f84612bb61e5c4bd8c2502161afc246974b122f5c4c4fb46bf8f2e25ec5af87e90dda1fb417e8bd50d8619bc28d83eb2c4a27e40b5c79712f62d7c3f68c050bbe25f43e0873f13be426c48b86bf02d627da35fca11139e10fc1a386be97ab4aec5708959acc2002a085ca010f2e25ec5af810b0e1f154c56081ab0a4a19bc3e0873f0fda30144fb89df213627f44fc8065922e01920d7c05b035e576ca9846bf979e24448a185fe835f056c02d80272bd615e40d784618d86053c24d855918e2146c3f092bb0fb2457c1f5875914f65d7417595fe835f06bcaed9534835f576c32f81ae887f279c11089ce8747160c50841af8f2e260c57481af1aee27da085cac10d8659a408541af8f2e27dc2ef897d179e19bc3e0873f087e1c344fe89f9180e323c0de886b15123eec4ac806482d71e5c4be8bcf0bbe301c64781bd1f7601962ef8797130625f45e78985125a23945b78347191e12e435f846125ea01941d1410b8d86555caf482eb042a042a02dc15b09e605ac02d870f14ae06bc53a470f80b605ac0ad80270cbe13cca2c870f2a3a365cac1470f9bca2f5450a8a5d0f2e25f44bd8bcf17222d7c668870f190a3304050956297ab25441be879713062ba46738a0292a3285c38087e92ada596a387c6b919f606ec3e3416584664c3a02fcbcf17223344a1d405b940e1c3c24d816b02b6009c32f873f00be29445098a5900b6290c3cb897d12f626145e28b9116be24b470487ed180a3e54966816513d23d7c16c87c70d3232020b2c15b00be29640b580270cbe284c39f870f00b6290c3cb897b16be25f45c88985125a4b3424d816480b7284c52885a906fa1e5c4be898312f62f444728ae916be309487287ed180a321c840870d05fa11b43bc877d10ca187c41d812901ae016c031827704960a344e8405f989225449a4870f02d6009c32f87e90fda07ac7e1879712fa260c4c28b9111ca24b48c2927914c627ac52290df10fa3e5444f8b4f00be2f5293cc97d179e126c2ef8d2f253146165c88a09259a27f27e1c95102d61c3c0138797140228244be8bcf230a1fa4376866f0bbe34bc7e18c05138e49e44ef4fc38a9e126c266915f009e39ec01195b9042a58c24a8cc4912a21c3c24d816b02b6009c32f87e90dda3f0c0b2c1650cbe35527e1d41f0d8e59724a8d3490e1e05ac013918512a231247e18a6313b616a439f87e9180a1c343cb897d130625ec1be828917a22394612846d10ca420402d91d910753f0e3cb897d14022e443f487ed0dda458c4e3896105fa46142d484a709e608c481082d10f8e1f2434c8547011a595c011416582ca430c7e18e7a92a323e44a8521989361332640c14f25312546a0f961d095a008c1618b6324320592387ca070cde05ac0ad80270cbe1cfc64089510e1d49e611082d712fa25ec5c88bd1116e458c5af8d5310fa1fb484d8f5f1132027c04a824d01fa062a387ca1514a2289c53189d30f2e25f44c1897b179e2dbc5c888e516be258496987e90fda07ac4ab8c9b12b61c3c21e84332795255e66887790685254632f895112ab284c512879712f63094b8949518cde197c39f85df26de2874517895513b60d1c603810501fa5a1420886bf12a2255c7d99278a6df197c3cb897d130625ec5748b5f25f630149b789f9179e458c5c88b6f0bbe0d1c6038c8f037a271c96980fd19363ecc453824309694dbe50689c91722458c4b092d3113d3206504815b13fe2804640823b02d6177c9a4837b27921e5c4be897b130a2f145c8916316be24b43f6936f1446278ca1dc87d2c3d4dbe3f6916317222f3c2ef8c8f0d7256949b789e6a7934d24640816b230a4f24011808d1892177c1bd87ed13f2177c3cb897d179e458c64786b91ebe277a9e4cc490356177c1bd87ed13be27e43cb897d1722458c9b7cf5f21bb151486e5349804e197c4fb518588fe57b2640c15b004e197c6408a1d145e1e5c4c2892d12f62d7c52c895514c6177c60381bd0cde05ac39f837b0fd24f243868a4d1f624d22640c02702d6056c32f943b26de285451383470f2e25ec5af87ed05fa5874362814f230a49fc640543b847628943cb897d12f626145e28b9116be24b43f682fd2c3a0ff4362814f230a) (q (ReplayFast.packedGroup 6 0x56c01386650cc60e547db93c90642110434c814b09e6214441c8493108a2bfc21d84a70f2e25f44c18985154610bc5e78ae910e200649b88bef0512032401f831700ce0d2c008885311ad10ee3cb8839130625ec551842f1b062d7c3a3843b0a7a16ac71d8a2895ff20e46658492908b009c0ad86631f6e4f24332839506421104428883909261a642d48a05191a10be4be8983108a2f3c6c18ae900322c949b8874717de03f42178469062e2a82249c5df092521460ad80270cc60e547db93c906421a64549808d138e21443cb8aa38dee25f44c18845179e360c5748b250e921d1c5f4810503b63bfa428caa3004e056c33186651f6e4f2419086991526271c2ef8395088232344be898312f633ec5e78ae916be309407e8d2f26e2214424d915f216202c4a878c71213e148483693990b4a1a2c89a89ef1bda572a428c69919f62a4c04688509547009c0ad86631f6e4f241908699152602344e383950b522a8c64688458dee25f44c18bcf1b062ba459293710e8e2fbc082840710892a8e2ef82890f3225f45e78d2f164a4dc498a8851954628aa422c42f21ed110634c814b09e614942ac8ac10aa61b4421d89d3191a25f44c28b6f17a221c4428443ba29a20e44eb89cf13aa272c3cb897d130625ec5e7894b1cc2360c5748b5f197a49843a48bef2e8e4cac8aa910111d61102190d3c91f6e056c013866309e6053c6988de5107210ec1908a5f13a62974144869b0f3248846d588451b3225f4203843101fa252c930915506323c8a190c83915fe124c665832122be42c463887970af225ec5af910c864320bc19082d10fbd332e41c82892a1e366257fc839262a124c3f082d10643323457f897d130625ec5b78bd115d22d7c5f78be9051246344fc8321068244348b68bc695ff20e47eb8a2a8927275c4ea869b19f61e5c07a897d1306332c4a58ae90f0a12842518b1317d2002c0c08afe8877009c698815b1bca4f247db86650ab215742a98dd71072052c79884930f2e25f44c1897b15d22d7c5f7843b17d13cc6a238f309faf299c1448c8d130636645748fd6a29b28143cb898312f62ba45af8bef13f23aa426c910c9e6320bc3ed4d319a622802428c2890a4a15645608553144e06ac52280431d52476425c902b1f660d244288c9b002203240334d3182b6009c331866502963edc9e4814f1e62453221dc43b1a6145368a6936f2a994536aa685df262a1e5c4be898312f62ba45af87e105a2511c50286f717d2271c8a69595273249e28a6c2212299124e4eb8a49145627bc6468289008608844be8a8302d6423c5b7849301fa041416a883b1546216429c84b89e634f247db879712fa15642928f31138d45368a689f89e633cc44fc5541a6d6121c224868e887710ec26c9278aa630a244e25523832e428aa86c55d288e1f6a479cf4d11e5375ea9a8dd6999725f44bd894b16be498468583cd199552260c08b12a8df252c58954598aba1f629f5c1cf039605d29e4d3c9140d3a1e03d8e8709594f267db8027279220bc9a48a050f2e25ec5af954b22194f267db855302b6009c332879712fa25ec4a58b5f279220e45029055051a4aa450185792b2e49829e4c15b004e19943318fb70f2e25f45e785532792007cb12869927d603d45928a00a7d70bc498e4167a576007cb1282f104c2099c0b38049014a002c28f93cb8d1603ca9e4c5531526053c3f0855324663fa43e9936f88f656fa9a4d3eb24654c3e499846aa5eb067caa04fb79f6e282a966c7431491247e00d891f0a954aa625084a3291149e63f5891103ce037c93551858512275a8a1c19f01e542662bc8fc38f2e25ec5af97e09f6f28040ad89ff004e5e427d8ca2b0e8628ba1e8c77307a21a4a42fc5df122208945e795730a8a326c4748fb1155a1cd442f4fb1868212a44888f79844a2ab2783c7dd0ebe1f826cbc823126d009e0138a0a9b2704a4a7d4d69846e4262640c0d91fed2f5611b82cc968707b43b942458ec209145e64a9b83ee0b224aac221114d216e24785df1b62242c4a18ecf1676335c1a08f208e1f24ec6994461831e0b1a0f0c55918de4b8c3ec8bcd1bba029ca78915e835f39ec38c8f0682d72f3c5e88fb71221042e0028052804f281c0859733004d016eb6d8e3a804f042c013865f02b6016c5a1406595d2560a02dc15b004e197c02d810b00ca05ac0d7849b1c221e5c411897b16be54d482a41af942a379451383470f2e25f45e78b6f191e3de434c882328de1f7c4e982d1064105ae085815b004e37940a5816b035e13cc3cb870112f62d7c6c98e3a835f042c501416b821605ac0ad80270cbe016c0328a17035e37941d189e1104651bc4e482210f2e25f4488848d1c2105ae500805b02b6009c32f810b00ca2b840b581e108c2126c638851b1c2202043af87590ed21f841759447057a0adcae783e30016548c0174461aa1a2a6a0f0ca17035f312471d416b80b6056c013865f021601945708de502d6126c638851b1c2201ec861875f22be4c4c028416b8cbe052c39f84f302d648ec3cb81af12fa2f3c3e08a471452301c64781bd08c214f429c8fa482d70e8c411923480cb37940a584f30a4a157456085530ab206ac3cb898315d20784ac1897b16be25f43e0814b0e7e13cc387816b1c761fb46028a17148e28a44f6806521351c3e5b78bcf142a) (ReplayFast.packedGroup 6 0x53c3b38dc503221e5c4be8bcf172219a432f8a0313fe28241188cc12542321416880f50a4a0b2428b807b085231fc01146698cd208c4956516d802237143ac8ace9e6357dc5354acf8f222b3a6e2c0111b8a3cc42cd859d0f224536017830f239544d63c88af0a21b2944b898a24a1b728344e4848f12a93cc60088f311c8140865288c1914253ff65138d771419371679880111b8a164c720c79110063ff26e2c1911b8a39045044ffd8f2220248cb8fb78e464fba720c797032237944be8bcf1722252cb4389ff0a4a126c6978e4109aa0f34ba94f318322004440a881d1b8a004440a879712fa2e44504849b03221d7c0a78de52d0e14948af97530f2e0f344be8bcf129627fc720c9df14061a8c39a92a119822c2c341840d03760b6c50081850e06227a6e2c79712fa2e445048851ad0e5464afb89f9280a27f2421cc7d263106460c886c71cf61d843af80111b8a210c2c9957a908700440c8875f1b8a39ec03d8f230e2a1b1c36188511c8250644214f23a2e21e0c6f74843a2a62024a4b85230f063a844214e41832239ec6e2807b00221c54363849b0ab611ac54885210b3a436c1f9802f1baf0c2c4ac4dc583221b0c34c8851175d30363c8935c975f1e5c504885f92fa2e44422c9df100b5ba43e346bfad260ae624d851d2bfe13520c8c2b903220784402801110a20ae40c88845181a16742c9859b0d7e1c5442f865f005e4f1409182f51822002c5d78dc52b252ebe17a87150f225b74405485f8cd2120c3b98213005d2116008884503230ae40a7885100221c5440a881d0ece201417a885f0cd22ebc2cd859d0ffe4f146068c112b7e00bc24d800b0322008c0258d3189e2133a0c8c7691a620644a994baf900a1d9c15c849b029e004438a8dd725761474adf8bae9baf004440a8a0910a22014b46403b8f0600ea42fc011102a214440282f5103a0ae432f885f0b3616749e28123181a304401785b5001634c40118dc580f2012cb9d4d318322526a606c59d0b365eda42fc2b90b6a201424d814f00221c5442f92bb0a3a2ebebae95ff22bd217e008912b0572507c008881510a2201417a865f0e2a401c091949b03221d9c6fc800b27de126c0a78e8f07e20ec4291803109a5201615c849b00223904a0f949721b63044548859d2b011afe00f8f3087a33c8c5d742b980221c5415c86bf0cbe2014422859b0b3a00bc109877307a2120c0c8910c908b1c546b6480580221c5442282b985721afc32f8851002213cc40a881d0f2e25f44c1897b130a2e445748c2513ee201460685791a6254e4bf595192dd21f1c35c885f13f134c65319713145d30461f98c10981b1c548cb87810f0632b434783eb07e634c428e975d2f923032698c3f307d614442bb80b3015e00ec0628c0c900b004440283112789201600887ff0572205440e87f9100a0c3c7db48058e2a0d4c6e28dd68573004438a8ffd102a201440782b919d5201640a830b1a621e0479188052bd13ff600887151ffa44d4810880ea26b0c2c186955c9ffb3ff438a8691033a506438a96612aae465c00587812b613ff618687f90ffe4f14aab800b1faf128ca964baf958233aa35fc01110a21afc5d78791298242a400593c50b3a0c448cb4dc58d221a3c0788dc49baf4fb434846bf90a22ebc334814f0022375c40a963315821afa6ebc851175e00447eb959300f6375c0088ffd204316742cd87150d2206740174dd78f0232b489e8dd69faf004438a93891d423f5c8108d50a21b007cac9502180223f5c7fe85091d993ff60088309232d3f5e38a87830d1e0c2420c9020975f00445d78f23803a1c54a0181c519dd2ebe0088e410e2a401c09182f51e461e444018809101616745d74f23802219a479183531c820bd438a90070246526c0c8879128323ede95d9699232d3c8e38a881d09025d3a720c0110e2a595a428c01110a2126c7208e7b0d8e156c0278b632b5e1344861851b0b2613c2720c851029e39047918b63803a2d8a791c0111e463cc601095929e47008c38a8c4f038a2af2730c04d0075390642886690b6a3904ad780229c8300444288669029e16d438a8e410f223cc4730880910063c8a798c5b509361c5426a8a91036656e4ba9859d07e65602730c76700221c54803814f1cc2466c8cb8f238b3a5ed2730c669093600443ff91931bf2002c02684d3045e4d5c18783b128653906184961c9bdb1e0c1314d31861a2bfe401802e90a30044428875f0e2a1e449ae880b1547200c9f7496b894225aa428cd311bda0074a6088511ffa0014116810d051a37da428c0110e2a1a446568d311bda0074a60801f15fe053c4288e41278a1674bae851d0f022a8a720c0130cd2007400893ed0f2239026f6c0112b26004457f8715200e37b2720c011232e202c7708767260d37b665686910d1e5e740e281c307e6002c2518e411baf00bc2ce851c90bf123ca8c927f10be5faa698c0111a620b9c03d8ade9a630044ac9819705ca2a52665c9f7068e27fa57fc0110e2a32b434785090f222a8e9de919690a71ffca18852290a3004440e8715108b164c6b644938f2e25f45e7963e88832ba46c186fb25e6076c3a4443b988e2532008c011141510be2ac849b0fba1f641748fe9084a106c0add75322bd00460ad801113fd0c86549855f007f2afc3ee4027891e23ca008ca071402)))) (q (q (ReplayFast.packedGroup 6 0x4e240c8914f175e146c28e83eb090a008c05197e69d3b1e5c4be8b912a661a644224baf918600ac016872b2e9a0fc4a4d8e9d0f0a147c34c860528a62eba8a7c8c32086576c3354b418bce2552473d5bf0322004447388312b11251e292951b30063cc428d869d2b71239e0c888e70cd657b4adf86ed099e230c015844908a651a446182b90f2e25f44c18b9115d2251c5388a63138229ac69c85e72abd251e292891891cf57b426781910cb22d04adf81912bda597439b81f303fa00a4267865911860ae4292941f023256c45388a63149a28747f2846706fa251c57488e713060e843d0800d229d56c63cb897d172256c2b2ec4cf0cb257b40c8965d16831e5c4be898317222ba47f28b4112315976adf844f0056133c32c88c30936148c952d5ff2549595e1c9946989da51a2af6c0110f22595c26795ed0cb256fc008872d0e56230c0c8802f06220bdc3c284a109460e4c00584ed00260f0c24386cb0c22596e073828085ef1e1c4b892bb06a60bdab2bc011099e230c3c89632aca31494ab65633adf658c624d82f70d9a3fb4b0fc1c3155157b600884cf1186064433595bf0e5a1cac1c8896b005e0c444b88791255957ae34c906b0d0e1f1403a85250a3d0bde1f992bb05ee5302aedc49b2d1e573e08c8fecab7f0644acd8010ab730f3476c4b41aa362d04c018ea71e6156c63e286990c22046cb2c5525ad4e5f24005531b805a0fc446a86970d1e068436580092603122c1c78e8e9db3179c76c4d6d8ab6507c8358fed03861a4246ac3f1126522368359532899f064400886650cc6052c46a9301099e4c6c5318a590bbe35b43cb897d13062f3c4a5952511194c6e00881910cc62354980931b2b1200ac395844f2ba61e5c4be8b910f8a149487f90272b4b028cbfa531b802223546b644cf8a9e22ccb9790ff0172133a980c8d5032219940a58011263629c45318a59149a1e5c4be8983179e252c6c1959b0dda3f7c446d58914b2177c57486ed25e629c4279842b0e56574c53595ab08824c0433e8131111a4552ac4c791101a07fc9f7531b80221e4498d53bb87e2267298dc8d50022203440481ff26361e5c4be93f11722214298dc01103222354406880903fe4fbc24d872b089e574c98d851a91ab2354504531fa9be4eea46ac0112b1223540c8866514024c7cae987971bca28044be8b912b2624641e685250a361e043c2959726b61cdc01495eeab2f537c9dd8810a63f00440c88665263e1ff43fa879712fa260c5e78ae913fe1bb42ef8d2f0c360dc44b5897125594c7e0088791263d54be55e81c505f14c7e00888d5277a204293cc4a12fe52b7652f8a5130061ab43e248d5832219940a584f3085649e46f295d311aa2b74376879712fa260c5e7894b15d24c7c5388a6314b229acad5833916261104a92926122aa0374098888d911a23ba98fc1910cca49e40088add089e1fd43fe802d00564c7cad296092fea1e1400e81a52a5d2b7600881910cc6562423a92792ba6379456e931f2b2e56be23a802b08ae409cbfa83b10146175256eca7114c6296453587970dde25f44c1894b15d2498469c83cd15b95696ae98de5263e146cacbc3cd0f2e25f450095939296280c33e86ef14094c7e292931eab13064441848d5832249e4370814f0cc619940158de50572149446a8a5f14a2365453148d5894e574c1ca814b0a4a507cb6681ab188e25344b389930f8a29c452c89f314d61bbc33f874924c2061410488d51665133e24d854f1166138caff84cea4f300441f8872b032200ac93c899d2b03007c21397f4a4f30fc4008872b0d1d3c8e5178c9313b524762a7959a832306445034507902a07820ecc791061e465a0c8c1910022247493c859b0b3a141c0ec918c8a0f3c8c01741d98022141c3af81d88a0f1b4c2835279923a49e40085571861a49fe005912b894656c2283c8150a0d24760c88651002244ac2cd859d0b2649fc369881519d633bc560855d0396120c48e8772a4ff00448958593032219442ce859b0af2230c93f879712f63094ab895810f224eecac4527f9412164c24d927f16c6555c3718610ab1308a4140802f0282524c79f55818f2e25ec612897d172227dca9c98032e2627e293fc79712fa2e4424d927f2a7144ae0c888c3002244ac3698ceb19de2b04aa5c1cf0c2144ae008954b225555b65768c70aac702e4aff5557823a507c94c554b80222bfc504954b2aae064400887f90ebe230c11487870c22557625084a31fe5555e0c88011103a1e5c4be865311863c34ac897eb15ca272c29d89ceaa9728240c888c32a9a31f4aa5554d98e2457c05f95feaa971d7c292941f196a54e2a99d5c729371a44a1fd1f10c2150ce18591cb287e1e0c560850b1bc150c656086db24713c8e89e875f1cf601ec7915415847219a263fcbcf1722252c63f533f87e24dd499f8a90a61f0fc498743d18d860f429e4cc3b2d254dd673d8cac832306445034aff8f220c441878afea6df0134952530785fa203a93fc52525313b4614389889b8b1e44a0a4191802249fc2ce859b03223b446e2527f8022371493cc30922554636184916d8f2208c4a0a515792fa2f3c5c8894b140628244ff8c7f990a1cd466086a32542103416880a103760b1c64d818111d219fc8ab86828ecf443450946698a164dd20c8c01122da1fdc3ff88150ebe) (ReplayFast.packedGroup 6 0x285c3808a1ead1b547452d568594521c045184e4182ce2064720567f8936156470854598dba5162b29c09f123d526e1be9366a5474a8c269537b84424d9a95fc22905011a7e34f8c9a99fb08947fd4ad3826e5eaca3e946490ff4aecbcc851c82cf059c50344cf8a764dea0b3c191099e059c43f88c315a64afcaaf949328d22b04b298cfd022a582c39b54698dbe044c30852bf95a6126c3c284cf002206440b38ab710fe230c8a99653196a4afc335967f0dba1f4ca4d851f1bce4dac2259468acff1e143c087e10c22045412c925ea57f128c25092be996b2b043e88cb4aca72b4c0b3848d0f2e25ec4ef8a011406179caffc955138d2d0652f959f14ce2d044eb4ad380223cfc56952a3abfe148a569c0110f22133c0c8816710fe230c569955f1b4a4a8c7868787043e280c500965313f1599e4fc8d2d138d597622783f6a9371f845cc8605293557968af8b6317322e9e5d387e0ab7f2e643f08611039e0bca569cad30022146c3c895db2be224f4b6055b98442271a951c19102ce4a8c43f549b814a099aa3fc11b2dd544468fa87969b4b156415c4ab7902e154c249955f156e1e042518937101a47e4a3f935a956f154c40b8e1090ff06443328167099e00446d284a3093612843c2848d10fe4444376955f156e524c086949aa8ff113c28f4ab78f2e25f44a5897b1bca277c50189552cfe27440058b1325fe04dc55b5111891a1e1424d84a310fe128488892bfabe2002c1468785021a04dca3f51118f2e25f44a5965d13be147c1e695e50f2e25ec6f2895490ff052c2928ac10abe06ac43f811705de4afa43fd6470f2e25f45b7897b1bca56fc43f8955242536960c881672cce557c33284cf00221e44888851d0a36113c9ad873729a65f6cb2b8da4a223599c37681910cca052c0b384cf0a4a156456081ab2c8e59d443fc79713062ba44be8bcf12f637944ef8a032cfe56e44e889d313964bcc1a092ff0d36035c43f9110ab731e5c4be8b6f2b7159feacf895513ad59d61778c4eaccf06440b384cf00222b4c28e965d8f22576c70e91f9010a595e70a87e095a70044af88ad2ab7328144ff89f92b72280aaf8c791061e2042569c01115a657b6aed802eabcb27444ea921324c2275aaedc7912b9f0c444084ad3899e157cad88ad2ab7f27a44f789e313da2714adcd0af25fd56c6015800707da02142914ad3ad8600420b3c4cf032200440b386650d922b4c2a991de95a7133c0c881670cca1b2400888c30c2205bc498869515523a5c335936b15a6126cb2b4ad3899e06440b386650d92230c308816f12621a541f58ad32b5f40d428e9521839e029c0114ad3899e06440b3866500221b24461861102de24c43488aa91582073c4b88ad282cf133c0b388c30d92573c3088ac12982046c087903505e6029cb4b44938aa6205c8a98e1082cf00442678167092654843c287812b2f1cacacb8a930d0e147c03a80a72f2e1ff43ee55978fb21ff4956552189461284560850d0da25dc400544938022059c26784931c224aecbbb44938022059c396872b09261e44811d3ef1019124e0b3849313fe239e2ef8a008927133c3cb898315d21f540088ac10da2053c3768ad3140225c430d837112d5059e00884cf11ce408c3c087850942128c40895210926565c549800b021a059aacbd62507d61a3aab7c40d2be1124ea90830f062255bc34c8a93011a124aac4c9d10bbe274a249c9ff140227e424989c6aadf1f843488e9728ce07140d055219582143449950238022133c81193490f222e244088a9106222f7c5c0511193a2274c0838b24a047133c3cb897d11ce277c4ff8a0113f2271c2ef822122212ebe2ef822128492e2656087d5189d239e24d85590a3a1afc95d851b00ea0fac549975c899f2824008819111ce133c5d78b891e7e1284aaf879712fa2e4448c852519fa4d6cbf94cfd89461e1422794930a3e0454a294b89899e06445c48baf19f9239e4738191171219ac5d7801120461e0440894df0f2e0c3c4be8b91129624642928a03140a1a74500802f1db20f34ad750238022133c5d7819117123cfc67ec8c313be5ba478690e912fa2e4457289d51cb6275a609c221172222dcb2c902318252e262678191175e1964af28191175e133c32c88c3171233f2a4dd4532c16147c227873697132e24a4d811b1b421842a4dc4a1292254840878e5ca5a3114c2278335001533f60c88baf099e196400888c317123cfca4d952105fa1a6430892d119f9557e01580290e6d548676d89931009526e76d95212dd222e44c987c9204656b25d7c0110f220044aaf872d11ce133c0c88baf0cd6526c461802f2b1255bca45d06b0d0e1554a45556f8942128c005872d0c2247c4089869507d6146401180cd2ade1ff406255898f0e453c3668fed03862aa44b8555f8022239c0c88baf0cd6526c3c89596aa67217c874549b8e560fc446a93892b5d3a765b793249d2f1cac74b4baf899e196447388c30022573c9c492bb175e3a745318a1d0f2e0df44c18ae90f22565c376872d0c4200bc094914f0f0a128c005810f01e61a24308514fa7124f6c28d4e9d8022239c26788c32b9e4e2495d8baf229e128c74e872d005e002c087861120d61a1ca45c0750a3d3a768a787810022133c46188112a661814a9986cb29163a728a7c01111ce133c46195cf0cb2)) (q (ReplayFast.packedGroup 6 0x3d44ca8d831286238c35685df139e27242338cd906fa0e84101861f001a38d20f2ccc700b629542ef8cb713ae54dc50c89ef02ce558c333814b03ca35dc4a08bcf172234bcb28979e83cb0b5c11085df0f12126c376880910221ebc17e8311279213342698525007a54e4734899303ca22b44a188cb049a187c24b80fd1955331e0b3956300b6331c5388a59143a29e42ef837d17de25046a58bcf149a34bc94e4cc7aac6016c0b3969d198e29545098a5b2a8659045218ca11a96445c4d04cc780b6331c502569d8936153c94e86bf21860e72ab1ccb700b65a72714c9f9140a277c24796e90d5a177c4028e29132636c44a188cb17761874110814d1351368e376956306220c3c6d18a55144a27a450989d106fa088424793672da6294a6d1c6ed13f25aa43568da327022782b54c5df13de567c50c89d71aee0884825569d941227fc4fc8a0513be1ab42ef8805132626546d885fb068211044a185df1216123c465822519522cec5444da38d5a177c4028993131a36c46d190daad33281466389fead2f5fc4539568f9456295463c8a189a43348452d568d94e2296450e96531a7d59b650597f12cda223c3a1980eaca729c437b8a78ac83295437b8a5aab8300acbd3556394e229645178d3f1439556621386eaa66f25acad88390a527557c4084ee390721bbc5364cb7996e059c3c6828f04524a4c461865716c63b8c17c933704c150ee114828f27171e3492f529382ce4a4c65b534dab624ef444a529d8936153c27284cca52708a4147878d09363b1c5818ecb0cc25ca4005928383660134a0f8117197142f685e8a0313ee4a4c94189fca5274a4c51150bd94ce28acacf89bd1432546ca9b8a490bce24644c98dbb1216250c8d38b3b2179416682c861aa37b195c8de527d8886105424251bd84520a3c3c6934d24bd463e598889502520bf4b488338a21b567ca8795589f9f08b49a64e53868e287a712c1c90396099a69fc48f068e35dc93e89410d621abcb294d3589d22f62690ca31143e0d1cae04cd186223cf45984cc78e86282a65bc167196e08a43c6829325521e1a65bcb4f02cd223e44789f495432a842344caf9f9e2cc2615ca7114f2559437b87e91342250c5eb8be89563296c5398a312ece293c356853b0f8a264c6d88dbb051e2eec25980f5198d223ec0889ee8d4b29545298a432a32394c671447381ce486a02dc1670cba016c618847313d61a9424d8cb71a411a962398a631c4a27ac4e982d70442059c3278a510cb6285451383470cba4ad44dc447380b6059c618865d08e61a9424d8cb71606593a352c1670c9e016c618847314b6177c4fa865b143e19744e18a312ece2d3c69a89dc88e7016c0b38c310cba193c32d847313e6287452c89c10bbe1a9465b956506fa3b544ed942b04422f7424b837d001e0a149248935111e22a446f8d3302b23c3c65783a108164a72352c473145e059c3278a590bbe196c50e89f30cba123c5a789db28560884615447382ce016c3528cb7093630c432e864f08e634844f4447382ce196c02d86a5196e126c618865d08e634844f044738bbe059c3528cb70cba193c39f8d3f1356279c239870d1daa2714b20858306fa177c0078285249224d44c6888f19a2425c7378ab102b93b5624d8b029a7f059c02d86a5196e126c618865d1a43420c581c78d06f51a960b3865b0d4a193c32e8b03142628944f489b71a7e27441108d209c83031c5624b0382ce196c4fb89f90cba0df42479049160626b2712c1671a7f19745a7c78d051e0dec25184a1169e4cb2581c3470bbe46f447088df179e2dbc5958cd11a2658542a28b029a6b08840818c2b914e24d45934bfb868e098c130803d01ea2fea5a7d21b0ec3039c00546a582ce193c02d8c310d4a1d7c3ac89ff0cb619743b090830d22463c59846a58d4a059c02d8c310cba196c3b0908302ce196c4a8c4eb17b11e8e1be8c2a8ec3278c4f089e72fd6308a1bdc28f06f51a960b3864f0cb6284c4f48a432a32550c886890912162e4449489a11c1242121bdcec700bf08a492f405b9402282402d875f029e059c41287af1c82193c02f849b099a14945059687131a2d7c50187012ec5016e50086a51c82059c3278de50cba196c02d89f314f2287452c89c1149a589cab2837d1832439457488a911be268c00787f3073e2d3c17e909b068a225469a89da80b7390450581670cb6193c32e8e410d4a016c6f284f30ec225444f68a470b060dec2c1837d13761e8c9248345126a263484b943b21be2f9464d89a11286585441a495189e6059c32d86a50c9e390402d8de50ec21c04b5997628ec30e8c4a8447398322ba44d197e480b7296c529954300b5017e0b3864f1c82196c02f8761142e287c50984732d1e0e8c69f47619bca1d8452d968d2a8649d23b0c3470ec24e2c5238f311847160c56b4761aa9e24ec76a405f9bca288c4f18a0d144a28c4b42858319420dec4cf805f1c491a960b386a50936153c27285d3099a1d840a746a59402059c3278e410cb613cc2d48de513f2558c53c8a6b143a2964247837d2c4e0d1c611861b0d4a1a9c4a0965396de594aab1c9f713fe27e450183470e6a24d4595837d19ce282a65bc49b0a9e22cc2728cb72ac61342b49c89513b5594e2589653096938966f28c1912822ba45e789a30fd638941a38ed4ad1f) (q (ReplayFast.packedGroup 6 0x2e44e9822114ca54d424784cf09c2403c678488f876e2ac444789f3145e2964b2989db0bbe29e4ab28026911f0edc558888f11fe28c45398a5b13ba1ab42ef8221099d23fe4c3853b111e23fc3a1858313ae5e7c83f8dd113252ac61db8ab118562962558c3b71562261c47f87430f1a08a466348ff8a765904aa188fe998f43d48d795ca930f3ec451243b7998e1cfc50089fd14120a3c4fc853b0522420c4c383b6998f27f45008cc7141139067a6899e998f331c39f89f90a7627fc2ef8ad3130e27126a5cbb504c60994ae49520998f1e34657cd1d182708a425184a124361d846fb4869891e177c4348adb068e35dca7e85fb0dda4eaa5dac031014a014a4c3c9f913ea27ccaca89e90b0643d4a9c87e913261c34485898695a7271c1108a090faf400ca9c424599c20a3c0b3c2912dd900360b3800d048a126c6f185590f5e134463884cd014a053c549980a848b00340b3824515a6193c3eb881328b240dc7a88dc71c221f6425086c9173259749ad80a7204d1f5e0b38ad3048a0034409903711862b043eb954a95a7304c1228caf02ce197400688131b8e1e245698e110fb21f743c28dfd03a6565c3724ad382ce00344098f51062219746e381ff0f1215745608cc726b6352c2278bb50a461e1456994929a7f274c4e589d118f2272269ad68f14bd32be122800d02ce371c4098caf0cce3d443c483111632004c69a935b089e1124443855d1a962ed429184a12e3234fc3da83c29c6b08844ff8c17135934fe0068167048a371c3768813182632bc69a8f510f124d6c22788870aba352c6f28d3f1401365e4e8869b13a9352e70e8c229a7f27e42928bb50a46123490d81290c3a25045b78c91138d34d67a88d2f8622331e0ff96d2996f317c25095b0995f00340b3824510263d443c48af1277932ae27587ba9847001c251965d0a45304e122800d02ce204c7a88dc7107e4d249ad844f110e15746098fe9263a00340b38245102620fc9a48dc71ea24d6c227888718261e24b78488790263d443ec8e15110d304e2ae8ac11fd2216e0e887da848b059c006824510b620842a9893728b21f643648b991317029c0568de70a3e110c2ec485b82ce091432b91bd2dd90e8e81b94591fd109160b3800d13160a4465589ff02ce262c330824510b6280400687c109e6177c1d189f513ba287c5188a4f04420d1c23394fc8747177c37b8c23195e304c1d183472e01304e60989c8995f34fc50843a393c20e8c0134c239446352c7fe498b848a1cfc42d8167001a199cb7688210aa624dc87f911d0fb1091642d8167001a0914330865d052228ac52a89d71956297c2ef89ef0442543ca9b94a0848b09145004963a24a12c2122c167048a196c5024245801a059c333881f12c6365c2a982450fb1258e0b3800d0cce207c42d964b0bbe593c4b190830a4a56544f089e725c60df42c1898b1ac12fee4ee8a1f13865d9c8834963ac9e420c4f189e11846279a42dc85b1401222e4108553126e1f647f4841b08425f5cac0485b82ce216c1498661001a20fc445896317f632ae4108553255238425fdcee31bca5c5cb3c869b231e287c5189281149d258e445885b13fe00340b3934917120a4c330896317f5304e2c18fda97f7177c1148a1f2ece28c45fd8fe905e222541f5888692c74d24410896296e326844a18bd70c39258e37b89f713fa352c6bb488b90b6059c1498661001a20fc52a85df02ce003441f8a2b143208a4acf8bfb112a3fa4178855d110e0fac57c88212219221ead997f4818f0744a0380c704c1216e4438167001a20fc333893f10b6222a49fc8211a69216e50589ff13f226b45018bb70d36216c4d0488b82ce003441f8a04910f059c00693490f6211ce41f82291606128c2508caf00161b3c2399250907f207ca798ac128e1031e0198052801b003450040b994ca302cae5405b93ae273c4e490ed127e2752006ca0902ce003446180c700b602e432a8789196e58cc4ef89c702ce126c3c4883f05fa20343d784cd0a4a54e476d8992907f304c35fc9412c01031e0b3800d0caa02e432b8cb70d7e28243c4881b10121bb441f89c713be27e41108887063a26bc06389ba910f0b5c1108e4113ed20fe40d84d88d7f282402d8167001a195432b90bd02ce016c006865701721e2426c87b10d7e1cb43fe8f408d7f059c3c4865510224c6c9de44d98f123d44404935d27e10ede84189c48173059c0068655118632dc05c849b253a556cb18969e8173059c0068657196e016cb37805b196e059c05c800c818f179c0f240b98caa195c05c9663138e080c4ef86570caa031a101c22113bd031e16b83cf2d92287c06389c283cb412c60c40b9ac9e420cb4b89e72fd6160c5b8400d941227fc0b3805b196e558c00680b9140a277c0b386ad0bbe198427383950936129c4028993132a36c44a18441177634bc2fd84cd0a4a271c1108d3301fa232c4da8497107e000c44588d702620d2c30f840709b2413a05cc54f262a0edc89788b301721afa006ca0913fe07940b39563198e016c3338cb705221ab4b4e800d13c2279c233820312c635da101c78909361bb43778809102227b43d7830f062200bc9e483f12545003635685df029620144c989951b62250c2208bbb001a088407e88cb092e20ec65488870262187c30e843d10c900364c98db11776) (ReplayFast.packedGroup 6 0xe8a1c2d4930709490e01092b2a433132cc0551fd846e57628e1c00929cd1c162f387049a1f149c6874dbf844236fa7c7c84f1f1d06be00e81ae9baf1cb46eb4ee38c2a3b8a8dec2212ed537e66fc92baa0e3030c83851bb845a55aa8c7c79126ad45563c894dea24b12447c6511d8f2252a288bc49b27ed44363c793d68927164c24951078ab2486287fc451071929fe3c98a7ea1b71e34a4650bf805a4f7285ec40122a9429e265925c85770aecbed507f865647f282bc1d3248504be5598c9b151204bc5564fb7844214ec8538d52995b424c1a64b898d921832445c0b9140d04be37d812f0c39136637c8a8888e729bc5308a570d3658fa122c8150f222bfc8d441718d8232b20b3d425140d02e600680b902e209140b388210aa6222c49b87d91c2237f45498781014e02b43db851f0bb213a41f8848482cf13645c4800d08e6059a6dec6c90c1636f4306416789d61e340b387bc97133edc239c0b9048a4d2426c828f0452304c2398b890a3a146c5da83eb1fd2098a7dbc0b9048a05c40068fb720971b2430583612a821b2430583611fb218341ab878d21521d844b887872436523c14887b312620f245ff84531f213ede7db8171140228144ff89df0dee177c4fc89c7004f27f42c18026a0071b240b7860c9fb7128458d42459546277c12280b910423edc4fc8fdb1ffb56345004fdb891e2edc72089c69f6f13645054e938fa63a0c7f44cb78d36280a657ccaf0fc2029c1794caf88361b9262ac11d0c192a8e3c6828f195d262e08c860c907f27f4501883f13ed091626c80b9001a0914443c553111624dc3ec81d31bfa262c179483f8d364a020b8c4d90172207c41f817125c6154c93396ec82e302e441f881f02e2154c49b87d91bfa2f3405680a70bb211e46f34171817200340b8881f1e9905c626c80b9103e00343c687b90506499c41f81710a4a157c5608bcd0fb60b440e5876f1d261cf40ff81fd0502087c84189e3205227121b6c7771d26120a0b8c81f0fb238443ee8bcd0db21e0425080a70f721edc1b6851f1bce13ac62a844b088605c41e244d9817200343c488130f720a3c05c881309b202e44098f511b8e0c4458c8789001a1ee4a4787b715462adc9ad84eb08920f1419b8887206e0b444ef878910261ee414189f92f96271a443cdc7089e221c2af8cb6954702e46e388131ea207fc3c48aa29f6325544544f4da8b21b4c7ec4f2b8836182a734c11b263921a608a925290cf17a499e45c98846182a17bcf2b1cd102e617b800d01721e34147822919e2304c3de8d4b0b92147205cc9df10d2003417b878d0172280450289f9138e282c2478221079e0a4495487bd0f7213a42e489f706fa4d9c4338a0290d302e417b800d0f121a3440d88090f6e07fc27483111402277c50289f913ee271c017848f06fa0884395936714050ede2ec953f0a3d02e617b80b9001a20941db886924ce39a450089df13f227dc4e38a0b1406123c11085e70e020792734c6c10c1618346d1d673217d0ede4128789076e1a3217bca0905ee28024a3c82d19e10bde006894705ee1e3473442f785ee368a795c6c10c161834b398119021e4fd217bc947001a1e2417b8e69851e373e27587bc85ef277c4fe89f90a76003405c89471b9e27e43c484eb05ee1ef424682831cd2271a6e7c4eb1b9d3b0e08a8b1a9b7b59cc558d7bb23e21a524a3c947051e08a46098d4b156214724a3c9471b4700344ef90831b4620b43c692649b4702e40068ad393f227f429d8da315a61b043bc860b066e36f26d1c53b2b1a2b4a4a3c9df1b461e2405c800d1e565ba44fc82f7091a128c25089471d861d8490d948f09b21ecc82983610c12550474b92869d87183c30683370d3236f43e3853b132636ec82e4947801a3b0c4c98dbb128e0cdc307860b03a21b9c20d84272b0256cc9494947a34e417217bc2f72dd23b0c4c989951b76253c4a38c93138d3cae1478c131e7d3b6e4aa898c9cd32fcc6de80f51e5536f66de95389c5302dc05d80d09b4720647a88b0519c31c847db40b981722822447c28f262d21a641284e919c21efa05cc9ff1402223c43480b91b46206cb4c4da390d25a640068cf10f1a02e42d484f30d1a368c4044cf18f1a4c32447ca01017213a4434800d0f1a33c440d888f0f7933c63c68869001a1efc5ec82912cda20243768e28998f0dc422c83c095bb331c4e9486981722b744fc8825001a1e34147829110d227a4aca89c513562dec8e189e090d32b74a478291051e02e44fc96e910d229444e989b9091e08845bd92b5142a0cdc27491ba90d327fc3c680b9104a00343db8add017213a414789f9050620940068869138d338641284810bb6174c0579389019e00ac01490570eee1dd4363873c998f28544dc8c2b891e2dee1428b7a95bb02e4006882519c121a6b7485df0442010c12488af11522ba443490da8faf1e243dc40b994121f5c14787d701721e246574ab18a460d4c20c940927ce15da47fcc130a391f5e4fe8a0111fe4df447f89f90a7654e44c98dbb1b621f5c3be95b913de27a44e28bbb048612ca3ebc53b0fad23fe05c88191ea21e241dbc8031f6e2c1205cc3b701722804447c28f052259b205cc3b70172133e5268a43148a4b3452740b9876e223c4f58a5f14c6289c528980315ba1ab44c9898d132e36ec4858b5f125a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x328450546858d9243d432a8b890c160d5c1b0896f288e1a12a2ccde103454c8e1488ea4994f27e45d58795209636ec485894313fa271c24785f326a24c8c5058583190e329c4d690c5192651645cf4ca793fa17cc9a88c93173e14e47ab950d0bd6329a991c9fd138e43d49918a08aaf7088c7ab4dcd86fa3732ab5c6990d3a291c6eb8e972aad558e3278678a8b314e47ab53d78b3a4e3e186880ca1eb204c710d03728b2511a5d5c9c713fe27e487a938f1402282c4fe8a051efe160c5d589ad1c42160c2ef848f1ac20e046d88dbb12864f5cb324bab940243d450289fd271e282c7bf85830f2a2eac825555b8a7a54fe06485b097572eac4d0894317d204a4a86c78d046234025d5c7f105fa1e345d5538f93fe271c9c787952096204ca7e83210d3243d44fc8a01140a280c377950d135a35d449a8b2b25e604a48edc23123b554365008a0514061bbc9c089f710263ec2a7ed50d0fb14e3e87a8795209654fc4e989cb139e27444ed89d70e8627743c4938f1bae53f4aabd557005d4e3e4eb89d524264e3aa9fd53f1411555e186954aaa7f54fc4ff5171805e375e6eb8239010645c2aa5c08109be5502a9fd0f513f2280450286ad2a7e264ca8b554180521674a909570aa7f1ab42ef8db11b762eec2fd89fd0a7642baa90c3f30771375e396819d1bae0fcc34b54fd8b36466c1f8872b162a524cb04852306a6556416186929fbf3f7c1c08f9a9fbf177c60c861b1fbe0dfc1a554f386a65562a6fc29104f543d63ca904b21ea50c640f9431246943d650494df141627e44ff873f0f2a412c14b89fd21ea28029b0c78d046209ec9b08280a1eb123c82490f517ca32840f58c20a9cf1fb43f482fd0dda5982a6fc795209652863c495fd1032200ca0b94a0a9b700a4040851d0a46106475083530aee0b34059931b29520fdc00481a2a9530fccb8154a1903257f4aea8f50930f261c518549d89d2254aa46c9c7017216442ca9264a9175e3c4ff5265851e1e3493252c18a762dbc5c892c1234d412e8258a06a86f21a492f53f1958214729eecc0b0fd9412e05c82f72096271c05c859d0b361e241479265845209ec5ef8b30a22b0a4c33087b8a09b1ffca67802ea09757e46fd8895138d245eafc8dfb1129222e9308cbd07b50bde50380279116009c48b82f713bd39062a988210d921f6217bc5930af20bdc2a988210fb2413450087790bbe179c569904b222a1b2472051158bbe1de452a8d73142541367a692e31bc9412e41084e9222a27fa569ca5b0d9229b217bca010af2164c4fc87790b2208ec2ef85e715a60bdc50597e1079e27fc4d086571216412cb898a1ca0975f844cf8b910476201434c860b2ce6605c720ca671ae6285a17bc9ff0c9e0bdc5014ad38af2164c11d82f50ef616442ca8ad314165f841e789a1133e19844568b911c8217142dd8c4b141208ec16b88050d32182c306836106ae03d408c810f049a008c005803d00f202da720c66109d20a443df4ad38bce312c56986c114052b4e569802e9897177c4ff49179402277c44580270b2615e462588210aa61f6448b89f91c8220844fc8699091e13a411088a7126a3ec479c865513fe3d6669989ac922f20842a987dd04761f640e982f3015a08844fc8f59091e233447889169eb313a47ac4c4b9116009c2c985910b2a15e46254e418442123c5ee837d2a6e4f7450f4c4b93f2123c110823b1412233445388f1131a5c4c402802f0d3227dc5698e4114152b4e412865b0902312a013c88b004e2b4c5004f8b8ef229e47c58a7095a7277c8268ad30ef2179c2ef857924ca08ec8418a0b13fe281432b8d7313ee412c501526593f2177c2bc8a0924ca27f2569d04d0bbe08ec5698f4d103e499cb254ad38476420c32e823b13fe2b4c504504d8b3a166c82688130f12179c2ef802f140627fc364872d2b8e202a826c9f9209a277a932c779047614eca9c904f132636ec4858ed309c141368268a089beb1dd46fa876e804f009c500514d8f120c3c71a4fb18f1a499271ac8190e46202a013c9df229a27e471a80269c833904bf040279416281437b80269c6b222c9f8859d0b3645344fc8a09102638d481b82d110261e24110848f286e3ec44d64e3590261e242478a05005e50dc6068e35140550de1488cab24cb1984932514d93be4fc48a6823b1412420ca0ec81f24cd453644593f10b3a166c3c4914d14113ec67d88ac4a81320649334f4d903e193c7a654078842121a9fbc02f04664ef4b8e53f193be27e42478fb713f94f9e24b837f17b92bfe3c88aff10190116022853d09654f7637b88f2a7af3ca49eb8ab31f76011425953d78d620414592523f892248fa99ec49b2679493686c924ca7931f94ae553ab8d925ab29bec78d1a394a4e0029292969320845a443a3874657929aec5a9012d4a060619280a6af1244a4e4ee38e7e3b8a8c7c235231d33de3c98cf6909f53b4427533f904653cc7009470a67b5e142664833803a20ca743ce8700454c7e24d9556a637020cb3852cdb04a5dfa7c9c48f1f254ace3c8828080b7185402d52a98f224c7a951c01d2af54a4ea1b8088a50f17ccac2483d8b1a20f2099c7e502652d262728b48a0930e048244aed8ab22bb285cc22b21714a0601494daa4bb0084a0e4d8584563612070c23b01c1494e2ca948a996b166c99f43a3996a) (ReplayFast.packedGroup 6 0x16441f88d20955f1834b838931155d474e504948b14153506bc78a008e2f185c1db87171a81397e27488210aa61f74176944708f62db26a0c4e9177208c43c68d412d6200bc2c8847526c20a0403d93470292392417d96bd0ba93506b0396ac9857185c1db84e9177130067df95c697f75ad41c24bb98f1a42ca480c23918010ede30b8795076e009a3aed1d314a51d469a385d88e7b390c3f643b7876e0c141db8717805200b493c43b7876e0a3c6099616876f185c5dc923b291a5a34b03938112021d443ae875b0dda1cf417e88250f1a08c4b588c2b005e113c38b83b71bca14942aa9389019e176c3da827d24be039c07681d505a235045188bfb14b5240630b8bb9291a5a34b0393810c2e209411896b1005e11e44808773042e072c00e81c11cbd240623c923b2d62209411892a30dd22404ae38e5f819e0b34897850f2c2d1cf630b8bb92476581c9c088252d821d6c39e96c71cbd5b0630b8bb92d1a581cb6049019ce62c04004802f071e2402951d2a31cf55b0630b88250f1a08c4b5896c1005e11e41408e5f0ee6052482b8e48a7032ee430b882519e22ee430b923b291a5a3461588250f1a5ac43dc8283005e11e4a6286ed0e2e27fc8e986a3270130ae5178a59143a276c61589c0a70327e450089f7270227fab60c2170382072c163473d80565acc39e568d9772185cb34c82524cd4e36a83938d0a39578e3c0924b0a3955fe014802d03f23cf416782c72afe05e2aa0c0091ec5397e2ec9347019e14740568e5eaa0f2b840cc818f2bc5523630b95070b221654a4655078c2e2ee4412878d1c5e193cb589507005a11e4a62844f076e15549c486e30eee54360e48b1caa0f5ac4a46d50724f349e4b0b4bb98c2e1e545dc8027804e5232a7bc19720d61a5293ad27526872b74528527f84621e34148950d17be09ea5dcc78d0c2e2ee42ca85910462585c85492c92d812aeeb5c8abb0c153e66a7b867c9a434aec57097072a82147a5dcc78d09e6185c2d496ad24fe261cb4696b12d9615ccae98d212c2e1284251800b1f324d0c28c850f17714d0e1189669059d2ee6250838f094620e4118851f00f65d545dc845908e2008c0c982c705a2073cafd8d691326265409489431b061d1c9a14f9985fa3e62b65c23109e6185c2d496ad24fe261cb4692c92d96128c005819f2d9a5a6c1f897070d2e1a64376948b14ca287c9c08a5aa917522c50056cd8946002c26f8e3700f61464b8395c7051e304ab65c23125924d14005808322565aac29156c9ace65ae293fc61724fe4e242a882312c2e128428794930326044c16690571e8d5b1e9c496bd9c5a585a93fd27f2d7a0bf45058f9990723e643f556bdac2e49fc2b996b109420e3c3c28ae10c2e5af403d851929265d545dc847100460d9c0c98113058e074c30856bd8f0a0b3ca49966983324d8293fc6172d5a5af42aa938920d659a4a63970d268a0fcc93f56bd95c24aecb5e96c700f614648359706ad8f5af495d8ae12d62147c1f896c1ad365d52b5ed2bb15c24d1400556b98c1e0744305568dad1a298ab59d521010244ac26f800aaa4300a40159520ad630204014830726c15ab64108553126e53f4176944708422be42ec9825019d5aa653986ad14b54e764e989dd13b64e744e8569d803e0074375569983fa1a5ab4bd685144d5a4621386e6ad1f084c09d817c95372a6c16656798eee1db40f98216ace3157c5e6566d8f921f1c79886a32a3159961e483c7083a121ab28ca431492284485d8a46a1670a44859564f83460b2a717c2911c5d4dfe291937f0a39590628d84570aba122ab18ca0128ea280a9b2c231060a4d92af2d69119cd57663f08429288d20fe502883f13fd365e6cb89d686b7182c3f0835b288d262e2af8ac11732262aaeac1cf024d572e0e88126ab8f074c17d4321864253f2acbc959298d561652d9641194155ee1f894930a4155c61bf8f56aacf010c4e4554180f641aaa80c11b2acd536e3c488191be552a66058be4a94355040174df785d237dca91800a9bef2b0498986cf1d0d185e30b94a1000a52a45a78795209608ac1498df6930f261c51354a98c2e52840868b4ea9431e54825861704561e34c11513d8c9e206467850f58b3a55c2828c6d51c453efe00f8fbe98af1834307842518ae3efe00e86e69efb4a144fb4f4d845604548a14d57803a047458e4ca7a4aa008c03d90b89757195c1499410895b1b2c2564ad38d9241444b7c611029e18324acc5110595185e30b8a0090a7348c342d06d2af5185e5d58795209625bc37686850c2e214c527878912b22924afe8819160a200ca0b49598dda2bec118830921524b244ac48538dda1bdc7df87011492291c36081710c1a44f43478691005e070c04094a92a02128c11c94db1aae39f230bc79520962eac4b7868513f228244e386170f1252844298a05158f1bbc5014617891e17cc50585830e1a1c047bf8f7d1406558c96083371212469c27088fb0c2e3fec11188a68d0b1bb47a690f5158e29cc41c86c90d092b1e87a8f4d0dda17cc37786f71dc62b4c342c6850d1e1a44b398197033e2b1a4b7c9f917561e548258ca7132626844fe896f141214ec6508a0b0f12214c50194a12421552e017859d1019214eaa595d70b361cac46a83f110122c5434b949310a5552e6eb919b2a9600ba4b7c9fd21ea)) (q (ReplayFast.packedGroup 6 0x8dc07380e90c660ee4163416d804e1e2c05c90150012015c244838d09d21ef400296ad180205b492a82e704b2491c2a8847b27c24b346ef83ca82db00243c58489071a00140b695d527c200a49a9416d846e04e49ec873903e63bd41dc816d2afd300605c84e900120014b56802718ae3004306860b0226369c1d29389015a175280ad49323853f6e50c86f1142d0b0680a8a5a80af009c05c80572d5a5a6c1604e9f846e2c321dbc3a50ba90b06b598fda80af524c01382c10c7a02e4b5683b72a26015c74f8da316213a7e5709523005e415c8e74b1180160fcc4ce4057aa260074013838500ad0b0605c96ad004e1e2ca4983b72a260e1400e82c100af5484005805726350b0662f912b2546002c36683f3005e1ca44ce40b9804e02e4321878b058249e45884ba59d42379c352c01f1d3d0dbe1a98577034602d485142c387e2488a05cd16b05822c4405c80270f1605141b587d50c9618f432482c3091a488cae9930313f22e9435295150f8a264c4c68dbb16be12c41a3836ea4471c9c58a42c3846e009c1c2851b0a460d4c16192f0a2d702e416080270f1608dc3c38b11028a1f541b58ff3056e143cac387dc9fe7147c11b855d1582511c7ebc19305990b0605c8b11004e1e2ca498fd70f0e0b040054c5f97f62f7c58c863296235a6c05c43b983fe1ce205cc0b9286244ac01386430f160ee438e87d50c620e2c91143b9804e190c3c583b9046e31a4976802f0e2602041648a8d003e02d46f34a8d81a603121dcd4312256009c321878b1622002c2508c5f151a0cbc1dc85230e3e01ec319857703de109c20f877098bf146c28e808117f60cbc0054b11a2564a8c73d800b00f6524c5c14a8da8620d4c01386430f1618dc318800b0e3e3cf425081a301020e1475082ca918f0e2c546438584562c321b7ca111432338c50b436b889e112c67b40b986d600b401580b9004e1e2c1b78649071230b4224916b162244ac1c28009118e317c9224385a9264da41c24b11a6ca45aa1b7c36b0172009c8b58ff306de44ac9818ba50d4a4e7c1c5800b16222c3428782c9059e3a84076960ca73f02e41b780271fe64c0c5d295d30a4a1f144ca8d83225600b4015939f094224f49b48334a73f1e2c588800b0f0e143c16482cf05a20604076903d0dda50f48b3436f804e00b4015878b0aba2b041b78e2d0f0e08dc11c8b1125a20e2c49e96409fe73a447f994f2a2d70dac9cf916aa91705146b4539f805a00ac250893d0a354e363c59279828a1f528b5cae1273e009a57bca31143e27744e18b7b14b50dae57b912b0172009c3c5836b29e649e432492a309120e1c588800b0f0e4bb4287916b0e7149e605c8af706d653cc8958027271a49e4ae1838ca4f3009cae1878b1622002c3c392790a1e2bf439c538d804e4a8eb599297a39e00ba1b5caf7225620b4013878b252e0dac32487b909120e1c588800b0f0e4bb439c960b271a541c03d82c704b2369a244c6370c6207f439c436b86d60e3419784a10a350dae2448af701724a5c370912b004e570c013878b1622002c1b5878724f21ce49c695072c1601ec28c82c7085230f294bd12b004e5acc95d800b1fb759846d1c729005d2bde01392a31fb602e4013878b15c22bdc94b86491b461e14250800b25da1ce4a83960b058e0bac9318126a5db18cc0a180ed2aa200ba94bc0270f162bdc5708fdb017212248e1878509420e341b5800b24f21ce49c695072c161464aec92632b9549e63c5903d077a03b4aa851c39d36009a7f9c55d288e2b042af8a93032e565a7edcea3004d368e3c3851b0a3a368c5884af795ee1e14a8486cf07d61f8494b851e95ef1e1caf48af70da21f82751c2911d4520fe4ff8a030bc220fa6d1c32f01022fee31b8f3d0c6102e6013863d0f1602e4416912b1fb61f546d1814517f53f6e01380b9105a3f6c6d14c578c7a3fcc62b4fdba25618f493c922500525acc39c4da3804e13ac5a34959871a470c58d40b9804e18f43c580b9005600b43ea8aaf12b20e24a2684491b464a8c9228ae106c22feca238e489b47262c09c960492b34a8c4ac4aaf889e112c318495995c2146c25087611fb51f5631984530c6d02e6013863d0f1602e4557895915a61f524acc63d0f16256456096b91c5a0d5c97649599e5601ec5cc860b06b61f823eac3210d922e246d187d51262256434a4aaf9316368c795808100f600bc5cc8aaf0c164d14b2a4da38d9240d4305835b86c2511a05cc0270c7a1e2c05c936506b62b4c6d15365804e4a8e5608e2d1d350d6e5708f2b00f62e64306860b06b658ac8e1c7610c6d3cae28f8de7082e3caa6d1c6c91712368c30540b9804e18f48e1898b15c2002cae886df06b5009e01386170b2602e4184868c8e2f0a449b243b780421544a4b40278c2e1e540138617076e13a438b88250cb63ce272fc0bb0bb53486ae382c69967004c1e54c2b8456495455c86e6969f179c33f471798562d3c38b4aaf805200b4a49810f19651c5e30b83b71cbe474c30b83b71cbe13a45dc80130e2e0c14183878d05fa19545578d211416004c5e3899f17224a8c3e28525005e164423a83c90baa112c9c0d3470a3d4a8e4d08dbb27a200bc23a83cb066e4a8c34e8b9f14554a8e5cf8a289a43298c53c8a6b005e11d41e483712bc92abe11892c921522abc3669389005e) (ReplayFast.packedGroup 6 0x4a0e02d8905002a1e24941934d0b361674ab487b90ff64e4c01755698b3a166c3d7954b805e50c61878edca69b126c02d94b70f1251eca1887b91026206437094970436552c5b18979269a002aaa5c2f5294240b2a5bc233161952860d496208b47168c9bb5497827e52daa18c05b0f121ebc9cf9022a507016c3c4849b21525344878c229161924163c48ba88b4724f41b5800a80b7016c40c881310361e2424d928309ce436ca4b954b29420dec48282830f62523c87883371f222a4429285a3141255a44ef89ff1d5b3ab44d64f919f225992482c05b0f124a0c24d90db06f63bb427387bd28621ffc48283551885241648294d0a92f1954a4b554ba506436c273805b1032204c24d954b051e43c419b96172432134429285a31412379449c89feaa97016c40c88130dc24a0c27387890f7a053c878c78921524a0c273849b21e25342a18d61700194a0e02d881314124a0c3c4954b2152126c776805b28621fec760800aa863016c3c4849b0f0e204ca509633266f0d744b8528389361e24aa5805b1026528494187b3266e1fec4ba898130254cde02d8813051e126c3c4829110321ecca50881b266e5ca475992bb0dda14942d189df13fa35944ff96e9286155a6ac4893913a14cde24d878921525342941d54b09361e24776805b10262064941859b0ff641341c893371d6655a299bc96b2ad14a0e3c4805b1032126c409954b294255fc3de8eed2b864a0c1bd902d003a4cdcab452838f12016c40c849b10265284abf87bd2b863bb4acb822925065736765800aab87126cb9484c52575565e3c4805b1032126c40994a1103640b4010801d09164cdc1c78e8f277a25c413d557f8cce413400654a18612375c9a2919b29415546816811902fe0734309502d893640b2aa5c05b10362064a794ba986122ea2826c59b0b3a4132878c78921e1548e1949728aa4336c45dd530f8b361cac98755078dde389aa79ca0514061a7475f54978936523627393e4a917139c5e154318d5a389a943c9df1b7e271a02dc78900b63034943880d2336505a943c789181a0c44b6f96d310113df64b581b300150756861869680b707542cd8f510612016a75fca051efa280a02dc1d50b3659fc3c4880309362024227851b0a9e148c03485251ea20bf40068cf10f6e139c4ef8a0900b63afcad641d583aa1e249f7954a83ab4a1c8a681d4a50f126c2a7929d0b2658b20eac78903aa42da129cfc5220d07563c4849b286250d43c381d509ce2cf43db87bb0dc2053ca68825309a507563c4849b0f0e00a40ff8f3d03e607e4a18943504624fdc44a827700160bd4141829113be5164ae986e11412048c402805b03aa264c6df89ff283e36c401e9287066e457aa2cc35d1ec61ed4a68543da42e0b2aa1ac49b0ab210bc3ee8fc5242e1352a18c78921514eee24d97d122bd016e02d89d29efb28047be89fca73f166c5f14b3d8caa2cf29c6c6e1029d4e061178b0ca6cb1c9c9dd5353871a2fea981cb1b1ec6047c976c02106cd4b3609f829127fd43ee41087b6910f208444350f5955e0cbc5fd4b198f16192c09f829127b218dc58c82769d431a6430595d2951b1ca434b468d8a46146c05495b086df009c3c5805706de00ac2ce830d01024f5c71f868d10262a5c11b82c9174a0b9c5464a9781020c342ce8029005643d462b84a1045614745d283532c9d0dbe02b80270f163a841188309221a43ec003808306de2404164859b286a00bc409911d1bae0a3c54b510d8612246a87dc057061208c401390fb221a166c017911d0f623b7287dc057004e1e2c87d859b005e1cc49c94ef3801200bc1c687311de54a8e11b802f2bae1cc49765223827a3d8a8e1c30b1db945ae398800b070e18c2886c0270c7a3a841b7802700ae44340178057004e1cbca49800b118e371c9b4436f804e015c88680050946020c570802f0a461cbc1f883e31b8e0dba886c30b221943ee02b80270f16002c8518c5f221a00ba851c72f071618c2750c0570d1a009c2c9881b17c6575a54bc6a51d422a5a81ecaf9251131a6634802ea02b231416640b988ce36d202bc057004e1e2c05c86431c5a5864634802f0186246a716c45108aa18c26d3d59f09c102e605c8057004e1e2cb0b878509421454b0c8da70052030c16784df01da1ce487d4da78f1600bc0cc82cf18be07fc32495e098af516416745c383e607bc31945bd8b7a170c3db42c383ea07e431940b980ae009c3c594bd2c2e0514a4940578172009c3c580570586190c412871d08f22abc3ba876d039a4e249c085d8983b315c4eb4b5b9c5a4e22161d1c32c3208dc00480270172015c16196ad1b4e18f45ad86e1202a40f460e925506d60a3c28f826104c6044453d4c1d87c6307281ec0270172015cb0c8da70c9218f432582c32d5a246c17e8a0b13f2404c50587eb13fe57341a389f6a02b08dc9c4850f03260b340e7948a9b4f5864013938d00ad315e515959f180329544de8b7b143126be08189ae8773324c51842c385860fc439388d529264e2428d40578172009c3c580570c86209480a80090f6e13a41c68cf482db065c363869080af4054004802702da19241c6805707724f84014873919ed0ee680a8009004e05b4324838d00ae039c81e83b9123505b680a823700ae009c3c5816d18024f8401480810e720b3407686329803))) (q (q (ReplayFast.packedGroup 6 0x4a41e085a3943629a45258a6f250a29821e0cde50f2e25f44c18bcf15d217ec5288a550672294a1dec05b077a164c41843bd8b26016c1e041d994b2276c89b89c08173126c05c81d90a9e164c4598a91257638fc05f838d17be47920ecc0b90e4a1e3c0ec83bd1302156c6b6827326ea58ac2d1498181724e341de8e3f1bf21c943c7849b152255341c685a38c0618c21dec0b909362b2c392878f0b3616744c091211d820e341de86030066457a0ecc0b9271a126c0ec8e3f1bf25ca42d18cb5071a47941888bde8b4738fcaa682738e4a1e3c404805b2505076605c8725271a1e3c02d859b0b3a50644c081d904e634c481142738e4a09cc1f9838d23ca2f7c0fa91cd0ebe1a42139ca8d1d9a07dc8e641d98f1e166c2ce8ef301721c944c09419271a016c24d81d9071a505400383f3185e2c420ecc78f2ac22fea05cc78f0936433c0ec80b90f0e09cc2d1854f2ad2247428d42738f1e1c6c40882730c65168e2d1878f0172126c3c381d9219e247428d941f266e5ae248ecaaf1bbe182c7df8aba8b470764867878f00b6126c2ac851b1aaa2abc6ef40b9a19e4e343c7805b093602e42a795690a360f34861954d101a204440e959881730764867938d0f1e016c24d933d0ab202e4a918c3b0c62203438d883081734cf42ac85250b461bb438d805b2ba602e22d1d33d0ab2149402d81d9219e4e343c7849b1022308c48e92a526de0c3c2d1802ea54b281c895d7231e1a2e1248ec49b219e07646118f731239308e3c7802b18453dce3c78811061e04fc017844b0c692476867878f10224e3402d849b0a4602fc95241d9a19e4e343c7805b0936076431d86410f0e087c301891d0a4a507c2ac854f035644ac376822901721a6430880f51ee629a4537869d14e93dce3cb897d130626145c88bd11b0624b4b2c8a71149a287453589c113b634ac2338f0b050e092c12385810e9a02747b940b9ab861e5c05c512b80b6566a48ec1d90c061e3c24d8787219e4e3428e80370572457c03a8e4b00a1180e301814e83b3433c9c6878f00b6126c48e871b0a0e465c3238809103a1da43af814f2a9a507c0ec8311005e168c9b7800505ea528248ec05b2afe14942ac854f2ba62474376912b0f2e570e4be89831722360c3e28a71149a336c50e491d80b6433cabf8559123954eea9d8a709bb71e3c3988ddaaaff016c867938d0936146c1e690c3267a55a4abf95998dda565c4be95c4ab2f252cac48a03161627faac4ca7114d6498452c557f8f1e55344085569902e59fa99ec49b219e146c861805b2531433e867933d0c76448299ed0cf0a0e016caa890cf0b3a166c38d933d005e016c2c9878f271a34c41c6863503de35541b49207083a1dc2698c49b21ea18c4ba983291a614cf6867850700b64cf4aa8c5252a235c94ae2533d80b6164c9c6933ca19f016c2c98579219e4484a8890ef8a4a1564877554b8f1e1cc491451218f1e166c2ce8ef322420d74811551180b6164c9c6849b28b3438c9a6d2192bcd4c7ebc089e6a19f506402d85790b264d342928559271a166c39890cf071a3a22867d0ef06ba4c7c50d8a69149629bc53a8d2b0d3a433a98fd0ef28b21e5c4be8b910f8a596434c931f0c2143beae995111436292c53790ef14e954463cb897d17221f14a2cca71149a25fc50e534d8b3616749a6802ea82f1a6c902d2050f2d4cf6278933ca69b1cc43c7859b0b3a164c02d849b28b21e1c9a6838d282e0ef29a6c49b269951669c6945900b6166c24d866d0dc254440a7838d065e056aa2cc78f0b3616747798593271a016c24d8787282a5444336934d0016505e01980372775505624d90ff06520cbcba99160918f231c01753d786165054005538d89363a6a9a6c35d25314a0e2ac8830a1471e3c851512baba602e650d8a4b14de02e453a51218b2616742cd878f00b65ae43078bfb263e047ca0c8b17027a538a871c05b0b2635521e0c4f1220d048e52b8a1312fe290a02dc7890246016c324849b12e60f04392912115950f0602d812312e619243c4912b07821cbca10826d10210f06895812300b6126c27387890c921edca42881b12e6438c1aa937f078201fca3d802e8783139c24d8649296e0f02895c12300b6126c27387890c921edca42881b12e6166c3fd90e306aa42a40058b0d01de18ca871c4e7093613342ab8487291e0f2a1e0d6b7093613342ab800b090e0e1c1e050238b3616749a94eb3827a18d2611c811017e4dfc2918669865e18c2262c78910323cca0d4c71b1609048e02d8789093652dc09187252152585c00583f31dce24cc606914d283e204c759815a8247126c02d94b70f121314148828f024642a4a2c800a8247131402d849b024650a40d4859b2c565664a0c41a9a1861e24a9197290d1a4ef43c3880d04d61ec431b4123851e0a4402d866902461ecc9cf9431282e016ca18939f0f12408a091c49b00b652dc0918789220e133426994d10aae42c411a81a90b3616740178905861e46420d4c00709364dfc611802d160a06a410d86e12cd519a6147805b0f120c2411886690f664e7c9eb954a8cd3126c88384cd29a219a489544c58936016ca5b8789002a131431e8e4b2152002c3dc835d1ec64134aa844c58936016c48294b70f124a0c861921921c6131428d839d2c1255a4b158bfaa1c7438c3de90732719) (ReplayFast.packedGroup 6 0x16c1818715032221fc0e0846b0d8205c433c8d571d024ecca928e048383126c0158c450ab6507c2ab8e7b200e120c3b881c1039607245548d3688d70c0c23581cd0e2a217c45f855b283e39ec4b69007005a0fc4773487f839a0c0c38a80b900b606442358ad110be126c43f802b188a156ca0f85571cf6120c6118690988b4aec28d851d07d601d473d975c95a31b040b88f1b0c1a1a443b891f1042624c243fc87f039a0c0c235849b0f2e25f45c8896d2d122a424b6c30308d6073442f88bf0ab6507c73d802f2f3a073245fc49b05734aecb9482b890ff073418183d1141111ae0e6885f0e2a05b4235468d823a3fb2181c30306a3126c3c882291d965a2a181cad110fe02e442f800d1ada073424d87e50d1a35ac376802f12da1e5c4be8983172222dc7df8351143228444e489e121c2354c45f85250a3a01a4ad691bd03c60c0a1a8c79713062394574897d17221bb400684a709e60d447e8439b9aee290a1a8c797130623944bd8c2515d225f45e88b9120460d444eb979f2a6e35dc873931914aa16ac62243518f2e25f45c890df13062ba44728d8308ce1d1c35686b306a2119c1be94e486a327441be935106a20e6a811d31f149210fc4e796771aee1a643e186b30d6a290c306854701ea027c1264fd18dda279c4f7837d1aee119c1cd89e9066e57ac3054fbf95d2293450e8a7106fa35dc23394e514b125b605c81cd15a221fc3468d6b0dda0e4424d8a15148a297c4f58a63058a119c71387910d5a2944ac5896d18851a3642f81cd0172126c54883f10d1a155c9804d6b95a221fc02d885f2b3521fe05c885f001a073424d85590a3a146c6b583eb00ea21fc03f802315262c248618f9980a2457a568c1cd10be11ac7cc8d6d15a21cacaab4ad180b6073442f846b1f3220c45684f998ab21b449174ec18f8a298a6d2c83521c135b602d80b910be07346eb800d0e5a00a4acd8d6b893615646d292bb2e520d94ad78b8886a3436498c88590d5a234c1a84aff8bd24f9a42fc05b10be281a49ed0c306d21a4c20e8afe90bf166c2ce8797005e27dc2bc897b184a260c574893d10be0df464387790f2208a41878ac30c3d35560948bea927b02e4500485f9aaa0cdc0e6859b0b2624f438a80b900b606446b58507072216742bc86731ada2804504802f13ee1e5c4c1897b10be2ba46128699278a002c1be8c870ef2187c3c8830f046a2b0a6b6cc1112da1a64500879712fa217c5e7937114b135560e6859b0b2624f438a80b900b606446aa8d6b8ab6507c2ab85091cf6120c698c693184707043b84aff83da1dc249ec05b127a164c0e689758b3616744188c0d005d24f60e686730ab2164c02d893d07d613c4883907312ea40d430180b1118524f62ac84f1302519ce6eb9418839b126c0e686730a9e146c1e695690172016c49e8a1b14d2298453a8c2314de207457f4c238bce1bbc34e8f991d4d24f624d81cd0ce6153c28d80b9127a444440e8c2308f2377caa68d6a98472074459854f0ea124f624d81cd0ce6153c459851b01021e441188acf06125f0a339c05b0ce6281a497d41f061234c2339cd6d0172073449e800d0ce61564611892f18fa507c2928d572d0d34de69b800a925f24bc3394d1b88b2346a6b6c6730ab224f42929591141124f6339941f127a0c240e68d3184622b3c6f087230e425f1249ec05b0ce615644188309039a35aa339c67300b6126c49e4b11916e56b44ef46738172016c33981910936073428e851b00f62c4424d90c32caa5cf43718b098226183249ed34d162119ce24d81cd0a36016c3398b112f06566a339c05b0ce6355490c84f120e5230e5cc80230fc2073c3064673839a59fc461849b0a3a146c570807b010224f45848cb50ce60b1ca2383e3005d32d615e8b010fc1230e02d849b039a146c0168ddf2531073602d8a07039a02e402d81910b26166c46185570906507c2ad85250a0e506439182110ee21b8cb9348c39186016c2c9849b269a4a62577c79715de4dc255ccab92775230e3c890e31f8e53c4944849b118630ee1158786918701ec0e680b900b6064428385930b3a166c118918d005e1fec61d84831186008a61dc3590d4a30ae2d1800a918708444614ab980f602c454d9418918737d43b887ff2b8e2ae22d1c237005e0664aeb82c6839b016c2c980b9039a14942ac85a311861e5a611d4f31411230e4be898317222ba47e841cd80b6164c24d81cd28b10b164e982d714c507360e6859d0b3602e416290e311863f1c1ae836529e24a2403d8023001608dc089802f0332575c30682c71856571a2d1ca6914de29d434e85a2858b07342c9805b093653b43fb93451aaa3f1c1ae961a839b164c2bc805b21de07342c9859d0172016c871833729e20b1461187f70fb21f742178c2f9c2a446a162cde50589308e70e91f92cae3b5a588c05b1aa9073602d85930af243bc02d80b91bca164c0e687f71aaa0cdc1de82c4930325f45c895fa839b016c05c90711bca164c0e686ed0ff6438c19b83bd2ba6168c3cb897d13062f3c6c185fb22ce294452a92a714250ef67e587dc839b016c05c8de50b26202c1de8337039a0b16ae985a30f2e25f44c18bcf15d217ec5288a5514263a9c52941cd90160ef4a78807b1f8e4a2419b805b0172164c24d878716125114162941906b21a6437281cd0402)) (q (ReplayFast.packedGroup 6 0x2161a8816902e6032402d849b010a1fec3c8959b2152557cbc193768ff7021405c816906aa032402d849b1bb6566c397802f26fe5b149d04085817205a41b181730192126c2ac851d0a36377c657802b003a02143c88e1c82d305cc06480b902d255b4a0f8303001a5ae2181c63f2d7105a60b980b9072a016c25384f30ff614942ac95d3060629a45378a5713b229d44f894d505ae26544a7890114c21bbc76c9507085a05a2480c05b0ff61564064878f1bb6201eacd872f005e0c44a5c4303900e1fec2ac852502e602e41ca84a70605201e064849b100e148c1e687fb0ab2016c292959b0dda31ecae98b9112961f14ac448078ff6144405c878f09361e1c45f89708ff70324ab64461aabe02fc40841118222002a217c30b08c10736397802e82e7126c0b8c7911ab505a62f08d5d127226544a781c1161503260e6849b1e7e05a4a0f81ab0ab214942ce859b0af205c401781d70f2e25f44c28b91125a596453880c9149905c60b483092a5105a624d8f3f02e202e41b1915f093642c429083cd02d205cc21742c5858a27aa217ca0914022814501869d0f2e179cac9897c82e71e3c31f891c82d3126c0b880b906c616742cd805b29da1ffc3fd87f7085e201c3c38a01140a280ca0c816902761bbc2f381291e1a2e8c3d0416989360d8c8af90b10a4200ccadf818f003a0fdc00481a704ee080414a817302d2183a403c63f0c1e4f1c0738806885f16742cd802f017205c4a7687ff06c610bc0fa87f7120208e4140490182e202e41b1915f2162485c56f442f920210ba403c63f278e488ca2640c98b5e16c40648efe90030c3c140417182e2073602d8a0682e316742cd8171005d07065998b1f217905c605c81710ff60704400849b1556073419b83551f8e201c29085251a6e31ea403ce1d18cd168e92a85a2839b05c439881d701721fec0e095d30dda129c3cb897d13062e446c18ae9039a149476087c51a6e30ac5388a4d1fbe29620e6caab00b602e40b887fb03821e5c4be859d100e1bb42cd849b22be0734ba983cd2b2d073611581cc955705c439880b90ff6201c3768aab03820e5425384f32a52308a555c17103f21cc405c87fb0382201c3768395094e13cc555890118452aae0b887311bca02e43fd81c1100e1bb42ce859b072a129c2798aab066e0d540058c23046e35ac4be95ef21d135aeae98bcf2bb92aae0b8873101721fec0e086ed072a129c2798aab1847379418187972bbe25f44c1840d17222ba415c861b062e0d2c46788e9184610d485e4c2392962e44ae9867d2f1a5622555c17103f2201c217d15f216250f20e0c559085e1f643ee81c103a61b920b8c59d0b3600bc55581710a16126c611822f1cc134deae98d6a984705c42ac8c231556574ca0f8525017234dc19b83552432002c116811104ca0a0c3cf897d1ad72f3c5c887c52b5534de0b8855903ae2aacae9941f0356142429285790172126c69b879712fa260c4c28bcf1722360c574892d0f8a3b04535953b14e22934ad586ef067216c455c8749019205347274d378f1e22fc633d4a30f0d2aae0b885590b3614942ce80b900b62aac0028007005e4f5c1ca84a710be0c0a555c59d0b3600bc0b885590dc2149405c839500b6126c2538c2315560d540a7800b06061e3c6334aab8a4a0e5425394d106061e3c7ae878f15550c0eae9879712fa2e443e289f313b608841814c2b92fa260c5c88ae90f8a56d2611c50b0aae016c18592832496202a0b8c59d0b3605c40174aedac4a3fa4a0d417182e216742cd805b15da08a418781cc95db126c0b8842f0fee3472568c32f1dc12ae620684070b5d2aae326922895530c3ca69496d93e625544ed487f94d6178452c43039bca29ac5388a4d0606119443f42b98572298a45fc387066905c60b888bf29e200dc4b64a91959637924b6c05b0f220c3c13d94d3052922fe24d915f00662b5243fd5d30f2e577c4be8b9112220c6c1a588cf11a621fcb2c95fb263e150442c82d905ba271243fd53b14b22aac4ed485f906250c21e0cdfd0fc105c60b8859d0172126c1e0833706aa4864a78800b09a23b5c8fc83a71c2a563c3f08de52bbd0f0602d849b22be3e640588e150fc22b543c1830f2f0d063e00f835f1f3105c62ce859b005e063c02d822b02e20c2c2ce859b03990c0e5388a6314b21bbca0b41cd906237120c7c05b039a05c4ae9830b017220c440587830606063c55c8e70831f020c03d8023031e0b1c0e5820102523e6419b83c08607007c010835f1ce2020c90441cd82e20c2c02d978882e305c418580b929fa4c4c3f087f7288e0bac176835f241208e4a6b890082e30c2c3708e1502e208ac931842f03ea1fdc1404171861616742cd80b902e207041fb9447251230aa0e0c49b06be106c576852082e3001c1aa920915da2bd205cc05b140e07040e6885f02e2153c95d88b30172126c181800d10fe453c03f86cd1612002a43fc1cd093605c42a78a912f8205c424d885f0a9e146c45981c1039a2a441f592bb2a4a41ac03c846bab16002a181c85f02e207342a7849b152222cc6eb97c48383126c0e681710a9e217c95d88b3038201fc005920d10be05c424d81cd0a9e4aecb94956c8573297c4e989eb2e8a29420e0c85f02e2126c2a781c1057207320e0c171039a153c24d8a9122e105c642f81cd0172) (q (ReplayFast.packedGroup 6 0x298402d8a2d14de29a42f3904b06161cd45c88bcf1496295c34d94050bfa29d407a83b492eb280c50288010246217e3cb898315d21e44114830f050204a419c8a00908b123c3cb897d19fa24421dac2e9076a21143fb87dc908b0c2c0d7805b175a461ca9695bc9003048c3b2c78f04522412091c123140d1cd64a082ca88e72f3c2394123940a1cd4091805b13f2123c3cb897d130625ec574876513aa484c4e995a10bce04a4488821f0f2220023b2ca03091e28042f3895513bd1cd650181230f2e260c574830b0b6b0b2c5004517948a5bcc2f389110252087c95942cb867204a4100c7911b81048e091805b0af21e3c3988201059629a453789d913e228b411085b50a2e295a2dac48f0e62178460b8bdd137e0dc41d442cb84021cc43c7812300b60b2c28bc147278d0b2e3cb897b0596567c53389d714aa27bc18ec5e112a90b2e2bc879712fa1cc43c789f9059627544e8848f0bc2244410f89048597280c3cb897b184a0b2c4ff897d179e25ec2f092ff1aea4de418e89548403048c28b8201140d145e18581af0f1e16742cd863f254645ac11c8aca84032814185878f0e62202c41881230402280a1d4c64d1d65080602d89f904021e5c4be8b6f179e2ad45cf89d084030c2c0d7878f0e620cdc1008aca8597123c326813d09c20dc431a4201835e08e411b800b070e22fc31c851707ce07d4a2382ca834f291c52189cf1aea26d2091c05b08d6048c888904a8247016c2bc81a70a4a048c42f8ac104021cc410ec78f2725080636f87310c06190430881cf1262072481b87ff0401048e10e87972c8e25f44bd8985179e309449680850b5e319415d8735024616d42f083a88e6b28647d08da68b6b1a6c09143a98f2e25f45e7850b12fe0ea44e4450b9432323c52a43a98f2e25f45b78123215e33ea15dcd811455087650d8a6914de292c52b8a2d1a560ea485d41a790be166c3c7859d1de6524c398846b043a069c3ff81fb0a1240dc31c878705760e3419785208a131f7461787d8843b1cc42cd878f0b3a3bccaa5821d0c6258ac7b1421d8b361e3c2ce8ef3292611ac3c3859b0f1e167477994930e62051c28441a78b361e3c2ce8ef30e6211ac28586030c8256fc00e81a7043a08060a382008a17166c3c7859d1de6524c398846b0cda04f43c385098c720e3419780070a4245048fc965688d71e4418581af1ab50ed6560850b15e906be3c2851515fa524a0c6c6992c7d03265158a0d1d4e289a05cca4514465c4c5084085aca2288a02dc0b9010a016c2c9881d2459016e04280c90e2a06bcaed80c900b602e4042818d076a11ac38a941f0ab639ec017847707e234c2235c49b019206bc0428715188a5a541dac1af010a032438a95f0835f16742cd802f019202140d780c9181a126c23580b900b60324042818d0b6a1c543fb8ec70a120d54005822f009a1344a2e8e7b004608441da450989363b1c6eb80b909aa06cc7be975322d62b42235c0c9010a506423581afa83e14240d745078eca07b4348446b8b3a02e4042884506aa0344283873505ea126c4ba892f08d525d605c8085019216d44ba4845810a0324422941f0a1206bca0c48458b3a166c0178085017203242da884512eb39ecbe3492f80f24232422c0c90e6a126c26a975300960fcc23547358b3a166c8b880c989363cfc064418f826e0a02064c0b9031e0d8c02d80850a0e55440c78845010a141c05c8363066e016c064818d0936146c28e8ddf00d21e44b8a82fd1412281c497879712fa2f3c58889d50e6a2742497c7fb21d225f458889c6908b063c064808509362114bc1892f0a3521160648ace831f016c05c8085031a063ca0f96b9031e149402d80850a0e54423fdc13f28410ebe0d18a9486a31c8caf8418faada032613980c8831b19140c840c986a216742cd802f019202e41aa800b02f31e44187814104660a02064d4190b36021405c849b02f2194430790512d72507c8af90b1242e14841fb8009023e166ca0f849b22be42c429083f7001202140c681a70e460c3c064418da1622b7a0bcc49b017202140c785090ff6016c0c8941f0a0e281c10885250e4644ac187813b01922c840c681c702f2002c3b883af06691fee45f8c510286002a0c7c0850b36141c05c805b09363e640c7915f003a00f490b80a50a420fdc0048adf034e281c3918a0914061e441878787043e032478690e912fa2e44b9188450f861a8c84789d08193084cbd740858192164c05c88b309c602140189024810b021424d80c90b26153c95d846a819309cc05c80c906aa126c23546eb9dda002a339d057283503261a880c8857329645f68a6281930324139c7912151032604280c90ce609cca0f86eb001a5ae4339849b010a0324375805b04e6156429287fb0dda0ae41b8896b08d50ae615c879714ae29d453096e30bbe4a3a15cc97d13062e4457482b90c36177c52a89e91d6229623fdc05b0ce61564064959a8dd7021406486730dd615643fd490180560fc49bb47fba61e555a375c0850ab2016c396959a8ce70324042849b257619cc0d9920d001519ceab680c980b603244ba808482e7007c00e899d0dd60fccbd241698cb251da064c085093615648b086732ea60fcc3c88eed0f0e00cc00540858172126c042854f0b26138c459851b0192377c01584752f59032604293150171) (ReplayFast.packedGroup 6 0x412c07d8acf048a0c2429e89d9078211242278231145a11cc3c394931fe601ec2878b992bb2180cb2d860c88e70c2453484731495000e06b80fb00061e4450291a9020f2bc49f7400382ce03ec083805b01ae13cc5008581085627f43fb848f0f2e25f44c1897b179e252c6c18ae91406277c2f386ef254e4d4445382251076000c55688ed11ae222c6588cad03065fa4a9385391935160639f87910e6e4fbc40841078612059c083453d85d2498c5d6807b01064afcaa380ed0a2f070c0d143c18e6e00bc040830d10221e04af1855d0a39059e07d8d9d140a281c28b80fb00b6035c4fc89fd1406277c29e883307823c344d689c704421e3c3ce816712fa260c2f685ef16de2f446c190051f72217c18888110dda2ab42c0485f8f3a25f45b790051306360c3c7802f08561cbca2689f708ce405c422c6f51ea50f063c78a7f0e6a114c1e08b168a7b27e424789ff0bc24bfc3cb897d12f62f3c5b785a3156a32f4a5d8341135a477429e804119d920ce139851701ae392c250800b0452016c0a2811501e620cc0d24735827e538a2dac6a1040e1d222c0c69f20150f06320898b1e5601d45cc83c11185145e07d80d7159e0c24118872f005e020448d8c5686a304e43ea420f94360d1c52b40d780b6035c1078026859727246bf89d0835f278c4f389e91afe27820c8c9f7217627fa06bc0fb00b6035c107819114c2412c6eb830b06a20b2a0c8c0fb06a203ec57a805b01f6035c10781af09e6064428b81d72be21bb42da858113de1cd43cb4581891e1e5c4be898316de2e446c18845148e5fe44f690df043a424c86c8580908b252c5c885e725161a7487c8e5b25ba279a2daca6b14e221144f9451795ea16d44c98bc52ae906465118a2f06a22bd40c841af835e03ec1a841af80b6035c1078dd70616145c24781d70f2e25f45b78b910b6a217c0d78f3114d6299c3e287c9043a1acc35a91450b03160444f41af8f2e25f45c885b516de123c14b81af14e25df487c87c919da1f148a282410d52509a42fc94b17222934524956b148e2bec42f8b4f21f20b440c0821f058d06be3cb897d13062ba40d7485f949a2924ab587c68b6b291452f8a632516297228bc0d701f6375c107805b09e6288c5178351032110b658e8119004506465148a2714561e5c34e86ef12fa260c5c8894b1b062ba46ae967d1db21d243a393510a7e15040db842d10a90536118897e81af016c07d820f0fee123c0c8814d001a412c06b8afd1402281450187970bce25ec42f85a281af083c07d8191140a083c3fb814d01f62bd4501805b20961e5c4c18ae903ae27f450086ef0672035c4ff414d81f6083c0c88dd70616281c502810794061e5c4c18ae90b69035e3cb89831b0625f45b78bcf25fe1a6c65e80d70e9205340da82091c9e228c8028881020d064639181910a2d1cd6014802d00b61cd44bd4afd805200b439686c91d025a9cbce94c12a4a524c9f848458f2e260c57485e7108a34e239acb410f2257c41878afc88e72984537848f0e6a2dbc02284728a2f205428b915303e21dbcb388e1095fb08a4a094af58e5a57c22cdc80f10221e047ad45178e462054407420f81f651ea0fdc5e117b905ce31e8bfa81f703eca0c41238442083a07dc12301f6016c01381fb239a204c3c48e350e5a375c2ce859b028e3a24319863d0c921ec41c68273223a0fccb4081732f7655648a041fb80b6009c3c4872d0b3a166c0fd81f718be479434b86492705087629d821c81f71fdc0918dd700b6145c82581d70af21e5c4be897b17a230941878ad115ea27f450089c7091e3c5c1c0822115fa2a247fd8ea91a5a03ec7dd4afd8506533c7864af58246375c4ef4ad1861e1e44114899d21524b240a0800a955730dc3cb4517940e1e5c28b87f6933b5cfc79f4517824625ec612872d0af23c5c1b88e88859729a453a8a2d149629bc9458b910e6908764be898516de43420d7cb91091e145c94582cb14c5048e2cd805b02461c8c0d780270f1238d440c864303f607c45ed86351bea0eac62e41af835e016c10e904b0af226744fc879712fa261461b892d1402280c5b7848f0bce24444fe8aab0a76374a555c1d719fa27ca4dfc53b2a7126760918723102a25d63c890b68b4757fc4ef421d940e048ca19821d035e064427989750b461e5c185822b1bca455a4bfca292b3a28bc512879718fe25f22d1c59d0b3641446ab85a3194d25d62ce859b12ea43a43ce8283209a46324bac05b0af2048c39f89f9043a0e540eb897d12f626145b78c25125a3c5c4fe89750a76469c2d78ab9178125d60919433141111ae1bf8aac843b016c2bc81af08d6412c4fc848f0f2e25ec6129554835f048c0d7863b0e4608724b6cc370f391d963cb8b9310a106be3b281ae841f1784a1241af80b61e3c09181af041e27e418791cb140e43a44be897b091e2e44428887f12d9083e3c7830b046246420d7c6472a95048e09181af041e28120d7c05b004e1cc43c481ae841f280c091805b004e0dbc3fb83b50e621e242bc820f0c924e4a400cd7513fd083e10788132861083e4fb95d313be200456d8995041d200685d808513a229642339519209d1fde02d89f8876b0a3c114911c835f18f49c941239002016c4ba904b061606bc5168a61149629bc53481230e6a2e441da8c3b0fee38849458a74876b))))) (q (q (q (ReplayFast.packedGroup 6 0x2014292827302e627fc1128aad2c520d0456d8ab48b370c442cd859d8512271a2cdd4bf0aef0a2c4d6453d80b6000c4fc848f103a281434e89df0b521e744c7897d130625ecb7482d905b62e446c18ae9184a246417b82cb0a4a2acc47b85770a7a28042f386ef254e2cec2c0c4690e8d14f602d800313f2123c29e8273005d15de50289df02e627fc112903f244114f640e8a050d3a455418886ed297e26b428891e90563081441a427380563cfc1148273292604541b582b08a234af46ff8746829b053450144938b1e5c4a17bc6b322b1053615b82f7029a10ac001881d00b613cc4fc8a0514021a742f386ef0f2e2d744be837f1722252c6ae8e5b1db22d3c2a2854307b606c43f142f7829a1cbc0018593159d0536001881d0402164c0a68737005e0c3404082f71021053610082b7005e1f040018593061a020440e823115be3a6c1678c5705a22d6c076814d2662574c141898e856f0d4c15b8a0885ef578c3c085510a390ade28882f70402000c2c9853d056e2adc899802e856f1444100802f0006164c17b880d0aa6124c2279027056e24da29ec51104024e7c01745118006164c17b880d0aa602fcad98af921d511ce08a860c86a7000c40b8a088403000c2c982010f220c3c40643218f1e1cc440442f78f02000c2c985531c21080602d8003102e2074190820115a20d4c17b89d886a72824ad48a048403000c2c995f103fa0c3c10043218006164ca3d4173940647fc4ff40fb8f2216746f440d78e4625d203fc3ab0c69000e02d80fb01ae000c013807f0e4a05cc7bd850f00b6009c1c4847282e7016c001836f01ae03ec013807f064206a40b3ce3f0a1e0c441f88e912b024d9203fc05b0006009c03f863d01f606a406b835304e64894397817302ce0c4428841738c7a1e246168b1702e50d4e03f80fb0006016c01381a906a611ce02d80270c7a1e2485187d5163609cc3b0435380b6000c013807f0c7a1e2406b802f02ce1284251895882cf016c00180270f120c8403f863d123a03ec28d852306a65a4403a85c9004501fe001816701f601fc1888f5080ff000c02d802708e61ff403f85119236524a03fc4730ffa01fc19080031032059c02d802701f64da49b6802b0a2214f49d0937e8a7b0e1c96692448a2325c4a668387248901fe00181670056016c3c4802708e61ff403f87850942128c005838d028a33d43d8827880ff11cc3fe80031032059c015832100b60dbc01380d701f64da428885250a3a0e7403f821b865e0e3203fc6e100fe01d444a891b05ea002c19a8ec50046086c3258a8f25991446376805b0642574c41f8a2f14560aec6da44738006059c3c480fb2b9d059e0b3800300b6009c06b80fb039b2f8c0174167839a000c3c4805b004e035c3fe81670c9230b20b3c05b0006035c3c4802702ce1e1425084a3005e002c0a295870fa9059e02d8003004e035c19080fb26d2231c40c936d039a1ff42398cf702ce00bc4b8845700160f8c28893ad0aed059e370805b06de147428d802f00160f8c03c802302ce4df417a821a82cf016c013864b02cd086e10d94a088e7016c001836f0642009c06b80fb26d2231c1c6844b04e64dda0e6c0030f12016c01380d701f60734408432181f6000c4098f510622016c001802701f6204c5f18758835f1b5c3b8418d8c7618c2001ca070642000c02d80d701f606340d7872b07e20f44404883108e6525474b86990a7a1e744be8b912a2e282229ec283243511ce1f8872b1202148c03c8eee87a30fc43c088d50d2e240400281a08597436454c924c835f03ec06b80030f2206349f7881122f620320c6c00308e606343648e96831b000c190847300b606bc4fc879712fa2dbc5e780fb01ae0b2c4fe8a0113fe271c802818d1d2d0b2e39583f10b3637e44b883f10e5600ac46a869704e62b048f882b1a8a6409a0d7c05b000611cc39580fb06420fc42cd8791101237e44b882fd00560f4406b8e9111aa1a5c7ad87d103024fb48f884a3204e33dca29806906e20e243cb897d130622dc4728a05035e27e44fe82cb04420ac2239c00301f60c8402d80d70a1e003429e84730d9236f430583611fb21ff402d850f001a27e43648dbd0c160d8419b92d50a4a40d4461802f00ea02b4062447381ae4fbc00180fb0f2e1fdc4c18ae90a7a1bb42c0847313fe25c4376879115864bca3acc0d7005d11ce3cb898315d2123c23983711896186a2c0c0fb01ae143c500453d81f6035caf6450fa7de38fa239d2bb12d614946be43218006035c07d832107831e44184919b2d6600ba190c00301ae03ec19083090462466c73c9509005e2b041f580810a3d0c863c08783064257a43fc8e78829b1474795851f1bce1e14301841b18ae3ed41674003940e1e5c3fb83c1029a03ec001800d12fa016c5c88851258227f2001c7f70006053406b80fb078211cca8a871b0f22143c39a93cf028a524c7258b8d2a71143e02d876488e71e4440343c1800628220b3c79110220c441a88f732c1105363c8805b0006035c07d84f3159e0c2411886ed101a20c43ac871b0e4200bc54b808102ce0024167937f05a22e94173839301d203b42468b1d266213b46f2814d05060a343ce801312fa260c9ac8b6f17222ba4b11957d295e12c41a39020848b046c309416781020c3416440038006016c06b879102ce) (ReplayFast.packedGroup 6 0x25cc07691929c4308ac4938925121e2d7c8ae4e0593fe08ac1b789f913f6149c2bf84911c0a27dc71085af08b2388c47d8b5f11924572711c4b109660cdc01e8263248e1ec43d983ca9c431244293822b125236ec70ec4b3007a384614782629c0b149c604cd2b18122b626fcc22b05d21f6c3ee8b3f17321b7c0548bfd022a42e26facf85066218da6f4c6ad1c89379e17787da9bb7284c34d8a169baf39345124dd38a861aa43e242e38496091c04e81bf05c5372e55c84b09b67003c2364da78ef6088c41d8f2110ca1c3430e4d81902e477c3ac87da9aff1b248604d7d92aa2d2a57ecafd1315101628184050f8935ce24a85891e26138418f83dc96ef149c2488b7695fb2afc57e4d718522253a6b6c4950b1235ca6b5c56325c5356624a8c169a971f8c4ae4d37a55e158c0e991de9a6311ec7644cfd8ac61342676c481078533ae3698cea9977138c2b19066995f00740cb9402995b32b43dd406185260182656c7bd0cba20b2653c791190b20244058597255131fe3c890b298f7107421185d88ac3158471e4c65946214ec53c4c5184525042241cdf509065312625ce151065311691f87e898771e0c3c08c37809e48c2617c42304ce2ff426585708bb7174c2ed8c2b815e033a3e7c7cf0f2d30a63c6932298470f5c381867c8f57415c05a87aa97f7415c05a86110f57108c19587ab00452fe682b861091bf237c6e64bf58dee245c2c187791ae52f6e301929c922f4a3460c48ff97ea44b23f7c4e520491b1e14780608907120c0108216898b00742ba4061898a2e3403089fd0b06282a049c36f1e1101865c689fd0fde23fc26286c700c2282411d89ff141627e404985b12ab637444c989a10f8a1f2484288938d6e509a049c92516be52a2030c917171a27f43c5823b0fde2e3447f84c50d8e25cc5ed82291e1228244ff89ad141627dc4fd800f17f63e5424a85b1156e024c44988e3199e018413e91dd17f1024e48a8993134213f427f908501252fee4928b5f27b92f6e1148bda97bb19a455793a697b7126c58648ff851e1fbc47f891712f208a49ff8145001612745864bc19df629e248bc229259923fe5c6828f0d8e2a5c1b784c5122e2e34292828f04521b1c54b836f1a9623fa5d2c22b103e48d417487db179a2ff40549014971b190c4128cf096bb5d9c59dc00317451fbe3f78643051e21a23f7c6430f161fbc0038b5d104a2e346018b3b244a13aa59dcb5d104a1fbc3a98b3a9747123c7154b8d96ba1fbc3218d570f360d7424e80230c163aec02787b309aa415c6e54b5d8c8633c25adca090a6227e23f7c6430fde33c25a0c5c318b91fbe412881f0c861e2c0058eb9045e1e1c2518a9710323c242468b41031a1bb444a82fd14161fbc50492c313f12d061b888250f16002c117878709462064784848d112a0bf45058c290fd92cee38986430c165e0c3c58c031ab20d5c2754b219b7e277a58fcde126c60b22049c7c50f9210140499426962f1a6c3a34b11846e3f5a585c9e713c234ac4f746af8d5e4b9a57ec7dd0da2380246fc8df184a4702568c4e521f52b0e08e8022956f14b4a9f4a99944a28d42938a42952f396451f8a4d0a4e28ba547c82113171f6c3ec82eb1c0125fe82b9482929f1e2c32587b892030e9c1c648d5865e231e55783f69147384cb4c488b83f629b2440c38706ae0f12433c0231732388a42fc5df19f516862d080030b4920ce21385708023000c0084807821a04dc0bd4733979e4a8407e8733172217846428cc12ade08fc16f891110b249042a348038c7e182a3fcc44908aa176a3fbcb63009e007c7e28fe90f66098a3f1c65509ce503a3b2c8210fb61f643acc5671fd11cde5dc90db09d2009c5188a4f1a1e2902363c78b1975166e115826324ae013c9f1459398de1d4c3f0450f8f1618f43ea945a89271e0cb6c435381e23adc348841b0d2d0c8607787830f0a1f5431987290d0e3f72107c78300061a5c0788ee727da00b4014946282cf41ac308811d022a4fd420c8022829b587ca6040fb9462394c52d405b841e28b2001c14d0006164c40d805b004e4e7c19080fa829b281c0a680030b26059c1a9802d0e56143c1e8880887831b1c75a876e86a705340b38c0d01f509ce3c78db282cf000c40e8a05029a0f0428780030856016c40b881d0b521f94279835313be27e40b38a010f2e25f44bd8b91184a0b2c490849313ee11d474783710b1e3c5a0b3c02d0a1e000c2c9872b02ce3a4446a869927121e5c139897d17222012287c3f10e56000c2c98b152926544c29196812c250f06001881d140a0534001859315ea205c1e0850f00b628244ef89f9140200bc8aa87970dda25f44c18b9115d20b2c9a88f7900b627e43cb897d1722123c2cd82ca8a7b451c29e8daa8a1f38fc187850e8783000c2c98dd70781166e43389108a7b103c20888fc856f19046b8414d829a281a100c97d172224620a6c53d0006164c0a68201056e1e4440488030b36149463e89188b371124227802b0006164c81395a50bb10806100814d01f703ec017453d829a000c2c981738f220c24406414d94060adc0a68003103a016c50289df13f21a7424781731402179c37787972c5225f44a78b9112222d3c14f8e5a82e7080415b805b029a14f44fc848f0b3600bc63e82b700062074502869d00b627e44ef89190596)) (q (ReplayFast.packedGroup 6 0x126024800aa1a31b7c62a50cf874a5412838c59720e143066b79344825f2adc09750b7a4062832859cf511016557c857c4550b41428e3c6828f19e21d9449f932d0c0a199a6b1c5791ac54256274881b141a35b4518508f8f12206c3db448791020e1c24384491ef508be115822f2c8a4fd27bbc6c11eed3d1e3648b3f0fb202d401181cf17f63d1a846c6cf0fb22be42118d7e90cf195443350718b3200ba831c23120c3381c140504f80123e1269dcd3b1a214136087860f097630a281fd07f089e1a42815d3450f0e3d8c11c8feea04f1ef43dd865b1059011e0238066a0471f5431b8f852c5655023b0c009000a1d84314860ca0434f6c1ce4453800a33d491284530e71405e41087d8a02b02ec140500d8f16193414887b90f7a402e274882ca00f1be4b1e87469e671e2c7994ff384560b327f6c691089e1a527f1c6910d2e106c1fa4fdf88961a5a79cc30522f13beea23881f0ad648d26a7c02b2d7d33466a791c098eb20845f7c4e91e7123b62ef83410692250c2488be90dee2fbc46587e901be267c487894b09fa10d441d889b11da0f7434d950b162631d40d64759a4661d645ce47a98eca1ea48a4880d19a21cac2248e1520ee44bc82b85671df53e4e50c8a1d14261d0c50a4f15a0c60b22604ca5f142a30245284ea394322b6452a409386de15bc0498813103e01342928a0b138e27e44fd8c95240246ac17e8ea31efd241e59b92de85771bdc900409386de15bca0e82bb012614944838fb1052238bc508894f14862b5c52249079f62241c3c5864b1e29241e15d809306de14947ef8a3714be28542338f93120d3f7e15d80930a4a27dc56b8907920e38be3c68e2e920f29544838a509fbb32445b78fd7924e09d27e8c2371ade2c326b8ce150fb50aee6b880931f620aec5068a230a4a289c1b78a210b5e24a448591c09f9325a42d740938af205cc0494fc58ab6009a7dfc4e51ef2134483097569f7754dc5f54fb5851e21a408d805f8f1a017a5f8cbf125213e86248918109620d0c0209188970712845c14bd5833e2f52386c70d05fe1faa7cec52b1fc639122f4c5e91f393e6640e8781276d3e5624f849d00160d8c0b44f7d82863bd43194f79a7f652c25d0c60d0c1604745d04f73809e3d762b284d083a307440904f5b8c8250427a9c785241d39c63928e7123c93c6e01687272571368e3938da29e0718c496884889dff18cc3ea87389df7385406386e49de71bc45374ed789e2135a764c0750a413b163c9813f0c8e104a760ca2d0a6228f275fc71f0e3a00ba75bc3891dc93ace3de948f1e053ac627190669d5340345b64c2b9856174a74bc04f16d93a4614691311c064c4a747ca0b1d0b000c4fd4e79995240ac18b84b48ff70c3c18887fb005d39c670986968ceb19d427e48f3800623cc348868f27da00849ef48f380061b2c36693df27da1a5a195cc290f1a38bc3f28657027e29fc39a92cd0faa0dc43768785046225c41958329065e1d4cb5c88f313f648044b1c5891d0923ce47987d1271220b2479c51b073a4a6a0add41f02b50cae3c187851a3a271c4b882331c5e277c32b821f0c1a182c08c833706520d7419593f514fe27e40138a03140227ec38085e7092223cc4b1857f16b620844fe4e618fd207ac3f64e538cb22fda6dac4670a5636d2726c49503c938f6017859726bd15a64c58b990ad20bb43ee4e358b1244fa715c6c91c471f643058df788463f625cec7dd0ad23f223fbc9ad0e6f08ec4ff89f90206123c260cb9d2ccd129670184c128c10e16045973a83671094266404d85d208ac026828f04c600d484a4053809a001c00283851026015c24d8e0515c24a240d98df71f8d01361c2881f1026208411582e90fee4c4c026836f094a0a3c1308263007a014c5da801f1c2a0b345df8689033e1a2c46282fd00160c1c93f961706622cc42cf8457025204fc22c848b0e6e299451b8a271c46291239bcf091c5628c45278a410e6e149c90f4e2b9c5628ec5248a2b1c47388c8d54e2b8dee4bdc3f88a25148628d4711c9a5125a343a252ce230fee4c4c36f86c905d208ac026836f070a2ed485c80091f9e1e9c25287869c470ba41158e10809b1fdc989838505d201345cc86dd009e166c8c387b30c12135a026c04d070938865398a6d14ca4a1450f4979899a13442128a7a8fef0e14409822b05d21f4470291ed0fee380c0e1828f04c11fde89c80e90386002c4bc80b30fee098c3d887a7256e182a4bcc0530046098c8f184230f62182a1c2c2e90fba25e41c280031c0b156402b497985d21f6c3ee84271bf208ac00287f71f92008c6c2803124b91fde00e80b323c50e1617487db0fba109c6fc822b23da071c7018023227202cc07491e2809b207c5028813141620844fe82e91c0a0e144fd8e210a4a4c4c026828f04560ba4130826312f22314027945124c5013611582e9052646ecbca82630b36013402786cf1b0a021c01480bf0346498a1c2c2e9104227f44098a0b103e2814702855926261a6424d822b1c461fdc2738a93070a3afa711c55926260ba48838425051e166a710c2e9104227f44098a0b103e2814702857f092a388469589f71c56139c5dc8e229c57204c505881f140a08ac68587e90fda280c7bf82fd161a539c5d68039093a002a711c57f0456267c48784ff00d20a3c5988895059a) (q (ReplayFast.packedGroup 6 0x5122041c49b0006020c11c8ae1213e57e42d293c118ad2ce60018e0506de1f74a23903d28692c9e1848f5095ef204c56e4af1a886380c36f923895bb08c4184817310161154aaf8dc4937f20842b4485b824e575442d48b1945e22c450e47f98ff21124615488b911602ee05d940c92771e1496648cd938e0a144d648b193b627045bd8a589117503488d80ce910f32444fc45bd8b7a291a2a4c9f9138e15244fd484b8e565f0240fc13927b11d5e2848c4b0ead1dde4eb8ff513a116f62de8a288b8f15fc71d45bd947244944ea4567946e29147c689d28a9b289c5a78a28873f28042f98faf135a003c7f383a1066e0dc4307933b1ec5093e50489f9137e27f20f0c3d7288105468e6872504e6030c2d0951f1dd1041e5a4807f820e16f40f0807f0cb6190c32e8e23103e054491d8ba5246a093c51189cb144a283451089b1144e15ec8e081030bbe0df46b089090dda2f3c2a68f8900422be420f8773042e07b48a686932d0905464ef810713f207844fd807f0c862804711807f0cba190c2de839f02a2207c3c685c701ae159c3bb893b085644d42bc8c87121a23c44728ae913fe0df42ef8beb0fee26a40078ccf1e411fde11088cc8eef0db418886ed0e2a46a46f28d628acf44cc9f785668b8f388c03f865d0c8616f41cf815106fa207c50590830ac64b8c6f28e35140509ae1be8d9b190d054640f9486820f09ac3c4807f103e035c0a88107232d0546135881f01ae171c1cf84a70b7a01fc32d86430cba388c2bc907109d62f640a845c7873e09ac3c484a700fe196c321865d1c46207c91d8ba50b8e05cc184857910161bb493a47578fb637f47c445c783c201fc3218e23103e379497186c30e2a345c347439f80fe196c4fb426b80fe196c4fb84a704d6207c5ec807f0cb64cfc275426b894e16f40f0807f0cb61974711839f04d62bda1cfca3513662dec4e6426b80fe190c0f0865b0cba388c40f826b247648d4784852513fe2b5c56e426b80fe190c2de865b0cba388c2c48151a68627fc643890d15d223944848bcf06fa0d1c2ef826b17d60e7c5938151110d16f60f08f6484d7177ca1c41e180fe190c40f81e1004d093e40f8efb18dd01fe711881f04d61b0c03f923528e21f74168941d0f1a1ee414187570b7a475c3bb87e52c96171c3f29083138a56544f1937913ce160c021824f115222c45af8c25114e2ecc4258e611e2e088c73c8a888e6f271c4d689df04421cda3bbd41d103e01fca38878d0f7209ac2de91d70eae0a0c91a86db0d86388c3bb800301ae085c4458de515e227f44e389ad13f2277c4fd822102062dda3bbc9dd14b629b44fa85e10eed1dd6899856701ae4fba2e3c5c70bc2025c4f645bd8eae207c3c687b905061edca0e807f0fba0b44a3892351c4627dc4ff84eb0b7a2e8c3fb8775110f26ac11089a88fef1dd44d8915b13511dd64e38b7b13f116f640f878d0eae09ac03f92350d86221c01396070b7a2d023abc81f0f1a1ee4141941d04d601fc3ee82d128e248d43618e2303c227fc4fd8a030bc212544e389ad13be040c4aa88a91bb11c3e75f8c4d005d159e8e59071235101fe13586db103e01fc3ab85670f12202c0f89267042d159e40f92670ace09ac36d807f0f16170c10b45c7a076274203fc81f0f1a1ee4148807e86db202c061880880ff1e341b6881f0f72388c13586c30db6318c03f85c70e1e1dd43fb893b805e16843918b048fef1b6c70187e50d8637941418bcd01522b0463190570a4a1a6456f83112352202c2bc86ed0eaa280457887f71276278a578c9d10eee27a249dc7f7138a26ac4f389e51a6624ec89247f780262d743bb89d5139a3d3c6b0893506e23224767477784421fda3bac81f0f1a1edc13586db1c06388c3618c6309d51c3e74a8af08b8f01fc2b3c78d04d61b0c7118de506da1b6c7018ac118c6149434c89c70ace27fc5d18a01135a3c246998935165630944539615044646da2b3c9dd1386296c532870f077102be4d68b7b13ed01fe2e3877d04d61b0c36d8ac120ae2f34054878d103e1ee42b3836d1c461edc0578e0318c613ac4458f090b3e2ce43ba84eb05fa09b403f86ed0fe62684485877709c12ce64fa822113b9171e13586c30db6415c5e680a90f1a207c3dc856706da1edc0578e031582388c63184eb0b8e222e06b871b1b3a314c01780c31015171e2758ba31e12167cb2585c70eeb2ce41d5888b0ee92ce6772888b818a3afa2e3c2fd04da01fc37685c70eef0dc431b45c79672222a03fc07f0ee9159e11882c9060e09b475f863286db207c986426b8f1a207c3ec87db016a1ee43db85670046072c3bb85c706da139c1d58f890c2e18dc135878719ea524a2b3c81f016a00842b3856b083e59e40498df305e5388e369864f103e388a6fbcdf70fb13fd64e490bb139506267fa8188a237503400f80af27494146328905081bf17ac48880df0c3d08be116822e90671f7441987da9ae30bc46b84765a4662e7482b87649c17382c2c1800313b942368468f469d870024761511181861682877c8210eca43841788b98a1d743ac2bd8a3aa1d7000ca8750e98cae33fa7c4c7d91f121f6a873c2170ee1438e87382ef05e22e6487150e7902e4382871ce0123bd30be61787e09bf3000c40b857082cf37e43649233167e2ca405a8166a1c31f6c3ee86df1c01) (ReplayFast.packedGroup 6 0x50407981152cde54ccb2f4143821e5eca01dc03b076e0fc43438321005e050c004879328b50c861db868707e20c8401d800900661b349c4906b0d961b04066859527b61e04a2d80e707a22c6c3078631074a0e9c2ea43d18c7e515a1dbc321007600cc3669389095a41ac1db85130d2e384c2e2802b0b22147c1e880a30c72513422297e68b8b002401797ed28b5144e3939253005d0ede0cd8a8c864300ec366938920d6126cba683211d92245a190c6cd2712126cba6906b208600ec00493db0d161a1c017814306422d8cab690ff28b618d43c1860501e50c863018609064203ca01dc6cd271212b483583b70936410cba6815b001601e4025852122be4f6c301803b26a5056e24d83f306ba056a1dbc6c1000600cc3669389095a0edc00584a125760fccb03857911461ca428983711c961e4c39a965f1556598a289c96b0c0618d21dbc793215100ce3669389095a41ac36483b7000a001c25180790a3a5d347df8595004e1e2c31e938126a61e1c8ea80330b8a143e17a80b6876f1b349c483b70016128495d83f32c0e3efc013878b0c7a0b0c54643b7876e1b349c484ad20d61b2c53d80750fde009c3c5863d06421e1c28c89170e4e52543ea43b78d9a4e24835873d0f02126c013863d0a26147c1f8868717ba36347bd850f09d2039c017860f019a0eda289c5950b22144c48bc02f28ce2a32287c0090286143a39ec78d1dd912b6366906b00f612b439e836f0936507c57087ef1f7e012c90b8bd48e7b245c835807b0e7a16542c88ac1805e1f3e1188f388e7b281c5708b0900061b2448b857920d61a6458c8ac10e7a293c63287ce958301ec1688bd50af201ec00186991582282cabd87ed0a4a30d25a0c52523a12c66835807b05fa2c641688acc96332c2434c92d6962f137c5838b1495c3245c835807b0d9a2b82584c6c914112b8624d941f0a42427c345823122220b3a560c07b04623ce40178e7d060e02d4167868b1d924a24b074959889a5a6a48bd06b00f6245c26f8bd5016a5aac28f4917a0d601ec5c196af001602cc251931a895b41ac03d86cd0d9649542568bd50d16245c2918b832921245e366906b00f61b2c92a8bd504562a6c73e8917005d12b62569648922f08aca49919d0f0e1b2c83592552c3a3a1c059826f1bd9238e2478bb291ab00bc3938c2c89531de43e284a90bf5207e2d490ea8f4b24cc73840ff849612d483680fe8e73026405085b08dc3175c2ee859709091b7e65180f28cd33e9c1758abf1ba916962268b148913030c62f405180a2199a1b9c4e7204d0186522902f149d01460308051006e1b841b98661029e000c01b929d099e574c6f28e2110723e4c48b8d4514bd0dce148803700060dcc3c6882d0f710dce02884e5262d0186028803700061e2c325835109ca0dcc030882d19fd0dce028823986a2139c00a864b0f1608e2041cebf0c69015e325829106e6020c636405180a2009c325878b00ae005411cc291027e0dcc636904f010707240924057806e014404180270006015c11c84e922fd08e64ff8a0910a2263450185e113f2044624785a28107009c325800316322f9c01580290e710146a5d8026806f01440418ac1006e08e4177811121e2009a01bc0830aba157c560807f00a2009c3c5800300ae18f436f860b1612524c3c385a52926000c01b83292b62122201bd493118e002c01b85228b4b38b4244832912e108e602880270472169410f92cc8b4b014404189ff0a4a280c4fc89c70bc2123c79a42398106154c11c439f8c7a4342088c7850942128c088913886a30a448b740c7827e18d2041c08300a2009c3c590a88107014401380830f16000c02b80c70c7a0d445cc914111861f8430687872aba37f21a8c051004e031c31e80830f160d4493c80510106031c01383510c7a1e2c1cf8f2b00ea317c48d439f810601fc0288027018e0d44004839f0c7a1e2c4ac80032bf2114a1cfc0270c7a1e2c41091d512b10d4631e878b292614841ce851b014e38b481b88210b41031e03f8051004e020c0018057073e142441080c71c2a1f84053851f0a421284afc800b2bea207cb7640c78006014402b807f073e142441080832dda01fc02880270c96000c02b91410f161e1c063949306a204e439c93d88747007c70a9624873f014455140c7800600a4afc97f4810701fc0018051004e1e2c1cf8083018e1f8402b8aa31bf90e7e06387d90f620144013864b202e08e4b1283e7294a304c58640c780fe0144013878b0006106c041864b0c7a1b9470a81d30fba20843d880c70473014400180ef80ae5bb2041c0830cd2231a041c44f0e72597401490f480a702c40e7825f05e501460288de31042156403f8003140a280c50589fd2026014c90c94f120e61ebc27387a513ee338c23389a11346250c6c1960101062c5c4ff40838ab2126c1ae83651f0a230c3c380ef23dd014e0288de300fe000c5059013104227f45018a050ab2126c883916109ce1e94ba989f719c60f3423389a1133e238c4a1894b2c023a9c93089ff07460cac1cf40518ab2126c03f800300a62ce44108a051406282c4fe808319c626844a18239220e45843d784e70f4a42c402896010a42007c9a288d51e0508e62ac8a03167220844fe807f140a000c5058583066e53c403d8239221227fa041c559000a020a11cc3651732)))) (q (q (ReplayFast.packedGroup 6 0x8d4005835d1ec61ebc107872b0d0e0e447b6420f841e202c1f793bc870b1e2483583850f0e3bb475d82351fdd0e1636084a10d92144c3c48143006641ac34c8785093e1274005843f097e130c50285810b820e141848f00870b0bd425183110709128e3c2881105025254226907e887f127424f87850d961b0425085130916050c019906b0d921a642c78605093a0e3c24f800b0f0a1e244668581140a17042e2817927ee180c17e830920f218643dd826d01e6060421f853d0f8e264c4c6890b116a44142518a012382279221fc9cf13ce10fc2564619861212343ff8457079a27f483c87c71326242c5008f1d1f3a321c50746038f12202c3d88f408b8b1e24188980510151706376872d0e564ef401785c113fa41e4713846713ed170603984de8b57336c4fb458f80161b042508789028600cc83586cb0d921a643db860f119a03d407380e90b02022c3fe82808a7b275c4e689d31352237c4e4408b8d2e0fd4015844d01a22b3c17a808b0a7a149405b803d0b1e14ac4e78dbf13cd163e4e68dbf13c916065388a63147e270452688df143914f629e8927172212e4504453d9412271c5f989e513ce15ec58545138caa139c1b1801320a6523225cd0790f9512b688282d7117222ec456899904921f3401e852509ad128e4e4910513c112863c4881b08130c841dbcc0d062238f21c0c11501e50c8640d87891ea2202c396907084e33ae4ae6414384521b2c14789911f6a4942025d4ff144d00ce366906b095a00cc01d804b04e2185c7e2849b16c6013c0a1860909a21e0c3d6826484e300ec025863d00061b243608033128d012e01d84ad000608a40258e4b0f26128c250800b022a0514079868928b6353c140404b80661b2400186c1009629c453c8a752aca066e6cf8a62809700cc01d86c1095a1b34835869900961e5c4be8b910f8e1f1416885252a2e30ec0a1415b98ca293a0a1c49b02b63ae4633404b800629848258a6f14ee292c5b1836317ea286a01dc03b0096126c36684ad02b601e63c990a90dd5012e3648033095a012c03c8a7513e2292c4ec8dc9145901e600186c90d8212b403c966f0d321b242568033007618f403c819b2fd6278c4e287c50086264c6dd8c91097212340a1419b800600cc03c9082828752dc7ba40798d9200cc00186c1007601e427586c10d92000c806803a80f320b45a3404b8d9200cc34c804b13b6273c98589ca80971b2450486990d9212b40198f6720b500ee36486c1006612b434c803b00962824001807913ea27ac4e289e70dee54c46468dab1b3225f42d58d8880f3000c42189dd139e274c3cb8d9f12fa25ec2c28b9116be440c6d2404b94e227bc42189d680771b0401984ad0d9a00ec53786170936056c3c6873d188500ee01d8033095a412a01dc6c90d8200cc25686cd20d61a64a0f815b140e28040018a0b09362ef400180790076012a03cc6f7149a559450e8f8b2c75012e4fa89e117ea279a01dc6f709362ef401d899f13462e446c19319263e336c4e4403b89361fa42bc8c7100f21cf400540338d9a4e2419086c9006641ac256815b0076002c03c804b116640942e082f5125d00ee119906b0d9a4e24190849b2e9a00ec138802f0286066a138d389204100ee3458ec928cd00ce36684ad0642056c24d8033007600449c4906b16c6013c3048381001608b44348ec704ce029c13893cb0a410e06027849b00f25dca190c033007600443608321070229bc8c28283051631444de438180660e045034205a206081472343818066000c01d86c9095a41ac046838113d6289c5318a652aea25f44bd8b9116be238c2e243818702000c505438198fa282437b808d0d321f1c1c089e30f2e0bdc4c1897b1b3e360c5af932687031a643e286f721b20e04204920487031bdc046869915661e5c4c1897b1b062d7c3a3910323d61fa2190c033000600ec36486c10b5212b4279906b011a1a642898321145a278c5178a31076e289a190c6990d821b24835808d000612b4019803b0642144c2d484f3140e1e744be898312f62e446c18c250a7a27d453c8a6505ee43641658ab3124223dc1c092bd0b1d0e0678b9713070218642c0453d8f3a25f44bd8b5f1722123c5d9853d13d6298c2e2d10305ee436444f453d8f3a25ec2478bb312fa2dbc4c18ae91b061bdc5b3853d0e8e1d240f3883510ca23d464d888908d2081c1be80df02610c86019800300761b2436084ad20d6023434c83210a2729c45398a2b14de297c4f78d3d0f8e1f1416c854319361e744bd8b5f0e1a238c41a4321807600cc1908a61144e34f401d86c914c612b44f5803314c241ac04682f721b22d2c0018a6516be440c28986fd113d144e0018a650fd23eac3f543218d92000c01985a9095a13cc835808d0d320c8451689e3145e28c41dbc7990dee25f46d58b910f8a4364a8143218066000c36484ad20d6023434c832113e227cc4fa87990dee25f44c1897b1b322e446c18ae916be1f1c17b87490c4206dc88088368643000c50580330dee0c847e987ea864300cc00186990d821b242d4832120d602341db8a0687a3012413143b785fe1bdc3cc897d130636645c88ae905ee436441b8620864329e453a96530f3236ac4be898312f636645b78d8315d22d7c95e8621220620d48a3837d2215066e0cd803300061b2436084ad0d32) (ReplayFast.packedGroup 6 0x30ac6e2821f0c1e0cdc4814c358bce3932481c903216e28a2615c9d50bce48524d4ca01101f206c61a458193be206c2c0880f186a297a407c4e91432000c51d84e514560c84533881b0c2a179c40789a914e2574c2988d3493532a747a886ed24ed203e1908a670bce13a450c80031476139451587e516ba206c40790f90c3e088453890ef13ad203e50c89091282321c2bc8e33101d187e2988b6f172243e41128fa105b21aac3e6458193be0c8427484e510361e24001807f0c3e16045358a5d1472285c51485311162193c3dc82830b5a33c44ea48b194a655e463c45818c3e160450047d794a255e41a393970f99187e40d8b968b0301fc27280031876179c2d484e509d20c842c0814b00fe277c3f28b5d00061f5c327861f112a22c44e689cb13922744abc853118f1187e2f3814b047608844aa88b1122224d4a538a350c3e284a3ebc81b0fad160603f89df09d200543f284e516ba206c0018c3b0b021974b478c2a8b0301fc4e089b10b023cdc44a89a898770a0c14785489873206cafe8c2a986b3b74615d0711ea1308e40d8b27238641c2609c64b17cd2fceb0b807724b20dac49ed69b1235187e0078941127907a630f81e90c352ec606093608e7315ec295897d130a2e4449687c9037e243c24a8739122213fc64d82a129b120de3558e3b106e339a5d2c5371cd92e4e40e8def20e22022063c647018d2e0e295968696c31e7c5b0920096c70224a4f4b498c862064a18871b03522e5c3b68311088e00ba59ed57914112cbe838880e9637108c1b44b19980a1c2c8ba4b17904635aa008c64100212c2e3cb8b9325a52c1e3858b5295eb443c89b4ae18bbe2f3c5c88911177617e611f87c6895f17e42574869904247521e8c82d1e3101e60198079029a18321cfc63d073e08a41478c5110ce21a4009801f05e2121c1e84aaba59a25ac1198229002a015a53dce61151527c67308c2093cb13948bf49c59f2a4f924dec2290f163c1459849999d8e5c824c8c4e71e3125fe073811e92d70224966458d8b1a2ec24acc81319e1251e412878d23ad24f638288e088131e34204492f8c9e2cba490d40717ed1f8e3f18b3c922f38ec4d089431872188a47ecfa712fe48ca470c37d11c224242c3846c91eb57e46fd827a91e70a4465648ed8afe149c24882bb134236ec47684b0917715ec29890d31bd11216242802b088e448a0b5c0fd02d621ba3bac8170ee922e62748c7e8f4b1e443d248b5827e1e4c04482809167119c66d874f257a077c41a48a39dee045403b47758f221dd2421c54500823492413c79d12fa2e442a195b711f91eb68b197d482d71de43be816a8f4b205c1db8c0d0f2b41c44064783a0d62e82038c0712dcd1cf647d898d09661f345174737919a1cda107c077041d1bae2ef90068d17179c71a46198e3224f2302c7950265118606084608c071c943d2405180a20042283c5e7184507ce0f98506870308b41c045c58e263bba2e0c49b18251696392868e893b390401b4089a99a25c203bc49d104d002e03b800a80e301c4005407d80fa002a01cc039001500d601a800a806300c40054007800e0222043c007010d001600280868b1f27045a28a1c8b0326cc29889b08acf2d6c4fd453d96123fb2289c8170ff24522287c10f02ea05dc32c80148973350c66d44a3805a00a42d08af4877300cc36486c10d32050c04580a3094612b41dc8a63147e28bc53c96530b1248044d0890b2e2628742748c288773195c7178c29077228ac513909514410ee65d189fb0a6212e43e289dd132636ec1dc44b98a6216245f892c3008640e43f444ad8d321b2401981430116028c251881b1c5d128e4fc8a97094612b43e289931b762e8c2598aeb1922382a256ca3f0af62932251ca9709461f1450444a3932636ec54b8ba30966434c57540a38116028c1c2c4e51851028e04583852c2e028c0a180330d921b0434c8a0513fa27ec24a857b094612844fb44a39252249c4858b91267214ac25c44a19a22127e2958a08870b022c32b849f093a413400540a38cae3e54a46408b8942144c3648a090d821b2c83580330116128425180a3070a050c34c84ad0b1227341e789e4895b41e472197e0814713942b2878d0462585c765849f0016028c25685d5090a110c2248b14895b067c11884ad014e01cc16385a7160e1692256c4df12b22c5a051c0ad01462f52251c6c10d92022c3c684a1070a1a644168b3d140a3dfc4fb8d4513f912863648a090286271c4fc86990066010c5f889fa870b022c50542358ace289a107d303065a3d8a045c6c900661284045856f0f12050c835820f070a195421f8f6306ae002c11a878700aa00e492f87b3181a0524140918f061203442874385841e022c25084ea841f12843608033002628141078a0113f627f44d688df13ed083e019808b087e083c1c2443f9ade562a1c2c65509421e240a186cd0d823d8c7c8802d0e563ba40d088110d2e23cc9b583c8841f195404584a10f12050c01986c1061243047b18f911d6652d2045c4a10f12050c019906b0d921b0434c8513070a083c3c2849f093a12ec005843f01161ebc3da85c51012202c90d93f7089a0c24a4a408b801612840a1803320d61b2c36486c10d32183c46680f501d2022c2c0443f940a17042c0420f870a144c250878902861b34b0b87871dda)) (q (ReplayFast.packedGroup 6 0x28ea423c2290f1234020fdc8470dda2a741848dc713be15e401b9213044224ac5338a3b2a6e12540fd436d80a2012c01b836d117224e450286f515f6280437789bb11be28e249cc6151f5d22e63248655108f294452986ef14a90db602886ed06da19243abca03140a1bbc500436d8be6371c3c4881306da25d40178451153a0c244ef80370cce33dc3ab807726fa280c4d68a0513f6271c1108d588eaf204c025803709d62f643ab405180a2000c505901100a2000c8098a6c80a30144379c04b093f404c505405180a228121a2c49f13f50146028863d0de627f40efca0920fa27fc4fd89f71a7637a2028c839140a077c001805083bf3b8c532405180a21bcc50286f5117220e40ef8a6514ba28dc0258afb0a5634ec6ae41df8cae1bbc51c8ee300962bec37789bb11be1bd2028c6f3140a1bd445c88392ba63794333805102960d143778ee314a628e40258afb1dbe077a1a2cde50dea29945288a3700962bec29581df9bd224e4423834503bd24ae5638a008deb28543778a1684d7125413546f3940a280c32a95d30c9222e46f288390cc21bbc37986f514ca29444dc8003009628dc57d852b1bd224e44c98db1294e4a8490980f50c9208a41478265007a33741688003146e0e542bd849519ca3e74481cf9b166522e65318a710dde29aa459c82115f922c631e860a911700f4168861e90371c4c348480f852220b44a74135805a04d48fe47f98de2498216ec2dd21962de23ebc78509991aee41a91690d751ed68588b1e8f5315ec2c18e8e83bf119c4ca89971b0624b43a3874f036a077c72782091ede22cc450475b857634a45f4473d86c6195427383cb078e111449047238c9a2f9a2c5c6fd0b163662161c2c327361dc2250c9fd000627ec5028467135a003c7bd83710742239449584a08c3f08a470845db8f1e18e4140872f27dd16e62dc84d99c060bbc26c45b9914616e45cc804f05e213543048cd28b73176c2dc8ba68bb7228c26a85b986ca589226cce03023a1364669451386ba184226cce03023a15b45cc84cb0c211026578822b0812380c2ac87d1023a30bc30844098456228c9898c3717310f0e2bd899a8643008436e9354858b41c49c7802e83ff28ec89289d6817714dc42c404b9036102416281ff0176012c84786570caa206c5a38789125e000c50289f713f6280c4d686ef06fa12540078d6120b215e422c85db0052557c1888b2e858b206c02580bb168e28020ffc81b009602ec5a38ffc839b1bec26c40bb839a187c025881b03fe1c6c398872f101e41c4017802b017507fe30f804b1036423c1628f5103fe0c84390875b1cbe00ba190c81b0096073430f888b00561fe2162c1cd0c3e41c4391881b0f12012c3dd908f0522199a0e6c61f0dda27fc025881b0f12000c289857920e21cb439187311bca1eec45c82830e7a0b144ef81cd139a274c4ea8d970642125428485250b723d3c49a85fb066e523c9d183c28e7b0b14001873d174608ec40d878900961eec14188b90c3e144c838872d0e621c8c4ff89df0642158c284473d8e7a08ec40d878900961eec14188b90c3e144c838872d0e621c8c4ff8003058a277c11083210a12158c0818de5114e27e44548d2c8e7b22e44d646bf80721e1a289c61f0d7e012c40d878923ae3c6439e840900961e249ad955f0a251cf6025881b0d7e1cf4aeb830d08ea176a39ec81b0f12012c3dd828311723c648eb89ff000610244ef8bd906411afe40d8f50864356e4ae98de5138e1afc24a832113651afe50286bf14ba298ca4089b88d7f229c49a8f588617202c404830b20e1187e40d8789190916dea64836d12ea00ba190ca3f1476520451c42c590360c240b985990589073640d804b17b1047e58689771ea600d4a56925a8097012c08f881b061e0c4483881cc83cb177c1a38b7d0fed012e19089df023e1f942728b5d09d2206c3c4800308120c3c838804b00fe2024376861f1c5e0a443dc87a90a1216dc29289f703ca365c69f41e59bca08840f28a5d14be294434d843e8c3f047c187907110361e2402588090dda01fc204832113be1f942728b5d09d2428c50089f72b1a56e40f245b7944e2834510959d13960884726404b823e0c3c188802f20e2206c204832109ca13a43c493b513be1f945ae800313f2282435f8b91009627dc4fd861f1405012e531804b14bd16060b3908c887f0d1c64543218612047a025c7c114ba012c6ae40c9819228a208fc81b0f120c8408f8c23101630e47a8955f058b165c8b64285942e396c50c411f86421f942728b5d09d2206c00189df0b02047c3e08895101e16dc21f89d3142a289c02582c5050a1f5c71789b8887f1ed421f89d52b46272c4d489c8887f1ed43e0822105ae10fc50b8a0d0bce1a742988043114e1cf221fc7b506fa4d9c61d843f0a6238bc45847b5939a1ed450745b78b6e240c1be8c3b185627343dac2210f6930ee514937b139530ae2d689d52b4626a630f89409207274c51b85ad144d1ed651b949b147116de50789c90b5a283221fca39145227544dd82850b59047e2c0873f13be0c843f284e516ba13a440789a9023e3f94535894121f20884b49411f9352203c2c0832109ca13a440d8a9d1ea241c42cb85b703fa1f743ec81d305a23d442bc873f153a557c3f28b5d00065834284843f1c5e047c46682770f6a) (q (ReplayFast.packedGroup 6 0x2e4416b87c10c32290404c918309ca28c230cc24f17220b5c3e0823b00964c643e48699152e0da4572860b0cae23321b4c35d09765a7a127c14f1722282c001804b049e193c1b4839d9492411451d436997220b5c0a78a0b0f92149402587c100062a5c938897126321a643c688b70442396c76f969f00ee128c1b4828315ca0d9446f818101da327c154436980ee25c400183691fda237c9f7836504f2039c3084369830203b46c782a8849f1e345e88b910f7a0a0c98c8b2d0d32068607a860c829f0684127814f09ca2e4450293190d5a27fc61483ce8343093c0a784e517a20b5c110882506d227fc32787bf05062cb412480f5007a06821b4c14f17a259a4b1c89ac83431394327892f0f023d7458e414f93fa1e2c12788b717220b5c3e082211cde4c643e48699082214940a785f3034203d40de8deb1eee21744428097029604241a280d9210e53c20d0c14f17220b5c3e4852516aa093c5e882211bb2093401e81a113f60a0c6a5823b22be0d7446689f70f1a25c4195858314020df448b41a18f16053c12782d717222d544fd8a032ac60d74b50414f93fe2e4416b8b5513f62e4498c957905ae1f2429286990f16093c5e88221052e126c60888b1049a00f426a84d1029e139c1b490c30c325ca400f8021146e445c1ce845525b206840ea48b197224c6416b87c912c219bc2088e6f16aa22dc11080fd10ba210444e887926111e2e5c8878b2e8a28123c5cb910f824c6434c82d70f92093c14b89fd140a27fc1a28e5b029a280a127cadb004e2f445c88b6f05ae1f04110823b052e093c4fc878b2e8a28143218825116232643df48b189d240744fb478b93f2009c3c5861517a22e4416b8221052e27fc7d78aeb140a4c6472d8699140622c430680f515623764b39828329392bae4128c991e652b6e5c887c10ace354a564c2d704420924596823b0086569a4b7c5e1115517de01e824d01ea25ba072c5f701c925d61b184e309ae14944ba861086370c6c80c4ac78a6e353246cc34d11b20e0a51fc1170452099451ccecb2e4115f65f38a7f027e418222fc45f0afa16ba51bc39d0b42146a507c79716ae1d3a4e5c60b2d721b9a4d3c04f173120de2f287ab844a229a3a1c4d109a61eac1b446f58d922cfc71590a10fb22fec32c8c60807f00fc3ec409997821f2453c40678132027403346858012237a28cc6a9106d0f460e789a6829b126c4b7814d2d3d0ee61dc86490d090ee601d91d285eb1d0c35694ff0f89044e0ff8a4881ff195404580fe8077283c00980ef0caa282c01d807906de0bd408989d7139627349e889d5239230cc94842f5947e29c453591c9134236ec4858f232f42399454b833706e2468a089ca050ace27ec4fc8a0319262b248e4407996ca282a01dc78d141e03bc32a83b9004e0dbc01d807905ea25bc4018055292624c40898ab106c233d434880230a3214341d38729016e0f4406688d48773283c5058b6501de1e3450786552c2e08c46b780ff1ec61a641dc906b066e0d5c00587cf11aa0c1c16782c90d120b440568f7b018a0dc42bc8ba3147228dc4ed89cd0a621bd251bcba3146d28e651787c71b5a264a51bcc27173d03fe30680ff0c15283e07786550d091e9e51c853114511a16678900b111d121e8f8802d20fd03fe498836106ae237a077ca0b0caa121c0778a2120261e9c2f9839517463c244668a0f146e28cc4da8a23139e2bac900852f0a6626846dd88ad121603fc3428b9e946f27e429389fa94432e2436489310c1640fc34a4a159a260cdc2d78cc71e2d214e4d2892d1342242c6dd8d13243a214a507cf091746004c5078a331446273c64a9200941f1fa456487e913422694485892d0b5e138422c8371078a26e619b8867896227e23d3c65518e903be243849d01dd121e32a804d090e400c01b44878caa434443382f1090e183c1ab822904c2099c0248bfd0fba1e9c9f944878caa4344433801f002604544dc90ef090e50ea4dcc65521a2045443382f10092187a4d9cb890d922ac4305907f06c20d5c01691f111bd26a61b883c6933737a4a90899292ef0b0c348488ba306222c8c048e1807a187a457c37d115e2f4457481e911c125d634c87cc91731e34b0b82311d9601dc0cf88df1fda22e208fc28f045233e408f494f911e26f433349399daa009a05fc0bf000924ae1158271033e2af45ea48df8d221a5422783f491731a9442344c197de195432489df050628045d189ff135a271c2ef810304421302129c253004d211eb4d82c68ff713944108bd88eaf0a4c75246f3905a1f8a0efc6f300a3077c3ab849f0f82211c806884703be1d5c02887fb0522022470b4847893e5a8c4fe8051202628143ab81df093e26b450186ed108e282c3e08003068a3cb43d490d313f1211e3e0897309ce128414783d113fe271c0018d7513f62b6c4ca8e4489431e2c25093c6893f1d5c02886ed093e0db450447418ff652fa37acf1726822422250c4e729ba0d8c03b80e70c1d077e4fb89fd0dda01443ab849f06da304c502849f00061d5c37684a103bd0db63c58dc7153a204c18780c30f7200bc13684510c6909ae2c191e10b621d046e889931a290146809805083f7149c751405194161bb402888131b8e15e401b836d1c5e3ec43258de503f6211c09488b90dea2804377826b147122e650c8a5f04d6) (ReplayFast.packedGroup 6 0x194c1468c5095f704dc9f5447f88fe10a2444d46d00ed10ee5588610886b014c30843ff8ca241d20edc3631ca635fa0a9c14504f904c609885e70dee0ffc3f489a1133e250c4a5861b086a3b62098c43b03b621944448a890dee3b645a78afb132626544a18bc51b06335c3cc874901ba054c0984afb8f8e1f1405081b108062aca0edc5e70dee076c4d190fd2202078c57d91e883b71bdc6c18ae90e92076c66b4bcb8dee260c4bd8d8316be44043a44b2d83be2cb239ac7930e692f267ca934e965f08c4597802e9267046c146893324ad2f0636a8612974f495454d4b938142151a5bec02904622cbe1838c56965b3bcc5344b1f94ea330452b4b0d8936356a569c27d04f604a45694afd8d561aa464d4a3d94965dd42bd800314792beeb2189648a5b141428092410a5a2162575c86b11dd2b9612f825b02fd16067c786570b012b6e7288a2695a70bf49fc4a7788462fe24e6c9cd25be2722520c7a913f928ee4ff92a1140528de51d8531145528d68a29426946712442938d2492eb010c62d49338daa3a0a48bc11b1652184a458d0750232380a44ec3370cf1094e01384e51042094a0f8c64518ba07c45cb4897851e1e143c0811f24bd22160cf819700fa01cc1f48022910700ac423481b9bd2284a3ebcb91121e13f41e68e450d3216923c5c0211c251a4e11892cc8cef150c79346278f1e0b12302c4d909aa0d947f48cd2858b20745c98def0e420b122fbcf9520cd144608d8cc889f7002c01144f780ba2e12255c28d0cb23142250c97106aa1f5a244c35509990c8e31f899109421d4c85242d78dda2d82165c81300750ae6360881a82df2e240b790d10d92182c55889b3082e59cc701962482df2b4c0b742b18f2618ca155c1c51c010aa63c38331071a112c4998f1a84134404104424d94f2589c15c423d8e92144415841bd832e0b320dac4e30f022f2a0aac02327f62f22099c23d0f3904260da8e1a81cb195c62840db8af258d4ab640bb865e1d4c194862680df5ef466a405d81b6282c02e88b117220b5c3e48bd104764d74786809700de039202ec8b117220b5c3e48bd102963a645c8931905ae1f24208805d037a22dc110884110f202ec640805d17224c640de82d70f92104442e889d10b2220c4208879116e08840848cc126110396733822100ba2e4416b87c9263210443498911037a16a45e88249095602ec2a3406f80ba2e4498c81bd05ae1f242088011116e2f441108ed10c0a0a1cad682491cce1af403784ab01c902ee02e8b91263206f416b87c908220aa405d40e589f6151a037cb912632026445b8221122204cc33b910480bb2f4411082d700b900465e882d70442004402ec05d1bb1004600888b717220b5c06d873f1cb6435c3e49319082214dc42e889d02aa13ec4428221122203940708a0a802301bc2538b9105ae036c3e493190822435c5e8823b002209340a582872106399c2d48546849b004427b8b9126321ab416b87c921ae396c45b897480230a5c11d8b910132036c39f93190d321ab416b87c90a4a01bc253841121ae2f441108a3d14ae597c72980110c1a17dc07a906f049a027c2a385a909e101be5c88099122e036c51682cb112e21cc9698a7706460b5c3e49319116e2f44110806f049a12ac3c5891109120aaa48bc3231722036c39f93190d5a435c16b8e5b0f9222dc27b8917146203844bac06f012a46f40aa80d922ee226a037cb9126320b5c3e4841121ae396c45b884110ba21e444e806e922f13dc5c882d71cb622dc96982cb10e6225c037c06f02a91e2e5c892d300dd13de16b8bd124e5122617f905f1fed0c8e5c882d70132036c39f87c92632104486b8bd109e6460c29b8ec114622164070927305532e4416b87c90a6e4c6420888b7044212243c540db916e2f445c882d700060aa498c87c9082222c41448b2d1cce06f4420885d10f2227406d831b1cb6055427b806e863728ec8c18a2a81b70aa45028b9105ae1f245e888b10512399c98c8411165a06f442e889d116e396c06d815585ae088415591bd03c6055206dcb9126322f440a788b105122cb40de82d70f92399c1108411094e16a42a384fb1222036c03582d717a22e440a788b105124c6459681bd0f92399c110841110ba0924191888501ca1e744c188e50d5a00f407a831b1f5a27fc4ba89f686472e4498c8bd111620a2459681bd05ae1f24733841110ba2214072832320c913de16b8bd1172222c414487c91cce4c642088221165a06f442e889d110a22dc24a879f122225ec07280db184a062c27b90ab20c922c604c8a068f171a4c488478994561ab4512439d903a1c5465342a98f122e4416b87c92632104434c814f103a000c45b822113f624443c5839d14061a440c088b1260e0aa2458c22105ae053c40e8b9126321e243e48411000627ec488839d14061efe6069070873b17bc355839c8f171c5438d8a0321f228023c4c0031ec918665ae8910873b22dc7cf86770739122627d924101b246f20a7c00317220b5c3e0814f14660d143e44187830e1a0a1cec06b055d053e5c882d716aa27f204cc14f01322e4498c95790912012c45b86990c320e743568a43208a28d2349c1bd2986039230cc78900962064618871510160bf406191050b420604226869281330264244c003029f053c505424f9c5a122204cc24f029e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1306135800313f627f450289ff1402271c4d68103133512b625884ad24dd10e6118878d0fda1fa417e86ed2786598436095630f0e1a445408039033a4d82192c70b191509ae1358a0b094e0c944fd802706de1b1c4ef9083065605f2192c26b0e7e27f4505853b092215fc26082970c3e2d7c46487ed0fd2398427e84ff08720a9454488a70cf60c949c385eb1951187e4fe853b11f626343e4953905a208a470e44c193fa282c2bf84910a76277c17a823111f626343e482d1098238744e344c193fa23ec89242f596be23243f687e91cc213f421c8c2084d727f4253853b1482187c135802713f62e8c26082f50eca267c3f98b91121e08c43e484ff05a222f23b2ca4104d65f8a17ac4a7004e27ec50587c1273a1d941ca97e1094e009c50587c10a7626844cf8dbb172207fc17a88528983282c13584a7004e187c52089fd0f8214ec17e93c91342267c4d28dbb172224b40ff82f51a561304429939c898327f429d8a0b0f82129c520861f04d60bf49e48027134236ec0ff899f17220bd43fd84c100751fee4d2892d1a56214c4e447f3894e09ac0138ba30c3e27f429d89df2106195c961474b84da373a135c7fb13fa282c324863d1482129c29d861f0fe62d941b789fb0e9628143b587e9132e24b413547fb894e27f429d8a410fe61f043c6882d0f6e13ac01d8a0521a61daa3f9c7c1101d187e4fe853b0fe626844cf8dbb17221f2416893250c3d1fce4fe94a914151d9629d87c11f261d2c6048ad72b091d2e29d89a1133e26946dd8b91125a07ec695881a8cc3077cadd44c1905a38ba07fc00301fd12760fa8148890b35b450844698cce0544284443fa5f2481a129c0ab01a50796754841d090906b69008a0a832328240d68821032201344598a8f167226fc083869913f627dc4e38a0313fe27e42f0843e832328240d689df104227dc0c8849d04a600dc6f1893713fe4d244fc82d1138e010c1108aab119a26b41248b6912e906464fb89df104227ec0f28765140606444ff85b91746012c5058cf10fbe3eba0c1c949114e19f433f822507b20f4c0c1419190421d94501807f03be012c4fd8a0513ee282c2f9869b0bc21fec5d189f9032233a449a804112921fe46268b128307060c55241e593f601fc50289f7002a271c0f281df1406130423489ff10424382260c9df138e08844fb878d05a2130433089f915a230d47d7466193fe277c4e382210096282c41084910cc222a45af8c250b4617b42f7858906f232a484d87f28cc32b1471789ac8983271c03f8a0513ee11a634d85e108d210fe248843e88d3041c4fc41e5938e277c4108b9d1bfa041c7a38ba313f227fc0218b7b135a015c0f28a00835b28243c684e921f619844d68a0900fe281423481ad140511a6274893f0f1a43ec33088210f7621a412988b3020e13020d6c78d09d224fc87d8655009621a412989fb072a282c2d489c71946088c11089df151e1a644ff86f11aea24d45e7894912ca1fe458983d707b20f4c654883b11ee226c23481ad0e95328e3c684e921f61954434825313f635644ff4c459212242c5b789a11a2612cc1a08c44993f1e34376863099330d042f185fa992b0d242978d129923267c48789a11b7614cc259809109fd322e7308a8880af4b34119805682fb2aac013412585221e3461c817d02f62cc40924c89a2d2326a5e9cbd31c7102ee9668be714fe24ec05d8970977b139c5de4c8589ce436c0098b049903039c0a442658452000c66e826501625724a9782f924a21cac0e293350d29120e18496608353012c38d81a918a6120a63fc9c7002225942d589fc98f300a41868c56845b08b496245c98daa172240fc81f1491053634e894d13263b6427a87c4806700cc0a64c758f2e2614496898315de110455c8f9b06951b7e3c28d7706fa1bb45f5869102521b7a1cdca1107362912638c6ff184131be0f38c2098db296c536922114e517fe3bd82231eaa17fa481c56b1c061564a239293162106562b58e030ab206543424477871211dc1e441c992063b620bec17b039205f20f8c6450e3607c4a624b279032218e14b8863164d081637f820498d70a3c3c68b8d18864cb2633c6fd15113196118804d0f1a2fcc43a86d1028a067c97843c7ad72182c1e583c718d61b9a1e3c60b07960f1c3658e5683df00540f74c63904a00ec62ec65509ce2c12005d75700152ec649891a48117022c45c41ef8236195c149817b02fe07bc8fd8cdc964f2c9c4ef48638612218c22a914d1762463262dc273049e47322c0c84f0b01314e01680290b4131467c3860c956f3bac7558ab68fbf0df434546d98db21f7a005c00b2dcd31360c2818303c1309e34e8c26989715e428f8f08988713944128bd8987734bc1894c39846609f2582c36320a64f92241c819160a120c22394c4986f1e34115819f10e92bae3c690b28fff4ef43fe87ff08ad0f7657583dc862757041894bbd86c62ef432a90531f2a004a39ed48f0e7912e625c85c6916319642b68b99116130ce2208834894b129403b4721805a1c8487344c580421312618c7251dcd30beb9084d098571c9c34b4c2788ce3f2466d4c23981a58422e1cd0d0b86525a609c4d709a6380ca348076982315ac36c835f2c5d30363c98077028a37d25e0c36517812ff63c684e5125d2fe609c904e835f0074a8681ae97df) (ReplayFast.packedGroup 6 0x27fc2ef8103029a26844cf8db1115a250c5c89097236a5854a4c414d8f5228046028e612a7904ae3e0823b0f1a23cc84140998212022c11d878d002a29040958a0b029a27ec19589df2106026432e899f0fda5d8482a829105fa1bb4b47816504f625c41f98ee6865705344fd8057285227e20a6c12b1416022c52089f7140227f424a91c10f464124484890b013226844f8412b811627dc0848a0113fa000c40c89fb238224240a7886313bd0426500808b13fa1f04502812b1416000c4fd8345065605344ff861f1bd21ab40818995135a360c5dc89f71b6a336437d86f902110536045805713f21e340a6873d12b905360458a010f8228140958a0b000627ec4fe834513ee05344fe432b80ae27e44fe84e713ee05365208cd0825728143e0805713f2280404589fd0fca5e4c3798bf513ed022e11d87c10096282c0be84e5140204ac502979318520f3c4ef942913f6022c501814d2c0205662728c2900961e344ae87e3291e318a0a6cae91286268c0a697468257012c5058a0102fa13942d4878d0e7e2ff44129267128e27fc3dd89ad13ee040c141800f069a04ac5018a3b0e020caa095c4e50f1a20943dd82830206177c4a38bfd0096282c11d8b752c2e27ec4ef8099044226244488941115205645839615114e04ac6c5434d801e177c246849b00ee27ec2c4837d115e1a2c73292491312280c486893513be067c57486de865724d45958d768437067c71b86a50d0907be2a7929d0fde126ca14980082fb015c4fc411fa362369a036caaf0435015e02b828f04521e348d7806d0096282c08f89fb235612b44cf411f83de015c253802702fa047a0f7c057094e07bc55189fb1746015c147863d045201b40258a0b0f1a14c42c492c31a0907be02b828f094e3f3c114834d065607bc9c544ad80ae2dbc5c8888a877306749d8432b86561e340368057104a37cc5c68c6b19022cc2195c029005a499402b40af8d224e6c3b94057865627fc4e383b900ae01b4412926713f612441a680ae8773015c036882524ce0cac1a684a70f1a009c1b786431e66277c14183b92af21d7440289931b6222b425689d1139213061a38ece895b129c56489fe80af01b40258a0b094e015c256836f16c912b6195834d13f612b450c956714261ab45f844ad93f614c4248805706560d34036804b141613046008db9301e136c25644c18a6212444e88db913ad015e1a68015065601b40258a0b0f82015cbc943b98e26104c7e083c11c264e1458743b58eee2752195c06d076a27ec1a6804b14160ee47178825140a0cac4fb8d6d14010ee61da88cd138e27ec298849100da012c50583b90b1212b664982f511f50ee625387c1052e15221dac34d094e1e34013836f0c7a277c1da907920463d0c19b89ad138e088495a43b5894e01b4013804b0656282a1a6c4a700da012c3c684e9069a24bc5dc803a869b01b43c6834d0f82129c036804b09d20ed44e3806d009613a41dc84ad00da012c50587c106a25e4a256c9df079e282a1dcc06d00961f04253894709d20ed4502823100da012c50584a706de27ec29884910f821dac4c68b5f119216248d592010cc213f427f82fd0dda0f34034868f05925a74ae343b58f1a2f0c1dc434d904a475a135c0bf059903fe2d784591a0e3c5a048c819172d01b6036826b000627ec4fe853b069a460c3e282d10d32024407f83b519ba4b3c8f889190e4a1a4207fc9fd0a7609ac036834d0122000c4fd87c50d32460c168878d140a03fca9c8de905222a544ff8931218d02463e28699169101b64fe853b1482434c036809104d620644fe853b2a8901b633d80910f6609ac00189fb094e1e3403682291f9e0d348c182d12a02497a1a6ca4113fa14ec869406d8be619ec04887b30f5e09ac25384eb072a290400189fb092227f429d878d01fe264c0368dbb095903fe5d49538812309ac253867b09d6000c3e086c705060a3c14884c101fe15241848b2715d501b6248853b094e264c4c68dbb119212cc2588a010b7a13f427f840106320d342f380911eae233c4658873044a01b2260c291051e0a0c13584a700061f042608b270a911b1e13586c7061e129c33d84eb0f1a3ec43dc86550cb61304114932d190209f2363c4a70cf613ac3c68fb10f72195432d8895098119ee363826b0cf6290400189fb13fa14ec168870b0eca41e44ff8adf00d20d3c4648a05131a37a23b2c2d1000627ec3b28cdc8e170b441358a41000627ec24889fd0a761e343f98927140a1c2c69588fb119213fc0348adf101e41e23f9c2d1000627ec3c68b91121e1f1427e84ff0d320f340348adf20f224646018cdd0c0e10ea385c2d104d6000c4fd849113fa14ec89284b311c2271a363c67b04d6290400189fb13fa14ec3c691831326265c6dd890b125a281469586c70fe61c2c407c28f12a627da3f9c26b000627ec89289fc8e17272432a8a148d8f19ec502826b000627ec4fe867b0d8e1c2c14787f2844f01ac11347f3892214ec8c189931b7612cc01e8cb90ecb03d430f470b91762742363c26b000627ec520849113fa14ec33d9183131a232427e8997125a264c4858dbb0f1a08ec5028d2b0e163edc45389df043e0c24363827a8e173c5c6878f491da51b1e14884c08cf709ac593826b10322f6400184a70f82502446685488c3f28144ff899b1401)) (q (ReplayFast.packedGroup 6 0x2e8c3e0819113f60bf41838305061209b40178a0b1e121c9c8d58daf23cd0156324836f1ade2e8c3e08191009a01fc4fd82310f1a204c3d88a0b1e12167c13e827b0c5218b417e830717be32bc02a80d12356267c487846f152639d4011446f803e0bb42458457079a0ccc27e80390a4a02da089c07f0776024c1b78ba30f82064402689fb04621e343c38d6f24be1ec401f849f05fa0c2450593c9134236ec11a846f022628aa24fc231050245cc0a48a93033a482a242c52713f911be4fc89ff11da27f21ddc7c103220134049836f04621e34860858114421b243d8863d22e609f207fc4910afe2f847ee89c8812707243c684b90f820644049869308820dbc78480ff007e12143d789fb13f21244505804d00fe1c5c14882311a0209ec09482fd060e4f2493f80d11342267c6dd8943121e08d424f83bb15262afc23784b309fe00f403480b688df27ec2938a9917d229221ddc7e105d6511c8fd92e508de0f941dd95d8893f1f0424f44b983921f040c884eb0909127e58493ab0c1512160e487c10322024c349844113f20dbc505804d00fe0a44118878d1d4a2ee478489fb05221e34680827b02520bf49e489a11b76242c3b380b90a4e07fc97b8c088883204c01f88e6839305f450440ff846227ec505878d0f8201fc02681910ae607242f98c290cae4304784859f17465d1c22080ff1452289c680812928e903fe4d2892d133e243c4d0890b1b761e3438b89fb0a4e07fc27f84fd096216bc3fd8069079a0cdc22c8b2f01fe0ecc22b444180fe5d1c4cf890f1342242c6dd87c1032229244e78a45148e288c24290f906560e5478b82232ae241720e4c7c1032227f403f87c1093e27ec505857f11e628945158a29144e375c71d84b92212267c4d1844112960722479ca0b13f615fc03f87c1093e1fa443bc9a1134a24b450585270afe4352042c057046206444fd80850c923c249668057141201fc24f81910026083e4fe80ef8a4e48044d089a51b76242c4968d13066e03fa042c4a700ae28240778057141201fc24f804d052e064425389fb09223c2490089a1133e32446d88dbb1216243c04281fb0a4e1fec6898ad909fe13f41a08877139103be118804d00fe1e3431e8787259a03bc860820e84d701fc0ef803704621f8434c826b030219fc501426b84d60b1a473c07f0f1a2bda470c07f1409237e3498c64919f077c0d648bd9346360c4d08db10b56069a45dc81302e512664e385b913f10c963ce80fd020626b445d897b064a239c453432592f62d7c24c8ca9141615fc3f48325140122ee4be8ec512de280a244ce030911113e34a8691089e211a459c8c515291826114827d260a497a302c4d50c0a0d9430496248df31be49df48af8d821a446bc868f275253aa190ce810ca60c82388c1e90e222fb2454cab90695226e3f082d129dd222e1848791102a46a41e3880a8fa319a43e8888a91231f84445c691032e380a442caf90d1d21ce38a88150d8633bca2382ed15f23bba434c97d12f62e445af93d48fdf128c3f748638a7e1aa48e84185830a100a42ac56d1205208654987d3289d0d4e053800481e31c94565958f01e23f7c1a942338f26054e11981529037030463c480f8f3a25f45c889610206326c88794f4900b20545cb47f3832e38023f7c14919491bee4bd8b5f13062ba437d43b78f220edc40647e39d36190460646fb8dee16341be8c1924d21882037c40d00dd122603b84890df5053632c814c83e3120440e81f08d0301dc24486c68bdb067470f44fbabe6237a21bc19d032e221401783e5217e13ea201c67f0d0217b4201843710a916de3c885b6802300445c247b980ee2e6c36347b58a762e523d1c5df16321eb23bbcd572cf11dce83888308ebb027417047318cb22712297c23123290c2e40b87910f4a0c2c56e880d0e6241c21e3c3090f2208c485780c10a5d0c8e4bd8c251306360c81992bd1bfe36aa11bc79d12f62ecc413889e820f08dc8a140898f2609fc08380890f0d0c0e2bc902d1e1109fe31f836304fe08a41198f6284ff1e4c3c381079f2a18fc3ae87850ee6041c1918294820f1e143b981070c7e3e543ae801304fe139c14a427f86c60c0c31f8c1309ae4fec1e341078f0a18fc5fb8f950f020d8c181860f0eba25fc9e384bd0eee1dcc01e827f126201dc009932f21620f2c05882cd12421e8c08382948f470a0c34c928714111dde1b1875519651dce9ff8363060618fc307813f028a25fc3b5c0771c951d761b18077022a183a39ec6950d2257042278f3c8e171c4c3b846fb80ee1334268835f2eb11b1e03b8c2e88db228c30284c90c21018e031846c8d6340cc845468b9dba41c233ac97d121e2e442958e450cea1ce233dc6b118e919862ef8beb03d249aa202c535080917de19b8fac8b7b1e3c62d41c98a0e07222bac9291326268470485af0f8a1f24842840b284d152693d91348a5f4bbc94040c79b3a1c6c5cb80c708a24ef2202c91513261012161c2b90e260b0a274c28b1ffd136e328836309c6120425683cb0232004a256c65106c6138c24093fb0bee32ca1a6ca63148a3d9c722432b87a614bc27e4165a6421c1c52e412b8f6a134409584d2829b046483a412b884615d40548ae28213015c4fc87c1011602643c68109290a0dcc1418a011416196c27389fd025623cca4789ad160a) (q (ReplayFast.packedGroup 6 0x282c37e81ef13f612548d58a8b134208942f288ca80f305640c887c10096282c03c89732f2501e6147804b007601e20d9c1910f82012c045939c82b302240ac41279482280c5008a0513ee125490140a981d2145a051c9ad1002280a03ec9f71406309c5024055890a27e2026c427036500fe2668ebd084e1064347403b80761e3458682310f1a013418494df007d014600e80a7075d00fe0268309007608c4028803f00aa204c54e88bb1c0619a422a881b05d610bc0174055807600fc03b8051009a0c24025878d098a015444a812680ab0c241188a95050207d49368148807f0144026803f0612012c01d82310f1a2154262807d00aa028c0938adf08c202a40024127816a0bea051d2cf009901f671b819f16450146026830900a201f40518e3709be029c44a95c70435028e01d804d0f1a08c403e804b00ee2b2c3f7407d80fa00ec3c68085846221d203ec04d007e0c24118878d00aa0a040bc8e4926c2029c230800480ab443402640518612012c01d8813153a22ec2208669215e246c940404d807608c43c6887500aa282403f8191007608c43c6800910aa01343c3894500a22ef403e819f0a7a02145ff407d941201fc83d8a0a80a3022431e8c22809b01f401d823100aa282442a8009009a01fc0c889fb0146237c74f893b03fe281403f8051024e3cea0ffc03b00aa28240518e9f11be01fc3248453060a5c7a093c78d2b0e308a051c07d0f1a028c1488c38814701540c88a0b13f627f42bf807d00aa2824026807f141602e44cf80a3179e575408389ff135a28144e38d751405028e4cf894b007608c442a804d0fc2028c3688127020d02e6a7397468147379401d823110aa01fc3f08e1504d501f602a8a0900fe06444fd8a0b007608c43c68129028a03b43c3848d128a01f405194e70e7a267c55f890f1c6e2f5413680690a0a0f3434b86ed14022b4c4ff40a3ac62282a03ec055032200ec118878d14121e1c2cf80ed01ce051442a800900fe510c03e8bbd289615cc1c787d30dba211c24583f908ad024e20c8ebc80fb00ec118878d014621d40cf873c80ab01f43e08a0b01265e4c049805500fa0a5c0ff80b885eb2e447224235851e0dca05cc9fb148255e45058091131a2d7c3f480b900c107fe3e0803b03fe22e402a89fb0d3202444c68b5f00761e341188a0b1482539c43a41ff80760a3c0ff86c524aa166a0ffc03b186e3fb4b4d8894812701f43e0803b04621e340ff80a3117221d404981151eed07fe3e0805500fa00ec0ff86f3041f282c4fd89fd0afe41ea0ffc055141601f44fd803b041e07fc5238a11148a29044838e3a841f193c64241ff941627ec2bf807d041e2fbc0ff420f8f1a193c03e8231041e0a3ca1b420f80fa282c4fd857f03ff02644e98439166e273203ec03b04621e3403e80890c7a03fe6068786817f14ac4fe407d93f6282c02a807d0122263414b8a4113fa02e6295849505e9024672289fc80a3014445e88ce80ab015404889ff007613941a8878d011218f44478c0d205502460458091138e00ec272878d125e27ec5058093166204a42c49630812700ec118878d014630dc43a873d0701024602a89fe810b108c39d407d80761a645f9957880ab282c4fd807d104a28146a0803b09ca0d4450585891d3601dc02a89bd138d01560a289ad0be600ec11d805514062fccae5810680fb17cc01d84e50f8227ec505878d0f762f641418291138e26b4045810313ca2814356858911fe0b4474d807700aa280c5f98e3717aa5a7405f40559ec2529a01dc03b039100fe1848091164d00ee3e0819113fa27e401f88e100fe1f040c88051009a024c1b789fb00aa239c5058f090fd228042938a0b17c203fc01d88ed10a6274202ac03f0f8206441b7823100aa01f440983091cd622ec40d90ae80fb0214505405586de3f4201fc36f0f82064403f809313f60eec02a803f00fa02e40ff8a9d14163c2400989fd13f23dfc07741ff8126013400987c103220dbc5d1807f13f60bf41848a0b1e121fb44d08dbb046a07fc10789f883ff3ef437b81ff145502e603f836f13f6107c17e83090172282c089901b2a6d107e03f80930f820644026836f04622a745058f09083e406c60e441f93f61e343f489a10502242c0948767183a1d6c500407d8f1a0dbc03e803f0776024c11886ed0846052420f828101731f040c8807f06de2e8c4fd82fd0612282c78487f11342044c48595370ece02e4ba588ed1401107e3c6841f08470c14297441f8126015400987c103221bb43c6836f00fa00fc02689fb0292370c17e83070612381c0178a0b1e1211243f883c513420cdc6dd905d193a27e203ecd6f1dd900fe3c687c103220154118926d06de35bc237836d0b3e0eec505865700fa1c9c049801300fe09ec140862f2cca1ecc01f84b9288e107c211924480fb08c49c98631185a0e1c03e82c9018a0bb4069436d8e4a0db232bc7c103220dbc5d1804d00fe024c4fd87e51e12195c3a58a990e2e149c4fc4717939e1c5c511474bad761a4c52189cf0e2f26d45bd8a108d2735942d74657925224944858b5f1cca1fa424fc371193d11be02a87c103221e34183830518be23543a587d48227258c8d54055822608c49368055007e1f040c8864906de1e3427587bb08de12e4661849e897339fc419449fa88e2afc442446f86de) (ReplayFast.packedGroup 6 0xfe01f807f001a00ec4ef8013119a28044e389ad140a08840848a0900da000c4fd80791026125462e89ff0bbe305c081877f1f52213468c403f807e01b601d89df00960034841403f80fe003401d89df007e264413f88cd1026282450289ff1d5a271a01fc06d0c7a01fc006804b00761e3401f878500ee3c1461c87b102a201f4234885b1c0603cc0e29464807f01b431e80030c2a012c01d809309461c9407881511862204c3d790c3007d024e045800313f601fc006804b0076277c0ef807d102611a429287a9092a271c7d78a051406178434d80a31e9e24d203ec07f03be00ec4ef800d0096282450295d318fd01b60258c0d0126204c03e800300761e34251872501e218c40368c30812700343c68c0d000627ec03f808b007616f43db81df00fa52dc2bd80930a1214940c88a0481270da47b1407d80fe077c00189fb0116012c5048a410a5601f203fc141012601fca42940901d501fe006804b0076277c841807f1412015c4fc80930c86003411c80bb24cd024e03f8141012602660068a0921b602644e340938096024c006803b2dd9024e0a094851032499c006807880bf376c50c400d801a072404980ef00be282c07290551342250c0d9865d17de04920d9c09301de017c50580e520aa26844a181c92c0103962c1808a80bf00340e4809301de012c00189fb29b6049a006c09301ca282400681b3227a55e4077808b000627ec295804b02fa0a3c02f8b3101ce337416887cd131a23245c78927007632e402782f90356035452089df13fe16bc24a8a03150a101c27e84ff063201aa0d9c0ef01260724505804b148241544d08943140628043808bd7181d003602580e5036620b4077803b012607243c6828f0452083c67888f5001906ce0778a01000627ec0728a0903920812072c0ef1402024c01b89fb03de204c0d9807f0b7203920f7c1b304520724077807f0f1a33c40ff86668367024c03f81df006e0724025895100fe204c0d98a0a839307bc32a81fb051e33c46a581c900fe0b2a0fdc1ef0caa1e34149948b222a144408d8e93039107be0778a0101de1e340fd89fb03de129c147860900ae282403f89fb011603bc0258fb110263c2450588772fc107ee04980ef00961e340018617006e08d20f7c0ef01263794045804b0076277c3c684f3051e27e42738bd91806196c07288131412574c29587650f96264c4c68db1119227fc2fe85fb01ea0cdc65c8cdd009e572417c8ebd0356123403b8a4109fe13f406a8319080201aa072c09303be03bc6f2808b141615fc5b897e08127024c072814180fe0722072c0e5051e03bc049804b03de05040fd822f902607220fdc78d1955050601389fb009601540a041ef84520a3c07780930f1a2eac30441418116009c4fd8a0b0afe27e4bf089a1134a36ec496827503f50396114828f007603bc04980270f1a072403f80e502823ec44098b81112a04ec6a783130f0e3d4c08b8e130e7a1b3c99a869682831e3401393f3112e0dea072c03b0caa26ca049c0ef00761e34049948b09ce0a3c601805f0cb630e407380ed028232e466e804f157a30ec44a409381de280404580ef012607bc03f88fd1026282c3c6829301ca08a42c188e10dee086c5698a1284371bdc88c97e083df024c077807f0f1a08a40f781ff91461e1a0f7c28f0f1a199c1bd805f0f7a12f461c80e71971024e04980ef007607bc0ff828f1606017c59880e704c908160258a4113ee022c2958cd1140907fe504808b000627ec295804b148203bc3c690e929b607fa0f7c09301de1e3450581ef21d237ccbc940938126282c077804b148220b40f78bef27ba26844a1865d024b005450089f713fe0df46aa812483df28240258a4101de282c11d808b140224e44fd852b13ee4704485857481270a3c40c80ef009607bc102803b0f1a1ef40498667022e043403b814309a61344861955927e9050e12b8a388127000c01d8143022a181c558807701261332102c0f51032000c4fd80ef0f1a1ebc1028143022a0474305822f04e10816504861f011507feaa28993132e242c496827514be361c50c41ef99723324027800300761e34ae4825505f23b2c92881c50d0a5c820d9c08b13f615fc3f489a5125a27e42938692835314b42948500832306444b48274832316ac0acccb713fd044e33f8c4d0cf903be4de81c9137a012c03f80ef0c7a223c1cf84ea81df01fc50289bd13f205644ff80ef2976004a077c11313f619244de8ba301de256450540ef8116149c32487a9188a03bc24f84e082b326f408989fb01161ea44fc852704ea24a46dd8ccb1a25044e14785c11c9503ae32181a88117012c4fe4079800627ec02589fd135a28044fb89c701324704504890d00fe23946e68a048097064402b89f90096310c025819113ca022c4e3404b83221f040258a0b09ca1e3403c80eb0eae2dacbc940eb80f203ac11c81b281d70e1403cca0501d601e44fd40eb81d613940258a0b0076277c5ed83cf111e271a03cc07913ee03ac272804b141617cc01d89df0f1a4b6c6b68faf180503ae03c804b1416064401d89df03de27dc4d689ff0d5a4b6c10281ff181600ec4ef804b14161254075858902260dd45458a8902b240c4112939083ff139401d89fb093640942a79801253907be03c84e50096282c01d894f2fe1056601d89df0096)))) (q (q (ReplayFast.packedGroup 6 0xc4fd8e4b091a290427e4099800627f41a28a0913fe27ec24a85df13be27f400189fb0fca19bc06189f901321e7c6a691d112fa260c4bd82db05b21adc487891115d220dc64d82a112b62ab4281831f07aa1c42061c5df0f2e35ec3da8f6912fa0d241a0829f05420a6445b947881330a0c3c8828905162e544e389ad05a208a498e8263021a050a048c00304e6030c8388bdf03ee4794546832f1fc5021600684ee80ff0e743c887150d82024498880850e2a1b04347809110e601fc9888437033a000c2b7809910220c3415a82bf005e03443c383ef07ca00d405b84fa813302444398003152e1f945ae80bb0e2a1b0434783cd13f615e427e8c471229024638a86c10d1e000c03f84a323e2184483f80db0ca218ec04880bb079a27ec89a80930131036e360860d090e19e204cc00313f61e5c4be897b121e309489d800313f6125499c852b148a321c50840938af627f2048c7150d821a3c03f8003089a314c83f943e80ff1b04aa4405baaf20242028c30904621e44001805100520a040bc81f5058e0b3c35f80a7010d014618482310f22000c140805b027e04dc62b807f08c21afc028808680ff08c4184806d0f2209ec1468281026e024c0b192ad058a01fc94083c701ca1682049c6e91ce6348203fc791058a08c4184827b050204fc141806d000627ec567807f2af202444c98bc50f3e02ea03fca5900fe298a02dc79104621e1c006879104620c2413d8283050204a4036800313f6016c0a48de501da392404982cf05a2118406082c5159e1bb404c8a6914c22c7c4c989430c3902666f2879f12fa260c5c88ae90c3a298c5c18a4480b70034246879104620c2413d8283050201b4001891b18ae01dc01c832d066202640d182c705a2029c043802310362b3c0b9871b0c52574c418801301b6016c4c78a0880b7003453a805b01ed036e23d83c481330c2448d8791046209ec141806d000627ec00e808710362b3c38d95d3141227e405d853123a101b618482310f220a0406d8e49152a2b7c0fa8e73015201b40a48acb0c220cb401c406d801a08c418487910502036c7248a9503ea39cc0d18021003a03ac054818104f60a0c504813f255a184c0368a070dda02641b180efa3ea1e72075c23106121e4414080eb255a10b2072c4470ee1036e11883090f220a0406d80ed03ea0af462b40db8f2208c4184827b0502039407781d30dce109406d891b027e04ac078860e81b70034001823106121e4407282cf08c2024c0538087006200e407781d30dce1094b4882d104f60a0c50484d501b503be07280ef021204ae3c8823106120a04314814700d9042600680e504620c243c880ef255a0b3c05382d104f60a0c1408a09000611843358093010e052401c802d03fa371456788310b763ac408440ef81ca08c418482cf014e0b443c8827b05060a040948a0901de2aa409f828d02be0bec03686130dda0cdc092814d001a04ac5348a6f14c209a450d412b8f3a25f44c18b9115d20a140958a671836297a095ce5b181e2972092c0030fca2d7407b879d12fa2e443e4831b1cb61e9a07bc00d14d229bc7608db7145903be072823106120b3c3c8827b000603dc230809301dd036e06d8a068213036c05d40f784620c243c8827b123603be078860c81cb08c418482cf014e282437180e501dd03c612c8bb081df1e44162823106120a0407780eb03fa314c56740ef8f2208c418482cf0502000c07380930182465c30640eb8f22052438d818d159e1144940802e81cb003405386e30f220b1403482d104620c2413d828100060a34956813702be184c17d833701ca01dc0a684f10255039600189fb0fca39645ae87c9132626346dd88c909623c7c27f40db8f3e25f45c885670f9102ee0068a0681470cb430840998f3a25f4501894b1722000c4fd92110a6228dc34e854c81270b1c1a982ce81170584a7c407f801a1bb453a879104f60a041418d9280fb1a4421b868e80db003440587731021015e00691cd0ee638fa025c7911aa100fe38d8ca6807712c42598041208100de1ec83d3044d00ce64689c6804f13643ee400d8066012c01d89df007e009c4fd8ba3006e088403f808b001a282c78489f92fc2280429389a11196177c691400d806600fc01b800d00ae08bc71740578076277c019803f004e27ec5d180370442012c50089f900aa27fc2ef8f34801b00ec0068057140227fc2ef873680af27e402b8a09102600ec4ef80271746012c4fd808b0a4e088450085812252280a01fc03313f200fc019804b09d60d4402584eb00ae282403f803b00da204c0a88b4703be20fa01fc03f13f6000c03e403f8066012c02a803313f200cc0be8a09007e204c03eca0b0076277c03f800d12d64b6a01fc0330c9200dc7d8803b13be088400688cd011601fc0be8a0909e62e8c3d489ad110e4b6c55b902916ee23ec50582d301ee23241b684fd18e6280a01bc00d138d00ce00689c700fe281401d89df012600fc86d808b0066000c4fd80a31c5e27dc24a91c111e227fc2ef87f68067024c01f807d21b601fc006803b1416026405d89fb006e156424d803313ee036c10d40bb941601fc045857f043627da051c08b009600ec4ef800313f6204c5048a410a5601747eb407da1b6005403e4093807e436c00a8a0100fb0a4403f878d0c96170a03cc06b0351) (ReplayFast.packedGroup 6 0x281403e8a030d3627fc05b89c70072024405d8791277a1cbca648e4b091a1e5c4c2892d12f630944be890f09323a144fe8d0f0af646fc293845909fa0dc41e687fe816f271c03e8039012202ec3c893bd0e5e532434c830f018e0c4474287e529061f645f18b5d0a4a15e405b944d0f2e2614496827513f9031e06388150626379c10b4159902e127a092d47d01e5024601c807d0122201405ec159140902de05b8797130a24b44be8b6f096602f41e18af3148d02f61e18a48816f375c51540918072271c34c82291c96228c7428423091a02444018361066e0cb4b128fe9006a1494131828301761e744be8b6f09621262048c039138e1a6404888150452438c72588a31d0a1e4405b88110af209ec14189f701761e744c2892d13fa281402a8d2a816f271c3c886990072392c1148cc3114608a4305832d18c21f84128827a8123392c3c88b291016182c314973e807301f434c8791138e08a401c8091172e127c40594bf2ba61cbc725973f123609ec00981290c5218bc03b82831d4218340b1833701ea59940fb812505950246a1887911d0a4ef4188872f17c6114459e944d012100e603e89c700721ff4188830f277a014434c87911d0a2cf4725944d0122111405e80b7141102f615b863b1aae1c8205bc6990452112c05b879712fa2e4448c8b5b00ee0e0408a947d28d502de198822904da05143168077006a3a841b395c904c5024672582290c7204a409f826d031a0bec7a980f50596112c3cb897d1722246429887c32cf500e64e3807d0d321e44742899d0252051c0a280390e36207440880911fc22cf2048c579297e08a407a82010c6238b41b8802f04f6030405e828304ba09643c380770662109c048838d016e55e48288ac2840318ec3229579059500e64ce8147007241c40a14039933a0514ae98e4b00ee04a4a5f86990f2208a4408872f0c5218bc79e8ea10c1a0cdc19680f5002600e413d80c502860a0c2e785d107920b2c2258125824a1e7c3e182008897058434e815e80fb1e444e38229120a01f2048c14912da28ba03ec6990e4a01fc048815100960c2403e8bad0285054639286910b4a01fc3c882291d0a05440a187870666112c9de83f50f165cfa225c7250d2216943c88229089a52d41f2836b27da5894138801d1bf1024634c87250d22169403f8791045202448aa907100ae00bc567844b06d64fb48f88639038a09b4130403f903a00fa24fc78f0d162032048c7250f1e205ca6480912399126e1e18a32854f252c487877d0ef61a0c15385028917179c3818b52890f136c25686d707fd0ede3df83b6890b060c4bd446f88de1e5a23bc60b0c221964498446f8a62325a11ec6b1047911a63ce810885eb12544be86750d520bd2205c74908161d32230c9f9041b123c7b442098412083222bc28d147d11563be93b8858718ec161421d8b060872220c77b095d10e60108aec80fb4c4403e429f91460a7a063c815018d04c634e8130851f0c241474437803a53da217c4f30b4d10b62798570800f13cc003400589e60012043c4f3010d109e279856e884713cc6b743f589e60fd21fdc4f307f5107e279859e883314844fd44098a3627ea203c51d13f51006bcc89fa87f3584c4fd43f3a3de27ea1f6c3ed13f50fc62ab89fa87d7156c4fd43e78abe27ea03ac07513f50f8e28a89fa80f701ec4fd4081810227ea1eac50d13f50f1e2ac89fa87770f9c4fd43af8aba27ea1cfc59513f50e762c889fa871f15544fd43858aa627ea1bdc55113f50dce2a789fa86df0fc44fd436d87c627ea1b4c3f313f50d4e1f589fa86a3524c4fd4349893627ea161c6c10585079685381e4868b0024628432b8f8259b218dc79127ed0c4e40a8548861712543ef42fb8f263c12165c58f02910b16194890083b307640a442bfa77a37120aac4e302a90ad6329842c853f1364302429989220caa14ac28b18b10a4e328893280e325c4038429185d21022147d23b06150a16322847684ff19343a042738f0237d2135c231108d04d6014813484d30a3440342658f264e4a12bc71d1d6d09562718560847f18fc440423989c634c211ac6cd18a908be40b85b6844f0ca4867421b8a3e27ea107c52313f5066e538819b029100360068a3c840b003476b41ff801a3f320fec00d253107ee006964683ef003494a41ef801a53520efc00d2d05072600694548367003475741a9801a0a520d1c00d105106460068a4a82fb00344174163801a13b20b0c00d14d1057e0068a6e829f00344154149801a29d20a1c00d1061050600684f0825700345164109801a276207bc00d0cd503c60068a6081d7003433140e5801a295a06dc00d0cd903460068664818725f439c82f4813301dcb9086c71636134a001cb91000627ec83c8b5513ce053c4e7407f801a026403f8a0681331b0c677881525c602644398715016a5de204cc6c3102a1c543ed88851fd101fe03f800313f6030c4ff8a09068a026406d8a010bbe3dac3cb8b95047e034442f40db873a290400189fb092a000c0618345141227ec3cb87d712f90266061839d00fe27fc04c8003068a282414b89fb14822e543cb897d178a0bd4704889281a31adc39c40c3873a27f204cc73f00fe0e7404c8a01000627f41a28a090f2e25f45c895391412000c1ce89fd068a27ec4be8b91121e391434c85a5079a)) (q (ReplayFast.packedGroup 6 0x441d9ca03239228121d8c83924010cb63c98ec6802302ec00387e1053e4cfc3d0897b16be25f44a583a30d321f74114834900220cb490384d52996058cb90840708364b6401583f6865b0cb4204841901824ca2196c3cd0f0e1e4c6f288390cfa280a008c3490fc20a7c99f83a30fba00a406d832d240e1354a65972108122c04889926319ea0042196c3490fc20a7c99f83a30fba00246c282bf04d632d40e384090b7e25e215fc3ed0a010a7e4d3829e852305f45e6804f02ff05040bf427794b62bbc532404d94862bbc5224027804e01340be42698d2e0dac1fa425f8b320afa10ccfe905d2228c36e8365086a1352102c94b2912498a014c229051a59d498e810d04c6153c85c8029010e159a0fad1db152a0c2472481f51ce505fe10284d1065a481a0bdc35302c504ee2d2872517b90486765899904cd045e06d904f0241014e26c90e3053e0a440278b992c4a1f841b28434809b1b4c26c9625053e1f8400f802104be3be2003c283045202ec2bb857115aa001c05d8577022e15ac029801f05d23a443ee8bcd02f9001e14180bb0aee08a402981170ad615c409d804d06be133400f80d3004203ac17e82772dc204dcb90800718220cd40be821907620ecc57287dc800f007c1dd83e1000e107c062802e81d729048fb8a0a809b15c42b58015028207f43dc804d06ca04dc086856f04d205d43c980eb0ed2520a09dc5810aad014e2ca82e9267e158c08b80bb050615dc2b8813b01ea014c08d84d5082e10942c88ab1140504ee08b801f00420a0c05d85770ae2055400a8595267e08a48cc813b0dba11b47bc413b802a03ac0bf817b027647ea2cad33f0ac6045c00f80bb04520a0c13090ad01ea280c2bb811b0b23281497f89fe822f02ec11482831fd2098c130804f0046045c2bb417f802a03ac0bf45718f0215c22c7c2290f2215c456a458184c613541af8fe88ae301dc2b7c1371871159e0278349078e0ba489884a30fba153c011841b06b2532c20441339b622f1446581330bf9054e3c987e300ee06a40a945618692157c8588419080e105ca65455f8692134426a85bf082e10222aec57f1b31156e1aa88be814b0f1c1a490ad206a02942acd0c309a9074e3ec87dd03a6102470784068aaf0504268455586de10222a9c0091de22c5400f83f4848b194c12245518d0619fc38383da82ef05d40bb865f0029153e11494732e4115361a986948a9301ec29e8ef107f114f61b4868e8a5f31ec1b3410f821e04e4083452daf7649640178351073e1022291c36f086e496428645218dfe319a288c7270a21147e3478353004514761a4844b1be213ba28dc7e91a3616ba28bc4910f2e149c64141b788ce14543cb8a0f0dfe36544be85410a7e2e4472781b70f8d14563cb8b5719b514461b7868e8a1b13141a8850386de14061ce840889e72184104420386a610220f7c07b0831078e24a92011cc2493c8198b34833725ec5af89831b0625f44a58bcf094e0e5437887eb1a16550c2f0869b0bf61fe458992bd1666078c7cd412f8af604ba0c8c37306923ac20a6cbcb1841003600680ba829305f43ee400d829200344588bc906c6196430780f52d7229f401e80891f2a32ec4e3879d12fa25ec5e88b5f0496087c56a81ef1415052632c836314fa03c62ce80ba80230bf45e3400d811203c40068bc9216200447ca8eb1141619641b18e531d42272c20d8c4b2e8e066c4d0899f178a2e443e28797032214ac20c400d8cb23e549f2852501e20044044836309c6282c0068149029a1e5c505897b16be07be181974682931494505800d0d3207bc019400d82c2057c0a4800d1ca907be505897d12f62e445af87c5233d03c632c836314f900467428089138e13cc28080f103de125400841ef81123e5452e8a5f0f3a1a744be834d172238c4758401181e2140404489c709e60144008820328bd0046533801113d903c64e38e8500a2022424a80f102c2179c0f745018112271c74284950b3a058407885e700a207be4ef8edb03dd13ee24a945e89e73a140a48a6b14c61254144945f04420b3e02889f282d308c4167808107f200bc0b4915088e329fc320962b0c1502a605481a525da1842105c793028a52f4004897106d63a6c211838504361f8415e944701e611c41054459870a1162278c52522960e12109c65304261dba277c3f9080d13b63c8880d19c2329a275cc1f090219443bb44e78d3247ca06bc781103a3e6406b93bd0f290d3e140827b027e06a203ec491121e01f41a789df00d20b32272c7ab1559136e73086ba898b0dec1c78022897b02d431d8fe10b9230f2018c087006112e623c839d0bb112be1648785080d12b61ce85d489470e14989407580ea086a197c32f12bd126619b8d6688b30d44204413d8c821c7c09e82130c6a1dc4113860a88a3510c3ed83af288d06260f1818888970d74305444586923a6a213c3511c950f2629284b0866301dca25831381ce043c0d4827c86232bc40be863b181a3a6a187c6a10d3d0b2e289972084f315fc2ba4251879a1022014c0290152220a100c2e924c62eb45da826304ce0a3446241f7846248ac1828147035209e20b1c4092e6a1062063cfc71bbe602420340b798ae314c2034091a482216203ec90f00fa0f6427e407d921e24441a7822500d500e634c89c7007202449de830f018e) (q (ReplayFast.packedGroup 6 0x1c85884c925f24cbcaec81f507f502e61a48077141646ac2c482fd123602e210cc9dd13aa47244eb40879c2a08c42b18007010e01843e99447077a108426a90b1265e2df49e985d9085e07d60168c5701330bf404c40878462021c010842509aa42c49978f14810f08c401181c7059a09ac44190b127fa021c15f41d1a1861a5200ec01d09a206d603b858929cd0076858801d01620bac9978488803b42b45ea801d091106962b18349099a33f485880d0832b0d240e941899c2a10fa0bdc409216215620a8c34903de01ec8618149a996101a097c3490162029c06884d482270d2420380d1299501861a48563288e158457c8fcb216a1062013d0b1080d00460c48b12800f0044013806129c23a147f4856b04320ff417480bb000e129c4ff89fd13be2904502879d092a260c4bd8985156e2ba4612892d237e044c36781511402177c2c391c106fe19ec09741139d0a1e744bd8c2512fa252c5e789ff092a20dc50280bd14060c8c2f08ab5022641b47b840618f2208a47f4856b05e2205c6c0842116da41dc2ec859704bd009e0088fe90ad6086417480bb000e009c03089ff141627f44ef8a410f3a502c17f849512fa25ec41b8bb3121e309454491bf151640c418f88a701db0a942824061804e00447f4806106be15ac17480bb000e0d2426a816306a60eecb90832d1416039e50189fd1e8a2802067d7a920a9018601380111fd215ac17480bb000e05043dc80d500c21e744bd8b5f184a27dc50589df148246ac17f84951766420454540618ad60d2401b817b09a1009e11480111fd215ac013835f09c606d403087b909ae4cfc367825b04fa0514076873c804f4cfc0088fe90ad6086417480bb000e1e844c1897b15d22d7c612802713fe27dc5058a0513be20f488184951cca20dc1ba8a8a811f23ac6b9402780223fa42b582e90692009c047816307765c841969600813346ac505408f9fd215ac174834906a6058c0134037869200dc26840619fd215ac17882ef06be138c0aa847b0f720d245b680090fa610a41fd844d0056033c12a4027869215ac26a855f084a520a008c011094a08a456a8007017600442b180270f3e25ec5af897d121e23f41e3852502fa282c24a8589240213f437683cd224d004601380bb0fc242b481a86990d9e013c00882290f22099c1318ecb01ea0a3446281d100c2280442f89fe80c33a14392826880a70fd434b4011804e42b402787e10d861a6481a88fd002202ec003817d09c633f426b8821066e03d44ff8b590c0100a61b58c2a804f009c02994e1017600a411480bd04ce03d403084a51522023a030c02700a65384014822904c60a3413380f5017a02ec3ee87e10872074437292e9084a135c0ca879103661ff448d4029804e018401387e100a601344ff802729c24abc34c81f5005202ec00380530f42260c6c189fd12fa2f3c4c2892d12f630945748de51d0a17ec5028a41140226b437c8ab920da248c097404d851a163a014c79104523cfc03b814504fa097407981c7034a314ca3d4027809a380c1e38525002200a404c80270176001c11486731c4a282c3ce897b16be49740be823914062edc4ff86450bc225f44bd8985121e2d7c49691ab24021f9c24a851b09fe229c15289e6809b0044014809901ce052401380bb000e1f743f085931e0e1a643b186db0452099c13180f5051a4ba41488337056237943cf804d04ee33ec4bd857b2a3a3a32148c01309aa0f144a283711a3e398a0a4c0990291039e00880290132009c05d83490fba1f840c984d109aa05f434c875f0ea60d541d3822904ce03d406883f301ce18d40cacde5011d034620c8fc7080d02662b184e301321a0426884d728c20d7c99f8cf28053004405d80070052009c0ca83c71c0615ac25284cb098e313c00980d114161e744bd8b5f184a2edc32289a91cc908e64be897b121e2d7c24a91ab0b120bf427f8069177d0346114911f24da03420cac04f0052064e0a48bcd0fc100a600880bb000e158c2718029006e4cfc0bfc7a1024f25ec5af80c78766282a04cc8a3197500de1a48163018e1332014c0110ac6138c3408229009e4c4c91d829f0052004c01b86e5084a108411c83cb01a20e2449e403783262c44441826b268e001423a84ac8023049c01b80111c061b440ca84d90ac608a43c88ecb02820262093c0370022049c70186d109b212942b1814109a6430ca638ab119a5049e01b80111c0615b447e856302fa1b440ca9721024e00ac85384a5078e149405d800713fa15ec114926d0f3a0e444be8335121e0f3489d4127a85e3bbca0183ef2eb5023e67d89fe806f004401b8061894a3cfa01bc0110ac6136470181ab094a0f1c292800701761e844c2892d12f630944c18ae912fa243c11d8e4b003e03fc2bd85b1092a280c9d784fd09fe0f4c01b808f108220dc91b401f80c20e6a008c011215a40d43f0804f003e4abc0bf40ff94264704528401f802240d43f086c30d3242b4027801f11fa02ec0be822904ce098c07a828d01b6074400493fd18460d24500885f1426296c6b68a548023004495794e100a61e447428f3f024e01dc0048229184605145bf80da80231f8414f87dd05221f8414f8699045202ec003933f0f4225f45e7801114da296c2f081df0bfa1e4c07a931d01b603fa008c0bb000e4cfc3d0897b16be) (ReplayFast.packedGroup 6 0x156a034c027000e29043f6905505fa277c45a9082803b282c0038027052e00744a280bb00c30d2403b80d5091a16743ce897d12f6243c5af8c25176639847328a89018a32a200eca0b0176018400380270b3a007c1ca841f0f3a25f44bd8b5f2356480405c80b70cd201a40be801d0d861f84a2382ed06be11f4069809909a902de3ce897b184a2d7c4be890f052e02dc0f587e7184a2d7c48784951cca2ecc43288db018a493c30a951d10de3fea062c31f1e2502de0f587e713aa4e543838495016e078a05ccb5f240207ac6128a43139e1254732886f1d363fec52240b787b23c4a030c027003e001c2ce80610f3a25ec5af82311a0602741e380070172511c176835f09aa42c499780b681730f1c0c9807b059102761e3866902fa1b0c3f0808f288d01861e380070af2101c03d819305d6511c1af8302803f001c00f8a0b01760d2403b859d0f3a25ec5af8c252402399437689f706e20df467b8a00806f27c48d5401f941602ec03080b90d8600dc00f8027000e16744e3879d12fa25ec4c28bd116be30944969201235627dc4ff81eb0fce27f47cb80c5064a091c12582d1013a1f842928e03201e06ac44f40c5843e1df4110926d2f7d02e601b8007017616744e3879d12fa25ec5af8c250b124804501870713ee27fc7308495210208e201bc037078e007c0308027000e1b0c3f080b905e607140e881fc806f0f1c00f8027028200da034c3c7000e16745a692010dda1f4200fca0b0176007c1e38e0305d61494003859d169a46ac17e92010fce1e744be890f092a13fc0348acc803f01840138007003e1b0c3f0944705da02ec047841f0b3a1e744bd8c25018a293c50f91c11d362992062c59d0f3a25ec5af808f2356480417e86ed0aae050412990b125f2133406290c3083a07542e2819d2695023e1a98419005b1524040942e803f02ec50580270aae00f401380070b3a1e744bd8b5f01de46ac17e92010fce07ac3768c2513062ba44be890f17a22f3c14b81412162133419b823105920b44176932f18ae00b4b158e89003e03fc6f2808f02ca17ec50182490ce21df478940ef804e155c0138007028242c406884cc810f01ec06881fc80c3009c0be8a0b000e050404383c70ad603bc7d38743007a018405d4087804e05040be800709a2133404387d881df049c05d408783122a4c0588fa6804f001c2b180270eea4abc1478d3723be08bc40b87a51bfa008c37280b1015a021c62080770f0a37f43c886e109760c4c3078ef503920492043c4d506ba5b0a013c027010e1b4c8f940a58b124152047c9d513920c2c4e940878176021c1a4807701aa1234003859d14161e744bd8c2516be2ecc047858920da29ea043c0bb000e16740438337011f1e744be8bcf004e2c5c4ff8a0309ce3b3a043c0270ac613542b1845d1bba47ca030c59d0f3a25ec6128b5f12fa2f4424a8589176627dc4ff90811cc2271c8ec8a8a804f02ec013800700ee0d243c080610f3e25ec5af8c25010d0186141856f1e19009e05d80270ac6138c2508a0b00c249b42c48fc2806726845e2803280c333f400390b10ac6101c9369098804f02ec0308349004e03bc1a487850f02001c0a983310d920292030c061011e03be5058007006625ec5af80270ac60ecc90086c9206a1bb434786912226071470991e72fc21f9c8d5408f800e00cc4bd8b5f1416009c077856300c2213c04783692c220dbc0038561206a1b2400a97e10af2101c05388c3004603dc0e2814b0e7a1a449f5873b0506075c3ce89f714021bec50240ef80c2009c00381490b3a03ba0a4c563000e58441ae95bf09aa04bc85881130fb901860138e9b0ac6001c03080a50d9240d4175944705da0d947bc817b09a9029605289a112862f1464690ec814b0ec40ef406195e2158c03090350fc2044c03d8b98804f1e5c4bd8b5f184a009c1a48077010f282c9008e650b121bb41b88cf72fc101ce2c497e0804f282c0398087004e1e5c4bd8c2512fa3994aa98b5f24da584410f8315092a16245d9891113fe398478840278ac6001c05280b905e62a4c0e287d903a21354a658026817302c405384d521861062052c5631f4e023c86180a50291023e0b184090b7e1342039c087000e1e5c4bd8b5f13062ba44be8bcf017201cc03b819f011e0bb455e86ed0359023e0cf8e3704d60bf401491ab143e296c36f8a6480e7001c04380b9052e19bc3cb897b184a2d7c4be890f0ac63a6c03987e1288e0ff4505815121621f3c0bd84cd218610740d293d3005e175421585791cc2023c64541a58056605a0bdc6690ac6173c2e685bf0131054600380870172158c03987e114160bb426a9445218649643cb897b16be08c4b7382bd03aa1bb490040998fc2511c85884c90f9e57641f2802f060e0312039c0871d36001c05c866904621e5c4bd8b5f0ac61a643688a93157e1b3c04c90b100e613549fe833721860ca413b815112f21a240ce85cd0b7e3d2a0a8c1d525960b1a04cc79712f62d7c1188099059102e6334856300c205448564087800e021c09381a4810f021c09383490171049e09387968173158c00385090b7e05ec0894087800e1e5c4bd8c2516be25f42b182310172021c4c587e10b9a018410c8255066e07d426a4255979e580c2c492011cca125473082c11fb640cc1ba823990de2a2a0fac7e105da))))) (q (q (q (ReplayFast.packedGroup 6 0x19043c992db123602e2074c9df0d92001c3768f7f0d1e1a4439a87932ce60f3c85089c723e203a411482a91d11049600f89f700d61e5c4bd8b5f013a480414b8a050f2e25ec612897d121e1bfc092410b8d92001c3cb897b16be1fac3f686ed0af21a3c34896732142070c0748e01021501ae00389f9140a16a43e089ff00d6049c4ef81410f2e25ec5af9103068e260c6c1897d16de123c41e8d1324022a24a9388351226152c3578ff88283281400389f90f2e25ec3f38521027730942479081106e32a2093c9ff00d61e5c4bd8b5f13062ba409d87e90af2049a09dc297140a1bf46384127a40235dc07d8a0080d7001c4fc8347140a1e5c4bd8b5f12fa2f3c247883d2a4e1fac37f806b0a41049604e866f0dda1bf42908caf11d6380481a944707fa35ca077c7290e4e03bc08bc39f005d042e8d586c90a7a034c1a883f3080d03fe87b874c81f70e140778caf015103be3948727005e020410d83530d0e5122069ca930a3d032609f91e681530e14054835306d2511c011800d00f62f52054cb1508b102763648523070a01842968353288d007e00f8a0280d720d43579031191d007e00f8a0a80c30e143f0401f8176007c0358a050de21e5c4c1897b1b062ba45af89f70fd20ecc785857913be58043c9809d25b6018453f911308b1027600386f10f2e25ec5af89f911c6277c87e82fd1306360ca5f8e4b135a0d442da8009028a0e0404e8f5f03f202345cc80a881730d4468e409d8f2600240a2945b1a9e246a035c00700d602ec3cb897d179e27dc4ff90bb13f101ae2d480070f82057c5398a19145629543cb83470bc225f44bd8bcf16be01ac65e86a71456057c1d9959f03f6549c48f401f8176282c3cb898315d2027400f9600813b1e5c4bd8b5f0765025e5cc87d300f612ba03cc91b06a1007e00f80070f263a6c1a8805f068a082c49e405f9d360d4411883850ad22e643e9807b004f0b24b4d839d06d6086a00fc297000e02ec3cb897d13062f3c5b78ae9004e0ba400f8de50192077cac1805f01ea461c01e84f126260e8c00e405f8bfa301c02f40278176167401389ff0f2e25f45e783b500f2178450140798f2e25ec5af89831b0625f44a58bcf017a17f408280fd00d6004450b8c8f1451004668590fd0de24af4008406b8a1628aa013c0fb18d9007e003879712fa25ec5b78b5f003e1494700838503f603ec01384f1007a4f34921402794524724515401f800e1e4c1d182e90fc208ac100801d04c6461c21c828d04da045a00ec10b176a3612006c35109dd001e05d801d004e001c2ce801f1d0a271c4fe807906c60224500879912fa260c5e8890f15d20034364884f03b642847298477079a26b434886ed0fea1cb43fe90c51902370452089df092a4d44035400d800e007400f8079138e02245008e851406179c00689df04423daa006c0070b3a007400f807901fe28140448a010f32260c501800d012d01e601389fd000e007c742859d13ee1e744bd8c2501a6001c00f89f7003a01e436480ee80f3009c00e801f013a281400389c70b3a3a1450180b913be27f43ce897d04423e7c2338985125a25ec61289831b06243c5e88a411ed646fc7b78f970bde0dc453f89ad1e1e21140f08078813b2054369809c8173007c00380270b3a27f43ce897b184a3a6c05c807681ff33ac6af86d31c06073c1ff40ef8e4a1a442d2878f0276444c32091e51262144c4b882fa813b1e6c31d8fd8812f2ba419c812903524cc2030c64117f1007e00380270b3a00744e38a0b00c2277c1108097013a27dc00f8363011222c4a778a4105a21e7481a9068813b009c00389c7141601844ef809713fa167400e879d12f62d7c612809d0afe1fa4376873501a74704500409d80c2277c0138a0b000e271c2ce879d12f62d7c4be8bd1012e088400e83c7013a1b4c32987e105a20684123409d878e0074013817d109e06542bc8f8280c3009c00e8af102fa1b4c0308d7913ed0186013801d15e205f40308a010da627f450580070b3a1e5c4bd8b5f013a15745c585c70dda0bf450196611122511c1b28320813b009c00e8af102fa018450089fd0f2e25ec5af898315d21b4c5058007138e16741e38349013a1f84501964d288e4c8466b8ce703ce0d94432837701a5035607a8b8881a7226c111883a818b1e7c4bd8c2525bd018600e8089004e0c4200ec0bb13fe03140038061003a271c74289df140208842ef8f6a818b27fc00e80c50e4a001c013859d00c2271c742879d12fa25ec5e8890f184a277c4fe8a410442125405c91bf10de244403b83710bc62b2c3018493079a26b4035c50509fa3c3c294806a818b03144ff40b9801225c474291bf06e205e405c40c5800e16743ce897b00c200744e38e85092a277c18e8a0280c3018403b87850f0200740038309050209ec09b81a8817305142ed40b7a2262c52034c0fd255501860b8801d9416001c013801d0176007e4a280770f0a1e042ce80610f3a420c4bd8b5f0fda0bf40c7401d8176001c013859d003a007c1ca879d12fa25ec5af8c2500d2271c8d5920113fe27f40f589df044246fc24a9033122221942ef88db197d01a600380270b3a1e744be8bd1003a25ec5af83c71482271c00f80690fda27fc05b8a012fc21b0c3f082d1180a277c110909b1bb22bfc07e8ca8816f49b44b8809986d2) (ReplayFast.packedGroup 6 0x23c92c835081f71f3c118944717aa0b241668351060e065c017802306de0f9c0f7407380e6101c06ac3e70045029605280ba817314e46e540a5941602e403080d50da6004400389f9014a149c3cb849112fa25ec5b78b5f096212645db40b9940603ec2f3807901aa28043bc80610da61e4c7f58d67017203d419b859d0f3a25f45b78bd1096214943f082d116f2271a07dca0b01aa01e407d80111a8d03ee03087931fd602e42ce879d12f6044431d87931d360d440a28cf520c60ac205cc1150171035605d80d5141503b62f086a701d903563cb89ff1406178400889fd000e27e406a80610e7e25f44bd898516be24b43f687e90e0e01665af8e61184a2dbc2478f1712223ca45448c21044a04ec73c8bd300b216ca076c1010bf903562c180a480c3018405d40ad863e3c92039c3af04050186039801102fa282c00380ad0d92059c59f87d90b3a02d406a86ed13fa271c2ae806113be0bcc9ae81cf0de9035636487d9167e02d4348868f038a3832056c0d500e600440be8a0b000e27e44fe8a0513fe3dfc500923d015a16744e38d990f2e260c5748be912f62d7c2ef85850fd608340f3822118410356039801102fa282c00380a501aa059c715863f0c82420c07686ed16e601844ef40ed8d921a4434789312ce6428206ac011141603543cb897b16be5d8206aca050022282c37f86fd0dda029400389f913fe1e5c4c2892d12f630944c1884912fa2dbc039817d14823c5c90e837123ce04a409f89ad01aa16744e3900502063e040ab40d58f2e26144969233015a14941e18516815b48cc1f383af27d1029600889fc80e701cc05d409d92962f3c04e8ab480e70044039409da17a1fe2039cc4900390186a21845107ce2e6200eca0b20265d82008c0bb0022007403c8061267e01cc91d89ff1402277c4e3859d175d01ce00880fb00390186361882301aa01ca00ec01d141500ce559918a803b004441180610da601cc04e801d00660292039c3850fb10186008800700e63794056806113f2124499f859d0b462d2a056c06100e61e5c0088823070a4cfc076897b16be41542bc81d306a2331422e8009179a029c056821b09720fda039c01100e648ec003801d13f2280c4ff89c713be167424885e11af901ce91d933f000e01cc78689f9140627fc4e3812313bd01ce323838510461f640398755238903ee361871301f61a4206ad33f0d86208c91d8b3f0fb203ec6fe80d51c0103ee41192e305562e72076cdfd0db103560e78fed0d2a2fec1fa40d38c8e02ba04ec6d3104618ec6fb8d66812f28a42f08a2480e7208c1c287dd0fb22f3405684b90bb20e7c3874061a476004200fc081073e101a00ed33f002302ec00f8011003a16742bb865928fe046c73480b11d262e6448b401d81760074505405fa28e43da00ec011003e007402f8061012e1e744bd8b5f00e5025e364863f0f26200c5c4836106ae2ac455783f480c3017c008801d0d92007c1c2806101520b447f4879d12fa2f444e389df25b6376432c80d480f3001c4fc405f80220074364801f013a03ec16b8078803b004400f8007003a27e48098a03140a277c247879d12fa260c4bd894b15d22d7c47191c921fa0bf484d88eb00be28042f3945f26a20a8c658405f916a4b6c3c9863f045202e408a8f7d08a50076008801f140628143ce897b16be472402f801d0ae5017e00e83850ad25d1c5e3857905fa025c989806105d6511c23d836108520eec1b6847702d1007602f801c815311ec1b080a880f31b2465786911c0211dc1ad9034803b01841ad88028023282c05d801d003e001c00889f9140a27fc4ef848f0f2e260c4bd8ae916be20dc90087eb22060bf403c8a011ff62fb203cc079116a4b6a03cc0791c9500464ff86ed003a004400f8395000e27e450289df1efe123c37b86fd0dfe1e5c4bd8837106a21ac46e80ed140a1e5c4be8bcf0e46034c96d40ed8f2e25ec6128b5f12fa243c4fc848f0b1246ac7328cbf0706118418f80ec81a7001c4fc838501a602343578c991515034e54980d30042589200ec01d017503a620580fe803b0a5c00889ff0f2e260c4bd8ae916be042c90080e9003a28042ce85df29f64e64092cc6f0fd5042e502879712f62d7c14b8f7f0dfa1bfc0748105984246aa072c40f0822344a054c35308510076174838509460074856868900f63fca00ec2e904560e1425190ad0da201ec0548a9b1cfa0e740174011941602ec0088007140a280c4ff86f10bc2042c23089df0f2e0a8ca37897c8023007400380bd002101f62c484da80230a5c05d8a0b140a27e450189ff138e123c8ff85910bc2088c0828133129a259c4d08010803b0ba41158007003a4c4c25185251c0206ac09281611416057c0958b2d01ca07fc8e48589133e243c4a582991626060403e4125800e04945368a3114e6296c97f879701ea25f474e9186824b001c09282fd175a2ed492141258b1247da00ec0bb000e3854174812514da29cc52d92ff01ea00748c34125a026280c50289ff02161e5c17e820512f9042e80992b0803f007c05d40fb84560ba498987f3089d03be1a8814504e503a61c280fb01de0e7c1ce8caf01a600bc176807b00d708c454d401f9416007c4fb879700d6042c092897b16be03a44ef8a052206001c6de82fd13ee48040938a0101ee052c37d412793be)) (q (ReplayFast.packedGroup 6 0x7c75f91c482bf41e47629579131d054e4ff8a05000e010c09989c7094e054c0a780ad015e05763ce897d17221f144fe853f028102be34c95790e261a4434781590c8a4ea45a180ae82b31a441e0876f03da085a0a9c5a9138e010c25380ad02a6055e3cf91d112fa2f3c5c889610f8e26b48b28b9282a7010c1a486992af21c4c29e961082a326bc70c4149a85a45944da41418f3a25f45c887c70f8a25844bd8b5f02822e4a09dc79d12fa2e443e387c512c22614496897b184a2d7c5e7813b1faa26d4a16814197ca5da40f59226827702842068b9310b2160c469906d115104ce4ff8a0b0f3e02b44e3897d12f62e444b08ba516be04cc3e28535024e322490041338d46049e30a812396be12542c492011766398463b408b8c8a120404541119a921ab43cf897d17221f1c050858b0be237a429a82e10f3e260c4248d8312fa2f3c0dd82070c021d3c0ae839911a101f65af807d01fd042e3898793020312043228976819702842fe956f0376151a023c0cb008d03fe6128b5f092a46ac900837903d631da021c043017501ce2488072808727e402189fe81f7001c8e94043938e02b42ce804281d33a6c1a88e37033e00a4b4d4025804a4404074405f8f3a260c6c1897d16de25ec24788e300be427411b40eb99ce335c8d981e71ff5037e5c88961174a1eb2034c49700d1035616f90911a9901a600d8c9b11ae2ab41a5806881731e5c4c18ae912f62d7c97d8b1912fa2e444b08bd110de3fec3d6866102060a1c8da402d80f639ec01640a581be1e5c4be8b6f091e0d0c1be898315d22f445c88b0b051236a419d8aad1516326c16e81e880871e5c4be8b9112c22dbc585816b014a1de43bd8677008617d2052c79712fa2e444b08bcf161655cc64d8fb31ed2410405292aa816b144429e838d12e233dc1a8926c814710241b4800c8087326c3ce897d17a22dbc02191d91f6612d422080a2815b001c50440a39506210c11190408133160c4b6879d06e225ec68486308117138c1e54079865e07ba030c79f12f62d7c4be894b136a26ec68586f10ff2488434d932b0afe14540e040598aaa101c040802e80ab27a44f18c8f13c101161a480988077079c27440178b1228ac5b0940b12da07ac21e8c768023342c3fc857904a1001e05d8045007600446af8ceb016a01fc00b8e85000e1dd4216888b1bf9011602c80170022271c2ce803b0be63a1400380610b521e744be898312f62dbc5e88d8315d227e402a8a01140a1244519804509620cdc0518a030d92428430580f50116091c168807913be255416985e90bd62a9c65481cd2125022e0088791002e271c7428007043e08843c389df0612022c2118bb0814743e43778d390446424c18b8aad1eae0c3c28a407984620c240458e371761018602c80170022271c2ce803b1d0a001c4fc89fd1402124440b856921c2277c168879d044225f448890f916de2f445bc8a0301ea1b2485091df066e0f2202cc03b002201640518d5e80b3016430a80170022167401d85f31d0a1e744be897b130a2dbc612892d00f212444fe80611409028e67586d30979016602c8010807702ec0038011002e00ec59d859d138e3a143ce897d16de028a052c243187d028e02a888680e717a48d0891080c3149c22f84b10af646fc688906d0172236201dc0bb002e16743ce8011002e271c3d2828f13be088402c8de50fca001c30c897c802f005c05d40358f22165c83893bd296500c6a3f811b014600d200bc011002e438c74287e5000e2d7403c879712fa26145b7892d13fa149c018401984520a347ad401793fe006400b80111d0a018401d4031878612ca00cc01913f9005e03080310032004400b807f0cde3a143f28007144628ac4f1879712fa25ec4c2890f125a117c6128b5d106e15ec8df85af09fa1194056406180320044742800700a9005e00c8031000e004400b881528e2149403c8e8513fa00ee3cb8517130a24b41e1401793fe280c74289f90f2e25f44bd8c25179e124405e85e11222323c4fe8a0500aa277c00b86ef054e20dc79791be806308a400880070612080200cc011102e1d6400c4017892225f44bd848516de20dc00b40198022360434c933f102e16a474280071ae200c44ef822f0dda00ec52a8a2514a612443cb897d1306252c6c18ae900b237945288485122219f43a38d390032549c11283d9072e3d5a02cc22f02b21cbc9de403b8dda3a144fc84910f2e25f44c1897b179e2dbc4a58d83106e325401d8747140642ec55a926106820f5c550403b9d0a2dbc248883714ce17840c18017802e14cc01d40319b02205c74282e904561f7470081c70ce6498c7f9830d000a00c2008c0bb1416016403080a50cde1cfc008800713f227f402a87970afe12444be897b130a2dbc4878b5f270e24b405c84b109fa39840dc831907b9016605280610022001c02c80fb01aa01cc84180ea80e703ec36186531be236f45c4860b06a24144558811906ae0ad41b783e707e61f8403983d100e21682075c061014a03ec4ef40d58d86059c0b786511d9a0d4cb3996250d1a035202cc0bb13fe018405280fb13be282c00889fd000e03fc500879712f62d7c2ef898315d22c644c2892d12fa27e439f80eb14820162075c01101d503fe36187131d8a1a3c84183531c960f54b1240fb8d8600b407d83af06a6) (q (ReplayFast.packedGroup 6 0x4ec02e89e2819f02ec50580cf210606244ef879d12f627f45af8bb700b3050402c8077128a539a02cc8af0dda1c643f487eb0af215fc17e805901be00b49258d5a819f06240a080cf13ba273cbb486ed115e4f0a067ca0b015a06543ce897b16be25f40a0818900ba033c5af8141176e08c432986c10cf2064c30681611be2112c1b28781023250bc011975700e1033ebb080cf0dda22ba0cac79d12f62d7c0c4865306c619e45db41938ca61b043c38df100ed063e8d98c6f19ad062601b80ba83070d241b98181803e00b42818ac081a746ac3a292fb1841014638991cf0d1e05849d480d2800f001c028406d800e01b202bc00700ad05f6003969c82b7001c0ad417b800e2d6a0bcc0070d4905be003891c82d7001cacb4169800e3a820b3c007130d059600384ce82c7001c798415f800e3c8a0abc0071b410546003951a829f001cae44149800e068a0a1c00714d50506003814e827f001c0a1413b800e28ba07ec00714c503260038a4c8123001c53c4069800e0be2022c00714b239145214037806e27fa021c7991b3247444be84f5153d00de0038045006e01a474289c70086298c522852b1a92297c03f95790699010e0038a09006e032403489c70086129c07e8091149103f6742879f12fa2e442ef80fd02671ce472240c98086129c01b80691d0a271c03f879f12fa04cc2ef80c882672e44abc8e450e66291a034c007006e011402184a7026601a45314133806e282c4e3800714121e7c4bd8b5f13062ba42ef897d17222f3c08f87a30f3e25f45c88e6f13f903f635b853f23a1037e1f886c5011d02e61b7820e80d3274c5328a452a6a1e744be897b178a2e445af8e09285a25847308fa30efa1e744be8bd1178a38245c88961285a326c66680fd048e12543bc897b16be39844c2892d00d205043e1845a806f011402184a70b52271c5008037015a0244502405b800e08844f983b700a100de0228037140201fc02d9579138e3a145c285df179e2e4459285f91155016e01b8045138e280403f85df1d0a125404e8798806f001c2d480450086129c02d80ad01be4e7401b8091017229ca048c5df0f3e25f45c88961179e1ab46a48ae117761f1cab780fd014202445c940b9806e177c09980d50efa02e2099c79f12fa2e444b0897b16be260c57487a2806f129c2d4879f12fa2f3c5c8896112f62d7c4c18d830296297c53286ad1a921f1c05080370196540c3a78209221e228201bca5f0f3e25f401b8a6481bf02b4021813314161e7c4bd8b5f12fa16a425380df06920dcc4e3805d0e66277c501801f005a101c2bc839d0fda00bc11883b881bf1e7c4bd8b5f13062ba42ef8b1912fa037c4e34133808a280208fc6b90f8e06ec2fe41038f3225ec5af898315d225f407082db158d03865c8887d0f45016e505805b138e01143cf897d12f62d7c4c18ae914022e444b089ad020639dc3d1406186fa36ca02dc007008a298c2ef8a791382276c021879f03b225f44c1897b179e2f445748b5f184a4bec58c805b00c229c40708c2116cd018600389db1382298ca158b51081e19bc39f806105c6001c53185df163227045a88133023e2872099c337094e0e5427185ff00260c5418b8ced1cca0e4c770834906e61552030c0611f723e9202dc00714c629e497d962725fa0932022c9ff008a271c742805b0f3e25f45c880ad0d5a057402e90d7174a326c4ef8af5135a04fc8ed40c9892a0276003809c80b704cc06480450f3e25f45c88a051d0a01fc02d41338b52032402289c70086129c3cf897d00ba1ccc502807f0c4e27b2064c007008a271c7428a7100fe21fc24a879d013b25ec4aa82ce80c30b5414e4045941604cc4e38043019202b4030814b02a2027409d8a430f3e25f44c1897b172201746c18b5f21ae39bc4f4932b008a284c23392e12d4a474466c853f1c9d04ee02189c70266032405680611a921e7c4be898312f62e446c18b5f0d5a1f1c16f90d70296129c09d942d10ba2acc45282090a421d2209dc6ad0291027639f84a7013a290c1609768813b35243cf813b0a7e25f44bd854117222d7c86b932b003623bc04e8a0282a327fc06485a900c2052c0568133138e010c25386ad1a921e7c4be898312f62e446c18b5f21ae1f1c16f8149aa06411c3a786ff0dfa13ca09dc79f12fa1ccc5014061815a0324099873f138e010c1e7879f12fa260c4bd8b911b062d7c86b815700c204ec4db8a4313d239bc99580451426119c84e96a502921f12022ca430f3e25ec5af80450462550c73087ed29ce0bf41fc82c905a235340a4c53f113d04ee0ab89c7026602b43cf897d1722435c5e780c90086129c3568d4902921f1c5c982df10b2234c09d8151101e06da09dc043094e0e5409d4061800e055c4e38133015a1e7c4be8b911306360c5e7873f0086129cae981a72d0e14fc0308a5303361892030c79f12f62d7c995897d172239bc86b89831092018408181dd113d055e0568043019204cc4e384a713fe16a4356815682bb1acc29a91d0806f01744bd8b5f0b1600da064c79f12f605746128b5f092a162490084e10dda0dc4064415d82661cfc3cf897b16be162c4e383cf006f162401b4133941627fc0998a0482a7144494b413382a604cc4e380ad02be3b140ae41618eda4ea4347415d8086129cabc815c82bf010c0af834906e6) (ReplayFast.packedGroup 6 0x1e7c4be8b6f1722243c86b804313f20bdc9698859108220ec43c801b02f6460c22a8241063212da00dc0030b3a1e7c4be8b910ef608844ef804313f24b4c50290d705ee006c477822310b220ec067897b16be260c6c1877d1d0a282c999858d046e1484880802523d20cec1ba83df064d010e3cf897b16be00dc0378091088a282c02181b51d35010e0018a052026280c34e804280df02ec03789c70b3a00dc7428003015a2804502879902ba25f45c8805d21ae2e944ef8859012227e40bd9183170e090403940918462001c18487911d0a3b2c0b88077090638dc26f872b02f2029c1fa809080df01bc05d409b86e60644204840724fa1d42037ca0b015a167404e879f138e01bc04d85a914022d9c4be805d17222dbc4fc957701d5027605689c7000602741e7859d006e026c5008a05013e03bc0c8409d8b3a00dc04d809d0f3e25f402e809f80061e7c4bd8b5f13062ba404d8a01140a277c062812f16ce1634118834906e60bf406480cc813702ec50589fd0b3a000c3ce897b16be3dfc650406f80062812033c37b0d9602a201dc79f130a21c44c1884912fa2e44078800f0076019c3e4809b013e0a5201dc97b16be16340378ab312f62d7c4c188490a422a243f59101007503c635a82070f8e06ec77e406f8d66118c03791d081df1e644bd8b5f057503ae4bd8b5f12fa2e4486b898315d2360c0708ab30d661d140a640e18dee230418081e72e5a0092067d0d705ee4b4c55940cd803e140c01740c9852e075c2f68c211b2102762718730812310dc011400381e2000a031c37d00c501e607082db237101b609b850e801b1b04a17877080172e4486f87a2800702ec00581890006003431d881d0e36016e3c7849f049e2022006c00b000620744e3807f1d0a00340a1805b09f603f2006c00b138e01fc00380ce8007002c03f8e850312003438d878f031a0dc43ce897b184a000c8df80c880071e744be806d0005003600589c700fe3a140c4879d00f201b400640799d0a050c07e84950bce027202cc52b144500f61be807a801b25f402e89e713da15ec17a400b81d600340c4800b046200f40d48a0b0f2602ec8d7940a807b08c43c9863b0af900ae75f802a8017002c00689c7015a01e44ef81090b5a04aa005c0eb0f2600f4118800b060e0d3a005c18901d601643c9803d03ee18ec0448c0d04621e6c75f802f0562063423c8145071606bc0058022807b0624075808900b218ec60687930f3603bc15a8be714fe1594376871d1d7e11c4b1580cd0f0e1a648e384d50c1e087c2bc803d01ea043c4d089c70fd22c84048410f915a2f14125846881df18ec0448793181a3bb43c393371ec501e627b807881d702ec00680eb1416031650080c513ed03ae00680590312271c0568487033a27e204cc9ad19aa260c4bd8ae916be04ba03dcdb3001e04b4866862080f306744f1406b8f3247446a6898312f60b6c5748b5f0e1a1462006c00d017500ae3c994aa801b0624035863b00b20264006839f010200ac03d801f041e0dccb6484c4805702041cf802b03121204044879d12fa2dbc5c880790a4a0dec1c784c502be1f2437182d116220d4410780eb0026042c11f83f681d718ec10a81190e16377c309407981020e7c31d801f04361e041a8833320a2231c360810f0215003631d8ebf001a01ec03c8373071e1314371813b032a00ba03dc63b01dd01e60068ebf02c218ec23c839d0226101c3cd807b035e008a006cebf0c76120403c8125001901e63c08257030500362408ebf0c760034009823f20a2064c0d7802300f607bc0758406801b022475f800d005e04f41d486c10dc61b5403c400da8460e7415f813900190656108876f0b961dc20c1c78118d20d420b0cebf0c760994017413b8c7611e41ce80ef022604960d784c48227101c204807b2ce62aea075c39d07ed01ae03580ba814b378426f84c506a2007a035ca0b138e044c14b806b014a2804092813b02861e742f3898312f650945748b5f01d504964fc8a03091e209c3ce85e70e0241244be898312f650945c88ae916be088c96990c9024a326c235862281d7088c075412f93ee280c245818e814b28040c4806b015a27e4097879d12fa260c4bd8ae9014a27da097c9f90ca21e744be8b6f113a2e7a052c48f06fa238c0524113813202ea067c4f713bd01ae05d8a0b00b2062404c8183090e01ac804879e810f260c5748cd7140501ae1b98349003e1e744bd8b5f0306021c371807b025e101c1ce806b005d021e32983730692007c28e8087089615e41ce83f90fd200bc08986ed042502663cf89c7015a068c4be40878ca637c2030c74500c1016605d89fd019e1cfc02c8a0b015a185429581950f39016650580cf00b2062431d809900b21e7410e89f880b3033c02c83491d365bb202cca0b00b20624067863b010e026604c813a810f271c3ce897d010e0624762879d12fa2e4431d8be7046229fc0cd8ebf1c0e1f24040917c810f2e44a9c89c70a76058202cca0b015a0624067879b056a0fac1a480890f3a25ec5af81a500b2021a0d2c79d12fa271c0d1c05d13bd01f603e81a195fa4a7c64d419d8a62124469340998f2602620cdd5f710ae5da20cac985125a25ec5af8bc50afe1fa4730900f18ee21a42ba4193857224c47f840cf8176282c4fe80cf13f202b410e879c82c3)))) (q (q (ReplayFast.packedGroup 6 0x1ce005804700e21e744be8b9100e655e4b43817b1406282c4c780a10f3a25f44bd8b5f1296277c16c89f9091e08dc7308709030901ce03880350f261c4c039817b0f8a1a64080407380061e4c3228413028a00ac7e08387006a08a41a8839f0802042c20396e7016639ea038c003006a08a43c984e30026022c1428071097e1e1a038c00309c608a43c984810c8a01bc0a28c69202a1754127891a808f006c00580471d0a00e402440478006050400586450f26011c3ce897d12f62dbc5c88b5f2a2e1a6403888510032359c6ab83372cf2553c1d297610dda0632038c6450e263b14132876f1d6a085a023c141001602243ce897d12f62e445af80412d0e55e43e38a030142277c16c8a0b13fa2904bb0853f1cc21c1c44f404180061e4c32287131d8a104c7e08265028a0e1ca6280772e420eac1d284d2806b52ec001400b801602b2007c00309c60a342b7857108ae3dcc0aa400b806a027c007800b1d0a1f945028b5d0f3a25f45b78b91121e011c2988d250962460c17b891914021f1402083370d3206fc4208859087621e403983cd26ae0a8422a404793f2003e01a80a50f3e2614438898311ca25f45c8809f00e216a40058e850f22026c0ae80a7012a003c01a80a5013e002c8e88d4d0d320b4403d400fa1b2129c74285371566216443d886d003627dc4d6800f008d0256001811b28fe02540ab82ca814f000c4f089eb0f2208a41be8271022a025407b89ab0bee183a052c09f006a01c40058e8506c6026c3cf897d1722029c4ef80a51401029e001852527f61a3448c40a58006138c1b18eb109ae1234444804f0d3241ac8e88a030a6e1bbc2f38484813f002c74280350f3e25f45c895450a6e14d404d89df21b2326c50089ff13062ba46c186ad0dd630ca04dc03514090256001828d0add024e4c0879e80e302b40058e8513fa01c4295879d130a24b424d89f880e300d40058e850a5601c43cf8985125a2814049827480f7000c11487911cd209c407b847280e3000c0058e8500f60d8c3ce897d1722391411487910d3201c203dc03500163a1469e803c80e322243c3403d817e551201ac0ad001601fc04d8035007a002c03f809b0b521cfc7428a010f3a25ec612898315d2239450189ad13ee1c141be85871b6500f6005807f013600f4243803500163a140388a010f3a25f45b7897b184a260c5748b91092a27e429884b3140626b487c87050b0e0104112807a80e31e744be897b184a260c5748b9100163a1424a89eb13da01c44d589e30d56161c38288430129026e0058e8514021e7c4be8b91140627f443185e70265025641a81a0812353a4001407b906a0cfc57e8090807b2804005807f2af200f4005806b1d0901c623789e280d705ec8e8403d8f3e01c4005807f00d616a4abc873f1d0a01ec4c18ae911ca21244be894b140626b44fb8507007901ee00180d7103a12042718f7316822db2038c00b00fe01ac01ac003006a2074276406b80163a14033d579009302fc8e8400b815a282c005804900c3277c50285f10f31002e5058a010092019c00589df140605ec035400b8016019c0248a030e021574030848713f9019e39f8049001617cc337806713be27e40bd84911a9a47443cc82d905b625f44bd8bc50d7a2d7c20281b90e1a0a84039886480cf002c3608d7900c30314024ca0b14020124030879912fa25ec5c88b5f13f2277c86e8a0516ce0bdc86c858d1ebd0186005804902920d243cc897b16be5f842bc809b103e1bdcbb040499416280400180950e7e002c0248c15001a0182024c79912f62d7c4c18ae912fa252c5c88b6f00f6280c3a287010bce335c8d989f926a2079c4358dd32aee23bc28c83db0cf9003600184810ca21b040338679046a13ac30683570046045402483510a1a01c401781f300190256505814100f6002c50080030f3a25f44bd8b9116be545cbb086990dda1c045018c150d221a3c0ac94eb0ca24ea203dc0030e7e002c04a85a903221e744c1897b10922394574809f14ca287c1be8bef1386003c1d0807b086610c4872409f8006025400581910e7e2fbc50080618f3a25ec5af898311ca16a44ef870d135a01844fb40959416280400581410f3a25ec5af97610dda1c044578a028043000c1b280210d9602544448154813b0b444c7409580062e84308811b01ed00de00d80368087010c55980e080871bdc963400b815a282c4ff8a010f3225ec5af85df13062ba458c92fb12fa2f3c5c8811f22c622dc4ef81030016010c3518a890f46226416d8d4d012a02743be84dd03160abc06e8bea813b309445b85df122220dc0718ffb055a186c3f384e081230b643e6406f8006138c340405d8036460c3ae918080871e7c4be8bcf0bbe2e4408f897b23a21f1c9b882db17260d0464d84a909c900de2958278804b28044ff89df141627f43cb897d130625ec5c88ae916be21f4005401b8476000e05d89c7015a167401289f9033a1674001879f12fa01744ef82311722281401289f9019e435c4bd8b5f1306360c00d80d500de3a145059333091e27f411b852122021fac8f4874905fa280c34c815301020292012c003140a16743cf897d1722435c00d80d5004a0574559803700ba277c4bd8b5f0122282c2909200804b1674037879f12fa017422289de803708844ef82230efa1dec0018a050b3a) (ReplayFast.packedGroup 6 0xa2c4d84025804a002401a8576804b00242bb80ad004a2804505800304520024141879712fa260c4bd8ae916be02445b78b9113be27fc4fc887d2aee1e8a012c003004a282c5008bef00661e5c4be898312f62e445748b5f13be01e44ff403380120a0c1b9802b13ee1e5c4bd8b5f130623942d4873f0012277c386874500c500ae001857109c61a047b98137021a055410a8176804b00942bb8008804b02b40018bef0049002e1ce8116801302b400d800b00123a14015879d12fa2e4401c8070805734f4001803b0f8e0b440048e8500562814019800b00321e7c4c1897b1b06309401e8a030f8a14d429b89df135a436424a8ab3047a326a01ec00304521e3c392878704e204540a2822d289e130c44682808077006c0058039001100ae00580330012015438d863b0056207402d402b801201247424009941600f4030800b005600cc01d803d0f3a25ec5af89831b0625f45c8814900be281403387c50f8e282c29280a105a2002450189f90de247a49639101007d00260018793012a01ec1a8906b0012051411683810156021434485dd0bae111ca2d405f807a5a8c005802b006600ec01e86990292017c03dc0030f2608a404a80b506a2368c3b0800928da0e7c80a852e80bf002c34c802b0f3a25ec5af8a0b016a1bb4bb0403d807600f43ce897d1722017c038c17b0f89017e00580330d32359c19b800b007a00ec04a848d00bd019e69e9516807b000c019802b007600f4005403b813e019c01d817e80b30064001403b8cde01c4033800b006601643cf8a050076027a02cc0030c82046c3c1804f00b101c600180670066002c34c82b70f3e25ec04f8615014a00ee01d85f11415019e0018033001618ec039879b0046013c0338d3d00061f1c168822d0ed5019e001800b00661a647f081150ed50166114809d04cd015600d8038807f123c11b403b805627d44f789e1007626aa01ec63b1d86109a019c01b006655e401e8e85007e024c3cf91d10142280c4be897b0a6a01644a5814b13be0b644ff85910bc254ac02a883680b300ac01e8e85006655e43cf91d112fa14dc29a8bcf17221f1c50189df05b227dc4ff89ad10b24a8476780f9067a20ea01fc00b007a3a14019803f00cd015627c8186807b00ccabc802b007a024c3cf91d1014225f44c1897b1722360c5af8a0b1406015450289f70de2342c253816b258e336c3a384f52a0500f6019802b007a2e1402ad579179e280c4fb89ff098227e201ec03d0e7e00ccabc802b001618543cf91d112fa25ec29b8b910f8e280c4ef82d913ee01f4505403d806655e4015879d131e25f45018bcf17225a1c4ff85250692129c2f08ecf01960cdc2d481fc806700cc02a879f12fa2e44aa2817b007a002c392878f00aa00ac02c80db0c662f74a4a4059807a01360268002807b282c01580550066002c3cf897d17225514298897b0cde185403885f1007a01644d5407181fe286202ac07f141600cc3cf897b0e7e19bc02a4059803604444f44055824e002a029ca1101fe293a023c53100b100ce0198e850016026c4ef8a0b0f3e25f45c8954512f62d7c5e78047140a1f1c86c9103014227fc4fc84a9046d011e66f89fe807b00d40054033805600f43cf897d1722014c34c87c70e7e2f3c5b7898311ca027c00580470b5239ec046803313c2278c4f480551356255c80f85e323b900ce16c89f713fe27e44d6834712ae00ca029c00b0e2600ac05a40479d0a05040579516807b3b14005402b801600ac01e8089008e3a14029879f12fa2e440bd891880a7000c3c78e850c7e1c9411a8e81278e18c47098389070e014a023c00b007a022401580470f3e25f45c8891902f6002c01e802b0f3e25ec5af804712fa2e4450589191f0615e4292863f00e2022c10d879302dd01c6005803d011200ac038879f12f62d7c4be80471722246450589df003a16a41ca87c700f62812045c0030d3205a4306836106ae047408a83f3004501c6001803d0032002a023c00b007a022402384950f3e25f45c8817b0f8a1a64401833700e1017e0bd8070808f002c01e80030c7e1e4c04a8351028a04549e38e8b070100f6001802b007a55e4023879f12fa2e44502897b184a260c6c18e8523a214d400580930142280c13f89df05b226b40d08ab3092a08f201ec01b001600ac02387251d0a00e43cf897d172200f48aa806b000608a4392878f04e233dc1c4831a808f011c005808b016602a4505879f12fa2e448e887c70142545c2d4839513be0b644d6805f13f102ce31580a980562812053c6ad02a1011e015809f0f3e25ec5af80c70006002c015879f12fa2e44aa28525013e00f4037814509c625ec4c18d83029218543378047014a029c15891e7071258dc1d68e9709ad029e00182290f261bb46d18747202a43ca023c00b013e19bc015879f12f6185402380a5824629ca04fc00b01370d2404ace4b0005022e001828d16c501ee16c80a10f3a25ec5af897d129601ec3788d0b21fa0a6c201407b9452017c4dd407580060d440868f52802f005c5394047a6e61ab42f88a5a8057000c0058047005609fc0f840739aae000a038c79d12fa2dbc433402b8006011c240800b0c8a1e4c01a807100261e744be8b6f172201cc1618d5720a208fc015825700460fdc03a849502f61f1434c89b91acd01d6262839f00e9)) (q (ReplayFast.packedGroup 6 0x2d7c4a580090a4a1e4c0a4801106a2051400e801f07c64d1c48d80310bae5a6c22481b2803f01e4013401180121e4c29280790022007c01980350016051c1594035a68e052420480310bae49f420a8443077e43d41fb403380f22a6c0058406806305243a840118a4a282c0b1815100225462014c019000200940148015003700cc5188a25003628aa014c02500020024007802925ae0b4407440298012003c34c8031239e02041838acd09be0b441a88b950a4a03340534025803200d401495790002002414b85770f3e4744049897d0a6e14d45e780248053003c009c00900f21e4c43a819f028a08cc014810700d209aa000c01300761e5c4be8b912d0e05ec009957900764b5c3cb897d17225a1c0508bcf00120a5c00c80010b5200f42a180248003004cabc803b25ae1e5c4be8b912d0e02845e7897b1296058c0ad951900024a842f08ecf01da03e4ab78c9b11d233348b48bb3217a19f2000c0a12af2058c0ad9519254217840dd956f193602cc474800101b2154201dc0132af2002414b80190aee1e7c8e8897d179e2e443e380a1006a14d4012c9ad13fe009450140358136003a00cc035001d004e39f800f0c2a19bc009879712f600ec022800f00261e5c4be8b9100121c4c0b6805b028202bc3e2804902b5004e004800f0e26006402280130aee1e7c4be897b1722010402680790f2621d405b8cf6809b1c4c0b693fb09c601bc142855280830064004866f0e7e18540a0804100a614ac02840459d8a003a00cc00901fa006201dc015024628c201cc0810c8a508c04193e1070e0fe2012c0ed0151003e0128009000e00e40128e85001e00ec2bb806b002a1e2201dc009004a003c3cb897d172200ec3e382d1116601e418487911c6e01dc071403b93fe337c01cc025005f01fc0038008804b0094007857713fe1e744be8bcf17223794abc8009052e474496b811f2ade00ae05080a8804b03ec015802500120a5c3cb8015130625ec5188a2515b6289c5748b5f27320402012c009005a009402a802f09890096004803906a20094505402f80e2065c8004025804a00ae004800f01a6006603c834901be00b4045900105922314047826f01c5003e00c8e85002a003c4fc40198056003c00c89f88057003c0158167007614c4017403b82ce1e5c4be8b9116de55dc00482970f8a2e54072808c805f0024017835100be149429d8165019a0c14a67402b81a6017c007800900ea00ec0128a0a80333794abc8009052e1e5c96b897d179e2e444a596870a8a150c00c40158f2e25f45c88531002a1f1200cc0a9023e06c45288a5b14a654745a74015892214c400482970f2e2e546bd897d037e103c00a400f801e002403c805f061246b2007c00f001201e40228de500be00ac00c804c805701146f2800f001201e402f809f00c200ac3cb80191306019452d40619bca002403c8797003225ec5288a5b14a62d7caa18e3a808b03ec07e8009014a003c03c805f008a4fec96b82d100f6013c06e8e7b00460d641f4847e808b002403c804525ae03d4168808e808b1e5c4be8bcf172239140228b251489013652a8a5114b604c4529400f801e1e5c4bd8b5f009a1ab4528873f2af20024b5495850576367c0b283490af20dcc06680a300c204d2007d57901fe3a1403f8a5f14aa1adc2ef87971306030c5748a4900fe297c004805f26621e4400781291f7503fe07f80d38f2e260c4bd8ae916be034a015d3fb0055034e0048297141627fc0698a0082034bec08240ffaaf2281407ec349001201e401d80a501be00b404580230592013c1f58e288037006c4d840f78f1e01e4392931110e902f65138a31026228a2053c0a72a3100c634c81530179006e00d8110800700c400140ef983e000a075c2450005038e090800281c339a400140dd8a9e000a06dcc150005035e7ad800281ab0a4c00140cf803628d2065c4ab0005031e4958002817f3dcc00140b99ea6000a05acec3000502ce00d952a816351fc00140ab9e9a000a054c01b05c1029647c8002813f44c4001409d950e000a04bd4010005023e1308002811b006ca13408ba4aa000a043d2570005013e027800280fb099c001407b84c6000a03cc22b000501c6172800280db0b9c001406984b2000a033c1150005018e08d800280c30434001405f851a000a02eca0d2d0a567460c405b898a015601c8351030101463e296870d320142024c009004a00e41a8403f843a27f201eca25012e032a01dc003045623e40168039098a0d4420c80cd06a62e9a01cc003005a00e2017c003021a4bd2012c009005a1f3c012802e8073067c5ea92550d8a1532017c003001200b45df82fd060e47dc017857901710096001879712fa2e4400482d124aa2e5419586c50a4a023a00acb6f17220172004c00300120a0c00a857704521e44012811b28fe39a40ab80b100d2072c03680310f0d009605689ff004a00ec50286ad007100ee0048015009a15da01cc0151d0a31f403840258006005403f9579001227fc50185e104520a0c00cc00325ae4bac67d4015801215dc00180090506282c1148039004a046ca3f8e690032053c0588a0100d2496c0e5803b002a0d9c0ba8797150e04a4043403b800612ac0124039800600241418025023651fc2558e6902ae144c02780152e422bec034402580060094a5d80fa8067) (q (ReplayFast.packedGroup 5 0x36045806d0041002e002807f001204fc03c83090f2205cc02588751096030426f4005815a00040048079000a0a0c007800b000a0a0c0008a0b0aee00440098149001a000407082d10162002403c809d019602140f280471729004e0008283001201e40488576802315dc058800901c201b492d8bb50506018c05c8087002200341a98a7708310046070806d0dc6036c00c400f81ae15da005c00505060004004857700c6038404382d106ca397496b4005800a002c00789f8800b002c008879f000200145e28089002a01643cf8983109225f45c88009052e280c4d689f70026281200ac089001201e431d80150f3601cc04580230f26013c03e80f5002e270c50f8b4502524f3c31b8ebf1c0e2b9a00bc63b00e61e6c0448c0d0f26002400a800900f2022c011804f00fa03d44d689f7006e2d144fe812927f602fc31b87d5058a1352009c15d1cb63574078802a8017001400880010026005c0a4800900f21e4c04a835100ce05146b480f303323bfc31f80850036131400585d30bae49f49a3821a80370014008879f12f62d7c009801d002f0004004863b00f202541a88067028a02d467a8b1d00720ac40368e070591004e222800880230004002866f0c2a0044009801f0036005a00fc79f12fa2e445b78009052e05744fc9183019e4a4200dc0590f2618ec38982c30cf2089c318401380260012008c009012a0d440a280aa800b282c008800514021e7c4be8b6f12f62d7c4c18ae91b062e4400482971efe28143f597692aee209c02140119416001400d80110f3e25ec5af80012e8e20e42bc92010692039c1b98191080e102493e80308037282c4fc80050f3e25ec5af800900f228045028f7f16ce0aec2c68d9905fa0d2452080c906e60332008c0bd145500365008a0302622812002c00514161e7c004829712f62d7c4c18ae91402280c3a2818e800b282c008879f12f60004002800f001a00fa00cc0d501d6318406840118f3e25ec5af898315d2000400480110032289c51896971452017466b874526a2035479089b08033282c0048001002a0044073848700120a5c04c8a00802b018c32980ef17821b8c0278096802327e400086c10f3e25ec6bc80058002036c0048a0b140226b44fb80c506fa00145209248801f1e7c4be8b9116de002414b85310922460c8e890891086103c046400580b601c403c802d037a016a000c0ad000a0004742801513f100160048001001e0044003878f1d0a01e407b872510ea05f4b3080c7061a0012008c02f00030004012879712fa2e4400c80292d0e0044298801a8023003c012879712fa2e440149687000257ec168801912f6) (ReplayFast.packedGroup 2 0x17600140048007000a002400083090e4a01fc03c85ed00ad00060048005000e002c0028e85000200240b8842300061b2c04580e123b6127454a400382e21e44184807900065d02005c0050012001c0028001001201fc005800d00f20c243c88e3710e9))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474338 : (runProg 6 (evenMask 217) (s2474338,get4 s2474338 0) p2474338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h11 h12 h32 h43 h44 h52 h58 h59 h61 h64 h91 h96 h113 h122 h125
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
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2474338 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3254,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1158,(R (R Z4096 u32 32) u96 96),Z1158,Z1158⟩,(R u6 Z1912 6),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z622,Z3489,Z622,Z622⟩,(R u91 (R Z1374 u75 75) 91),Z2054,(R Z2724 u61 61)⟩,⟨⟨Z858,Z3712,Z858,Z858⟩,(R (R (R Z1555 u15 15) u27 27) u32 32),(R Z2300 u61 61),Z2817⟩,⟨⟨Z1004,Z3861,Z1004,Z1004⟩,(R u43 Z1763 43),(R u43 Z2387 43),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3302,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u57 Z1223 57),Z4114,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1947 70),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u6 Z653 6),Z3545,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1434,(R u121 Z2107 121),Z2757⟩,⟨⟨(R Z894 u66 66),Z3750,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u1 Z1655 1),(R Z2327 u125 125),Z2840⟩,⟨⟨(R Z1051 u69 69),Z3883,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1824 u44 44) u52 52),(R Z2430 u107 107),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u12 Z434 12),Z3327,(R u12 Z434 12),(R u12 Z434 12)⟩,⟨Z1275,Z4139,Z1275,Z1275⟩,Z1979,Z2677⟩,⟨⟨(R u71 Z727 71),Z3608,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,Z2150,Z2780⟩,⟨⟨(R u91 Z935 91),Z3786,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1701,Z2345,Z2862⟩,⟨⟨(R u70 Z1086 70),Z4046,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1846,Z2468,Z3158⟩⟩,⟨⟨⟨(R u12 (R u11 Z533 11) 12),Z3382,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,⟨(R Z1317 u122 122),Z4155,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2022,Z2693⟩,⟨⟨(R u1 Z808 1),Z3653,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1502 u32 32),(R (R (R u43 Z2191 43) u44 44) u59 59),Z2800⟩,⟨⟨Z981,Z3825,Z981,Z981⟩,Z1731,Z2366,Z2897⟩,⟨⟨(R u7 Z1122 7),Z4078,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1879,(R u57 Z2493 57),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3258 u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1184 u8 8) u32 32),(R (R Z4100 u32 32) u96 96),(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,(R u6 Z1920 6),Z2586⟩,⟨⟨(R Z631 u69 69),Z3501,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u12 Z1391 12),(R Z2062 u72 72),Z2730⟩,⟨⟨(R Z868 u2 2),Z3718,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u91 Z1573 91),Z2304,Z2821⟩,⟨⟨(R Z1025 u5 5),Z3866,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1778,(R u43 Z2394 43),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3312 u96 96),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4118,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1952,Z2627⟩,⟨⟨(R u70 Z668 70),Z3563,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1450 u61 61),Z2122,Z2761⟩,⟨⟨Z898,Z3760,Z898,Z898⟩,(R u65 Z1670 65),Z2331,Z2845⟩,⟨⟨(R Z1056 u69 69),Z4032,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1828,Z2435,Z3086⟩⟩,⟨⟨⟨Z453,Z3335,Z453,Z453⟩,⟨(R Z1292 u58 58),Z4143,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1994 71),Z2681⟩,⟨⟨(R u12 Z752 12),Z3620,(R u12 Z752 12),(R u12 Z752 12)⟩,(R Z1477 u125 125),Z2158,Z2784⟩,⟨⟨(R Z947 u67 67),Z3801,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1710,Z2352,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u70 Z1095 70),Z4051,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1850,Z2473,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z580,Z3388,Z580,Z580⟩,⟨(R Z1321 u122 122),Z4159,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z2033 u8 8),Z2697⟩,⟨⟨(R u65 Z824 65),Z3661,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1514,Z2266,Z2804⟩,⟨⟨Z988,Z3829,Z988,Z988⟩,(R Z1742 u66 66),Z2371,Z2903⟩,⟨⟨(R u7 Z1129 7),Z4083,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1884,(R u57 Z2502 57),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R Z3263 u125 125),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z1193,Z4105,Z1193,Z1193⟩,(R u6 Z1925 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3509,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1410 91),(R u57 Z2070 57),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z876,Z3733,Z876,Z876⟩,(R u91 Z1579 91),Z2311,Z2830⟩,⟨⟨Z1034,Z3875,Z1034,Z1034⟩,(R (R Z1797 u67 67) u107 107),Z2410,(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z3316 u96 96),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4122,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u7 Z1967 7),(R Z2641 u113 113)⟩,⟨⟨(R u70 Z676 70),Z3569,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1454 u61 61),(R (R Z2138 u44 44) u58 58),Z2766⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3767,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u65 Z1681 65),Z2335,Z2850⟩,⟨⟨(R u6 Z1065 6),Z4037,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1833,(R (R Z2458 u44 44) u64 64),Z3096⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z3352,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,⟨Z1296,Z4147,Z1296,Z1296⟩,(R u71 Z2002 71),Z2685⟩,⟨⟨(R (R (R Z790 u72 72) u76 76) u96 96),Z3633,(R (R (R Z790 u72 72) u76 76) u96 96),(R (R (R Z790 u72 72) u76 76) u96 96)⟩,Z1481,(R Z2166 u122 122),Z2788⟩,⟨⟨Z954,Z3810,Z954,Z954⟩,(R Z1718 u2 2),Z2357,Z2886⟩,⟨⟨(R u70 Z1102 70),Z4056,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1858,Z2481,Z3198⟩⟩,⟨⟨⟨Z607,Z3437,Z607,Z607⟩,⟨(R u91 Z1357 91),Z4163,(R u91 Z1357 91),(R u91 Z1357 91)⟩,Z2039,Z2703⟩,⟨⟨(R u65 Z835 65),Z3675,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1526,(R (R Z2274 u76 76) u107 107),Z2808⟩,⟨⟨Z994,Z3837,Z994,Z994⟩,Z1746,Z2377,Z2908⟩,⟨⟨(R u71 Z1144 71),Z4087,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1892,Z2511,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3295,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z1213 u72 72) u96 96),Z4109,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,(R u70 Z1940 70),Z2613⟩,⟨⟨(R u6 Z647 6),Z3519,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1429,(R u57 Z2081 57),Z2753⟩,⟨⟨Z884,Z3742,Z884,Z884⟩,(R u1 Z1647 1),Z2320,Z2836⟩,⟨⟨Z1041,Z3879,Z1041,Z1041⟩,Z1812,Z2418,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3320,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u121 Z1261 121),Z4135,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1974 7),(R Z2646 u113 113)⟩,⟨⟨(R u71 Z714 71),Z3593,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1459,(R (R Z2143 u44 44) u58 58),Z2771⟩,⟨⟨Z928,Z3778,Z928,Z928⟩,Z1694,Z2340,Z2856⟩,⟨⟨(R u6 Z1073 6),Z4042,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1839,Z2463,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u12 (R u11 Z528 11) 12),Z3375,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,⟨Z1306,Z4151,Z1306,Z1306⟩,Z2011,Z2689⟩,⟨⟨(R u1 Z798 1),Z3642,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,(R u43 Z2181 43),Z2793⟩,⟨⟨(R Z975 u52 52),Z3817,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1724,Z2361,Z2890⟩,⟨⟨(R u7 Z1113 7),Z4060,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1869,Z2485,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨Z613,Z3446,Z613,Z613⟩,⟨(R u91 Z1370 91),Z4167,(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2045,Z2710⟩,⟨⟨Z849,Z3696,Z849,Z849⟩,(R Z1531 u96 96),Z2281,Z2812⟩,⟨⟨Z1000,Z3854,Z1000,Z1000⟩,(R u43 Z1751 43),Z2382,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z1152 71),(R (R Z4091 u32 32) u96 96),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1903 u69 69),Z2551,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z3255,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,⟨Z1163,(R (R Z4097 u32 32) u96 96),Z1163,Z1163⟩,(R u6 Z1914 6),Z2579⟩,⟨⟨Z625,Z3491,Z625,Z625⟩,Z1375,(R Z2059 u72 72),(R Z2725 u61 61)⟩,⟨⟨Z860,Z3713,Z860,Z860⟩,(R (R (R Z1559 u15 15) u27 27) u32 32),(R Z2301 u61 61),Z2818⟩,⟨⟨Z1013,Z3862,Z1013,Z1013⟩,(R Z1769 u3 3),(R u43 Z2388 43),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3304,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u57 Z1225 57),Z4115,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1949 70),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z661 70),Z3546,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1439,(R u121 Z2109 121),Z2758⟩,⟨⟨(R Z895 u66 66),Z3756,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u1 Z1656 1),(R Z2328 u125 125),Z2841⟩,⟨⟨(R Z1053 u69 69),Z3884,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1825 u44 44) u52 52),(R Z2431 u107 107),Z3083⟩⟩,⟨⟨⟨(R u12 Z437 12),Z3328,(R u12 Z437 12),(R u12 Z437 12)⟩,⟨Z1277,Z4140,Z1277,Z1277⟩,(R u71 Z1988 71),Z2678⟩,⟨⟨(R u71 Z732 71),Z3610,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1468,Z2152,Z2781⟩,⟨⟨Z937,Z3787,Z937,Z937⟩,Z1704,Z2346,Z2863⟩,⟨⟨(R u70 Z1089 70),Z4047,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1847,Z2469,Z3178⟩⟩,⟨⟨⟨(R u12 (R u11 Z535 11) 12),Z3384,(R u12 (R u11 Z535 11) 12),(R u12 (R u11 Z535 11) 12)⟩,⟨(R Z1318 u122 122),Z4156,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2023,Z2694⟩,⟨⟨(R u1 Z809 1),Z3654,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1505 u32 32),Z2260,Z2801⟩,⟨⟨Z982,Z3826,Z982,Z982⟩,Z1733,Z2367,Z2899⟩,⟨⟨(R u7 Z1124 7),Z4079,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1880,(R u57 Z2496 57),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z3259 u125 125),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R (R Z1187 u8 8) u32 32),(R (R Z4101 u32 32) u96 96),(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,(R u6 Z1921 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z632 u69 69),Z3505,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u12 Z1395 12),(R Z2063 u72 72),Z2736⟩,⟨⟨Z872,Z3719,Z872,Z872⟩,Z1575,Z2306,Z2823⟩,⟨⟨(R Z1027 u5 5),Z3868,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1784,Z2396,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3313 u96 96),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u121 Z1249 121),Z4119,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1958,Z2629⟩,⟨⟨(R u70 Z670 70),Z3564,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1451 u61 61),Z2124,Z2762⟩,⟨⟨Z902,Z3761,Z902,Z902⟩,(R u65 Z1673 65),Z2332,Z2846⟩,⟨⟨Z1057,Z4034,Z1057,Z1057⟩,Z1830,Z2437,Z3087⟩⟩,⟨⟨⟨Z454,Z3337,Z454,Z454⟩,⟨(R Z1293 u58 58),Z4144,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1997 71),Z2682⟩,⟨⟨(R (R (R Z763 u8 8) u15 15) u32 32),Z3623,(R (R (R Z763 u8 8) u15 15) u32 32),(R (R (R Z763 u8 8) u15 15) u32 32)⟩,(R Z1478 u125 125),Z2161,Z2785⟩,⟨⟨Z951,Z3803,Z951,Z951⟩,(R Z1715 u2 2),Z2353,(R Z2882 u52 52)⟩,⟨⟨(R u70 Z1097 70),Z4052,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1851,Z2475,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨Z590,Z3390,Z590,Z590⟩,⟨(R u91 Z1350 91),Z4160,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R Z2034 u8 8),Z2698⟩,⟨⟨(R u65 Z826 65),Z3663,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1516,(R (R Z2271 u76 76) u107 107),Z2805⟩,⟨⟨Z990,Z3830,Z990,Z990⟩,(R Z1743 u66 66),Z2372,Z2904⟩,⟨⟨(R u7 Z1130 7),Z4084,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1886,(R u57 Z2503 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z3291,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,⟨Z1196,Z4106,Z1196,Z1196⟩,Z1926,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z641 6),Z3510,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1416,(R u57 Z2072 57),(R Z2750 u125 125)⟩,⟨⟨Z878,Z3735,Z878,Z878⟩,(R Z1584 u96 96),Z2313,Z2833⟩,⟨⟨Z1035,Z3876,Z1035,Z1035⟩,(R (R Z1798 u67 67) u107 107),Z2411,(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3317,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4132,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u7 Z1968 7),(R Z2642 u113 113)⟩,⟨⟨(R u70 Z677 70),Z3570,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1455,(R (R Z2140 u44 44) u58 58),Z2767⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3773,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u65 Z1684 65),Z2336,Z2853⟩,⟨⟨(R u6 Z1067 6),Z4039,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1834,(R (R Z2460 u44 44) u64 64),Z3097⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z3359,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,⟨Z1298,Z4148,Z1298,Z1298⟩,(R u71 Z2003 71),Z2686⟩,⟨⟨(R (R (R Z791 u72 72) u76 76) u96 96),Z3635,(R (R (R Z791 u72 72) u76 76) u96 96),(R (R (R Z791 u72 72) u76 76) u96 96)⟩,Z1486,(R Z2167 u122 122),Z2790⟩,⟨⟨Z956,Z3811,Z956,Z956⟩,Z1720,Z2358,Z2887⟩,⟨⟨(R u70 Z1103 70),Z4057,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1860,Z2482,Z3199⟩⟩,⟨⟨⟨Z609,Z3441,Z609,Z609⟩,⟨(R u91 Z1359 91),Z4164,(R u91 Z1359 91),(R u91 Z1359 91)⟩,Z2040,Z2704⟩,⟨⟨(R Z840 u113 113),Z3684,(R Z840 u113 113),(R Z840 u113 113)⟩,(R Z1528 u96 96),Z2276,Z2809⟩,⟨⟨Z995,Z3839,Z995,Z995⟩,Z1747,Z2378,Z2909⟩,⟨⟨(R u71 Z1146 71),Z4088,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1895,Z2541,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3296,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R (R Z1214 u72 72) u96 96),Z4110,(R (R Z1214 u72 72) u96 96),(R (R Z1214 u72 72) u96 96)⟩,(R u70 Z1941 70),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z648 6),Z3521,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1430,(R u121 Z2096 121),Z2754⟩,⟨⟨Z886,Z3743,Z886,Z886⟩,(R u1 Z1649 1),(R Z2323 u125 125),Z2837⟩,⟨⟨Z1043,Z3880,Z1043,Z1043⟩,(R (R Z1820 u44 44) u52 52),Z2422,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z417 u75 75),Z3321,(R Z417 u75 75),(R Z417 u75 75)⟩,⟨Z1269,Z4136,Z1269,Z1269⟩,(R u7 Z1976 7),Z2674⟩,⟨⟨(R u71 Z720 71),Z3596,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1460,Z2145,Z2775⟩,⟨⟨(R u91 Z929 91),Z3780,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1695,Z2341,Z2857⟩,⟨⟨(R u6 Z1074 6),Z4043,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1840,Z2464,(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u12 (R u11 Z529 11) 12),Z3376,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,⟨Z1307,Z4152,Z1307,Z1307⟩,Z2016,Z2690⟩,⟨⟨(R u1 Z802 1),Z3645,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1491,(R u43 (R u11 Z2183 11) 43),Z2794⟩,⟨⟨(R Z976 u52 52),Z3818,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1725,Z2362,Z2891⟩,⟨⟨(R u7 Z1116 7),Z4061,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1874 u5 5),Z2486,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z616,Z3470,Z616,Z616⟩,(R u91 (R Z1371 u75 75) 91),Z2048,Z2712⟩,⟨⟨Z850,Z3707,Z850,Z850⟩,(R Z1533 u96 96),Z2283,Z2813⟩,⟨⟨Z1001,Z3858,Z1001,Z1001⟩,Z1752,(R u43 Z2383 43),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z1153 71),(R (R Z4093 u32 32) u96 96),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1904 u69 69),(R (R Z2562 u52 52) u58 58),Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3256,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1170,(R (R Z4098 u32 32) u96 96),Z1170,Z1170⟩,(R u6 Z1915 6),Z2580⟩,⟨⟨(R Z627 u69 69),Z3495,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u12 Z1389 12),(R Z2060 u72 72),(R Z2726 u61 61)⟩,⟨⟨Z863,Z3715,Z863,Z863⟩,(R u91 Z1571 91),(R Z2302 u61 61),Z2819⟩,⟨⟨Z1019,Z3863,Z1019,Z1019⟩,Z1773,Z2390,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3307,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u57 Z1234 57),Z4116,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1950 70),Z2625⟩,⟨⟨(R u70 Z664 70),Z3550,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1440,(R Z2112 u107 107),Z2759⟩,⟨⟨(R Z896 u66 66),Z3758,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u1 Z1659 1),Z2329,Z2843⟩,⟨⟨(R Z1054 u69 69),Z3885,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1826,(R Z2433 u107 107),Z3084⟩⟩,⟨⟨⟨Z440,Z3331,Z440,Z440⟩,⟨Z1286,Z4141,Z1286,Z1286⟩,(R u71 Z1991 71),Z2679⟩,⟨⟨(R Z735 u75 75),Z3611,(R Z735 u75 75),(R Z735 u75 75)⟩,Z1471,Z2154,Z2782⟩,⟨⟨(R u91 Z939 91),Z3789,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1705,Z2348,Z2875⟩,⟨⟨(R u70 Z1091 70),Z4049,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1848,Z2471,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u12 Z538 12),Z3385,(R u12 Z538 12),(R u12 Z538 12)⟩,⟨(R Z1319 u122 122),Z4157,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2025,Z2695⟩,⟨⟨(R u1 Z811 1),Z3656,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1512,Z2261,Z2802⟩,⟨⟨Z984,Z3827,Z984,Z984⟩,Z1736,Z2368,Z2900⟩,⟨⟨(R u7 Z1126 7),Z4081,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1881,(R u57 Z2497 57),Z3211⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3260 u125 125),Z141,Z141⟩,⟨(R (R Z1189 u8 8) u32 32),Z4102,(R (R Z1189 u8 8) u32 32),(R (R Z1189 u8 8) u32 32)⟩,(R u6 Z1923 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z633,Z3506,Z633,Z633⟩,(R u91 Z1403 91),Z2064,Z2742⟩,⟨⟨Z873,Z3721,Z873,Z873⟩,Z1576,Z2307,Z2824⟩,⟨⟨Z1031,Z3873,Z1031,Z1031⟩,(R (R Z1794 u67 67) u107 107),(R u43 Z2399 43),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3314 u96 96),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u121 Z1251 121),Z4120,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1962 7),Z2630⟩,⟨⟨(R u70 Z673 70),Z3566,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1452 u61 61),Z2126,Z2764⟩,⟨⟨Z905,Z3762,Z905,Z905⟩,(R u65 Z1675 65),Z2333,Z2847⟩,⟨⟨(R u6 Z1060 6),(R (R Z4035 u32 32) u96 96),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1831,Z2450,Z3088⟩⟩,⟨⟨⟨Z457,Z3339,Z457,Z457⟩,⟨(R Z1294 u58 58),Z4145,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1999 71),Z2683⟩,⟨⟨Z769,Z3629,Z769,Z769⟩,(R Z1479 u125 125),(R Z2164 u122 122),Z2786⟩,⟨⟨Z952,Z3805,Z952,Z952⟩,(R Z1716 u2 2),Z2354,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u70 Z1099 70),Z4054,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1852,Z2478,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3415,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,⟨(R u91 Z1353 91),Z4161,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R Z2035 u8 8),Z2699⟩,⟨⟨(R u65 Z830 65),Z3665,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1517,(R (R Z2272 u76 76) u107 107),Z2806⟩,⟨⟨Z991,Z3833,Z991,Z991⟩,(R Z1744 u66 66),Z2374,Z2906⟩,⟨⟨(R u71 Z1139 71),Z4085,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1889,(R u57 Z2505 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3292,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,⟨Z1202,Z4107,Z1202,Z1202⟩,(R u70 Z1935 70),Z2594⟩,⟨⟨(R u6 Z642 6),Z3512,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1427 u76 76) u96 96),(R u57 (R u43 Z2076 43) 57),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z880,Z3737,Z880,Z880⟩,Z1640,Z2315,Z2834⟩,⟨⟨Z1037,Z3877,Z1037,Z1037⟩,Z1799,Z2412,Z3052⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3318,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4133,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u7 Z1971 7),(R Z2643 u113 113)⟩,⟨⟨(R u70 Z679 70),Z3589,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1456,(R (R Z2141 u44 44) u58 58),Z2768⟩,⟨⟨Z925,Z3775,Z925,Z925⟩,(R Z1687 u113 113),Z2337,Z2854⟩,⟨⟨(R u6 Z1069 6),Z4040,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1836,(R (R Z2461 u44 44) u64 64),Z3098⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),Z3372,(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,⟨Z1301,Z4149,Z1301,Z1301⟩,(R u71 Z2004 71),Z2687⟩,⟨⟨Z792,Z3639,Z792,Z792⟩,Z1487,(R Z2168 u122 122),Z2791⟩,⟨⟨Z972,Z3813,Z972,Z972⟩,Z1721,Z2359,Z2888⟩,⟨⟨Z1105,Z4058,Z1105,Z1105⟩,Z1863,Z2483,Z3200⟩⟩,⟨⟨⟨Z610,Z3443,Z610,Z610⟩,⟨(R u91 Z1366 91),Z4165,(R u91 Z1366 91),(R u91 Z1366 91)⟩,Z2042,Z2706⟩,⟨⟨Z845,Z3689,Z845,Z845⟩,(R Z1529 u96 96),Z2278,Z2810⟩,⟨⟨Z998,Z3840,Z998,Z998⟩,(R u43 Z1748 43),Z2379,Z2910⟩,⟨⟨(R u71 Z1148 71),Z4089,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1900 u69 69),Z2547,Z3242⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3298,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z1215 u72 72) u96 96),Z4111,(R (R Z1215 u72 72) u96 96),(R (R Z1215 u72 72) u96 96)⟩,(R u70 Z1944 70),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3524,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1431,(R u121 Z2098 121),Z2755⟩,⟨⟨Z889,Z3746,Z889,Z889⟩,(R u1 Z1650 1),(R Z2325 u125 125),Z2838⟩,⟨⟨Z1045,Z3881,Z1045,Z1045⟩,(R Z1821 u44 44),Z2424,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨Z421,Z3323,Z421,Z421⟩,⟨Z1271,Z4137,Z1271,Z1271⟩,(R u7 Z1977 7),Z2675⟩,⟨⟨(R u71 Z721 71),Z3602,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1462,Z2147,Z2776⟩,⟨⟨Z931,Z3782,Z931,Z931⟩,Z1696,Z2342,Z2858⟩,⟨⟨(R u6 Z1076 6),Z4044,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1841,Z2466,(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u12 (R u11 Z530 11) 12),Z3378,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,⟨Z1309,Z4153,Z1309,Z1309⟩,Z2017,Z2691⟩,⟨⟨(R u1 Z804 1),Z3651,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1499,(R u43 (R u11 Z2185 11) 43),Z2796⟩,⟨⟨(R Z977 u52 52),Z3823,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1727,Z2363,Z2892⟩,⟨⟨(R u7 Z1118 7),Z4062,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1875 u5 5),Z2487,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z618,Z3472,Z618,Z618⟩,(R u91 (R Z1372 u75 75) 91),Z2049,(R Z2721 u61 61)⟩,⟨⟨Z854,Z3708,Z854,Z854⟩,Z1534,(R Z2297 u61 61),Z2814⟩,⟨⟨Z1002,Z3859,Z1002,Z1002⟩,(R u43 Z1754 43),Z2384,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z1155 71),(R (R Z4094 u32 32) u96 96),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1905,(R (R Z2563 u52 52) u58 58),Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3257,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1176,(R (R Z4099 u32 32) u96 96),Z1176,Z1176⟩,(R u6 Z1918 6),Z2583⟩,⟨⟨(R Z628 u69 69),Z3500,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1390,(R Z2061 u72 72),Z2729⟩,⟨⟨(R Z866 u2 2),Z3716,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u91 Z1572 91),Z2303,Z2820⟩,⟨⟨Z1022,Z3864,Z1022,Z1022⟩,Z1775,(R u43 Z2393 43),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),Z3311,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15)⟩,⟨(R (R Z1237 u9 9) u27 27),Z4117,(R (R Z1237 u9 9) u27 27),(R (R Z1237 u9 9) u27 27)⟩,(R u70 Z1951 70),Z2626⟩,⟨⟨(R u70 Z667 70),Z3559,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1445,Z2117,Z2760⟩,⟨⟨(R Z897 u66 66),Z3759,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1661,Z2330,Z2844⟩,⟨⟨(R Z1055 u69 69),Z3886,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1827,(R Z2434 u107 107),Z3085⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u9 9),Z3333,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,⟨(R Z1291 u58 58),Z4142,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1993 71),Z2680⟩,⟨⟨Z739,Z3613,Z739,Z739⟩,(R Z1476 u125 125),Z2156,Z2783⟩,⟨⟨(R u91 Z942 91),Z3791,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1707,Z2351,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u70 Z1093 70),(R (R Z4050 u32 32) u96 96),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1849,Z2472,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u12 Z553 12) u44 44),Z3386,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,⟨(R Z1320 u122 122),Z4158,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2028,Z2696⟩,⟨⟨(R u65 Z821 65),Z3658,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,Z2263,Z2803⟩,⟨⟨Z986,Z3828,Z986,Z986⟩,(R Z1741 u66 66),Z2369,Z2902⟩,⟨⟨(R u7 Z1127 7),Z4082,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1883,(R u57 Z2499 57),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),(R Z3261 u125 125),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1190,Z4104,Z1190,Z1190⟩,(R u6 Z1924 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3508,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1405 91),(R u57 (R u43 Z2067 43) 57),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z875,Z3722,Z875,Z875⟩,(R u91 Z1578 91),Z2309,Z2829⟩,⟨⟨Z1032,Z3874,Z1032,Z1032⟩,(R (R Z1796 u67 67) u107 107),(R Z2406 u15 15),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z3315 u96 96),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u121 Z1252 121),Z4121,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1965 7),Z2639⟩,⟨⟨(R u70 Z674 70),Z3568,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1453 u61 61),Z2135,Z2765⟩,⟨⟨Z911,Z3763,Z911,Z911⟩,(R u65 Z1679 65),Z2334,Z2849⟩,⟨⟨(R u6 Z1063 6),Z4036,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1832,(R (R Z2456 u44 44) u64 64),Z3095⟩⟩,⟨⟨⟨Z466,Z3341,Z466,Z466⟩,⟨(R Z1295 u58 58),Z4146,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z2000 71),Z2684⟩,⟨⟨(R (R (R Z786 u72 72) u76 76) u96 96),Z3632,(R (R (R Z786 u72 72) u76 76) u96 96),(R (R (R Z786 u72 72) u76 76) u96 96)⟩,(R Z1480 u125 125),Z2165,Z2787⟩,⟨⟨Z953,Z3806,Z953,Z953⟩,(R Z1717 u2 2),Z2356,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u70 Z1100 70),Z4055,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1857,Z2480,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3433,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,⟨(R u91 Z1355 91),Z4162,(R u91 Z1355 91),(R u91 Z1355 91)⟩,Z2038,Z2700⟩,⟨⟨(R u65 Z832 65),Z3670,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1525,(R (R Z2273 u76 76) u107 107),Z2807⟩,⟨⟨Z992,Z3835,Z992,Z992⟩,(R Z1745 u66 66),Z2376,Z2907⟩,⟨⟨(R u71 Z1142 71),Z4086,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1890,(R u57 Z2506 57),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3293,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z1210 u72 72) u96 96),Z4108,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,(R u70 Z1938 70),Z2606⟩,⟨⟨(R u6 Z644 6),Z3517,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1428,(R u57 (R u43 Z2078 43) 57),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z882,Z3739,Z882,Z882⟩,(R u1 Z1644 1),Z2317,Z2835⟩,⟨⟨Z1039,Z3878,Z1039,Z1039⟩,Z1800,Z2416,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3319,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u121 Z1260 121),Z4134,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1973 7),(R Z2644 u113 113)⟩,⟨⟨Z682,Z3591,Z682,Z682⟩,Z1457,(R Z2142 u58 58),Z2770⟩,⟨⟨(R u91 Z926 91),Z3776,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1693,Z2339,Z2855⟩,⟨⟨(R u6 Z1071 6),Z4041,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1837,Z2462,(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z3373,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,⟨Z1303,Z4150,Z1303,Z1303⟩,Z2005,Z2688⟩,⟨⟨(R u1 Z795 1),Z3641,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,(R Z2169 u122 122),Z2792⟩,⟨⟨(R Z973 u52 52),Z3816,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1722,Z2360,Z2889⟩,⟨⟨Z1110,Z4059,Z1110,Z1110⟩,Z1866,Z2484,Z3204⟩⟩,⟨⟨⟨Z612,Z3445,Z612,Z612⟩,⟨(R u91 (R Z1369 u75 75) 91),Z4166,(R u91 (R Z1369 u75 75) 91),(R u91 (R Z1369 u75 75) 91)⟩,Z2043,Z2707⟩,⟨⟨Z847,Z3690,Z847,Z847⟩,(R Z1530 u96 96),Z2280,Z2811⟩,⟨⟨Z999,Z3841,Z999,Z999⟩,Z1749,Z2381,Z2911⟩,⟨⟨(R u71 Z1150 71),(R (R Z4090 u32 32) u96 96),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1901 u69 69),Z2548,Z3243⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3301,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1216,Z4112,Z1216,Z1216⟩,(R u70 Z1946 70),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u6 Z651 6),Z3525,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1433,(R u121 Z2100 121),Z2756⟩,⟨⟨(R Z892 u66 66),Z3749,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u1 Z1653 1),(R Z2326 u125 125),Z2839⟩,⟨⟨Z1048,Z3882,Z1048,Z1048⟩,(R (R Z1823 u44 44) u52 52),(R Z2429 u107 107),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u12 Z433 12),Z3325,(R u12 Z433 12),(R u12 Z433 12)⟩,⟨Z1274,Z4138,Z1274,Z1274⟩,(R u7 Z1978 7),Z2676⟩,⟨⟨(R u71 Z726 71),Z3606,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1465,Z2148,Z2777⟩,⟨⟨(R u91 Z933 91),Z3784,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1698,Z2343,Z2859⟩,⟨⟨(R u6 Z1077 6),Z4045,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1842,Z2467,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u12 (R u11 Z532 11) 12),Z3380,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,⟨Z1312,Z4154,Z1312,Z1312⟩,Z2019,Z2692⟩,⟨⟨(R u1 Z806 1),Z3652,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1500,(R u43 (R u11 Z2188 11) 43),Z2797⟩,⟨⟨Z979,Z3824,Z979,Z979⟩,Z1730,Z2365,Z2896⟩,⟨⟨(R u7 Z1120 7),(R (R Z4077 u32 32) u96 96),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1876 u5 5),(R u57 Z2490 57),(R Z3208 u125 125)⟩⟩,⟨⟨⟨Z619,Z3488,Z619,Z619⟩,(R u91 (R Z1373 u75 75) 91),Z2051,(R Z2722 u61 61)⟩,⟨⟨Z856,Z3710,Z856,Z856⟩,Z1549,(R Z2299 u61 61),Z2815⟩,⟨⟨Z1003,Z3860,Z1003,Z1003⟩,(R u43 Z1760 43),Z2385,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z1156 71),(R (R Z4095 u32 32) u96 96),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1909 6),(R (R Z2565 u52 52) u58 58),Z3247⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474338 ok2474338)
