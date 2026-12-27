import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2284685 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 62129722712109) (lf 155653) (lf 155653)) (node (lf 6644129827) (lf 14630469637) (lf 6644129827) (lf 6644129827)) (lf 12685107373) (lf 414379549934632980)) (node (node (lf 385055) (lf 1153054011597586608) (lf 385055) (lf 385055)) (node (lf 101716705222823) (lf 15302008932) (lf 101716705222823) (lf 101716705222823)) (lf 5033730115) (lf 423388398255423514)) (node (node (lf 30238247673875) (lf 140204243140798) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228243499) (lf 138551887888456) (lf 4228243499) (lf 4228243499)) (lf 44535120453641) (lf 140202699612367)) (node (node (lf 981886983818403986) (lf 3309873) (lf 981886983818403986) (lf 981886983818403986)) (lf 252231819058266134) (lf 14832738501) (lf 128108608643271))) (node (node (node (lf 1597603) (lf 139104396091627) (lf 1597603) (lf 1597603)) (node (lf 3020234789) (lf 139271) (lf 3020234789) (lf 3020234789)) (lf 11732412989545260630046) (lf 8117540287063797563540)) (node (node (lf 270353) (lf 1859795) (lf 270353) (lf 270353)) (node (lf 8560118009301034107016) (lf 119856968712216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15235375299) (lf 53332555817045)) (node (node (lf 819738705199775878) (lf 3211529) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11215841098488869093392) (lf 139652607492186) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 119311039013061) (lf 1859683)) (node (node (lf 14832345243) (lf 3211591) (lf 14832345243) (lf 14832345243)) (lf 3825655849) (lf 14027448519) (lf 7047258185))) (node (node (node (lf 1122439) (lf 9298240007368016167084) (lf 1122439) (lf 1122439)) (node (lf 30239724216359) (lf 14630469639) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866543) (lf 729173)) (node (node (lf 5570256915) (lf 8389361724) (lf 5570256915) (lf 5570256915)) (node (lf 129205167055019) (lf 128654135607336) (lf 129205167055019) (lf 129205167055019)) (lf 117111478853827) (lf 105181121531399715726983244)) (node (node (lf 119307817394327) (lf 3195157) (lf 119307817394327) (lf 119307817394327)) (node (lf 483379) (lf 131957099724906) (lf 483379) (lf 483379)) (lf 12175328513094859710530) (lf 8634112179769926238370)) (node (node (lf 4228112407) (lf 3195235) (lf 4228112407) (lf 4228112407)) (lf 34638710399003) (lf 101553901283135817486237712) (lf 128108474212521))) (node (node (node (lf 630829) (lf 62129856946257) (lf 630829) (lf 630829)) (node (lf 8486322024707362447494) (lf 10200743953) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12685090977) (lf 5973286937)) (node (node (lf 46731190509587) (lf 1153060608667254972) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315365933) (lf 116560715481146) (lf 7315365933) (lf 7315365933)) (lf 5302198343) (lf 6510338139)) (node (node (lf 50031738740763) (lf 3326241) (lf 50031738740763) (lf 50031738740763)) (lf 4094058533) (lf 5167996997) (lf 130307497681061)) (node (node (lf 53328528793625) (lf 1106053) (lf 53328528793625) (lf 53328528793625)) (lf 105015911211163) (lf 679955) (lf 495455339820105770)))) (node (node (node (node (lf 286739) (lf 68726792478797) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 15301640197) (lf 12013838499) (lf 12013838499)) (lf 139100906021021) (lf 119311307530389)) (node (node (lf 1302673) (lf 9445818463007429755056) (lf 1302673) (lf 1302673)) (node (lf 128104447402121) (lf 15704662122) (lf 128104447402121) (lf 128104447402121)) (lf 5570617411) (lf 121510733439179)) (node (node (lf 3691192343) (lf 17249050865) (lf 3691192343) (lf 3691192343)) (node (lf 7449600047) (lf 125358553464916) (lf 7449600047) (lf 7449600047)) (lf 3837319128084159971336) (lf 139652943790238)) (node (node (lf 4093878299) (lf 3309885) (lf 4093878299) (lf 4093878299)) (lf 135802102669479) (lf 1695823) (lf 128108608413863))) (node (node (node (lf 172037) (lf 130307900350669) (lf 172037) (lf 172037)) (node (lf 88255274378863047984037892) (lf 10200743943) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819325111) (lf 9003002018649834291348)) (node (node (lf 1319057) (lf 16980549861) (lf 1319057) (lf 1319057)) (node (lf 58827831861283) (lf 128653061865496) (lf 58827831861283) (lf 58827831861283)) (lf 55530236715075) (lf 51133398294605)) (node (node (lf 18143619768341) (lf 3195149) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879702701) (lf 16107044960) (lf 11879702701) (lf 11879702701)) (lf 128107668971721) (lf 7181459523)) (node (node (lf 12684861589) (lf 3195211) (lf 12684861589) (lf 12684861589)) (lf 3825655833) (lf 14966972615) (lf 7584161833))) (node (node (node (lf 1122313) (lf 9298240007367613317292) (lf 1122313) (lf 1122313)) (node (lf 100616656707747) (lf 15301640199) (lf 100616656707747) (lf 100616656707747)) (lf 9371806279240076607646) (lf 6510288921)) (node (node (lf 12013707411) (lf 141304224719069) (lf 12013707411) (lf 12013707411)) (node (lf 1053944579064430763) (lf 102266795671606) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125908377182403) (lf 105181121531399715324264476)) (node (node (lf 119307817394325) (lf 3211543) (lf 119307817394325) (lf 119307817394325)) (node (lf 3691405347) (lf 139654083887216) (lf 3691405347) (lf 3691405347)) (lf 120410282221763) (lf 59930162520133)) (node (node (lf 10805829787) (lf 3309933) (lf 10805829787) (lf 10805829787)) (lf 279256166205636650) (lf 132505178579145) (lf 1049465172316979368))) (node (node (node (lf 1679505) (lf 508967238281003056) (lf 1679505) (lf 1679505)) (node (lf 22542605918217) (lf 12215001142) (lf 22542605918217) (lf 22542605918217)) (lf 17248526497) (lf 14564262040)) (node (node (lf 5704458261) (lf 8523726942) (lf 5704458261) (lf 5704458261)) (node (lf 15906218155) (lf 15436562490) (lf 15906218155) (lf 15906218155)) (lf 127007083520195) (lf 6510338127)) (node (node (lf 87421711769747) (lf 3309861) (lf 87421711769747) (lf 87421711769747)) (lf 3825508373) (lf 6241787981) (lf 130307766132901)) (node (node (lf 10625756950164884619280) (lf 10200743941) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 855787295844155546) (lf 14295916739) (lf 130307900334251)))) (node (node (node (node (lf 1204357) (lf 62129722662957) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 15704342533) (lf 15235080355) (lf 15235080355)) (lf 1564735) (lf 121510599237781)) (node (node (lf 1433735) (lf 6577340466) (lf 1433735) (lf 1433735)) (node (lf 128104447385737) (lf 16912621692) (lf 128104447385737) (lf 128104447385737)) (lf 3615931174303144902723) (lf 122610245066907)) (node (node (lf 3691241495) (lf 3195139) (lf 3691241495) (lf 3691241495)) (node (lf 12819243183) (lf 138552693194836) (lf 12819243183) (lf 12819243183)) (lf 128106595147973) (lf 53332690051105)) (node (node (lf 6241394717) (lf 3309887) (lf 6241394717) (lf 6241394717)) (lf 135801968320663) (lf 7449747535) (lf 1044962122311188646))) (node (node (node (lf 1220741) (lf 139104396091621) (lf 1220741) (lf 1220741)) (node (lf 125905692598437) (lf 12214255623) (lf 125905692598437) (lf 125905692598437)) (lf 12819292335) (lf 51682952757318)) (node (node (lf 1543675923) (lf 17114783975) (lf 1543675923) (lf 1543675923)) (node (lf 96218878664867) (lf 100066832859176) (lf 96218878664867) (lf 96218878664867)) (lf 46734412161093) (lf 68725718605853)) (node (node (lf 3246879176145877778452) (lf 3326221) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 16174686383) (lf 128658162139236) (lf 16174686383) (lf 16174686383)) (lf 8560262138234951729288) (lf 15772459235)) (node (node (lf 1302559) (lf 3178833) (lf 1302559) (lf 1302559)) (lf 3825541145) (lf 53331750412361) (lf 132506789404901))) (node (node (node (lf 79791760605864921497911300) (lf 69826572574799) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875314855) (lf 15704342535) (lf 127005875314855) (lf 127005875314855)) (lf 17248542909) (lf 6510288981)) (node (node (lf 14161207443) (lf 141304224522429) (lf 14161207443) (lf 14161207443)) (node (lf 3288703019) (lf 12214599734) (lf 3288703019) (lf 3288703019)) (lf 125908377247941) (lf 139103053766861)) (node (node (lf 6789122479188201341064) (lf 3195163) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550856883) (lf 129206509461699) (lf 486445941139456068)) (node (node (lf 10671579287) (lf 3285391) (lf 10671579287) (lf 10671579287)) (lf 105016045559987) (lf 1080978823225868432) (lf 61030211084363))) (node (node (node (lf 1417373) (lf 141303419347177) (lf 1417373) (lf 1417373)) (node (lf 3837174995301750325284) (lf 13422960712) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 855787295642878112) (lf 52233044189211)) (node (node (lf 117108257235091) (lf 141304358953183) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992677) (lf 139650460008506) (lf 12684992677) (lf 12684992677)) (lf 1035937878814244998) (lf 69825498701855)) (node (node (lf 120407060603027) (lf 3309863) (lf 120407060603027) (lf 120407060603027)) (lf 30789681315860) (lf 7315628109) (lf 134706081079493)) (node (node (lf 10805813401) (lf 12214255621) (lf 10805813401) (lf 10805813401)) (lf 4094124077) (lf 981901281160872082) (lf 129758144512170)))) (node (node (node (node (lf 1335431) (lf 68726792429613) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 16912449541) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 134705007206597)) (node (node (lf 1695919) (lf 2007219) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123428) (lf 100065759117336) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15235326147) (lf 999920078253801626)) (node (node (lf 100615985504407) (lf 3293443) (lf 100615985504407) (lf 100615985504407)) (node (lf 855780697969082534) (lf 15436824666) (lf 855780697969082534) (lf 855780697969082534)) (lf 114912455614601) (lf 436900847076180000)) (node (node (lf 3394471143134332141588) (lf 3227973) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 9076626847213796245654) (lf 6375989319) (lf 1908841))) (node (node (node (lf 73735) (lf 139104396091565) (lf 73735) (lf 73735)) (node (lf 1026915284316102788) (lf 13422362631) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 17114325151) (lf 51682550005782)) (node (node (lf 1812127763) (lf 2072701) (lf 1812127763) (lf 1812127763)) (node (lf 129204227498147) (lf 119858042454056) (lf 129204227498147) (lf 129204227498147)) (lf 97926090784102505085681668) (lf 68725987057741)) (node (node (lf 101715094462613) (lf 3260687) (lf 101715094462613) (lf 101715094462613)) (node (lf 16174686377) (lf 15705358442) (lf 16174686377) (lf 16174686377)) (lf 58829979623499) (lf 15504007363)) (node (node (lf 6375612447) (lf 3195229) (lf 6375612447) (lf 6375612447)) (lf 12416524441) (lf 62127843418185) (lf 132506789404841))) (node (node (node (lf 7379454313395251101828) (lf 13503521126143666798638) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875364007) (lf 16912449543) (lf 127005875364007) (lf 127005875364007)) (lf 12819243169) (lf 5973385241)) (node (node (lf 1220629) (lf 139104127525053) (lf 1220629) (lf 1220629)) (node (lf 4094042157) (lf 131953610063926) (lf 4094042157) (lf 4094042157)) (lf 8412670172895966150788) (lf 995415378645057692)) (node (node (lf 7969822190145161576584) (lf 3211553) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12550824083) (lf 1053955576194228418) (lf 486445941139210276)) (node (node (lf 14966579351) (lf 3187075) (lf 14966579351) (lf 14966579351)) (lf 103916399648923) (lf 5704933443) (lf 59930564976683))) (node (node (node (lf 647185) (lf 141303419314385) (lf 647185) (lf 647185)) (node (lf 97318121824421) (lf 14630920282) (lf 97318121824421) (lf 97318121824421)) (lf 1153025970560958624) (lf 423388948615282762)) (node (node (lf 954846693886673028) (lf 140754603131102) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1433647) (lf 125357748158536) (lf 1433647) (lf 1433647)) (lf 44535120453701) (lf 69825364451407)) (node (node (lf 120409073901723) (lf 3309867) (lf 120409073901723) (lf 120409073901723)) (lf 34638441930775) (lf 15906480331) (lf 8707908163813707907236)) (node (node (lf 2885984291) (lf 13422362629) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 46734814781461) (lf 1941613))))) (node (node (node (node (node (lf 286725) (lf 68726792478821) (lf 286725) (lf 286725)) (node (lf 3615787041520735256611) (lf 14630821978) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 12685107357) (lf 396363501956268052)) (node (node (lf 647199) (lf 1085497268139327664) (lf 647199) (lf 647199)) (node (lf 97318121824393) (lf 1884177) (lf 97318121824393) (lf 97318121824393)) (lf 5570601027) (lf 122610379350227)) (node (node (lf 1677910035) (lf 141304359002353) (lf 1677910035) (lf 1677910035)) (node (lf 7449468971) (lf 139651399532616) (lf 7449468971) (lf 7449468971)) (lf 44535120437257) (lf 140202699612319)) (node (node (lf 1286173) (lf 3178813) (lf 1286173) (lf 1286173)) (lf 279253966913847318) (lf 15906480325) (lf 128108608643239))) (node (node (node (lf 873787397950718084) (lf 132507057873101) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357437477) (lf 1187847) (lf 55528357437477) (lf 55528357437477)) (lf 11732696719070832541726) (lf 9003002018649834406036)) (node (node (lf 401425) (lf 1859763) (lf 401425) (lf 401425)) (node (lf 1400875) (lf 10201333784) (lf 1400875) (lf 1400875)) (lf 8338874188302428700867) (lf 53332555817037)) (node (node (lf 819742003801809030) (lf 3227913) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11216124826914795126800) (lf 15301640288) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 128107132035269) (lf 7181475939)) (node (node (lf 10805813397) (lf 3227975) (lf 10805813397) (lf 10805813397)) (lf 3825655833) (lf 14966989007) (lf 7047258153))) (node (node (node (lf 1237127) (lf 8855504637150434525356) (lf 1237127) (lf 1237127)) (node (lf 10846892702916925472774) (lf 14630838362) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 140200551866527) (lf 5973385241)) (node (node (lf 3025491222364862709779) (lf 68726725247036) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 129205167022243) (lf 131952670539816) (lf 129205167022243) (lf 129205167022243)) (lf 125907571876035) (lf 105180088500219139439820828)) (node (node (lf 119307280507017) (lf 3227925) (lf 119307280507017) (lf 119307280507017)) (node (lf 417827) (lf 138554169589866) (lf 417827) (lf 417827)) (lf 113813212455107) (lf 1876069)) (node (node (lf 6375596055) (lf 3228003) (lf 6375596055) (lf 6375596055)) (lf 33539064487963) (lf 114912858317001) (lf 132506789159081))) (node (node (node (lf 9887797121271134814212) (lf 62129856913489) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322024707295297670) (lf 10201735192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 17248526521) (lf 119311307448473)) (node (node (lf 5704425491) (lf 1139544861982818492) (lf 5704425491) (lf 5704425491)) (node (lf 11879686315) (lf 119859250413626) (lf 11879686315) (lf 11879686315)) (lf 5302181955) (lf 53332690034767)) (node (node (lf 50031738707987) (lf 3178789) (lf 50031738707987) (lf 50031738707987)) (lf 4094058517) (lf 6241755211) (lf 125909316706469)) (node (node (lf 53328528777241) (lf 1187845) (lf 53328528777241) (lf 53328528777241)) (lf 102816351084699) (lf 6107586627) (lf 495455339819909162)))) (node (node (node (node (lf 548883) (lf 68726792478765) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 15301910628) (lf 15235063971) (lf 15235063971)) (lf 16980091053) (lf 121510330785941)) (node (node (lf 1433745) (lf 811091) (lf 1433745) (lf 1433745)) (node (lf 101716705222821) (lf 16107044881) (lf 101716705222821) (lf 101716705222821)) (lf 6644359235) (lf 121510733439131)) (node (node (lf 30238650327059) (lf 141304291885296) (lf 30238650327059) (lf 30238650327059)) (node (lf 4058562945784431853606) (lf 15436775508) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 3837319128084159954952) (lf 139652943691934)) (node (node (lf 6241361947) (lf 3162431) (lf 6241361947) (lf 6241361947)) (lf 105015642841255) (lf 5436465227) (lf 135805189808295))) (node (node (node (lf 303109) (lf 130307900350637) (lf 303109) (lf 303109)) (node (lf 95119098552483) (lf 10201653272) (lf 95119098552483) (lf 95119098552483)) (lf 12819325103) (lf 6376022039)) (node (node (lf 1450129) (lf 16980549845) (lf 1450129) (lf 1450129)) (node (lf 10994520702001000833058) (lf 131951596797976) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734412128323) (lf 68725718605909)) (node (node (lf 13745439023113) (lf 3244301) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030849709) (lf 16912449632) (lf 132503030849709) (lf 132503030849709)) (lf 8560262142083443769540) (lf 7181459491)) (node (node (lf 14832345237) (lf 3244363) (lf 14832345237) (lf 14832345237)) (lf 3825541145) (lf 999913480378728646) (lf 62129453998121))) (node (node (node (lf 40134926082057) (lf 69826572574827) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774371) (lf 15301927012) (lf 127004935774371) (lf 127004935774371)) (lf 12819341497) (lf 729161)) (node (node (lf 14161191059) (lf 141304224719037) (lf 14161191059) (lf 14161191059)) (node (lf 1053944578930204834) (lf 109963377180726) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 117111747322053) (lf 121510733455565)) (node (node (lf 119307280490633) (lf 3227927) (lf 119307280490633) (lf 119307280490633)) (node (lf 3691405331) (lf 139654889193596) (lf 3691405331) (lf 3691405331)) (lf 129206375243971) (lf 59930162520101)) (node (node (lf 10805829783) (lf 3342701) (lf 10805829783) (lf 10805829783)) (lf 279256166205636634) (lf 941365585509941392) (lf 1080992019110232232))) (node (node (node (lf 1286277) (lf 508967238280806448) (lf 1286277) (lf 1286277)) (node (lf 26940786663433) (lf 12482723857) (lf 26940786663433) (lf 26940786663433)) (lf 17248493745) (lf 1794139)) (node (node (lf 5704491029) (lf 8523726910) (lf 5704491029) (lf 5704491029)) (node (lf 11879686309) (lf 128655343566906) (lf 11879686309) (lf 11879686309)) (lf 127007486189767) (lf 8523620447)) (node (node (lf 102815008792731) (lf 3162407) (lf 102815008792731) (lf 102815008792731)) (lf 4093943829) (lf 7315529805) (lf 134705812644037)) (node (node (lf 88521357631641) (lf 10201636888) (lf 88521357631641) (lf 88521357631641)) (lf 846779546229620890) (lf 14295916691) (lf 130307900137643)))) (node (node (node (node (lf 1335429) (lf 68727060930637) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 15704563818) (lf 12013887651) (lf 12013887651)) (lf 34638576148527) (lf 134704738771141)) (node (node (lf 1695879) (lf 2023669) (lf 1695879) (lf 1695879)) (node (lf 128105521225897) (lf 17046683665) (lf 128105521225897) (lf 128105521225897)) (lf 13356277955) (lf 122610245001371)) (node (node (lf 84022336846697872777953286) (lf 3219847) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11745452199) (lf 139652204838996) (lf 11745452199) (lf 11745452199)) (lf 110514274869385) (lf 53332689952801)) (node (node (lf 4093878293) (lf 3350935) (lf 4093878293) (lf 4093878293)) (lf 7010591510958326464662) (lf 5302214727) (lf 9076843046387410583718))) (node (node (node (lf 1351813) (lf 132507057823949) (lf 1351813) (lf 1351813)) (node (lf 774711505958748292) (lf 12214919222) (lf 774711505958748292) (lf 774711505958748292)) (lf 12819292319) (lf 51682952757270)) (node (node (lf 1812111379) (lf 17114783927) (lf 1812111379) (lf 1812111379)) (node (lf 102816082665643) (lf 102265856147496) (lf 102816082665643) (lf 102816082665643)) (lf 55530505183301) (lf 53332555767885)) (node (node (lf 3246879172297385738248) (lf 3162383) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 11879686313) (lf 131956697071716) (lf 11879686313) (lf 11879686313)) (lf 8560262142083443769480) (lf 15369789635)) (node (node (lf 2214846491) (lf 3211601) (lf 2214846491) (lf 2214846491)) (lf 12416639145) (lf 62127843434569) (lf 128108608659657))) (node (node (node (lf 110512261243017) (lf 69826572574767) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059360931) (lf 15704580202) (lf 100617059360931) (lf 100617059360931)) (lf 12819308721) (lf 53332287332377)) (node (node (lf 12013756563) (lf 139104664527069) (lf 12013756563) (lf 12013756563)) (node (lf 3020251173) (lf 125356540198966) (lf 3020251173) (lf 3020251173)) (lf 7822338331541218279556) (lf 139103053766813)) (node (node (lf 7969714099905612644488) (lf 3244315) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12282388643) (lf 129207314800843) (lf 486445941139456036)) (node (node (lf 12819095707) (lf 3309935) (lf 12819095707) (lf 12819095707)) (lf 105016045559979) (lf 1728595) (lf 61030211084331))) (node (node (node (lf 1679517) (lf 132507057856689) (lf 1679517) (lf 1679517)) (node (lf 3837174991453258285064) (lf 14227767313) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 1153025970829459632) (lf 51133398278219)) (node (node (lf 117108525670547) (lf 141304358953151) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906218149) (lf 116561655005256) (lf 15906218149) (lf 15906218149)) (lf 1035941177416278150) (lf 6376087631)) (node (node (lf 120409073885339) (lf 3162411) (lf 120409073885339) (lf 120409073885339)) (lf 32988704571412) (lf 14027432139) (lf 130307497435301)) (node (node (lf 725166411895472272) (lf 12214902838) (lf 725166411895472272) (lf 725166411895472272)) (lf 4094124061) (lf 1744981) (lf 129758144315562)))) (node (node (node (node (lf 1597575) (lf 110016382146554406048989228) (lf 1597575) (lf 1597575)) (node (lf 2751766563) (lf 16912523388) (lf 2751766563) (lf 2751766563)) (lf 69823216705567) (lf 121510330671253)) (node (node (lf 927837191354318982) (lf 2023651) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560081976655523119240) (lf 102264782405656) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624729795) (lf 990912328639266970)) (node (node (lf 100615985488019) (lf 3326211) (lf 100615985488019) (lf 100615985488019)) (node (lf 1450033) (lf 128657491050586) (lf 1450033) (lf 1450033)) (lf 128107668906183) (lf 436900847076114464)) (node (node (lf 10805813403) (lf 3293509) (lf 10805813403) (lf 10805813403)) (lf 9076653869361651826838) (lf 7449731143) (lf 7584161893))) (node (node (node (lf 188423) (lf 139104127590605) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 13422878792) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 1777753)) (node (node (lf 3422740499) (lf 68726792364093) (lf 3422740499) (lf 3422740499)) (node (lf 129205167038635) (lf 11275075624) (lf 129205167038635) (lf 129205167038635)) (lf 97926681079912863791333380) (lf 68725987057693)) (node (node (lf 119307280507029) (lf 3293455) (lf 119307280507029) (lf 119307280507029)) (node (lf 8855234388183685070992) (lf 16108011632) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 58829979639883) (lf 15504007331)) (node (node (lf 2080595991) (lf 3277149) (lf 2080595991) (lf 2080595991)) (lf 101717040758936) (lf 62128917192781) (lf 128108608430249))) (node (node (node (lf 237585) (lf 13503584176538449985582) (lf 237585) (lf 237585)) (node (lf 6715398561535624495238) (lf 16912539772) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 17248542897) (lf 6510288969)) (node (node (lf 1677893651) (lf 1153060609204256988) (lf 1677893651) (lf 1677893651)) (node (lf 7315267629) (lf 138550679928886) (lf 7315267629) (lf 7315267629)) (lf 8412670172896167501956) (lf 1135028616763637916)) (node (node (lf 7969822190145161560200) (lf 3244321) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 837769598262853778) (lf 1053962173398221003) (lf 130307766132963)) (node (node (lf 14966841503) (lf 3219847) (lf 14966841503) (lf 14966841503)) (lf 103916399583387) (lf 5704933395) (lf 61030076801099))) (node (node (node (lf 253959) (lf 141303419314353) (lf 253959) (lf 253959)) (node (lf 101716168335525) (lf 786449) (lf 101716168335525) (lf 101716168335525)) (lf 1153024871049330848) (lf 423388948615282714)) (node (node (lf 954848892909928580) (lf 140754603131070) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3288719399) (lf 15436677192) (lf 3288719399) (lf 3288719399)) (lf 48933166964805) (lf 69825364451359)) (node (node (lf 120409073868947) (lf 3178801) (lf 120409073868947) (lf 120409073868947)) (lf 34638307680279) (lf 14027432133) (lf 9003056068993060733092)) (node (node (lf 6644080675) (lf 13422862408) (lf 6644080675) (lf 6644080675)) (lf 8389107757) (lf 51133264076821) (lf 62129722712165))))) (node (node (node (node (node (lf 155655) (lf 59930565189709) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 786437) (lf 11208532131) (lf 11208532131)) (lf 16980091067) (lf 414379549934518292)) (node (node (lf 647215) (lf 1153054011597390000) (lf 647215) (lf 647215)) (node (lf 128104984289447) (lf 1884305) (lf 128104984289447) (lf 128104984289447)) (lf 6644342851) (lf 122610379350219)) (node (node (lf 30238650343447) (lf 17249067261) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243495) (lf 119860995244116) (lf 4228243495) (lf 4228243495)) (lf 3837319128084159971396) (lf 139652943790286)) (node (node (lf 2214830107) (lf 3244349) (lf 2214830107) (lf 2214830107)) (lf 279253416822489110) (lf 15906611405) (lf 135805324288199))) (node (node (node (lf 1089541) (lf 132507057873069) (lf 1089541) (lf 1089541)) (node (lf 6778331173) (lf 1105937) (lf 6778331173) (lf 6778331173)) (lf 11732696719070832476190) (lf 9002984002601856041108)) (node (node (lf 663569) (lf 1728691) (lf 663569) (lf 663569)) (node (lf 58827831877675) (lf 125354526933016) (lf 58827831877675) (lf 58827831877675)) (lf 1613893) (lf 68725987057755)) (node (node (lf 819742003734659206) (lf 3260681) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11216124826914660876304) (lf 1884256) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 128107668906181) (lf 6778806339)) (node (node (lf 12684894365) (lf 3342663) (lf 12684894365) (lf 12684894365)) (lf 466999) (lf 13893198023) (lf 57731139051561))) (node (node (node (lf 1368199) (lf 9298240007368015970476) (lf 1368199) (lf 1368199)) (node (lf 10846928735012479320070) (lf 786439) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 140200551833775) (lf 6510288969)) (node (node (lf 10134659219) (lf 68726725247036) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654370) (lf 138549740404776) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111747289283) (lf 105181121531399715726917660)) (node (node (lf 119309428007063) (lf 3277077) (lf 119309428007063) (lf 119309428007063)) (node (lf 417811) (lf 139653681234026) (lf 417811) (lf 417811)) (lf 120410416455883) (lf 59930430972003)) (node (node (lf 6375858207) (lf 3309923) (lf 6375858207) (lf 6375858207)) (lf 34638576115755) (lf 132505178595533) (lf 1080992019110461640))) (node (node (node (lf 1286289) (lf 62129856716849) (lf 1286289) (lf 1286289)) (node (lf 1384489) (lf 11274616849) (lf 1384489) (lf 1384489)) (lf 12685025441) (lf 14564360392)) (node (node (lf 1946361877) (lf 2089087) (lf 1946361877) (lf 1946361877)) (node (lf 11611234469) (lf 12483035194) (lf 11611234469) (lf 11611234469)) (lf 12027628456416746422278) (lf 69825498701915)) (node (node (lf 10404224882845128286226) (lf 3195173) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3422855189) (lf 7315497035) (lf 134706081112293)) (node (node (lf 10625473221738958618640) (lf 1089553) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 855787295844221098) (lf 6107586579) (lf 486447590205374506)))) (node (node (node (node (lf 548899) (lf 68727060930661) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 1884165) (lf 11476983971) (lf 11476983971)) (lf 16980091037) (lf 121510599237829)) (node (node (lf 1695889) (lf 811059) (lf 1695889) (lf 1695889)) (node (lf 128104984289445) (lf 16107315312) (lf 128104984289445) (lf 128104984289445)) (lf 5570650179) (lf 121510733373595)) (node (node (lf 2080563219) (lf 3162371) (lf 2080563219) (lf 2080563219)) (node (lf 11879702699) (lf 128657088397396) (lf 11879702699) (lf 11879702699)) (lf 114912455614661) (lf 53332690051161)) (node (node (lf 2214830101) (lf 3211583) (lf 2214830101) (lf 2214830101)) (lf 105015642742935) (lf 5436465223) (lf 1108013067185963206))) (node (node (node (lf 565253) (lf 139104127639757) (lf 565253) (lf 565253)) (node (lf 125905424130211) (lf 11274616839) (lf 125905424130211) (lf 125905424130211)) (lf 12819325087) (lf 5570617367)) (node (node (lf 1712273) (lf 16443547861) (lf 1712273) (lf 1712273)) (node (lf 10994736874783114616866) (lf 138548666662936) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55530505150531) (lf 51133398294557)) (node (node (lf 18143619768329) (lf 3260685) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879702697) (lf 17046683744) (lf 11879702697) (lf 11879702697)) (lf 7969930299079227113608) (lf 13060772240729089523746)) (node (node (lf 14832607389) (lf 3293515) (lf 14832607389) (lf 14832607389)) (lf 466985) (lf 1712209) (lf 7047028777))) (node (node (node (lf 79790579942186610048679940) (lf 62129856929871) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059377319) (lf 1884167) (lf 100617059377319) (lf 100617059377319)) (lf 12819341489) (lf 729113)) (node (node (lf 10403111059) (lf 141304224653533) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 116560447045686) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125907840344261) (lf 139103053766869)) (node (node (lf 119309428007061) (lf 3277079) (lf 119309428007061) (lf 119309428007061)) (lf 3959840803) (lf 129207314784459) (lf 55531981545509)) (node (node (lf 12819112095) (lf 3162479) (lf 12819112095) (lf 12819112095)) (lf 270248416591036442) (lf 1080978823360118928) (lf 1080992018976014504))) (node (node (node (lf 1417349) (lf 508967238012370992) (lf 1417349) (lf 1417349)) (node (lf 26940786647049) (lf 12483436602) (lf 26940786647049) (lf 26940786647049)) (lf 17248493729) (lf 52233044189267)) (node (node (lf 83418980732527781374738436) (lf 8523595838) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685025453) (lf 131953878499386) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 6510338079)) (node (node (lf 120407194837147) (lf 3211559) (lf 120407194837147) (lf 120407194837147)) (lf 32989107339300) (lf 6241755205) (lf 134705812644005)) (node (node (lf 10805829789) (lf 11274616837) (lf 10805829789) (lf 10805829789)) (lf 855786745484361882) (lf 14698569923) (lf 129207851638955)))) (node (node (node (node (lf 1597573) (lf 68727060930605) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 16107044869) (lf 15235113123) (lf 15235113123)) (lf 34638576148511) (lf 119311307415701)) (node (node (lf 1433759) (lf 2007267) (lf 1433759) (lf 1433759)) (node (lf 128104984289417) (lf 17046839422) (lf 128104984289417) (lf 128104984289417)) (lf 13624713411) (lf 999920078253867210)) (node (node (lf 87421443301523) (lf 3227907) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226795) (lf 14630518874) (lf 12819226795) (lf 12819226795)) (lf 119311039013063) (lf 53332555735073)) (node (node (lf 6241361941) (lf 3178821) (lf 6241361941) (lf 6241361941)) (lf 9076653869361651925158) (lf 6375989323) (lf 1108013067185733798))) (node (node (node (lf 1613957) (lf 132507057823917) (lf 1613957) (lf 1613957)) (node (lf 1026913085091496068) (lf 12482723847) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 17114325175) (lf 48384015122454)) (node (node (lf 3422724115) (lf 16577781943) (lf 3422724115) (lf 3422724115)) (node (lf 129204361732267) (lf 109962437656616) (lf 129204361732267) (lf 129204361732267)) (lf 55531042054213) (lf 68725987057749)) (node (node (lf 3246879176145877778440) (lf 3211535) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 132503030833321) (lf 138553766936676) (lf 132503030833321) (lf 132503030833321)) (lf 8560262142083443753096) (lf 15369789603)) (node (node (lf 2214846487) (lf 3342673) (lf 2214846487) (lf 2214846487)) (lf 12416639129) (lf 62128917192783) (lf 128108608659625))) (node (node (node (lf 6198790635083801870468) (lf 69826438324303) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338427555) (lf 16107044871) (lf 127005338427555) (lf 127005338427555)) (lf 12819308705) (lf 5973385289)) (node (node (lf 14161240211) (lf 139104664527037) (lf 14161240211) (lf 14161240211)) (node (lf 7315234859) (lf 15436529718) (lf 7315234859) (lf 7315234859)) (lf 8412634141899923931268) (lf 139103053717709)) (node (node (lf 7969822190145161576596) (lf 3277083) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12282388627) (lf 129207314768067) (lf 468429893160960036)) (node (node (lf 14966579355) (lf 3342703) (lf 14966579355) (lf 14966579355)) (lf 105016045559963) (lf 696403) (lf 59930565173323))) (node (node (node (lf 1679533) (lf 141303419347153) (lf 1679533) (lf 1679533)) (node (lf 3837174995301750325256) (lf 14228267092) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 1153025970829459616) (lf 51133398278171)) (node (node (lf 117108525703317) (lf 141304358756543) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906349229) (lf 119860189937736) (lf 15906349229) (lf 15906349229)) (lf 1035941177349128326) (lf 8523604059)) (node (node (lf 102815008776339) (lf 3195179) (lf 102815008776339) (lf 102815008776339)) (lf 32989107224596) (lf 13758980293) (lf 9003074085041039229124)) (node (node (lf 1335331) (lf 12482723845) (lf 1335331) (lf 1335331)) (lf 8389107771) (lf 51132995625029) (lf 1062978719843958954)))) (node (node (node (node (lf 1335443) (lf 110016824881924623630434348) (lf 1335443) (lf 1335443)) (node (lf 55528088969251) (lf 17046683653) (lf 55528088969251) (lf 55528088969251)) (lf 69823216672815) (lf 134704470204565)) (node (node (lf 1187857) (lf 2023635) (lf 1187857) (lf 1187857)) (node (lf 8560118005452542083208) (lf 109961363914776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14161600707) (lf 999919527894007962)) (node (node (lf 6715326495144419672198) (lf 3350935) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62125695688745) (lf 131956025983066) (lf 62125695688745) (lf 62125695688745)) (lf 119310502125705) (lf 436900846807679008)) (node (node (lf 10537361557) (lf 3342661) (lf 10537361557) (lf 10537361557)) (lf 9076653868811560468630) (lf 7449862223) (lf 62129454227529))) (node (node (node (lf 319495) (lf 139104127590573) (lf 319495) (lf 319495)) (node (lf 25841275035683) (lf 14227767303) (lf 25841275035683) (lf 25841275035683)) (lf 105015911309471) (lf 6510288981)) (node (node (lf 5570224147) (lf 8389492828) (lf 5570224147) (lf 5570224147)) (node (lf 102816082649251) (lf 125355600674856) (lf 102816082649251) (lf 102816082649251)) (lf 97926681115943859833552900) (lf 68725718556749)) (node (node (lf 88520954929289) (lf 3326223) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466419) (lf 16913318012) (lf 1466419) (lf 1466419)) (lf 58829979607107) (lf 15772442819)) (node (node (lf 4228112411) (lf 3342685) (lf 4228112411) (lf 4228112411)) (lf 1531963) (lf 62128917192777) (lf 132506789388489))) (node (node (node (lf 630789) (lf 1974385) (lf 630789) (lf 630789)) (node (lf 8486285992611741450374) (lf 17046683655) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 17248542881) (lf 53332287234073)) (node (node (lf 46730922074131) (lf 1153060609204256956) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009381) (lf 139650191573046) (lf 4094009381) (lf 4094009381)) (lf 1630279) (lf 1135028616360984732)) (node (node (lf 1269787) (lf 3277089) (lf 1269787) (lf 1269787)) (lf 3825623077) (lf 1679437) (lf 128108474425541)) (node (node (lf 8191210140627843104918) (lf 1105925) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911276715) (lf 745555) (lf 58830516477995))) (node (node (node (lf 385031) (lf 132506789224625) (lf 385031) (lf 385031)) (node (lf 92919941079177) (lf 1187936) (lf 92919941079177) (lf 92919941079177)) (lf 1597507) (lf 423388948615217178)) (node (node (lf 954848893111279748) (lf 1153061708849987774) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 4228259887) (lf 128656283091016) (lf 4228259887) (lf 4228259887)) (lf 40136939708425) (lf 8523604047)) (node (node (lf 837756402579759250) (lf 3211569) (lf 837756402579759250) (lf 837756402579759250)) (lf 279253966913945638) (lf 14832771277) (lf 9003074083391570215076)) (node (node (lf 2886000675) (lf 14227767301) (lf 2886000675) (lf 2886000675)) (lf 8389107741) (lf 51132995510293) (lf 68727060930667))))) (node (node (node (node (node (lf 286727) (lf 59930565189677) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 1089632) (lf 11476967587) (lf 11476967587)) (lf 139100906021037) (lf 121510599237843)) (node (node (lf 9961593105864873607174) (lf 1153054011328954544) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160359) (lf 15704342545) (lf 128105521160359) (lf 128105521160359)) (lf 5033746499) (lf 122610379350171)) (node (node (lf 2080579607) (lf 17249067249) (lf 2080579607) (lf 2080579607)) (node (lf 7449468967) (lf 14227865684) (lf 7449468967) (lf 7449468967)) (lf 3837319124235667931144) (lf 122610177917086)) (node (node (lf 1946378261) (lf 3277117) (lf 1946378261) (lf 1946378261)) (lf 105015777091735) (lf 8707854109071898132676) (lf 135805324288167))) (node (node (node (lf 73733) (lf 139104127639781) (lf 73733) (lf 73733)) (node (lf 6778363941) (lf 1187975) (lf 6778363941) (lf 6778363941)) (lf 11732696719070564040734) (lf 9003002017000365523092)) (node (node (lf 1187977) (lf 1108019663920054450) (lf 1187977) (lf 1187977)) (node (lf 58827831894059) (lf 15436283928) (lf 58827831894059) (lf 58827831894059)) (lf 46734143692867) (lf 53332555816989)) (node (node (lf 1253401) (lf 3178765) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 15704342624) (lf 97318524526761) (lf 97318524526761)) (lf 128106595131529) (lf 6778806307)) (node (node (lf 14832378013) (lf 3162443) (lf 14832378013) (lf 14832378013)) (lf 3825655849) (lf 14966972619) (lf 7584161865))) (node (node (node (lf 1630343) (lf 9298226494919463764140) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 1106016) (lf 96218610196643) (lf 96218610196643)) (lf 140200551833759) (lf 794713)) (node (node (lf 10403094675) (lf 141304224719085) (lf 10403094675) (lf 10403094675)) (node (lf 1053937981860438178) (lf 139649252048936) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907840311491) (lf 105181121517887267174711324)) (node (node (lf 101715631349909) (lf 3162391) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959873587) (lf 138554572243056) (lf 3959873587) (lf 3959873587)) (lf 129206509478091) (lf 57731139264549)) (node (node (lf 3468267126628559306774) (lf 3178857) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 34638576050203) (lf 132505178595529) (lf 1080992019110461608))) (node (node (node (lf 1417361) (lf 508967238281003088) (lf 1417361) (lf 1417361)) (node (lf 26940786663461) (lf 11275477032) (lf 26940786663461) (lf 26940786663461)) (lf 17248526513) (lf 14564360344)) (node (node (lf 46731190542357) (lf 69826438225983) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992683) (lf 125356808634426) (lf 12684992683) (lf 12684992683)) (lf 113812943986883) (lf 53332690034719)) (node (node (lf 10404368998033204142098) (lf 3227941) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4094107685) (lf 5436448837) (lf 130307766132933)) (node (node (lf 10625756950164884652048) (lf 1187973) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 855787295844221082) (lf 14698586323) (lf 495454789460115498)))) (node (node (node (node (lf 9518817198302440767492) (lf 62129722662989) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013854883) (lf 1884293) (lf 12013854883) (lf 12013854883)) (lf 1135011022429847708) (lf 134705007239381)) (node (node (lf 1302663) (lf 679987) (lf 1302663) (lf 1302663)) (node (lf 128105521160357) (lf 16912449553) (lf 128105521160357) (lf 128105521160357)) (lf 6644392003) (lf 122610245066955)) (node (node (lf 3691175955) (lf 3187075) (lf 3691175955) (lf 3691175955)) (node (lf 11879702695) (lf 131955623329876) (lf 11879702695) (lf 11879702695)) (lf 119310502125765) (lf 53332690051153)) (node (node (lf 4093911069) (lf 3277119) (lf 4093911069) (lf 4093911069)) (lf 135802505322663) (lf 6376005711) (lf 1108013067185963174))) (node (node (node (lf 1122437) (lf 139104127639725) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 11275395112) (lf 125905692565667) (lf 125905692565667)) (lf 17114325179) (lf 6375923735)) (node (node (lf 1204243) (lf 138554908639444) (lf 1204243) (lf 1204243)) (node (lf 10994736881380318609451) (lf 139648178307096) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55531042021443) (lf 68725718605901)) (node (node (lf 18143619751945) (lf 3293453) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030849705) (lf 15436906596) (lf 132503030849705) (lf 132503030849705)) (lf 8560226109437932765320) (lf 15504023779)) (node (node (lf 8117414157133615939732) (lf 3342667) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 466969) (lf 53331750412365) (lf 13282160193960214593576))) (node (node (node (lf 79791760533807327459983364) (lf 62129856929839) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338443943) (lf 1884295) (lf 127005338443943) (lf 127005338443943)) (lf 12819341473) (lf 53332287332425)) (node (node (lf 12013723795) (lf 141304224653501) (lf 12013723795) (lf 12013723795)) (node (lf 1417261) (lf 119858981978166) (lf 1417261) (lf 1417261)) (lf 125908377215173) (lf 121510733455517)) (node (node (lf 119309428072601) (lf 3162395) (lf 119309428072601) (lf 119309428072601)) (lf 3959840787) (lf 120410416439491) (lf 59930162274341)) (node (node (lf 14966595743) (lf 3211631) (lf 14966595743) (lf 14966595743)) (lf 279255615845777434) (lf 1080978823360086160) (lf 1925227))) (node (node (node (lf 1679493) (lf 508966138500743216) (lf 1679493) (lf 1679493)) (node (lf 2066251531580122365960) (lf 13422362641) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 17248428193) (lf 52233044189259)) (node (node (lf 86321931657363) (lf 69826371108926) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906250925) (lf 138550948364346) (lf 15906250925) (lf 15906250925)) (lf 927851487757353094) (lf 69825498701903)) (node (node (lf 102814874558611) (lf 3227943) (lf 102814874558611) (lf 102814874558611)) (lf 32989107339284) (lf 7315497029) (lf 128108474179749)) (node (node (lf 10805829785) (lf 11275378728) (lf 10805829785) (lf 10805829785)) (lf 1548349) (lf 14698569875) (lf 129758144512202)))) (node (node (node (node (lf 1204359) (lf 68726792429645) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 16107217008) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705591) (lf 134704738771093)) (node (node (lf 1695903) (lf 2007251) (lf 1695903) (lf 1695903)) (node (lf 6789194545579406164104) (lf 92369177608216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14161584323) (lf 999920078253867162)) (node (node (lf 100615582834835) (lf 3260675) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226791) (lf 125358956118106) (lf 12819226791) (lf 12819226791)) (lf 128107132035271) (lf 436900847076180048)) (node (node (lf 6241624093) (lf 3195205) (lf 6241624093) (lf 6241624093)) (lf 9076653869361651925142) (lf 7449731147) (lf 1108012517094375590))) (node (node (node (lf 1105927) (lf 139104396091597) (lf 1105927) (lf 1105927)) (node (lf 1026915284114751620) (lf 12483354682) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 17114325167) (lf 51682952658966)) (node (node (lf 5570207763) (lf 139654554501302) (lf 5570207763) (lf 5570207763)) (node (lf 102815948431523) (lf 116559507521576) (lf 102815948431523) (lf 102815948431523)) (lf 55531042086981) (lf 53332555767837)) (node (node (lf 3246879176145877762056) (lf 3244303) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 16174686381) (lf 139653278580836) (lf 16174686381) (lf 16174686381)) (lf 1663051) (lf 15772475619)) (node (node (lf 4228128799) (lf 3178845) (lf 4228128799) (lf 4228128799)) (lf 101717107875993) (lf 53331750395977) (lf 132506789404873))) (node (node (node (lf 7379382255801213173892) (lf 69826438324271) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875298467) (lf 16107233392) (lf 127005875298467) (lf 127005875298467)) (lf 17248542905) (lf 48933972287513)) (node (node (lf 7748434236364146507923) (lf 139104664395965) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288703013) (lf 128655075131446) (lf 3288703013) (lf 3288703013)) (lf 8412670170696942895236) (lf 139103053717661)) (node (node (lf 7969822186296669536392) (lf 3178785) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550824099) (lf 981897982156300482) (lf 486444291670442020)) (node (node (lf 12819095703) (lf 3252619) (lf 12819095703) (lf 12819095703)) (lf 103916399648939) (lf 6107603027) (lf 59930565173291))) (node (node (node (lf 918828892453732484) (lf 141303419347121) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3837174995301750308872) (lf 14630469649) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 1153025970829394080) (lf 52232909905995)) (node (node (lf 702645114753925252) (lf 140204310257855) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 8707709976289488486564) (lf 13422559304) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1646665) (lf 6376087583)) (node (node (lf 120407194820755) (lf 3244331) (lf 120407194820755) (lf 120407194820755)) (lf 1499191) (lf 14832738507) (lf 9003074085041039229092)) (node (node (lf 2617548835) (lf 12483338298) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 51132995624981) (lf 129207784521898)))) (node (node (node (node (lf 1597587) (lf 132507057873125) (lf 1597587) (lf 1597587)) (node (lf 6778298403) (lf 17046741118) (lf 6778298403) (lf 6778298403)) (lf 69823216672799) (lf 9003002018649834406084)) (node (node (lf 139273) (lf 2023603) (lf 139273) (lf 139273)) (node (lf 8560118009301034123400) (lf 116558433779736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15235342531) (lf 1810525)) (node (node (lf 711652314142883974) (lf 3178761) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 62125695672361) (lf 138553095848026) (lf 62125695672361) (lf 62125695672361)) (lf 128106595147913) (lf 436899747296051232)) (node (node (lf 12684861595) (lf 3162439) (lf 12684861595) (lf 12684861595)) (lf 1515577) (lf 14027448523) (lf 62129454227497))) (node (node (node (lf 581639) (lf 9298240007368016167116) (lf 581639) (lf 581639)) (node (lf 30239321546787) (lf 14228185172) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866551) (lf 5973385289)) (node (node (lf 3422773267) (lf 8389492796) (lf 3422773267) (lf 3422773267)) (node (lf 129204361715875) (lf 15436415016) (lf 129204361715875) (lf 129204361715875)) (lf 112713432342723) (lf 68725718556701)) (node (node (lf 101715631349911) (lf 3178773) (lf 101715631349911) (lf 101715631349911)) (node (lf 450611) (lf 17047535742) (lf 450611) (lf 450611)) (lf 12175256455500821782594) (lf 15772442787)) (node (node (lf 6375596059) (lf 3318163) (lf 6375596059) (lf 6375596059)) (lf 34638710399019) (lf 101553310987325458780586000) (lf 132506789388457))) (node (node (node (lf 630813) (lf 62129856946281) (lf 630813) (lf 630813)) (node (lf 8486322021408760414342) (lf 17046757502) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 12685090993) (lf 6510288921)) (node (node (lf 1946329107) (lf 1153060609204125884) (lf 1946329107) (lf 1946329107)) (node (lf 7315234853) (lf 109963645616186) (lf 7315234853) (lf 7315234853)) (lf 4899528771) (lf 1826911)) (node (node (lf 50031738724379) (lf 3293473) (lf 50031738724379) (lf 50031738724379)) (lf 3825623061) (lf 5436448843) (lf 130307497681093)) (node (node (lf 1318945) (lf 1089543) (lf 1318945) (lf 1318945)) (lf 105015911276699) (lf 680003) (lf 495455339820105802))) (node (node (node (lf 647175) (lf 1153054011597586640) (lf 647175) (lf 647175)) (node (lf 128104447402149) (lf 15301640209) (lf 128104447402149) (lf 128104447402149)) (lf 4765294659) (lf 414381199000682522)) (node (node (lf 1237015) (lf 140754602934462) (lf 1237015) (lf 1237015)) (node (lf 7449485359) (lf 131954818023496) (lf 7449485359) (lf 7449485359)) (lf 57729796874311) (lf 8523603999)) (node (node (lf 981871590655615122) (lf 3260721) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253966913945622) (lf 15906513101) (lf 9003074085041038983332)) (node (node (lf 6644097059) (lf 14228168788) (lf 6644097059) (lf 6644097059)) (lf 11658900734477227884572) (lf 414379549934633028) (lf 62129722712141))))))
set_option maxRecDepth 524288 in
private def p2284685 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x23b442b88550de2021a684c0ab01520e7c1d28471085229a2680ca7d15122a4435a8d091a0134361f788c09a170fd44604d09917a1fe43fe8d051519341e21784769a0b02b40558cdb1105340e14f825114d134065488a891502200c67fca7d19fb1ad445e4cd58f42335267dc7f911052d9e5b3892899f31e6c67bc883151933d634a8a7899e710441f24cf1832e018c493890f043e0d8448688910bc2003a677c4a50a5d2e2e4878b8a99db200c45e4ceb94c633a62ea8ce499cf33745344ce581d21802671c889151933863cd8a8c99bf1fe445e4cdd886a11e266dc7b115093366074836e99af1ff445e4cd5896a1d42669c08710b224ec4df89d299a30a94154867b0cf2057c0b1853d0a722e12667c9d9134d333624a857509b1332e2f38696983322ac4848cc9181a20dc60c4cc99156237c46e86d71899331e067811c998b0ecc661c251053d30362068c0c998315fc2bd8774997f09543c74cbd87660e5265dc58109a532ae2c084d88f3b32ac3ce8ab50f3e2be23cec7ab0f3a2af2655ccab166532d6658883b107a32d265cc72f0ef532de6588839106e32d65cd80771967103446f4cb191b623742058b9a995f0eac656c04b026d32ae57f87a5158532a60e581d708ed2e6e3698b9a994f167c4434ca58b8e221a651c43511f932864508624993f1edc3c74c9b847609ca64cc8a30f2d31060d385851881305e60b89f0992b0ce42394c038e761e3a5fec3a5182d27e64fc8bfd13f20e7c07f89e313ba0e944f88a0d04a20e6c1cc84310866228c601809b09da1e5a5fec3ad13d927e660b89f11932326c4f68c950f321e8c3d68a0d141227e43978bfd193b13ac3c64c9b9932305c4f880ff005600a41b8833d073209445064bfd81fe00ac014837118162ff264ccc1713e230441da89e8992f1fe43ba4c9581fe00ac014802706e209cc19e833f04760e644f84c938f72220a648c23b0f2d323e26e8796991b105c61a4c8b93fa32263208c22990f0bc403b4c858e6e1e325fec33d13ea2ff41cb4c7f83be0562608c3af021231fc6084c83810e1084640c93913a2263a63fc9f1116a2832608c10913e2193407f8c1098fb302c4fa4c11805600a40128c2313fa0dc4605833d13ea309421483b3073a27b411d8c110f321e8c3d68a0d141227e412b88ad0e5e133c3bd877505e608ca63dc8df18f30fbc1ba4c778e62229a63ac94713b2255a621c58f188531ce196847098cb00b40148c6498e31cbc3c7491d810e247449e4c6f87ea0f2a636c5bd0e3931ae2ee86e10cf531a645187f098cf223c3014c658d6a1812631c5bd0a1531862de86df0e39317e0bd83ec98bb101446f4c5b906601da62cc81f1105315e37788ee98ab1df4629c7f9117d31462678774989f20dc4444c4d906e3102612c4291849312e128878e98930d4421f83e6988f0c5c04d4c458dde1c74621c59111d1310641c8076987f132c30f4c3d868e0df24a7c9d9129d30ee36f88ec987323b42ce88ea986f021c0b3893512a3276c4a84c2f86a230ba61ac6eb11d930ce4748309084130c61a888b3072e118c1f34c2f880a0f9a616c41111d930ae318859b11d130a642888e8984f1bd44764c2586a20e5a611c02d005230862ea8602983f154c34e4c1d907a01da60dc6df11d1306636a88da97d700b40148bea982f00ac0148c15867e0dc2609c6e511d93046015802704e5303e2aa869c981b102c03b4c0b86823026015802906e1301e2e98890980b1a944604c0393ba0094600c35506a6008a5ffc9d712dd2ff64f189dd087a10ec04d4bfb920a236a5fcc4cf0a692fde41388dc97eb13743184bf38056009c13b4bf1926e2fbe4eb89a297db1a7c33c4beb8bae180a5f4c34107ea0db25f3c5df11212f9625a875497c7204c40a80629797175c44849638aee2f2a489c1fb126624d4487891312c624441148725001d2f864d389d913292f7e3bd87770b0620d403b4bdd8ef61ddc2c184d297b70b0c3fb4bd98e461fec3f04bd78e46200c3ef4bd58e76008a5e9c17302f605e45e98023056e0af403b854501352f4e0b981790a92153c03b82b301352f462aa82c300452f3e2bc82e900ed2f362bc869a979715e446d4bc9914a0f6434b4bc785660fa25e2c5ff09ba12942514bc38e6a229a5e0c90311f12efe3fd8750977b03a45514bbb84320db25dcc2190ef92ede06c8370976b0f9c0ed8696976705ec34b4bb1974a24025d7c10906fd2eb62c287ee9757224c47c4ba987ce2e9e44f88fa974b1c0c380809a974722c439b88a69743226c3f74b9f81c618025c1c00f044e2e0a5cec5ef0bda008a5cdc6d100ed2e662048b7c972f0d5c1ac8022972b1fc43fb82f50af201da5c9c17316f92e4649a8b8f80c62e364898928971724340074b898e7a15543fa4b8781d62e160078b8380c624344ec892697031e6c3a94b7f923a26d25bec82f105a01da5bdc5530e021a525bcc8ab11c52d66451889f16b12dde20b88ea96eb16a43854b73896a2bda5b8c897112a2dbe2738b6d8a9e128a5b5c3e10d2d2da600780871222276c49a4b6792262d9649a808696c7036406b4b61868e22425afc499092a1fba5aec3b702b12d6e125879296b309443c94b578c8e192c57b4b55965e1e6c59d4b538c8e2c8a5a8c6410c8e2c1a5a7c17d002201da5a6c031018e06740be808900ed) (ReplayFast.packedGroup 6 0x371634f88c09b8713746dfc0ff0c6d36e66df8a66921b1a7c4868a911b722a3404680890e0e1a1445e8daf0ff21ff45408a890e621fba6d5cdab02a5370668684709b7f33145424db99b76241c34f890d1b722a426dec7c314cd230e3fc88c2921b243404680890d9a1c1a6ddc08d01121c2a6dcc0ad015636de45e8db58ff222126d9c0ad014e1e643d18535099e2a026c5c0ad014e1e643d08d8a9b632a046d7c80d117936b62148a6c9b57186c2964cdd815602a44828cdc97b71cfc5ed4da98b7a196c38b4da7867e0db26d2c35107c9368606c8da09b47104447d4da1894a18926cfcd91114d367611287549b3702b40558887119a220a6ccc7f90ea12fc65f880869b2f03a41b84d8f8c9e16f438b4d85985a11da675c65919c9243e39b87ee921b0234044870b00d2019436e890f121a2f164588a84921f022404687070d0a225446a88d30fdd2436044808d0e0e1a1453a8a7d19d636146c78667121e228c31e86df0d3e289c4f3890d14d20d545e28022921b049c451863d0dbe1a7c51389e7178a2e5c4864bc58baa2f14318490d86ee175436f869f0116019c53682c5121a365c3fb8a889b2f1cac5b0490f99d6199c0938a7514fa1b7c34f81f506a62436534863d0baa288c4f1809d0c6618c42ff8d570162044423f80eb001e2434487895703ca1c626c7cd850112023438386870dbe1a7c6c74d95829a051406b4d93867e22426c8c01d003e1d026c7c8a714ea29f431e85d50c66355c07f80d901ae2f565428a2713ce1ce45ea4d7d81b2054c0748a629af705645314ceb94ea19046be869f1af633aa46cc8d908ed35ee32080a9014e35ea6c6c22506e935f607f8a750baa1b7c6be4d8b8a6a29c26c4c6411b0f17543194d7b9af6054a6c2c68300d2019436c4d838e4633ba6c0c64319d135fe06a817e9afb19043194d7b81b2355a6bcc15901fe18ca6bbc1090c6535d605680ab104222126b9c4b50bfd35c62ea85fe9adf212c4744d6d89ba14ba6b3c7230ff61d4a07ec0fd14f933e63d08be481fb2a241c280fd14c6359c33284f7151223541c280fd14c6359c06c8cf9152205343a1863b0156029c03389e71ada1e643d18d5114ce0a7c10282369adb29d42ea87231446278c04e8d570c061d4c69a869f0d6e12bc3fc88070ff6018c54689271aaa243c54a899f0dd623a4318885509c9359e67c8a910e4602b4055866314e21e843a987f90ff62a346b0c909110935761ba8d5387de238a67cc723100633fc53a866314e21e843a940fd870a357407e8cf89a07078438e4cf980d2019c3a1884715121c8c3a980ad01561e6467c46098156029c1cf83a91a0503f66ae838515121c8c30480fd12062e0454640fd824e354c46a806513ce237c30880fc9abf0d1c68746099ac2354c3048d5f1acd35ae12b87969ad3095c3c94d6791aa237a6b2c5d70d4218026afc06900ca357a6b1c69f0c0135866a9874311aa01a403380650c12242442188e31abf184436c46099aba049c1c28a890e4602b4053808d011201a43a987570f321e842528a8514e214bc333870b09d2184430485590d2935766a9812711aa2a243fc88031522238c30886669ab7156434e4d59920623726abc5d50c01355648188da9aa70fbc06c8385075e0dd26a8c0ab014e1e643d182a114cd353e25a8c629a9b16f44334d4b8b7a21ba6a4c0ab014e094414b4d47880a29b21c2c385044a299a6a2c4b30ea1350e2ef8b8a9a831a7c4714d3f894a189a69ec7f916f134ee40188be9a731adc69bc5d90bb62e1269ac723100a12dc3a84d338212298a698c7230ff61e6c3a84385950a086446a80ab014e0e1453482511a5f0ecc14b491193b624421c2ca85043202ac053838504760a6c14b87bb1a5b0ee43344385874a08641c2810914c603fc19f837d077234b25c8cb91010d34b620880ab0152029c695c15101b20dbc693c3ef08e10e1653e863b1a4e18cc36f86eb0dc22a5453c83851a530e7c68f4385916202ac0538a2713ce0a5c150824b0f062e7448088a708220cf41c24d27911e34961d283809a47137431a4d218212347e19f838099cf02ac05483a519cd3476072836e984303a46104d198dd623a2689c0ad0156221a680c0ad0156240c4434cef8ff63352671c7bb0f19269e26e8cef0ea123564d388ab14ea22a45408a891446278c05580a9013a34041f788d7119623542028a6d0682338c6898d19073e11e42088a9506822a244548a810e4622ac53a889707962f2c0ae8a7911da346e36f86969a331c8c448836f06da176c2ec85f901d6087c113800f0ea22434402890f1a2f249c0314d138e46224c68988fa99c702b405587990f36338a68ac3b914cd340654489a71a0222ac53a88a9150202ac0548d151a2e11ec4828909152a212c5464d178e4602b405584571a262a544258a85151a221444387f90f6e33545384d1588221c8c4758a951a2710bc5368d118682343e2ea88909a0322a45408723112e02ac0548477119224144848a7d152a2a343fd884b0fbe23a429b8cf58dbe1b9467a49a791322a244f180ab014e02740458067152229f46808a75115a2a043918803117a22fc35286b90d760fbc1fd83f500c629b4493890f1266269c68783e505460b1c3f287e1041a081c2cb853f09021d443cc87a30536299a687ca23013a10442178a9511d6)) (q (ReplayFast.packedGroup 6 0x11c40e581229d4b39bc51f8ea508ce236409281d11d663ad644f83e69d673a942338a3f1cde236409281d11d423ac65858a3f13fe0f9c4518eaf972e3a9e274878c9d4b3a9451f8e6f1d423abc7538b0e9d5f28fc7378ead10ba242a756c4051d5711c446c81cb02493a967528ea991622c2a753ce6b039611a446c81249d4b2c2475080ff1cde2b344838905161e2c445a8880d1d4a1d4c10c8299054208ec0298a9f0752347a752c88b0c663a8e36f89009d431eec5854e9f824a07441f34e9d9a322c1a74dc31307d93a6611d83809d2f39e4238477f94ea27fc1f78405080610041b68b1100ee086426688bf0ff21de63bc88950efd32060438c8108493a562bc88449d270fbc202840308022c4403b85c9117e1fe44444e919cf60f9a747c2c307c93a361f38e7b08e13a2e06383e69d130fbc5dd4e8789861dd2741c3ef08ce3a0a742c7fd16193a0e1b68219053123661ac88d89d0312943aa4e7f84760a5a73ec6a51b5d39be73788b5161539ee0e4819b03e539e61f788be9cef203445f4e758d4a22f2739c6331ce317745824e6f87660d441ca8251161539b6375863709ba39ac0ef81350e3a01242d685329cd729d44ff847908e224241f7840308022c4445f80770ff217244414e698a8e154403b8023080605bc1f34e67899a1dd2732c3ed07ca067c5ca4e63956e093c5854c5b8ff221ba317c62f0701210641a8c5a907f20fc03a88409b3f03546cf4bd18d2e1a6445285ef17a20fb2730c321010e38bc4bd4e5f93b2267a72ec7530eb21c9425c4e5b84a20e5272cc2570739395e0398071108539562f386cd11be332c1cdc69505ea067c4b1807687270e6c44f8392989722d46254927925a27444ae892713b224cc47688e90612107c0438c450b360794729c1090c6d394635d88c1031e1c62727c41f0dfe23b26b4c73b116a35a26bfc351114e0f941f5843d1afd393627785a11105392e36b86d500ed3926374871d1c8f16343184e4588c611441ca4e438c7a35c2720c43302320e5a5eecbdd1c7f00d43bd4e3d8afe172a71dc22d0eed311e0228c469c73110447d4e37806200d43124e358c9e175c6b94e3386820cfc5644e318e462ce2717c9d9126538a624a85589c2f00c40d48c4c9b9b00c401a8626939b1e145488a810d3e2734546880d1b99383e2178900939b2a144e68a95116224346cdc90711f127364e68a7c99471edc70749cd8f0a2a44540809d13c61a7c32386eb118222f438b87191a3230d40c782e1101a200c40b8c430612018c42c8927134727644e6478595021e143cc879b1b362a323c2c90d0db629f454286cd14ea17545a880ad014e1a7c2ff89a3094a12d4531866714e214b429a84dd0f0a18d431881090dd629a46518a949bff2a5470b8a8c93472a1436d86cd14ea17545a88a7d015a02a4053869f0bfe129425a84af14e2180406c89a30dd62a546ff852d02a6137471449a3824e288c04e86310c661c5c38c858d036a063427289a313ae256c0f24dff8db62434045806713ce289c4588e17151a37cc39b88f9119a23243f786891bfd25360438113127227444a64e2d86820db2715c90519cd38a607f86349c4f10fc1ce4e25867e2eba62cc0ad015631626dac0ad015636d26e4c4111b91388e19f83a506fd37fe45387ef0fe215541098dfe9c43007c0668d5a8fdb1fb41f64e1f90962a1439b8a88823b104453480ab0152105c536840508e2051408e4e1d8112019470dc0d302f9378607486049baf12d42824c0193ce289c6004dab811201941a8835502f9331e20888ea823b0224513811d198e236606683e68db7019403486d91bae29e448680ad0152029c34f86db14fa23645468e1b152a177437086471b5237845388a630c6218cc26e80ff1b55386e32385dd0dca36a4511809d11d2214c428871911da06dc043893713ae268c3188679090e139270ac22506e1236636d8a7d121a2a1470b8a9514f21b8470a87b711b229c270cc087127227444ae81e49c2f240c6f34e159b361b6a709c0ad014e289c04685330a6a130427a4e1186b6229a707c0ad015633ea36dc06500d21b6a706c24b0f1d382e02582729c1310441ca4e07916a1e32702c4dd1c07177437086470c612fe605680a717f138063728da89bff2e5c1624dfd8caa17fa6fdc6e11b5137e637288e89bef007401085f09beb22cc47c4df395121fec1c28df18e461d4a6f7c7b50ee937b649b80869bd71ec43ba4ce7873e339a6f4c72b112137760848d869baf29e4032806914fa1b6436d8dd71bb9379e45888f89baf1b843318a710d3e375c34f85dd0dc22a14484863b015a02ac68987990f622a0438b863109f222143fc8821070a1d626f2c8311ab1378e05680ab0f32221a6eecddd152a298c53e863b121a37862ee86e11aee29a46efc8b31945377634f8ddc91b302b405580a90d3e36a44768a8d0822242446c4ddd94fa298c31d866909ee30d437288e906121774511809d0e321c5c0f08c43010e24d449989db13b226a44d886790c62157c24385c11ade15026edc5dd0c65236646c88849bb3105c4764dd79b522a32304c3b10c12299a6eac7990f4e34045464ca3920a328a6e9c5dd0dc218ca5e2c42f1789372e00f817b1ab52f165e28dca9ba31fe46e7c69f1179373645e8a909b9724344804dc981fe0dfa6e3c80d0ea1) (ReplayFast.packedGroup 6 0xcfc1dc8a9f09ee0994750864d02120e041bf8305133231a4741ce9d162531a653989fd120e24145878b11160e20344348867117e16ec1fe83fb171b0c840318b8d12f9266611d810913322c4c5bfc8e70c6e13745bf499994e627f4483890512022c3c5888b070dbe20346bb888b1331269e63483e4933322fc45e875107fa0fec35c848312df018c25c892b127b275c4cc478b85fa0bec1be477f85820f92141ce6f159a29d44ff82830f820cfc3c58a9f0746269c199877f1136224c49e83ef08060db403b8219099a1dea49ece6f159a1e2c54f810905060e8c19f893d0f82269c199877f070208ec44f889311360cb453a89ff08ea0f9c1f281df033625bc03b829d099a08b43ba8829058d1dfe7378acd05061e2c54f83a3067e1f0449e8e8312de077c3bf84749d071e2c54f82831cde2b341d18109067e1f041c0823b053a08641b683ef134e0ccc1968eb8934f39bc56682830f162a7c1d187c1127a11cc23c83ef03be3ab44b7c64d1d3d1e2e7378acd05060cfc3e0893d14ea27fc029896f1136224c44f83a50f160cb419989a700ee13343ba877b1052086411682c706da0fbc1f249a7880607c423a496f93fe24f40298e6f159a0a0c19f87c1147e29d41d2878b06720cb41998b0f1d4e25bc0f881ef00ee026c26685c30a5e13ac585496f88ea3a2c489c3ef01b20dba3c5c4731d120a82141cea1127a2c2475588931cde2b343c58a9f021219341d4891306722c3c761831b113609945398a3d10d221bc75485ad0b222c4c45b8853126e18dc4d384dd05061e4249bc6ff11ce021c1c1837f126e0d244eb896f048539fe4ed8996922739bc566847308f20fbc0ef8e9f067e0db473f83808f173aac4498b09127a39bc56684f704ca29cc4fe8a3d00a63a0c18d8339161e3b0c5a88ea1160e2c2c4588b130dd621a4437885110a616b42dd89a70222043c043893513b6265c72e8219053a1e2c2978227094a244c3a849a78c6618dc44589a69d871fe44068b111d67101446e4eab927a39bc5668eab153e04247618339161e193458587bb11f63aca762c381111e18d2761ce6f159a3aac54f8109127a11cc23c83ef03be0cfc1d1864d06da0e0474f8e7f843239fa755c93d13fe3a0c19c832d161e3a9c5838b0b0f7623ec58986eb1d5635bc23a8e8b161a1014201873701f622bc1ac80cb114d3afe3fd8b0c9d4f24f407f88fb16262d447508ea69d07014c49e8e6f159a11cc1f7833f074a0db410c8ea10541314e4738ebe933f137431b493d927a267c2378e6f159a314c5a8889b1d060cfc1d28e8b153e04241c0823b1d522c4c45b87bb1d832c1c3758ebf8c6e13743c84ebd840e08da745c05302a13a0e49e889f133e119c1f389ff1a83031c0ce80fa933f39bc5668c5316a224f444f8893113629d44ff899f16121f0419f83a51a822a7c084838104760a7c7418e9f1cdb077c2384d418f82014c150829f043208b4118837106da03641f7815107ca07c418982c700ee20a4733499f9cde2b345a8893d133e2a7c08483a91a822c4c45b87bb1d162c3c58386671cd93a2e44f8a7510ba3a34202890a9a83267c49e889f14ea241c4828b0f16223a344068e78933f39bc5a8893d113e224c53a89ff00a62c1c7548b13116e1bac3dd82a1053e0814127899f161e39ac0ef846903e21c741f285ad05ca0b1c441882300ed267e5898b0714ea27fc42e8d6f12162c34202847103be07c438c8b7d1a8124f67378acd18a624f44cf8b09065a0ccc2338ea5074a0cfc2378e8b153e042475c83809d7716444374eb984763a943e0878f16153a2e566833f0f8228fc4ff805302a203641b88219053a3adc74582629d6f083c10683e49d4b228c3988735058e0f924cfc93d06722c3c1968e6f159a3a845a88ea5153e04244cf8eb396263a9e74e884b16162c3439b8eb2933f267c5834ea598a624f47508339161e119c237832d147e27fc0298151160e267c58986eb1ade2c347528b0b0e6e092c745cea7172e3a2c0114eb3960e1bac31b8eb189ba1e32752c99f16261bac6b78b0d16162ec639b878e933f28fc53a8905162220345d8493d9cde2b3449e87c1067e3a941f7899e9d5b0cfc5dd82a09d4b39bc566893d067e1f0453989fd14ea27fc23881df16a20e9474f82a1053e0864118823b06da0dc41c081930212043c54f80ed03e2250c583807713ae1574495806307f62c4448288a910762c4c47186eb0d3e1c625bfc795161524f67378acd1d4224f41f7833f133f0e941b68e83043208ec150838100a6042454f493d96123a847378acd09ee29cc51e847103be2d4474f82a1053e08647528b13133e2c3c4848b11160e34643758c451c9e30d4184871d0e32021c35c893d16fe17024cfc23b03be13dc1328a7313fa28f4585824f1d562a7c08483a9026a0e04028888d111e247c3aa86330c6a276437e847f133e1392755ca3f14ea07bc583809b0dd613ac6b78c8516193a9651f8a75120e24145878b11160e2034585824f176322f43528bb116093a7e0248053153e04241d4813498a739bc51f8ea51d62227c629846711b23a7a629c893113639bc3e08a3f14ea27fc7568b111d560fbc201840100ee133462987749d6339bc75287c1147e3acc23388d9024a07447584eb39cde2b34752833f0f8203fc51f83a5070208ec14f8e8300a6))) (q (q (ReplayFast.packedGroup 6 0x3a745bf428389fa2c3c19c8b950772249c53a89ff05062c4420284771b82259646e8c4111bd0a0e27e8b0f06720a0c5798b9507722a7c7378acd073e2dfc4cb83ef117e2594583499789fa2c3c19c8b7f124e0a0c5798e6f159a11dc0ef8997160d2f8e411882500ed13f61418af3172a0ee47378acd073e249c13284fd17c62c1a76cc7f910d12f4616c8b9d85ae0db25b3c2bb07c913f61418af3172a0ee454f866116fe249c53a89ff10962c2c586873709fa2c442028b6705260a043c78893113e237446f83e703422df25b3c40508ee077c53a8b0718d216f44528bd089fb2dfc1418af3172a0ee454f8e6f159a0cfc1cf8a7313fa28f47698b6702120dfc1c0823b09f92d9e4288853173a32045b38edc972b2e545834e69832a23025cacb7f124e39bc566828315e629cc4fe8a3d14ea27fc32d8b95161e0ce4239847907de1014201840103be2c4403b833f074a265c1b688bf0aba0b7c6408ee111d631147344e2f9c5e021a5cace6f159a0a0c579865b16fe249c53989fd147a16f419f83a5172a219c436831b0f1611cc23c840503be2c4438e86ef17392e567378acd05062bcc32d85bd16fe249c53989fd147a29d44ff885310a2212c5858b0d0e6e2e5418d833310de1fe43f78b9d162210144708475034e15dc5cd86d8973b32047708ed8972b28fc53a89ff08e611e42028403172a077c58882c30e3e2f443528b9d16093ba617482c696ff2dfc5894ee38a0218da5f1c33f153e29cc4fe8a750b7a219c43687f906360b6c3c5832112fa276c4948be31622101446e8dc1913231a25f1ced317c52dfe4938b7e972716b438e49279cde2b341418af314e627f451e8b93161e0ce4483890916262c44583865b1b820e7c1dc8a9f1dc2259476e86eb124d259632d8ee1067e32041328a7313fa28f477588eb11d210743778087126a276c49489651dc63ba446083fb00c615ac2b7871f0a1604b4097838106e207dc1144eeb867e196c6408b0f132e3bac37785910b361c5c28488bb025e0dba775c33f1db63b8453989fd147a021c49a893b13b626fc49489d31dd223041fd8063101221626e0ce6f159a2e4c587890916220a0c5798b070cb6241c589833914e627f451e8d190dd63944493833f074a265c76e81df1b823ba635c88bb00c63b9e16f836c932f196c770833f074a3b6c640826514e627f451e8c45010e24d449989db13b224a44cb891f1dba1fe47718b090f7e220c2d6871d0e3e239c35c88bb1dca0dfc1b7812b00993b96284850b08fe12f2771c8171032018a770c6bb1dbf0ff44604edd917e22f41fe83fb0d72018a76dc309060e0df2640c41f174b1bc44764b939cde2b341418af3174a0e7c1dc8463153e0cfc6408109070208ec5c94ed996ce2f8a27ec41f083a0424330826514e628f4428884b1616021c586873718a624e43da89d11612257440681e709f92e4e08488e50cc2217453a89ff160e242c74e86eb109636a46bb863716162c3434f85dd09ba1cdc58287971126227c4718b9307cd3b4e07283fd06dd39a620e8b9099030a0c5798ba507722a7c3308e6f159a0cfc1cf83bd14e628f458385bd02120dfc1c083051cd21bb43748c809cd31c7431b81e109c232025d2c28315e62e947348ed29daf0cfc1d28ed587fa3b3c4604ed38c962c4c42e8b07121616f4375840510da1c74736c31b1cd92eee5dd87789d9f06541b74ea9911e0e02734cba51626212c5868b0b0e6e0a0c579864b1d9e217451f8a7513fe2c1c48585bd0dd610146d4871d0d3e077c238831b066621bc3fc89a70fde238c161889311321e347348ea897a7026c5cb8bd29da3081c1f24ecf85062bcc5d28b131d9e2c442028b070cb616f4768886d063611c40ef86eb0e393b461418af30cb616f42028a3f14ea27fc4258b0b161a1cdc3758da90e3a1a7c0ef847106360ccc142886f0ff2269c3f788e30586224c44c8e690f2e3aa624d84ee97a73aa41f34bd1947e29d44ff871d0e3e1b7c372869f160a1a545e8855517a62e5c7324ecf974a217445c890a925f018c4df892e9d9b1bd449bc5dd0c6113f63258109075204d449b86370c6613f444587509d9722941f34ea982ea008a5d2c90516222c1c7548ba49cc71fe43be4ba585062bcc32d85bd04ca28fc53a89010dbe36a438e86a503be2c145d2832d08e20fbc731831905823b265868ec78ffa22fa761c6a516093b06440857f110d3ae619f8ead82120e8c1c04e938dca35ba4ccc0ff07010a0e14183b9153e39bc566833f1332099427b839f16fe2c4c084864d06fe0e0411d8a3d13fa29cc20e841f1d723ab458787c3067229d45858e931d82228c6344ead9d5a23a275cc6eb0dfa021c49c893313a227644ae891f00a204cc09a80e503cd3ab6326884b16162c343dd873718a53a4e53a89ff1d253aae1f78405117e2c42750c8a919693a4649089119222003a634ce9108ed266e4df899a96ff3aa447d49999cde2b34141833f07722a7c1cf899916121f04326810907020dfc7508b131d3a08ec6348b7e9d430a0c1cf8e6f159a0ee454f89991d523a82753c0db01853a8619f8109070208ec58487c118e22c2a74fc48911213a263528cd693330a0c1cf8e6f159a0cfc1dc8a9f13321934084838106fe31a47548e8298d308ec44d8ea9162622dc3dd8c5293330a0c1cf8e6f159a) (ReplayFast.packedGroup 6 0x280c4e04a3b916a396251bc429185d026e4f3809a937f279c4df49b993ca26e2020c02f008100de4ef8036932700944c949e180663af202cc02f00b10156017805480af00bc02b404f813e013a026c09f0099014604f8050809f00e4027404d80720132028c03900a1026e4f0809a8037006c04d40198032026a00bc0170135008e52b8022946728fc0114a2f9466008a515ca5b0045289e5238022944b297c01149dd94a6008a4edca3b00452766515802293af293c01149d19496008a4e2ca2f0045270e51b80229383290c01149bf944e008a4dcca25004502460488022811f023c0114047808e008a022c045004501060208022806f00dc011499393ba008a049c0930045010e021802280c7264c031400f9326003a4b0c99312c1021e4df8086923326fc48c49ad937e26b24afc9bf12bd24b64e8892c9237274448d491793a2245a4bfc9d112fd24964e889249273275c49c491593ae24524b3c9d712cd252e4eb894a9287275c4a1492393ae248a396c9db0e5926a64ed89b89317276c4d4497593b625d24a0c9db128125ce4ec898a92d727644b9494793b225aa49dc9d9128d1cb64e0872c9273270c3964931938a1cb2043c93b010d24b649c808680c724c4031492b9256018a48dc92d00c5003e48d800e923324640074917922e003a48ac915001d259605489649c9b011c7264d9f81a6367a710c5ef1c41372e2f78dca996f242465b4b958e622e52618c43f186139661a98e589dd722d47754e5b916a396a720c3b51c81378e4818de29de31cec65f432381460c8a777c7370fed0c96051832483d302840f441e5814207920f3c0a103cd03b601480ec8643028c1904229805608a2089c03b0225090e01e8242848b00f412244e5807e139225dc02d097512e601684b8897b00b425e45bf814a16fa027c027009d0136013804c8b8302942e04051804e014275ec2e51d7938f60568e3c98b31ec462c4d75920635d265dc035197532ae01a8caa8b9f02b42e744f5808e13d2277c04709dd13c602384f089e7011c27944d7806a135a02cc04100b1174605685d08b9702b42e545cd815a173207bc03101ed03ee01880fa867702ac19d40558082015202bc04100ad07ce05481f296eb07645ba411f8086047a091c04302450486021812084c30114130425b808a096a092c0430249134e01a84d2847300cc11c425f808a097a131c04504c50976022825c89b300d426c44d5806a135226dc03509b508de0198236846b00cc11a4233806608ca73dc0a91cf535060188d409c5315d47144ccd806a3332776c64d1aed3bae1a88e5a9dbb014c0ac4ec9909623aa75ac5530d293abe2a987f49d57208446e4e9d8aa61fba746c1f108f53a0e2d1888681f303e45834e6f8aa6243a07cc0f9085e2c4c735c411186931a62a985aa97ef3b245874bd391522fda5ddc27d0a5d2e5e20e88ea938f1bac6b7493580a6056a141c6f511d103e614180f916162dfc74149278fd61a6a141c0f90506249c57987a7161e241c7414927924e2c4c07c8e9c924f0a0c3cc8e6f159a29d44ff8907120a2c3c58889270f360fbc2018401161201dc1d288bf067e13343fc8bba81f30a0c3cc8a3f14ea27fc07c89c706720ccc5878b0b0f4e1e6c5bf8af316122c4c397884b161a24d42018077099a20a43ba8779112609e43c749358e5e24d473282c306660cb45cb83e717a61e44414828100ee31060cd8474938f0a0c07c8799138e100c53a89ff080201dc7608b0f10be3aaa5bfc8b111f5271e07c82830f3229d44ff8477138e2bcc3d387a116162c3c5848ec11102221c397883110821fe458881a703362c1c2e5859f0b4222f43c686a5113a1a6c58249c793fe28fc141879901f211cc1dc8b0b126a29d463449359146227c75749298476314a07cc2830f3239bc5668a7513fe2dfc587833901f20fbc201846308d210041d28077067e39ac57987a116122104441857b177503e65bf8b0f120e2c4c4848b111cde2b34583833905061e6453989fd147a29d407c84f70f422c2c584872f138e0e7c19f8c811db61ebc6208b0c8f5f3b8442a8087126a276c49487af1db9310640f87ef1106167c2b985ca938f2dfc58780f9160e196c4838b1312122c447378acd067229cc4fe8a3d08e2077c19f83a51dc232046228edb010e24d449d89db137e24a44e98edd10b21ebe405880900c503e65798b7f161e2c1c4848b11120e2c4c1418e6f159a03e4586885710aa1eba499c8a3113e1e3a3d7c26514e627f451e8c81010e24d449989db13b224a44e38edd10061eba236c2b3063103e65bf8b0f12122c44583833905061e6451f8a7513fe2c2c75a87f917c631041dc846d117a1a7c3528b0502e60f9c0d7835901f1310639b847103e2066c74683e9113e0b046204eb58e6e220c4d385c90b8e0aec1608077013631040b58eb49b83130c2514c418f1e1e3475b8b9697a71cdc4d382c3172e1e443c6827911261dda5cbc4eb09d22f4a5bfc28310be3aac5bf4b9590521fbc2ba877496ff249c5898b0b10962c3439b892710ba0a0c3cc8a3f14ea27fc48587a70f362bcc58488a9104e238c4d387ef0eea15dc15d84c300ee2e5c0d083e6932f07241f3492785061e6451f8a7513fe2c2c3d3879b11622bcc58489010e5e1e3c3c6824f09d613a404d8b9709fb07541f342838506)) (q (ReplayFast.packedGroup 6 0x3ed27e2c72311563f1453389ef1f062b027e3c6310c663ec44764fc58c8e23b420882250e46222c1a088ab0be63f1c7e28f83015202ac23b83ad07de0db27e2c8ed004a3f127e3c8ed14223f163188fb10c653f0e1a088ab140e29f458a85dd1f062c9c7e0c72311213efe076891712893ef60b18b849f7735bc5614f818756040c7c08e2c9f73250c4954fb183823e6c01f841911d2166c4968e2f128a25747db867b0e32057c7d84fb786821a9c3518d1707e20dcc71680b1075603b27daca1f152a3e0c5a24fb38b7a14227d8c3c103ca0eac7164faf81721a027d3c03f083223a47d280871b52274c42c4fa5807e1064474859b17e213927cdc0a501421c727c1cf970dae1b542c5cb7d181a23722afc55f08223e0c2c58ae515c227d451a8ae715c61a842eb863d0dc217fc25a84af0c0203ac0718a298cf63e6c33c458b9452162c7d68b511f4a2c542ea8fa69f4b1b847d24fad96461b8458b4fab94f2006c00b8019138128a65a88a2916122c8c58b8fa98682175435088910c623e7c38b4a2996a228a46f38b0a94533e942ea8a291f4f28045208a77157208941d68f7294531a846f385d514522afa7d2cde716493e8e25d800f13393e864d585409f3f122c2c685ff09f2159c7ca4f839ee223b47c14f9d868222427bdcf7b02c93e6e31886331f0a06ec4488165068624544a94f99836a02e40c281649f0b1c9c7c24f9791b6237c2068b7c9f2b12ec4ca8f939cbe13927c8c4191ef93e3e20c894c9f1b0d4c12e4c75836a057c0b181e518ea044a7c5c7270e4a00fc2ff8d57096a038c7bc4f8983ca3e1e48d895c9f0b00fc2c98f7989ca003c4d24f73868222441b88e2d0e4a1c9c07580e307e22e2c68b8d658d66298625b85fe94530d041d68225191217fc25b84af1122355c1b687270c621c5c07580e307e200fc0528b848abf23fc2af458b960e1b84582455f9f063dc45a8858b1f063dc45a88f730abe0e7c1da88ed083610641a08c0b14522aec55e8ab714ca28b455c85dd1ef128a64748a29161229cc51e8b05153e08942ee863106e222442cd80db0e4a39ca514ca2901d20dc41128b231aca2c5a514ca2914c22a8c7be8aa09f073dc45a88b37165a287452e8a93158e2bc45898b21044a177435083ad068217fc44884b7095e18041b6867b0e4e02cc0c38f8187e22e122afcb510abd3dfe4ab81e49efb175c35087170e32310c496895d03ca061433d455f8abe162e5728ae1146a29ac57186a10bae37e4300867b0cf218cc47687170e32063405981bb02ca162c1848f7b92a22d922afc55f075a2aec55e8ab715720d042ee8a2d13da2994476841b08323de635088910c0219ec33c87250e4e1c5c059858b16d1157e47688e9083610641a08c0b0abe2aec55e8ab714ca28b455c85dd0c621a8433c86331122166c2ff8601090202c4739c72716d1157e4768419083623a41a08e731612292453f8b23162e177431886a1112219e42cd8717091e1f6c2af8b6513161502739cc0b068223b420c841b0f4608941b683ef07e60fc423a847303be0c6c1388277047600f404f839301fe39cc7bb8b150bae18ca7bbc719188a1acc5c84f75875a0e945584f739bb223b45668ad115622b4c56785d5075a0d0411286a106da0f0433d4f719ee21bac37a8b149ee32cb43708b209edf0ad43f94f6d8b4616a42994f6b858639927b4c5bb0b6a2e427b3cf6715620ec454c4f6787520e9c54b4f6595ae200c5694f6383aa05fa7b0c3b1009609da7afcb2d0d4a2c827aecb370f462b1a7adc1cf03e53d66420807709a21df27abc2550f2d3d561618be30fe13d4e5f187ee9ea3132400a8f4f0c4a2434367866910821ef43ba4f4f8c46189c26086689e9b02642d38f4b8fee293c1624f498f6e1e327a3c5a90b4e128a7a2c1d902453d0e5758dd915ad3d062d185ce9e7f16a427a4f3d964e1a9458d4f339e663cee5a28803166d3ce66ec8ad91e6f35bc56b4f3583aa05f2799cb451e562cda798ce311e5f200c3a84f2d93ba2744795c7230ea13c5e78b8b4110062cca71fc0331c7d3ca600a873114b63c52793caaf165a2b1c581865d1e4b16f402585088e13025438547058e12025c3824f238126023c3854f2190e21fba78fc1d9023d3c7678e865b0cc22a8a78ecaf70cbe2a7278dc1d902493c6639c878c80b3029c02c4f178ffa20345984f158bce22b439884c90aaa189c3f78a4f0d3620a45a64f138022004c1ad4f1196461a9458b4f0f803a0c4c1628067002d3c366f98ad29e172a840848ace9e13191c3268aa294873c145214f078c4a06ac30f4a5b921a1b2c52d4f0587ea22fa781c33b05de0b8c3f84f018c8e289a77fc9c10d4a289a77ec495098a3af277dc78f0f2e146c3e64ef986b6010c02283929def01cc0be4ef5808e01143cb4ef38c5a0e0275ec7ef149e212272cc7f10efa292e1038a4a9be708945f44c2f93de299c52f8737157d297e2f386250c46160452dc6850d9e293c03b4a43948622f252bc7310bce1324529c5550945293e3f782e90fed292e1728232948f2d7c39884d10aae1fba521cae50d4a2b8a51fc79b1be5008e50b8022946727fc5194a2f93e628ba515ca1b1455289e5038a26944b287c51249dd942627724edc9fb13b527664f589d893af283c4eb49d1941627424e2c9ef1389270e4fb89c29383) (q (ReplayFast.packedGroup 6 0x2d3453a89ff156e27f45398a3d075a3954449889911522c2411287a3206e0fbc1f983f106e2036481686df0de21bbc46988eb16ee104420c83bf159a2d947178b8f12f640e4586903b161e208447086d319522e6a81dc80f0b76219a654c85d066e0c8c23b847304e20ed411d81f319520e7281cc723100a1f82469cab711522c241128899112e225451e8a7313fa27fc53a8fcd161a2c2c46988e10d2e1a544178b7d02da05c42a987eb0aaa08e4519821704aa00627e6c72310ae3f32816c3ad11522c2411283410f460dc406c903707e20fcc1f78a3d14e627f44ff8a751fa223b44748b0d0836106458588d311c21fe441087590ea62c3c392872710a22d947178b8f1222255c2dd856d01b6079438d48d39132225c449889511a62e6c3f787f10d1a154c2aa82e3056a0ae477a8fbb802e32a406b4e55a05a2ada5a6cfbb075a3eec45586cd11be236c17a83ef0bce37341de8f830dbe3954665869500d202345a690370c4e2a044138e289f073eec45586cd11be0fbc46d85e71b9a40dc7c18ea1104e20c45448d6f15193e0e2f388ab0d9a37345408f83196e2cc46b78b32a06f089471650358ff212943d18758a06708943ac5027881a30344b185830d36409c3134fbb91561b342f38dcd14ce0e6c36f8f83196e3eec560503194322a3c38c871d0ad240be03189bd0d8d30de1818c368737237c46d839b0d2d40b64ff8a75205a3a84584502d93fe29d41128cb7161e1e7c6b38b0d0b173e5c36886d30b1540ae5be88dca053169c7145027818e3cd2812c7b31971408e35b86b3171d40861d68fe786823f9a80fc371203b222c2fc8754a0371a8c5c7501991161d4a80bc21b044234da80ac6a10bae3392809c3c106dd40462ec85db1715403e3598ff2a01b16f432e8716a0171c9c48a4ce58ca63392804c5e51229401e4558f82a00b0dc406c86231b421a7c445867a903b207403189ca9fa3089439183ad0ea63f4471650038b7a400642588669fff2a0c5268b909ffb08946d044fb8f5a2be227cc4fb09f21c5a6d0c7551b420dc27fdc7290bc622427fcc1e50e3d3fde41e88dc9feb1a8c7f9c5b70e2d3fc60ef84769fdf1dec3ba8feb85e608ca660ccc10b953f9e1f8822106d93f9613b827503ee09127f1c7170d463b927d4ce5f13293e465a085bd15f9381e2a0855f999e345a154cf710abe0aa47038b11163e2cac52c8a8f16961754350863d1f21381e3a18f7116a2381c5968b131f522c827c8c6010cf623b407481611f21381e7b88b511fc63f947f585dd1fce2c9439786311bb213747038ad09fd72c142ea8b190e5e18c46ec84dd1c0e2b3a7f3c5dd077a37647f58d6f1fe21cbc7f986a11fde3f9c79c4ff38e5e22a45668b0f116a20c4440878f0eee0cdc12b82329fe32c2c59d86a11fdf20c443f8fed8b5a1c5a7f5cf4316721cbc7f3c8b517ea1e327f1cfeb1fce3f8c5928b270f6235bc5944feb9fc62c6458d87b11ade2c727f3c5dd11da23a420d84191fc63f9c3d88fe90d423fb43d9884b1fd53fb63508a8b14aa3df27f5cafd1b1e2d027f4cb0d1ade2c3a7f3c5dd16162a0c52686a11efb33ac7be4fe391521cc441387ef11b623744b18fe299a333441e44fe591521cc441388db11ba1dd42c08fe3835a1b627f0cfe1160e18fc57b4fe18c7a19145794fdf882e0dfa7eecd7715b13ed657e89fb14e23e0a154c5f30abe1d0c7b882a9163e2cac5628b4b0bba0d047d7889085533dc41548fb516413f662678b029f6b17741a08ac7165a191c4488631091618cc3908a951526297450e8a1f115a17cc7da872b167e3f5460c8b491f8622d456e8eed0222043c5c58fb712ae3f627e1ceb1167d3ede0078b8b134a24fc2728da90d4e1a8c7db82211a2d1f6e245859b0fb63f0c0dd86809fab2cfc24585dd1526297450e87990f621ecc5a48b0309c236a42de86a70d461c740da8fc310ce21b44008fc7863a2e427e1c72b0fb6213c7e342a99ee20aa47ea89ef14ce1c844568dd915623e0c5608d6f157e2b0c3d888b510623f0a7eacf711faa0aa27edc72905593f662da8e490e2e06440f24fd78bd213242514fd591161c8445687431bb23f5458a8a0314f22b3c3238f83163635bc58c8b1d0c621ec445a8eb09fab0eb460588ed0832106c474888b0be63ebc5228a7b140e29f47c18b270e521cac3ed88551f8f1a046f6816312293ebe1d68c0b11da106420d88e91116191c31886331f3600fc245859b1f6237b410d8faf12710aa61a082a91f962ae2154c341115a22442ee85df0bc228045208a77140629e44768dd911d2106c20c8acf1f062c6c6b78855163a2c646f687b10e5e22d448a878f04360aa411d82029f871dd443f878d099e13442d085ca8abf3dc438283bd0abe3f0c59a8b371f8e2c5a7e9c31d10d93f1e2ee834111562c8c53f8a4914162af45048a810be6191c44886310c6623b4474859b0916070420c8ded1f623e0c10d8b311f5f24543ed8fae9f871c141de855f0be63dc47e18b1f165628645628b4b0bba191c1128fc69f9b1d4c5b28805171d3f0e4558f7106823f0c7e68b211402290453b8a03157229e411283ad0f463e0c58d875306da3f4647688e910aa201440383f31f9f106c20c8b909f9b0d047e5c5dd11213f1645183969f873f0c4558f710e463f247e28a0314f23e0c58d4fc99156) (ReplayFast.packedGroup 6 0x104420d841708322b441da8473063609c411d839301fe2d442ea86330c6a224437e848b1ce509be1548773078e2b145a5826f1eee2ab2839d02319ca417e2ec85db1221412e39887769eef03a41d5865314322a3c52c83410cd60ef482d88d31fce0dbc1b88b3507de086c832905f0822106c20b841911ce2b6c82e8f7710aa21440ef8b3d16862d1c23b872f116a0cdc198881f0f621fc43c78fd1841a0b12137cac5075a09ba7c7c41b1f1d09be562866b024e28645478a59169a38b450c8a8f0ca23f9c52c8127169a0c0c20c841b11a6415c3778b65204638bc68b891f20ba105c56d83b508220d041f785d5112211cc0ff831b04de17fc258804e969b3f9c469821b20ca417c20d841911ce415a1e3c77305520f1c5638a951526297450e8a1f075a416c5a64f7386a60d5451243c79ee641cc7ba8c350ca20e7c20883c7112622641cb80ff1cab1bac6c343c78832106c53389ef1d422af451689ed14ca0d048258e55196e32c456187f916fa1e6c5608723112234c43a98bd910ce23a42fa85f906ce3f441e3871303323da2839c3ad1ee541ae3878504a0d324746f689a51296044c07184e520cf12d43014f73868219ac7b9906b1812234c7f3837101d241cc83390690606106c20c86eb20af194482b81e51eed0c0e1a0865106e203a40718fe711a6302447588ed0de21bbc181905d1c5e2d9448f895712f6345c4a8902303ca059c38f83cf0b6e16ec0fe804f064609ba181c2ff06060c1c13783cf04e2059c3d689531246013a839c34118121e8c839905b007200f41395073813e028c13b5071896a1e942ff888b17c941be17f830704e141b61818b90a0d70d04335802b044a086c110865111a6419c834905f20ca239c20d84191eee415c0f280e920ba310c42a87170d66405c49789319122180c2428930a0bb194482e506993be288c7508a48a0cb194447686ef0de223ac469821b00560d0483282210436089401583410d66408c80b892f16ca224442b8303126212141e4836b0c05419e4f2809d1d4229fa832cb9f207e17642ff9059890a224281fc917122a25546f6816720c93dce5328a6713da27bc5168ea10ca22af481f85d51ee540fe3288a6713de3a8455e8a2d13da29941a0866b1fa2087c82f8e55112e40fc36f86f10dde239c82c869f20461a5c5b2815d20cb0c0c1e75059843e234c1a08b9f20c20dac82c50618c02181480884b71a2d40fe53289ed145a19447e88a6713de3a8455e821f20be234c1a088ed0822106c20c8f7720ae077c0f280e906de0fbc23b906111c2418c4288855207d418e7178b651a2e408c25b8604a0c328b44f789ed14ce299434f8b9b0e2e0cdc7b48ac2a0bf194446988e911d61bc4377841920bb38bc6f68b651a2e408c2558b9f1229416e3288341044a1e8c80f8f72973f176c5cf44ab8bb212ac2ff5059879630dc1e4505792ae2564717902320ab310c38b50538e6e1fc2828c4b50eb1413e50588271062284c4258a16a09b2ccc4258b30a0971b4c659504990d2219c18e8f68a08f1cfc15c87f09cab27bc5338cb71586212c72a503f958220845614fd193de299c1138ea1157939562c58ac091a70d041f980eb06dd1dce154866b11a62b145a587730dd60eb458888ad166a08941a087a306e240dc1f883f307de2d2c50c8a8f14b23f4447688e91bb2104420d841915b639542cd8647206218dc0ef812908ea0ed45565039839e11da7f5c01b002e01127ddc899112622541ce8b750f2d39565b28087171e274c42c880f0b761d64437856d06363fc438d47738dd61dca654c04b04e91dce5888ac51bb22b6c6548b350ee61e643d68b3d16021cbc45a84cf0f1e1dec3ba82051fd51dce5888ac5075a376456d88ed0832106c47490210cd62a3c52c83410ee63eec1b6836f04360364823903916861cc481f8b6510a22cf472a8b46a07f25444ba82ad079a02cc0b350399622179c50c8a8f14b219ac42a903916ca38bc3678b8f12ae40fa823c8ed0832106c5478a59030606540c3818d20720f3438d82ad188625d45b24fbb9bb22b6c476841908360fbc1f98fba8ee7179c5628a91143608641b880d9208e2d0c3988a4b0fee1fc42a6882b0ee601dc3678626a08f2a3c52c8d6f10aa2d1c59e8e2f0f621cbc45a897b0f1e0c8c11d82709f7723b420888e91f76214442a8b3d168e2d0c821c72f1cab207c72a4fbb9622179c50c8a8f14b219ac5b28e2f171e255c2ae8fbb208641145a18731208e187c3be863b0ff2207c8188b4703be16ec23b831b10dd411e58884a5099e2c0432d85b72062142c02581e4a08b286c6b79039168e2cf4079872f0f6222d43c7877b04ae132402250439522286c367861b00ee40e45a190418e6220ac3be4fbb8aba2c442f3866b1f7640fe31186270c7612942679031160207942db903d8096142a7ddc5e71522286c367807720722d0c398882b0fe20b8c15a82b9149e2a4434685530aaa28ac1aa8fbaa0732a4450d8d6f168e2cf4420902d8e5e39563d887769953179c1d68dd915b623b42088a19151e29641a083bd044a1e8c81b83711fa20fbc06c8b43167a22d439b88a706a60d5451585550fde293c3fb87f9058a1d641868259094a11cc3c787970c4a0ed428d866891a7234c50f8a95158e2c4c36688ab075a237c1f79037169b3a8459b48d38682))))) (q (q (q (ReplayFast.packedGroup 6 0x43ae47390dd10ce15c45c74303875a302c181503f868209bc87586eb11da106c20c903f158a29944f68a2d156e0ebc32880e912122b0c469836f0e2e0fc47b4503f91da106420d83ab21da2c444fe8a73147a197c8108909161e347481f50ed91da106420d90eca1e3086c1b850ed8ca63fe482a8038a0cb209c3be4d1d86820fcc68e407da1da03a41d586ef0de20d0401c807d20ca0dc2876c4190dde1bc401cc0e90ca60eac1a0902118160dc410d80dd007600e409950eb84de43b45628a6514ce27bc5168ab70ca21bac47688e9083610644848ac31ade21445608e2f157e255c39b90eaa1df19442de87a710a638bc48f804d0a1143b613786eb11da23a420d841921d22c4453a89ff14e628f44848b0f1fd221447178b0b12ae1cdc5a890eaa1d319447cd90e8a1d70d0438c81e503060fcc0c28b7d079a0a8c3f850e991da106420d83ad2042439c60590570e321c5c52c81e51212256452a85bb171d3fe605280a10e3d2d367178ff886070eb45a68302a1cf0eb446950e59212285a7fcc9571ff1438e5568909155543861fb88bf05aa0f2286fc8531fa5437620d841916c9436e2d884e10a114366621859b0a113f7e1a38fdea1af03cc0d750d58cc64262869c5730b9541e682a8e2f2156255c2b58ff884df09bc83c90d31ebe342a869d07904de434c1d690c49d871ad476150c5a0f209bc86290d3957643468578ab8a18b41e413790d10ce3431458a83f50682342c1e5867111d931463978c50a18b0fd4716821b06820dbc7f39037162a106420d8a7b140a29141de8a431a1615c43588b8f125e2d944bc89c90df2431484b8ffb1852206a868d07904de433c85790bb940229dc85d4f7f9f36415438c8e2f031a3dfa867d0af213f29dc5208a01213d28862a089af00c6288400750cba0ea2c14857c6a51a1541e68578ac7075a41e48578b130bce2b1c596866b04de432c0d950cd837602e40b341b39a160fd41a0836f01b23f9c5899037166e22b47708a93143a1a7c35c86230c4e24ac31d84cf12860f2c581908f016606ec0d980ed009604d2865d079215e2c4c2f38ac7165a3a7c13750c9838206dc09a50c78dd22d9274fc3f51a163b8445f869f0d720fd45899037166e22b41a08a9314ba28747168fe706de086c495892f01b2250c4bc86230c4e18ec25284cf16061eb486280ed212e012c283848b1d3d431605980b7079a224418090a4a15f41e4335826f215e2aec1d690c28d871b0c48d89baa1870fd453d8a050682342c45f8ecf0ae21b0c4de8fe700c542be8578c34a18300644e2506d87ea342c45f86b9068238b41e488eb05be41b285fcbfd13e13ee67dc80eca17b29cc4fe866b075a42ee1a083f51a163b841e588ed0d721bc484750afa0f209bc85790ba9fe71ae47f950bb8cd642cc1d786470832106c85ccab70dd60fd468588bf0d7223a43fc8ee10dd628b44f68a650f5e2b048438b8f102a20645618abd115a1cc43f88a4b0eee1ec455f50b78b3642d631b8631017a044a859ca2d13da299420c841b06820fd48598d0b1dc222fc716836f0d720b7c06d86eb171e246c68b892f11d22d944aa896b13921ebc428816710360f3410f82aca16728b44f68a650c8e0fd46858ee1117e38b435c82df215542c605885e10c6542ae5c790ab16c942be1379079075a1c42856c95916ca07942d8871ca1571bbc82a8c4321531ae47c4871ca14f25740f250a58fae0ab2851c029004e304409950a18a9a172a84dc4cf0ef11c46685869f0e220d041fa8a73206e179c53f909b0c76196c84c8a6ea13722b404f80a506de036431384a5099e29bc3d6850a8e230d04604909b1a161ae41fa88bf1dc2106420d866b0682428401d80070072197c7f3908f026a24bc1e6871112f223a43e982aca14319ac84fcd0b0d723b8420c841b06820fd47168fe7211e086c5c7892f079a2d944bc86ef055a1ebc474509b86821bac84e8c092135427601f803b0c8e18da84dcd0b0d723b84323908aa13322b4267861ea12f38b47f3909584362e12845c6eb0832106c84550938bc202e431950918992187a847c3411fce0dbc48d80b3211b25540b3508ba10e42267f38b8ea10f25645b28c4303ca1c7283cc26f20f241d45965085836e1c62841c4271322257c043908183ca392283fc4b1160541e6137907920ea39ce55d834107ea0eb481b8b23117e0f2447587f90fa60a8c73987f1164d41f61a088d306de038c0b35079a0f209ba615c6fd185541ee40b8b84a0f341e483a8abaa0f3106420d866b20ea29145028a7b20ef0eb41a083f51a1622fc8108e2d11a60dbc2b8821b01c617dc68b892b122a22444a7896b0e52059c15683cca0eb1ad468550558dde4152255ce2f09562d92813c8ab0d9a236c46f85e7204e0e6a81fcf690e2d3e0e46f88dd107a2e6a070c6511c5e2d94811905f0c0217fc25b84af1a2e038448840dd8ca238bc5b2902301ba417c30040dd81ce0374255cd17095624427bbc98b16c90f1e2cd863085531c9c392891084df0aa41378b2d1656281c53e8abb078e2c1c2f386cd11560e6c36f83ad1f0539ce3978b24878f2aec5968a7d140e3a84591822514f6281452283410cd60eb481b83ef07e60dc407180e915460f1c47688eb0b3a175437f88910e4e1c9481f47739652212c59343c78f4617cc53d8a05148a) (ReplayFast.packedGroup 6 0x24243828737116a22ac2f386cd114e0d541a989c50aaa3c5434d87f7149e43d41628c2f04b23bea501c07d0dd609bc5018f7d207e09bc03e86eb14063df46054faf875a23b420c841b1efe422c351871920aa3862605c64711da41f41d68419083637646058f7f1f36422c7d7892d12ba079487cc71d0ad21c627d7c8e90b3631140f28957127642d27becfaf20fa3df438250d98f5a012c86c50eb8ada1c5a84ec2590f2d3df6366865f075a23b447483411efa166c42a8c450c6e04a41b7837107de08944848b4121ee2cca7bec6cd0bce197c7cd83ad1a3a302c8108127115643745c7909d1efa19a43d685b70c3e129481e509da1ba1b342f383ad1a3a302c81081271156106420d834121f2133c31380d921ea0dbc1b8869b07de0efc10d853716f243dc82b87f9121218cc5a0888b0fc93ebe1d6865f1816408447488ed1bb21ea46b788510e0a42747cd8d1d0832106c86e8f69171e1c5c2b8886f1f36347486e85e711561b341a0908701b23ebc311508786e2086c136813320af040c48885df11223ec624586309f5f3e6c86e8b8f0aba179c45586cd1b9a049c3138f4f21f9280e1d686eb11da01f42f9834104de421c501903f21f6191c2ee88911f5e302c3188633044a3ec281fc3ad213a40848758c0b0c8e415a501c3ad11da1064474826f0cbe40846058d1d1f36280c87d90ff1efa1eb402590d91fea40fa87fc5f309ee29e287dc909163929e632f8f9b11da106c1a085dd112218c47d787251f49280e1d6865f1a3a302c81088e911da1ea46b78851213a3e6c20c841b1ed2437438b8b8f0d3e1a8c2b6855d0ae2280c53c8b1b2066303487b8b16a10f0eb445588e911da37641a083bd0bce1b346e686951996421c093865f2042302c68e8ecf21ea189c24a857521f61ea46b78851213a43f62528f9b0832106c7b490dd0e2e2e3c2b8903d21fa143c29284cf20662b4c5978b31116a321287ec4d514e22bf460690f6a1f741f447688ab024e43d43138575092a197c7cd83ad1a3a302c8108419083623a41a08669099e43e42c4859b188a156431b812906de0dc41f7822516f2208459950f9810e274c87c8909166608947e68858a1f31e8c4848b32a1eb067406380f6a1db43647e75087a10e43ae3238f9aa10f0eb484e8341077a421c60590211d9e18ec82bc8e910a223b420c841b20ad421e1d688ed0832106c4748341077a438c84e86472042302c76786631efa1eb47bf908b210e43ac2db89570e2e38bc2b6859b0a093dfe476841908360d041f984ab1efe0dba875cb8f03ca16dc38e5057a0ae24b4255895d21e943a64568b34a0fb242452a503f971e25f486e8323007a09d280dc90915b13df64848afe9d9f22ac2f386cd1b9a187c3118ccb0d2a03640ce80c702fa12542ba836f012e02241f7855916fa2de261bc0ed06e112ae1a08ece860708943d18fcc80fb0d04137807d148a2cac5028a7b140e29f455d8b07075a0c0c6ec88ed11d2106c20c8909165235bc4288b2721ba40844698b8f0aba303425580e90cb20dc41128d57164624c634f90f689570d0453d8a451bda252c32085d50c6218cc448848b022641a4004872c86072aec1d68b07068209bc18180e90cb2439c810836f06e20fbc1128b2312122ca43d48d570d3e22a453d8a05148a43dc4718b270ff2212c47588670b1e12aa181c26f1ee22aec1d68b0714f6281452283410cd61904873902106061a7c49888eb187230dc1f7890916521ea44258b2721ee2c8c112837101c617dc2fe88910eb21c9c3928571170930de1a0836f07960f2407181bf186d24c655d8a7b140a29144848b290f521bf4255d0dd21d615a45c743038cd62aec5838a7b140a29141a090e720422e7c4848b29060623ac61c88530dfe12ac5b2895102ce0f3c2ea820111210c0e53d8a05148a1bf420c8417083643747c784ab1bda2e3c0068bef0baa18d42ff84b109c901f6137903f00fa23b420d8419060629945168ab9156e175c35086511ef90c0e4768419083623a418183ab12622c444fe8a73147a2c1432f890920422c3c4288d1d21ba2e3c7b486a30e2d24c649890ec860723b44748303162227f45398a3d160a0eb44848b0f10a24374810907d0d4e406a83eca3d14e627f45a8905791da106420d88e910a224b44ae834121ea3dfc1f9836e860723b487486a10d6e1acc5008a4114ee0eb4328908a80fb1b9437886ef1402290453b8ab9163e2c14328807d2042439c181841921ba24b4811895d1212079458e8f690e3d40fe1a0826f0cd640fc37588ed11d2106c20c9057158a29944f68a2d156e1adc4848ac310a22d944a8902321f20ebc83e50f991d229944768419083628b4428892d12ba19440f285d521e723b420d90f3112141f61f883411c5a41f416983cca0af23b420c841b11d21a7c82b83ab12622c4453a89ff13fa29cc51e902112122c3c7f487a910a234745b28b8f0aba15c42b68c0d21ee40cc58450f79152209c47149318d6e1acc0748653075623b420c841b11d20d048108c0b06e23e6c112821b007224bc03f8855202e24c282bc8ed0832106c474834120ae2c444fe8a73147a0eb44848b0f10a224b44ae8b51204243d4767c3f31d9d43d60f28f690e39415e35b9056a1e718c438e848b0b7a3e9282bc8ed0832106c1d686512042302c7cd909d20ad)) (q (ReplayFast.packedGroup 6 0x8641128b37099e1df483bc72f167d3e9e596865f077e0f041f983ef158e0eb43d49021169617cc5498a1d06821a7c83b86a31256246c7d3893d131e41f459b8225210e2de43fc88670b7a3972843c5f3158e2a4c52e8a1d165a0c248438b65036e432438e804b10c23972843c3090106166c7298426a0fb2a4c50e86a312562fbc34f8a5d21ee2d147fd907d0fce19cc448872b0faa245482480db0382030a3f3c68111161f9a83eca9314ba0c244268b650382432402584e50c6d41de34f865f07e60fbc1d687a920422d2c45585f31526297450e83411642037c81785e70ada15a4396871d10ce21bc81e8b3703c20c2458190f7099e2d14313884d01b2421c5b2420184024292836c5d517e9415e1d58cd8a08b179c7b8503f8bbe18c2818c31f102a21a27f3c0a51ed13f8e7cd8e190e393f6e07f8d869f7717543184fb7891613927d8c5bd0e3a06140f24faf919a1a527d3c3ab1a3a42227d2c1e117213e3e29a87750a6215fc7c3c5a10b993dfe2de903c9ce73cd434d4c0b9fce0d0460484ab01be4122532c5a50ab11c4660586948ce3207c3ba407d80fa1c445228a0514f62aec1d686710cd629945838e730836106483b4a658be60eb433590c28e2301f438883ad14ca41d455b4a658e2201f41d686eb075e23b420c841b0be6191c85c471180fa1c448688a2d13da299433590b311da30e43788ee120d91c4603e90751efe1c4485790bd16091c4686590750e213dfe03e8f7f0dca3e1c84f90ba9f0f17cc3888c349eff17cc4768711219d3df63be8a4b0fe93d4652587769e9f408c1814c7f89ee16f402c866518fe1c7278ad0170bea16ec38b4b758c0a180c359901694bf17bc1aa88a694071ec439788310eed1b063538b7489231a7c72582cf06071c6438b81b503ca16ec7c341e9825239247db41998c8a06162de8da903221c7206fc571205d01f6137807d030a2cac55d830314be3dc42f386df16561b3434b815d15760eb453d8a05148a0d0437f86fd2042037c568841716ee3b6c1bf837d079e2d94087862b047e25d44888fdb1121037e59286df16562a8c1d68a0706820ef48108ecf0cc62bdc06f88eb14062c9c484884b1651037e3d686fd0dfe179c36f8b2b0d9a1a5c0ae86950a6e19ac1d688ab140e29ec5028a450be60d0420c88e721ba24b44d4895d121207a45948a03164e382c3608b8f07e606641b680d901be086c3138911094a177c39484df0921382e2dc87ff10cd297e36f8a5f1ee1326e1a9873f114d30be15183c894bf049c45585e70d9a1a5c87a86230c4e12943968b231437133c334472d875a40dc3d1903307de34f2181cabb075a281c53d8a05148a17cc1a0826f077a376447688e915a2106c20c8909165235bc4288b2721ba37b4592873717de22d4810830314362c542ee88910e5a192c52f84ab16eb057c33d4a5f8bba25041a08b8f14be0dbc1e08a798cf6158c340472d883610646f68bef1296437485a863309ba122c7c7878d09ca002427b872d0e861f32181cabb164a242459487a914fa281c1a083bd024e0c0c5018b15024e0eb45028a451e12177431886331122122c82b84e5043607fc7054a5f81da002c05884e50c71286e45a87371156179c3668a03114e0d541a98f151de9280e45a87371156179c36688a70d2a0d541a985551de90c0e4848705116a1cdc45585e70d9a229c1aa83531dea155479487f7149e1a6c16290f504b23bec52f41858dd601f42f9818514b22a3c50c8ac50606191c7d783ad151e29644768419083623a46ec864720423dfc81881e512ae24ec85b8e2e8607061456283ad04de242c50c8a8f14b21bac03e85f3204234745018303163e29e432f88e911da1eb40258ff521d90c0e56283ad0cbe34742f990210cd640c41a08303112a224c4568b35044a1e8c1b88b3d025e04a413986370476323a181cac5075a197c68e85f3204219ac8188dd915b623b44748b3d075a34745488a1914362a3c52c841b068222d45ba8b4310aa0c0c86e8b350f621cbc3c684dd0c6e04a4878905696eb22d42f38737114e0d541a98ef50aaa1a543678f5294071c140c28ac5075a197c68e90210dd6376456d88ed082201f42f983410cd640c450183ad115a2cd411287a306e22cf40978c9b1f75280e0c28ac5075a347481081270dd6376456d826f121623b420d88e900fa0d0459e85e7075a2a4450c8a1b151e296445a8a03168630bc1818b350f621cbc7a8878f0f1a095c12c85a91e462dd47f5835503aa035a181c855060530be06c8371043208948228b34940722d42f38a1b0e6e296c453835506a628ac2aa8f4f0e2b43d434d41858dd623a447684190836376403e834104de0ef45018a65145a2ac44848ac31ade2144560892d157e257445a87370e2a3df46178ab90c8e1774476841b21e607940c286a70cf53df63828737116a22ac2f386cd114e0d541a989c51e2b3d342aa870b1817075434d471584de24245618d6f15822afc39b8dd9156222d451689ed14ca22ac2f98341077a049c32f8c0b185e2ae478a85d311223ec438a4f159ade2b0455f87371bb22ac445a8a2d13da2994453835506a6271423e87158cbe23b4474885121ba39fc6b7841b0bba43cc44886310c663e9c7d28103025a1c543d382a91fc530be45585e70d9a1a5466588a70aaa034c1a989c49817) (q (ReplayFast.packedGroup 6 0x2d243d48f1519d61a7c35990f712562d1449e88e311221fe439484bb0b7a32bc43381e1109a213c01c40df80fa2d2c137890901bd071e26f903e81bf01f45a58ac701be071c82281e9166e2d3421341e980fa2b1c5a48b2d04d22abc0f48f7084d301f45a48b4d00fa2cb456387a90cbe1c3409390450dbe22ac31390f50d2e3dc20e3c0df00fa2b1c1d68b490f522d2c45585f314ba28745968341038e2abc2488b37044a40dc1b883f301b209a4590872d084e1a7c6d48b030cc640146d081630e4a1c9c7df472d8be6297450e85d311221c9439386470ce742c47df449180fa2abc5638b49165a07a459086730c8e287c54a8a93143a177436084910c6519ce03e8b2d158e2d2455781e9075a4084323807d16422b1c5968b491526297450e83410bba1b0444886330c62122c18186a3125619cc87b83ef06de42c484b467389161c8452e8a1d168a1cac7ea8915167e3f0c08788b515b907a61d68a95143e0d04366867316f220ec41e807701ea422c31d81e88ce71b342f388ab07de30341b784d10c5f036431341e98d9a179c3d488ab152a287c5bc87f9107620f403b80f503e2422c31381af0cc61294264876702e22c0c51285bd0a0a142c43784dd04d62cfc61e8d6915b9071e03e8ac7075a2d242f98b4b1526297450e8b2d0682197c0e38b37044a0dc406c826903d22c82213c3ad068208941b880d90e5907a606d83410bba18c444886330e4a1c9c0f442698bce1f9a0e3c07d165a197c56383ad16921ea45a588ab068209bc38681c707de2344467836d06de086406c877d1142189a0e3c07d165a2b1c5a487a9075a197c54a812700aa037c8108b4b068209a4213816103c2041c0e34427943a2a4c2f98d1d0e8618bc581870d0682109c34f87170b6a16ec03189af0e2e16b42ee8631112218cc33c84dd091614bc7ea8540884f2874549870d115629741a090f7168a3fec2ee8631084e224431982190e563e043ed87ff209118be2de8ff5009624ac49e8ee4884f177431888910c661c847ea877a84d32cb456387a90cbe1c340938b4b11560eb459085e70d9a187c31390f716f2036487a883b06e2332c34d82190b4e1564399877b167e1ecc33440df80fa2b1c1d68b490f522d2c5498a5d165a0d0433981c501be40dc1b6836f166e03645db84a5099e2c0c32d85bd0a16141413682690b3221b41848087132218bc2134bb7a08a22ac3138b4d8d9a3dc250dc72f0f951c3625284cf1efe2c0a06fc07d169219cc56383ad0f5240845a58b2d06820ef41f783f301be1c347b88aaf038a1b7c5498a5d143a1b347678b790c76198c3fc8b0320921ba42de830916991c36822807d158e0eb41a0870d166e08941b880d90fce3dc2396c8ab0e591f9e45586cd0e5b34fc396470d80fa049c3868f708fbb08645db470da08a1b7c56388ab075a0d041de86cd1d9e1a5c336d0f51436189a06fc3f300fa2b1c3d490210be62a4c50e866d01be2cdc3f3908881bf1a7c1f78ac7075a1ea48108b4b165a43dc5a287e7155e1c3c38683bf07e6071436f85f316962a4c52e8a1d06820ef459080df205e302c767886f0ada158c18486630fca2c0c445850b0a0a420c135862e8cdb01f456383ad0f5240842f98a9314ba287459683410fba2cdc112908906e21a8c33680db12562244392900a8fbb01f4596870d208a1b7c56387a920421f743f3c66b1ee11f76093869f16421f9c87a86968ce701f456383ad169622ac52e8a1d165a0d041378673206e0db41b78b37043203643ee8da91606133c7938aaf0cc618a431288cd11421df2793d0210f520eb432f8d1d0e321c5c0f0812f1fce0c1417e82748fbb01f456383ad068219cc1b6821b206e2cdc1b790210be62a4c50e8b2d09563c9c7d386a3125624bc4a1897901da17940598891079a1a0418087dd05593e9e56387a90be62d2c54a8a93143a287c06f902f0aba15a4606907d10cd3c9e56383ad09560d041b780d906da086481087a9169622ac5498a5d143a2cb4093865f01b61f9c35190970bc63fec4488b450e42122c4138777167e1ecc79347e78d3e2d2c45585f315262874590902f0bce15b42b48627207a3f62339c07d158e0eb43d48b4b165a0d041e08fa7155e19cc6d48b030cc6401459b87e71642177433d5005915608941b880d921162c8433d85d32009422e45585e70d9a188a3f3c5e70d9a4262339c07d1f4e0fcc1f78ac7075a1ea481085f316962a4c52e8a1d165a1a7c8458673168a43dc5bc8b370ff2089481d872d10ce1d4c49585bd0e4a24f425c4673877e0f041f98341213e1a8c3f38ffb125619cc4918bff11221cac3ea89152092219c0408415038216f412280c3009e0dac139509f81be40bc2b187e2a11701f47d383c107e60fbc56383ad0f5240842f98a93143a2cb41a0907d166e08941b890890d4624ac0318943135e03b400585e511221a0439185970a81422606f902f210f15b4819507d86121a7c56387a916962a4c52e8a1d165a43dc5a2884d20fa1a8c5c78b650382191c6ed507d8d3e2abc2088b4b115617cc54a8a9314ba287450f8b2101be40bc2f3855d0ad22de4437883d063601dc07a81f10c4611c431d83b51fc6105456e4fa787e62b1c1d687a920422d2c4558a9314ba2874596865f1f4e1c646d4871703c22c0c7f38309060a0bf482482710ff2) (ReplayFast.packedGroup 6 0x27028c9c89f2326287c8cdc8fb1e2710bc21a8f12a33310d447d5195885e23ea8c9c015002600448c983ad13de46648c251938026004400a9193232a46663dc89d6a32b004c0088015067a22644518035006627148ca83ef06da0894505877d0ff220c48cbc8bf145546560098011002a461c8c989c5232a0cf423d81df232e27640748659195e0dc44ed82250f7a282a8cbc013002200548c39193138a4654239841111ca17cc19e8031005e43144e1835113e60dfc50780ff0f6e19940ab5195802a004c008833d1132228c4f289df006a0094019831b10e61df4505822506da0dc413b83ef01d2038c075901d11ba28ac89b889122661c941548b8b1242345c02786bd0caa41c28c9c013002200548c3833d1132228c71f8a0b230a2714112836d07de465418d82710476227c4519192a32b00540098011230a239444f88a308e643144e183510856096c8c9c78f141d461601780332309461e44c88a3005e00cc3cc8e3f14161e8c8c351918f46463e1128752a31b076c0ea83e8a31733644ec5189914a226401a8031002a004c00886270d9a27043728a06a30f27bc8c2c3390541460e6bb89d8a2f308944f289df004a416c8bc8be4a3031c943938b8aa2ff176c2ec8b82a2fb1b7c8bdcddf143d45e639291778e4e2e128bac8fd143d45ce2ea91718c8635da8b7c8210fdd3e1e2988f870a6945b64068022a2d703ac8b4c4b7095e2e128b3c7f9101a1df4505516593b2377631e8ddca2c7077c38c51618b4e1a6a8afc031005e07bc08c8150a2bb004c008840506b537c61138df09ef3224431a8633068a0d0c23f85991ef1456e415882900ed45660878914a2af01cc0388846a2ab12742d084f4990f237446d8777035a321a8a9c4070812392c03b858311b545460b9869aa29f17547e1c6431f85453632486e91ca5452e0d083eaa2930f9c17383eca28f1c84450911f0ea145163a99143911a0db28a0c43f07c944fe2b084b8a27b2264759513b94fa006400b8a269c0f224433d867f091e1f5437c85651c0d44e644b86970d3a06b42bb80769707087c5c1513787f644d640c88bea2671c9c1a18890a25f00fc5c7912ea2631ce439d89dca25f1664896c1c516c944ae1bf8305070144a62ef84df0c69449e06d834506dd449602985309e97228c7a551238032006c0215037875a40da890c031006a18a288fc4a50c3d29be2688dea813f029404f850b14dd447645488daa2371be4474511986463f9288bc2250f4637c288ac5d70cf5444e06280f6a223198481e510f866e2212874c8ab21d144361fa83411a163c5447686bd0d7e2e3c1e590b7187206fc5b2510b83f20b4c15651098f362af2883c1fb04514416176833aa207203443347d387921f4c47551018d5e1ac47e750ff8c823eea87ec69f1a1543ee2ea8ab6a1e7144424984d4a1db42945b250e787de38b2868c49b219f169427750cb8e562452861c2251acd42f66b78b38985f30bc3f850bb81b2180a85cc22504e5028e05280a310d942de20c90b590a623aa60ec83b183942ce3988827006600d43be50a58552224284fc5d70682038c0b180c2a11300fc01d8634a107013c83fc27720fb09cc17d8322a0d71a0433c816302be1aa45c2505b896e203c819505787de11d2812c2050f1d402e32590b4a00b302c5854fd98ff2238a7eac0e91c293f0e07486029f7f222c3184fb19e2a3e9468b8fa78d72204c45e4fa58d760fe44604f818b7a19748068ff30e3a1aec7d24f7f897a3d4649e892a9e9f0c7c4374f279ca23fcc68b4f1587ee3b3e40a88be9d3f0b7c45f4da187ee22fa6a9c27504e60b5c1914d3f899e22b43ba4c7f901622fa628c4cf115a3fba605c7371152209c3d98f510fe12ede30f8b75892a2d362ba84d48fcf1bac6d447dba1ea189a0d9c7b318a100e603e8ac70072342c59683ad20ea2c4c7af86a50bce3a7c0d940df924624aa01cc07d158e2a4c52e8a1d165a0eb406f8b130072416c59b403980fa2d2c1378909007107a62ea8b12807301f45a580df00722cb45638b1321ce40841a0826f03d21a7c4668651173e2d2c4548a9314ba28743f38b4b11522d1439885d50bfe129472c472d94961fc2248c5bb0ade219a0f4cb4b158e2d243d488a90ca2439c81083ad1526297450e834109221cb45a287db01c607a43f3c5d5112217fc390872b0e52129448a8b3f0eea24ac3d9907e8fb722a46a9836e8e5b22a432883ad152a2a4c52e8a1d143e0d0439890f707de30341b6836f0aba08640719017212e1df4448848b094a13342ff906b160512465a488a9158e2a4c52e8a1d06821fe44138b45092203a407181e90baa22443958729122224544ac892b0b761c3638f81b903c907a62fb8de903d112465a28b491526297450e837104322dd425284910c02405c2588b03204a2cfa248c70f2046219c2ce884f0dda2d9201cc07d04de242401c442796be134a134c729112107a635985f712562244086c729122900e65a48b2d158e2c4c01c8aaf11521d0c32890e720420eb454a8a9314ba287450f83411b0e03fc1818f4f0d3e1acc4ac892b021a2d14413873121ee0fbc606846306da31fc10c8b03099a1df2086c93d1b0e17541a088910e521cac48a80e3021a180c7d884ba807322a43a1865121ce40841d68a9314ba28741a080e920ae0dc41f78b751212)))) (q (q (ReplayFast.packedGroup 6 0x415481d8b651c5e475440891ab01d6345a8efc015002600444748e3f04de008c44c88a313ca277c01a80330ff2219c2c78b6523aa282c3bd91dda39627ec8edc5bd140d45762eb8ceaa27b459c1bb915d002a004c008826f0046229444c89e513be373447189ff0ff2281c89e91d516ca476642886ef11d144f68b3889911c61fe400a8013002238fc1378023114600d40198a0b209e1dec43385bd227a276a8eac5db1c7e0cf44ef802523b5473e00a80130022459c137802311461b7c5d38a1f1ade27748ea91d9119a473a8ecd16706ee004c00a801122ba1b7c1378023174e287c6b789dd0bb638fc19e88a5113227944ef80251b9a27fc47190f70ff2282c8ec841d083e23a44288b6523b70aa44488753043e417a8ecc6df174e23b450f51d58dbe2e9c50f88ed002a004c00891670dbe09bc0118ba7143e35bc4ee91d5104e282c3fc85db1c7e0cf44f289df004a107420f91d910a22d946f682a911221d4c3a88483043e24528eccba71836287a8ebc3b91eb5475600a801300221b7c1378023174e287c6b789dd22ce226445188db239f473c3f751d387ae0b128e7c01500de473a8e8c15113d5473e2d386850aad2e9e7898ba7120a459e00a8013002228ac8b38a06a39b1bf4614519f821204c28cdc32d0631459e8b3919f1179176e00a80130022176c517835113ee281c8cd8a2b233e342a8cdc89f239a24148cd51cd8022005400985db145e0d444fb8a1f00fa275c00880150026176c51783b3140e38fc137802306a2228c036802f0066094414e82970f6a1eec18d832d141627ec16285bd10de1fe43fd87f113b9346e68d89c0a2eb093421883928bb70e940878a07113e0cf48db85db06fe10442f086330dbe1bac8ba51cb802a004c008913d8f66275a71fc0150026004413780231132228c3cc879b1c7d176e8e689ff0bb646dc319833d06fe44f48e58a1ea39b00540098011114a226401a80311c6e189c34f8a07239a28ac36689c10bca1b8431d8632a39b459c45e51cb8822227c751513da27a281a8b3c0150026004413780231132228c01a803322cd44f61d288e504de242c8db8015002600444528899006a00c489e8a330c4e462436689c10bca47260878632a27b46dc00a801300220ddc472826f121645740118899114600d401985db01c6180c300869f0d422704471913d0ff2413c505877b21ee1e6450988670e1e35ba89ec74304de01bc036837711ca242c8ae88990d3e238c42185db002a004c008833d114a17f408780c306fe057420884170d36270c3f583e884df0054009801104de44f44848a2aa38f1ee43c751a38e4a22428c3cedb16c944f6503919f118244f41fa89f6a27b44f450f919f236e22f446082e1230e282c40b91a30de2415419e89e513be00941a889f3074a3b848e2cb8f23872d948dfc41d1db623aa8d1d05511d223b44f289df004a239c1848e5123461c628dbc015002600444528899006a00c431d8651236d46f62a9809aa36f189451951b185821fc28cfc8a51132462e00a801300221a7c35a8dcd146544f6483826ea0c3229444c80350062005400980110bba17544e08a330d9a189a2facfc1142509be137919f143d09be8c5826f073e00540098011067a229444c88a313ca277c01a8025006644f46e689ff236228ac8df877d141617d44f783b913b244dc0748ed306e246f410f86bd20c117d6505839f067a1e8c2fa88910bf246dc1cf833d11761d2c1b645f9a35a22f22fac7a3067a17d445e88c11032205c8e1874f0bf20dc28e1c88b13ca277c01286050eaa064c8e145f5911627944ef80250d7a1afc2fa87510eaa20648e1c21d1a6d47062fa8890a37f005400980111132228c01a8033237e282c3bd87b113ad46fe00a8013002228ac1cf87f9117e22f40cb86bd067a46f44e287a3236d46f61cf89e513be0054009802500220ee44ec913701d2345c1b8821f202246ee44891b98e9a180a8dbc33d236b40cc11291b38bfa0dc28d8c899227a0054009801104de236c46f87f9106220848ae8a0b14260ecc88b89c4a27b44f48c5c8a5113200d4018863b0c4a19044ff513d8d3e00540098011067a44f44ff91871416462c51591af917a17548d6c8910e9217fa8d5c3710e9e18128c5c01500260044137839f227a27fc19e8899235623741f7915d076a462a8d5c69f230e282c19e88212353284c3918d0ea34f078c38f51879132228c01a801500260044019877d0ff220c445e8a2a9c7f38fc505513d802a004c008826f067a461c51586cd23122704474913d209e208450991a58e463f2a89ec8e5073e226446e913d22ba27dc1d990c4a30f226434f88a3006a00cc45e88c10ff20b843be8a0b102e464c8d2918711d1469634f89e513be00944738309140e1c6482a8e51234706dc5c851a18bba19e28c9c8ed230f1bac503426f802a004c00888a51132228c4f28035006200940199193146638dc313869f233e287c8c3826f145622f44608d0b0ff20b841f783fd13861df41a88a0b13e6200c40b83a513ba2e3c8d083dd0fe1468634f863b13ca277c00a8013002211cc18d8339138a281c1129055190209c41208b6484df004c00a8011232628cc8cf8a1f113200d401888a50c4e1a7c71b863b2312281c47687190822077c23c84750672101413789f6a33f3c4c5d3519d9f96) (ReplayFast.packedGroup 6 0x462e37288ed0cf610446e6c15d07cd176e4558015002600442e98dcd0d9a176a8c2c65f074a0cfc4f2802501d233641b882dd2242461435b86b318c1461664082dd20aa0c2c48f898322ca078c1ff51658e3e04dc2de8050861727944ef8025202238bc0fb81f9083a1e2c76d830aa24303a432c89e5004a33ac30181970ada31861ff891b130d316e00a801300220ee48b28023140e423c20289f3074a0cfc137806d00d600c40178033224205440ab81df03de18ec630831b08b20cb423783e707ca0b1c04d8bd302fe154c505879b230a0a744eb87bb0e6e27ec3f785bd18b5461618d8035005e00540098011050a098c39b87ef0ff221bc2d685bd13b613ac2974c61802a004c00891650046281c847840513e609bc036806b005e01bc0198297054208ec1be841107ce0f940bf8313058e026c13185530f761e244fd85d118c216aa8b2d08f080a00bc00980330672461464a82970f7210ac1314c9592123252890d08f080a27cc1d2833f04de004407f837f08220f9c0e88124a11f27cc22a8a1f13ee32345034f1b8772461271fc7b51971334635e88bc8bf718ec01a8031002a004c008869f0bf628cc461d121112e18822fac0150026004435a918b0bce28ca22ac9f300da00540098011211e115451585f5082210bc21b8439058a026c008801500261c044e085dd1dfe169c4fb86df07ea33444ee88c30fe533461a389e513be00946684ba787ea34ea2fac0110026005422a8a2b211e1b7c4f985f5112623ec4838a0700462e9c33587030e023c6c04d8e3f04de279400a8013004a00448b28a33115a282c406879b1b5e22fc35c86bb07de0fec1f28d1705460b046678a131e5a1c8c3f28bd9233b165c8c1c4810a7d4596018802f002a004c008918308d2118c0a89164a3071ad413783e50582335c5094e3f8022004c00a8a2b13ee38fc83a89fe9c7f22b45058d1b87ea39da5d3ca070022004c00a8a2b00d63d8c77f8ba713ee41d46d78e3e974f09bc30345f58022004c00a84551456423c137806b236e270c2fa8f631dfe181e68683e68beb423c0088013002a115451589f30bea23c45038907004646dc4e186070ba61b7c1378031005e1a4478d83e71dda11a423191d08c0f09bc00a80130022462c66b89dd18ee36bc50545f58022004c00a8ba68be31774776445593e6423c482801308aa225444988a9115623ec50589ff085e10dc21c833f0baa026c7a685f488ab27cc84780111e36241436f80150026346c2e9889d11f610dc21c809b0e0217c47809183006200bc8ce88df0c0e055c22a8152a33b00c4017844f0896054268dc9f31a36423a5d3cba711f5346e0098011002a0cfc482826f1a36229c47d8721086e10e404d87012339423e4f98015002600448478ba711f147ae44e88f8a11f004c0088015074a423c5d38900a10b1bb484251cf822218ca8dbca07002a004c00890751a1628cc34f8eff2313179c6e6508f802a004c00889051456281c19f89e5005e00940198411085e115c22d837d06fe27dc11d83f51a163e9414b83cb0d721a944e281bb211d459e65c8a0ea1df1c0c34a4fb38d2a270271fca0b115a28ca71bc79f2185346e00a801300222e9e45889d6969f10bc4f3c40507c9176e2ee89c084df2e9c1378a071a32287a137ca07236e004400a80131c6e28bc1a889f71c7e09bc011889f114627944ef85db075e0eb44f78ba7143e42dc5d288511c5e283c48f8251189601343cb87bb09ba3eca2edc9e70d3e281c00a8013002238dc517835113ee459c137802311462e9c50f80390bb628cc5079189189636a43dd89da93cf473c44c88a51b9a27fc5038011002a004c71b8a2f06a227dc1378023113e228c4f289df1a360eb44f78ba7143e2e944f38851141e094462587970f76137487789fa93cf346c5d38a1f1836279c035806d00de004400a80131c6e28bc1a891cf13d60e7c8af8b4f140e459c4528ddf0d2e287c6fc89c09a37346c5d38a1ea3cb03fc6c44d1ba39e27ac44c88a51b9a27fc50380150026004471b8a2f06a227dc4f3806d00d601bc4728039076e457c5a785db1bf2346c47445db802200540098e37145e0d444fb8a07174a09bc01190b711ca00e44518851141e176c62591e51415473e44c88a51b9a27fc50380150026004471b8a2f06a227dc8b3833d075e03a468e837106de0fbc16e88e311be241450f91cf174b106c5d251cf802200540098e37145e0d444fb826f0046281c85b87f922ce38fc4ef80251fce219c42885db209d464e1d78cd89f673ecc4fd4c5790a2315a789c78b10d938de8e78e371e26464c50f51e98dd61c62789d167113e241478988fca3cf19046ab51e5802a004c00891e38f6a275a8f0c5670ad235c28efc1970326355a89ec6e10e2d418607586009c6f38dc50f91cf113e104448045db93ca277c5b28e2f0bb538de00a80130022459c1378023114a226420e841f227a1a7c8ef8a331c6e462431d8a071b52276c33189d920c235da8efc015002600441d2916704de008c44c88a313ca277c01a803323be21445b28e2f0bb64756505904f0ef9176e00a80130022176c1378023067a27944ef802523aa0aa4408880f1122345c82f80eb043e0dc28efd13d0d3e00540098011074a38fc1378023067a226445189e513be00d4012803323be1df45058a07236e)) (q (ReplayFast.packedGroup 6 0x1b47b18901143e00e44e183e5117e28ac8599095058e219c17c91eca3b7283c019803519721ecc4fd8015002600443d8872f0efa0c2c45a8e3f19e609bc03683ef23b627748598a2b07ea270c2148c7707ca0f9c160833b23ee3d8c480890a9ec701ac00886911ec547e60e8811ea3ef0fbc185806b08ee11cc0e491f5876a07ca8edc013002200543fc8023061622d4036806f0f9e21148fa91db10cd47d6185884b143e47ce21a91f1920a23ea8cbd0b3232d47be4839198a3db0c2c1bb89e513be23ac62188e9038a320a71fc015002600444eb8035006638fa832c73120c9477625a8cd51116180a8eac6b51181472e35588c0a35b175c3558600a31316f4436518788820f928c2c8b112013bfe1f78efea2cf0b041f6512f92ce08a2867c3130fe1425601a803323a9423e160844107d941e61109094a09f1bf427086309f672ffc1214eff87ce270a703c7251229230e01a8031118527ce3708eec8cef212c5ec45db84b61e5a22ac8031e590c2e84789f308aa287c00a801300220c2c4e285db141619dc5158e07112a224c44b88ad1dfe1e643d487ad142e276c5078033006a1de440f908f08aa09bc0358015002601bc008878d0f1e13ac12d8559012a10ac189870b07da1b7434a817e9dff0054009801113ae00cc4f98455143e423c00a801300220c2c4e285db141600d433b8a2b1c0e225c45689ff1f661de419f83a518b6224c44a89e513be00943d887b3004627ec7678655209e23ac4748411083a41e435a86bd0d7e44bc77f8b8f11762d941b78c430bfa141283ccecf04de27944ef80150026009400888bd19ae230440989dd07de0ff41f383e5171e0b045b285890df2026c0bc89c0a09f115450f908f002a004c008884b13ba1fbc3f882c104b6433c3cb4fb3867e0e9462d89e513be0054009802500221fe445e88bf0d3e1ad435e86ab0d7e0fec68b89c11dfe285c40f8a131f663b6c80ec8551c5d3ece4f289df002a01bc47588e9083a1b7c71786950b12156277fc9e5004a2e3c4d98c5b1dfe219c8c28c430b7d3bfe4f289df230d381e1d2833f13ca277c01a801500260094008803318b6283c65c872f0f661ec43be89fb00461fe476788bd117e1a7c1fe918510a23b6c5b28b8f0d5e1af44e09189146533ce01a80330f32459a33bc33f002a004c00889c50bb6381c50588a9080a19dc3fc8eff11b919de50588a9080a33cc33b8eff92123bfa33bc67711213bfe01a80330ef21df439791cb0f9519de2e98a0b002a004c0088827209e233450987df11d214dc33b86df1f6533ce50588a904de2f4c46e8a13209e1f8447582a319e5381e50588a9006a0054009801100661c843be877b0ff220c482787990046477443345db877a005400980110bb628ac2028e07136e260c4ab82250f460e9419f837106da064c1ff806105b20b8413b919120661c9462d8a071dfe3d8425a865b0a06079438f871d0dca1b1a77fc995123e013c07484b89c0f00440098015145608943d183a5067e27944ef802506e20db462d8e072322222c3938725171602cc07180b1146644ac8e88a071c5e27043728ea791d2165c3404e07832600440098015145627944ef80250ff20b841ff8989125e203c2b78a170eaa2424393872511ba2e2c45580e313fd176e11287a3074a0cfc1de89e5004a44dc1b8836d07fa17d45c78d17125625f44a7893d18b6176c07480db02ca3a9c44591910eaa203424184b91ec21e2c1914c5b883e0dfc0e188ec8beb205c819856d1179176e1d28225067e1e8c1b683fd06e20ef44a785db0bea17ee05981648beb0e9489b8025067e0db41fe89e5117a205c4958943002a004c008880313ba1fe41f7837104de277c01a8031140e17d451980ed016e02c44488e0706fe44ac39089c1082241e43f785e707ce18ec34686208beb194480e91ac8bb70e94112833f0f460db41fe8371226e27944ef80250bf622ec8c890330e4e1c942b68b8b016244ac8558a06861727cc22a8a1f13ca277c00a8013004a004418585db18b627ec5038eff0d6a1ae435d865b0bea28cc4568a0b226e32048f690ab083a30d28f6ca070026004400a8eff0bea1ad4519869f006a00c444b8621024e19a2753c33f13be009444891330e4a2e2c0808ea6a3c70f9418982c6a30f21448c34ecf87f63b3a8e2c41f020a0dfa8d4c4b30ad214128c2c7a713ca277c01288e911d6219c0e2841d0b6616e45c84f1b8f76275a62dc69f074a0cfc01a8031002a004c0088a071dfe1ad42fa8a33112a225c310863b0cc6276450786eb02121eec47488ed125324a41c045db8616115450f89f3140e316c00a80130022176c32d865f13b627ac3e18f1a8bb7316c1d2833f13ca277c01288c1117a3b84640905507f61fe42ed8a0b102e471262dc035002a004c0088033004636bc50588bd0ff2478c3bc45db806a00cc3df8778861709944f983a5067e423c1de8455143e005400980111456101462d89d90bb6285c4848339230a27fc32c80e923521a7c5038cd90c0218141b88c8120aa0b74185898313620ffc02f818f0e3e04dc28185c0a353237c47088a9104246a45055185802a004c00888ab23a2237c4e0869f140e197c37288ed0e3210447f845db8022004c00a8a2b077a281c8c28a330bb647444e086e51dd94746455803500621b348dbc5e70c4d) (q (ReplayFast.packedGroup 6 0x444e28035141601b4011879f0066203401884f7212a27940128daf117e065c89b85f5232240cc031888d0e4a26748da84b880db0054009801100da2712461d0cf04b901b642e8033212a0c2c13780150026004403689c308520e5411d8a07006a282c3d189e5004a08942fa91371dc209c4497898106460bfc17e88ea80db00cc01a8a0b212a37ca019c015002600440368a2a805f0c2c01780150026004401991ec80db01b48f9830a80db281c0098011002a0c2c1378a1f19e60e5c07f91791caa27048e88a32806300d4505830b006200bc00a8013002227ec461879900da27fc25a8d71140e19944f786b513d628ac0ab80ff23ca39548be49ef806a282c25a89e513be009407491dd0c0a180c2b886b7111645fc5f241cb88ea11c443d890a80db0c2c137806d01fe33cc1cb406d80da281c185915f002a004c00889fb04de072c50f8435072a374c4e089ef06161c0404d8259141d27be1858607886a24020e5d129024e17cc84a8035141627944ef8015002600940089179138247445159137140e1bac77086331e4e3fcc48d888f0bc22e2c4a2821f186d01b600a80130022230c185826f13b2431485980ff023e3c7c1c681d1039601b451b8a2b1202287c8bc89c119961a7c303406d8026004400a9095006a282c185806d00d627dc87e8a1f1bbe28ac2078df308e20a144f750fd802a004c00891791382474466590fd145545e62ee91daa167005400980110be6425401a8a0b061609bc4f28025184a0e5c4fb8411086a347450f8c27138230d48e88a2b226e0fd446090b31e094316185826f00223e861ca83990866047a509c2251c2a22345f248c3861600bc00a8013002200cc8fd89fb1186425401a8a0b0f4200540098011044a481c7d084b314261d4c507872322f2277489b9209104228aa509c0351416089413289fb0f420c2c1378015002600443fc920b1426200c5158909218a0e5411d827106362202862c30b085210d44fb90c5143d482e0088015002600d450589fb0f42275c904c0150e6e32143c7823b04e20c6c7265179806a282c4f289df002a004c012801111162234393872306da0dc450789dd0326321468b84dd171602c431a4fa1806a282c11280150026004481987550ff21c843918a0f13ba32143c784dd0476141413885ad0636220a461c265212a00d450587a1002a004c008802322f228cc11290c311861fe4407880d102228ac45591d11f42481e25487250ea93e8600880150026270451589df004a481c904837106ea223c1a283430312065c33d867f122a16547d05209861601ac00a80130022064c0728e2d13d6270c8af817f146d481e4f280251a2e246c4c3920524020db2902c9df004a0d14901c343171548060088013002a28ac1f783ff11ba241401c48c3802a004c008803514161e84011909522f228cc112826513ca00943ac8753095212cc507888d0e4e0db41b88193118628ac8e889c12402345c16c82770a0621ba900c035141608943a9888d06e21c9c4ef80251716281c37090b09187064c1f7801300220054011803514160c2c13789e513be01b401283f5226e36bc4e18d170d3e10a46128b8b11860e5406d825913d60cec0a08470a2f300d450587a1096a40cc01a8a0b096a20441128be51116180c07180eb22f147fe2d6852ea3fb22d44eb51fb93de47b614e825113ad476e37a8632a21b223c67250b3902e1b0a84ac015002600444eb839f075a27bc185826f1cb633ce6798a069dff1ad46b84cf38616104421a8c35143d01be2ea8634806b01bc45689ff0c8242cc00a8013002201bc4548a2b115a27fc137806b19e6025c01a89c102fe1aac6858eff118100d60378015002600444548a2b115a27fc01a91db117900d6037889519e6026401a85531c7f1fe43f74035a1660054009801100de22a45158035004601b450982c70ffa38fa679d1ed00260054008910d216601bc4548a2b115a27fc449830b04de342c46089c307de33cc1f38313013639040bc9094a3ef1c0448051ed80de22b44ff8011002600544548a2b23b71ad45035197836e06e4476510d802a004c00889d700de224c859830b04de0e7407f88ad13fe22542ea8641191f323c31a50b388220054009801100de22a45158035004622b44ff830b13ca277c01284350852287c88689f6806b00540098011006a275a84ac9d9138203a48d64f63887e240201ac0130022005403788a9145600cc01a87b10ef21fe41858f6308523c144fb4f63806600d43d88779103e0044009801500de22a45158033006a1de43fc8893112a0c2c036878f04b20b1c71fc8bf19e70044009801500de22a4515826f07de0fd41f289c298ab0c5c12e406f802a004c0088c5500de0c2c6798435143d33ce00a80130022283c0198035197242cc509806f08221ec4764802280df0054009801118aa283c03789f7061622d471f91f1007101be03780350066283c3978cb90f660c2c45a826f00da005400983ed19e60b1c04c831309de1e5a679c015002600448598c559456476c01a8033141e1cbc62a406fa3b600d40198a0f0e5e1df43fc8cb90f620c2c45a80150026004471f826f114e3d8c6798901212a465c036806f080a211284ac03913ed33ce0098011002a09bc01991db006a283c397877d0ff232e43d88023061622d471f8cf30e86) (ReplayFast.packedGroup 6 0x92c14d52358eaa22341b8523390521fba918c27908e148be19c8880a4031ed4900522d881a2df2915c7fb0fbd3bce4478ef29ae719546b94b4d96be2d3262ac39918aa0e5a914c2c30fe9489e18486eb1caa17540e086310b36334a912c91d13a9488e37588e90c62166c272522186ae0d64517521f88820b04480889b0fe142d617e90b4a43b22f4460881307f2345a90dc89f07ce0fb40d682e700ed48662018173035d40262c281ad00ed178e2f19008a42f066c0bf5215869a2242909c40711b93dee3408679037a062c7bd521191be236c2048c4ca41f1ee4906c24f0f1d351640b8d44a4170fd41fd842112e6345a904cff30e2e1c642d8818f172148164829031886e23ea7e3ca690032005c00d8a2e8b67219c81888691c1616cc7e352018f7221228eec65523b947f6016802b0eb147ee45a878f0f1a13a412b8046a3db018c4e5881aa3cb1d2c8a14c91882e32441be51618bce458466551db81a23c7a8e9ca630032006c00b89d8a3a316ec35989ea9f43229444e8fa0a2ab14d48aa85309bc70fbc20880ab014e1014225843514da29a47198e2d06fa0864112823b052e299a670cde319c146f623f903ea2a7022c044808d0ba6179c31886e11f5500460089152a273004489c51238022448a60ec0111839456e008915aa057004481550078022401a643c011190d0e6e008839a9f0700447c1458b8022162a658c01119613fae0088feaa04f00448134f5980223d627cbc0111f2d3d560088f549ed700447b5409180220242791c0111e453d4e0088f5294b7004452d408f8022023a021c01100853be60088ef881270044049404580220112023c011008d3bd60088ef492cb00444b24e4b8022392a420c011108139960088e649d4300447504be380222f8a664c011199131360088c4c9833004460c4cb5802232d2606c011181932de0088cb6973700445cd4bcf80222f3a5efc01117bd01de008807696fb00445be4b9980222e628dac5d51b2545fe4908050a2fb1eec542490d914a1a6c486869ca2bf126c249801f121a022404686df114a22642748a710e0e1a6c70e83d907be457c548917b920a237a8afc0ab015201944528899225a2a346d486b514ea189c30f80f7029a11c2896c90716fd44a60d681a107d1326644f8c98a243224445e8ee109061ae435a896ea1fb06a407b50e58b061352867c5790ab1431630f86272167198c07b50958cc6054a503c011113e228c5034f798aea155a78dc2e723a5369e0cf817c99e70b941624c378022281a5c9c6510c012e160d184769707069c0f94a1f874a369a50bc58f2259284e39b88b50f2d283e39b8a0b91621e5a503cef513ad27fe64689c293f70f3c4fbc1fd048527ae375871693cb12dc2578b8292272de4489862693bf1cdc3c849198c6a166431947a5844608745c2430b8baa180c112802f095e0dc41ba888d068a477c3a9891505c224aa17dc3b308523baa137c011008a010c19e833f068228bc4e188b31c4d00be10f834306e1009621a801587660e4a009c3411f8100460128015002600447804025861600bc01283b513d501ae39b91b0806b240c47d4025802a004c00887a51466009401a8a0b044e0c2c50788b5005e425400a801300220ecc4e287a32042270c0359137145501ae185842904de01ac00891d1080a28dc0bf81d103920e7411d827106360c7c872847681371bd46b740318f72312a012c011002a004c3d28a33006a282c1858a0f116a00bc84a89e513be00941d989c50f46089404d837506da38b4072888d111e270c3a987550ff215bc68b9205240e276c0188d3b101a277450b87370f6e1e3c11d8f79025609ca018c013002a004451584050061026e84a801500260044017830b006a282c1d989c50f4608943d28a33141e22d413789e5004a026c1b880e501b624642e9888b0ea61d542b78483171e24ac4be893d0972012c7b0827305f60c8c861880d13ba28ac39b89ef9156229a48cc01500260044017830b006a282c1d989c50f4627bc51588ab13ee1fe444880351416277c01287270e4a24644c4920093ef004400a8013145647444e080351416089418589e513be009481987530e4e1c9448c8915131224ac1ff856d0ac219fc33c83c10dbe309c8bd49efa12a00540098011005e0c2c01a8a0b076627143d18225141e27944ef80251be6270c21489ef0ea61c9c39285f5170927be0088015002600d45058df313860fbc13787f91176200c4ee83e707ca1cdc0ae82c10fde14dc33f89c102f246f204dc3ef212a00540098011005e0c2c01a8a0b076627143d182250f4a28cc50788b504de2794012888d111e0d043a9875513861fe42b78429006222ec406880307fa285c4ee83e707ca345c39b815d05824814903848113b619fc7a489c109d605e404d403180260054008826f145600c445588dd1382238c482869f143e462c50347a5806a282c017909506160054009801101d20ecc4e287a3044a0dc41ba888d111e0d043a9860105c222ec890406d8f4a284a019cb930a5900c600a8013002228ac8e889ff01d20dc41ba888f06824482017c30b002a004c00891fd061609bc0178a1f086a0e5c1ca830b086a0054009801113ae281c1858259120203fc00a80130022076404d87011ba62702017c031002a004c00880331e3600ba019c0150026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x175435a860101b2054c07f81250c66374c06880cd0dbe1a5c7d5462d877202a405380891c3d0de6320806e843b087413ac64714f909ce05580a704a20edc14f423d8f662fe210ec21d14e208f491e81c6847b04ac3cc8d2501fe2a1413987b514ce252c1bc87b1151a08745388a230152029c04e89e304ea0364058815314c6041c025923d185218b45ff8915047a03940748e2f1fca29d418f88ad249a18a468b84a50b7240f2316d23d0c5909d691e812b1a4a03fc54282730f6a299c4a587b1151a1d0c51189e31ade18b469989151272178405d8890847b0c7411e82749a670d0c878462d9a4a03fc542812b04e61ed4533862d129702a40538d7a8c5b08745388a85025609cc3d88a8d18520de43da8a670f323494511809d0c5a041c0258ded10a60c74477830504e918b653480ff0152029c53183b502b10de6542812b04e61ec454687b514ce349407f821d14e2288c05480a7013a278c0848111021e298c0a980d906f248f40e38c29084e2da21bcc3a706f1109e20e885311dd0de61a490f084e7349407f80a9014e2a0491e88ed084e223c13983790212490c53142739a4a109c31685df0bc2223c44585d3150a04ac3cc8a81139a48f410e8a7104e629d447688e9061207044a5859110a2141454684a50f7218849238a669297288c04e89e316ca37b4488894b043e402c3aa83af094a00bc06c8620884f2a14540923d043a109c5388d2511da23a418481c1144602744f1904f0c622d946f684dd09be345453488b50f2e09448998a67122a0eb411280b1068a0dc268aca2313c633ee087837b214909ce07f8272884f349407f821d14e22a14034889511421cbc39c8a81139a135430f8a7504e712d46be412b843a29c454280ad015601a40958721112a228439b872f0e722a2454089cd09aa48f430f8d6f14ea2a3467d8cd4825708745388a851a4a03fc91d80a9014e01940468427150227343d0923d025629d413984dd09de18c400f85e90926223c31080d901ee34540ac427381fe02a4053808b00d21e443c68893113a22d430f8a6909aa04240108a6304b60ee40ac412b81fe288c05480a7013a278c2ea84b50c6217fc30184dd09be03640ca90b102a6298c084812b14d2142c45a85690f2608ec1288a670f4a09ca213c21d14e22a146928a23013a278c6ae8a91248248f447688e90822070418484270ff222fc45e83ef032e34cc53a85d50d7a413c922cb6507f62e3a699c8ad1a6617a48484d33a47a023427787910f1a227445a862314d204246ec8a6314da03c475b89be884f48f405680ab011a220c5468d6f1512109c45687750eee132427787910f1a081444e88b5137e188c53480f11a65109e0348a750baa18c426e878d1126109c3ba52419aba2a4410e8a71015a02ac34f88bd0ff2220c9268a8c9abb3574413883115122a3491e8d6e9abb22a410e8a851a4a03fc91d808d0eea1ddc25282191afa29d426484ef2482036430d8d5ca483422c36d8623113a1e326bec0a9014e17546be8602a47702a4053923a9a4b34949278a749c3f056c0ac80c502493496692821d14e202b40558e1f0d3e1b6c366924d15222a3467d88bc9c3f349410e8a71150a48f431986370ba6222c44784dd11d223b470f924124a208ec7798a69116a09443c68a670e5e4912928cc530f2b226c3ca52418152029c044839f0c124904531801f1e32056445a81249c3f1e843d68a8114ce1cbc4568c4b0f22187c534823b099249041c04d25843a29c45428d250f622a3470f924f14ea22b4926861f247a174c319524f8baa493a70fce1f249f48f4319524d8d3e1f9c53e4e1fa47a2a1469285d514ea13242e9876b0ece1ec454687b50e5e08745388d6f15121fc470f862314fa492e34f8da89c3f299c06c8e1f14c649261d8804b0265387e47280f1007226fc1618a6c9a4b1e6410e8a8500d22a044e6923d11d218dc3198d8909ba174c445888f14ea491453387b9151a212c70f8a891a4a187c25284d51b322d7a692c8930f2e08ec1288d2514d1491654089cd248a1884923c0d91c2b0eb470a5245950212946ce523f916a229a10eca85144602b405389e309ee48fc540923d248a1e643dd87b714ce2a3492386370c6623a426e888b0bc2177c428852d09ca12944d08755043a2442923ca85247e49143dd8a670152029c07f92471af70e7c1d88d7aa48f03fc54287b7151a1eec5338799247a2a0451180a9014e02744f1924714c6054c06c924914d20444087924b237a23a4429885116ca00bc488524b81b2492a924c0a70152054c06c87bb14ce1e6405692490a5a1294925c2252469491e07f8a85247a2a0405680a70212041c0818a692492491c2965249916a1e242748c01185a0e72923c7b7151a1eec5338799094a23a4511809d13c6214c4288b6505523672922d23f247a2a045428a23015a02ac053809d13c614cc29a84dd0926129492086310c6e222c44785e10bbe03fc47488ed08220c240e0924514c6394c53488b518020e741288a670f461d443aa87f9043a220c4888a8d10a22d92922c0a9014e490e0a9815901b234561b882251a29490605580a9014e02241cf860914c605640ad80c5024a26fc12b829f075a299a91fca85015a029c3d98bf90a6629d426e85d50c6248f63758a7ca4770e7c0ac860914c548e60e08deca46f) (ReplayFast.packedGroup 6 0x65c49191649a8f288c04e878b1cc134ae2da885110cd349e19f827514c60ebc1b88227005e471453e865f144602744f1907312fa349c06e83210b6a21444364d27867e109c429878b10d221b438791aa9a2b0cfc1d787430f0a02ac053841108ae0df446f88e1047622ac3fc8a751b2e03a410c91dd053645f45384941880a19cc534833f015602a42388411175d19ce05580a9076610a4238427584ea19cc53a8a7d0dd617546c48c3511d230ac4a0837b03820c241a0926c9283175453e86eb1446027461a88e911221c8c68a92268ce709d453e874300ce08743318a710dd6071c6938673073e0e941d68a6914ce34ac4a081f5046e42b2695c0670bc242c484980c3150a03fc45a82511a920e641048236928319cc1d6839f14fa087437582750cc629c40e381271446278c5c58911123e013486d8941152230d451180ab0152027420890dd1a8e11c24a0ca7d013a278c89b8f268ce729f413a821d0dd6198c53881c71a4e17cc09389411a5619cc5344d2794fa1bac511809d13c6223c1a28343186a23a46158633122a0c2491c467394fa1bac4728743015602a433990ad14ce00e41128a6d06da10a469346739446019c4f18219046e0db41b881f5032619ca856cd49150934ae4a080ab0152029c19f90ad04320894533829704760df41c0841101fe34aa856c33f015602a40538a1f06e20fbc06c84711b9205424a0ca7d043a1bac13a866314e2071c2f98127144602744f183b9076a299c5348225067e287c1b88193216203b449f8941171608fc1be841d083e42b2942c74300ce1e643d18a6707724a146a8513587ee44d26dcc0ab014e1e643d18db8a52b12943a8499b8972266c4c04d3d8e861e1469e529381fa229a948c5710ad61c7a3c0c0fd0f321e8c3c05285a50a08da947cd1914f94a3612b8239042d4a2e2f38faa9cab18f472a52898d4a33b2943c8111a2d4a1605580a70542081414f528385420a7c1028236a50302240329281003a0b0c0be52818116019c4df817b058949fe41088da83ef07dc3a9527d90a621b293dc263052d49e619f836ea4ef05ec6655275811a01a42f385eb0bd2155c5ed89be8c5f18bc1b752738d621abc5c74efd89923bf2938c04b219149be16187f0a4db288c04e8c8291b3236408f526b91664662934c8ed24cf07043195265972e3b3c5c852638d7a12c42ff52618152029c032815b02b2031407d525f84a21e5a7c6c3971f1a0e4a92ec6411ae1496e3ba877d051e1f2a92cc679117a14dc71f52578bf212ea92ac20d07d92e5e4298b96a477041c37f8632a0d30ecc72d43c78b3a0f1a5d9c5ef176538762528774992f22f42528c969bff034c70e8357137d163e2c7859d10cd362e2aa86949adb214c5b24d158baa18c43198a23013a278c24588e911da214c42881c116ca0aa468a810320d133d621a841114d233be19f837c99b3189c5eac01f01ed28fe7758a848f03312c53340fd81fa29d491d8a810f0229c425a80691b5a28fc6c58bd515221e1444a872119b22a343a887f91212236a66cc0fd14ea48ec540878114e22a1439b8a890e4233ba3c0ca3f150a01a491d80fd1b5a02b405385350f0214b251fc069011a2a1439b87390ab22f54548923b0f0a29f466c86df19ea28fc6ff4cd9a4762a1451f8a8d0c7601a407e8dad14ea02b405386650baa1edc6b68630947f2a1439b923b147e2a02633c3af19b203a46335247820a078409a524183c21c6267bc0cd0d2d338624f84f481fb495407e4385873a0a1c1cb40fd95120e1407e84a524762a045ea8a910f0a2254390821d152a338467b8d991aa933de91d8a811a622a321c2c069247603f46bd84a515021c84292925515120e143ab87f924762a0405680ab1a6233da07ec89517aa2a4491d87851142189c540861f24aa03f236dc6cd0db5384e05680a7099e14ba6dece4314e92f565ea8a850e5e27326d8c17b07d52f5653e8647117248ec540924100d22284923889517aa29d430f923b1af62a0425287210eaa1d444068803151a2a2439b8e13044a36f25eaca7d0d6a2f5406c860117aa36c42f988a10116022404685d71f56350434b4bd597aa298c9238a7d112a22843118a750d6a19446744bd58152491c44a88a10c4629d4053815317aa491c53e811701a1491e91d924724ab1cdc5425253902e22f2928c6af117939a61fe8e6906e9493e511809d13c624ac68b891512d60d0c1578202a48f22e49238a810e422a241c2924d90061d4a923ca81248302b405587990f362a345429241110536c6044808d1b621c2a921c8a311360ecc1cb4db1917236c4542924180ce01a439b872f108d43c607886689b6343c46d88a8d120e02b40558884a47b26cc2e04db19142225491e861f14ea36c435a8a7ca47b48f445088950cca19a431380f117a936c666b8a890e6236c291ed23d24762a0291ec63b0dbe1c843cd880d0ea246f445e8a7d0ada13dc04e89e30d6a1aec25c899d226e018a878c499094a1c84034923b1502135491e8a8d21e21e643e18d9d14cd48f625287210f36371a91dc72f150943c605680ab1105429635588bca0171ad466b4dad8932136267ac8a119e935f60bd869a9af7126426a4d5d815602a46834d2589324392614c479085e103a4a5c33f068236b453449399d6e096a068c6470152029c0458089011a)) (q (ReplayFast.packedGroup 6 0x1b7c6df80d6826b04c44558a91010a2a54458874301fa022c033808d00d21e347a48a0f0f762a3475e8849101a155c3f892811fa2083412d88bf07de3122098c8ab1522225c53e80fd0116022404684c109d2128c2aa85371f561b842ee86a50cf104160128a710e8627340938065020a007c2f484c101ee189a082c085152a0094538810111621d0c07e8089011a01a40828ba30bce17ac2ab8707137e1fdc47c820d04ea241475e4105867a30047568a68804b04040428a9511620094715890519ea23ea012c02515121d0c27b8105026a1f341328a8d1522203453e85bd0f4234c443384b3109e04c443740258e8613dc08281350f9a2a34548880d14fa16f43d08127010a2a540128a6910ce21bc17f8222804b02241288435004a41a4067811e84471f3c0828a8d101a29f42de87a1020202141d4822314fa1974284859b248e349a111c3a90f9e29f42de865d1a46347a09ac105151a2a44406874300ce01a44248a7d0b7a1e8432e84f7010a2a5445880fd011a219c43782ff0f1a13742848505009612cc0988d2f151104c653e809d13c6250467682d70d762e32082c085152a241c3d08101015a02ac44387b914ce0ec402590b88203021454a88b101fa08ec08087990f1d04060428a9511b229a41d48a7d129629c432e823b116203f43cb878f09ba04c43dc8a67047e090402585090a0e16c42db84a90202088c09a4101944602744f1810502022da2111ca7d0cba012c0428a23013a278c0f081e316ca021c5c789111322088c080834b1ec204cc1bf82d905a202cc1e68424860f454c53e4131847603f40428a9511621e3c53e894b14e21d0c54685bd0f9a09940988a890ff62504433886f03ee0b5c1838243128e34f64bd83208263252c11d80fd010a2a544588797011a04c43fc8d2f8fde34a624d84ee8263021454a87cf129629c453e8a8d0b7a08ec07e88b10f2e137446c8a6910ce0c1c09881e1229a349a0fbc72703ed349e511809d1a2904c60428a7d129629c432e88d914d22a342de823b01fa2a54458879709ba0ea428487cf10ce0c1c6918505096602744f1871d0e3e04c436f858f032a23e4480885b120a10bc4e78a9114da36845c74d2394fa288c04e8105025a1c742c78d15a44a216a651c085152a1d0c4e6890516fe378c46f4c9f8ff6219a46cc743139a0ebc64f88d906a2328c53648d9993e08ec0428a95116210d41ca83af0e8627340938ca314da23642318b7e91b3021454a843511620e7404488d8994708940428a95068237cc7168fd515220fbc53a88ab22f5327e11d87430156029c0338a67193e0d4c11b8d2e993f299c11d8085152a22c4647c4351979252e11d894b14d227ee53e80fd010a2a5413a865f1162323c27489fb180203fc21a839c991f03f40428a3f94162a524fdc743139a021454a88b114fa03f4045808900ce023403484dd09d2300431b8dd31a461b7c7d585d30baa29d445386970d2a22ac2ac884925021fc24a5c109010a2a541d480fd047622c453e894b111e197c647494b84760dfc20880fd010a2a544588a7d0cbe24043cb86df09ba394a4a0c79b1acd09d64588c9e810b1d0c05580a700ce02143cc87a31b724a145338a8514d2298c304833f04ea0db41f7810906fe0e042088417047629b414d823713c20d5c1f24275810a4a145318db914d21e8c53387990156029c10c8d51053608ec0848d28810b02744f1827514c60ebc0428a67044a2504445888f23221d541b683711b2e0b842b7848307de039453a8063125e34f44ce8981152212e4406804b20fa3d824a0ca85010a299c1128a7d144602744f1894115223b8489b85f5226624ac4a5888d068a464448a880d240e2a346518a709297278c04e8a7d04ea298c1d78941152244dc770808514ce17d44959133044a288c1b8889101b6381a4a0c743139a29f44728085007229b4533822504ea298c1d7865f1446278c202894106e2365c06c80db14ea34f45bc88ab232240d431487250552268433484f72445250653e88e5010a00e4536840514ce089413a8a63144602ac054809d13c622344a58345068646443aa84771a7a15bc4848a75151a12bc672881117161adc68b408594fa02144a0827514c60ebc68e8ba506820994511809d150a28fc53484171bb22ddc1bf8c3d0dca3b6c5b28ded12a22ffc86689fa947f29f40428941174a0d0413a8a63075e1d0c51180ab014e027403389e3076633146a487bb0f72086411b8a71151a0dc490381f5216e036c5b4494194fa02ac05386ef1bb223a45428a6910a233143dc8a8c810b09d45318a7d0cbe02744f18a6d12822a447709137147e020c04286ef1872415447486b90b3624bc4c88e53084128fe53e827514c6250454891371dc202744f18d27102e2e3c68a8a69076610a451f4d15875e288c04e8d149a4f29f477083af144602744f188bf117a0fbc35c8673171e29a468ac33f238a470a4a0c26504ea298c1d78a7d0e8602ac054806700d21e14202867314d20cfc8e289411a2a11dc4848a8d1a4e036407480db14ea22ac69e8b791a56210c7b488691a8e41ce11382d906d93da619f827514c60ebc8e28a23013a278c76d927516ca189c15492949a4f0cfc13a8a63075e471453e865f144602744f1837106de089c6938a751a7a34ac6a3886910de3b6c7b48ded031e) (ReplayFast.packedGroup 6 0x240422b926099b7009454087f9104e336a67ac8b306a210fc1ca4ce9803a03da673c02515021fe44188cdb820a2a4264cca7d23b2288c04e89e31ca21c744748b8f232e35b262cca7d0ca22e7c0828a9119d2390c5318cdb151a326462c8a94993312942f98025150222a453e80fd1446019c4f189eb23a21bac2de8d6f237a2a2425d8827132a1df464c8b8b03ea08ca66ec7b31509336e53e8e43094a009454088a901fa20c466d87749933009454080fd0eea1df43e0828f0cca498262cca7d0ca2355c0758e4319d2298c2ea8b9f004a2a044548a23015602a404e89e3120a2f1453683411122121462c83ef07e22f4c46e847b08ee2a2441883b9076a10443958a8d14ce29a461e837f1222090408890c7060531662428341094a009454088a901fa288c04e89e306da08643bd8a850f6a1ecc5338a710962425a5e2c905080a3572316c7ab2005142607f8e5484e7009454080ab014e1ed46624105820a33fc53a423d8c4e133c3348622820b2a140828025150222b407e87b5047a14244588b5b18b2007c26485e9121a229c31686250cd209cc5e2835a8c5b009454087b500ca03dc30882730c5924360128a8101fa1ed4456877b0432187c313866901b209cc4868a6898b31424458823d020a009454087b501fa0234614c4ef0f192d6e0128a810f6a02ac053822d246d18262778b5a8a13142454a823d020a009454087b5015602a405380890c120874334827314d204941dc82a102a2086406c890d874a3052304c089011a1c2c45e8a7d01160224046869f0d4a49dc7d5423d820a009454087b5115a29f407e809d13c608f42678e130c76198c3bd84dd09d2298c10c822d0c1226fc2f58e6917d229b41ac85b7152a1bac45e8d19186a22fc31b8e530d720c240e0920a820b009454088ad14fa03f40458089011a01a453381050f322a143d687a914e22a346d98e1318b218ec26e84e90ab222f48a9869f0d4a3eac34a869b1b7637fc2dbc8b1114d04160828a84826b0b7416c8270820b009454088ad117203f403380690b6e04d40828c2918020d4c6d584c9121a08cc7f785550efa1ec44224135826a22f2614c8b52525041653e808b0112023408245b78b6e22f24e6c38103820df24a5c20f04b516de45f83ef026a16dc54a88b101fa009454088ad114e1e141fa8a6c8f0b22c453e808b085e0d641ab8939120226fc8af8c988b6f299c5348a7d1172288c05580a9013a278c47288bd190222fc35c86bb07de16dc546890b1a562e5c5b28b8f063e21bc3878d848b6f29f45348c81004a2a0462c8a89251e29f4511809d13c60b4642b87ae8447126c7a5410181fe02163238dd2804b021454a8101120a088c080802514c6021454a874314fa03f40458a9105a2217440685b7073e115c1dc83b508c6299c53482251be60cfc5368939150a27346d788b120660dc435a81351df6129406c862114e916de1688a91101a021454a80ab015216dc2178e968f0302c407645b785a22a4440685099e0a29b21a5c6630c450b465468085152a241c08042238202021454a879b120e2a32080c1010f321e6c16841018696021454a8ce7152200945318223077204045334223815602a40338065185211ea080c223010a2a546f98101117d0d2e0428a950e86288c04e89e30f0a0d2c546850914e2339c3c08a67044a16dc53a905b129629a419f8a1f06e20fbc07180eb11c235743fc8a6d0eb21d4c1f884af22ed252e0128a63010a2a541da8cdc8b6f1e0453387430f0a22ac46d88df0ff20fbc2db4781804a298c1dc8085152a339c3a187850f02252c0428cdd1529328e124839493f70944542494b81b2022c05580a700ca29a419f837106de08641f782a1052e237c3dd88ab04c6236600e80fa8f030234045808914fa1d0c3c2802514c602a40538e8b02b603fc31d866314ea361c6e986df1f561e0409285ef19ed1e060428df5152916de0428a9519ce08948a245098a1216dc542465d867e18ba2dbc085152a339c651450994fa196c1a58a8d0b7a1d0c3c28025010a2a54511809d13c622ac53a84b519ce142c28487f9102223841f791e517ca089410f804d123e248480890230bfd142625a80251446278c66a903323ba1c9c392804d01c63a421a5ca85010a2a5468080ab015a22143fc87b914ce35d45448723231d0b466898a8c844720346da8a8c826b29f40458089011a1ad4352928b14e900960128a848263241c8ca41059cea3eaa080ca6d07de3572012c085152a04c43e7810514ea03a453e8653004a29c408088b1024e1d0c1d781350f321eec3db8a67151a089482d923506ea365c13884af05b222344478341068a0c7430086b7249d04d607e80ad014e01a43c684e90cce136429a4131804a04c45384105804a29c40828131951204c44fd825114ce1e8c1128723015a02ac8618753151a1fe43db88828263040475c8a68820b00945388101020a22ac54883af026204d425282231a4229a2111c3af004a29c4511809d13c627ec12b878104a226fc53380af044a39a43aa8759226e1c9c392907a826b02340448105075e29f44558a911132225c0428a950cbe00945388101116202b4053813509ba348453489fb0f12094429a8a670c2e37cc1118a6d0e0e3d8a111c085152a22c407e878f0e86273412891fb14ce37cc536927702f6))) (q (q (ReplayFast.packedGroup 6 0x34160128017224534067618b070d562c52289c5130a32161a5c3c5d9043e2e1a679c2bd07c9339e2cf85730b993376666869d0d2a06842c086dc99b709341ca4c9d804a006400d8017145532463fc87ef1e2d31ee21b80a898cf014c1504c5980a60a7a044c0250111311e76188bc98030d1c6484bf991163e7a5e2c5d51f152a56132807c87570eac7ea45438e7a150a548c7cf1e612a361d18e2494c722b45314a89900e37c23cac025033a01da3c8c7950f2128a62ee8a28950b175c83543039f360c0a540c3fd241529f6132803894eb196463347a580561e924f2c02b13c929c6015901680fb239403e45438a8648ca537c0a11c3129b624c8efc94d328347ff4a678e4648aa531c83314dd1e7e3cf905a8c9f193c8074a3f8c8a436a511c48f1f09285e3d68f6093f722ac7da49e3814a285a46ac73b1ead1b6e39f92288ce70ecc8ba41b3915a06ca183c481227d09ce1a8914084030b54100411d8e663f5a082c3131fa103f63af8d2481a3081c67940ad8e6e44c2055c5310b4214d2054c0250032005c00d89d6814f3274046409d819a47e2046c025002e006c00c8ef481170094623408980323faa034cb111caa2d2a033c8b3114d019635b8600804b03445388025150229f407e806700d2019453387c1011229d445684cf17f2384c3318a230ef618ec26e8a6319ce336c10c83af151a2a2442286db138e0c1c54a8627120a036463d4089804a2a040688a7100ca299c3e080ab014e02241cf83a5053e27ec534408994fa009454080d114e2019453387c1020a2a4405688a90ca20234045808901fa02ac05480a7013a278c339869f0d421acc35b8fab04e629a419f811d04320a8414d87770ef60ee411d8cdb094a38a4531837d18ce03a420883ef05ba180c23b892f0ba624144c48695152a0ffc36f8f38823b29a419f80251502034453887c1015a2a3445485f301520dc41b68d9701b20fbc53188df21ee0ee4930890515123a2c54a884b023a23aa339c67314d209ce1398a848ce729f40128a8101a229c43e08105152222a432880fd0156029c339821905421dec1dc84a51bc2298a339c33f01a229c405580a9147e0dc41b68a6301b20fbc1dc8e8b1b9211c2082ca7d0ca2009454080d114e21f0405580a9014e041435a87f911aa19cc534833f14da298c1dc82a1053e086411d837101b226647454a6d804a2a040748d970c0a086425287788ce7342c5368d0d0ce5235653e86b51a1629b46868d0880cb33740328a91180229f408287f9144629d435a8265004a2a0446a8779094a390a46ac1050ff203f452587f111a928fe53e910d1b2d288e0688a71004a2a0407e8d3e80cb33741d6826501a229c40128a8101fa22a40568a8d147e29b401c890500ca133c36d877b11be08648734065875a099401c806519b62a243fc8905004a2a0445480fd14ea2f1446f83ef1c5a08643bd84a506820dbc07188d314fa288c04e89e31c86175435988910e52425a5e2c69f18b101960128a81115203f43ba806517f502b605680ab19ce24244444a3f978a2a5453e840519ba2a1451f8025150222a40688a7114fa03f466d90f70eea06cc34f84a51b7933760688a71004a33745404785915a133c3134065804a2a040688a71099e129403280690f0a1b7267fc4171879326635a8e42980304143fc80d114e2009454080fd0eea30042678a74980300945408a7d01fa041435a87f91c3a390a5adc3ef143d26fe1ab88a6921b1b940c2c6a50e2d03460c28a91121a2a544df8b5b01a22a325adca91015a02ac6b040d19522243454a89bf01a213dc07e808b00ce01a460087f116be2a1426986db16f2101453682c516b600e2600ca7d147f271c54449bf94fa1fe46738cdb151a2a242de87a7200124360128a81115229f432d80d1094a03f46ea878517f6339c3b38a8d0b7a141426e890d15091e1653e869f0db636f20c2c105030a1e1454689071b691e1608287f914fa196c06884a509ee009454080fd011a01a42de87fd0f4e2a2428284dd0fe21fbc5af84d30aae22b42f38a85004a2a0407e808b00ce22c45d18a0f0f1a084c78d8c011fa21ed43c2490d91621e3224ec0db06e1061653e81050cb6288c04e89e3152a3b840c28a8d0b7a204c40a87a723b2326468b86f11c5e087685a927c830b04143fc80251a0a2a02095ce290d29034653e80fd004a2a040c280d10eea339c5468cdb15122a1432284f7025608744e38a94843b019c03480fd004a2a043ba8ce719b6211436d877b116208744538209121a3fba10ec0fd011a17ac2f484ef137e08143c9412b94fa339c033806919b6211407e808b0112023453a86650baa04ac54a88b10f1a13742778631093a126c36f86e111f23ebc7d540d189ee009454088ad0cca009454088a9152229f44568a750d6a175403480650dba33ac5319261076a03420c2c02515022a143da87b1151a06143b4821d151203f4396421d94fa13dc07e8067011a08cc010820509de271c51f41858f322a140128a810f6a299c3d88a8d043a03f403380690efa1fe466d8a89108a29f42de8645144602741d688671096213c4268a9511622f144828a6d11f623e41a08411086a1b7c53481850e3a38941bf81b51c31087653e84f7004a2a0444988a9115a2a4453a86650d6a175410e8da919d62a5436f8a6311f2) (ReplayFast.packedGroup 6 0x2d04561911716654bf619982f6a5f34b6c8b083d516f2179c21784a50db61a5497c92cea5f742f479952f98dbe10443cc92f4a5ef191c59652f591da3cca977c787042d4b6e01084a509b2333426b80730db6149429392db112e174c97792f3880a238a977d2cf16a24bbc96f52f18492085a977c5ff0d6a4b7696e8b28a5db2d1c5a1894116694bae799875925d31bac59152db8db6007434d83d516a24b7c96d88b911c203ec22e845702b6438e61090e2a5b74b6c96752e7916e229a972c6b516454b6e96d92dea5c723b45a452e18e461d5296fcb09161a34c458752db9e2e2d4496d8eff25bb2c8c6988b26a5b733f459452d99c6e2ada871d0e3155234c455246438c862a7c3248b068c8718f43218aa2a5af4b542a2913d25954b5634a8699112e0f5447152d38ede1cd41ab802109a615d42bd86990b560f842788789042d4b4634a85e709b2135c2bd85110b554b3e5a392cd968634c459a52cb91c62de43b584d8a593102403b52c78af6134a61bcc37109602b44eb52c5873e0e941cc8fc6a5870b6436152c18ad21b0a95fc69f257e006c00b8d0b13854afe0d0807320d64afc217924ca57f01c444f81ad03420fac163807320d6104434f80170036226c45e88ed0ff21b7c3f78557144e01cc44e81730d2e39ac83552bd80ee15347a952bb83a2033409252b980e601d420752b78f7a34fa6c5c5ed1b154ad6209841516c94ace1fa8af0a49b006492652b1901a1d4a957c3390f720a7a956c4b51a6a2e1e5f28b9f0c0a2e1c2ff51f59736102c3698a37085205e423991f508ed4aae2f391611c521a6a939c72f049649ca954c72f0f1a1e5c3da825a97bb08b45ee52a78f2e1e4439787cca54b1cbc3da878e9f7b057c7de52a3862e096a950c90711f544fe397913ea53f0d541a98a069c4b22b439787b31c494a767708ecf20914a6e0ea835107da13f417382c69e4b2b145568b471e4a2caa94ccabb0f522ca294bc353011d4a4e4a78164a51f2fec46f840d18394a2e1da8392a50b015c14b5281843e2e2a93ec445088e006a93bc6251e0e03da09dc6270276187a5acc7bb09d22d62800c7bb200149d63fe8f04a4e71ed43c9526d87664842930c42907cd493e60688e0a49b005c00d8a24a48f259c4955239920e23fa91bc5550fdd48ce39d8739008548b6175833aa4571684277522995c22b3458582fb156d489e4568e24a03b215c80e5225876a309290dc43911f5484612888b50731482e355867ea3f347e434b51fb8bce332c8fcc69502e6153403b51c3949e04128cdc5ed232b17bc4eb4b67880e2d9a7d0cfa1049201128c7c251116a10d465e88a3189545f62228900a2f708b43bd5101a16e45ec880911b90a2446a880c41b1e2a4404717921ca2f742dc78a88ed18721bec7178b6524e6487215fc2bf003145de2088c12a2eb1eec27751658f2e1e3c3d984eea2bf095c12487caa2b730744715153880645062008076a27f1ecc053513d881244e62038076a263237c46d84091839448e2038e4aa0b7240c82d510d913a228448090db8b521e5a863c4290729334e4758c3919a5430e0bf807703a6101c860c2b707c942e61f08e90a15b03c41a5507d965e1e8c55f507b966a1e8c5624025804a48b2804c025201141ae012921aa0b700949084011804a004281ac025227130760128c1ca05700948ad5027804a40aa803c025200d321e0128c86873700941cd4f83804a3e0a2c5c0250b1532c60128cb0a02f00948134f59804a3d627cbc0251f2d3d560128f549ed700947b54f53804a3d4a00cc0250031005e01280168037009400d4e4b804a392a420c025108139960128e649d4300947504be3804a2f8a70bc0251c2d33260128cc8989b00946264c19804a306265ac025196930360128c0c996f009465b4b9b804a2e6a5e7c025179d2f7e0128bde80ab009402a4057804a015a03bc02500ed2df60128b7c973300945cc500f804a22641f283e7057605cc03b50038f6e400627587909fff2c7c6138b4a9fd7009404480170036006402387909faf20843f94fd5804a1b3c36580769fa31c8c9264fb585e208da7d7c0251c9621127cfc8a917293e2e72a86eb0baa191c35a8d19117a17fc30087191ca223b4460856f02520c2417090aa9f0b1bac2ea86470d6a3464770871919d641544769197061229ba7b4c6b519d93d8639c873b13893d5e0128b7d0fe13cc601285ed00ee2e6c2a486949e5f009400d90c09e3722d43c744fd83b613f2786c6cb0d353bf60128019002e006c4e14e978fde3a5c3f94ead804a3d4c3f988fb1d2f1cfc748c315058938ae01288311cce321a712c025099e42643ba877b1e0e161417980769c33169424d85569c2700842a882c69c0f05b434b4dff812a02642778df1803e047a684c1d11a1136ee0ed8dba9bc71ec43c74dd78caa1e846eb4de18f661e3a6eac4111875372644c817307d536f615d87f098b31f0c62c4dbb83a61a5a2fdc67f0cf206fc2fd4db983ae035a6dac59f21a536ce08a808e9b57093465e40bf817e05926d0c24b05393616102919b047135d617883e49adb23b447486790612165c6694d679132225412a82169abb1c8c7974d518aee15626a4c63d2279351e5738225156534be7868ab09a4f225c692c69d0d2a06840be4d2380e21b72689caed101a2b9a684c0cd02f9)) (q (ReplayFast.packedGroup 6 0x23cc986c73f268d23ce22788f306220c5418b80951ce6179c010801d082212943cc8e2925561a540ae817d260623d447b807309aa149428885230c4623544428895113238c410b8e3304321d5499c90e89ce7113c739930d0e6a1dbc9a6801902f2076c34c926f1c514d361ab8317264f0af410b530f8882110c00c530d9ce6113c0108411094a333426b86db0a224c340ed801901161104993930ea6832d0c3fd8b46a61f076c00c8441057a022c36d83570f324d049a6930f042d4d3644a88a111c64d2e1ea869aa69323b49a1cb37168a34c45a453418f32104436d92d2a64f0af436f83570f321cec10b8219262723b459b92e116894c3636d83570d321a540bc83e11142227400c808b261a085a739c021003a4c4c450875d09b233340398e730d294c4e2279313094a4d043b5876f0f6613349a18e29268e00640ed93470032074c34b8b510ba64d249959326a6934d1c21c8018a68f0c543f8534388224a349a186df03b6006421b934591da2cfa9a1c69902da00640458315042e229434a5341889e4c4c2888021094a136466692cd00e64a3400e801902fa1fbc34d889d261b235410c879926194cfe3208b12a627008426b84d30e6a1dbc0398575251b4a34966c1db03a61a62946c01d0032022c0be83150d36229410b48f3888e111400c444f894a113c98988f3259a1494267928d0e7e3a72946c097013211242f3801d0f3245840be930300e2066c311908b05922254449928d1c620d4c00e9315267a09241d98935023e0e6299ec07d15de2acc573931915d54a361a987bb25194cee01c8ae8a60706740be52cd812e113c04c88f308920d4c98985e7003a4b3439a876b0ede4cec99e85a70fde4c0a99ec5e71d6a179c04b809908921cd499d8353003a4c0e8b0817d00e20b24981533b86a648fa966c097089e4c4c010801d09aa01cc0be91609b3b1e646ea48f3a626179c2278099012e007420884a50f321c045bd869522c215142d2815d02fa01c40cf819b05922de447984cf259a38c46ce84351c664b3c99ccf1718de1d445734d9d9c6210443cc87c326722cd46ce8ac4a6734c1c5739323868231ba966c7990f6e1eec99192cd1e2e3c1499bcab320662b9a991cb4116662d1c5618803206523ce2f3802109aa1cd43b5876f26464cb420887cb11e60cf499acb3d18de2ba2479c8a7042e23cc143828508f54cb64588797041e229a991c7350f7e1ec498b889f1b354c5e453821711660982989c44f0132025c0108411094a4c5c39a876b0ede4c4c2a285530b4e134c29285270f661f043de932d17f64c8a999c15702b2068c07d5323803a10d40928261167a4c8c452889f0d2e23e46a0845702ae4c94998c5d516154cbe2ea8b0ea64b2d4458592db177a180a991c01d042e0b24038817d0d2e174c5a88b0b25b62c92990cb0f18422aaa989c44f262e025c04c932108924c943b7876b0e6a104425293130fde4c8c266932da5f24cae60688e2a6531754570532386a60084269915f26454c9e9809310a64b0d4c3b787350132008473787b304ae134c991c21700ea0b22989c097089e4c8498b876b0042007420884a50f7a32dc269807302fa1a6434d86df0ba62d449895321889e025c010801d0e024c740be807309a6144429185aaa5cb4b945845317889e026404b8ccd003a008426c807302fa4c7422484d70a2201d420884a5262e1a6c4508897113a3a5c6b592f911c64c7e22888daa63b1c0434c5317999a104425292d10d321a6c36f88970ba62d4465b9312a5a71b7c6eac8ed2629113e04c8357089e4b4c8b085e707c2375439a876b0ede1efc3d88217114e0e3c13053079c621d54548822515813756969916107aa2de498b85a70db61e64252844f260e375498a531b88ae114c4425317889e4b4c8b083d502e60f842f380210f321a542a2855309aa1edc98b53199006464298bc077094a0cdc98782f6a62b3ccc5a5530f84324c367188755165d4c1e2f380210f324b445bd854509aa1edc3e18e31094a4c1a969c44f094a4c3439a876b0f624c3c96986df196e2d441ab8411085222dc45385d3262723b4988cb4b16264b6c59652d3889e4c343de92d2a61f1ef438092d2a61b00842278ccd0f32129426b87b70f864c32980d30116794b4638092d0a61b1b6c984530b8eaa2cda984ce31260f2afc6ce8b2ea60b2b1c6ce8b36a607229c10b838f116d4c065268b251f0a2c2a97dcb4b0dd62caa96bc6eb1649451e5a486eb165138c67188b2e889f0d5c8a387350ed61dbc22791610bce133c26883e107aa05cc453821700ee1e1c17b83330f95113e8a3876f0ed610bc04b8411094a4b5c2d485a70db64bcc97c87b30cca1b7c39a835708221ed402c92fb113a1a443cb820d04ae0fac227844b080a387c9808b1115b645cc556530191da4b8a97dc357114e1a6c3c383e1042d4b5e8a3842f0042104425292d725a6144429187b30b56154c97cd2f9168e2d2c5a189c716554be697192eb986a2c92971cb2d19322c4a96dc6b50bfd451e21792db22c20f841ea92f90042151426a817300ee14942a98b7906ae1044252879925d61f1c11582f7050a085c96792e31e2e225497d8f33228e4ba2971cb4916521bac97152eb8f764bac5a38b43166a4bd671b8ac4a5d710443cc92f51e2e1e6479986eb25d62aec1128b22a5ff) (q (ReplayFast.packedGroup 6 0x4d1603a8e969afb333477b869b11421fba225cf6f1d2d04ae225876b02564bcc227844b02561d743b584111afa13242f392ab263e05ec1ef88a711ee30ee61d8a249afb113c225876f025635f49b18411085e10a49a286df18de4a349c685ed098e1a6c1f083d502e601dc17b833727394e364768a24a68b2ecc98f889d0bda4d7c02392a901514c7e5d9928d0d2935f604c831506224d5471489d90d3602441ea8173098e4e32637c0170b4e27662f78d7c8257112c3b5812b223a1144471412b98de10449d0812b0dbe4aca095c44b13b2113c6379363274204ac208931f0dbe4d14208939f8f6a4e4298fc411273e1dac2f3875d116a4c7a9c8d33500722bac5778aed10964e429d0c44b13b231bc20887b127424d449b1812b825611229d0cc6f08961efc20893a10dbe23b49ae53a1889e10c4166844b13b213442f3876f0d2a4aac714859f251a05c403b910f066e114417b539f967e2ce459e8ae906820fd43e98f0497ef230435a8bf6a71701f457449d998de4d8c4ec8449013238a422793550896104434a86df27164aca99acaf1266a2d2a9cec8ed25f34be45a5538b8dbe1ec49a252f9968a2c4c5a4900b1659050e0a1829693b331bc2258411094a276444e88b527164e743de92f8a73b4e6434d815d0dbe23b4578932316954e2e34a93990f7a4e729a7c5d10b552766637841113b21b7c9a792b3a7124e2c47692b2a5f3104497c534f88961dac63789d9089e1d743de87bf0f62466c9cc86df0822229c19e869b02ba00e49a78aee93b3113c9cf88a50bda17bc4e18a331456011402183f506820e648c983b513b14e7e225875d0ed6113c98f539d8822129497c5395a72a2bba9cdcc3515c94e662ba849509a54e5e5778b4b272b2a54562539191d62bc499acb4524ea2d22637c44b089e104421a8c6f0bce4aac0ae9391116238cc99a5391886a112c3ae876b089e229c069835a98df10dc21a93630eba1dac20884a5272a4e4445888f70d2e05745a88b3d164a3bfc5708e3318dd4e562e985ed0bde4d7c5158a33094a19049c9d2db22754e469b184a5263e1c0400d8017193a4e3e89d8c9914654e3617b8076a71722fc4769382a7132d0c5a58d6f168d4e1e85189e89e4b3c94580538595d61ff45765383968a1ff45a453819dfa327489d907514654dfe9948eed15354dd65158a3325b6289a9b1c0971c524b329aec03915e14c7e45386970d2a034c946444d8dbe4c7a225c44b0bce113422792ab02f64a3434a83d516f2349c20884a526ba1e64220936100364d8a98fc4a51ba94a36714849501251136225844d11564c7c5bc444d889611349ba928d082212943cc934d0bce129496a869516ea4df63dd8038a6f700e496a5379874a0dba9bbc3a515b94dd6226844b082212949ae84a50f324c549ba8e310bce1a5499e87c316e94dd62f387b716ea1a529b9caeb15ce351c97053718a224d9a946c6df251904ae2f3809902554dbe1f79352a6cf124c2775365819a047a9adc803222d1136225844f094a1e6495581d3089a1c0447a90e326ca0c44442934b894a4b5496793399e2e3c1296acaeb15ce34c457650e38a4615ec2e5444d88964aac0e993030bce113c25287990d2a38a42ba84950132135404982cd0a4a05c43118077112623e4483845b08a20bdc10c82350f7638c499c8bbe88971134666935b269622e425292d525be10a4202844b08ba238c44b869b1a824aec5a890e302aa149433252d5889a33349ad92d5269623d436f9366a6db08d417b5367882212949a284110f321ee44769305966e2d143919304a697236c470889726954d6e9ad844d089e4d9a9b4c01700454d9e9b38ccd082212943cc936d094a1e649699368a6db4b4c5d986950bda4dae4ee89d11a62008a9b4cccd094a1e645d986950bda135c51589dd13a21edc5485367999a4b34252879926c24d9600d801726c7327422ac9dd08aa27429aec6df1b39113666692cd261a113c252935b26ba4d949b18ef726be1a5436f844d2691112e22b844b11c111364848d61089a23829b2cccd259a4d8477b869b0d32225c47a88daa6bb333496688f3082212943cc935d26c63bdc9af92d30d294d8e666869b0d3217b42f78f22a6bb33349b084a51dee4d729b0c7010d2a4d7e2f685ef01254d7698e869b0036005c0458c9d114222744ee89d10f2e2a4277bc01b002e3bdc26c535b812a333422793550d2a10dc9acc0990e154d262089348a607031c9815357977e3c5c3a88b0919fa2c8a9aac5ed0bde02425dfcb3516862efc5a353539e2e22fa9a6d2eb26294c4e26b84db003e3bda986c5230af6136a739c57b110923ce288849309ad113e2278e731a4e0064479934d261a4c4a9a6c7350ede4d32989c8f31ce64aac1ea8b790bce113c71486950dbe349c00c8441251b10442528d9c91e7113c7398d2700320c5447987350ede133c3f88e2925564a340ae819f16f2022c00c83150e6a085c44f833d26254d4636f9344a69f23b46378af0a627008420884ef11aa4cd2693c1db03a6332a479d30d1ce6025418b8315269e14949a88219003a113c7148d2711e6104425287990dbe4c4a9a8c5e7003a4aac9818623112a226410b4d278bce1a6469393030c454d3e04a8e730042007426a807302fa4aaa9a0cf1726822cd299ccf170eb222fc1fa8ae691e7) (ReplayFast.packedGroup 6 0x1b7c208939f26761efc959539fa7b204ac46b86cd070e10443d8939ea7b304ac46b8fd50d9a0e1c43e81db0eba1a7c47b870126e2022c871879711ea443c9e853859a164e1445e53d78baa2c429c7c091271d4f0e570807d16254e469e18d0b27214e8e99a807d278521f643e85ed092a4e8c09553c395c22b7c31f93c2a7232c44580863f1ae121f61c3812b11ae21f49eb841127224ec29d6c09727594e463da86cd08224e429ebc87d070e4ee63df87b1267521f646b887d277204ac9eac6cd27a71a7c9e8cb3d1676342c66b8aeaa79f042454d53b98bce04ac7ea83870ede1d743b588b1114e10dc6f3845b08a20bdc10982cc90fb04ac1c388d70bce4b343668fd50d9e1dbc34f87b12772438c43e80990b3e1a740be801d059a0bdc9e6c3ef2797230459e48d7870e1dac095841119761ecc46b93b0a78b2d4401c93c395c24eee99485fea7634bac59f53a78d3e2cf49d2cd0b15d1235e46b8e85920a32d246bc69f094a2cf44608e850c82235a9a6ca2b00464c2e66b89dc9d0b35c446bc3f515c1112e00e812502a64c9499785d51d090e1e46b8b5f11ae04ac98586850896076c9a68fd51d5e186c34386830b0212943cc84d50a4e148c9d293a70e1611247918e6f27621fcc06b80d105c60e1c1c6829726754e9e36681db0e02296c00b8c9d0e424e9c4e853a583b63abc3cc87c3274a1c2c7a6872100722b9c6a38754a74b23d4887534d8b0232ac6d680211e9a006a985c8d70256160487984a5269a149c29193a50bce186c3668fd509824eec9e1930b0d9a1a7c9e293c995de4f1e5958adb191a2d2a9e2c8bd1a16344a9e0cd1311794c2e98593bfa08e4f02757c2b900321cfc757530b8d3e10443cc8c69208e4efc0458311268e112c0488a130e42228c34687c701ae0e1c14b821925d64c2a9e1c4110f6e1f0c01c939ba7362cfa9e0c1d703a6023c1aa80d6a77704ac46b934d274a13047ea86cd0a461604879869f277610e421b93bf98d2411c64e8017277b27446d78022a77704ac46b934d0a4616045af84d927734d247ea534d8b024ee426d4c3ba68222f496748d78f3212942088c3b0256235c36692d30256235c61d86cd082212943cc93bb277a4d349bed37d25a94ef646b93bb187604ac3cc86cd0f864eda9ddc12b0b02235c9dcc5e716ea4e8c26a53b780722bac5738aef1a8e3f429d6c099089130ee09588d70d9a1a7c2528799275a076c47b870126e2022c87193b30e0223d40ed8c3b276b327422ac01b0032005c22a4c3b862230ea9d9c7210f2e38c29d6c8d70bce04ac9d6801f092a4e829d6c8d70bce04ac7ea86cd0c32160425284d50a22148c21b93aca7630d4c1aa8092a75b1a7c3cc843526922d343908e310f764eb29d7c64716554eb6458932d0bb54d26483910ea59b025c0e98e290d39235e0958581094a3334479930d195636b400f85ed089e4b3434e879911ae1b7c5cd934924fb0cdc6b048d783b62e6c2f68021003e1a7c47b8701003649f4045831506221e5c71888d705ee08645a887552751235e46b8e10a75335c458452cd825616046d68cab261a23cc6668411094a1e6496692d32751367636f84111b394ea609593a5995617b466693a3803e4e86227869ca68b497458852cd803e113c2f6869f0f321a740ed88f511ee1c04045801b0f2e0c447188c3b910a2d369a088bd177d113e0d081d302f904ae208844f02562d349a2876b0eba4d1c96684c91a4e4e8c9d08c6f18754e8e2f393a111ee1fc41ee88a6a74336f48fd52cd82564d143ae9347169a113c20893a1259a076c63793a3098630ea9d1cb4d02564e649d152cd82564b349a253a1a68a1d743b58b4d02564e8447b93a30fe21a3c1ee8c76a7432d34221812b268a1d749a3844f1b162ecc04993a0a68b4ea49d28d27169a4d149d68c6f0256113c20893af098230ea9d7cb7527454ea69d28d27268a4eb4095870126e24ea29d6c42b16994d169d28d270bce2d34095844f094a362c5d991fb19961a5404889d101260aec1ea8b7516f232743f8872126894e86023804527414e9e6e38022a74b2d340958ccd27471fbc3f988a107c21a6a5a6cb4d274a13242278d2702561d749a393a71e9a10449d193ab802e30ea9d1d3a51a4e04ac5a6875d268e113c26493a71e9a4e8a9d4c08b27414e9e9a3841119964e4c0ae817d1386067c5bc932314554e960958b4d0eba4d1c3b5844f094a4e940ed8f4d1afa13349d3932b19394e9e0ed938f802e006c9c753a582562d34966c75d268e1dac22784a51b1635f4266936327264cac96653938bde3ad400b536383a6023c2f78696a59b28cc51580930c8217549c94d7da7321fba5a6d2cd089e04ac6be8d27274a2d3444a889311324d8c9d38f4d002d4d8e22485e70d2a154c0458efd1a0a49341cc83b300f92d36966844f025635f469385e7273a4e9c00f801722c24c0c9b18b4ca74f1b7c227812b1afa349c9d285e708224e9c260938ca74f2dd434d817d00e635ec3f753a5889e04ac6be8d27259a179c5bd801b2747005c04580472743283c05453458036005c3cc87550ea2203401187c3044a27125a6cb4d268a13529cec5e70d2a1a5c5ba930326c7149431152cd889e04ac6be8d270bce02649a3844b169a225429286232606332c21b870a9afb3334966844b1afa4d7c34a8f4d1b5a))))) (q (q (q (ReplayFast.packedGroup 6 0xa5a94bc355252d4cde99c9337284231a4a11cb2f167a2ba468d8b3aa8431eec39b941f96ea1fba99bd33918d204ac25287cd0f8e144499b941da83a461299bc799266d507639b8e6f0e06283c45887f10626023299bd3970072344c99b54078e6e501a9b2c24d072a0e741db9364a837093c3cb46198c3232aaa0cc89911264fc2a0bd341117e4b3aa0ad341094a2d449b692cf25ca1d44795888b161a4b6c59354138dbe50469a1940b871623a2896d12d25564fe4311534b9e724b5299ccc6926952efe96a9339177d4d2644988fa98d331a49a488a10bce501e66687eea80b23a45bb86eb15a14d269a49407269231a4a0594050e21502ea058895269231a43f794058a9a50145ba540ba69231a4a0593810f8601cc03a857527be1a6ca04cf35003a50243f94eaf95e23abc5a5540b98d24fbc292934928164e7431194010aa61c2aa07c73f281b0afc3f8540b89b2333403a86950fde1fcc39f9409a6b20b12a03c58109aa50169c087b726754ff60b6817727fa01da81bd0371939500e03b82c501e60242a00c69527f21a6a9f7cb75121e1f229a4d3ef0b0232ac7ea84d50a464d2281bc0171e5e3bf44e883f5206d4fbe634812b16f64fbc291890711fe23ec88788850e06226c19893ff8fe2006416253fda08e023a9f7cc6916ea13543f7807300ea226c4838eaca6e7105c5664c69a7de31a43e184a50f3200e49b953fba556422c9fcc1d526054fbe9f793f79832135a9fac695199a22ac89653f3a21e01da9f8c25907394fbe63493e3894a1e649f187b927db2cbc59e8a9116714fae56f865b15c94f9e98a8dd527ce4fa6577841715b54f9e9f2841727ce2b9a9f2d3e515a54f9e6ae8aeaa7cb2b5c7b28f2aa7c71e649db53df96ea13542c08694a7bb34241c24c69825631a444e92a098d304ac63493c727b7355401ac89300694f1e3668caa98d331a4291812b094a1e64483923927424ed61988884a7431c0438193b4a6a3005c0be512d8d2a4e7404b8e289f070d04757c3f5079931a6095912d16ea135426b87c900e615ec2c08f0d25a243bc0be8017065e4e8243ecac507bf0894970438b9676212c59c4387a60e0e2a095c3870256160434f841110fa17b424a849316be4b341ef876b0ede130c6348b9b080e3e0c9e3801b1d5e17449a8845b05ee0f8434e86df27b54d466ce85aa9d5f21f41c383df025631a45cd84070ed6132434f8411094a1ec46ac92eb1d5d31a643e83df0992130c1c385ed16be4b3424a812b0b0231a49a853c7862a0c4417b53518bda1a7c20886dd02e61a7436f8d9d27b531a61ef87b1025616041c3887d092a124c2f68b5f259a132463484110dba05cc9a8869c98d317b42208c690036168c34e81a10db90f7e43e8b5f02561a7c25283df278e1b3461d53c782560f7c34f84a526db497496f4d9d88821c0400d43df90fa126424a8387025636747ea930d10fa367409586cd0c32126424a85ed070e10443cc842f26da10a422688b70d3a0f7c45353bf874a2b4a9b6c12b1b3a1b341c3887d092a3f542f6842f004210443cc87b908020cdc226869d07c24db29dec351247d4c3615d87f49b3b36740958b9b261a49f26cec87d0bda367466e4eafa4ba2c4a6e3c5ab003536761c3887d092a124c9868c69094a2d7c6ce4c698882110c00d87010b5521f61c3812b0b021a7c208887d0d9a3f546348eaf2702371c3ae87b51b7a4bac9d84dc7825621f463485811d5e4e041c384a50f3213543dd86cd1faa1a7c61d8dbd0e4210449758b371692371c5a553818f7e1f0c26a4eaf825621f43668c69070e1a7c2088eaf085610b49c084cf0f964ef4737924d22761bac9ed53bda7624f6c8a388eb10961bac59353b1968a2d2466b8b4aa7374ef464e52cd83b64b329c0c12b070e21f47ea869f0d9a3abc25287c718760aec8294eaf9d5e1ec4634841127613abe095887d0d9a3f541c38581094a1e6426a87b7085610b42008337167a235c15d8eaf26d94c1e1ab823498d310bc1c34c1f8e0231a25a6ce311699235e9838b2e90fb04ac2528cab19761ecc344c69f273d0f7656b87fd15b10f465cd84071f050e3e92e8a3287170f741e882f6870f04ac1c3875d10fa4d1c1c58021196a3d340ed801a871721f41c3875d02561a24095887d070e1d7446b8a5b183e21f41c3875d0ede1dac09585810d3e10449c084cf0c361b347ea838b27ba1ed49cd8d0b278d0e2e9a393df0f6a1efc2e893bf1d5e0ecc19984f10716229c1c78297008231a400b438b86aa0e2c9f0c041052d4f7e20893dd80722b9461a8af0a7031a7c2528cbb0f824f1260fc87d070e1d740958c1f0d0a1fba60fc12b10fa32d41c3875d268e1dac34f93810bce1b3c3668fd5086a10e47578c1f114e2e842a993d99dfa342c64e4c1f86b6386c60f8016a743241c44253918eba1dac4588e6f0f6a2e8c9b8894b0f2d32d62f68cb4a70321f41c3875d0ed604ac9c086898d121fba9c0d3470b0210e474286dd03421a742a980192567005c9c04cb5803e15549d0487da7b20e1c95984c90986008443e81db02561dbc3b58581094a4e445cd870b01320b3465a8c0d08b60bda9c8c69f27214f6e4768b03165a36a45a453d9870e4acc264849310fa076c095875d0d3e129447b870101161e5c9cfcb511ae22c2a959d3d90256235c366838710fa) (ReplayFast.packedGroup 6 0x56aa21c19f1c354a160a1815b0eba1dac94287b30f6a22d495c84d32877179ca1cd439114d4a160a1815b0ede1d7409593210f960ecc95c84d328763a74942543ba7fa332c3f881d905ce04141c9532187de133c3e093c300724e5c8ea8ae4a50b4c841d98017049a19cc1968117250950e67b9835306aa01f44e153218fe20afc17393208287056c3b58e850285504634b869b0e0238a2a01c3cd21df0f24787c1bd02cd36566bb8aa698c735dc5544c21914a22741ce808928760112237c86d05b6219a225cb0718422a8a0a1c12b02861c0c237844a855b0f341e583010559112e09581430e06112c87786970aea4ff2225c703012e38a4237869485931c0c04b812b1202227487786970aea4ff47144295802e05c4a1280768287056c22584cf09a2179c3b7875d0ed60a545bd82c918c6227c45887cb1b2a005ca129403065a1fc403b86231e1e05c40a14d9588960a5463185e711622deca0789d6828719a46ca814301ad318e164844b0bce0a545bd815b099e13443b7875d0ed604ac25287990cd6229c19e890126e2503c3f787f1283a1a4c15187cb28220d6c05780c9002e3c3c3119425061a19a403b83b9030607c414b81af00920fbc59d8b3d16ae027c56a8c6317fa4232631cadf18c62b92846cf15117e23041e683c90ae2105448d908ca8230d541d98ef88593112c2f3829516f6438c0ad876f0eba1daca0787f10592504466588f1110a0cdc19882c4a8231fc4a07938f28723d62164c12b25410a560ad844b099e13442f385f30ed604ac252879925564c0c311863b28220a5444f88b111661f2c33481271c66027c59e8ad5074a2ff41dc82c90d2a23c4620807702fa0b3c19980af08e60fbc45f88c106de15c4a214c41833e3102164c799167a129404f87cb0ede04ac7148099059201dc0be82cf0666007405782cd05ee0fbc59d88bf11820dbc4099443832a3ee2164c76f0eba067c0cd82c9050b0a142384295a6061d743b588a71202386c0698701033e066c334937128864aec9bf87cb0772054414a8470a8870d4c1da8ef8a823056c22587b10256504438090e3254223c44428331015150462f38695120e4d2a225c12b2822112a96dc0192276327496d8a32a82317bc44e84a508de1c049b8932500322354a08543b914a2274129839ca8232d447d0cb3d16163bfc592446f913a2402225c15b0eba04ac2528fa108962dec6be84cd08de227c3f7941111e21a4ca0787f1264a005ca12830d00ee50a65c280d716a250a25c2c1a9170950a636f80ff1b0e2c2aa08c75d16f635f42668697281e1fc4a1d938f80e205c4990c091058911be0ad875d08962dec6be84cd0f82149c292846f16a21dac252866b114e0cf49c794110dbe503c3f787f1264a1a4c15180af0192005c067942500ee5104a148b51264151060f88152a643060c7ba9421288206bc0f8938726fa0fd4990544183060fbc0d28153270e4df4990c3cd079222fc46081bd02ce15c44aa93211e2a246aa10cf9b14f550460958900a71f0d4c1aa8a2b1def28cc5139075138511be3ae87bd1af9112e0ad8fa10256129477b846f113e240436f87011c521a6ca008e1b01a601cc0cd84d30a4a149c992835325762cf40a9844b1e0a4df2992c701271e28aa237c12b02b63bdc2528b511f421dbc3ae876b114e22cca0885250a4e1f042668b3d164a2fdc1f794211c524d2c04c870104c21a5c98192bb059201dc0be801d059a0bdc2378153264a0fd499442c99c52026403881710592085c946542187de22cc34a869b28021b7c47892bb2842077c38c86b511763c14570542188ea054c1dd5411a732134c3e586950d3601cc38088f126a24ae4196940788e64dee23b83b91cf54d2e71493378e0223fa7d0c75d0ed61ecc458939909a6229c34d80731c353bde0ad875d0ed61ef49cc84d30d2a1a6c039857b0e024d4470d88a711e24ed20adcef71142179c66687ef02b531a630181950bfd056e99b93c71dee17bc2f384d900e6135c292934b0a4e227463484a5280e225c46d88e30ba6118c23480fb02b64dec3dd8fa11c6250267198890a80f04ac9fac70312014d2e77b85e7199a22843f793371dee179c66693c70bde1364039817d0d321b7c26b8525112e236c4718c69094a4fd4231846926f603ec49a8fa126954fd699b8ef7278e225c5fd537f811a235477a4ef7a66e4f1c77b80970e2238a42a68c0d25954df69bf8ac89def3bdc99b93c718d24df43e293f51156132c99553fb818a010a9fad3c7199a1a54a0487ef273b22545fd537d9dee4cdc9e38c69025639bca03942111561f349ce8511283a1c2a77bd337278e4fd436f8c690256129477b87c50a4a4fec26c8ccd00e61a6ca08817d26fa224c8f8537d91b623c46cf4ef7a66e4f1c9fa86df18d204ac2528ef726fa22ac5bc912d2556067c2928e1b0f9a41a49a5d34b26854df677b8c69094a4df426b4ef7a66e4f1c9fa87011c521a6c77b943f91562fea77bc8b1240a3bdaa1ec6b51649500e3f7854d281e1fc415a9402a87701dca1cd42526a150de1d283af153150d6311889901ad50ce6ec8aeca8632ba4a17cdd915a9502665584d9199a01cc03a869b0e225022a16c7f301320b129bcd37915b150aea078090a8532c446108aaca84f0ee40ab5425856a1fc299cc333042608ac10782f708c6)) (q (ReplayFast.packedGroup 6 0x2d046a58b26a6f735bc7958b3285270a4c9bd548d84961cec1ab88a711564b3c86d8019057a4dbc1f2548b86ae4aac0b984a50f9a132c03b9489856e0f941f78407282d5216252936aa8db129445889010e024dc4a3648f3a64a050c09584a50f32333447989d9290a4daaa43c35728fd521639d869125e6224c3cb84051d6d51fe39d932704aa0062a36d36b0e764dfa992c5b302861dac3ae876f0f624c9495584d102f205ec0b9807728fe5204453878728da520e15b8216a8db5204049931f0dbe51b2a3fc17b116251fc2db53258f66050c2d9876b0eba1ec4252939913b21a6c3888695264a4bcc97cc6df16a24be477f8d6f14aa2d1c5878f851651520644f947f86ae3bd2a36c8a70f0e4c9ca3680231ade2772992c5b707b20d5c4719324a8f338dc55853f58f864c229d4c9d1138a0f7c4ee531184fe0c622d9c143112e4bcc2d985e726214c761128ac48b67225c0a192f30b66179c26b87bb0f6e33342f78143094a1e6498e86db26af27445158023138a2034819531d8f32179c34852db966a2b1488b8b428d234d5c9d4410d821a37b231fcb4710962d2a2d9c5ef0bce174c252947f0f6651e42d98a3313b60244049808f0c7e4b6a2d9d47f28f2179c3d993990f6a1ec43b781430256129436d86910bce174c3cc8b511dfe027c97c85b310962c3c88685fe8b6723a48a386ff21121bac5958a0515ee2c1c55d8cd70ffa1afc2d9510d8fce2c3a348c8a5113a22849fa86911d6e44349934691914a227498e83ed0d222402a3fc5e728f2174c252947d96a22c2ca3dc6890bfd51d68cd88a5114251d2a3cc143112e4bca9bacb0b14ea2a9a988c143025617bc2e984a516a24dd45a884a528f24c049885479914a2274a3c868f0d220f9c98e83eca8f32274707547780ee430620090c0a7cb0adc03b524985860fb26aecd5d158a2c0456d9249155935769f294771aba2a9457c9249157951de57e8aa9158249260849248a8eb00641239326a8e71ad4586535796a24d5c3918efea8e30064993830f110951ae00c8253264d4ea65a88b3525ca4ea298ec3db057a240498e946aa8df2cec5858b390d12335a993d327003151b65129327249951ae3818018a85b192c57d462d8c5a2cc2384c0990e11367e34a869b0e223cd4385801d285a367aa34c259072950f62f39401255638a49d3c09726053a8e3448b0a8fcf2d1c35a8b288d1350f459e415b8d3e12949e2414382b6050c3f386cd19761ecc25286cd0d111f9e751815b274e1ec40a187b30f6a1a7c01c935d15be2b943f38aec9d4704ac0a193a702b61d743d98cbb28d21ec434f938511622d1c5958b011d4636a2a34c8b114b62402a30d08524114e9e9d381428a4f0464682414382b6050ca3085270f621ed4a33d35d28cb00e4a2a945fa8a64f764e38ae48a4f050ca30815b0a4e1dac471812b27ba134460653dda8be1dac9cc84d300e632dc59f838b0f964b9c47486df0d2a1a6444e88a527b9518e45a929f114d51860ad85270ed6238ca2f875d1afa1344995545f899a30329dcc1c116c9149e0a1815b2772149a09cc39502720e72a2cc69928b205f2a2ecb571f413bfe5a18b271dfe2c32a2dc01713ad4b0e0448d05072542360f486028a4f149c0a1815b211a4b0aa2bc7fd28973c1457453a39d8e2b62961d3a328961e642f9866b266a514ca2a89c71c664e5c7ba945328aa212c60480a325854e8ea25945727453c0e79c8f0315d551662f78694a8971ed4a2554578f661f0499d508d82b6050c293908d0f6a50e68ca8b3ea11b149c0a1815b0ed61d7484693a30bce1f2c45a9438a8ab01f457652c38ffa3b1c66b884b10d2219c0cb85692585514e03e8aeaa8a3033402153a3894a4f0c9cb93a30d6a513e01c8ae4a89b2bbc57286b515c14c460f49310a8972cfc973c38b15aa2ddc5745195871640e668c8b249e0735bc576452782b6050c9dc85269d5f1efc99d45278286056c3b7875d1d5e149c3d98e6f1afa1344781870b0fe2503c665938f00ee511c9a84f0382b61d740a18eaf0a4e1ed409587b31afa1344485809527fa3c0c81c8cca8a4f050c9738eaf02b61d743b5812b0a4e1f2c6be85e709a23a748ca890b27fe22dc45394490e16332aa24c19b1c354ffe0e5829308ed46562f3809527fa242c45b8ccb0fe2229c0e78213058a0ccc23b452782b61d7474e812b02b61d740a18eaf25ce1f0448584cd27fe46543858526a88f0ad4a20c32905ed149e0ad87c10a4e14940a1875d0ed604ac34b92bb260622dc4538e1b188251041dd5195a32a503674e940ca7ff02549fe8f0308ee07b40e780770d2e411c8ca52e79d5e050c0ad875d0256423497387cb1afa0ecc268890b039611cc196833300ee31040f6916127fd50ee15f8216a643010c0228014a5cf42340a1815b0eba1dac3da88b5287635f2942c6eb15c942360a1815b094a133c3e093c3272e00e457286b527893abe0a1815b094a1e641f792851d5e1ecc3da8039272e27d451a8a6b15be2acc5728af115da2b242de865b143e22fc11088c11dc240f46408b970ae242aa757d2850286056c3ae876b094a1e649908d7d09a22d5c97386df07de19ac04f87f105460b9c03b8183286228749bb8e3306de2bc45a48b4b15ba3abc059908ca5cf179c34b93fd28864b9aa22cb4b1bb22b6a990c1432642) (q (ReplayFast.packedGroup 6 0x8d436f84a500ee0b3c17b82b300361624226931516ae027c474830907be11845088b4315fa2c9c4a3c85913463c9a1efc8e90612282455e8b31166a2be459183df075a3fcc7288f27036e07047278b8f128e1c7431b897d0a0244626eacdd5094a1e649f6531185664c4417b52cb8dbe12943cc9315089a2d5c9654e73843e1d526eac4a509861324a2e48d791ae1ee43db8153092a17b434d871109321fbc6ee817302561e647398dd500364dd42bd93b4a6eb235c0a985ed092a1c4434d817309321fbc6ee87b90256454c7394dd587de1b7c24c85ed094a4c2498a8b5705da375403b84c5115e4ef4309887c9ce7008411a8499092639cc03b857b098a22bc9de9333110a0c3418783e5113e1e5a999c02100360b1c12d83e5113e436a739c49926660cac73982f6a667006c98482e307ca227c1a8894b21b5235e0a9849509321fbc6ee84a50f32235c0a984950bda1a6c3888ddd02e61f249ba801b21c64cca9bac4a528ba4c24262833500ed4cce1978884a613168c44248d78f86235a739c2b31ce601da6eec4a5098613242d9c7b128b913565948b0f15b237745554391865a4502164c76b0eba229a0a9c2c902a616cc0a1812b07224dd426a93090fda27643888091012602a226ac1530256050c164839126ea135416481530256050c1c8933326eb1b6c3498f6aa6af287c51747ed91461a4c3f64e8f86ae3a3a984d3090aea2d3e98486931ed60f5c1f682bb058201dc0d489d7169e31ba26bc6df0fde1a4c1f3889f09ad4cce34983e706b2275a1ebc3d70fe14c2634d924987b61fd27b5c35724912d3e0ec80d687230b240a185b323f20aec0a9812b134e2ecc5e489d70e7e3daa1c4c35713ad0b261c8838905922d3c3e193f6a283091c18c4b4f82a60e24252879926110b265a786df0722054c1648389094a1e648a087c3262a2d5c6ea92cb967a4b2c968ce31013e2cbc47487510eaa2a441848819117600ac5288afd28c22c9a965c8bf248b2cbc4018b38a2830e240a98799094a235a5a7c39102a6050c9228357071216cc09584a50f324f7c9ab87c3056e0f9420388d791ae2cf21c8c15307120b240a192450b6604ac25294130721148e1248395051e085a164d245071216cc0a1812b282205e45a782c90f862dd49688019057a091c197831885932d3c922838902a604ac3cc87c90a460b249ed84a52742430648393b48593050c1ab85b3025624049ab889b11260adc6ba82c8969f050c2d9941102f249141ab838902560e443808019057a2d3c1ab941102f20e443808019057a0f941f784a5282d0e461ab84a529124d5a1c4c1530b66050c252876b0eba1dbc922801d06ae229c8a087bf0f7a016416490c111c60fbc20384091eb24d5c9cc869b0e220f6c10b870b01320984332838907224ccc9ba50c182a61dac3ae876f248a45043de81430b660d5c09592cb20521a6c8608173094a3d64a2e537b867e464a965c35721824d5a164c1430b660d5c45382c925961c0447890e328e14b2e1ab869526ae38a415b8099262d45060a1876b0b6649140a9812b22824bcc25292cb0f824c9c9ab90290d3605cc03b84d128b94d5e34a86970aea05cc03b532786ae4302965c7cb099a4b2c992c6df25df502c59f52cb86ae1a5c0b99476a283050c2d9875d248a0d5c3b78153025650440bc817325961a54380932700323adc12387cb099a4502965d41102e60d5c2ba9476a48b054c2d98143263e40a426ac9d913ad0a4e0218045073e0e941c98a2e82a7050c09581531cde01ac1498a2509aa0d5c16180191abb05e41f64a258f6e1ee49f744d582a6289414987370b66050c0958d5d248a1b7c26a87371126227c4718b670fde10242ba807689ab13541ac89d9114e22ac66652458b66050c34a91f90aea101c9654d5d82a60a4c39b8d5d0f76507a6aec153144a0a4c0a1806b0e6e16cc09584a50f321f342928d5d248a224c44f87ef0fe215d46668693057601dc31181a907cd491636f84d506b205ec4ec8c6f114e33340ec861d286935765d99356944b39bc095941d0a2213ba149c1530e6e050c095829311e70d5c7b542938b66054c0a1806b0e6e1dac9de93910f6204ac14986df0fde15d434988f3113e0f9c1f682e7080601da479cc7709af0d6426ac023144a30dc47442938b66054c0a187371b7a47e20a9c5b302861e6499282930f6e1ee426b8b7509aa4aac4ec807504724dec1ab873b02a622ac5bc88a707b64bba0a9c5b3264a050c14987b727be2dd438887990f72135c4ec812b11e64dec26a807504720d5ca3f85890dbe157425293151baa054c45a8d5d150e29445088ad7168621f420f841d07fa49126aecb570c2723a404f846115a6107c1ef4461a5c23cac401931c87bf215c5048a4916461ebc59a41538b52162439d83570dbe2dd438889d900b2129486d88a71ad63adc309861d024a0fbc43e83df02ae11840a9487d96622b0456b8225143d0f7e43e8ad307be2ac243ecb57083e10746ae887d166935766ae88bf0052200c405809f14922be45918e2f1e4d4dee25293a8802322ac00848f38f6e2dd44ec84a50f3222c45bf92d112064dc49d088d501210a4e99285b3028604ac252879911e64aac0bc817b28da5214a4587bb27be1b7ca46889325e64d0498a92cf12164dec18d936f052611ca9bdd37b15fa) (ReplayFast.packedGroup 6 0x12943cc91d707ae1f14260814325962d321ebd1d702a61b347ea85e7013e1a7c095875d0992050c1eb92efa64e4a340bd802313ba335c59e43d7a61a0aec1eb52d195fa196c593528d8d3a4ffc8a4835925194b2e7ea82bb21c632ae451873f195645228ebc1530d9a2f1c7ea85e7013e1a7c09584a50f323e8424a849909821a743e491d7262a2cf445e8b2f10062c9c37592cb1869475e19b8b891e420b9ca034fa1978e054c3668fd50d9e160409584a50f32050c9c091531baa3e841f383e502f60adc9d44fa1a60e0d5c1ac931301262cf404784549bab454c15d8e8f046a3e825e3c1530d9a179c34f812b0992050c6ea8b3d178e227c68683e4a1c73f543fa83d78d1a45241eb83e89f430cdc8a982f69bab13247ea85e70b020adc5e3906b195705ec4eb4bc7a7ea0d64164462d957a2be43168b228d07454c1f444bf889a502c5968da916051136a058b48871f11dc8eb8472813f054c04f84bf0d061a7c252936d02a611345cd809f071e1264249869f025612943b78bc70e021c0c00d939f11622dfc3cb88d106264be25e3c683097e054c2268709094a04ac2c0838f0042124c04f8bc7059a1dbc5cd869f181a0bdc19993c4978f2e6c34386df20d6452446b835125524bba46bc407178d12fe0a9844d013e1a0c2c084a50f3212fc87184da897f1dac65b444d813e1a0c0a9869f094a11345a8934511ae335c77f444d82a6160404f838f16a2129425f84db0f6e3e8204fc683071e054c34f84a509921b3461d868302a61b3404f838f099212943cc844d09924f8a04fc1530d9a0e3c26486830d3e129461d81530d9a0e3c2648683094a1e6404f844d8e0237549d0409f871e04ac0a986871faa45241a8858120d61b3426084c90d06126424980210dbe1a7c2528799089a027c04a92cb0f7232aa965d31516ae2cf496888c09957176c3e4409f82a616048a981530d9a217409586871faa1b3c1c784c109921a0c2c0879907d20b8c96587b9013d1a0e5af838f82a61a1c34185810d3e04ac252814320d632ac9fb93c717361b3416493ff06b20e3a9fbc5810d0e41ac34193f709b2134c16487b306b20e229fbc5810d0e41ac341869f1faa4ffc8a4835913ba28ac66b8023094a1e649fa93f6a7ff0d5c15b83eca7ef02449d08f22a7eb0b243d883889957054c09581430d0a32ac45187ee99571604343906b0d060fb416482bb1faa32aa9f7cad10d6a2b329f6d473164d4f9e795903315814f6e1f2830d08e54cce3b784c72627454c30980769bbb0cc423b415382a612542f683df0d290a161d9828519790f7e0a98499092a17b400f83df1bba1a6c38887ef1b4e23844718b790ed6241425287110d364c4c99993db0f76519a9edc4a528254cce3cc90e38f6e4fd26eec3df02a6126424a812b0fde377487185ed092a1c44380801b0042007c34d8f3500e20b2c0cd8da70f3216cc9999415276f13043e653338932124c010801f09861f2c4588797059209641ad50e39bba1c0487181530bda125438890c1003544e668b8b8b069e343a6eec153092a17b434d83df09321fbc388812b1bba4ccc00f8f350336369c36f84a5276e44e49a153b792164ffa999c4a50256054c1ef85ed092a1c4424c87ef0d36007c6d38f3503363774999509d916a4272999c6df26661edc3e1933aa6671e6499993b58f724eda999c7990f920ce423883b327cd377636f84a5098613246ee945d0f6a44e499a520595ba35dc5575139a8aa1a466b794528b670cb42388287063112fe26184a50b650f7e0a984950bda1a6c0b983df0d221c4409591390e02006c25f91e39162481225fd1e30f8a1f1c25f8077080e0c9c98851e3806a416a89cc153092a17b434d817307be1a4424c87ef09260084095913900ea12fc99991e30f894d661898796a667054c89c8075092a0f7c24c87ef09260084095933323c710148f152df844a2ada8f1c8e3112622648f18796a273054c24a85ed0d3605cc1ef84c50d2212643f787110dbe124c23e80210256129403b84db059e101c27b88e3112622641f282b3003616245a8913925be4db49a1940b0f761e5c12d9421191236242ea80ff0c624894272844b2046268289cc7b7266513165bc84c522714cce1ef840502a64ccc03a849509321fbc2f683df0e22008409588e311320f949ac82c6a667054c24a85ed0d3605cc1ef869109321fbc252879900ee101c5bc93f509b51a463b584c72272238a1efc153092a12643f785ed0d3605cc38884930f320f7c380801b21c61a44999941509821f149c8c7cd26eb22c4a0d533382a617b424a83df0e221c0400d8dd5a1c64302348c499092612943b5876f09861324263807705661a446ea85b711621ed41ec92a725f30c3c17b4dd596ae3bfca3e87cb167a4cbc1938ec707de0bda348c2b30ede0cac44282f711e20f6416443df82a6125424c87ef0bda1a6c1ef8799094a37543488dd5094a4b3c9a08e7902e6131403b8dd509821f3409592f8a60b0c9c18c52f986664b4e48594069bab129426492f891af2c3c886925c8c270acca2043df82a6125424c87ef0bda1c4434d88d71baa0f7c2f683ef0f721edc3d886df093212943cc9153098a22bc98293bd10fa2d5c30992d287bf37543dc87b70f6221ec0b9812b0f32217424c85ed013e01d426288af277a4d64999409f8042)))) (q (q (ReplayFast.packedGroup 6 0x331e38088f889af006c4eb44d38396241c04f877d0f7e072c52584d304660d5c21783ed0d0e23fa269c7bf1496072c17582f1045e118434784d30882110c4eb801b0a9e22142d0811c89a7292c095868704bf0f9444f89008397072c12f873109a62e6c87b840900ee15343f744d38e6236f21e8c8a907a2447212fcb3f04be135c1c581cb11524bcc5cd8407198e228c269815a969f10f421d801884bf072c04f88a90efa097c1188b4e97ef024c047809125864d5a12fc1cb013e22a43be84d70f96097c1178b4f97364bca12fc8a90efa292c1c5823305e21a3c12f8d19144d097e525823305e21a3c2f68b6f04be10b4215801a8d1f0d646d844d7839622a465b425f84660bc41758a4b07ca04ac1a8817904bd12fe208938c839712fc39881cb17ee3a7426b934703b602a226bc7ef0aaa1a4c34786850a9a3dac5a784d697ef12fc3988bf724de466a5fbc4bf0e6237749378bf69bbb0d640bd928b17661a746de93470a9a154c03b8ddd002d2fde3f7855513ad12fe59f81cb097e488445188a10716056c663928a897f072c1c59221198e2fdc3e081cb013e12fc44c925b0efa08c414688a525a61a5c34e8577121601dc0d68472a5a70d641ab88a502e601dc4eb85490d2a3f54980528d8bda371634b869502e6152403b44bf97ee072c94684bf043208b43b692d307da0f940bd817307de01dc97785ed1b8a2cf2977d32126ad4b4e1639355114e4b4c34b869d0aee41aa25fd28d17ee1f040e5809f0efa224c44b903502e605e403b92ef097e0f9410b83ef048e00642a286950d3e4f2a25fc17300ee15740bc838b057a083400c85890a8a1a5434f84bf11d6071459e838b11d6230465e83fd07f62b5420e8a68a5df05cc03b928b25a60f941f78b3d13ae37162a48dc4a5a70b1c1ed830d25a54a365fb81cb013e08c43be8401251937166e28694a51b0f941518b3d112e0e2c59d8b390ffa335c3f1869f0a6e1a525fbc1cb23122fdc45088a302b64884945c17b176645241f3869d1faa06b42bb86dc97ef072c5fb92218dbe502a5fbc1cb2312027c5fb8179206a1df4525812b06ae0fb281ac899229240d28c4c38b198d2fde8c4809f03961f2c910823306ae0074525876d07ca0fb40cf90c507de2fda862c5e71faa43125fbc38b17ee4bec4744bf791822fdc8868ec7164d4886525838b05d60bc411791d684bf097c18c801aa3af331c1f288a506b20d4412f831901522dbe5b78092a313027c3be90e3915a4c02842c4011d6e520a81ac899206a0f9a6d6c0a916e32dc4049412b949604ac11941cb9b5a072c3df809f0e621fc415d8a4b0efa226484284fd08064af2842ce9d23621fc416182bb00364eac3f792bd08221a4c7d0c40307cd37760eb81ab01ad36b60e5873123623a743df809f1b59371e00c801b002e192c4ed4dad8e621cb43be8897015205e434b869d0a9a2cf434f88c107de10b48074d75914a0fb2691c35124411dfe9a3877e99bb35d41194ccd88524a2a63fc42b1bb9289647488ed16722cf457d8b0b285a0c2442a85d51b0e498c0e08a250d7e29a45e3c3fb18fd28966ab88c101d60fec53447af87f623020e5cb3f0ede22b43de87bf013e2d5c59e85e7150629345068abf16724b5c59283ad11da23a420888570f5e070484286330d3e223c30f86270c5e19a40a683ef0292072a3c3d1491fa91dbe9808b3e8c27153c04944d98a9e006a269c17b07cd118603a8d2282b71ccc39a89d6828730ac534412b85e20fa204fc12b07ae027c8c2814282a717b400d81790d39050e1eb815302861b342c084d309b61eec230815a89a7054c0a186cd07ae118434f84a50f6a4f12230c15302861b345cd83d70b021a7c2528461199a36b426d930d09b11186095815302862e6c8eb86cd0da60f5c04f85810f621ecc2e8939909a61a74249933302f2371a164cb03165a46245a4414387ae054c164846102862d7c34f84a50f324ed461d44d98f6e4db2230c153013e04ac26c85e71faa11843469149251a228c3b7446189b2179c1eb809f02a60b247ea869f094a1a740bd84610c26126439b873b26d5184e9868c3a88c313642f3809f0d3a05e41eb81530b020b24879812b1faa1a7c2528799144a1edc3dc93df16ae008411a9153066e184c00d85ab0b5a21e423b81df0e3e2c8c2308b2689b30b240a98581013e13642f68cdc8593027c0a9812b0eba2f1c2f38fd50992050c164868d251a1dbe15d90e28593054c5e383d70992050c2f3875d1faa1ec43b7809f0d3e1a74986817b29020b243c3948326992f1e1eb87b10f6a1ecc3ae809f02a6160434f84a52732134c2f6869d03424f1403b930d268a2f1c66b8aff161e19547d052cb91fa224c46e51d7914a1a2c8a44fa1961e4cbc2ff4cab960e16f457943d787ae054c34f84a5273d2f1e92e8b0c969b13c42d580a887af054c36685810d3e04ac2528799178e0f5c3e284c102862d347ea8cab23ad0f5e1eb8153178e1b347ea86cf0bce027c34f812b1f42007c24a84c10d3a4b2c0be81c90f920cd448393cd08ed4b2e095809f07ae054c2c08bc721e63e8424a92cb1faa13043e483350bce1a74366869f02f2006c9e69310a59723fc43c85aa978f054c3668fd50bce027c2c0869f02561d742648143178e4bbc8ebcfd505764c34346868287af054c366869f0256) (ReplayFast.packedGroup 6 0x3f3659e8b0b141a293454184f710ba2c9434486511ca233f447488ed20aa205c40c83091f994c9e00b8f2ea64b1a341f55315904215342e486d10b0d4b269298b6725914c1e717871d136326c42e052e7a84229cc3288a7aa5872f8c9f9525387ce0f940b9919aa0df41bc47582fd060a09c2529c73d14a547e62b88750a3370aec03b5189973647e28afc54d0b0d438e2b788bca06b1ae49294fcd80c62e3c4da8b650b823cc68cb871c9b331e642528d9907ad3b2e35f864123be23026d6c4b7102e1d4263cc595230503860708b38985f101447040e182b630bc71887c90f322afc5979191044a0eb43fc8807013e31e45858cb71212226476580e111da104453e8ae9080a23846d683e681c328345268a83164a215442b83ad044a1bc47e680e101d634ca765c89911d223ac36f841114fa2ba4202903511c236b61f2817902f62e6c15982b71b5931e636688ab236e2de406c8c789d5f187c750d1b70cc643d2617cb3d02b630bc59c4e21933a12e2617ce31157e4c645974285844a3f420e5c3ad1771056e59f868f050a056c41388a90e621df40e582310fde2e6c2a6932a8397072c9c5415b9d5e30bc0e582851d961f041c587991bba502c20886df02b61fe457d8b3b1a9a2c9267bcb41164e3e44433415b9d421f04454868f02b6238c206840b1e62388413f915f0efa4c844508cf69c4300546848697113a2294722415b9d4222a43688b9b11a208c4199877d05ee1cd4921815b059a02647104ecb985e072ca324eaf985e4b9c0e5c2850396307420486d302e630bc413838b11d2377436f84111d961a5a617c2851062072c7574285850a2cfa5fbc6bf0d7a345a1f0c11700850a161f082850f824e2a142d0e307c2462414287cb23362ba4398868f185e104459e8bf7113a22942f685ef070a010c116877d24df1fe47824c2f868230ba5fbc68f07c2462414287cb23362ba4398841124de0ecc1a083f51e0a342c5dc87f90d3e0ebc91b877d043208b413f837317ee0e4c06c811701fe189c78e8d87153d49be20887310dbe4b0c1fa8f051a162ee43fc869f073e1df434a8697043208b4118854d24de2fda980c1a10d392ee67828be90ff22ee2961cd8b1ba248da8cdc2850e620f84719919b185e105c56a526f82e201da617cb3d07ea3c143fc8c2ea3370f84574428587c2462499d87c124de2ba4142919b1126225c44c839f071623ac2088b3d28160e141ca8d0b0dbe09348af869f0d2a1a5c0e880cd0112153c149519b87c2462499d926f15d20a141cf838b0d1e23ac2088b3d28160d041fa8d0b1e0a1b7c34f87f9258622843be822d23354b0e34786950d2e05741e682a325861df40ad80cd24854b0e10c822d04fe0a3400a831903a20334961854f17ed0a161c588e90dbe23ac20893011126225c44c8385167a342c34f86971a1203340e88da703360a12980c38b11d6104447486df0d1e2cf46858f0517d21a7c3fc82190efa22840ad8cf799ee490a937cae907162cf41fa8b7727462b5a930c3a5159548861d28acca3af012c557518987c23aba5a6c3f506820f22512cbb906e11dbe55983a715911a3e3b383d6897f454c5b543e183960f84815882b10521dba1c4d1530eb61b7c25f87eb0aaa0fac34783888edf05cc3fc91530dfa1d6c36f84bf0fd6154c2aa868307d64634208842b06ae4eaa25fc9d90d3622942f683eb07ce0b0c25f475ba3f21a6445287eb07d51bf634f876c891f4beca0543e183961d9c1f087650eb61dbc3e0848e8abf0fbc45f8b3c8a47100417483e4891f1fe459f91890716148c42280730aba15e42c289d9218a123c9108694891f2cf433588a5071623a43b688bf07de065c64586fd07ca0a8c1fd8b390fc61f84247853f1506157a291c07508020bbc17483e5144a1a0a1f0c76f03961d6c3e58b4d0852475c59f88450af216142bf922106a20f8434a889d0a46466a5a6c76f264a1dbc3e581cb0ed22d3442285790b0a15fc34c869502f217b427885ab28e92d3620081cb05d21a3c17780710ede1f2c3b287670ff21e645a685e724c21a7c9d8838b1b9e2c045a38d4d16554986313861f01ee0ee40a4890b08f52d3659e81cb0ede1fe459f87cb01f20b3c132879915aa0cfc1c588eb083a22fc45e8b3b032e1af41d280a310d230245c643e186a21a6434a8179113a17b41f093651699475e17482f506a20f948c48b3e9bbb0e2c4754a2582f20d5c8eb476f8396207c3df87bd106a20cc420887110e605cc8a9876f144a2dae1a89260944b454c0b984d703b610ac51285e71faa1a6c8b0801b0ab1289636f8a25167d1dbe0b984610edd1db645e8b3c89af11cc23b81f1077511867ea8cca84c310bc44d89010e021c0c48384d284bf1efc0e5846104be224c44b88990eda135c220843f0886098493780a91bba1c045b5821689af2404380870309ae006497cc9071c71135e3808703120e38e463784d6a5df128c04852d395e61ad457b526f98de2eca6eec6130151097e04f877d08c21efc0e5825f120e08cc525842f040a0d5c1f681791bba4cdc00c4ddd86620c6212fc7bf1496072c17582f1045e1a3c3098db1120e097a6d8c441088602a2309c61326c1097e525812b07ca097c0ea889f2612134e71c80a888c3072c2698893113222b423089071c72331c21789010d0e1c0c1f68019058d)) (q (ReplayFast.packedGroup 6 0x1fcc2a987ed0882110ca2d47ed91361fb44804d9fa57a367c03b4dbb88721c0c47f4a538bda294a6cfc89b0a9a3ab247ac8f521721a72019c033167d35e607a941297e3203c68b802f06e240443a7860293c70c0c6c3475b81c627920add32f11210386a0091b681bb0fc416b8e2c8067056c59780e102b61e643358d790ff2293459d80331c620e2c59c875110ce21a45338d6f11d6159c62190b52306262c4f14033a0724f340708d790f32056c3e387c509ee00cc6cf8aa716761fe45928d2b01ba2c2c9e38b7d0306293454188530eb6222c392922324762fc23adc8ab0f322c9469593c7141a29345c08d990ea2089c8db92d721ea332c8b0870b03623f9c8758a6881bb2c944178b7d075e2cec5068a4d150603a4017940d15d22e640b9875b0dbe2dac56a833f084e47148c98d9705ba03726cfc2651b3d35e6070919500664f340ad80e10f8a13dc3e38265154e367c6dd807300ea15346bc4dbb964a2cec5068a4d150636ec9958ae911560d045858d0f0e4e50326ddd13d11c6403c44a8897268e36ec74e80a8a81b0ebc1a08ba5216e34748ec91931b2e0b7482e4d9f954e0ebc5068a4d15061a7c3668b9b16160b3c59293c701d233ac017860520be404425b89211a2e01440f181369af31fbc44a889b11424bcc6cf477f911e365a1ebc3af15350e16189820d04c500ce0ad80e10f8e1f149e69195164a2cec5268a830772049c27b80330c7614a4331852516164b5c2ea8633283603fc1c28b7d03e23a2c06c8603095e476497588e924460704a0643858772457c606932b112a224c44c8e9d07ae50c41cc8e4101160e121ebc899112a403c3bf842d015100ce5928b3b0772014c09392d727c6506c01983d71b322df444581f11af100ce6788b0b1b0e175407f863102b213740ef8032a837283434f86cd17362c2c16786eb1caa479c38c818d0605505e7ce8ae4a82b05ec04954138bce0d2a6dec82f1b7950364298bf0a80f15142a484f4a7ef173429653cda79a2cfa9faca4f070d448645f836122414f360ad93cd165d4fce97488e8a79b03840ad87c509ee4f3459d53e38c8e2c929e6cb3d101a2a0c5068b2525ae23a447691d9117a3b8489b864710a61ae468b8a691cbe070431986370bbe13929e5cb2b0cbe2ab29e3cb250cbe2a9a9e2c891137b0d943aa46c580c626f436253b593c20a5a9d8c2c3042d4eae35c88bca74b2cec5978b3d16161a246d752ad880a10aca0383e681c3038459f527d9212238423d81f11899493e1ab83ea9b9322646e4817322770c541f3501f85660f9270bc6cd1156332493f88db189a385c0cf92ab236d371665b889510421fbc410854d249d36462ea8acc9a7320e420588e0970f08641ba4807803644ea2c8d01f11210f566c88359114d03860ad927d0b2203841ea8b2f0f861e6460c8e310dbe2bec5418a4d141a4e9459c43d582b62cbc3cc815b01c21f0c2c8927d07aa30645748b3915f628345268a831c622c2c32a8cf91a6a33544038b250682087c5c38d3911210f563cc815b01c21f0c2c8927d255a38c45d98afb16724b5c9d585e71156332c34a839b02f221c443d8b79080e44f41ed83d51b8a15144eb914101514eae5068a4d15064e9658586551a6a335447487f9100e215c42a8b25170e1adc53491970e3a16b49d54cf18bce33c2956ce310d3e2e6c36682cf165e3f845418a4d141a2bec59c92ad16154d164909344a4fb164407087c324fa20849d253ab867235829d2ccb712120ce444a88e11ac21fbc2b98c0ca4fb2e6c3688821196e49f444a8e9d0b954e7e1a08ae4a26b1bac57b4cf19156187a2c8c79902b603843e192d70b222cf45978e31150629345068afb167250b440187531a8a44d46768d3b038e33c2999c5e1112144d640c875305ba22fa651c353194516460ad8b2f0b224e9496b80e10f861e6447488ed06122d5ca108a4d141a2cf45748b25174a3e9489a8ff314d242ac2cd8a3f188a04b431b4591967a16442f392d702b603843e188ed08224ccc9d585e70f860ce49d8939f0cd20ee48a98471201e05248db53b19046153478685870fe60f6c43c9406a6673f544129332a7570f5c5ba915117c54e9607087c315f54e8e1a884292743454c929539f8bce187c8a9900e8b231f3c96b815b01c21f0c42e87991506283457d8b2f16162cf432a91371d9623a44768309273e345c4d188590b3616446eb539f9a8a222c931538d86ca180a5c3c4b5170d34de30285ff01d634da9c0c0930ab14db6a258b3ca6d722f4782944ca6c31cfca0652378e7a48da9abc69f27494d566858ae4a69b08ac15c82f6a68b0134285533796022c4425a925c944f28cc35a8a26a51722843f84db986b24a2c6dc8016a3f71cf42aa8e9d2362054a8fac1730d393f365cd833723e923ce39f88f29e47465c38d4dd586b24a2a681c063171e26d45b285c11a050e268de84b8870f3f548fd40e182b61f240708fcd262a0e1c4128be31faa00e4574817307110e1e96b815b0f9203847e6803915d223b4208931522a6494c1c38dd51d1e228c1ac91fb0fde155479153338d3e3f5446082bb07de269a98ac8230a9a172426586cb0b0d0e1e8a98fd5262a375419b8386a64b3b845c753159faa0aec99287f29f9b03840ad87c925ae2cbc7e68821013e4c54476841100722ba49648899196d) (q (ReplayFast.packedGroup 6 0x1da444e8731183e366434a86970a9a0a5481587eb0336067c2d94295a81e0a540484d998f960cb4398868f175a1b740d381a1035a16cc238869d0fd6496a60fc019002e3bda3b4c8f9120210e421b845b08ae34b40458019002e1da49f044f18e6202642a991ef0fee1fbc1628829004217442788c1e94af47ec68d88ad0066072c3478d9923d6240444d8a571b8a487c9804a57915a179c3478a57260242647508ccaa6031a7c9c24a578bce487c84c8ccb0a52146c52b521f915a1b3c7ea902b20820b943f851eb915a179c77f8439086e1b3c36591eb0abd36660198d1b0c0e1a3c6cc8901113622b456a83a517722ba252bc16d2056295c8af93fc9b33346c456868f039600cc77f84370d3e36647ea51fb9a361a3c456809726ae37128f7c553149d47ae8158d2c8c0f22cc3034d998f9608c419988c1117a0fbc3fc90410efa366417b51c18aa63af28d8cf9d15dd07360e681d702b145f651388bca2db005c00c916d13a12d869978b6115b12eb62a68bac9d5f3abc66547ed8fda240268dcb3d03962cec5978d1b15d1403e19984709cc3398443747ed886e344237ec8bd04324bb2269d34126d90f463fc936c850f01cc2c2945884c310dc47f425f916645f20e5c2870066072c1e886fd0e021c0c3f6826109a6097c419884102e602a4220915317511fb63f680a89e5f3c1c8db8dd581ea19a2269c0331136134a130c03304c20f4641883d08dfb0a1c0e580331baa1bf47978db111fd1bf60198287039637547978cc723d6226c12f87f9108205cc37e86969e5f00cc130c87104c13756398881f243e47ec3f882ed058602a46aac443011e31ee2f78dd487a3240c1e8426184c2097a176c7311d39072e14387bd0066072c3808c7b115220c44818d5505da356263dc03303960a1c3de87030e021b7c3478f2f18f62cf45ab8ea3201d31ee59e88ad16ae1c0c38086df0bce31ec807869f236e187c334814d029203d423c8475066e103a807c8c1117a403c87587f90b5a430285cc3410c5d072e143803303963a164548e8485db2e6c36882ed2171072e59e8033050e3cbc5d587bf0d1e23e444d8abf03962ba28cec171002e151403b51398aee1a72875c3f51df93cbe48380329dff332c8db81d3260537166659303236d366639a82cc9a5b1cc49a38c6f8fe203443be47ed8fda21c45f181731b891fb6160844123621fb43f94b898aa617e49808b7a9523154c9fa45f997c63a72143c287165d0e3e2179238850f00cc48385f9085e0a1c9a48cb6850f00cc2fc842f071e1e641438e310cd62ce45c492390dbe4b9c59e919d1fa22a44676833d23824b7a5c4c7c301f21a245c445f9871e00cc1438e310bf232dc4498c6e9a2310e40544c6f920e331c6cd87030f9223ec71984371122005c00d80190baa28ca2fcc38f0f322d441438e310bf231bc5778d11162131be6768d3b07ea51322fcca8714a228445868b43164e3d8c77f8aeb1b5a175445e84af1f4a17e440c834d22710e3e1c78b2e8f9322cc8f7438f806634b41c79337120e385c1438e311b322cf4019842f120e1e647e88ced1a761a7c1f788ff0e021c0c3e48c6f044a3cba696c033120e385c59e8033120e385c1438e311b324cdc4018ced1a764d5434f83ef0e021c0c87587c98066241c21b833111f61f24239847711263d6c0a391b6871f4cdc01989071c2e179c1438e310f3219ac3e183391b322a0c1c7842f167a33b469d919d0d3e0fbc44c84731a5a187a1c7c033120e385c59e8033120e385c1438e311b320ce499b880319da34ec34f83ef26aa1c0438190eb086e1f241c7535599da1a7c6dd9194a66f0a1c59c532b8d26161a961c43f257b22cc47d52b38032006c4e8519d99da2a4469d88031fa200b42b683ef032e0b741f28d170546333c3f0919d0fc91e1e34387869ec74fb45a14d5b91663d8a5c4cced266d21ce71888f9116638cc6878b0a8abf4d4400d8d5a89af224c480428780662e24438887310422f8c4118287085e04c48a9889f24a50a1e0198dbb0ff24acc38092bd21d610dc47d889d1166157c239847709ae066c143869b0fd60c623e4c5e7006623ec5c28893236e188c29286690f9207c495fc3b908f14af60d381ad08ee10dc87552b39b7647ac47c88ff086e42845bd90eb9dfa3c1464e50a183421a742a98c9d00324afa6e2d08f113e38e26cfc44111e602425c4cb890066241c6dd93611b8a30642f3809f1b3e43ac91b8b7b21421f0c81b8907218210dc29488fb1126187a850c033120e1f248508339110946562f388f90d2e224c9818626a1d700cc4838d9f1b764d8460c869f0d9e3f5496190a10b8e43ac3428f6f27b143ae6dd88ff086e32d4a2d4ead943e2b226e2c0331b8a1f0c7568907067222146cf90a1a1421c042e54d9f80e601d46cf50a191f2226c5d08e9d214142e62e588849d5b37143e18033120e0ce42178131110a23fc44d870121421fba6e2c0330f92241c5c48ead1b8a32c444a88930fde1a1447c4ead920e36ec9b08ead246e42e466388fb086e516a85cc9071b3e48dc6dd93611136227444f87f11d220b149c788ff066250a4048500f8e2e4d52756c9071b764d8488785c71d5a23ec21b801b28b53ab644d87ef284a15549594b89806610bc0988b891136227c3f792bd0a9a100c9294b898066411c15d8b890fe2) (ReplayFast.packedGroup 6 0x155475e4dcb82f6372c5d954b78aa62f6aa5ac5a51ad544e615b83ea9b9744e46e554b38bda17bca5754b181161e3a6dcd13b1b71299e4258a66a95f0114023879296db13b45b654ad95ee2bfc4e38afc94af4fbc52b54aba0a22bf2a54c099012e17b426c8694a8970cfc56952c990962c323b9c773165935763c78255041a35747f552498da244f45cd86d316fa0aeca254bc997922294964882d0a9a238c92486989793229c8c48bc9105e238aa53cb09166e4ba47dd54a58b4a1e32a51c4ef008a1e4a30cc8970d2e1a7430c85a50a5552861ab8090a93f1ccc39a8090a93b1ccc39a8092a93738eca4ccb6f0986024a62fc35918bd525e44f889b05823992a4ac2f3046d524e80f80769aeb523c6ba8696a92322748358696a91f2ecc15e82b3251a02423fac731057640ac3fa548da83a1dd42bc8076984317b49af8043184150763bd82f30ee931eea0e817918f63dac047541d812a025ca0e548b942229445438b90a91328245248a7f1721521656d833f15b62ab41d1c3a31b2d520e197824d053d26fe39a89bea27744ec1f543ab867e0eaaa40c23704c551fe2ec860500c651f64ce84baa8eb14cc298857b0b9951ce5918b2915ee360c5934d518d3a354434b4cdb86a210ec66d547191c6161c89e546d95a62b5c3fd8ad8a8d7169434e54698a9244f2a33c2310eed51961788238a897512c98654638aa64d7c34d54618d3a05cc36e541f9b3e0064987941e979b21248f58bcca8bb20cc733545b80e601c442254598efa027c3bb544b8d1a0fa2a24cd9f23ee507c0544e278112006c6828fc71a46389a47ac7f726be23d2a21d149058d510648f8d17009e088413b543d821e347aa1ac33f15b950b635b942983c61c62a13c47f0ea9423e221941e9b3f367c1ac817b211d507e0bc8f6b012a1c0c6aa941d8aaa054a6cfc2c11b3e1cf42aa87f6a83723b420888f2a3eb1d6c1b645f98aa647d42fc540d96262cb45a58f3b19f9325e35a8c971931098e150829d061e098a338c7310ce14fde5338d350a7d00d601a8cb6a7eb40c477e4e3d910e38f444053e1802e006c9f049db802e006c00c89daa7c3006451953db8afe17329ecc3330462319a627c5c9189d01960758064a24300ac890512d8bce44b290ecf1524394ab602992ac830300740c052c59a0a4b126c2cd85046d307e4558c1ea5370d649ec520b83b64a6a715c7bd1c5548262eb920a9ad722d46b54bf190222fc2185cc230615278e31e89e29a073e6c68150499f364822051c0a32091488e3239222a1b3198486c4e958e663a52896d12d0c3d36e60bd8db8a55b198ca134e5da3fa3972861c32d2559428602090a08897190c2254181a1860602962c089258936164f08d84983f1b3460f53d9914652029e6c42b27b542161ab9084a6cb02549b2538f9156518a996c73b26594a6e04a929a9c5722a471551d18c7a4742643c8a9190d45b600d916ca43f1cc490f4b898e022e225b7d35f16dd4dce30d943ca6c7076c9b1536d86a651aa958c79b256135263508d489eb322b47ac4d798d9e35e29b4c8b528d14d860b9938e996b32d46c54d9d83b636728e3c8b1238d42b62f590ac9ad71cec6b54de18e5e3782647c8b3191d3ebe2c28fae9e1b179c7864d33875a34ca7aac73f1ea934e64848d3884c3241c1304d998e6a3662678c6cd19e131e62b08c78a42f16a42774e138132384a8c1c5612305298e3978a6287b30f64a2141c9839251227bcc1c9242d125624a8f78a0130bd48044c678772319a386c5d519ca1c3438b535781d61adc8f35355904e22a482542ed903e0bb29a3c0b305594cde39888271afa1dd2998ce31112147fe26e91fe9fbb190c9978aab228e3f726cacd9515a94c062bc8842a56716942994e958eea3a542514d438bc2350a444c5850afa222292dcd4102a147ee5868e55164d47e6a2a8b48862f0c5c13151eb8b0a21228becb131b022aba850c04701264fda820c01926d13bde25a8b029d47005c9594ea19662271c5914e59840a0112703d37315c10e6e2f386cd11560e6a3adc0eb0eb53666454883d045e1df2439c0730ab10a5601982951d0a21ca529c6cd1b8921ce52988730ba634b65748e311f3921ce14a88731156294c7188ae91a374cc47ce4cb195ce25045764873852a00cc4398905073521ce529829500661b3465888cd10e532c614a8033120a32c2637d0f70d2e0bc40cf8076983f3a846784a5795a22b346728a9894a70a5401987ed920a2eac2c547698ada47e23b2c16d0a9a2df49fe468f8462410214acb3d0396295c14a946e89e32cec66b8b38852b346c52b80330c0e1d9414a88930fd90a560198d1b0c0e295c27887c10eca1cc4347876912022274529869f289a1a5434b8d8b0a9a307c04a926f0529307e9378c6e94a71cc445e87f91cb11da621c84371a5a006c00c80170ff245f23b2c731012e02642a987f70fde0a8c3fc902b0eca1044480889d21422dea3b2c8bd0d3e51349f78699068e05741e744f194ae072c2788ea3270913c652b8d1b0d1e072c019873109e213cc529876911261d9448093470872307a3b4cd1b0d1e00cc0e584f109e6294c52b8769087210dc60f47698066346c34781cb0f9613c42798a5314ae1da444e8d99012a31bc3fc8dcf1c0e40aa637c73118dd366634781cb0f9600cc27884f314a6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c045a186ed0b7a213c73052f58bce1b3441f93411faa1a7c692801d059a1bf637e82f6a58b179c1ec869516ea1a5c3e68153116240dc6f389010c0e10e422b845d1dfe4aec98188950c42023433485a502a20a243cb47df99ee1f7c3918b3315f2353459152179dfe240281bc43723090f661ec90370f6243a281bc3d90e061c0481b8e171fd540de1ec87b910f622c4380870329c2054c90b94ff206d455e04f92ab22ae05f290bc3d91c2f241ca75487b9206385a1ecc6df10f643a41ec912d8d3e1b3454850f19162093c3c795050f2143a645887010e0653843979513099254321ecc87b11621c0438194e102a643a439088950e7213bc87891e30f22022c127879d07b212945df50f18e061c047f550e990f6054c45885e72a1a1e34a7f94e7092650043c795110c4e093c9a0905ba5fe4d046bd8cb19e0a2bac6a38cb09b3b3c145724d7ba1d24bd45a1487b8dbe21ec34f86cd02a628e69c28a3895234d0445e8a39968e2cac6d48b0090f722c4380870329c2054c2f3887b1dfa53fc00b802313ba1e2444a88a30e5e53c475191b70ff6500413792c50c5e3c142ac83ef145615e4471487b91621c0438194e102a621ec44a87390e5e53c4896809121e246da43dc8b10e021c0ca7081530bce2a4445688a710f613bc51c937e90f722b42f384c910f646dc84e849b28012a460a988b10e021c0ca7085e70f9a4dd4277849b003e1a6c0be8da700e2066c16585b3886e16ca51cc0c901a6504243dc01f06b521e62f392170926126ca00951082a722c40a987371b3e1e245489185088602323c4c8b10e021c0c04641539162054c707446d8e722db400d415382a628e43d888b10bce1c0438194e108da1a7c7ea86cd0d0a1e2443880171d46327467689dc90e31104a8380908f131ce46ce94ff16fe0acc19588710632027c3c484a288db22c4381870129c2054c51c87b90f62357423684ef25f2005c0448ea3264e32744ee93b3263111b651c81530f7222c42f387391b3a53fc5bf887b10e221e404f8d7b113211b4349849b26b20fb2236c09f0e72128c34d85870f1205cc23680769af7179c39c93bd114e0cf46bd869309361e5c18983e907de3dd43174d7b8e72128c34d878907c60c626aec8ab20b528e651c8e38940f0d5c5034a3991621c043818d7b0e5e02344588d7b0e5e179c45688a706b24ef40a987b516ae1c0c38094e11e8211040488d5d099246dc30f80d90cd2053407a814926220ca41198a390ef90ca6200832908e128e636f87f914721a4c2a48bcf0d0528e63cc94211eea0cf460485e70be619ac251869b09ba1e241f1831906360ca403b855d147251a452a8b29168e4de4561863106e2086c1fd8d431e4d51a6a34886e947330245808a3915ee2ad431883710436088472894fca8d316f45938b2b117e3b3c66b83fd0d854c4660e88e328d251c26bdc70102a61f346bd9371013e53c4872937529fd35ee0a987cd04ca22c4381870129c21b7c3cc8d7b29fe389c7518017100e276c01189dd1372264c2de89411b521c8c3fd876910de066413783a5044e1e2c5c64d7b82a61f3445887030e0253842f38441049e35746bd84ef01221e5c0bd8895282243c430f4d7b8bce11046ae81530f9a3d0439c937509361a6c0b991e3107e161c8a9832d262201da6aecfd50d961a1c159868282a722c42f38d5d295e2dd40a987010e063bc49b3878d1fd63c646bd809102f63c32a57c8ad0e5e13244df94af114d054ea6e93df16ea054ca6dc8b10e72536a309c8b10c25545e2f388ad0e5e26fc3ba941d114e3ebc94694af86b252ba1cdc9050735184ea52873b0c2535766ae8e38a94719a493b4e399162383a6aec8b10e021c0c6ae95132946241c71c55158f421e8c55a5513916222b4397941d0ef6543411994ff298f093c95254a3a946531c455890518b9531ea51842f1e8222c43808d5d107e0f6444a88992a1a53fca7394c50b0e454c1f243d98bce1c0c38088b1236e187c334814d029203c47f580910e72539c45394c70d360f6423854a3885e22c43808d5d1faa1b2c34387870d06228c1ac82b329fe528aa88c5e70d9a22ac313550f964e36a457e4d2f9a5e2b22a86c7011851542e064835aaa13093c3c8550786b21e1a71cce391fd5541639c84ee9aab179c00f835902f635540918bb30c23184406b5503888a4fc2a80c5e70c3e18943658a5b01e21cf48504bc386a62f0aa7fc7010e06006aa7ecd431a2d50562f39414a9f71a7c31154158e02154c548869d0e7a5052a7cc01700360102a7bc21f1a8553ce2f394f2a60b0ad498254f581e21892a79d4010c4521ce2f3868714b61844451873d01ae0242250c5e70c4e500407b84a110e553c607e809ea9df43f41f454118bce50448db54ed8e02379aa75c43716fd53a65c280f6a9cf126c3c654e58bda155469254e395da30f456c54e18042006427788d49abb1cec1ab930f1ab9537e04884e91e3153762209184a9b713b43c654d984b21e42a6bc08b0f2153561898c5ea9a70254047835928853bc67788018a9a30b8c16354cf8d26152434154cd9b2218c2a65c5a90f1953269978630a887510c1f654c7861e1e3aa62c3130f1d530e56e8a8d155d4b269648b0ea98312d4a5fc225156952f615d88250fe152ae7e894aaa9772bfc4258afca09b413459b54b99dea) (ReplayFast.packedGroup 6 0x1cc4a0e44078aa62f6ca0a44018802101c0a984bd052a004430387649473350c448476596762ba459e8cb515aa287c45f82190ff2203459788ad2095101e0a984bd052a00442f386cd11561a5c6c586950eca294a200ca39097a00440a98387080e10bc2008c7b1d1e50540544c6fa11e02a2203c6cd115620bc20388e294a7179c3668a531b164f7c2688c6f26a928e60a984bd0022367c14a8b3b15d20e6c21b8607167a32d44808ad51e0a287c44d88930ff2203410c8777165d12f60a987030e0212f40e58a38a10b241480350178546500a787cf0f07993f8e0cc8fe2897b2d5c0a987030e021b7c00885f315f62c9459d80a91b521e9c2de82f91b3e03f45748b3d1ca21ae478a81c70e3a2834541892b127a2cf465a83411e0a1fe44068b2f097a1cc428287f109c20a8c53481b70791389e71388b31f8d386e171888299bf1c0c38084f19b3e02a226bc1d309ad0ca62d6888280230ca436684f102a6004414a8fd50d3e386c4838337167a337c4404e1b86521b340a993d309e3054c0088329071e1b3434f84f11679151659c8ced165d114e9a0876c8653054c19481cb0bce004434b86950a8a241c6fa92bb1c364dcc5ba8e29269622b4653862308a60ce422c866900b2054270dc9070bce004434b923903a646522a2c32900220e3a26cc735045e1dda194c3290bce004434b869502a60e6c70d842f176605cc0bc84d913ae0d5c00c854528ed0ca600884370bce1a5404c8e29012a0ca426b8dc48653179c0088695013238a421b82610d2e054c6e58173291e405c456949f236e187ca4690f50f9605340a4832d06524a348a089d6a02f004480b90579126383a80bc01104c2179c34a80991c52054c1cd8b3d0d2e372c21b8095236e187c87a814d02920ca494689d726de13127a0cb8d1a950046008815303961c043818a389dff22cc5e14a398152241c1988e3c89a71c0438184c51132110489d817b09a513ce380817303521a6c89d94ff0ab1134e44c889507ce0f9434992ef058d0cd619a82a105e6220a262c35700320af498783e480231b7c262869f0d9a28e426286871faa1c04008930f27fd00460a9870109e600442628685023a1c0c4eb8871002d1316262815309a6386e5748b3b167249d459e4cb587ea2cf2269ce8500211316008870102a6131481484c909a24aac4ec817300ee275c117930f0e6a4212262c1530bce32d445988f711e2227c44d8011115a46dc30f8669029a052438084f308ea11e41f784d315aa1314186830f042e086450f4cb58022054c26985e7115a26fc0a9870109e6110426244d38e061c0405444c5915a46dc2f3861f0cd203c4048949f1c3512667188efe802300440a984d3002203f6482901680231b7c8968153196a2d5471880fd112623c445980110bce46dc30f86690292053456a833f074a415c31740fd82a632d426288a321d23d0424c8741057a0f941f780fd26a62cf207ec4c51e8203f49ce4f4182a6131487488a3112a32d47a085e7236e187c06c86690276053407a839723e220fc56a833f074a0dc4317821907de4c4c99583e6a1d31c0c38094ff00321d02262c153196a1312008c4a51dfe22ac00888de996b1c0c3808441015113160a98b551c6223ec65a84a5098a3bfe9a08cf2898b23ec65a92ab02e640a44ec84a502a62d542f389ef140e13143fc8e3119e71d445974cb582a61c0c38080a9196a20fc9a085e702a61f147188f410e0213cc70d8eff113233cc89d83ed07de119c231831313c20a64794c8bf088d33ce349817b0b0e02448a98cf29dff229c1ea94a09c37179c25186930a921a0c8a982b307ce01dc44c8f2e996b054c38084f30bce22ac4f7951119e20f543348a0701ea53fc25186930a92235c03b4447966a464456243d982ee35420a9c3d9088e386c4a583d902a6386c8c28cb5115a1cdc45885e716f63bfc27787df0f19386e1ec85e7115a2e8c39b815311621c043818a5b21d23ca4277937f0fbe03248db444787b2111c304c609129722c48c287371faa47bc81b887988720232304d1850e6e22c42f38b7b0d2e40dc0e9808c888f0f6439b87891c2e22c4380870329c20f6439b8a5b0f12054c2f3844709de21e400f855529721a6c0398f34888f22c49c8878c87b30f6422385db9162366a223d2f51162176c39785e7115a229c22383d902a640dc97c86950d3a1b3c7ea80d31c36507404b84c926ce4a5c304894b0f254be639794a51c521dd4a2d948ca5eb3a142ed52c58f4e2be22edc5db0d9a3f5434f844707b2054c45888f9120e22c448088f9206e10e4228845b1fd620fc97a94a50e764b1297ac83f0bce349400e92c5859a0bdc10c938525d9176e22383d902a622c42f3869516ea24042f386951dfe176c44a94a48c132a44304808ea42f2d1c3cd8b349cc30ccc238827b05ed2a4639c873b011d176e2f386971dfe074c44a94b0888f0f640a988b10bce176c456872f0f621ed44538a910d9e1b2c81b88b10bce240421a84471296157c70d946b254d2a462ed87df116222b41ec8153242d1f7e3b3809e8bb70f644588d9b0fbd111e458809703a6111c6a8869d00421ce424d85da8fbf0f6496286cd206e1e640a9869f15221b2c7ea82cf0d9e1f3413288b10bce23e4480843908a2116c2af858925ea14dc9a087df117a2a3c52c8b471656)) (q (ReplayFast.packedGroup 6 0x18ec3b68f08a15b22c40579341215a11141aa8259072a0ecc1ea50ada68213dc2f98e3307aa1eec127878f0e422efc45e9216a0b70114366869f0e061c0482d94ff00324e6a82dc0450d9a416c0084cbf9162134c65f505b8d3e4d0422983d500cf22c40334f2d89a603f26e2d34125fe36bc96d476da6820f5402985350f761db21eac8bd25b5011638187010dbe004427b85f307aa0114a7f8807002e006477e8ea3004627744c980371e021fec3cd872312821d448de8c030972265439194f71f39361624d8f3e980715b42b3871693df397c6a184e5007618da033c7bb049e300ca6f404587aa1b7c00884f70be6019c44a8893113222ac02280af1b8a12949b992ab019a384495689ef088a4d924f7cf091c6636144f78e31177d3c7e1cf8f75086e0e5a708d34119624b3a6e2c045015e007c00e806711564d041ea86df002213dc2f385f317123c246e28e3116aa3cfc5df888f1c6611148d88dc9049a32c26e4c899112600442f3839d191e02745b18ce70d3537164558893112a13dc2f98d85088a506412c909d27f61e3c28d86209b0b4d046c28799242e1e3c1278cb09b0b38cc9a08bbf111635ec31884dd26ea32c26bdcb430e462cd25dfcbbf1b0a15b42b393850e2e2caa022c06711560f543818011008a1294260915701222ea4069c893112a32fa022c06711564d0444c889307aa011478f80d3088a0e74a0c824d1c6232c422340d3808a3c241ea806711564d0436f801109ee17cc71980d31af638c45aa8891167a4e146ce86b90bc236126bdc8ab2682225438187010022094c2ac849b26ea416a129c893112a179ca00862101fa02449bf8255046b146c3c740fd89d2128a069ce3311561b7c27b85e70be601cc2ae8f350d36152404880fd1c622d54069404580ce226444983d50e0200442f386630c42500407a8ce7046a111409c8259049a094c02287c7093614aa11acce70cc622ac9a0883f112622546e2855900ee008424d852b0a5a014c11a87c725fe1e5c187831305ee4dbc6bd4dc599ce198c45593411126225436f855d0a92024428b82550f1e1eec97f80fd1af6191c6ce40fd9156224c46a84dd0be63efc07e45179e7e14ac29680530f8d03f67198893112a13dc12a878f0f32034e9998d8480cf0f542f3851700ce129495580d301fa369c6dfc9ef177d369e39085b71c6127be9a08741a42e3c1496a4513916227ba033c011215a3c24057801f003a1c0436f84f70bce46dc06c9401019203142ac855d01fa369c718874100ce144a6d3c4f71162229c390843727e2144e9a085f31c66361490b8e3326a636741fa8a6b26a60fd4a1b851325a936169a08bbf005a224424194210972265449e8d85270a4d4c6ce86bb07f624aa6c2d2ed14b24a0459a451787aa1c0c00885e70a2e12942609373255602443118f351b4e143c72b932d11c62ea67188b55177d145e380801109e617341ea85e70c3e46dc331940109423c7c2ac849b0042145c5b18ba9114e23c447b832d29d12ea6339835a96c71f1c02a852e8a2f22c484e8e1089e701cc2658f2887ab1c0c38083d529fe201c00b80191d46008c4ee879b0ff6250479684a50e061c0400c801729fe277439189b9002213dc2f38a89224232744558a072a223ca403984f289a71ce439d809087ab43a42208dc507aa224c47888b309a6454c28b817b1751134e008807300ea132c86291b702f642b406c8ba907de36121eacdc50882179c269915316c60f5428b4b6391323724a49451780221c043819153098a02442608e3121d24d0422085e71e5205cc34d86830a6e0a8c3f28b388a2718bc1b882dd2241134e22088fb1b8a43a438180110bce01d426585130d361524a0385171132134c1f683ef08c60af4189809117120e540918b631b0b50dc1b7833f26a62b6a5c4c0f10cc6188228bc4cb00ea01cc2f383d52189144e22080751b0a0044265807311f6371471890e926822e2438187010dbe179c349817b218a225444c85130946134c04883ef07b64db41c892ff088e3b1c43e45138996161c2d6855d00e6137428b85130a2a188407b93e3216636fc91250b3a842049c718934121660f94189830d05364bfc2238b250e3a1c5c31b819113f206d47678f88a167118c2348e1e9e53179c30f90b3236d371687484410e061c0400888b116fe44b4794855922a63712794c5e700ea132c6c2948701220d640bd8c5f22760c4c18683ef08c6391470d934122da1c84794516d9eea0c4c9a08efb0c4203641b7888d1e5144b62f384c109d21ce43cb84a30626533a874cb89287d386e3dd8298971320fc72b84410e061c040088b891982156489e8dc593b213140484cc18bce132c2bc8c1f0d352e26455801f0982431460f88d694a740aca1244bd9126100621b890085db52f41c34153993a3bf48b68f048023004420081530396294c17684bd0bce2e2404b8cc11202226c66386cf1faa1b2c5f185cb1c361fc2663cd8b0d2a1a5c2a6816d17c64ff2660c0110802054c0e58a5305da10e45c442ed915a1cc440f82ed19821ddc3f8888301a20cbc5254b89802210042f38dc51712226c4838cc69b8b12f42008dc51b37224c6cd4dc594a6054c0e58011097a371436786cb17c6172c825c90710fd37162f38d8b27be3712529c153002212f41c38407297a226c6d889008ecb) (ReplayFast.packedGroup 6 0x3247948091057e503c77f820f04121fe43bd87990f82060c17c8f75181210dc18c831b0c3e18ec3178371196a0b7443780f706b6094c01e8eb886b72b6c1aacf051591094e1298d9d1fce467c0db8bae84a72cac5778fe7082a2eba07bcaad1e0a2a6a069c067057a05dca1140c58bce187c33191b721ea3ca41ea809080cf179c00880450e6e1e241aa88b1057a05dc381870100ce22b4129835b0d261534069862101ee03cc0628f5b00ee509415a82f505de113c2229418889f10dc2388319049e0eea07bc73701ee3bd41eac071179a503a069c8990c2e034c06b8f45213a096411a40d3a6fe3bd428d80d286b71cdc2f394010fee188418994c50f763bea1aac01f0aaa3cb2129c7370bce198c5c4862104a603d42aa854d1dea01dc15f940f05e6359a033c0450e6e22c400885e70c3e46dc5d18bbf280203242aa809100ce083c77d42bd82ee1c0c38080451b3e507ca7f8089002e011c50784f1008905de8428045802205dc26784a506b60d5415e835b002205dc26784a51752179c022869502ee38a42d2801106b6133c41f809f094a0af4458878d0e4236fa1adc045073505de022801102ee22b44388fd5057a1b34456817d27a50b36118829882fb1ecc397941c82ef0af40bb93d502f905de0be86cd0d961a7c02280110bce05dc34e8ce7059a183c1ad801f07a90d6e0be82cd0c1e01142f381770d3a339c00886cd0d961a7c1ad802107ab156428e861886b705f4166860f008a179c0bb869d19ce004436686cb0d3e4e04274851d0a550b3602285e702ee1a74673801102fa1b3481b88b1057a20fc3658fd50d3e113c166835b003e156447c89010b4a0f5422d845120021eec5dd82f6889f00842ac85a526590d6e02285e702ee1a7445882bd02fa1b2c9c08739114e181c1ad4177802201140be86cd206e22c434f84d7112a113c0bb80a70a3b1eec1ea444f82fa0af402288b1089e240226bc17d0d9a011481b88b1057a4d0441f8fd50d3e135c00e82cd1bce240422d84510df9135e0be868d0022011445882bd0d9a20fc7ea869f0bce3494548844f114e03f447e929706b6082410783d50f760ccc99c879318ce147493b43d5a6820f520bec011008a179c34b8c1f057a508c008804510e2224c44a85e70d2e1a5415e90370c2601c426b935102fa1694a52801d0c0e1e5c3dd825a89af179c02286970022135c43846138bce011434b90370d2a184c0bb919c8c27004402285e70d2e307c81b887126821a5415e8a25004230ec2ac86130f7632c496d4c3b80220af42f380450d2e21c4449807302fa2f860e9890096e30ee476e4a2596e2289403b938102da006a512c0730a92023c0be48718bce3aba279c441203d114ea47918687bb226c47e42bd808a181c02282bd09e6004445684cf08a63f542f38cf30c4a0f7461d817b01e21a7467385a50a5614b43e0805487bb004415e84cf115a179c679862501b2011422988710d96372c5f087f907ba0e9419f8a250e6a1ccc8504d5580364282679c045057a13cc00888ad099e114c3668fd519e630ec5f08e0f0ff2226c44f8d3f0efa1f0452582f11b620f92679c0110cc600746aa4c3b8132004426788ad0bce52745b7941d045e0adc1ab87c1262d2f860088045057a22b426784531b9e21c627986cd167913ce00884cf11621ecca8b44538bce1a5c5d981731e510af622982bc89331e6c5984453808a38e215ec2bd0d3e1b3422942bd808a415c2f380450d2e05cc34a8bb300223ca4252931f1c5216949968b550932179c34a801117661a5c0b98f29263e38a42d2932d16aa0d5c6d384a509e644f447187f919e5011615e8fd5059e1b3434f80450e061c0436f8be118763c246e2801705f24e145a38a1914b22cac4388aac9b8b1c0c38080111b8a53fc00c8c9d004627748758ec69b8b133c456949f283a1ecc9e84c3b97c20af4366869f002201142f386631c4a4f425f0c2bd0d0e1b2c7ea8011008a133c456842f0d061e1c17282e911461df232eceed15b5128639785b6857b01144568011099e46dc06c85e72132198c38090f50d362f8461d8dc5057a128406480c50cba2d0c5758aa906820fd4708c3af0c5d197632e88b30ce63c7c7088aed196a42e2708d45716791976618865c996b2d1c1fa8aec986332d457444a18bce22b426791b72132198c87a869b1e5213cc250807128b6156469f877d00421f0411942bd808a22b42f38011099e46dc84c866321ea1a6c6e28be11876361406c8441057a0d64062913b07de30c432ece110cba2b5a618cc31257938467088ad90cbb50dc32e4e119d8e50dc93c8ada857b22b42678327061a0af415991b70bce426433190f51e5213cc87e8091034612fc2388e950f820eea6e2c7030e020044a7f801709e6156261dc8b10f664be25f0ce8500892efe3d98cb91bc208145df432798be0c9a5dfc7b30e5e378489f824f1fdd21c638b871903c61db60f08fe68e830c1c5f0918286ab1a7c61d43278bce187c8db866321ea53ba022c0450d9a20fc38086cb0b9a3f5434f87030dbe00442f9905b003a007c00b88710eda027c22984a506aa3c245a98dc5064e093c029829f05360e7c10c92d517d24b3a1aac8b1094a02bc3a0844506aa09641ca83b31c211d06252934109ee38cc1ea824f0f1e1c843a08bbe8edb1db485684528edb))) (q (q (ReplayFast.packedGroup 6 0x1e9c59d40d397361a1c46b40c5a8e62c1a022cd57160d004602280c5002205dc06986cf1faa2f8c483832a872322c439b80a681a7179c0628b7b0722034c0228cc7003200440bb8feb2726362c4eb439181a60984022438f9a162b22069c0c50e021c0c069432b866e2202069c045002205dc195804501a60042195c045120e004498a85e7066210dc818832b110e224c3678b85236e148431140d382ee034a195cbe300ee0cac44042558c8e1c720a3c17121ad03160628011008a05dc43d85e7028e133c2658261120e09541c786950d3a1b3c7ea8337194a4d449669238871f241c71485c7194a21fc19b88468563014c84a4147818a00440228177028e0ac402289070022179c6dd91950d9e3f543658337194a157a1adc5c711050c661ec855e8563031412ac38f0089053e1638272828f01140628260827f198c89240c5829e01143808703018a005c00881770bce051c3678fd50d0e186c1958907086e220447d9009113e11dc23980d7027e3d6a0a3c14f2052004426580450e021c0c062801702ee4aac0a3817100ee0cac4838437110e23ec290889329e505de3db81ca829f01143808703018a005c00885e7029e1b3c7ea832b1c2e241c21b81cb110223ec804889308ee0d6c7ad4153a3222ac20a7c0450e021c0c0628017003e179c0a38e17120e0cc421b81cb11f63b04449855901c1051e00f8045002227642ac85c90af24302091c7b70f21032642092b6818b1c0c380804510f6004406284a5099e032464e84550f32034e7f580a88193004406284c1099e011443d809101921a7c7ea832b0562385c48384370722072c71888810ff222f422340c9808a031481480110996133c43d8e17120e0cc421b81cb110e23ec44085211126227c423852329e5031638187010dbe011443d80110bce0314a7f8807193a00644ee8f01008e53e40648ea3115a1ef429785ad0b92156438b869f0d363ca40ce91b681930064a7c80470e46200c8c889c50f8614bc2d688bf07de43ac38e81df120e0ce468340c5808a00442f380c50d9e3f54342832b0192072c4838437110223ec804889308e611dc7ad814f028e1892064c4d30191031602280c51126241c81840c981fa09d412a8090818b01140088f29236e241c19884371709019e4499030808b004403384cf008a05dc06480d3018a508c6cf83d481a7004426584cf008a179c458894b230a1cdc5bd8d2701a50326062801100ce132c26780450bce1c0438180171b3e032444a8893113222ac30e8ebd0d26035c07f8123099e22aca11412381a6048c42482ef05d20c6411d824f04b23dd40a942898f462b0a0a9ce33070234bc56d4123813e53143f840d3811652c487987968193011438080c50e06005c6cf801100ce133c0bb94230022179c45887371746296c06486230a1e14943c640c5808a031406985e7080e091a069c0450022019c0a98123211e031406984cf2845054e0088067099e048c06280d3008a13c4a114123818a0e6a069c0110996130426780450bce22c44a591850e6e2dec69394b121e64dfa062c04500ce004426784c1018a05dc66f9422818b1c0c38088b10e6e4dfc3c48ef50a2232fa033c067018a3f54091828901a6224c44a8045120247bc21c801681a70314144860f008a019c4a586cb0d9a048c0a980d287ab101c847801686b7198ca7a4289808a019c062894b1faa0a2414a8765018a0114033828912961b34a1142bd95362b241eb8d20856b2ab475c8ada8513011403380c51296048c366840718dd091e04b85531a49054e0228011080e507c8478d54824701144a586cb1faa00442f38099012a367c25e85cd052a181c90f8153048e007c200889b113e293c09184f50d1a18442954247808a026404a8d9f02a60ad400894e50122503c27a82ef16c610dc8a04153852a00442f386630c4a14ac07894e509e9031600885e700ce1a5c0228871183e031430480d3915a508a062c01100ce415c4384067808a019c90f8067008a034c062889514b5034e0bb870100ce1b2c2e686851faa0af4381804500222e0c0a982b51ede296c80488a30e6e33845b183d51e8a034c2d9852a82a71c0c380815281a721cc39f8a5a818b0114008866314b61cfca804067857a05dc3818701018a22b40a98011008a0af403380c5115a034c44c889502ee1c0c38085e70512091c00e801f1e7e0d6c22283d516c637249ed88c287ab0934647435b808a179c7a280d70d260f443f74247912a0d6c79a82470d361f1c02a8ce71b0a14ba1adc07300e23af442485552855091e79a869b0aaa153404880770456091c1ad4289808a004415e8067018a22b406987030e02179c30b94010aaa15346738d850a5a14ac5b1829105120d6c04880f300ee10dc982435b91322254a1d40d38bce198c31094010aaa339c28b40c5857a05dc38187010022179c30f8663018a327477e91d321d60d0470840c5857a179c8db9401008a15342aa801101a6226c47888b311ee03141ad80f314a601da1add1b70bce187c3318f2921fa02440d18253077611d2129c7c122f5031606988f711e2226c0228067057a179c8db94011b0a339c2a685550022187c33181770e061c045b180c501e60cb47ad807708ee0bd4a1240d3808a0af42f391b72802155406c80110c3e198c0bb87030e02034c39888a7067a) (ReplayFast.packedGroup 6 0x44279406f8a5a01bc1cd8445888a2cf459286b518622302037c011006a2d441cd852d161610bc59e85250b1648e40378b408b1710bc01a923916511496008839b0a4a14b6303852d0b1600d42ed86190d6a4e1230ccae5164e49d45944611874a2b62037c6b50baa1804014900b117a01bc7fc8ad9067e2e7c07588091016343c49587292195181e01a86070c2116ce1a085d51a1e1ca439585b326ae1acc30780e30c060dbc1b883f100c624bc4ce8969097608a42de87a710da0c741368a3f20b91846296839b00222d4430846139256345c48a850f021e44aa308cadb0baa00d42ed8b4716862cac52c8a19151e19ac1d2833f26ae114c2c58aef23621c8c394872b0b661acc307810f01c6030c8098e228c1f2e2c48a8d1712a60a941f8860982ce0f322d9d357173e35c45c589570e1a47842de8fa28b1700d471c452d873600445888b0d006a176c58787fd1e0a38e4570452590ba13ca1cdc011006a14944828e851bbe157c296839b175632da1cdce31073514b6008806716a2149401a8e85120a21746dd8b550abe02a42c4866b16162c942968ae88abf2414217840511fa4b2c449889f0a462e6c62e454588fe180a296cb390baa29345418a0d165e4cc46988d83069e0d342578911001e24544d089af09ca4fdc7dd884f0dda37b2295c2e5058d149601a8521920a379a28ec84f1fa5145e4588251254901be01f803b00dd1446400831f10d1143e7178b8b021e246227cc3471f8113d63d387a9156913c639d8e0c898b1c8c8da44bd89622e42144c40105122cca200c7a92211072e0e58b330f422bfa1ecc0ff1c450cae5838b7316450a56570865115c909863978de283971e6c9624067806a0984008803500ce0cac0e58b0b097a0a545928b3d07b21cc42008893192d12f601a82610656004403393a483970cac0088067013200d46cf8441097a13c40e589011136224c44e84c509ea13e43ba8e290b02518227cc841106605cca4844f5813235d434a81731c525232262cd9f098913cea378b3c89e3019c1958d9f07b212f2262c4f1167912f6195844488ab2f7c118807688a71bb48e7432b806a40da033ce8523c6114c19580671c6200d42ea8ddf28110cae01a8441120a101447e889f0655114e8f184448657114c2798b9a82471cbc8b24035806a1c0438180a9006a0044380870327c20064a7f8017008e0224507832b193a289c25e80230246276c3c48feb0f321cbc75184b508a912f600b801926150cae19587030e020ddc7138efd00224f843c483410e42343a195c7030e0222c400893e11f8e0cac77e83471a1e1c84046432b920a034e2178b7e814700ec4a6403581a600d400880a300ce2d4436f832b05f22cf4227c6b50baa39446ab8fbb1b12422438b87190b1a13d2195c0a31649034e0088b0b0147034c01a873700222d4436f80a320da4272051c0d30baa00d439b8e17116200440338b511b3e0be436f8c231f76362484484dd141e1e349ba823b06261e643f887f90656113c67e8d890baa2d1c56d8ac51aee04442ea908900ca40847f380a30e3a0f1c537444f9b3a2caa195cc2315ca2bb4577944d15921dbc55988bf0e2e04448ef81351fcd034e01a87371c2e0044033843716a2367c36f89fd14e628f45838b0f16222b847288f151f62034c12c909d09ba18c431b8d4301fe19cc1c98ab7073e086c5f440d38022367c5708a3d14e627f439b82f90dbe2b3406984dd141e0c4c93787f081a718dc729811106063f9c8544067920a019c2c54035865600445a884370dbe034c01a89070662072c44088870ff216b4227440f88e611e48a982f5034a103a227cb3d164a22fc38e83ef1fe1034e195844501a60f6659d8b39164a402c59e439b96c22bb2069c32b088a175419580d31d0a34b2069c905086e1014069934911bd0cae1ec839b00222d4419585d51c2e22c436f80111b1242247dd92e701fe1374203844f0f221e3412c87212811113e2ea91e30f321ecc9a092db26a622f48ef87e71ec6513422792e486570f648f18e1700221c0436f832a87b3478c1cd80111c2e2c345878ae124ea2c421cdc4c50022478c70b88b116a210dc38086df1f76137446a832b0736537ca6a879087371b7c7dd84dd080e362461185d50f664d0497f92db07360f6435a8b3126ae44dc6758302873733f41cd8b2886572d447dd84dd116212f419587990f1a43c4397879c897b2d047b1950e86574b9c2ea90891b123eec25e84f90d6a326466b832a89f33eec26e85d52112362417c8b47160206646c185bd09c22cd438e872f036a427432e8a6e897b137461185d511620be459480c515ee2cac39784bd19ae498c2708ec7213a1e5c55d86bf27de08ec1d38111026a2e42262c01123c6385c4588b51086e0be438187010dbe2c3458780f916222adc76383ef098a13e471b8b090e5e1ecca628c5f29bd13e63d48ec707de2c1c3fe8a3d14e627f45798cab1a961c74433831b063e077c4268f2708e23e047178a9f036a06dc1da8e23159913d60da812914dd13c6344854489af2bec3d08b2e89a735ec8d844bd8f6a43c2227c8b10e4625046988d35112212bc19e834f068e1e94a818ab0888b0044585401380262bb2203c7bb2a110f661ea85d50f76093c31884dd0f210f56593839b964638dc55d432b95fe13e4a64417795f6)) (q (ReplayFast.packedGroup 6 0x1fb67e8821f15121c8c6768d3b0ed20d841fe88911256178c36147e78e5e1ecc3ba479d8c82390c7018717094a47fa3c4c5d716411ba6121896d12e2244404385df0dd2138c318476f913e228c92f47039e0a2b8a107c20f126518762ee89f28b671b3457186e515c90c9e3918d92859308ec3c84147828e2ca41648b0f0ca22ca40088b4916822b6452a8a8b0dbe23a44768c8110aa215c48e8ded134a53243c483270e521392193ca1514aa4cbc3c48633038e1cac8ac42c9828e0c9c5a38b2900222d245a08ad914aa2a2c36f833f074a1b342f388a911d23c0c79c8c8125e6407460e8983030605cc95595110c5e03641ff82dd06e1051e36f80110e06051c19386df002218745a882c90f4e16cc36f87e68b67004459f801116064cfc59686df26ee1e742d942c98dbe0044164861d9e6e2b72164c6df00221874164876f0ca23fa2164c61d0dbe0b243f3cf031ade10145868afd074a0cfca0586df00221cbc3d985d50c6213743c68791113e08ec27e837d0e16104475b83e702f6526230ec6df05920044596933f26ee2c0c3ce8b3f0b670cfc008933f16262cb45a28a9314ba287445487430dbe19ac39787b30e1207a43ee863109ba1e343c8889f04760df420885b315e2101427e83e507ce24e475b870b02f63ba430e47dd83d2114a3e3c0eb031e0dba3cec33f16062d145498a5d109a213c59f87b303d2114c318891d125a13744d2898f0f22139411d872906fa3e7421242c99152004427b8fe105923c0c6b78427161a29445938f912a1e193c1d2833f0e3a1a7c35b844d0f3a4bcc42887f914de522c43782d923250b2627b8fe125ce287452e8b45165a2c4c9bb8da90b7a193c19f869f0d6e1c743e382c910ce11bc3c587f9171a4bcc132935c8f8f0cfc2268edb109a29bc71791931b2e0b7468b444d836e06d41bf41478dbe00443818327089a1b7c0a390bc8f3b16f44338f030ff24bca0a3c6df1e6e00443b786cd115a179c6b783a5067e1e7478192d11f221014979871d183a077c0b99219028e4aac07a94a28edf1dcc474444d8ede004456e832726ee0cfc22687a70f3a2c0a226c01115ba0c9c19f9377165a1e74581865b00222d1436f8011165a2b7452e86cd26ee0cfc3ce8b030b7a0664226871d08a618c46bb84e114de213c3c582c88f3b1cbc45687b3099e1dec3ee9510889b00445498a1d0bce17cc3358da90b7a0664226886f0ffe2004817444d8bbe0cfc5498a1d115a1d0c226850509ba1e72226c5f3094a113416c862e8f3b142c2828ef3047609ac3c887b5158d11366018f7e864f1b7c00893890dbe0044193844d0dbe42f43b744998cb62bfa193c32709322ccc5948b0f0ca22d04391801116922b6436f88ed0f134cbc319837b1121126636f80110932004436f8b5125ce1e246b78b0d164e2b5c59891fb084e17548b8810f022217548e88a1126ae1e744088b8f29162564840479d94a228446958b6529160aa41138b808f132d4452e8add168a2cdc5968b13268625046c3810f26ae2792193c78916661e743d08aff00222d2436f88ab0d9a3c0c47692f3082222ac3668cc110860ba4291832709824a6a3cecad914aa2a2c5a08011169222ac36686df0e4619ac7818f3911d2393c979885510ae1fe45b287531e5625d44c591830fca07e416982aa8f131b7c00884990dbe1e2479b88ab0d9a3c0c6b792f3164e2cc43fc86471a56393c6b78a8714a228442138b650f3a33c4252875111164724154479d950e109c5288ded17de1e743348c63155213dc2ef84e51ca51e765938a51024e198ca568f911fc51e2636f8011168a2cdc0088d31094a33c49bb92f7165a34c48de8c0312821fec56e85f315120cfc71b821f0f12327c43485bd0f16266c1904789a37a300c56e8a93143a17cc76d884d0f122c0c25c8663132a27bc90247898b7a06645c6886e8edf004459f47658092142a24cc4990f3635bc59b470d96263bdc59b4703969635bc5a147018036410237ec16705591afe9bd8a9a8d2708c45ef46879012202c49546858036005c00c89dc8ce70c74717465d8b1e391c433461d8f82526a30cc81319a1181e1f78ec68b1707bc95f452d82f23542222c83511050e6e3c6824b0f990a1e39787b10f19091e3e6878c811b1294302406f8496471a033caed15ce2bbca268dae806b47d42ff4011811a01bc0338035088a091c8fb8435002103de2a987371dde47bc79081050f1d0046037808d0736111407b80110e620f4474e4011802201bc046839b088a00d407b8067048e23e448393a4848f154c44d889d23de1fdc123801d058903de01a806f011a0e6c2228553012e00445a888b1230a1cdc73794ed0bb610448f787f70ff20a1c22b845d020a3a448e0878f0f2e3784952801d1eea1e6426e866500b2091c09281590ba638cc7928a57175e03da222c06f011a0e6c222852c8abf3c545fb921c888b00d40338731088a22c443c91848a5b019c2968d110a5a00441cd803524724e92296c06f00ce00d445891850e6e21e2292c20d04b50e6e03780350fd90236217806f0a4a226c44e889f011a3a745bd9009175a494a046c39b006a01bc63d8067011a02a2292c39b006a01bc033808d289113ce9248bc8873700d42af408d9162461439b844311f202342a994b723de23d2037c06f0a5a00d46fa89070736) (q (ReplayFast.packedGroup 6 0x6c00c8089002e0a5a176c8a9104e1cc47be4297873e0e9c5fb8a2e815b22c43da872f0f25010610f85e3112100ce00d8019002e00cc1d280ad145d00ce0198041100e30c447a40419862493400c801b002e011c04480410d0a212c05487010f721e42020c807186249340568fc7067e006c00b8019191a270c0238089175e1044020870113be02a2020cc31249a201c52380190036005c0238089186e02a444d889f0f2239943da870705762eac4e84033815a3f1c19f80170032006c0208d050112474c01983b907de0db41b7821901b20a5c2328150815b201c618924d0036006400b8e6b264100ce00c801b002e00cc51582ed23a60ee464289c1186249340208089124e32542798b7713860f941f39361015a2e6c163807721ee2df436e88c30f76027c2e7915e89e730c49268019002e006c8e983b9124e32540118c85138213cc61b884b082e226c449868513863994658936107cd13ce618924d186a201a019c807186249347358c31249a201c00d8019002e4c847e389ff05da474c1dc801b0032005c020808907ca00cc16380ad86660b9414b40338f9e006400d801726420bb48e983b9190a2704618804107ca494c15d854d09e61cc40568033290113ce15d88070036006400b84f30e0e0e1a279ca331c7e33f2176d1d30772005c00c801b190a27044038c31249a291c4dc8993006e228c44c833d113e249c9908ef909e63f1c0b98cb5186a316c20e87070dd634642278c3705a228cc38082ed0d0932d600d8019002e28ac65b80231962271c3424cb1a492325e5be88e2924f201c6188e6b249913ce19e88a523a60ee400b8019003632144e0880718624934523803726423be47e384f3193a3b8462d87070d2e1a7c3758c3520aa1c6420e8a6e89e70fa44528899114622e465b84f3028e492449388e289e7227c4528899114613cc6a84c85900e30c49268a470036006400b8041006e341433586e5182623a4208830926423f1c19f8c5b1bb2270c30e91d3077232145158405192e32541f38023113e30da64bcf7902fe06740a84c858dca1a94637cee120aa29bc38c47af8d4a1eba618c0111f56006400d8017186130ee35091e6986317741378891015222c439080190036005c0238089141e1e4c34287b50e46274260fc7bb0f21277e3dc89de97ef10d41c94bcd8352237a523c0190036005c78047678032006c00b804701121d9c3c880a88ecf1f7c3b38a46975b0ddc4728807002e006c00c8047011222dc3838f010f222eae1d28e4f0f321bac19f80170032006c4dc8993006e23a476d8bab09ee1edc3dd8023264e21441128b6506e239fc85882a9112216448c887550bbe203c25c4bab874a0cfc37588e91db6393c44e80170032006c01b89db17561ee45d68023145621442de819923121c747d5861d14dd2eae3a188930036006400b93270f9a08945d58a1f14560fbc5e4c9091d552efe445801b002e00641d2837711ca22dc02380890f22393c19f8edb006e3a8c3d887b30046276c6e38851100e16f437581990e3a3bb45374bbb91d21bac40342698bbe09a25d6c7a10032006c00b8bad177e26e44c9803719022eec35c86bb16ca021c5c789d3103222fc16e82d91a963f4442c4bad90a62eb25dfd1d917592eee6d78bad8e022eb40544bab93b6196c5d54bad802e006c00c80471a0a022461a84110f221edc3dc89db264e2eac51788b5073a228c9bf4bab9a3230d418486eb002e006400d89b9132600dc640913717533fcc7288f27215643647174b8996261ad45a54b8390023d3a073c0e70c012dee916847096e72c84845937319e12d8e456909094ef168ca5449cb80222b3c3e48b1c903729dc0088a92816b175c8e588bd0bfe0b840c9856f1a2e018c4ce89cb16e602d41b18b631036224205ac00b016a495a5b9c5d70bfe129c5b1c5ff0ade2e7c4a58b8a96c31bac3708a9195ba00445674a83944e00445124a73854e0f2252dcf5f1695295e9f78ada94a7175458341e983d200444f94a4d9eca2b6a513cf3b1695289658b8b1f10062c6a503cb01096a2cd24f9c5d51ce127bea62852493cb44f44eec35907cd275e1ab9138938b2b9456f900d15d9266e407928686b30d64503498f8d4e50a24b6c89311c525366808b1f16561a84588481ba3021ca440d494ba2660d0c6f4881a9273126c499d4a50ab1041608287f691fb076438348f7923a26942ea8d870c62253400584e490eb423458946dd853e0a7419982368a2b1cbc625431989d2130c29741cd915201dc60e8e66822b014c1dc887b06724abc633824b011207bc47b811500e20bcc17282f10462398423d81cd03ae10b421c89090cc6054407d80cb0632145419a4319803e1b740ed841111fa3214a06831910e923f6208889b0fe24d8ca0688759ee223b208ac05306720ee49578c67049623dc0f78cc510f601dc11b81151cb213a4261852f10ea162c23d81d70352054243ac8752552224c3f34115877203bc08a48f780e601d42e482371082220a47acd19249923c645188a509451c1e38380110e15235e2c286d891ab07c449a48c3802200ca423c5d5108e180243dc24f10f30cb414f487389d6170c2974849963a374c594479d8d421b843ce48479a021a8458f483f81320254196829f011611c2419c4a525c5045608a81ef1d1512761d783450939) (ReplayFast.packedGroup 6 0x2ad64848fcc818f2aec1d78a971eea0e7c69280c7002200e45598ab5158a101451b817302f6349c0088ac71586271c5604d2796fa2db6747923705252ad655d839f1eea0ebc54b80c700222b1c692803915660d443758ac3157e22d49b48e41244a0e5400b811704ae3d841498c2116da2ad434f86b529522adca6584c9276d2ad66d48daf156a526455e40c79572349455d86470dc2031c44f8351156600e46958d27158934ae69291f0818f2aec55c86e10c8e34946938ac5069600e45598405018d0d2e48292bc818f2ae43708647158628dc19d81df1ef21c6463680d5022e031c34f86a1156a0e5c55b88930695349e35287191182342c0ef83ef15660cee1a8847106760b8c1f2433b86a20cec18683e49a4b10d42148ac700fa2aca691c8b504b90da61b486029a431cdc91f4cbb8eee1de43998cbb11c51db638c876d0e2d057e0af83ca91af237c46b88dc9a23076c3834d078e6a08ca682c72f1bd533ce28692c699bf11d423d8311067533464b1858105d9331e2d481d9002d33066608f730766331612887b91cb648440eb8f1b24661cec3c88117198a48ac02b8335046e0a72662c2510f721e448018017065e520c70d8519292a220a660c7b9116a094439c878e94eb22a48324a2f8cb203a41d788111982180c53a888f145d330607483af005e1d3c24e8375032e45a2256c911095a2e3a65fc7f10fee15e42ab4cb78766309265ac43b22cd32c620889e4994f0f9c29181a100ed3276079808e87470cfc1d14bb39b162ecc0474c0f8bda303a643c2c3249d32165688dd915c930de2f585e9011e225c4508253899e094a618caaf10962aa25fbc01704b6436a082c737020a283a049c093162d2fd639b85791c321e325f8d1fd14112f2e3c6827f0f2d0c567488315177f10b400b428d851a11ea5ddc5ef146317b404740938f362c72048c7b906720a62047c08f0126024400b49df917a3ffa1c1c6690c4103de1c187f910422d2c518838301ee1ee419c88871046454c4108b4b17c61fe45968a2b1cea2c840b989df194e1fac6da811507d21044a6149df969639d459089930d3e2e242f3869a932722f45a548258f7248ba07bc90901ed17e62ee8bf481ef2cb45158b4b07061fe440f8be3104a03dc449889d113e17e45a58e751642264c5c488bc93271ee419c8bad145635e44c949c38476277a4c9d4c31e0a10445df45f9a5ee060c59b8b2d16061e8473a8b2117763f542fc84a51e5d17e656e8a9314ba28743a88759111622343938725117e22f422982dd0d724ddc30940f796960e0c40f882517c61fe43dc8b2d14561cdc9078bb10f1a092c4c98e75164252cc5e589c30bf203da5e5cb2d1cea2c8400b84ef0936291c7ea8bbb8e1a4b8a4c9c7b90e6e1e3426e8bb1047628ac56e89ff13250e0e3dc8339175a28ac56e873711062eec11d83830f1a13742d085cb132704545578f09075204247624383977608ec19c87b911062eb45158add0e6e227c3f7859f21a6045455783a902120e0c1c0899308220d1c5908bbfa7422bc25ddc3390f72220c5d6873713be1e3c2d088930b961fc428c850d053619c44f04bad8e6e208c4418bab8ae61fba523c16d0d3528ce73c81ae94633c145784a2f832e2fc2515c8b504a21ee45d8462991264a82310c621112e18a2098c737120e22c46f381310b4e436c8e18eee93ff13ac7a449dba67a4d724e8c6330c62044c04184e49387026486d94cb0f72096a4e0cb090f362c3a4dcc2e30675264e59692f71ba525b63de922691eb081412d47d5843e0024017836d03263ee23cac91120be1512380c7d50cf11a1600886850fe21fbc74880751c311a1600888291056386474887f681c33f54070403d807600f468f8a30852f23a418488ec84df191c38c40a98f8234fa044d11d0eea011e2c08c86806f160c30f40339c96188a011c61f0c46160c3ca401b95ae360c56940199d7e2c2200bc0231d4602a400d8037249a22c400b8019008e1cbc9bf4023806e493400c8017003609bc0118047015202245078685006638dc993426f806e49340088fab0032006c00b80470152022450788b1052e00cc9938287276627443808a2b120609bc5e5822506da28cc1f78cc88e0300cc9938089006e493400c801b002e011c0548a0f0f2225b43424037977600dc34288f5193a02a401993270032006c00b80470112212c3c8870112db1e643d8828513a11d9e40488bc806f2eec054873700664c9c1d68a4711ea327400c801b002e011c4dc8993006e02243c88a1326fe1e647e38e4f067e3b6c4e187670bea44dc1128e6906e22e3c68b892b21622d944a191810b36164472980ec8ecf00cc05487370032006c00b804726fe227c4b6808914263f1c4e188ed08223994525833f11263a8c5df8d0f112228cc2ee876713821df441493a0938700cc99383ad067e3b6c727801b0032005c4dc8993006e239c2ce8e2316ca043c315889105522efa4b6c01b002e00644e1803300f9249e1b8836d03260b8463048f59776005c00d8019015200cc02380890f221e6447a868510961c043db87b113b627449d484b5183228ca47ac033002e006c00c88e50152011c044873714264dfc7e3889d067e00e438389c31b7a46245d68fab0bba2efc4484807980617fa36ec7f912d913ce2148d2307390a5e01993271a0a))))) (q (q (q (ReplayFast.packedGroup 6 0xf7c3e7882d16fa4e8c74782c102d605bc58e808f002e1b9423e8589122a26ac3408a790a810f7e174833f15b20cf455a8b3a819b143c21489e7146e101444a8893112e22a445588c9118e30941ca80cd03a23adc1898017011e211c163807500e20b8c0bf8471295239ec7a38141027a136c1ef8f6c908f15443f7450f8852279c51b8405279a11cc23a8c4113720b8c03b850f1126309465180cd011e0b1c7bc882d246d143e2028c5d11ba0bbe2c2847508e6069c177807689c71b846d89146820b1cdc5278104852749cc9544247848e198c9978b0f09ee191c093829315b2114c2718011163a1b843508d491c06479c13791e10b1a17040c681e512c226d2271c647048e198c587884905262b64087932f08a60e9407f884709ee049c5458a55142a2d248a38dd91f760cfc032895f0d421acc58e8ba90772014c4778c551c92138c0ef81e502a2255c4ac80d90a1e39fc301802f097531565458a5514de4c1a477c41d1db623ba5d4c69f15da101445c932f161e2a2c52a8a1515862ea406c85fd1b9231544548b330f460894493903298ab238c3fc8c97183a4bfa5d4c3710c0646f483c495f8c8e3eec721826f0e2e46f40f2858d1f26255a149c647048e198c587884901fe211c4af8293169239ac00a825116750a4e1da837701fe4cbc5878127002222cc6ef8b1d184a1b7c3508aed052609ba4afc3b50c8e091c3318b0f109203fc4238b3b116a30948f991f89093395442480111691084644d88a30732084462a4847848e198c323895f0022211a4afc2470cc62d1c5878b49228e113e3238297089d091e32381271516295450a8aff0cca17cc6e38ac3022e0e9c1238b4712be00445a491471a32393c14b8ba91b960cfc110837092bf191c0938a8b142a2c7442486e11fea1a9473a81111ca2230413782e11f11091e56183a706ee17cc45c8247120a2d248a38dd91bd5091e80388b915860e9c1bb85f3067e091c5a491470072257a123c33f168222ac1d386471516295450a8011163a21242ee8e031ff60444087889109c21cac391891512222ccc6f684bd04822bb495a837c822f2cec56c88b5076a191c08b8b4900222c7442480ff184a2bb485791f3168d045e37588b5076a191c70780ff022e18dc6aa8d5109ba091a6aac72f0c8e1bac45a83b50c6618dc42485d309ba1e3484e8d6b0fbe3554707cc2528a9355608c81171aa9371e3328b3b1b8a2d248a38dc715b209447359069002a381e07f8647133e1dba6e3cdc5169232346e383771b8a451c5a485f3074a37ae19f895f9c9e257a6e4c1f12431257e32381271516295414b8dcb26f20dc416e8de307fe260c4c48e2f12be37226f1c18f032e09ba6e5c2970c8e42c46e58195031a09ba6e5c0ed127e250c717895b1b9307946224dc79b8a451c5a48aff0c8e049c5458a55142a394472782971fe642ac1d2833f07f63b9c45f4dc596762bfc3238127151628540088b1d0bba1b846e28b470d4a371c1fb8e75118219ec424826f05c23e644a78f269b8f004458e8ad905f642bc57643f78d4a1b842ee86471ca223042298ff504de0fdc7c44dc59162004448290851682371456c83a5067e2b6458e85dd1156191c5458a55142a224413487210e561c8c701884916661374270810f0f6a12f43c9891115da08ec95a94e29b8b22c48cc4dbf81ea1b3c3114dbb9c9620bc15c928a9b63004458e4da791be1b5c8134d9f8102020c42c4847961e2c745a38b290d4a2a2c52a8a15016a211a6c5c1db2961361680a8b0e9af30e2c68c4d7596ea38a42cf80532565359e5b08ad09aab11b40474d518e721cec0474d2f87d644ec16344bda262392c41e9212863b0c7425e903c9a5b214c2374d2b96462c9c3fd8b2897bb1cd45ee4d2392ca11ea62fc8210fe1308603a80710db234e25b6c5dd159d29de7038b12945b035c04746bf95921afc57042c989ba0b22109c1a122520f9c10982c682370d0457840438236010a3c4c7891625011e023911c861f0c3c44049ad8b2a0aac4bc89ad010e1bec63c40c78f7a517204fcf75018e027c55987c900710a4e63a867a813f027c55c8abb1eea0d4421486e10bba0a4c4f38ac50d4a230433d83ef02ba0fa2149cabb1eea0ebc54b8647013e2ae414988b5244a0f6e07f8dd285270e7c7ba84291576191c04f8ab9145a0f6c106829287b73dd4214809f073e0f6a516c31305250f6e55d8ab90c8e0974149c39319ea03fc8bc8ac6813f0ebc54b8f75073e004401c8ab306a210a404f801d022e317c1c983970626348a04fc0111eea00e45598429073e0d440638a2d07b62dac1f2817302f234ac5b68abf26d22ad419b82b7002e0a4c610846d013e29dc4414d2b88520d442918be3157e2ad645a9369072a095c16343db945a2aec00880391566031c1f79153080a2b1455a83db117d349e441846710fd0f6e3fc83db0a9a15d42a48ac1011e200c55e8a63115a1cd4461877487b71fe42f380110d2a1a6c388870b0b460f6c2c387f309a234965608803157934363758c35052e465c210899112be39440f24ab5a3aa2ada516c0111eea00e455980c70d3e2ad45628d0d002200e45598f75018e2ad45628ac7157628b469286cb1f0a2ada692cf75002200e4559842916d605cc063869f15762b1c1cf86eb0c8e01dc19b916308e1329e2c29009194d) (ReplayFast.packedGroup 6 0x272e3d08f2a8e171c8c5c0430b8d7a438c92e42af86162b944fa8a6b0e162b844568ae713961a9435c86bb15c6004457882af0cbe0ebc89b8b8f13421bac61a829716c6020c0f08107219248ec38e86370bbe14042724b63931a1082157cae50c8e2b24572870b15c20c2c4e586a515c600445788a9b0dd61aec35c88ad15ce226444989f514d628d41da913711da0a5c5c78d17082242ac4d98395038208ec4b58297226e343438e8c450c66222c4478d43043e080c95882af0b821e847e849cb8e162b844568ae706162b94564889513ea29ac4e58b6315e22e4c6d78aed15d200c455987a311820fec1fe85f5171e25648f48ba9a32e07925cdc6f1232e1c625c9c64715c92d8e4568ae71b5e1f2457649cb8e162b844568ae706162b9456489f514d622f468988171182272c5b187c915e12d8e32f8c130dca2d7414b8a8093970c2c572870b15c2197c45e88ad15ce20345359137102e27d47708b8f146a272c578905516ba2d94375829696bb1bc492045158f6a1452385c30b0e162b2205ac0b523591c2e57285f326521c2c54d865116c62d745784b63876a22644498011086a2b8c1ed839696bb28d47c2430b95ca2b2457788ab11522b84573865106162d745598d470f460eb45c88d6500ca0eb43d189d113ea29ac51a8b6f096a2e4c0748b9b0ea61c9c5b19142973712bc25a89d1172227d45358a35173644cc8b44b9b85c20b6c1b6920328812e4e1d68d3306e20dd48b4888d05c246425b7c3ad0f4640cc3aa92e1103a0b848f24b5d95da22540188ae88a1312d48a7430b95de2b941858ab315921424578834b886a0d2a284c8ab15c2142444c926d15d127461a280e306e10c2e4558ae111522b9c3cd865113ea29ac51a8225075a1e7c5ae8af1172201945b7830b0dd6395407189d10552476461a829727712746112879b232233e43aa899b095e24ec72f89d09723222c447859096df0eb41128d9719d62234517919096bb2b844fa8a3500222b8c2eb8ae5052a1a8403290710bfe2e7c25786e114512d66577833f075a099445484011a8e2b9c4558ae113ea29ac51a8b590f3e0dc41d1819301c62d745c0903320a21c9c5b1d18122d20b64a204b5d95de22ac57082651152351c1d6833f15ce1e7c4fa8a6b124d2d664548d47143d12b615487530ea2087c2564ab595a61e6c56c410d8fc61f94427884d021929ce1a38915122237b495a8a72951f46f425d4a8b8c4617ac07847838f06095c07d88a694bf2cac2de8b46863b195c18e4a5998462f12518c6b5118927660ea8be092c31e6c64f495780422f72464c65b18d913ce1bb84f28ca705d4a6945ed8ca650b2236c5ed08d921261a88cb48bd717a45b1416f96b24a7a07dc5e901f5023e0b7808e82d305a4047417582ea023a077c0ef011d03c6078808e82f705ec04740d581aa023a067c0cf011d032e065808e81f717ac04740af815e023a00fc01f01f505fe00f817e8243007c090401d803a05fa08fc01d023d049600e81249057209c59e425f81320254383825e8a87014c5ae43d18dee085e0888d88841f0d6463b419b834a066c64340f397122cb2070c011104e035c415873107a2150c45685e701c2211c9e480d70ff236742a188ad0bce20ac06b8fd50022207c81581830ff203cc09380f51b7e504c31d820f04ca3c144fa8a6b15da2bc456f87a70dd6346445f8da910a60fec35c8f40841f00e49ae8aed146a2b7c3758d1918da2144429919714dd03ce008873107a2150c45685e71056035c0708847103e40ac0c187f901e64d7401c945513ea29ac51a8ac9117e0fec45e8c8123b22e5c35c8b9081e720ac2a18fd5115a0f4406b8829104e1cc490080f3041e08b41258cb9042e133c3f5866929e503ce41580d70a8603847ea85e7115a40ac04780f30479211e45a8a5f1936023a385c6b519c917be90680a68a87004441383d101ae20ac41487310a864e5c9008c4b2791150e41380d70ff24daa287c0ff16e105c60b8808e87a3209c06b83d081c3179c45685550992038226dcdd926f906ae87f8b1081af035c26d902b0ff222fc0b983ef190e00443fc81ab03b6373ca31870a83570fbc3fc83e907ce1fac4528dcf0d35035e413881f09b640ac0b9882b10521cc45a38b2b01ae2c442f38fd50d3645842aa87eb06b234441f640d794b200445a58a190dbe060c32881ab01ae2b6c1d284270a1e1a7c3598a8f14320ef40c1854305ba31822a1cadb074a0cfca42837101b23722287c33f0e321c5c22685b51fce0b741d18a6e81af05cc0d583ef190e1b7c06b41ab8dbe05cc28785ef15b6035e1a8854326be518c34f81ab1b1249746d480ff094a2c0406b8b6e8bdf194452c80111696060c19f83a523262ab41b7842701b2372434f87190e2e11342da8a6e8a8705cc1a88cb5002e13f421e81ad07da1fac52389d91461136e81581731052136c287d153190d136e8158173181e0d6441588271766136c0479009035617bc6dc44db97664d7c2a9869d034205ec03b8543011d0f7e2ea864118550b8e4478b92819b0cf41a0833f15da2b642028429146e279c0ae850f120a2ca45a480cd0d3e0f7c171847103be451c13743df8d3e2e6c7258b1d161e1b9488a40cd867a0d04576833f15b20334287890516922ca451b815d0852279c20283450686223c52a8a1511c6)) (q (ReplayFast.packedGroup 6 0x10ac21b8a27187216341a38c5b1b8e016c1fc87d309fd061645c8185080f101c51341859e2e1edc6a888b90ff2004491c90c1144a1b7c2d689470cb606122c6caeb10062b9a27fca5119a5101e45c8f170f7233ec3db84ff1aa1075e78b87f91172075c27b8407144e163467d84fe8b1b1ee40188339071a1ce47264519902e202459844078f923c5a1c6c7b904a21e42188c2971b8d075e45a8f170ff235443db831103ae29ac4ff85c7110622e478b8947071a241c513438d986a104423589c883af35440eb8f1709d222d43db8f1883af3c5c6a887b7071a075ca6c801683af101c66a85191172075c67d8d251e2e1edc2c688031be62baa2c6c9470c9a22e45418dc88a333c5c3db8d69087a194a1c6cd51071a101e1da929f062222d42198396871b13746a888b903ae33ec6928cd5128e19247019387144a00445138db921fe394431b86310b1a508401d80bd1116177c40c88170f461e940318e210ea90c4678b87b70622137427584e9071a335407f88b90c9a18d42ee8a250c6e00446dc8a26871b22d408c8ef107c10c4678b87b71ad2075c45a88b91e921e4478c8721114609641c6945128861f244ed41d78ff23c5c1d98251200605bc3db8e5b2422075c00b83112906101c28c88828c8b2cc44058a7f14121a943228dd30bba09bc0da8f270cf6253c49d90931f320fdc0894dc994fe2cc44048a09101622e44a38e511a2e3c5c3fc858d09fe372451385ad20952a0e3758fad0022289a2c6cb311012202c53f8a091e2e217445c8e5100c6345c4da8dc90b8216346218e031505372653f8a49166222e438b871d0d4a07845128011144e407468c4db1887248e2343c017066222021a4c3491bd113fe3258db9128e50847288ff30d0e415427f49479b622c8a343cdb90c9615c4a1088e90d7613fc42a8c4509c22844598863710321e8448d8a3f12ba04b45d444ff8c9623a414b88ed1e2e217445c8dc7174a465c20f81c10e3a293431b850109fe251c5988a09165e2b9c4058687171e0bec5ff897d223234924a3c803103228444a34dc79b7e2cc440c948a9b7f202c40194889b731bac9748db190062c9a6aac6ff24d133ee67d83ad1a49354657e880315f133ee1d68ac4886710c4219801699ab2aa44018aa496df241c43f85a30bb529ae3db85c710fd034e48380d2861f22c43d8902d120e098418788f4946b1b946ec41d1946a074400e4a35a8a207440bf49c991363f12227cd171336089c3ac42bd8f76230a0ffc9f514d628d415e8adf089e195467d81ff11522b9c3d084b5055e17fc7e1860301c6252c4e48a3514d627d415e8adf089e195467d81ff11522b9c3d084b5055e17fc7e1860301c6252c45c8895044e1d6440882e115d22bb45b78a1f156600c456449c99a2e46049e2494b80c215c42b484ad20664d12157c4b50f421954445875519aa0894113821f2022247c68b85710ad6181428580e9009907fe5778cfb057a2b7c227865513ea29ac51a8d51055e2b2471983a5173e230445e83fb0ff2355493185ff112224ac68b892f094e24544a789c912961cac0ff8aeb06fa0e0457481c102ca36c45788011121e2b8c29b92089b630f7c9324d55889e17cc99442af86ee0aba6a8c44f0be65132689d19703cd34363da88c299f7113c67d8ae711523b2c5774cfb889e17cc15e8adf096a03ac32a93290c05113e2278ae88e930cfc7e5444f95c222b457388ab15de224c227874915e236bc576890719da486c575813127e91d262278ae1115a2b9c4558aef057a225445e8ced27821fe457587ef196a1d241574cb58f720ce45eecdb511051d2657088ab15de0cfc1d28c5b14d622b4573913713ea113c45e881711820ff468b8a35237e38bc621892f13022034191892b1286225415e8adf0f42224c5598d47142e0dc413880ed047602dc3cb889109ba1d249f58504889f2b844558aef089e2b8c0088af115ca1ae415783a5067e46fc51a8a6b13ea22ac577801115e20abc19f83a518b622b457391371dc2345c15e8adf0cb638bc85586ef11d22d662cd8e52889f2b844558aef0d4a2b9215ec4f7057a2ba43d987bb0f6e2d6457088ab089e2bba5acc5f3057a2ba43db8aed0f762acc3d988af11722d6415742bd857a2ba23a6c74d23652ece8f385ff173e45aa227cae7226e2bb43cd8ab31a8e17d465a42bd99f62bc41578893112a2b9432386eb17ba2b9c5d98aed057a22ac5708fbb09ba3d2215ec2af15ca33ec5788bdd15ce2ecc5768e4f0dd60ddc449889514d628d4577844f1c661e3c4ff83a504763ae415e8dcb022a351c1b84bdd8dd622b44548ae1089e2bba5d9caf115ca1bac3a18e4f17661bac21386471c9e29ac51a88ab15c24ca40328d8922e62f744ac908116c933ee5728893112a00445718cf99c0a1e3265acae713ea29ac68993c1117e39740cb8f50814f39041da80a708624da264fc895189531b62d38d1098ab30dc91348478e6e211a620c1d7023d308e1028232981f08641d14be1843e2e448994bdd946a27d467d8c34978b0f1c32e4bb395e2109c573879b0c8e21744fa8a6b146a2bbc5d98d131ca222fc8ec88c91a9629bc16c8f8097672b9c323885d13ea29ac51a8aef1a263e2c6d78e51117e1ae48ec8e2f132a345c16e8e5c9727094445a816f073916762ce82ff1c5d2d8e21a83b308e5) (q (ReplayFast.packedGroup 6 0x242c5968a93143a2c0c32d85bd051a129414788ad162603cc3028ecb1b521c7c074891b0372429a147cb2d1606196c5a485bd0f4e242c0a48b4b27060a34252850b166e205440987f91526287414788bb1b521c7c36f81b9031e246c4ae81e5009604bc5638605162613242688f710e622944a2c428f82922d2c9c18b370e621fe45b79459051e03cc460428f84322d2c0a49383165a2d245818b6f166e242c146865b0b7a1e9c252850b102a204c5498a1d0992134418a828f264a248218ac21900962b1c118822d00ee0ebc5f48a1f02e22bc425f8adc851f0134132935d143e4e8c56e428d966e1cc45a5881510261fe414688bb14b603cc91b88ad0bce1dd43be88c30432211c50f8adc851b2cb458185bd0cb61e9c59b873116962a4c50e8da90e3e077c0dc88c107de063c495891b127a25740f2812722fa2cdc50e85f3115a3b943ba877d00962b1c147828c8293264c0798b37115a1f7c34f8a5b0bce187c0a48b030cc6354483b8d3f01c221142bc831488f71c443838694862b2cdc45685e70e2a46da0a4cb3701e622b43ef869f14b6179c30f863b236e2d2c59686b90d761ad44858b49152628743d385bd1a96272417f9077062a01d445f83ef05b22e344958265127a3b940258aaf029a052466f431596921e9c5a58b37115a1a7c2f3861f1a9616f48db86b90d761ad423d80e1246e0c5223dc31b0c762d243d38b3716962a4c50e88451a1a22fc56383ef05b224ac49e8ee500962abc0a6814908f521163ba941d10891f7e5a48b2d094a264c52d80f30fbe133c58187a70cb616f44e4850520ee166c26e87a71696196c6a582ff0d721aec5498a1d14ba2cfc45f87910f1a0b6411d88b5171a345c56e83a71c5e3bcc22943158f4e2d2c6a5831b115a1a7c07094590fe23a7410382e5062a01dc5c2817119961b7c46481df146535a60798992906720cc3ba4d518f66230a692c7f903662cfa67dcc03237a33562728fa90971330e3939214997b16d44268960991f094414c4c618f762cfa5cccb992246369a61ec8ab11bd301e603862e9733236c5cc88de987322a48984bfd923624ac4aa8915090217ea5dac2250f520eb4630840705b24604a204b6f94b623045a54a47977606b40d48a470aaa28b2293c8b526d2149c1cb4b69831e064c09b4a8795722a545714a8381e2189253fcd0b15e129ae39f87f085e30bc40d4807694a308b4118807702e21182526c0d101321252524c4a514e928860e9801c88770f9421e843b002d276e19f8e9893932d246a68b2c820f041c0818b68928f026404a870729b924ee26e8ecc906b187456547d995a22cb43b98b768fa703dc59f46878d0e44ec34b869b0b4e005a343c179176919de1fd8e9f2285045e1da8677163a00445a4811716522cec45a82511cd60e4c7038cbc822f0ddc08b467786ee19dc08bc117165119de5948b3b076a094433b8dc5169239ac70383928cef2cec1289069191e10446138b488c9b2264452861e8c931eec66146459dd20fa216bc86710de0b5c17f8b8c8b5f03b400493468b1b150433c45198f76312a27fc359094110de264877c880f20445c043f98dc61a8c2d7871687ef1dec3bc87350e66210441a8403011e34ba1bfcb470cee2d0a188c2e907d107f6358892a83af05fc1ac41c399020b420c2c5dd0dee041c31940b58d5602d20b0c0f102ad042e37086a511820b8432385dd0c66378c1378ff9112219ec0da80bb1a2e0f0c949407f8d56457203cc6b11dbd016e922803d928e00f402d8f170ff222e43238079144e00444838db1144a21fc36f86a51fd901e64728078807b016c0eb8f170ff200f44838b6f0d0d01e60eb803d917229341d28a27128e14646dc86471a322ff47278e51052e00f47cd8dc705a2166c5988e53103242aa02dc8b900b60044203405b9e2e22e43db8d5103ae2934512810b00b6289c069858d128e2d5c7cd81c280b7042c0c28161002e06c445c8a251e2e1ee46928cfb0f6e35440eb8a4d0a32217414b88e900b6371c03c807f1886166c86c885514222cc440c8dd7125621f419f87d51176178c6b6405b80b61ac446081890cfa19ec24685970fa215045288f76821706140b08017036222e4512810b1e2e1ee467d81d7149a146436f9239144e1be40af8ed71b8d058645c8a2502163c5c4a381610dbe1b9491c8a2682c3251c45c8f170f6e354432d8a250d4a3fe42c481d7149a39440b08a2701a616340e1c5f10c8a0fdc4018a1082c31464640831082173c5c45c810b01a6289c0b0841111da200c97441619e2e1ee445c8cfb0216034c513841102c2075c526885d150e057c27f41619172075c7278a4c82bf0cfc8df410b88223c5c3dc8d25117233ec0c281d7149a21742c68347086e2944543810b187a09040af8cd3144d057e59888190822146445c80110872289400b858929160fe40af410b96622064508858d082222e45268519036211240088a2502c2020c1a383cb079e30f41bf88bb07f207f408581c30cfa19ec2468a20886f22e4526858d068e104428c8437144e004421c8a25002e1624324816106fe0f2c1e781c311761f6433e4649900629fc5048a4910160d1c7fd8c3d048208fc6df8fbd07f20f2a21bc3470822239422481b10fa630e48df83f91b7d061645c8f170f7233ec0eb8a4d0a32217417c81850822) (ReplayFast.packedGroup 6 0xef48fc80d9073e157c58785f707ea01040c5896f077a47e41a088910e4234346258b3a8abf22b410086230cc6451c08b42019142227445280fb045a1c4c978418b81420fd41a08f0511823b1c76785710abe17cc0c586b1040238b41b98029123624bc4a28979132508060c583f500823b1c76788c11e0a15c405086b1005624bc4bc88ff0cea25a41a0889114fa1bb20c5c04114fa0804782880d07ea23047678ec70315157e4e480411e0a203476783f51d8e2304100855f16262a540c5c60903163e0c47f81f9225e25da304c02b1e0a20341fa88c10ae23b3c76380a10682246c49787df12aa25a44bc8891045223fc06086088abf08040158f05101a0fd446085711d9e3b1c05083411d96157c497894f12d625a447f825506de0eb411480090c1307e487742559d960fd44608f05068217dc071889102ce06f412a420187ea010445c885d11823c142b887f91d9e3b1c0508341077a38b41b9839f075a0ebc0148195013e246c4978955128a25e42d785f701c6224412a841104024cd45909377246e4a7c72d8b3e8403106420d82010c1109565a6932304aa08024e4c3f50082230478285711d9e3b1c050834123961ac458989fd147a246c497892b128a25e454a88471c5a0dcc4c9c3af0b5d211e1fa88c10d623c142b880a10682264c42349a3a2162d324b7cb1d23962c3a47fc3f506820f2c7c183012215211e3ef88908f131cc43f845178b4e12543be45078f7e0ce41d982a08083010400883f511723c1446087f9129a3c4445688470a0e145c3fe8b1d11fe2fa410c878891ff0eb404f86778f7e48ba28bc0110a0e2c5477083f5118201047888b1b0a2e23fc3988a0107ea230478285710ff202841a08be906de0b7c05b8d170fe2253c80b4517808200441fa88c11e22141c58d8731162a3b8450088b9129a22b42f98f050ae202841a088910a2e2fa41b78bb90cee1f7c25284cf125e24ac8f68af512f2250c3d585bd0cb640f42d74517802223fa283c01107ea23040208f1111722534602851707ea30145028a4511821ac445685f31e0a15c4050834117d20dbc16f892f125625e44a1899311221c843ef81fb177212942678af712de16bc15686610096141c7de496f9ff61f5c4b749938cea178c0fc8f82908f00441fa88c1117225340208f11115a3c143fc8847180a264c5f4821913462ca48168b2493470fd44238c05140a230478285710d6202844c98be905be24ac4a1892f12f20d041b78a45117200444a680411e2222b42f987f91d8e3cf42d78731024e449c5dc84a5099e1fc457b8f1d05460f3433a88910fbe425c02585078916141a4c9c3f5108e3014460801100823c4428bc3ad074a027c56885171649211e00883f511820104788884711ff0eb41d2809f159e145c58c484780222c547708a0111720fd4460894d00823c442f98f050ae21fe4050834117d20dbc16f892f1256345c4bc8943129e241c58e8ec7163616bc3989127202e1fc23c4d02d163101060088847120e00443a18041162a3c1402d83f511823b0c34f87f90682264c47f8411169a0a8c3f8889b0f1123fe00888fb11fe224c44e88b30b4e2b3c24a83a50c5d264e3f987ef0546226c6d183c892df3ef41e640418022211c05083f506823c144609137180a15c43588a051256281452287c915a20e9450f91e50081211e1fa8f05101a2ca46028b1c908b46044484833a26e205459947df85be491c376478991f223ec20881db169a1c1c15185a70fe51c56a658d8a8e270a8c1068e09079109560408166814b08a4376880d14aa28e2050c3f5118229ec352881b14f6028405286eb04a91bb63a591068dc7004452045078f5a141a241c48320b11a4e3ac87530966450c8c08b6905b2345a2c9c4850cf23eec2b08a230b263e522cec651173e17fc032916887133f543678692870f01ac00b436b875a2b1a18ac69f24b90a3e1b182e283731ee446141498b6a1b8c38b413796922d2c079880d1ad22d240798b4b101a1e6c5968a93143a297409b8b030b7a27241468149256246446a282d682931e6c4068d4b05fe1c8c6d78ecf0d72345c48d8b8d134646044ae822510b61274041858f03ca232209bc0f3165a4bdc5a58b49101a0a3427b85f30f362a4c50e81b9044a089c563813702910a361fe86bb118904de50e8a930f3620342f984f70372089c1328f0515e239d45908a5d051a1d4414788c506d60d9c09b85672076300c43786ed0b3a0bfc69e41378432099427b85f31526287449582d7124624f402884b9237a1b7c3898387026e0ccc5578c6118cd0a3e35c892b05ae24f43878388851b087c113880d1e0a2bc45498a1d14ba222c44687251b5e22fc59f86b906ce0bec56e84530c2506e63a98759117a22fc39286bb0d720fec4b7414996962d24406879b0e862a4c5a293431fa21c8c89040f3966e05240dc8d2503722cdc5a5814927062d24079828d0f662cfa146c7310ff220ca079cb37051a2d2c40a8813165a2c4c0798a1d152613dc1478ecb13c50a3e32880e90c023b2ca3f428d91322cb4589865101e61cc45a588150ffa204c3fc8a93143a3b2c68b894f199e29fc685828d051e0c5474e8016862b10ac3f7854d27410a3e5898b4b16421e248d686e30bf617fc2408540851b1b7c2168c7b1ee106e65a5814927062d2440a8813166e)))) (q (q (ReplayFast.packedGroup 6 0xbd6a0e8d0d05e90c4601080950bce3f541638711231a15248a9420f937e083c32942f582561df417a83109017202c40488468d0f179c3434bfd920a10bc16a4be9922a250a5dcc91712a90dee36a8e4b181a3fda111c969108d00ee01d837a814b00ec11180a4976b088c8f64693844600ec349459d8076088c2ce4bb384463e225c7c03b04462ff25c6c22300762ed2157c03b04460aba4a5c03b0446252a5c5c223258102d601d82230169041e01d8223020d0b5e11182d6889f088c2274b85844600ec5d941c38076088c0e14a738076088c539410d844600ec086431d844600ec18e44ad844600ec2564b7b8076088c64149ad8076088c4d6479580761e52517c03b044628ba4cdc22313351f5611187d48edb00ec3b64b6f844600ec68a48f78076088c47b4b658076088c8b446e98076088c37447ed844600ec3f649278446249a307c2230076183a309c03b0446184a01ac223007600d2051c22301452d3601d8d42952700ec7d14a8584462e3240ec22310392a0611194408eb7088c01d875a8d8b088c3624a7f8076340a53ec223007634da53dc2230076334a538c22300764ad2537c03b04463ef2530c03b2301297601d82232539296e01d822320392956111803b2201294601d82231ad9291601d8f84948300ec1118f7a8bc700ec2f14a3d84462a0251cc03b20911e9601d82230f4928ce01d8223150928a601d82231f01288e01d905e940700ec80849e38446408a154c03b0551272601d822320b926e6111803b20c5268e01d822321b9264e01d822314e125e6111803b1f9d1b0e11186c292ef00ec11190aa92df00ec537496b80763f9a007c03b001d245e01d8916922300ec4884915807624524b4c03b1715259e01d822316c9250e01d82231bd924fe111803b1c5d247601d8223123924b601d82231259021e01d8223010d246e111891a925f088c49740638446018a495c223125523fe1118b8e908f088c68b4845807628a2168c22300760b4227dd51509f62af2419c20714d5206e1cc8c4107291f7e3fb85a7197d17be3dd87370bdd1f5e03881f28e2702649d68b7a8dfb0c344dc43c980760a5c637418987920f3c0c490cc8ddb1fe473a46e383e211c233ac05b1ce907b619c823282d307b464e8169035d19ce4848a630f62303444088e1066e392a32ec7a71a9900ee52286470075195e3978030814f22d4053403f9152280a01dc03b007e18dc6e986eb0dc62972326d09b0462392a304c2230d4a39d446086790cf60b842b2818923d917de39a873315050dee1118d89021e0f7c476829706f643b22d7c2c3057605d40b5854b00ed157e3e1922e895738f42d0888687eb0a7c150824b1f69037e6b394cc80a31af453040278446009c06f8050879b10145e44373986e426216fc3390772316216ac405113e224c62e8255994e2372114c08f00ed088e53d86471f361b84375881a8403088c94f41fda53e130432641bd86a2431a0dcc6e52815062e0748657195d059e02d88bc81c31cdc40f87f0816f42d419040a590d2197433940a18e6203846a88d3e80f73f5423d40098aaa0d62003c59f092900160208039014a09940208005016e00ac05083f506822cb46028f0511820b7c2b8891b0fbe2554448807b000e00240fc8f0e8183129431040a5808200147d28b2c80f70fd446080b7169a4c8c0fc8675000d001605b821907ea230405280050d761ac42558a95013e0ce416a8b150372080459240059e0a0fd44608571016e0b7c01580a10682246c495892f12aa259c4bc807d04ca1f7c448800503fa001c00481f907920f3420d8166800f02dc78282df07ea23042b880a1005624bc4bc892b12ce246c4aa8341045234ec15680c102ce02040de89a2800b001403d8007148a08a46028d3b0df90296052818b165102960c58a9514aa07f445c83bd008247e478283f5118215c405b82df005602841a08ee1221a24ac68b896704aa087c0524255963a1fe410c8b33115a34343bb872f167508061d98c8e83fb02dc78282df07ea23042b8802b0142211c0fe40b786820fd41b980291c5a062c0508f05118215c40ca82550e8602dc100891b23da25544a283af11221f5c1e483cd037a02cc2d7816684030fd44608f0504021ad4405855f1c5a0eb404f82d50d6a22e45938a2b0d110b561d28ad084030d041fa83731e0a0b541e680b302ba43840de80b704aa23040ca87f90abe0364716839f11720eb41d283af1122027c0768721127e253c0b3866b180a2b444a687bf115a08043bb8775045a132494f8a2d07c22a8a05bc34107ea0dcc46081951e0a38b405085f7016e182416a90e1079a06f433a816712a6250c3764609816e17dc0ca85710052246c4a286ec84ab0d041fa8373118206540148e2d04aa17dc05b86090ddb0ebc076460987ea23047828571008202841a0893f128a253c48d913705aa438459b83cd083619d40b3425587ea38b41d783411e0a016c3e783f506e6157c7168255075a4efc04f8a2b165d16be8e580ec84ab0fd446081951e0a15c401480a1068244dc899891b125e25544a289790b5e0ab435582548abf0d041fa8373005238b40c580a114aa3c1446083af0ae206542af805b166620cc3e7891b125e345c4a289790b5e17dc07188448abf062c1fa8e2d075e2aac1d28ad906820dcc02088c10d3e) (ReplayFast.packedGroup 6 0x1c3238f0916a22d5c06c80f501e2032470a8b22814f3c245a880a7027203c2064c735019104e67848b5101ea0364003864716ae18ec09c8ad1067e04fc70a80c9164504fe1d682650e42225445087350e762c8c83e8ffc8273001c13286471e122d445ab863b03fa2c9439d88b504ae04e48018275169e513a053c007075a191c7848b5116ae18ec310822b094a133c2658b230f46089409f888d0e462c9459387b70eb2450c3fc83ef20a60ac40fe80a685632d5c00382650c8e2c9459387b710ba0eb456882b125ee00e472791bf15ca29ec1ac806b0586104412d87ef24a638643c842b18f6e22c44f78274827f001c3238b5116ae18ec31084cf164608943d18e80800f191c7848b5116ae18ec55d8007027e132c03b819b81ea066a115c8951142188a09fc6470c762d5c5a88abb05d60dcc5918f0900a6001c31080f500ee0ac4594879b027e2c9c502864104561fb49d742b18f86172429a422b800e3c245a8864715760bac31d862101ea01dc5ab80531156187c2e9822b0afe338429a422b96a2191c31d8b5715760bac1b98b23027e2c9c3918b79080a505a09fc647027e2c920cdc3b911a904fe5a8813f275e22ac00386470c762d5c55d82eb1e121eec39b819b099601dc07a8623113a383407d419b8e6e1eec02986210a6a03d403b8b7d175504fe00386470c762d5c5a88abb05d63c24029813f0c4203d403b819b164a1eec29a857f0ae61b6c01e419b8c4203d403b80fb01e21cf42a58648827f001c323863b16ae2d4455d82eb1e12132c260807701ea04fc115819b007908ae1dc8934827f03d407d813f057907ae1db83e1073104fe07a81eb1b660ac201ec00515c9001e3238abb0c364ebc03a863b16ae2d44175837316463c240298641000e2c9c02d8723007a2c9409f8b291f0e1e6c94a413f80a617da01ecb27140a1e643f640078c8e2d5c670803d00ea3c245ab805316a218ec1158e19027e001c299422b96a211ec11580fa88f7191c5ab8b5108f6130439e864981fa2c9223dcf0916a208ac078863b16a20bac3118895149d0af631188930bde2c92115c73f05721fda01ec07505d63c245ab805316a218ec2f382bd0c9200f47b68eb4807b18ec5ab8b511e120bac03a82bd0c92186c2f393af0c8e11ec2aa8b25057a179c029863b0456188c44985ef007a00140ff422b81e208ac1258333053519262f383730c9211ec2ac8e29093604fa324c05301563db46ba86948c3718ec5ab8b5105d60dcc78480530c36179c15e8cf12116130407886491aea11ec7b686948c9301c45be90468c37191c58a82eb16a222ac0388d3908162ca464b8b270c36241404d92f68c3730f45a842eb9e120ee434f8f0916ae014c3238b510c76337c1758e4b00ee4ebc265857d0a6a1f043e18b231b5e2ca2175c63b16ae2d44784864719d22c94199807500a61eec32482eb1f0e2b4411d861b067e0e944cc815699d33c245ab80530c761f0c9f185f78bee0452670c7bb1649337e07a81a7126921e649789808bef13ac2e38532849b22b42fb416180a60edc0b08017049a21e208cc1190a85058602983b719be01dc05584c105d609241f0816085d70a74175829e99bf132c2e1853491fb3db447e8707039e056266ec1b51765334e428896699971e2c5424bdf8e6a1cbc5ef4caf949633723afc7330e6a2284420875f193a023c313900907cd323e6478de698db23ec63687ee991f1c545bf48f191e20d62641c099012a1c1a0ebc01117fa1a0c1f289d903ad31ee60690f698e71cbc812877698df33a43134c67981a4bf2339c8310ce5316673f896698832a843708aa2980f1b7c34c8f7097f72fbc4a1481b80c626721a9c353103514c626785310a6a16846709155244d19363e086d7183a19325efc73307c20842537d1db1475291e04c8c2885ef2de417b8e4a879729bc1e54a1b8c4218947258d9901f51e1e39c80fc8f0b262c4b34711913a13c407d444580e211141758bde8ca72cac59e8e0309ba0a1a30bc77d14361de22bcce03165515265fd88dd0daa3032296c0f5035d118628a838a88bf02641d9843318e50bd661b8784829b0d440a68016846b08841fd8a1e842b065c361414d887a510a0a3c3a515ad035e4028926807b05e41ac803d08c210b48a4403d807a0d642f381db03b21e1c17a8710807b179c1ac80970a5a076c3c3871102f20fb43298215041a4aac27e81d901ae00f4449839d012e156445585730af20fbc0a6846308be22140a39341117d053604b85591156004444985730af201cc36f814d19d2188433482351186349ca058136846b08d43cb451f9eba2d1459b8ac7050a2d2a0a6c0970ab2224c2b9857903b2073c2a48151029a004428f4549812e156400888930ae615e40ec81cf0c2e05640a6851f9186349ca1c414d8f2e1e3c28f84ee807b179c1ac80970a5a076c3c387110ab201cc0bc83ed0ca6085410692ab09fa076400886270c3e229c674814d0cc60e4c27788b70f220fbc06b803d0f724d4c0a3403d82f24aac1f780d71eea101443e8549166a00f445f45499a761c8c56d833f180d035e0bc80970bce22b421680d706b2083c8a483ed11363f54230871103b20bd42ac86530af2081ca2c42f582f20f9c8a4854d1ed6291c03b40d785ea035c91b42f589921ccc010842d115a05e417a831108c1)) (q (ReplayFast.packedGroup 6 0xac456a88b104c114963768ad300222b3c29287f9104e27be56d8e7515a114960088acf0dda2b4c4f7873115a209940088acf1c062b5426e88b10a4a4a9a4f7cad113de06cc56a49ef8ff2209c73a8ada8ddb42143768ad900222b3c56d89d79b5e1a9456849c58e6e22c464746ed802209945678ad11c062b5426e8737141e0ac462f87f10dda2b6a292c2b10fe1110e445872124b104e633181388883448c6ae43d38886110400b8821138a2f0429285a7112a0f4c3f949c59042226c44987f107a70f4c46e4525904231b447c40018016000429249b1915232ea4ccc3b1195125fe370826e92db38c40088fcb163124d60028ae8924b0cfc89543f980c20fe481d880f0b761a8c437871705fe1b9c19088d5810e2602461cb3d1cea2c9243bc3af117e346473483fb10ae2154425864914fd20ce29c86a90cf1206e1dc8e8c8ecf222c58585ff0c02120c25880c10e562ce2349c47110ee11d2343c2312135192635c87668c7b44dc423461b858629aa305c0e9155117dea528d288b67245c4a2458b8a8217ea2b9c1df02a9149640d84ba899718f47dd8bf91a9112ae059818702c912065ea90e488f705d41f343b7896e1aa46b84399a16229821c9c29712cd0dce154896685ef310c49f89b085d7036c15442e589721d52126c24d244d0ac6189852484ff10fc479422ba20a11d20c0c97512cd03962718b2881bb067c0e840c181c603ac11140a786721ee4255878c804b10e42c54009964a30640608025080a0024053869f16762c647008afa814f30640128405001222ac97990f70ff22c640728b3a801322ac2f386cd192e05cc8a880090d0d009660c8b3b0182009458c8afb01ba029c0c040dda00e42140608c190456009458c8afb15d200e402b87c501ca1fe415e8b79014f1a7c7008b24804b03041158057014e3064366802516f21fe45748b3b01ba08461d78aa681bb2a5459290b7174a476449f897b01ba21bc0f0c5bd15f5037606e80b6804b401c0128c0d08c610341f79085118615347868033057a1fbc68480391a8e084475640e59832401c0608b57014e1f14115805711562a9c1d7827f057a07840c180e51a3a2df464b869f1c960ccc15882bb05ee08641b8833d111e0cfc1f2918b08522b42158c69f0b6627120f0cafb04fe07841de82b0857b102c233846325050ac659285bd0dca304ca18886f119210441d98e6c83c32fc413f826522362c9457d85bd0cba1b94609886f10a623247fa8a8503c20b5c16c8a1f16f509fe1d78bf1164a2bec5978abf0b7a0894025886f093a1a4a115d08518322cec59f8127164a2bec96b8da9119206448e688e910a607f68cb896e8303401c60c88ab0e62209c01990f70f960fbc206845108c630342688a7504321fbc116827f0a9603ec31380d901e2444c1c980c9a86e0dd2060d085167d029e60c8799039600ce4558731104e4d543ba84d1181a1fc487b82e51c95001e31d8b5716a23c2432380331646133c00380a7115a286a053c0f5183a06cc592400796a22d5c32380331646133c0538b29000e09941d68f090c764ebc0028ae50182032419f8ad10302182c7128b24830303d406c88ad099e17ac84c80f1114222742f381810ff21df410c8a4b06ea0fbc6bf4181917e0fbc1da84291d6e06f2064c4cf0182036445683710432032484c88a10ef604fe3d98b24819322b434f860b117a093473140c1915a1884312869f114203ec45e8cd70ff22c9c419877c8067191c0538b29000e099494c8b510c7608940648033275e20346d78e150eb21a7c06c80c08067191c0538b29000e09943a18b5107aa00cc5729085007100ce32380070e8603245a8863b1c2a03648458b151f961c840538b2904ca0f548428b510c76422c45592f71ee2506c07d8dbd0065032632380a71652001c1328b51044a4a645028b5709ee190431d888d111e4e7c3a987550ff2203440784a5275e003c67888ab09022c540648f7117da4bca064cb510c8e029c594800704ca1d0c1ea8225253222343a9880d210a4eba053c64116ae13dc3238a05000e029c23e863b16a23c240648139164617a4260813f1156189406c8180801f22341a183450eaa003c7104181844a1e8c70a888d06860d148c8875512d215bc4ca84b8827f001c323863b16ae2d4478480c902722c8c11287a310ba0eb4502812709ee4ebc89b85f51cd20602064cb51014e17a45ab84c11e1218ec3fc80c901ea3c1c31088ab0d3e22f49d740c98ff2001c323884117c62c8c88b8b26814f2d4405380c9027e37449d7413f8dae3132064c0a70d3e001c3238f0916a22d5c31d80c9067a22349cf813916461e8c11281fd11561b5c09f80fb1d022a0a0fec0070c8e2c8c11287a310ba0eb45028f09024e2d5c27b93af118222f41fe83fb102e060649788ff13022484841413f8daa392c366913d0302275a09cc4cf256e228412640c9814e001c3238b5716a218ec0648139164e04fc9d7935b1646133c4568ca1256d04fe45586cd162a17740fe862511424adc09f41fd899e04fe7e08b2282732d4460c80a7000e191c784864116a22d5c31d93af027203ec09f8b23099e09344b6413f815e217409384f7044a1e8c1d6837106da064c1fd80ed128a25fc492908282730eb439f92b7164608941b68df307de2b946438e8f0db606843468a208193) (q (ReplayFast.packedGroup 6 0x3ea13ad137044a211c24e8a61256109be0208ae306a210fc83480d3163a22c42d7834b163e320c36f8b1504de335c6d481df16362bd439b86591542360458282751b5e2c5a32cc35120d20ed4720833b0a2644fc1f785a719222312250c8ad094101061a580408bd3240c5bf45af9ab62b8c6ef8005163d05f60e0817c8b3f280c448834516ca15fe4de86028ab7176448a45598cc232b22a2c7c10d0d10ee44e88a101f617a4125878f0f2e436c8ba40dd86a210ec06e83ec8a270ed41a8852684530b0415d85af002e151c709822888db0b0415d81b11c9e005c56785471c2608a425f43898afe2eaa1abc42b177d0c465678aa11e163aa477642f1811e0f9a165c18f0e3d05862de880d2206352c17f83208233198c0cd816103de0462145c75306ce22fa13cc39f075a2ae41d28acf000a2b8c214827884f71f043988c5484f33bac58c4261922e2572020c041163d083e89b8a0122860db469d88c1117e4ac4447833f06862c6c2b88b1d159e211c4b4820f0eaa11fc31886df1ab63dc2107c7a3157228ac58c41a7967e004458c419d962e004459b417d838a362207ecc2b127e0c2c42340f380f613dc58981e915ba2abc08480e90cb250dca618925240a246431a81c512862fbc2a284e481930ee4077815081430d5c9d8407b8f661cbc4568d3f099e1fe465c887704ea094c03d8827205603cc64e82f50142104438088b109fe1a145e540a181e61ecc3978d3f04ea01ec8158513103e209c26788ad1972028448580c881e71ecc3978d3f00f6207c13040c984a6327417a81a701f902863d9872f1a7e01ec40f8877014209d412988ad11622e8c5fa94c7227e09841078f4a80f709d412984cf0f661cbc43b92270cc622b465c821902fa34fc03d8faf05ea036487a819d04f20d649fd80f317260f9c1f780c881e71ecc3978877244e133c13a88ad02fa34fc03d8faf05ea094c13c8c9d039a0674a46874309fe03cc33190f5180e30b213cc07b04c1067613a84cf04a61ecc3978d3f115a05f403d8faf05ea067443b92270cc643d431d8cb904321fe427b88a7116222d41308c9d00ee52340e68f0d180e1e94521944484c309d43d988ad099e32e4274859f04fa1e420cec16f2a1503f623a828b08ed01ee13a8253099e1ecc3978877244e198c31d88ad197208640be8d3f0ff213dc41888410a2601ec44f88b1116a03f41308f71033a0f9c3d28279288906760d0819d05e909e6165879284c31ecc3978d3f106201ec4588877244e22d413a8841099e094c331863b115a32e410c817d0ff213dc1c4887105ea1b7c3848c9d08da0c443d28f05288903f63d9872f1a7e20c403d88b1116a227c4208a6304ea094c2678877244e198c456817d19721fe4208870105ea327427480fd04c2535c2ad81db10e109869d68e1305e101ee3d9872f1a7e09d4420851310ee133c4188a6304a622b40be8cb90ff2483c143913f09d613a449c8c9d00f60bd434f81a70e5e098413c827b08e2104438a8db113bd144e0d4900905e909d63d9872f10ee489c331863b115a133c65c82191a7e1fe427b85131062298c420881f0ab2081c102820904ea1c4c178c2f10c4e40248a542f1a1ea0bc41f549498dbe3dc47ea88708e2700e49ae92850f4915663d9872f18a1144e3d9872f10ee489c3318055115a133c0be8cb91a7e167c4a48c1d1c96189c64e82090a26156445a8bc28ab31ecc3978877244e34fc4a48c1d099e22b40be8e4b0c4e209c41d866300aa167c65c83bb193a082452581a305e243d472583eb0e264d742ac8c071e05167e43b84cf0f661cbc69f831901fa167c9ed49498f661cbc43b92270cc622b4267817d197234fc6118fef149600844a48faf28b631ba4a4c7b30e5e02843c884eb197d21de45684cf02fa1ecc65c889d186e308c6f047a595e22bbc5758a9b15ca27d443b4793917e0fbc1f28a428e031a7c36789de84a722b439a82528b6308b43da8da08a4b22ac64b44bd973641545bd444197360f221aac7f9108222f473a835501ea07c434f9219159d02ee31d8525017606ce6b38ad115ae110456c801116da2b3c56b81b31d122b6a0d9c90515b200445678e0309ba13dc56b85f30366224425e8ad3197a33ec69844bd915612f471941b391562b5c390872315a62b5426781b311621ecc3bd941d1f5e30743c98c23179a0bd2220c01116da16c456d89030882224439087231c562b4a2d8cad100222b3c6b38b6d13e2047635286790a7216c2089c3c7109e259a05dc6690a4a2b5c31d81271ace00445b68ad115962b3c6e98e0315aa137427088b10e022ac405d8ad90f720a1c3c68ad30e424a24448844115b502ee7fa89f10f4e16f40cc88c9036a044c05d80b91f821a04569853724e6047405741138226028c4a4884f08de23fa380cacb00222b3c7fa81c71ba61c0456987232512224456d80bb08822b644a081990f4911064818e3308823322380cacb115a049c0088acf13e216c456d8905183212f456c8ac9033223248108cdc8b631a9473a87010215149631d85250cc62b446b3858d8b1a421456d458d80222db456587cf159e27c43528ff50e2e16c437686a51cea23041708de3176a018c4d7810b0e4a1632376c6a51b51149656a8ad10a4a2ac40088acf11621cdc33487bb19f1149613286ed15a61cc4292881f0fe2) (ReplayFast.packedGroup 6 0x2c547708b21000a2b8c50088e9052e01bc640919717362b3c87c871d1192253417d892b10c6219457a8ab912462ffc03d8fe5162e09d4027406f84262c7c0038b21052e3b3c58a8ee1140201bc4b588ff0d721c5a037cb15164247641c9404184262c7c58c8b1514021b7c0378095036207540ed809304de2c8402088b1159e001c0028ae301a62c741468ab9046a0ae47b592a904b613746f08e5315ea06644648ff317650ae61098b1f163209bc5908041159e01bc003800515c6034c58e828d15721ea411a81b10dbe2c545008b1b0ffa19247288a5d11fe213c4268966851b09bc5908b1904262c7c037800515c6034c58e88b101261cbc0ed81d5012a2c543da828d16361ff47638c4707de22b438883e9074e52bc7748774851b2c6404987b504de084c58f827900de2c84003800515c622c402081cf03b6075404a86df1ed64aa495284dd047643fc3188311160a174c1dc88ad295e2e5465c91532461058616888e881271c1458b8213163e024c1128265000a2b8c03780950dbe2c640698007163a123495884dd1f7d024e1098b1f012600145718b1700de09e458c8b1514022ae417d8acf04de2c840698007163a44dc406828d101a0cfc6d788bf0d6a1ae41f7892b125e211c27e893d13020d640b0847d1cba087c5a684ee84df2394382409384262c7c58c8093000a2b8c069870480df1b7c1098b1f16322c5450080070e0a320c3838041116216242d485a7000a2b8c069842f163a0ae458b806f0126123489b880d04ca0a3413787370bde3af457a855d10f20582137cb1f04de0b5c25288f0857316a41098b1f16321cbc95490db05723adc3038b1a891b2c640698b1d15721ea4217804104262c7c58b806f050a096c5078b1a84830ce43dc8e828427084c58c8705120a22c46d18b1904261c140208acf074a0cfc4588a011c460df4088810f04761234120823f095a10e4383858921b6259c3908be7122112b658c82130e0a22c48f8448d9632084c38288b1120a1a1455c88fb16321c140208acf162a191c1d2833f06fa08ec7118111151a22c450084390e0e4a942d49001162e1e445078af50f321ee458d8b1d1a622a240cc88c918062eca109c21306ee2c642908b21000e1a1458a848d111e0d0461a82971aaa30ac5bd448d9632001c109852116421a142468b1d1ade2c6c39b84ad080a10a41a88a3707ca3a3c11487ef091a2c7458c82130d0a001c2908b21095a0bec55c8d6f163610a41a8840507ca0b0451b8a010ff2209c5be8b1702d638548c880172162222c2c482a9052e35544b344ad963a35bc58d8b19162a2a1c61a82510822284c6e18014891b123458c8213116a1a1487f84dd095a2c6c6878723050e2c5a256c2131632148439b8a2b104245bc01c8d6b0fe22b8c1148a3684272c642908b21162a2b3c2568e6b042512b61d2833f1632001c3428521164223bc58a8e4f1bb22b8c20288b914022c746b78b1b0dae17cc37e8b17012616d434f8b790a4a1fe40c1870112d61c74433885112ce25bc25685e11aed1c0603082270d8e0dc45c08399136d16d61d2833f11de393c6d489eb0e3216ec2da8967127e39fc380896b1336089c72e47019bc606341b746fd8d0a2c6458a807b21ee492c57a46d78d0a2c642908b211ade2c6c58a8e4f1bb22b8c2028a01160a27cc8b9935700762c5c87b869f1b52257a343c96b17661c72109cb190a422c8472786851bb22b8c5008c19160a084c4f988a900762c5a23ac47508e2242437e468596321b7c2908f70831327dc0c441759d1e0d641f383e502ea0b047d542139842242420288d718ba2f244b28c7f04250ba648482e88cc32414174c42f17fa23ea0ebc8ab080a24142178c5d11ba392c36a86d705d2075a1bdc8a9120a0dec32cc8a9120a4a3a310c6b912de1c7a0f6c77703da220a2d7cbdd0fdd169614b84bc8a7f0fec40a8a308a37048c07d40b181622442277c453117a22fc35d82dd0c25123660c8b04874f26fc57142bf81fe28ea091c12316310ae67478f6b03aa00760cf801c82471cfc010848d11620e9c8c28b7f0fbe083415c8a0f0f1e436c29f84ef02464dc44878f210a360afc31088cd23d50e9e20883a70a7e2f6c4878ae30ff216947828b1e8b4b4214246453f891a22c439f80210b4a386465f84ef092a15dc106807b0f1e0afc28d8620874f12340208acf141e08ec1258ab9074e33ba246cb15164239ac590848d159e23cc5718c8d16291236003873f004228ec07f848d163e00144798ae2891b4e3c2e990450c650afe06c873f162e00844588041159e12345718347057e46143ef820d21b61e5c3c784ef0f76385455c42bf91621cfc010853f0fbe076c10690db057d14fe6f3848d162e24142ed8b1f163a2034381448d885e23ca16bcb1716361c8c58a8a01163e289445f83ef1ca20f9467682a3058e1ae43f282cf108e333c29f848d090e18c2037cb1f0e762c5c4588b15140223cc58d8a250e46464455c824b00de1e3c58e80930f7636bc5c08af50d761ae42de82d684df2c5c58d805b1e55010645885af19060d2c0208ae306a210fc83480d304de253432c8aa1076a48942898cf5198e169c12b80fb07c2128439c94db276e128a32ccb1506962c7c13786b90d7625340208ae301a62c741a8843f20d22ae42d78a01024e09d458b84a114de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25da0dfc6950081058e34c8040829f1a7402041458f72094445a838d254a312c24f88a3198904e609c84cf0cc622b461b8f07108104c6198888282472b6c9f788bc817f0a6c1dc8056812719e433f81bf017d01662fb878c8023004404989031042048c93f8d590816016460641239042240c44a889318da2f0202cc1230aee3a5a008c14f028a01643e48131085e48e436f80110082177400390bf167a2cbc56a83a5067e22448998e751ca21ebc392881708a6184a0a7c131164905160988b2502622ba400880410bba04c40088041167a1b8400880410d4a19ec2218c0507862242098c9071162176c098921b0e0d04ae39287270c2504960b182a880b301640a2881f0c361cc43f78229002210bc4838677247218a4095851680b3053c6cd8059029e001c398881f0fde05140088041024a1ec491c87c9082217746ca8c41151a359a092c81f0e62074202cc731103e1fbc0a2801100b21ef409281d18eee29343384125829e366a02cc731103e1fbc0a28db500b2220c18680d10ef21ddc456939880b31cc440f87ef1b6a053c0a287bf00b248e448387c9218236c4887931b11f2221406882c5112611643be812502b24e6430a8150829f1cc440f87ef028a00442d38c830e0e125406881db0c521df20a2c81f0f11037602988fc803b03743e48099003a0d4421f88b3073a09449a0801100824bfc1ea8e7525b500764598351087e0e74008801d028a22cc1a8843f0d0905164598351087e0e5c1ce92c30626051206ace310fc22b048c88b30803b083400e89d907d9026621f8351116603741ce81d11d6e09cc62483131dd2081c04c814f04ba1cbc2db877d092e03520a7c0dd029d026645681d11892057404c8011008223940f48d5b0dbe340433d41d186a210fc45980dd072e118c95e414f916632da06ecd5b01fe1b7c0088041000e376a04cc43f06a222cc00880410dfa026400e820d073a2cac9d783da813310fc1a888b301320e7406e8e9b288503761a8843f116602641ce80dd04b22cf206ec8b306a210fc04c8397258603740a2c46307c903766ad8b2b0dfa005c2d488b306a210fc04c86df00220b1c038868502fe0a1c89f80d5168e2c042508606813310fc1a88011029e03fc6ad86df0dfa10fc1a880110132037418982b319ea1c0c697945103a206840a28df08e07004421f809901ba0c4c9618351116639120a2c1450bd63624588401d87ca00741f646fd8dfa07646ad46fd887e0d44459839d1ab6482c0ea925488f70d6423d46d78fe208a43f74685873a32dc12e4607929a36a22e0c91d13a914c633185308b6b1b94295c6a11b1d08ae11584788447451454491271a3a087c11143a180220102155c3a1067e347c8e28925047e2fa20e1c1c31a31081e103852a830306041554585968215ae59985398bba0c9a28dc61d152d108615892a307d1067e4518420806f161401b414fa8860744038819f029d028639f80a0895b506ca05448d8b56005a236c3511a41053604b8095029910de160825c88431cf43f4808f07d50f4e29e853904450e9e10c8a74872722ac5cc43119156244a16bc225232238541b6819313350ae647f923c84f34a449d5426f911646e2109cc030971083e399843682eb22ac5cc88cd02e907b64718175934e0aec725412391f6258c5d040939206208404983d311f644f4204889b1126258c7a94093920635641e9934880df0d1448a40419632084c58f8041000a2b8c0378e39164101be47282b9162a084c58f82791632001c0498ee114022c6c3248bc700c626d4497898112562ffc472806f11fe001457183230246020c3788c81232e23b4567871d03820bec2e08ab90f5a3b8c7f2412382c21bbc4b3409384262c7c58c8041000e00145718b1514021f3c71c8b211dc201bc58e809303da22fc1f783fb125e23fc4e9812317c6090c1078eef05820b5c4b3897714f628f42c48c45024e10441bb8175002e077c0b5812103b9083e58a8213163e2c6402087cf000a2b8c71c8b2100de024c5008ee103da22fc1fd892f13a6090c15c820e84871bc46cf88e8841f048c3f58b190082084c58f8007000a2b8c71c806f163a208c5008093162a3b8459081ed117e0fec47f83ef04de253428d869f0f9e259c4bb8a7b0b12049c208849507ca1a0c44c87da824728040498b1504262c7c13c8b190082001c0028ae31c723b8459081ed117e0fec47f83ef04de2534091806f0e6e1f3c03587ef0fe208a42368b6b159e0cfc8df896714f6162462284111f5605d40ef83e703ba126c44f80ff13b61e5a0f6c21304de25340918b1f163201040028ae31c7201bc58e8737297a1fe43f7820f226e2c5c3d888ad00f636d40f6420f84262c7c13c8b190082001c0028ae31c722c8439b806f0ff21fbc137894d02461fc4236822900d622ec58a80931dc21f3c500892b125e23fc5da8bff13220b5c4b3897714f616246229127082210847d581df041e0774112821f01fe090c68f42d784262c7c58c8041000a2b8c71c8b2105733dc414b428d844a41ba137c093163201041098b1f04f2001c0028ae31c722c547708b210e6e28045cd88bd118241543fc82e107de1fbc3f888ff0586259c1148b6b02be2b3a049cb190082084c58f8007000a2b8c71c8b150d7222f42b58f710e2d01be7b88213163e09e458c80071d9e) (ReplayFast.packedGroup 6 0x4e41c687c305be014c19c82a1040a19dc44189090b8e172456d8a57022a01dc18b81f108e2100c1c740bb9eea50dc1cf87c300a60ce494180530f860cd42e3811515a9022e3e1833906b50006a1b8f7500a60e7c00083390f860b7c4838025194a0a84760808b040a48bc2078831292900061d08ad11eea18440b18adb0002194456680bb1cfa4efa000d43715a20e840b18adb0d4a055c0f886111eea13dc4f88daf277e0e3405d8077244215742eb86a51b5e14fc76585ff00c600044ce800509761804006868482c750dc0ab81df15a23dd4029839f02c62b3433181d911fa1eec56a41d98a422b520b1c3a10d4225fa0abcad10742055c06c8163187648820b1c3a11eea198c5b880ff000e359c6ed415795a23dd41cf81011d15032e0b9804080eb474437586470f4e16f40cc88c9191647346c381b5176634b44b7401fa4423dd4a1b839f0b5a339c03a809703de17342e780730afa014c0ab81d903aa054446c801f019635240204157a44250dc3238157257615ea03acce70b5a48843089437073e151403a85a30626199493085d10afa35241d0816326ee3504375857311910c4e03a85a3244216b467385451eea50dc323805302af48841cf8d4907424ddc37589eb0e3a1a7c0ef925b02c501d691085ad19ce15147ba9437073e17342e780170e0e01d42be8053065a0c4c941852902ae35042bdcd4902c50c4e7ba8017065a50dc2e780530b9a15ec2be870727b6339c308839f0f820a7c04583130fe6051c7ba87c10e521dd444d88a10c991ca644988970c9b24040df8e9326ed151632380ff074a359c6c345318bba191c14182971aaa488c1e38bfa860f17cc27b884b11d635bc0e292e90e461fec3a88a6717b2163c183830118b1123e03d9438813f0eb404f424d891e193412688ad099e1f04a0e807b0cb21ca459f424d891e193417a824d04a622b444d88a30e6632749fd8c1d223a238c298839f286e11441cb4531915a123c326825305ea1ccc64e8c1d11c60fbc3e084cf0ef2086406c8374891f01ec1268c370a62123c17a90f5026e0e2ca0586df05061a5a247c07b0a62133c456848f0a8a04dc394c9492815123e34f87f9026e22f42474531874201ec59e807b16722cec3fe88c2849b1f0403d80530a6102ee3e08c37099e02ec12694368aef05ec34b449b84a20052197c3e7114a1a5a0d0c7290341096620e893e8413126c53241a18e560302023c7770eea292c023858111a219ac03881a1046608241f5414f829e1a5c2bb89328193130c0e680bf83e20322048c339017e0242127c7b50e5e483c127832f0f22220c44982590ee90f8e1f1889b20d61ddc3be817902f61a343e08493269e005a1f1c3e311461fd41f343e3914e1ddc3be83e30f824e640a748639872237434c913c888b1ccc6e042f186b21ec439784550e6a0bc2215c8ad00f6298c3d88833088a454c8168863085623d43c8922b1c9a116c43f48638f6220cc1ac88ad205a3b444198359195d11168a9902d0f621cbc21488b5148e31cc10383e9011e30a403b82870b42111239ac7351c7506061808180906722b439984c90ee9205639787b528cd20062f393bc8fc31b343f047ff90021ffc423423d8bce22b487a823c8fef14dc0df47f582f61a2c39988a68fd310a41f281bd279a11cc75b94d08fc31a6403b474f8e9e280c30147df921230ba3edc8dd11b61a6460640e78d6e039a3eac1bf27f201023d5d0291c524e9c34b47a58cc630fa3c9d44319061a5a27ac4f515861eb457f401980322c3a3a6c6df0e991e26158825b0fe21fdc010882d0b4e155a3c1c0530f391d7e44885dd07411d3635585d724b11c4e3ba877d0f82292a384c9a10e0b043c4884255867a38cc2028254823b177408e4703875e0f5c0028aac8dfb19442ea86eb23ce30ac6aa829713c6259a33fc73b0997095c78d412b911604aa192c6e10995017602e867e863b0c7c18e40b7816e0c92001c3430005024e44780928db322343a6433b88520cea303c8ad0c0d1b5e30d86d68527531c149443f920a10fa369c0710fe919ae33586d882ff19ac0bf46d18cd637da2abc66b0aad1a6e335870480831a6c02046978d2e01020bdc17b008105c60b880408a9f153c02046cb8d960102367c6cf00811b3636980408d1b1a34020416d82da01020b9c173008105e60bc80408d171a2c020469d8d9a010234cc6d10081154e2a980408aab1554020454d8a9a010234acbbb0081179e2f380408257223409544cb8d42132a342c029171d19fe2b6894a863b1eac18e460f8682183a314cbf31501000e00187d4806b00d41b7415f874a057a1fbc67107ed0cee1da833a8c2b2d4ca5344d581ca1352303c8a30ebd17de45a87828bb74a7c66245b7a78e365222ac7bf08a915662eb88328a931eb44cc43b18762156228bc07518cd030601480c083d74a7c0f5447f88fe3352289c7ad2221041e608810685271454149449f91524cda08ac7bb022912560168b6488c70e845b9404596a2011222cc02d1525110e2188daa887f22ac2a443ed8866144a0cdc66303350f6e4838df485df402417743c39156369a1c6c7c127b10c663d9831886631a8471a430d91523792107c8ad041d08a6161822884e736ec07d40f7802203da12cc49319e5076e36f80ff1bb507466d488c90d761ae47678297232e)) (q (ReplayFast.packedGroup 6 0x238a039c07316fa1cdc05d4397981a1b5445587a5114a22741da839708a210cc4b185c30b5515ce26087868a8b01045e783e88a7f1a745bc85e71156325c41681730196169c2aa835713c914ce34e85e711560d5c334862321ea1a5c2d38040872b00841ac8429116a095c1ca839d076a047a297c1730a5e3d540bd452f8aaa14a639e87ee84f709ec126450f8fe2228c39e84eb82f60faa1fac3852769074e15d930d06ae1a34341416d83aa05b40e981bf201e0fd225dc55306ad124635b86b307fe246c4c3447b8d66124430242998e5e37ba116c22d04960a62239c22d04960282233c06b0e6e186c3f785530aaa15341ab801722a611ea232c85319a511765cb8c8119a623a2211cb97190223a4428896e80030e9400041398e6e04e2201c1630e3e1c7434f86df037d04561fa87ee8117022c08a43f58a9a01da1e5c69d16f10e3e1ef8e4f12cd0ca6194871686d3107420f897686cf014c3e1928305e60a821aec36920a10d562dc886e866b214c190431383e21b34077c173190e06bc34a80ef04fb155402041478b7a197443788531b5e1aec35c8a8505b222fa05fc7b500a621ec2d893db002e0c646d980be826321040f884030d25007e44b89570d2900067ba801f06262b643df800115ba0e8409187f9106227ba091c907245d00067ba801f06262b643df8339000227c419a8adb15a2048c1aa888315aa09f409885cb03622eb4168814684fb048c7ba801f06262b643df8339110616842d185c5012e2b440008db50b5a498432d833515b650dc1cf872f0f220a4c449889d1a0a40b422a84a504fa07c464c8e1f159a183448681be8263005c3df824f0262298c2e543559a322b42091cad1066a007c1898ad9286e1fe456d835502450cd67ba801f06262b643df833920360c5e418888086270c5c19a831286b7315c2de865b13e204147708ecf11d61bc4429862112ed0cd6000926115a216f432d83af13e20e8419a8adb0d4a1bb47708ecf1cea1c7c373881317650cd6000926115a2007c32c869f1ace36a2196c1730d2d0c5e00f83171152000493087a7075e3dd41328ad10cb616f46b38da911921a7c0c881b703ca19644ad8ad526ee248c3da872f1ade01340a3850b104e387218bc00124c21e9c1d789f11eea099456d8ad10b7a00147708ecf020a07140fe8add08460e844c68e75102623fa082c65b13e21bb40e88a90817715343f7401f817618440829377003e000493093bf075e27c47ba8265073e2b4418b82df88220b7a18bc10506274ddc6b388ec85bf16f432d87a103fa36a446481df032206dc238831b10de21b4408880f10a61a1a0fec6f10dde239c436846f216a052e46a80b6820b02ec308801f000249849df87a113e20e7c1d0810515b624145688331159a0f0c455843f028e237c1778d3112822a24208842f096612a41b3821f06ba0f2c5644105874202ec30889d7277d02ee00f93bf286e3dd41cf833901762b740088907028e206c239842f159204145d38ada820b0e8493e8c4d183235842be866a817702ec1d79437073e007c7ba833915a20004930865b020a49f456d816303e2052a0b1c6e50d4a11020a5d3bf286e3dd419c839f003e041493e8ad10002498456d91370cb627c40a585d30bce44cc9108a571709052e9df9437073e007c7ba8339020a49f456d814b000249843d087f917c622fc0a383671fa1052e9df800124c250dc1cf801f1eea0ce4568810524fa2b6c32d83af1dc240d44f8913711fe25645d481630e3a16b40a541d98a9a06fa0b1c6df037e32d456a4105800249841cf801f1eea0ce4568865b0d3e02ec0ef871f0b5a041464a8adb117a1fe40a5cc9315a90416a1b81f10d3e3dd419c845d020a31346b041059b6e2b6a05dc39f003e3dd419c8ad11cd611c200fcf750176007c56c87b915a9007e05d83ef00024efc42e87c5003e10145648e330002498456883af1ace23240cc80df15ba0e842ee8e03010a31d47e084dd0d02051c29b810481bf47645d290b712dd02ee56a80bb277e2b4406f814b1eea0ce41f78163110230343fc88bf15b5058e7ba83391d81052e00092610cb601241f787a1286e3dd430885bd003e142c60684a5096a2b3438888ab0daa052a06fc00124c2196c02483ef0f4250dc7ba80df0c2216f428584a5096a2b34388801f11a2232c0a5c6270296187a06fc46707de242456d80051a762b240a38bad22a502ee1f793bf1eea0e7c43d83f506360ce41998611003e103405d824b0e760a7410c89e10c2225047ab814681774efc1f78611003e1014206800124c21e841628ad10b7a21bca3687371ead007e73b8ada800350dc7ba839f00a6037c56a87bb0002007c23283f4800350dc7ba8ad51ace001c3dd80df01761844568800126ee0ebc1c6872f00f648840ab8a5711d21c649ab885310a207f20abc40d0399037ea1b8d67000e037c0f881ef03be02ec3088ad100024ddc7ba8053073e271c38c871d028e1a7c2d68ad50f7621ec2f78017112613ac64b85330cc6295a06fcad5003f50dc7ba8d67000e007c26e80df0c6e198c287401fa86e3dd43dd80bb00a60e7c00f86631c3e025ca3a401f800250dc7ba800701762b449bb87bb00a60e7c9108d91003e395429780ff094a42ec74541398aa61fba05dd4371eea02ec09c839f02ae20c43fc812282af) (ReplayFast.packedGroup 6 0x43c84f43c5896a419c22780e314c10b4e42589411a62299c7648d6f17b23f040fc830105a60f144d649d59172038c4e8836f05ba0ffa49ccb0d01f24b6210bc3df15aa2e5c10b8939071d26f658491b515a5255e3918f9d1c6e2bc417d8ac68fef0ddc37a8d55184e0a5c2088b7b20d201f2315cd6f14ce1b7c3fb405d98d2038c530805c8bfb0f4435683b7067e22445f087250256089c408836d06e227443ac83f10bfa24544ab895313561bcc2c541bb98b637645bb8fdf08ca043c31581ba86f3473410bc33f042e1e6c6878b9717c21c944a18bef122a3edc0878378885b101421688e107ce05ac5be49b78bba224415489b5821e45e21d8cdd918021b7c86881be84c335bc76486df082206fc291930083cf1bd4781413380960ec409981e7020609824d4d11317aa4a7c93649a79a8e25024ccd1a5168115d62ba8556931b0d3c5cf8bb88dcf1b9c2268718930f175c192889092f31ab45f583648d671a840a485ff0dc2380c6fd91bd0d663e524bacedb16dd2596060826f06e1258e1928b2292bf0cfc56a495b961a3f0458444fd89fa1c1a4abcb9f0bae17fc257913317720d3a47dcc2b0b81212637a834e8db71a84127c5d70dca2e6c52840d181c2093c068443d904214bc21e86990a9a1fcc36d8694887b21241a8913d190e0f9c1f58695087a0aec00b80770aa61b3406541d983b21a5c3668076900f1b3434c919a8d671acc403479592a20d3e2eb834e89972c343288b2689571cbc3d893bd09961a52204c8a31d0e0d621b2c40915121c8c5f08a0311220d1424a860306ca4b821a7c601095644521a6c2970ca217546aa8e551f7622446b2896716f60d3c1a680b101461e5417b81290e3920b6640803a881334d447d41d98d320762173cdbd022a102441641ad904e22a446d8bd3035a1cc43f887ef05ce258c03b402d904e1fc43f78a4b273229d2015d01508461c62014c02d005200ac91a494d81ca23a24a5c79918960a2249cd06701c60aa2499cd312306299a48ec9671392288c032491991b22c9a431c8a91872218c3668c1c922f22449c687568aff0d1424a857e922708942eb87231f820d0c1a28a890eaa1ab424a490da4ba1a7c87388e092071ab41db88fb9512211a356c5d70d5a4182354c6a9018123d66af8af08c6b2c343918b08878f213c1e38113128624445f7810f1f6e18d2362c56d0d8923c639b851880272d04997801291bb1c9406048d997c21b5246bc891271a2f9213ec8a504fa4a7a02ec05d089d19563da849e8b7316e42b8886e816319542ea81c71b0e419c66180b08077175401d46ff82e601da10bc6ff042d04565be811491a305cc64345c18b8221620ddc2a9112104361348612817302e40dd810c919f05cc8ad432f983a233c0b9832e8dab35bc764884b0b1e071436a409b961a026c58745778d2a15da465c7b505321c44a5745f780f62cea02cc7310fe2243c458805921a21ed45078a4b0562083c94f85f68b431cc4413861b1b7a03ec7258731104e22ac47183ef227a134431380d90b4101be1a1806e8ebf0d043af420184021dba461c73b0742380c26e88c2918b001c0d9833f1f82318a461c25714150e6e1cd8a0e91431a9c8d3432795960c9c57e4487890e14c243fc8ab1a424a7c43cc5550ae521de45588ed082207b2438c30911ce17747668865831a30ac4a18bef2446121e0058487148120b60b983e68403326c10088a68fab2dd43ea481b96461e8457b47f5838e44cc08347f38a9a14bc02047ab84961e423c3c66921ea1a1430f43c382e61a143138dd50c3d06a62408b7d03520f0a2bdcb37023646945a2448d8e5e4ef2160c2c10919137e78e93430dea0a0c8bc8ecd0bba0a5c82694bb078e137c89981070af51cae2f380fb055a309c37a917908220afc25642ad855a2d12364c5e7176e06fa33dc5dd05061bd46aa867b08ca29e44d486c88903395c2404729966e2d1429c8adc8dab06045ec460d8daa22ac2f386b70c1a188a376d11b1606138437989368d6f22ac2f386770c451a4e30e8a9a8d0f52d47774685808240a434b46779156179c3ea87ab0c3d19360ae8c6a8c432cb430e8adc8c230e2c14144978cd20e0c311849721c918362a687d480b30164487429b8f8a0e1414d45cf8a9a01022e6c24906a5170e39185c28b8b046c7e542ad966e179c3e785f3143a0ab45138b4b1cea1fb2156cb370e46174c15685c39f3a2bc2156cb370e4630645a487fb23222b1c2e98b3f1f820beca1a418d838a499a0c3cc1911561fe4593818d071637e42f3869d16f24bcc0c383ef181a2bac59884d12171063660c85ab164e2d0450887f90b8e2cc440881870d3e1a740c685c30b8a2baa0c3cb27168230d44078811115628443fc8b7925e60fbc5758e2d23b20d042e289a3043e25e44ba81870559171e4558299102a13447258c0d16f117161a0836f07e6266c5d290b723b224fa2e1c5ab164e2d044558a110ff24bcc17d869f0d3a392c56b86e5059e205419f8b31101e0dbc47488610e3611740c788fe8b572c9c5a088ab0ff201f4a298ac125e61a7c34e8e4b22361b941678da911d230d4a05829715fa218403d871b166206dc0c68225182a2dea0c6cb270dca2d04407911b11d2214c4308c350e3606340db948a8b432e1c3be457b955634c45544451915601dc72586230352))) (q (q (ReplayFast.packedGroup 6 0x2e5c502833f1c9e001c8e68967006e10b4131846701f2294c10b91b4806f28144db401b806e006c09043f5a5d2376200dc01b006e0fd2081c103018512263508c810f2a11721facf671c6600e45728ae713ea2b245598a9b1a8e471424e91d9172e24fc1fa8966883b175c350918a85af2aec5608d6f1096299c69887fb23b21b9432e8740806f00dc1de801b1ece22e41dd82d7142a2ccc5a08ac325fe033411280d685af006c01b82d715a60baea3c8ad685af006c144803707aa0ef47b382d70c860a9485f82370de21bbc175904d16622a9455e88eb01d2144420e8d3312390bae14483b115820eac55442d7803600dc1ea84051ece30d485f8ea1000e0b5c34e85e716f218ac3fc8ac115524644375888b1aed0b5e20f841d0dca446c6fc8d6f08ba0cfc49f8c311582385417582d688d70b8c4468427945e464201bc0370036109c3758488884f00dc37a8262806f006c01b842716662b645618b0f07562aaa213c0370c86006c7b38289270e1224235842722e620b4552446b9ece2b4c5668a99156203a411285ed1c2a00bc24e9235111a101c24a4427884e4e1c5848ab7153e4b7c19f849d18b64764235845c89132c8c5688b0715460eac55d446b927e0fd615482d6806f098c01b8ad915561874594426391561a74130403780360a242f98405077a446c476829710ee1fe4003803709ee05a41318a99068f06145bd426388ba146c73f81890c3a2a920c4c2252066300c72e416995a217c455140c599fe3f7c1a384170311006e00d81e7003605a43218001077a03e406286eb04c50ec63fd8a8911b1098e85f8001046e2ccc56c8b4115560cfc47780e9232647146cb85ed11d20b7442a89b8846f42fc00088b91ade2b5c554833f11de464c6cb85ed05ba12443b640c596462ca45938d2b0f362a2448c401b82d2190c00090bf003613dc0628e3303763f7414d90b7174a47644a18bef0dd6136c5668a991b22453c8de922283b30b7424840c58f9e05a41de80f9018a01c62448261112a01c46de8114818b190c2eb80c50d421b945cd824f069e23a44a88464818b00045918ad115462ef419f91bb1b2d006e0b481d9018a006c0fac6eb1e05006e0b481d901f203147ee94ad00361bac8b9807483b305a432180570396099400090bf03ea07647198fdd046e098c34f829b280a06ec43089ea85374a149be426384ca05a40e5805703ea07647ee82370ff2098c3e2829b03fe0af6a02942f11ce4baa14dcf97057a238a131c1691fba015c0fa81d9217e00040e582650e6e08dc3fc82631126225c0ff83b115a62b3454c8a2f1b01098e4718073181908de7198001046e136c97492850b1e42dc67f8c5b128607dc7d94237846e2b320ddcb2316522b440dd8ae4846f2b4c54c8acb01d247720ecc4050912098444a8899085a238423381d908ae116c1fa87f083b31f142028e8f16ce279c11b826308d60a6a038c2611132225c202807102e6032c0ec855309f910b624482611132225c4638b7d218610b40658553002d09862028261192e234434a4489880a1b3434c8b7d00ee0aec199934d0a1d098620288e3192e032c2aa85530fd60d641ab89e68497190c5918b2915462bdc1958bbd0c0a28bc8ee41f583ea2c1c07c8a77182507d60fa8aab154616d454e41f58bae40541958fc282d3001c0b4419f9556197c5944169833e05a40f3cf03054e359c646928482d309840cf81e7000242fc719812102d24ba46b381bb250905a6455869d000204847198c85286223a414b88ed23b21eec39b8073181a238c292882f058205a444f832d153212240fa824b0f56314c26e903f020d12262f38171193a07647a28a2c865b37649e7892882d31eec27881690bdd0b062f3887884c3067c0f384f71c660a0c61388e7190a0b0456985dd234614c20cfc1e71156000485f819f065a1a742f392f31cae14fc1ac826115b22aac07281091a3e394ca05823b09ba307a130c7f904c22c9c5988ad715521e6c19f8c5b0212347c3758e531aee23a423281f709121784488453f89823362196c3bd09ee0a0c61388710ee5067e202819f0d3a179c29f832d0a49067e0f38283184e1044473819f0ae717742db419f880a22ac0f688f302ea14940cf80fb079e279c1f382290ae6023a1e7c89f06b213a467141e7879e079a29dcc8d15d912061548750879f19a401b8121079e0f4e34e81dc879f0a0c61386ed0612239c64282c115a62a6456585dd0fea374a160cdd90d25077645585e70c3e1f54311412195b20394a1940378cd2002439b88ab080a0f3c613869b082223cc6de817503da03ec011861f0c46149401b90e507d22dd40d185d1092604840ee82c0879f1014455869d0a7e1b220f3c3cf295a079c2e985e701f64114319904f050607d40e38297020e30c20f3c3cf295a113c33488ab0c460f4c0f38676889f1a7c34e8283184e1dcc61888e720190f4e45592f30c3e120431143cfa17e072c5998ad916822aac57f8b291c9e2a240af8c350822105c57683cf0d3e1a7482a86e512ce263c7fa88fe879f10140e588ab25e61fe472b8f2b094a0e0c87a8bd513b90a9e3ec8ae4854b24e458440b9868e175c13483490d5a0f44227896912221ffc08980b90de614ec3f182a5146502e64b487ff122224541a38a73128629c41f88925054e0f3c1e980b8889f) (ReplayFast.packedGroup 6 0x240c49941858f362e948ec90b712ce262c014818511a60b7c1b28aa8830b2c349648df9126505d61eb8aeb076248a2030c6430f3628145938aa3160e05d41d7806081ab03143cd801b01aa027c01c80290376088c2028429146e0d4474789e7030a08a4173841d16150b9e0b9817b16fa14a2111c09f1a8e4f0c5598a9b1b2e03a423541858c86101451b8351044610743728185153d088e0b984f0830b10a41a891d90e6e0ddc476829716f6061417341bb8f36027c0148aa3160e2aec07482251c2a2e44446842719d5035600d80c501aa088c10881ba84970ebc54f41bb8036031406a864323b2092c1118a0d03761bc457490b716162a9c16fc34111a603a48c983f1137106ee321879b23b2088c4768b0b0376268c553834101d22f845118ce50c061b64448424b880a0d44038841d01f1088e3758125876622d42e688f10e6e0bec12888ed08221e5c834849b21a237fc7a540d5940a2c1c12588f1164903160628ea1018a006c06a803915ce040e51b90f5006d03560628b23165e025600d83b305f60252062c0d502060314a298039134d031606a8103018a35e406a8103018a30d420888ab003641a4452816f295a19a422786b70c3e129426f40c58f3628145938aa30ee634ac57280c5273e0ebc96e89610906159c11183bf1d91040e06a812502060e7c04f8211012b22ac00d88b504a21cdc1a980fb1a424e3c61a8411012a126a081c12501aa040c01c8a9b2716197c8ec8c3500360ddc942829716f6465c0c288c90bce21fc56f4103824a30d420880d50be6006c16f800909ee001c0dd8aa7216e47645d2893f13461e6c81c8e7f0052239c1a08d1d1336040c241821282071d44240888b01b6424c08142df915641a424d929f012b37c404a8201914a1cdc45a8200837747640dd8ae885531bc45bd41bb88220ddc834849b250a4a7c6f8829703622dea092c0d500362b949cf8039164a001c5728aa30be622e4478866907a60ebc68e8a0505063f2c33d8185024a119206ac79b003628dc87a8e7b006e03540dd809e81ab006c214835113ce0a8c51b90f5006e031473d879b0be606ec16b80d50cbe38dc55440d5803610a41a889e705461e6c39582a9071603545ec8186855317cc16b8a3711564ef4390873b0e7205ec74985ab232106ee214840511560ecc17d900f08e20e2c725831b1db24bca062cb270ee62f6201bc351146e10a420288ab1d1e2d9c07d8e4b08da149431380090982023a00dc01b006e048200dc01b15a600dc1fa8ae6803700dc00d81e680c3234c1b2401b806e0004719879b005206ec030801b15922b3446990b7174a47645f089c907e2089c716401b80c2006c0938037000238cc3cd8029037622e406280391a8e4f0c5598295143e2e444e88d6500ca056e44883c51719031601b80011c661e6c01481bb00c2056c132879b005247645cb8c5b127e259c4a1898312a22ffc062829505522b820adc6e5182637642168a7680c31e6c0008029006e38cc00d8127037647640ad803915920184559415b824e001c0008c3502b61a743cd802904ca0ee417584171ace50c40398c0d05be14940cd8aca85d70ee41328127000e000461a815b0d3a1e6c0149285286201cc60682df0a4a066c56f415b800247643cd80291c661b9414b815b15922e942ee8ecd128622443608bef1f6e25bc464415b8dca26dc22e4037806e2ccc1758b410e462b64202801b067e056c5a08b3305e64bfc29c87f907950bce5a08b2916660ee42b5869d16f21fe418984a50b06272c4218aff06660bcc02982a10f762cea189c5e70d3a22ac123861e85d700dc00d82eb062613c459d42eb8f9e07e656c8007050617747278c2b02be170201bc03703f241349f942778b7a07f20fcc0370036049c0fc83bd00020f5413b82a509120baa26dc97915ad09de3cd800100520ef42f982d704ee1a742f3862b15ae476403042778002446c71b806115ad07e63cd8037080a0ef400d8001005205d40fc827701f2136c1d88ad689b70ef40ba879b005210140fc827701f21226328879b005247645cb8c81127e13f44b3427787720994202812711561a742f38c3516f218ac20882df1cae151457e86630c3e008c26083590a4507e60ba879b00520ee413281271bf2304c16f800710e105d63cd8b270ee634ac5448bd90e1607e436a4037806e2b4c00d8175062613c4597417596460ef40ba842d161105d6591828310a621447278174806f000401b83bd003609dc2448217062613c456a4217a236085a244c01b006e09dc1de812709b6098c3cd802923b22e5c6408489127e259c32884fd93060aa2278cb7d08cd0c4e202831285530cfc5f08a2300ca22444ea82a889131e6c014848889b71e6c01483bd024e446c2168b97190205d4244c061156d05d660984110dca506c202812710ee05d45be818303e214b4047896f08fa232429842778f360ef409388b915a2281455d833f044a01844288c4310ce203c4934061972e1e6c45c833f1c9e089470a893f143e064c4c183ff05b2266c030827710de40cc2818628806f000403883bd223600dc56882178dca304c14b8b7b0382021201bc0710f360ef400d8037085a03e40148216885b19441c9c6e50911085e1dc8265080a049c1c98263186a1b9416f887728362df446681f10a5a023c23e8530806f)) (q (ReplayFast.packedGroup 6 0x5fc0c381bb80f606e20c3c18702fe1b940ae801306ee30d46b791d9052e2bf403e8b7b232e23220c3c17f0dca0574009800b030b1184474417f82ba05f63b9828282bb002c4138731012a004c06fc72d104e22a453a820f09a2133c94f8c0d0012348413990f68027004c06f8fdc81cf03a49bd83a307de039a06fc01300162ca456c8aab075200ac4548121186a101420880a90bce1a74471805d183a20ec36f81730196502c1f389e504121cbc44f8021052610843cb40a99556187456c402b812a1684a2a40138056190c009803901be02a43758d6f046e2c32054c0df005622e405440df8056004c01c800b104e037c0ae87e10d320a6c0b6c73103a6154c369415d915243dc13083ef0d7d039e87b82190d3e023453a40df80161cc4413802b002600e44548033005a00de6058ad5085a2c2a019c64315462c1c57280e90bae358c979402b801600ac247802b001622a433480330bce1a743c3862280670a0c3b9884b1862187456b402b8026002c45488270e6200ac00484cf0e261fc2015c00b0066001c3d98669007200ac61a8411006e098c34e860d18f500de3348731104e0eec3f887ef14960ac48688a75041e1e5c268889d181a155c2288475012e1f5a015cad115462b94084917904c5004e45c8007002600dc05486eb00550336466832e8153001c85f8ad115461dcc2258b07050603a49bd83a323ce477c16e86c4806f004c00082650016093433481e7295a1e9c011838b25d600dc59282771add008e005824d11521ed42e38711107a307441d8faf00460f0c2f58cb1184d004e0058013012a02a40668071057a0a6a066c6e50ae502a604a8731104e22a43da881501521f8424f80b182ae43da054c731104e1b942ee87ef1f3e14dc60689310cf1025639888270152171c00440758ff23074434818305fa2f44542406188ae0b3202ec4051152233c34b4037830e33da015cf031e7208dc07c401b8002257c005836d06e20fbc0c990f70d3e1f843728ad500562c2a009cad11546002c59288270f6a171c9aa8c0f160d002e005801b006e0ed40668b33165228541bb88b900260a2456194550072027c11284050676001c27181df052e23b487c8c4516f6249c80c8d548027002c00d80371666017459d8b2909c60bec00981170f76046202ec00b003600dc59484e316762ccc50a82fb11e22bb457f8117161e23b41ef80b1134500de005819f15562ccc5948a15003622e41d7805d05122b0ca2a8039044a28dc0ae90f5006e2d0497f92e1100a1294493888f00c22c3c455872b0c4e1a7c635869c80c30ebc0738364806f035401b8d8480bb002c5948b3300360ecc066805d16821c8c4488b3b05f6138c99788ed0bba1a7420886b720d205bc334405d80162cec00d800b16522aac59988f1012a2bfc2848b0e809b10a44f3400b80163a84026800b00c2006c3cd805d007235e40938c3504ca1044834816f295a16f40fe80de80bb01340058061003601740b680751af105b64d3945280eb22d41da8405146e0d4419d83ed244a06f472081f101fe095c1f0873902fe13b42a7869509464ef425288ab1a6247ea02ec00b00360174005838b1a32013202ec2fb27ba2baa026c00b00362c8c59387731a561c8c8c88abb009a2b949cf8a0512823f0410f85df0bc224448e689a311d5013617d8b248017006c030800b009a2b9c01c805d165e2c24591812711e201d457c405d96462cbc735813a809b002c59181750035002e030801b00ba002c0b6803916a201340938377216e2e948ec8b0b0dd601d447b404d84ca1e6c09388f1000e42dc5d291d9127e247c026817d030a353c89a418591da10447ed849a82fb2bcc37580df9192066406f416d8016006c030805d02ea2b848ec8295024e0ddc94288ed052e01d40be88f6814701d456f400b8036018402e8175024e0ddc45591d9186a10440b68039216e2e9409d800909ee198c0cd800b0d3a18346068c9680171b9404285310016028a09dc8ab20d2094424d88a5253e08043b793050926392c09d416d80ba01840038c35003605d48ec83b506ee22e44fa9285052e2ba45bd816d232e355404f8d4721f2222c4478927170105d61bb83bd042e035202ec06100360314572803902ea2d44592879b160e281409388f114a62bdc1958f9d20ce01746b94175818a2b9401c83b5000e4734592816d915622d439b81750d3a179c039938f1a42326c606855504fa06fc0e4816d1e9a1c1a0bac5dd1d9a1fdc26e876e818b0d4406a80070bba30ac3fb8b2480c3006c1bb80c50c8601845048b23154a2c240748c3b02ea2b9c06a904d166235bc76491d90de22dec85a8305030a0a2455e847b10da144469985490e1e2e7c6728a7d0bb211620c2c0d503760bec5aa417581d228241a0919307e21bf206ac405085228dc1a88e8f13ce08a41734061818a1e6c06a806102ea027c01c802904460a943cd809f005222e41d8860b158238546c68225111a0b8c203849082eb031406a80610f36006c0ba838b037206ec8ec8ddd030a0f5c4d1898b12660ebc5544185818a190c3cd80d5003601840ba838b037206ec0c28ae883770ecc2028429146e0d4473d817313ce117c238900f00ee0c6c163869910d21b74651417584ca190c3cd837705f647640ba90b7174a259c49f898b030a092c1d789e91552) (q (ReplayFast.packedGroup 6 0x2b5c60a821905420a7422d8eb70c89033603a8265006e00b400a8013001622a40668f030dbe033c00f87e1107a2052067cf0302ee2bec13b8ddc803f0ee439787b5003e1a5c0df8d41273252340f8866525760552066c02d006e005400588a9080a218c06687e10d9a1a64466881504624c4c28b82b716721a546b78ec90dbe10441f140cd805a03e420283bd00023f8485f807504ca00dc00a8013001622a445c92f30ff23074062818303e205cc56b8afd1f2206bc19f87a70cba21bc06c836f10a60b6454284910962181203ac037002a004c00588a9164e01d41c687e1054e4bcc062c8631ade3b2436f8411019901d6568833f006e1dcc5938a0504ca000400a800b11522bdc3d38e0b054e3b2403a92f30fc220545924037802a002c0588121001600540588e33104e00040168013115200dc01c93c3008e0a5405180bb21ee1a7c9c587e7094a4eea05dc3ef181a0db426683a6814702c409380a28163209c45482610fc21a640b640378e620ee401b838d0f8202c2024c7e121ed00de41387311fc2127c3da8afb164a16f401b80bb21ee1f841188333269a511c93d40378f3201241488a490a1500b600a80130016179c34e90d5005a00dc04dc0e5022d00de009800b002a179c34e90d50036008c01b803928bd011e03e8ae4806f002c00a801b04ca093401681b708c214545928c3511d209dca56402d802a002c00d81e700471a742f388a925e60f0c60e401b8d3a025487b8c0d09a2153417640158016005400d8b29161e1b942eb86a100462d04016818528aa10141a8918a805b1a842eb86510dca285456c8dd9067e2e6c1a48ffb1319008e00d8b29002a2c3c35086510f9e093a00dc0150026049c005801b0072008c016817d02ba047c1da8bdf115210141a8833b009a07c45258c1d25e61df4266866a805b008c00a801b007200b401b8e93099500de3728d6f15ae0e4c586402d82fa008e00a801b0016008c0168c0b006e05d49c54037807203145724023802a006c01c800b004600dc01640238002002c3988827002a006c01c88a915a22b9419f8b9722364bcc0238c5b125a255409f8b0700163f84011401b80360054009800b019e049c372819f00a61f043ce809a819f05f400dc0150026002c41387310036145401580cf0dca2c2c2958afa819f002c00d80c98a2a2c92015c8a9071a1f0402987350eea032426183e08037002c398882700260ee4454802b00360e343e080530e6a1dd40ab81cd0192130c87b81f1019e1a7c41f85dd0fe2462c162401b8056002c3988827002a22a47f087ef273229d434782990432006a015c00b0e62209c00a801311522c1c015838d0f821dd40ab84a5062a43da015c015001619545924023904e22a41de92f30d3e212200ac0130016005459486e50046027c01580df022e01ec30840df8016027c56c833f0bee2b640058b2900562d043728a1515fe196c47488ed10ae215420f8ffb128626d42ee83491229008e00980151652091c372800b012a093408b8ad91bb22bb401181b8802b06ec005801303a60ed400a8bdf104e037a0e9c1d3037705f40098127001606ec0aec6e502ba37e20e9c015001622a441387310506309c47384110fe2292c53a84d1099e303487b81ed0d3e321401c8da915bd06de04a824d0a2a05da00ac0150dca002c04a824d0026049c0cfc8e902bb214c42894bb006723246d488ed036e06444b74015801602540be4013802a004c005803302ba067c0e4d45502d7062c0b5419f802a057401980130016088c0c3c46112990576019801515560ebc009800b00561a740e486b723f2074c2308c1a806700545948aab075e067c009837700161b9480a8c1311d20a5c587802b168206e4230885500f62b0c01c8aff24e22dea00ac0130016061c00a803900660574a2f818b915228dc1a8804d02e605e460e92f30fc21a3434582b3056e005c0bd84e708890576019815d0c86005404f93870072061c009800b09ea05aca2993c315ca2a6c5598adf109635bc8ec818b0b7a1bc40f1831d10d905ae4548405146e0d4402681731496307497989b10c2e1a2c3ae93bd0f9500ce00a8039030e00cc08fd4531d262b92019c15d030e004c2028351009a0a8c0198df9083a4b22019c15d002a00e40c3800b11522c9c3b9817f006635bc33787f90fc500560c3815d0026002c08f8515002a2c94574834116162a9c1d791931bba0fc41f9841b0832365c63e91d9139207ec687411f8016004c0c382650a2a05dc5928ddd217a07840fe40158f820ecc2028429146e0d440268e7b08be403c75282c7039a09240b5811f0029061e0ae80130016061c06a8223013e00e49e18a9b005a4e2c41388a90f661f9c9aa84a504321dfc7e1402d8e6200b2111c731042e1f049aa823101631f840584217904e22a4104c731017643dc3f08d7d0d1d02ee05d8c0c830f002c398882702ba190c00983771152061c01c80330dca0a5c47684bd005a1a8480241878016004c28a815d0c861d0c2ee8b250d662c2a0bfcaa322ba2c1a0aec15d0026002c0bf869d03921adc0c3838b1836074e34e85e7115219b434b4187830e002c009817f03921a742f3815d11521cbc9c784c90c4e43d434b86df0d21061e005801302fe061c0e4c69d047a28da0c3c17f02ba002c126869d0cd21ada0bfc15d0016) (ReplayFast.packedGroup 6 0x2ec024402d904e22a404a820880572d242eb86a10bfe12943ba87c11bf62c0a00dc00900162b745968aaf0cbe039c589861d003500260058b49166e00b4004805f00162cb40048b13005a00ac9ae80d5146e1a84326402b80162d2459b8b2d00122c4c99f802d005e035408d802b143a4d5c03a402f866200ae0178b02801300ac016800b16922cdc3cd8b2d143a00245a287230ff646445638037160616f432e8941167e21bc427821f044e255c1908b4d12f500de6308118801322ac015802d001600dc34e85e701aa4d7402380730011011e455813b1a4210c41004037801600ac0168b2d0d36380c04284dd01fe00dc9ae840508520d44912804d199a3a3c45a8436806f22ac0058b2d008e00240cd8663072e325c2a1869f03be25fa015c02d00162cdc5a4802b006e017e5a28b3f03d2255a01bc00b165a2abc0158b13202a0ebc01680d515e24d7468e8037005f23c459f402b80162cb455783af005a2d2459b879b143a17cc455802b168a4d0c1568e37151225042528b3f158e087c4ab888f005e1a7418886271cae26a2015c00b165a00b4081935d00be179c015887f167d00ae34e802a80bf380c04284dd01fe2cfc023c76f24d900b60058b49166e1e6c5968a1d15ba00040168b452686011c02f8b13267e4d5c1b2405f966e2d143cd8b2d055a4bdc45584a51c6e1fec19f8a1d0a721a7430f862f0cc62c0c2de84b30026065c165404780162cdc0168b4516921e6c3fd870b043e38dc0008add165a2874557865f008e2c4c6c1937b06ca01945b48a2322fd011e0058aaf166e00b45a28b490f361fec385821f00024d0c2528a891c6e2b7419f8b2d143a17cc45582ad005e1a7418886271cae43d45ea86970082169c867402f8cbe1e6c7fd83f91f8217942f189691256265445085bd097100b60058b49166e1e6c56e833f0002287445c802d024e017c589933f005e2b1c01c82251c2a1e7c1b689d1172203ac0ad402f80162cdc016805f267e2c4c02381270f9e2d243cd8add067e00045968a1d077201c457888d300ea2c0c02981e90fba359459f87bb10f6028c06187f91022266c09c8bb3005e005c72480d903de24fc74580ff2255030e5e2897510d1028e132831b0f164a0c1678a84805f3054017874e80eb1e6c15788911aca0f1202fc04700162d240008b2d1156098c2f3869d000e4d7413283b900be01ce0cd87a5181a149202fc69d11562b743cd8a1d160600242de8073181a238c29287f9030607c407a81af00264aec259876502a1011e093800b16922b7419f8001165a287445c8047158e00e41128e1506da064c02f8b13267e0cc41db89d11719017e0058add067e011c5638e15000208941b68193024e2cb450e85f3000e1b842ee90b1112244cc07687250b65011e3e7800b16921e6c56e8001143a011c589933f0bae17f2023c3b9024e1f3c0058add067e00045968b491f92001c370808501fe01140cd866300a605640ef84690e321a7c29240458bba114c3708a1d16061bb42de819911923fd44ba846f176500b60058b3715ba2abc00a802d158e4d741d58263162500b600a800b165a2abc32f8b49166e1e6c56e833f000228740388af11a3a00b4589937b01d2365c1f8802f04de01143a884af096e07a43ee8612808b03a451791aa806f2c4c59b8a1d0e1a2c0c1578fc2805b002c5a48b370f360004557801500e22bc41328b2d0cbe2b7419f8a1d11561a74a618109082a104c1c0802d167e01cc3748c0d1fb207da016c5e101b6449c1e080c2805719a40ee40158016188455740138b7a0cfc3cd865d10de3b6c8398a848017004c0058015005a00dc022802b030e0722015c8270e6202c4a2a802b042d011601b80150026002c45480750316011401c92851ade514c9c58827076a04e43f384330a4e130c94f4045801600dc00a8075008a004c1c687e1008e017a03ac045006e0ddc01680150026002c03a803902d613d45708adf156616f486f80a315d635bc76491d9055101d60168045006e0054005821700bf118468c40478e6243dc205840d0229011602280370192002a022c037005a0054005816b008d00de01680150026049c005803716522c3c56c86511902057c03a80450d3e031427b80e520aa1c5c38c82f700be25ba062c0370016004c0168b0f15b22ca43288c81002a057c03a80450d3e1f8482a893f059e2bfc0728ad9067e28543278719108e03ac0c79378808b2ca456c8c81024e22a49798045183a41540c1896f01ca1c6203ac53b15b1011656c833f1652285400088a911720ef420292f3183a07c40b981af01b24de40ec8370806f01d401c8037008a4a147814045808a00b401b8015018a1a7c3f08b51059e271c00090bf15ae2c34375833f0e2e1c64477844d0f8e25aa062c405008a00b403a8039006e000400a8013001622a445c92f3183a03140c181f102e6284456b8ac1161a132c0d7833f01b20dbc1b88d33044212441ff8b9f0c02156c4c2404580ea00dc00a800b11522b445938773008e2c9476480c50e5e104497987e1008a1ecc20484d9195e1dda022c00b1152011c00a80c525e61a7c94c8abb0a220cfc0168b0715ee382c5298045069209a40604075806e01d40fa80150026002c066838d0fc2014c3e083b9006e0004454840510c64bcc60e81f102e620fc0d780d9018a))))) (q (q (q (ReplayFast.packedGroup 6 0x2400588a90cb20d2c011837b11ca07a4003800100321a7c3a183a1164a1b8400f4023920a38cc2178254803f1c5c2dd8da91616405435685ff15aa1c6437381e512b239fc54740198012241493580090016006429086df06f623940f480070e5e478c32c869f115224141d0801f005606c421c82550046285456c8ac316822c3c1a48ffb1aae156406090211319008e004800b06f622a48f185210e5e007c0158439004500ae45883a1002e2fdc2d486d12659008e00483a100160dec32c869f11ca07a429086df003200040118007029242fc6d4890511521d0c12a86b3159a2c343188ddb06923fec38484e48047001c5688a05164e2c1c19f83491ff60f4405c898c803f002429086df0016001c39788b123c6196448283a10f6a1c54a658017039e006c177900908ee0a042fc80ac803722a44828088803324140d6400b80120d2c00540158ca2244a005c00b002a38c400483a10046075c7198fca802b002c00490850045002e004801505120e844728521000e1b7c00d800b0ff234aca36843f0be2322c2ee801900ca007c5998ac312262d0200fc6a1010a177435988110605002e144800b0b0a2b62005c0070016177400f888d28960cfc0a9401f97e2007c5698b311ff60d245e28937010a114c448810f12222684089865d1f6d007e5f8809f27ce3f046018ad7158221f470a919108a6064c095831f0185006e458852123c624141d0873724361e2486d8016802b00241a580151676002400a8ad9067e2ccc1d0801f1331005600a801b004700245928a0d00020e84472800703d219847198b0b0046258c44840238d420edc01a8ad50d42405403286e712fe2ecc1f88ae880370054000826500120e844728521000e07a436f801b003e008c3dd802b0f361acc4e0402b800e006c0158ad309b62b32015c007067e00ac7e0889112c62c22015cb0d0f06318a011c001000e42fc011832715f1008e2de8ff5033235245848acd0032004a00fc8b10a42478c48289c50e6e198490d87bb002e16a41cd8f4c8037001c5918ad1140a2c1c005879b0f9e17f200ac009210a00540eb8e3312d90056004908504ca0e8429080070dbe002c00a83b900361eec33180dc8037002421f87f9115624141d081cb00362be44fd85391595006e00090bf0b7a36a432e8ff510de1a7c35382ff18ba237c5428e3307de2e7200ac0090742421400585210dbe005400381b30742177430e88c51549005600483a1210a002c29086df087e22ac4828669002a36a434f8497087606a430f4015906a2a72005cb2315a214e459340098016002400a801b26ba007c06a816b0316008a00fc01b002a002c9ae8351009a292c202800911522cb400f8b13267e175c35090150bfe2abc25283b517be0cec3be81f11839007e00d801500164d74214800911522cb459f872f277a03ec15f808480370054004800b0a2a2cfa00ac0091152002c5968a1d15ba000400d80150056007c563803926ba101459f872f005a2c4c99f802f0f6600dc06c80450fce238c3bb840909861f84525822f09d501164318405183a23340f88173035d00de19f88a9117230541b78219044212440468cb8805f002c004801b002a00ac00f935d16922d145638add00022cfc016933f162610143d48127067e22a45968a1d160616f428e8b83005e238c34f8da90e3e113401b84a50962185c5d9821901d6305201bc5050c0a1664075896e805f1ea42de8b830a3a218c202833f0ff23074466865d10de060c0f88173109a06bc06c8c151a66099c4e689c8805b01ec011401f80162cfc005802d267e2c4c00a83b90056006c5a28add067e00244548b2d1692287439787b5003e13dc1c68053039a055c3f085b110f607a43ee818303e2238c34a87f9017e025c0178af111ea11241348349078e11c418d886b0b5a16ec18c80af0c1d00be06585a700b9007e00487b50e5e002c016933f162600ac00a801b168a2b744548b2d16922c0c0f487dd26ae007c40a87770fc208645ad88e2803f1e9c09388a90ff220f432e8bc50fc2213c00f896f0dbe2322016c015077200ac00d80091152002c5968b490d3a179c1268b030f4e16f459f87b50b8e1fe460e886f081a07c407a831b0a5a189c11684c902e100ae00a81270016006c5a28add067e00243a18b2d16922874016802b158e1ea400386e11ff61774042810f08a60d2459f891100f6044c58185111c1623240cc8bb2805b0cfc5968987162500ae0058b3f00162cb45a4801b0012093456e8b45002a049c581865b0b8e1b8437687f90bba23240cc865d08a6213c4b740158016006c5a2800115ba00245968b49143a22e4557865f002a00ac563803926ba0eec3d48b3f01e62c0c2de804b0a262e0c252802d16264dec1d184b109222da44c98ce4805b1014454869d0bce14cc5bc8627183a43d40d1847507d100ae0058b2d155e197c56e8009115200ac58983a304322cfc5578b1301d21ed465c84a510e900ae00a800b00362cfc004824d0bce1a74454800b0b8e307433483c308c5006e00488a90016209c398802b26ba02c4979869f00362c4c99f85d70bfe12943968a748037002c5a4800100562b1c004935d01621ea400d81270f9e2b7419f8b2d000e011403d8b3e8057006c0048731104e002c56e833f000222a4596809516264cfc015802d071a) (ReplayFast.packedGroup 6 0x223404a8b4b25f62cac47683df0699028e19c83b906cd02565f08891226e3b2c2bf408d81f2027a044c5df0bc201d60318847133a25a425c8e7280e700440b3407182e62f8c297406d89ae3f8402e8a0d15f6175425a8ecb1ae6419c35e80e311ae298431e406597c244dc7658dad0b3e211a02ec009167900ae002802a809b002459a8b01140e2f840048ac5263a01b48198be520e2481c8a1857105c20302024cd5501f901160af828d156100fe45a8737007e24ec7a4403f916a1cdc3db8f49176213a412b929f0d2a348201bc05b09f652aca6093e6806b000400c809e805f1e8446b402d800a2b82015cfc115d5008e00484d2803f00245848b0d0c6a2c444019191156e3c1407c8ae080330ecc0a240159aaa34cc25381328017147c004c00918322d4400480150056242445488311d660064719801f0002002c0118659061a0c3c2ee869f07de3034205855d0b022ba401687bd11222afc604902106de2c2c3b381a115f900b63ba8d070ef1008e0168009002a00ac48488a910623acc00c8e33003e002c99d8d05094a2b745638b13168a008c578402d805a00244848015115220c4759801f0056006400586e500fa3d0c85f801b15c100b600480150056242445488311d660064719801f00162aec5688b07164e2b945928d05094a008e2eb83491ff6180c2ff90210d5100560048c190012002c00a83a1003e00b40118821003e2264202852f0fbe201c1f5402d800e00541d080190002002c45c802f005a2cdc50e8add158e3d740f48b13168a0cfc11284f91aca1c8c01a402d8016006400a83a1000222e485f8039006e2c2455b802d161900de00c8007001600541d0802f217e00dc5988ad30c2a4ba42ea8d8708a626f40af848b0692043c1ef8be8806f002c01b87a31582131455840378002001c85f800b007e00dc0328364807f2b5c375882c806f43ec1128b90806b249c3a940318dde2154474402f80022c8c55d8ad1160e2c9c11287a3067e1c8c2c840158012006400080070bba00fc00a82e9002238cc99888b10a4217a420884390e0e16242d4895b0d4222449d98e03047629641be8ad2802b00fc2ee80070012242400c800100161b840178b37143a2b747ae8b13002a0cfc350882124ba00d48f38031237a12d48ef90b1077a2112017c03f0bba001c0048019005e0ef420280371792208444c87df0d3e462a01fc0070012242400c800100162c8c5028abb15a22c1c3d1822512260cfc2c88b2717c21c948a1801110420f441f78b2d0062238437a83bd0d3e263201bc00910ba00dc36d8b0c806f000485f800b1172006c5848ab7005b2b3431a833f25be035c8c8401b8dca23a442a829718261a842eb8c3b097a445433c8b9b069202cc29e8be8802b2cdc5a28ac7002a2c4a00cc0090032242445488311d66002c00d837b0ce64cea00dc00b013e002400c802d121222a44188eb3006e22d401f87b10e5e341410c801b094a0114578890d1625011603e805f15c100de48488a910623acc00587c9267500b648488a910623acc0058abb15ca0eb45928673007e34145838219094a2432015c8a91212002c5e9927f19a2303200cc009121200b400c8405085228dc1a8804d05aa00ac1da809d1cf60e7463f8477041a0cdc1634019803200b400483770f92011401b857a808b2c8c593939f234900de003800b0dc200e457585dd050623b442b8855031a2dea00cc02d0012002c1d0801f0032008a016c009121230640088821005a00c451b8351009a0f34114889522dd00c62ee8007001600c459b8a1d165a0dac5898ac71eba2bc408d86e1044a1a8448691e7096a038c2c985908063002ca27802f800e002c01c802f15c100b60048011001610f400f8023807207fa00cc01f1132224c4848405085228dc015817302f20ed462681f30fbe11dc19b87e08017002400587bf067200b2005c0090016008c00c80310bba242401b82e91c664cc429085e90482344201bc0230012002c00c8729006300443e940198016002419c89090742067400f8c19112a224c44c81e9006200dc861801900ba2cfa01bc5c3168900c600480f7034d008e00580090062012401180451c62002401b85c4806324249354023801201240d3800b8012001c0188023077a306407c802f006217740058070805f1bd43508c2717360a5c1a784bd12a20e3a011c02f0062008c719800b0bba1bd47e08f4280bb27fc0534019880a00641ab8997002d00c6004802f0016306400f803101f201743dc85d51126225402f807196462c9c391802f1b262b4202fc6eb1d6243fa02ece31236a2b52018c1ff0062011c71988910e462b5c6468b26808f0fd4569400b805e00240058ad50012002c60c8b0b0c821f3c42e8b2525ae376457486db00e100c65298c8d1b2100be0048049008e00bc1d98339121200c42ee8b2f164a2c2c3508d7315f61f0c6278c0d22ee3252024c3b306721ee464f8048806300dc00f889503fe00c47188d1a809324240248c0d106e222446d40499212348a00fc909003d011e0048045904200dc19c8909110a157c6da916f1fae225444d88a30e7e2f24221840b058900de1d9840508523252017cc19001100b64848316805710143f4402396462b4c51a8ae6803f1f6c41c8c4d0fc232ca00cc40506ae11da005c90910422092004c0191676)) (q (ReplayFast.packedGroup 6 0xc70a836d0bc622ec2fd4043803e010c02280650f4639d455d40658be622f43528abb117a1ac48fe86af226e24ac49e892f130225c442388ff044a4644006906f111629847278c1512ce02cc37c8ea6808b0024021907b158a4c742238759111622346bd8723094a38548a28065001203645628067008901962b6856100c9019e00483ef20f62b1400f82cf07e204d411c8aef0476028407d8b2b0dca37e460982970822019c56d8e4f14a2170434f85970c4e1a0444c8dcc80cf002450984dd0af101160048193143224bc4c48a9507fd010e00f85f300ce010c014806d1032205c03c804511fe01d45588e4f12ce310c37c8abb0d4a415438d865f176501d640c8079102e24bc4c08323125624f44b888ff100608940068271143e393c11f88bb12ce178c37c8a5080db0024014931d15b60cfc72780391656249c37288050ade15c4528888b0ea9019e004907b0f461d1440b89ed02162aea021c377003e17cc014804300f2200c40c8817000a24bc4958971130226444e9893d001a2aec3728c13048630ca006c22520de0c8c1388245001a000c3938a1705c9010e0048377008600e459586e518260a5c9d784bc80cb1bd433c404380124c745628029116a1fe42b8806500722cac57789270dca37e4609888f068a0a5c0338b43103a1cdc30d86d700d60b6c3f784bf04e2151c2a5823b002e010c27940678dca00c43e88a4080cb06540cb8374809b166c2e0403f806e296c141403b832e1d4c3b482dd0d8500de32585dd184e0a0c6aa904f06121702016c7bb231d00ae19f8c5b172e259c2328c432205007e0158b0b00562cbc00f802b005a00dc1d085d70d5644cc5069137117a16744068b28806f00245928a45026d00b60048b3d005700240158b11005a00240158b111612007c587880d138227f458388af1b5e1ae435286bb074200145899137117e019c8ec88ff07de0a9407c804d159a011464089668057002400f88af0056002459a92e516461944599907500ce3b2c767861902ce1cdc01b8b37033a1d3471c403780122cd446083ef02ce47645cd9489172e0a5c56986e5009900ae004801f006e00ac000809f05f60014033402b806e007c01d83a1005500ee3558daf142a2ca432880b4805700dc00f8b5100ca00ac0e540378012007c01b8001013e0e940538341007e4f5c44887210a3100de004801f242e2cac5a38a1900760e8401b403b97c219442eb86a118761ab44bc83b702922e7c2ff859d0eb612bc2039143122a0fc44a989ab0b1500de0048b2b0ca200ac01d803680a338542a080b30df61a02026c46d0d2a3a3c1618687169d00fe00481cb1fc22c045038b4727ae0d7483388d72266203c40888dc806f002400f81cb00523f840328b01140e2d1c5a5804d27ae029c30188d707be355485b80e306e500be0048001013e22d417d851904a21cec39c81eb0e0500ae00f84f7005600bc0329137156a01448da402f801232245a38b4b06f22b6a015c01f0056019400282890f360bec576402b8012007c4578b4716964f5c16983df16861cdc28c939506a210a423687f70d2a095c74794650141008e051808a803f00240118b11000a2b84046802316122c1c0158af31fc2217400f87cf00222c4c0048b11226e3b844fe903511fe273c4be800515c21e8407c8ab725be41fc837804b048625da011c00900563f8442e802314122cd405a80b10339008e0118001073e00ac04f814500d9008e004802b1fc221740118a09166a4b945918af920ea2b9c7658167118222f43e7801107de0fec3fc8bb5166e12c49488b9b20aa093c302852f01d22dac4b7815f15a5008e0158fe100460e8400885d7005e00dc01f87b91162241c19c8e3d110e168c47c402f80122c045038d7b005d008e004802b1fc2008c26b80651679008e0158fe110ba008c002806510361e8435a8f6916062b7c0b388bd049e02b2032d13700a200a40324051911a0142011c00900563f8458087a1009a008c56d803b80122cac5a58c8114324bec01d4023801228ac17d93d7004500ae004802b00ea2c44016c09f01f200b203ac02b00ea027c1d787c3154a028c0588123166d02c60048b23148a2cd203acb5100560e7c000809f00ea01740158001013e0e7c03a8b2501621ad48d740b18d6a0d7c17140959aaa2dea03ac5190e72176a015c02b160e2c2427b885d003e0044589800916223b8481a89fd226e23fc4be892b17fe248c423800515c203e455b92df0f4641bc83f8323009e09c424e8a610eaa01d40068483067e0912015c00910ba00ac5048b3525ca3b2c4608167117a0fec3e7830b176900ae27b802b16a2217404a83a10022175c01fce31112200fc02e40958012017489b8ecb007e30245928689167e33f481a8b9b20aa46ac15c80e917661c7a01fc0091d9644dc4478343068a1254a3d402b96a200fc1d0801101a6175c04a802b004502560048341273e2bbc61d805b06c622fa01fc03f012a44dc687805191161c9c02840ad8ff2119a04ac03f181213dc0048b2b16964bec9eb806903560a5c8998891105a0f7c6aa848b020e23da028c72500a2259201fc009115e22344478341067e0d0c1a28095014e44dc76584950bfe245c9f7805b007e4b8a053c00915de0bec56d409590ba002404a907b0f463d745228aba812b0024644833f111e) (q (ReplayFast.packedGroup 6 0x421c363400f8012003459a84f700722cac32386eb001d009e0048b3510ba2d0c967837f14ce35bc76483010b2a31e40e28784801b002c00f85f3004e00340158a0916461a943728da90506214c4288a5500e900ae3cd880d1b5e011c35286b1140a3b3c6ce88ff05f600ac568400d8802446c02380791d9e023440691fd1cfa00343f6884700862aea046c04714122c8c47f86a50dca37e473a846510c23c8a006ce7d0019009e004800b10ba286459a8b2b1bf2446c372863f10a62d0c0138265011a2c046d488c90d4e1a8c8cb896f127e049c4cd812500262b6a046c0090e6e13dc28c8adb191a01d2013c009143200e40468027160102360048b2b09ee01d660986e50bba121c701405195d60bec56b404790264942021cccf23fa08948c8906f240e222c4468a6100a224fa013c6f50c96071c2ee86f50c960a0c6139133031a0a5c8bc84650e0a2dea006c79b0019008e37a85f0801b3b3c03c911b101a36bc8fe86af125e23fc4958981136624f42df8e5d220621bc11283348017002400f8043001a2d2c5a48b37143a2cb40118b030f42001489b8ee115e2002c3dc80f719822d147998add0e4619247e884a9067e22444238219043e02444b4823b017a347a005c00916962cdc89b87a1143a2d24563800b044a17d4497898120fe02b48eb4023801200345968a1d166e2d245a5801f0be613dc023826501ee330402d8b4515ba4bdc78288bf0e460cfc1fd83fd04d2224467685e10d72008c013884701122abca61897312d201d48648425060a0c041014047801200345968a1d166e2d2c021801f0be62b1c7ae935d044a44dc77085f5125624f40468e5c808b04e41c34031800a2bb2006c043001a00c40048b33164600645698b3514124ba400380471a32011445f8e4f038639441fd88bd186a057c2e086b901620da2018c00d008600c404a8b29142a03940038d19000a394489b903515da23b414b884705f62b64727836916b224fa04ac019003e17cc00390bf000a44dc02288bf07fa025481a8847014202cc0368aca8143001c0028045117e0ff400c90bf108e099427b8023004e0284059cc8102be25dc49f86ef11d202c62cd914c8143359c54c88ed052e432451e4095800e001402288bf07de22f434f9137003242fc00f85f315a208540af8e4f0ac615b4050881b15ee1fb401d91a9164e222c26e89c30129028600c8ad1067e2b943dc801f0bce008c5518baf021210440508381164e08ec39b846717c63a3c160878f0f220f3c0b98c9d0aee525c6638a2c808b001c00c83390f721fe402d808d0e6e2eb409c888315ca4a147198ac90b96346461a8023065900c60048043001a2d1c004801915b60cfc19c87b91656007c00392fb1bb22bbc727815f008a028c0118b01038e02b43d08030815b119c4118be322a61b3c0f880ee8063002450c8d7b16861d4c4488031043e17845f440a380122b6c55682b50592394a022c00911d230d45778a190ff2011423388830652089c5a185ad0ae2296c38e8191108d02863918bd70eae1f9442a821f030102568fe8d55185629ec4b38b7b287a1202006c009003e010c2f9800d166a2af401c8ae7011a02843d6800916462cd450492e9000e346445f83fb07fa22f414b86b9012a211c48d8b4d0bc2251469980ed14fe31142cd81290c6d02860048b35011a2c8c2f988bd0d721aec45f83fb1412246c4a2892f1302211c59192e9000e0a5c1918095169a178410d8d3301da41fc0978c45142e29fa04acd5518565222046c7f908ce016a027d4bf1cb9003601c8043003e17cc003804f001a01943d0802900da022e81a85f5157501b63d088bf117a065c89b8215108e24ac37581c700de01b43a9839906e101b668c8c350612087c5a684ef1aaa28f2032c007117e22f40cb913700da1e8c4f68abb00ca40d44238e5f00ea1d5c4458725244501d610f874706c22d34448406d800e00a445f88bd032e44dc032875920661d4410f83611576222c3929035186a34646aa8613061228f2032c1970ada085449586eb127a46f4109400d800e44dc00f85f30ff2016c401881708ce2b946a39285156631f47288d19052e1e8c497892b12e226044e9893d20fe090c42c800d12ee31140978c14809f0024003803900864c7497d88e9052e23b4022844711161c8c6aa88fa808b00245778a190ff2119c5a1880510aa249c447833f0129003e004931d158a41ec00f85f3001e111c0c4888b0e4a265472f9222801f00245778a190ff2119c6bd8b430eaa20148de800f124d010e0228043009e2d2407b8cc10e51013e0278005008601945768b2905f64a240fc406580ca1e8419c80190f720a0c0038c2711ce019c0b4802315ed019619c87b9003e17cc0148283000e309c47380670fda0192033ce750d4a1fe419440658bba1bd41418c2b1aaa0a5c2e0404f80122d1c021801915b6057c19f8b2b0dca376460986e50bba191c7018865234a00da021c043008b2cdc0228009166a22f43528b22807f192c2ee803f031a309a022c009166a016c3e78a0916461b942ee86088087002400f804316963d740228e75165901160048b4b158e0a145a287370ff21fbc29b85f5226e287403c88ff124224bc4c08847044a17cc83f8045009e12745968a61021501162fa913700f2246c4aa892b000a0894903804b00de) (ReplayFast.packedGroup 6 0x1efc45680570cd20a7ca418507040a081c07d80cf0ec61344264915308aa023c1f440cf8f7e22b43128f071082444c9218774819b0d4421483b30f7e22b40988735106603ec1f080f1248628b43ba808f09a21152065c7bf115a1cc440f86710e6a20cc2688455011e12fa064c35106ee23b414b8b25097a00ec34f823d0f2503162148da4818705bc83440c181123d1a015c5e7005502fe64082d111d223ac3778258801300240d540bd80121c0a05dc00927950076004801c8133002404c40b98012194a059c009026d02c60048a5e815f00249eb40ad80122e22050c009081d025600492fa81270024886409180124fa2046c009272d022e00492b880d300240344089801229b203ac009143101ce0048b4280e30024485406f80122b6a036c009155901ae0048b1080cf00245a3406580122caa029c009169501460048b00809f0024562404580122bba001c00b00062cba021c5e700e2010c25d8040808700a403891530d060f9c15d835900ee1554367804080771b94033402b805201c425f40038012002c00183a1167a2c943528daf00e62cea001c0090016007c2f98003026e2d545928a0d167a2cec81a91371dc2203473e92d7000e0a5c036802711160222001c0090016007c2f9885d167a000c59f40298d96208c3f94003941a2c9496b80071ca240d489b82971256211c49e80271116223c2ef8b4d043e000c1b680290f4229fc25c905511761d5a014c88f1ca244dc81a8847169a087c1b685dd111624bc4e98297011201b47e88243117628e2013cd550285004e1bb84bd0d3e173c25f400d868e309a005c009001a002c00980110e6e0e8459a8b230d4a22f40028c9115ce38e429b86df2341004e004800b0742003459a86751645003600583a111ca007c2f9802b10ba1e6c014800d101a011c7678e7d00f222fc3f6892b108e0fbc49e8d9d164e38e421787371d1e03ec009826505f6009c568401391622aec11291912066397453084a509ee12740578f470f9a2a8c3c783ed128e096a006c02b0f3600a4005801f0086003401d80090e6e099459588b107424ebc3708e0309ba283c6718251160216347fa8199002500ee00487f9121e14dc39b8b2b11620e849d7803b0bba1b84701874b09ba22445078ce3067e09442c64043801200ac3cd8029001622c41d0801f0be62b1471b8b430e6e010c223903311160024595885d275e1b847018bc51806137423f878d09ee1f32021c009158a38dc5a1931d07421fe4487853700770024595879b275e17743708e03226619e434086a72126266c530942712d1003600483a11af60032015c00b074200ac021803b165239d45948a150742205c3a2810a807700ec0054043808a00ac00583a1000a44dc03c803b00522bb459486a51cea059c3fc8817121e211c71c82fb0a6e253c36f8ad90cfa024c00386e700850116015800b008a00ec14440458056002c45883a1000a44dc03c802900762b0c5768b29050a17d43528e751682211c46087f90e6e253c1f7890f00d6186c36b8e390a6e312436f8bf70cfa001c0d88043a126059201dc3a10022016c73a80d31b3900ae004800b168e00446bd8009168e00441d0800d8ebe2bbc00e874915b5002e005800d0012217409b4027867e003e0078ccb10d1003e49789d31db62a1475d885a801b002c42e801f001a003c013826500561cdc01d8a091646010c97480071a32217c728894b117a3b3c55a86b911fe1172021cb23141200147678ee115ce47640278af90b7a087402288bd1a961ae4542403b803e002c006800f004e09942f9879b101a36bc0028bf11d9e22fc1fe803b008640d40a3892f11fe2b7c4c082fb016e2b2c437870f08b9010e767880d0f3609946ce8b8b05f6440c4378ad110a6214405b8e4f11a900ee40688bf07fa3b3c3cd82650be613dc003803b206a24bc49588ff108e260449e80b71cba21bc434821f0e1e119447681c1169a18ca01dc80d00762e2c445910310de47346aa8853029500ae2f98ea1001221749a082650f3636bc01586b90d7600145f88ecf23b224bc03188ff130226bc05b893310de1c3c22e80508057002442e934104ca1e6c6d7800517e23b3c9a9803b042a1fb44468569220621bc028885310a202dc62d88d4804f003c006800b003e100403e8ecf0056010c55e8b2315ce3b848ec804f15f216f486f8045117a1ae40139488808b1fe44098044809f2c8c160835925d20a5c476941b082205ec1f383ef118222fc35c87f9008b52240d880448087002c00784011d9e003400f85f3101a36bc04591fd117e08541fe892b11fe24f4021804f0cb6051c32e827508ca1bc40e84043803e17cc27b806480570024005800f08023b3c006885d003e17cc9a083d502ce2fc477086b91256018c49e89af00562cc4183862c805747647708ecf05ae24cc112906f1cba522c013c5bd0cb61bc4798400f8012007c006800b10ba17cc59a9217004e2cac007826500562c0452f80090cb6476450c86eb033227ac4648297038e465c043893f128626044cd806f10de1c0405b402b80122cac39b87bb05824bec9d78c350822146405193e908ce198c02983b906b2506c65388fd0aed003e004800b166a2cac006885d242e007c2f98ac5001e2c0452f90df0012196c8ec8a190dd606644f588c9232e24b449f89bb1336)))) (q (q (ReplayFast.packedGroup 6 0x64000839f120e10d49a48011003a0ce45b18479011606940508455004a3d6c1ee4037805600640008435120e004400e839f075e027c19c8b6307de022c050802500da2aa469d8aa4804b0ce448383db004a4c24383402b80320ebc553802b0032027c0008037167e027c00d80f900862c9201fcc89016900a6002802915c900de066801a8057006404f83af0002007c015803f154d00ae59f84d700ba00ac597805b1c620a2a015c7cf10ba00145748afb006e00aa01fc7c30231006600c83a1000600fc02e88b1017100fe00c801107420124069803e80932174001874300320e840088049141a00ec5924049800e2c9c50886a50dc2177473a8e510f5e19e42b28bb4807f001463e8ae515d600ee370811c804f40840274021899a130c8a984bf018a05cc9f2817a803724d402e401990ba006c0328a05004200ec00d8003004e2cb4010801900722b940688b27140a019442e807b15ee01e45e3803f101649444234019940a019442e801900772c1c5a880b480332814001885d00f62bdc00c800715a20cfc0af8e4f006e177461589b504d20d245f4402180362cb450280650006009c3d8872f00762d4458380051d962b9402480d1164e294c5e38d5501fa0be40af829715a21b7c45a8351085212ac44b8021072a005c14380d72885008645a8179029a00840a7404980ca2d440028ae5160e3b2c502808f05f62c9c5688bc714a6057c024403b8036009c00188ad007600e4063807715c900ee2f3800300f6298c45680650e5e0ce422a80570d9e00141e18ae48037009c001885d007601d402980610dca01a403586510d42093c00d83bd00fa23b432b809080d300ec02980610dca000c01387b10e5e298c03d80510cb6304c2088069007201148a98e0309ba1e343c8889f116a0ac41f240698822298c45687b10e5e0ce422a80190122454c05183b90dc5018601d805300ea000c013806100d62d440538039008a03440398095015e01a41ef8c35052e35544a18b7b067e0d2408782691229029e035805300ea1ec40478073015a029c0af833f015e01a4134838f06921c12056c06b0e5e323402f88b500dd018601d8053004e000c45680610072031c03b804480c3179c001807b14c622b4397833908aa006402b86cf00de32341e1804480772174030803b16a203245898a1d016900ee00180270076032c068806116a2035458980ad168a07a430088c1117a20241b182e10342224206acb5101be000c06a90bf01b62e6c06e40df948a2c3206ec1c316c2058206dd3ef03864fb206acb510f621cbc45a83510852035446083ef16d60f940bc94c5072a005c14380d789da05ea06ac6b527da27f468c86eb186a0b4414381c1133d03463d8872f01c2207c06384670fde292c44994a50ef22d7c2ba40cb80c200ec01c802926b9018601d8003004e22b4063806100ee39d43fc842a81931a94372816311d20a5c5cd9055214605842e0407780f622b42f3842b00ee2102030c003004e00ec45680c70072001c03d87b110ba4d7455989f515be3b843d6806115d622d43248bc711fe25f49428c7102c223b414b823b232e07046a98ee30e39031e0708a4b208500ee013803b16a202fc58980ad01ee342c46088bd1d960fec1478b4515e2202417d8add143a07a43ee8349021902fe05f8a4501f102fe0028028811f0ce43d8872f103e220c02b846701a2410c3bc88930a1a338a01dc3390006009c3d8872f115a298c22a87110032001c01d80f715ba00145789153017e39d43fc88330e6a0d6464e82f1011e10441ec8a2c817f01ec45680778d9e0f0a01dc00300f622b43d8803b0d9e015c1e190bf00c3001406440578f621cbc0304027967e2c940138b0b0087291402e402995c229140224027967e017402b8039017e2c940018ae910ba00a49758ee1000e283496b8afb16722afc14b8ff3178e05843d6884711fe009c8cb81c1169a25f438e86370436140483f4029903e032c2f38043005205b43678076817f2c9400188ad099e1ef433880570072001c57480c7217e02fa063c7bd099e22b41bb83510852033c1fb80c7041632ba05fcee116722b545e38649017e211a067c6e50d4a169460940cb8dca207c3988c1328361044a5e86d70466083c7ac83591f41015e02b805c80c3207c2d740578672000c3df88ad00ae24d445b800701961344264835901ae2cfc03080d51082179c06740d78f7e22b440f8c770e6a03ea065c00700ae032c001893506721efc4568671167e035497580db0bce104433480d70c0e187c39986cb00c1036e1dc88ad0f7e19c400388b7126a0ce406a92eb0bce10444df81311066018407886cb0c4d033e0b980da80c30d648a983390f7e1cd444080cf02f60fac89d83e7070a018416340db8d9e1a1206bc003115a1dd43bd87f9043222f434f838301b2305456a40cb967e000c02b8935116e22b43df84cf04a60ce406a80cb11461ccc1fb817b04621d844a488ed08220f9c44185c922a5035600380cf80762c92065cc37099e1efc4568d3f0ef6229c4208219067a1b3c1b880d905e9032656481c315d5015e19c80030f7e22b41d98005126a10a41a880cb019a015c00384cf186e094c1fb823112924e1c0648b2d168a0474063889b0e66336c0bd9442818f22b469f80c7108205cc25f4057819a032c21483b30672) (ReplayFast.packedGroup 6 0x11c03189a5002e211c47f85dd001623940078abb005202945e2811312e900a645687f90ffa0164593400f915a0e842ee88b111ca09943da88cb0e221fe427f800f08fa0d243094023802201e40038b2915fe03943d78e751fea00ec5da401f8006004c003801d024e22c41d08011000a007c0108ae5244a076c71c4021874201e445886a50f5e1b846e989f90605007e07281170029007600983a111ca004400184f7003a0004005874300f6001c0f490bf000a005403c8ecf00322b445838619236a1aac2ff8063090a51f200ec01307420044001802d013e002c03d87b3000e001400a801915ca251c04c83ed012e0e4200cc0790d4a1ebc73a8813003a31944fe4015807e2c3a009c0130002000c04f82fb017a00f400180130002027c17d83af002200bc00380b300ae001402d4013800e0044001800b016600649c38015003e2ca45688aa31d9e0cfc5cb8e4f239a008c769892d12ce257400988ff1a262c1c409919f00f622b42f388bd01b219a4a7d401f800e00449c3800b0166007c03d80211d9e476401480431ace2b2c14b8a288043001c008938715b22aac072833f237e393c0e18e53009a23a200fc011016601747ee4015800e004400c9387000a000c00580b30a2a00845948ae515462aec1a891cd003e2bdc0158031160e294c2258ecb01d20052015c0030bba1fda00fc003002202cc00585150042006402a807b004a007a010c01900060044059800b000e001428a805506ee4e1c067801f09ea008476791d9006e00a4018803500560a5c10e85bd226900d604086f116ba28a496940318e5e22b44004029953a1bac0e8402195562bfc56180e5009623b414b8a3f21922dea00fc72f00f61ecc014866700423e1c29a8f8f0156339c2be8897037e01040ea87068033001c0088003001602cc09380190092305c00f8b2915a22aec94c8ecf067e2e5c7278ed7239a24b44b38945002623fc583881300f622f457b856d0ad216e4285826d04d60dc43c08d1e803f004460b800b006a01ec27a801f008600c201ac007006a01760218a45159901260038011000a000c005872f00e202cc45a83b500922b941a88c25037a0fb407f825722f21a541f0848d09da153c25184c70ee2454c09c87e88093004400180b300e2002c00380190092049c002805700ba016e4fa805a80bb0044059800700ae049c0b183b5000622d4005872f00e20d442148c25037a0fb49b4825704561a541f081df091a13b42a78403115a128c655876b00bd015e0938011013600d2024c3b5116a01ec3d9802906a210a461283ed26d219fc1f0822b0986050409e88731f0d00660088003001602cc13280490a2a305c00c8b2915a22bdc767833f172e393c3d391cd1daa021c4b3898111fe02dc40983548033004400180b30016145460b81270092099402b804315961e9c00c405b800e4a140e88ade80af001c00880b3024e058c001800b000a145460b8ad9006a2bb40728e4f038622b412385e707922d0434f847315150126008800300161cbc059807b0a3200a407c8c1700922ca45688013172e0e3a024c0110006002c059807b017d010e5cb8e4f005500de8ec8ecf15362acc56f85bd21be00ac3788a2880632b445588acb0b7a04141ad90df038a00aa00fc01116522b6400f8ac31dc20cfc11a8c81237e25dc35c827920aa25ba015cecf1dc247644b38fa711fd007e24c8b2880332b4456585bd020a07f41ad40178bba020c37b81111bb618e43258fb680273b3c30c8ecb11fd000e02e8b25002e0e8400980030d4a006478490bf000a3b84767801b803e39d200cc0170742004c00180110151005e00880b30026000c5928f09217e3b8400d8ecf23b22b5455392d7172e32043b686b914d1000e0098003002e00645924025960e1aac0bf4019813e0e8400886a51e1200143d78ee11cea23049c383ef0032007e409801d908e253c6358dd31f3225fa00cc3a10d4a00c43268c48802f2c9400183a100261a9446083ef126a22cc65b809d1891000e0098211002202cc5928011000a0ddc012800325ae2ba4522940b00322c2a009c05d164a004c00b8127003a006c1d086a5003d007600880b3164a3dd400d8ad5157e0cfc5cb8ed5046a32048ec8fa714d1005e0098017003a00ac01e401d886a0ed400e8cf504be23cc12e402b8026005c21a88b307420ed412f81011f19005e009809f164a004405980170056291458540358022024c072844080570044003812702c6000c96b80192815005e99d801380ba2c9400b83a10026049c352801b003f001c85f80790f5e1b8418180848037004459d401780ba2c9400980110166049c00d8001002e2cec7708ecf23b22b545cb8c8112de09e453440178006004431d86510cb603e413d8afa80270ee40088013074222cc21a8ca3003600741a88cdb244a39041f080170e7a24042a887ef0ff200ac00f80f9214a20aa015c73d01f60302009cb2500ba24d400383bd002600440598377024e058c81c838b25d6006418480f90d6a12f2009c01101660ddc093801f164a001c02e8005019e2ba42f392eb0dd6502c25682970882004c34f817902f61cf42aa8089094606fc2d48706804b001c0678b2480331cc421483511cca0aec00c88290d9613442a683890b0d006637f84be8023004401a8018802300dc00c802b013e)) (q (ReplayFast.packedGroup 4 0x44002806700ca000c00780bb00da0ebc005800d07424054035807b115a014405887a70cd2230c3708dd31bf603ec464812d0d3e447c285400d80220014032800f00da000c1d7800b01760ddc03380b323b202544e38c35052e01cc092808d00722dec0068d55006202ba007c003116a0044002806700ca01d4093800f00a2196c00983a1086a1b846e988c91fea066407f81b517664894022849b004d004e00280650022019c00780510f4e02c409380b323b2087404a8032801f000c0178003116a0044002806700ca002c3a1872f00f61ecc003806b015e017c02986b30741001600180130742005c00a800100161d0c00c8f1d217e001403c80231d9e006c5688ae515460cfc03f800f160d0066000800b0742004403d8643000a006426a4015802e004c0018015003a027c17d80bc803b001c1d0800b0e8600149c3802300362b94551809906a201fc583827f01f6128200dcecf074201e400286a500350056009843500060054061809e802b001c00b801307420044001800b00f6005400280198032009200bc0130742000c093801d003e00040058743000e42fc0028079004600847678ad115ca2bdc19f85dd1f96011c0318847134a26bc4a78017001e2c1c8d686ab1bfa0d3c2fd81a1094e1bcc2a0400f8742001c7e58af70f4e) (q (ReplayFast.packedGroup 2 0xcfc3a180090742001c37085dd11220c9449b861d08a601ac03d805101621e9c464819909c225bc76d8f128013000c006800100160014037801100ce019403a80b3000e025472791d9172e250c5f7800900a223240e381990846049c0848eed014617843da82ab009d002627b807b00d600247db91b4801b) (ReplayFast.packedGroup 0 0x60044002806500ce0034000806f0016))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2284685 : (runProg 6 (evenMask 217) (s2284685,get4 s2284685 0) p2284685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z764 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h43 h51 h58 h59 h60 h61 h64 h90 h96 h107 h112 h119 h125 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2284685 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2757,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z811 1),Z3921,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1509 96),(R (R Z2140 u58 58) u170 170)⟩,⟨⟨(R u7 Z295 7),(R Z2907 u119 119),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z982,Z4002,Z982,Z982⟩,(R u1 Z1647 1),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z477,(R (R Z3263 u119 119) u125 125),Z477,Z477⟩,⟨(R u7 Z1124 7),Z4111,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1806,Z2422⟩,⟨⟨(R Z631 u69 69),Z3550,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1949 70),Z2623⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2781,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u26 Z856 26),Z3939,(R u26 Z856 26),(R u26 Z856 26)⟩,(R Z1555 u32 32),Z2165⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z2942 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1003,Z4023,Z1003,Z1003⟩,(R u65 Z1685 65),Z2330⟩,⟨⟨(R Z524 u107 107),Z3352,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R Z1184 u32 32),Z4139,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1836,Z2488⟩,⟨⟨(R u70 Z668 70),Z3644,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u26 Z1377 26),(R u71 Z1991 71),(R u60 Z2661 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2801,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z903,Z3961,Z903,Z903⟩,Z1575,(R u60 (R u43 Z2226 43) 60)⟩,⟨⟨(R u1 Z386 1),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1045,Z4043,Z1045,Z1045⟩,Z1721,Z2350⟩,⟨⟨Z560,Z3413,Z560,Z560⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4158,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,(R Z1875 u5 5),Z2537⟩,⟨⟨(R u7 Z703 7),Z3767,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1431,Z2034,Z2689⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2862,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z949,Z3979,Z949,Z949⟩,(R u96 Z1625 96),(R u60 Z2243 60)⟩,⟨⟨Z428,(R Z3208 u125 125),Z428,Z428⟩,⟨(R u6 Z1077 6),Z4079,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u43 Z1751 43),(R u43 Z2383 43)⟩,⟨⟨Z596,Z3475,Z596,Z596⟩,(R u26 Z1274 26),(R u6 Z1912 6),Z2574⟩,⟨⟨Z746,Z3898,Z746,Z746⟩,Z1468,(R u57 (R u43 Z2080 43) 57),(R (R Z2722 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2761,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z826 65),Z3925,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1517,Z2147⟩,⟨⟨(R u71 Z301 71),Z2911,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z987,Z4006,Z987,Z987⟩,(R u1 Z1655 1),Z2307⟩,⟨⟨(R u43 Z484 43),(R u96 Z3305 96),(R u43 Z484 43),(R u43 Z484 43)⟩,⟨(R u7 Z1130 7),Z4116,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1824 u164 164),(R (R Z2431 u107 107) u112 112)⟩,⟨⟨(R u6 Z641 6),Z3603,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1357,Z1958,Z2630⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2785,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z868,Z3943,Z868,Z868⟩,(R u96 Z1561 96),Z2169⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z2977 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1022,Z4027,Z1022,Z1022⟩,Z1696,Z2334⟩,⟨⟨Z528,Z3373,Z528,Z528⟩,⟨(R u96 Z1191 96),(R Z4143 u112 112),(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1842,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z676 70),Z3663,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u60 Z1385 60),(R u71 Z2002 71),(R u60 Z2665 60)⟩⟩,⟨⟨⟨Z141,Z2805,Z141,Z141⟩,⟨Z926,Z3965,Z926,Z926⟩,Z1586,(R u43 Z2230 43)⟩,⟨⟨(R u65 Z402 65),Z3196,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1054 u69 69),Z4063,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1727,Z2355⟩,⟨⟨Z566,Z3424,Z566,Z566⟩,⟨(R u57 Z1231 57),Z4164,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1883,Z2547⟩,⟨⟨(R u71 Z714 71),Z3816,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1450 u61 61) u157 157),Z2049,(R Z2697 u124 124)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z2881 u64 64) u184 184),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z954,Z3986,Z954,Z954⟩,(R u96 Z1629 96),(R (R (R Z2274 u107 107) u112 112) u124 124)⟩,⟨⟨(R u26 Z437 26),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u70 Z1093 70),(R Z4084 u51 51),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1775,(R u43 Z2387 43)⟩,⟨⟨Z607,Z3495,Z607,Z607⟩,(R u26 Z1283 26),(R u6 Z1920 6),Z2580⟩,⟨⟨(R Z764 u32 32),Z3903,(R Z764 u32 32),(R Z764 u32 32)⟩,(R Z1478 u125 125),(R u121 Z2098 121),Z2733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2766,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z834 65),Z3929,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1534,Z2156⟩,⟨⟨(R u71 Z309 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z993,Z4012,Z993,Z993⟩,(R Z1661 u161 161),Z2315⟩,⟨⟨(R u43 Z493 43),Z3319,(R u43 Z493 43),(R u43 Z493 43)⟩,⟨(R u71 Z1144 71),Z4121,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1828,Z2439⟩,⟨⟨(R u6 Z648 6),Z3611,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1368,(R u7 Z1968 7),(R Z2643 u119 119)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2790,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z884,Z3949,Z884,Z884⟩,(R u96 Z1565 96),(R (R (R u43 Z2191 43) u59 59) u171 171)⟩,⟨⟨(R u1 Z370 1),(R u121 Z3036 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1031,Z4033,Z1031,Z1031⟩,Z1704,Z2339⟩,⟨⟨(R Z550 u140 140),Z3380,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u96 Z1198 96),Z4148,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1849,(R u121 Z2519 121)⟩,⟨⟨Z686,Z3689,Z686,Z686⟩,(R u60 Z1395 60),Z2016,Z2674⟩⟩,⟨⟨⟨Z164,Z2814,Z164,Z164⟩,⟨Z933,Z3969,Z933,Z933⟩,(R u96 Z1617 96),(R u60 Z2235 60)⟩,⟨⟨(R u65 Z409 65),Z3200,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1060 6),(R Z4069 u112 112),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1736,Z2363⟩,⟨⟨Z574,Z3443,Z574,Z574⟩,(R u121 Z1255 121),Z1890,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z723 71),Z3823,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1455,(R Z2063 u112 112),Z2703⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2896,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z973 u148 148),Z3992,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u96 Z1634 96),Z2280⟩,⟨⟨Z451,Z3243,Z451,Z451⟩,⟨(R u70 Z1100 70),Z4089,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1796 u107 107),Z2392⟩,⟨⟨Z613,Z3505,Z613,Z613⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u6 Z1925 6),Z2584⟩,⟨⟨(R u96 Z777 96),Z3909,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u26 Z1486 26),(R Z2112 u107 107),(R (R Z2748 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2771,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,Z3935,Z845,Z845⟩,Z1549,Z2160⟩,⟨⟨(R u71 Z313 71),(R u121 Z2934 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z999,Z4017,Z999,Z999⟩,(R u65 Z1676 65),(R Z2326 u125 125)⟩,⟨⟨Z506,Z3325,Z506,Z506⟩,⟨(R Z1158 u119 119),(R Z4134 u51 51),(R Z1158 u119 119),(R Z1158 u119 119)⟩,Z1832,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R Z656 u142 142),Z3635,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1372,(R u7 Z1976 7),Z2647⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2794,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z897 u90 90),Z3955,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u96 Z1570 96),(R (R (R u43 Z2196 43) u59 59) u171 171)⟩,⟨⟨(R u1 Z379 1),Z3158,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1037,Z4039,Z1037,Z1037⟩,Z1715,Z2343⟩,⟨⟨Z556,Z3386,Z556,Z556⟩,⟨(R u96 Z1207 96),(R Z4153 u51 51),(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1860,(R u121 Z2528 121)⟩,⟨⟨(R u7 Z695 7),Z3743,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1418 96),Z2023,Z2680⟩⟩,⟨⟨⟨Z190,(R Z2829 u51 51),Z190,Z190⟩,⟨Z942,Z3975,Z942,Z942⟩,(R u96 Z1621 96),(R u60 Z2239 60)⟩,⟨⟨Z421,Z3204,Z421,Z421⟩,⟨(R u6 Z1071 6),Z4073,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1744,(R Z2377 u112 112)⟩,⟨⟨Z578,Z3470,Z578,Z578⟩,(R u121 Z1261 121),(R Z1901 u69 69),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z730 71),Z3866,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1460,(R u57 Z2072 57),Z2710⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2902,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z978,Z3998,Z978,Z978⟩,(R u96 Z1638 96),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R Z471 u90 90),(R (R Z3258 u119 119) u125 125),(R Z471 u90 90),(R Z471 u90 90)⟩,⟨Z1110,Z4106,Z1110,Z1110⟩,Z1800,Z2396⟩,⟨⟨Z622,Z3524,Z622,Z622⟩,Z1328,(R u70 Z1941 70),Z2590⟩,⟨⟨(R u1 Z798 1),Z3915,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,Z2126,Z2753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2758,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z814 u145 145),Z3922,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1510 96),(R (R Z2141 u58 58) u170 170)⟩,⟨⟨(R u7 Z296 7),(R Z2908 u119 119),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z983,(R Z4003 u51 51),Z983,Z983⟩,(R u1 Z1649 1),Z2303⟩,⟨⟨(R u43 Z478 43),Z3292,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u7 Z1126 7),Z4112,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1812,Z2424⟩,⟨⟨Z633,Z3598,Z633,Z633⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1950 70),Z2624⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2782,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z858,Z3940,Z858,Z858⟩,(R Z1557 u32 32),Z2166⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z2943 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1004,(R Z4024 u112 112),Z1004,Z1004⟩,Z1687,Z2331⟩,⟨⟨(R Z525 u107 107),Z3353,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R Z1187 u32 32),(R Z4140 u112 112),(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1837,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z670 70),Z3645,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u26 Z1378 26),(R u71 Z1993 71),(R u60 Z2662 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2802,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z921 u51 51),Z3962,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1576,(R u43 Z2227 43)⟩,⟨⟨(R Z391 u137 137),(R (R (R Z3183 u58 58) u61 61) u190 190),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1048,Z4044,Z1048,Z1048⟩,Z1722,Z2351⟩,⟨⟨Z562,Z3415,Z562,Z562⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4160,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,Z1879,Z2541⟩,⟨⟨(R u7 Z704 7),Z3769,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1434,Z2038,Z2692⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2865,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z950,Z3980,Z950,Z950⟩,(R u96 Z1626 96),Z2264⟩,⟨⟨(R u26 Z431 26),(R Z3209 u125 125),(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u70 Z1086 70),Z4081,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u43 Z1757 43),Z2384⟩,⟨⟨Z599,Z3488,Z599,Z599⟩,(R u26 Z1275 26),(R u6 Z1914 6),Z2577⟩,⟨⟨Z752,Z3900,Z752,Z752⟩,Z1471,(R u57 Z2081 57),(R (R Z2724 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2762,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z828 65),Z3926,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1522 96),Z2150⟩,⟨⟨(R u71 Z302 71),(R u57 Z2926 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z988,Z4007,Z988,Z988⟩,(R u1 Z1656 1),Z2309⟩,⟨⟨Z486,(R (R Z3311 u112 112) u124 124),Z486,Z486⟩,⟨(R Z1132 u151 151),(R Z4117 u51 51),(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R Z1825 u164 164),(R (R Z2433 u107 107) u112 112)⟩,⟨⟨(R u6 Z642 6),Z3606,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1359,(R u7 Z1962 7),Z2640⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2786,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z872,Z3944,Z872,Z872⟩,(R u96 Z1562 96),(R u43 Z2183 43)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z2978 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1025 u5 5),Z4028,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1698,Z2335⟩,⟨⟨Z529,Z3375,Z529,Z529⟩,⟨Z1193,(R Z4145 u112 112),Z1193,Z1193⟩,Z1846,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z677 70),Z3665,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u26 Z1389 26),(R Z2005 u119 119),Z2666⟩⟩,⟨⟨⟨Z161,Z2808,Z161,Z161⟩,⟨Z928,Z3966,Z928,Z928⟩,(R u96 Z1614 96),(R u60 (R u43 Z2231 43) 60)⟩,⟨⟨(R u65 Z403 65),Z3197,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1055 u69 69),Z4065,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1730,Z2360⟩,⟨⟨Z568,Z3425,Z568,Z568⟩,⟨(R u57 Z1232 57),Z4167,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1884,Z2548⟩,⟨⟨(R u71 Z717 71),Z3817,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1451 u61 61) u157 157),(R Z2059 u112 112),(R Z2698 u124 124)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z2883 u64 64) u184 184),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z957,Z3987,Z957,Z957⟩,(R u96 Z1631 96),Z2276⟩,⟨⟨(R u26 Z440 26),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u70 Z1095 70),Z4085,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1778,(R u43 Z2388 43)⟩,⟨⟨Z609,Z3498,Z609,Z609⟩,(R u26 Z1286 26),(R u6 Z1921 6),Z2581⟩,⟨⟨Z766,Z3904,Z766,Z766⟩,(R Z1479 u125 125),(R u121 Z2100 121),Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2767,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z835 65),Z3930,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1545,Z2157⟩,⟨⟨(R u71 Z310 71),(R u121 Z2930 121),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z995,Z4013,Z995,Z995⟩,(R u65 Z1670 65),Z2317⟩,⟨⟨Z495,Z3320,Z495,Z495⟩,⟨(R u71 Z1148 71),Z4122,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1829,Z2444⟩,⟨⟨(R u6 Z650 6),Z3613,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1369,(R u7 Z1971 7),Z2644⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2791,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z892 u90 90),Z3950,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u96 Z1566 96),(R (R (R u43 Z2193 43) u59 59) u171 171)⟩,⟨⟨(R u1 Z373 1),(R u121 Z3038 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1032,Z4034,Z1032,Z1032⟩,Z1705,Z2340⟩,⟨⟨(R Z551 u140 140),Z3382,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u96 Z1200 96),Z4149,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1850,(R u121 Z2522 121)⟩,⟨⟨(R u7 Z688 7),Z3690,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1406 96),Z2017,Z2676⟩⟩,⟨⟨⟨Z187,Z2815,Z187,Z187⟩,⟨Z935,Z3970,Z935,Z935⟩,(R u96 Z1618 96),Z2236⟩,⟨⟨(R u65 Z411 65),Z3201,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1063 6),Z4070,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1741,Z2365⟩,⟨⟨Z575,Z3445,Z575,Z575⟩,(R u121 Z1257 121),Z1892,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z726 71),Z3824,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1456,Z2064,Z2704⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2898,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z975 u148 148),Z3993,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u96 Z1635 96),Z2281⟩,⟨⟨Z454,Z3244,Z454,Z454⟩,⟨(R u70 Z1102 70),Z4102,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1797 u107 107),(R u43 Z2393 43)⟩,⟨⟨Z616,Z3517,Z616,Z616⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R u70 Z1935 70),Z2586⟩,⟨⟨(R Z787 u112 112),Z3910,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u26 Z1487 26),Z2117,(R (R Z2750 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2776,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z847 26),Z3936,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1550,Z2161⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z2936 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1000,Z4018,Z1000,Z1000⟩,(R u65 Z1679 65),(R Z2327 u125 125)⟩,⟨⟨Z512,Z3327,Z512,Z512⟩,⟨Z1163,Z4135,Z1163,Z1163⟩,Z1833,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u70 Z661 70),Z3639,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1373,(R u7 Z1977 7),(R u60 Z2658 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2796,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3956,Z898,Z898⟩,Z1571,Z2223⟩,⟨⟨(R u1 Z382 1),Z3178,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1039,(R Z4040 u112 112),Z1039,Z1039⟩,Z1716,Z2345⟩,⟨⟨Z557,Z3388,Z557,Z557⟩,⟨Z1212,(R Z4154 u51 51),Z1212,Z1212⟩,Z1866,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z697 7),Z3746,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1425 u90 90) u124 124),Z2025,Z2683⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2832 u51 51),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z945,Z3976,Z945,Z945⟩,(R u96 Z1622 96),(R u60 Z2240 60)⟩,⟨⟨(R u26 Z424 26),(R Z3205 u125 125),(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u6 Z1073 6),Z4075,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1745,(R Z2379 u112 112)⟩,⟨⟨Z579,Z3471,Z579,Z579⟩,(R Z1263 u90 90),(R Z1902 u69 69),Z2568⟩,⟨⟨(R u71 Z732 71),Z3868,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1462,(R u57 Z2074 57),Z2712⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2903,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z979,(R Z3999 u112 112),Z979,Z979⟩,(R u96 Z1639 96),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R Z472 u90 90),(R (R Z3259 u119 119) u125 125),(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R u7 Z1116 7),(R Z4107 u51 51),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1801,Z2398⟩,⟨⟨Z625,Z3545,Z625,Z625⟩,Z1334,(R u70 Z1944 70),Z2591⟩,⟨⟨(R u1 Z802 1),Z3916,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u26 Z1499 26),Z2130,Z2754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2759,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z821 65),(R Z3923 u112 112),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1511 96),(R (R Z2143 u58 58) u170 170)⟩,⟨⟨(R u7 Z297 7),(R Z2909 u119 119),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z984,(R Z4004 u51 51),Z984,Z984⟩,(R u1 Z1650 1),Z2304⟩,⟨⟨Z480,(R u96 Z3294 96),Z480,Z480⟩,⟨(R u7 Z1127 7),Z4114,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1820 u164 164),(R (R Z2429 u107 107) u112 112)⟩,⟨⟨(R u6 Z635 6),Z3601,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1951 70),Z2628⟩⟩,⟨⟨⟨Z35,Z2783,Z35,Z35⟩,⟨(R u26 Z860 26),Z3941,(R u26 Z860 26),(R u26 Z860 26)⟩,(R Z1558 u32 32),Z2167⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z2944 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1013,Z4025,Z1013,Z1013⟩,Z1693,Z2332⟩,⟨⟨(R Z526 u107 107),Z3355,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R Z1189 u32 32),(R (R Z4141 u51 51) u112 112),(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1839,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z673 70),Z3651,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u60 (R u26 Z1379 26) 60),(R u71 Z1997 71),Z2663⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2803,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z924 u51 51),(R Z3963 u112 112),(R Z924 u51 51),(R Z924 u51 51)⟩,Z1578,(R u43 Z2228 43)⟩,⟨⟨(R u65 Z396 65),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1051 u69 69),Z4046,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1724,Z2353⟩,⟨⟨Z563,Z3417,Z563,Z563⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4161,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,Z1880,Z2542⟩,⟨⟨(R u7 Z706 7),Z3773,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1439,Z2040,(R Z2694 u124 124)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2869,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z951,Z3981,Z951,Z951⟩,(R u96 Z1627 96),(R (R (R Z2270 u107 107) u112 112) u124 124)⟩,⟨⟨(R u26 Z433 26),Z3211,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u70 Z1089 70),(R Z4082 u112 112),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1769 u51 51),Z2385⟩,⟨⟨(R Z601 u5 5),Z3489,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1277 26),(R u6 Z1915 6),Z2578⟩,⟨⟨(R Z760 u32 32),Z3901,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1476 u125 125),(R u57 Z2083 57),(R (R Z2725 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2764,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),(R Z3927 u51 51),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1523 96),Z2154⟩,⟨⟨(R u71 Z303 71),(R u57 Z2927 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z990,Z4008,Z990,Z990⟩,(R u1 Z1658 1),Z2311⟩,⟨⟨(R u43 Z487 43),Z3317,(R u43 Z487 43),(R u43 Z487 43)⟩,⟨(R u71 Z1139 71),Z4118,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1826,Z2436⟩,⟨⟨(R u6 Z644 6),Z3608,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1365,(R u7 Z1965 7),(R Z2641 u119 119)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2787,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z875,Z3945,Z875,Z875⟩,(R u96 Z1563 96),(R u43 Z2185 43)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z2980 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1027 u5 5),Z4030,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1699,Z2336⟩,⟨⟨Z532,Z3376,Z532,Z532⟩,⟨(R u96 Z1194 96),(R Z4146 u112 112),(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1847,(R Z2511 u51 51)⟩,⟨⟨(R u70 Z679 70),Z3668,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u60 (R u26 Z1390 26) 60),Z2011,(R u60 Z2667 60)⟩⟩,⟨⟨⟨Z162,Z2809,Z162,Z162⟩,⟨Z929,(R Z3967 u51 51),Z929,Z929⟩,(R u96 Z1615 96),(R u60 (R u43 Z2233 43) 60)⟩,⟨⟨(R u65 Z405 65),Z3198,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1056 u69 69),Z4066,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1731,Z2361⟩,⟨⟨Z569,Z3427,Z569,Z569⟩,(R u57 Z1234 57),Z1886,Z2551⟩,⟨⟨(R u71 Z720 71),Z3818,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1453 u61 61) u157 157),(R Z2061 u112 112),(R Z2699 u124 124)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z2884 u64 64) u184 184),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z963,Z3988,Z963,Z963⟩,(R u96 Z1632 96),Z2277⟩,⟨⟨Z443,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z443,Z443⟩,⟨(R u70 Z1097 70),Z4086,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,(R u43 Z2389 43)⟩,⟨⟨Z610,Z3500,Z610,Z610⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u6 Z1923 6),Z2582⟩,⟨⟨(R u96 Z768 96),Z3905,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1480 u125 125),(R u121 Z2107 121),Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2768,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z837 65),Z3931,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1546,Z2158⟩,⟨⟨(R u71 Z311 71),(R u121 Z2932 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z996,Z4014,Z996,Z996⟩,(R u65 Z1673 65),(R Z2323 u125 125)⟩,⟨⟨Z501,Z3321,Z501,Z501⟩,⟨(R u71 Z1150 71),(R Z4132 u112 112),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1830,Z2450⟩,⟨⟨(R u6 Z651 6),Z3632,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1370,(R u7 Z1973 7),(R Z2645 u119 119)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2792,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z895 u90 90),Z3951,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u96 Z1567 96),(R (R (R u43 Z2194 43) u59 59) u171 171)⟩,⟨⟨(R u1 Z376 1),(R u121 Z3040 121),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1034,Z4036,Z1034,Z1034⟩,Z1707,Z2341⟩,⟨⟨(R Z552 u140 140),Z3384,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1202,Z4151,Z1202,Z1202⟩,Z1851,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z691 7),Z3696,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1407 96),Z2019,Z2677⟩⟩,⟨⟨⟨Z188,Z2820,Z188,Z188⟩,⟨Z937,Z3971,Z937,Z937⟩,(R u96 Z1619 96),(R u60 Z2237 60)⟩,⟨⟨(R u65 Z412 65),Z3202,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1067 6),(R Z4071 u51 51),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1742,Z2372⟩,⟨⟨Z576,Z3446,Z576,Z576⟩,(R u121 Z1258 121),Z1895,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z727 71),Z3825,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1457,(R u57 (R u43 Z2067 43) 57),Z2706⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2899,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z976 u148 148),Z3994,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u96 Z1636 96),Z2283⟩,⟨⟨Z460,Z3247,Z460,Z460⟩,⟨(R u70 Z1103 70),Z4104,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1798 u107 107),(R u43 Z2394 43)⟩,⟨⟨Z618,Z3519,Z618,Z618⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u70 Z1938 70),Z2588⟩,⟨⟨Z792,Z3911,Z792,Z792⟩,(R u26 Z1488 26),Z2122,(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2777,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z849,Z3937,Z849,Z849⟩,Z1552,Z2163⟩,⟨⟨Z315,(R u121 Z2937 121),Z315,Z315⟩,⟨Z1001,Z4020,Z1001,Z1001⟩,(R u65 Z1681 65),(R Z2328 u125 125)⟩,⟨⟨Z521,Z3328,Z521,Z521⟩,⟨Z1170,Z4136,Z1170,Z1170⟩,Z1834,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u70 Z664 70),Z3641,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1374,(R u7 Z1978 7),Z2659⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2797,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z899,Z3957,Z899,Z899⟩,Z1572,(R u43 Z2224 43)⟩,⟨⟨(R u1 Z383 1),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1041,Z4041,Z1041,Z1041⟩,Z1718,Z2346⟩,⟨⟨Z558,Z3390,Z558,Z558⟩,⟨Z1216,(R Z4156 u51 51),Z1216,Z1216⟩,Z1869,(R u121 Z2531 121)⟩,⟨⟨(R u7 Z700 7),Z3749,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1428,Z2028,Z2685⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2859,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z947,Z3977,Z947,Z947⟩,(R u96 Z1623 96),Z2241⟩,⟨⟨Z425,(R Z3206 u125 125),Z425,Z425⟩,⟨(R u6 Z1074 6),Z4076,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1746,(R Z2381 u112 112)⟩,⟨⟨Z580,Z3472,Z580,Z580⟩,(R u26 Z1271 26),Z1905,Z2570⟩,⟨⟨Z735,Z3896,Z735,Z735⟩,Z1465,(R u57 (R u43 Z2076 43) 57),Z2719⟩⟩,⟨⟨⟨(R u7 Z293 7),Z2904,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z980,(R Z4000 u112 112),Z980,Z980⟩,Z1640,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R Z473 u90 90),(R Z3260 u125 125),(R Z473 u90 90),(R Z473 u90 90)⟩,⟨(R u7 Z1118 7),Z4108,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1803,(R u43 Z2399 43)⟩,⟨⟨(R Z627 u69 69),Z3546,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1946 70),Z2592⟩,⟨⟨(R u1 Z804 1),Z3917,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u26 Z1500 26),Z2135,Z2755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2760,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z824 65),(R Z3924 u112 112),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1516,Z2144⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z2910 u119 119),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z986,Z4005,Z986,Z986⟩,(R u1 Z1653 1),Z2306⟩,⟨⟨(R u43 Z481 43),(R u96 Z3299 96),(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u7 Z1129 7),(R Z4115 u112 112),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1823 u164 164),(R (R Z2430 u107 107) u112 112)⟩,⟨⟨(R u6 Z638 6),Z3602,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1354,Z1952,Z2629⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2784,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u26 Z863 26),Z3942,(R u26 Z863 26),(R u26 Z863 26)⟩,(R Z1559 u32 32),Z2168⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R u121 Z2945 121) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1019,(R Z4026 u51 51),Z1019,Z1019⟩,Z1695,Z2333⟩,⟨⟨Z527,Z3372,Z527,Z527⟩,⟨Z1190,(R Z4142 u112 112),Z1190,Z1190⟩,Z1841,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z674 70),Z3661,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u60 Z1384 60),(R u71 Z1999 71),(R u60 Z2664 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2804,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,(R Z3964 u112 112),Z925,Z925⟩,Z1579,(R u60 (R u43 Z2229 43) 60)⟩,⟨⟨(R u65 Z399 65),Z3195,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1053 u69 69),Z4047,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1725,Z2354⟩,⟨⟨Z565,Z3422,Z565,Z565⟩,⟨(R u57 Z1229 57),Z4163,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1881,Z2545⟩,⟨⟨(R Z709 u143 143),Z3793,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1442,Z2043,(R Z2695 u124 124)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z2880 u64 64) u184 184),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z952,Z3982,Z952,Z952⟩,(R u96 Z1628 96),(R (R (R Z2272 u107 107) u112 112) u124 124)⟩,⟨⟨Z434,Z3231,Z434,Z434⟩,⟨(R u70 Z1091 70),Z4083,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1773,Z2386⟩,⟨⟨(R Z602 u5 5),Z3491,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u26 Z1280 26),(R u6 Z1918 6),Z2579⟩,⟨⟨(R Z763 u32 32),Z3902,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1477 u125 125),(R u121 Z2096 121),(R (R Z2726 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2765,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z832 65),(R Z3928 u51 51),(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1532 u90 90),Z2155⟩,⟨⟨(R u71 Z308 71),(R u57 Z2928 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z992,Z4011,Z992,Z992⟩,(R u1 Z1659 1),Z2313⟩,⟨⟨(R u43 Z490 43),Z3318,(R u43 Z490 43),(R u43 Z490 43)⟩,⟨(R u71 Z1142 71),Z4119,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1827,Z2437⟩,⟨⟨(R u6 Z647 6),Z3610,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1366,(R u7 Z1967 7),(R Z2642 u119 119)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2788,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z3946,Z878,Z878⟩,(R u96 Z1564 96),(R u43 Z2188 43)⟩,⟨⟨Z368,(R (R Z2998 u90 90) u124 124),Z368,Z368⟩,⟨(R Z1028 u5 5),Z4031,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1701,Z2337⟩,⟨⟨Z538,Z3378,Z538,Z538⟩,⟨Z1196,(R Z4147 u51 51),Z1196,Z1196⟩,Z1848,(R u121 Z2516 121)⟩,⟨⟨Z682,Z3670,Z682,Z682⟩,(R u60 (R u26 Z1391 26) 60),Z2013,(R Z2670 u51 51)⟩⟩,⟨⟨⟨Z163,Z2810,Z163,Z163⟩,⟨Z931,(R Z3968 u51 51),Z931,Z931⟩,(R u96 Z1616 96),Z2234⟩,⟨⟨(R u65 Z408 65),Z3199,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1057,Z4068,Z1057,Z1057⟩,Z1733,Z2362⟩,⟨⟨Z572,Z3441,Z572,Z572⟩,(R u57 Z1235 57),Z1889,Z2560⟩,⟨⟨(R u71 Z721 71),Z3820,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1454 u61 61) u157 157),(R Z2062 u112 112),Z2700⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z2885 u64 64) u184 184),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z972 u148 148),Z3991,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u96 Z1633 96),Z2278⟩,⟨⟨Z448,(R (R (R Z3236 u59 59) u64 64) u191 191),Z448,Z448⟩,⟨(R u70 Z1099 70),Z4088,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1794 u107 107),Z2390⟩,⟨⟨Z612,Z3501,Z612,Z612⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u6 Z1924 6),Z2583⟩,⟨⟨(R u96 Z771 96),Z3906,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1481,(R u121 Z2109 121),(R (R Z2747 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2770,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z840,Z3932,Z840,Z840⟩,Z1547,Z2159⟩,⟨⟨(R u71 Z312 71),(R u121 Z2933 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z998,Z4015,Z998,Z998⟩,(R u65 Z1675 65),(R Z2325 u125 125)⟩,⟨⟨Z503,Z3323,Z503,Z503⟩,⟨(R u71 Z1153 71),Z4133,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1831,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u6 Z653 6),Z3633,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1371,(R u7 Z1974 7),(R Z2646 u119 119)⟩⟩,⟨⟨⟨Z88,Z2793,Z88,Z88⟩,⟨(R Z896 u90 90),Z3952,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u96 Z1569 96),(R (R (R u43 Z2195 43) u59 59) u171 171)⟩,⟨⟨(R u1 Z377 1),(R (R Z3050 u107 107) u124 124),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1035,Z4037,Z1035,Z1035⟩,Z1710,Z2342⟩,⟨⟨(R Z553 u140 140),Z3385,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u96 Z1204 96),Z4152,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1852,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z694 7),Z3742,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1409,Z2022,Z2679⟩⟩,⟨⟨⟨Z189,Z2821,Z189,Z189⟩,⟨Z939,Z3972,Z939,Z939⟩,(R u96 Z1620 96),Z2238⟩,⟨⟨Z417,Z3203,Z417,Z417⟩,⟨(R u6 Z1069 6),Z4072,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1743,Z2374⟩,⟨⟨Z577,Z3469,Z577,Z577⟩,(R u121 Z1260 121),(R Z1900 u69 69),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u71 Z729 71),Z3854,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1459,(R u57 Z2070 57),Z2707⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2900,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z977 u148 148),Z3997,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u96 Z1637 96),Z2287⟩,⟨⟨(R Z468 u90 90),Z3256,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨Z1105,(R Z4105 u112 112),Z1105,Z1105⟩,Z1799,(R u43 Z2395 43)⟩,⟨⟨Z619,Z3521,Z619,Z619⟩,Z1322,(R u70 Z1940 70),Z2589⟩,⟨⟨(R u1 Z795 1),Z3912,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,Z2124,(R (R Z2752 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2780,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z854 26),Z3938,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1553,Z2164⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z2938 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1002,Z4021,Z1002,Z1002⟩,(R u65 Z1682 65),Z2329⟩,⟨⟨(R Z522 u107 107),Z3351,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1176,Z4138,Z1176,Z1176⟩,Z1835,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u70 Z667 70),Z3642,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1375,(R u71 Z1988 71),Z2660⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2800,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z900,Z3958,Z900,Z900⟩,Z1573,(R u43 Z2225 43)⟩,⟨⟨(R u1 Z385 1),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1043,(R Z4042 u51 51),Z1043,Z1043⟩,Z1720,Z2348⟩,⟨⟨Z559,Z3412,Z559,Z559⟩,⟨(R u57 (R u26 Z1220 26) 57),(R Z4157 u51 51),(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,(R Z1874 u5 5),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z701 7),Z3756,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1430,Z2033,Z2686⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2860,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z948,Z3978,Z948,Z948⟩,(R u96 Z1624 96),(R u60 Z2242 60)⟩,⟨⟨(R u26 Z427 26),(R Z3207 u125 125),(R u26 Z427 26),(R u26 Z427 26)⟩,⟨(R u6 Z1076 6),Z4078,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u43 Z1748 43),Z2382⟩,⟨⟨Z590,Z3473,Z590,Z590⟩,(R u26 Z1272 26),(R u6 Z1909 6),Z2573⟩,⟨⟨Z739,Z3897,Z739,Z739⟩,Z1466,(R u57 (R u43 Z2078 43) 57),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z2906 u119 119),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z981,Z4001,Z981,Z981⟩,(R u1 Z1644 1),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z474,(R (R Z3261 u119 119) u125 125),Z474,Z474⟩,⟨(R u7 Z1120 7),Z4109,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1805,(R u43 Z2401 43)⟩,⟨⟨(R Z628 u69 69),Z3548,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1947 70),Z2593⟩,⟨⟨(R u1 Z808 1),Z3918,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1505 u32 32),(R (R Z2138 u58 58) u170 170),Z2756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2284685 ok2284685)
