import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8892402629997261095088) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 16107044881) (lf 55528894341157) (lf 55528894341157)) (lf 1153025970829459616) (lf 414381199000682522)) (node (node (lf 385055) (lf 3178761) (lf 385055) (lf 385055)) (node (lf 3020251173) (lf 136352864600136) (lf 3020251173) (lf 3020251173)) (lf 127008023044291) (lf 123710025195679)) (node (node (lf 30238650343447) (lf 3342661) (lf 30238650343447) (lf 30238650343447)) (lf 33538661834773) (lf 14832738501) (lf 495453140528414758)) (node (node (lf 6241394717) (lf 16107044869) (lf 6241394717) (lf 6241394717)) (lf 34638710399003) (lf 50583239802948) (lf 132507057873069))) (node (node (node (lf 1597603) (lf 1153058409375531192) (lf 1597603) (lf 1597603)) (node (lf 56628540137507) (lf 15704719384) (lf 56628540137507) (lf 56628540137507)) (lf 111063963566275) (lf 68725987057749)) (node (node (lf 270353) (lf 3178773) (lf 270353) (lf 270353)) (node (lf 15906349229) (lf 131955757547606) (lf 15906349229) (lf 15906349229)) (lf 128106595147973) (lf 53332488618016)) (node (node (lf 118209782145171) (lf 3277149) (lf 118209782145171) (lf 118209782145171)) (lf 101167217803412) (lf 13893198023) (lf 57731273498697)) (node (node (lf 4228128799) (lf 12482723847) (lf 4228128799) (lf 4228128799)) (lf 11658900734477227884572) (lf 47834326425623) (lf 9298240007368015970476))) (node (node (node (lf 1122439) (lf 17249050861) (lf 1122439) (lf 1122439)) (node (lf 12416508069) (lf 138550545711156) (lf 12416508069) (lf 12416508069)) (lf 125907571876035) (lf 139103053766813)) (node (node (lf 3025491222364862709779) (lf 3293473) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 11745452199) (lf 126459138850916) (lf 11745452199) (lf 11745452199)) (lf 8560262142083443753096) (lf 9445746396616225063072)) (node (node (lf 84122774184073) (lf 57349) (lf 84122774184073) (lf 84122774184073)) (lf 104465954168982) (lf 101553901283135817486237712) (lf 16712016103)) (node (node (lf 14966579351) (lf 1916935) (lf 14966579351) (lf 14966579351)) (lf 4228341807) (lf 119311441764553) (lf 132507192058031))) (node (node (node (lf 630829) (lf 17249050849) (lf 630829) (lf 630829)) (node (lf 1044936280432230536) (lf 119859250413626) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 47834058006599) (lf 6510338139)) (node (node (lf 86321931657363) (lf 3178809) (lf 86321931657363) (lf 86321931657363)) (lf 16174686381) (lf 5167996997) (lf 486445941139456036)) (node (node (lf 10404224882845128286226) (lf 13422362629) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416639129) (lf 8855446076609772716176) (lf 131407411765419)) (node (node (lf 1335331) (lf 13422362641) (lf 1335331) (lf 1335331)) (lf 17248542909) (lf 123709622395033) (lf 141303419363565)))) (node (node (node (node (lf 286739) (lf 811091) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 16912449553) (lf 12148056227) (lf 12148056227)) (lf 1597507) (lf 999920078253801626)) (node (node (lf 1302673) (lf 3178765) (lf 1302673) (lf 1302673)) (node (lf 4094042157) (lf 123159530176596) (lf 4094042157) (lf 4094042157)) (lf 8486466157489704943750) (lf 122610245099679)) (node (node (lf 47832447049751) (lf 3260743) (lf 47832447049751) (lf 47832447049751)) (lf 31339638464533) (lf 1695823) (lf 131407277777095)) (node (node (lf 10805813403) (lf 16912449541) (lf 10805813403) (lf 10805813403)) (lf 279255615845777434) (lf 50583239688212) (lf 139104127639757))) (node (node (node (lf 172037) (lf 2072763) (lf 172037) (lf 172037)) (node (lf 11745419427) (lf 100067638165556) (lf 11745419427) (lf 11745419427)) (lf 46734412128323) (lf 68725718556749)) (node (node (lf 1319057) (lf 3162391) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 125358956118106) (lf 4228259887) (lf 4228259887)) (lf 128107668906183) (lf 123710025179297)) (node (node (lf 7896026205551422750854) (lf 3342687) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638441930775) (lf 16040714439) (lf 66528037642341)) (node (node (lf 6375596059) (lf 14227767303) (lf 6375596059) (lf 6375596059)) (lf 16980091067) (lf 47834259308566) (lf 7584211047))) (node (node (node (lf 1122313) (lf 1153060608667254972) (lf 1122313) (lf 1122313)) (node (lf 15637880999) (lf 117659958689846) (lf 15637880999) (lf 15637880999)) (lf 117111747322053) (lf 139103322218701)) (node (node (lf 84672462880915) (lf 3309861) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040452263) (lf 138553766936676) (lf 16040452263) (lf 16040452263)) (lf 120410416455883) (lf 6913024067)) (node (node (lf 119307280507017) (lf 139269) (lf 119307280507017) (lf 119307280507017)) (lf 1515577) (lf 132505178595533) (lf 16175145189)) (node (node (lf 53328528793625) (lf 16643981319) (lf 53328528793625) (lf 53328528793625)) (lf 11732412989545260630046) (lf 136904298930391) (lf 1080995317913796782))) (node (node (node (lf 1679505) (lf 17248952545) (lf 1679505) (lf 1679505)) (node (lf 102816082665643) (lf 15704997946) (lf 102816082665643) (lf 102816082665643)) (lf 56630687948871) (lf 6510338127)) (node (node (lf 117108525670547) (lf 3309881) (lf 117108525670547) (lf 117108525670547)) (lf 3959857203) (lf 6241787981) (lf 130307766132933)) (node (node (lf 102814874558611) (lf 14362001413) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297241) (lf 5704933395) (lf 62129722662989)) (node (node (lf 6644080675) (lf 14362001425) (lf 6644080675) (lf 6644080675)) (lf 12819243169) (lf 8265118743802991411352) (lf 141303419363537)))) (node (node (node (node (lf 1204357) (lf 2039929) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 102264782405656) (lf 125906229436579) (lf 125906229436579)) (lf 6644342851) (lf 68725987057755)) (node (node (lf 1433735) (lf 3293453) (lf 1433735) (lf 1433735)) (node (lf 7315365933) (lf 131955623329876) (lf 7315365933) (lf 7315365933)) (lf 44535120437257) (lf 1843297)) (node (node (lf 87421443301523) (lf 3342667) (lf 87421443301523) (lf 87421443301523)) (lf 252230719546621972) (lf 7449731147) (lf 130857454854310)) (node (node (lf 12684894365) (lf 1105937) (lf 12684894365) (lf 12684894365)) (lf 33539064504365) (lf 120960776315076) (lf 132507057823917))) (node (node (node (lf 1220741) (lf 138554170359994) (lf 1220741) (lf 1220741)) (node (lf 15503581351) (lf 117659824472116) (lf 15503581351) (lf 15503581351)) (lf 55530505183301) (lf 105181121531399715324264476)) (node (node (lf 1543675923) (lf 3162395) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 136354072559706) (lf 7449468971) (lf 7449468971)) (lf 128107668906181) (lf 123709890961569)) (node (node (lf 18143619768329) (lf 3162479) (lf 18143619768329) (lf 18143619768329)) (lf 34638307581975) (lf 53331750412361) (lf 132506789404901)) (node (node (lf 10805829787) (lf 14630469639) (lf 10805829787) (lf 10805829787)) (lf 12685058205) (lf 119311441649815) (lf 7584210991))) (node (node (node (lf 7379382255801213173892) (lf 770110) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637880997) (lf 126456051843126) (lf 15637880997) (lf 15637880997)) (lf 7822338331541218279556) (lf 9298167940976811344076)) (node (node (lf 46732801122323) (lf 3309863) (lf 46732801122323) (lf 46732801122323)) (node (lf 1369121227842879504) (lf 138553901154406) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 120410416439491) (lf 59930162520133)) (node (node (lf 7969822190145161576596) (lf 10200743941) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279119897) (lf 123709085556937) (lf 136905372803273)) (node (node (lf 10805829789) (lf 10200743953) (lf 10805829789) (lf 10805829789)) (lf 12819292335) (lf 136903762043033) (lf 1974385))) (node (node (node (lf 1679517) (lf 3195139) (lf 1679517) (lf 1679517)) (node (lf 129205167055019) (lf 116561655005256) (lf 129205167055019) (lf 129205167055019)) (lf 113812943986883) (lf 52232909938719)) (node (node (lf 117110136316053) (lf 3162431) (lf 117110136316053) (lf 117110136316053)) (lf 3691405347) (lf 7315628109) (lf 129757943210148)) (node (node (lf 981871590655615122) (lf 15033171973) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416622745) (lf 6107586627) (lf 68726792429645)) (node (node (lf 6644129827) (lf 15033171985) (lf 6644129827) (lf 6644129827)) (lf 12685025441) (lf 9150593986187708924056) (lf 132507057856689)))) (node (node (node (node (lf 1335431) (lf 140754200363224) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 119856968712216) (lf 125906229502117) (lf 125906229502117)) (lf 3615931174303144902723) (lf 51133398294557)) (node (node (lf 1695919) (lf 3244303) (lf 1695919) (lf 1695919)) (node (lf 12685025453) (lf 123159664394326) (lf 12685025453) (lf 12685025453)) (lf 468418346611163144) (lf 53332622934096)) (node (node (lf 118208171548823) (lf 3342673) (lf 118208171548823) (lf 118208171548823)) (lf 103915996881045) (lf 14027448523) (lf 130857387475110)) (node (node (lf 14832607389) (lf 12080021511) (lf 14832607389) (lf 14832607389)) (lf 68723570860061) (lf 990910679573102740) (lf 139104127590573))) (node (node (node (lf 73735) (lf 8389492796) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 126455917625396) (lf 127005875298467) (lf 127005875298467)) (lf 97926681079912863791333380) (lf 123709890977949)) (node (node (lf 1812127763) (lf 3178785) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 15705309280) (lf 11879702699) (lf 11879702699)) (lf 7969930299079227113608) (lf 8302034753247350751392)) (node (node (lf 252215324504653832) (lf 3342703) (lf 252215324504653832) (lf 252215324504653832)) (lf 279253966913847318) (lf 62127843418185) (lf 136905372803303)) (node (node (lf 10671579287) (lf 15301640199) (lf 10671579287) (lf 10671579287)) (lf 139100905971885) (lf 118761685827734) (lf 132507192090855))) (node (node (node (lf 237573) (lf 141304224751841) (lf 237573) (lf 237573)) (node (lf 828759099600830600) (lf 138550679928886) (lf 828759099600830600) (lf 828759099600830600)) (lf 8412670172896167501956) (lf 9298154428528259072156)) (node (node (lf 46732801187861) (lf 3309867) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450159) (lf 136355548954736) (lf 1450159) (lf 1450159)) (lf 981897982156300482) (lf 59930430971941)) (node (node (lf 1269787) (lf 12214255621) (lf 1269787) (lf 1269787)) (lf 12416639157) (lf 8265082710607389065360) (lf 9150666052579048063176)) (node (node (lf 123705863938201) (lf 12214255633) (lf 123705863938201) (lf 123705863938201)) (lf 860289795624386718) (lf 136903762026697) (lf 508967238281003056))) (node (node (node (lf 385041) (lf 3260675) (lf 385041) (lf 385041)) (node (lf 1053944579064430763) (lf 125357748158536) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127007486189767) (lf 6376054815)) (node (node (lf 7822230220957683957892) (lf 3350935) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1482805) (lf 15906480331) (lf 1892455)) (node (node (lf 4093878299) (lf 15435874309) (lf 4093878299) (lf 4093878299)) (lf 2039993) (lf 51132995625029) (lf 13429788191944442740780)) (node (node (lf 11476983971) (lf 15435874321) (lf 11476983971) (lf 11476983971)) (lf 17248493729) (lf 52232909905947) (lf 141303419314353))))) (node (node (node (node (node (lf 286725) (lf 9445818464107209818288) (lf 286725) (lf 286725)) (node (lf 10773132750418740527108) (lf 16107315312) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1153025970829394080) (lf 423388398255423514)) (node (node (lf 647199) (lf 3211529) (lf 647199) (lf 647199)) (node (lf 4094009387) (lf 138551887888456) (lf 4094009387) (lf 4094009387)) (lf 127008023109831) (lf 123710025162959)) (node (node (lf 47830836387863) (lf 3162439) (lf 47830836387863) (lf 47830836387863)) (lf 29140480991253) (lf 15906480325) (lf 468430992672604198)) (node (node (lf 4093878293) (lf 16107217008) (lf 4093878293) (lf 4093878293)) (lf 279256166205636650) (lf 50583239802900) (lf 139104127639781))) (node (node (node (lf 873787397950718084) (lf 1153058409375531192) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540203047) (lf 131951596797976) (lf 56628540203047) (lf 56628540203047)) (lf 1613893) (lf 53332555767837)) (node (node (lf 401425) (lf 3195157) (lf 401425) (lf 401425)) (node (lf 8707709976289488486564) (lf 136353804124246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311039013063) (lf 123710025212113)) (node (node (lf 118209782210711) (lf 3162463) (lf 118209782210711) (lf 118209782210711)) (lf 103366241058964) (lf 14966972619) (lf 66528037642343)) (node (node (lf 6375612447) (lf 12483354682) (lf 6375612447) (lf 6375612447)) (lf 12685107381) (lf 52232641372183) (lf 9298226494919463764140))) (node (node (node (lf 1237127) (lf 17249050845) (lf 1237127) (lf 1237127)) (node (lf 11208532105) (lf 102266795671606) (lf 11208532105) (lf 11208532105)) (lf 117111747289283) (lf 123709890928845)) (node (node (lf 10134659219) (lf 3178789) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 15705342052) (lf 12819226795) (lf 12819226795)) (lf 1486230763086635074) (lf 6913040483)) (node (node (lf 101715094462613) (lf 1105925) (lf 101715094462613) (lf 101715094462613)) (lf 101167352037526) (lf 101553901350691461298487312) (lf 15638257865)) (node (node (lf 14966841503) (lf 1917063) (lf 14966841503) (lf 14966841503)) (lf 4228341791) (lf 136903762043093) (lf 131407411994831))) (node (node (node (lf 9887797121271134814212) (lf 141303956250849) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1044936280432214152) (lf 123157785346106) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 56630151028807) (lf 53332690001999)) (node (node (lf 99516071190675) (lf 3211577) (lf 99516071190675) (lf 99516071190675)) (lf 16174686381) (lf 6241755211) (lf 468429893160960036)) (node (node (lf 10404368998033204142098) (lf 13422862408) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711622839) (lf 5839167571) (lf 1071986469458493610)) (node (node (lf 2617548835) (lf 13422960712) (lf 2617548835) (lf 2617548835)) (lf 12819308721) (lf 136904298930329) (lf 132507192107217)))) (node (node (node (node (lf 548883) (lf 811059) (lf 548883) (lf 548883)) (node (lf 15369281699) (lf 16912621692) (lf 15369281699) (lf 15369281699)) (lf 4765294659) (lf 1810525)) (node (node (lf 1433745) (lf 3195149) (lf 1433745) (lf 1433745)) (node (lf 7315267629) (lf 125358553464916) (lf 7315267629) (lf 7315267629)) (lf 1646665) (lf 1008928926708908190)) (node (node (lf 84022336846697872777953286) (lf 3342663) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 33538661720085) (lf 5436465223) (lf 128108608413863)) (node (node (lf 10537361557) (lf 16912523388) (lf 10537361557) (lf 10537361557)) (lf 12819341499) (lf 121510599237829) (lf 139104127639725))) (node (node (node (lf 303109) (lf 1925339) (lf 303109) (lf 303109)) (node (lf 12282290339) (lf 102266661453876) (lf 12282290339) (lf 12282290339)) (lf 55530505150531) (lf 68725718556701)) (node (node (lf 1450129) (lf 3211543) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 126458467762266) (lf 7449485359) (lf 7449485359)) (lf 119310502125705) (lf 123710025113761)) (node (node (lf 1253401) (lf 3178861) (lf 1253401) (lf 1253401)) (lf 34638307680295) (lf 16040845519) (lf 62129454227529)) (node (node (lf 4228112407) (lf 14228185172) (lf 4228112407) (lf 4228112407)) (lf 103916399665325) (lf 51682885550102) (lf 62129856897103))) (node (node (node (lf 9739988966106397196292) (lf 7449862207) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637733513) (lf 119858981978166) (lf 15637733513) (lf 15637733513)) (lf 125907840344261) (lf 139103322218653)) (node (node (lf 1220629) (lf 3162407) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 15705358438) (lf 16040583343) (lf 16040583343)) (lf 129206509478091) (lf 6913024035)) (node (node (lf 119307817394325) (lf 1187845) (lf 119307817394325) (lf 119307817394325)) (lf 31339772813337) (lf 123709085573321) (lf 136904835899593)) (node (node (lf 53328528777241) (lf 16644104312) (lf 53328528777241) (lf 53328528777241)) (lf 12819325111) (lf 123709622509721) (lf 1080995317913600174))) (node (node (node (lf 1286277) (lf 1157563659344281824) (lf 1286277) (lf 1286277)) (node (lf 129204227498147) (lf 131953878499386) (lf 129204227498147) (lf 129204227498147)) (lf 98530627489893313900199942) (lf 6510338079)) (node (node (lf 117110136283283) (lf 3178813) (lf 117110136283283) (lf 117110136283283)) (lf 3557187619) (lf 7315529805) (lf 128108474179749)) (node (node (lf 120407060603027) (lf 14362386518) (lf 120407060603027) (lf 120407060603027)) (lf 1515701) (lf 6107619411) (lf 62129722662957)) (node (node (lf 2886000675) (lf 14362484822) (lf 2886000675) (lf 2886000675)) (lf 17248542897) (lf 9150593986187843240088) (lf 132507191877809)))) (node (node (node (node (lf 1335429) (lf 141303956185305) (lf 1335429) (lf 1335429)) (node (lf 12148121765) (lf 109961363914776) (lf 12148121765) (lf 12148121765)) (lf 5033746499) (lf 53332555816989)) (node (node (lf 1695879) (lf 3326221) (lf 1695879) (lf 1695879)) (node (lf 11611234469) (lf 136353669906516) (lf 11611234469) (lf 11611234469)) (lf 468418346611163204) (lf 53332690051153)) (node (node (lf 100615582834835) (lf 3178833) (lf 100615582834835) (lf 100615582834835)) (lf 270245118056103956) (lf 6375989319) (lf 1071984270166769830)) (node (node (lf 14832378013) (lf 1187975) (lf 14832378013) (lf 14832378013)) (lf 33539064504349) (lf 120960776315028) (lf 139104396091597))) (node (node (node (lf 1351813) (lf 2072701) (lf 1351813) (lf 1351813)) (node (lf 15503646887) (lf 119858847760436) (lf 15503646887) (lf 15503646887)) (lf 55531042054213) (lf 123709890978005)) (node (node (lf 1812111379) (lf 3195163) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 138553095848026) (lf 4228243495) (lf 4228243495)) (lf 128106595131529) (lf 123709890896033)) (node (node (lf 31337759301641) (lf 3211631) (lf 31337759301641) (lf 31337759301641)) (lf 279253966913945638) (lf 62127843434569) (lf 136904835916005)) (node (node (lf 10805829783) (lf 14630838362) (lf 10805829783) (lf 10805829783)) (lf 16980091061) (lf 122609976533143) (lf 7449927759))) (node (node (node (lf 237585) (lf 7382745150) (lf 237585) (lf 237585)) (node (lf 15637717129) (lf 15704965174) (lf 15637717129) (lf 15637717129)) (lf 8412634141899923931268) (lf 8265136760400524181660)) (node (node (lf 29139004497941) (lf 3162411) (lf 29139004497941) (lf 29139004497941)) (node (lf 1369155862660481040) (lf 16108044400) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 129206509461699) (lf 59930162520101)) (node (node (lf 7969822186296669536392) (lf 10201636888) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1405154423445291032) (lf 132505178579145) (lf 16712081641)) (node (node (lf 10805829785) (lf 10201735192) (lf 10805829785) (lf 10805829785)) (lf 12819292319) (lf 123709622493385) (lf 62129856946281))) (node (node (node (lf 1679533) (lf 3219847) (lf 1679533) (lf 1679533)) (node (lf 129205167022243) (lf 117661166649416) (lf 129205167022243) (lf 129205167022243)) (lf 118210990497987) (lf 6376087631)) (node (node (lf 117110136348821) (lf 3211583) (lf 117110136348821) (lf 117110136348821)) (lf 3691405331) (lf 14027432139) (lf 127558718357668)) (node (node (lf 981886983952629915) (lf 15033475168) (lf 981886983952629915) (lf 981886983952629915)) (lf 16711622837) (lf 6107586579) (lf 68726792429613)) (node (node (lf 3615787041520735256611) (lf 15033573472) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 17248526513) (lf 1794139) (lf 141303419347153)))) (node (node (node (node (lf 1597575) (lf 140754200363192) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 123155503644696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13356277955) (lf 68725718605901)) (node (node (lf 927837191354318982) (lf 3260687) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906250925) (lf 125358687682646) (lf 15906250925) (lf 15906250925)) (lf 468418346611146760) (lf 53332622934048)) (node (node (lf 118209782161559) (lf 3162451) (lf 118209782161559) (lf 118209782161559)) (lf 846777897163456660) (lf 14027448519) (lf 1908841)) (node (node (lf 8117414157133615939732) (lf 12080701492) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810925) (lf 1761367) (lf 9298240007368016167116))) (node (node (node (lf 188423) (lf 8389361724) (lf 188423) (lf 188423)) (node (lf 127005875364007) (lf 15704948788) (lf 127005875364007) (lf 127005875364007)) (lf 97926681115943859833552900) (lf 121510733455565)) (node (node (lf 5570224147) (lf 3211553) (lf 5570224147) (lf 5570224147)) (node (lf 11879702695) (lf 131956428636256) (lf 11879702695) (lf 11879702695)) (lf 8560226109437932765320) (lf 9445746397716005191840)) (node (node (lf 252219172996694024) (lf 3252619) (lf 252219172996694024) (lf 252219172996694024)) (lf 279253416822489110) (lf 62128917192781) (lf 132506789404873)) (node (node (lf 12819095707) (lf 15301927012) (lf 12819095707) (lf 12819095707)) (lf 9298010295745849426076) (lf 999917878962077846) (lf 132507192090831))) (node (node (node (lf 630789) (lf 17249050873) (lf 630789) (lf 630789)) (node (lf 1044936280432230564) (lf 109963645616186) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 1630279) (lf 9298167940976408625308)) (node (node (lf 83417800140907063963435012) (lf 3178801) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174686383) (lf 138554572243056) (lf 16174686383) (lf 16174686383)) (lf 1053955576194228418) (lf 57731139018789)) (node (node (lf 50031738724379) (lf 12214902838) (lf 50031738724379) (lf 50031738724379)) (lf 101717107974297) (lf 8855378520966094717072) (lf 16040960235)) (node (node (lf 15100813469) (lf 12215001142) (lf 15100813469) (lf 15100813469)) (lf 12819341497) (lf 119311307448473) (lf 508967238280806448))) (node (node (node (lf 647185) (lf 3293443) (lf 647185) (lf 647185)) (node (lf 1053944578930204834) (lf 126457259802696) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127008023060679) (lf 105784551419033653416149022)) (node (node (lf 1237015) (lf 3178821) (lf 1237015) (lf 1237015)) (lf 31339638579237) (lf 14027432133) (lf 61029942616103)) (node (node (lf 6241361947) (lf 15436128358) (lf 6241361947) (lf 6241361947)) (lf 16711622809) (lf 51132995624981) (lf 132507057873125)) (node (node (lf 93469629776035) (lf 15436226662) (lf 93469629776035) (lf 93469629776035)) (lf 17248428193) (lf 423388948615282762) (lf 132506789224625))))) (node (node (node (node (node (lf 155655) (lf 9445818464106941382832) (lf 155655) (lf 155655)) (node (lf 10773348923200854310916) (lf 16643981329) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1153025970560958624) (lf 14967087323)) (node (node (lf 647215) (lf 3227913) (lf 647215) (lf 647215)) (node (lf 7315234859) (lf 117661971955796) (lf 7315234859) (lf 7315234859)) (lf 7896134315035445444742) (lf 123710025162911)) (node (node (lf 47832447000599) (lf 3211591) (lf 47832447000599) (lf 47832447000599)) (lf 33538930286629) (lf 15906611405) (lf 495453140528185382)) (node (node (lf 6241361941) (lf 16643981317) (lf 6241361941) (lf 6241361941)) (lf 279256166205636634) (lf 46734747664404) (lf 130307900350669))) (node (node (node (lf 1089541) (lf 2072811) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 136349643374616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 46734143692867) (lf 68725987057741)) (node (node (lf 663569) (lf 3227925) (lf 663569) (lf 663569)) (node (lf 1433647) (lf 138552827412566) (lf 1433647) (lf 1433647)) (lf 128107132035271) (lf 141302345490653)) (node (node (lf 6715326495144419672198) (lf 3211615) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 846777897163456660) (lf 16040714443) (lf 62129454243913)) (node (node (lf 2080595991) (lf 13422362631) (lf 2080595991) (lf 2080595991)) (lf 12685107373) (lf 51682885648454) (lf 9298240007367613317292))) (node (node (node (lf 1368199) (lf 16980484317) (lf 1368199) (lf 1368199)) (node (lf 15637733541) (lf 109963377180726) (lf 15637733541) (lf 15637733541)) (lf 125907840311491) (lf 139103322218709)) (node (node (lf 10403094675) (lf 3195173) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 131956697071716) (lf 16040452267) (lf 16040452267)) (lf 1486237360290627659) (lf 6778806339)) (node (node (lf 119307280507029) (lf 1089543) (lf 119307280507029) (lf 119307280507029)) (lf 855785096552431766) (lf 114912858317001) (lf 136905372803301)) (node (node (lf 8191210140627843104918) (lf 16107044871) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228309039) (lf 119311441764505) (lf 131407411994799))) (node (node (node (lf 1286289) (lf 17249018097) (lf 1286289) (lf 1286289)) (node (lf 1342097980676988962) (lf 125356808634426) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 56630687899719) (lf 6510338135)) (node (node (lf 117108257235091) (lf 3227961) (lf 117108257235091) (lf 117108257235091)) (lf 1974449) (lf 7315497035) (lf 486444291670442020)) (node (node (lf 10404369013426501156891) (lf 14227767301) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12416639129) (lf 6107603027) (lf 1941613)) (node (node (lf 2885984291) (lf 14227767313) (lf 2885984291) (lf 2885984291)) (lf 12819308705) (lf 136903761928345) (lf 132507192107185)))) (node (node (node (node (lf 548899) (lf 679987) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 98966247473176) (lf 99517413499043) (lf 99517413499043)) (lf 5033730115) (lf 53332555817045)) (node (node (lf 1695889) (lf 3244301) (lf 1695889) (lf 1695889)) (node (lf 4094009381) (lf 126458065109076) (lf 4094009381) (lf 4094009381)) (lf 44535120453701) (lf 1008928926440472734)) (node (node (lf 84023517438318590189256710) (lf 3162443) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 270246767524986916) (lf 6376005711) (lf 131407143297191)) (node (node (lf 12684861595) (lf 139271) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 119311307415701) (lf 139104396091621))) (node (node (node (lf 565253) (lf 1925307) (lf 565253) (lf 565253)) (node (lf 15503515811) (lf 109963242962996) (lf 15503515811) (lf 15503515811)) (lf 55531042021443) (lf 105180088500219139439820828)) (node (node (lf 1712273) (lf 3227927) (lf 1712273) (lf 1712273)) (node (lf 3154468903) (lf 15705260122) (lf 3154468903) (lf 3154468903)) (lf 119311039013061) (lf 141302345490593)) (node (node (lf 18143619768341) (lf 3309933) (lf 18143619768341) (lf 18143619768341)) (lf 34638307680279) (lf 8781650092566125297862) (lf 66527500738633)) (node (node (lf 6375596055) (lf 14362001415) (lf 6375596055) (lf 6375596055)) (lf 103916399665309) (lf 423386199232135190) (lf 62129856897071))) (node (node (node (lf 9740205138888510980100) (lf 901214) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589989) (lf 123157516910646) (lf 12416589989) (lf 12416589989)) (lf 125908377215173) (lf 139103053717709)) (node (node (lf 29138736029715) (lf 3211559) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 131956831289446) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410282221763) (lf 1876069)) (node (node (lf 119309428007061) (lf 1089553) (lf 119309428007061) (lf 119309428007061)) (lf 66524279136309) (lf 132505178595529) (lf 16712016101)) (node (node (lf 10625473221738958618640) (lf 16912449543) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12819325103) (lf 136903762043081) (lf 1080995317645164718))) (node (node (node (lf 1679493) (lf 3162371) (lf 1679493) (lf 1679493)) (node (lf 129205167038635) (lf 136351925076026) (lf 129205167038635) (lf 129205167038635)) (lf 98531217785703672605851654) (lf 52232909938767)) (node (node (lf 99516339658901) (lf 3277117) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 6241755205) (lf 130307497435301)) (node (node (lf 120407194820755) (lf 14630469637) (lf 120407194820755) (lf 120407194820755)) (lf 12416622745) (lf 5839151171) (lf 68727060930637)) (node (node (lf 3422871587) (lf 14630469649) (lf 3422871587) (lf 3422871587)) (lf 17248542881) (lf 9150562459341049888920) (lf 141303419347177)))) (node (node (node (node (lf 1597573) (lf 141303956054201) (lf 1597573) (lf 1597573)) (node (lf 15369347237) (lf 116558433779736) (lf 15369347237) (lf 15369347237)) (lf 5570617411) (lf 51133398294605)) (node (node (lf 1433759) (lf 3162383) (lf 1433759) (lf 1433759)) (node (lf 12684992683) (lf 138552693194836) (lf 12684992683) (lf 12684992683)) (lf 360328107062231048) (lf 53332690051105)) (node (node (lf 118207768879251) (lf 3211601) (lf 118207768879251) (lf 118207768879251)) (lf 270246767524872212) (lf 7449731143) (lf 127558852591782)) (node (node (lf 12684861589) (lf 10200743943) (lf 12684861589) (lf 12684861589)) (lf 68723570860085) (lf 118761551593620) (lf 139104396091565))) (node (node (node (lf 1613957) (lf 68726792364093) (lf 1613957) (lf 1613957)) (node (lf 100617059360931) (lf 123157382692916) (lf 100617059360931) (lf 100617059360931)) (lf 55531042086981) (lf 123709890977997)) (node (node (lf 3422724115) (lf 3244315) (lf 3422724115) (lf 3422724115)) (node (lf 7449468967) (lf 125359358771296) (lf 7449468967) (lf 7449468967)) (lf 128107668971721) (lf 123709622460577)) (node (node (lf 144128933447761928) (lf 3285391) (lf 144128933447761928) (lf 144128933447761928)) (lf 279253966913945622) (lf 62128917192783) (lf 128108608659657)) (node (node (lf 12819112095) (lf 15033171975) (lf 12819112095) (lf 12819112095)) (lf 16980091053) (lf 122060287959238) (lf 7449927727))) (node (node (node (lf 368657) (lf 7382745150) (lf 368657) (lf 368657)) (node (lf 15637881009) (lf 131953610063926) (lf 15637881009) (lf 15637881009)) (lf 8412670170696942895236) (lf 9298167940976811344028)) (node (node (lf 46731190542357) (lf 3195179) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702701) (lf 16644915320) (lf 11879702701) (lf 11879702701)) (lf 129207314800843) (lf 55531981545509)) (node (node (lf 7969822190145161576584) (lf 12080021509) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1405189058262908952) (lf 132506252353741) (lf 16175145161)) (node (node (lf 15100813471) (lf 12080021521) (lf 15100813471) (lf 15100813471)) (lf 105015911309487) (lf 136904298930389) (lf 62129856946257))) (node (node (node (lf 918828892453732484) (lf 3227907) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 837765199746654370) (lf 119860189937736) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007083520195) (lf 6376087583)) (node (node (lf 6641530511650192507012) (lf 3277119) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840803) (lf 13758980293) (lf 129757741613220)) (node (node (lf 1286173) (lf 15301640197) (lf 1286173) (lf 1286173)) (lf 136901614280857) (lf 102157552558725185994768402) (lf 13429734148748914294828)) (node (node (lf 11208532131) (lf 15301640209) (lf 11208532131) (lf 11208532131)) (lf 17248526497) (lf 52233044189211) (lf 141303419347121)))) (node (node (node (node (lf 1335443) (lf 140754200232120) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 125354526933016) (lf 1368103) (lf 1368103)) (lf 13624713411) (lf 68725718605853)) (node (node (lf 1187857) (lf 3293455) (lf 1187857) (lf 1187857)) (node (lf 12684992677) (lf 126458199326806) (lf 12684992677) (lf 12684992677)) (lf 114912455614661) (lf 436900847076114464)) (node (node (lf 100615985488019) (lf 3277139) (lf 100615985488019) (lf 100615985488019)) (lf 103366442524836) (lf 14966989007) (lf 62129454243941)) (node (node (lf 1302559) (lf 12214255623) (lf 1302559) (lf 1302559)) (lf 68723570810909) (lf 52232641470535) (lf 9298240007368016167084))) (node (node (node (lf 319495) (lf 68726725247036) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 131953475846196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 112713432342723) (lf 139103053766869)) (node (node (lf 3422773267) (lf 3244321) (lf 3422773267) (lf 3422773267)) (node (lf 12819243183) (lf 136354475212896) (lf 12819243183) (lf 12819243183)) (lf 8560262138234951729288) (lf 9445746397716005126304)) (node (node (lf 252219172996677640) (lf 3187075) (lf 252219172996677640) (lf 252219172996677640)) (lf 105015642742935) (lf 62128917192777) (lf 16175145191)) (node (node (lf 14966579355) (lf 15435874311) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 122060220711062) (lf 132507192090799))) (node (node (node (lf 368669) (lf 141304224686305) (lf 368669) (lf 368669)) (node (lf 1044931881714614408) (lf 116560715481146) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 47833655337027) (lf 1826911)) (node (node (lf 83418980732527781374738436) (lf 3211569) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174686383) (lf 138555109113976) (lf 16174686383) (lf 16174686383)) (lf 1053962173398221003) (lf 59930162274341)) (node (node (lf 50031738740763) (lf 12482723845) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297269) (lf 8855446076609906966672) (lf 131407546245323)) (node (node (lf 15100813465) (lf 12482723857) (lf 15100813465) (lf 15100813465)) (lf 12819341489) (lf 136903762026649) (lf 508967238012370992))) (node (node (node (lf 253959) (lf 3326211) (lf 253959) (lf 253959)) (node (lf 1053944579064422562) (lf 15705112648) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 118211393151171) (lf 123710025195735)) (node (node (lf 30238247673875) (lf 3227973) (lf 30238247673875) (lf 30238247673875)) (lf 31339638579221) (lf 14832771277) (lf 56631493189671)) (node (node (lf 2214830101) (lf 1916933) (lf 2214830101) (lf 2214830101)) (lf 16711622809) (lf 46734814781461) (lf 139104396091627)) (node (node (lf 1351717) (lf 1916945) (lf 1351717) (lf 1351717)) (lf 855787295642878112) (lf 423388948615282714) (lf 9445818464107210014928))))) (node (node (node (node (node (lf 286727) (lf 9445818463007429755056) (lf 286727) (lf 286727)) (node (lf 11611185315) (lf 16644186232) (lf 11611185315) (lf 11611185315)) (lf 1153024871049330848) (lf 14967070875)) (node (node (lf 9961593105864873607174) (lf 3293449) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703013) (lf 119860995244116) (lf 3288703013) (lf 3288703013)) (lf 8486430125394151096454) (lf 122610245099727)) (node (node (lf 47832446984211) (lf 3227975) (lf 47832446984211) (lf 47832446984211)) (lf 33538930286613) (lf 8707854109071898132676) (lf 495452590436827174)) (node (node (lf 6241624093) (lf 16644087928) (lf 6241624093) (lf 6241624093)) (lf 270248416591036442) (lf 414377900465750036) (lf 130307900350637))) (node (node (node (lf 73733) (lf 2072795) (lf 73733) (lf 73733)) (node (lf 10847144907794593103878) (lf 138548666662936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 55530236715075) (lf 68725987057693)) (node (node (lf 1187977) (lf 3277077) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 123159932829786) (lf 3288719399) (lf 3288719399)) (lf 114912455614601) (lf 123710025212065)) (node (node (lf 7895918115861830975622) (lf 3318163) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499191) (lf 14966972615) (lf 66527500755017)) (node (node (lf 4228112411) (lf 13422878792) (lf 4228112411) (lf 4228112411)) (lf 12685107357) (lf 51682885648406) (lf 1957999))) (node (node (node (lf 1630343) (lf 16980353213) (lf 1630343) (lf 1630343)) (node (lf 15637815463) (lf 116560447045686) (lf 15637815463) (lf 15637815463)) (lf 125908377182403) (lf 123709890928797)) (node (node (lf 10403111059) (lf 3227941) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 136354743648356) (lf 12819226791) (lf 12819226791)) (lf 113813212455107) (lf 6778806307)) (node (node (lf 119307817394327) (lf 1106053) (lf 119307817394327) (lf 119307817394327)) (lf 104465886920854) (lf 123709085573325) (lf 132506789388489)) (node (node (lf 1318945) (lf 16107233392) (lf 1318945) (lf 1318945)) (lf 4228309023) (lf 123709622509769) (lf 1080995317913796814))) (node (node (node (lf 1417361) (lf 17249018081) (lf 1417361) (lf 1417361)) (node (lf 96218878664867) (lf 126456320278586) (lf 96218878664867) (lf 96218878664867)) (lf 56630687883331) (lf 53332690001951)) (node (node (lf 99516339626131) (lf 3277113) (lf 99516339626131) (lf 99516339626131)) (lf 3691421747) (lf 5436448837) (lf 486445941139210276)) (node (node (lf 87421711769747) (lf 14228168788) (lf 87421711769747) (lf 87421711769747)) (lf 16711622839) (lf 5704933443) (lf 68727060930661)) (node (node (lf 3422855203) (lf 14228267092) (lf 3422855203) (lf 3422855203)) (lf 17248542905) (lf 9150593986187843240136) (lf 132507192074449)))) (node (node (node (node (lf 9518817198302440767492) (lf 6577340466) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692565667) (lf 100065759117336) (lf 125905692565667) (lf 125905692565667)) (lf 5570601027) (lf 53332555817037)) (node (node (lf 1302663) (lf 3260685) (lf 1302663) (lf 1302663)) (node (lf 7315234853) (lf 15705210964) (lf 7315234853) (lf 7315234853)) (lf 44535120453641) (lf 1004422578034032798)) (node (node (lf 84023517546408279781031942) (lf 3195211) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 270246767524986900) (lf 7449747535) (lf 130857454854342)) (node (node (lf 10805813397) (lf 1187847) (lf 10805813397) (lf 10805813397)) (lf 1548349) (lf 121510330671253) (lf 132507057823949))) (node (node (node (lf 1122437) (lf 1794235) (lf 1122437) (lf 1122437)) (node (lf 12282355879) (lf 116560312827956) (lf 12282355879) (lf 12282355879)) (lf 46734412161093) (lf 105181121531399715726917660)) (node (node (lf 1204243) (lf 3277079) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 131956025983066) (lf 4228243499) (lf 4228243499)) (lf 128107132035269) (lf 141302345474265)) (node (node (lf 31337759301653) (lf 3342701) (lf 31337759301653) (lf 31337759301653)) (lf 30239992635415) (lf 1712209) (lf 66528037642313)) (node (node (lf 6375858207) (lf 14362402902) (lf 6375858207) (lf 6375858207)) (lf 12685058221) (lf 122610110881943) (lf 7584211023))) (node (node (node (lf 13490135177) (lf 901182) (lf 13490135177) (lf 13490135177)) (node (lf 15637815461) (lf 125356540198966) (lf 15637815461) (lf 15637815461)) (lf 125908377247941) (lf 139103053717661)) (node (node (lf 46730922074131) (lf 3227943) (lf 46730922074131) (lf 46730922074131)) (node (lf 1450033) (lf 136354877866086) (lf 1450033) (lf 1450033)) (lf 129206375243971) (lf 59930430972003)) (node (node (lf 6789122479188201341064) (lf 1187973) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136281) (lf 132506252353743) (lf 15638241481)) (node (node (lf 10625756950164884652048) (lf 16912539772) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 12819325087) (lf 119311441666201) (lf 1076488969238724782))) (node (node (node (lf 1417373) (lf 3187075) (lf 1417373) (lf 1417373)) (node (lf 129204361715875) (lf 138550948364346) (lf 129204361715875) (lf 129204361715875)) (lf 98531217821735768159698950) (lf 6376087639)) (node (node (lf 117108525703317) (lf 3309885) (lf 117108525703317) (lf 117108525703317)) (lf 3959873587) (lf 7315497029) (lf 129757943210180)) (node (node (lf 837756402579759250) (lf 14630821978) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622837) (lf 5839151123) (lf 68727060930605)) (node (node (lf 6644097059) (lf 14630920282) (lf 6644097059) (lf 6644097059)) (lf 17248526521) (lf 9150593986187843141784) (lf 132507057856721)))) (node (node (node (node (lf 1204359) (lf 136904835801273) (lf 1204359) (lf 1204359)) (node (lf 15369412773) (lf 117657945423896) (lf 15369412773) (lf 15369412773)) (lf 6644359235) (lf 68725718605909)) (node (node (lf 1695903) (lf 3211535) (lf 1695903) (lf 1695903)) (node (lf 11879686309) (lf 119861129461846) (lf 11879686309) (lf 11879686309)) (lf 468414498119122952) (lf 53332689952801)) (node (node (lf 100615985504407) (lf 3293521) (lf 100615985504407) (lf 100615985504407)) (lf 103916265447573) (lf 7449862223) (lf 1071984270166769830)) (node (node (lf 14832345237) (lf 10201653272) (lf 14832345237) (lf 14832345237)) (lf 68723570860077) (lf 120960574849172) (lf 139104127590605))) (node (node (node (lf 1105927) (lf 8389492828) (lf 1105927) (lf 1105927)) (node (lf 127005338427555) (lf 125356405981236) (lf 127005338427555) (lf 127005338427555)) (lf 97926090784102505085681668) (lf 139103322218715)) (node (node (lf 5570207763) (lf 3277083) (lf 5570207763) (lf 5570207763)) (node (lf 7449600047) (lf 126458870415456) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443769540) (lf 9445746397716005191888)) (node (node (lf 252219172996694036) (lf 3309935) (lf 252219172996694036) (lf 252219172996694036)) (lf 252231819058266134) (lf 53331750395977) (lf 15638257893)) (node (node (lf 14966595743) (lf 15033491552) (lf 14966595743) (lf 14966595743)) (lf 16980091037) (lf 122060287959190) (lf 13503521126143398363182))) (node (node (node (lf 630801) (lf 141304224751857) (lf 630801) (lf 630801)) (node (lf 15637815433) (lf 136351656640566) (lf 15637815433) (lf 15637815433)) (lf 8412670172895966150788) (lf 9298167940976811278492)) (node (node (lf 46732801155093) (lf 3244331) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849709) (lf 16913350780) (lf 132503030849709) (lf 132503030849709)) (lf 129207314768067) (lf 59930430971973)) (node (node (lf 7969822190145161560200) (lf 12080685108) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416639157) (lf 132506252353737) (lf 16712016073)) (node (node (lf 10805813401) (lf 12080783412) (lf 10805813401) (lf 10805813401)) (lf 105015911309471) (lf 123709622493337) (lf 508967238281003088))) (node (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (node (lf 1053937981860438178) (lf 123158724870216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118211393167559) (lf 6376054863)) (node (node (lf 7822122132367603810436) (lf 3309887) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959840787) (lf 14832738507) (lf 1062977070777794724)) (node (node (lf 1946378261) (lf 15301910628) (lf 1946378261) (lf 1946378261)) (lf 1515673) (lf 1744981) (lf 13429788193594314162220)) (node (node (lf 11476967587) (lf 15302008932) (lf 11476967587) (lf 11476967587)) (lf 12416589985) (lf 51133398278171) (lf 141303419314385)))) (node (node (node (node (lf 1597587) (lf 136904768684216) (lf 1597587) (lf 1597587)) (node (lf 56628003266595) (lf 126454038577176) (lf 56628003266595) (lf 56628003266595)) (lf 13624729795) (lf 53332555767885)) (node (node (lf 139273) (lf 3326223) (lf 139273) (lf 139273)) (node (lf 15906218149) (lf 15705227350) (lf 15906218149) (lf 15906218149)) (lf 119310502125765) (lf 53332622835744)) (node (node (lf 118208171532435) (lf 3195229) (lf 118208171532435) (lf 118208171532435)) (lf 103366442524820) (lf 16040730831) (lf 66527500755045)) (node (node (lf 2214846487) (lf 12214919222) (lf 2214846487) (lf 2214846487)) (lf 11658617006051033448476) (lf 52232641470487) (lf 8855504637150434525356))) (node (node (node (lf 581639) (lf 68726725247036) (lf 581639) (lf 581639)) (node (lf 11879637157) (lf 136351522422836) (lf 11879637157) (lf 11879637157)) (lf 117111478853827) (lf 121510733455517)) (node (node (lf 5570256915) (lf 3277089) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 138553498501216) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443769480) (lf 9445746397715736690848)) (node (node (lf 88520954929301) (lf 3219847) (lf 88520954929301) (lf 88520954929301)) (lf 104465954168998) (lf 101553310987325458780586000) (lf 136904835915977)) (node (node (lf 12819095703) (lf 15436144742) (lf 12819095703) (lf 12819095703)) (lf 4228341815) (lf 123709622509781) (lf 132507192058063))) (node (node (node (lf 630813) (lf 17249050865) (lf 630813) (lf 630813)) (node (lf 1044936279761125512) (lf 117660227125306) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 56629748359235) (lf 53332690034775)) (node (node (lf 83418980840616371454885892) (lf 3309873) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1450157) (lf 1679437) (lf 486445941139456068)) (node (node (lf 50031738707987) (lf 12483338298) (lf 50031738707987) (lf 50031738707987)) (lf 1515703) (lf 8855446076609906933904) (lf 15906726059)) (node (node (lf 8264866511433774596240) (lf 12483436602) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12819341473) (lf 136904298930377) (lf 508966138500743216))) (node (node (node (lf 647175) (lf 3350935) (lf 647175) (lf 647175)) (node (lf 1417261) (lf 131954818023496) (lf 1417261) (lf 1417261)) (lf 127007486173379) (lf 123710025195727)) (node (node (lf 47830433718291) (lf 3260741) (lf 47830433718291) (lf 47830433718291)) (lf 33538661834789) (lf 15906513101) (lf 495453140528414790)) (node (node (lf 4093911069) (lf 1917061) (lf 4093911069) (lf 4093911069)) (lf 1531963) (lf 51132995510293) (lf 132507057873101)) (node (node (lf 55528894275619) (lf 1917073) (lf 55528894275619) (lf 55528894275619)) (lf 1153025970829459632) (lf 423388948615217178) (lf 9445818464107210014896))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4c04d8979181e2fd247ac0870792226c49a88f496e7085c3a486f080b3248c0828959020603ec0148027027a0164609895480b301644a48b8106ae0ef41a18bbf039e22e4437889516e62eca5adc4650dfd248e07d8815130a248c5ad895906a2304e5a4895d18070d7c5fd4b5b902a26141a88b88924720544c2892312b203ec4aa8b811296250c1e983d101360d5c1a183bd046625e45ad8bf59826213c5aa87a912ea26044be8b5d842e1d243bd86f096b70f845ad8b5c8a1f14342874b7396e60ef45c04bad86d62eda491c955175a248a5bbc36b16ed248e0138029102a26141a7896901f6040409e81c700b225245fa884f10a2145c6018971039e22e443789230cf62cdc4b285bf16f52fd61de83bf12ba0e8c1b58400975b20544c2896901f62fd44c4886112e20d3c0148027027a300c42883bf175930d616c83fc986700b4013872f16c92e2e01680291715309e1d1831c97eb25540138029102a26141a7813d020203ec02c8949005a25046138971039e21a445c898110de22545f5884f109a0f140438b830a2614342e38bf497d725244a08bea984f009c0148815130a0d3c09e81c7106603ec348886b180621441de83bf12ba0e8c606c36b05ca0ff2601c02d0052009c32e86970d2a16244b285b70b7a170422d8bf4913f24a443fc08710fe227a40acc27020a256407d88150692300c6064c31872a0e12601c349005600a4601895510b62fec4c4895d05d20e541894c2f8a7a1a7a601cba9077a300a40acc27020a256407d881506c6303240ac8151783219c4b8481592b22f0440a885b17f626244ae8c2f12aa2f145c04bc192b2216c1b1898917f6257461789551782207a617c02b165930b61de834097830d8c5c08b3107c22f02614c23f0639309e4b48c29184d30ae4068584985317244b885c312ca2e1e0168029170d309e5eb896901f6206438d85b908b600b401384970eae2582612c41b090d2f6e3a6881e97af25a407d802d0052219c42d886512e226244c08bdb0b862f5a5edcbdb12c214f401680270b72116c24a4c238f1e01d2610c77b1001307e3ab881e983b1ecc4264c1b8cd2214a60cc2171641305e22686ee982b1e4c4034c139296009438d87270e461c7c5ad8961130225d41d783b107ba153403a8c118f1e201a5eec79317b9303e5b5823312f2213c42887a90cca26044348970981b206c5d2871b0eae1d4c3a6897912c226044ba846518171ea4604c6c30dfd301e2328c058d861c0a601c867177e25c2600c66512e12ffe5da896497fb1b0c3d4871d0e012fee1e5834097f308cc3884bf78f6a213a5fac49512c12fce23d870e96b71c7c5ad4bf184662daa5f7cb3712c92fb6163809a97d71ebc3d8808697d31ce440c4be78cd21a7c287c50f10992f961b7881c97c72cdc4b68be18cfa16da5efc5cd17992f763ca807497b71d5c5ecc379103d2f5e5c5896497ab1ea44274bd38ea220625e8c47b0b752f3e2248590979b1d5c40c48b1927a22c25e5c75716c52f264288517109d2f1e0438163112e22ce49f88b2978b0ef45df4bc38ece1c745944bc1848a0c725dfc66510a12ef6263842097770ef44284bb98f5e21325dbc2e508092ed6016802917552ece11989789763085c3a786f0975f113c03a4bad905225725d5c5630b092ea61ae8340974f110c2c847998f3201d25d2c74117470de440d4ba183ee09da5cfc65d10992e762e48b9b90ce20625ccc5c3103d2e5e2e1881c972b25e45c9c23306852cde0168029166d2e462e18818971f170c399881e971b0dbc40d4b8b8c4216225c4c02b00520b9c1884b878b121834310896d104e26225c2c66110a12e0e32e85b697030d5c1a04b7f8f4e213a5bec6890b792dce4a4894110a2213c28b8b7296f716dc5bcc65d10a12dde172840696eb0d9c1a14b738f6a021a5b8c37916df0b941304b6d876a01d25b5c35906852da64ba8b5512f12d9e42d881c96cb14f424d4b6386e6207a5b0c36b042e096a5afc36b07462d625aecb5516b72d644ba4b558d862d525acc21706392d5e3b3897496ab00b401586e296a7184441d4b5188c61bfa467c93b119d2d3e42d8b4d86c6206a5a5c5a50a2a21325a4c2e9168f00ac0148310968b0d8c40e4b4388f62cd25a0c44d09812cfe1b78b3d90ca206a59dc47b0e29241e49d89069673119424b466d8ad619b423485a496670d5c5994b378aca161259ac5c10b712cce1d9840696630d741a14b2f90c62062596c2e9072a0c32595c4330dc52ca636186e0964f1db43b78062964b0ebc03a4b238b8616da590c6f30de2140c3c88074963f1bcc378850308a12c6e2948b1a963b08b43a0871496370b2c04d4b198212041c57a4b179436035c51a4b158196160a589c1fd0de92c460828334961f10cc2c04b0d820a169a585c0d10b052c06007820116012c262e785b8960f225c582c06310e721cc445486d90da003a581c00f1603018c436893d11112bfe39486e095fb225449e89128f171e2c3c4807495f70efc4274af988f616d257bc4d108412bd6110822315e7003c0438871127e225a578c897010d2bbe117809b014e02a44e98aed86ca0552575c11b0b712ba6119871495cf03c42ca4ae5842e1bca571ca390e4628f2570ca8d0e462a4256fcadf158e2b3c38e8ad895bf2b7c560872315892b7e38f87291599) (q (ReplayFast.packedGroup 6 0xe3c2034c118aaa304262dc35f18b308cc1304b6d876e2db262bc4ff09f61bba62ac7c1046e1c42626c35f067d312e0ed864b0d75311e2418c469893141403a864b0f45311628084509887140422b4c3f8de625da61cc5b7094616f2619c1b3037e100a60cc377189930062f086be97c70ecc18f4b8788f21c3a4a0c5c50b71205634186b6877311ec2dc400181f62e1c1a48815000225541a68959077225844a08c5712d12e5607885d702a12e263218590970f00044aa8b8912b201644a88365172900061dc8961102a25044b4800100b22544016802b004e0dc45c38bb512ca03c45f1849b12f214bc60085d712e230cc4c082e50e7a201c5d98c5498032e1c0168027092e168c5ff805912a20dc407d80f102a2164c0e381dd0c1630e25d9c21706412e561dc8961102a25044b48c3d17c625e25c3c81500b225443978b9513020ec40eb8b76928301644a889410b8a25942e58b8712e12e564a580250e361cb43978975183226024a0c3b912c2205407d8c01176625544a0834d12b22e542dc49419766255460080fb0b72116c40a83b912c203ec5c4894118b12ece61f8815077203ec5d94c3f9892300602c895106920dc41b28c5312a92bbe17283fe8773312c4b4805912a2316c625896917fe01644a8804f01f60ee44aa8c5d02aa07745778c010e9e1d0c5b44c0181f60ee44aa8c5d00b22544027815301ca2054622834d12b230fc21f8c01097930fe4a18025187d30061dc8955189625a462e8aef12e201644a8804f01f605540e981c718be30044bc8b550d3e25d42978b4095df01644a880fb009e0ee44aa8c5d02a6039440a8943004a1c6c621834d12b22bbc25e843f187f31040114aef8772255440a8c43069a256402c8951009e03ec62e815503a61c6c4a18c5f12f21c8c61f89810a360b945778260988703ec1dc895518ba2e24621895898bf252c4a1847901360afe1188261057e1c4262ec05918ba2542625c3b912aa01644a8804f102a03ec4a589430b9e317c0aa85b90b6e11dc0db809b189631861a68b8898bf01644a883b912aa31761a4836518a72e244ac43b980b225441dc896918a6316e2ed8bfe98ab1d94373897498a70ee44b4805912a20dc402780fb02a603c45ff4c0183ba30021dcc05912a203ec2e785b918aa01644a880fb009e0dc42e7815301e22594071847b12f20ee45aa809512ea1d3c6294c5580b2254407d85cf0b721c6c02c895101f6013c1b885cf02a6038c0aa8c53036e16da629c94b1286009423b84730136008c43bc20907f708a412f4001902a0fec4b2805912a203ec5da896918a6258400085b90b9621da620c22b0685000640a83fb12ca00044aa8c41069a256407d8349176a25a46298961172b116c4a08b9498a701644a8800112aa173c629487790ee25c25d9c5b912c2116c4a08979090231544b080250e361cb44ba8217163d25063938c5487f731041a4881500b2254407d83fb12d225042ed8961176625541a68be318b32e544ac4bb380b225444a085db12c20fec4b4881501f631644ac8b6b17c62eca62ccc41065201644a889410bae25c41fd8bbf12d131560168027092d250640a83fb12d231041a480fb18aa25541a689591282258462bcbe317292506620881518aa25044aa4c558692312602c895101f6252c01280f102a216542c981930a0201d4109832087f731241fd8954989303ec02c89510b8a16e42db852708b631041a48815128600b4013834d12b2314c4b08c4902a2039407784971296250c012871b0e5a1cbc3938975130225e459084810416008a624c1b707da3122629cc41102a25061a68959069201644a880fb009e05541f6834087f703ec02c89510b8a16e42db852718820d244a58943004a03c44a0815302a216542c9804f036e106c280809b090e114c1fd823116c131463418c4f88ee16ea626c1dd02a9312e4ac83d118932bbc1a24c478f7e1c3a620cc4100022554622cb8912b203ec621cb4917f62572620c00112aa2e244ac805906ca254261fc71b0e3e13042268974986f1d943774beb8cbe1a6a4a0c05912a203c407d8943004a16e42db85950b261284293841b0a02121c39b84528003000461b881500b225444a08bb512ca03c42eb85db12e225845f18979187a2fac4ac4c3d81f62e4a61dc3bf177d2fae18f8bbf077e0e8c4ae4be3805a009c3938b38928301644a889690b9e172c2e2896112e2259440a8877971630cc4c4885f13010ee64a58943166e25b42dc85b70d12149c04d4001986e01644a880fb129600940008bb512ca03c40a885950b26182c280819300ea084c192838f077220ec4c4400180b203ec0168029000225044b48c3b12ca2f8c2c489710c4216dc4c4865d10a221340d5810d10be22b44c0887711322faa61dc05912a203ec07881510b2616dc0e3860b0d4e197461cc69b12e130de02c837112a1304e22d8717843a1c5a607c44d0b292fd61ba881c97af25945e0cbb512d12d962e8881e902b26145b2805912a22f044b4837d102a20725e0c05912a217445fa881c96cb26145eb8bc117ea01644a88865130220540168027103e1c6c6078b6512c1303e38d874b0e7e2da25ebcbd713092fd602c837b12a1248e10b825e902b17745ff405981f620544c28923020a256402c835112aa0d244a5894316d62e041178233077a) (ReplayFast.packedGroup 6 0xd2c5884de786f237964328d849bc7090c25d4de1878a213a6efc04f02ad377610a82629bb708543784dd9888210826ebc44b0ded37562b58a849ba7155435e4dd18efe1e0403a4895912a021a6e7c4651aed3736147830c8877126424d840b0875372e3138dc9873a20ea6e3c2b7056a0cca6e2c3c71b8719ac4284dc181a60e741874dbf830a0c3a448c063124e22426dec66f1b7715ac2d24db990121b7a6dbc7650de936d63088a869b671ad44034db18ffe13fc4024daf85ce04141a583369b5b03ec19b4dab8c4a20da63bc47b18ed21c6438800e90e70b44031887311b936a60318437111a23f649d88fc9b4f0e3c6d2c0cb061d368e3ab85e5104136863d3884b0b56116c3894d9f809e053a6cec611106d366e11086cb0e0136662a886b89b2f150457ecafd010d3656330884c9b27171c6c8c65d0b69363e10e82589b1b06c40c481de9b17071c34f4d779aee1bfa6c4c4230a5e12e26c3c753103536163a6881a9b070e3c41c4d818ece20e26bfc757197935f612384049af7134c2104d798ad62a1a6bbc8090b5135d64168a8e9ae721a42ab88049ae3112c3774c2387460ff23cec79118451e6e3cd80730f3935be1688087112a236a481c93d120535b637086e70d8a10da6b5c233067d35a617783bf0709359e11c83469acb01c4037879e9ac711942d54d1b8c4e346c41d4d61878e19e44284d5f8a5220026aec3d71635356e1c6882d058a09da6acc64f0c9a01d26abc6490c9601d26aac71f0e05354e190831d032a03da6a8c3d3022e0d0258fcb1f1a9f00d43794d4d89fe15626a5c6c318cd35263a98b8c9a8f10cc53a4d4584161bc25f6c04517d9350e01880350b2935062b28b0e97a717345e94d3f85d20b9c5214d3d8b86164a69dc6c31595225649e88949a73107426d4d379562176453a4d35806200d42cb4931927a24c2699c0870216226c49a88ae9a630ba41864d2f8e3a34b621984929a571d446584d29843a1c0a674c0ad014e116c2328ce89a4f1c7436f4d258ef627fa610c0ad01561ee46104d058bb23412691c86517c9348640685829a3f170457c4d1d90561f3a68ac0ad01561d9468a4ce7877a339a68dc17f0d35346641789de9a2f03ac18f4d1593fe1ee44014d1381ae1622688c01f090204942de4d0f8d861d9c6334d0d88661622685c3811a1320ac4ff4cd386ee0ff2658c0ad014e264c04684bf098210fc2444381996e0e02445c0ad015632c21c0c38113ee222c03280690cae332405680a90d7e21a45018a0b0c163372663c0ad01561d946778800968308b43884381911632dc03280690cae19641c0860b1992331c05680a90d7e282c2da808b00ce023443487cd1682008420f89ff105a09d441b87650ec52d064c9808d090e1d3c5a04cc79416331c4eb87371a1132be6698caf13b53426505821719a21bc2683c82d13bd0e064f58cb713de282c2b5866f0c1627fc41d85fd10a220b41c089de9a0b1d2c5a04d038ad631aa680c4230b012d0605680a7168133fe2328cfd8a7a124a67bc747182d33c63a28806911701940348cf1111627ac2df8cf699f7085c67cc7370de533de65b865899c31d1c4034b2786621c1244cc899010d222e4f7866f1115225e23285a8911733c44f7856b0d5e263c04e894b0c1617ec2fe884d10a216942d382b70a2a06ac2098087112e24fc445890f19ee279c3228a0b19c220dc41d8a0302f22c9a67bc58109c2130a67ac7310ddd33ce07d814e99e301940348cb70cad32c63d38cb1100533be3dc89fe99db104c2614ceb8f4e200a674c4b913c5339e07d833499cb15ac5864ce3872a20ea66dcc5b13f5332666489db0cba336a670c0ad0156213441b87a719bf1d944014cdd8ece20da66dc85119b30efc66541438112264c0a180c30249335e1de8cd5871e0ff2669c0a9014e0d241a6834f13ae274c2e280f102ad33463b288369993197466486a506be3342663c83b198e0e544ef4cd1815602a442883bd0809332604680891991333e3d4884c999b0f2c4ef4ccb998e277a664c6050d15331e41689fe9987032c6614cc582362502661c4230b292fd62e88bf499831e9c4264cbf8eca1b7a65ec5cd103d32ee06b8310997314f434c4cb7904a27fa65ac0a9014e32ce08d8aec995f02a4053834906a232ba599c0ab0152022c0448b3307b2100a658c77d13fd32be4e9811b02a92cce05580a9166505f60be869a995b158c6354cab871e20ea654c3a307b1329e3d38800994b158c2c04ca38ac6160a650c1c90d3d31c605580a706920d3c6384c9f84721c6264ec2390e29326e05580a70e36098a64cc6651099325e29e87d6992b14f43ef4c9388ca1c0a648c0ab014e08cc12c4c8f8752277a646c357080d322e21886de991315b44364c878ace15a45814c8581960c82641c7a70e1d31ee1a4833705ce31ea438c93f10e12c1e5838086990304142d44c7f85ce0cd263ec0d3061d2eae06b8baa98f70dac4eb4c79931e252c04e80fd02022bd263bc7430e1d31d611983469113222403146db8db61612639c0ab01520d241a683fd0796276a638c2610466276a637c56318d121be3968c6690db21bc4364c6d877a0e3c2014c6b88ca1692634c0d70b05319e21986de98cb021c3db889d124e24da584c11b1611243649e890c98c7107427a845698bf0c44189834918bb))) (q (ReplayFast.packedGroup 6 0x1a1c76043b98b9e0ee276ac23909063b02769c87f1132242c456810b01a211b4768c4330b091046208880e9d9f225457888891d5210d42c44ecd912a226457888891d5210a443a8b0b8ad22c2a214c5670852160271cc3351b8e38e40864ecb8a1e1a62764c48d0d3d3b1e21986e69d8b158c2d34ec385d20e4c06c830e836f06dc2014ec18036005c0224ebf8e621bc275ec82b15ad3aee3b4853b0fad3ae656d87a915a12f1e1588bc6961311ec5844eb78f4e2e7a75ac6c91d671b2c5794eb18c2a38aa757c7b90e1d3ab655b87a915753aae21185849d53188c30f8b049d4f0c442bec8090afa1b8a752c7a915f53a8e2b3856910d93a8630f85369d3f174471f4e9d904a270274dc5650c1a2c3a74cc11b02a13a5e2b988749d2b102c2374e9393f226f45834cc38dc6330c1884e918b8a3a3e08d85b69d1b15c44074e8b8b8a164229bc5370d313a260fe86f09d0f347c5a18bf30a5607043454e8598ae1562741c3611d03046c1a04e7f95a614f453e4e7d997229ca73dc0d70c1a160a73cc37b104539de1df83349ceb14a42424e73961a2952738c82514f939be4128ad29cdb20945654e6b8e661c3a734c7450de1399e22384209ccb146c2ac4e63959239864128ac29cbf0f0c1e08b069cbb209456a4e5b954a209454f4e5981ba21e44534e578e72206a72ac3691039394e5208e51904a28ea727c15f160539362ee8e3e9c9722944464e498a7a1262723c82514a5391605c86029c870294050869e93df27bc00d80170032247247dc4170a16160c2c080d1091a139c47d4e4185d2203a71fc37b1039389e71381609c7b2a5471dc825151d23ee21c88fb120621b4365846c9c7322b444c4e37957e38d64128ab89c67073443e88be9c632acc717c825155938b630f8e2b886a1602714ca870cbe2a12713c8b315e138967128aa70cde2a62712c6610cca2a5a711c2ef0665388655e86111561387e28e8527097d14d629d8535160d387625684b11001386e07983b1063d386608285aa9c2f06dc0ef4e15858a0b240fd4237846e1c62709c73b0e1d384602380430b71383e7058a689c1b2ae43088aac9c17382452949cf939e2b4a6a7c0331a9d38261df88509c0f02543464e05806600c41904c0b8382049a4e7c7671585272e50c81051495271e2ca81970b21270e0908340937f338c41b8767146d26ee038816e936f011c02287188b43168419b49b388a616424d7c5d913571cfc40f49a789ae10824d1c5d9133f1d2c40f499b8e3a302a4cbc71f16a9008e4c18022932725ac4d1499192ce267a4c5c95b133525be4c58996929f25cc4c94947930e26424a1c97f128524fe4b1893e927b255c49e493b92a624ea49ac97b1269249e4bb8926923f257c48f491d92de247204dc94f0135246e4a7891a922f253448b4041805e010201bc945006d23e601288f880a300bc028404b813e012a026c09f0099012e01c804a809b00e4026409b928e026a00dc01b0135006600c809a802f005c04d4023938e008a4d1c9af0045267e4d580229337267c0114997939e008a4c9c9b7004526464e580229287270c011493f934e008a49ec99b004524ee4cb8022926b26fc01149279376008a48fc9a3004524764d980229237264c01149179322008a048c0910045023e0478022808f011c0114045808a008a020c041004500de01b802291f3250c01140938126008a021c0430045018e47c8062801f23e40074087924e021a43dc92710f5243e49389169183249c4604887924e221a447c935111d21f649a887c90f324d443c4909926a242247fc93511fd21d649d887491cb24ec47248c79276231a456c93b1159229649d88a4910b24ec44248f1927e247a46ac93f121d234e49f88d4918b24fc46248a3927e228a449c93d1125232e49e88f0915324f4469489d927a232a44dc93d115115d648e85749127246c2ba4087913a021a447c89b010d018e4498062911b2234031487d911e018a007c87d001d21ee43d800e90f321e4007487590ea003a6a5c7211a952c6601d8b1895eb00f457a4d0f8e4a343a688c01b1a2135563618d5496670ecc5994d2b8bb234aa6d1c37d1b4535760238d5c9c071d345d14d5186c23542625c8611895043601d810c85a7028c16941cd814207320e7c0a1039d037601480dc81bf00a406f42d181460b42101c02b040508160158204821f00ec087410b8076042a113c03d044d089601e822488d700fc235446f807e11ba236c03f08d910e60168438886f00b421b453f814a14fa025c0270095150e05285428a8302942a0404d804e013206dc02901b532f63a58cbc9a9b02b46a64c218e623082612c0471849311601a8c44988700d4621455f815a157a244c047091112160238484890f011c2434455806a11522b0c0ad0ac1156605685588abb02b42ae455b815a156a07ac03101e903de01880f681f300c407c4051808201420efc0a903bd2c6e0238b1a824b010c09241278086049a094c0430251114601a8450847b011411e4457806a115a229c03508a5116601a8458843700cc10d4d8d8152363269cc4f51a71318e01a8c629c031e143784dff809e05526fec545097137ee28d870e9bf3120c38c4df78d7a1adc0ee85ec9beb076c2034df383ae101a6f8c52b0a3a20126f7c7ff0a3e201a6f6c3bd109d37ae02784be9bd3) (q (ReplayFast.packedGroup 6 0x30fe38d803500661ca461f508b88ca258a844c03100660ecc1914dc38786370a843c3511fc9421600a80130022182c31b891d210715942c14c1b8f5e306a840c7af0cee214a83fc4e709d2329283ec1870306328a83dc7af0cd2213283cc677177141de118907585b20b32839c2cf0a5e1f7a838c395107141be11783d1068941b6578906b878a371c427505b9d962134428894d128a009442582b71a36416c34d50698c7a165a831d063106d419e2bf8310a0cb1ee47715063901e1b442c0506186221b742c4505f83961a8282ec83712dd416e0d08b06a0b3077420250578ef625fa82ac02f0066414e1728262a0a31724827c86717c9230e75188c30405413636286c710d9412e2b4856716013c06018802f1e0141168228022a09320242c250478d7a204c35c5045891a24d2821c76700452c0e21a842d160541062b18b0ca07f209c48e503d8b7e164a81dc7870f0a01d281cc0f1063d40de038806f0f4540d6233846915e540ce2b28e7aa063035c2c2502f88361222816c6631c3140ae10b86f0a053202c1865027842e1e1c3c2831d0642065403a502593e6006400b894e960307fc580502387361dcc41c501f8d8e0bac407448d8d861c743d4848d0dfd407601f901e891b1ea44268513091a00fc427901d035e1c7436187671f7a1f5c44a887f1226242c36f85130816139c23586650a7d40862e185b4a03f2c1480a448d8f521c7436187670fae123436f501d85662ff280dc80f066a0ccc36480fd2033040457a50178372049280ac513202706bc5785011866a0acc19b500f8ada11742d4500d84660d9c12f500b819a0bb41874f0f90ca3c3a5d7c5930b2a06645d74b259c362c92804c74f009e12f2803c4491f05401600c801b0085400e0ee8156a00319cc60e4fff8f721c427fec031006a166240ac54f10293fee4158d390c113fe62dc852718493fde2948c249feb17545a24ff38846164267ac44f19e93fc6052809f093627827f7c5550d813fb62b285fc9fd7030c07a4fe985c6200a7f3c8ab1176043c0e781369fcb035c1874fe383d208127f0c8671c993f7e7b88a969fbb12342c24fdb8ece1f7a7eccef915613f5e3b387d6925b22444964e9983ba3a627eac60b19c53f4e30d861d1cbd3f464158ab09d330d8474c4fcf83ba1aea7e6cd3d0b2a190c7e5c4a10836114a7e4cfb715e13f1e31985929f8b06040e7489f913e19ea7e1c6bb0d8214742ad4fc1909a1ea45654fbf8d0a1a0c7604fbd814a028c3ee4fbb87821e663d8884e8f2f1e5c3cc4fb79dc2203a664cfb7015202b466486c09f7307742e58cb29f6f02a405686be9f6b19142c94fb3807e00ec2d44fb1904e26c27d7c82713d93e9e2e98fa69f5b018c48c4eef85d20e4c7774fab9cde2b6a7d4c5cb1d1d3e9e3228efe9f4b174c3198efe95f3171c57c4fa38dfe20242d24fa19f2e3e744448f9f8c4a1db441b4f9d8c4e3e6e1cc883a9ebb14f465c85370d3e189c7ae4f999a3614dc4444f97872e3e563b788389f270a3c41c4f91872e20e2793cf27146524e649c87b69f1f107427a84529f1b182c2c94f8b910a22327c4c69903461a827c3c5650b013e1622e8f749cb33c4472c4f838b8216427c0c5c50b253dfe7788aa683e307c41324f7d8bca267a7bdc76d0fad3de67788e249eef0b443ef4f758ada16927b9c82b14413dc64158a9e9edf3a444f44f6d905627f229ac0a50a6924b649687749ed720ac5614f6990562b2a7b3c82b15a53d961ca8ce31b9620e43128773111126ae1bd89aa9ec7158c2d249ab8bca26aa7b0c41708d93d7e2e68af89ebb07245834f5b8ef61bba7acc62119c53d5e31180d919453d5629e8cb903021a7a588c3bf1621138e2fe84e30c053d4e0e6888f117d3d4634f84e90d353d3e11d87189e9b08d419f4f4b8316031407a4f498b8216da7a3cebd15653a5624c8e9509353d163308f43904e38ba724c03f007239244d24f4181ba0c4279ec2e91e793cfe39a8bf2978f0ba41878385070603440d48bc69e7b0e4c6df4c7d85d20e4c63e4f3b872e20e414283829e7306946b44f3787860f045784f358a62118424c4f338a1e145424c4e7785de39da798c85107820f0c41d88370d323b2c1cb84eb160d3cbe2ed8efe9e5b03ec2db4f2b89e61562794c9d7002e006c00c893c9e4f20ac51d4db58c4236d2792c3850bea2142791c61119c53c8654687a9152106960d280b902c53c7e0d581a102753c760d7866315e13c6e15782649e3318b443e89209e2f00644a34c6198c22562725ce4b01b914de31285369e2b079414082649e2716ac2d280bb02153c46058856f0b4d3c2e5828f0b15e13c3e3a28b4c9e1b170c2ee8a169e1719a4765850f0c4a38cc34f4f098052009c02c81389e0f20ac5294f0590562a3a781c44d0ded3c0608d81529dff11342c84efd8ade02e42d34efb888e164277cc82b15a93bde004800d0ae93bd6334850f039a1a7a779c1a10d353bc64158ab89ddf03641894eed8cee169a410c75110412d2e33b8b4a9dd714542d24ee98cee3072765c6691d953b9e51e87a914713b9621984969dc71cec5f94429912a2bc475484291dba160a214c0d5019e222421488709dc31b1c36288709dbf19947624edd8ace15a44384edb912a2bc444c887511123aa42144ed983f209d25c1c0fb17053b5e76a82390b7a) (ReplayFast.packedGroup 6 0x444b5893b1a1e03ec87890a7214943c60098011002a381449e895f21c700540098011214e24748348d351faa25ba853c56b21e1343e00a80130022381449e857712ae21144bb82ad129a00945fd834112be0ef463e90df123a2efc834896f20460e5441d90e320e1256e82a8963002a004c00890f91a1e256c4c8505d87a6049a4adc0150026004482e90a7126a256c0114d0f908a25dc0098011002a417485389351a1e008a87cc963002a004400982ad10ce3fd44b3884512ee1d4c011905d1a1e24d282ac84512ee0ab4017801500260044019825f0466415410e893517fa008a87bc5c51e0143d621386c50dc543ce07d8edea1e319bc2d350ef8a9e1ff2876c881009543ae4068c68985b03ec61650e38ee23c6286fc66f10a142862b5865f0b4d255e00a80130022255c871893492af0d2400a80130022255c4c890df128e381449e835112a6428415690971ad5438e00a80130022255c4c890df128e0d24702893d06a2254c4228977005e00cc38f86c321d6176c2e290e312c625ac17284651a520962875c011002a004c4ab899121be251c1a48e05127a0d444a990a112e60ab4018802f02ae3c047fe81c712d6182c332869aa1c700540098011128e21144bb86c30e3e1be401780330bb617144b1875912d61194694825ea143175c85050df86920ab400a80130022417485389350046437c7fa895b92b625ac0098011002a25cc6a185d912c61194871896f20d22474874c56b0cbe1692871c845091a25da86fc84512ee0054009801110b612344b75097a1be25ca4c3c6211949255e8718013002200541a48957130e381449e82ad0796257c84b896f19c6185c4a190e79056247284bc34910b6425c40d50e3855a255c4c38349108a25dc00a8013002235ac84b893521c6008c246896f21cb216c40d50e38692415284bc84512ee0054008801320ba24d43a987570046258c687cd0f217625ba82ec2ad005e00cc806c7412019255e82e897312ae254c84b83490026004400a803300620c6c49e884512ee0ab44a68945004a437c6b590e3126a202c40682ed05d60bec17e871f16521b8c2c184f1085a1884311887512de22345e3876b0045437e00a801300220ef44288661123a20ac4bf509792ae254c1a480150026004486f893d21ba25bc1d4895f05d2438c156802f00660f7484b833d04b1438e4228977055a005400980111ad60d0449a811b0d8625ac870c563101d437e1c7801500260044844909912dd255e1a48031002a004c008803306a2255c844831b12de43761c790998c4220ea82ec8110aee0d24018801500260044019905d1306426449a8cf312760d44839509986920ab401780330e7a08cc12f505d86920ab482e897b1ad60d2415683bd07a20f4c04d884f0f4e08cc15683430e3203ec22d848312d6422e2b185a8a0e70c844ab505d902221144bb8577069200c400a8013002200cc679893b06a2255c844831b12de3ee61c78d8099e70ab40178fb92006178467950578bc2400a0d1c1a1034621427eec3611a9f046c5fd4be18236172c5f04845908a261c3a68d4e9b6f0d840ee83fc987f03ec5fd4845908a30fa67cc60b106d211600a8011002600d40198d350c161bd43b2884520b930fe1568013002a00441af9057004633e449a8d4f0e9e20444b38fdd19e630fc08d8341077a2f5261fc0150022004c67c8935213224f482b8023187e353c3a7896712c600d4019893b01ae36da679c96712c600c4017896b0bda179c2b1846503ba33cc2d44fdd8026004400a8cf9126a415c0118c3f055a0d7c018802f1fba254c780815312d603ec8398563211616a286dc1d50d713f761568013002a00441af9099127a33e449a9057004630fc839896301ae00d40198db78f5236dc156835f005e00cc86c8259043a1c043eb870510123f7286cc2cf0f521f62839c035005e00cc3a786f704c613043b29072a1af0d641904cf9806a00cc67c50d585e615a440750d384061b8a868c50b0a85433e350850d0a814126219904910dd433630b883aa1972f8448e50c98aca185c2c150c7905e247a862c53d0fb9430e2e28594a183231c10250bf8a261bfa85ec8cf044d42ee4128942a17319dc23085a4a16f1d0440f50b590a22f2444f50b38cbe2c32858c137038e1aea857c661214920864328820a14f1d4c82a42ada14e0ab2856c3c7066a06b442850ab89da20da854c0b302c1429e00a8013002220b44a150a5905e24727cac39b1f29428e1e38101066942861bb9002a0af415c01a80330e921bda84fc82912dd01b64b380d700d601b48428652a0d300d4018906891db0e8443e88eca13b1b544074bc790be2bba4adc5c31a850ab60098011002a0ab44b7882512fd0ab64af82ad12b62f1c84c8956a13718a441b5099806200cc848c36b06412f1e3489091072a0efc177894d128a009441c8ce31e76213c7048bc91e4a3cf42788bc71e31400e018802f20054246018802f06920d2c1a68953130e178c80142ad92be0054009801112e60ab4848893c855b257c4ad83bf05de25344a28031004a00cc190832306920e3c41d8f9d1e760e0c6e28bc90666189444482ad11290f6e19083db0645425e018802f07be0f6c0a74ef38cce3bca84ac1090b4d424e4b99091802a004c0088f5919c62644847c60b1a69423643e88ed073d)))) (q (q (ReplayFast.packedGroup 6 0x1302881c86110d24406505848d140543fe04388d1044943f66aa846513c62ff43aa8a02984702ac0548c2297430f2c1ab806f21f6062c0c7838d07fa20b415c8ba1063943ee1ab831ea1f30b943ff50f78ea62d322d0c80d0b4143c60cb8c4521c7007c07b50c786420c740ca90c6a1bb0eac1d68074a1970c8418e86f10de6065428190c7854201d2858c2b70cca3b7c2b181ab0b4a145463247998cca21342d2851508d90aa61548798a14b1d045b1509d906e20ec3b683991111425e16583d9012e1f2a849c5c30b21423e282819900e93a5e2b88e968313182441781b1031205ba844c7bf0d0614b2842c5fb1fda214428881a7016605dc15b888f11322bc445b88751dc20584839c2f5101d365e3308d950b0210d42198fed10a23b2c34c81a7056e365a713c6030bf6069c0bd8e26a0d31594407505b8aae174c35b50578b7e16d282ac73d209708c43884c8b8ee2322a465c39507360f2446588888a6314dc34c869b0a6205fc583504593b6006400b801b131540fe42f82e5100d40ee319903ca04f155c43486c0a02700b401586e6a00b1b4c814493b93a6006400d801712753dd62588c44902f02ac053825d102e0962592c40b1ee900460088b249f7f00447df5003802240123cbc0110f2d3fd6008903a9fcf00448134baf80222eba76ac0111da93b060088ec09daf004476b409180220242047c011011d010e008804281270044049404580220112708c0111c21011e0088046936f00444db4d59802235623cec0110f39355e0088d569ba300446e84d538022354a624c01118912f760088bdc96db00445b64b2180222c8203ac01100e91e2e008878a9b53203c41b8dcb081e18943108da89e83140c2294f018cde2132702c4f509b135f60c6816e9a871e9c38c4cf3852609d24b9c01112e525fe1d983e512fd335641483d89603064c0ef49838cc238224bfc18f063d25ee1a682e7061925de286901292e71e9c3d489b7126925ae1b9831e92cf0e244b1c1eb044d257e332869892b710d42168b0092af004402280470e361c7c49a89538f721c4a4a6c5570e7612ea4a3c90515e211b408185a886370d7c18d494583fe0bac188493d86be0d12422c105026d0ab64338ff483031d4c597409b8fc61af2036c7b900d71cf45fc40358bbe2062019c56b005f19bc63540258f521f7200ac61d10750046008835f0559004e33a8850802321144bb802f004a0054009801120aa1d543a1904480631234011402f802a004c008896f20aa004c0088015004a255c019802f12e600c401a83bd0eaa1d0c0118bd5126900d603581df002a0044009893b211224f41568341067e049c414895f006a26442e08d42806b0ba47f2824719a900c60098011002a422449e82ad07a60d0407d812312d6429476f8966805f218401982ad005e0f4c0ea8d7d067d00be00a8011002624ec4228977211224f40128957055a00bc2e985c712ce25ac093856301ae2fec2c2895f05d24274188402f90c2005400880131276422449e802512ae0ab4018802f006a0d0407d8fb512ce035c84290b0806b21840098011002a422449e82ad07a2026c2a586b70c8a18dc036402f8cba2eec1568035005e00441a0833f024e16cc34184b901361aac15d84048067009482b89730026004400a82ad212e0d0407d811b12d6429c76f891d20d22642012c031005e0054009801112c6415438d895b128e260c4b3818112d600cc4b985e7004a254c87981528067260c4b38015002600444ad818112d600c4017803319e607744bd814f01f625144b790a7207d25160098011002a21144bb89571c0a24f42b1894512be0ba459690710da6203a4a2c2ad06370f2c6b540339306259c422897712c610cc00a8013002206044b585630b0a00c4019893b01ae41ca0c0c9631306259c82a871b002a004c008895b128e0ab4018803312fe3c0449d802520e625cc2cd884512ee10cc00a80130022035c0c0858501f615948654025908a25dc219894d128a0054009802500220c6c4b79089127a035c82485890b0a13c4311880920962caa18dc84512ee00c400a8013002200cc31090dd1a1a0c6c06b893c92ff258c4c1896720aa1c6c00a80130022256c4a382ad12fe0d0407d811b127617c4348859b006200cc8398181908a25dc2198957055a0c9c4a6802501ae41242c48585026e13c44048569034606045958fe704022c124bfc84512ee258c4b38433002a004c00883bd10a225fc4b79089127a40fc2b286610b0a25cc06b85cb12a525fe00a8013002225fc415891d1a6b1594687c6170b01260e82a8015002600444ad82ad1c0a24f46878d430b7e25cc4c183bd0796257c4288661123a41a4849896e9307350c2df8973002a00440098f4112c60ab40358341067e048c0ef900312de41a469a891d0c16198465c898310be35f2801c8331ffa0e3c847883a9ffb10041fe87f910d53d0687b82ac9a1f0ab46878ffd1e8203ec84b83409e83343c00a8013002225ac702893d1e82258a7fec5d720053d06807812b0aee255c4228977129a251400a8013004a0044853891d20d225bc811905b1ffa175c4b986651b96169c7cc853710fa20342b7886d114e07fc7a0505b8022004c00a906912de21144bb860b0c6620dc4b987710cca416a852c01100260054853891d21c6431a687c0150026) (q (ReplayFast.packedGroup 6 0x188441b51438ea6207a8a0c4f109d61a8289fcc950f6d44f668a821aa2771b0c3804cb18bb21d5c65851398ece280c39c8cc6a25f0e3c0fe831ca23f1dac4444d158156029c13181f504c13426131826103ea086a683c41f090d33263d887dc96271d5425f489b8eca2c4a270c0cb061e03c44eb4381905e27ba085c3810216279c05680a9113627ac2df86b90cba27fc68384e09847187430d8b0489c313844348a0301520e04056810b13ce226c4f585bf0d72197442687a913f621441de8eeb13b5226e044808b011a226c33791029773263c04e88f49137042c4f384e110ce281c0f385d713a621a45018cb71416263c04e808b0112252c046884d10a22ee43d88d0913de15ac8948b0d112a021c47b83c91f2e3f4c84e44e19a12042c4f38cc90b7e02b405483810d7a0224046868e8703042c4f386330701042e08584e1015a02a40458089011a158c2b289eb1a1627bc2e5867d0d71042e89784e1223e178c50385cb13d632dc50585e113c62d2c89c8577013a252c89d860b0c563454501913d227e276c8a088891136450c4ef83cb1846042c2d484651ad627ea085c12b0152029c03280fb0216053c05780f8a25f138488f85e3140e172c4f5912f228f21448a2c1ab0b4d450e4a5809d160a263c72f8fbb10a219e457851419f2a3e5c4eb89df18470f2c611513f8e5e2d2c4c7809d129635846f08af1160a3e543b78f9713ae20e44ef828d1d8e2d7c4fb513d931e02740458089129602341b0836d13b63ca46b08de11f2a2c1a68accb71416138488f85e30bc2278c2e589eb0aee02b405580a910d237dc32e885118d60ef44fd84031a2a360a89dc4e1223e172c4f58cb7141644ec33b8679227a280c43480ad015602a441b883b0eca0e3c4018d35080544f627085cb13d644e465b8a0b131e02ac04e894b106e20ec148838f20fa222444a8de11f76276c4ef83cb1b6d44ee65b8a0b09c2447c2e589eb2272263c04e894b2276280c83c88371076213442885a7052241f43d881ab160d44ee65b8a0b10d202ac054883b18da214288fc4e1196e282c05480a7011602240468cc910ce281c685911f13de185c2c180cb06ee055a89cccb7141618a441b8cb7141618a4270876d09de280c4348cc90b9632944f551378c5620ea89ac629226710bc2c051318152029c032815702aa030c07c512f89c2022c044808d0cf219d44f58d0b13de172c88f4d259a4a27da896c733103510e683184389a6b0ef45bf44e19a6a138405680a91a161af42cd808d011234243474de18f623782270ccb714160224045808d09c2185c8815129820619e42d350858ede20e414487d89dd70d7c6b54b258a2e3baa4a3c21106451386044808b011a440c2f98381196e282c69a89d30b3615dc05680a90112023434786b910ce21a42f68a03091619bc2b1898f013a252c8648581219a20dc2fd884d01aa2c9427082910f5e1ec43d48b05128d34d689489f713d632dc505898f013a022c044894b011a34d432e867d13de185c2b285830b02213421690849a6b342c4f58cb7141602b4054808b0112023435c85c713c610cc6848d3513dd44a64e98089011602348949103196e282c2b286170b06035c4eb8581084644ae10b86f4a25344a46928a02a2531d940338069196e1f4489487a09a0f38246835129996e282c0458089011a20dc30b9127905627ba892c50d0a2e1f5a7dbc7b115e13b4e2b185a50b4e263c04e894b0d86105c42688510f621ebc0d58af11dc23edc07f8ed295d31cdc57451238e32092438751218dfe1c143658224a23f02b405486b90cfa079c4f5511d8e5a2caa7f2c3210186354a615c3511fca035c615511b83921a6a88cc34704920d027d6cfad0a81445e48a8540a213185c41b4ff3819604f2666c2e705d233344ed41e7a21203ec05480a703ce04147f989d283cf079c4ed51158e7a280a7dbc98f129633a6083832d1f6d079e0f389fb1a1633a48848851077a03ec63a511382ae05540618128986f108c61b88369907116c641884ca21b199465c51098116022404690a7220734244f74ff386ee0552674c0ad0152197433286b913e5079e2cd80ad014e440c7f981e72212278c67489e70ac6169422d84bf0e8e333c5015109815a02ac2328fa30f4e1ea450189ff0ef61d2440041e79a16079a674c6f90b3632c43a3844d140633a43d48fa29fe7166c7f991038df202b4053808d0e361c9c81789e29fe719944f980890116023433789ef0152197405686b90c66279c2b186371416182c33b8679131e02744a58581084633a42c188371076060c2778291160a2bc43da8d8f8e0a0acc42741e793ee440c4f9866513ee440c4f9871f03ce274c88686c31fe61b8c88481fd13e61b0c37c859b0156029c0ff911308ca278c658875514062ff41bb8d8ea227263c04e894b0b4a16ac3818fa30ade15b415a87b3177e21d4888c1ab1131440e8818cc883cf27dc4f9910d1fe61c7c361898f013a022c044894b011a1b7c371828f03ce27bc4138a0b1932123468d87711dd22efc3da8063160a246457881ab0346358c887c5410d3d079e361898f013a252c2b590df214e365440785a5056e040c07f81e7206944360458089011a279c2b185a519d2108c2c086210c1a282c885c82713dd44264eb910781e2164a882c6e310160c42817c4bf205e) (ReplayFast.packedGroup 6 0xcd24b3c0fb020a2d0c4f5449183ce44044e98cdb13b6050c503872914061cb44f1871f13f61c6c05580a703fa326c12e821d18f604144f58cef17e5079e046808b011232c4794810b13e6263c04e894b0922370c5dc896703ce276c61e8a0b1eca324c44a4c3d86be02ac0548c3d10a221341de87a9080a217c5014c3d821627cc0458089011a198488541e78286281c248808d011602246588f2905d2259c361880f021627cc5dc81e713a60d4463e8dc3131e02741df8e0915f60cd471186611b8e31e4578840f1166234c37181a51e2a0e224b3c10b13e6050c50384911772079c4e9808d011602246588f2906a231f46e182e9131e02744fd8c3d13b60efc7048afb066a388c3308dc715e2226445988cf034a259a61ec10b13e6050c50384911772370c046808b011232c479482e903ce274c1a886cd131e02ac053809d00ce252c1af8c5b19221d0c39e81fd0436278c501831121ea07847dd80cd15e52ee608589f30156029c3348c1d1c1221344fd89db0f5e445462d4491811a022c0448cb11e52079c4e9810b13e602ac054809d1296277c4148a0b1b96408c2488083010a19a45e48be71d96307442683bd0c4a27ec3d385150f5e224450188f70e7a0f246638e19107227ac1c78bf307fa1c444f1821d1e6604c463d44918286281c046808b011232c4794810b13e6079c4e983511052282c8118dcb131e02744a58bb9191e1dc40318891160a24644688c3d13b60d7c1e584e11ad60e3c4fd900519262bc40e4866b0d3e21442a08f1f0922123c371870303fe0892649c7b5109e0acc89d4c3d86a2263c04e8c3c991f042c4f98dcb06a2263c04e894b107220dc1c7862509c22c144ed8c3d85ce428c8364bb98286281c046808b011232c4794810b13e60d4450590231b96263c05580a9013a252c3e8876719ba21ac41c8625071e2c14270840313b633348518de115e1222e10082890619138605580a906be0f2c1fe41e783ce222c4ed83770286281c046808b011232c4794834d03ce13844f58bb9015602a40538caf03fa096410e8333066e0ef407d83fd1b4e053a445c4e113d6279c6588143021627cc36680ab0152029c033806506c232d408d814f0b9e032c07c89e3003a10cc10d83410b12324413183bd0c421d644278a0b10be222a5dccccd05ce3a0c4ed44e193ce0234045808919623ca408589f30cca158c7628bbf109a2d2c270832d03560adc1748bb889c3158c08589f30cca0234045808919623ca44c7809d177e213440786c31da642c20f3c08d011602246588f290286281c08589f30d9a02ac053806703ce17142ed89eb13c619947c28e5909c20d241a689db187a323c0f086c70436324412c89fb043a324a61ec56f1e223bf463580c1187a27ea647c4e10692042c4f981e70b8a27ac33285db13c63e14095898f129621b4438888100963cd466b8a0b177e263c05580a9013a0ef479b8c8f07f9335e046808b011232c4794810b13e602744a590231f31138608589f3011a022c0448cb11e52079c2e289eb0cca176c4f18f851cb215dc095837709c2335c4ed4e59821627cc332898f013a252c40682ed05d62efc4268b4b0b4e21d415b911099af042c4f9866519621b3466b808d01160224794898f00ce252c0fe821b061a0c440f081831cb1335e0a18a070156029c648826304b227ec10e90fc89c30ddc046808b011232c47948143140e02ac05480a705ce32bc0fe8259043a0ccc19b83bd01f60ff40a7838f09c132be17380ab0152029c4bd8311071e032c1fe8ce7029d079e046808b011232c47948143140e02a405381e713d632cc65789db05ce0ddc05580a9014e05540ab80fb09c2335c19a510199621b34033871b06ee44f464d4cdb8286281c05580a70e361c7c66d4cb18112022c0468cb71416042c4f991011961332e1468b06996332dc505810b13e620dc41d87710ee60e3c4ff8ecb19620d241ab89db1996042c4f98dc5131e02744a58f9d15f60bbc4448dc7112932c608589f3015602a40458089011a0ff41de885113671984893481786da40e23a8c82910822cca0a1c1430ea2279c68586cd00ca01a440b8cb11366164c8a680f5229f0dec85b514d902e4294658c75113ce170c4f5810b13e619940a189e3011602240468cb110b621945058a0319724406308910299632e9440bc1430ea2279c68586cd015602a4033806500d227ec3618cb1229a27fc880801d003e114c2cb80eb043620b4412881707760d8c2035101a20227ac8a7810b13e602ac054836f178a10128a7c5dd2202022409389eb021602343468d0b015602a4045806700ca01a479480f50b2e114c010841d0436205c1b18bfb080a05bc6668609101e15ac4f74817811608f440b4de985ce37a28a6c1430d9a1d444f38cb11a16019403489b30b2639345f280f49367007c4d951019a1601940348d3d0b86424c74f8be508a634ae00f80f49963216c432910082871d444f38d0b0bb245344fd8d2b14061234505885b168a32c45c88d3d212620740a184a1166934ae4328bd31a5545363a889e722730de44d74751821627cc3a889fb229a282c89c9148a29b1d444fd914b90b62e923a8c75118cf32dc50547518ea21234501886506f202ac0548ded08091d4636180ad01561e9c3d48a0310ca200c40287650e361d4463389e2a293))) (q (q (ReplayFast.packedGroup 6 0x120c2a79088a06b1cc43884d2d8e5a34b280bc71f1471405623b85b493e71d544f95005946e12345204f5385ca35ca795c34f14513b6643490f89da708841014ec183ba1afa749c8a91111396630085fb035242a26dac755100d36b617184069aa7070c35e411f823e023a693c7650a5e1ff2692c5191e550cee1df82ef067534562468a3c9a27019435581db1ba2200a685c22f1899341e05e81609a0b08b412f4cfd8b9216d267ac527014d16b633c8851035616b2679c851109a17ec15b851118c933c62ef8ce786f2208266dca2b05de28a232fc65f0d3132de535876714c932be063816e993729ec395843319f931ce390871d14fd319e0328017200530863618d2697db36d45448617154d196e27e865a970f1464279855c966704642db4a0b845e0cfa503c0650032006c00b896e940712244ffc4bd097e13ec22b49fb837e2c6a4fbc04f04c527ce027826093d70b2404648fb824616da046c06501191f266da88368f8f202447d46558f8e02643e446518ca201c432a48cb873a232a4adc02b12b5279e01f903493c702847a949df92f23a4a4edc78f19e9274e3e0905492ef02944bb494b807e405249ac35f20dd246e2df8fb483e30a140f844e185823b621c0c5211a0d07de0fb8cf28287031c80b410b897a146c26040ad80ca006400b801b126902ae5c380a980ca005c00d8019136d029e0328bec811b0064760408b952a3b7c552406786d23df2032c14313ee01944f180a7140e042c4f98379197a27ac0338f0f19b6280c4fd80898f523262033c14313ee01944f180a7140e34144f38379197a27ac2b1808d011602240338f29021627cc4ef8ba510b63df450589d30c4231a2053c06513c6050c4fb874f014e279c85889fe814f050c4fb806513c61d3c046808b0112019c794810b13e602ac05385770702282c0568a0301520d241a6835104c2276c4e98233226227ec2e787a9129502a608589f30702282c046808b0112246c08589f3028627dc03289e30e9e0e0450580ad1406023404580890152276c66d89fb0f52365488540a9828627dc03289e30e9e0234045808900ce3ca405580a7015207f413186f306ee108c68989d281530234045808900ce3ca4173806513c602ac0548b3306220c344e980cb071e0ddc6cf8ce707f90e0608589f3028627dc03289e30e9e0234045808900ce3ca405580a9014e0e043108765184213844ed82e718ce274c1bb826304c207f410e8311019636b46cf4c67811a022c04480671e52050c4fb80d7197616240fe84230ded277e0a189f700ca278c3a780ab014e022c1308d1504791386046808b0112019c7948ce313be32ac2704c21821627cc310808d011602240338f2919c6277c6558c7296670234045808900ce3ca48758cba93ff01944f18143182e27da056c0ad0156349442f88068ea311342cb406780ce050c4fb806513c61cd43a380890116023408589f313f6280c3d4875093af08741ab89b39bda0cfa3a8cd952205019e0a189f700ce40aa034c3bf1c45019e03380691a4a39643a887a0931f032c18f491b8c1a442a3e6c01d0422354a04ec0cb0b110196858809d028627dc05680ab00ca1d14432880680cb27fc046808b00ca27ec50187a9021627cc044882b1b2a27ba032d00500d2122c3e68451028627dc04e808b00ce023439986f100ca0074416898f04ea20ac3d384d90ec501960a189f70e66342c032891b042244042e18d3d195e207a4c7c10b13e64014034848b0f9a114404e8d0b01120234415868b1936252e64c89ea8f9b42c408589f3013a022c044808d0f9a219442d8a03141614f44ff882b1a3227ba3e6c09d200a022c046894b13fe263c5d287cc931f1074010808b00ce43f43b1494b828627dc05680ab19e1027663389d7196e280c04e885f10522cca04eca0b13fe050c4fb8cb7140630844fd810b13e60e044c7809d011602244a5808d136621343da882b13de184441d869b0522068c29849b3821627cc0458089011a26ca68cc6610c221a62633cd1918cd347606683109a33042c4f98a070702263c04e894b1b963464501853d0eda1dbc397907b1da62224335889519930aa46644d19821627cc1c08765028627dc05680ab01160224046874910021e9c6ca89ef1a3a336c4ed8afb1a314406046802103ea121438a5005a00a050c4fb90b10ddd43f64168274a16327fc72cc14313ee1d943c18e58a0db19942d55005828627dc65b874914053ede08d835b06853d9600e80f49a4b050c6924efd9012160a72cc381141532de72c810b13e614f40458089011a32dc505876d0ede27fc41589ef0cc23b4e08589f320f6263c04e894b1a361a7c4268b0503463eda72cc38118cd36e62e784c09b4f1d1459f4cef960a25da66dc14313ee02ac053873718b5336606b834b061d335e3a68c90999b19a460e4cc781e20dc419043818702277c0a189f7107241c41c789d7196b085c658c36b063932be1be80f4993734f40618b2287030e0441b4c918bba323e1be881e8703042c4f9808b01120234308838098f7219473c4c798b12032c1924c7184560cfa61ec3710bb603c46ef4bb988d240b24b3cdb90b011246173833683cf1b1c0f186e08287022c044808d0286281c6588f2903ce1c6c38f872d19b644044fd89e313b6274c63882e7092232ec4f3896719b2) (ReplayFast.packedGroup 6 0x34e404a8021003a49042295261939e1b9c41c8a65072a28da92fc9cf15ad48e62468ad2a32b148c91c86eb232a20ac69c525990a2213c91787a9246148e629192590942108c6319243232a20ac00c82cb003208dc91c525d90d2200a91ccd3b03fa1c6c91c525b877a2de292cc02108aa114437584f5232b4654921c1c3037618228cac019014e0b0c0fd4523905e148c92184b109661284224882b012e02648ca83d8a377495c2c951958132025c2c991bb0d0e46528ddc5930b6a465600e822b06be0d0c8dd8207232a049a92bc18b02dd490e417852324861bac415809701320f6492ac22b24a60d7c1a18051028205242c9525384560d7c8ddc1fb237609628aec099012e0074415823903f6457413c806f02de18242908525193d490e04b882f01320f64010801d0846114c038807309ea05bc304882b22ba09e469d871b045607ec0fe923898630ba4618522b947630c4534452380420ef492184c90a42135428c852308a212c42da922b07db1adc1f686b8a48f2a442b18aa0a48b158c54f5243905e490c04b809907b20ef492292470d0e19fc415922aa4a3465c927c3570639493652f856314b9491e92380970042007441586090caa05bc0388451094212bc296524b80420074304816f00e21144924c4b1094216d2923c6eb013200844158735047211440fd807304f14916417924300421d1c2288097003a4902912d2251515490e417809718c600740108457248301c40b7923f877a48f65bc860887c70f9c1f18802a47734ec91cc6e3158548de7e08ad2a46b2a943328abea46748c42469227a44e2a6a918cab70cca2a72917caa10cca2aea916cacd08ca29fa69dcd3b158548ae54f8bbf157148a655186651579489e3328ab4a44b188455a5223863a0c8c1b880f6a443452455d521f8dbe2b0a80dc4e91e313ad680d880f078a3ad290ecaf50665486e3b88291160d00c60188926a4332b4430b8aaaa42f1194249521580e201cc1dd4ec190d23b02909c71f2275484610b920f86d60c927f7c8691fdd483627d85010d81482e3b386e0a4130b64903c3d108094816172873d04c1480e65285810aca2a5a900c43d097647fe2798420a33301d48cb9198a3fb082468251fb8a02465a600c557180147e63a49158a3ef174c8f351f585ee203a8f9c73704162c7a8f8c42319f547be1098324a3db220c02551eb8b8a441a861c0f12185393e39b871082b7056c72751e998c612ea3bcc063125e1de28f3c7352201479619e8718a3c7172c2db51e18b8244028efc11b06c20d128eec5c12029476e2ca89c701e9476616c8258a3af08cc59d51d5822e0d128e9c481008d47464f58714a39f1cdc38a51cd82460f4c1a351b789060f4c1e891b6a3971b04341855aa3930d7c5c951c784660d7c8e2c73d238727ec77551c1857a200a8dfc18f03bd46f6401876510dd46ee16f8278a3730f4c053835707a2319c1a151b7803246aa8dac33d23621c628d9c7c50f86319a8d8c7bf0f82319a8d7c8c7111946b61ac8d6aa35712042418017008d46a600d80170032264a8d3c4c70a5a13ec21050d1892e434424d51a586b2282a8d1c075089e16428d0c071031e156c35c519f8e2208ec055519d8bae44542c950c78432431c37a519b8e7a40fa8ccc0ed063d1fe63fc87ed0545465e1d883af00e946560778074a32721945e9519186b2431a8c7c22b0089197e306865ea31b08ec19f518b953a2a6c2468e5aa3131cfc872518784161bca8c2c6471ba1460e104831c9ceb1c4473a8714a303084437a4fd3872a0ba47928ce298473eec6118fd322ff1ebc339884c9fa70f0c7cb8fd3112a4272611cfbb1f2e21445e48675112a2bc4611909ca2fb1874583517b84de00628bcc3a7074a01d28bbc735015545d61e5833ea11f11943378a7498cb213c5e48c6480cb019484750c780ca431a865c0652195004603280109f7f01947df500380ca400a3cbc0650f2d3fd60328ff49fcf01947f34baf80ca2eba76ac0651da93b5e0328ed68033019400c401780ca005a00dc065003535660328d588f3b01943ce4d5d80ca35726abc0651aad37460328dd0989301946244bdd80ca2f725b6c06516d92c860328b2080a301940284b1b80ca2c6a03ac06500e91e2e032878aa2e70a4484651718ace15a457a516f8e3e08045948291061945b639d87bf08f21c4a8b5d0df156545a6032808d002e006c00c80470e25459e361871f0dbd4596032863f0c7601d28b1c3210412010a8b0c1912071457e14e821a9e2f019400d8f16a2bb149c2958c9ea2b701946ac87a0a2b3019410b90caa2af218c5e950dd80ca43728aac2a1053e0c928a9cedf0cca158c3108c99106e16042c1869b1a36214441d84ef025a0adc1488f0aa2a319942b186211932372c34d8c691d9621440d182b713c545362da85bd0b9e049204dc7e1013527ee03283430e2a27ec38851438b6e44f60618124a263007c00e845700e6086a893c5930b2e174c229511580ca190c3238074a223019400c80170036247a885c8a31155440e1618274a20301942268eff0dde1bcc4e38505053e01d2802c379216e28e487e8a3d103a2f6c42d9004a1fb0de48a150eb8a42107c26c4b3b8e862cea858c121068d42a61058e14a113007c0934d979b2a18342b287a91b2d32be0dc8caea0df1aec3f986b8a0ab)) (q (ReplayFast.packedGroup 6 0x3e3c22986090e7a09247f88ad714a64b642e28a69153e30ec55c52d982b2363417284df25a248541fe834907c64b62968d2d11819092638d8d3b0c12056403985931376031404a81b1011e09e456186e303fa07ec1248ffd25a30e3c9688a52a5b3294c53482ef077e35a457d8e77215a3cec5e483991b8e00ec58352d78eaa115296ac6090d7206c44dd52d38eaa4b367c784530c1201c496652d19ad229a2967c609259b32bc88c52cb802e05ba0a0c82f02810b0e16182bd05454b265478ca5153d4b1e527834d146d4b163a4875508a54aee3328ab8a5732a945208a591bd2289a957c1bf18cd050641581409eeb162c7ba523b99c648ea13eca6d19c628fa0a0c1410c0a09f2943c63900e90f6e54a8563154909f613e8141255e007c22392b90dd614041ed8737104e182c1de928687b74aec1ed52c386460c741ad80f6a583338c51d43db87b6465c07b92bf86da0c7295ec83b14de2a5456e8a41144e0ba484352bb832e066419152af84fa050495792b90c7a18cc2c5858f089a1bac30583bd0e6e4aec95884870b6a4962958c09725614aee86b9286a5731d2413e52b79476338c53452b594be041450852b3a32e4842957c27d02821d3c62252a994ba49342c0528da32e0c72943d28d109e28ec6719286a52b0d6c190427d905609f291dcabf154a30ec52c51c1837e06ec064808e84fb0504302827c9fd3465c18f47f98596470213ec27d02824aa431e860b0ea64a9a13ec1410a023f2c954858b0b6a18cc1de827d0ff21d0c92c47f98eaa09f60a085011f964aa42c585b50e36108c31e86330ff245943058453004209f47f485610ff61cf491d81fd05460e3c41d8ad69fd309f41de88510c163fa49178a9f0cca2afc91fccdd15693fa61de82e316fe1cf438d875924763fa40fe92948ff305049548633013248fc2808fcb22ca18f4305842305860b1c16592af0ff1498e55c8665153d1fe638d92a71fd22b0c1f092630ff14ac604c83d8a4db006c00c926ca55f1c6469d52a9904e4aa2956c85b16894aae42d8e9ea553050428084590c162b5c3aa92a4a54f2b5c952d25f106d4a8e54a8ca515494a863aa8458a53f20dc56b41419056050294ed0dd064549ae5638add24d62b3a94bca4f069e28720a0c141252e0ef439b929b909e4a6656587a915a54a5e3a4814080230d5c008831ca52b0f8415152938c422a3a948c7cb01514a3e27a841d08a14a36568928b97aa2b6a944c84f147630c4943ca670f5229aa93ecc3114d149e608d8121008617c420d85b49ff732bc3044b49a32e0c8a291ca6d147e0ba41c243e59fca0d0a1f1cf0912a106365a4895c828320bc41383e51ff6148c0a083e30319496e2ea925790ce46d61bc881c87c7496c1f143ed8e8248da1f1c3d11ff60f8c1568b3907da12c42eb8f8f0c121ad48e4875887db3fec4dd8d390a320fb259cc5bf24fd0f8e1e88ffb077a0f8c92c927f0962170c3ac43e387a23fec1de8b390c1208cc8e48c67018e024c20d83e296731d0c7c749bba4fa18221f1cb7f0e3105067fd8141031b49e41ec414182823fec29183d113760f940a083d110d23fec1de84230e36416c7c7860907ce3f1c2eb8051031a0b941af884f24761e9c0fe880304b2153c046418d90d2063435e818907d2005c3df925c831b1f9c2a780a882830f947fd8523236a0f6404c82cb058e0af40c6923f07c62ce47fd83d901321a3439e85930282128421f8b35018602420a0c2bd058e0264211871b184a16e489e814124ad4a161a68a52a36b0f9429183bd16f246d2941c86516894a0600d80171c2146d63a98ffb077a108c38d91b50e7a4a042c984b10bde48ec7c7836103fa18240ac832114d22b5c6188a3aa5030f9c30487551f1d46d61e884230e363a448da927f0962163402882e506be34ec1de923b03fa096410e808d067a16f4190845b08fa011c38180c914ce2b4451c8159186149fe2db85b518ce048423e8046a36b46ac8da85bca4e71284939527d87ce164a93cd25b03193fee04b8ffa831b026404a8d390c12063469c860907ce3af493a927914d149ee8388a3ea4f3273c93bd071147549d61b5831f071e12ca939c41b09091ad60638126831b0f9404a83e70b2612c415e82c7059602642bb84230e3617cc59c869124ba21a427d86b508a6007c20d816f0e3205d40c68b771a763fc4561923b0dbe00ac1478ad70ee229a451d8f1919c52ce625883bd08461c6c91f83e30e7a214491d81fd04b2012402885c5246229f459c8a9ea4e328ec5348ad7139e41c2937c371063d48fe25784fb0ab10f9641783e4937719fc9374607802e008a1f2c3e524ca46ec631923f0376181c93389bb0a5a1d543a186549377006c00b89bb08ad48fe631923ea4df006c936c017128549a642f8802a4af48ec91ec1fd04b10f9e062925687cb0f943ab83e68967273c41c43e7812a318c1de923c87cb46ec16382cb0e320af493283bd08461c6c9348759096212cc91d81fd04b20f9c1f286c124b23644428526b891a2b62934c095077a318c3aa923da47a499e22a8459003e26ea932c4af09f61162931c1fd0dc549060c486b8a377128420d84548a4720bc2915195841a0a8a291c5231ff6006416180a7232a1bac0fd4ffb838606ec7fd51959056465404a9241096200742918d3924b646ec30452418a46) (ReplayFast.packedGroup 6 0x49565698089157137de4348df69adf35bc5484455905e1152191c3a3102d0536191814d063949166498b0688ab209c008874108a9382e965812688ab00443a984549c0f02647034455a60e004422a92d502824b747c7845300e2140492a92151c16170c7fdc82b2465382e1bc85931056382c91992451ff61a243438031090e0b642dc813f07f948ce56b8ad3246648da92acf8f08a601c4280837324aa163440985dd2122093c2028e171b1a182292ac593220e20ac974925523172b5c569918b1c1e48c4332848d15694c360488093011e00c2984c48d14c94c1e008925b08a94bae2ea904ea5bb1d5c008445580224b543ab8454a5ab1d3400852918f521c12922cf4b248a182292acffb248b1a24343913d090e16e24ddc55b012e14744dd4ffb9ff616da91dd245151d3dd607a8a8c9de74bdc5524d6f95b6188455d40f5a5aa2b42008c82701ea1cdc07a8749002133fe4158a68988b3bcc298401180223dd4280860b01ea0504211871b0e9e311431f858f22ca18cc13f886b19fe0b7c91d838f107629bc4e68a0915a22b6c55f8a830f5232e429e86690cd61f747dd8d6ea47709541ff837703be385c04b8c33090e16ea67fc86b05be4acc67f8cab107616bc1ff925506be297c91d8a30a4ab4c1c1ca930899ff2b445528adb157e33fc5414011904e03d43a48010a4a7175c8834011905603d40088d38a497149c243515d869a28ea7a6d19719613b5e06583229a731cdc939414995f6294a008d319105603d437581410022052469c932506be270c9898f4d24a934e637581411dae0484021915d1a724a4470a82370b6616c44dd924a9daf4b7476b834682931cd49759248802320ac07a86eb02821c6c9908737264a113c1af80112652382c2c9930d10d617bc0a38113029248249299312a61b108c2f98ad515ae28ec5349071072a4c343b78ad2a653050488c530d8aee1a442eb8ff115ae28ec41d883909e229a4986932786a22882986c3e3261905be69c816f173e1822992d28f08a201c494c884d259f19749675323818e010a990c74f01e94c6607a874926314c7e9189288a63b29bc531862114b94c6e43481b0a63320ac04b8d39259603d40a08737262f446493952cb83824b2a98aca4d0cca2922965c1b90c1106c634081b10c113ff6965884c836306c435e42559ffa095420153138086011449e531194c6199452f530f85320eea986cf3d1e314c2e1c181a702c54c2652d8a6319fe299a983ca2d146a33fc51c428b8fba0a2c3eb4f1b870e3c6c1c2530594be4bdc671530388ca1c12980cb4712a94bfe12383fc896312c425786b8a5fb2b5c54f8ab9130e2a3a97dca8d150a31ac53852f99c8627c297bca990c422a1297ac3ff08060ddc6c640f5904e03d2979c6e30dbe1dac978d1af04054bbe2c281850b0126de1778a56846f02a411b89b6a5db030c02140f5905603d296ac621156d4b4e1a68351141d4b365328afb149d4b2e94487a914aa4a7e7048a6aa513299c7048a508063005c50380ad003200c293ac22903f5463e52a8a3d069a0c3a35acaa5152a29045d58a268b5f29ac6718a3c82db05b404743f98ece41c20b7c5af045e0cfc1a383650d6903d607a925f028205bc305929e82df0fe40b7918f0962164c705874324e74a64930d2d7109d4906109831ca31f1a442bb84230be6114c27d918f0b1a137c92f871b1fe22b5c93a8837107249840c3802b051a3c628c7c7591f1e4b5432e86810cfe19f49489273200708c4133ccc10e3105be1fc816f096212843a184490b26463c2da8b350d121a1c97080c3200608a4626913d01de01d4103826703f5463e92c8a69077e382c52892d922a7293c2468a549c17446462680c3231d05be0b782798cba1d644288eeb25ad05be22980710eb23e3c43583f9259a182465791530b1a05bc534827924be2a7c7058665157e41d68388a3484f349d456b416f80e232bc03987590b7a1c2c38484831d7a49d490a924102de00740b6801704f641d20b7c16f23a6025413c81faa483093c12883fea2a718242c989bb0b6e031404b809524e6023c3e5822d0e310fe622a87430962115c03891bb18c6454c97587430caa34ec25891bb18c6499492f84230e364b4c35c852d0c1249040ea83f907ea4b2c0ac8caf018a24d418f92890dbe2b22944d2d72511454e8a992eb8cba48da910cad724be3f0491052e9a2320d6419f82450456011406190d6a2a716d4304925915ae29a465783bf078644644ac89d9133a2924523915314994b9e32e8e0e81eb20ac07a52e583aa409a971c395070d4b862dc80c31c214b7e5528ad118d62a0a66dcd3f19b508d61a0833f008608d463340f5904e03d2605c3bf148d03d63aa80f48493319c1a040f5849203d432e814108a601cc707867d0cfe1a0432e911918ce0b6c117833f06ca302c00e827b19820b3296ec23b068d16be00b9003011a0d1a07ac24902821d5432e842308a6115403884df0e7a383c38d865d25b64464741865d25b616bc30280f50b254b6e69d8ff110a22b0c37186df00560a3c56b89c114d22a7c5658ab91dd2346c72f40f58d0e1a2424385b90242400c8d280f4a5b329bc1df8a588493092428092c484930504124886925a6114c96684fb05ca49745bf92d794a60efc53452d3896212bc35b42498eaa4b4c96b84230e36))))) (q (q (q (ReplayFast.packedGroup 6 0x29f456591990c6601442c885bf153e1194602821d06d60962922c65d10d2497435b87a70b7e2d6c54f4c79957219a43359338971720ac8638ac3218e20ac3aa871b0be620bc56b8d3b0fa22a3c96b8d3b151e4b4417c8c7926962ae4334866b1f3a45245c589fd13822b2c3b9924498f31a445478d3b14fa447443781fd051e31e296bd3510c4229f451d886f20464d5263cc2f91a7631e454792d710de29f296bc62b25a220d44fe897d159629f45348889111a4b5c6498b2b1152231c78a820305ea0e0a63cccab14fa2a3c1b5843318f14d563b8883513fa25f453e8a8f086618ac6158b0526a7220c48a804b21a14d4641d8a7d151e28ec5958433061616229a7d02311114d2e52d8a5d263a299c6a5934b10754d361049222a6971dc452d8a5d12ba27742198589030645ca9a4c86916ed09ae103826b05454d1e025849aa68b0ddc0ee8406a68721a40ea8b76a683372c922533f932218844a7523da47a4472650c063160a2464650533d8f6611a437f4ca195e21504650533b86ae0cfa8cac26b23294ce66e58b06a66f3e7472f533592261502999c7bd05ba0f346898402a66319a43358621112a3c2c41d891302fe4cbe2a086a0a65b05fc350423586ae11dc23991b9138608d2995c4f10dbd4ca63b286e0a1571dc48559166a64b00fc01e8702a5af1b0c9688c9316aa212c0d7913b0dfe00f428992d7113d4c6e2778836a26f0e7489b53178c4a1dc441b4cbf80c62c1448c8af10a82068c34f463d8ba618f2008c71b084632fc00852ff905229a296dd1490c42346c798917310754b5e33c8af1160a4b56315907d10754b4621a87710dbd4b3e289859d082a11aa95ec86918030774600485d90ba2122954c5570b8e1ada951c82f14d14a864808436a52718cc82d510f9232443a943c0fb027549de2398046a18f209c417882b23161d2493b836b042e431c37a8321063a1e84032819509f249cc417882b253648dc1de92cea4ef1d248c58827105e20ac9398a6925360ef462682450dea1d9493b8ad68ff721a41ab85550ff6153c8cb91b907fd49f68dc8340a18f01cc863527981d6165a938ca6b15f62952933c62b0c5222227f3c2171fce1bd2931c1130085373e0768324913741c444d8b2c964f11945938dcea4c34a640a45249945a0d34522522b945e0d345234ffb81e63fea2a1c87f1232150a910c39505d20e0a2a1c4970932139c2a151998c66494a8c5c6e90021448e5348395147543c616e82cca08f2a0c2328aa49ff745942cb4fcb88e6108278bc60b1075311635b83f50d712df61b691989377005c78b46eb8ac6225a358c635250d1abe2e58ec089630f34258463d8c66164213cc5910b2e03c42f7416f9696277a0a0c827002205bc305882b0e6e1cf49534011904e00440a0816f0a02116413c860b084620ac924863d002205bc2808141254118f692f8837254505063a68827105e4b54220841b00421bac008827902de14043058141084620ac3a4863d25464aa49399251258118f62de85b50c7a49e4939463d8a02182c31c86b10d5e172c03a90f105be4acc201838f25790fb63598402802300440b786330c7a09e428089bb07da3f2c8108ffa93771d4c00846058d862d6a008c16f0b1609e4280801107da3f2c2da4455808e010c2dd401182de18cc31e860b08461c6c1f6882b105e004421f8ad7106e2b0c3b8926325b50fb6223845484f318140b7c14108aa007c20e841b02de20ac41382790c1220bc3a983ed13761d343ab926725962df43a09119231526ee0c490470e9a49921f6c753083a20bc00f81890836111c21f9021088631142ea89bb0d7109e613c882b02de19741f6503b8a561f2a705ca4d0c42291a6bed293157131163a0923289630b7420142798ea605ba12ac9fd1e3105be22a8141084605bc415882704f212c412a843f24924bf212ac41d104e12c4415801f0312311492f886b04aa34e66c18ad6988b12c44138021105620bc20d8423088e4bf42de92791a7112c600f841d031212c420e8609104e20ac417801f083631146be8097012a1f2c3ac8719048a448c92f8ad710720e3c18e92709afb209c3ac83e724ce40ec2c985d71c16446493087a70e32448c122832124e1311620e882b105e007c39b8609031231149659316988b35f4939835f25fe313213cc45502de050413c8755083a20ac417801f08361d24413860902b2062462292cb22322b5c96b92d119b648aa622cd7d07ce499c2c98c450b7a1714092900385ca0d7c1fe4c458bde0b94669427982de115400f841d031220ac4178141188a4c6c27d8609104e4b2c88c815904f2465c51d8ad725ae49f2622c609105e06246be827990d2100c3fd86bc82df209c4178455028220ac622932502de09e421f8743105619749108a8e82df197433f867d0d02400c3a1882b253205bc70750038d0219fc00d93250cba106c8018758a64b20ac32e8737246d4c864159236988b1d549928455105e1d240a0873d0e3620ac32e8c450d0e1a24990801a988b108c32e8b7925b62b5c622883b09e220e2992c455105e050433f8681003620ac32e93219a16383a98cc105092124c63db89311f314c1e11782cca50b4a1451d52e98a3a14ac40152dd95422a4452a90411445311669d8ff11586213436f86e3056e1dcc41a802b13822a7c53e8c451571) (q (ReplayFast.packedGroup 6 0x4dce246935d1a9629fa91ccebd10562b0c415937324714de65509247245a288c6408a54a5b7005c96d4c8583fa3212984d30914d539562f18e54a6ef0c740fe8b2aa6eb07d402253738ea600429b8c01f0249302e6058a5ca6df0a5c14e8402a6db0854151536b842e435a995c4ed26554da651b86c314711d863b081fa9e3b1b24365887113ce3c742d2536786d63f9a0aac1b5037e0552821c0170032410c4935363821231fa7f4c36b1fd14d061b5831ea6630b7c1fe51119e520e5488852f38ade199c57a4f4d93f23d344f052db8032006c493432f8e060cbc40752419afa2b5a8aac1db0d7944ee1bb8404a18f0dc40ab82530649417e08a8042854f1eb489d82a70fb13e263b48889128a0c4475186dd0b0936a63d687d51f122bc2677c7690fd932fe3618b2912b61b7a4d9ca2b06a2284249ec2c103f208f214cc29d0532096231ec0ef1f8d0046413801083b317841b880ed03b2377a17fc83905fe36a2214c62119b906c68aa9164802306c4863863d00222b1456087a90852214e913884c8853431c00881b1158a2b043d4863d0eb22134427865d077a10a42e08cee88532b2455a8a8b229220ac4e74011a18e06c438d8759091649ac31e80110852214c24689b32641214e5689235199d150649e8852885328044c089c515b62b3455d922f15421b0c8558d1b1f224cf46498cbe802306c431e90c724d61d642a0871b0b360044214905f091626cc36187a9091a2afc5138a410cd219ac1a89213133628244e6884f056624f444c8885120e013423592cf0272102c40783030dc5150686381b10eb249ac31e80110852150482fd241091a4d8a2a0c5cf091619747478541139a28245688abf1482296436187a90cd219ac173921304462264483899b259e203a2a0c48d156e28e452886690cd633743128627204637844ef4429957628f45668adb0e364c844e28981140219a433590ab20464d02008c36b085200442a0905f2483333c568505f8b821d9c66e860b0b26164441c80f308920e3c75dd24100e915060088ccf26c10046245871b140226044e28adb159a2aec3618011144642ac68d8f91192630746504011959a1b0c4e2898114020be4855801125b6430c548442989161c6c9988541085226ce5688ab70ece19a43358cdd0d26189431387df0fae20e4155828913bd10a61b582f90b36122c38d86c30f5212344c489cd14122afc51386690cd6004475d899b17fa08744d98a5915f610a45378a950b820eac8b2859088531b0c6cd82230852226402e890725e610b42354541940226044e28adb159a2aec51186c30cd219ac8558f911926225448988890a82189c82f5331a3f64cc49b05365891a2aea998c5cf0cba3a3c24593310f5212349b253318e362b3455d8c93266147ee861935123f6205a998cacd0d862b6c4e28981140204ac38d90ab0022430c9ae8f91266118f631e90c71ed533be67785b508e60d7c4e18c71261933be41792cc8c7b06c431e8cef26c72b344158fc099df2b44566876712f226f44fc871b106e20e49b181870fb21f5c4278289055213a4677536390564a6231ec1b126c618f46c9cccf15b524f61de821d01f60cc449e8a588c7b06c486387590c7a364a87fc22923b1364e0d8935d26c62b6c3d48a09139a262436190c70eb2266c5fe845b0a26364c9ad85630cf2119c9b3884f101e0acc0f690fea6cf435457a536594b22bec4178a6e8c7b1b0c31e5363836212347b34c7f869a31fa139c27303f54d865668ac115a22a3407a8cdca6bf063c0c8831ea6bb2a442468a94a6b72a842468aa4a6b302dc06e4d0b87a2342a31ec0110c794d5e42f8849080e075c5ee5355875e49029a8c5db220d4d2e03a821324a14d1e0ed9348a3eb3a8c8fa886ca673116c60241b7838606da689c2dd0f7a344a99bc79525eb0ed442450258036409296bd179079a100a753cea7101d491600e80f6a3330dac1098258a0b3220c9a341b1904e06c27fdc35f1f3731c44e1931299bf298c1748a3496ab29cc3328a7691a7029405086a08ff71b8c2778776836320ac56a882b218e2b0c4158ad710562b2c38d90c7036220ac4178d3b183a42ac5aa8f91264a213442882e50f4e29a41df89fd11a61fdc72f8a5314762ae41cc886910721fec66f4f918ee61b8414688389e9b029404f89e908ca1262643c4651c31234e17483952156338c4a188511e6e397c469818502f60c4c0ff8f1a98f3322c404913497170c0c2c247f792864cda3f8c62b1f351fbe172836b10d2465c1ff41b183623be23f6c5890b02036464341b1a18e20ac561882b15ae2e2c41590c703610eae1d59240836334ec32e871b00221fdc3b287ed0fe21fbc41c8837071e182c63c87a309f21824417859707ce06ec0d892f498f31d9441c86e103fa31e4417912298f301cc7a647f7802217cc41790590fee1d54534894305ca31e23fbd1651ff601d4534894305ca1fda4a1c7731f211fde2cb92790cba1d5438d91990412094418c8943099a141c0c487f7080d416638d8755002220bc2f9827f05c24b5c63cc71b13fa27044be8acb14fa29a451d90ab192631e4671860b05d20e54855897d13fa15dc38d8691248a3c643fb8f3d02f60d241a8838514420ef482c52d784fe084c8ccc9fd138225f45658a692156324c8cc8ab90cd219ac7ce8b06a333) (ReplayFast.packedGroup 6 0x4e7e364939e9f9f175c7e754398e461c9c53f53d988b6123c9ec4ddd85be3772170c2e10426098a653c52f194d083e10786f0a86f1c7c3938a78a86b03c4192543385c2098c14f8800a8630dc48ac530f88024c3c202542f8e5e29e2395c72b158d50b656d8729159150ae16f83fd04820a8a374c6e9028141d683a8a6299a7074c669542984621c4a0d8c5dd220e03c41ba81b10bba0dd45738141103d2f2e2ec8bca979b17645e6504b8f8a412aa13c23306ce470aa12c8591031388e5358e2314a9508e54f92411945315662a8018a843149c295870e858b0b041628710a82f2a3ca0b8ac2a83f1c34400538fa71e28eaa0ecb1d014e2c6c388541b808a011c38a4af788fe2bda9fbd25f151e4fdc55c5419803600649f854179d8e29f2a09ca8b1536489c7b14b1d8e2a27ac38745258e82121458e94128a431494290870ea82b1c442948714a8271214022871496eb319c5ba5411a806289a9b9c4cd0a0d36ce43187531b664dcc028540f853e086aa06ca6514ce29ac2468a6ea8170b5496b54098bc638fa5bac36716ea029c1a0540780a2098aa02d4010dde13e403a535ba6b62a7266cc2e719b1500e50f8a23091a2872a00c6f3053e1bba8a9d15314a14ffe1be8bdaa7fb2e1c21053fb86f232f268aca391482345451b53f981ae0c4a9fbd14915ad1c1e3838acaa7eb25f44e089fd160d4fce4ba89b913ea2c1a9f8c047008616f29f7ca4114b20b9c5208a59144e4fb61a58cba9b0f0de44328d86a7ab046c1b493d51d014fae16d93e9845e09829f1cad115921b0c9f153e78ea64e4a9f2c12318cd4f8e3908b2aa7c30b6c13053df81ae04f22aec4bf097a13ec2ae53dd8e9a0dcc92a53db86ce36129ecd2870b79282e1ea8a0aa7af035c09c4c418236310222cc50308b14f56053834280cf20444178066a7a7349c7ba8ca2a7a34dfc64c53cf9e1e294a9e6c2f310e94f2e038806f0f414f2603782191641431637a81410de11c9639290c4a78f20b456953c5820e12429e1c423092d4f063a28f5aa77f072c34d4c8f8bca1d5c647535ba6b62a6a8a9d15314b14ef66e8925ca77719747048a46a7731d943a6902aa76f1d345b153b586e64ece3a69158a76320ac2594c378c4230dc4c353af8e9e45629d6ca9b149e30ec55a53ab8ea62cfa9d4c86905ba1dec3de87fea74f219c2ef8bcc9cf31d4c73c53a58ea64de26d9c3791b6643f26a6c8051a9a1ffa9d1c37b0bca208249fc0170036006449f4cbf961632fa9d0c4ff0ab94e7e2b6880e9df30b7c10a89f69bd717842ab8dea80cf019c77c4c158aa630529cec0d90c46160a9cdc0d90b0542763b5820116510bfe01582fe9e3b202478e4ba19f2e4272593c727164d18163908604875b0eb45d0521d866a0424083921c9e63390c7984f898ed63e22650ce43194114c67218530a7331cac3024db390d236ca3e3c03f0f8d35b68098d6ca56f0d5c95b42a78e3a0a9a461c02b118500c600d8030a343065c8d050438e3e324a10fc6cb043d344e00d90428d5b1ab468951f3804247ca905c729241518f62eb863ca3330b7c8cc52e385d24b8a904c35f24113a662e58e98a2b714148ad4ed584763b5299bc85f266d38161ab8be2883b10747024065854201924fbc37713ed087e3d6821f0e014e5e361880ea72b02cc78d4067904e019a739d2471542288c9178e72a70f13e43cf5305900e37bc2ac418b8866296a033c067031648e45ce418b86f2062a95bc217249e0fcc13152558422085c6f3c26304be0b6411e418ba472062c8ac882b15ae20ac7828ab90c424ada033d23900ce379c865c86717193dc69908ad09bcf3dc46f3882b2532326455c4f7d842e493a644c56f1911084610890ca80cf3af491c8f7d169a219c03393051461019e91c818b1efa2d344338f0f270e019c92a8f75156e2b349189389997229ea92ac82b24a94e1e91c818b1efa2d344338f0f270e28d47738c98a70f48e47be8b4d10ce4e1c52e931d249a31a45085387a4723df45a68867270320ac6be8ce29efb062c7be936590ce380a7becde7105629a454f929919322bec5264de79bce062a59ec1fd0649214e1be8f7c831748e40c58b9d10a62b2454a8ad1031648e45528867006a2a0c3908b3d270d214e0c59239173a214c0c5923910ce4d945608b4d27122b1201ac86700694d969b28f68a6f3219c9b9c5e31cf14d960c5886724722d340c5886710a648e49b2937310460dec9c49378a6e7178c9c053658316219c91c80349a4f349c546485386f2214a9aec807100a1e043e74db385ca098413181f522be086c203829f1b65214e0c5923910c6206a0c5c3790316214c90bcabf156a4d9455b485390a6062c9b049bf937e16ba429d21710a54c8691a8d92a42f062c91c881f0b9a4dca429c18b242e4dfc4295217a6b619949904d27a6ba2a2a0c5c37903152cf636184330e42181490b86df0f4e349a0c5d23916790316062818b01ed4e4e2e88c8e962b203458a831ea723141427e88069a5f119429e8d2ea71f035c5105239904e48e29c6c29f06394e2e5478a9f1dbe2ae291cd2391ed14dce4159372a71312349bf92cca70f2b245418aa5270618129b9d25f15ae4dcc5615385858e08f29c1c7a915b54e062469378a6ff1ea4562537d8a0a1e929bdc6330baa1642303c0190c0d48e6008874d2471))) (q (q (ReplayFast.packedGroup 6 0x1f22250d08b2142116c5598bed130e362435044899a4e4d6c7128ec4822304a43ab874f0eaa051c06380fb06ee013c04b8111037e074c6ef80ed028a01cc28f845b09421294244841f140619446ab88439a4e422c9ad4651a47219441d988430801280e0df8145038203ec35c92cb0a0e280c414878b29273894707451f837e0514065851f25da10f48ff84b88a3f06fc0a281c10e9e1d5407d8021187a4bf428f84b9170e13f496593e918864d3654290a1150d310ea4794990b05147e61e802101f6318c62192cb0a3e4d32a47c5650ac62a5a9f4cabb157e2ad45f68cdca5fb154425c8c430d7130f610483b32445280e43584010a3f0e3c97e4129828e031c1bb804f0252025c08c811703a6495461e851f0042280a28fc129018e0ddc0e98ddf25da013c0a380ed0a3e12f420f8097023240bc08b8de7042601d427e92cb037e0c642a88c0d187a495407d949b23df20a443bce2507f720947074129828e031c07d8377009e04a46ef91ef294207740eb83fb18ce11dc238851b2926130400e811317c6379c11e821304c201d4172844929350fee06391ef028e0ddc02782d913ee0984104822f291e045423985b327e104a60a380c706ee013c07880e301da04fc1fd92ed0a3e12f4238847318ce04a416c93e887f70084104821107f60064a49847713fd147e976843d232e01d416f9496828f031c1bb804f0e860afc0a38c6708f247bc25f80e30a3e2fe45f98128828f1d0c1bb804f23fa031c08881bf03a6023c6ef847501da12fc25e84fb028b465c9988074818f0ddc02788770e8647f40638097295252ac8cb40c7809e0ddc43b8743057e05140a385cf0bb617842f28c6708f2031c8cb94ad294e0c92a56d1970e860afc63384792566316c094801f17c6115c20384bb0a9a21aa063c8770e86013c06394a4a9570444a43808ea953051443b874306ee013c8fe8147064a52546338111037e023c1fe8475294f08fc38a54a588f246c62a284ba818f051443b92b30e860ddc02791fd028e173c2ed85e10bca10f428185010086522408980c717c60c7c6318743071e0e8ca52826104620f64202886b23623872a52c0fb05b24bf463394210c114ace959844b19f5528e5578abb21422a82a4fcaa9156a428454d52fda5fa2a9455f90a115654bf65f6883a90ef013c1bb81452942173c2ed85e101f621dc97e8325071e0ecca4f54a1a6d61d3c92a549f9a4e485c84c808aa5fb0ddc07d85e1028a176c2e78877042e2f8ca4d4877828e0ddc02782e50eaa27cc4fb81f5292e465c10482170b9e176c0a285e101f64bf4021949f087a21dca4d549f828a52761bb8be290ef013c3aa855310ee12ea97ec2170b9e176c0a285e101f60ddc027811317c6526c3aa855310ee4bf2a4dd35b1a4e3b7c90b52fd8412085c25d84230a062f8c97e82e510020984164823ca5fb4d6c693921725fa3294415949997da18345595497a92a09841fe833d0479525604c809505b2098405383fca3df0ddc0278ddf097e12f40eb84fb1aa3465c8f7807490ef0ddc0278d51022a11dc2398119008621dc6334d5186ee013ca4a826113ee07d4a478d51022608bc63384712925523e11e8099012a523aa4ac45b01f60b941bb8be328624d6c8458d27102e0fc461e5493808604a4a48c2090456097aa47c489003e04a2a46cbed15ad522e0df83d8a91304440e98d9ea90f11d490054859ad608cc4fd4d1d86a20bb468e51618e6a1bba1bac51f0a561afa0abc0f306ea17748b08156a90716dc08c9266a9030a7c03a547f948641c451450b38ad642ca93dd27b14d94d8e1e39362a8fb1cdca18547ba23a29f2a30d461152551e64138ad68c0f006c303545798ce0234a2b547782c63c6aa3ac7372055426e3b6909aa277074c89d54738e822e32a38c837152951be54a8a9119ba2a2aa36c7310e1d326e5668c9b158150665358a6514de4c7466e5267802e50625d0cf9724ce2e82a2fca6314de29942148a6aa72f0bbc9cb498f86ae263a964c9f708d307d411e42a7951e2b4c56b8ab928be18843e8856324be4b246518acb107e11a45298ac30306199c1538bc3086a0a349fa546b94920d34518546994aa0d3451e4eed911a222443a8eed020e4042a33c163070d4afe14982768cc7085c95f446988d2198aa32c2e721c143160fe90c4a8c708cc7274eed912a21b40838eec8cc7198c7b1542f807e00ec84589ac8e571cac56c8ac50e5a29fa395d42f0e562a02a30ca8108662b1aa17c729285d517e61b8ab8a8bb2b2ca2dc71f1585516655b872315754256590821500e9199e33390948407231410151e9970e47a2a2bcb6b1e51142e01d8d32833f18842b18d1b19463d8c7628fb30d321a6c285819e83230ffc2029179232e0a840c883ba833f067c09689e2a8ab2adc3938a76a8a750dc53d94518e5a2b02a14c7432851513ea1c8a7b0e5e2b32a26c13b13a10b5e5808402840f0b5c3aa8229040e096a983c365009e4faa16dc2db260d30265648c0915a14c665528a27148229641a89318a30f1d3c8c34f2ba5a63cac506544b842a096aa24c735280137fe1bb8dfea88f2b4c3948ac28393072429a544592f6294aa21c4ed09ce1a62a20c475084150fe51e8729146d0ae615c81f6980f2a0c5528c071591181652d8a650c0a297aa1eca990c0a2ad2a1dc8951f41) (ReplayFast.packedGroup 6 0xddc027803108b6051ca50824905ca27cc10e83dd87ba2a8c54e8d5515350f761ee8a9315ba2af43108ca287bb0f745458d5515190f762b183dd0b06504c38f8f7487bb160ca098c051ee90926693935b242e158c2c18f630c4248d20a3c1110062127c254845b0b9e176c2f085e506ee013c071814b07ba2b9412482090632011c238801b054e0984172841f10d64d6c20083d3028d0a9e11f8455047909262f285cf0bb617841bb804f04be27dc10e82e515be4d6c9e98c05282500c6018874f286100c608884a50296038c2508489006202642e785db0bc217941bb804f04920a9c130818913ee07d418c811310d63232252c4a1091200c404c81110b9e176c2f085e5018e0ddc02794a11b3e0924153818917020f7c18f44a1818e0ddc07681d71b3d12261bb93af018e013c1bb81d3029e025408885cf0bb617842f28249054e27dc0c4831908ab0f4c66942a784920b3c1728adf1a4e4d6c90b856327a616142118583097635bc310852f27061f720c4c377009e4b2413040318222173c2ed85e10bca031c1bb804f0062038c00b94a11aa20b6449a818904931d54008841e831309844f581890aa6200428184ba8313107c9ad814790560a9a018c04f06ee051c08885e503120924008811307ba0234491803087bb031c0278377029e0b64a4a831913ed092608885cf0bb61784124874f0eaa107a124c04f06ee051c08885cf0bb617840638113083e085c92a89f7126a4b0c1ee824882270ddc02782e1022601d20c4c04f06ee051c08885cf0bb617840a594a11aa2062420f87550225107e9f484a5188638a20c4c5e10b9e1a342ed85e5009e004408991e9261a10f40c484fd0975044e1bb804f05ca154c4f984bb087a0112088c0c706ee013c0a98c190ca237fc06580f101c6071c0e98111022612240a38455083e196c25080670022157232dc41f0912031c6ff81d3009e0ddc0a980f10e8651f415f801b13fd1286250855da05e12f42ae84fb05c201d220fc0c7009e0ddc0a980e3022637fc0e98489028e115408881c701e2032c3288c19008e11d420f865b0942031c6ff804f06ee054c0718c190ca203c408881130912074c0a38455008e11d420f801b126a0b64065902f1bce098492a821313d60b0403a84ff0aa61d8ca118d268cb7019c00881890cb640ba22ac5bb08e61152244c113018e313c3e48113009e0ddc063815301c603c46ff86510912019c008887705be01d42a284c9098214040c448778f92031c027837702a603c4033801101c6194413089f703ea01141098471240201d23e4c651009e1d0c23c84bf0a8a01d42d1c21305be27da244c111018e37fc0e3804f06ee054c07180f10196306425085a3286212222d1c377009e0b942a6826113ee12fc0fa8471008912863a78755091312849f484a518862a1454385a321d1044e08880c7009e0ddc0a980f10196044c70f85270a3a1d3c3aa87430eae004425c842309111296621869b17da2a52244cd270b0a15945598aab15520b0e2468aae8227031c6ff81d3009e0ddc0a980e318321a340a39277009e031c6ff81d31832044a0a3c20921fe0062089c5b90d1904460888827022504a61e688768227031c6ff804f06ee054c07180f10ca230f485d81d308e2006c49a8473183247ba088c04f06ee031c0a980e301e2194461e90bb0766306408880750426488a088c43d097a12e43aa93fc818f031c08891fb022a046c08c8651022630f40218473229a031c0a381290eae004408891fb0ca2044c08a8c3d008611cc1d981190236013c1618c670d160b6443093448587026428e823d0972466421e80748227044c161811102320454063865102360ddc027848905b20b1c12c9199041201d4021843d099e3f2a244c82d07b10b0e08980c702521d5c0a381110e9e47ec08c811500221d541bb804f0f360b0c0218489041249948dd8c6321fe319c32a852d0d06523495342c3818e1944088811b23f6051c094875700221d3c027802108e6129425c843d232e01d41099199058608f2328c37701da147e0eb8dde894b499421084f30a321372089c111023204540638377009e044c2448473097247fc0638377094a377c0eb8d50894b0ddc076813f02891226021820921fe319c23b84b90a8a4a32089c1110232046c08a814706ee013c089813f03ae12246338d51087a010c10490fe891302648b18021087a08f40f0d19900e9044e08891fb02521d3c8dd84230eae051c08c80110eaa031c1bb804f1bbe032c0768145087a4bb40f0820921fe319c693811310d6485c20083a30b0a506440485650ace2acc4d889ed12da2abc8fa8fa082271a0c97e4111828e04a43ab80110eaa1d3c0638377009e044408b8113094a147c06580ed027e19442448a030f92108c693948f0b09280e2a5855118ce0f440a247c9809e0ddc06381290222044c252851f01da04fc32887550e9e051c07d84b908b6210a328c3b3187a4b0c9768213049e01d41fe843d237211c46fe4489894a051c094875700221d543a780fb0911147e08884a5028e04a43ab80110eaa1d3c06380fb06ee013c6ef8e05038e077425044a5818e1292088c0c702221296078859526a214047f44111828e04a43ab80110eaa1d3c06380fb06ee013c0889113038e077409f8be309434fa49a693e9293e528c2508aa50ece)) (q (ReplayFast.packedGroup 6 0x1ca44ab860692df25bc858c82524d942a600d8019002e21445df865d21434fc48d450218e5a006400d8017204242a448b88f9006e371485086250c4e2bc40438b05126e1dcc41c828d05122ca489f50218f62410c81050a98f6641ec810c0ad2042181a850cdc50032006c00b88f9006e337441b883b0c0e49b41489021015a410c298866121cd40be3968691002e006400d8991267e10cc41d85810b120e3c065857d03fa0c2c9078f28a043005c00c801b008e023481093f10cba099a810c01700360064023808d235232643d3873d0e25406634880170032006c48b88f9006e264499f88511b8a0f1468d914910763b2c90d4ff988ca266a7e5c82d15ad3ace2ca85011a7911a6234826297a3171c5e847ad820e2c6438287030f5a3aca7bac5d71df536663218d989ee7046408a8c5500853c1e2d981c116393936a108b1d038216e2714c0d50b0537f64168a6082af216c0ab4de786e61d0440f8b3f0b92170c5578aad104a367e559845119b936264168aac98ff1dec5564439901a0d4418743fb95d212041198737282a518c858941b1ace42a49f243ab85ce203c63f83330ae615c480c430186d60eaa05ac565219a20dc2c08291030613bc444887d00c6229c480892f1b1202d406d830107f6203a05ac00b016a10e26c4c5650b0213bc21987749af31ea46ca46e98cde333a32bc6e926f5055e2ee81570362430c88385010cad35c63308ab299ab2a3c4168a5c990b20b454f4c6394de20bc5594c4f8472470a621ca99154a184454b4b3f8e722cfa61ecf0714952fae7b98a18970f20bc5564b23804239d2572c82d1441280e52189ff905a294a4c9ca63129f20b455c49239532158c54448778cde3d8a3f4c7651071194e329948f15091f264e58a968d2b4324346c5850cb72a0c2198ac88ca7523c6bc46518a82309404b913c8b4720dc41d84e502f245ca2bfca4d0cc2292a092c5b90b6a0704092455d895a44f225dc85b097515062e185408977170c5e68b91103a39343a6874106e60d9c25484bb0a833fe459144bb8b860494256c097038230948104125a27a04942c9801f0c9a114a254c59523b6030c00f8b23249616e2252c769223d128e10c80748943093440d449f8f1a33da244c45f08c62bca242c613277d11b6205846a88ab2a2c554860d156911465f68ab3157e183454a441f85ce41a21fdd04d0ee90fd63a0881a87bb1d04a1342a7990a1612149c49f08a212142c6903c829f297c5218a2b1b5e28420a6c87f1216158c76285a51a66002c236414784c2097c094c2df0435044e5fc8ae907a62c6a088c475088212ea07cc0750f2e35c2063c04f06ee0afc01882e5240a27dc04681d3018e01bc14f8293053a0854a15840702aa06fc2ed814f01f244c4088870d094650ca088c4bb0fd2384a063c04f00620b941bb920513ee08b406381d300ea086c088937508ea110425d81132276101c0df8195029d044e3f9916082230ddc0709488818f01c403985530436112c3ce941f097500c61bb804f018e12840188743057e47f4094807502220b9490289f7028e02340e9814f01c6044c23a9374828f154ca5287bf0a062002088c031009e0ddc3a182bf029a038ca4480ab009e00c43a18377057e05340719489002e4acc08885e1028e176c3e193f6829b1284094807500620ddc027874323fa0afc08885cf0bc205343a1843d01260a9a0a6c4a1025201d40188377009e1d0c8fe82bf0222173c2f094a5029a0a9e4a7808f132645a4124c7a719310536250812900ea013c0188743290d051e250812900ea00c41bb804f0e8647f408881470492527407190bb08ea10f425d412980621d0c2d14031894204442e785db0bc217940638031054e0ddc5f1801107660ddc0a5814d05b224d409483fc829b038c0a583b306ee0f740a6831d0022389412783fd079e0fea0a6c14b07660ddc0a6824f19aa0ff21eed2c3048a2daa153c0310766128408885cf0bb617840638377009e0a9c16f82d900ea52740718c3d21760f740a6823f07ea0f4c1a243f5904e47ba153c03106ee2f8c25089f7042601d41048377009e098401883b30222038c0a59375292a0a9c1ee42498766178425684a3170e0c7c21080e32175051e1d984a10222176c2f0837705ca1d544138bdd26ae40fc27e8652806304442f285cf0bb617840638377009e00c406594a11b3e071c1fa814705ca09244f941478062032c1bb80c7022217942f085db0b9e013ca508d9f038e0fd40a381fd15be107c5688ac9152a2afc36186e3246a15fc34d441f809e0ddc01880cb294204442f080c71b3e071c2ed85cf1a4e4d6c90b8621106e4d849e8869b0ece48ba1fac75500224fa41fa8a95154a2acc3068bea87eb2fb4712869a87e31d9c6ce43dd887a006c23891b084930c7c01880cb028e08fc06383771b3e12846a8804f294204442ed85cf0bc20e8c1ef83f5170206241648db11a4e4d6c90b91531876517a0a3c0c706ee367c19283f113ed00c61bb93af018e013c1bb8031038e053c07181110bb6173c2f0814708b60924693935b242e158c9e985831ade188434a8ac92706022c2a08bfc849312841bb82e50eaa27cc08989f700424dd20a3c0310222173c2ed85e10bca0ddc1ee821d028e0b944f941479a4e4d6c90b85630b061a547b140318222173c2ed85e10bca) (ReplayFast.packedGroup 6 0x2aa4404920a812327a44b48aa519da297a047c08f0121272e1b5831d04120c7c07590390126140c67d850509f25104210859100a2116c23f91d3057e005c708879b1a261754a13882b1c4a272c54d8aa515322a841f88a96939736ec4e585aa9a27024c2818cfb06d640e427c94410a0a164418f80eb063a082421091d300a20afc23f80171c2217bc0ea8d129c97437c4e585a89c8f26045008ac5155e29544e28a071541344e3cd882d290a20ac3ad8711043a08fc1fe83bd19d333a46894e11967e4d0c2f7409386d6386c8cb8eba8123024c04880169a2726b44f48969154a297c5508ced98462a5a674d0df1396292c19d8a6099972ac452b8a6d154632a63378e0898e720dc8b58aa498ab0dac18f8fe900ca140c2cb44f38f7201cc3bf880109e620b462a876298cf45e41e7840298ab13847ff4b9f83ba2e7a5dbc1871f112e7e2f08dfe90470dec2e8882288d31d4c2ee90f700a211a41304b839526185c55847c18f821efc00b4b758d7a1aec2ab85ec96df3efc2de4b138cde2aca57ec86116da1002503cd610ad619bc86f90a7122e33a457849ef88f2384a4ddd429002d264652f82ef1491262e1ad8e8092e716442c9844901e601d24b7c5d31dfd045662385b50b6e045408c8c5523a5255e704859f1ced24fe5c18e768f5b178402787ac927707fc0048945061a060c725492790e23b742058584923f518c1fd823315d22c6c0df8342923b00ec01e84911339245e42682b710a123e61bb8bb691db1d3c60b46079c8e454a017c565005d14967808a48815b0dbc5b340a98a061642046c4331425011e63987008083183465c403786220c340c1829111d9008ea218580803730743d985130e0900662b5866f1c4e33b42d240178036006400b8023204a00dc48f90af0036006400b8047006e247c5af8927074624fc01190250a4a42ec5038607208a0dac4289019077a386c0ef8401181a21aa01bc5251376008c81280170036006402390bb140e181c822893f12760d3c6e2836b122e010447c8037011a0bbc57d83bf0f4e371c0568b85112a24740548fa100222dba49fc023204a14944dd80170036006402390bb140e181c822836b008200c449f8957123e2bec1df87a720422e1493692db123a02a49b3918b24a9255e0238031127e005c00d80192176281c01190250a4a26ec5af8323205e249a023c5251376006c00c80171e52011c1a686071315011e794801b0032005c02390e692a71e9c3b146a9871235a414182648c0f008c812801b0032005c98983bd215102b600d8019002e010404687b30f5e02b49028606808f008c812801b0032005c01b85f30cc22e14345884d077a0adc989904505ce42b4704891f008e427c33086111b9608de76589e30d35011e00c801b002e42cc85040238036008c11b80472351008e11b91a912a6181c172801b0032005c01192db0e922dd44c885bf1c21008e11b91a90cfa27bc4a9860710d2008c49f801b0032005c4ab85cb0b7e1aa449d8991086615948188f2928ae4d246548bac92af08dc89f91a892a708dc8d4801b0032005c4b98b9f24cd011e00c801727e1008e00c801b002e011c0208c67011a171c2dd865d167602b43d68ccf00451eb62ab8b128cdb19b4391856b18d6119444b86710f5908de00d8019002e08dc4b7494d85ca1d546b94237846e122c34880190036005c0238041011a20cc6658f53223e1d0c389891d0f4e213432e86790cee254c3e582e510d2155c4a69293100e140c22b49538036006400b89270a4a26ec0238917006e02344ab89530046344c66e87d70fb213a429f82a915f93d4e020930d05ca21a42ab875504c209749ae836b0435332e93682370e9e332c056882b13de19bc4268ccf0f4e3d4c3034ccb846e1d3c89842378d22006400d8017008e023449f90ff223e42c450382370cf219dc8e780190036005c023808d1996254c9364ccb98ce006c00c80171a2620e4665898b17e20c6c8884ccb8a4a26ec68988390036006400b8927004633740c3872d122e00dc6f08af1112a23c446d8ccb0c5a018429c8f769997344c41c801b0032005c493802319ba061c2b191351995254e39e8952999714944dd801b0032005c493872d122e23e401b80231a26378441c8ccb1d8d08de00b80190036011c42687a7046d447e337856b0032006c00b8047122e23e401b808d1696437c42690a7077a06ac3d382b726261c4c57890450e6e33a449350ff927e02b487f803313dd43fe415926c96eb006c00c801700820234130825d06920dac1af837703fa3ca4822893b05ce32ea292cb750a4a495c81250e7a1ce49b25bad0ff0e822dd287fc01b0032005ca0d8b7596ea46a400c801b002e149481285d5223e008c05680670dd227ba292c525127e006400b801b223e008c8a680ad0f5243fa8a6c73f283543fe5ba8c99235114965ba91a90032005c00d911f0046149404480ac8a4b005c00d848b0a4a2dd65ba8741003644fc2e48019002e43fc88f8023204a019c4f789731b292dd689f85c9204a006400d801721fe2644898806713de18342b2837916ea174449d911f004601048728a0719ba4b6c9ee8c691e5144fe00c9280a263006400d8017008e023438a511f811a006c00c801700822dc63a98b7099cf176467350ff8b8638425b7cb6f0c0d255e00d8019002e)))) (q (q (ReplayFast.packedGroup 6 0x4962da85b9024a070489e8594a29b10cc53d513f9052336a42bc857174544c604b80950f9d0326064808e823b198455c4043823a010a7f4cfe9143d447e16482bb0ffd3d7e2e6873f08f63d7c2958b1c9b5b077443484068f47141414f8dd10f3a1e8a1dacd57076a36b2888c2dd240d0c261848584a1ff1b2c40781ed0e0502360468a1490bb191442e4dcf86e2373a0e4c69b03921a62873c3b321b7218442450bb8cca28c2858c37b21c917a6a3988670bd142be3a68b8c81cf039c04750a981f6429a850c85b1c0539a63bd8e68a13f1d049c9508184664712615c36523a92ede43290f6883b176488040df827604f405880de85731ff43ff854f083a0ae43b147bd8f761ef400b46dd81ae0d443b586dd0b0a30ac4068bb68dbb035c1a889450dba347418a81871605417636186c7044d10ae438842b160937e63e18df8a0a7070c00b50458a021652598c0ef0332164a409c7410e9a0dcc40988251586175403385e30e362cc45478d3b19970ecc9bb4b318b36194c53a90451489204e2ea85e30d220dcc1938ccb1fca0914598881299971d043a685d500ce1d4c5d483bd104a4a6442a866f25322abc6658a749663166c3a080670ca61d4c3a68b3101f620942d3866f25322abc665caab27322aa2409c8130b3629dc52285e306e60ecc702831d049e09141ff8ccb16614116509866f161908fe41783791afe08fc5af8a33147a28b480cc661197108fe414882f047e29fc53a8a8307e229e211fc23f204a32e480c423f8cc208fc143502f94fe2a0c53c848d14f540965578d9f9b3e2aa2810d3891599406653f8d41158903a6074808e9fd3019c5468c6f105248627c4c2e727d93dde335943a9ea720b491b4d939b262b42794d35f03bd3aee85588391076410c3b9917c9d1b1ed41e0884e9c9729347048a629c2b21a48aa4de7905643ac3b14d478d923a32689c44d230d33a621f84b699a71a1486d4cb189022f8e2da8683163b16e478385b4934f44548d1496b81e6191c2c9470b9c2a40ec3e585290b691a36a108b1c84971cdc8ac42478e162aa20aec15d10561d045c6886701860244228876512d6032ca38845121062acc8a48aa682bb030c048876507623fd44158741171a0f848d683a3071e0dac40f886708a205742e68247050e379c22c824b08ff198454444598cc229da143cab50cc22aa2125cd411bcd091e41c8adb15062acc54a8041157d057641c8aa5157e4b645df404581861d94022838f074605743a08b8d27264de41f091ad10563894428883925b105760228091018603dc7fa8765105605720afd01312e905761d1919709be0e3c01882f9049600a4123872b08b220e450489cd15b62a0c5648ab30cb629bc4378ec70aca4bbc40586c50d8e4bc4140828707060e1c3ec87df02ba057c15b853315e511666898adc84970e3c018824b048e159441c8ab2849720e4346424790722a52022c36b2682038c0229183011d08fe6cf8aae808b01149a080cb012200c406180f71fea1d94240847f19621d6c0fe882d105608fc3a08246847f07f48258711002e08fc66983bd048e4de47128850848f194c6748ebb0b0a43246a3404586d601143e18dbb063901169a080e30196024401880c301ee3fd422c836b0eca1d6c38787190e8208c41168247049601145f1801702aa269c1de83cf03a6101c43585cb0ca61a347258ebb93ca26a44b28a91150e308c52e4e4b8ca61a342c28c730c2e351e6a38aa88d1b1a3454a4e47849e529a708c7c30f8a005a6ddc70f048a1c62689cad9158e2e0c66e4ced879e005a674cadd15062b2454a942d1d8d21063378aa481ef01c403783b101da48443d240c38186210441280f690830ecc1b582e510be2f745bb819326ad03de42080f697c708c41238cd3002d1e2e55190a7156103de1b580c3076603dc1198bf1235a3814927813f13f6093c20340f781ee1cdc1b580c307662f8c18e80e3053e0824127808f0f3e4e1c9a285031052209c21091d3292503de07b83b3196103de1d9836b105233b2061c3b301220dac3b2884101ee2f8c18e80e701861e2c5ee91c9105233a4676cced1a260ffc16c823f1aa71c44a0a87ca9a2706d4958941c99db101c200823f212e1c4207bc3b306d60c7c42083b3012203dc0c7882519da2ddc39b8d6499db0ecc1b58825063e456407b8d6526be2dda674c21703fa1c6c3a194169997030c82e4c559496183452649cb94aa0d3c51147898b7a16dc23d85f08e171ca4557409186d6024c28184f909fe141493c80910f120ecc18e90390412023ca2084210b22014423f91d30e160afc00b89cb04f2281e42d8b8c939721840ea8d5308011c2e1b583b3063a40e43a0824f0bde209c43083ff077a2a7c86f8aac8123024c281850524f233ec1b58091045a08240fd82cd0ebe1e6a166c73d05ca096a048c09107460e3c049850319f613e41b5808f2882108462a847f23a603c418c80510e120b3439e9052859b1d943cd882b05991c268dc91ac859b20e44c48a09139a2b6c5648a5915662a9496c9081140d0246049850319f6141427c836b063e0c7481c80eb03fa082404794410842272c2c8845b08fe474c38587090e7a1d04127879b0bde20b4415875f059a005c0ea83fd077a0f4c04842cd859a342c1de8091999633a45e4803d1c8e024486f916b1c96) (q (ReplayFast.packedGroup 6 0x4d44737936514c539be6c28a5d00ce40645304c7b8bba31ea6c2c3791b0a21949a8874d1732297c6c28e6f10ce298a737c59b14d639bc5334d859b0a4d429aec5d521f933fe67f8a60a6a3361c9a1ca6726124bf26bcc37b1bca299c535934300ce35e4530534394ce17749a190fd14c235e4535534d8e9a1bc29a1ca6700ce177441390fd14de335c984533f90161bf419b526d83fe49b480f531b83ba0d842025313a65638aa986c4830b694bf65349157904a29ba7dfcfb71f5208bc7df4c498cc2298c8ab866f14bd1e5617285570eaa2534403877d0f1a1e545ee8c491c2a076c29581b708060b2c00b52db98221e345b68ebf109208546ab52c996420ec46e752c38c5638a2959c0cb01914a9e314931b19492c1e8559043160d4a4e1f88a6aa51b068c0e652818cd6068c34d511b8cd6446a93cc73702263baa05ac0b5219149de17680d1062149b6404880d1d4d10ae77086e10dbe07fc2155267949e1ca452a4523835206bc29152658a061e8292bc1d50d79488e048902aa43711ec2e38be2a41f0dac9d7475f9f6a19140778efb0f2e083e4d3820f01c916ce2d9811e83f7082c11686f10ebe07ea903c04302ce03228ffc35f290947f62eb909d8b263bec072455b8ab6146c34185b49b23116c6c846a58c86445435286a7281509a62df85b50b6e120c99192ed023e164c00b8643222a09a48bc838c96232afc29e8ada87570d341d5423f8d2208fa023c6c3008d20fe310883e8e3b157c008417185de2c420aecb3f02b903ae38e909c811f03ac047416982d2023a0b3c167011d0486090808e81c3038404740e581ca023a071c0e3011d02be057808e803f007c0b8401d803a05c2093c01d024d47be50a8a19219a289a899c20b04b2096c3a780508c2b159430a9132a2c7191c81e818f22c534e61b58d3889cf159430a84e70b012bb60278aec9f873f0c3a693b510561e0c9c991e923de29045598a95157e40cc51351fb9ae2364a8f7c7650f0620ac7e191e908a220da8f4c74d1739476e9f78a949f871d345ec91b11fea1e143bd8fc3236220ac3c1877b0eca462c8ed8acd155e29fc0198aa0a3b7476c6ce91caa3b72a9c55b91d58dd22a628e9c82d1ff9472e5578aab01122a5a8e2c1991445470e06590c8a377185c6374fc390ce191c2ea81db1f8546c63a5841ca31f1984555518b95b62a9456886e9156502ae82580aa9deb333c3348fbb1eed39be0448a5e82d705ac0474dcd8b6e16f42e384869a67158c5a5460383ba178435c40ab802e1f0c05544e38c06138c2614579901220dc2bc86de8537141420083ff03260a6c03a4bc581da38120bece6f0d2205f42ed8adb0b362a44917819f922e067a0bec1990d22166c2f389ab02fa2954477cbc51dd505f661d817c87431cdc061902a82fb34cc193859b0d2248bc2bb819915b229ac1918a3d069a0b9c9b1819915b228f40958a01138a245c0be918f06220a346e683a111d623bc44a88c11de937360bf81870d3505f648b8f111b9a06140be4dcd81ba22844528895117a3bd2699c59b0d2248bc53f819915b204ac50089c51302346c6b089171c1214dc7858a6b064628f41a682e70736373441c4b19812251d24d5ca7f245a066456c8acd0d22166c0958a01138a260491787270d22166c6358f850b5620242b78c1d0e06496448b8b19035634ca0ccce6f135606640338aaf15222b6c30b8565025628044e28981016a160a863c8671d3d066666b8198a13f4f1c5354fe181e24a520ccc5dd13562b348228adb19223f8403780ef03ae164c31f911503322abc55d90c7147a3c8c9e39308a08b0dec2ee8b669fc30dec2ee8fe101e2354482291069fc32b6c7f08abb2316427c8d1c82b155d427e7f08abb147a26ac5668f23213d462e56d855f24be3674557509f905a4c226b3c82d2531270e433916893573d7c4d540838102020c3db49aba2d2216c56d909f10ce2aec5508a91130e270c5628433135629fa4e1d16910b6219c548909f15762b6c5508733186d16ce2408b1c86d30da42e88e8f15d6359c4e185b29acf174457584831d1e070c9ea4d3987620ff22d9d1d30b66359a68bc1c328392fce39f8bf299f317449ff8c599056157a614c3791afd11a63a9837921fa219417285d908d202646a64af78b86348a2afc55f201a209c3cd8c290282209c9bd921724be51e457b935b19f2424a614c379104e40342af8c29242e2f6457b935a985340342ea881e97b3170c5ec4af78cca48da2afd00d104e1d047af914f0bb21754028918b167e2e341b991fd24be1e6c15f8c2904c634e468b8213011e0c7c8b280f30b1a01d457b855f26e530a61f98c291aa50fae62c83eb2359462e8068f5f229e176402885c30e820de40a38233201a453c2e187410bb23d7c0288379028e087451d91a3231546a650d834b1499468e529834b1441462e2e18a53144212440828a9e828f2c8c0a3517d8f821c4a10dd40f043601cc98241298e820d9c094514f86f242da7afc5dd229d2fce7af8bf2a01b361c8be4129a01a04a462c518790ce2e928bec0670e8245f44338ba2a2fb209c9fb4b01880e0ffc0da8b00a2d71204387516986fa0fd280cc60d2031458e8e586baa0772a3c55c8a21155a40cc51d4d11a0761f2c04b8d108c9319245b648578ea6215a23fc47f150d455653a856514e1) (ReplayFast.packedGroup 6 0x2b2a358c9cf05ca21a440881c527d21d9492e88070f4e00443aa884d155a29f43398f010cea213c54f93870d6e182c41d838f07fe0d7c1b58a5314760f141ce91468757273c17288690756100c2028bad071e0d241af8a3b14a6095478b86bc84ab0524510838f05ce421c348897d27d2273c2aa917914d20efc7e9883b12f60c3c147818504a90eae1de89cf05ca052451088691022071469d897d0eca21444278bc90f4e2b0c87c925d0022153c4e089fd15962ab40fc867514a610ac1d5838f16ee28ea0a4c9cf10d2052454786b10fd63f3c171860b19564d12358c9cf10d2077432e8bbb11f105260a4865d0d62490c4e7884d0f4e2532358c65d139e21a440881c50eca0044340867f002e0b7466087fe829307744e78869102207143b28c0124860044358807305c64c343ff92d70f4e0b2c534931b02911ac692181c512fa273c35886bd0d7615542e58075153e50bc56181750ac634cc16083aca48729f49ba8aac8fd744547e741c5838a4afc56a41c58fd62ae40e287a72732294c9d18aad15f64a8a3f5c1c526be4f549cc8a5303aa273c43487a7033a4fa43b28afb109a213c534865d078a118435e88070c160b8c41d91150d622a3c55690c90ce6060c8a3446183aa21a43f5855518cd07169ea89cf0eca071476c8ab8838b4fbc5568691038a20bc9f641c5a6be025c9ea939914a6273c3b2834f05ca288440081d3018e34942ac8a7d09fa11849659243153e1a248b581c5168205b29f7d39914a64e8e33086111a363b2c9d1535fa7aa4fa44e787650f8243bc9f78aad2826005c2849417153e118453e854d26bd505ea098017139e4f546235413939e1f043b293d521de2ae49f78aad05ba20042978d18a7df1d944e793d521de4e644178a6927de2a7c4e7940b8f821c3c24193fd93a6005a9f6d39914a629a417783bf15721be483593eca7ef20049f8c54d002d4fbe55c8c3b14a54e8e9f48dc52745343e2b284331a1d4fb65e4885127d2273c3e8866b228e014c4e08c64a7d31dc45614b87970e053a9ccc9cf0e7a08cc9cc8710a7ab1cf44e753d38d061a1400b53bf8e7a08cc38953a3922e451a9ccc9cf0f824e6454f812323914e664e7859b0f821e9c9cc848b109e0ef439e8233185646b41af8051028d27be3df89eea73329f44e7876506be0af6119916d0e7635ac5c981bf002e1f0415e93eb2852129c40053898ee227044fe897d0fee29a29c3caad1b2a2ae42df8a8f26eb185c9b9c5650b0210cc5615363a86e51429afc9cf05ca1d9492e8ab90c22198468d89170d36068c8a353518126342c1af8b8118e2048c090801708fa110c5de53238d121a1c00b530d8ffe37bc3e752bf9b0e273a95dc6431a7943be43487c121de1f0400b82dd0ffd4a3610482cc92630d9449851b98b7216d408c868ca32713f42ac4f738902120c7b94f358f822002498c11b172514de172880088c34aec55c92f91a3614dc2308ecb1261118695d84f125f2189c4988be708c225f456185ab0ee61cb443e8f35117e04c49464931909a245c42889cf0fa2451c0d58d6315861dcc4be8930a28f2b0c3b993f4875b1dcc4fe8b0715950b0633c914683f30f441e98016837346e44c5401f90d2465c20083ff03b60b8c03a401d87460eb41ab83cb17f60cfc00e838d058207e495f8c26803b007c0dc801c803f4c8c0dc801ea2af16fc98650bf9112129410086e6a0b314042294c1d983a1ecc85f442ba0023aea030c06109e213a42159058a16310cc39688090dc621bc10081ff1d46220444484f109d6162424d80d70095073e0d181cea0cf1cdc0085019869a0b9c8564b518f662d42737c2e7069a36fe1ce8dbf107534460ee886911f131260a78a6d069a0d3c515803114212fa636a9066912f14fc3ef475b86ce247a0a7c14f14860f7444b414f912e053c3998a651b0e29ac6248a6919ba455a0a7c14f1a222e320a7c14f14ba2fa4508875b14be31246378a2a9a232fa43ad92b514be053c52e88671dbe298a3adc89717e61d6c5328be91422053c52e8c4914b634445158d7981ae3432688cd8714d631245038cdd14dd1d6e9da88971af21c3c1bc8be91b0e4fec02882bf14220c9c0a78a5d145639bc3788b1f0eb63442737c1fd1f1135e644b8be9173a4fec5318a11029e29742408b1f042e28ac8198cfe97d32fa48588a6e97d32fa45328d8714d6312466e4be9829e29749bc837b14c62d9461b8a5e829f312444b8d790e66053c5358b9b14c60de44d78b9914b6443452f4b9b8baa2e6a0a7c8971af21ccc73788651e1e2fa45c8814e9af34064737889706f21d0485b89af0baa170c0288147046635e280ccf5f112d39be1b98897135e296c59f8a6b1cde298c29e8c49214a170c4af8a5e9cdf39bc44b4d85837e049a624cd8510ce3122737c5d52149312644b8c4914ba36142ea87411031053e44b87390bba29a40a78ffe9b0b4bf4531861119fd35e652f8a631932225c3d38711029f08740a74c49a5fa185c67f489786f236146249351112e019c5308a67197a1ba452f4c49912e29ac9d193511e1e225c8c98a431b0a2974508806714c2225c624904114bd225e52d8d8514ba019c530856526a2299c7378a6b0e8a3c3c5218d79173a4de452f92b5112d35e69a88e6f14d636140338a6114ba298c6bc8a111b4e40cc5154e6f94b6))) (q (q (ReplayFast.packedGroup 6 0x1cf400847a18dde50043d052438d8e41ca916c23304b533be6778966a43305fc0c1813c853b0a740ca8074a3cf20ac2f251dd891a1d9c90c8836a3a3485c14391990cc235c42468aaaa3773c0454f5199955e198455d5147a38a2a4455791bb154144f62a8844b0981437607890390b2a112486e511f9056389288dc0f1175d4436671814e9f2707546334f33905a053a081c10301fe2bca0efc85b06de0ecc1ff8407036a25fc0ef4e7f8b02108c5f6495f8bb2479a2f2cad32532257c2f28f5f151d17964af8f3306fa2d944af837d25322a7c85b857712be3e4c2f285e314fa2ae4920910c92bf39fc547895f15723e4c56b911b0c2e2ab49b2855ea237257c55c8f9315ae4a641bc8867225a33745614e7f92be2ae47998b9a970f15ac54f495f9f262b5c4af8a3b14421a443d787b11cfe2a3c920911b10762e1c1ce839b0eda4fd25c3d10920e22e1a73fc95f147628847c98ad713fa25f44e087af0f624a64799837917b226bc54f8a7d0cca3e547ae495f9f262b5c94c8f330f4e257c73f8d19155a157c67d8e6b042e106c9118b1e92bf3ccc1b7881f0d223e4c56b85cd0bb22a7c547924112be1f548a44fd388b636f27c9d14b25310a9e15386e29e671d0494c4cd994a633f454f4c19872a33625f6c7330ddd26ae2e185c9135635f25c9c1f9231a005a4d5c5c90b8620ac5f6436187363e4c814426786c2099c55088ef998a3a4429381f91d01099e1338abb11de26aa133ca7f140227141b086910bae099c07d8c1900922e4c426891710a23ccc1de81ab068a150c119922c9727066456c943917262b32133ca7f1ac62b34133845b0b55099e1198266853307e400b9331045e0a627e6c11b10423a4449a8683002d2ebe1908219175e0c7a7d6c0dd00124e52769c74317f1383622386f487730ee42e7847b1e7e1cd408c85b50a56474267ec105214d2d1655791c5206628f2328c867218e17243288cfd0b721a145a28e0d227a4aea5a2c5c916893aee6958f6525c119462e4881d17223aec1b386509d7717247e646519722431c75d87410ca13aee2e48b9120a2431c3a084a89c1b172467e85b90d0a44f49b884530b2937ae4168ac29b9331047df4db580ea445435b84fb0b21348e16592ae99d3075400b4cb394a6209452c4c6b9432035c5434c0194562f4e4168a3a8ce315ac33881030b4d02d630b80b495cf11dc25f4a0b809e52442ab85e11bd6130420d80e324c6054a4e7c47319d123ee34191dc90431a1447d44638e060ad437f442b86b640e212ac9cf02922b54432825521ee294a12ac46302922b5412a88210b862a7c2ee8051144210ac51d89cf1b5e08745b8482182922b5487e89ce88c7052456a825519ce273a215c25502922b544e7836f085629f42ec88208857273c0a48ad504aa2bdc54f83ad18021d94635842b0ad628845568c7b0bba0504573442b9802273c0a48ad504aa2bdc54f8465075a10ac70c8a528857052456a8bb7139d09560a48ad504aa4eac4e74255951e052456a81c500ce2ab430b83ad139e1d942158ab910ca1d4c1bc82e504aa201c0e3852f0d3910ae0a48ad5139e4e9c6d943ad939e052456a81c5075a019c55686610cde2ae454f8cf120a236ca1d6c9cf02922b541d6935d15710eb60a48ad5139e21940e287650cc219945568a9f1d3e2f4c5c885c30282348c2544149875a118c28b8a0b144230042158149157229f49f48ac3208619ac8a386271b963e7441d8a3b14d2060c1918d0d151d118e1d68a0b1442071469d8c01085650dc0a48ab914fa4c949f487010dfe118c56190430cd6213c3b99147271227f46e58f9d129623d451d88c51da60c8c88e8a8e875b3004215943714fa071469d8b51180210aca1b81491572346c56181c51a764c944be83ad14162884600842b02922ae453e88511b8a0ef40d58a531ac60d847408a9e9417071469d8c01085650dc0a48ab914fa4c944be8ac3141632cc68d8851075a4e2488d882f1c1932ce600842b286e052455c8a7d1586410c50589fd038a34ec992881112fa273c3b286610cd62ab41d680110c4e072c7ce883b0d42060c2978cb30f4e14da659d3250dfe213c24788f5069e04f2505cc01038a34ec5a8442b9802516c21546b181ca054a355c5cf009e4c1c65981d31d1e387c00b442b9802071469d932508562b0a195c32b101d10ae0a48ab918023334245897d27d2273c3e8877313fa10ac0d18b070c4e05fc41d442ba0863334215866b160e22543138913265d10ae68d8fad0d3d095617290f9261a0b2c2024149939e0b940a4865d10a20ef442687a7139e21a43b2925d0aaa1aac3f78403080a28ec1a4835f04aa294a1d5c86905ca10aa0a4c9cf10d230043b282e5075607540ed86b1085629f4a1b81488857155c6da4149877a273c172814910d2204460081c51a7625f43b2848b00a24c9442788510f4e2b0c4fe90f924ba00442aa854f155a01d400b80a70cea0f348cc912308551ac61d581d5139e0b940a488691802071469d897d0d6215542ab854f0fde29f4028801714764d8c9928c1d13fa2b0c505838f073a0ffc1d6835f2032294a505c1c51a76300460e9325102225f44e78dc900222ab475d8a0b002537261728765223e097413081fd06be5112505cc0112fa3aec1e383c314a629a41af8a0a998318746e44c01838a) (ReplayFast.packedGroup 6 0x295417483131076182c06588a9072a0abc77782af1ecd22a62c985db0b8a175c133d22f04cd0abe0a0820f072a0ba4838883b1f2a13c44548577170617cc30e82af1a620c4c01480cb160a21f444888a711b23eb41a889c91c423a4c55190791e6e437a157cb83072a3e5441d907109e2083c30e802b1122236415785f711920ba47f1880e97073dd40a08fd89153083c0a08fc7130a2a4c5d088a9116244dc5c18395107641c41748fa11d320c4a7e3cb831eeb41c43b38f95072a20ec7ba8fa102f64b8c15781e52182235a7d0c02b20e21d9c1ca883b09e23e5410782e910fa224463588b7119223644078205055e02fc0f2930a971f44dc1ca883b20e20ba42bd80d1101e058c0d38b8e9eeb0e5441d907109e23e5410782e91a620c4c1a88029030a21f444888b7114e23647d68e998af603444078b8f03e30f041e181f128cd2e3e9108c31171e07c25c1c395028220ec83884f11f2a083c17485f3219a18745c18965135221f4448888d114e236463d8d3106260d447d64c7b872a20ec30e907109e2083c1748c7b1d313db678a92209ddf2abc8668a90855f0e54174838525c60abc78a4e9998d6203a749c60b207a2e0a744c3ff242a064272bc5cb16652bce4e4898515e539563a490f89a2f1d24172835f04c531ee2fb8e9703ca4b8a635c28f235e3f8a5a6d4211a2d0fd61bc8bda8283050443383f5138717548da414187ea0e544e1814110ca3954698875321ee31ec8d44141938641c43b281410e8a3a244e18141072a0ba418980290d9a20ec83884f11b962d4c3e8820f125a3cec1df8b4d10564f3a5a6cf0f149505061ca883b0c1641c427887651b962d4c4e187d107ea083c1748c6b155225d4432892d051e3cec18983bf0196293c2cb8141169931ae8388395107613c46e58b5313860fd41079023113625b4448887d10ca23644538c6b1cab07f474c4c6b8aee0e541748d3106263eb41a590f71495270e1ca89c30d9a0fe42598abb16a6468a5f6cf15171f02040b149c3872a20ec83884f10eca0fd42bb820f05d2270c5c78ab712e22ad455d8f950e9a2f643788a9903fa0c4c0c286e91e312e3e4e18b8f072a2d4c5f68f67155d2fb61ca8b5307ea2fb460ccf6915552fb63a68bd9239620ac0448a9e971f0e545a98bec93870e541fa89c316a62e3c5f6d3b115512e3e1ca90710eca1ccc37881fd1a622e3c8e29427069629525c7c3f5072a41c43b287330de207f46988349171e0ba41898029236220ec3138b5309e215dc1078f951f4221f445488a71f5a0d2c5f6942714a52fb63998bed088e39d4119882b1495270e8388765072a2ad439986f1192207f450d8d3106960f7452643f587ea4e041fa8739a30e019a1facf7506f230641fa8867072a44b439c83f91cae0e5454889c31302271430b8e9310791ce68668a8a87eb219c1fa837b26f244b439c8aa907f22aba1fac39505d231ac187834907e930667778f6d150e2aa45558f7510ce395450c8c1927b6292a72ac8671caa4de452587451d4a2aba7bac83308a2338a7b6ceef072a3db4545883310764d942284f6d872a4332777c3951eda2a348668aaa9d271dc43b9820f072a0ba4720901f0d8a1b4c0ad8f1b1dde3a4a7b6c2e9091a1b0c407865313862abc87e89ab19c5270e2b28a9119c6194c4d590fc841f083c5028d8713853a6687e875306f20b942ee85d9280d270e1078a051386279474c89d91402270c4f2820f140a41c43b2876713ea3db459681fd26993db61a58cd713a13a661ca82ad13e22d4c476cf6d13d9083e1ca82e911da032c02b805300f201ec02a8077041e4fcc18981ff131a2524838883b04aa1b4c407882b13da17dc74b8be191ae3c6a476c05700a601e403d805500ee083c9f989c313ca028c052839505d223b44f68b5313e22f841a4834d06a227644e881dd0bae3a646ef89e913c215ac396880f0d8627e44fe806d1fb628025f0c39511da27b45a989f100ae014c03c807b00aa01dc10793f3138627941748b2d1eea203c2b58be113d13dd636990709d571cf487c48ed841e226e838863d90560952107c9c313ca0e5417488ed13da41c441d87650c16083c4f8863d11364314596489b8b260284052835113a217144f486650d3d18f606590c50625083e1ca88ed1076182c8388765138627944f6881111360d444e890670bae3dd431e820f1f8d226e838876511352f867ea903c91db41c44e189e50eca338c30889f117c223b444dc9c313ca2cb444d81fd08461134378871b1fe123b650080a300f601e403b805700a6029402a834d13b223b44f0872f24f200944ef4be197c20d341a889d913a21d241728869263637bc0fc4be193862794596889b03fa113c22392c50de1270e67186210c2e27c44f68be1140a15dc0338eab13862742755c57700ce30641ee89d897c3185c4f6862113e20e54174908713a23aac2b1857b13d20c3c5f0834d13b13aae17483950c2e41c43b2881113da203c9ae80d1062607f436989f520ce3aac37b535d85d2203c838807900ee014c9ae88b511ae058c0f892e2a6bb0ba4407898d129201541ca88c71fc634c41a689d926ba21d4365901f265d4d7636286c9265f27d493c89f89fc71b4c7f152cb889a174c2ca4411881e104295fc2dd10d207746d6840500ca1fe295dc45b21154abe3988010a547)) (q (ReplayFast.packedGroup 6 0x21f447388a702560ba41df8c6b06aa0c3c407857b26b101260a082af15b20e5441982e905f20dfc0ba862702f63cf455e8385069221a40ee83bd261d001603f80dd03fa0abc0a0839505d241c441d8765051e13c40f880050c4e18740bd8f3d070a4b8c1a483bd03ca0b940ac878b136a2a9c9518e8104c627dc0ad8a99009229dca2a8281156a081437b88c90846243c8684005a0e20e5441d84f101ba0a3c015820f05d221f444888b711b20ae4635880f000a0c4c003800903ca0e0c1c383c302c5001e06e9071051e0e5441d84f1041e00ac44888d910fa22dc1748f1b017e058c04081a71ed90016002807d000e26d45a99476857303740159071072a20ec278828f041e21f445b888903e201fc174869110d20774635880f11f20ef49108c3103ca02fc2fb8f1902c601f47514281851e00ac3698f1b101e23642b7856d10f507c615789c506262abc0a09071072a03740f886cd276107c6557876503fa2b1483386f080ff0abc0a0839505d201fc56c89c514460c4c1a89087050101fe1ca807f03e2148c15c8b53136a0c4a15cc395106620ec228857705722862291c14120e21d9406e81fd25461bc444d42b986a20a068059071072a20ec27880dd051e00ac157820f05d20d446e0887d11223c6449688b711b207fc78d8dc302c507c60a0807f20e20e5441d84f101ba0a3c3b2802b03fa083c1748e21157a17cc9518f591b962a4c44888d918d60b9440781f114ae0d7c13180511e062b1c56a81ff171e3c6a0f8c0dd005641c41ca883b09e20a3c107887d116e050417c837f1ad202fc0b185231c11056e1af922c80ff05040ad8a2500fe0ae441982f906fe07c452b834b050107c6434835f03e10a060ad8141144a0e54174830f01ae402c6e089c900fe0ae434880dd0056083c52b8d69077e48840f282810c7a20f4452888d1e32231c43a85f7040a1b1440748a5872a0ba4107814101ba0ae403f815b144a3704805830f01ae2a4c52b8d69077e48840f282810c7a20f430580cb09be186c45288b511ae2fb2452c9c90056231c43a820508121b34893463d85ca272443481fd0eca43e41d5805104ba27ac0ce863d0ee21bc4563463d805621f44468c6b116e21d4407857102c5056e03f82b9072a20cc1bf883b0c7a3cf40ad463d90d20be41a481f125a5056e174820f01ba00ac1ca883b20e213c4635880f051e224446c8691061e15ec78c83130bee001c78d407f8d22056c0a0807f132a0c4c9518a1886270374838828f072a20ec278802b041e22a203fc0dd20e20a3c1ca883b09e200ac10782e906a2421c6e088a51e32223403f8c7a82b71c6c06e802b0282083c1ca82e913924a8c55887490eaa1cf45638a81159e08040ff8d470d86203c6458e9702b62f8215cc8690a9e0ae434883130282025c838876515aa1ef417288028627142406e802b0282083c1ca9071107613c414783130c7a15dc4528995143222a630e8c7b1119229606e9071051e0e5441d84f10e3600ac10782e906a2370478c8f250786397c1e08c6b264a1cf44ef463d81ba41c41478395107613c4015820f10660ba48f78351210e37044d48a871cbe3c92189d2af0c790ae643490710eca0b946f7428583ba026c6d641f185ca07e42028e8903aa0eac00b812f80a24faa04dc54f1bde20146f88065013503761748395062600a4157820f20e220ec2788185025e1b3449682e9072a0c4c41d818520e234c41428f3b070e069c05980dd0c2e4fe40b188b511ca07c41df835483e30ba41ca8313107606148388285070e02cc79d81a701ba185c0b188b327f218842bb83bd115234c4107883302b207c4510882b23dd07c61de88a30c4215dc1de8833157226d40368f3701ea3a0c77492f682b30d3445240dd85d20e541899071050a0e1c05981591e76069c1de812f107606143b288a9019634c441981f1069a0d4406e88a11162058c2f98b53057222965268d1125a50ae615c8a1508a2228e172878b90d24c6a15cc74906fe1bc4377820b088e03249318043143628843de8869057107c61748395062641c4142838701663cec41d81851a62050454983bf03e2037445188e306a907c645490710eca04bc0a08ad519ee0ba479d83bf14ae0f041ca8313050a0e1c0598159034e07c40658d310692083c09580511a2e1d24036820b0dde4fac5678447101e1b2c3648af301921424021801683e304bc1748395062620ec0c290711a620abc0a0820f0af602dc0f882851e760e1c0d385f702c622d445280dd06a23f620f8c6cd030a13c4014892c825f0ba41ca831310760614305907109e222a406580291a620504107825503e215ec05b8b8301ba0d441a5812f13922b1c5498a57204601b45678b8f070a397c74985f31c4240f43c54e93999a3c625c7c5f71fa12e0e1ca883b20e213c410782e91142229c458887d050a3cec1c383c30bee058a0f8c2e9072a0c4c41d818520e213c40148d310282083c40781f106a203344e48ac7209a4d3a0f8c2e9101e41c412a8395062620ec0c284f1115200a469882af0282083c17c8b83158e26e449692c7050a3cec0368387158202cc36586c910f221ec45b88a711b207c486680dc97070e5441d818520e213c4014820f05d2408c80f887d112222dc45388d91f5a3c6c30b8b8e91530abc1ca8d3102822b641a88a23069a) (ReplayFast.packedGroup 6 0x83c4ee8c3f0275037e05080a50d3e234c5b8862113c9003604f807b00f201dc02b8053014a01541ac800d0062278406f849b0846043c9f9890f13ca40e40788597071e0ecc305883b1411043e1ac800d02a627c410b924f1fc22bcc1c789e52132282206fc00d00622784393872d265d0036022809f014227443f489d105f20c9c022809f00ee0284029800d13c20764487859b027a04ec06f80b12216043a006c9d106b20c9c022809f00f601e403b80570142014c02a848b0f1622744ef871f001a27a409e813b0162102a44ec359046646b43a189fa801b0be4022809f00f2015c05080530e3e1b0c09e80df019622844538321113a23fc0fe86e3086e0034233822518091e2e3c589f113a2011404f807b00f201dc02b80a100a6015409e813b019e03ec5f889df0e3e102c4f488af8cca390a205c07700f2015403d805300ae03ec5f889df05f20c9c4c689490b36043c5b588ab115e08744628ee112123014235800d0816434a487c09f014a10cc396849a8f172744022809f01421e2c3f4c9f51fe64daa3c5c9d1008a027c050928713a20d64022809f00f601e403b80570142014c02a8bf113be04f4065831f0e3e0d643c587e914010e161ac93ae83b32744022809f014207649438bf083b3278403d807900ee015c029805513be1c9c7a64045921e0764500804513aa0d345c189d8808b0764500804513e2235c4fa821706920c748cb88d713ea20441c289ed20ce38044fe48d78e52235a0ecc04513e207645e2ca0916fb2df47214bb998ae4c125bec6611f5d07660ec89d5069a27641a889d1008a27c41a48b7d0cca2dc44f489e51a9e188467189dc96fb011497c4b718cba19947b743858c22234a0ecc349008a07644e8834f13b20e1450489f116e218444764b71808a234c4f8438585ca38141d9885f178e101c1e991be83b301144f882e5069207644ec8b7114122bcc1d98bc510be2f1c1098bdd03f22df42a4838496e300c44f08be100e22ee45b883bd131646b47a64be18126279431088d283b301144f881d913ba00c44f08349064e0efc5f0919717da28245b8872d177227d410b8dce97db0b9442f8bc7080e4ac40eb81d30ab2005c5ee87f897c301144f881d913ba0efc193803113c20b941a4807117722dc450483b310be1e4c1ff840726ae4ac40e984fd0ff2005a5dcc71b0e5a27d43ce902a96e302840528ff1177e1a8421189e90c42430c4f241d98062278403d807900ee015c029805516be0c8c9f981d913c90e164088803100e1e9c9518d9513d901161c289d9069a0d3c4ea89d103ba011417288691a2207d41de91970aaa2dc45bc86bc96e31414675884e808b00c44f08a010e5e01ec03c807700ae014c02a8b710f5227f44fc8825008a2824a3a88d727e52dc601889e10e5e3ef21c2c349070a27441a889d516e21fa4500843d1f7a28023f4cb71177228241d687e8979f1efc38443ad90d20b94427884d077a2eb400f83ff03aa0e3c3de8839075a2e263a48c108fd321a45dc8a0905ca2dc442783bd003e0ffc2aa838f0fd2200a5b8c7a716e22804172894d13c201445c4871b0e4e316c4fc4b8996e228043d3894d13c2027c03d807900ee015c02980a500aa3fc424c842308b64efc7a689fd1fce4fcc21989e50b7e2e240494bb990d20b9457983b3042632346ab81db17ba439a5b8c43d16e10e161c28b8f94022e0e21e8fbd16e31e9c04f80a50f5227e4119871917f2116c3a1849913c110f63948723265d0e161a4815313aa204403d807900ee015c029805505ca21a46888dad077a0f2c0fc838f13ba0a1417487490e7a4a8c9f989df13da1b0c72083850bf221420a9cdc916a6054c21e89f522b2282e38d87371e99054e5a98153019637244f489e50ac601ec03c807700ae014c02a85e1009e2dc42c2842317064fcc5058755171d282e02a805700ee01e403d80530bc2013c5c193f314162e3e50088d7121d2e0e3a7913d042e464437b4b718e36282c5008723290a27e20a9c9e51b9227a403d807900ee015c029805526d64fcc21e8153252910f64f289e103b31cb42198ff082a7084c10485e1009e07640a9807501f6498c2a8843d257612e25a9c0f1198e084c8ce4af38766493a4d5c0fb2899243e50488e7904a015403d805700f2014c03b93f491cb028c05287a70f721f7450048d7814602947ed463d8c7a27c2463c9f125f2234c33289ab13d122d6082813a9153277441789ec914b20b4270489b8ef63d6c27ac7b910561d8c27a90eb1d5d18f646986110c7921ee41689dc8d672094359483d824646ca3c5c0a3014a0ecc359cfdb141118f641589ec8bef1c648d983428af7027c05284988a47213c42681af0a4615ec57889ed1e0227a22bdc9b11e0226b2291c6770ce62a5a278c2a905a10e1e5598dbd15490d5641c8b290af20e641cb924325e10c4e361920a8573433c34d428183aa1acc10dc7bd24b907d61b68dac83e30dac61341e585be01d20b1c075222a2f3a0adc37910ca0b943a98b711a92098c0fa821a82b31194082834b092232048078c8717724bca03fc647164101f62e99026809318cc7e74007800a01fc06e83951076012403e922103ca41c41ca883b09e20374147802b041e22340a089c905d231ac63d8007101d01f606e802b20e20e5441d84f1051e083c03f80050092)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x231c5ed4269800a28141bc807b00f201dc02b805300aa428425d882716ce35fc9f989e513da17244f08e9b13e1086e13489e9043627542f489f1177e0ef48d689d913fa0efc43d45e9800a281410d89d50e822d8c13485e30bbe17542f4421b843628240028a050e820de431e8b9b118e42da31ec21b1412001450289e50c7a27b4417814113b918f613489e9043628240028a050e82029430b8c6f13a24de432f89f084d30014502874104d22e744f84269843628240028a050d22231c002914f1409086e0028a050e8243940028379140901161728869129a0eac3d387c10eca0754107400580aa015c03b807900f6014c00293f4804b21a4201880503aa1e2a002c045004a087400289d9105a01a44ee420f907231b442741978f1a2db442e40a38a9e37c435b4025814601ec03c807700ae014c05280550436009438d873d0e6e28049f986b313f9009638a819713d218f44f886a513a2172c10d8cb1004a27d4727875f0f4e488c50489d5041e2774416884f109a0ef4301865d04d2082c385402584361c4401289e10e5a086c03d807900ee015c029805511ca4fd20cbc21b004a278404f807b00f201dc02b8053014a01544f2890f13ea1cdc8e7845b09321cbc0cb46a5843600944f08045013e028405286a50f2a2792352c02513c2086c38a89e90c7a27c400289d9008a027c05080a50b7e04f409d80cb01f616e45bd85b708b6120c34283bf092a005c4ee84230d4a16623cac90f13ea473c09e845b01ae12548f889d48f17153c00b46a78c863fba301c3bd1a21086e03b807900aa01ec029805713be1e2c10d8a01004a278439387150c7a27c403d807900ee015c029805510d21a9c1de89fd16f2213c3d390f90ef6180c9f946a7804a01147f8842313c2029404f849908b61c544f4863d13e200144ec80a11a220b9443489d100a204f412e8261019607f41b589d512f6035c1c789e5080616fc2da86a70b311e2e03b807900aa01ec029805713be086c500802513c21c9c052809f008a126422d871513d218f44f880a10e924fcc487860313ca19742df85b901f6214409d83bd1a22274210dc0250436278238ac02513c2166c04f807b00f201dc02b8053014a01543c593f30e5a3d3424c845b0e2a1cf45008d430f291e2e01289e10b36027c03d807900ee015c02980a500aa282c3c584990e4e1cbc4fc8197832e28023c5c45b08ca473c4fc475f8bae1d7a31ec8af004a278400289d9013e0294721865d0c0627d431e845b09321c9c4fc8e4f0f4e2bec33088a88c7b00944f08e430cba180c4fa80a501421a84305807b00f201dc02b805300aa473c4ef87271fe2108c31e89e50c1a18844f68827141118f64f48045013e02842da85c50b2e3fcc4e8460393d200944f08045013e0284052872d121e12644f2845b0b6a17144d585bc804b01ec03c807700ae014c02a93f50c06280431e87a70f2a27d401289f9014602943c587650fb51e563948fbc8f172094a3a8a0913aa001c43d463d804a27e43a187108c07015403d805700f2014c03b802513f21d0c0cbcfff27e9009605180a5032e28043918024832f180c4ee8197105228220cbc40b13a21be4022809f014218f44ea92870816274405080a50f1627c434f86a1032e197431089e91e9227923c5c755129a155c3d389d1008a027c0508197027a27a406b85c718a227944e7884d0cba3732205c2e5081518f617287550c06277403d807900ee015c029805516be0dac9f9825b0e3e07f4594876502920eac31e4603814202944738a090c0628043aa878b10d227c434f866111d91e2e172800513b201ec03c807700ae014c02a800713aa0dac5b0825b27e607f438f8b290eca43e43d38afa8c07028c0528723000e27543ef87650ece2ec44fa457b809e0ddc0ee8b9f222607040df87eb05be44ea21ec3ab0f2a1e4c5b6440b86ee27ca10dc0a3014a1c9c01241d987464d020cbc00513b2011404f80a11169043e07789a6800b043c4f48005001b22bc4f84005800a00344ea8045013e02840ec89d1032e04f406580d7259627920cbc10f13d200141af89e100a2065c4fc823315d2481422d8a01087a15ea0ecc10f13d200140a989e1032e27e4574873708b6044c2bd88a3087a28020cbc72708ca15ea0a9c1dd06be17843a78b9f009e377c77c8117227a01d40ca8197292a005c2a58e1f0c05043e1af800d13aa011404f80a1021e282410789dd17f6353c4d5410f821e2df44f8410f80ee01e402a807b00a6015c002835f123e277c0878045013e02841a08e831355043e00283bd03f22f54500874905ca21a46f7877b13f9037e1198eeb22da07e2002c05500ae01dc03c807b00a64fcc06f89f1001a2754022809f014200141e589dd000e282408789f9239203ec09d89d1023627a48538fae821f00344ea83cb13ba001c5048861077a0d7c37c871f17aa2804172810f0f262f745b68df4821f07e42a782e507a60eac92e92e913c23d3458d890f0b6a16fc4f2400580aa015c03b807900f6014c9f9835f001a27540878a0911ae00144348a00821f01145c7835f013e02844518bc713a22db409d85550f2603ec88c903e800b015402b807700f201ec02993f311ae001450089dd05ca0ffc202838f22f2075441c85550eca086c12a40df978a0d7c00689d5008a027c05080df13a2) (q (ReplayFast.packedGroup 6 0x3f344ca4049938a269406e8167136a21a402089c913721cb401e8039007600fc1f989ad0932125c2d485ab0a5e108c2b5865d136218cc2cb80490d7a032c4ca81c702690fce4d280dd02ce26d4434803d057626f42df83f303aa1a1435d86a70b6e16d488a8647023206fc24082e30806114c08f91971eca16521fdc68322ad0fce15d89bd134a03740b389b50e7a43ba0b3c9b9008227243968039007e126429781670d4a14da0b3c2bb137a1ee44e040dd934a0aec4de8039007e1cc4377842301ba1f040b3852f0929059e15d89bd0e6214da06ec3f3007a0aec4de87310dde111c75f89db01ba00f4105821500ea07440b340dd857626f401e8ebf03fa276c74e89cd232e45e44cc80dd1341059e074816703350fce01e82bb137a1cc4377858f0b160fec75f81fd1d3a27341f989a1165a51d44cc43f3807a0aec4de87310dde163c2c583fb1d7e276c8bc87e910d208544da916507e626c21fdc03d008227241a48baf13320d443ed899487e7198415d89bd10a20fcc1de89ad20560fec38847e9857626f401e8ebf03fa1cc44ed8e9d139a1fa4877911503aa0b8c9e4840718ce26641a48b2d13411fa601e82bb137a1cc44ed82e526091e56982884905c63562250c72f192d076601e89ad057626f439a91e0807b00f43ca89b8807b26a402089c90fd2265415d89bd007a00e401d942f094226948eb899d069e0cec48e81391342266406581d88f2b26a415d89bd0f2a50bc40cc35f123d1fae172873d25b51fa64d482bb137a50bc2f489a5094226e41bb891f0f29128602089c9007200fc2504795807600f44ce833b13421e545af87108fb70aec4de873d008227243ed899d069a266410b92c88fb71cf4119806b022630ac3e047958082272401e803b06760d344d08b5f13311d7e3e0919e8e8b01044e4872f0ebd1a9615d89bd0e361cf43a18e49138917a63a1847b0b9e46e2250c72d1dc9010625089b5008217a44d644a1857626f435289a50e7e2e6c25046a5894201044d68039007e1a943378665136226d49bd8423092e128438d8b9a8d4b01044d6803b007e16aa31ec9b50bd300ec01f906c894301044d6863d1351010615d89bd174a12847d882bb137a1a942508867136a198442b89c5008212ec4d444a190ce26d425089b90bd2170c4e689a90c4233743ed46a597e626922f4c2bb229e26f2250c4a1276a17a41a487108bd317a49da89988bd30aec4de873317322d944ca89a901ae17a401c803b069604e22f4c75b1339128615d875b13790aee15d86a50bd226b4250874513721c845ef89a48e8b17a44d682bb0d4a128438d8b91135200e401d881b10320d242e88995215e4f5c4cc44a18bd226b415d86a50df200f401f93250d8627044dc8fc30e0a1e9c3d489c50e8a39a425087fe85770aec4e4475f8916392215dc2bb0fd2271215dc2bb132a1fac4dc89c10ef62dcc3ca42bb8576267401e803f0ebe0d344cc8031113a26e4a1b8c048ebf00fc01e8d5513720aec4ce803b0922228215dc2bb0bd226b43af88b5136a22a41de8e82916b1a0c7d448a993822e1441589b0857722a44d287270d4a00f401c803f057626d424c8e49180a1c1429789c5138226e43d3877b0e921ff215dc5e9135a1d7c2e58821057522be1b28c4091531d7c2f489ad1047173c575847703f23a0a15dc5e9135a1a9400b81f923be0aec98d47eb807e00f46aa475f932a1d7c3cac99906a200f401c803b007e35544dc87e9027227144e080d70e921dec4d48cf7134a3d6c39393c28ebf00f401f87e9138a227441146a58fd61d7c01e803f0d4a27143ca88a1933222761b591f890f71d2410b83b116411d7e3ca89990ebe272438d87230e4e1c7c4e289a51372085c1b58b59232e1e3c6eb48239aaa26e23cac7eb138a217c4e680070f2a26823f5c75f13921fa601e803f0e464a423afc75f0fb721944e2475f8ebe26e4246885b13991e5641689c08ebf17a44d690a1139a1d3437c87151352019c4d88617173a21941bc89b5138a32f43308cb913491c562e183f48e2324744cc470b860e20ea2f4c5e90d6720ac4e046a5980a26e231ec59b285d17a64d883f38ad63eca196c2f1279909a60028ec5020e34cc4288917065a3f2210dc233235a0d644fd40a5a17628d2050c75521f1027e5578857156101de03b814e80f7353428d880480f32c4c552407795f64c54426405787e60984131822d22bd0156379841b163d014e3b38ab4804f18a4715400d800a009c7c5804c800b0154029805700ee01e403d8005140a086c4ef88e7141202844f68067001a175404f89e10eae3e94352863c813f02844f68005140a086c033800d26f6108c13489e900ee01e402a807b00a6015c4ef809f014a119424a400d84d200344f440a191ce282413489e9014202942f489f10cca184434e45e980ee01e402a807b00a6015c10d89df04d227a40028a050cde17a42ea85df13ca32b44f046a5800a2cbc50245e9800a281435285e9165e2802352c005140a1d4c50085e984d227a403b807900aa01ec029805704361ba44ef4269800a281403b807900aa01ec02980570436277c1348a090bd217249b290fd0c7b4fcc2468a008bd309a45048005140a0de42f48a010ea643f443288230b9a380c028815a8bd30014502807700f2015403d805300ae086c4ef848d13ea) (ReplayFast.packedGroup 6 0x2a5a5c7cb7d1432178c5c788591c7d2e3e5be8a19274a2abc2f1837d16d62aa4559848d216e2aaa5bece31171e28cc5b58aa917222aac59f8b7c97232dac554848d1b0e2aba5c7cb6b1552035c5c78d0d14e92e3e6378c29152d2e0e5b58aa916fb33745574b6b9b12380c5be8b6b02bb0dbc65e886510b61d3410b939300a24adc131925505be33ec815815d24c92dae701886710ca38945b5874b196a085c8cb884d1c0217925b5ce0310ce389442d8b6b08a22a9c4328aaf197229d25bec14f1c06216c4338b6b08a22acc6718a3296d71d345818b6a96e3116c8364b6b94662dac701885b02822aca5b5cd89029d127e38888cf04490cbe406832e832f127c0cb489b8e62226a5b2d367089e024a5b1cb6d21b51e567718d1f16861cec3df8f06832f1e3442f89db0e622db40cb879496c306cc1fe424f8cba182471241df95e6093c0ef4b3386f22d9a2aec55d0a812cbe4838710847b149c8a14021812e0254243802104792cb60e18cf4895b12b42a04b1b9636130a591c20921ad2c860478592963f0ecc06188490c9a024a58dc8d50e892c4e2408e6686e303c41b88bb28def113c37b4b078b6e46847f54b0399ae0de44d180511c062c0c95b93dc960b08b45914b03842e42941b98cfb0b1a0c8257ac74906b24562251c4a324a12bc63a38f0294172a942df8abe94131ea415487d8940b28b48388a5a940320ac4fec5e515a927e63d3946325311e3e04c835f03f230d237bc78f0ded27d610481f093e7061c43f49f18dc22b0a4f6d28515a927a612a883693cf417c2db432f865e16a22eec5dd143618442b58667009111a655586c314ea1c845ad87a708d121b63f48710862f0c6418b82628bfb21b445b45a38bfa17ec70485a293cb1f6c29b49e3958a215c56449e188662cac36f828f13612776359853686ab0b3c8bc83fe865b2b4475c9047181100e601c832c84d300e41344005800a0d520acc00502b124b6002892c93b3001471949d5800a00e467749d18072001485840618072001403049cd800a406a05ac039000a02d2081c039000a040a4e4c005217d271601c80052169270601c80051de923d601c800511e926f60028039160d249e01c89268dbb00e400286dc894b001425249b98072001465f493b800a24ea0e4c039039126de01c80051eed122601c8005091119b600280390cd9006600280390031053601c8005029926d601c80051605168e00285a2806f001401b49b1800a4bc24d6c039000a3bb24d5c039000a3b6a4d4c00517412696002921c8a17001428549a180723222439c00510e51de60028778933b00e48fa47f7800a00e43fb4999807200146d44995800a423217fc00505fd263600280391e39230e01c88c292f700e4650489f800a00e444f4543800a00e42a147ed800a00e43f64977800a00e46324973807241324adc039000a3ad24a5c0050072308a4a4c00522e5247e0029170923b00e40028cf2921f00e48a84909800a00e46cb48ff8072001471348ed80723a5a465c005119514c601c853091cf00e4002895a91cb00e44bb48d7800a252a469c0051f31231e00289e6918b001480e48b5807200147ae48a980723b72450c0391d4522660028ea8912b00e4770489180720014766488f800a00e4767488d8072001479b4889800a00e472f487f800a3c6243ec039000a3c2a43cc03913c514d601c853490eb00e479848718072001471c400f8072003a436c03910f1206e01c88708fd300e443a47db807221b23a2c039000a2bc2388c039000a2262359c00500722252354c039000a21fa352c039000a223a043c039000a021a31ec00510f916ae002889080c70014031458f800a22322c5c005160914de0028888892b001457a41c595ae071441b447f8e76486a1c1c3431b0a0cfa15dd1150ba625ca11bd115207907664db8a6c834b1d5425b416786d64562055c743015505265238a5d08fe382201dc1dd0b9e00ec813413583a604640a840b9800a00e41778afb1c120efc73b906b215a145c71c80870172236435440dd83862cca024c039122e346c11b403d800a2ed401e404184ca00fe1c1838902f2069201ed07d22e500ee2ab8ec1257e4f4a01cc0411392012401c803b007a26741a78031132900f601d80390692012415d89bd0e1208cc04b84790bee270201dc0390692012402089c9057626f44cc834d133a1d0ca424039807600e402481d9137226b474e89cd0082272415d89bd02921d9c83289c4807300f415d89bd009200ec4d68d1f0cba11ec74e89cd007226d46ce89b1264621343d39428807718f401cc049007a174c15d89bd007200ec01f874302ce2664018836b132a25ac06e89ad0b5604ec09c865d038e032c6cc8d5081bb012415d921b1379012615d89bd009200f406e80911331037674e89cd057626f409a80dd138a0aec4de804113920d348e3899c87e7075c1fe40dd81ba266402089c91d3a273415d89bd02ce0d344ce831b055e26820b3ce9d139a0aec09a89bc81bb012401e82bb012226f2024c03b007e01244d685a90ad61acc4d84049934a012401e8e9d139a1d144da85bf01ba26641f9860b19ba059c4dc43f3807a01044e4872f007200fc9e1859082cf0aeca3a89bc81bb3a744e68745136a0aec4de80dd026b001c4d0831b1239037601e85bf008227241a68351133a))) (q (q (ReplayFast.packedGroup 6 0x204c0bb809f105620bc0a7862125824ed42f2409d884602720bbc8130cc215942f985e50aee18840bb85810846214c9e08da71bca0dec81d4853a3a648da0bbc8130bca15943108d9d0eca39fa059c0b302ee05822f2c853102618842f2809f1232204c3308e09029e1884416937314f924665228d41149d179640985770c42019c4178f6b12322cfc41585e519ba49c248cc82f029e3dac48c8f5910252466409862119ba361c51e4859905a27a2429c8530aee204c42c8067105e053c5f98b831b0e18847048a5519ba293a42cc8531026027c3308d87109a17944168661029e382452a83f1149d214e6c388530eae204c1fa83790b9a2e0c4af885912322d7c7fe48598aee019c42c914692bf15dc22592dd10b22462225cb5919f6112c8cb4919986e28c242cc859186e292242cc85901ae30dc50b48598c4221646518a1690b3188482089691076346c1cd8917039105060a781411469204e42c8d8710262aea43bc29112592166778809e9027204c30b923f10b21d349c98a9923aa2adc78087a71cd6116c43b48598c2e159458b85829027185c41b876727722ad232fc38f1969177e1cc8888870f20a403c434580f20d141c393651cc201e21c3c825070e413c865905110262a7a1c3c3870baa2cca1c3c825151e20941c38a21104a29f4413809f0aca2094219903114750e1e42c9408868b01e40adc5df0eae5092094d06515ad01e66c3815b00f22fcc1a28abf0252019c8fd4345a74e056a03cc12912322a9456d815b013e01e43ab86e915a2320c1c342a79e2225ca0adc15b054e3af404f8a8302522a541ee8ad1068a2e8c01790c715490d161538ebd150604a454a93a5157e35c465693e715490a9e0948a951d7a027c2b283450cb6289c153903114810a9e0ad83dd02b60d745418129152a3af404f8565068a196c5648ad10d861c8415345e3952a11446a0415b950604a41a285e300a2197c4af815b17472ebc56d495f825224661a2895e8cbf178c48c83450252172432f8ab312bf20ac806465f944e296467e8aa48bc724642f185d102522a9455f8a951506361c588865f156620bc4af4a01912a1d1248cca8321fa2b6c1bc8129216e20744338ba28253361c094475b8a1e1acc99a41298eb604a4196c74117b104a6094875b0e822e6a094caa50eb60cb45138345157e1d045d283790e660144582812914b204144af882f1231257e52c83eb9876053a094c3790e820fac0944919a14e027a408c53f00c624623adcebd068a0de4399918b0ca247ec55f47338bb2307a196c34519223d7c3a9832d157e31648fd432d9ebe32443a9871b191e0d14863832c8a4f149c1a181c3014d0d163ad834515a24d946c39320868b0d1452c87331d7a027c3ad8aa512be2a0c6c3936515b62afc5d78c912166289a1a2c7331d7a027c3ad8aa506c6044c11990a90689195e32b8b9a8eb7361c4af8a8315b61c548f48ba30eb62ec441792d9102228044274bb192be2a0c56d871523d22eba5d1cabf00ce2e8a5d7cabf174711446b88cb897433f2c537495fa7f6257c5d18a59154a1d2c4298a27020a00d40458abe92bf257c5d04ba3a4f22e863a58ba11e1e00d47b84ba1991e2964552874b144e041401a8abf07ea17640454b9d9e5a04da5c8c82d14dd2e3e06880d913c92e36692876297073de4332911f153d01ee172873d00f61c3a5bec36d28692dc653b943d156d26be75689af23312dae0d588f495db3cac18a49af8f52463a3e4c47d1af5147e077851e8d1b347c23d86890d19003e40582eb05da1b8c00792a08c9f193c5ee451f86ee147a358c8ad0e2111e623c854d097d097e02783650216005c117825f00ea112426084fd0b2110fe08b8aec8217013c1b287c900ea042c21f825f0456498c358425f84be0a5c13047c988921514260446986ca377a1becd8914c10dce92e854f0aaa3e4c00b42c38c4e27720a3c7af0e89027e7178147013e1144161918715550b0e0a3809f08a20b0c9d38a748587051c04f845115662dac554848d155e218c3a98b8d091636ca0a3c147143232443a98aaf1ebe2aac1be8b9116d62aa47fc848d152e12ec5594159809622143884147828e0b0c555815906e63524234415985862aac0a3815906ce43dc234cb97155e2e3c54b41599466051c5e68a7505862aac5be812b013e182c4b68a4b0aba056454b42c3974a051e095814714660dcc5e5805108d20b0c3a083ea858721945be81471466472c5b58aa9155612ec57b82c3156511a60a38a33179604ac04f860b0f9211a454b855da126157469e4469828e28cc3e48b7d1796166c3488b6b155211a48e547c98256051c519837316fa1d045cc8a970f921d0464c87a716e21c3a0a3cb6b02560be45ce8aab07ba292c3a08b83152e0de44d78051028e08746d74b9d97062a5c4328aaf171f2dac5548ff906f22e425c1c4bb0b862acc8a78aab17422e725bed25b154d027e5c787411556027c5438b83179a29d46c38379172e2df454b4b8f97462e0e4328b83171d2e865b5848d15512e464088a751a6e307a5c7c85b15652df65b58aa91ff22aba04fcb6b15522df450c8b911b4629d42198b8f013e15dc8128e790ba2480a5c8cb91173b21945574b91971e027c2bb8b6b1b3d027e42d8b7d1432323c53a8811013e2e3c5538b6b155245a474f8aab1a5e) (ReplayFast.packedGroup 6 0x292c1a48521152e001c53083cb1ad634445558aaf0e461c2c53a846520f21ea4667884f16b61c1433c86cb0566127a385c09f15620d34525834906a22864200800714c20f2c6b58aab1a222abc39185d702a60c2c55487670a471b84182c305107114862eb8fcc8803027c558835114320d3452583490802353c2904401950e148c20046f395560c6c29045238692027c558834d14960d4450c8a970de62abc4b6800725aa3e5484d870b14c2162c1e58d6b15561c8c38988390ece2aa466787a90a46054c8478d8e8ea30acc3824713813e2ac4391838f106a43646db470b8e16328a379c8a3079614860038a608a330b946d64401906611445568ce31bf90eee85e8710871b079c1788332866b060c4ca430b8d862aa4162c74f2201093e0f1849e849b1b2c3f44039885a1b5401c880e84831d9c04f8ab10e5215e44b69135107210cc824886f051a4bbc18586c71361064e5a592a713b90446173906b101e0d8489b83350222285c95385a9118a3b12088c2e701ae2e942c140e98e6a305c3b291e11a2604443c18ff5048203a43a88193077a2f320c9c2410e6a305c0888ff5058a1dec3c1844d220217648fb86f310d6064a120c735182e04443bd844d28821d7420041939a2603a43a8819304990446689844d19f61cd488085db0bb21bcc0fe9449182e1d94290915b0ea2032c7a58241022203a497680f9049e31d413b838f10722b745768a4084ef09dc1c6424f8e6a44042268cfb2892305c290915b0ea2344c08880e9280a47dc8f085db1e96093c5dd41118e6a113429086f308ea044412191ce84831cd460b844d289214848ad87511a260eec1208735169a44042ed844d19f6305ca24852122b61d447a5940501f2182441844018e6a113437984750222090c38942418e6a305c22694490a42456c3a88d1304820eee03893cb01d2209c28c944084831cd488085db089a33ec60b94490a42456c3a88f4b0bb247dc8f086f3280a03e41dd8240849b10041268402848320c443586091c0e385c6a9824108012f36305863f18e5148639a8c170f3a0b14226878d13b6344ca24827713a614845e68bdf08ea03a43a8863f10612f7e39a844d0de6305ca3691cf0fc6378a5e6c82f0a3251040748169019206fc1c645218f8245da28cc52109b90b160ca80650ea109de1628276822347dc2268735182e0444a208519274127ee19e89fa9797082c39b8d04978b01c42df9162976b1ee44004bb3a5023b2c47a4bb1a50201223a9c2e509e6024a2bfc2e507fe2ddc87c81b50f8104ce0998542883b1b0c6028463093d01de5d88cb30fa21d4c524857f149a01dc52787671b3a32648f3809e83030de4399407782ba291c0c0874100ee107452240778fa215fc5268753262a32e4308809f23ce20bc03b4bb19b0e29523a9c1810e822f64523815d229629622bfc1810e820d140ae8b9b148d109e21386de830315fc3a98a4d068a17540c0883307ea454a3a9ca511b0e1d4c52a808914911d4e1bc857f0b862ecc5cc457f948e057452c837921ca1d5c522875314aa1d345278a51176215fa5d9c7530e9a0de45b39152976312ec7fc8a488aff291c0ae8a5910ae29541a28a4d00ce31542bf8cb890eb346c34c8837107621d42758948975f11f48d34ba9842e0d649b580cb0b0a202432987011b9208741f24ba58c5618a42c28311061e2fa40f4839b174743042c741e18a9e155443487ef232e2ddc0da81db014e07825acc5c708f61cec64e8cb1024216e25a2ca1914c20d3c0b883bf05de257e85189c4923339b4568486385ce4042429c08711bd204e10a87388feb2aac4178a668e73174c88a8efe8d37042c98380168c830ddc6f945c986ae15542a781f9003d004694c885f002219042f280110c821724305929910be1e9c55c82e506ee200c203852f0c9f071c35046418b924a643d38b6d09fa1902008d29910ae217c3d3869b10922db417290f9100600442978555155a2ae432786611b151a6e94c885f17ba075c1db85e50c9f4a6442b8ab910be1e9c172837711f24d5c1de8b6d1b6200445c28aac8c830b9493445e585ca4d122e8c3fd0fea10022e4d2990f1a2f743278ac30c82192c55c8acb151e242455645878ade12521bdd0230a6d0d764168aca847f4e3c864415d82ba219c701823f1ed60d740ae905115360dec5628867013e1ba45d28ac0847f05741ae823f20a20dec2bb8587013e194c30b91090ece2c3c53f45878aee1ce40ae437b86ba05744318d4886d3005c2a786830d5d0d760ae886728120574433835d0aee20cc1b48379174a20740338d150b92027c8a3935b0c2e44343748fe886d30d7411f8db302b90d769b2815c847f4e9c0ae41cb805a00a42c34177a3ca16f20aecd87102605745c1817706d248dc4268ee71eb23cca0ccc2bf002d05de0bb81990e82086a0ccc17706ba4ecc0ae881310664d6c0bb9259077a43cc5d4415d82ee204c41985770c42066417c835d06d2019c04f8661047e35fc0a7815d205e4084666885107820f0c65c869b1d421acc4c091c5158a072c29b87731a9505760ae93da86d30f740bb4367945a035c509419982ee204c2bb83671afe06641ee8067013e0da4516903314250da6409857700ce027c330862119722d120ccc1771066204c31083690332174467c91dd27fe29e41438cb882ef)) (q (ReplayFast.packedGroup 6 0x28cc7a18ab303df001c6fe41e590c22db457e83ff03b60792093c1ef044d03061e68cec813b049c5578e31013a292c2e482e50182497434d934903b6133a15ed2d5032502760938aaf10d202743d3884f15f60ef453083a303eb0b941b583fe82cb05a413b40c186d60af204ec339024e2abc71885210d3607d404e855708950276718800508a2049c55786910d3607d404e837f143221a4402925d0eca20dc41c80c118fe2aa2060c18705f225b436881fd051a26541cf932b11d6202440586c70d8a22c43ed816501fa3b5c06046d196521cf4555469b871e465c41c85550eca4972290c12705ca2aba281c7710b15133e6e88aac88a3049c55782e50e36049c5578869100a36c46b9919703ea112e02881e0867338c40938aaf078e21440d6884f0f4e06740028e770672298410e8aad0896005c1e6827121e1112e7188127155e0f1c4288099035a001473b8a610746213c3d3886905ca4d241bec37303b63742093c37d024e292c71880050d2225b41bf83bf05de39dc04e8bc9215a03ec1b681dd172a0c2c54343ada24a227a093c12705ff0074530412785fe2aac1d6884f10a21e9c55681270cf22a5c8d683d103f246dc6fc8c9f23ca2dba093ce3105fe2aac1d6884f155a1e9c7dd8bc906fe1a444b6830b138a2a1c2cd91ad0e1202445f8809316a60f4c265812700e6440c3b143ad877a46b217fce310d2225b42468bd50f522aa442681af075a292c1ab801d14c20f0417f830b099e2a1a17fc67705fd0eb6718848d15523a945af8a60867f0dac2254313a7a6405217fc09f15622f543d48723077a0f0c426833f0037227c10e801a813b298404f8ab1168a0bbc835401d905a0072002c2ff075a02740028a8701260c4c3218247069208246c1831c86270c4c55782ff013a001454386910692027c558896d0bae174c50c8a75069e1cbc525809309be0eb441b8839071e27cc146831d072e085c5308aa916520c6c55543ad86262abc17f8005150e1d9c290431385fe02740028a870692027c5588869015628641a78a4b0b920b9404982bd10061dfc55640f78126190c2e488691fde1adc07b83df18e2091e5d38b2084830c642c940f781260b941ff81f901524ba2055c1dd0bae1a9c8cb8816800b027417f809f156202ac525834f143200c40ee8a7501ee2abc9a4887b232e2aa42aa872d000903de04f8ab10156292c1a78a1905fe00c453a872f01ee090455440f78fa2027c55880ab149602741a78a1903ba0bfc01882470aee0d24419821706262aac67d873728ea015407b8ff50a061c3c84b81448627091c0558a4b1d4a2982055c577013a0bfc04f8ab101562aa493c8aab113a2abc39187a917522ab4211936686173eec35989a88157091c530809d05fe027c55880ab155e21a417285c9000a1c6c38f8805179e2aaa002c2e5013a21a41238a6105fe0be41a4896d057a2534402880314ea1cf43b28c79000a2aaa15ec7a7075902ae17c809f156225b4394876719ba18a43158f97000a15e45559243235a26c41e98aad1d8e02ac53a424785fe091c5af8aa8848f0bfc04e837f05f20d2404f8ab112da091c50c834f14960e8c1e5831b15560af4557886915dd0af6361871f25a21d9c66e8bc3107218ac1468994848f0bfc04e809f1562091c52582bd14ea07741d1872d26922abc120c76704823b1a155c58b26a5091e04f8ab105fe027401881dd07460c6c53a9349155610cc557876722cd027617f8833048e2a1c22882ab1552085c41d8837071e1d94908809d0de90aae17f8349013e2ac4155871b0e5a1c7c53a8aab057a292c8d689fb17e10af604f8ab1069e00c450c42ab848e20cc22888370ece2abc3b88773154e027c1238a8715622ab4419845105fe0d244b6883b071e0aac368843314ea00c450c834f149601b45559043183a4a043ad932d13790aae2c0858901962cf42be4247813e0bfc558824714960d3c50c80f1057a0aac41d42bd86462984553860b23d630ec54b42ab871e49ba123c24714ea0bfc04f8aa7156225b415e8aaf0e5e0c4c50c830b14c2024c7ce8f9709be16ac46f82ab0a432aa4267cb6515590aae29e87671fae325415582d086270bfc1a4837120723ee455442bd85fe091c53a809f15622bd4554872d155a133c6fe424785fe027c1a48ab1006228641a78a4b070a024c5548073048e2abc3aa82e50aa60c4c0fe8209057a2aac361871f0dc2133c3b28a6110020e8c1e58d5b1b1a400a15ec0910579133e04f8aa7156225b47ce8943155a370c0368aab08031b0c60e89bc8627027c55882ff006228641a78a4b0126091c557855305ca1d54224834921220c7412d838f0456023c556877f099e20ec3058506848f027c55882ff006228641a78a4b0126137c1c28aa9154e122c2bb896d0fa20c4c53082470ece33743138f971072163c1c788fd249e07f46b6431385fe0d241858a190bb64372185c2ff0692027c558834f14962d7c61383cb1ad62aa40fe831315550bfe1a4809f156228cc1a6835114321004290809f154e292c5198ab10de6122c2ed851f087e1a6c557825f0e861d3c5558aa906161d9c8b3920b04020bfa12fc5db0a3e10fc12f469b8bb61d5434d443f83a610fa379ca4b0de62a9c53a8a4b000e29846a78a971c4a2efc6668d63122e2daa290c401013e2ac41a88a19069a) (ReplayFast.packedGroup 6 0x524196814106de00d42458287104e281c1d992ab000a1c6c1b18e250e82056c9bb86c3156e1834810415b850e0cb44138149255638941b1834508aa056c55a43639c760a1a1a2d0a1050f01e40ae8344829305240ae807921420cb40a4815d00f2209c1b18455156a0a1c0ad4363828205240ae8079140e209c002803509161c6c1d9885b10ae0dbc9bb86c306c61984306947320410d8e1968e34829305049d5832d02820ab41a28079104e281c0ef8148868b0cb45488a8902823c140028d9d0ece4ed4545432d868a0574419814121961d049b28d871a4d0506196914b02810cb62e6832d02821d041ee8b9b06c601da1bccb0110910cb6196814086c72e0c15681819c12053a0a0cd87030220ac0c0814100ce195c38e8b9a828306041b1882700f20ab40a04363a46e06043488067170648e45ec418183020d8c71d818106c628bc1bc807886c70fd41b18005055a053c22c8077077e12a403c8f23177e28c222cc45909530fd44128a3b000a0ab40a790a11a762e1c720445987ea01e45db8363000a1844156814f08b212a40448ce3146112a6156814f000e28f222cc2ad029e001c51c43f58b861164956928307ea00141b180790c220ab44df814e88b30d8c2e18005055a053c22c904500f23c8c80244598b8600d424584a90aba1504256850126e20fd422943eb9cda01e21b1c36308b20fac51d445995720d8e0c0836307d628bc2ea900487d70d141bcc2ad000e053a1b1c2ad029e28d441286508303057403c83451c6a0014306815d00f2216c33081811c06056a0c0ce9b0069056e0ae80351972278a01ac2ad029e060401a8a7102ba01e4413915502b628b41b18a7b1c8242842ee4363806a0604538815d229601e20adc181006a29c40ae8079140e056c3a08a7a82b7060401a8a7102ba01e41a2885714fe209c0028459199d00d60c0815b06c601dc156814f0e9600d41bc8cbd170638221b1c74b06c649e47878b4f197a019c03c800502ba2a1454686e91521056e0c0815b0bb21d5c6c38b4f07d5176639f821b06c646242e6c07902ba0ab40a78007145d056e0c085cd00ee056c8a58079274e06040ae8a85055a053c61d8a8882b701dc2e685d907d6056c0338e25055a053c70480768bb3173403382ad029e33c47128e088b9b173487e8bf30b9a2ccc1f5c07902ba349a0c0c18107d629cc2e185d915ee02b440e83f5205d20761f58a730bb21cce1b7874117311c5633489b68bb30ab40a78a2d0bb2216c328c00700f117661f58a7306f22e5a1f5c2ad029e0fac2ec8a77068a4bac32845d9a272339c2ec8379133e20745b38867242d0fae1f583630e6639c41f583dd00f20fac1b182ad029e361c81793b30ca3001c51643eb80ee0ab41f545dd8d8629e22afc5651e8512ee4158004855b256c2af84bb0bba20a415645dd8bba2ccc03c45dd8abe12ec2ee882d10660fd46c392328abf0d140ae8867138635d20a5c14b1e5112ee6c3895b097601e42ee87150ca220b412a855f12da0012328d3a70ca11c564148715127126be765864a905f339450e45dd8e82256c5cd914b06f22e6485b82ad905e20b403c8b83000a2a7c15685dd00ed268e41780048bbb177485340a98a0a02a22eec5d5020a17724ccc50509ee1d8a4b6cd9d242d0e1e2e18eb2855b20bc1c3836312b625b46f282ad17f603ec4d18833000a2f6c2e190a717062a645508c431cf925b61568005105a258e55c861113d10ab6156895b905224e603c815d1ae924ae0a78a6c90e3162c88b452b918e0bb429540b9a28236aa004cbc905de02e40048870914f176c60746d590121b542c240db8b021624404856901b6229c31e828d05221b922d4d33f0b5123ae17687e8918b19ac041884c91470ef477545358a6a276434f489992c600fa43dc2331bf207e4775483f8e021c14364846a892f10cc24b804b06a240c43f2cc7d13a1125e38f86c3165607fc100886f0866126c24b84eb08be1fb45c7862313a2161236ec4330d861c7c29e911d22ce08040ff89d509361b7444c91ec83df0a2c16840059c6200140f747ab856623d234dc62510f21a822fbc917176514ee1cd876f107d0e7e3d5899885ff14ec7bd42b981fa256a04fc1830b0502761e28bf6803b0a44475891312560e7c02f818302fe0ae43ba4005800a2aac00e8a4b155a0274553882d14c237146668ea5155e00145558e2f1566027c558809d154e25b47ce887a8573162421982b8800b2ab437c8e2f156600740028a4a803b007417f8aaf046646b42fb83bd0fc90bfe34d801d9556007417f8aae803b38bc5598aab013a2a9c666809f156225b400e8a611f3a370c43dc75d10f50bfe7178ab3013a2a9c4b689c105fd02c6058881a8ccf199c41b88390c4e0a344d6487b913a2aa22fbc357013a4cec0fc83bd239a1f444278851155a26bc24185f68fcb02745538bbf152d1d764a189bc800b37f417783bf000a0274553896d1c1219ac334906b136e25da389c1f71d7d1c2e3d4907908ca2d6c38286cb093d1bce23285438d6643b42a146d18bae0d6c88d469b80da2ab2325c6a9127114ae2b7880e83df2ab40f78a328a431f8c3f288690f262f745b6864b03b6100c35e82cb038614ac00b44cf90d2374c5b1445185ca2e22225ce77214603f424a43cd85ce41aa19cc5570e8e1ff204ecaad013a)))) (q (q (ReplayFast.packedGroup 6 0x1c5014af78b9632c257ac66b0cd2212c3ee828b05522bc642982d295df19843088bb095db374401a4649905a290a267c86916da0edc1d48bdd0c92155495887f920a6133a07cc3b701f11e463d487230dfe203c66785670ac615a4289866b0f212bae25d803495c71e0c01a42c988161d5417282c903121efc0634ae18eaa0b9404c854d1e6a062256fc82500692b764308d570d812b667958831257a1eb4596840a95ab217c172903f0f262f745b686408f3315ac780891705821e645928b2e92df18cc4b74089959e0d4450f808914450abe56982af14d12b3e2548351142d2b1e3a780768c6f182c8418636957b46349f283409567085c1ac83e4933b41cc4ce4ab1890e30947068595043234aa557c6350c7201d2556c1d50f811146434845095570b7416488029553153c33f86bc954f155c6704aa38e9221a417281d51822319a54bd1970aaa1aba1a5c34b07b92a4e662924b1d210976172825d05992a1e110833a95031cc453689ed1a8a059253ac4470ddd29b639b8dda94c3198443a4a578cba195a525cbc90e8928fe22a85b48d131a2434380169467217c75548c38db2366c4614a258c4638a2409caa51ec62a523c8c46b120a242c40d821f0d511ce640987390f222bc249dc107103520c66888f2a8a4f0be41a88857000e289a286c11b15d6149c74744e78a1a41fc273889e89d71f6427587dc89e3171c9e99015002d0b1e7db82c71315056e9e98fa880c320240ad405b80b60182169c4f105a5000e175800283bf20340ef457b8e7a15ea197c80b065d067e332819e8d2b202c5f4468f8aca1a522f9c5f30d1d1a2e2f988308cb317cc34544dd8be6196226cc5f309b905ce2f984d882db17cc0b9400582da00120b5c16b0009134626880048c7718ec002463f8c7e0012266c4cd00091a2634480048d031a04002467f8cfe001233ec67d000918e631c80048c6f18dc00246358c6a0012319c6330009135626a80048d0f1a1c00244c98992001226bc4d70009056e405815a80c313b40304003800624ea2bfc83325490f361a683cc8af70dac2bf43ef8bb615ea02bc3ef00ad1fde98b87f68d1b1d543a945e38be6178a2efc3970bbd03de1b580f68ac31a34743410b8bb6042a142c86905090a661af82988ab7156c2b04a198b8a0452503c2a127190a4e20d829293f74c642ac41638ba6058a4f6c7492129278e38f8b2893ab00a45c7410380b2040a355c7550d550ed643083b4818f1d0c063414586d605124dac02d136926c601589b0939f4f4c59c451f8bb6147a23cc73b08f1271e3a191fe938717044e749bf86ae49f24dbc35929210a6e032829a936722bc7df41fb8e6e07ea21ec861087926b62e98d98933f0dac6a841138e6e044a4cbc755260d261663085d492db1934803495b8d0a395a49cc48b26c5229e93385c28f472f743d1486ba87e0faa433d4590bb12196a3584a890b750b42ac4857936624aa415d2490a81209e963836e903f48ac1fa481d932e17523c4cae107e91d6657183ea88831104804406b8f8201aa3abccb9185e189c3128f95122e068c43e46098c120012358c72708ca3e8c78987b30f6a1ac23a6c9a314551cfe7d493d3045e1cfa3a5ccf7089a176c4e3879c8e8316f428d8c39090d1cfe08d836506851cce391870081c3417c070472b869e287a01ac03513d91c7601a922883b300d40ec4657806a1e22329c03516e9194601a872a8be300d493d45ef806a518213cc03504f117b601a8df68bd700d4935427d806a09f22f3c0351cb9177601a85e68bb300d455e45d5806a26122e6c0350bd5170e01a8a568b4b00d456c455d806a21aa2acc03515b9150601a8a80895b00d42f744a9806a2a8a22cc0350bd9115601a85f087eb00d454943eb806a28fa1eec03514490f5601a8ace870f00d43ac436f806a2b1a1b1c03515bd0d162c882db8846459a12ec25d06ee0142156c20924e90a1e33084ba84e320b44954253805a2594652896883bf17ec30081a91a0d06c65208611146906060478b2120b216520b0c1610bfd05765688a59272e2b220adc6c50d8e26b20abc03514ae2a8c5868a24829f13ec70e855881c303840644149954a48d42d2414184e20f5416d40ad8b02160c06a89b480f300d456a40778bb64402033c71f0e4e28dc4538a2c806b00d403b82ad00f2060201ac3dd006a02b40024035806a0fac01a81491582361c566814100ce4bac1f88ab682934ed40a040ad806a3da203cc06702820dbc05680790b862e643308005214a48e2056c06700f2050497580350e662ada03cc14100ce4bac5c140358df2050403392eb06de00d403c8f0d17ca02b440f815d029203c40ab838704a6465c5be41499b0e019c0a0814f282101e601a8d87238a050403392eb00f200140d880898112286a03cc0351b0e1ba48e2403582561be46c3814100ce4bac01a814f02b6052403c9217050e00143088cb91b0e0504002861105f2077a196c3bd26a10a1e0a080671b0e053c62c41df930221d20aecd8700ce05049ad814f8e9a2c0a0a4cd87055a053c412814900ee0efc94d415b8282019c975836f02b6209c42d8b971c49056e6c3814100ce4bac1b78b830b862e6491c93b723a105260a0806725d6077c5034067828200d4245832d0292056c42b8865167e01e45fa806702ba2e0c32992fa82b7) (q (ReplayFast.packedGroup 6 0xfbc7428bb500690fbe3df8dfb1001031e063809715c109ae57e83bf04d6019c1c7834906960b946d681750e7a2bf41a688510cba2864052426b95fa0d341df817500ce0e3c077834b07de28d44278e090f4e28ec32e8b330bae17a41fd8b2f0b6a16dc57684810232417c16c826b22f644543b18f8f1d150fbea348afd069a2d6c52089551bc21c5470442c390c24d1442482df1aad05d601a8afd069a05d4a348a391d4a2cfa0bac17500690a56354892f0d6618848a48291003a1dd47ce81c190f245020bacafd069a019c1c7834906960b946d68a35025620945208aef0975019e57e834d12aa20cc0ba88270f0628d40338a3914761ed43d98825148242ac41c883b1b8a1dcc16140678f0605d4413806715fa0d341a581c110560a54a348ad914750a5657e834d0f0628d40778833052a1e9c1728801146614bc5208d1915d5070651a85e9146230ec6004057a22607040df89ad00ea0fbc02b93308f072bf41a680ef10661e9c14a8ed928d228ec4128a4102ea3604413429582ea209c419878315fa0d344aa834b16061cf451c8a3b0f6620945208b31146a07742eb883110d20a541de885121be197431986ba966320e441d8dc50ee6189c4de42958f060d2c43285c510662bf41a68b030e7a28ec3aa82e502ea1e9c077834903ba49746d686a7166201d414a87631f1e0e0474586a30b692c0e0ba882715fa0d34a348a3b104a36045204aeda7a6520a56cca35104a2554520876715c505d64198afd069a05d43a487371dcd05d63c1883315fa0d344aa80ef069604ac1a48a751a8a039456c946914763b9c3d8882501d229b452086ef105646742278a3500ea05d40eb8b670eda1dbc6e2887c95b30d2c3c180ef14ea351407288330f4e2bf41a6834905ca1ffc400886910be14bc51a8a411076182c2cb8f81089e28c40528d8b1679019e41987a70f062bf41a680ef06961c6c56c8a751a8a03940338a3901d229b4415919d0dde1cbc2278a3d05ca2004732870e95b31c6c57e834d01de0d2c413886b0e5a1c7c1728801105628e42a680c690671e0c57e834d01de0d2c419871b16062bb4413886b0e5a2b644154aed8bae29d46a28aed01ca290478b859296072bf41a68adf148220ec0d88aea90671e0c1a588330bae077457e834d06922bec5158829148221344278f170cba0ef435c88310a5e51a43ee8fd7059e209c58183fc90672bf41a68afb145620cc4148a4090672bf41a68afb145620cc41d81b113452ce616480a095db19142eb8591089e2d8a0f7c53d03de1c923c1cafd069a1e0c56f8a408f07207c41d861715fa0d3479346999a6635843a244ff9e8a2142143c84d194e1a62077c34b15fa0d243b284ff05ca1904143834d148203bc51a8d831b5903be1438afd069a0d2c27f864114821e0c413834905ca2b74415872d0eca20dc41c93172292182c313881f1362108c57680ef0b2d26c636f86e70d8e0a344d84287869613fc5a685d906920b9457e80350efe37440eb8b39050e21425c3c3c5078e21f25c1c92b1e4612ea5a6c34b09fe2d341a5834909fe0fac17286411b5a15641d38b44969b374403c464185ca2f7442f864095bb013c3aa8d09053e098a1a5cafd1e560d2c1f54305860a1b9a3d2c565097513fe3c184ff0f4a13fc2f347a587d61564138879a86130c24763479f8a721f7a29ac7b105a10a860ee82a10f3513fe0958783104e1d9457e8349069a51a44aa8b4d15be290468a85e9146213fc51a80a519ba2144313862506520f141e385350b4e20e4146880915fd13fe2f4804f03ba17845cf911302aa070427f806526624df227fc7430d761ae402b855126621e92150c86105421e7c27f8adc969b2d345adcafd069a39425a6c82b15fa0d344aa878310d651a4413876514822b8c51a8b4d16b6175c66e881f0c562d3a5adc3490f0651a457e834d14821d94413886b12aa20ac5718a3503ba2d345ad884d109e2bec32e83bd14561ae427f87a522f24cc25adc06526fa213c1de9330969b20aca348afd069a1ec452089550f0621ac4138765106e20e40c382030fbe1d9457e834d28d229043c18839106e1ebc413886b12aa2b8c3cd83490c5a3e5c59fc82d145518b6274852f030e182c51a81dd1482255431e899512420efc704894b0c5a19745a686b884070a2443982d3191610c446e86c704061b9a571c53d09421f7c3d88cdd0c4e1894439828910711e0e3b28afd06922b8c795834d167e1dec7fa87830f0e51a40eb8b5b01de147c4158b67233a28d25adcafd15c60d3459f878314821d945ad881e969b29044aa8b6710a228d42e58a310cf20c2a220c04f1bbe37fc5e592ed08ea110259fcafd22ba2b8a599cb3f146117463ce81d7074e1742571cb33169a0fac571855904e24f2a5bec0c116892dd608c85cf1bfd2dae027874f1b710a8616f82a126892d9e29e872f0d2229042ae87df059e360c2034b5ba21212ea5a7c72f1072426c3ec8de1051221ca5a6cff500692d16003892a8c830edc3204b3fa1be12ea138c00704e12cf65df8c3b077a28ac8bc83fc96730ef41df83fd22f224aa599c77b00691a6e60d853d12b22c846e58f95109e19ac3d8869b10f92cbe39b85cb22d6393c11689e695fb2b7c57e4b2192b21d5a581c5d7160108de4d380ef046d2c061d283a7134d2bf652c8a039452) (ReplayFast.packedGroup 6 0x3fac1a3421b9e8620944138271138e086c7a18645104a0a845b1834b053d0a8614f85d705410a7e22e8a3a843709c47a1882510c219148738af30eca07f414f82bb04362c7c69d8ad30dc22a6c3748ac084e319145ba85bf0b22246c4308829104a2e0c93985bf04e24b9c583427183ba1b04906855b093a12bc1384b0787f616fc68f8b06970719145ba85bf21ce02a40494b759e8620a44128a6914a632a454f486391561d140868862849b351c126880e96cf275436a831084970d6412545fd961615942c0842d203e17f40594b1b8c1a008e33085652502247401185810bf6245c800840d16352d3e3dc9034924f1b0c38f8ccd24da203c45487448eb742b44e240238c3e008a059c56501651b6e07183208a1732ec06b86da858f2d3c16386888167160c0598fec85eb245c2b182c11dbe3d8c4078e2d0e8a23d417b82f50162142c493875b025a1a7a5adc11d1e850cae48f832a969f3edc08d821d267216f2015ce77001203ec0958656805300b4014802b220a25524c2c98512a92d364078b8b0dc9265e54e8a1f132e056a1adc98b06b6143230cc5650c324e6a59ec23321520d1a599c4cd0a0d0ce63d3833914f92cbe8568b249657405c51b4b25a0d625da581c5c70e6a2c0a591cf01154116a617394651a8e1b2c3f481070b51136e26d860895fb1cfc508483d8cfa16d23e2cafd107a1f149e9483d95fa20f45e84afd88f63d3c57e4b058b8e1c6c1b18b0388f62f8a408ca6b1302295471182ef215a247c40744e389d6204221ac7450d66162c2528435184102f64638745017a235427141ed83da0892419c59d10652bf69e98af890db10b44364af78d8a2752575d0df153d2b864078b8b16552b7e02d89c88163158c7c28ec51da2490c0584ad98ac609a2408c8110fb928662b28eb08c5f10cc587849b25de14e431741098cf2042476249fd8666417440749e790160b9c178932b13c126b644a880e8fc71cbc53e4303901e29f488e83031da11c3e53e886f151d063e5ee86451f6a16440c78f410d82106c3f1870e92731cdc5824921819a03f409b48f9953e340c53e48eb85d623aa456c033153121960ff86e290bb21c434f4833a03e14aa418c00b082623fa415cab50e5a29da213c939084d209e94c91ba903f207c86f8bd51539117654f866f1e02429c6de856b122e2b0c53e8b2508ba407c0818a20903f437c55045db9e0221343308a9884371c6ca1b83590436176c53d47f989f6156a3f3cb8521be2a62326c24700e916c642e8bdd01e643ea2c6c341234a048c00b8c71048e023c2c685b11779176e38d9485127105b60388b230b2e110c0908f9b019247040b64495895a091c1c1c22b07050fa6266808e879f07742eb86a6874b06bc8a2423984720e0a1c5d38f0b0908f604b823c83b30764407434b8c9a21840ee83a4867718f449042719c9a16d212cc1db07d24ef20e9c635155e465c17187810502101a0ddc25904b61d5402840efa306023a033c1d305ca201c98288f909fa070c0dd860880430084575403b897601e201ac8690c6a485455480c08043019c0108adf0ab100860108afd00ce0d2c0958035125600ec138834b069214641c58d10807712a433785d90c223714024403580ce00842548ca915f9008601d827105ca019c077834b069200d441285590f6a176c28c802124ba15548bc8b4507d50a7624a8711067622b408640218b96344428c82e50f7a1eec6918685079e04d42dd86af242a0a7401087e704b5176e03380350bb220942ac85db07d51ed6172873d0eea1e0e75784f31cca2ed23bac73d05ca344476c82850f82348c34291e2899f133c68846ff90be0f7c95883d91092464c3fc403b84e2019c1f580ef06960d2401d82c90142176442f855900f2176e4168b828913074c5ba40578bb6147c2f48743009e077402b8b9e874b175c906859084e3019c2f381fa8447366c11186c90fd1088e6cd87010dfe088c24441fb80ce15641f583a504e227f2087c737021e1d8c41681fb14da412c13a410f8dde4a3c0878a6d2229043e2eb859314da043a1d2c06715fa2bec1d2462d9bc22134472884e8417082c116825a84e7082c116827287df172c9e98af713cd0e9649582df905a01e2168c2df074a09b49b6408191ba24941688081059f021433d426b934624aa0a3c7b1028d05d66f08dc5028e21320aacde11b8a21343d7887881b71f04387406795fa0d346008afd069a05d41a583bf00ce20ac2f48a3101b62efc51a40db95fa0d341a5817500ce20ac2f48a31009e036ca34826b103e2d6c5208955069207742f09113033a34cc185406782aa0b3c06d946904d6207c57e834d16b629040338397077e0d2c1a4872f07de214431088350fbe4494316415581b651a4135881f00ce2bf41a68b5b14820e641cb8175071e25541a5834907de18a43108835146a07741fe815510561cbc5a787b10f5e21cc31687de82ab013c2f485e102aa444a220c1dd0bc211021f7c0db28d209ac40f806715fa0d345ad8a4107320e5c1df817512aa0d2c4288cdd0cba209c84d884f1bc2162c3d387150d3228d4597886481b709ac40f806715fa0d345ad8a41073205d41c7895501de0d2c095834905ca36b451a8621018e20ac1f7882708661cb4587880925a2036a1f7c1750696019c1c7834905ca36b407780c70e7a))) (q (q (ReplayFast.packedGroup 6 0x29b474280f9036d037642f8749104a1e3472a87eb031d019e42f83b306d607d45bb882912fe06d45ee831f10920c741098d571e52052c018835b0dfd00460618067024a004408e82e510be19042e28377076a04fc28685c5027e03747a1882910be4ac432c86ff0b6a101c61288471d1504fe42f83ff080a2db44238e8b1f0213ec09f88031fee250208ec0c31e862094092811d1a160d7c172885f157219846ca88510f4e0ef41ff840506822db41db8e17069504767a18829104a049408e4011904a2a3c09281e500ce2094008823d1fba3d0c6ca82d6847b00447a18d9504790ed64118b3885af2ad455b8cdf0d8641a211ecab5146a2adc52686c3083d07960f28f4281430b943aa885f182a2db4050930d109244c416582d683cb030c0f2882505ca1d5442f8c1516da2a3c0338d3b024a030c2b2823d06be20a45e383bd170a337c407423d8aca34ec89f880e83cb3d0c412812500ce2a3c0f28a35146e242451c41e58aca2154430890914ee2c5c768412580ce030c42f843d076a0fb432285bf12364cdc2c8812503ca312c6da4125824a08f461243b583ba19041bb85cb076a3fbc5b143ed9e86030c4128a8f1586159421e845c8727159469d880e831f0b9442f8521261a40fc165855516da0fb45b1407b83aa0f4c20240678186217c0c780670f2a01ec3d38f430efa0e4a033c18f01861cf4172885f00ce17a423d8c1516da06dc3e0880528524fc20dbcc33036e195a09cc0d718d2187c31185851f120804473800d01fa04e2033c0c30efa2a3c0c780c30e7a1df442f888b0c822b545198d250f4e1f041c9806691232ad4527898314c9222e3be8f4311162ad450e9033146d063e061873d10be10f444886450b7e063c8cd855516c52246061877d151e030c3be8ac30186224421e877d11163d0a448c64106ee1dd2446c0c10805222e2b2845c8efb217c3dc877d1d55030e06185e68477203c716939d0475033644a858b019a08041884861956a2a2c73d8a1c90ab2adc5468e7b143d209e223816a894314f4173872909421f7c6e3888b10e50e4e6ca8ab882fb17140be439194d20ba45478a2106a2421c94d839107260f0c1e08cbb031a41ec44881e90f222b2a3f2cef7093d1e5e0fc8abc8e5729ec5228ea514b51c3e38888ed113d02c669980b11119156e08d89351b2a1a24748811b1d1e16f42e7845b0ab51b569938a3a8ce328541a88a2e8ab7266c64d8a8c89ff228c42840c389fe030c4128ab9253236547a144ff8ab6030c4128ab9114613fa14ec2ef0d863a3440790d50ace0a7232ac00915f505f60be8aa08c6f14f457a4039a0320b9c6f087290ce6286430c8565007109a62b18dc504d1167e33888f48ac33a94395455f9d4a01a473b82ef077e22622adc0c3058502ce2b2855b0c1a198494080230166213445981468ab7008455a8a4d143628d458b82e719761b5440742c3904a0b0a257c70f158512765618a7d271e4122220ca6514ba21bc52d402b8b36382457d83bf0cba00aa08ec11d1c1d0e863a185608717225436f430394aa48bc94f42c390522d6c70741e59a164f4a061c82501861954161882525323d0c1af8d0b15a63f04181929b0cba0ef41a081e5153e0d2e7cd8123175e005a181c66f214e30b442a42c3904a030c1a5421b86ee1102061c0c324f21be47a18829104a086c16182f91a7e00845698a8f1c1e15943398675101e29a47dd8711119e049c52942c3904a28ec1d080c3904a030a11dc23b0b09049e093806884772724068897281872b0c161823b04362b4c0618a8f071634ec2af830314750e2e0618a8f07161594414867d1f522be44be8a3b14d2288453e83510fc90e2e1c589c714f90e2e2198931071511769c78ed114f9030e3948f431c0a0d5c0658a8f0aca18dc22e90e7018634ea161c2c3069720a493942c39586086c56982c300422614348834b101a20a4547856514a6041c534434b95a60b0c01089850d2220a466d8a3b14a629a480c810722fe0d2a01cc80f0e8a1acc3888895139200e493b42c39586086c4148f4315a62a3c2b28f431c1e19d433983b30696294c1a78a2101860b0a22ec3b3101e2c5418e860b03fa4ca4873434b94d23eec3888a53077e233c17789fc8477209411d43039c824bfa11dc23b253246ec7a14271954219bc5488b2321be3d8c76282b70a2a06ac325423b904a2b0c138823b04362b4c51d923b151e2f041814347945e158c5184303938e2a7c3948303101e29f42198b0f1da22eac97780d112e62b7a181c80b06050aee2b28dd4820f3eec85683bf1c122bec73b89c5028e041c2cf89ac854341e417381090e5243846f0926d0d8a1c4448387e91ec2041c8454271904a09c214fc107214d0a5e5178a310cde09a2138c21b047626147a18aeb151e159454f83a50cde2b0c1348a52847720941d9886116ea2bcc1ab8f430186439c6ab829707fe0ef4575421b90c2191410d8fa7047616fc5e289a70f2e4bd211dc21b04e23d0c4129279104d086e13888610c8a086c48d85bf104208ec14f82a111f6342c00b42a18b7e16445e287f90d6e1b0434181dd184a3aea14fc5bf123619148738af301e602a4a40423b8b7e208448d8645104a0fec0fc801704764cec8ef829f12da2d0c5b18d651fd50a7e1fd81f90b7e208400b823b23be4cec48d8861178a) (ReplayFast.packedGroup 6 0x437c29b89bd11fe1f6c20985ac847b004411e426d8ada15bc031853712021f6c21b886481ab1c7c8218c1d101e407c16082e705da019e463841c806b185c12980b4805f004402d86910fa20354033897515922b041da800714ca00bc2cd8035143a02d42e5867d1d1e293c04e9019138a21a40ee86af077a1aec2aa8ac30c722abc8bc8dd104da0b8c9b782a2806b0044564800714ca035c34789a2805f514c53c8ac1153600444ba8ac90ac63ba423290ff06c22874017800714ca21a40ee8d110bca00d48bc43618ac644d43758465226e0d4481880ff084a1f6c081853706c2118a1dac0d500ce0ed40088ac9083e287221cc9a314c9107e0038a6501ae43244d140678fa21a4402d80d500ce514c21c841f0d860deca298b69063a44dc936901f00420d444e8873f1425107e4bc8a7b0866107c40486c70d8a3b4463c902313a910e600894530d221f444c48a830cb62b44361841fa23a07fc1008ae1101a2744450805f1102244c3f690d1030e421c025437ba8a6107c1bd86c328a644dc5b4831d203e158c4e88a7286f72a744bc8a7b0ac610cc89b8b0f1da218a40688ae112e60dea20fc01107b62a0c32d8ad10d862b82033c3b500cd101e3d3925c876b4af43d6840b165a3442050d26d0639019e24580d500b61a4403383b50042101c050871f00c22b2a050c48b0142101e0088989144e2b4452c80d70e3e1b0c173880f1d4e49b486a85670872228410087e91102013490c858f11ce4cac2c443b58b360ed4203871f143e035c00390c90fe9101e05083510756265c3b286c30a4502865b480a0876b00441da8a2687db171c2ab92a90d821ab49e943b580222b44361871f064e166c2458c1d027e1e94107c01106a21c7c93686c301ae2624407858505da10b440d88cd120a11b4602846303d9019e10783b50e3e287c54e83510ac6142c5d5902300cd0ed689b8b69204602841a88acf143e158c77482c113790286811913724da0c74404880b0d86009c83180a1143d0c76811913725a214dc450880f051f0bb44da8b8b0dc5083e0088989144e0f6c5688aa506a2035c361880f19460bac17686b5225210b4475881b117a220c0268fc502790356008805b0fa229044aa820f14760354095831c81ab004451c8a2d16564da45208b51146e10cc8b3911d051e28ec4aa8a0d076a008451483b7101a428c4de862b01aa34321dbcb0f101e4b0c4f343b5945a10cc8b38765076707f4142c86905ca0d7c03d81bb0f7a08bc3c5925c841f00445208a3b00c321a41d582e5129a1d946e887a70f7a0744107405b80b60184008873d07d6156417283771a220a145be4379872612a216bc00714d1016e008805b058708f4517405b85ae018402d87b90e7a412c5a083ee81b30b040c9405b80b60b5c030812b0fa201b41a584ba80b700441bc82c305ae01840958aa515920f6c0368a5905ce0ecc541865b0e5a329480f880f0b0a1b1406c80d100b62754100902905221b9a1d9c2d707531ee44a643938f7212ec7e98e1286f30044520895505ae018409587d106390d6e4d888388697261405a43478cfa16da16bc13f00c2095441c838f06ee1462161c125004106de4e3802080c300440308559036e1ee44348eab0eca20b42f841b780f2018600881b700c208f20f2c82d14c9018603082c3036e1f4416b81e512a20c7605a84ba85af00448328a2701ae1a3c25d42c380c204fc12a91090cfa2be424e41b7836e00845148a3b0e7a3ffc10e882d00d228aa14bc67d15f106de0088061032e06dc11eca95000e33520dbc06d16b206d609f8255093902860508536832f01b451d418f874e2232030c125031e018450a8a85148e041485384ba80c300440da8125004201844ba8197159101860da8125031e1ee401081b7130a44dc811806103cb035c0f24061942e283c953810900c251920f2d0c9097506de00883db0022289c06b80111da2253454141b5824a063c4aa8a37145e28c41a38a2902120a5c25d418f94762a3c09f8255004220e44c2839b073a27a43148537031e065e50e8a9b149e158c0828110831f2884050c0d7128a22842c28695014104fe0088ad6824b21a4172835f00f601aa06ec05101870b9439e8c5a8143203c033d2c305d60bb44da40118186004406e82c3018600443c68749207e217c1728def06be07e41ff8c5716d900460088825153e3d0c337856b104a030c09280670142294c5868a208143217c050412590523d0c0338011024a2a64524898314bd04960338f43104a19bc70740f98cca320c7b140678bce030c1af806701f220948e38d3b024a10f4a298f43151e063c5608a6714f6332c09f418f904a004454f8067104a030c092843d1e862a3c0178a7c827f2a3c51d82e90725049606191c700ce0d7c172885f00223d0c15d812515822adc546860d161e29ec3aa8c1516da2f1c1de8b84824b019c4128f4315722b0c4848a8e823b125c454888281f30d7c1d483cb178d019e0618011104a20a47a191c700ce03e41d985b080cf030c41291c71e860d7c414801100ce03e654f8d3b0ad629a47208a3a8143077426785e480cf0b9442f83b3102e024c3c983788023030c42f82e500ce00443c68749104a40fc06e811d076a03e4050411d90be1e345dc40f98186019c00880dd0e921e3481f885f05ca37bc72a81970f82)) (q (ReplayFast.packedGroup 6 0x16145708d3305823eec0688a00823b0044045802f036e04745648ac50272293c89b8011159225d47ca909b1bc240642c5869927e6051c54d884d0ce60a5a09cc0111592001c18d8a64825300442f48a26823b022c0178027052e047401c8b05014100e60088b370c3228642b2885b15b6296401c917f079a40641738e090bfa1acc40786951391047600882970f8a497c8848ad6804f00bc24586f9138e04740509023114e1ca40139465154104760088bc115b62a941508a58811700440178d15148228dc4358a3d0ece022c516843319ba18a4315835a811700442458a37148200bc51e876710d625543488cdd0c2e18a43158579011628a414b8a3101eb378441c81091a66036435982891226225a045c011148228dc0178a3d0ece21ac2bc801112aa290451d87c5146234cc160830b167d00be00880f500420c9c045855907ea00bc2ec862107d60dbc09483d5023a150409c814d07ba3f7413e414d802215643108d78823b04a404583d5005e03d401083270bb20fd41f58139104604741f54139802215642ec871d0952158c7748f5910a2245c0a6412981ea008403581b701eb0044017808b0bb20fd407a85410ab218841f5836f02520f543908d4b161e159c24b820e82530044017808b0bb20fd407a85ef0ab218841f5812902720ddc03c8cd10f6904e600885410ab20fd42ec862106de35e41ee4129802215642ec8987095103d6045802f07ea004407a848b0ab2176431083eb0eaa0b9409485c302720f74164843d009e102c1bb818913ee20046848229270a457c297864f266104e61b785d901ae04e4107c0110ab21764310883b073644dc1b78945082504a6008855906de0fac2ec80f50c4204a410783dd104612a42b191490dae1602107c0110ab21764310903310760e54135412986de17641da86ab023b0f74819803a818f271c21e80c681eb01e48328378811700441618011005e03d4010808b159228dc1a88a1d000e083c7ee8a64811700bc07a8021011604a408e806b045f514c1a8837b226e001c5b4822f0c4208f483189d114b63f74509422f94363f74531406b818601ac028411d802203d4017808b004204a41a88a2700d6004456886c315060d445138abf13120dec9f18fdd03fe0bec537811d101d01ae119806b07a630aa094c0111482255451a8a2d0c421cb421992811476259c2c4883b0ee63b2c0c189bd00da28e207ac011005e03d45649225156a04a451b40f5802200bc045822f04a603d4a298433005202845688abf0d86324c570880d13a2249c311928084a700bc045822f0fa2094c050882b004718844f4802309750286811802700520282013c80b004d094e008802f01162a0c55f8e9b04a629646e282690056318a134c011157e37144c4923515b22a92129c06d027d08be0088a4112aa28d45168621229210cc587928104aa1dcc3b8883b101a16247658183137a162c51c874520d601b4514408b8022022c16140d5800e2972045c08b004200bc06a8a3706a22874355820f80222a6c55a890f15910356017808b004208bc4e38351041e022c0178021045e271c1a880d50c4208f41298823143e254438f86c3250244dc18e880f03fe15f48119043199a223a129c08b005e08bc0108351138e035411e862104a609a438f9137250226e43b98ccd137909a63108a9d0ac6418a11ec62105fa348206ac97114362adc35586c31246035454c420f80220c9c5688a270e3e1b0c355923507b62a9469988511c82324c0a6c2c111e9022e11e8011005e08bc0458ac9244a2ad4094cf5910b22992045c02f045e122c04580f58fa200440949023226e0534980802701421c7c55b80f522924c5c9408ecb20c221c406b89d90d41053600891372046202c40682eb05da0a3c4da871f01ea1602094c01113122b4455f871f0d8649b46498129124e203c8b7866b03464a044508f510c4614da094c011157e333438f880d05d20b9c1898a6f14b2166c7ee820f144d040e16b813e81170044017822f0726022c81180270206419492089e8804f2024363802682070044870880f1de6159425d89e8811700441c9802f26021be4117848b0252004455f923507b62a940458813122e407c40782691a660b0420b81030299009e362802716cd0e4e017822f1016203417482e705d60bb420f9023226e26d42c08b4d0b0a18847058255162e2c2400883931de5107e0088a6f06362962189c01117820b9c406880b051e48d455f8aa510a234cc17a422f8022290451a9149002229043108ecb107628dc3b98255250225543e8819f146241945958a39192626f43598f9d0039056e43481dd2222056a02dc2e5129a21a41af807b037608bc18989ea805f00bc1b7805b07aa1b0c1fa83eb083e15042f7845d101e159401d44978ee61dc493689d488c70bec371445d8e421b0c1fa880d15c110964a687bd00f1107e20f802f00b610941b7443d85ca0ddc56e442587ea109400883f50ab221a41d58765221220dc33e860b255110961ea86c321c212a220fc011005e0dbc1f585592046004401783eb00b60f541b783f50d86156489b82eb05da26d440683ab0eca2d32209c569136a16221dac0110952158c1ea86c30ab20a3e936880f204644dc14743618cf221440d58d62805f00bc11ec23d145d0a8e80f9043204642ac003866f1982) (ReplayFast.packedGroup 6 0x89c0fe88cd11a243d4188881b010e19dc7884299802229644fd860306650a3e3968839106e061c81189f30a6e163c3328f8511d60a3c37082a706210a3e64c8bbf056e07fc4d086670582232a135c02904d300447a342538d6e3f3c35d84810aaa076c229810b9fd61662014c01100522b1439e8ac905ca042c55a81178cc2094a085c02702162a6c2df820f1585042e0088869159208bc8e38a4f0cde20e41c785e5105d015e01383770a3e2e7c0278057057e045c0858016841f1cf465887b91d5e412c5a091ab27a6047c2db4029841e03448118cc1000e00a4134898114d62aec18d86110cc24c5c52a89170b164064765874484d30b9439e80290df209a413582871b3a253c83a42878eca1e0c12a426ba0ca258a134c5db0fce212c129823b1531094e6ce86110eca0a1a014d02300521c6c39682530ca22c1413442539982009c8e382e510d208bc41b88390c16186c1c7819512c22814522858b079a40643a285090ce6030442684030f4e076c76c8dd114f900a68118cc1000e00a4129909e84d31be411d8aa084a7009c1728869045e20dc41c860b0c360e3c0ca858b04a60fec2df82690cba19cc33a85b70e8a30cc152801684d30b9439e884d10a21e9c1de8ed916820094a07823104b9094e37c823b153e20b452f423b8ad619bc7808b4b0582245c325422f8e7a1d9412a87b91db1083e0088adb238e2964013820f157e2e140a692d8845320c43cc420f80222b6c0fd820f222a1e0456b420f80222b6c348873d0df206545418039154a282c6588f410b2107ee00882e50e7a21a476c88070f4e1f042308afb14dd065e434933327a505360088fca827300444c4814d027106162fb8b84829b06140c3831482730cec31840d180221be45208955146e034451481391e4e020666e87671072061c394917f0c36053466e861b1bc21d9c394828d05122bfc3ec880910161b1485680810e22235444a88cf0986417419983371096391209cc1391e4d063e28a864a827328f4008873d01a228a451b8a41004e0b9409c818f0e5a28b441b80110c1606c40cac07d155a25320c7c01112aa290437c88370362186c30e88691072053413f8943145628ec3dc84f3100a01d42a7818b83b6063a0a6c58b132a233417783bf00d241ac1c6822682730044172873d01a228a451b895514821d9412a8771176a1ee42978ed9146a06c4330883b1c121a740bf894882530efc59740eb8cc2346a068c011146e2904013857701a23374075811d802229043b388390e52255418d8a2b1f76047438a907b0fee214208ec011063628ac7dd8a41072e061c3b38955139a1f7c4e38203145903ae00889551482252c18d8a2a81a3065c51e40cd830e1b84995828d10fd02ce16e8016807315ac86f8f01058242e415b864a805f155c39d87fc804f009c1b7802f0b4a0fd41f580110ab21d9c884803881170b9c8568de101031d140a3850f1fad00e6008855907f209aa013c011005e009c6938011005e009c1b1803901022b249128ab5146e2b14560853b226e426c04540a18aca0932045c011158a2b2441b89750b160e7c48293d125022f5483d93f305660aa4392883e810300bc01380390102022c050802100220d4490b9411045e067c411935a814302041b180a08117004401780390102009c1b18989157e2b6c56886dd0d862a0c075811d00420d44513882326b60f6c7ab901f101e0bb44da8462804f00440138a95151628bc0178a9100722a2466e8611000e268ca0c4027805e00e40138a3700222b249128ab51eb22164a0c4027802200bc01c80810116009c010831b000e5062013c011011600bc01c80810142194439480271ade001c2f491d70b5e02cc4d1408b802200bc01c8081011600841a88a271262271c0a6408b802200bc42d8039010249b455f8adb131241ec04580d114b20b9c6e28de10e8a22a4716939d0476203c32d80cd02510346045802f007202048eb8138811700bc01c8081004e09a406840818022290451a8429147900e600882c300221a44017808b00720d8c040818b12ea2b2453c8ac515824dfc6679137000e3e5484d884f0b1e018c2d5863d0b1606bc442892911ee22fc0e780850792235c47282230932012c1a68920810b213c0d7808505520acc3ee87330e0a11943e386170cf5062e00880810072022c017837b031607ec1a8873f28210206008802f00720d8c0458691091606540c5897515922b145608007226e3e5484d937f17aa162c42681af11e606d41e488e527e61a643ee9001010106d604282a909c50656008802f0072022c0108351282217840ee8823087e2e7c027846926b603ec06585631086161422d84230972152c2a88017053201d40ca878e83170d8c050811d80220d8c5b48eb915b62b44909884f1812213436180eb192606bc289843506563b0c47a4039802200bc01c8ac9023a19440458a79226e2b147ca89752136162c0038a650636293c6f0901927e6051c299917f0fae062625d82548073004408e808b005e00e40fd831b031221ec49881b4831319440a68007196e062c182414d80221944541865b15b60f6c1848ed115c2407c3b4876b15ed00e6017811d0ca2022c09c80a100222b5c01c84ba827300bc328832701a20284008887b15ad0346008802f0ca200a40508a830cb62b6c1ed8aa5083e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a440308a7b00722a742df8229041e091441b861b0c7a14dc45f8973039e347449081fd050a2942122c7710da614dc68e8972841f001c53389791916083c2c742298b7e374432381db074e065c837420f83ce25e4107880f11da07fc661420f92f20b9c4758a51076643d20f3c86903cd08062df8d0b041d079e2f283cf22f1077e02f8255004e079c2df81df106e182c1a241e780be09540078d3b0d22009c2bb81df0e3e20dc5b48b29265620e414689f30e3e307451d8057153d077e0078aca832316fc2da93d30d5a48220bac0110d861c7c4c486a90e2224bc475880f22de23b40ff87fb165103462ab83ab034a1d9416d40b38b7e20f202fc011001e2904013801115a204fc05985bf00be2b6c75c899b1b22213202fc01101a22a0c25d80110fa22b44361871f183a324c02f8b290dc643d43b284ef02ea067480c86750322022c52c885104a209141e1917514dd05d600889890d521c4449788eb02e9017e00887d115a21b0c38f898903fa07fc0c886a50e22079c45b88ed00be10c4995880f1c82077c27286de832300441728869203219d452c88510e7e0d7c14283bd0efe06420f3c011040207fc56886c313121aa4388892f11da1ddc407842711d5034643483ed230a0eaa059c01115a21c7c3618c93027e262455280b315b63ae44cd8bd5109a06bc41940b380222a9456886c30e3e307464986910fa202cc31980c7180e411c5418c0906c21aa43888543125e233c068849f03da07fc0f386e309de05d68b7877681a338644258de8818f174c4a692e50f7902ce0088aa50cde3c042b587a7129a4b7a045c8690f7a1ff43ff854f0165015e361856b101e0bb415140298b3e437a012c80d05ee0b0446386a90e8a36f4488881b098a1062007c0d1001e015c014802701a200940078057011615dc394876719ba001c0af8f9510720e740638229262e2b8c2d5858b14b6237c18d82d3148a1f7c349817484533e543b3872920ea273418d8fd70fbe29343d887af05a6406442940c78ece20e41ce8f950e5215dc24587430742031c98b85ab0b1e162c29b88df11fa0b4c6b687df0fb207fc34987a7028e21440ba8bf9035629244d085a6818f1d9c06689cd153220247eb87df20f20b043d88af08117003c25d80270aee0344012800f00ae1a4456180110fa2497c3948cdd000e057c7ca84b3019a27cc40584e91fae1f7c15087b10f5e0b4c856885280af09a4007c02501a21be4013800f018e022c4ba8ab50c22198465c8a7907422a6c2ed87b10f5e252c02b408b8e521d9c66e82990c2218744b88f9520ea162c18d808b1499031e008800f004a03444c48ac9157e36548bf86610f4e1ec40638a83197230bc309860f03461acc25284ff09422962063c0110df2122c7698c7714b22a9461d8057970a19842b5822921d1003e068826b000e003c06340378c5a1f72007c0250fa2003c328826b053203447ca8cc1000e45fc3488767006e404c02b858b11ba0b4c3ec814720320a84153887b0c910a9e52f831b14910a86534831b14a50a663b6861b106d015e3378f8500ad09ae0088025001e2a0c09f8ac922fe1a44068802702722a94505887b14b207ec5c8420fa7a616d20fdc3bf127e214209cc011131219bc86f8f85214e0ef402b80fb06fe31d496c40578ad619bc78090df203e0e9448b90a7028e24ec47a400f804e034401286910916003c01b87430ba6015c50e89c7149e034c67e8a9a806f1ca401b40d387f611ec58e400f8022009c0128ac915ae1f4442d917f0e86034437c857700ae289c4e38a5905ce378480c87110d66003c1078b90801f00444c484a518fa034c00789450da623b440740c79bd6299201bcf95198245fc3b38cdd2026186c2d5858b11be245429f8fd70a6a1f7a007c0111312122c34887690ed600dc09c880b101a0b9c00786e314b210343e288410bf500a60038438804b004401480d1004e00945648ac50e7a0b940fd826b0f2a0a1c063426b80222b140fd8ab5238e293c56489750df22a6c9138c99031220e46b08d1b073620dc5df83cd0c9618945c38515205907ee0088ac9045e031e8388438804b00a4068826b032a0094013873d05ca031c3ca82870542009c3ca859b238e1cf42bb9023262e372c14c82e71b8a0f3498085370d6619a442687a722d62d040578973101e224c20781fb0dbd0a864d19074818f471c01280270aee26140039023031220e41ce82a1262e14dc06382b714920a3c52240c7800e062441c839d238e261429b848b018e003415382b79b8a0f3443e86b30cd2213428a902d1346297a153d315141e214448b8f1f11950a860128f7e841f0efc0348bc9071a0eea085c011154a296451389fb18263862012c025021606560038143934629aa012c10b004e18cc39e91c710d208bc012867d07f616fc1078cb1068e045435b81430aaa136a012c633032a00940fdc72d13462812012c633032a0b9439e86910df215dc41b80072026408c41c838f019a27cc404880b09da1b9c0fe825d043a08c401281fb079a0a664d1947e804b292454f83330f720ef401241fba0260b045a589770e8a23d49e2838a82170044013863315b61cf48e3819514b207ec3b283cd20320a6433e85bf041e32c408a85b7206e3d04085429980222a0c3968a5905ce1cf44c486f9154a0a6410e81e704ba) (q (ReplayFast.packedGroup 6 0xb941c6425384a60e4a1ceca5d25fa067c52f4393946a38dc19ec00714c5094e1298103820628ea129c2e5018e1d2419e839304a6394a1c9c7d10726001c1c58e3c87271f4452e838b963612ea19ec33d02190616330861103090cf6063874905ca0cf47298a35022e3c9a19ec2e5018e1d241c58919067a07bc426813f0f4e1dec7ad880119ee108c2978141062a1c9c249433d8716031c19e8393029a065a1c9ce3706bf2e14134433d9c6e0b943a4835f0726111c2268ffb152601441de81f91a2e09845c286870dda0cf42de87411abd0e4e3a48f5b027d0e2e17280c70e920e2c416839282d30f2c1af87490ba2351453a926301ca03243778169089e27b21c9cab9071b045c4d1438b85ca1d240038a6314d2094e08b84ba840308041e5837908fa3fea02bc02704a6015a1bec9a31689094e43480270b7e18cc33e8297107a094c1a3437b8f5e2bc21bccc031a164f92063c00300f220b400180c6802300443454373802213721a6c01110250d160088526867700446c941b1802206c20aec01102b90cae00885e2863b004450543158022411a189c0110f41071600881c48613004475c43058022504217ec01125150bee0088b1085db00448ed42eb802240ba16dc0110d1d0b26008865a858700441ed42bf80224d6a15bc01128dd0a8e0088c08851f004495c426d802227ea135c011283108a600893e2844b0044693420f8022485a0ffc01126c107be008923483db00446b741e5802217aa0efc0111de5069e008931c833b004492f419780224b620c8c011242905fe008903682eb00444c4416f802215720b0c0110ab105260088a2682830044541412d80221e6a086c079105a031e00883eb168a156205fc7730a05018e0088ac91b3a2ad202fc3ab230a031a02bc63310d216fc059867d0d761adc7e7905b03b6153c61284871a561662001c01100062b2451b8ac3000e0792020c4bb1585000e0088057001e000c90b8d1500822b44566800707e2268ca0640418022015c001800f06c6324c3618c1d1a2a485c020938315b621344278c090cd61acc35488db1216017c1bf88f505ce203c0f792ce80bf004402b800f00060d8c3618c1d1926485c01385771a2a01049c1884d0cd61a943328d9515b61ccc427940d02820efc3f2404180220d8c5b49217000e408c6e5940d080219ac7a940038082000c02f871f000e1b0c7c8800f16d2015c01385772156307482180bb1b9610042c780630c7a19ac0d18dc5119e241c4888851077a06ac0d380bf0b36043409681491dee20b411282551aaa459c20a8ec908d505262b88611098617fa096ca6914860d7c7cd8409098612ec30885fe821b015c38f800f16d21b0c7c890ab183a410c05d8dcb080219ac0d18dc50b1e233c3e8880f11d607b46aa845f10b902fe42887d117661a7c30888711ac63f7a05dc007132502de38f86c3183a42ac51a8f91014a28c468d84010107018c0d18361221d017e02b8a3500061c7c0078b690082017c7ce862710b228aa02fca350e3e1b0c7c884011b863002001c041004e15dc00780570fa228e40018ab700be020c38d82e5022e001c3fa408392f24c5c8118dcb0a6e22c42c589330c7a001c533859b0fa2020c05d83cd14a20d7c1e58fdd1f36287c601840901f615d405b900b026e0e3c0e390028177408c4bc93171b96162c49988c5204625e498b8dcb0c7a001c2c589330a6e22c40418ef7119a089c47988ab101a20244bb89df07920cdc05d810d0aea10447658be70dbe04b441a830e810719846ca85730c22245c3db85110106058202fc00f00ae28e455b89790fa2001c98b8dcb2046299c2c589331346198430888c51239000e4bc8ab724622a7468d93172046245c2c7853711fa017c404880d0ada26840ff8003061a02fc396897b086e3b2c41a86e4817f203468d9023262e14dc4d081ff061a15ac40485ab126e245c136828f118a20d4298405f858205ba020c0110fa2015c007802714822b4402f81410082268c008871f101a45bc64986c3183a2afc3308b850292068c6e281ab14b20d7c7ee9175144e087409d84851ea21a7c6aa848f001901060088ad10e3e0504406916f19261b0c60e8abf14de370c3528087116e236405f8a5925b201a473b8b850442010205fc01115a21c7c3618c1d19262afc6e1808711b21a940a0880d22de166c3e88577064e052477b841d04ca116c20a8cc50aea289c05b80bf0176402c09b8389071e071c1de9002829315c40ba414180222b443618e411741017e008871f19262a9456b805f0ad612ea02fc6c3101e407c176801113122a940a482c1118d015e008800f00be015c68a80110282001ca06848d278d0506008800706ba503202bc20f0e3e077c02f800f004e2da425d871f0d863e4460e825102fe330402b89bd033a068c33a90190f7a21441de81ab028220b42df8d1110d22844521813706be06440658f9b083616520a0c2e510d2297c524835f02820df4202417f84a21c7c3618c1d00c228b4515803303ce28c4506822902fe09ac4de417f8b7e187441d838f030605fc0cb8b9c84d70b94434819d0cea1ef44288373078e05045144251848a00561cc8014848b250c38f86c3183a42ac4de88890025083e0ef84bb00be003c51c81df004e083c0309452841f001c53381e7143e330481189790fa2) (ReplayFast.packedGroup 6 0x1f4400381e714ce2a7453d80391345079e19381b1134606144568a768363297c9888a5b025f0d84358407f8eaa097a02bc07f00ae01ac0108349025e0e9c03c412f87d6058403583490042056c013820100b7001c42b405780fe01ac010834900b628e402b83a71475015e729895500d60d24010815b004e015c51b820104a2215a02dc06b069201fc434802102b60b9403d87d106a205244a8828f0e9211440f3812f0ce2016c02893eb1bba4f4c00b8075016a153c31c8e1480b7155c2e383ab0116016c37681a4825f1d2439c812f139d01fe03f85d903620b7c0b0861104f906c61f5837d02c105ae04585c10b6a342c344407f83621d24172816b00fe394c08b8a3480ff05ac035807f05ca06c43a483511436045c0a4416b82d63c9a0f3c22b226505ae03f806b06a22faa070c77b0f7a2002045c47308ee07e47fd407f836201ac0108349023601fc0458e53146a1d24172811701c1022e0358021023601fc045812b03620d243e880e102d638dc4b880b5151105ae3e883b300d6008419380070309038645782e50e92046c34485bd1d0207e4294847d0a3620043ce816b01c106c60f3828f12aa394c51a81b114c10a3e0358027011609761a8825395ca0d120f3c1e71e4d08fe7ce8dc30801079e013808b00d60d4450e8149143e1b0c38f81890a45022e0358021069223ba03fc935004101be3088a8880db11cc6ec406b80d601fc04586f904a61f440f3806d00de0f3c063406d80d601fc04586f904a61f4403681e7847608fa036c0c700de022c1da806d04a601ac09587d1027e0d2c2028a2e80db01ac03f808b04a6031c03681e7047e1cc45fc8ae91aba2cf211fc2bb1cb628c450b8a850c2e31a20f3c06d0116031c3988bf915d20d946ae8d6a824b437c72d40d581aa28ba036c08b04a601b4008406b818e01bc0358aa30249062e521800714510496063806f04a6022c092818b00fe040c063806f01160ed4434825303ce1e9c7558765224620e20f3c5251e022bec52f418b83ce0ed40084103832e0a3a035c0c7011603a403f806f04a61f0443489db0e6201ac17289ed1d56201432381db0a9e005c2f9818b046241bc66d917d04ba0a4c22d81fd0b2e032c62f8dbd146101fe03782530116031c081840b00fe1b343e8823f12aa394c5168a2f0c2e15942c1883b030644d443b8836847f031c0818aa3018e01fc3e883b5080a04fa0b9d1f307dd040e398940a80ff1cc462393fd0b7e21a439881d50d0a1aec2db911500fe06fc9b7408b84a6022c0b98103105a2b2c54f866f11f105ce081806f018e2a8c081814d0116040c129806f02e60b74416823f151d0b7643485cb03ba0da416e84b125ae0e3c78b8fee82e701bc06385bf10d21d240f382e5082a205477d85930316121c75d408b80de031c20b806f018e040c129808b00de2a8c063408b82e61d1c0458739091621a454791090eca0ce48dd417387ba171c39c886908a20b944a6837303b60dd40c541038206094c03780c70d9a1f440b989551ca628e4515830f145e185c2018a31081628b430a883707e620ea205c1d510d2155c20544038c2e4a9c86f8ee90bbe20ea187ca3903aa21a40638739145a00cc51886850b7e100a0b9c10300de094c06386cd02e60ba4207800702ea246471e85650832050401990691cb61b2c30c830f12b60522187c0d7206232ec187842f051a2e8a20cc007082f04fc3bd83aa881f075443486910e72001c48c81410066396c18e868508071a9c20786ba82e71f4497e81730805102e34285c70d7d05ce97e81d510d2025c063873907f21a142df86bb0c16191c88a883b0f3a0b8c1c7817318662ac42dd410380de031c081840a882b445417186470f3a29d44038def0d46121c82b41038206182c03780c7082a20dc3b28a3b10d21ef472a44158206094c0378007018e1f442018643081f191c4f6417390d24d12081c253020605cc2078a39145a00cc518440f881e104e48c8e5b00660502207c00707f3299c52f803314b505ce081825300de031c36687d110d20fe44aa8e53145628b40b98a2f081b185488490cd07e70e5c1cc892c82e716fc81e85911df62054612844f02e60fcc51d43f980de031c1fc840b827e1d2404543f980de040c12987d107f21016003840392ba0e3452e43f990d2031c2df903d0b223bec40a8c25089e05cc16b83f38ef61ef43b1917b25c1040e03780c70e8e022c08143dd8b8e155c43490270d6e076c9e9879d05ba2a9a1edc23127c10f3e434845122f217921ddca2b19b628a41df906b12bd0ed6398889b0ef64ea438943a790d21d24172807b01150e4e3a48d4484a70e4c134416590d22aa40fc840481171dec045406f84a605941d389711c6e28d43e8806f071a2a22037ce37146a031c37c87d101d229dc0038a6300de00e454c406f93b645e44f682e50e62311c41689d309b2030400b8b1300de074454087e118cd0e9e0b28f7e873f268c53141658fa20e7c1d3816507672c6c71e4165873e0e9c33080c704a62e1442687a7077a03a44ed873105ca27b4035819722f201bc085837707e501be4ed89ed00de1cc48b5882d168205921d3c39f04d10e963088661109a245c94089ae873f094c06382e50e62045c1c9c4bb13460b5c51d438d8c2e159463480b481ab035471e425384a6253c0638749029a))) (q (q (ReplayFast.packedGroup 6 0x2dc66783c7078a333457a86650e221a5c4428907009a02ec41f409b8112394c027814906a2000c01c8fab123238dc18482fd016e333c6ca83bd028207bc7fd809b02d601b426b83908143081468e87e88113013c0448f2b007202847738759146a28e45148a0d147a32644268bd5078e0f1433486b30e222204483863715ea013441f869701770cc409d40a18072013c0448f2b0142261405d8ead156e2aec4338a4d14362a646cd82e7020a378485183371aee1bf429540bb9e56001c4c28dcb01763e5483d80c714a2287c9188de11b8a072431289de817700e44c28acd14aa288c9178aa1199a0b9c0828dc5161a4e7c2c38336814300e402780891e56166c05089711d5a2adc55d8867149a21345ea82e7035e0f146df8f95006e1db414c83ac81430224050837f130a372c05d8f9520f6031c5288de11b8a3e7c4ef40c78e461ea45ea80c705fe0f1401b40bb80724f1a050c039130a062c0038a6714d61c8c3d4809d1b963e5417f8036811300e40448955146a28e451e89c11801022601c804f014202241a88a232806287c50d89510f5202ec4e088568177286c6ca809a814300e4193804f014202ec0038f9524b20f8c07f8ead156e219c54c884d00fe19dc33c848b11ea0acc0da8701101636fa07fc04f00720f8c92c8f95000e0c9c6e580c724623d4c53340c7a0f61c8c3d48ccf05fe326433586370b1623d448282b3107d02ee05d80a100060c9c02780c7000e061404d8a66818f000c01c87230f522f546ca884d077a001c04d86371ff60abc52d84d700d9028619380391576001c0c2814281370f2c1bc8ffb0d0e134423e806d1cce28fa03bc03903da48bc5d840578c2e2c2c050404f80ae0084001812b0072026c02781750612394c71b89191f5602dc659872317aa050417383c7078a21343a7866900ee1d1457a8d9b1aea1a4c58587910d92206a027c12b00ae026c1bf80390042000c02789551dce1d6451a8a39147a32644268bd514620bfc57a86370a5e1a4c5168b6b106e20ec2e782c5084625240c18589145d013e0958057013600e40b7802106ee013c4b88ead156e2aec4338a4d17aa0b9c1e283bd1b7e3e5401b84df06aa13aa01bc58b10e600da027c12b00ae026c4c28dcb009e03fc6ba819f229218840638a490eda4a047ca8de110f903fe02b80390256026c0278021130a000c563944f025e48bc7a9404f930a04ac01c804f289e04bc06380ff1ae904be6e58f9520f604bc5288de11b8a21e405c89de825f1ea45ea8ccf05fe18dc5c38a4481ff008400185770072513c6e589850d9a04ac5668a7f14aa33341738dc5013a1c443598879110a23f402580ff017221f421d839b0d2620ea07fc12b1762234c305839b1b4a3e02027c0211b962614001812b0e9e013c2e782c5091235d4310883b25020e6c063909b10fa276415286a1002e14bc57340c78042188441d839b1d964a048a48dcb130a000c3668039159a295404e81c11259026e01c80c7013603960cb82fd1231031e01c8a39145228f47528a2a81370cf466d80390042062c003898514ce29ac39187a917aa36fc17f8f95170d016e532929314c5015e01c80c700ae28d451c8a3d00b60294667405b807228f44aa8fdd138228aa02bc0c700720c9c02d809b06fe3f7402b89711d5a2a6455b8abb10ce333c03f86790cee122c5638f9524b235d447a91370369015e063809b1fba016c02b8039064e0394a278d6700fd03962458ac71aea08f43108039033e2a844b48a9d10761e441838efc818f00e405b8141104607bc19d40b7923200e47d587231c6e0bec17e8af50675026e16b8327000e12ec032c18514c5016e01c8327041e016c003818513464d0a02dc039041e0c247318fab0676156c0f740578072031c02d89f900ae3f7455c8c99153d015e02b813e80b7031c032805a80ff49644269231035e48bc5aa863715321c2c035c4650ea10196416805680b700e41848e371b2a12ea02bc03900ae513c0038a6b14c6299c52d8bd50c6e333a02bc74f04be208c070403980d600e48e380208073043401c806b00420d2402d807f0072016c02b80651462283451c8027146e4da45959043267a026c3378f2681371a4403587d11476017c516846506c204cc6b1405b80b600e2032c065007101fe1d386d480cb01ac12e805b90d20b9403580211a2217940ee81f90136153c3a480270bae0dd4360806524b900e6086805700d60d243e8803912aa28d451c90bb1462016c51b807f141a0b943a480b700a228b413084650e4e0d846b1821d10a203fc3818917131902de0358057007228e403f87d100b628dc3a480b7089a3d6c36a40b7946228d4729819f0ce101fe5188a35217601ac0108327025601fc0978a2c80ff1f4402d8a37146a1d2c5188e53033e28ba02dce5312aa02da01cc03900d61b540358351029220b402d403980d6008402b803902d204fc03580210072015c0b4835100fe1f4416b8d7501ca268a10ac00714cd05a61a8807f02d238dc71e87d1071505a61a8807f105a0382072cbc107190386003839d14c501fe19381690e9601fc16b81e680ff1d2c0b4874905ca1dec7ad8a750de20e4c227926301ca08544f6893504ea481c3de8b8d01c100e6035835100ae0084013803900fe094a01cc351064e00e40f3c1ef1cb6246409781408073) (ReplayFast.packedGroup 6 0x3d545df8c2f034221e202bc003036e000c0248e37001e2c2407487351cb603e471e404d9b3a20dc30b8a888093015c0248021009a029427f8002809b0124010800306360d1419e80030092008418d8351036e015c026800700ed012602b80390006003c0248955146a28f40528a311a36245c0cf8a2f01d228b43978c2f034605e43b7883905123252024c0570072000c007804907c606340be8abb149a286c54c8f9505ce378480c90791b821a943a288bf01aa162c0e78a890eda21140748837019612b47c6417d87c6003c37c817d01d2063c7ca907b0382060c98a8a45122e22d20c7c03914aa288c9178aa105ce41ac80c8e19031e21320bec03902fa39ca0c6c00300ae003c003818c8383284c50b86650ead05f60c180e19492067c523407792ba05f2026c12b0072099c03b40498256015c01c80070006003c070818d18a6012455d8a4d14ee2a647ca82e71bc2406439790791b7e021c3a288df0b160b4c3b6879e8093015c001800f000e0634629812b01c201240c18a450e5e01320bed3110eae296a024c057007204ac001800f000e063452a807714d648bc5508d6102fa0124569860b04e642720c6c3270636518c153824914c5038602b80390006003c07489c701c235d4629818d1576293454c80d5036b378434c418d80ae000c00789c718a603a40708d75000e01dc0cf862101aa41ec15392811616218a0c1cde12032063202bc00300ae0084498887b0da9015e0018039001e206402b8a35147a28a40c1907b1bc206d4516853d1a323c9a0daca35007237145068a3d12aa03a40b48a2f101a0bc41799149144a1dbc4d54183807228f42cd86f9025617a4516853d02a71cbc6e2907b1bc21acc3888881120e012c74a405780ae000c0078819000e314c04d8f9502a60b9c6f09019031a286c6e08143030506367ca8dcb02f1060e6f08f951cde0e7c0bcd07b0e8a3e7c2c5416981d22cec79f821d0f4e0cdc42680fb14ad054e00380031032290c41682a080af000c2f4800f1032001c04d80570e5e296c4168a7c80af3e5462985e90256013480c83cd1cde015c0a1d17f0532277202bce6f1f2a04ac02b839e82773e5406a909b01ff051c01b4057a0f621f443c80b8809b2934522853d16422bd434d400380ae053402b8e5301fe05241a880391f56246497e8c7d00061b34391804d0d220c24426884f15f63a340d781970276396c83c80c70d66050446d8913016e041471e84e70a7d04ee42781af0cba1c8c348813b0282050c35980871172236c46881cf020a4f64890414382ea143c892851309260a2c27787788277171c04585b481ff015c0a680fe8267172c580813a81ff015c97e813301fe396c01c8fab123201340a1819717a9050e1938153018e0502099c05701fe396c48c8e630d86394c17480391f560c2440789190e460a8c2ce884c81ff013401c80571f56246439f80bb9d4a32ca02bc05706ba015c10a8a3880af015c51d882d00ae02ec51540c78e460d84746870a8177015c04489551296015c793406b8b8e022c41e4057817601ac04480570dd2321202bc05700420f2c0268fdd06f208047fd86d508fa134c33884210aca185c68040bb80d6015c1a88021009a02ec06380fe820b0a2c16987dc81ff001c1a2815307f1031e0038afc817700e405d406b934601aa050c67d1f5101ae02b80890e46008402680390f52028405d80c7199e19e433b8327000e0d140a9884f14b601ac47a40c7800e297a05dc00726110286010804d0cfa3ea41a2400b813a1acc48988db0e8a23543888d9b11da0a6407f82d30c3a1f7441d853f02f2088c300800b0985015e02b8bd30175015e082805701422a74337884d00724a6441680ba8143015c05d837f00061b34044810519821c8c14c8f950f522f54374917f109a06bc4b4858b0a6e16ac2c78745116224344648a09043e0acc4768733040a202c364830d0622130c41a8e58810b1ea442681af11e6031c1e482b3260606d202bc089020a021402b8a5105ce0a648bf8dbf1f2a378480c89de810b013405d810500ae02240018cc11f2a1c8c14c837f0d9a1a443d48bd522fe213432e86750266256452988f50142162c5048cc9036a07742e589250eca14bc04286b905a244546ba41339f2a04ca050c72312b2283c47a821f056602843648732827716fc0ee8377266208da099c2e7168e03fa097c95901aa031a02bc0bb06ba02ec0268057011104164d180ba81ab3e5484d91370b15031e0d788f3124a0b3c1e440579f2a3f741e58ffb040210246ba909b226e0f8c2c788eb00ae268a05dc0bb011228ec4aa8a2b129612ea05dc0c70006022402680bb042a041414c8cdb000e351c6df8f95031a297c521866d0b1e15ac52d85a9016e0352082c327018e022402686910e46001c7ca818d14be41e43d48bd5109a19e447a82a905661ccc382880b08ca36fc27140c7811202ec063821519b60a646df80071f2a063452180ff8e461ea46f08036818f02ec044804d042a0a64660818d1f2a162c46e80070e46000c36687a917aa0b4c42683bd0fba2bf47fd88e50812087c05040bb807212ec15740b78ba60b1204dc0070072427a044c039147a001c84f404f8cf20f0c428404d8112026c659804f009a0522050c5ab0b1e2324050404d807224647d58e5306a21c8c71b830905fa)) (q (ReplayFast.packedGroup 6 0x4d0c5338a6501560b9407b80d70b22182c88a883713d20ebc3b282812691035e001871f05ca0dac361842322ce1b8c3b2825503fa0eac0dd8f8f043a24f44a9921281ab000c00780d50b7e18cc2c884230976095469d921e801f166c00780d701d705d448c92fd1cc638dc65981970e3e1b0c177809d170a213c5e48dc300d239dc04386a50012112c46c88b7082200fc78a86e281af003c03180d701d6224438f8979003103ae0758ab51306293a075cb6901b3094455b86612511035e001802701ab514c052c0930c76401a04fd06b13bd026e0bd8d6880ef000c07891eb0c7e18ec4cf406394ce25745218a6314ca1b0c38f8f91183a37144de862713d203ac25d400f801e018c71b4065a426213c10e83bd1899018e09f800300af12ec1968b848093003455a80218c22298200cc94b04a20e9455b400f8006003ca298b6906b20c9c01c806500320e3c18f80ef0092095469d802100c50126001809308861f240fc9350807333fc013cb69097634ec561802195962ae47c8823e803320ec308861d156e25c41228ab4801f000c01885c106b2024c70d808b02d6112459a85b51f06048c32c851d1c2e182c0d284b9096e05bc12b8c5d1075003617c8002800f37b414d4003821a000c01c80071ca63eac0068349004206dc03b814124f2396c7319079027209a2006c003001e001c01c8fab1ca6012437c927919660b9c0068e5b004e38f487081091a6637843a2808711aa234409392fd00ae086c4d1814121be0a7c30a801880af0bb413681e9044d009e0038e5b0006012493c8cb3004e33f486f8149032e041409f4027800e000c024927901b20534081400d800e394c001804900723eac007927919660b9c0ba8b03028240646f0800d1c7a009c8bf86190c2a1d142c5805702920bb4146908680af1cdc0aa904b027d009e00380030092003c01c8fab24f232cc6f08e532032166c34889c51346065a006c007000601240079279196616fc0fd814d25f9001e0068021000e000c02b9279004d015e00192790aee000c18d8a2b007228f44aa8a371296047466e4007801a008402b80030636001c16b84bb0cde13fa003c003064e001c15340138786004a006c057013e00345188a0d0006003c93c8a2902e23002006c09f00ae000c0078737013649e400680a501aa20b43f18de120323e544c28e6f14fa035c3b685390fae0dec3ef40d78b1603fa06ac003001e1cdc04d9279001a27fc052cf95000e261466d818b14b6284452f92b520d642b46f4872f20f2370424880870e8a087446f858b1b420b4c275400d80060124007927901361a4424580e9130a3e540528d7501aa426c89b88bb001a073c9ef8a0f036a285a052c0070316297495a924d0221027e001800f00ae00e402481dd0436035c04f8955147a28c451490791bc235843548911014a0a644a590df053e0062052c039013e28f40018057001e01240ee821b01ae28a45188de120f2358435288b70e22233c2af874c813f000c02b800f0092077410d80d7014a03e44c2809e820b09cc8fe91150f0e29b204fc09f053229242b58f9519821494160858b028d03e60528003001e01240ee821b01ae03640038985134603e207fca532032378407f40f994b61cbc08240d9843618cc49c91fc81af1cdc01c831b0466518c0898ae9185639d4a0a841b1c22005c18981910f1d029600186f900722a8411d80390329022696a80d880af015c1a4802100ef000c0248819004e0fec3cb40578112015c03b895501f101de03b808900ae280c04fc2e71b7e3e54629813080af012404f86910b36015c03b8a0d13460eea02bc0030092027c02b829700ee02242cd8f95130a012434880a50e5e29145098a7106ce0b9c6e080d5213622ec00681cf0279029600381051aea035489b80a52032378409d40a5a26e22ec0e78925000e283c06b8137014a04bc0d68bc90cf504165218a5d20323784737813a813f0224001800f0092041408589550532252c515810f145e159430b9109219a027c4a4410b820a022403b810a821f0fec06081328217000c024800f0216043a098cde12032050a087c10f0262054c6ba41558e6e17a40b941538c2e15948bf81cb01aa054a098c1310c2e44dc14c917f10760e541cd895d0b16054e6f090190e8904c64b2894b14b9043e2f483770b96291c2b286170b0620dc0658a530eca04d4708810e821701242e58003001e0fec11b8aed05aa0ddc39b82312895041602485cb0006003c41e83470902120c82f8aed06ee1cdc16c820a80ef01dc00140f992963002052c8bb039e213442881370356051a02bc67d007218cc583903c8093000c02b8021001e012465980391f5638dc72980a51cb607bc6b0907b1bc2213438887a7120e03e40a08c2f1eaa05540958737021503e672d86f9091603a471e834d1ec25192052c0390092394c02b8cb305ce000c010800f1f5638dc37c859b014a052483d8de11b8a1c44359890711b603e40a082fb0e5e3a5408287a71c9e08742488333026218dc61740f98042003c7298cb305ce05a2052c59b0072000c02b8021009232cc7d58e370df204ac052814105f6054a052c3b9001d015e024800300ae07bc27f40578092394c02b814900060d4403bc819001d015e0248e3700723eac02b81410e5e0bec095800320f633244988e5b03de) (ReplayFast.packedGroup 6 0x1f4014804100360024361871f16d23e44821825100c100a6020801b001200a44bc8a6714a22a74546810905de0efc0cf8107164900a6020801b00121b0c38f8b691f22410c60e80290d220184031804f137a0e643f8883b0136291a030ca5f1486493452e8109057900a638f90430d863e445b4800901fe08fc014404180360024020806100fb299c5288ca915390186001800900360104030871f16d209449a18a5f148602ac3378ce51421018600685db0fce212c9448e4b103a0222020c00300360024020863324a601845338a51153a05c450f4061808218cc348801b0d861c7c8558b69183a043c030406380462922030c00324a600249a18a5f1486284495a80610ba601f42c981c701962112030ca5f14b618146438465201e212c19789a48083006c0048063263e250c38f881d097608fc55c401b8012006c5608a65153625d40308a8b08060102030c009003629940308ac1153600cc53c809f0ba625d407c409f801a2a6c3378975156a0226308887480c3010400dc0090036018460c8a9d12f2020e4a5823a80c31c7c5b4801b0e3e1b0c7c8823f21560442014ca991512248c044401b864e00249a18a6712ba297c3e886c30e3e42ac7c88a6920864cf400d8029249a022452e402980060c9c0558a11005212ea00dca5f12ba298c9888bbf1a36020c47a400f80060dac33e92a90756281c55740098012006c007859b12324bf473180eb1c7a32cc361869105de203c2b280228013006c2cd80610d22027c5608a6512ea293c0048023877e0bbc0118e08813f0184348801b001e166c04f897914ce2a340678943015a252c05a40cf94ce29441df82ef2512008e8358bc90045027e03086910036003c2cd86c30e3e12348558b69208630740688251025e027c40883bf0c0d027e348871f16d242ac128810b04aa19f404f80cf00a204c6001886904aa0dac17281e103a6495c089412f948e302c177875a81a30034361871f1f222da4030801b001e4d0c52e8a4301b2034441b88390c56265206cc00d219a0cd486440d18006003412a87650e3e1b0c04f8a5b223a033c5088051076e0b940f084071185033e001867d10d207741b685cb03a61aea04fc0030cfa095443485c70aae102c1f686bf02260fdc0e94061801a006c007806115822ad45328975149e2a2c9128e8d1b8a270466682ef00d239dc41d8295123e0ae2030c01b001e01845338ab714a22a344a186211f3a371498b8ecb05de027a030c01b001e166c361871f103a410c7c88c1d01fe036411f8a4d1c960bbc011d0ad113d006e00d800f1c7a008c0018e631232018418489d72425018600183571232398c0ad80610b8e102c11a80d080c3246473186c3028208a443781fd0eca0a1409f401b8046003c093806114ca2a2c5608e8d12ea1a442cd80cf158a252c5ea8ccf077a0f0c00d8c4c819f0b9408e9109008101860078023024e0184067412786c6514c685840b09e1033e0938a8c815b159430b90c92486033c0564127824e1d9c56682e50239049e0068837221220e4314862b00d645344d8411d80061724434835700f6044e3b282550f7a200a030c71f21562da40118691001e0184088c251021f0624085c71f0d863e4441b883922ce0e644f9842d0a6e15e44ce406180061b0c1ab934314ba21a42e482e514d201ec03087bd237a296a011c00f004624647318e371c7a242413440bf80060d5c48c8e630e3e0b1c3618e3d0b36342c1728689017e042c2da876508aa1b848b3886f0eaa07f42368d2904b502fe73189190d860c9c22d808b0e0610740a081e30451008e0018d0b00460d8ca2982e5011600c41f1945306c61c6c007810f156a2a2c9128049229227a434487650b7a048c05f410f8e3e299c55b8a8d128645243108f9d1b863b2c98b858b0a6e1b5c36c86cf0e8a1fdc2c0884f101a228415882b503e5042e00182c70d1216d42de845502461d5405fc7bd27ed008e5b4800f01fe008c107822503fe45247ce8dc3199a3a344e0874500cb02fc56240238006003c07f8b6900462b0455a8a8b244a3a348a48f9d1b86333441d8745071e0e5c2c584ef131e1622011c7d1001e03fc5b48065156e008c54640658006250c1728d0b00ca094411f87a715720b1c3448a89021616d42de84550246005c2a6810d89aa14b2085c0030d860d6422d808b0e06014453b821d247903fe006934314ce297453181a714ca1f448219149199a20ec00e92810d65035643480030b7e25ac41080d503f20f44341881524fe36d4321820d24a1035600185c906ae16fc4b5933b003e01cc0548db515564f4a007c00f01aa246473186c30e3e4bf40ba86910b363a3460e80ff19660bbc7048069215a203c110870e81ff03fc13441058006084c10491150c99040e00182e501560dac2df87ef03ea2eb42aa8643015209040ea881524ba27ac0dd40d58006003c2df896b01aa514c0b180d780e6024a06acb690206003c2df80d701aa166c0828009802609448008a4f259a0bbc1df80690012351c22541058b7e07ec52841038006003c2df80d701aa25ac410835902061c6c1b1945302c6155c47d82131386005c86b8207011d040e5b480f881ff000c1ac85bf1042342c04993d3002e190c0b685b50a8e11f462280ee81f3252c00180f904a203dc56240f9800603dc56640d78006)))) (q (q (ReplayFast.packedGroup 6 0x27c1f1805281a70084531894b1575014e001802f00121be419f80530d22034c138894b01e9034e3a1921a8003041c4a580011ced027e25d80fd0242002404f80030ba61d0c1b580931c36190c2248551048e0414283822d0ec22d0205ec5d301a5027e00480e9005e0e8405e83030e52027a031c063009e044483c830b148e05c450a4111944605c452a40f5805e122c5358a5d196e290c52f8a65249a4a9c96a872901e904261f1826b022203fa05ec30307c604bc41b8839030e04245318a112622290c52f8a65262e2c3440480bc82130f8c07f81091f2e3eec027817102f22932097ccb70ece4eb2029c04d0042014a090c0310005043e4a58a908217252c65b40dfa792000a04cc099012a17ca017c00300120cfc001800901be03f4018802f04aa20e41c78003129a2ab49a4402f88fe21a408587b9097600bc3b28dd1106e076c30586170ca64eec52e410b800602441d540fd938e002206fc00300121cec08580df00620f8c08780fd01fe0cfc088c10902e203860708a4c821f000c085800901be00c4832833f020300244f48255034e382c73b810f020200aa021c0030e760d5c6278eaf13de1d7c23a8043137d043e50d91491429042e00180090e7603a406f80310f2a0f8c07e80ff021205c4001800901be1e5498a868d1c1d042654c8a9b149226444a18dc3262e3e741df906b0b16292a07fca1b141e30ec50b40fd94224c445218a5f109a2c3470c87a708b61c5c2d040f780060d641c1405380a62aea067c0b5142902f60068a651f22265205dcb5d000501f65b9800280172a7c5348a5302e22882004c0030012002c48c80bd00fa0c247d580bb17aa365442683bd032e38dc33783571cb61cfc07b40bb8016246403e8fab25fa02ec00480bd0142004205ec00b04d1028600183571c3602f425140718006465c65a402380060d5c05087cd0cfa01ac10b936b1a162acc9288fe5018a2dbc31a83810c11002e005802300fa01c40678107077e207a067c07100fa008c0058009019e2f5c4a58acd1542100c54840cf80060d5c70d84a3017a4a644268ad30cde25a44a540bd889e1e1406840718976002c03e92610006002405e80030012002c011807d019e01c425184df17ae12ec075cad3151e4a6c7cb87f1111234cc54f407180061a442bb86d100e2128c26f844f07c603443b2883710720e5c4f940d1a256000a067c07d0046002c92c83bf01a2033c2ed8ead15de3c2401040d1a62a3ff2067c003004601f4005800901a2128c0678bd7097648dc918922f13822ae2067c00309be49641e083c30aee113c31d82791e5e0f8c06787651fea20e491b8399072e48bc0bc887f106d033e001844f0c76165c2c88c17230212d4599808e813729344ac802080e3000c31981db076203cc0cd8597128e209a036c00310d20d5c03881db0c72007c55481f8807b141c1f485968047002c004803d0e36008c03e944f23c21e2430b80ff020e2bec03488370fa61bec5664023807a1c6c2cd800b001201f4a2791e100da026c3488023019e1c8c52a409b80061e2443386210cbe20ea036c00300120d5c10880d100d900f62cd800b007a026c009807d01d63ff4339810705de2bec8358e7701123c84359871100b203f42b289a9049a192a083c95912962952075c009001600f404d807d01d61cfc36680ff07c6252c53f840d152103fe1c2800281d703ac1de80f9077e3ff43308a4c81f3000c1ab8e8301ef2e0410b8fe481d7213c5c28eac813700f42cd800b0012026c348802300fa30f400180bd000602841ab87cd0cfa128c31a84bb25360ef41a08121195e1334304409b807a002c004807d013612ec930409b80060d5c04d87cd01a201b425d845525364a6491b83bd0cba4cec2da821d08b61c1456540d1800602f61d88f7c80db000c1ab84a309764a6c1de834102421334036409b8006262c1de84bb253502261df8654807b00f4004808580c20042010c00d004101f60448008807b00240058089007a4984030cb65000500f6001836b042e0c849288b650c7616341de929a80170034004807d0016297c0308a5d254e0214884803d2199021652f807d00c2493452e82c125aa4a9c1ce895d14ce02245358bd50036064c2c58de10109018652f8a671dd2018404d86e907f21ce4535409b94be01f4533896f14b611941b0808914d61ea45ea8b270f561c12044c89d000501860018a672622333c030407d8006299c3918061913a29aa005c95d0016297467f8617219a44242b2829101b213bc2c040418006470c87d400b8006257453380090082298c2df896b134e09fc03984a3148633fc800806114d63ff43d48675001501860018073075e08643ce82e314d238348ca808f16910106006895d004233fa00dc7a921090026004801b12324bf47318e5b0d86010465982ef12ae203a020c01b1cc6246436180091cb64bf40ba80411c7a0b0c012c80f24861c7c361933d05ee0b049898e8d10da0092020c0030036398c48c871f0d86002472d8c1d005201042098f010ba603dc1844041803609a2014ce5b25fa013c48c8e8d1cc61b0c0ba81ef027e12ec2b58dbd101e490c23380bc8037000c004801b00522b045328a9b12ea293c9d683bf17aa2b14172886902e228740558031268a2a2c8cb84031c1218d42aa865d0bd900a600d80090052) (q (ReplayFast.packedGroup 6 0xc4a298b6900ce3e747468dc30d6621e447080b906a621f417783bf1e75019e000931114be06c452d88510652358a02ec00300120c9c02e889d05ca01bc55b8ab514c625c454c86c30e3e15ac337880f10a23ba492182f707860f04033406f822e008438d8b6880d3250c200405d800600240008349113a01a455b8ab514c625c454c871f1286013c20087f11512002c02e40698006002444e801900020d2400f805d8006024c31d8495003b000c049863b05ca1d5422485970b22007418c8317037612ac115808f00931334210401d8006024c31d84490b2e03bc2668d0b084211c44df81f916c2005a00cc003001a0c9c000812b00620d4ca2988e111c623a44608b6900160e746e18f9d039a2f9c05c86b30b163a344a18ac08017000c215838f031220e2004c003003200243e88001113a00bc09580310016514c5b480b50072302c00e402f805e00fe526834f143500be7ce8dc3007e0d3c5288959005e293a01fcdc31f3a287c4a88a1d005f33343ae400b8006227400f8003113a0024000800b28a6009a005c5c1001500765c28a888033000c0048001113a0074a298b69005e006402440398006171404991070a02430a017c003113a0004004801d28a600e200fc4bb013d00760018d0b0086142444e82e5064e1d540458823003e00ac037801d005e2a2455a8971128602b2017c9e9005e00fa021c00327ca26fa01fc54d0f762002017c7651b3900ae00185c10126154c22481a4803f000c411808b0eaa122c44e8d0b069205ac34485bd0246005c284854d003e00ac3d38ab91a76000c2cd8dc3109e0ef41e08f9b26761c44204821d120e11ac383402b8006007c17288010a5a05fc27c84d1133e4914976401f8f76043200ec00d143e287450d8353142a2384310928120861aca005c00306921d5404985530892270c7c185950c1632ac0774009800600343e8800114ce25745318009148622741a78c4914ca28443618ccd013a2bbc59880771b8a29740d384410d660072004c32714c6061467f400180024bf4004800b003e32cc0cb884f0f4e01a410e8e4e801700040058fab25fa05d47318fbb003e32cc0cb82ef1c1201a473b90ad17921a940438711116e234446c802b13fa17e447681eb071100ae177803f03d60994141805d1e71007e000802b027e002443d8e5b0212437a005c0010012007c005813e80570004134401f8002398c3e892fd00121be408a80430282007c195802f0fa21be406e873f0476396a00fc7d10df200ac017800310d20d5c00f81d30c160712015ce3d028238dc6e180b1011200ac65940b19c6e398c0ba8e5b03de02c45df40898112046c06e40438002045471e87d1001209a40948043032e11fc0924129963638da021c043027d045600092fd001204241348b8521be38dc72d831d01aa07ec6594109877a3bac0cb4089926a1a24084402f805e32ca02ad1b9042e0152000c0890eca000441c838f196a000a088c0030e6e059a044c003000251d40044041811243341c7804081fb12ec069c089166e034a078c0d315de25c200fc01f01f90296001873102cd002e39880df113613845a74001814a0004078800b021f12cc12a8837030e018e006865104aa2b0c5478a7d18f2018a084c00306ae0d0c5c085bd07a63b52078c0f10aee0294000800b0ca212cc534839704aa057c41b81090d2227cc26f810b8126000a084c1090002002454f8ab90cca2efc4518e0e82130294000800b04aa20dc305800900b60294000825500161944083c15f0ca209545618ad314fa2b8c55c40fd80060d5c2e485ed0d0219fc5c9401f800619f443483570b921af40ea87c101fa2af400f84c920a903f68db8176814b002439e91ff0006002439e836b014a000412a800b10720e3c04f88690a324d240fa805103aa4ac40cc40f180020042061c0030e7a02441b585c50eea03c408a813528421962052c0030002095441c838f102e000c005805100120dac0619205043a0004534806914a502264b280a48103296c52e8d0f14c9014e5ab815e8003000400580fd001212ec37c805301d22f5c4a5827080a70024000805901fa12ec0298081020e252c1df90df12d1020600680090df2257453280811485016600180910e12342c04987c300e6132c3b181f704ea3f8407b40018012002c07e887b00b203a425d800100a5016600580fd001221ec2cd84bb00b2014c02d860b19ba20dc4ba810a80b7000c2df896b020a0fec1b591eb0b2201443fc8cd3002e08c48ec405380121be40298a6a80b312ec00486f900b6041c00980531cee022402c894a81fb000c25d81090eca1dfc6e8919701fa000c9a3804c8213002400581018f721cf41728ed909e620047328eae81fb002407ac0030e7a1d4a037c61700dd03a665b800d106e20e40c3865114d6296c52e8a652136018e21989b080a72954017c2ef0251002e001805300161d94017803100c620dc1f186170149018e001800b01220022029c003001600bc00484bb067e04b2005c02f00120484029800b07c6018c05285650c2e27a42c0842322c102960878a5c80c7000c00580530242002407e833f005e0f8c05281090d22018c07a40a580120a5c080409f9afa27a2005c0530022014c090809f00160294001409f8012000c3848093099211242a2863b0a0d014e09080fd0976) (ReplayFast.packedGroup 6 0x3fba00bc00310d20b9439e80310156344428c91970aaa36c49c887c1038617b2008c007014a00041a4802b000a0054008801d002e00fc256803d015a18844f488370eca0402024c34f148900f600180a501ea09546ce810b0c76091a00bc007002200041a48015000a005c2ee803d014a027c00e403d80060b9439e81011ba203b40eb8d3902a2412ca454017802a001400380a5003a03d400b401d832e07bc428401784aa000c6c188168023000c00380a5000a00540008349006200d401f80110b9a00743dc8016803b000400a803f006a02b431089e8802f1cf400b801d08ea3aba00ec00305ca1cf427991970056384c7ff84a70486200419280e71ba1005e00182e50e7a13cc8cb80a5240a0f6c170847909c2005c03a81d116ee007423a8de708ae1fcc260401d897a12fc3f984f48023000c01580a501221a3412a80930006154c2248d9d0c7600f2002c003000e00041a4873d014a0b94002801110d211fc02881e107b6098c402880727a61ee43e0817f0f46495a008c001002a001400380a5069200ac39e801d00a248141ed801108aa02b462380170b66115432b85b90d1212048d582db037a4aca008c05d000603d404882e5014a1cf4049802f00ae005c386811f08860044024405d800603d404882e5014a1cf404980570e1a16f4008868880af000c017916b1002023c0c084fd029e165a017c7bf0a92200200ec005000e1e54001800108f60d2401582e50e7a00bc4f7801d037e047c0d98d3916760514871920104864242017c02f0cad00d6659834f029100be32e884d0f4e3b8a00ec7c113750016003801500020d24036801d0e7a001408c8f7301b5001600083490056001471b819706bd00ae001822d2519001600180a505ca00c439e8287005600041a480050f82005c8b58d4d209608c407182cd063e084c1f0827b20ed0016002848122d63adc2de40058006038c064804d000900ae39e8c46803b030c03b4015800e00041a49080801f02d40108a8880132d4c001400780020d24003800f02920d3c6598009003a0052014c7bd1ba2200a00ec003113a24640a0801d1c7a0b94434807b0b92398c09f88690f7a200c3b28d4a803b000c172886900f61724049813f0f7a1dfc40140158006001c0048141123200040078149113a398c38f834f19664bf471b8ccd1926370c354813f1216005471e832b017e02c200ac003000e00040078149069e32cc48c8e37113a04fc6668057005100260038001001e05241a78cb305ca0d24004886900f625343de813e8013000c00389190002003c0a4889d1cc61b0c38f834f19664bf40ba87d11c6e324c6668dc30d5204fc48580151c7a242405f8008802b000c00389191c6e00040078149069e32cc44e8ccd0052022c015400f8006001c97e891900020d240078cb3032e22747318015015601b4161815c802b04ac0ba8e37199a2e1442881ef0cca19ac03b829d1c79003e003891900020d240908141001e1cfc01780331cb5003e0018327000e04840958e3703ce262c1de835e8013396c0f782f5177d001e001800f0012000444e8007002a007405992970e3e017c1d580350eca017202fc71f07f22da4128403585ca21a42ab894d0eaa174c02f80a72722028c35b80990f9d00760018015001e00243e8812b015634441de8851006a19bc542401580062274172800910d200041a4801d00d602042ab8755002902ce50f834f14a1029e00191970fde4d2495882cb19d102060018009113a00740358001000e0b94434834928a601440f08839071e4d240fa81d525620f6405382cb037609640fe8d3b13e101ae00182e510d21d941d5805103c204c43408112803b000c007800900020d2401880ab1a2214641de91970c6a15545bc85ec800f003c004800700062274172811d0b9221a441c838f269207d41de884f21be1e9c12c8a9e800f0024007800300020d2444e82e5023a1724434801d000e20dc41c860b071e17b404081f4800f21a44a683ab0f4e001c001802f10d2360c0fa81f90cfe01aa00ac839071e0052040c67f03f100760018001069200bc44e82e5023a1a442bb801d0126514c26f8b69106e20e44f98397051a299c4f18a64805f000c17281dd0a32059431a9196802b201469a83fe801f000c00487d100020d2444e802f001e01b404e80ad0aca185c05980810b0200b4067834f002a29441228a4e816721a44a683ab0f4e2134427865d077a0a6c95440ad948e0d3c50a409d800601b417288690b7e25ac082810303764ac405381d50d4e024a036c0030b960774688851900da070c1ec91970aaa4afc7f7400f800600bc44e800900020d2433e806d013a003c02881310006002402881e1113a0b944348001069220dc41c860b071e1af40fa81d525620f6405382cb037609640fe8d3b151e51ec561400f90d2003a04ec67d10d216fc31980b325522054612859080db000c54b851880d7000c03682e502ca01ac2648609018a32bc87d83df170101ae9a58002805f000c00480d505ca2274093811d005e01765b488372212187452e8a8b048a2a32017c00301aa2274172811d00d612ec69d84ae8013000c02e80090fa2227401780030062514c095806f156e2ad45268e4b153229dc5b88c931ac2145c379402f800200bc044ca11069e290a037c003001a4c7c66680010256))) (q (q (ReplayFast.packedGroup 6 0x344a58fbb1f2e194415b8a7115161d9c41c8399040627343ef40198ca229fc5628a91086631e44a187f10555005e00180310012002c00385cb002e1cdc02a4017800600140188651001203a400b80530039005e001800900620014074812b13022a4405a87f10976018c25940098006004400580070d22001400085771632002401a9297004a272c3b3872919ba20e41cc83972026252c43f84df01250056001805b26aa4452008c003001646b41de8011027e21ec09284ba8023000c00b80010692002c0028015138e092c0088383235a0f4c8e49089015e2f5c07480fb003200764a584bb021d006e315806280332f5c3288a7f158a2a449238aa1128631e492187f1201e2792008c003235a0ef48e48b7f0021005e001800d002a002c3848509235a0ef4119824b064e001c0028001025600c439f835311c223a4443804b0032005c97e4019800a03a400bc651109e1e9c38c845b002e3eec359804f14e62a6c7728a84802f194453f8ac51dca2a4200ac003001646b41e987092392092c003800500020d241fd800900b20e0c844819d25da0c7c1c7801c80170014000800b0046005400c944f003e005c05980ad1ffa00943f88e8d139615843d4801b21362564427858b10e623943ee40258112000200fc00501c9005e09580070016008c00a80190d22005c0028bd7003e00945668a9d151a29444d48fbb1ac241e43594025800a513c00f8e8d004a1cac75280c71491009653f9271248e2a843d982c10de5007e0028a6714d6297c5218a5b0f522c9c42740178002001c00580150692005c0029272802f000c2e5821703ba01c43c286f509f6140422286b90db64f4c13782ac802b000c011800b000e1a4400280012686181c00b822500620bac072801f06c62da43f88015001a0d8c5668ac1213610cc3b3835a802b003400a8afb1c120efc3f88e8d26fe271436190ab035a2a1c4f040238016001c0028001069200240598017016e018494c802314d22b4c57d872b018e2a7a011c003042e0c8407985bf01ae269a005c003000a0c9c0058023004a246497e8fab1cb6031c1c28140804b000c011802500163df48cb84df000a010425d8bd701d629a2011c003004a002c7be83af232e0ec49b58217000e001400083491366008c68583e5248a438c7f293d3008613847cd874116de0f841ef85290d7a2664020813e804b000c0058f7d232e0e3c050844f01a21d9400ec839027d002e003800526860d8c005822516d2007415f8563003e246473186c30049007e96a836316d234cc027830b159a01a4562401d844a0c9c6858043012e1424278801d1232398c0a08309067608a417e8e8d008e06bc127401d844a14241b18b6905d6005425d857f253612cc31485de802b185c2b2894b161e2b12005c00300020014003934300160d8c1a48e1b012601cc3218163070e01444db82470b7e0054001800506c6024c003864300020d2470d807302c60e1c9a1800b00a226dc1238b690b7e0afc2bb869105d6007494c8d3b033a2b0c2bf84b31e02033200ec4bb0066020a005c003001a0d8c193812b00621cfc5a98353057e08944748bff0016005648c8309062a0a8a005cd33009e021c1858e8d1599001e00381110016000400a801f003a009c0158039007d00ae0058015003e00740028027025603c425d401f800600040058031007e00d400a802b0976383c000931526220d3c07f40158016000400f8015006a00fc0138039897600ae577834f0135009e0028651033a041a00ac005003e1944005812b007209ac00a8e37032e38f40a082c91f560bec6e18bc91f76056424d4015800a00e400a401f8006002c0038005000200c401a83a1002b034c00f400b8006001c0008349049646b48e483bd07a603ec4e3800b109e1e9c0088239095a42243f3818109764e2a008d1b723c9002e001800d000a001c12587090a1246b41de8327000204ac498835311d221440f79311245e489c0788fbb19ba002c043804f03bd001e0028001000e004401f8ffd0cc2005200cd20f0005005e303834f060900460018007000a0c9c00b944f00223df48cb8019095a009c03f830901fa4a62013c44f0152034200cc00300223df48cb936b042e001c00b80010692342c021809707ce006422a80f91fca0ef45bd40198086021431d84c90d121822008c017000a4d0c107944f16d200440138268802f000c1c2800506c6083c5b48011002e0afc33284bb246d005e002820f06c62da400893431b86122c193859b1a16010c284816b044a07fc74686a90e8a242c00b8e631f560c2415186c317fa11b412786e2802f370c7ce914906160192008c66100420cea003c003000a04ac01880070022005c1b880e501c2496498f83bf00cd005e002820f00de0072008c003000a001c008837101ca034c00ac4bb24e50046001859b000e0014018944f02564d0c1078607077e21445c286690cd601dc1128b6903fe213c14e937e800f000c0028031289e04ac193800700223df41b8838f03ce01fc75690991e4100460018007064e0014018812b041e079c5778018800f000c0028001069206e4740811b115e0ef401c88510cba16f4427847d0612038c069936b003d00160018005002a001c00083490e7a0b940088869002e00d4022805103c2201440387c1014e024428281d508b2) (ReplayFast.packedGroup 5 0x352c2a040118002002400884a90cde15ac007803d02ae0004172801310d200fc03d8025005201e2008c00f01aa004c04e400f80120004002800700421762005c00100f10026000803a800f00042ea400582c2000600580110002001400794468003000400c801700621d9405d8009151e44240034019800200646ba8007001e09548844019803e005e008800f28ba0016002801180460002004c0170e9201f437b879d003a009a002c00b000200bc002800f04aa006400880070012336451040118012000400891c91dd603dc1eb9089006a360c00d4019801e00ac00280010032004c01c810b006e006c01a8443090210847238dbb098e13dc06087cb00860ff404a85bf008900ae015800f000e00b4547402f9aea00b44d1402b800a007e00780010032002439e8039021600ac1728033005e01040608869003e09da016c617106e159430b800106fe20ec2c08291005a13bc06c4005801e004c0238d3b000a2b0a00fcd8d003d011e007825480073df400140458296000a021c247000501062bd8002807f1724001403d8156000a006c00d0b4500e64fa8002806f07c40014035811e000a019c091000500c6a3a800280570c040014027a53a000a012ce1b0005008e5af8002803f3034001401d81e6000a00dc31f000500661d18002802f085c001401386d6000a008c3590005002e007813e8013000c00083a30cc6000c00083231aea00c40058141059200247d58e6302ea19441b683a306fe268c2b2861505b64bbc065832503fa08a476390f50df2107c3b584a51bc2162c01b89030d321ebc3ea846f1a59002e0018009006200041918d75001e27a400d84b28013000c000832306da0e8c01885190012398c0058140801f20b40004009800600041d1812b06460db428c800880170cac00340098fa2001c5f7800e800f268c0004005800620e489786e08003001400080070d22002c0088009002600d405680251396044494b80170ece3374394848b107218ac314839702be3eec439858b0fb21f7c48a87af0a7d005e00689cb015a00d432892970ece337441c862b0c5226c421980490119004e00180090022002c0038691000a04ac01881110ca2004c00c92fd1966065c7318e3d1f5605041618e5b10a234cc337867915f637840a3871111e22214025862e8027000c0028031001600440048111002e05d497e8cb3032e398c71e82c91f5605041778851027e37845e484bb0aca004c30a8b0f25de1acc2fa853707120a0c6b44019800a0004074800d17ae194400c8f971f76252c00e909b0fe216ac2c588e906a60efc7048699138a29cc54d81a908661d9c4d88d68803b)) (q (ReplayFast.packedGroup 3 0x79400680010b86008c752892a8007000403c8007000200240f28001000a018400183f5071e4332006c00700021692003c001001e001c39880df00f2226c4528b4e800f0014000801107ea002430b800d000201e400783a9000d00362f78f86800f0014003800900220132003c005001e08bc0008005000e005c2e1801107ea002430b85650bb219840064019a1be12a2008c00105be004200bd1c7001f000403c80bb00020b7c000800900220fd4007886907aa004c1728017095219bc65680190a8201ec212401780020fd400b8019800215941b786c303b1005e002800105ca004c1fa886906de047403d8d0b09e2) (ReplayFast.packedGroup 2 0xb000604444168001000a12ec006800722120fd2003c003000e000449584bb06de003c2e183bf0026004400485d9002a0062008c00100061d0c25d90df095202f41d0400f800621ec02c400d801a001400180010eca1d9c018836e801300341f880048007001c000800307aa)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h53 h58 h59 h63 h64 h84 h96 h122 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u32 := (R u96 Z1587 96)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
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
  have u145 := (R Z3477 u205 205)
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
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2908,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z863,Z4007,Z863,Z863⟩,(R u96 Z1636 96),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u7 Z295 7),Z3351,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1063 6),Z4110,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1786,Z2412⟩,⟨⟨Z480,Z3641,Z480,Z480⟩,Z1275,(R u70 Z1949 70),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u6 Z648 6),Z3931,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1431,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2783⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3103 u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z913,(R Z4027 u53 53),Z913,Z913⟩,(R (R Z1687 u105 105) u113 113),Z2341⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3412,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1103 70),Z4128,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1828,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z516,Z3746,Z516,Z516⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1997 71),Z2650⟩,⟨⟨(R u7 Z694 7),Z3951,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1505 u32 32),Z2185,Z2803⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u125 Z3186 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z979 84),Z4061,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1722,Z2365⟩,⟨⟨(R Z391 u137 137),Z3473,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u71 Z1148 71),Z4147,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1851,Z2487⟩,⟨⟨Z555,Z3895,Z555,Z555⟩,(R (R Z1371 u89 89) u123 123),Z2034,(R u84 Z2682 84)⟩,⟨⟨(R u71 Z730 71),(R Z3969 u53 53),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u63 Z1549 63),Z2251,Z2839⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u96 Z3306 96),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u84 Z1002 84),Z4081,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1751,(R u63 Z2385 63)⟩,⟨⟨Z448,Z3581,Z448,Z448⟩,(R u84 Z1202 84),(R u6 Z1912 6),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z601 u5 5),Z3915,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u96 Z1407 96),Z2063,Z2742⟩,⟨⟨Z792,Z3991,Z792,Z792⟩,(R u96 Z1617 96),Z2267,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2926 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z873 84),Z4011,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1640,(R Z2324 u105 105)⟩,⟨⟨(R u71 Z301 71),Z3372,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1071 6),Z4115,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1798,Z2421⟩,⟨⟨Z493,Z3647,Z493,Z493⟩,Z1283,Z1958,Z2626⟩,⟨⟨(R u70 Z661 70),Z3935,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2787⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u125 (R u121 Z3138 121) 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z925 84),Z4048,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1698,Z2346⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3422,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1118 7),Z4133,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1833,Z2468⟩,⟨⟨Z526,Z3757,Z526,Z526⟩,Z1328,(R u71 Z2003 71),Z2658⟩,⟨⟨(R u7 Z701 7),Z3957,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1511 96),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u63 Z2811 63)⟩⟩,⟨⟨⟨Z141,(R Z3210 u122 122),Z141,Z141⟩,⟨(R u84 Z986 84),Z4067,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1730,Z2369⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3495,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1155 71),Z4151,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1880,(R u57 Z2502 57)⟩,⟨⟨Z562,Z3899,Z562,Z562⟩,Z1375,Z2040,(R u84 Z2686 84)⟩,⟨⟨Z746,Z3973,Z746,Z746⟩,(R Z1555 u32 32),Z2255,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u96 Z3310 96),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1032,(R Z4085 u53 53),Z1032,Z1032⟩,Z1763,(R u63 Z2390 63)⟩,⟨⟨Z454,Z3586,Z454,Z454⟩,(R u57 Z1223 57),(R u6 Z1920 6),Z2579⟩,⟨⟨Z612,Z3919,Z612,Z612⟩,Z1411,(R u57 Z2074 57),Z2765⟩,⟨⟨(R u1 Z802 1),Z3995,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1621 96),Z2271,Z2893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3052,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z880,Z4018,Z880,Z880⟩,(R u1 Z1650 1),Z2332⟩,⟨⟨(R u71 Z309 71),Z3378,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1077 6),Z4119,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1812,Z2435⟩,⟨⟨Z501,Z3670,Z501,Z501⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1974 7),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z673 70),Z3941,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1486,(R (R Z2164 u105 105) u122 122),Z2792⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R u125 Z3155 125) u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z931 84),Z4053,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1705,Z2355⟩,⟨⟨(R u1 Z370 1),Z3441,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1126 7),Z4137,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1839,Z2474⟩,⟨⟨Z532,Z3818,Z532,Z532⟩,Z1339,Z2016,Z2674⟩,⟨⟨(R u71 Z714 71),Z3961,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1519 96),Z2205,(R u63 Z2815 63)⟩⟩,⟨⟨⟨Z189,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z189,Z189⟩,⟨(R u84 Z992 84),Z4071,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1741,Z2376⟩,⟨⟨Z431,Z3505,Z431,Z431⟩,⟨(R (R Z1184 u20 20) u32 32),Z4156,(R (R Z1184 u20 20) u32 32),(R (R Z1184 u20 20) u32 32)⟩,Z1889,Z2547⟩,⟨⟨Z576,Z3903,Z576,Z576⟩,Z1391,Z2048,Z2690⟩,⟨⟨(R u96 Z768 96),Z3979,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1565 96),Z2259,Z2859⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3319,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1045,Z4102,Z1045,Z1045⟩,Z1773,Z2395⟩,⟨⟨Z463,Z3606,Z463,Z463⟩,(R u57 Z1231 57),(R u6 Z1925 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3923,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u84 Z1415 84),(R u57 Z2081 57),Z2770⟩,⟨⟨(R u1 Z811 1),Z3999,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1627 96),Z2275,Z2898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3099 u122 122) u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z889,Z4023,Z889,Z889⟩,(R Z1661 u161 161),Z2336⟩,⟨⟨(R u71 Z313 71),Z3385,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1097 70),Z4124,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1824 u44 44) u164 164),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z507,Z3696,Z507,Z507⟩,Z1312,(R u71 Z1988 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3947,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1491,(R Z2169 u122 122),Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z939,Z4057,Z939,Z939⟩,Z1716,Z2359⟩,⟨⟨(R u1 Z379 1),Z3469,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1139 71),(R Z4142 u53 53),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1847,Z2483⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3825,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1347 u59 59) u155 155),Z2023,Z2678⟩,⟨⟨(R u71 Z723 71),Z3965,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1525,(R (R Z2220 u105 105) u123 123),Z2833⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3302,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u84 Z998 84),Z4075,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1745,Z2380⟩,⟨⟨Z440,Z3524,Z440,Z440⟩,⟨(R u96 (R u84 Z1194 84) 96),Z4162,(R u96 (R u84 Z1194 84) 96),(R u96 (R u84 Z1194 84) 96)⟩,(R Z1900 u69 69),Z2554⟩,⟨⟨Z580,Z3909,Z580,Z580⟩,(R u84 Z1403 84),Z2059,Z2694⟩,⟨⟨Z778,Z3985,Z778,Z778⟩,(R Z1586 u127 127),Z2263,(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3323,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1054 u69 69),Z4106,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1778,(R u63 Z2401 63)⟩,⟨⟨Z472,Z3613,Z472,Z472⟩,Z1269,(R u70 Z1941 70),Z2594⟩,⟨⟨(R u6 Z641 6),Z3927,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 (R u84 Z1419 84) 96),Z2122,(R Z2778 u53 53)⟩,⟨⟨(R u65 Z830 65),Z4003,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1632 96),Z2289,Z2903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2909,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z866 u20 20),Z4008,(R Z866 u20 20),(R Z866 u20 20)⟩,(R u96 Z1637 96),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u7 Z296 7),Z3352,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1065 6),Z4111,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1789,Z2413⟩,⟨⟨Z481,Z3642,Z481,Z481⟩,Z1277,(R u70 Z1950 70),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u6 Z650 6),Z3932,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2784⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3104 u122 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z916,Z4028,Z916,Z916⟩,Z1693,Z2342⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3413,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1105,Z4129,Z1105,Z1105⟩,Z1830,Z2463⟩,⟨⟨Z519,Z3750,Z519,Z519⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1999 71),Z2652⟩,⟨⟨(R u7 Z695 7),Z3952,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1508 96),Z2188,Z2804⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u125 Z3187 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z980 84),Z4063,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1724,Z2366⟩,⟨⟨(R u65 Z396 65),Z3488,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),(R Z4148 u53 53),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1875 u5 5) u53 53),(R u57 Z2490 57)⟩,⟨⟨Z556,Z3896,Z556,Z556⟩,(R (R Z1372 u89 89) u123 123),Z2035,(R u84 Z2683 84)⟩,⟨⟨(R u71 Z732 71),(R Z3970 u53 53),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u63 Z1550 63),Z2252,Z2844⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3307,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z1003 84),Z4082,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1752,Z2387⟩,⟨⟨Z450,Z3582,Z450,Z450⟩,(R u96 Z1204 96),(R u6 Z1914 6),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z602 u5 5),Z3916,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 Z1408 96),(R u57 Z2067 57),(R Z2749 u113 113)⟩,⟨⟨(R u1 Z795 1),Z3992,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1618 96),Z2268,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2927 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z875 84),Z4012,(R u84 Z875 84),(R u84 Z875 84)⟩,(R u1 Z1644 1),Z2329⟩,⟨⟨(R u71 Z302 71),Z3373,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1073 6),Z4116,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1799,(R Z2432 u127 127)⟩,⟨⟨Z495,Z3651,Z495,Z495⟩,Z1286,(R u7 Z1965 7),Z2630⟩,⟨⟨(R u70 Z664 70),Z3936,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u125 Z1458 125),Z2154,Z2788⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u125 (R u121 Z3148 121) 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z926 84),Z4049,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1699,Z2348⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3424,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1120 7),Z4134,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1834,Z2470⟩,⟨⟨Z527,Z3810,Z527,Z527⟩,Z1333,(R u71 Z2004 71),Z2659⟩,⟨⟨(R u7 Z703 7),Z3958,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1512,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2812⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u63 Z3231 63),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z987 84),Z4068,(R u84 Z987 84),(R u84 Z987 84)⟩,Z1731,Z2371⟩,⟨⟨Z421,Z3498,Z421,Z421⟩,⟨(R u71 Z1156 71),(R Z4153 u53 53),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1881,(R u57 Z2503 57)⟩,⟨⟨Z566,Z3900,Z566,Z566⟩,Z1378,Z2042,Z2687⟩,⟨⟨Z752,Z3974,Z752,Z752⟩,(R u96 Z1561 96),Z2256,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3311 u127 127),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1037,Z4086,Z1037,Z1037⟩,Z1768,(R u63 Z2392 63)⟩,⟨⟨Z457,Z3598,Z457,Z457⟩,(R u57 Z1225 57),(R u6 Z1921 6),Z2583⟩,⟨⟨Z613,Z3920,Z613,Z613⟩,(R u96 (R u84 Z1412 84) 96),(R u57 Z2076 57),Z2766⟩,⟨⟨(R u1 Z804 1),Z3996,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1622 96),Z2272,Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3095,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z882 84),Z4020,(R u84 Z882 84),(R u84 Z882 84)⟩,(R u1 Z1653 1),Z2333⟩,⟨⟨(R u71 Z310 71),Z3380,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1089 70),Z4120,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1820 u44 44) u164 164),Z2437⟩,⟨⟨Z503,Z3689,Z503,Z503⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1976 7),(R Z2643 u113 113)⟩,⟨⟨(R u70 Z674 70),Z3942,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1487,(R (R Z2166 u105 105) u122 122),Z2793⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3158,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z933 84),Z4054,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1707,Z2356⟩,⟨⟨(R u1 Z373 1),Z3443,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1127 7),Z4138,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1841,Z2476⟩,⟨⟨Z535,Z3820,Z535,Z535⟩,(R (R Z1344 u59 59) u155 155),Z2017,Z2675⟩,⟨⟨(R u71 Z717 71),Z3962,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1520 96),Z2214,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z993 84),(R Z4072 u53 53),(R u84 Z993 84),(R u84 Z993 84)⟩,Z1742,Z2377⟩,⟨⟨Z433,Z3517,Z433,Z433⟩,⟨(R (R Z1189 u20 20) u32 32),(R Z4158 u53 53),(R (R Z1189 u20 20) u32 32),(R (R Z1189 u20 20) u32 32)⟩,Z1890,Z2548⟩,⟨⟨Z577,Z3904,Z577,Z577⟩,(R (R Z1396 u20 20) u32 32),Z2049,(R u84 Z2691 84)⟩,⟨⟨(R u96 Z771 96),Z3980,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1566 96),Z2260,Z2860⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3320,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1048,Z4103,Z1048,Z1048⟩,Z1774,(R u63 Z2396 63)⟩,⟨⟨Z466,Z3608,Z466,Z466⟩,(R u57 Z1232 57),(R u70 Z1935 70),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z630 u69 69),Z3924,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u84 Z1416 84),(R u57 Z2083 57),Z2771⟩,⟨⟨(R Z814 u145 145),Z4000,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1628 96),Z2276,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3100 u122 122) u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z896,Z4024,Z896,Z896⟩,(R u65 Z1670 65),Z2337⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3386,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1099 70),Z4125,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1825 u44 44) u164 164),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z510,Z3697,Z510,Z510⟩,(R Z1316 u89 89),(R u71 Z1991 71),Z2647⟩,⟨⟨Z682,Z3948,Z682,Z682⟩,Z1499,Z2170,Z2800⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,(R Z4058 u53 53),Z942,Z942⟩,Z1718,Z2360⟩,⟨⟨(R u1 Z383 1),Z3470,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1142 71),Z4143,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1848,Z2484⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3854,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1348 u59 59) u155 155),Z2025,Z2679⟩,⟨⟨(R u71 Z726 71),Z3966,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1532,(R Z2221 u123 123),Z2835⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u96 Z3303 96),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u84 Z999 84),Z4078,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1746,Z2381⟩,⟨⟨Z442,Z3545,Z442,Z442⟩,⟨(R u84 Z1196 84),Z4163,(R u84 Z1196 84),(R u84 Z1196 84)⟩,(R Z1901 u69 69),Z2557⟩,⟨⟨Z590,Z3910,Z590,Z590⟩,Z1404,Z2060,(R u125 Z2728 125)⟩,⟨⟨(R u96 Z781 96),Z3986,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1614 96),Z2264,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3325,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1055 u69 69),Z4107,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1780,Z2404⟩,⟨⟨Z474,Z3632,Z474,Z474⟩,Z1271,(R u70 Z1944 70),Z2601⟩,⟨⟨(R u6 Z642 6),Z3928,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1420 96),Z2124,Z2780⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4004,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1633 96),(R (R Z2297 u61 61) u173 173),Z2904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2910,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z868 u20 20),Z4009,(R Z868 u20 20),(R Z868 u20 20)⟩,(R u96 Z1638 96),(R u125 Z2305 125)⟩,⟨⟨(R u7 Z297 7),Z3353,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1067 6),Z4113,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1794,Z2415⟩,⟨⟨Z484,Z3644,Z484,Z484⟩,Z1280,(R u70 Z1951 70),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u6 Z651 6),Z3933,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2785⟩⟩,⟨⟨⟨Z35,(R u125 (R u121 Z3136 121) 125),Z35,Z35⟩,⟨(R Z919 u20 20),Z4029,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1695,Z2343⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3415,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1110,Z4130,Z1110,Z1110⟩,Z1831,Z2464⟩,⟨⟨Z521,Z3752,Z521,Z521⟩,(R Z1321 u122 122),(R u71 Z2000 71),Z2653⟩,⟨⟨(R u7 Z697 7),Z3955,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1509 96),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2805⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u125 Z3192 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z981 84),Z4065,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1725,Z2367⟩,⟨⟨(R u65 Z399 65),Z3489,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z4149,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1876 u5 5) u53 53),(R u57 Z2496 57)⟩,⟨⟨Z557,Z3897,Z557,Z557⟩,(R Z1373 u123 123),Z2038,Z2684⟩,⟨⟨Z735,Z3971,Z735,Z735⟩,(R u63 Z1552 63),Z2253,Z2845⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u96 Z3308 96),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4083,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1754,(R u63 Z2388 63)⟩,⟨⟨Z451,Z3583,Z451,Z451⟩,(R u96 (R u84 Z1207 84) 96),(R u6 Z1915 6),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R Z604 u5 5),Z3917,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u84 Z1409 84),(R u57 Z2070 57),Z2753⟩,⟨⟨(R u1 Z798 1),Z3993,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1619 96),Z2269,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2928 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z876,Z4016,Z876,Z876⟩,(R u1 Z1647 1),Z2330⟩,⟨⟨(R u71 Z303 71),Z3375,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1074 6),Z4117,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1800,(R Z2433 u127 127)⟩,⟨⟨Z496,Z3661,Z496,Z496⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1967 7),Z2639⟩,⟨⟨(R u70 Z667 70),Z3939,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1475 u89 89),Z2158,Z2790⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u125 (R u121 Z3149 121) 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z928 84),Z4051,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1701,Z2351⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3425,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1122 7),(R Z4135 u53 53),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1836,Z2471⟩,⟨⟨Z528,Z3816,Z528,Z528⟩,Z1334,Z2005,Z2661⟩,⟨⟨(R u7 Z704 7),Z3959,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1513,(R (R Z2196 u59 59) u171 171),Z2813⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z988 84),Z4069,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1733,Z2372⟩,⟨⟨Z424,Z3500,Z424,Z424⟩,⟨Z1158,Z4154,Z1158,Z1158⟩,Z1883,Z2541⟩,⟨⟨Z569,Z3901,Z569,Z569⟩,Z1379,Z2043,(R u84 Z2688 84)⟩,⟨⟨(R Z760 u32 32),Z3975,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1562 96),Z2257,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3317,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1039,Z4087,Z1039,Z1039⟩,Z1769,Z2393⟩,⟨⟨Z459,Z3602,Z459,Z459⟩,(R u57 Z1226 57),(R u6 Z1923 6),Z2586⟩,⟨⟨Z619,Z3921,Z619,Z619⟩,(R u96 Z1413 96),(R u57 Z2078 57),Z2767⟩,⟨⟨(R u1 Z806 1),Z3997,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1623 96),Z2273,Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3097,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z884 84),Z4021,(R u84 Z884 84),(R u84 Z884 84)⟩,(R u1 Z1655 1),Z2334⟩,⟨⟨(R u71 Z311 71),Z3382,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1091 70),Z4121,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1821 u44 44) u164 164),Z2439⟩,⟨⟨Z504,Z3690,Z504,Z504⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1977 7),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z676 70),Z3943,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1488,(R (R Z2167 u105 105) u122 122),Z2794⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3178,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z935,Z4055,Z935,Z935⟩,Z1710,Z2357⟩,⟨⟨(R u1 Z376 1),Z3445,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1129 7),Z4140,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1842,Z2479⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3823,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,(R (R Z1345 u59 59) u155 155),Z2019,Z2676⟩,⟨⟨(R u71 Z720 71),Z3963,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1522 96),(R (R Z2217 u105 105) u123 123),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z995 84),Z4073,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1743,Z2378⟩,⟨⟨Z434,Z3519,Z434,Z434⟩,⟨(R u96 Z1191 96),(R Z4159 u53 53),(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1892,Z2551⟩,⟨⟨Z578,Z3907,Z578,Z578⟩,(R (R Z1400 u20 20) u32 32),Z2051,(R u84 Z2692 84)⟩,⟨⟨(R u96 Z775 96),Z3983,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1571,Z2261,Z2862⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3321,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1051 u69 69),Z4104,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1775,(R u63 Z2398 63)⟩,⟨⟨Z468,Z3610,Z468,Z468⟩,(R u57 Z1234 57),(R u70 Z1938 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z633,Z3925,Z633,Z633⟩,Z1417,Z2086,(R Z2776 u53 53)⟩,⟨⟨(R u65 Z821 65),Z4001,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1629 96),Z2280,Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3101 u122 122) u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z4025,Z898,Z898⟩,(R u65 Z1673 65),Z2339⟩,⟨⟨Z315,Z3388,Z315,Z315⟩,⟨(R u70 Z1100 70),Z4126,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1826,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z512,Z3703,Z512,Z512⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1993 71),Z2648⟩,⟨⟨Z686,Z3949,Z686,Z686⟩,Z1500,Z2181,Z2801⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z950,Z4059,Z950,Z950⟩,Z1720,Z2361⟩,⟨⟨(R u1 Z385 1),Z3471,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1144 71),Z4144,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1849,Z2485⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3866,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1365,Z2028,(R u84 Z2680 84)⟩,⟨⟨(R u71 Z727 71),Z3967,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1534,(R (R Z2222 u105 105) u123 123),Z2836⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3304,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u84 Z1000 84),Z4079,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1748,Z2382⟩,⟨⟨Z443,Z3546,Z443,Z443⟩,⟨(R u96 Z1198 96),Z4165,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R Z1902 u69 69),Z2560⟩,⟨⟨Z596,Z3911,Z596,Z596⟩,Z1405,Z2061,Z2729⟩,⟨⟨(R u96 Z784 96),Z3987,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1615 96),Z2265,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3327,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1056 u69 69),(R Z4108 u53 53),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1783,Z2409⟩,⟨⟨Z477,Z3635,Z477,Z477⟩,Z1272,(R u70 Z1946 70),Z2610⟩,⟨⟨(R u6 Z644 6),(R Z3929 u53 53),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u84 Z1421 84),Z2126,Z2781⟩,⟨⟨Z845,(R Z4005 u53 53),Z845,Z845⟩,(R u96 Z1634 96),(R (R Z2299 u61 61) u173 173),Z2906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2911,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z872 84),Z4010,(R u84 Z872 84),(R u84 Z872 84)⟩,(R u96 Z1639 96),(R u125 Z2318 125)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3357,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1069 6),Z4114,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1795,Z2419⟩,⟨⟨Z490,Z3645,Z490,Z490⟩,Z1281,Z1952,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u6 Z653 6),Z3934,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2142 u58 58) u170 170),Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 (R u121 Z3137 121) 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z921 u20 20),Z4030,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1696,Z2345⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3417,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1116 7),Z4132,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1832,Z2465⟩,⟨⟨Z522,Z3756,Z522,Z522⟩,Z1322,(R u71 Z2002 71),Z2655⟩,⟨⟨(R u7 Z700 7),Z3956,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1510 96),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u125 Z3194 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z984 84),Z4066,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1727,Z2368⟩,⟨⟨(R u65 Z405 65),Z3491,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1153 71),Z4150,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1879,(R u57 Z2497 57)⟩,⟨⟨Z560,Z3898,Z560,Z560⟩,(R (R Z1374 u89 89) u123 123),Z2039,Z2685⟩,⟨⟨Z739,Z3972,Z739,Z739⟩,(R u63 Z1553 63),Z2254,(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u96 Z3309 96),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1031,Z4084,Z1031,Z1031⟩,Z1760,Z2389⟩,⟨⟨Z453,Z3585,Z453,Z453⟩,(R u57 Z1220 57),(R u6 Z1918 6),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z607,Z3918,Z607,Z607⟩,(R u84 Z1410 84),(R u57 Z2072 57),Z2764⟩,⟨⟨(R u1 Z800 1),Z3994,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1620 96),Z2270,Z2891⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z878,Z4017,Z878,Z878⟩,(R u1 Z1649 1),Z2331⟩,⟨⟨(R u71 Z308 71),Z3376,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1076 6),(R Z4118 u53 53),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1806,(R Z2434 u127 127)⟩,⟨⟨Z500,Z3663,Z500,Z500⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1968 7),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3940,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1481,Z2161,Z2791⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u125 (R u121 Z3150 121) 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z929 84),Z4052,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1704,Z2353⟩,⟨⟨Z368,Z3427,Z368,Z368⟩,⟨(R u7 Z1124 7),Z4136,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1837,Z2473⟩,⟨⟨Z530,Z3817,Z530,Z530⟩,Z1336,Z2011,Z2664⟩,⟨⟨(R u7 Z706 7),Z3960,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1518 96),Z2203,(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z990 84),Z4070,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1736,Z2374⟩,⟨⟨Z425,Z3501,Z425,Z425⟩,⟨Z1163,Z4155,Z1163,Z1163⟩,Z1884,Z2542⟩,⟨⟨Z574,Z3902,Z574,Z574⟩,Z1385,Z2045,(R u84 Z2689 84)⟩,⟨⟨(R Z763 u32 32),Z3976,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u96 Z1563 96),Z2258,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3318,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1043,Z4088,Z1043,Z1043⟩,Z1772,(R u63 Z2394 63)⟩,⟨⟨Z460,Z3603,Z460,Z460⟩,(R u57 Z1229 57),(R u6 Z1924 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3922,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1414 96),(R u57 Z2080 57),Z2768⟩,⟨⟨(R u1 Z808 1),Z3998,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1626 96),Z2274,Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3098,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z886 84),Z4022,(R u84 Z886 84),(R u84 Z886 84)⟩,(R u1 Z1656 1),Z2335⟩,⟨⟨(R u71 Z312 71),Z3384,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1095 70),Z4123,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1823 u44 44) u164 164),Z2444⟩,⟨⟨Z506,Z3694,Z506,Z506⟩,Z1307,(R u7 Z1978 7),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3944,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1490,(R (R Z2168 u105 105) u122 122),Z2796⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z88,Z88⟩,⟨Z937,Z4056,Z937,Z937⟩,Z1715,Z2358⟩,⟨⟨(R u1 Z377 1),Z3446,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1130 7),Z4141,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1846,Z2482⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3824,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1346 u59 59) u155 155),Z2022,(R u84 Z2677 84)⟩,⟨⟨(R u71 Z721 71),Z3964,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1523 96),(R (R Z2219 u105 105) u123 123),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3301,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z996 84),Z4074,(R u84 Z996 84),(R u84 Z996 84)⟩,Z1744,Z2379⟩,⟨⟨Z437,Z3521,Z437,Z437⟩,⟨Z1193,(R Z4160 u53 53),Z1193,Z1193⟩,Z1895,Z2553⟩,⟨⟨Z579,Z3908,Z579,Z579⟩,(R u96 Z1402 96),Z2054,(R u84 Z2693 84)⟩,⟨⟨(R u96 Z777 96),Z3984,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1572,Z2262,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3322,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1053 u69 69),Z4105,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1777,(R u63 Z2399 63)⟩,⟨⟨Z469,Z3611,Z469,Z469⟩,(R u57 Z1235 57),(R u70 Z1940 70),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z638 6),Z3926,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 (R u84 Z1418 84) 96),Z2117,(R Z2777 u53 53)⟩,⟨⟨(R u65 Z824 65),Z4002,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1630 96),Z2283,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3102 u122 122) u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,Z4026,Z911,Z911⟩,(R u65 Z1679 65),Z2340⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3390,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1102 70),(R Z4127 u53 53),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1827,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z513,Z3743,Z513,Z513⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1994 71),Z2649⟩,⟨⟨(R u7 Z691 7),Z3950,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1502 u32 32),Z2183,Z2802⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z978 84),Z4060,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1721,Z2362⟩,⟨⟨(R u1 Z386 1),Z3472,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1146 71),Z4145,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1850,Z2486⟩,⟨⟨Z554,Z3868,Z554,Z554⟩,(R (R Z1370 u89 89) u123 123),Z2033,Z2681⟩,⟨⟨(R u71 Z729 71),Z3968,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u63 Z1547 63),Z2250,Z2838⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u96 Z3305 96),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u84 Z1001 84),Z4080,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1749,Z2383⟩,⟨⟨Z446,Z3550,Z446,Z446⟩,(R u96 (R u84 Z1200 84) 96),Z1905,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z599,Z3912,Z599,Z599⟩,(R u96 (R u84 Z1406 84) 96),Z2062,(R u125 Z2735 125)⟩,⟨⟨Z787,Z3988,Z787,Z787⟩,(R u96 Z1616 96),Z2266,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3328,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1057,Z4109,Z1057,Z1057⟩,Z1784,Z2410⟩,⟨⟨Z478,Z3637,Z478,Z478⟩,Z1274,(R u70 Z1947 70),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u6 Z647 6),(R Z3930 u53 53),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1428,Z2135,Z2782⟩,⟨⟨Z854,(R Z4006 u53 53),Z854,Z854⟩,(R u96 Z1635 96),(R (R Z2300 u61 61) u173 173),Z2907⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
