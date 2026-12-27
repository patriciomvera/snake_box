import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2476677 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17181909176) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 3473791) (lf 15235063971) (lf 15235063971)) (lf 139100905971885) (lf 1794139)) (node (node (lf 1302673) (lf 3227907) (lf 1302673) (lf 1302673)) (node (lf 828759099802173604) (lf 17046757502) (lf 828759099802173604) (lf 828759099802173604)) (lf 15369609413) (lf 14967038111)) (node (node (lf 84023517438318590189256710) (lf 3408169) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3288703017) (lf 126456320278586) (lf 3288703017) (lf 3288703017)) (lf 15906480325) (lf 1062975421309026468)) (node (node (lf 2214830107) (lf 3359067) (lf 2214830107) (lf 2214830107)) (lf 8120639541) (lf 51132995510293) (lf 1135039063399366860))) (node (node (node (lf 1089541) (lf 1711436585126035516) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 12080685108) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819325087) (lf 8191345281055680184474)) (node (node (lf 1319057) (lf 3178765) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 15302008932) (lf 1417261) (lf 1417261)) (lf 127008023044291) (lf 17248805081)) (node (node (lf 31338296188951) (lf 3375413) (lf 31338296188951) (lf 31338296188951)) (node (lf 3959840787) (lf 131955757547606) (lf 3959840787) (lf 3959840787)) (lf 14966989007) (lf 8121016421)) (node (node (lf 14832378013) (lf 3424613) (lf 14832378013) (lf 14832378013)) (lf 136901614280857) (lf 990909030104334484) (lf 8523735087))) (node (node (node (lf 1368199) (lf 210015244632158) (lf 1368199) (lf 1368199)) (node (lf 8412526040113757855876) (lf 16644087928) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1441184869865881632) (lf 14832853197)) (node (node (lf 10403111059) (lf 3277077) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 119856968712216) (lf 12685025453) (lf 12685025453)) (lf 118761216049288) (lf 1153042465383121056)) (node (node (lf 119309428007063) (lf 3522881) (lf 119309428007063) (lf 119309428007063)) (node (lf 33538661834773) (lf 136354877866086) (lf 33538661834773) (lf 33538661834773)) (lf 16174948559) (lf 7315480619)) (node (node (lf 86441664369572614550798358) (lf 3408241) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11584834533905444192282) (lf 118211661586583) (lf 1974385))) (node (node (node (lf 1286289) (lf 1148555359906676926) (lf 1286289) (lf 1286289)) (node (lf 8486285992611741450374) (lf 14228185172) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15235375299) (lf 1826911)) (node (node (lf 99516071190675) (lf 3522847) (lf 99516071190675) (lf 99516071190675)) (node (lf 91277957943850287122169894) (lf 138549740404776) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6241755211) (lf 1035953273856082082)) (node (node (lf 10404224882845128286226) (lf 3342673) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846776247694688404) (lf 14295916739) (lf 7315693613)) (node (node (lf 10805829789) (lf 3473785) (lf 10805829789) (lf 10805829789)) (lf 33539064504349) (lf 119311441764505) (lf 1153054011597390000)))) (node (node (node (node (lf 548883) (lf 17114833147) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 1105925) (lf 12013887651) (lf 12013887651)) (lf 1135011022429913244) (lf 52232909905995)) (node (node (lf 1433735) (lf 3293443) (lf 1433735) (lf 1433735)) (node (lf 828759099802157192) (lf 11275477032) (lf 828759099802157192) (lf 828759099802157192)) (lf 1630279) (lf 140202699612375)) (node (node (lf 118207768879251) (lf 3195179) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849709) (lf 139650460008506) (lf 132503030849709) (lf 132503030849709)) (lf 5436465223) (lf 61029808365639)) (node (node (lf 2214830101) (lf 3539291) (lf 2214830101) (lf 2214830101)) (lf 3825541145) (lf 12544200348022960848916) (lf 1135037413527748780))) (node (node (node (lf 565253) (lf 139105067180253) (lf 565253) (lf 565253)) (node (lf 99517145063587) (lf 14228168788) (lf 99517145063587) (lf 99517145063587)) (lf 17114325167) (lf 9224371956382669815962)) (node (node (lf 1543675923) (lf 3293453) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 16107315312) (lf 7315234859) (lf 7315234859)) (lf 14564253893) (lf 14832836817)) (node (node (lf 48930482233365) (lf 3506485) (lf 48930482233365) (lf 48930482233365)) (node (lf 12148170915) (lf 125358956118106) (lf 12148170915) (lf 12148170915)) (lf 16040714443) (lf 8121016361)) (node (node (lf 8117414157133615939732) (lf 3424615) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638710399019) (lf 52232775720983) (lf 132507192058063))) (node (node (node (lf 11342651529) (lf 1720444884026638398) (lf 11342651529) (lf 11342651529)) (node (lf 10846892702916925472774) (lf 17046741118) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 6644342851) (lf 139103053766869)) (node (node (lf 1220629) (lf 3277079) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 136349643374616) (lf 15906349229) (lf 15906349229)) (lf 5302214723) (lf 6778806339)) (node (node (lf 101715631349897) (lf 3539267) (lf 101715631349897) (lf 101715631349897)) (node (lf 11363464596172608782356) (lf 138554572243056) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1728595) (lf 1630363545496207402)) (node (node (lf 14966595743) (lf 3539313) (lf 14966595743) (lf 14966595743)) (lf 7010609527555859234970) (lf 972895731106496662) (lf 13577312605488510795824))) (node (node (node (lf 1417349) (lf 141304358969585) (lf 1417349) (lf 1417349)) (node (lf 3825541159) (lf 14630838362) (lf 3825541159) (lf 3825541159)) (lf 55531042021443) (lf 69825364451407)) (node (node (lf 117110136283283) (lf 3293473) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 117659824472116) (lf 16040468655) (lf 16040468655)) (lf 7315529805) (lf 59930162520101)) (node (node (lf 120407194837147) (lf 3473749) (lf 120407194837147) (lf 120407194837147)) (lf 12819308695) (lf 14430134419) (lf 68727060930637)) (node (node (lf 1335331) (lf 3219847) (lf 1335331) (lf 1335331)) (lf 4094074925) (lf 16711885015) (lf 203416228479026)))) (node (node (node (node (lf 1597573) (lf 17114816699) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 1187845) (lf 29139809902627) (lf 29139809902627)) (lf 4228341807) (lf 12765570287955625001034)) (node (node (lf 1695919) (lf 3449251) (lf 1695919) (lf 1695919)) (node (lf 3959775267) (lf 12483436602) (lf 3959775267) (lf 3959775267)) (lf 12027736546106338197510) (lf 140202699579599)) (node (node (lf 10671546515) (lf 3457325) (lf 10671546515) (lf 10671546515)) (node (lf 1080961229026328720) (lf 126458065109076) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 6375989323) (lf 127008828350631)) (node (node (lf 6241624093) (lf 3162463) (lf 6241624093) (lf 6241624093)) (lf 12416622761) (lf 121510330785989) (lf 7584210991))) (node (node (node (lf 1613957) (lf 139104127525053) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 14630821978) (lf 99517413531813) (lf 99517413531813)) (lf 4228358193) (lf 51133398294557)) (node (node (lf 1812127763) (lf 3244303) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 16912621692) (lf 7315234853) (lf 7315234853)) (lf 14564335813) (lf 14564335777)) (node (node (lf 84628054252200188107210760) (lf 3440955) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1466515) (lf 138553095848026) (lf 1466515) (lf 1466515)) (lf 8781650092566125297862) (lf 8121098281)) (node (node (lf 4228128799) (lf 3359083) (lf 4228128799) (lf 4228128799)) (lf 33539064422427) (lf 12617996333166656897046) (lf 140203773452495))) (node (node (node (lf 630801) (lf 141304358887647) (lf 630801) (lf 630801)) (node (lf 127004935774371) (lf 10201653272) (lf 127004935774371) (lf 127004935774371)) (lf 13356277955) (lf 14832804045)) (node (node (lf 46732801122323) (lf 3490073) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228259887) (lf 102265856147496) (lf 4228259887) (lf 4228259887)) (lf 120410416455883) (lf 6913024035)) (node (node (lf 7969822190145161576596) (lf 3293509) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103915996995733) (lf 139654889193596) (lf 103915996995733) (lf 103915996995733)) (lf 5704933395) (lf 1630363544824922154)) (node (node (lf 12819095703) (lf 3473779) (lf 12819095703) (lf 12819095703)) (lf 9224218816401005428890) (lf 66526426882133) (lf 132507191877809))) (node (node (node (lf 1679533) (lf 17249050873) (lf 1679533) (lf 1679533)) (node (lf 89462576903014139050622984) (lf 15436144742) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 11953940565911115702276) (lf 12913148743045081579550)) (node (node (lf 117110136348821) (lf 3227941) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226791) (lf 131953475846196) (lf 12819226791) (lf 12819226791)) (lf 14027432139) (lf 6778560549)) (node (node (lf 102815008776339) (lf 3408215) (lf 102815008776339) (lf 102815008776339)) (lf 104465954128038) (lf 1744981) (lf 110016824881924623227781164)) (node (node (lf 6644080675) (lf 3441021) (lf 6644080675) (lf 6644080675)) (lf 8389107741) (lf 16711885013) (lf 1859795)))) (node (node (node (node (lf 1335443) (lf 68726792364093) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 10201636888) (lf 55528357437477) (lf 55528357437477)) (lf 8523341855) (lf 12765570287405265141786)) (node (node (lf 270353) (lf 3383707) (lf 270353) (lf 270353)) (node (lf 102816082649251) (lf 14362484822) (lf 102816082649251) (lf 102816082649251)) (lf 14430101703) (lf 14967087313)) (node (node (lf 7895918115861830975622) (lf 3244337) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959857203) (lf 139652204838996) (lf 3959857203) (lf 3959857203)) (lf 7449862223) (lf 127008761233574)) (node (node (lf 12684861595) (lf 3342687) (lf 12684861595) (lf 12684861595)) (lf 16711622825) (lf 990910679573217476) (lf 8523735143))) (node (node (node (lf 319495) (lf 1139548160517701820) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 15436128358) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441185969646010416) (lf 68725718556701)) (node (node (lf 10134659219) (lf 3490067) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 98966247473176) (lf 11611234469) (lf 11611234469)) (lf 972891882010476680) (lf 999920078052524192)) (node (node (lf 88520954929289) (lf 3375425) (lf 88520954929289) (lf 88520954929289)) (node (lf 33538930286643) (lf 136354743648356) (lf 33538930286643) (lf 33538930286643)) (lf 14027448525) (lf 7449976907)) (node (node (lf 6375596059) (lf 3506539) (lf 6375596059) (lf 6375596059)) (lf 11584834534455804051498) (lf 119311441748119) (lf 1080995317645164718))) (node (node (node (lf 368669) (lf 1153061709118554334) (lf 368669) (lf 368669)) (node (lf 11745419427) (lf 12080701492) (lf 11745419427) (lf 11745419427)) (lf 13624729795) (lf 16980353181)) (node (node (lf 46732801187861) (lf 3244315) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 125355600674856) (lf 7449468971) (lf 7449468971)) (lf 119860459299010) (lf 15369789635)) (node (node (lf 1269787) (lf 3162443) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 6107586627) (lf 7584194637)) (node (node (lf 1318945) (lf 3375481) (lf 1318945) (lf 1318945)) (lf 4094124077) (lf 1549287205854937112) (lf 1153054011731837104))) (node (node (node (lf 647185) (lf 3162371) (lf 647185) (lf 647185)) (node (lf 97318121824393) (lf 16644104312) (lf 97318121824393) (lf 97318121824393)) (lf 117111747289283) (lf 17114587355)) (node (node (lf 1237015) (lf 3227943) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 116560715481146) (lf 1450033) (lf 1450033)) (lf 14027432133) (lf 130307497435301)) (node (node (lf 837756402579759250) (lf 3539287) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465551376534) (lf 51132995624981) (lf 139104396091597)) (node (node (lf 87650737709102135901454371) (lf 3359103) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665309) (lf 2040025) (lf 2039929))))) (node (node (node (node (node (lf 286725) (lf 140754200232120) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 3506559) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 52233044189259)) (node (node (lf 1433745) (lf 3252619) (lf 1433745) (lf 1433745)) (node (lf 792726454291169416) (lf 10200743953) (lf 792726454291169416) (lf 792726454291169416)) (lf 15369674949) (lf 17114587343)) (node (node (lf 10256777031044682629126) (lf 3424553) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7583703085) (lf 131953878499386) (lf 7583703085) (lf 7583703085)) (lf 15906611405) (lf 129757741613220)) (node (node (lf 1946378261) (lf 3391835) (lf 1946378261) (lf 1946378261)) (lf 31339638497305) (lf 12544200349672429731908) (lf 1135039063399366828))) (node (node (node (lf 73733) (lf 1711436585126035516) (lf 73733) (lf 73733)) (node (lf 88255274414894044026257412) (lf 12482723845) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 17114325179) (lf 9224371956933029675162)) (node (node (lf 1450129) (lf 3195149) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 15435874321) (lf 3288703019) (lf 3288703019)) (lf 127008023109831) (lf 14967054497)) (node (node (lf 48930482233367) (lf 3391797) (lf 48930482233367) (lf 48930482233367)) (node (lf 11289668610479358230546) (lf 136353804124246) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 16040730831) (lf 6913040425)) (node (node (lf 12684861589) (lf 3457381) (lf 12684861589) (lf 12684861589)) (lf 136901614182553) (lf 990910679573102740) (lf 69826438291535))) (node (node (node (lf 1630343) (lf 210015244632126) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 16912449541) (lf 1368103) (lf 1368103)) (lf 4765294659) (lf 16980353243)) (node (node (lf 14161207443) (lf 3162391) (lf 14161207443) (lf 14161207443)) (node (lf 15906250925) (lf 125354526933016) (lf 15906250925) (lf 15906250925)) (lf 1663051) (lf 1859683)) (node (node (lf 88520954912905) (lf 3547567) (lf 88520954912905) (lf 88520954912905)) (node (lf 29140480991253) (lf 138553901154406) (lf 29140480991253) (lf 29140480991253)) (lf 1712333) (lf 7449894987)) (node (node (lf 10805829787) (lf 3441009) (lf 10805829787) (lf 10805829787)) (lf 105016045559963) (lf 122609976533143) (lf 62129856946225))) (node (node (node (lf 1417361) (lf 141304359002361) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 14362001415) (lf 1384489) (lf 1384489)) (lf 8338874188302428700867) (lf 52232909938767)) (node (node (lf 117108257235091) (lf 3178785) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 139649252048936) (lf 11879702699) (lf 11879702699)) (lf 7315497035) (lf 1876069)) (node (node (lf 10404368998033204142098) (lf 3375445) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 14295916691) (lf 8389501005)) (node (node (lf 10805829785) (lf 3506553) (lf 10805829785) (lf 10805829785)) (lf 68723570860085) (lf 1777879) (lf 811091)))) (node (node (node (node (lf 9518817198302440767492) (lf 16980599003) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235113123) (lf 1089543) (lf 15235113123) (lf 15235113123)) (lf 1135011022429847708) (lf 52232909905947)) (node (node (lf 1695879) (lf 3326211) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 12080021521) (lf 1400875) (lf 1400875)) (lf 56630151012419) (lf 122610245099679)) (node (node (lf 10671562903) (lf 3244331) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849705) (lf 117661971955796) (lf 132503030849705) (lf 132503030849705)) (lf 6376005711) (lf 13208364209366475784230)) (node (node (lf 6241394717) (lf 3178845) (lf 6241394717) (lf 6241394717)) (lf 8120639529) (lf 12544200349672429617172) (lf 1957999))) (node (node (node (lf 1122437) (lf 141304224653533) (lf 1122437) (lf 1122437)) (node (lf 125905424130211) (lf 14362001413) (lf 125905424130211) (lf 125905424130211)) (lf 17114325151) (lf 1810525)) (node (node (lf 1812111379) (lf 3326221) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 16643981329) (lf 3288703013) (lf 3288703013)) (lf 13356277897) (lf 17248788697)) (node (node (lf 84626873552489231146975240) (lf 3522869) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12148170899) (lf 126458467762266) (lf 12148170899) (lf 12148170899)) (lf 14966972615) (lf 8121098341)) (node (node (lf 1302559) (lf 3457383) (lf 1302559) (lf 1302559)) (lf 34638710399003) (lf 52232641470487) (lf 132507192058031))) (node (node (node (lf 6198790635083801870468) (lf 1720444884026638398) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10847144907794593103878) (lf 1187847) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 5033746499) (lf 121510733455517)) (node (node (lf 29138736029715) (lf 3375385) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 138548666662936) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6107553867) (lf 6778806307)) (node (node (lf 119309428072601) (lf 3178821) (lf 119309428072601) (lf 119309428072601)) (node (lf 11363446580124630417428) (lf 139654083887216) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5839167571) (lf 13355938164704931299370)) (node (node (lf 10671579287) (lf 3359091) (lf 10671579287) (lf 10671579287)) (lf 9224227824150620029098) (lf 999917878962077846) (lf 141303419363565))) (node (node (node (lf 1679493) (lf 17249067257) (lf 1679493) (lf 1679493)) (node (lf 26940786647049) (lf 15301640199) (lf 26940786647049) (lf 26940786647049)) (lf 55531042086981) (lf 69825364451359)) (node (node (lf 99516339658901) (lf 3457315) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745452199) (lf 119858847760436) (lf 11745452199) (lf 11745452199)) (lf 6241755205) (lf 55531981545509)) (node (node (lf 102814874558611) (lf 3490133) (lf 102814874558611) (lf 102814874558611)) (lf 12416508055) (lf 14698569923) (lf 68727060930605)) (node (node (lf 2617548835) (lf 3375485) (lf 2617548835) (lf 2617548835)) (lf 4094074909) (lf 14564384921) (lf 2056419)))) (node (node (node (node (lf 1204359) (lf 16846119099) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 1089553) (lf 55528088969251) (lf 55528088969251)) (lf 4228341791) (lf 12765570287955625000986)) (node (node (lf 927837191354318982) (lf 3482023) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994520702001000833058) (lf 14227767313) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13893165251) (lf 140202699579551)) (node (node (lf 118208171532435) (lf 3457327) (lf 118208171532435) (lf 118208171532435)) (node (lf 1080961229026295952) (lf 131955623329876) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 7449731147) (lf 131407143297191)) (node (node (lf 85837127663781805736280084) (lf 3211615) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12416622745) (lf 121510330785941) (lf 69826572574823))) (node (node (node (lf 1105927) (lf 1153060609606910172) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 15301640197) (lf 125905692598437) (lf 125905692598437)) (lf 4228358177) (lf 68725718605901)) (node (node (lf 3422740499) (lf 3260687) (lf 3422740499) (lf 3422740499)) (node (lf 7315365933) (lf 17046683665) (lf 7315365933) (lf 7315365933)) (lf 14027366537) (lf 17248755873)) (node (node (lf 84628054252200188107194376) (lf 3506491) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12550824099) (lf 139652607492186) (lf 12550824099) (lf 12550824099)) (lf 1712209) (lf 1621361844068073512)) (node (node (lf 6375612447) (lf 3391851) (lf 6375612447) (lf 6375612447)) (lf 34638576115739) (lf 12617969311018801217558) (lf 140203773452463))) (node (node (node (lf 237573) (lf 141304358887615) (lf 237573) (lf 237573)) (node (lf 11745435815) (lf 11274616839) (lf 11745435815) (lf 11745435815)) (lf 13624713411) (lf 16980353237)) (node (node (lf 29139004497941) (lf 3522841) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 116559507521576) (lf 7449485359) (lf 7449485359)) (lf 120410282221763) (lf 811075)) (node (node (lf 7969822186296669536392) (lf 3342661) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447589) (lf 6107619411) (lf 1941613)) (node (node (lf 14966579351) (lf 3506547) (lf 14966579351) (lf 14966579351)) (lf 9224227823600260169882) (lf 48934106603545) (lf 141303419347153))) (node (node (node (lf 918828892453732484) (lf 17249050865) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335525) (lf 16107044871) (lf 101716168335525) (lf 101716168335525)) (lf 13758931139) (lf 12913288357382577569822)) (node (node (lf 6641530511650192507012) (lf 3309861) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452263) (lf 136351522422836) (lf 16040452263) (lf 16040452263)) (lf 13758980293) (lf 59930162274341)) (node (node (lf 120407194820755) (lf 3424599) (lf 120407194820755) (lf 120407194820755)) (lf 104465954128022) (lf 51133264076883) (lf 139104396091621)) (node (node (lf 2886000675) (lf 3473789) (lf 2886000675) (lf 2886000675)) (lf 68723570810925) (lf 14564368537) (lf 1859763)))) (node (node (node (node (lf 1597587) (lf 208915598770268) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 11274616837) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705583) (lf 121510733439131)) (node (node (lf 401425) (lf 3178761) (lf 401425) (lf 401425)) (node (lf 95669055742114) (lf 14630469649) (lf 95669055742114) (lf 95669055742114)) (lf 15503843527) (lf 17248805085)) (node (node (lf 1253401) (lf 3309873) (lf 1253401) (lf 1253401)) (node (lf 3557187619) (lf 119861129461846) (lf 3557187619) (lf 3557187619)) (lf 100949364644900102929465414) (lf 130857387475110)) (node (node (lf 14832345243) (lf 3514795) (lf 14832345243) (lf 14832345243)) (lf 16711622809) (lf 8117540287063797563540) (lf 7449927759))) (node (node (node (lf 581639) (lf 1153060608667254972) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 16107044869) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441185969646010400) (lf 12839352759550854397980)) (node (node (lf 10403094675) (lf 3522835) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 102264782405656) (lf 12684992683) (lf 12684992683)) (lf 114362498449544) (lf 1153043565163249824)) (node (node (lf 101715631349911) (lf 3408193) (lf 101715631349911) (lf 101715631349911)) (node (lf 31339638579237) (lf 138553766936676) (lf 31339638579237) (lf 31339638579237)) (lf 14027448525) (lf 7449976875)) (node (node (lf 4228112407) (lf 3342701) (lf 4228112407) (lf 4228112407)) (lf 11584834534455804051482) (lf 122610110881991) (lf 1144046262788145326))) (node (node (node (lf 630813) (lf 1153061709118554302) (lf 630813) (lf 630813)) (node (lf 127005338427555) (lf 12482723847) (lf 127005338427555) (lf 127005338427555)) (lf 14161600707) (lf 139103053717709)) (node (node (lf 83417800140907063963435012) (lf 3277083) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243495) (lf 126455112319016) (lf 4228243495) (lf 4228243495)) (lf 119860593516738) (lf 15369789603)) (node (node (lf 50031738724379) (lf 3195211) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571364) (lf 6107586579) (lf 7584194605)) (node (node (lf 2214846489) (lf 3408249) (lf 2214846489) (lf 2214846489)) (lf 4094124061) (lf 14564384981) (lf 1085498367919390896))) (node (node (node (lf 385055) (lf 3187075) (lf 385055) (lf 385055)) (node (lf 101716168319113) (lf 16912449543) (lf 101716168319113) (lf 101716168319113)) (lf 125907840311491) (lf 14967070879)) (node (node (lf 47830433718291) (lf 3260711) (lf 47830433718291) (lf 47830433718291)) (node (lf 62125695688749) (lf 117660227125306) (lf 62125695688749) (lf 62125695688749)) (lf 14832771277) (lf 129757741859012)) (node (node (lf 981871590655615122) (lf 3178841) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 51133264076869) (lf 139104396091565)) (node (node (lf 11208532131) (lf 3383707) (lf 11208532131) (lf 11208532131)) (lf 139100906021045) (lf 1777817) (lf 8120901689))))) (node (node (node (node (node (lf 286727) (lf 16711876792) (lf 286727) (lf 286727)) (node (lf 12013854883) (lf 3539327) (lf 12013854883) (lf 12013854883)) (lf 851282596235411612) (lf 52233044189211)) (node (node (lf 1695889) (lf 3260675) (lf 1695889) (lf 1695889)) (node (lf 828755251310133384) (lf 10201735192) (lf 828755251310133384) (lf 828755251310133384)) (lf 125908377247941) (lf 17114587295)) (node (node (lf 87421443301523) (lf 3457321) (lf 87421443301523) (lf 87421443301523)) (node (lf 7583703081) (lf 136351925076026) (lf 7583703081) (lf 7583703081)) (lf 8707854109071898132676) (lf 1892455)) (node (node (lf 4093878299) (lf 3440987) (lf 4093878299) (lf 4093878299)) (lf 66524279119913) (lf 12544200349672429731860) (lf 1080994217999302828))) (node (node (node (lf 172037) (lf 1711436585126035516) (lf 172037) (lf 172037)) (node (lf 88255274414894044227608580) (lf 12483338298) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 140200551866543) (lf 9224371956933029609626)) (node (node (lf 1712273) (lf 3244301) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 15436226662) (lf 3020251173) (lf 3020251173)) (lf 8486466157489704943750) (lf 17248805073)) (node (node (lf 48932092846103) (lf 3424565) (lf 48932092846103) (lf 48932092846103)) (node (lf 1482931) (lf 138552827412566) (lf 1482931) (lf 1482931)) (lf 13893198023) (lf 8121098343)) (node (node (lf 14832345237) (lf 3359079) (lf 14832345237) (lf 14832345237)) (lf 1116994424494424216) (lf 1761367) (lf 69826438291503))) (node (node (node (lf 1122313) (lf 210015244501054) (lf 1122313) (lf 1122313)) (node (lf 56627600613411) (lf 16912523388) (lf 56627600613411) (lf 56627600613411)) (lf 5033730115) (lf 14832853149)) (node (node (lf 14161240211) (lf 3211543) (lf 14161240211) (lf 14161240211)) (node (lf 12684992677) (lf 126454038577176) (lf 12684992677) (lf 12684992677)) (lf 6107537483) (lf 6913040483)) (node (node (lf 101715094446217) (lf 3391811) (lf 101715094446217) (lf 101715094446217)) (node (lf 93089501971846011145191444) (lf 139653412798566) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 16174948557) (lf 7449894955)) (node (node (lf 10805829783) (lf 3457393) (lf 10805829783) (lf 10805829783)) (lf 138001528627387) (lf 999917878962176198) (lf 7584210993))) (node (node (node (lf 1679505) (lf 141304359002353) (lf 1679505) (lf 1679505)) (node (lf 26940786663433) (lf 14362402902) (lf 26940786663433) (lf 26940786663433)) (lf 1613893) (lf 69825364451415)) (node (node (lf 99516339626131) (lf 3211553) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 102266661453876) (lf 11879702695) (lf 11879702695)) (lf 5436448837) (lf 6778806309)) (node (node (lf 87421711769747) (lf 3391829) (lf 87421711769747) (lf 87421711769747)) (lf 12819308723) (lf 14698602707) (lf 8389500973)) (node (node (lf 10805813401) (lf 3539321) (lf 10805813401) (lf 10805813401)) (lf 68723570860077) (lf 16711885015) (lf 811059)))) (node (node (node (node (lf 1204357) (lf 16980598971) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 1106053) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1135011022027194524) (lf 52232909840411)) (node (node (lf 1433759) (lf 3350935) (lf 1433759) (lf 1433759)) (node (lf 3959791659) (lf 12080783412) (lf 3959791659) (lf 3959791659)) (lf 56630687883331) (lf 140202699612367)) (node (node (lf 118208171548823) (lf 3260715) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030833321) (lf 119860995244116) (lf 132503030833321) (lf 132503030833321)) (lf 7449747535) (lf 131407143526599)) (node (node (lf 4093878293) (lf 3277149) (lf 4093878293) (lf 4093878293)) (lf 8120639513) (lf 119311307530437) (lf 7584211047))) (node (node (node (lf 1220741) (lf 141304224653501) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 14362386518) (lf 125905692565667) (lf 125905692565667)) (lf 1144019321196232862) (lf 51133398294605)) (node (node (lf 3422724115) (lf 3162383) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 16644186232) (lf 7315267629) (lf 7315267629)) (lf 14027382921) (lf 17248788689)) (node (node (lf 84628054252200188107210772) (lf 3359035) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1532083) (lf 131956025983066) (lf 1532083) (lf 1532083)) (lf 16040714439) (lf 7584129065)) (node (node (lf 2214846491) (lf 3178857) (lf 2214846491) (lf 2214846491)) (lf 33539064487979) (lf 12617996333166656897094) (lf 140203907735759))) (node (node (node (lf 237585) (lf 141304358985967) (lf 237585) (lf 237585)) (node (lf 96218610196643) (lf 1187975) (lf 96218610196643) (lf 96218610196643)) (lf 6644392003) (lf 139103053766861)) (node (node (lf 46730922074131) (lf 3408153) (lf 46730922074131) (lf 46730922074131)) (node (lf 1433647) (lf 139648178307096) (lf 1433647) (lf 1433647)) (lf 6107521091) (lf 843875)) (node (node (lf 6789122479188201341064) (lf 3195205) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464594523139899412) (lf 138555109113976) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6107603027) (lf 1630363545496010794)) (node (node (lf 12819095707) (lf 3391859) (lf 12819095707) (lf 12819095707)) (lf 9224227824150620029082) (lf 999917328870719638) (lf 132507192107217))) (node (node (node (lf 1417373) (lf 17249067249) (lf 1417373) (lf 1417373)) (node (lf 3288670245) (lf 15301927012) (lf 3288670245) (lf 3288670245)) (lf 11953868503918561476612) (lf 69825364418639)) (node (node (lf 117108525703317) (lf 3178789) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226795) (lf 125356405981236) (lf 12819226795) (lf 12819226795)) (lf 7315497029) (lf 7315693637)) (node (node (lf 120407060603027) (lf 3539285) (lf 120407060603027) (lf 120407060603027)) (lf 12819259543) (lf 14698569875) (lf 68726792429645)) (node (node (lf 2885984291) (lf 3391869) (lf 2885984291) (lf 2885984291)) (lf 8389107765) (lf 136903762043033) (lf 2056403)))) (node (node (node (node (lf 1335431) (lf 1144052860663316666) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 1187973) (lf 55528894275619) (lf 55528894275619)) (lf 8523341883) (lf 12765570287955624935450)) (node (node (lf 1187857) (lf 3514795) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 14228267092) (lf 102816082665643) (lf 102816082665643)) (lf 14430036163) (lf 9371950412022486253726)) (node (node (lf 14429642899) (lf 3178801) (lf 14429642899) (lf 14429642899)) (node (lf 1080961228892078224) (lf 136353669906516) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 6375989319) (lf 130857387704518)) (node (node (lf 10805813403) (lf 3277151) (lf 10805813403) (lf 10805813403)) (lf 16711622837) (lf 117112149942421) (lf 69826572574799))) (node (node (node (lf 73735) (lf 1153060609606910140) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 15301910628) (lf 125906229469349) (lf 125906229469349)) (lf 4228259873) (lf 68725718605853)) (node (node (lf 3422773267) (lf 3293455) (lf 3422773267) (lf 3422773267)) (node (lf 90673421238059478307651620) (lf 17046839422) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14564237449) (lf 17248690337)) (node (node (lf 88520954929301) (lf 3522875) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824083) (lf 126459138850916) (lf 12550824083) (lf 12550824083)) (lf 62127843434573) (lf 1621361844068057128)) (node (node (lf 2080595991) (lf 3441003) (lf 2080595991) (lf 2080595991)) (lf 34638576050203) (lf 12617996333166656798742) (lf 1144046262788341966))) (node (node (node (lf 368645) (lf 140204578824383) (lf 368645) (lf 368645)) (node (lf 127005338443943) (lf 11275395112) (lf 127005338443943) (lf 127005338443943)) (lf 14161584323) (lf 14832803997)) (node (node (lf 46731190542357) (lf 3162395) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 117659019165736) (lf 3154468903) (lf 3154468903)) (lf 120410416439491) (lf 811043)) (node (node (lf 7969822190145161576584) (lf 3227975) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447573) (lf 5839151171) (lf 7584194661)) (node (node (lf 14966841503) (lf 3539315) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 66526426882073) (lf 132507057660081))) (node (node (node (lf 253969) (lf 17249018097) (lf 253969) (lf 253969)) (node (lf 92919941079177) (lf 16107233392) (lf 92919941079177) (lf 92919941079177)) (lf 14295802051) (lf 14967070935)) (node (node (lf 7822122132367603810436) (lf 3162407) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040583343) (lf 138550545711156) (lf 16040583343) (lf 16040583343)) (lf 14832738507) (lf 13134568224772871192612)) (node (node (lf 120409073901723) (lf 3473751) (lf 120409073901723) (lf 120409073901723)) (lf 101167016493206) (lf 48933972369429) (lf 132507057823949)) (node (node (lf 3422871587) (lf 3506557) (lf 3422871587) (lf 3422871587)) (lf 68723570810909) (lf 16711885013) (lf 1728691)))) (node (node (node (node (lf 1597603) (lf 208915598770236) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 11275378728) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705567) (lf 122610245066907)) (node (node (lf 663569) (lf 3211529) (lf 663569) (lf 663569)) (node (lf 102266259734699) (lf 14630920282) (lf 102266259734699) (lf 102266259734699)) (lf 15503909063) (lf 14967087265)) (node (node (lf 18143619768341) (lf 3162419) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187603) (lf 125358687682646) (lf 3557187603) (lf 3557187603)) (lf 14027448523) (lf 1071983720075411622)) (node (node (lf 10805813397) (lf 3375461) (lf 10805813397) (lf 10805813397)) (lf 101716973658265) (lf 990910679573217428) (lf 7449927727))) (node (node (node (lf 1122439) (lf 2089087) (lf 1122439) (lf 1122439)) (node (lf 8412526037914533249156) (lf 16107217008) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1441185969645944864) (lf 12839492372788972978204)) (node (node (lf 12013707411) (lf 3195157) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 116558433779736) (lf 15906218155) (lf 15906218155)) (lf 118760544960648) (lf 1153043565163184288)) (node (node (lf 119307817394327) (lf 3440961) (lf 119307817394327) (lf 119307817394327)) (node (lf 31339638579221) (lf 139653278580836) (lf 31339638579221) (lf 31339638579221)) (lf 1712335) (lf 7315677259)) (node (node (lf 6375596055) (lf 3285391) (lf 6375596055) (lf 6375596055)) (lf 11584834534455803985946) (lf 122610110881943) (lf 9372026984762097385646))) (node (node (node (lf 630829) (lf 1153061709118423230) (lf 630829) (lf 630829)) (node (lf 15503515811) (lf 12483354682) (lf 15503515811) (lf 15503515811)) (lf 15235342531) (lf 139103053717661)) (node (node (lf 83418980732527781374738436) (lf 3490077) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468967) (lf 131952670539816) (lf 7449468967) (lf 7449468967)) (lf 1679437) (lf 15504007363)) (node (node (lf 50031738740763) (lf 3408207) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571348) (lf 14430150867) (lf 8389501029)) (node (node (lf 2214830105) (lf 3424633) (lf 2214830105) (lf 2214830105)) (lf 8389107771) (lf 14564384981) (lf 9445818464107209818288))) (node (node (node (lf 647215) (lf 3195139) (lf 647215) (lf 647215)) (node (lf 101716705222793) (lf 16912539772) (lf 101716705222793) (lf 101716705222793)) (lf 125908377182403) (lf 14967038159)) (node (node (lf 47830836387863) (lf 3309863) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719401) (lf 119859250413626) (lf 3288719401) (lf 3288719401)) (lf 15906513101) (lf 129757741858980)) (node (node (lf 981886983952621714) (lf 3227993) (lf 981886983952621714) (lf 981886983952621714)) (lf 3825639465) (lf 51133264076821) (lf 139104127590605)) (node (node (lf 11476967587) (lf 3408255) (lf 11476967587) (lf 11476967587)) (lf 139100906021037) (lf 16711884953) (lf 206716306915384))))) (node (node (node (node (node (lf 286739) (lf 140754200232120) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 57349) (lf 15235080355) (lf 15235080355)) (lf 1135011022429913260) (lf 51133398278171)) (node (node (lf 1302663) (lf 3285391) (lf 1302663) (lf 1302663)) (node (lf 828759099802173576) (lf 11274616849) (lf 828759099802173576) (lf 828759099802173576)) (lf 8412670172895966150788) (lf 122610245099727)) (node (node (lf 10268893331) (lf 3162411) (lf 10268893331) (lf 10268893331)) (node (lf 91882494582086001678942224) (lf 138550948364346) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1695823) (lf 7449927779)) (node (node (lf 6241361947) (lf 3490139) (lf 6241361947) (lf 6241361947)) (lf 66524279119897) (lf 12544182333624451366932) (lf 1135039063399170220))) (node (node (node (lf 303109) (lf 141304224768221) (lf 303109) (lf 303109)) (node (lf 95119098552483) (lf 14227767301) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866527) (lf 9224362949183415074970)) (node (node (lf 1204243) (lf 3260685) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 16107044881) (lf 4094009387) (lf 4094009387)) (lf 14027382981) (lf 17248805025)) (node (node (lf 18143619751945) (lf 3473717) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550840499) (lf 139652339056726) (lf 12550840499) (lf 12550840499)) (lf 14966972619) (lf 7584145449)) (node (node (lf 14832607389) (lf 3408231) (lf 14832607389) (lf 14832607389)) (lf 1531963) (lf 52232775721043) (lf 140203907735783))) (node (node (node (lf 9740061023700435124228) (lf 1720444884026638398) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56628003282983) (lf 17046683653) (lf 56628003282983) (lf 56628003282983)) (lf 5570601027) (lf 121510733455565)) (node (node (lf 7748434236364146507923) (lf 3227927) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906218149) (lf 131951596797976) (lf 15906218149) (lf 15906218149)) (lf 50033081278531) (lf 827491)) (node (node (lf 119309428007061) (lf 3490115) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464596172608782372) (lf 136355548954736) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1974481) (lf 1630363545496207434)) (node (node (lf 12819112095) (lf 3482023) (lf 12819112095) (lf 12819112095)) (lf 103916399583387) (lf 999917878962176150) (lf 7584194609))) (node (node (node (lf 1286277) (lf 17249067261) (lf 1286277) (lf 1286277)) (node (lf 3288670247) (lf 14630469639) (lf 3288670247) (lf 3288670247)) (lf 46734412128323) (lf 52232909938719)) (node (node (lf 117108525670547) (lf 3277089) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 116560312827956) (lf 12819243183) (lf 12819243183)) (lf 6241787981) (lf 59930162520133)) (node (node (lf 102815008792731) (lf 3424597) (lf 102815008792731) (lf 102815008792731)) (lf 12819308711) (lf 14430134467) (lf 68727060930661)) (node (node (lf 725166411895472272) (lf 3187075) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723570860061) (lf 14564384921) (lf 679987)))) (node (node (node (node (lf 1335429) (lf 17114816731) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 139269) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 50033349713947)) (node (node (lf 1695903) (lf 3416479) (lf 1695903) (lf 1695903)) (node (lf 3959808043) (lf 12482723857) (lf 3959808043) (lf 3959808043)) (lf 56630687948871) (lf 140202699612319)) (node (node (lf 14429659287) (lf 3309867) (lf 14429659287) (lf 14429659287)) (node (lf 797232803100295312) (lf 125358553464916) (lf 797232803100295312) (lf 797232803100295312)) (lf 5302214727) (lf 131407143526567)) (node (node (lf 6241361941) (lf 3342685) (lf 6241361941) (lf 6241361941)) (lf 66524279021593) (lf 119311307530389) (lf 8523751535))) (node (node (node (lf 1351813) (lf 141304224522429) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 14630469637) (lf 125906229436579) (lf 125906229436579)) (lf 4228358201) (lf 68725718605909)) (node (node (lf 5570207763) (lf 3211535) (lf 5570207763) (lf 5570207763)) (node (lf 4094009381) (lf 16912449553) (lf 4094009381) (lf 4094009381)) (lf 14564253833) (lf 17248788641)) (node (node (lf 84628054252196339615170568) (lf 3391803) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1466531) (lf 136354072559706) (lf 1466531) (lf 1466531)) (lf 16040845519) (lf 8120999977)) (node (node (lf 2214846487) (lf 3228009) (lf 2214846487) (lf 2214846487)) (lf 33539064487963) (lf 103366625961301253300994070) (lf 140203907735727))) (node (node (node (lf 368657) (lf 141304358985919) (lf 368657) (lf 368657)) (node (lf 11342766243) (lf 10200743943) (lf 11342766243) (lf 11342766243)) (lf 97322144410151951708749891) (lf 139103053766813)) (node (node (lf 46731190509587) (lf 3424537) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719403) (lf 98967321215016) (lf 3288719403) (lf 3288719403)) (lf 12175256455500821782594) (lf 6913024067)) (node (node (lf 7969714099905612644488) (lf 3227973) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608667668) (lf 139654620758136) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5704933443) (lf 1630362445313294378)) (node (node (lf 14966579355) (lf 3424627) (lf 14966579355) (lf 14966579355)) (lf 9224227824150619963546) (lf 1777753) (lf 141303419363537))) (node (node (node (lf 1679517) (lf 141304224751857) (lf 1679517) (lf 1679517)) (node (lf 3288670217) (lf 15435874311) (lf 3288670217) (lf 3288670217)) (lf 11953940561512599404548) (lf 69825364418591)) (node (node (lf 117110136316053) (lf 3195173) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452267) (lf 126455917625396) (lf 16040452267) (lf 16040452267)) (lf 7315628109) (lf 7315693605)) (node (node (lf 120409073885339) (lf 3359063) (lf 120409073885339) (lf 120409073885339)) (lf 12819161239) (lf 8043744303020015894674) (lf 68726792429613)) (node (node (lf 3422855203) (lf 3416479) (lf 3422855203) (lf 3422855203)) (lf 8389107757) (lf 1777877) (lf 2056371)))) (node (node (node (node (lf 1597575) (lf 2072701) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 10200743941) (lf 29140078370853) (lf 29140078370853)) (lf 8523341871) (lf 12765561280206010400794)) (node (node (lf 139273) (lf 3547567) (lf 139273) (lf 139273)) (node (lf 102815948431523) (lf 14362001425) (lf 102815948431523) (lf 102815948431523)) (lf 15503777987) (lf 14967087321)) (node (node (lf 14429708439) (lf 3211569) (lf 14429708439) (lf 14429708439)) (node (lf 1466419) (lf 138552693194836) (lf 1466419) (lf 1466419)) (lf 7449731143) (lf 130857387704486)) (node (node (lf 10537361557) (lf 3318163) (lf 10537361557) (lf 10537361557)) (lf 12416524441) (lf 121510330671253) (lf 69826572574767))) (node (node (node (lf 188423) (lf 1153060609606779068) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 15435874309) (lf 125906229502117) (lf 125906229502117)) (lf 4094042145) (lf 68725718556749)) (node (node (lf 82814444134824463330082835) (lf 3326223) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 92369177608216) (lf 11879686315) (lf 11879686315)) (lf 118761216065732) (lf 1153043565163249872)) (node (node (lf 101715094462613) (lf 3350935) (lf 101715094462613) (lf 101715094462613)) (node (lf 1482805) (lf 131956697071716) (lf 1482805) (lf 1482805)) (lf 1513254010252525584) (lf 7449976931)) (node (node (lf 4228112411) (lf 3457387) (lf 4228112411) (lf 4228112411)) (lf 32439015923739) (lf 12617996332616565440534) (lf 1144046262788341934))) (node (node (node (lf 630789) (lf 140203773386943) (lf 630789) (lf 630789)) (node (lf 15503532199) (lf 12080021511) (lf 15503532199) (lf 15503532199)) (lf 15235326147) (lf 16980353229)) (node (node (lf 46732801155093) (lf 3195163) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 119858042454056) (lf 4228243499) (lf 4228243499)) (lf 113263389532354) (lf 15504023779)) (node (node (lf 7969822190145161560200) (lf 3342663) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973625493) (lf 5839151123) (lf 8389533805)) (node (node (lf 8191210140627843104918) (lf 3252619) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124085) (lf 66526426865689) (lf 1153054011731837136))) (node (node (node (lf 385041) (lf 1157564759124410608) (lf 385041) (lf 385041)) (node (lf 101716705222823) (lf 16643981319) (lf 101716705222823) (lf 101716705222823)) (lf 15369543875) (lf 14967070927)) (node (node (lf 7822230220957683957892) (lf 3211559) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8781505959783715651750) (lf 139650057355316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906480331) (lf 130307497681093)) (node (node (lf 120409073868947) (lf 3490135) (lf 120409073868947) (lf 120409073868947)) (lf 104465954029718) (lf 51132995625029) (lf 132507057823917)) (node (node (lf 3422904355) (lf 3539325) (lf 3422904355) (lf 3422904355)) (lf 103916399665325) (lf 14564368537) (lf 137454121795762)))) (node (node (node (node (lf 873787397950718084) (lf 208915598639164) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 12080021509) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12819325103) (lf 9224371956933029675210)) (node (node (lf 1187977) (lf 3227913) (lf 1187977) (lf 1187977)) (node (lf 102266259726498) (lf 15301640209) (lf 102266259726498) (lf 102266259726498)) (lf 118211393151171) (lf 14967054545)) (node (node (lf 31337759301653) (lf 3277107) (lf 31337759301653) (lf 31337759301653)) (node (lf 3959840803) (lf 126458199326806) (lf 3959840803) (lf 3959840803)) (lf 14027448519) (lf 7584145509)) (node (node (lf 12684894365) (lf 3391845) (lf 12684894365) (lf 12684894365)) (lf 136901614280873) (lf 972894631594852500) (lf 8523735119))) (node (node (node (lf 1237127) (lf 69826438225983) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 16643981317) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1441185969377509408) (lf 14832853205)) (node (node (lf 14161191059) (lf 3227925) (lf 14161191059) (lf 14161191059)) (node (lf 11879686309) (lf 117657945423896) (lf 11879686309) (lf 11879686309)) (lf 118761216065672) (lf 1153043564894748832)) (node (node (lf 101715094462601) (lf 3506497) (lf 101715094462601) (lf 101715094462601)) (node (lf 33538661834789) (lf 131956831289446) (lf 33538661834789) (lf 33538661834789)) (lf 16174948559) (lf 7315677227)) (node (node (lf 6375858207) (lf 3375473) (lf 6375858207) (lf 6375858207)) (lf 11584825526706189451290) (lf 122609976631447) (lf 1144045712428351662))) (node (node (node (lf 9887797121271134814212) (lf 1153061708313116862) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15503581351) (lf 14227767303) (lf 15503581351) (lf 15503581351)) (lf 14161633475) (lf 9298154428528259072156)) (node (node (lf 86321931657363) (lf 3408159) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449600047) (lf 136350717116456) (lf 7449600047) (lf 7449600047)) (lf 5167996997) (lf 15504007331)) (node (node (lf 50031738707987) (lf 3178833) (lf 50031738707987) (lf 50031738707987)) (lf 828761849185206420) (lf 14698586323) (lf 7315693645)) (node (node (lf 10625473221738958618640) (lf 3449251) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 33539064504365) (lf 136903762043093) (lf 1153054011731607728))) (node (node (node (lf 9961593105864873607174) (lf 3219847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 6789194545579406164104) (lf 17046683655) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14295867589) (lf 17114587351)) (node (node (lf 10256524826167014998022) (lf 3375401) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7583703087) (lf 125356808634426) (lf 7583703087) (lf 7583703087)) (lf 14832738501) (lf 125909249589412)) (node (node (lf 1286173) (lf 3277145) (lf 1286173) (lf 1286173)) (lf 3825639449) (lf 48933972254741) (lf 139104127590573)) (node (node (lf 12013838499) (lf 3441023) (lf 12013838499) (lf 12013838499)) (lf 139100906021021) (lf 16711884953) (lf 17181909208))))))
set_option maxRecDepth 524288 in
private def p2476677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e40298001140e040c46288c710fe220c46b88b102c223dc4438a36983b157442285db0cc2171a443cc1d110e286a5f3c5470d7d221e443889913f228240108be70e621cbc12e8a3b14662dac36b849d0e2a17343c587a70cc2212c5234c1d84ae306c50f83191839308e2ae85db0cfe171a60ec027004a095c61148f791ee28aa5e9c729143523e62f185c691ef07643928a3b0bc6151c16e8a4710da2f4a443ca11141200a401289630e621ca43978a3b146e28cc36b849d17ae1c5451387ab0f52161c2a680930a9228bc34585cc85bb283c50387fd13b222644fc884510861464612424b805200944ec89db1132223c4fc89650b0e289c2ae85db0b8e198433f8c1c8007048c09081b501f2092c00182dc85b7157c61340039436090c02980030002281c20782db049223dc43f88d702c20ecc1d58377073228fc0138c1b143e30841a342dd81f206d409081230496221c50d8243004e009416e8a3f07322f441bb8375143e0c5c3f9832d1002288c1eb834f11f2248451b88990e2e27e43c588531086291a16ec0f9036a0484091824b143630b418b824300a6283c0008a0718360de450f8319144605845f9842311ae141c523887f115e1ff403f89d905ba22644fc8842985b0484091824b1436090c07c8027004a308e60d8c229857125c5be48f980a6283c013802500060004503834f12422264496896f07720b5412488f711f221fc44188d71162058c5ee807e985321143308665145e309e31f8622984b1e9403f492b912e24aa60fcc1f12c9308e50f834b1843248c60fc88f11f7276c3fe48878496286c1218121036a03e402980030002281c08188c5119221fc44388d711f6058412482db05aa306c50f8319121a248444c892d17f930764228a4698370c941c88374983322544b54c178b0e268c4e38968982b25ac609c99b125130464f78964981f17a44024c0d873e2012605c9d9113227e45f04c0990862fb64ec8bcd93f627e24d2c9a513b10d1634485cc8497090c0918121036a03e41a28267179a092c51f8c090a0e090c5e88a1f02b228440298a0f004e00940108001140e2fb45118161065a235c1bc887f081e108c4578a4700fe0b7442189f9113224841a783d507da290c438880d174320dc1e888350cb2140c5d04bed97a2287c5fd8319124224a444c8895125a25ac1eb8bed077130265e88a1f17e6288c1eb8bfb124624a44478895127625ac21c8bed80520094207841506f2291c3f7886b10ba1ffc33c85f1145e289c2a985868497090c39887290e5e28ec51b8a330dae1c5c3c587a7148e2fb412582db1086301e4fc8899180b27643fe4c0394120084600c331065e007a125ca0f0006281c03f824b11622ffe4eb88f897db1ca451b87311476090c3978a330dae1c5c3d38a470e32126c5f98a2300a6000c0008a0700fa19b412588f710fe235c0b18553082a2fb25e6c345048604840da80f900a6283c0008a0714562f9c51f810317a2231446388c9143e21fc441888711ae22c447d8161063224344908899125a2f3403f82db17fb0f5c1dc4bcd84862f9c51f8003140e01f4125872717992f9e3948be7146d2fee5e8890d143d2fe618c834a97ef0ee45fac89912592fce196837917e328445048421083e024a5edc7a70e35243618c83b7804e00941a543b5893a2f5a1d8c48309810d161218121036a03e4013802505aa24341da83b70762099c5ed8729147e2f4450f83451246223c49d843897df17d43ff4bdb836a0b5448683b1076e0ed41218123024203e40298a0f004e00940018001140e28dc12588f711f223ec43f8883110e235c45888c902c601fc08186630aa62fb451f8bd1143e0d14490889912de272c5ed4bed8e621cbc51d8a330dae1c5c38c878b0f4e122452385ad10962fae4b98be993be27fa5f3c72f14662f9636b8be3893a1c624aac9d712a92f863cc884297bf120c3804bdd8aa6198c24785ac97b716b424487190d861fa25ecc54d0b0d2f5e2ae85dd0b912f563d387de97a719fc35f4b999732248a5e8c325072a0dd25e7c305179b28ec5e5c5e5179321d43ff490d80aa014c001800102c20a4c46d89bd12192f1e18c83e3068d26964fd89a4978b13fc0394bc38bfa200a5e0c7690ed6017a5dfc0e90b392e7e27a8b9e977b15742ef85c697770b3c1494bb9888a137c267846f12b2279c4a54bb78dfe1bf4280877700e52ea62968ba8976b1ecc296809297671b1c3aa874897631b1c3ae8746975f1b1c3ae8b790e8e2eb64f58bab93f626c25d4c2f501252e9e4348858974b11845d1c6df003d2e8615e8072973f13dc4194b9d8db61fda5cdc7ad10ca21625ccc9ef13b526ae4e389aa96e72dcc0054b97884e1a4c4304b9582ee188a5c9c89313452e462d88585171f25bc5c6c89912c52dfe005821d16fd2e2e2b6856b003d2e263268072970f22bc5c2c05f10fe228a5c1c87900152e060058b7f80be21e44f388a096fb1fcc5b24b7b8ece2de61f6881c96ef12742e24b75892613542314b7380fe21f44f488ae96e322bc03f4b6f912227c25b6c39702a92dae2b38569003d2da6128871896cf043c2e44b6584ae1c625b1c4830dfd2d8611a86fe96bf2bbc5aec72515e12d6e588872516252d66241859896a72d4c5abcb3916821c7c5a34b5396a62cd45aac725166d2d4e390872b167d) (q (ReplayFast.packedGroup 6 0x30e651f8053036a00045038103118a21fc46b81611456000c07c8c6d191630e46484c9585e2024a648c37f1922287a61ccc8b074e0dfc1c48a1f143630e4649c86b148d30e641e8c38971b2e344fc4c8b804a008c09988cd119e223c4488923127a243450f8c8b192317946474c8b88760f744388a4298db014c0da8001140e040c462887f11ae058c0b088c7110622c400180f9024a173c51f8a2b191631b4647c395100531b650f890d07ae2494636843a991731c46458a46991b322449d4c8b9916283c50389211246226444789f91276210c422843f0cd20b4c03f4c8b8b9e24346018a1e8a1b14344204c8993de248a643c587187a15245178c858cea171a618c5cf1861320e3bd807299031ff409989e318ff266c46840558aba28445048055141e2f5c2e3852b093a19843408a37108a024c4fc82cd113224e421f87250e520c1a63ecc3b108a28dc3308c2e98f71e643854c7988fe166263bc55d17ae171c24e869b146e16642418721146531d644889dc98e7245446ac9e711a931c6633886b147d31be4ee8c6d93be24f2635c5cf023628442eb8a270aba194c2cc859d0aba2f5c2e384a70d021b040ce81e698d3303450d4c678bae308c5134c65893a1722631c3d507da0f7450f8a23064e318640883cc989f1e7c4214c4b80fe058c4578c3393d2235a614c257046a28dc38f8a3297e31e64420488797da2112170c5ad0a2e2102090c7951081015e4ec8665113227e44224003910e000c091812101f2015c21a843305c1244e1388a1a8b570fec1e642e1881e009c01280230b561ff451f8c4d143e0d3c49182e1111e21ac4808a4704e2105450d8a2307320cb41b945ab881e009c01280231865015e2d588870006048c09081b502b2009c0128c29147e313c521805718b6287c17083ed069d0b86494889512d63174625405780ae014c507800110ea21ac51d8a470f86287c1ca82e118ae0f7421b8a2302c22fc440988d50a0e28bc43d86650f1e1d5c4af884513f222644df85370f911f0e013802507da0d3c49089230f862492170c86b148e21d451d815900a6283c0008a07064a0e5462b83d507ba10dc511816117e20f4446b8507051621fc457807f0f2e210c1708a01138e244a62bc86b148e21d451d8c5718ba289c62fc5f110093176014802518a1315e4b1896512ce1f0e44c888f112227e449d89f1108610e43e1881c989f0764013802510e2315c5238c4f18ba287c1a5834f062e0c641ea8a23174320345088021174131764388c5b872a31662fc880298af21c45088a09085210ac40480930d0621642918c558bf21afa614c5ab024604845088a091852291c21184290856288c0498c5514860f743fe89db13ba223c44889ed127a207421c875305f21d5c51d886d0f5a15043ee4c558d0620244338b9b10b228ec3d88725146d2fe624280728b57221c07c81590242048c5fc8a47036a015c0298a0f0052009c0128a07185228fc6268a1f18aa290c1f6834f1242248c49289291132223c448889513f224ec4f8896b1086211421c881f0b5619b433282d30b0e01fc31d88ad13ce262a62ac0f9189a287c5fc8a47004e0094627834f06960f541eb83171446314e40683cc98a3152c2c34c4f925222544b58921113227e44388029004a21143ff85ab0be2161c5134c4d864a0e541b94c29910e048c09081b502b2015c0298029004a00043fe89d913b6226444789f912ca27b442285ab0cca161c5178163144e157c46a8c2910f6204c405898b1446290c31d8bfb87ba207a482c89312092fe60138bf9147e21ac5fd87ef101e20244088373145e290c5118395143e2f1c494889512d630f4625cbef144d2fee4358a111412217442d86790d061a1451780930aa61ecc1798a3706f22fcc366831714462fec624c7e9124227ec4e54bf99892312c3f7880906e6290c5fc881114452fe63fe89dd112224f44ed888f13da248c01383dd178e20745fc8439143e1d4c51d82f90722286c3948a370f4e1f62625ca111412217442d86830d0a024c3d987af146e1c9451d4c49804e009443688670ffa28ec52189db13ba223c4488923127a2fe45118811065a0dcc1e683d5069e10e450f83050722286a5fcc02707ba2f1c21c8a1f060a2fe223cc4790b3130de3bf8072910f221c61b8a2b188e30945234c47836a014c0008a07082a058408188d713d2231261bcc37110d31163d3885a988712842e64c37947e000c091812101f230da620c9db187f27bc4f64c37881e009c0128023086a10cc3fe8c3393b627844478893124624141a78271143e2fe650d832507220dca5e7cbcd1241221e5158887147e000c09081b501f2014c0008a070206231443f88d702c22fe450d8c3f146e0e9c0138025004630cc61b8a1f06320d2c491888f12022f3c1384c378bca2824010832517a20e541b9825f04ba30da61fcc25148e009c01285e51806287c18c834b124222644fc8c3b0ffd300e1ca880497f30e645fc8a3704ae0dd460184a116f930f6014802517b12fe66128a4707320e9c01380250bca30e450f8bf9124222644fc8803187721d44218793147530e62f28399141200841928bd106e6094c1278c37885a30d65b586810b8d30ce2f28c318cfe30be24e85ca985b1c9c51d8869184f17a43ff4c258bca23de43587fe910f28ac0918121036a) (ReplayFast.packedGroup 6 0x288c521886711950b765088a090856108c2148a2301261a0c16e891310b2148c35e862b0ca62fec521491390ce21b45218a3b0f870f74219c75710390b763418809109e290c1ee881f103a18ac3ab86bd0a8228ea001c053147e048c013802500461ff44ec89db13c62264447889513f2248c4cf88d10266000c1a5834f121a0c5c3f283d508660fb451188431486232c439878f1475000e0918053147e092c3fe89db111e259462e8a2713da276444c89f9125a000c08d80f91412008450f832505ba28dc2d4840f108a210c3308665145e157c31f87c30fee187c5d280e9110717bc2ce47c39016204c5218a2307ba207439d83bc8b530c945088a0900420dcc1c88a1b00961cc43978a3b146617bc1d8c54707610b760918053147e1ff450f89d9113227e407c82dd081e2f8216ec3251225092e07c812300a628fc51582dd070e009c01280230ffa276c4f1888f112a248c468834f069604cc21987e704950b760298a3f071a28ac09180f905ba1f0c52342dd80a628fc1c68a1f064a28ac09180f9004a008c0008a070ffa27644ed89e31132223c44a89f912ca234409981af0206231c44188b105ba28dc4b48a270bc616a2286c50b0a1925a62ae8c1d0bb6103c2e383790cfa30d216ec32505ba103c489c37307222f4a3e1c7fd13b6223c4b287c29203127425f48b793ce26423e1c5e30f85224e4cc888d80fe223445b47c3984616a4513405381f2014c3e181231126318a466c3e30775224e4668893189a2f4420783891436095c51b886b0be2291c5138c3b171a3172449c893119b0dfc50f4893981a0e2450d47c3824603e402987c30ffe009c01285f1144e316c50f8c5d12d225ac4498895134624a41a7834b07aa0fb41eb83170fca290c51188cb901a2844014802700422e8441a883703361d4c28180730dea1dfc51947c3804e008c438887510d6290c51d8a4711961f0c50f8c4d17a20c941ca8c03081e090c2f88a2718ae31741ea843712ca0d6c447890104e230a450d47c3804e009401183ed069e1f0c491840f082a10d44478a2312020cb41b983790732090c48948cb90e2290c0128023026623344478965141e287c4658c02941f0fb4618499d913227e447fc78f108104962b28c8480a728ac07c80530bd22844504802106fe0e2450f8a1b189a2f44129824f16d617242e3852b03aa024a029ca2b0bd2014a02ac7e70b0d014e3ff8a2b0bd2324c02a81bb081e28ac07c8a0f0002281c20a84171446040c1968c4d06e6231c1bc8a1f0732220c1218a1b116223fc03f88990a0e014c4fc87a3186a28da02aca2b0bd2324c515812301f2049451385a900aa258a2d4c029004a321a092ca2b01f215745de85c90cc215740148027093a28dc42289f91132267443888750d36290c51d8599090628cc36287670de9048e09185a902492fce0bb83d290ff1dd4039412590fe28fc07c8a2b18ce291c2eb8a270aba049409185cf142228246238bf318d6290c5eb85c70a5612743308681146e211404989f90e52226450d893904a610ec60d83ed143d311e515855d01f22844504840f082a288c1968bd70b8e0de4295849d0d0228dc049825317a52fce51f85d7144e173c63b487f90fe2fca3d1c7a3108130d65088a090042097c12e8c349207277c4814bf38b9e1ffa43fca2b024a03e40008a07188e06ec08188c7110622c4649840f189a287c2e78a0f140e105c20a807f1446141c1968bf306e6090c1cc8a1b11fe22644fc805310fe210261acc35012521fe3ca887e80a7198433480530b8d23fe0138025004623fc490827108620d3a623cc4718e2291a623cc7d188e287a641c399100931f61ca85cf1009314e1d5881e988f21c443a8a430f8628ea02ac89913f231f2029c565145d000e00180550b52014c6238a3e985b120c37d41b58ef2320a029c00300aa16a407c8053081e31340da8a1e87572dbc49241b5881e05641bf8c3107aa0eac1f68a2314860cb4629405380aa000c2d481b500a630b4523886b18c5322e5b78966985b03e40da800300aa16a40298c2d18c70dec4004c2d80a60dfc1c48a1f14362f4412b8a371876287c4fc889912c63034465c5f118ba289a43fc8751475014e01280230266232c4678899112227e449e8c2d18b6287c618805318c6291a029c023004a04cc465889913f2014c5078001140e2114421866d0cca058c46b887f115e1e8403f4c6984ae1c5a631c15907aa318451183d718b6287a630c32d08463182616c159087610fc6168a4710c6290c63183dd0846288a616c053141e00045038845108619b433282d3189516a607c8027004a173c2ea85a9024a28fc3ff887110ea21ac6168a431476291c2078415189a288c50f832d07da0dcc1a783991246286c447830512761102616c87110ea21ac5218a3b148e21144fc8899127210ec21f83ed060a31a450f4055800630b402a8c47871a311a640c7b110b131b624e8714988f00940118c809873095c60d4055985a00040da8a070206230c43d89151456000c07c812518ce291c6238c67148e175c51385cf00a930b602981b50002281c08188c510fe235c0b0800301f228fc61c840f0756313450f8c2d06fe30c60138025004604cc1a78c89119930b607c8a3f187228ac2e78c6d10060e6450d8c47148e30c46168a3698db30e451f8c471925))) (q (ReplayFast.packedGroup 6 0x6ec058807f115e27a446b88a30e862a543298ab11a76206c40f8aa9030a2f023a1ccf3030605841d987430fd10ebe1d784e3871a327a1d7ca9d0aa6173c31587fd13b627bc4b283af0ca62a542c184650b9e27644fd896f0b5a1224052809f09750ebe54e85530b9e27644fd896f0b6216b44ed89ef139a260c4f68a4b012a28443158ab11036207c308861309c60f540c282b308960564058805f114231844f38a9110f20ebc00586d50fd1338e3b98ce29a1f02940518d0e9ab30e3c6788a889aaf0f541e84d55865a1fda448c891019224941a44d53975a1d226a8c0190535353e24b84629a8f006c0bb8ce4911f0a6c1e545ab911e2ab42d585f11a0d200e2fa88029a630f8c40f4c3b81f216c2447cd3113da223c4ed8c3b155216ac3958d47154134c66988ab118762aa46a6c62b1a6930ee34d8c3a9a97276c6a4c88f13da325a61dcd310b5618ac61d8bef155930ee55880a501461f8461d8753103627b444789db1a8f029404f84830982173c2fb87fd1a8b0e345424d438846216a69dc0a5014634ea4cec81b133a27aa6a0c757155134fe052809f0e5e13042418aa09a7b16a440f4d3b8fc21f7c3a9878b103634e62d488409a6f23fc44cc9f9113227ac69ac757103534ce050809f021e0e6c0aa4d318ca616aa5c8c20b053516ae5c8867f0b5534be19683cc9a5b029405187df10561f6a695c3cd152134a624e8aa49a4f26744ec4d21954a3476052809f1a2312742f484be9353035c1a545ab8d2e1a6c2d587ff155920c64ef89a88b572ad42d58831151932be2eb80d7183f307c2c249cb9302272c4fc86110fd21d0c4204831972219d454e8a950a9a1a6c34b8d1d0cc218ac05280a30702348444c898113f2184c420884502b21e2c20784151522203419683cd10621f7465745ab956a2e4433a8a9d152a153434b8d1d0cc218ac2d5880d1522105442289f9113227646908d251a22043c54245ab956a19842d54d2193b234844b180a50142027c25f84c10b8611940a78d23819216222d5c54d0142027c2d5889913b2348c6928a85021e0552692c5d719cd348e1bd83931a431ff42eb8a848b5726044fc8613108a056420785aa9a3f018450a810f022a03d22d5c325108a10542d58a909a3b2e4403280610cea197a68dc325079934661eb83ba9a2f22644e587e89a2b006400d86e09a2725c44f789cc971f16b45c7858299a3035c5464ba3949a285436e8ba297232a5454c854b0cc218ac052809f0d2e2e446838aad0ba234443fe89d913b62264447896f12ca16b466885829a23028404f837b071a05545424d0f8fbe1f843d387731a1b2a94685c7211541341e34d87fe9a07086c1a74cd188ca340a5c8c0f9152a2a642a586610c56028404f869b1a162a345c88aad0ba216c4683896f0192035c44c8a8513b233440ab4b91952a18ac330869b1a162a3407c8a990a96343454285d301ae2e42686c0a1013e018450a8107073603dc0ab4d0b9a16323c5564d0b81f22a642a585d10b6225bc44c89630b061194684c0a5013e1302683c54b1721341602989d89a07122425c4d018736200a67fc78b0fb533f633c86bc99f7152c2c14cf98146027c1cc8c7699ef15b40bc4cf5951231dc5524cf38a961612678c0a3013e0dec63b4cef84ba1c72676c25d0e3133ae4058643106d33a664c8aac99cf0e343fe4ce589ae18a2671c80910ca20d2670c80910ca20ca66fc80910653376610834e99b71b843fb4cd9940a250621d8897912e250266bc7bf0fbd305e60b86f499ab322c4114cd39022216a5b7cb6f134133261ca8cc899a30dec3fe4ccf8aaa21ea666c72f1511332e2a7855117013326192835a998f018450a835b06c60cac07a4cc58eba2072661c39506bd330640683ca997f0774069812c90fb27a443e4b87970e01fa65ec75d16f132ee069834898a3035c6284cb9870232de18c83d7068d32d618c8a9097ab0294051886517a932ce450805e99370294051872b193532c63788586995f1e3c5544cad87da0e04655c81f18821ff2654c54b01ae1612653c3870ff9329620783ca994717e45564b838bde2a5243dc87b170532862f18a98993f17ec5424c9d8eba206a64dc7e1155132663958aa8992f0fb440f4c9381ae0d22648c4650975321e14682910c2618440ad815f099a13145c0495993ce2562204c45309e6121a203c40900da101a642c55f0c4531f641b88350cba06d263bc257050d31c627e84f90df531ae2b2855d0cbd319e3d5825b0e2d318e3e0849d16a5317628180730cb21e2262bc4ff090d311e3d587de9877018c03280a50f121f8261aca39146a2e2636b86fe8c9f193c5c449b1904627ac44c89b113961d1c30487e898631eb429f87de985317ec35f4c1d89361c525e9c3810ff92e962e88c5c97430c2c3ef4b6b8fc20ba43eb4a0f849a0a12504c24f06e9281e192835e934719f424c85ca933f1d4c37d49918ca625a624185a2925b1e9c38b49238eba28ca489cc1113b52436162807291a30dec40148cb913225bc2d64895903616a65e689ea85bb2fac2d6424b93be25ca029c9fb12dd000e0298a3f071a000a091c2350df9000e1258053147e048c07c8003148e046c013802500461ff44ed89e3111e22544918965133e27b44688c5d0266289c0ec82dd0b52287c1a5834f121a0c5c3f283d507da) (q (ReplayFast.packedGroup 6 0x1eea4dbc9c7136d37d63ab89ec9be7198435c4df18bc617126f7c04902ad37b65c48deb8dfa12043c34de99a4e1ff26f3c347124b277c4924de58aa60b726f1c665161926ce4f789b29bc3120438149ed8ffa27b44ed4ddf839e0f326eec553161522b6456807e9bb70af414d4dd98cfe21726ebc3f5103d37560c783489153017c4cb88a89ba719946e8c5530b59373e0d286b89b9b12242e2487d90fa002a4a8c99712a1372e58887991631253e4eb894e9b930f541e5494d93d225326e3c0bb032e03da6e2c1fd047d370e15c829a840b081410183ca9b831fac3f986db111d36fe02484c09b7b1d5c47f85a9103927b64f789ed103936ee2a186b89b731fb42e34db788ee1bea6dac4950b8936ce34488609b63154c586487f89021bea3c1c77710fd1e063c080710f0536be12b83709b5b09741bc4dab80de01b43c24da98c3e0b240cc8b9f00e5369e36b8da589361c626d1c66f108933b636f8cec9b4310845d44d9f85de0a6a6cec65d0cb601ca6cdc6570cb201ca6ccc06f00e210126cbc1d50859365643487fe9b270d7c1ad81a301e9364640788131611363e599881115f9363601886fe939b27343f44d8b84561bf264ac041192936262118d649b0f1ebc212885a9b0b0c2c3d787de9b0700b4018859e9b0310ac42e4d7f858210126bec55d0bbe16726bdc1d10b9935e6311862508be135a6bbc4cb098a0a3c5c348ad93ce22b26bac45309ad35ce01681a30369344e3f48d130b5933c601680310b4127765528973156227e45568aa1085e02c4315863f152a17443978a890eba206c4f889df13ba33c43fe4d7180fe03fc45989bd119135be18c83469adb03e42d94d6988460de262ac3570dfd27e62d580a50142315421789f9154a1694052809f149a02143558875155235a438f8aa09ad3130425f84770949359619683789ac717d44b74b8b9036322c2c1496793be259a4fcc5f90ffe21d44b98ab115521d5c03280630f0e02c40418a15149a0214315881b10d627ac55a87bb13f61e3c4fc8843082a2a4467c8813065a2a243968aa10dae1bf43fb871703f62e2a4d0c9df134134ce4bb899b14062102217c0b10c8610ba467c9df119d2e76182843e885f2a642178aad016218ac31f85e5152a34cc5428ab1173a300c5464b9d814a027c1f680d706fe325c4f889df12ce24941a487e70b121194260442f953225cc2178b9c99eb177467a4b9d8b5602940508d63016218fc54a85650b561aac2e3810f13973494542442f9ad2359455a8ab113962aa405280a30c56276c4ee89ef13be27b44ff881b103e1d4c5ce87dd0f1610bc4214d699ada35a43fe4d6d816215942d585cf0b8e043c54285d71ad718fc54a4d6995622e746b44b918106018c5c84b9d8c56276c4f789ed016215942d586ab0b8e171408a8bfb152212744098565154a1c845508495173935a655889cb155216ac3158d690ffa359e4ed89ef13da359c40d4d69814a02842e786be9acf029405187530fc135964e58aa90b560294050886d1ac7178c35f4b9d942a293400f8c01173935865fd84231521357e3908aa10bba25ba600ca15149a30024e5c5e31395357636b8ce9864a1fda672c63f01613346207884292e7190c05843b38036030467240b18b560294050806100ca02c41d98aa112e6197c35f887319a233a2696c72b155925ce32989729a57029404f8a4d010a12fc2608475094934865f6884097d327744ef89ff17e126763f4884117d2273a4b9c5ab014a02c405086bf07662a74315899d12e62ab24cecaa110ea26745548a990e3e34824b9c5ab014a02c405086bf153a2ac41d98aa1013e18ac684872b0e42165c5548aa5097e21b4244849d156a2a6433285530eba206c4f889df12e616b42db85d501f2053c542499d95622a8443a886b15522ad43b38665133934a6128871699eb15745bb4ca38f16210a5e0c9fb13f225963c78842876702c41d9806500c225bc32f48278dae1c521d9c965076634b455443b39aba209c4178ca3155a02c454e862b17822ad43298a9507662a644e5c0a5013e1c9469484be8767028c04f85d107661ff4392873106f633d21d9c6650aa6276c4ee89d913de277c4fd898313fe272c3098845062e056420783b31a55357605885ab1ab7029405086be9a77202442c49c5938e2712668c8710d7d328e0588c1390e21ffa4b7c4831a112596058896512de2ab404180850f76218c3ff496f92ca304c05885ab014a02844b7882b0d7d327e0ab8a849827020c04286d70f7125be0588a9d014a027c315896f154a2f0455a8c2d152a153437d8465097e122424e8a990ba219945c749139226160a5e0c0b1014202942d588670d7d25be042896501061c143dc496b90e61afa4b2c773014a028c43987e091af2a241ce8a8c916315742e240b181623282457c6d716c1228e4b58c130691228620a8842816302c4651456f803200742b740b1953a154c35585ab00c2019431580b10cca2ad42f78a950cbe202442c84e30b9e1ff44ed89ef12ca33cc2c1846511421d0e3a18aa491431e9c554872b0e622a8454485fb17122a1411a8cd08e87343c1d7c72515510616458807e81632a742a986ab0b9e292c04a8a110c560ebc55a84e30ffa276c4ee89d913de277c4fd896513da260c4e689ff12de18443098841108a16b42d882df0a2e) (ReplayFast.packedGroup 6 0x3abe2a58b269d5b0cbc19889969d57043c632c5eb18c93aa63cc8b409d4f1e3c5a344498892250a233c54f08ce160a752c10f1d4717ac2e34ea18f1e2cda74fc8811d3b153c74dc6d311bd3a66292845909ad3a5e2a585b09d2b152c46f4e9386320f84748c0d906913a3e00b801300813a3624185a09d171b5c37e4e898cc23852743c7931141312e16c8c4a9b53202c41b88331b52188a742c5271ae93a0e24e810f0b953a0623285869cff0e1472dc3191cb539f63d088429a0317b46804e7b8a9e154443d4e799ce2250c2adc55b110139de20e88449ceb2a8c5378b868bc315742f08e73821e171a738c6d30ab2250a737ce1d0ff939b665c8e6b84da10e2734c78b18d9399e1c287fc9ccb1bfc37d82c70471398e3b987d69cc32b7c7248b469cbf0c1421c4e5d821e0dca72dc3df1cb3085c1a34e578ab615640ae8b729cab25646594e53908223fc728c799167d232e46589d89c9f24c44c28c8707713936232820f1711392e44b8a049c930c141be8438933b1b343cc899c9c8f27f44204e4592ae1242721c6d71859390620e841b170d38fe3f983729c6308641ec8301051a38c271ec15f1701231646280fe9c7722fc4524a9d953a005c009801512b538e63668b34801711bc00589529c530c643638e289c6f0c644a14e35923e2eac64387489c6738840b04e318ec20ad2717c32f04c138b64a189fc9c570c64714c7e912562752287c03b0a1e124400589569c4f11ac2c14e258d9a250a711c80910b938866198b709c3f154c2d84e1d8716386e1c08ace9c331ff44ec8e17979a385620a884493ab0f5c4ea4e138d221a4c00b4e118a4214ac25f4e0f94fa11742e44e0d839e05ea704cb3d0e5e2b8a6e3c78300e6371624287009b1b0bbc179820c997f096c38e4a81998a2ce253ec043007e172253cc52709b529d629584a494e31d7459e4a6d8f1a1d1a534c3dd198929963ab875d166d29860178d8c94bb00bc016835e94b30ca43fb4a5583a60462528c6dd0e2929363968731167129162cf81a50b3128c608a8372941b0eac40e49fb805e00b41b149ef8086010438e49e99336080c1b849d383fa274a4f3c21b178d277e1cd8ac293af0d7c1ae82c50475275618c837d04360d1a4e9c2b9047127464098cbe803f28f400f49c7945a271a4deca29137926be52289ae933729044cd49979492265a4c3ca21130d260e50c8982930328e44c0497d946a25f24bbca1d12ed2576512895c92b728c44ad4093942a024a49bca15126d00f6015803c8067282c01949cf805e37124e6c2e31b8d012e015804a808f025c01a8046812728340494017802e024a00ac0150125004e0098092803f29d400f49c794ca007a4deca61003d26be53e801e933729e400f49979502007a4c3ca59003d260e528801e930329c400f497d94da007a4bbca55003d257652e801e92b729a400f4937949a007a044c089003d021e043801e8087010c00f40418082007a01ec03d003d00ce019801e8117022c00f403f807e007a02fc93700bd002e49b800a80ff265c03f4889932e2222474c99711d1229e4de88a6911726f44454885937a2212440c9d7110125264eb89ae928f275c4be48f193ae23c2463c9d7118d22fe4eb88be913f275c44f494593d2256a484c9e9121123be4f488ee917b27a445e48b593ce22d2483c9e7120d23d64f388f49187279c46148df93be237a4a1c9ef139922ee4f788ba926b27bc4c1492f93de24ba48fc9fb130107064a181c0816f250c05b491d928624d2469c94311a522e64cd88b88327266c0c948ab933622aa488c99b130d23ae4cd8976856b271c15a41f9938e07e23f4c9d50fd123864e987e891bf273c3f448dd93a21fa228dc95d0a35113e4a4844e9177251422748b9928e113a191c91f064522d648e8322856b244415a41f991d607e20e0c8e1038122ce46f81c0832723740c940b7917602da455c8b9016d01fe45a807e914f22cc03f405f9156017a452c8a500bd222e453805e8017222c00548899112002a442c88500152206440800a9a8f1c945548a3d0e522b7411a84830dfe1fc436c8a750db6007c07485a10fe60d840d387030592140c03943b38ada0eca65fc56d1a8d21e6013887898f70dfc65f4bc38d9a31ea1d1c3a3178536860218da09b5b0cbc6d64d0f90ca343a633c6df18cd2ed60218bb4820300dc080430781360c1a0efc09903bd037601280dc8447009c111421f804e087a112c027044908860138220820700dc08140ff806e03fa124c0390491124601d849088df00a42374bb980522ee2236c02908d914de04e8536973720245cd40478046011a238c02908e1036e01280da9b8b0ae46e24dc78146382262bc03118ad129602184a4972f20445cb40f3805a03ca07ac02d01e903de01680f6861f028c187431381460c4a18ac0a30629079e05081e6809700f40254bbb85462eea5d4c0431751046601f81188623028c1884241805e0902130c04104c1121e0188486847f00bc11f423b805e08ea11ec02f047908e601782389b2300b46e34d7589e635d26c7cd911b1d102601884089c1708a4118829a90f31b1436786d10016088443c89e711d9382615b83109c0f0cb46d74e0580e21032701cc7513fe2592700c4a30e3937fe29785210fbd37f63ec85230fc137ee02484be9bf31e9c6694df78a5a)))) (q (q (ReplayFast.packedGroup 6 0x6e416c8e9f030939e61f18d31103a18dc31c8e789d3706e416c8b709cf30c6473689251d3a0d240688e5a9cdb24c44ff8ebc97ef0df45898aa7147629cc1f1831917ee27c44f5892517ea2f345e3834907720eec4218c4f0422032405581b905b206144408e6b165a182c74d4bf796262a9c51d83e31a622fdc3328ed9164125e609888d312f136f66de8e6c8d9f1b3c46f4e6d87c60c645398a3b154e105442289ff13fa30fc4978d31103a0aa41dc83bb06fa061c27788a5124a0f8c18c8bc706920844055873f110239e474e8ed4984313ac7a784151e5a3082733cf2913b530861f18319168e29cc51d8aa71cda173c7338c2113b6276461f892f179a207475e89db187e34c41f1881d09de32241c28dd51c8219a475a8ed29cdb2d1c1c28aa7147629cc1f18319082a39b4490892b17ea2f344fb83b90776210c69882d90372181475c8bf69cdb2d1c20a838507c61cbc59b8aa714e6198418c834901923b845898f25158e3d945908e730aca2cb43178d311cda27da7b2c3851d2619b433285d11cce276c4ec892f179a312c4214ee19cd62cb43328ee116413d8e2fd8ac89cc318cc31a8e4091d327ac48f861091a324744fb44eb91d213ac5708add1cc217e44684d018b0e2f0660c88e091a3198443883a71ec610544688ad70cca2b547b28ad31a022f044904d0195aa0f5c18c8d0106913c6617f84389cc30c6420a83d7108a27fc4928c130bfa17c455b8ad319270dfc6494d0181ae340455b44eb91d239842758f19169113ae78c84ea9ecb21c43298f57177a3d9409a86ba9ecb21c43298f57177a1aec05c819d01e513ae18c8a7314762a9c1eb8c130bfa17c42f28ac716262c84792866509d53d8e321880b0d7620cc41b819f05921012735c55f0c7e1672449c8930ce1398620a83d706fa21144ff8a05124a225c7358d6e91d3398456f8add1c3a10544b283d7063227fc4fe8a05124a31d4497889719720d2439587fd07720eec21d81ed054a060c0d681290442077c47488f29ec31a0433e8e8e9ebf0284052842f0d793d7620d8f598f2e210a61bc77d186d356e7ac8d5a9eb700b40188a290ca6168a7acc0a1014a16ac3604f578ca63d562ae859c9cc339847a7c37d1eaa3d3c5a34f558e620df420a884513fe28144928e6c9157153418c80d102be22aa7a9c03b006e16ca7a8c53700be258275dc31907c23aea7a7c4151e9e3a0e72588449cc33a0c20a878f1086281444b87311cc13d3e1eb8e5e9e9315745ac4e838cc210547a88ac70bf62d1c3978b37082a19843948f4f167e399c7a48e8316413d2633285d1165a3d2458949918bde26427a8cb470e522cfc7a78e671a4a17545898cf516413d3e5a3838513b627946448e6d912e39b27a6c0d70b0d3d2e2f78f498c7e157c5ac4f478bc62dda730c3d71cc139b67368b469e8b0f9c40f4efb865e3bea7a1c3e51e831dac40e4f3f8562207279ec32107753cee3cc8aee9e7315342c14f378da6220279ac483020315742ee8598815302a40804f338abe19242ce4f019e02077a76cc3190c5618146be83bb01923b62798c92506913cbe29b87c89b7b0f8c6de4f2d92ca0f8c795c9fd1e5330fc2194f27875634c2792c38319253c8e2aa85ac9e43092c2db4f1f87c610ca78ec54b0b593c6e08883729e3310541eb837d060a10e45e089388bff17fc4024f17882a259278ac5e916ed3c4e20a8e4987ae3922788c5f516b13c3e3cc8ada9e1b15b419887f69e171b5c3b986fc9e131b1c59c4e6d87ae39b2783c6d312853c1636b8c6c9e071e645a14f01914e239a77fcd750c4d3bf607c812e9df709641b84ef9832e02ec0794ef7925e24ea77ac197017605e422984f3011e135a6eac3191ba93bce3c78b2c98970c641a483bb077203440dc8c4a9bab0f846ea4ef189de2e12777c78f162532ee18c83e1197530861c28c2085530f9440e82a907713bb620e841b16e13bae1dc83bd0642058a774c76510393b9e5468013002e00544c34ee58eba2bb270bce1713d53b8e2418b889dc3120c2ae859e9dbf16a44224edd8e7e250a76dcc3302c52fde18c83e31a6220742778bf71daa061c0c783bb1db30d2476bc92512613b5631d888b13193b4e277863b131e1d9402f4ed1802a25da767c8a511e233141104ecd802a266a5fbc31917ed2dbe5b7881c9d971e7c4564023804a008c001812e9d93120c3814ec78906167a762c10f02a53b0e5b887651709396e6b78e5b1d8308445c04ebf88fa1662610cc211cfd3ae618c83e31d7e313c4ff89fd124a30fc4978e931cb634c41dd86371d7223546594ebf86320f8c45388ad11b63afc698881d0c6e18e46598bf79cb60aa45fb89209d7f0c644f889eb124a2fd475c83ba9d7b0ee439d88429d7703641a64eb986323a4c1a480d102c53ade2a880d10b090b8633682e08a2f145c2d642dd8cda0b743d14eb5870a0c641f189db13b230fc6448d31103a39fc6b78e93069213bc10880d10af2229444086d31a2d119e456846716e126664058837106a1dfc32744679966119c43e46c98d961b2443e44eb86fa0f5c20a8319124224a46448bf5179a306449d83bb0772210c422843b087206e416c851903020c044568b71111a238c6598c331332077c0b1867101ae174c2ab8cf309d6161a759c54f0aa221f2758c4650dfd17b62b285ed1ce5) (q (ReplayFast.packedGroup 6 0x30d661a801ea0130044007800d1fd61dcc4f689aea00f1a0c42c50058d06024a6c1c9c71b0626f2801c62f103d400643787fe9c7738ec06d4fff8a9a18bc2c24e5987d239627fec42507950aae1f48347055610e205bc0d1016d3fee6a4893a9ff318ac35d4edf8c5e199476f8c969fef0fb421c4ec1842e3b02748c3eb1d2131be3fe8c6f08753fd640688388b3700c401685db0aba166a7d5c845189e224a7adc3ed173133c62b8806900ce194c7ad8867101233c441b8fd5080a3eac42e86bd084a109c2918092927f31fc49f48a381ae174c4518ca89fe70d2449289f1192d3f4e018802f0e523f4a652c28b19493d061f98f409fe31ff468285b29fdf00c401585470bc613027f6c7870e053fae018802f0e053fa647087e9183224ac2c386f106953f9e018802d0c923f962af85a09fc7011c0994a15806200ac50a4fe18ba21ff27efc00d0022003c4de85f31eb5360e2ae8d829fbb0044007800d137a17c47ad4fdb8c6e206a7ecc75d13d9111622284ce9faf154c7124f7d8a9a3df27eac7ed10b130d6018802f0e561c9461a4fd3971228e27e8c047025d3df606b8f7c9f6f02347db4fcf9a2e27627e4c38717313f163ca866d10913ee62e88cf289cf219c69d44e589ca139c67d4ec59d4610ec0c5818919e53a8e0c8818d19e53a6e3fa8ea29a9719e442e49fb87c627b2302c011001e0034302801f13f6266c3f9872b1d891816302800d001e00446a58873135d352e30287f5006200b4008800f001a352c4de8d830d5616826a5cfcf1f92279444b89d9179a276c4978c3f1f72352c5248011001e003418b8fc51426282c010841507ba22845fd82a9189e0eec1dc843b031618dc5c28e9a9f9f3f244ec8bcd1a962924008800f001a211420a8fc49f933f247dcc011001e00344fd899b07023ee26a5c86d0c0929866a587fc8c0b1814008800f001a27ec4cd87f314c228d4390872f147231a450e46058c0a0dec7e78fc99f923f2e2a38fca9f9f0044007800d1f9e29243c589d9179a22847e24fcf8022003400787a7130227ec4cd87f314c23f363908a349f9700c401585cf09811b9e61f86e7103516062c0834a8dcf30444a186e70b053f26008800f001a27ec7e3c7fd13353b165308a348c0b0044007800d064a261c30289bd0022003c0068fc50022003c00689fb133600c401687f50b4218ac6c185cf07020f5c3fe89db187e207c7e389ae942b151c26046058022003c0068325130e18141eb8fc48d471a0c5cd4605801e00340088325130e27ec4cd8381062e18145cc89828c0b003c0068011064a261c3028a49142a27ec4cd83811d8a1a8c2f389c68d473b14008800f001a27ec4cd87ef005a00ac3fe89d913ca014c44b86a3029a03e475e866106da2172351c7ef03b210ec20786a310b93b16008800f001a27ec4cd87ef005a00ac0a980f91d8a28b43fe836d13b2217402986611d792856008800f001a27ec4cd87ef142a00c4016802b0b9e175c2e88a19138e151c0ab8dd90cfe12e40f18ba910b11816008800f001a27ec4cd8381062e2e6450c832d144a18142e785d11d8a271a302c4150022003c00689fb13360e0418b8a13141600843fe89db13b227946088c89125e2f3444b8349068e3a4c1dc83bb10862114627843901a207b415582d90372312c30284669f8f1fd4018802d0ca616827e0c7af0f5a024a7d8c069005600bc142828905ca0c42762c02d00563b124fdcfb1146a27ec7b48a3c93f7003c0068011064a261c7e08a291f86260c06b8fbd135e27ec18b87671f8e283650683489f8f0034008800f1f7a26bc192898707c63f16196895c9f870e6c2ff4fc18fea17c46c14b818c6e2e024fdcfbd00d2019c1bd8fc114420c9c20589fa9f830dec1bf85ff14313efe3328a489f7b21c47ddc5f90ffd3ee61928a209f6f023c3dc4fb585be2e1a7d9c46b08d22e027d8c7f314c13ebe68b89ea9f5b149c3134fab83ce1a8c0e3885c9f530e3c3fe4f558bb63d527d3c0ef06b93e9622d851f09493e8e246848f16e53e86200840300e52f1641a88330802100c5e2490d906a20cc37e81a712193d362a585d31e993e7e46f89f110393e762a585d301ae3e6e45185869f33151c25f4f9788a212927cac5d319513e4e15e83d09f230f3415d83d29f1f0b540f982929f1b346c1e882ed1bb53e2e1f881dd08813d4640e881b07e20fbc2738f509f131f941a34f878d6e1b040e481e69f0b204421183ca8d971b2c18d88de96ff08545bf4f8387e61dbc40e4f818d960c6c4a14f7f872a0dc27bbc03b170a3dda7bec3e30c5e3dee1a48c150b093de634887b110c13dde28a81bf16e13dd612b839905093dce065831d06912fe62ce859f034e2fe27b8c015002e00fa7b7c6690f453db601680310b453dae29687be9ed317e45e44f67890a1bea7b2c66910813d3e2a386c09dc319847704f2d8a9a184a794c0b901e53b862a386b69db31fb4769c873106d3a7e329863f166113ae2758bf71d3e2b725ccc5d701ae329c5cc83489d7b174474b4eb98e562b6275ac1f10441308668287fc97ef13ac6108bf71d3f10547964e79830e3b526dec0d7025d2fde6de8a7314762a9c20a8bf70bfa17c45638b13070639e25fbcaa7147629cc5fb837d1cf30f8c18c8e7913e227ac4928bf5179a2f1c1a483b90776210c627821101a2) (ReplayFast.packedGroup 6 0x1e146d5847f0b320d442d04a158ca61fbc41988711442007c50a899a94730b04188435186a217cc0794a15801a1fcc02080430e4a285251ac19902f128b636688de94431fbc3298a1d90e620ca50cc7310e5625dc11a897c942b1c644c04a138fde0d72505c6651a41212633784191091256e4338cde904b0fb441247d188d611a45bf40678b6614542d84021801a010401f8317063235a44ae4011842a0c6c1a5400f822e0dca006c067146a0044007800d0fa2266c4ad80208fa300842e787d1143a0e6450a8fb08fa300842e7880500ce28d450580210022003c006839b1306174c4e387d10e462602505c067146a00842e78011001e00344de8a0b1482317c1cc89770e5a285451e4a0b801a003c008802100ce28d44adcfcb0c0b1cac00f40938cfe33d2035cf27178d00860338a350022003c0068093004228641cd839700d6266a2cdc86510b50086008800f001a024c0108a21072a266c0338a35072201ae397897680d31dbc015c3ef103900860068011001e00844de8dff0b3626bc0158c751fba3f1a016c1cb023100ae0068011001e00ac1ea83d712ba00340078011004226f42cd89af101a27c40164031839605ea016c06700d201ac7f68839106e21cc3c2402b80ce27fc4f8800d0022003c01089bd0b3626bc7f3895b00d200c4016806b0056007c3c28fed0b423d543f68a2d1066219c524802f8cca23fa015c00d0022003c01089bd0b3626bc01585f5200100ae4f8893d001a00440078021137a046c2cd89af066e404c51c80931bfe1814018802d005600bc1d2825705060be4220843903b2103c1bc8fed10e616847aa87f10fda295438b88330f9a1af22cdc067146a0fb42cd89f11989166e6ff8011001e003463a859b147a3f1c2fa8a148b37404c51c8067146a0044007800d0e5629047ba8cf08043035c0338a35066e046c0498dff006200ac008800f001a008480b8c8913b6166c4bb83a50bf213042a38a0b003d00860108093066e046c13183a50bf20084018802b09824044505c0670e5a28d23e8c031005612742f484bc8043404c51c80931bfe0044007800d143a0e644cd859b13b6278c63f80208b370044007800d01260e644cd8dff0ff9008650e80d700ce28d4018802b0022003c0068c11191200841a58e91042a166c23584691416271c24e85e30979166e608825700ce28d4018802b0022003c006802f0b0e152c4e3872b093a0a0c25d8a3d0fa21c6a010c0d700ce28d450980210fce161c23584690b36226c659804703ba04ca505ca13141600846598b8510f6227407d8fd0a02f0fa410e834ea027019c51a8011001e0034049901307324056390899a9fdb0044007800d0c56194c7f6501380ce28d4008800f001a1c8c4bb50118a8e28f2806c0f906f13fbe3158c969f9b03f47e641c182ba104c0e04fcd8cce3a5a7dfc9d9179a3db620a8be098b3045c1bc4c3587ea034c1a747a38cda1e8a52ec71f003d28a62a387dc944b154c7df459b9416008418e831b10f5024e008800f001a31644cd8c350126003c006801118b2266c7b68a25001e00340088a5d130e0f5c62c899b00ce28d46ff802b005e103c3fe872f13ca287444b828905f210e2049c011001e00340498fef138d024e2cd8a290022003c0068c59133637fc7f089d900a6152c302900d091216cc7e680f914720dcc1ba825f09361084049500d806200ac802c54709753f360338fcc9f7f19942d84c59801e00340088067146a316443a801f1f6233c639689768b37317c2cd4a618846334a2cdc00f001a004452e89871bfe266c678859b0c56194c53089ae99e30044006800f1336019c51a8a5d130e37fc3fe89db187e33c48064d4988322e1a678c011001e00344cd8a5d1bfe28b43fe89d900a62f346a486051fce256c2a9900506e603e452a85b119e23efa802c00d0022003c7f3895b081e403c524842b19e210a4802500f8cca21127efc80910ca21727b6c067146a1814390872f147236bc50e4d498be6003c006801114ba261c2b88dff1eda18ac3fe8fdf13b635244d74fed992e26ba6ffc00f001a00441bd8a5d130e37fc1be89769bff37fc520837b1f620dec7f6500d997a26ba805c4890bf212f252ec60514b93fb643a88009eeb00ac0178f749bff0dec302802d005e37fa7e0c54b0b6537fe1c0835f1441360e1a7831b04c60882661c1b103662112652c2e70621049608785e702492e9e0f386be8fab0bc4130406780ce1f547de8a4080cf2e9c524800d001e00444d787d51482330c4c3860500d2019c018802f0e0610343a986ff17122de436187eb130227cc4f58799136e2f344508749108632944ae4ba78faa29040348031005e3fb451e886910021bfc5c483990fd6360c214842b061e024c7e08dff174d3fb63e08fec99871814016802f19853fb6034803100d600bc7f6500988723fae40e8fd3987e24ea3eac011001e00343ea8fd312ed360e3f58605001e216c42e8fc10f5e074c13083788fab003c00680112016261c1c090090b9e1f541cb89830bae17546c147d5801e0034008900b130e0e0480485cf006200ac0178fb11fd60a243ea84c0a0171814016802f07220d7a804c011001a003c302802d005e40241ea8361130e0fb44d78c350ee63faa804c031005e40243a9870283d707d40f58346a0130044006800f2012))) (q (q (ReplayFast.packedGroup 6 0x2841d786b9075e1fc43f580830102021403285cf0b761b6436d84d7126e187c54e8c9b15321bdc542814d152a038c746414d950a154c36c86db126e029c6848aad0dae2a9404a8a110c5e2e8c0a687fd183e276c6088c3f1c4a33ec801881b09da3a8c1a087651c750536050809f06f6041c0a64ba38c5e342455686c30106020404280c901c23ffc60f8ee712c6406419c8d168def16ec6848aad0146027c5d18081010602143f587f1075e01942dd86d909ae187c54e8c9b1532154c6848aad0dae2a9436d893700c60a6c2e788170fe601843fe86f713b62a5471284830b4202ec0748ee706322a4420683d09937020404180850fd61fc41d780650b761b6426b861f153a173c2f58a8519361bdc2ee8a949937342455680a3013e2e8e1bd8387071e2a345448b91846a0a2237bc54d0c5e342455686d7154a1fcc3fe8c1f13b6032406b8c3f151a400c1ea8361046a1ca454445bb902e2a846848aad014a028c04f80650e561c845548aa520621f6c38684bb0bde40921d7cd09155a205c1d786f70b762a845c890310d42326a5c8cd09155a0ebc2dd8d0c94071c8455245bb9a122ab405280a30106021436b8aa50f7e1c9455485bb0fb51bde6848aad075e2ad44b78a990cc2205c3f880830102018c04280650cea2a7437b8b5915421e243958aa91a122ab405280a3013e1c843ed84bf0e1a2a9237bcd09155a2a5437b854d0c5e1fcc3f58d25150a32d45d18b91154a1e6442089fd187e207c5fd83d514062a4265acd09155a25bc54c88170fe61fc43f580a1013e020c040806300c2021400c829b0212053c0708c651b223b9c2068aa507a232d44ce46f78a9a18bc4ed89d9187e24d45e6881b0c221ce442043af902e018c03283af20621e242ddc0a5013e1b6437b84bb098216ec53a503180c6019436b8788a05f2fec548502b81060204042862f0cf22a72696c72515490ebe1d78aa11a5a40ac5544d2d9a1234b21d7cd09155a1b5c55283af2057029405187db10a21f825c5c757171540a6317881a9a1317e44fc87f1014a028c04f80631a122a542ce8bc9155240a4550902b0dbe2e8c07484bf047e1c44141902d8e5a2a22815d02915422f24554871f154940a63f889f91a123c4454a50278f7e1f6a811cfd308753426032857120463424812c457090d408e36b87ff014a028c04f8083010a408c55488690f7e1f6c37b84c0a0471b6c36c893700ca021426b87ff13f21fc43f580a50142020c0408c1315621d5c35c886b0cc22ad447f89fd187e206c40e862f07ba2a74548902182ee189a7afc5e51ab534fe54c867f1ebd33362a98e2d201d25be8108aa512de17442ea8a95150a34fc64fca890146027c12b8397050d2216442832298031d4c3ed496fa04225bc4ee8df315422a94052809f00ca12fc260848908a2121c64f87fd13b22f3402985b501f221142078c0106f2095c6664df3814a02846f94c9f8146028404f8083010202141bd8d59150a05540ab80b901de24dc12e8ee7050e0e14544496fa0422a9405280a1013e25bc25f84c1152a1224232854b204625c44758c1113c6161c3fe80c906f6356464f50238a96408455280a50142027c2d685b30cc203e435c862b0b0630444ed87fd06f605546ac8a84a043169438280a5013e02147cb501f81de16727cbc4bf1f2e130265ecc3f197940761cc8800a0371d543a35019903e27c44b38c7511be161419e87fca02b225c21c501386ea1f541b95011803603d277bcef707713f761af835b03463f72800c32706b63fb61fb83f900e53f9e19486db06be0d6c37e86ff034614047eec2c900e53d661688f5887cf206c40f876907ce32ca1cfc39f0742012a53cc04b0975280e1e583d1081e05644258f2d1222280a230c46114f13f2e2ae8fca9fa31b6c3804fcb8bbe16627e3c503034e01ca2adc5590ab51b2649a86111e5a211428981b70156060c16f88a7030a2dc446d88810d92058418f89429f633eb44068659176e06d41fe88349c67186430881b7030e38ca7d6c80d106e20cc1ff81b49f4b151c2f786b69f43095438b4f759086313c66182d316e13dc64ed89d913ca30fc4978bcd112e207c154881d07720eec627843b087213bc5c282cf035a2dc2793c7171e4e1c527b0c49700853c9e24b825d00853c8e2af8fad19093a3e0618a5493072a1400a80170026260a707c7f506e20dd40e881189bff13047d284bc9b8f0d7c05f8b7e8fa7219c3e94dab9a1e32626d4c303170d36762218f22978b0f54220400d801a2f126cdc00d1f41364e0068f609ad300347b84c37801a30da486c00d12192fe60068bf899fb00346d44999801a2662678c00d1d1d337e0068dc6811300340444087801a021a01fc00d007d022e006808a808300340204a7d801a29f2021c00d008527be00689ee98fb00347074c5d801a36723c1c00d0f052ede0068d9a96ff00346c94a49801a31f2520c00d18b906d600681b48c9f00343274a15801a2eda039c00d00e51f4e05280a119f918160d3819b079d0d4600687f30082010c520897d06a21c644c085f520290d460068a4112fa194c50a87ef126e1f4c0da83510c0a20da3e9c00d0fea194c2ce87ef008600f40d18837097e29044be8a150fa6181600f88710c0a266a520c6530fea28f62f78b589443199442046058f8218121a8c2c90fea) (ReplayFast.packedGroup 6 0xe64285c5f9100910c6051809f06f60e241bf8a89151a33e4552871f17222a82032ca85071a0192033ca4b012a284402f8b8512c22dc429b87971eb21f22032c6c9094a2ac454285d30ffa27640298b8f0c6e18e42a58095142201944c9806705c203e455a886d155234345c2889d086237d44ec805300ce03e428b89e1138a0fb440c8a8d0f9224dc28585ac88630c5c2e983051512011c6fa8431086e174c3fe89e318fe04cc63780d707ba2a34548839108460dca4c9c6c9094a2ac454285d30ffa279444b89e318fe27640298b8f0c5e18dc31c854b012a28445d1886d155234345c2889d132603f40ed85b1026206fc5ce80469a1b0fbc3b589ec932720f40a689930ce616b4244873115121c945b28aa497471b2454285d30ffa27640298bcd0a96292c04a8ab5170634345d18e7d16e134363648a850ba612945588b8f0c6e18e404a8a11170a342e1f7876513d9342606b834e998f11bc44080ad0b0d2e0e07e866f0b61019636484a515622a142e987fd13b2014c2a58f5b151a019403380f905c22ad44368aa90e622a2460d82571a5924de2478aa50e6230e454445178a32145a170c053179a0b82032c6c9150a129455885d30ffa27645e687f90102020c0428b8f0c5e2a7431b86390c56053404a8a1100ca2ad443b896f0d4224dc5488b8307de2e145d18843108a1e2c3378ca9154a3c9c602c56d02ee204c3114ba39496025420b841916e12e0e36484a515622a142e987fd13b22f345c786370c72292c05280a3012a28444f68ba30fb61e2c4218849082e3b0a49bca4b012a28441ee84151ee101963648a85094a2ac47ad8a8d064a02040418085171e18bc54e85d30ae20534031806110da203c55480651522102c1ee89ed0ece2a84674856d0ad603d449b8a19845e0d82032c5710d9216945c78081010602142528ab10c5e2a7433c886d1552203c5428f5b151a0c942e9814d00c2019421188610f7227443ab87f701ea04645c1856b1b5a28641b04b8f8d92152c54285d3094a2ac40a68b8f155221d45568d2513b6304461f8583103611943a9875d180932a652580950f462dc4650c4170f4a210a64ccd2515592e3e64c86c90a962a142e980a5013e326c55689f90bf237cc26084bf08ca12245c74c9b8ffa35646964c998d92152c54285d3094a2ac40a689db182230fc2c1881b08ca1d4c3b38c058df62a8244cc4650df51b262528ab1014a02840418081010a2a6421786c9155a17947af86b910d621d43308675156a2aa454e862f1a3a2a943c988991081267e4ff89fd12ce30fc3e9c583103611944cf46c9950a1f4c550838d0bae2a642528ab11496025404180811422021460286610cfe19d455a8a9d0c5e15343fe8c1f13b627646088bcd0b06210423486c8980b10bc54c80a5014230123e9ca850ae232643e985d7085e2a642528ab11496029405080950106020450880850bc61ae4330867f0cea2ad454e862f0a9a1ff460f89db13b203546088c3f126a2f342c1900310363cb43088841108a137c15981b70a263ed264cc3d5150a175c2178a99094a2ac405280a1010602040428d450ffa276c61f9003153a19d4602c5e30d712e0e1ea8b8297471d4c5c1c4a513da2ac24b9c3dd10391f4e542837b070e0e3c5468a89046a331a271c3ef087112962718871155a219c43984a48e871cac55044e39ab62f5455684e31ab61d0c3e98ca08e872f545568743156a2e8c05280a112e61af43308d5b0b9e1dcc6f48aa88fa7029405089730d7a1d0c04280810b4a1a54405883717aa2ab455a86611ab6173c3e98a8d07f6386454847d397aa2ab45508d5b180a1f4c5c14c058b9e30123e9cbd5155a356c2e787fd0e86152c05280a112e61af43308d5b0b9e014c2d880850102169434a880b106e0f544f18c7f13b63224608854b0b9e292c04a8a110bf62a1407d80d71952161c1a7801108d21f4410d887d031622747f1474392e6202441b8bd5155a1d0c6d58aa08e87356c2f78ba30ee62aa43a18bd51a7e25cc3e980a501421af46ad85fb155a2a541ea80810106021454e85530cc2173c0a680a5013e2a141c687fd13b627644f28c1100a6225c75e85ad091212ec38c846504ae161c544811d060a11023a1cbd50e862ab25eac5f91ab52e8e5d1897312b52e8e4b98ba3101620ca5d1cd5b12e6029405086bd010202142f186948b77238c0ef43af814a02841d786b8894b2aa404180850f7605343928731154a31a454443af8cea25bc54c414d894a2a941d78aa100ca16ec8128d09155a053455880a50146027c39584bb15521c3443987de97330d7c05c8b7e80ab0e1c5cc80d700a912961d78ba288bb11742524a03855a10e237bc867106d16ee2f783af1a122ab455080a5013e16ec54c84bf093a280a2ddcd09155a17bc4b78ab50b4a0ebc550814d156234ac5ea8c988b57076c21d43af8dae2a940a68ab11a122ab405280a3010602143928aa91a1e1dcc813414d9a122ab4052809f010a0534315842f0b4a0ebc37b85bb152a326c36c84a50b5627c44b38c9119f516ae64d86db0db224dc0a685ab0162019404289d1152232d63158bfa9937053437b8aa5174734246858aac8def1c1436b89dc8b77053421785a5010a2a942dd8aa10db21294052809f090612ea2ddcd090e422ab21d7c0b1085e17446b5414d814a)) (q (ReplayFast.packedGroup 6 0x41be3fa85610ac60d7c114803ea0db20244058b32a0d70b1411f50698aba0cb44088c230cfe176c08a811710c217142968d67207a0bbc833c3d320cb06640bd5063872e3972830c37f1ee5417e4368dd8a0bb1b7c36e899aa0b71b6436d899aa0b30b1c1b04ecd80c2005c766505780c2415c34986910025415e03086930d220054709899aa0ab216c68e8378a0a7018462e8786a0a3018411a81230dfe14047ee504fa01e17546034fed80c23fb2826c2c52097069c205504985920b1c1b148bd917a2392768c061002e3b42823c0611b361dcc43f4d2b80c20dd438c8d2b0e2d41162e787250ffa0e342fd8ac4a08714a4820c5650c520d1430f903f8336361a81ec811084a0f2c17788609bbf07546ef503b80c2194432a8072a073018400a8013002e257281bc0610ee621fc486503580c2120c5ac86fb0dfe291428182c700e540ce08a8378a06308ac6c64987866a0ccc4c3502f80360462816c7b310c1361e0e58d86826b04d40ce81e6a0571d5c578502799661e84456501b85ce1f6a80cc4990b8940361ee90029fc734d45784fcd87de0c0c21c4fb58d063e8e3d688588227044c0434fa183c61afa7c2cf971eff018413e804a820b04140434f7d8e3e2bc27b8c0b502c13d9e45085a912e53d7e2f285c49eb72f344504f59928627f44254d399a7232727abcaf10f1e2bda761c2c5079538ee2c18e3b0b1139d612f87169cb3385c4b94e3b8ba6036a717c2f108562a5270ccfaf103537ce57f821b15a137a6314861f033605e26d5cb030ece2bfa6d4c0d7126d361e06081789ad7018442e8d2b10b1359e03080131ad1358e3dc88609ac32bc43c68aee9abf13d426b4d5b821a171a6acc25306e135460d1840c9a8b0e641e9820304c1350617a87b89a7f018400a8017002626ba696c4bd097e13e42434d2b83a22ea268fc049050d34761798a949a1f045c2e34a9580c22a525fbc26317ed28c61988a308f6f01840cb80728f6b1ed404887b680ab175c02a47d1804e1f4267cc03b1f4513ae19b84ea99e30c647be4ce5871a3d6a65fca371ce932a6363901a993f174c7e64c9b86fa396264cc7751ecd32562ea8fa88a1f112c2874c7d8fe231f2648c7ab1f412f5636f8cbe974720446c34b9d8bb63d5a5c8c32d1f092e3e23284b6956b12f428f84c09563018400a8013002e2602556c52b0e292aa660e89ee805b030401649ef80c2004c00b801513dd2a960e9837895432b7c12b8b409533018464a4a95802a33c2469c8d312d92a462328702951b1b4c72d4a8987aa03241ae4a85a01a16ca525c019045e2dfa508c3330fed27e6196842306e12776192810f07260dd24e5c01901e525be1928b7f17320064809493787c62832480c0ef073a0d7a46bc3e310391f4e4ed8743987e2de2373c8110fed08ee0fe823a894b0fec41c43458aca0d121d7c24f06e10b4600c80f6816310ec22082d1060d029600d80f2814334f4421409f855a0acc2204085864a3dfa041c80d1aa90206144828703f608fa030c061152a02c40408aad1ac62a8443a8aa9094a40b2040c061152a17bc04180a1014a1ae4373808501022ad41d78695013e12746af8aa4813f018454a85ef014a027c25f46e7814a018454a85ef013e1304058886d1552018454a84830e851b260c5843a894b018454a842f8be2320a17fc6350c662e12058c061152a17bc6ad408380c2339454a4065908a06ec2d8406180ca17ec030406787e2018e31c881e80c3019c55a82ff155a12940328571014a028404f808300c601844b78a99085e1ae433086c9016221142078415021e0e4c548814f081a0cb46c880f71aa20f22058c4a5156201940338ab505fe2ab44b7842f0102020c04283af153a18bc36489ff13fa31d461f80b1192e2a9439488d68d9325bc54c85710142027c0ab8d1f02a910c6232858885ff01942fe857105fe0e8440242ff8736028404f806102ae055405c80f6829b0e842ff40b180ca02c454c85d10ffa0e2c64f40b180ca029404f85e71201028e17f8da8812b0dcc717837680cf019c4358aad10da2aa403287250e62327c552406780ca17ec6ad4065950a01940338c9880cb12945588065012a2ad44ed8c3f0146198405280a10161047e373846e8147276c61f8095156a01942528ab1014a028405180b18d7a18ac058880f1ac22172051c935187e025455a84a51562020c04080850cf240ac54e8f2d200605641ea8c61205d025603280a50146028404a8aa9029a1af4330811f10821e2c3ef411f8d9202940508065029a1af43308d5b0a962a142e989ff12ce092c63a85b10b5a12242fc854b150a174c052809f155a1ff408f8c910b0d053603289f9012a2aa42528ab1029a272c556414d8c56359a04ac4a515621b24032854b150a174c05280a1012a28440338aad1936276c4ec8c11187e2f340298b83071a34340a686610d7a18ac218881b103e2a943b483f1170a32a20a6c14d108216b43c5879309121c5455244318e0a053431587d313b9019e5ea806580ca2ab443a8aa910d62ad40408083010a12945588b8f0c6e18e4364854b150a174c2188937154a33e45448a4b1dce035c1f68a8d16f227c44f989eb124a092c4e28bcd05c20d3c5c1821700cd2a362528ab110ea3502525c065155a264e1ca850a926f01945568875155222743938a88913b) (ReplayFast.packedGroup 6 0x19762ae8cdf163a3eb42ae87ed204e1de40da865d0dca2ba46cd8ed28dcb157466f8b1d204e1b1c3bd803115f6158c2b089c70a920c64841872f0dca2b546248dc48dcb2bec1eb83190fea15243f8820d05160a746c682ed21162c9c20a86e512620ee2845c7ed0b35409e3298e0f8fda2872372c925063232e437288de9b8b083c1148cb915d1337e2ae85630ac2271c3f68b63045a317466f88331b8a21cc5904dc58aba158c2b089c716c6337c3928e43163d337e115877319a72b543988b2094ab1c9458f45959b1a1c5a2c9c7ed0b1b1ecc42d42a7854e10042018dc4854f1fd43f683612126164c61b883880631fe42ae855f16362a5c5318a2b1c1e276c4ec8c3f179a0a9c58e859500622c9c2c683d514aa103c4218c4f108a3ec43358b25103a207c27786350eca409a52ac7f91c1e276c4ec8bcd0aba0a9c58e8595006216341ea8c3f0ac615844e387f50fda1fc4845855d054e2c742ca855f0ac615844e387f50fda334c1e9817b039629543f88a1499a71fc466f458d8aba2c9c2b18561138e157c3fa87ed0fe2163466983cb19bf07f414b8cde99a7103c421878b211a0f440e6817a8b1b157459385630ac2271c3fa87ed0fe201b4669840f108621143c58661207642341e881cd032a16340fd822b045e424484ac41f002942462ae85630fea150435c85f302320e941ba458d8fea1fc410682f10b1a0052846c20317c24232669c55d0ac615844e387f50fda1fc41e583cd040a0a640fe819b02ce065400a858d0a5e334a2c6c5410b19334e330852b10821c743cc8b1e8b1b1fc435c858d0dfd00c62ca855d054e2c742b18561138e157c3fa87ed0062334c848807308460f2c1e6829902ce00543d6868310c1424e3fa80f106c1334e21183d50aba0a9c58e85950062383c4ed8c3f0ac615844e387f50fda1fc4669908b87fe066459283d3103a07f43a986fc99a7271c3c1807317bf08b437e40318aba158c2b089c70abe1fd43f687f100de01c466f81fb03fa108c1bc803107a516562ae82a7163a383c4ed8c3f0ac615844e387f11642334c592908b17be1d4c40e83d50b2a1bfa848c06d052e0f2c1e8842702f516563a9855d164a1fd42ca836116f22ba25efc5630aba15844e382a7163a2c8484587f117bd422e115873115a9401e0e5837899a7334c2ae82a7200e2c72840c7ed0fe21c042428591107241ee1ff83fd00e5401e3f688670ca6383641b883307fe30da5b1c7f116c5334e2ae8b21054e2c7470789d9179a276c61f85630ac2271c3f88b270f1e210c8408cd29b9313145c34dc58fe201cc61b8dc499a7103c2ae855f0ac615844e387f50fda1fc41e583d307aa06640bd81cb08662c9461b907b090a1c0452ac1fb06f10a9e2ae8fad0aba334c593855f1636295470789d9179a276c4d98c3f152e298c51585630fea1fb47d88b25198a0f541e883cb039a103c0bd8843189e21140bf866b0d8e1d7464e87a10c66180c456874f054e32ca669c55d14aa1fd46698b250abe158c3f6842307960f4c1ff8e0d10ce2172669ca551c1e276c61f855d0ac615844e38cd316421d9c40e83d51721334e3fa87ed19a61eb43d7875d002a20742138dc899a71fd43f68cc507aa0f441e581cd084a21b4803801494ab383c4ed89b30aba158c2b089c70fda0a2c14c86c721162c9c52a8b250eba1d243c58fad10da334c42c84270d0600527d6c72b164129562ae908b164e158c2b089c7052e0a2c70789db136631747d68b2114aa2eca7d6c8651f5929562ae85630ac2271c8458b2704061fd43f6878b21222b5421189f910c20de41cb8a54a1231574211878b19a62194847c72d1641422e70789db1366422c3f8878b0aba158c2b089c704061e64846c717163d422e2ae86c705162ecc3a48b210eba2c947d8c8731f6142263638cc50eba354a841c55d210e2c7c2b18561138e1fc40fd825115aa1cbc5b18b1c9c1f15748438b1f0ac615844e387f104ba33b438b8da10aba158c2b089c7210e2c7c67687f104ba1c5c2968e0f0abe1fd43f68dad21061ff484481fd07960f4c0cc8030a113173c3fa87f1041a363414b8d670f76074c0e2854720761ae2843c55d0ac615844e387f10e521c8456a8b1d210b08ac5b150838aba158c2b089c70fea1fb43f88dad04ba33b438b87a7176a2c840e5872b07a62c74840c1fd16c541fe3f687f10f622184295871c9c1f1574707838115d1383e1bd855d0ac615844e387f520fe0dd470780ef20de41f283fc24f20fb0e2c56a4f4f90e6194c7a74a038566280a83dc17b00e607341fe829707952fb65f688a0a0f31fc47a35077a0ee2b643948b34a0ef1c843978ada9f8f2cec3978ae080c301847e3439f80c20e7a7eec0611fb94006030900094f3018453c4fb180c23ec27d6c0611f593f9e0308fe6801b01840064d9b80c2366a6c9c0611b2535a60308d68986f018461b490d80c224325fcc06117f133f60308cfc933301844cc4cdf80c2337a00ac0610029004e0308012802f018400b4e1380c2384a62ec06118b91e0e03087829b4301846d04bb780c22eda6b9c0611ae529260308a489483018452041b580c206d2327c0610c9d2ed60308bb4942b018450a404b80c2012a5d4c061175101ce03080729f9f152c7e78fe0a0eb1ea4839c49b0e3541c60308a950026005c00a80430e35))))) (q (q (q (ReplayFast.packedGroup 6 0xe5c16551918f66095438e518f8b92045453e518d8a5235d28c5c1150b9146261f183bea30f172405c8a7ca30b187c8be8626a307447c1b051818fea0de41b883931d1d45fe312817903861ae28bec1cf223d45ee20a8afea2f310545805177882a2c1a64ecc9d22b939463c78e50a2eb13fc31f8486a2e71b1c58e51718d12446a8acc32722b145be19387f6a2db1914039516b962e152c5925169834a069c1b051678722281a8b2c2f510b1458e2eb85d1157d45861c98a06a2bf07440e680870662031a8aecbfb15fd431e17a90c6a2b71efc047842ca2b33fb41b0515787fa0ffc8aac48100e5454e00985272043204c2b69020a2a32c148a7cb4d168e3c7c579514d8eae4472875c31921d527be3dd89eea2972c14893cb4f224e2b7a5fbcbf7160d45265828b4715e60c643ab90eaa28f2c043c98b02a28b2c1c5a88bf795c22fdc57a4a17864a2e641ba40238046285a8a1c7571695346618c8d18a2832c545828b2316822bcc18c854b1c5b1b347168be0a27f2c645848af7159a2d3c672c31919c937ce6f98ae4a27b2c0c49b8af08597030408c423d847a0b2a89dc013003d44e6346861f226f15ac2b6808aa23f02ec88f513594ca2072899cb0715ea2754570513180de01c4205512f87da2bb2891c7eb224544ae532912b167544b614c820ca2571d545a451298e5e2b52893cbf715e544960ea81cd0c4318843f68624a2471fbc1064c4988563122890c08f012210b288fc19702f1233618c88cc81ef054c0aa819d01ed4476589854b1641446e2b285c4a2332bec2a58af8a22f203c3468624a22b1e6459a511390da1ada71cc6c71c71444656e8b370e5e2d1a887c6df0fed44360188b58a2170dec1ba5109937a3f244c14a5d94ba25f2883c1d103960f4a882cb430c5e2caa5cac56d1729430e00a90c289f313e427f86c09e4710043bd88349dff157c7918efe89e311cc25d84f108c530a62a38c28a207151c35e51018bde377a87fc3211a2d43f63f9835ea1f71b5c5b450f98dae1c5a71ec15b1c7943de24e871aa1e71a4c87950f599ea0ed434986911acd43ce3488a94a1e31b5c55450ef86620cbc1a850cb88561a144304ddf8dae40d215dc1cf065a0f4c6ef82bb05352f56349869121de097c5ea87f3065e434c38e4bd584be0de486585c317a943be198801304be40ca876c04106f143ae1f188d711a20eea874c32f010d439e0648f54a1cb043c2f38db90b96376442c842b1751438e48f87390c21166e40487af0b35438623a8598a033177480c50df84a60de286ec4290856005a079c59f148a03ca86dc25306ed435e1cb90d6a1b31a0c27350738f6241ca86bc42b21ab042c1bb50d38942010a868c117212d432e62c83792066425c85190cb007d31662158c58a19f0fb421d50c58946368420f842120e1430686090c4a19b1b5c5b250cb89421c72864c3b5022a428a863c2e70fb943160ea852f05ea430e0098017132d430629781d505ea005285fc1150ad2173285ecd6706e942ee3d487ab1acd42e63ef87d705860c3a85bc8f1114942d662090029c271a4c08b842b011a36b43898e130b9a15a404350b38f061f6a80ad01513ed42c619283911b5d380612e86df002a1ec470050af833e079a856c3d506b9271e00b8013002a271a855c73115b536ce4078db29ad31ebc3d68d68a153012c25f4db59ace10a408a8d1d04b2218401f87ed1b690c461438285057e0c42853c32507223562852c073090a1662851c6df0dba00fa850c71704be2aa284fc25f085240b43f5871ca13b17cc81d859ca13708bc1af509998822fea84bc7b10f66359a709ce130ace1732849c42310222182848c54b1a253b2e3d08ecaa11b2e8c42d87ad1acd422e075835ca10f095c1ba50838bae329a813c62f0c2d3bc61f6893d13e227fc7fb843b16f2325c1568f7503163bc27fcc3ed127a27c421d8c9703b23fe27d6c439191b32341a34f5d87360e6402546f78ca6202437b4f439012219c6ec4dc587220c947ee43e794920f9c6e24d958bea3652730c3d507ae31845804dc5906a20cc32d8d9a99bf078c215810b03ad29a611586fe8b2720dc41983e78ef2366a018c55d0b262c9c0188afb0fe2421c8418b1f0e2e1e2c1f3865d9eb627aa1f3c55d0cba2c940188afb07ce29a458e43e78aba421c58f87f10ac21974592803115f6158c4e38e4309061d4c37f88d7045e2ba217fc9db13b230fc5e68f5d05fe0f9c3ca8f6487cf10747a18e61115a0f9a17fc9d9179a3d744ed8c3f1e862114627866b115a2dc417f83e68b2715742c9886d164215742b18561138e1cac3988b1d15aa2d8e1158b628dcb074c0ea8dac8b27157432e8b2500622bec2b18561138e1b9466f8dc50b262c826e2c55d0fe2421c841892d163d337e2ae85630ac2271c3fa87f120760b1c15e908304191b962ae865d164a00c457d83dd0abe2c6c2b18561138e07a454b8a6314561524372862b103e27ac48f8cdf0cc21a0c34286130c2200540ae815f099613341668b7299bf15742b18561138e1fb442e885905ea10ac00a87ad0f6228a652a8b208dcb1fb42c98b210dca217442c82f50f5a10ac00a46e58d061a1400a87af10b60b9c514459387ba1fb421989f118ea1b943418685002a31242c98a54989310a400a46e590ba216417a842b002a1ec429190450d6d) (q (ReplayFast.packedGroup 6 0x13ec3f0462595da1cb4567451d8332067c6bc86250a3a1af294bc11520252f065e08582a35b202c438864319d620cc6cd84f709fa46b494b40f79ace004c07b51cf93d6208a8c2d2d123a2473c8c28b3ca5a346d45a551cf8e3e473a967cb370f262cf294ad2951595296636d8a58a1fb08dc87e90490e014b362af863f0be21662965c0152275292e1948a4aa59344ac7b352c7a33a275a962c2bf05820d824bec01312f947468e88b02a5873cec57b52c1a22a2cf295fc5d1162533f62af864919f9350640788591a822172326c77d0c9a20ca6a0c4f51a8140fe30f903f0c51493e18f924ea4cf0c643f488dd123a26dc68c8a6d02b2499a95ec93107754a36865928d10c13a5674a8b22a5771dfc1168700a5732cfc88e904315e1447e88f8628a56f30dc41c8701058a101295ac23522cd4ace40788670c863f547db92b50ada33ac42e8a352566350295ac64310ce33f2959c5290c414ac60cc8072a55f3b9c65c90389fab190c4338fd519f94ab618c8e24a5570e4c08c52a98a5a14a4231808aa54f2c0458192a58eae29b2951c22b04194a860f286b8a0871b3493444f5901e14b482143b381820ecc31484f50c454a7e2618a6ca53b12648b84a6d8d9a29b2902d205103533de0ca8cf6a503217417a9280a537045c6b3529992e62c0a94bc06f0a0633da94acb17164a3e5457a52938332102a948c4f50c5148f6436923ca51f203c2158429243a3b32946c4291d994236196908ca5170e144f35289962e1744592523d8cf248f2846c423211a41524bec015002e25f2943c2f924bd4a163d792838852216a940c42b1a7d49fe4b98afe98e7058c6398306a4fb2fec4ae527b821200fa66cccd917c1391e2a58e46a4f33be477f4d278cc2349a93bcae5070e2aea723ce371c8d49d61c08aeea4e717ec1ce80eb03ca37ba938cb0f0bae2b0a31ec05f131e18f2937c38115713a1e5a48e87160d49b60ce819f06b949ae38f8b129ae735cc41950ff9cf643fc43d51e38666478a176c2ed079949a618c8d16a4cf130c3104cf78c3e33dc3124fe5901619245248833036a35cc0cc8eff1fc9499600c80f4a4c7345419a87f6a4c3157c2cc525f87ae0e0421c525d95f60c6457443af865e0eba92dce1515c9332e2c5858301b2332a92cc3f704620c9c1ad41eb83d6092292bc08b09ad49560d28072972b0cd45ca525393e23bc46a4c4171a914946210841f1d99493e1908cf8a49b026404d843e9da3004c768524b9b3620e2364c9e5112e276c61f83f10d92207a271c30109c54926276881a80c70fd4031520f8abe17bc907423b857208ea6a4c0671a910bde40982f69d4718e4751881ea48f1444222524590e620ea921c1c3032a079a920c5470bc61ada91fcf8f0ea148f631f8fa4a477045424a8042a473371489891a4a46f0e2c1c68ab6a46b1e64580523398361b648ce523191422be2917c08f0cf635e2916c9b7140128763b98643143948ae083803ea453394445041b3837a06ca913c3e306320ee2912c385071e2ae20d9c1b30261488e0ee8b86a443157c31f901ea43f15949048ce89cab3944421444d8e9a1d2422686cd099e2a8c72a520d82de103289cd20d227148763468fa2a4371eb442f521987fa193a90bc4c30ea14256210909485ef0ccc1e982f702ea005290acc3f23b9225644a8842a40b48143a352138ad6188c30f816f09a601ca902c62b0986187a5cac177172a3e448b650eda40a43b2908c16f240d2dd65ba808a9d9b004c766516d8c8245b2761cec30471483e31f8598a41342fc904520d89aa022a905c4d5002d482690285cc9a37346c1e882ed0535481e162840ca40b1b6436d803ea40715ac00b81750c5148061f68af2a3ff204c3fa861b1f2147f66ec86ab22e10e867f68327074147ee40f83ed1fc547be8ac8327057247ba8fcc3dd161147de199829707a547d629787baa3e719dc33d8016a3e31fbc1c8835ca30728d48c151b9a37221028f7cfed079547b61868072a3d7148429787dca3d305d41e951e786661b7c89691e584b600528f1c2970419354e3ab8d5308654786044808b010e27ba8efcb3f23bb0fb42194315862a096417b51db802a096489651d982ea19ec31051d79622174458f512da25a0052889c679222547568d78118a3a70224045808714b9474638f8afea39f13ac57651cd84be0dc28c2c72315c53bd62af91851dea3bfa8e5c08f223d275659a8adb13aa2bba503c325072a281c3fb820113ad0e861b0835b074203d26a5c80f10d6352a70bce1717f54726582865d8cba2fea88dc6752235471e40f83dd192e2b928e2c3dd07da2b928e1c32b133547060858d66a37f206c3ab8bfb160546f62b286750c3d43be87787f6826f0dc409b8378a03f17cc80f51b9a37221128ddca951ace0dda8dcc79922f146de2b691a2a36b2c0c2758af0a367030401f51af83a646ba8d8cb0916a2450c4b951af83961882757ceaf163146b633d862103861af28d5c0ed213946a61c08af6a34f40e470a90c2a34b0c941c8835aa3471fd41bc8a95233e01028d0d16316462c542e98ac8a2c7458c58585d51579467e3fa825906f1467605c803ea337097c17b517f8cf645fa52ec0131562005452e5199849a08328cbcb25162e2bd46288acaa32b089c106519382e6021a874c33121d10b2e129837106f2) (ReplayFast.packedGroup 6 0xf4296cc06f25b10e8637e86ff0a020e8496cc06d0f0d4b5e03682371429493e3ba887ea4330c9c7f6900106ba08dc0758072a42b487469f4d89952a359c6c451c39f220a6a8a1c68f084e2172412cc3f10491936326907a9a2b345478650db902620cc90c88349a8b0cb41b98d4506f13d8e7b1899315c93d8e4c98aef0d9a052433c8af70cf619dc77382cd15d22bbc3308ae70a962a2c50f925b13fe3f0c55c85d30496237c2d68b83249d39e611a86ff1fce414423b91c28a9f0e8c7b18679160a2c54591854b1682198436692d7169d12c61cb90da87473d8c2a783a30d9a2c021d1c7e50cf2198473c887119d60f5425886cd16222d1470a84eb13fe249464983a3158939e633c86610d9a2d145a191791cb221144fe892f0aa31cfc913454f9ec619e4330854f16222c7c58092d91689153e7b186790cee19ec330854f20722c247de8b070aa22c0c3c98841242a27f22a8cb0725ce1d4c5bc89eb179a46e22a7cfbd1ec619e433b867b0cc20c643008e7922862a5c5938a2b14c62c9470b841507ae18dc31c8e1513fe27f449288df187e24bc2a8854f0af20aa41dc834d114a07b444051a799262b328a1c54b06324b6c68b894313d627f44b991a70ea64b9c96b9142a5cf21d45b5c54716d539e618c8a93144e2c6458b83d71c2e105472c8e1509de27f461f892f1cf112c62588e38a5cb1c8c56e52e39f2a2b32970c013002e00544de52db964a4b645a844b190de12c43ff5113936e23727b1c14916821b348898149160a0c645918b150a963d8c59c8a1d25b54b7e4fe88a0a5b72d1c5828b410f1a4acc46f8b4f24cf27fc4504f63a22605245828b23162a152c7b18b470c862c145a087552566499c20a8b4e9ec7190c1eb83190a9621cc68b89210a8e324c7b186b6a22705245a086cd22254aee2fd85471bf54a5e1be8220a51f203c947885ca227052458a8b05169a0c64591854b1a2e27ac8ee9112a283104c68c511382922c1458a8b23066e444c5a784152281444e5a383d70a960c6468b89eb17f618ac4908c931592151c2fd9112a4c303642c24db5822e36d291dc01924752f562148bd48577075415d52139026484a84fc813172941063d9909ea04f15348135033901e410205bc31d016d3c8e19890328b2721cc7918bb70b25312e28c8c4a9ea302747a8517fa3b245fa7bac09b1ee9491e2f88c1285bb123c16e523b86624a5a68dc3271a350b2e04682ca94bb005c52e4bd58f662f5215dc08d05753e361938f8ca11b20448464b75a26e2dd28fec80f23f9480e4099202a3df01c48f74ef58b2e3bd28dbc56b236d476e19791daa25b0ccc89650418d124102834c42320d124de18c8936816f154405b521d901e487289cc80f227148263f89208a3130c648c45153a2a6301266fc68519bd33be36f8ceea033157480c50e58cfe4392829c50320a540c636d9030a1831b6c95d4fd58cf23f52324c64924c11936405864c943b202c50e44df89be491a84dc3292135129640684a4888b137c2224c998dae326242bc8572181261e19389869d1f16fc7474061859201828d6c09901361102188c3af049e10a4188499990821c247e7464f8ee620ca28ec82d1bc2366a202c5e90b8e48ec2e24149829221c40a4880b0c8646b467588330592366428e8404896321bc40589990ee620cc32782c1058a1f842588702a3a30d2493489209b530f5c4efd2691242324a0a4c1490bca20141ca81490bca20141bd87ff10ea277c2f68399228a36a496891d116024a9e3938ad0a3a313ac96d4da995ee2c2418c8b1915ee2c2456691431b51453627b86fa999f08d48d245578aae333a7f3c22f1fcd2e3e2448b8ea08713fc37d4e879a62322c7ca4149932605245a18b17160e2bd418c83d71ed23f0c5658c9312422f349148e8716a105264c981490dc618047b492291f8647448218abb15f244645848ae507da4532628c0d70ba6259c4928c5119ae0d3a8a6c5d3160610cc4f889f313d6259c4db82e118a22ee49535043a4523da496792db20864474757914d0f1a3d9a821c319259e410c7288f8511414b6e5788af71ac249aa967cb45167e39449355043a362410c4f5526b8eae3d9a8e8cb0b15f628ac54b8a6315d22c9c55f9185882a4b6a7fcc2bf0fc13e1671289fc9d6349a44f54cd7841e3ac2516ca2d13e127562159038829327540a485650bca171c59d8b4319ae1c7c5a44cd790ea151c7c288068293275458b8b250a962d0c59d86c5160e48a45a881491d0e27f471b85f918062bd20a4c8750bf2201c0a48cd693bf15942f285c71ebe203c4358d6a93ab49ac4ea85f9166a2bfc7b489df10d62cf49678a651ecd277e57f83dd1ed22cd4403837b18b60e648c289df15da2b646a583191e4a103c4928ff893ab3da44ea91d1160148a64358fba93ab17e47b492df167e1d9c1ee881d13e227ac4928bcd13aa21ac9148b44a5b70f7418c92da93ab201c647839913a94b7e2fc8f690ffe21ac8c28804a4d73da48bad26b16213e160a486bf0d6e06840e281e6829321d42a38c290d6e052426084bf08a245d266bc8750a8e1afc35b81a103ce023c0468f8519ad39e61548e7907754b767ae84c0a30b0e541cc9184a4d749ac58752db86fe035c798cf311de14b662a592d79c2a4b5671b89fca5a70ba43df40f58176065c07a44fb8a06))) (q (q (ReplayFast.packedGroup 6 0xe7482851ff885212c2344c689101e024425190bf23fd4bf636b84f31aea1bec96c9306a5f32d24979c72b16754b8e36e86df010d49fe00c8407047932a68958c3f136632a45d8927e99532d246548b3a99fb219c67e5133991230fc64e913316754a4659c875d1699495e12a90f8a45b1ec48495211892e12da81fd03f09ae357c0378d86a417095438d510f8852163214fc32f221d08f614f823ca3ff37a4905914d24ad45fe0168378a04310a44304f1b9e36021a4c0c6c30d9a3c344c04e0586fa2ada606c5f518191a36407868d190134f66958dae98cf13cc22c864c97e71d4c37d912a955b125c528461d884a40b21d1c27b1a96204c0a4867910d632041d1427b9026052413d861d0dba1b7c556817503aa27ba5e5c25f0e35115e36b87f1093a17a422b85c9100a04fc0254aad829209ec30e869f155a19dc36b86df0dba1fcc40985f90ffe20144388bcb0e1a010c838817720420bb474284d709820e7c7024bcb897e12dc01e8409204127be0468087066a3d824e8cc6700291b9669e88408c3b09ec0a4861d1002274463386e500292746409814904f6187415d880123e6274402080131a0e2fca4e8c801002e1eac86d88750d3e1f7a30ec27b102605244e889ef0666443c30e917f011a07543dd8bcaa3872c8488e85aca2ff005414c91f307a53d868e183d293df05244e8827b0cf647cc32689ef1a0e2fcc7b050db85d20b9438b469f8d3e1a943ff4d0785d60bbc38b4aad8d2e341a4e8c14904f620062978aac84f73da40a4827b0dbe1b743f8880113a2301604480870f7641c2400c14904f61b7c36e87f11026022c0bb8b95180a18a429485250e360d9c40086ab100936368ff916c84f736340a4827b04ba36926c6c813245a09ea2f6cb4b15c61cb459e434393421bd41a188de87432c649718b2684f73da494883331026052413d83a123ce02340ba87bb07a2080c38b43a1866607ec0fe871723d20f2a13dc14925223d7c2fc88050032436c40983a104f63fb41fc8353073e19042a191e722fe35d4260427b803209ec97985ed23cd09ee19982510e2e1eec1748d8d23d209ec90843a18bf2007400c90db02920e8498986fd0df608b490384a722da067c35c5291829248347af89d11ec13a867508b3c93a3204c0bb89d1180938160378e04a4c70a5c1e8522da26e35524e8d29113a148362b5856d008147ce3268a9917521c5a8f4c2f50f7547863c787550d8e46de3a3922d1085010602080430e314536294852519dd43b600b801525f93d8e048808f0ad6482c30f4f5f8e321c5417987ba9797204c38b825b040647a4838464d8e32347438a43a18dae0e8411791e08bdb3c9c04687ba89e714a4292871485ef18846bc84f32299052617b86790292108c6a543a3884e10946c442f7874619d40a485e517960bdc60685ec85ef0e8c33a814921b6204c2b285e50b8e3d7c3268499092a1ed4931804306661fdc1058207220e359c20f833310260bdc1e583d305824832326c8130aca19d4508840487471fe432683a31ec52fce4098bf28c9b17e45e4864ca13f2cfc52ec6cd0e9119364c9864c8dc34be459d464d9f8629742fc8c830c9a107c210840f1a2a1b845a28b4b0e4e2b8a370c04b1caa27f461f909f103618ac8a986e10cee14f425f86b90a4a490c31046e1802e1b8284fc9fd187e27fc4b3902b1a8a14f426084650eae2c4c5908f4d158d351600b80150026477400f4d1596862d243938ae08dc32ac400a8ed10e4e007a326c64d102617e464186e1011a3f0c0258d451a2a04626a2c08d012217e440991b71aaa117422b4a5d902617e44388643106e0ffc83d85431f0d1b862fc8c83065a204c7e186e125fe297433b853d213e04646a2837902de490c1308205081a1ae410391ff1aa91b8640990db0cee19ec8f9930b002a1b846aa464d8bf23f0c44e804b0ffe1934048808d1f2e1a94984464d9f86193440992ff21da2e5433b8012a1db193497f88130bf243b408c8d45236e490c30d861d0a7a1ae297fc67b25fd4c5e36c86db0111477e8ef8aeea62b1b6436d808aa6274b649774b7596ea11dc0454bf3866a2fca326c6430c994c4618782b7261f0b041e5530d858e08fa908c08d0122204c1778d1d07a60f2c9088282a427301414c829524260222985ce8f236d4c26409909f21da04648db464d902621c43268836a60f4c0437d84f700e54c165628ac70e3e2b0a876ca11065a355436c90eca607330c21d53018dfe0b1c37d52ff82ea204c196842107a63e4484f83cd22da484c0438203245e0214037840ca1b7204c438864319d6436c1ff907b09fa2e7c35e86b723b217f40f352eba5d62cda85eca9521793df65778f7d15d92e1e5198a6b153e2e1a281c5030f0d4bf6021803f0b9909061208d8ca5b710b48dd523b8616094c1434a118db62842176c2ed07a125be3f087d705d20c3a2f6c56510260c9c3fb85ed072a48ec4b7820125da1b64503823b01ea4b6a626cc4d17a14bee2f48c82989b2a646264d5f8c52357c31152f996921cb45704457897a115c6964d59865a107c6ac52f79072141483d52f584661bf2979c2c504814bc620f8421152a0dd2977c2c9081928260878a088bdb0cb42f6810f07363974343909520254bb601f804106e9450e4099142a5d72cd43938ad8a5d3108c1d752db86b2) (ReplayFast.packedGroup 6 0x48b2675c8170ffa307c4ed80c9187e34d440d881f22560fb4578823722b128d63fe89db187e32b460f881f15e203241ea8a1885ef21b405b8679101e0bdc3dc93611b110bde0bc80b71b1205d417b8cdf22c50bde05b874b1b12203c40b8679084e2e54971817510da0cb46308d5507a63d841ea8d8d04060bdc4fc912b06f627b250ec1750cf2203c2198d3507aa18ac9aa87f50c451d2e05b874b143a28d4347921526f928d633c880f0d1a4a0442c4a1da04202dc33c8a3519d64acc3518a1d15621c844be4ceba04202dc6c483c38cf2203c42e86431faa14a488b83c319d528d68108643016e19e4407868d1bd2004c6758a350c422e7c6bc50218cf2203c42e8643039a44945cf922e9bd33f5405b91428e9721b4433874b26f936ce40786790846424c294852d23fa46f23a5c74b10ce2c1c4368b491b66214c6f4831915ea42c46544de982f22c5c5a492f91bd232a27fec22f0df937a69ae90b115964d0c57a4db396924be49ad8ca98e622b823a5c0b710ce05e458b886d0cf2203c2119093065a2e543c587b11a7e05d489a92e319be0f4c8b68acb05160bdc3108d2522564c8c26189db13661d2a30ec67910ce21b440782f725fa363431440b7901e19e405b842910b911668b28dd8884b1ecc42c40b7811a19e4407886d10ce02dc2b28459169a2d1c3ab8425160a25cc4f989b70852408481682f316823c8c53684c31bd1109605b8d8310ce11645a6886d168e1d5c0bc8b150cf2203c212861d195205bc6d98b4113e227cc092832d0f161b344b38925136e2b2481e87270e8e0f5456f84c3214e46f4989920715e618ac64980d70fce16245488b529b07159433c880f0c464ca435585c499534d3421983272401116605b856502f2219c436808d0cf2203c0928429204240b43c582f31e46360c81f8de908b2130c9be8ca916262c0c5638b5307ba487c5788df186323f22654d37d0cf215942e2880f208a276c61f89b31952487c95291de9b0710a405b880f0cf240841798f2305de40b4092856502f2219c436832d172227e41ea837b26fa37c45898aa714762b1c69285d71ffa276c5a9875d0ec61d9461f8c89262e019c67488a515e20e944788d829be321b443380b70cf2203c214902d20420bcc4fc837b065a4df47918df09b073f2406b8d82a2e30c6c110834e9be31d5c7fe85cf22e21254392873100862d4c8188ada9b031c945a14bd3891237c21d9c3dd15c902de0bc886710da360405b92ab0766153c57943b382f24df4189867902f22c4c5908b0315e217441d98bd286271d5c3928b11163e174418952ab901e19e481082f3085202340489350816f203c33c902105e60bbc2148d8110ce21b4046832d172a2e444fc837907a64aac1ea837b01f205640b782cb081a0a8405b931f96822d1c5c0c72715bd02de9be8a2902f22d6c2e8854b1fc23fc44ed89e50076304461f8ba5263e477c05b848d187e4d34712881f00c62a9c18d8b80a6fb4dc45a14ffd8ffa276c61f867913da3ff440d534d8cf234d42198ffd8c560f547fe4d818cf24d32347c80f0d1e3602909c0131abe37a4009921309ad4dee47585b2a6f324bc68c4c599c263162819c7770fb51a26047856509461a242689032a6ef094449653758aca203c0e881cd26520d12876c01321d90c4e93a8312a307460c88b53738df64bf45c493010a0608bc906861ea6e31c945a4536f8a92250a9b6cac715ba038495a536b8856437400992eca6d3038498a53678dbe275a9b1cc8126c621729b2c2350e054d564078175084e0f328a1d14326a94d8e21592e0a69f1ee49a75361884e21829afc013152a4aaa89dc42b1892437489d4ef787ae0c64208828f1dee392298dc32526354d76866825726b6435c5da535b84ae43e28ddc37b10c21ec48dd935b064a42c41b9810b156d4d6e70e935b15714c6e085931aa6b7095c86b4fc1807600dc7e08a62a6b30c7c87f5357a2223ae65268eb915bd4d563d88d88a07f0244407903f244202229a9ca15257308cc03943b3811a02440bc880f13b24ae48108429064a34741d95351864a0ece95583790ada0eca955c32506e24aac1bc534f901e21829a6c80f085240b29a5c3d91709344e3638d1288b315ac22c8de8a6933b9c60d8ed0a68f00dc6b8534592e62be27eccb15161e3f6458b534387ae3f222d7c54b0b5d4d0636b8e74a67f0c5c1bc523d96061b1c9344179a47a05e299ec2f908814cee0988a82a673093c1bc533784ae41ca994d3290c514cd614d8b90a6670124141527f861209341138280a44310a412c832f06f1483e1cb8049247546360248f96a0b31cbc56e4f0d80c2416267ec80f1e190c4e5a18aef13f62c0216dc42921bd05e62af880f0c7e19e42f782db1e9633f430f8781241e11fc8c68d75011e024429e85250d7212fc0ca81e700e648840248313212649fc0bc53318a7a149435c814309714cbe2558718a65b08cc140532b8dae4c02994c52508b2357a993cfb7039a2182909c06f09a6021c0bc4fd1845e3f427fec80f24263ff289ac80f084e05d47c84bad8e8e2eb489a532593662972991c6c716754c86578872b15d94c7e578843315e9155e2ab8942a63b0b8c3ed531b87260dca98ccb3f158a0f743ab838d13d94c2e1f689eca6130c34118828897bf1b6c5ef42c7861a0a2416387daa5ff)) (q (ReplayFast.packedGroup 6 0xbdc0b980b70f820f0c5a6875702f21a345a08507162a2aac51f8679101e1804591854b068a2164582854f076625cc67b8af3062e27c44f9862b22da259c4db872714da2b7c38f839104622ee4691835e87871a3433c83c3256502de0b982f7101e21b44338b47169a1d5c05b8db3160a1a244b98b41253a27cc35589b7253e46f205bc2f710da2d1c29a8b4117020bdc0bc817310da2d1c4338b4d0a6a2d043ab808f0cf2203c05b89f3136e29b4261874b0a9e2bcc38f8391167239e495a87f1223d1d2e17b8a3f155605e458a817310da2d1c4338b4d164614d45a083b30eae1e3405b89f3136e297414583170cf2203c2118b950e3e2ce482d8b75049e4a8a05bc2f710ce2d344368b470eae05cc04780b723ba34d44b98af30c562c141c8915325d244e21d9c78d0d9a152c3ab85071c4a237c70c89c1136a27c431c863714ba10cc4b983b31ea20fbc89b87c9196607a44838bba8a6b0bdc4338b4d10da2d1c3ab81730cf2203c3d88861081e108c58283dd12e627dc44b933715be0c14724843915e60dec3968b390dae33a47f3913689eb06b40c08f0082e70bdc05b8ecd0d1e02dc17b8ecd0cf2203c43684f51b064dd40b9932689eb0bdc43680b70cf2203c27a87b9251913d617b8867169a21b45a3875702f213d4582897313e627144f8892513d60f7458a8b230a9602dc76681ab155629dc51f8679101e4a343c5874b15be0c1439687c913020c6449292691d3a1b5429a498185ee2ce436b842b02f22c54591854b10ce2d344368b470cf2203c5798ce9263633f497e9373241a46842328dad171618ac8ea453586fa3a4454683491dee14d40688b728e9710ac12b90d721622b24579861d8632324a27ac17905ee2c54591854b09ea02dc17b8ecd084e21b433c934e89eb0bdc4338b4d016e3b344368b47143a27cc4db89f1101e19e42138b9502ea4174430878b0c3a2ce43638bb311be0a2c18b83d285ef19e440782f719ca26043a584f510b11d2e17b89810d1a1d2c58f921d08991d2e672867905ee2604346874b02f2203c42c921d0a4614b46b186cd19ee18ac8b691bf13e2259c63a8d7906f62d6c2a585d10b06161446f8b530e4a1194064833d21fa2bc26bccfe116b533de2918529011e19e4407911719ee1af26b1cb1116022cfc2e883dd0eae4c6421989ed13e20e2c63a8adb208a37ea4c0c2f7016e19e440789810aca37649ba90ec946b19e44078017002a484a4c0cce505ee05e405b8679101e28d4347903925c2005c54a8d67002a271c558921313021fd41ba837b1f9e0c64773839119d71ca47684a3585ee02dc51a868f138d28d605b874b05ee33946758679101e217442c87a70ba21a3c89d90dd189228d4909837b0fea4daa675c80f0cf205e49b14ce585ee19e44078344998f1d8c3b288a4876719e44079204868b108c42e43139fc2295217bc2f7016e0c4c6c1856510da19e44078345264e43b42f1929c868b360c2b286790d1243b49ba8173839605cc1a28dad21a50c4e17b8d830aca02dc33c81751b6643b217bc2f710da1d2c1898afb16420f7421989f118ea29544368b2102f22c2c6928abf0e621cac56a935d16390c4e3a582f710da02dc33c880f06260ecc1c0838d07162bc456e8cc719ca2d4c1928add158e4db46c64ce5a276358a663d0b104ae41cc89d43b390da05e458985d116060f7488e8a3b14e62a9c40b883d0c023f844f689db13b21d4c89587630eca30fc644805317f6019c3158cb3116e0ecc2838f63198e2cfc3668e25091a4d62663c86d147629cc553817916262c0c3d88d7926b62bc45468adc87670f740bc911d147629cc5538b130cf2203c89d88610f721b5c1d98add151a2bc46ae935f19fa15ac98d80871b5a08bc8ea8d750e012a3618c92690692034454643b3a6ba42c45638ce515e10c4e17b886d02f21d2c40b80b7198e0ecc1bd838d071633ac18983250e4a2d4c5628adb256a4da48284ceb998e023c3d8872b266e43c456c43b3816e1d2c17b8cc70eae21b467585d11fc227b44ed83dd07da0ecc61f91bf0e5618ac57f8d790e4a2c026bcc08f101e1b5c674832519fa44dc117914d230533ae0bc87250e622c4499b8ad2998f19e40bc880f198e0dec675886d102e1ee418990cb064a42f2675c38b071a0e048dd8853085641c2663c179146a458c2e887250e621cac5888ad326ba2c3a51ac75713da0f541ee83ed07661cc43958ad1199e2bfa514c7691fb50bde6bc886d05ee28a443681790ba22d6a17bcd7910da0bdc514444d8e4a2c8217bcd7905ee21b433c880f089a28d41bd838107162bc456e842325d22e5489b808b16a61b648b74a359af221b42268b3f0d9a28ec5398aa702f21d2c17b850716b6152c04780b70cf220f430087fd1f9e276c4ec8317182230fc4d9805300ce33ac8a9913903d228d431b90930e421e2c6f48765114a32cc4a788b71ec612346634f63a3863fc40de86729bd327b484f83d505162e42675c62b0c8233ac8b64a35946a2d4a226c86d05ee35e40478679101e11341bd83810716108c1968373172a04643928b5316be2b6c6c6d31525fd11363a5875702f221b417b85071af22d6c33c880f0c021ff468689ed13b60f541f883ed182230fc4d98ba51a6a18ac31b8f63130e36343c5885307960a2c2264d8d8cf2424a6bcc2f70cf2) (ReplayFast.packedGroup 6 0x260a447c03d0eba34fa1f3c015002e004c44789bd0086359c5eb89c6807b00540098017007a007e5e7801e807b005400b8013111e26f469990c310121b8c01e8a9510ca0f9c524906b130e31741608282930f34cc8618017002a004c44789bd101221945248ce1036a067c2f78f4e911f34cc86180b7153a15342ef8ecd06a2098c1d98017002a004c0198d67152a36244ae82f718360e0401083d70ffa276c4f28c891286225c9578349055631f4068898686a334cc86180b7153a177c76683b3002e005400983511a7e40fc4ed8c3f111e26f43178d8924f9223e69990c3111e271c6b38c2286a334cc8618d890bbe103c69990c304c63b346b38017002a2a54009895d06ee0bdc1bc839700420f5c1a8488f84c60bdc69990c3002a005c009888f130736244ae488f9a66430c00b8015002600842ef8ecd111e26bc2078d67152a0f5c1bb8379072e0d461a89108911f34cc86180b7153a154c20782630bbe3b341d98017002a004c0198d67152a40fc4ed8c3f1912223c4ae83dd12e60ddc60d82f706f60e5c957802113060ac44a18f7318fa261e43c8ab0911f177c76683b3207e276c61f8d33218602dc54e8553081e005c00a80131022223c0108d451c4a21b46fc8ab0911f005c00a80131dce261c7b0817b00da0fe4447498b931613bc659863b056234226b2c3811de134ce69989d9179a35945f08e4b1561359600b80150026359c54a8d649da307740584d65881e10546b2895c9c9734cc4ec8bcd002a005c0098043152a328e651871a9a67177c76683b3207d334615b828298fb1b0c00a80170026010c54a8718979f177c7668015002e004c0218a950e561c944be8ab114fb1b5c38c45df9ace177c6268ee68bbf29f491490c30bbe21c469f80150026005c82d801f1ace2a5476884eb060a0df44ae832d06f21e3c207899b9086392c7fb45df8bbe271c91490c3002a004c00b905b003e359c54a8a7d1da2266c3c7839b13062f3c450895d065a30166688378979f0df400f830513fe28144b388971e2625741968379081e3fdc21c89af07aa203441b92470c563e544de4a7da4520e644cd48b382ba076c209866701fa4de44594847944a199469945df8bd2005400b80130086359c2e5867f002e004c00a8a7d2186416c00f878f0086359c2e586612346103c42380170026005453e8565153a359c2a48c7d0bbe26f482d83b3180a304c69f91d30c5e267a3e7cbcf1925177e2ef87cea0b7005400b8013008600f4822c5f91f31266e00b801500264bb419692da92ef1bdc32982c912b521ae329859c8f9f157453e43b38b9e005400b8013008600f43e78ab110d63b3439283b290d71f3c55885cf002a005c009886b003e1c9c641897690d7173c82247cf8b9e005400b8013008600f454a871b20b6266c3ff87cf002e004c00a87ff10d6301282dc013152a00546b380170086173c82d89c7007a41142e884bd003e26f4395848312f9416e63e871887673e641d95045802a005c0098043007a3e6281fc7fd07163c1e1c082f69b771dcc6704ce58bde194c5ac45558aaa3c1a5dfc1d302323a3c5df4c2f99ca3f821e7c5e3185d0f261e787ef07912e063288dba821301241ce81091702010a81cc32520a140862e181d30c993fee24e8d1118da148c7af4fdb80961302791c7e7070e0d221b2c36706ca24bc644840f19720f5c18c820f07720d2414580c922be1b7c1064041a19a128412b86d71b4a4d6c7918041065e36b4818929a9fab3e5c0478e111e671adc35f8ef58342079a75bc52d097d358e018859c8c932ccc8368f331dea19223cdc4cb0f361d1a159c56108fa16840308700831b2a6c05b8ab2823f30fc608854d2006206c2c182b3031a13b4659888b00be23044a9811f01b60d047838d62823f0024056811e9ac7304475b8d6310f53d8e2f88e6a9ea30f6c9a54f3184ba1c5a780d0751acd1f3e3e784be9d5f3abc05b8db19b622e545854e9795fe33145834a7194e22d426fdcb290eba2cc26f4c54512dd36c65ca8db09bb3436c623482187ba20826d9c67f0d6d35467c88d51079932164098c849b3b0ccc9314d8d846e01ca6c1c25717c510162cf84c10fe215742b187cf1e4e37fa1d0c4830bea3c442d187f101921bfc107834e84f724944b3837f02362c6464980d70fce0c641a78b09041e09ec59985f9113a2b8c025821b167a304c5a8862f0742162423284c10dfe1a7c3f886db080935e6406883510660ff45db4d7190f60fac6594d6386361b544a14d4b87da3cc26a0c47f0b45348e27984d69a0b10e421d82fd2445255e44689570a963a5c2d68d710012124267ec49708ee12ea67bc073186e21fa672cd051d792e562a6854b16352e0600e803f16eb08a4127828496cb1b7424b8b64951b1fb43f584f1892e13c251ac7ef0fd636bc12b8d2a943b1b5c37d49978a4614bc35f49818ac2158c4cb480f87da0c147fd84388e970cdc8e3468f86fe0fb431788a28d1b2c1449b8af28d13214442981d68cf321cc7d2454f8dae1fda212cd9d08dd05e64ff8c751fc102de40780b70cf221ac42c817902921a3421283a31a961a3c51a8d1d17521fc438c4535846e1bf21e1c53d1b7d0ece00b92ca85ef359c54a934882e7276c7f040b78cf20bdc05b8173251e2d1a0b9c173016e1a3433c880f0f820ecc1a28d408767)))) (q (q (ReplayFast.packedGroup 6 0x33ba89dc0c9256938364068e0ca2732974588513784a22f8a6e4c4cb1b9104f609e83769ae72b5c2a68ad2949329243298d7310d521be4378fba8d47023c04687be8b371a8c2cd92850f6d44d65688319159d447e20a8afc818f031c0434ba19ab62e84009459b8b360cd47ef50ef8d8e2bb285dc85b03aa34ea104c19b0c0a0f34104829a82232c2418c8af6807f044401f487990f220ca78ac5e9093a3c54297906aa02b2bfc8bd915d07ba4052851c087002643c423b92a89fcb30fc49a881f0c260f540ac83c89d5b1d7456c4e5788fa1c026c6c4eb15a135c6174801299a3004480b8d71069d2dde3328e1496cb2b7478b8ad09303194c922429d87820a7430b49338e4e1c0c11a8ade88f711ec03948e18ade296242bc2bf061d1dfe18787da86570ca419580868c1f1dfc2008403186e183a3bfc80910ce1562305c0eb0c1519264398bb712de20ec2a28d9a8c1f2edc4ad460b87260d722acc835106e1dfc5db40e581ca021a29ac77f0a690cd634183348a3715bc50844af9b1a0d6a19ac68500250a764888932820f0cd404340f38a56074c00940b9967a095c3638b651d5a041c57b912506f60e641cb8b4f159a03cc1bc80f90a361fac3f890a3022a04440608b272176175438d848901722c2418c83d7053a13a475785531666192499486a11fc902e612b8b651d5a03cc1bc810715ee44941bd8399072e2b3428d90a3022242ec38d8489169e045459385d5018202e436f87f10fd603e47b08f91061608fc14184af0956167c7578ff08a373ab41bc80f9169e1c6438b84891ab6045c0e581d3164e175428d8ff10a92154c5998d8f2651146e5938b3d0d8e0c641eb829d09d23abc2a9906d0a9243ba274d37b11c10a7688f8b4e81e72d947568107224a0e645a7839706f62cf457b86c704ae103c1b48b770e321c5c6d28c9123e61e2c6d08857039a2c2418c83d706ca260489a84e919720d248d3820f01922c648af80c7041a0a7466884af095603ca274c4890d8e2acc53f8a47124e248449289b717ea27c41dd83b9198a0a44146828f16a213a4599906d265113a672b85590c16183c28d8e3d09d21d1a89ac3d70632103c46f8d17126224841dc8cb906920a2c10780c9041a457a4c0c3d70632152446f8d17126224841dc8cb9234e0a2c1078b19041a26021b2c31906f64dbc1b24b7796ca3ab4083912507322d3c1cb8acd06f62cf457b86c704ae1fac3f886df20ea2ddc6ad801321ee0c2c20f8b27161217542a38c470fb621cc3a989fb16a12dde8af8421039a07540648b091abe0c641eb8b330692248493485530a9a2c9c58c85dd16ed449612b8daf210e074469590bb0dbe095c38d907500260c2c91d8281095a4c343ed410796ca3ab412b8391187242c47b48a351a562d3c8518115020e02e45938acd06ba0f542ea838d0b26447e5a88a7113d943561cb90d49fa73f4c2204f27a02e0d2c008834f063a0fac7d94df7803233b46fb8f268a9f43f42a75117838e07141bc48e991d2206a884c32707a143f62b48567010d43d60ea80129a130fb468450ed9df20f325becb7d210d43a63c98a208d271a4c00940e78be241742ce8ebf01ce021a642c63f190936466c88d50a1bb322c7ff50db8dae2e2437e85011fb9435e3d2841b10853ed643687ed1f692d8e2b1856116c6021a668c22719a24652869c68d1699430e24b90bd88ea12da852cb4d23922d3a2cacac70baa2c8212dc6df04b6165284fc6dd094241ce2e2867d20d7172481085c4a0bb40ec852505b838a1ae281fcef50b9e3b8c6ef4f4f8dfa1bec11b848500e53c1e07886550b393b8e2b18561010e08bc7714ef59bf246846f28ecc9dcf2b1c2eb8b129d9b15a42b38ced010d37e68d08de50b9e17242e281d31d9a428c6fc4ecda342173c6f2918a9c971b5c6fcc8010c99371e3fa8dc69bcb12748d04cd59ffe18bc66a4dc38c5e2c6a3ddcb4f1646211c597456d8e2e36943dd456b8ada15ac0434d7b83aa35ea6c4c6d720a1022e594872b16590226257871a810f021c0458089002517f62fe8bc89acf2c543178b2e9ab71eac3d480129a8b364c2e64d3f893a464487a4ceb969a1b945a74ce1961e1cac5894c7d8fda356a62ac3931cb92e9e6d98c230cfe195408b8ba697b71fb42cc859d08fe03c40394bd790da19fc42f4bcf8fde49b40f34ba99dea1ada558c77302452a566ec90b894fb153470c49c7a01e2fac5124109892a04224dec42908564cdc00949af923e27aa4c3d35b0082095c8668ba903a20dd425090e8930719946f2497d90820b7c422495d901a35e461b865907fe20da1cfcc5f09062fbc1cf84c10d5a3c442d187f118a9223e2ea87fc90f313fc48647b78856004a22cc45b09790f9e2cc859d0a021eda1a8c3d100870bb400fc1fd1b85005e1ca8c5e802b19fc22c4013802a005c009801f1a66430c00a80170026010c0108ab1152a2f6a17bc76507e6207201ec6370ec6206a019c5ef1f3100862ef8ecd19d6005400b801300862a5401e897d14fa2ac417b8351111e34cc8618017002a004c01085df1d9a0ecc3fe89e5112e276c64482ab125e0cdc05b8a9d04c600cc1f385531b12257495783d71a32250c1a480ab10f10bde13182f6911f098c2ef8f071d9900f669990c3002a005c009803d1a7e177c76683b3207e276c61f888f12e6) (q (ReplayFast.packedGroup 6 0x27c44b38b15165e34cc1d387ef0fda0e4c7f390db175a48ac11b8a132526031a6bbc7ed0fd611dc6a74bad819203846fc8ffe951b22cc3f687eb0bde40d2459cb23168e10945a78809169a1d5c05b8b2f1a660e9c51f8a7715561fac59c8b531d721b1c6348a350f160dec1cb8391238a434c5648af311662eb484480d3051a35da3e7cb150fd62a8451a871906f60e5c1c88de5159233c457944259a662d1c3f58a8d162a10945a98eb918d228d43c5839707222b2457988a107ae0c643e747bb924a324a212ca8d162a20f45a38eb315be1c9c5a0906720d21fac29a8cf7080605fc4058b2f0a9a2d1c3c7883d15be1b8c6998a3f1556182c564903f11421054182838913fe28144b3824b112e10e421f83d9213e18b4452894f20d62c8c3dd8665023a10942c3506b8fda1fac835509f9592202c597854d0fda1fac2c2811d0f7641ae24e85e320e541a65a68d33168e1e3c9355067a24e34ca759ca8d162a419c3f58eb3072239e2759cb410d9a2d1c3c98d33074e28fc53b8aab15e60c648348b4d22a21d5c1f189f113e627ac6a988df136e2f341488eb314da394c72a85111dd941a618c880b165e153446f9266a0cf43345468b151a662d1c3f5878f093a2c8c51a837b072e0e445648af311420f5c62889fe9d7f1fb43f5808f20d6044a631c03f02ca031a546c83d1a662d1c3f687eb0f1e318c5918a8d0cca17bc597903510164b245a64c63968e1fb43f585dd206a2d4c6318cf510023d7a546cb47107a1fb43f588ff13fe27f41258c3f1d7e40d42418c2d0b9e17dc98086ff20a616848338235045e03c41ab804b010e01cc6da8a8d1681419e61f8d33074e2bcc8a8831910162cbc2a985ad0912452c71290cd16813afe69983a7168e2ce45a98eb90d8e28d41c88af322a20c644058415199a2cba6f8c5f30b3a158c0714d33968e2c146998df10bde204c5978811169e2c8c01789fd187e20345a687570fda1fac81a8b571d72207451a8391240139861cb8a349be334cc58285dd0fda1fac81a8df09a672c144098b2f10222d3c4068b4d168e359c69a89f313d626dc5e6802f1646398447f8661101a2d343ab8811169e1e3c3f787ed0fd63d1c2f18b410b8e171452e8727022e126424a828b15be34cc8cc81149cc32c145a38813165e20445a7880d169a359c69a89eb179a00bc5918df190222d5c24e87ed0fd63d7c4008f469a0b0e246824c4b9d26312a4ccc9991195030605b80c09b6b1c9490a49338e4a24ca6a2d0fd1a89039e0bd80e6901f0df44074d69839e4c9a684c32b258d31561bf8d088f371b343cd4a09865e28224f7c17113dd312687e918698570ca490f460b864a182a2b3c567213d19e63298678975302dc8344b7f864a31522b1c5611d7d0cc661580e882f7158419840e9865e05ea043c0e9010d05ae0b5808682cb0594043417182e2021a08ac115010d037e06f808681c7038c04340e181c2021a0bbc177010d02f605e8086818b031404340bf817e021a198c563010d02ee05d808682f70cc404340c38186021a053c0a7010d006e00d817a803300640bd4119803204620bec67f02fa38bc19283730bc636d20bec4e714960c940be808f0122126490490bf21462dfc11a8260932f2af456090031595170656b862f15a515a68df83dd15fa18bc57c44e7864a315408789dd085610a454c90f3093217ac2e5417d8fea05f487e8373134631220bed0fd0ad21fd43f680b7022e05f421189f90406419c102417d8b8216e487e855d021e292c402854902fa49dc55d8ae515f2175c06b8c1f0aba2be405b8afd021e3a3c08b85b921fa18bc58384e718923d0a0bec1170ad202dc0be810f1d1e43f42ae87ed132e21841d790971ad249146f84997a1fa15742148c491c02265c5628fb513d31c94563499793d22ea47da8b5e89cf219c4cb84e697530c649a149e99f6a2d6a2e0c5b921fa15740878a4b100a170408b85670ad21fd43f687f115922c5457989e901ae2c1418c837f07ae0d24490892517ea27c45d4840f06de31241dc853d0516083411590a89753417c7a1915093d302dc21189e9175137c65778b4116222b147308df1160149e61158280a4c7076435c52458e4a1ca456e522f8a7a126425b522d96c628f24b4c0ed0caa25a25b6c04916d9451e4208e15228d488e7e18ac6a43f08bc106521da20a2c42518ca31075e021a90ac7271cf22b7a0b6c16d010d484e70e91c513d9466611591989197152c2e888cb1fc148462a585d105c1244e31b83ed13ca225c4ed8c8918ea494c456809f11c6262c0ef43338ba2152c4898fe0820f0ccc083520d88ee48424d1c5e3134548163308e52a3fb1fcc1ba8207202512163be84850cb614128efc0ef22c13c8679089fea3ab3f944fe51d38e462cfa8e4c89d2369314e6298346a3873bc41f68de6a0d7128483551bd83aa47ca22bc49d08ae33b487e8f14a03b21d480e51bb9ab61c6a8d1cf63259a18fc93c4f159e2a31b28cac2570e3546462508a50a317109c009518387a20bb414d40c1865a108c1a2885b0a5e3edc3dc905505de2e441e983ff018205ea8b2c67f10b1458e86e8c96a0cb0fbc40f49af935e184a5d4c3d320ca0f2a4cbc9970a462ea28afc93b1e2538168af8e051571457e1bf8389159d4576317806a9f471a447d1515382ce0f4a8a1cc490946) (ReplayFast.packedGroup 6 0x37ec2f7863f0d7207144e8919d1cd5102663d881706ca39345328ced1af6042c01f804b14a21e2c3d3881714e203e47438a65208a00cc8029291234239a420484650666211c31591af1bf535ee5328ced06ca1d4c6ad87150e36294412f922b0026012c29f84bb0fb60c3c0388033204931ee532849d19da31ec08b906698f7127467690fd0bc617221b2ca650ea6095c19890a306ca3a1c08b8d83093a0de43f88d7a86cb29941b287a7102e29c43c58753214606ac256839925220e4477283971c6a0dec2ea888f195a27644f184ef179a31fc4218841081e105c3368d331d6603e463d4365902e1d4c53290a3095a0e4477283ed07324a441cb8e3506f60cc412b8c6921ee1b0c36f86dd1d0e00fc447837913b6108461f83651d2d428e12b90750026356c185909f8a8e1f6a256c25720ea0cc46d7908703a2004c6ad82e72476482c25687daa0d31d7459a4eed8f16211a736cead102e3934743854b0ba61d8c3b28a9f146629ac67883e3063237ec79288a3016e2484492863914e22e141708eed1cd9419e6ad91910229409e5b485c89def0e5c77b4b698fe22da487e4ef7821e2df484384a101d13ace3b2875d170d019633780649d0f1d7458e4e698eba2c3a726ce4d06f63a1c7348ae09d0f39341bd8ead1cd30e2c2ff92909c9b393475683891c6939365708389159538d63ae8ac29bf30cd442f4df38a7e1f5a6d5cdab039600626d5d1b30396006a607c30d0fc12e36695837096cf179c5b346eb8cd61064422458187da400a1a1c6eb0b01039e1a18fbd160e039c5c68f691b56206c4f889251f862aec57c85f91906300c5728df318a92e367de8b071f862aec5c6834315f2039c2fc850b18060dec57291c5238e035c4f88ff312ce24943f385891c9a31523a5c5f117910d0e5c683431f862aec00b8ae506fe039c9238b07192e47144f8892509060e84202d32b20750d0e21780171be63f0c0258ad115fe0d0c4fb840510de1cb45814405802e2b94073874b160d0d0e00b8ae51f862aec1bf80e71256491c583872d238a2c0c1a783471f1203243f3875d104627c41a185f517de119420248f7872a0c9412e88f697a30c9414f87f70dba021a47bc37117a21e560e8811881cf303c57c85f118062e346078af90be2320c5688bc916061e54073872d15f62bfc2ae91008f2b303c9238af881cf303c57c8b07238a2e342f88bc915ca2c0c5118a8f14b61cb457f88f7161237e43c8879701ce3d2c57e40e78dae18ac31a863314421e2c3ca871716e209745c282a101cd37e66078af91f862aec1bf862b13fe379649283a0847307ec11c4c0f9326303a469c58711a604ba607cb8d0bf2304c583862f15fa02dc5848c0f15f618dc5728a23151e296c7e18abb06fe3eec6418875160637944f889ff1de23d046a481218cda04826f2cae512ce24947a68c5508ca083c5c48df2981f127488d4b8d9bca2be40a48afd171a18bc7de8b06971b17e460185f911ee2c245808df91f862aec6f2814915fa2be45728b8d15f6303c1cc92a6971b3e545c690e89bf33da45814ded81f216da6f2cb010be22f24581842f254d0e7e2f8839e9b6b40e495a8fe71b471b6404349d59b4632045818b0510ce202439289d516013206433859a92d7071c4b549d5a21e0cd464089d510b9368e4338fba9a7f174457d4d3384ae0cc41bc45198a320b4c4564cf3a1fa277475282531b250a9e153822f02f52a36340810d079d166e404859a91a318e406a8c1e91673f844ed8c3f0c6e4924199484d80ce00f46598d491d96210a3cbc4191b451e463cb8425882e210a08fcc11023e3ffa1a5c31d01a20d2a17dc33510b9049e36e86df2339033e5a387eb084a2d3c09380cf05f61e4469f8eb88f9f234491347918fda1fac15a42fb8fda1fac5a982b58bba40d2067c127168e10945a78809169a1d5c05b8b2f1a6628fc53b8aab162a359c2a6881b13e627ac4db891f019e321c15a8b410f1a297215acb150a9a247c30884cb098a1334309815f02ba2aac53b8a3f190e26dc5a38b4d0eae1fac3e788811c7a061415083e505f61e4415a8bb3041e37b459c47cf955629dc51f8b150a9a1fac36a8e691c69033e067906b024d033e5a38425169e20245a68757016e359c40d89f3136e27c44b38b15165e34cc1d38a3f14ee2aac3f58b4116a61e3438f87270f3629b452e8adf0c1a0a34148828f019e06fc8a483911b69033e26284cd0a9a2dc46e4894d10fa033c2d7c46f0b11049e5a38425169e20245a68757016e2cbc6998a3f14ee2aac5918553151a359c40d89f113e627ac4db812716821e34366879b14da297446f8e35099a0a4414783210cce2dca093c425169e20245a68a8d016e2cbc6998705024e098c3e74127968e10945a78809169a2a3405b8d67162a2cbc5918d3315be049c57983e31d0e0c643ab881b13ee225c4f5891f13e224942a98a3f14ee2aac1be8305101e3bdc64d8e910882104c6e490270c22198c27a4127968e2b7c2128b4f10122d343ab8a8d016e359c40d89f7112e27c4125890312ce2c544598b2f1646154c69987ed0fd637945648df900962e2c6798465143a4c0437f87870a0613f410784bb09120c141c483dd0882076408e81270b5e09c433082430d7a213487c4de5916610945a7880925fa2d1c6bb8b4d0eae2a3405b8d671036))) (q (q (ReplayFast.packedGroup 6 0x38d477285f71af5113e08e907714ca1d4c2e787fb089e15740188561111e151c71a8049257637fc7cb8a7508fe164429686b90fb607948f644718b9e1f5c3f084bf0d4614b417483b2889f1fec2e789410e421ca408e907714ca1d4c68f8e350baa3a1c22785470b9e343c6eb83b30616429c17a87da889f173c53285471a3e38d42ea8e8709161d9408e9115153e29ac2b8894112461d8c3a98ee5225e343c6eb83b3059a0c2c12987db05ea0bbc3ae8419082a45ec1968379089e11c4107811522460f2c1e98ef9033239ac00c448b892a42f2238ce3514ca151c3b2894112461d8c1a38c5312a2248476a8eb3179a3dba227ce3514ca151c3b2811d222a2a7c53589411c72248c3b187c10fce0c6c18e844f044225447598cb300be241c43d89530526132424584710ea222e44dc495182fe30d40f38921124a2f344f88bf1103e1984476c62b0d71113e47688f311e222b443d895111522464264848b08e207740588897089d1d766b28cd90eba249409488a506920d3c478831b0441375e33e90189a1f1a046874d1f94ca151c02484c108ea11fc1cb8dd701da038c039824f061a347a6ebca65257601242a3883d023a37bc0f28073058e483c7b54d7b809203bc9848153207641bc80f4d5f88324c0a696c3931f4d328e811881e98f701bc2a284ff1f0d302607181528d271a443494bcba0763e925d6c5470fc1282e31a8dd692830474834488390da20445d1833510b11d761f88843014228140c589408e3b19f467a4711a0f231b2204c42113dd0d96677811506de1b7438e423d85ce004a0a3ccef2322045438d825f1a8904765328753102e0d947268c7b1d0e102408e808f01221ea46f98c1d093614fc6778a510fe21f6c0a3929110da0c3c15f823d13fe27f463a8c3f1fc2223c7348e3501c6477c4418fef1dc908f640b8a7105f2029c3f987eb1c9a3ab43cb823d085a1c443ae8e3f1dca223c1c98e34847b0c3c16082b726220f442078177201e37ea0a3ca65023a126c1b2823c823b0d94532811d092e051c11ed0450bfa012a0a3c81714ca125c36e864d18f63a1c1b28e4d2522051c71a85470bf608f425b90c308ca35d473483330c5618bc8ec8dfa847b205c532849718f63a1c1b28e4d0a8e17ec8618e6918123f820a3c81714ca125c52887a714e24a4463d8e870f561e2c36e864d06ca393408d84f9111e012c6fd89d9179a210433090051aea480c604411d94ca04740a38d5b1796004a0a3c365028e012c71a8c7b102e3ab4532823d1dca282c5d69291006639a43978e6d15fd2eb68228a64941729946768c7b1d0e205c1b28e4d084227bc3f5881310221c546fd8a710f1613e4822929089f3282c447423d828e38d45328ced01d2102463d8e87102e0d947268f69252208f444789db13b230445e684f9181205c44f788131bf61fb40638087175a39a2604c1ab18f63a1c40b83651c9a3ab4532875d14e21e9c38a87eb21951d764ed8c3f193a13bc40c89e5112e27645e688171d2e385420a866d0d9210e417e8eb289f3103c2158367194629c211ec81714ca3da494881471c6a33b4074840918f63a1c1b28e4d06e6103c0ea842b039a29c4447904f13b237ec5e6856b1086357c3c587eb0e29051e67680e906ca051c070839313ad051e5328409028e33b40748c7b1d0e205c1b28e4d1d5a1d4c27c837306f20e6c12f84072522004c2a385fb03c612dc25f81450eba276c7f0872f1cd205ec23f80c7039e059435f86b900e621b4315823d14e20be480a475da38a205c61f91330c561ae433d81cf1bf6031c801817b1cd107266ad8a990e35051e074814725e20dca0a3cced01d207241bc825f002605c44f787ed018e051c0a280e31a5907261b3842123750476074840918f63a1c40b83651c9a3ab45328753023a151c0e483931dca13e46d68379014e097c38980130fae1f6c43682f9061e29c415b82c10e2205c41e447118eba0fb45358a33153e2bfc8bd90150ec63bc418c8ff7124a3eb449d8dd50aaa3b0227cc81714ca17f494885fb0a8e0d943a98711084213e2388cd5b2036004a27cc40f1dca0fb440b8ead03c6075421586b914e218ac8e380a113d61cbc5fa8aff0e76489a0e4c81714ca03a42fe92910bf6151c20483651c9a3ab43a9837306ea1c4c3888a991c5e1f6c8de81e3084229c417c86b90c561cbc80a411d86ca012c71a80e914ca1d4c40b8547023a302494892e70bf221d43a580130982072427c84869813198453285470912102463d8e87102e0d9472687530baa30243eb886d111e29c44ec8bcd00a621142d6840f0aa60de46fd825f0cf6004a08eca650a8e0d940258e35091203a42048c7b1d0e205c72687531af64a4460487d70fb621b417c888f14e2279444b811d1cd217bc812840f1b5a0dcc1bc83a504be021c962830ea04b413c21f8dfb03b218fc35c411d911e279444b85d50a963fc446588d101fa19b44598eb3082e10fc21c811d1032307a604c40918f63a1c40b83651c9a29943c587a70e2629c41bc840f1812223a6bdc5470bf221d43a590a2881331ec743881706ca393453287530812122424d8497204a38d40258d7b25224b9c2fc854710ea1d2c07990a38982419e62b86b69af703e42ea888f1fe2276402985b50cc235ea812c10b13a248aa6bdca650a8e205c2a585531cd2) (ReplayFast.packedGroup 6 0x16a62d49028981b2cc45a48b17164a2b2c01785d313fe259c12591971ba61194805499799ae265c5898c0d1659265e1f68a0f18a22c345888757005e1b5c4cb4c5187da47744f889eb179a31445108ac098a3259c6288f950dae441266bcdb116422c2c58d8abf07da283c8018b1f13e21b5c4928ead19ae31526bdc0fd17d6039c8a291b507ba35ea756c96701ae31446e18588932f27fc4fe8c3f103a265c58b8c5116493a5e36b8ffa9d0f150c24084c09bc7378c5854e6d845a01ca159c0ef056539a61f18ff29c5f15147174e5f8ea6208a07ec0fd1f7538be3288f8681fb21d407e4d7b882a22842758a05159e225c72f4c0d87da17b631784058cca1b921cfc3cb0842107c009427b8122023434a40fd9f7a0e7c4c98af716a203f44f883ed04f63f0c566439f93262bdc07e89f1124a17c46418b5116960fb457185ed0e4e0df424183a1080a2d1207ec39f1af62c6460680fd0bd90e7e7178b51073e2d2a717cd7b248e2c6207ecd7b1632491c5a58b5101fa0e7e8ee8af681fb35ec1cf8b1881f703f407d8b729af738bc5a58757102e15c440d862f16660e8c8d84bd1a4522fac7348bd11af61e2c736899315ed39b691491dd07da27c444e85ed1f86392c13d8acc9cd32fac9148e2e929b25342374e4b9c4243e271ac9bd216138be7de8b509c4317d46ef848302f607ec5c44e0b8dae048a5e8cbd11af536a63f890fd0e2a1c5c25191e49af72fac6bd4c9d914e372446d81610c2d32162a68e2497d71e3c3f28fbd16911f965f58eef0f1e488c41e89931eae035c3d08aa7147629cc8c283ed06fe2c0c1d18ef30a9a18bc8018ff313e21f9418e8967124a161462a85cf0b563272556c78b15592fae41e8beb002e3d5a5f5c78f1ca20fb43c58c850dae1c5c12e817b22012e0e3cb8beb1705368e36e86df010d365620c81db219d28962448dd292f325e451241c181fa07026bdd22916952f46728878d24522d12503cbd1140d35ce25385a29a3f02e45a54cdb87e63cfc7c4499b8fea166217ec37d05fa105c3d0899a8b57084410b837d074e2a9c51d8a7319b618cc31a8ec119661334483829319e627f450289b3112e1d4476584190b5533ce37588ad1d963d9266dcaa7147629cc10b837d074e325c4f589f7179a247c44b86eb19b609b47c54cdb9b92185c30881610cd23882642c33724522d2c9238b4919b62cb464291c899b72cdc36392230be20dfc9148b4b04f233144f889eb134224945e68f730dd633cc2328cdb0b3e0324378834e99b7247c5e686c70a9249a466d4cf38dea086c64e4cdb96962a9c51d8a730a9215743658b210cca403c510897d0f3e2dc471984cd10f932766418adc990b0cdc7e183a318f7204c8d14c659df2354262dc81123050ace159823717f2167c1ae847d06550ace1af83630fe60acc1954c358db6368a612c81107a529c663285eb021a392c2e24a65866a0dda507c3ed08661c944f989b713d61d5c366872714da286c5438a5315ae35cc56f84cb099a283c9148ae2941f2f343c88d170dd60c7418d8b728d4f205c3538c970b82283c31787271659283e3938b1292a31c7c3968ada9283282467949238c6a229245cc3d507c60f2c0734869818a336a42cc53d1e65201e42c92830669200e40490d921764a0c00947cf86320f5c1bf88a28ebb0c646d446a796862cfc40b921d1a6917a673a8df88b1b163417d447185160f42227c7cf1a610ece36e811486ef462c42e427d90ea200a13cc81702124a4413c8fc31c6909e6532881702124a4413c827d14e2365473485d3184a3a1a13ec83d04f2173c532881702124a4408e875310ea151c97388070fae3d743df852d208909e6532881702124a4413c8e6910ea09f2168c8131dfd09f640b810917de4a4213cc11b14ca205c0849291023a1d4c13c827d0bd221d42a392e7100e1f843eb8f7f1d6e1efa13ec81702124a445328875102e0424948811d023629943a985470bf21f844038f7f1fa909e640b8109252204742b881491bf618bc13c80d722c509e640b8109252229944348c5b1dc9042608e810920ed047e317811e8213299440b810914e202dc6fd811d1c721d4c2a3886d1b0a303c3eb83350f5a2f2c0098e690c5e15341688cad1dca09e42f185fb1d0e38d41c68d25183e3f3c4ed80c9062e30fc40f8c9d07aa204421383cb1c160d8213cc817021229c4532886d0a8e361419a87530fae1eb40098c0f175a1afc0f081e3038e07140398c7b098209e413e837685a3205c0848a7114ca21b42a385cf0bae1afc0f18e348213047483b8941021227645e68ca113c226ac4ed89b3023a38e449187630e422a7c88a876517c22fc4450841905a232cc7598f77120e144491f8bc285a329944a08721021227645e689db187e2fc42a3866117c245ec40b83f100ce207c734862b0c6a17bc35c8dfb190a347c9214109823a41dc2278e691a4a38d41cb844f14ca39a43ae85470b9e349471a80490982174474392bb092a121c0378753023a20f423881090766054c0aa82d1017e1a9c75243b3889e39a43ae85d11d0e34940878e348213125424c80490b9e04240a9815501c2078c1148a0f07651d762278e691a4a38d408e8a650ffa41dc1bd83811dca15860248b750a8e17ec95d84c108a203849158152889f04745329077089e1ff41bd838d0702)) (q (ReplayFast.packedGroup 6 0x9f40138ece876f3754002c31904fa02bc0138c3f07c6207c46b84ef13ce250c2a482b119120d242bc8ed5076e001452f418f815e30fc46b82b107c6207c277802704fa24bc6448319082a0e1446683491baa15442bc818e876f02bc61f88d705620f8c40f84ef004e09f41db8922877f4554381438382f642721a6c0250c6e15e41c188a4836f17ec0a8418f8c0e3b52057cc8906320f8c1a680251ade09f44978c3f11ae207c277818f015e10f444588db118232ec1c389430e7e0ee41df81b70156336c0b14cbb826a1ba45a78c3f07c6235c6448319015e1d4c65d8d6f06f610541be8e2d15be12b45a04551987e235c4978319128610542a8443d987e1d9446b40af887a322418c83e3069a30fc40f88d71ade1ba413e8765015e15e42a4818f0c5613bc06480251116230406e83871d1a2c5266dd00301b932ee65d8c890dd232e45a343b7987e0f8c40f863511ae13bc13e892f0632345466d4135987e0f8c05b8135076e35ee2198c51965a400c58943b799120c6461f813518a20e041db83e3103e375413e88d709de2f1c15885711daa32ec53985e899b7279c4a14c51987e04d440b86e9066e453a2f4c27d187e0f8c46b881f0c6a17a466343839e6e250a002cc3f11ae15c43b283e3198a207c31584ef04fa322418c83b7178e0d246ea8ed50192331c738859d11e217cc2f48005149e0e0c11045e989de09f449783e30632314468a8942826b21b405b86e9063204d46bd837f19b62b243d385e89af730fc1f1881f016e1ba409a8d6711ae09e4315875319120c645e38349041e03247458f551af5336e43688070fd602dc1be837f15be2b2463485e9a1ca35ea09ac135187e0f8c40f88d709de21b413e892f19120c641c08cb912860edc1a48dd519b607c436188a51c4a1b4c39f83b9077e103c055888114de1e9c2f44c518daa1d946284135987e0f8c40f88d709de02dc374827d125e322418c81351ace0e0465c83b70692375415885791daa229452f8d14826b30fc1f1881f0c5621b42b88e5b0cfe176c61186bb038a04d47aa4e5b816e1ba472d8c3f07c6207c46b84ef04fa24bc6448319070232e41db8dd505623b54452855314c6345272dcb2f0aa62c8a702cb0f0c5e2ca263ec5e718f935ee5978d7b16452dce53b8a3f16e535f63f5885c9af73f5c5a04c51925e39c439f8c509a2b181c2ad81ed2311314671e83be93cf0ac485b8d14931f20048de46e9855217fe91480fc887b30fc13c88d6855330fc64b841516f21d4c18c8c8907c6205c21e8bc70692083c13c8e8b055215c42bc81491c5a4872154cc3f16f20c6449784150552325c277827d119a061c644843d076e489c39f805f131e155e61f8c97125e1054466818716f213bc18c89430c0e18ea21ec43d203a0cdc2fe8e04887b30fc64b892f082a23340c38b7909de489c18c82a904fa32241f1843d004a02ac45488a511e622fc2ab86e916f617fc6b7837f13ce03722ffc1ed0bfe0882374cb131926488a2ffc337074e098c8ee91b48aaf30fc5bc8c9709de24bc20a88cd030e0c64154827d07c63224913843d004a229445f88a911e632cc05580c90c5620f440b8337074e15c46be80dd06fe2f1c0f6855704c635ea2abc2211a2a1d9c5398557164110f61a4834d06fa0dfc01381ed244622a45bd8c5084fb30fc3748aab087a09f48ee8aa6887b48a4559427d8bfe2a4c3748aab013602646448c3f07c60c6420a8c97087a18ac49c8bcd1cb603241a4837b04f9396e6be8a97201e3d8c54d4cbb987e3c7a374c6e9187e042446b46e98bfe2a4c3748f4b15351ba63748553152e17fc5498c89187e0f8c18c8381192e0d2431590e68dd330fc46b831912861b0c2ff8a930ea630b22ffcc3f1a6232243748aab0bfe035c7e18a828bff0f8c18c834906f632ec2ff8a8299770f8c30e46e98c5e2a6c1f183191f922a0c374854b024a2a5a374ccbb06320f8c3178fc9150630fc46b87531536322460889431cb603441a6820f0dd22a7c0928a970e0617447404e5b8632250c61f88d700ea01344978e5b11b2058c39f91889cb70c644a1804f191223c465c8d158dd23ad265dcc3f0c5e063446b892f19120f8c18c8385082a0d2491389e78af23b72224c4830bde167c2d187f10c56397c380438387060f8c18c834901923c947b989e71976396c52f8a6b090617bc68a8c96888f111c2244f6580e201b432f4f57a1fa3aaa79fc32513ba1f5472e40a588ea02942cf4f15872e00b277fc2331d913b963988b4a9d9b0e4c07a4eb78e522b8a756c0fd15c60e145a74e978df64c043c34d958dae360a68ac62b0b45335e7f386d901c1327618f8d1698a323cc1104c0d821e0de46d6825f141e004a5f5d1cd23820dca507c5e721fa343a4cbc0e30b3d203e16281a300e51a9e69b8b128b573c5424e8ecc8a1b3ef44cb89931f86012c07e8beb1d2e05246068d151c0a143456e8ac7236a2c4c5968b3f05fa035c2a6862f07da1a9c3668ff313e20c7449285ab18a91436407850d141e2c42407ca0f165514363178d3513ee225c4f5891f179a27cc4e289f1124a1d5c2a683ed141e46b456d8ac5146e29bc182880f1e2631548308d951f161f2420b82170a1a3272606cacf15e21c9c57749979f86264c702804b1f7a03f45f58d7b074630344cb8af115ce2ba4575902b005e) (ReplayFast.packedGroup 6 0xe0c5418325013a2a1c1c8807900ee01d4028804d009e11cc0998357170e178c2a8811706be19f42f4c4991732171411490fc86af04cc2398325013a2a1c1c882351496371c5cc8a1704a6364c47c413388e62a4c5418357013a2a1c1c2809701322a5c31d8a9f256a03242f481328c772a5c2398a9315060d5c1c280970132154407c81310bd331fc4f18fe08aa30274543807900ee01d4028804d009e1542239ca83013a2a1c03c807700ea0144026804f0aae2e1c2398551987217a2239c04f00a201d403b8079009a02745438557170e11cc54b8357070a15442f4c721197d155e1c88db48aa303e42f78325013a2a1c1c880970132095c85889bd1a562acc09389791cd62a6a239c5db0aba343c6eb835f86ae0e1404e8a87012e026400990a704a6103c60d80f9249a24fc0984357864a02745438391070a025c04c85cf06ae2a0c2eb85d515262a5c0188d0f1bae004c6ac90a704a6103c60d80f9249a24f4467812b0192358c435835f209a0d721abc325013a2a1c239835686c710f41b14473813a2a1c22cc3911281112681c8cd725690e161c2838d15050e161bd838307022a2a1c1c09d150e0e141c185fb00922dd4070845508b110f6480822902f50e1604e8a870ac22a9c392872b15462a7c51a8d5c870702745439161046208a42fd804924e6054c039922b0a8611cc260436381de2404118909c86af2a5c2e8843d152624041148231070509c60748475133505962ed85c6813b0594555807500ee013c03c804d00a202743948cbe82cb3da40b28aa683ff0fb48d6416580ea01dc0278079009a014404e8727197d027604e831702ca09c45458363155607fc4378aaf07da23348d68449127a083c6f341ff86c62aac138809d0fde1fcc1318aa70e5a0d5c54f81ff1cca1be41c28aaf10e221e21c2c27115161d5c466435786c62aac55382711516059404e87ef0fea1fcc31d89c9112e46b41eb835686c717a41388a8b02ca155c1b185511d162abc3a983ed0dd10d8e1388a8b02ca027418b820f06c62abc1f68c8d23590d8e1388263013a07fc2ab87f31cca1be43f7887310f10d5e6aa8a8e84e30c9404e4165813a0df41928a8a813b02740b2855715550596027805100ea01dc03c804d013a2e1c3968f69154d027604e836302ca3da436b87190e2a1e2c6ad87ab03f61e9c5598357152e090c555820f070a199454d856b0fee204c54788a1041e026c04b8270870b026c04b884104e327fc481838b04e10d5e08b8d4482cb1b5c13185e915561c647108356813b098c0b28aa7013a0d5c3988aaa86af48a4286409d82ca2a9c24e8a9706c61b5c04d809d0906390c980875320a60e145558bd117de317c72585f51e220dec2d187ed0abe05ec3e48357153607f44e189bf151624945e683a114422acc431885311722aba1c2c5e902cb05947b48aaa831b2fbc72587cb1c8505960b28e430f061b5c241849d152e125c244836304c60e14559818d125a154c0fd8e6501ca05ec2cf85a10716173c0cd8ff101f2031a1c2c5ef1c861e0c6ef855f02f62a6c11781fb151643e41c2878b09f225a454141659526127454b854b0ba21b5c1b1924f092e1224107809b012e1f4c5458237045e01cc072838b1fc227844ec8905179a014c13885b3048603e424e8a97092e1b5c87c892d0f16356c55981651442031c2b58a9a8fa7127454b854b0ba2122436b8363041e026c04b83850fa627844ec8905179a014c13885b3048603e487c892d0f163014559436392462aac3978363153d1f4e3978a9f070a1cc465d8aa686c7248c555836315160e144c68aaf0e622a9c7458b890ea6120c54987d31977420c7f08a83152e31e654689e79ab63c124c6c923155615463988aa7009e01e40288077009a01d478585509247248c7de8aae92470d8c5458449119b0fb41be86e99fd646b2224c07900ee01d4028804d0ea63a2c759436386c62aac2248a831ed22a9c31d89c9112e0e248d683d5199118ee3e08bd1013602743e487530eaa3a2c54f444986c605345554363809e014403a807700f201342a883630192112404b80990dae436c1bd87fd0e62278c5538c7f142a04cc0758a8286c70d8c55783610802100c3978a9f071f1b5c67b436386c62a0c1c7844906c20f544f687531d1609e21b1c44907161ff44f28897235a0f541c983628bd31cc45534557809e01e40288077009a01d42a8c72f170d11263fc872f153e40fc1c990da887b17542e88a9301de2a0a1a6ca671442298a0c7c387111d061e0c386350c6622a20c3c81f10360fc43b688a8826b01cc81d8c78815f1e0c3bb91aa800b0f8c18c8c3f19121ba409a80af041e061c5a7800515c63ab49458349167a03240c78e9308922c620c7c6e9026a061c5a7800519120f8c18c8ead069202bc57182111cfe29fc013827d187e235c40f84ef111626342f4863b01a20d32002c1350dd2061c5a7833704c6063c8d48004876f11942d1418f826a061c3748b4f191230fc1f18337103e46a46ea4187887a061c61f83e3103e322419b8e1d031e0eda21ec187187e0f8c40f8c8904c610f41c08dd4887b1054057892f244e07b421e4187987e1ba446b83e3103e13bc05782b1004e09f4497831914ee105491388cd03da061c4458cb3131a1cfc4a18e7b0aad10f60578c3f11ae0ac41f1881f09de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe0481c8a56879f00e4537813314a6297c0528a771dee298c7f0803914de029453b838114ae095c61c920f20ea4702099ca5f014a29dc01c8a6f0e5e1cc45358a73079e21c409989d91fc231e4531413390e2029453b872f14d6297c01c8a6f00a61ba424e8ced026521c60528a770e6229cc1318a5f007229bc527804b1a4a27642a380530dd212742f184be8dd3029453b8a630ba23f02326cd5b214117f60528a77006a00dc2eb8dbc829305245318473807208f453743e7893a1b5c78287b10e32384c32643cf814a0e2c53b423d8cfe12747a383cf208243f408b8e00829b12745b48f468293169452f80a514ee17447e088eb13c63f840528a77007229bc1c5838114a638d452b40a58bf205343a58a73014a29ac641872d14a5029601c8a6f029a48a453f8149179a02947a58e4b0f160d320a6c0a514c648a453f85f90292014c01b803b14be152c7e085b70ba619945278a67029a0e8c52b8a5b190617f4275414993d6052491485f91826300c6418a7b14ae3da42868b7914e61d9c5354149885e17d46018a5718be0dec529892113d63da47de8a7314f61cb41f68c9714d618ac1d040a5984e21d42f28a731906294c052872d14d5029601c8a6f0dae16aa01cc23d0072293c1f38a7680730524531847314ee029453f86e9117221bc1c680390076417c5eb87ed0f161ebc00986cd1a1e1c2c2e78870917329dc23980a514fe1ba41c6811b016e299c0a48a630856108c2148a5b0d26004c5cd8a7b07ba150479985cf0bb61ff485a8a5e90e326943fe486f8d22486a374c72514e50f9e0a483e714c517ae33e8ea4814b052453180a507cf043c2f589a30e52294c5b681e307ce004a2a8c39714110f9e392872914e6483c52940a58dd2293c0a48a63007200ec2a88a570e420f9c53585cf0bae297c018809b1bae339481a848316b2343c82e80a514f61fcc36d862b002608cc5e181150e06269c86f8777187e107c8df43e7807200ec1f38ca68aa3154467389e318fe0e3401a80370e4204bc89d8a6a8aa3175c52f85570aa1218e37f87030fe61b6c36c878301ca0d8242dc7751bc11f4e36c8ce888e708f453b872114d61f4c2398a57064a0524531823d14ee1ca452985e3046a0e444a08fe7142e371c5cc82531b26171a3e9c23d14ee1c84535847314ae155c374c72914a511ce11e8a7708e629fc392886d14e511ce11e8a770292298c01c803b07021c84535847314e621cc53d8bc30f32269c4d58c3f000a27845008c9714b61ff4421862b065a173c394840f14a6418c5279083221a297a239c23d0e4a29da1f3c3e713c108f611e8a530e4e3da4539423d82924bec531414988e629fc914847314fe05245338553006e00ec53b87250e4229cc535886d0dd21ddc11e8f530b6e17443308bcb14bd08f653b872114d61c94539814914ce11cc53f872914a608f453d886d0dd21b343ba855312e223ac71289e3062e216c52b800514b620443e9485b94ee08d47ee837b073a223c52746e9847a29ec3908a6b0e52294c0a48a670dd2297c6168ec909062d8c36182350466295c42d87eb0fa5216e2a98f530b9e291482e47d3847a29ec2398a7f007200ec4b88975000a26ac52d870b0f16350a374c5a50ba23f043178971182230fc67d84650e0608d464b8a56847b1c84535872914a61c94539847314fe169401c803b10ca20243b98833206e1b0c31d8a5f0ba23f044ba89ab0e161e2c69d8e6310b61f6485d85210479003611a800d0e0518ee764823318b911ce0a48a670aa600e401b803b0cca11cc2db4149829229dc05b8a7f0b4a00e401d863b14be17442398fc08c77052453b8f4b0aa31c8453541498e0a05242af85f10c7e1544539871f16b229aa2a8c74b029111ce4ba83e793562f0a1d8c32506c50e163f886db0db2265a1afcdd9188e1fac1738c4486af0c9412b90b1072230e4695812706b908fe37d8b5283ff023c1cf409d8c6e389a026c09d150e013444e8aaa826743f424e8a70813717742418b63148902663f890fd03f61bf204bc80910ce21e450e407996c6377a03bc1e30d8101d6408886d11062e8c3d68a6480a32d8c5ac404f90ce35e2026c385013602640998a8b047e1ff44f189e518fe225c8d6843f07ae103c547832d009a0274543809701320dc41bc839706ad0136026835f154d013603a8077009e01e40268051013a2a1c12b8cbf02662a2c1c2823f0ffa279444b91ad07ae2a3c0ff8aaf101a0f5443985590e422e1a1afc07500ee013c03c804d00a2027454382570e4a32fa13ec3711e2a0de211fc09d150e09f454b85d50ba22a0c5498397047e1fc43fa817b049e0ebc1af8d2b15450e0e15e83e6847f0274543827d152e17545418049072e1744549813306be2a8c12b910118ee0a1415f823f0dbe0cc469e435f813a2a1c13e8a970baa2a0c02485d11526173c3908725153e0ec4553427d8b9e04cc5458385013a2a1c04b809906be2a0c2eb8a930aba375c687801304a609f4547832d083e0de407c8383127a24ec4678c3f025603245ce8aaf192e18ac7aa4383951646b40ff83d5155e21ac40690ec84fb04cc545838507ae46b418c893d1276249413e8349155e0324435435f870a02745438397021e282487e8a0f1d4a198433f867d1566004c258840f1d0649321abc0f9267504ce04e8a870722) (q (ReplayFast.packedGroup 6 0x12dc25f8465027223b42c14c8d8f2e2132643c7a706be42e263cc767060a4022638c32706ba0d6c11d910903fe03d40cb801900360382636cc6d1ed22cb2636c89d15ae0e843968b288bff4c0437d84c118e21e1a1d0c3a10bfd2f6e36d86d717b50e867e1889d1f7620f402583a110eb21d428685f50906117426086ad1f950e8644e8fbb10ea20f42868e430ea617c4402889d15ae3eec560838900963ef4598839515d60fb45bc89f1124a120c1d086ad0981312e4e98ec2988f0614622cbff049104160f18105029d309e3d990f8984331b467a83b50f5240824c0c77910750c46188877b1301306e147828d14c5304e1cc8a34980b017c4a9434d8be221d4647432f865e0d3228fc0e9022a404a25ec41f1df5117624184bd0982147c22e8dff20692f8e0f6822296e30714203819f081a00648f1836f23ed25664ac87948c77120c62f8f111bfe168c5b18b7081373cd404d8c370c751a46348901897b71b6491591fc970f0c946964b85884645fc6304a07810e1672159c0ef0566426c0bd48f7940e23dc0bd42b58aba0ad22cfc5a30b3e3174860817a887b1fd421e4b7d92a2474c56e4b75a11e2b525b9c78b26b52dc60a2804a86d703a41b580c696d301b481982bf14292ace93d814e955f122441347b788521eda555c5db174d2a9e03085a09547056c5314a9f846a3b2254dd25b15ed2a5e2ed8b2495272f447534a8f8db21b6c0704a8b8f164d6c7284a7f865a29fc009485b846a0e4442d9000950f2b142ea8b1e95072b0c2ea8b1c950306444754a7f88423d8253dc279103529e65408b4c94ef28444f74a73821e47fc82b4a718eca1d8c3ca4a6f90f61e52535c9a7135630fc50080670dd6061e4568794809b01340c3411f809a2dca01ac035009a047a07dc035009a03ea533c035009a3eaa532c035009a33ca489c04d006a244a531c04d006a372228cc04d006a146252fc04d006a470a426c035009a213252dc04d1ea1295e026803519a1294e02680351d81293e02680351e4d292e02680351ac9255e01a804d12ad291601a804d1f65283e01a804d1a95262e026898a941300d40268d0489eb00d402684f49393013466349c3809a4d1a005c0350015028e01a804d014526fe01a804d2309269601a90fe8c7b013431e499b806a01349294893809a00d44494997806a01346a4498d809a00d46654987806a013471e4979809a00d47784975806a013476542ff809a00d417f493f806a0134719455b806a156a496c0351ee91f4601a804d0fa1248e0268cf8920b01347bb4903806a39ea480c04d006a312a47cc04d006a3902475c04d1da9119e01a804d08cd222601a888890fb00d443e48cd809a00d47274881806a220243dc03510f522e601a804d16e1061601a804d030922b602680351159223601a804d1119229e01a804d114d01fe01a804d00fd222e026888a91530134454405f809a017a452c04d114922160268b848f2b013465946e9806a013464345fd8a5e1a522dac035110911ce3d78bd6879f17ec53c43b394821af21a6c3750f2a0dc2188d03b0bde2f6a0b2d011233905263948b3e82630cac0984133a11601ca098c0e106b9029695f8b2080f32cb43178b128077334c7f0803995a61cc458940378cfa1a0400940358266029453b80370fea00d41c58381071a294c52b843d149d00d601c8a6f026600dc0bd825d014a29dc01887f1006a29fc01d85d5149e24b453980790e62294a03cc049072e0c4201dc133006e029453b80310a9200ea01bc037149e00d453f803914de04cc2f98ddf0262294c12b8397137a0cc41b84037806a29fc05b8a67006e298c2a980a514ee0e342ea803b98423d4a01bc03508e629fa01ac133014a29dc01a8a53006e298c01881330bb600e453780a514ee377c03c4037814a29dc01a8a53007601e4099803914de00dc36b85ef09063d2c37f8a671dda04cc01c8a6f1bbe43e40fd817a807700d401d8a528263029403c8a768077029453b803b00f31cbc535403b814a29dc2ea8a4f0b9e04cc01c8a6f1c8625a43c1873114e500d601c8a6f026600d401d8a4f0be601e201dc035014a29dc01d85d5026204cc0528a7713b2329c2ab8a56826300d401d85a5007229bc9ad878b02662f347a5834c8077029453b803914de1b5c12b8da50266298c018898700820da48de8164806b29ac01c8a6f04ae0cc40a483b30936125c0988035149e0e5c5f5922b0dbe34aa01aca63014a29dc0998035006e00ec1c685d50ffa17bc4ec89e300a631fc6e9812f14ce032473541318292298c01c8a6f0662029453b8133006a00dc01d8c391a66421c52b840f06f60e5c52785d5194e413c4ec89e314ce17bc0298c7f0c7e16d409781310cc203240ec8d730d710ece0a48a63007229bc12b80a514ee1c64676871b0dba1e2c1d98c391a662df452b840f072e210c52789ff0baa31d465343b3814a29dc01c8a6f007e356c3958a72829300e4537825702660ed424e83b317c504ce0528a77007229bc52f81490266294c1e78a4f0bae0e343fe89d913c6014c63f86e90bfa295c12b8c392162045c0a690f70cfa356c8f443b399da0eca438c6811ab50f3e1e7813314a6297c01c8a6f13b2014c77b86e8879f04cc5298a5f014a29dc01c8a6f079e29cc77b8a631fc21cac535803914de1b5c1bd80a514ee) (ReplayFast.packedGroup 6 0x3b47ed44f18dae2e34241932b17121b5c616825704ba08e40bd8d5d206a17dc0258a1301e2021c278807294272a9c509436f86de34aa231c6d7093a43f408b811508ee319c2314d4b8db642126a4d20112ad314e0e9905a940f05ec50347e58f060e12289cc9707560fb4629806b069e1f9c18d86130c221b940c185130fc90e162fb83849a8b237c4664c8587220982324c7731e1608dc3244bd5990a2c52223c37b207248da000c00900022f521a1c3430c6618bc5138884868728bc5868637110906c621c81b1088107be5868c8918aa31b45978b0d0bae035c6088a2f187e161c0f78447067e10ca0f7c0d70bae30442c286390c6e30fc1c38c891e8222944a7879506860d247b981ef10f50d0e2eb80d7070e322460885850c6e161c19f8943068611ba6a1c1d9220534ee2f18d3a9a7b370c5854d3b893a33b42b390fd231d34b613c8b789a2b0b446044d11890617bc2a38cf9098208cc0254d05986e03b42cf4cf9890617bc2a3903b00a23f6a673c265197f483c0094bef81d62a3c50a4bc5898a18b43084bbd8aa243f24a8c5d71f5124262a388730bf61b040ec81e5036a1f7441d82f9178922c62ee910c90eb2fc456d47e5992e27ac48f8845083225f41f68ab5030a30cc2ad8613197e3fcc18e8160874317c4641922918be2fbc7ae887485a3339c21783a105a23da4975871f25c90e861688b35074225447b48b3e874310bc67342d199ce17c46418ce719f20b442f883a08c77076c20c8cd889d70fb44f889ff192e207466d863514e10e867a4863a85a348a407e874b0fca13ac07382d107420fb42f883370c56195481d8c9701421b9415089f113e6106420b86610cca19a441889b7117224244588fc3164215745de8f291d8d22c63938ad511621d5c3668a5d09123e3c3854cf999ce1d2c91480fd0be22cfc56d830519f218ac64b87e513e61d5c4e287c9100a14cc24192dc99f3339c3a58adb06fa2cfc1f691dd1bca27c2168c5f10c7e4b34409855f05a2158c508817699cf17e4588889d0bf2339c679cf691625339e2fc872715a5336e3758f6f1159335e36f86dd01c24d9a668c5a9201d33360388de89967004c33e8f3282ab078c08581548bf315c491485f919662f24641850c99673da491489931966039c07e8ccd15da2bc43b387e51ecd333691485f91966320c6634cc9863226fc1bf80291f3a28aa663c0e709d603f2659c5f9190615c46638f6913260e8c636862f1f8632cc6648af0996748a407e8571074631b43178cb319972c743968ad4996719946594cc9992e27c44b3892519923e5462a8b1d04362b52664d223156e1cb45614cc79ed217e4641857108ae2df49754ba390220dde5d18fa30d260dda602cfaf192d2f56602846e89472f543494365a286128c87e83650b99226644c85828b6b261c2da499f8b9e267a65fc0ab03060582659cbd1196532ee0b18c33117100d606b8034996721044fe8c8f987e29ea5d5cbab1a2e1d1c3a4831f18e31334262828d14dd30267de83999ed20e6255ac6eb12fa22e24e1c9c303bd28664ba87948d3f33d434f8d109387229c47346e18a6e017c4b043998732227437047ff83aa2a62285d03b0b450e663ff86d70a163d741cc85f5031a120c2ff43998a160e649148f690a191ffe914850b0bf20e647ae88750ffd18ee2fa863a93334ad4809497983f609824abcb4d168e2d04366878d1aa5109e408808d084e3d82229c6d908a61bea194c3291431244e3ba90429207242445c48c1833236aa3f1c0d101b229ba1a2c81106891f5693d81528e2310543638319199915e659e872b1695050e0a184be8a732a0c3958594887f18ac06483b6870b120c1c28c2c850f1fc42ce4285893614fc25f426f901a0f42132c049072e09940398ab508ea09ac127922b181109ae14282bf050d099623f8539098107e61cb8dee8367244c096cc6d165e0e2c3fe89e5112e2ccc20c84e3145e276c61f806713b22f343cb81b30c6e222c4608cc308760f7457e83d5087e210c3c58845037a198463a897915d62c6c4f18c7f0ae2098c0fc8265158204b413789430e221b345954265864e179c0878b7f072627742e58db9218a0d6c3ea822f18e107e62a485791d4a04b456041b398da2cbc1c587fd13ca225c20c84e3145e276c61f8067163631d44bc89d9179a211466189570f2a198421f884313c631fc4f0881b133215243f187e712063a9456081b304d6099439d81f8933328bc44588c118da2cbc3fe89e318fe276c60f826f0e6e250a137c0ad01b609bc0d9495798da2cbc3fe89db187e00f2489cc6d165e0e2c3fe8b3313b22f3458d89130cc2224c65084171656210c3c58710922731b4597838b0ffa276c61f8b3313b22f34422803d166631b459787fd13b630fc5178d0b132d23962a585d11fc227645e6805305c21e5c4728ebd12fa255c4e180b3133123967f089d9179a1e5c4ed8c3f00ce279444b854b0ba20b844598661122607640ef86b911ca18ac83288849227019c04f89970f2a210c28c843e813f0fbc04f89ec91db3f844ec8bcd0f2e276c61f80670a9617441708c75195a292c5bc8417122504e65868f69165e03e40878b1b1b62174409c8ad7072e4aec2b0848915d60e047f841399ed22cbc5868b1b0ba236c407c85470bf60e2c3fe8c2f1fe2276c33084891822))) (q (ReplayFast.packedGroup 6 0xcd401b8a9d166614ac4128b2d110e2a9659488b198da2cbc397872115ae46545954887910e0622412cc6d165e04743e0873101161c944128ad6823b14bc5f28c6d165e047459983350f5e1ecc59688718e4a2caa2fecaeb01562bf208ec11d0bfa2b5a3decad718da2cbc397872916522cac2a387731e163fe44b745fd98da2cbc3c58661108227fc398872f0e5231d45968b29165621c40c4411d823a1e2c33085fd15fa210488f8a05112e1ef459881b307ba3d9c21c875305f21f1c5d68b2c8f7b17f457e80ab15d620f43de88b092b325642c947bda1621ef43da89598fd62ac2458cc6d165e17f457e80ab15d62ca485888518e422caa2fecc6d165e20f4297878b0cc20cb40d9884113fe31d43fe85cf10a222c459586a30f7e1c842fe8b2921be40c42a385c3022a239623b84b69163095c5528d5a90a331b459787b523ea022c020827a8f7b164c85887b4823b214459986a10d4a1e2c3308c6d165e28bc42089ff13fa31d461f89b30f7a21cc59881b311622ca439080691656356c08e868114f6207458d8bb109c22a0444788e4916331b45978873166206cc3fe869b0312169401b87ab16561ca456b88b1161a175c6168ac0854f0a9c67247bd965a1e2c6368b2f10a22ccc330884113fe31d434d86a10a5e2f9c58d827b0bfa1ef44ac87311fc2022c56b8051161925666368b2f07160e344ac4be7806e0bcc4ca4be585ea43d24accad712b22b024cacb2d18da2cbc392808b17ca2caa4acc25721a923662a387d6899f1d243a686d309c214444ac84ce904b4d6c595467198da2cbc394872f1656142c59444798eda22121c2cd3b16550dde07785f31a810b660bd8479140d088e114835902f616720f6cc6d165e0e2c1c68ad707622b020d9c1b306f631b4597838b071a2b5c56084491652284c2b08b2c836731b4597838115d506b62fb8ce6831331b45978b1b03122b5c1c58fe1161a1ca42858b2a831331b45978b1b035a3f844478189161a2b043bb8384835b31b45978381071a2bac560823517de4ad20c4cc6d165e2c6c3fe8fe10b9e2c3481d805082c70e9c5998d8f10da0dda096c8c107950306406886714c2030442e87b3066902ae1d3831907ae04b4055911f166631b4597873104462b5a055c3d718da2cbc1c081b313ca225c21d831913b632241a48189025a39241558cb9125e0ee468c81ed035a02ac0b188d911e21cac11041b3825a0f5c18c8c6d165e0e0439587250ffa1cc45948b2b15ae142c58685d11f922c6c77b8ac0825b0f5c1d38c6d165e0e04596812d1666447c16788a11c2a313c0c1843b0872330c16988a7132a0b640d9867085b331b4597812d16660e9c88f82cf11420f5c1c08e15189e060c21c82d30876330c3fe882514ce1cbc3948fe116522cac2858b0c83070f5c18c893d1276249449783490772346416c81b90156060c65d482598da2cbc0968b33074e447c1678c4f1c2a22841eb83811986209449d84390a320b4c471891514ce0c1c2ea805903bd20961eb8319191224bc1a483b91a3204a416c84f4859f0f5c18c838113fe27f45028925125e225c65c83490772346421d82ab087209b40c482cf035a02ac639412d965a0e9c6368b2f025a21b433f8335163620942a3830b06be2b5c5d3c729165504b65968ba703b231b45978381025a2cc400289db0ffa173c4368be6974f0f5c18c83a718da2cbc1c0812d1662001449d844105f2209458d8ba7161a3f245608be390da43925d3cb1b173721b42ed8c23021e151c5d3482598da2cbc1c081b30ffa173c2ea886d1582151c61887df0f5e0cd47d0801284471f046368b2f0e4a022c595850b26ba2c347e48ac0836706cc1118224855f2454183422598da2cbc1c08afd06320f5c4ed8c890692279444b89d9179a24bc599911f0cde10e421d8d19031224b40558eda84472bf44ed80051662198409641b395fa276c4ec8005179a2cc470a8c81166504b67ef8b9b0f6d01566368b2f158234944ed8c3f1822083c09683ed16f201543a98a90825b1b8c41285a518da2cbc5608d2513b630fc03389d9179a26cc1c68571041e28bc5758c6707aa0abc1ee879511522bf44798327044a088c5f1836103e203d46308b33036604b44ba88410a221d42633c6e3041e31b45978a2f13da1d4c1588e8b11522cac4798729044930b62f3881718da2cbc2b880491dee2cac3928721165a2ca42a392bb1d0e126465f85e70d0204340f186b9029e069432f4aa78e422ca24a0cc6d165e043c4ee8b7f072625044d18ad715321ca45468b2a904b31b4597803d13e231d469287fd15820dec1c5838115ae250457544ed8ba218dc1c083330ffa13b441289da942731b43958b2e93971ff44ec82e11166061a3e6cb2316162ba457d9343157d17fe87e85cc8beb163c1e4459f9ab643e22c7cd070535142e0c6910089e3120c5c4822f031a4cac36b8c2d20a64b642d093071a9e021a0c6c58f16c6120c9958ee30fea13c42cf818d0a1617dc1d2459f8fea13c42c78b631dc61f34025859f0bea0e922cfc4830dae167c2ff47cd8b1e120c99586d7185a17dc82985a28b1f2d8c241932b17123b8c11c90f91b4e1fd436b8c2d0b1e1f344e581370f6e47a24e5c7f50dae30b45b1848326562e24771823921f2163c3e684f102f6272c96c924707491f3624187830f9a) (q (ReplayFast.packedGroup 6 0x14458d85d10ffa279444b8fcd13b22f344ed8c3f16661e5c3c88be681ef015407b8a13165103de07b80550f8231b40b18877107a2cc40288b2f163606cc7f089db187e103c2b880f30e621c9456b8b2b0eae4774219897315d60f542b48d8f064e382c47083cb207a376a0c4c1bb037e3af20b1c05118da2cbc58d80f70366103c4338b33223e2034196818902c618ac5db882f10560ccc1e5846505721c0a0b1c0f710ce2ccc88f8c6d165e01543e0816307fa0ffc045805518da2cbc392838f1655058e07b88671666447c196880d00a2103c2b883cb10720af40b18b2b03121b5c28d858e831331b4597888700a9058e6368b2f0e4a015207bc1b301ee2cc40b18189176e0ff420085fc831303dc598840f01e60624599906d10b9062607b8b3118da2cbc02a87c1223e3834045416381ee2cc40288c6d165e2c6c7f089db1366103c0798e23081e01543e08b33223e0cb440683cb0ab20a2c7798bb3165103de6368b2f00aa03dc1ea83ed15d61cc456b8c6d165e01543e08ccf011503de0288c6d165e015458d8e671fc101566368b2f00a215c40798b2d01ee06cc1128b2900aa2ccc436807515fa0f740b18b1b031217444ed89e513da30fc44b876500ce2fec1a18917056602c421d840f10be1e9c5d342b3965a03dc1128b2902c606244ed8c3f00aa2ccc03a8afd17f621b431580f31a85058e5968c6d00aa03dc0288b2f166621b48728ac11a4a276c61f816280ab0acc02a8384856708945948b2d01ee31b45978051145e2c6c0c489db13b230fc5e692110f2e21341f78ee880ab08945948b2d01ee06cc6368051165e28bc3948ad70b36015458d818911da0acc42d8aea80ab089459480f718da2cb402880f3165e19c45608d250bae276c15980551912216c62a8aea8ce32ef4752459b98da2cb402880f3165e27c44f58c75179a34944ca8be11582103c0878e9b20c50ace4f2889713b22f3407b805100ce06cc2b88afd223e0f74159422581ee06cc6368b2f00a228bc11287fd13b6276461f8bcd0b3619c459987bd80d24844646467198da2cbc59680f7036608943fe89db187e1b8c03a8afd0b8709e44b9459b96360e146368721165d08966368051165e174458d8d3b10a1042608489ec81ef2cc407b8c6d165a242459740f7965a21cc2cd8b3301ee27645e682251f62447a09cc5470bc63cca07bcb2d10e631b459780510ae203cc7f087fd1a4a2c6c2e78ac10f7a151c90786bf027225041cb804903c6268c07b4225965a21cc2cd8b33044a2c6c69d8be1165516fe08b85cc844b2cb4439859b1666210c3c582250b261fac3cc8b2b18d21ef2112c05118da2cbc5968fe110e6166c599884515d63ec411242b38876207421c881f14060d0c49641638a8e2ccc43685e302c636cc65a8afc84f717cc1c982b280a309ec5958c6d165e170c58685ef0a8e16fc5948483098219c456b8051009240ec68887778eee3b222dfcc6d165e214413dcb0d0bde03cc6368b2f0a1633d45948b1b04f6151c33c90c3166203a40d985bf1bf620944f88c75111e2b041d88397224920966628b7907aa0d5c57545bf961a19c456b427b961a142c45841ed87f60d5a0a3c965166504762a3886d190d03ce6368b2f0cc204744128147163616fc472827b03662d645958be5165207b4447872f15822b5c95d80f31a6507b6330811d028e16fc4728b3303da2d645958be51652151c636827b163620944ed89d9187e2f340348e150f2e25f457e832d17ce2c342f790c3154a14ac07980131b5a0de41b98d33039e2fa40bd836a97d3038c04383a497cf06cc6368b2f163628bc5ca85d100ce272a5f2c1b318da2cbc58d850b161a2abc4654b598b7e239459981470cc22fa44ca4aa782f64384503499598da2cbc0c48aa683db31b459785bf03da24261bd838b07020e3456b8aeb0ac22b020f6c1ed16622d644ec8bcd0b7e239459986611c2a26520f6cb3118da2cbc4728b330b7e051c58d811d0cc217442ea8b0d15823ec474f8afd1c2a02ac5028aeb112e07b44844b5998da1ff459748e58b7e21b434283350d06051c58d8825023a31b4597859b211a2cc457e81b307ba02ac57590a715ae19c458685d113da1d4c46c45bf965a16fc5958c6d0e4a2cba2dfc5bf16660cd408e825f21f222c6636808b165d221e3958b2890e317bc6a68b588b871c9459645bf98da2cbc5968147163606cc2df8fe10e621c94586808b15ae2cac5b191008b7f349c5964147806e051c4388b2c8b7b1f6435287da828f221c59881b318da2cbc33f8b33104a1984517814715fa447c70a80ab07ba385c72c89ff140a2bac2778c75112e2dfc3fe843b14062b042eb81dd11d5051e6368b2f0cfe2ccc01b8825023a19841968be50b8616f42df810f11ca22c40a38ac10fd62ca45958bf113fe40d463a8d2516192f966368b2f21be0de456b825f174d239633e8037104a04742e185bd156222c414c8b29022a151c4724ab1865a0e7c54ec8c107a5221e01b8825110e21cc54e8aeb214e1ef254ec887015626567d88afc910f2cb401b8871932a31b4597825f10e120964128429104a0bc404881d5023a19846368b2f16661a5454e8b29110e2bf40558e1515d627fc87c89dd18ea2cac56087291a4a2b5c2ab8b0c953b31b4597872121ee2caa443c41f104b0754207811d0cc2) (ReplayFast.packedGroup 6 0x424c03a81fd052e1b6c0098119175216e40a090af1fda0e6427f85030e01050663080f5065104ee408833521260a5c19680b7084602144fc84fb021604ec0a08209002513ee00b807503fa0a5c19680b7084602144fc83a50db637ac53444278ffa276c4d98c3f016e01448fd862f00f21d5c89c41c388460cb440880b7038613ec849842701160a6419a4427802e0cb4211850d06f22d342da82db04be109a2dac4fb0b570cd4849450d88460cb440880b70a1a005c07c84fb212619840e18b4d08460cb440880b701222ac4175829513f20dec2d58c5b236636ac0cd867f164a40bc61781410ac62c5a2d5c0b71022108c0488ab105d627e41bd829501f213ec53090930b5610341c983550b6916ae00b84fb14c202dc408842301222ac417589f906f60a5407c90930cc22d340d181a70bbe48ac08781410ac616aa2efc0f90b6b3a3c00b8661169a1a8433f8bf90b572c946178b1689f7070c211832d102213ec2d585b51ec20bbc61245b5816e36ac03681991b3e2e422d5c017169a108c19683791a3a1eb43d8937c89f7070c211832d102202dc045820309f60de2045c3cb01160f4a27dc1c3212e2d0c17780130f5a13ea104c3990746082400c8c6089f7005c9b88b4c8387108c1968811016e023c04681c303a6072c5589093250229fc1e6801f0416021427d8fb7147216ac87d90b105064c4c25587028b57005c5a48ca9169913ee3e586fc8387108c196881106f2070c84982bb039e080c61241c3802e0cb42118379169a20440e189ef049e36b4213cae10e522d0a0e1c32d08460de40468811003a1b6402a842702ce070c27d8713219a11dc37d8ddb07960184164807309fa0f3c35c44fb811e0cb400e842306e60de404687b904c20e5c01043b381be031a13bc33510c1059643686bc804321b42cd8b430a8e05941d98d850f5a00820b2c86d0b362d0c215868510ba1fbc6be85ab002e21b404681a115962d341c6854700ea2c1c342842b10ba02dc35f86bd0bc617bc3158f6504ee2c9458b904b09f62bd48d291f1034a08a40b244fb86320f5c4514277885621743f780b706e60de40eb8277033613ec32f45ab802e2d340e281e1222e0dcc1398a150e422cea0d6cbd710de1ebc00941a180920e5c05b85470bf60cd40aa86bf0d6e13040d084ff035a197a1d9c3b317ae10a421587b70a82178c65943b39596201c3668075160e02dc0288b250aa6151c6c287df0fae0cd46fc830d08562f2c58b83b30eba2bd21d9c7eb072240e45e783b28b371e9c63487eb100d163e05a84cd098a16d20afc017147e2c140af815b056515a62fb845c885f095c19886d717190e865728b07195a0d0a1cac0b700a10aa63a48c1b0e8d03f63f98cd681cf05741de4017913a30242fc8395002e039c569899315ce48a407e82a912763c4c67943959ed210bc62f83950742302491480fd002e039c8e291b518be0dec6638acf15da105463c43a18a160e8228dc259006d0e6e4818292873314bc29186b8802f005c28d8399072a0e6c63d451b98be0e62286cf611b5610de036819926690e8e0d3840c802f48a400b42d19f6e074c84940859022080c10288c11849005e60480fd073217c404282d10e960e8c00b8c8304f201441cc8aed16f227ac5e684371eba201221bcb37005e1a7c66543a38a160e621a6c9d3240e0f22168c39907420e6416880850be2300c5764085873210bc04280511ed20e645be86e304f21fac609874b17a21b8c07e89930b562dd451083a313fa1d0c57840858dc60e6402880fd0ff2021421b850d069a1d2c7e18b2111ee2bc413c8b7913d62f345498a20869b1b8c68a834d1ed23df21a6c50d07320d345be450d885e0e6221bc399085e03f404287670dc60e642f88c030f8201443fc8ccb15260e8e51089fd187e2de431240858dc63da41cc85f10aba343c7e1842f1bae012c2ef869f083e34547be8085189a0bac5584399a45222747de83990bf20e8c2f28bc90a1a10dc8ba43a3874622747de839901fa17e46f1851b15a63da4589872d0a1a381228dc5f901fa3da435344af842221f222bc983201d10de97d845687ff0c640ae88df25790e3e0128027069d0e1623285048687039c58242b981fa2d3a159c4cd098a29ba151c415125a10dc619888505463baa112c393064a366c30584ae83df09744eb90fd188603820dfc5dd1d8d06ee36d86d7151e48ac1c989988367253445c41af8b8a126400941638dbe4dda0a3c6d91cad03de18e888081e71d941f289ec815708bc5c4408b8332006202ac1cf084d0146028805501e631b459787310e4a2b5c0a68b2a80a331b459780550f82022c0558aeb18da2cbc028837b07160e3456b8449158101460558aeb02c62cc43078b3301ee31b45978051163601547018fe08157058c59880f718da2cbc0288b1b0ba22e5402a8a2f070202ac7f08afd13b627644f2880d18222f3402988971d8a06cc0dd8b29028e257432b877d10ce20e459983d51f8a31bc21c80a30cde06bc2d841bb98da2cbc3958054836731b459780550f821374045814798da2cbc02a80ab15fa058c598907b00a22c6c1c08fe113b22f3440680f70ab2219c0a3416382c6014402a8a13165231b45978b1b0ba206cc3fe89db172a15c4398872515ae2cac9ae8e35158207bc575416380aa03dc0d98c6d165e)))) (q (q (ReplayFast.packedGroup 6 0x5c77a45b9802e40fa2dac0170d1916c600b8fd88b57005c75c4563802e4442295c0172521148600b8e788a1b005c92844fb802e3a5225dc017240112e600b8b5688c3005c8a84437802e4682219c017227d109e00b914a878f005c55043a5802e29321ccc01707490e1600b887685b7005c56f42d1802e28fa165c017168d0aee00b8b4c84ef005c5914261802e2c52104c01715e5081e00b8ac8840b005c5a04203802e2ce20fec01716a506e6308861703723dc20cbc7fd0e420e04576418d8e422b120a0c5531c3104b602485fb1f2d02de0ad87948117181c1dd40858192053a02ac07908460cb440880b700aa0234042837924420bac12f83cb07a621a40cc801a810b01540488423102202dc55882ef212619fc00b8055016e2044048842315620bbc849829905d60a2c0428079065a01d434d86a50d4244ac3c0808b0fee11840968b4d164605049008af31a92207409386dd13e2167491589671ace2c547ca8ac88283005c05b80511646154c4fc832d07262efc5c291a109f60e147f6412d802e01e402a80b7102202442118ab105de424c03a912b010a1a8434d866105d627e41bd80f9065a04b41c98bbf170a46841ea8140825b005c02a808b00f202dc408809108462ac4177909300ea44ac04286a10d36198417589f906f603e4196812d05960e5c1e68d5107aa16748d081419fb227b46178b24825b005c03c807526ad022e05b88110122108c55882ef2126021435086a505d627e414c80c308aa116c747813f09710216046809108460cb440880b714c241541778ab080ab0cb44088423032e0f341ea8055016e022c0a0828b00f202140e1878b0b55021619680b708460154408808b010a27e40cb83cd07aa0dec0a0820b0fee04b41458079031a0e4c74790930f1607f4009811704063f1a0fec04b011e14b429181190b7212fa0c6c017065a02dc21180551022022c04289f90282082c3fb812d051607f41d2810b225a41fc0c68276832f0cb405b842300aa204404580850282082c3fb812d051607f40e58dab225a01bc0cb907f22b216ac0c6c01700f21eb483b8d49169904b605b812d18c206346d5412d88460ebc1cb8e8f21261e2c1c8837b065a02dc04288110282082c14581fd052e01e41ea8b71074604b408b81c30406008497c420384f227b48448a828387005c5a69089167104b6896812d0231063621183af072e3a3c849832d016e02144088141041607f40e5827d2486066c896812d8b720e62045cf61031a04b202ac07908460cb440880b706f2015412b824f1ec201d46b48869086e006a02ac32d08460de440880550fee081c130870f04ed0156196842306f2204405b805504c2080c04583d300ea35a202ac32d08460dcc4088dad1ec2031422a845b00aa0a6c1e5819900e610341c9804b0a8612ea02ac4231b5a0cb403c80b700da006c02a90930f4e04ee00b935680f3108c196881100f20de41048205172231841758ddb003e04ec13086d70dce1c0422a80c48277005c03c832d08460de44088209040a2e441758ddb053601c403682b70276007c1458c6106e60dec0e1825707220e5c6b487030dfa09dc6a480130fe21e2c297852d0b9a120c00b91a1084d04ee196842306f2204409d93530fe21b6453b80130f5a424c29087da84130cb4211807906f22044104820305d60f1c7b04209865a108c03c837306f2204403a82db05921e1c28082bb1b5a095c1048b888577005c05b8811065a108c03a83d31ad2022c0cc801b0176031416d82c90f0e140428183d500f20dcc1bd81c30b424bbc1c882bb05a10b6e03a832d084620441e9819907aa01e41b9837b06f2070c05b843305b6095c1c88397049e09cc6b4840d04ee1c0c00d80130a5e14b423280c50b9a3bfc00b80b7107a3abc8d084fb0ffa276c61f8d7a89f7005c5a38d6717162c52219c01700ea0cb4211881107a606641ea807906e60dec1bc81c3016e0aec21984fb1ad2022c00d8d1d20aa082405d90930d361a8437e828705a30b4498f44fb865a108c03c8379086620441e98dad0dae097c37d801308ee05c2219c423065a204405b808f0122022c13087b10dae200484942bb865a108c40883d306f202dc219808b057602447bc826088670cb44088d6918b22e5a15dc32d08460de468e867f212508261a98c4a8277204413087a7104e424c29582bb20e101e6211832d102202dc03c8a9d079501e609d8423065a204405b818d05de220c00b832d016e2044211813b031a0bbc53082eb00f20f341ea89f906f6424c3308295051603e40e1883d0d361a8433f8209214e495c1cb8d5112ae3a3c5fc8eaf23421ff44ed89d9187e014c40f85b11a79082600b837b016e082491586d90ac60b4438b895685a300ec4ed8c3f103e0b446284209802e0dec04680f9016e014481783a5184e281c4ab91a10076276c4ec8c3f00a6207c70f8d3c80f304ec05b8dab033646cc0ac8811065a108c0c682eb13f20dec1778a61212619840e18051107a01d4350867f0ac60b2c0168eaf0726082401d89db126a184c03c82d18e621702104c017016e01445a392011ace26bc219418d9ec20a6c0368daa8277108c1968811016e050414c813a8283441c045413b816e204403a813b14b2050408b82d1031a23820a0c32d016e108c04289f902760e4c4088a59066a) (q (ReplayFast.packedGroup 6 0x10e021910894b3023400f81fe8d0f25d442142f18d161a1c00941ef864a0e4c5bf82f113ba043c6cb81ee90ab1fbc419484f8c3e45f402847879d0a35d48e586228d671b7c36e80e28c2b08241bd837d0f0e0b6a0c3c79f0f421ce430a815d02b6061a073c73b01ce25d222dc93508b61334308445b926a250c796831f130d039622d88090fd6039404780910f6243c452c40e58d26116c40486b301ca44ac858811c81cb116c3f687eb0ea61a4c42787b30026287423b84810dfa08bc072484f8d26116c3f587ed0e2a213c73a8012909f1d4c50e90f9092e120437e825d01cb08dc03980e512d11ace3db845b08562154427842910121aca22dc45b14c21edc3d890d886cb1edc3d884a306c92986429845a8eab0b2c3aa820290a7219c2c6445b88b6163488787b708561ec4359d0f10ea61ea4895445b88b61edc359885314b3242489548538856214c21490f092a30cbc06183748d6b1b7c36e8325072648ac84380fc88b71a4c19284f108b61ace36b886d225513c62518f7910c240b462c801288b71a4c436845b04be0cd422d825d2256357485888610f621c4c68e8bf326361154025803f018a075c35986b5097d116e192845b0fee460443087a709e244aa22dc39508b615bc674445b864a0dc41c985c1107a3abc1bc80f92162116c5928ae115960aec58b895113b2014c2d984890e31116e192837904f23574061845b0e31293e3ab82ca949b2c9415d88cb162d1a4e3f2869315e226f6436859b02391a4e3e08a4d15da293c4de8af50fca08241ca850b0d262b9c5298fe313e231d47f08d2515d23bdc55c4a5386f610ba4deca4f0fca202443389bd0b19025e36b8096949f08243988ace949b1cac1044a49893a33b47ab47cd8f9a2bba3f2c20915de1f345778801149232045268ae70eef1ddc4a087e48eef34443bb8cf8949b2bd48e28209072a400c4f8872918ea2b3c69281a1157129264008fb100f11a4e57a862b0c5e48b4573449f8d26045c08a85c5093e004a522c337070e21440028aca948315347d790028b3f2a642cf4a398632474207ec6d701f912b61928a3f06ea0dc483a836903a21b5c36e8127002634241ae841f095a28e43bc9130947f1b7c12e8b8c94730e4421784ad209201cc3c4840306ad28be40585928bd3178c01b85e900250bc64ee82f116fd284e9078694940f079432286b8932717ec132863f2541205640585f30abe264a34ac0370ce1199e4f588d683731f9c0dc4423a1ca2aaa1b6c5270ccd07060ed81c086d30da41b641bb8db206ea060c4230181180630086948cbf180440a46278c02197a00cc6010031006e300801a8adf18042b744d98c02136226dc60109b5014631380508c3f187c02846238c4601424fcd19300a105de0bb805082db05b402844d589aa0142323c64700a1192e325805082d305a4028416f82de01420bac17500a1186e30d805089a7134c028468b8d16014233dc67b00a119de33b80508ceb19d402846458c8a0142321c64300a1190632080508c7f18fc02846878d0e0142268c4d100a115ae2b580508acb1594028455f8abe0142405c80b00a1204e409805093170e3c4c549af87ae33224ccc6df1bed1a360148a4e8ccf17ec99845f7a4ba1a32132c5f704c9070633381c0932b01bc71748d18bae23424c9c8731491260e40692f6876743f41d941358bde04d21b7c54d17890db61b6836e8fc700943f1445d8a1611724b4c0e918c50f3e1c98f3e81f70f3c25b4003800603ea2b0c3930ac1255e0138a52929b00a452243c38bf60f0a005c02900150cae894827683770cac0dd40c19f6203021cfc32d073d122e2ee848a8f531ea46f949418bee25a2499c6db2331245e2f1922e92131ea460e4903872240e247bc5ef170123b636d8a68837f15740df4449873a1122472ca830405238654382049183334c13b48b18d0231f2401c8671005228e36d8c2a913b1b7c89b48879dce0b2a441cce104c121de990820890df49d41024869a5f20aea428d277068520be94482ba905746a415c48259f8e0aea408ce09057120165ad826090032d7c10447ff838e42ba3fdce1b05b51fe65d282d08c53154487e8b6682ab01242fd81550c511d766ad87868c53095c02484b0824b01240924621a0c61ffc3ae45258c420142258c331210e049491d8f0084d718a4028419594821ada092c257066231dc1358ca51b5d022e3c0838d157249d470e837b024a01440ca810f0aa243f475286610cfe00dc8d492c304a612c46ac88410eba103c57291c513fa0c5c32e892f011638b20cac125071a2ae470e8195258606846b04125a4ea04945ae419595d249d470e8051071a2ae40ca8af716be0686907886d0341065651089ff049601242fd819509123e645ae41958cca1fec6e84125871a2ae493a8e1d06f6049402492bb0a8e17ec7cb84c10cee149429682c722da188435c819500e612043e6c72115d91e1e12b90f918d21fcc892478195ea0e0415d475d821e0e5c1ba46a58fe61b7c12f86dd0d491d2e36c86db02291c3e16586e7840a1a9e39382da8d4b04541bc43b3a4f60eca00bc0171d511a7e00b8be88d1b005c3e64685802e2f52312c01714f1181e00b89568bfb005c539411f802e047a11fc017047d17e600b8f08819f005c06745f1802e24ca2f2c0172149177e00b8cea8b83) (ReplayFast.packedGroup 6 0x18ac11b83f70c36218c8ac827708ca03242a585888e0318ac2f282610a0e0244038854d11be1c0442d830f0fb614b425f84b70096120439bc39324311c0615d82b90cba082425d8c97063a0c6c2ef80a113e619ac20b89b70736047c26687508d5b0aec15c8541012218ac3a987770bca0cb41a2827711b237f429686ad00e210144b7885b09751ab63158b231026303c15b82c1262203ec1e8840f08ee05dc05086db25ae12ea1a2c08f1346043c09c430993e227fc54341e1816e1d4c43687ad11b102de58a80b6830f3fe474540b7816e1a6434d86610c561d4c13081870cea19fc01b86810a9a07845db83090fc107863a990c7057214ac15d89e7040a005c5f885e513fa3f9417787d6830f02dc0f0818719020cd43d393410a55061e05b8661030e098413b854b0d321a6c31582d10ea60ae414a8bb701b60a8410185f90ebe3ec41a1841508b627f4425878b0fad0a5613080b50575061e315818683c302dc34c869b0cc218ac0f08187872a190c5918187057107863a9819b0c021a8c3eb419b8ea60cd43d788d8816f02dc14a82b910da1edc6be924f162a078405b80db052a0ae44368345072a01c43db885f0f5e004c6be834304c209dc315875300e6066c66f82070f9e0824306c12315ad0f0664e89a480e301c40368626852b2c540f080b701b60aec13b82610c5602d43208b23052a325c40f8bfb04120f541928343046e1434409915906b63b347c84295857602d40c3866d0cde20f42a589f113d6259c14a83430bca1cdc00b92690dae4b5c10442958a960b443a9832d0a1a204c7c8817500260b3414a88ad073e29c41628fed041203645484187857620f470b8343065a14344098f9102ea004c14a8309073e0f542ef878b2336005a05ac54b05a2199470b8343065a14340c3820901ce0f541f88a7111aa0ef44ff89fd049624d47f286130c221cf44a180b502c206ac64f8013040e0bac1c9813706b90ef64be8a6481cf199420280e7103d061e33283ed192e1014073d0e313d5036e371826104ee152c31587c105a2205c64088730c862edc32c895d05720a841a18665082a036c10483d706320f04239836f0e7e262448e83b881b7164c11b87eb142902de58a826103c209dc2a5862b05a214ac10185f91902190c5db875f0ec20ae433284731f620d0c20a845b06320c8418f89fd10961cec3d0879f030e26144c48967123a036c1de80e7016d036e2a583db14b622944a688b9117e16240e080da88e7237c4c286130c22056439c8f59081e10541a1832d101a3e420f0cb1504c218ac168875303c214ac1018c8110e6190c3af8761057211cc3f68fb10b2620d41a1820907aa105418c829d159111ce5958ea510e604e20f0c75303c211cc69d88730c0b320427fc7bf11b111ce2f1808d176e21cc3a984731d4a043c3fa90fd09fe172c86084a7218d11ce43985471e65078658a82610c561d4c15d8b291646078400989e7059a11cc10282b9002e1794196850d09fe043c3a582070e02181430682ef05c62cb42e2848912261ab43ec4b2d8d561aa43eb460d85a22f4c30648a3914624cc1cc460580261fb487e829923b618141cf88a3240d244e166826105a21d4c30682ef2639183632e86cd0a9a1d8c3b289131786064c8ea884083271d94334866b00fe22b44878a711f1e0fc403380d503ba27cc4fa8193136e18343a849138a9a269c53586691fc91c0617982e50e021ab43ed470185e6236227fc37904b20bcc17290fd0b8e1aac35487dc83c31d4c58a8b2916460aec315808d022e244c0f0862709fe1c0443687b71afa1bea380c20505760ae400b85e5065a14341bc837304861c0440f89f110622f0c24480990b991c061ea84bb1b820e444bc870083c306ac31582d102fe07840cd8a7103ae14342158343057225d432e4913822e06ac58a8753057618ac168891302fe07840cd8a7103ae103c286836506860ae41ee89750141244e36b8b291646244c3134b298c5601c40368c6b0c4e3a941038b291657178c6874b29872a0ae403882bb04c2004c4f380170bca0cb4286829510260f2c1ea82c51fda207c10489f101ae0dfc4b3892506921f9c548ca910b1111ce3db847290bf21b442f4b238c8219140394b1b897e14b47cb4b158ca61ddc2954b0d8a8214bc3eb4b05a49e01ca57ec5410cee1af2579c81302ea19ec575c3cd0fea188a56fc64309492b5e96b89878a8e25ba3b8c20f0df91d060b485248c2f198431143c18a9a1dc4318815b053a24c44c283c10e82185a14ec54d1d3a237c36a873f0e7a261c14e4ac9926227fc1dd83b902ba056c39d828f0f2a212c33488ac958335d429245fd8bfa17821e7c3931fce0f3a278c36509e129e636b8aa126b6095c86686fb0f6211445da87b701d200fc1bc47ab820e204c00989d11a0e29e238dc2570ad90bc6178862284ab1b5c3d5825506161c6c3ed84a70df52ac6186903295570f541eb8ccf0411186e2b28813065a3554508861b05da29fc178849924112a9612183790e961fda550c6db1b150e6e16b839a88fb1b6423e86fa953b22b44dd4a8f8dae4bd2543c99717c12a0e87e8e7294f305dc1e94a7780aa0d0a4ddc75b0eb21e523b8c05f13761dc2539c6d71211051e0a380868fa735743e9851e94df1d44534c4c30c3d186e0bb861b0db21fda530c37d05b5))) (q (q (ReplayFast.packedGroup 6 0x72e13b81690576015415c80170eee151c46c82610d7a1adc3f086a30bf60ba492181e7002601b4294896f0a4a216c25d85ec829705a40e5834300aa151c46c86bd0d6e1a8c0a541e1902605dc31141cf90ba201c3d687b6839705a41d384070c1a0c9436d81bb220642bc3ff808d038a445c6428e3e838f1fac3064169840a1b3464088731076257415c88330686005c3f5880b082a1ddc130854d038e09dc33281691eb1071e439883310160814366883b12ba320415c8017038e1ddc130854d06860f5475282070396073c35e85451b36082418c89de839f21cc64086b1215e1a8c73141cb9d4a343c85786ba838f320415c887312ba0d0c20a82050cc2212c4fe877710e620cc40587eb12ba0d0c41d868502d30c64823820881b702dc3a9852b10e620ec06d8b0d0a82023c43986bd0d6e052e2fd90ae81b700fc3a9852b10e618142958753016e02344398855107632042a390c702961f7417980da829721cc2a390c7011a215441d8c8105ca036e06d814b0c02178c1bc86c1021e42ba0a5c873038d039e439883b173a068c0a58134813302dc3a98e0f0a56039c3a980b7007e383c15d87650ec6026209fc77704c102662a08507012202d470782bb0572005c3f8820505a21bf437d820f003e115404c80c317be2a84117830f04121f6c2978777249e09840398309124a315410385fb254102663f886fd012202d415c87f5027e02644bc81fb04ee09cc091817b0ad60dcc1048261081e3b7a09fc7f10df6115437e8541016a0ae43fa837906ea103c890884313fa30fc09f8777249e268c13081690ade2f7c117867700e60e642fd8a0682d31fd43f6856b018a355c801413f8fe2048c115820902f615ac2c0826081cf00fc05a82b9002e1d4c0738873057604fc00987bf03960aec05a82b90fea1fb43f886fd003e05a41a18a59220e0b140f0843082d31fc40b488a0839702d415c87f1081e1434421834302d327f400282090a8e048c96b877e827f04fc17382f5213d04fe3fa87f10a8e1bec22a81690fb60b8c172837906e2030c45185fb021e04fc7cb41698fea0bbc179837906e2030c45185fb021e04fc58d40e7807e1d4c5b580e6827b1fd487e8299233e096477d810f1145039e27f80b58fda21b47da92850f6e0bea01fc13d0a560aec36b86ad02d24b5c119822d097600fc2a4817b0ad643f413082770c5e039c08e82b8807f04f429586ad02d208cc36b82bf0ea61c04046801f06a602dc01f86d7143a151c08e873b0fb500fe09e852b0d5a05a411682330dae4b5c03687530e02023404782bb016e209c3d382b9143a35d401f8261016a00dc14a867a816b1d4c05b813d0a561ab436b870102d201b496b8233045a209c3d382bb06a6023400f808f143a35d401f826105b608241be820f016a0e7c30f915d068502d63a980b7027a14ac35686d70e0205a403692d7046608b441387a705760d4c046801f011e28746ba803f05720b6c104837d041e02d41a1865f082a2f1c292892102b22fd468c403f811e1b5c23e80e9007e1fdc0e581cf018e149434f865f0a1a0dca0e7c9f902e2197a0e5c67b039e263c1a6865e82d304f429587770ea604f429586d70d5a1c0439c87a7143a151c15c80b702d21fd40e58713222e12a434b898f0d71072e1308753027a14ac36b86ad0e02023c15d871919da026414a856a82d31d4c09e852b0dae1ab4380808f05760d4c046801f0e721e9c50e8d75057202dc39d90cd0e3233b411c8d5d016a197c33d852502d211ec4fc40b584c2023c40984210c5e0f2405a81cf0396173413b473b811e35d4389845101d21fdc0e68421200e0f220e6c65f0cf614940b48d87039a0de239cc6d70e020234634830f213d1c066ad8c691cea004c2a088570fb51ab609e852b0ea63a2a34ec00525bd0a5614a827686a704f4295875306a63a2a34bc4a70e260de433ec4a918a50d4e09e852b03a61d4c09e852b016e0d4c69d8277058a1ddc13082bb011e023400f8431066e357411780e50ad60ae414ac62f052910c60478407081a0cb4286915286a728740e9808f1aea35dc1628a1d03a61fbc3f686d70a8e493c4078073033e25a41178ced154228fc25484ab0732314c0a741e186a60dca0e9c6d70c99071e4058832827b02dc3a98873107604f40a5c2c1175904f62a3875310e61f843a98873016e1ea409e830b0026052c0ea81d31a65052e35e81c5038e34ca09ec75310e625ba06dc6bd0d6e42bc0a5813c816f1d4c05b843110e61ea421886430ca609845db887303c20ae405b862b040a005c06d867d0cca0d1413b467d8d9a0a84168826f08e73ec41a1426f8a9a105442589fd126a0dbc22d40db840a1b340f082b9002e10c4321865304c215345db82a110e602dc31587530cc247ac33e8473056e0b0406d831704061d7c13789fd1096103c20a8cc1068509be2a682d1126a116c796834302b209ba218c0b70a5629cc356869d0d2e10c2356c1e10a560ae405b80170d5a1aac3578430896f07a40fa90fd1b9a2f0a218c2050d9a078415c801705761d8c3b2852b016e1504283862b05a21d4c3bb82610bca0c2419689670e02190459188130e72082425d85df0142103c20c8d910862105c44981f91f2a081a218c8130a0e0244168875305b60bf49888893115a1f6c2a58a710a5a036421884b68e73) (ReplayFast.packedGroup 6 0x64c45089fd1c6e082492581ad890217c20c9c6cd05961fac40581930412240c353419385721994723415b840a1b34000814b057200fc13b854b05961d643ad8a4f05760b4431586430cca116c4fe8e528297141c01f82770a96000416587590eb61d5452782bb05a21d4c1ca804f12b61a0c4ea88090c1e219c42e80970c560824207820506320f5c14e86cd12620ffc68c83b902b60a3c54e40998dae29e438d403f80021d543a9803f093202642f180a6813300fc24c853d0bc6268c08790a8810736b42ff403f80021d543a9803f0132020a06dd1cd01b5026624e85e3092a081407480990fe21d2c68783790026094c387409981d20b2c39380cf05b61fdc55090fc8107000452782bb000e1d5404186d71ebd020e0008a4f0576001c3da875300021d5452785e3014e0b6c01f82bb000e0ae4165814b02d2045c3a5801301060ae41a18415013105a62e483790b96146c87e414b8fea0c5c192832d16ce08241a182071e260f5c3dd893c81b74a6c1b94083827a020a05bcaab0c3900fe0008a4f0576001c3aa840f0a1a47a401f8098816708d41c88a1681330d0c00082b905961d54782820517c2281444b8098814f2a8487e85c90e9636dc08a40998bc61d4c39387c705b618a45508aab040e43f421c837f0b920dec104874b0a4100fe003850d0686103c15c82cb0ea6122424e8495040a03a45f087270f8e27fc50282db1062225c5508aab1786045421c82432215001e3db8f42800302dc04c80db00021ddc13080070bc621b46878db3035a15043db4007807e0ae400b8753016e026406d816900020aec3b280071d4a081c3b18205014e02cc418814b03262f4c5e1419385a2072c4db81af07ba105445089bf140a082444b81930912482409182db071218ec50441cb93e628044cb8842835f0d0c409861f09861b3416881af0ea2243c48582d503e622a45ff807f04920fc41c4863a829702dc01f82050132036c3a98169057600043b280071d4a081c15c8017014e02cc41886cd05a2052c4fe8a05187e26cc44b806714e2241c5e98bc3032606be1a18f8f102629ba0c9c3dd082a072c0c982da833701f436685150a222f0c3a88f8f03e60f7420a824903270e2413384388297228442188410686103c28a832d10262a945e140b38ec61d9436682d1136a27c44ff830900ce228442188410a0e01f42888a71068624143a8890710260a2c7c782930c460e7c5e181e903ee0f544d3817719121b64649916f0411029e7528207014e178c68781ae814f0aec15c862f0cba1d8c3b286cd05a20b34053866b0cd2064c1848a6b115a2f0c4b38a71091203542e285cf1ffd029e15d862f0bca107c196854d05720b445f8899d0bbe27fc4fe83ed106224d47f286111e5a0bac2c78379096e1d2c4cf400782d20aec10286610cfe00dc33a82b9002e2fc44fe877704c2153431785e5083e3f9417182ef0b79000606d813f000e000415c4007800e21b40cd40018ea602dc01f809901b605a415d80070cc21b8c10282d1107a005c5f889fd187e019c4e48547014e000435088d90fc22c3496940a792921f0439a400184ee08145f889ff0496151c37182d10472029c2448f1d0ba60002053c34304c62fc44ff89fd187e019c492854b133a1d8c3b286e305a203ec25f84810096046c000848d0e6e082425d837d06361f8c18e8957069d00065f889fd187e019c53888c313fe092c2a5899d0b6e0004059841901fd001e01f8753016e026406d8169040a052c43682b9002e08b43bb826105760ae416d8239068609dc3b187650dc6081436682d10ea6151c1228489091a123c07d830908ca11dc4b384fb048e2f844fe8c3f00ce272445f800711020c7405382090db63ff2003c54b03d2001c18d81e10c5e38ea123c34305720aec3b1876505a2105c20c8997115a27ac5388bcd052a28840f481e0848b0b4410282bb0eca1d8c13b82b905f6152c3668bc3048e0914134830909f6000420c8273057d09a615c82d105761d943b182fb178609142a5866d04d2267405982bf00010bee4d5883114021e8c18442bf8572106420b854b05761d9436682d1052a29c445a88ad10f60fb43d1866d05ba13244fe86e50af622ea14ac2b908320d0c15d863907e2019c20285df13e6204c33689b70c3e0e6c90b42738a961d8c3b28009016602b41348309115a259c4a58a7108de18e42c442698f4619b479040018ec61d945f089ff13fa28144b38831187e225c5e1806704ce09a41228a711fee10e445a8819015a00042c4423984ee081436682d107ba105445089ff13fa28144188c3f112e1ddc13084fb00ce0c8418f8a7110f612345e1826704d210e2116c2b904ee0aec16887530eee09842a5822d0686179420a81cb0c7238b42468a7106420c7c43d422d84ee216c25d85ed1026187c550845303c1072e45089ff13fa20c40028bc30412090c09192b5154248ca0a5c03f04ee1d4c05b809901b605a415d82050d9a052c0e5834307ba08b415c8395039e154c3f5823902461bf4104820f063249a4490834706fe068410342398ea602dc01f80db013205a415d814b03960d0c11682b9039e1fac13b83950aa60f7410286cd05b608e4104831906fa49a44908771068d08e60e381ce845b20f400b88a113fa00141048ccf0a8e236430686bd12de1a8c0dd806d03cd)) (q (ReplayFast.packedGroup 6 0x3e1c360819d033e3b642ce4375901a41ec08382751f2620e21a9c6531016157c2cc886b1df20a5a16ac2970b410a9e1538d9b0cb60ddc16a432f827638d40fe4315872228d2188cabf15762ddc56642d99696105458141db887210ec051c1db01450b561538d9b0cb6100c200847f0bde04d42a182d90abe3e1c00e882d0a0a136c293808f03ce23da15fc72116790a5e0288e850c45006640682971b3a07fc00c42a78ca617bc55382a7057e0b5409d42fb909e1e1c2cc42eb85ce2c8478b8afa85cf199470a802f16050b8e27b84d8835f13540d742d584524692164c2d900e50afe1888592857b171c6b585c4856f0c946d790871b460da215ac38b15c50a762ae817b087a0a56127832e84ff093c1d7837504fe0744173842c8527097419740a383ba028a13ac78500e631742ce81a3107109be00082d10e8e31c43a4426984c2153400082d111ba237c7ac89b7130a10743a482a90c621ba20d6c415109609bc4fe828d2649057e2a382750bf209a41a1815f040a2edc3bd82a10ca60984321862b10e61f5c3c58d3b05a206b413b427584d20d0c0af82050c86194c130854d176e1dec32b862b10e60b4478586d7151e28741078237030e243416d84a704121a6435487ed0b8a0c641be8277082a0f5c3328347124a2332134c15f101a2edc3bd88730cae41ec134820484e717ac2868c0c84d3151c3d487e1056e0e7a0afcbb70ef6194c13086430c5621cc36687990a8e057c7d882a105a20d0c13783190cc219941048277080220d42f187ed1a1e39cc799415f976e1e6436686430ca609842a682a10c56000446f8931136a29747d880010e8e13341688343082a09bc148866b02bd099e4058833106e0b2430f8623173e4ac20afc34300021d24147874705a20aa4265815f07b63cf408f42478c5e29f2122d26d0f05090e36f8d288473156c3678880845b198430f4141828209da0f4c0490a7a17ec6f78e111b9d072e3b48884835f19dc30f414b8bce159a08cc16f00a102ee393872505b5026631f855f147901865b18ce516c6018451e409786fe081a030cb630bde40d42858097039602640a58b630bde3b1c0648d4b0fd61fcc36c80bb00c240ec77f82bd05921d4c1e881af0396142c5a48b3f15e2046489e41af8a16025c0e58099029636042858097039602640a587250471052e31582cb05760ae413b8d370cca18fa030c37b1a961b645b185ef1d8e467405d87f30fd6142c04b845d0c56072c0a5837504a609d4764875300c2376c1e881e913b606bc2ca872511c107a661f8a4510362bd20d7c801194e06bc56241cb96c6120c54f8b610fe630d42d08f0d0a0502661ca850b012e02640e581e9047208b42a9844c8473142c04b814b16c6238459f87fd13b630fc438422d83d2072c28580970d26052c02a81191c4a1c944ed85950ff907a6349839500aa142c04b82770aa6081436681191f5e11820e5c50b012e1a4c0a58099072a072c2a981e9040a1b3402a88511d6211820f4c693070e2b1456380550d9a1d5c4288eb111ad072e13b8387157d06be1c389e88297142c024856882330c641a187251605040618c809b80aa2c1a04bcb630bba352c0df82b50db246742e38661013630d424181010c56025c728884113fa30fc8fd8099a6fa0aea04bcd4b037e0ad436c919d18460ae403dcb4b007f1c945a2400180021d5452782bb007e098403d8b6319c901ee0008755007e0984165850b0dcd013e08c8dac807f0004067875300021d5452782bb05961d6c01f82770a9601ec04b804f057208143c686cd05a202642868343029618ac32181ad8cca09ba0a5c14b107102663a980010eaa293c15d82cb0eb600fc13b854b00f6025c02782b90f6a08143c686cd0132190c41c814b068641ec1fe81938902150c28284c309a6056c14586fb0ea21fc436d89b703c22804902415b865a0f4c0ba8177002623b418a414b840a1e3436682770a9622840ad89fc81331d4c0008755149e0aec165875b007e09dc2a5807b012e013c15c82050f1a1b343328a21133a27f418b8935013220e40a5834302b738dc10481ad1b35052e83d84810a86141422984da81330b44315865704de3cb41a1815920f60f32027c2050d9a0b441ca804f12b6200c4ea88090c1e219c3db862b0f72082442e82cd07ae0c6433088df1a8a26142098f2d1546184204bc75300021d5452782bb007e01ec36b8097143a0ae47af86fd090211dc549848901d202640a5815b101615ac3fb415b841e025c2b88343057209dc450841513fe115c4928437044a08242138a53196d052e550822f084d0266074880d1aaa143483d8839079a296432186590032031203dc0010eaa293c15d87530122052c03d86d71b4e287404c825d0dfa120423b801f01d2056c1a1880d1aaa41ec06283d082b70e9c3a984270a6a366c5db80cf107101ee000814b05722a4c01f82cb0eaa293c15d82050f6a056c29e82770a9615c43a983431af201ec31586430d361abc3558665144227fc4fe824b126a184426185310912374c2db8727086e03e45b682da80f70d0c366854b0eb60b443a98ff5094a41ec10484811306130c2688665144226744fe831b063a24d44d986110c321d4431889bb11aa241c0b0807b0525056e10286cd0002052c15c8a93007e09dc2a582cb149e0aec3aa875302b6) (ReplayFast.packedGroup 6 0x3224497890080130064004819303da082c17382eb13fe31d43fe84a100750b9e0f680090032064c10582e715f61e3c450872513fe2c7c63a825b007604942fb42e783da002400c819304163f844ec8bcd05ce3954392917885cf202c4b2840f05ce1cc45b242e78dae0cc49ad90cd0e3634cc3fb82ef092e24cc061425b8dae0c94202822f04b62662105cb2116060b647f089d9179a0b9c4508e550f162a2c36b8717236a0974202419396263bbc91889ff0e4a31d458887fd08a600ea004c80d074e07b400c847d0326082c00488c1092227fc63a87fd0943114c18944918f1e0e9c0048843081e29541fec3ff219a34cc2b7849701850f261fd8cce841707b423e819307061ed418989d9179a056e1c1864312ba20347298e550cc2103c1e4841307fa41ec2a184810a0a134c26881e102b6082c37d419383da2c842e88fe113b22f3402981930cca28846e98e53090b1e2c557419383da2574406864307061ed47288b3f1ca639543668661081e0f2420983fd20f6150c240819309a2141223ec01916262c2c4028383005e27fc3988c7515a6114c3fe4383870611f2004c54d1fc2199439289db13b2232c49a8bcd24221e5c4228791001111f62099157143911ee2b286750b89116e1bf837d08b6081a23ace91182a3b1222dc12505b507d60fa8248801322340048e4480af015c7f041ed886207b222ac5651e8d0cfe24e920b006e05320f6c1ed0032116c22a833f04c22a4c2fc827704120d0c450854b25a90cfe441887703fa0e0419f872b1d422bfc58e817982f2228219fc33f1641116e22a81fd03da0064382845b05a20b2c1308a93040617e413b83430a96105445091e10e5a27fc16d824b11be0c7c19081251872143c21b8d6c88b707b400c845b110604ec3958ea115fe22844ff8c751a4a11be0928ac288b707b400c8b1316422c0c16c813b08ba3f8422d89d90f163d6a22ec37b071a0554563445b964200645898fe113b22f3463483571872211417587eb0fe2100c6c386610c86188a22ac579057107b60f6843183fa04ec24e85e3113a159c08a902683db07b400c843088971e5431e8665077910c60fe843105720b2c1308a93040617e413b82090e5a0b6c22689ff0896114e0928436889b259c4928125040e035c1bf8f4d0de21a32225c2db0a960ae416582d112ca1e440908849081e22b47038d33024a112c44d837b01f2081c234804701ae234a225c70512ca1e44090840f030a34cc4aa80f701f212442744431886215e20c4c4690ba20c7407b894d030a0624762443188622c843958b1c88630cfc3958b0f1d422bb42e883810ffa27644f18bcd242231fc42489650f220614207889f0276098c0928ac31a66011c06b8efc867f28ec5898b370ac62bc42e886c704c60e043fe8fcf13b6279418e81251822322444b8ac71e9a035c234868d202e03dc19f87d112323b420f6c1fd03da04ea216c67b0025104e405864310711016405840485eb1b5c9ad804105ea1c6a208c9b30d0a29b440584c3080110162b58ce8880319d432185650c3d0f264068c37105a05bc5754383901a0ffc2b5832d0c86257461b882d02de0dd61e690950cee4534292436d87b62b7a1a9d26501ea3e320f0c56b03c10c463c58489232903de18d80f6854f0b44000878d05510a560ae914084ff104478c4241824a081a0cec4f109460d940748861094243442e641439ce221ea09bc9351f0204dc49f40098012112c49f4137899a21f2073c2970b31006615386530032320437b80c112ee256c6cc80730f0a068c4c840198032050c5ce855d0ca604dc07380ed036905ee1298282828700640a188150be621cc32986790a8e1b040f281e3036a2c343004143803204de43986530bde0672036cae90cca2a6a00cc0190aba339400c806d021e04da036c0190aba339400c8b9d0bb6157468782a70ca616646eb827108ea004c09b8f29022a01b40fe849d113a1b7c1208cee826f0ed40fe404f871a49ba00cc653054e17bc13880190fe21fb40bd804f0906168c86081431282341495b80732102150c0fd8485026e0db484a41438bde013c030804b08b9013e0a1804f04060b2c39682db024a07f2027c14304ee00642af82b904060a9c104804f0e220d0a0a1c01902f6194c13f8295003200c4153817b0abe050c11389d9179a014c18885d5079215e214ac019009e05ec329827e824b0e5c092427f8bde07f4138813b072e28fa027c01902f6194c2f78271054e013a13ac72b1679089e13a872b11ca1ff2027c04f03f9050e1bd82951c39013e00e87f104ba25441cc871b011a107c02740198ca617bc13882a710d6166423a801902860d0c21382b9041209dc18c83d7082a0d4c07680e300920e5c09a822704fd0d4e10480c9040e3be41bf834912422f3480788451016185a0a1c6530bde166423a886b04e2339415380190af2050c07181fd0d66097409b912123d21c5a0a1c2a702860bac4ff8c7510ee0e0429c87fc84eb2bc45638595194d050e15383528033194c2f7859908ea11fc4358ce504e2203483d840101da038c1ba82750706006429e86770c3e1ae474c81428803166423a847f1df20dd21ffc6d71aa90f6e0b78c368707203441c8383073d0f261e48dd30cca1e2c2448cef228d0f265108843082a2bea15ec55d0bb619fc15e419d8a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x10541c080468393072400442eb85d6212a0e4c593062a00347d880190416072458e917b15b20e2c02b41c99f62164c18a81c9082a0bbe3978ad085d712243c58714839300640068593062a082c3f583250256174402b89c708ae0dec91b80f909120dcc2a389090bf607244c7896a84172c3c3978ad2801b21cc321800d0aca19d4133400d9f62040c105800c85670a8c21c420b945e3874321880b0f823b4c1ea820b05d645ea105c2b305d62c741058afe85d71b1c3978ad5226a3f3a159caed0e5e2b3a081c5470205003651788730f8200645878af915ce10541678e150e5e48c43308ad30f16003209bc72f0d8e105c2a68ad514363f3c3328fe1063a276c4ec8bcd242204dc55a425b86f6013c70e908702161d720f6cc6904ae1e2c6ad837921aa03e421b8846808f2c3c585900f13fe31d439787fd008e2b4a0edcd99130106e633a9240830f151c46c80490bf62c6a0adc9590c9101de3b988730b9e10dc2a388d9030e356c5db807682570cac58e40478a8e21cc2e78437008e012495d8d5b0982125c3eb8779090d040e439880b0c8620dc41981b5033e2bf435e867b1741011e2a385cf086e012495d81e30982125c62b86c0808705d433d8622801b190c13382430ad5002600c81ed0012010c15c82cb044a08142f1800d0412040c1a180470175040e20a831902b5011e13180010f26098416885a5074e203400f806f040e076c20c841702560c6c18e804713fa26cc536879b099a047a023c41708321e4c7b78cdb114e061444d895f11b62324023810282570dfc2a686cd11be1fa44da892b14ba29b474889a9054a298a081c0d706fe0c7407b8103099a29b44da89b91366233c48889c1025610d40ee87c9037218b429b41db86fe1b34000879305a2056c4b291b706360c7450284cb098a225c0ed83eb07d20aca006c00d0175056e0008965082227f2021c1ed001208940ad804304b602dc96842258bc6159c074822484b7056c00481ed064a04bc112d06b0035056e021800903da0064006803f85ea056c112803e847f19d433842258bc608fc11240bd8bc60dec027810f0aa20124314867102a6268c24a80bd0c4108fe392815a844b39448bc8b0115de21bc450813107ae0c644ff810f072e0124448815282b72d2c58982d902b62bc20fccb1115de3f24562416b80922aca0adce51108627f45818b3f0d9a0b3c2a68e368263394442189ff18ea1ff440285d7110e1c945624043808607b4004880d065a006c097c0a3016f1c9485540a382922b72021c1ed0012178c406801f065a006c00c83c900de013c03d8e5100861c945888a3715de2b142a685d72106035c4f089d9183e27145e686310c5a23fc3c88a6513761e54334895f06063cba021cb3f15e2221c603804280df0cb4831841f0d29010e589854d04c616945f88ca114ca1bac7b78661114e226c33888c9008e221c56387fd01ae276c4f18e2518fe0c74081812e803f159433a8d550e96171a00dc49d19da153a004c1ed0012006c00c80430572098413b8a930686152c45089ff13fa249400f80b704124ab4102401f801a0b6c1c482070376007a021c06f008601bc0069237037608943be8481047d003695a8235199e240c0d1851d0fd630dc006406f86f61b5c2178e1d246e007e29a822500de33da00dc3a7001207b400c801b05a20ae4165826104ee0004549854b003e1ed410280a304120dfc1be820705b617ec0248e8720f604c4874866513fa28044ce89351366271418d836f14da29743cd84cd05dd04c6196880d02b6104c4fe8c37136605bc2388a5c81470f24353401b801207b4051801b00870e04400401b865a20341bd83fb07920d741ad923701d6010c1178a590262006c1b640a3865a0dec2178a3f1c3a48dc0b585430e6d00260f6800903f20ae41a184150032098413b854b05960b440008a9312ca27fc4fe8a051366225c12d82050d9a29743938e3709f60b6c10483ad0892333c21c843b086e081c6cd82dd09ba028a12dc2b9068610541658965140a225c50089c513fe092c49289671526000413b801904c20b4436b80b704b6240c29a82db19ee0c140bf84030c161f2421c843707b2374c28482ea816f0d0c1048427016e09020fcc3a70032002413082770a960b2c15c82d103da0004549801f0f6a08140fc866514421c9c4ce89fd14020b6c49a89b3138a0f241b78a6d14ba1e6c10484cd03ee0bbe18e887b1112257c487853717761f220fcc01905962a4c00f82050d9a0004196880d04ee0984371881702b627fc4fe8a0512ce13ec4d9889714da2974393828b05b60f2410481f90b9e10dc0248e8720f6104c1ed83d083f3152c16882dd17723d3467d8587040e138406480d9068217ec0fc863d03b20c0c220401f80020cb440682770dae0e0c1ff8a210ade280420289c507fa0b6c18287c90a6605ac732848108ee41ec06283d105da007c6ed86fc82d71b5c40683fb0a6a346c67b816b0c16012c67e400980122d2c01f800905de006458c8b27169607b436b845312061022229cb091fc2276c6448b4b02222bdc1eb91a7024a1022177c019001207b41778b4b007e203436b83ff0ade101420483fda19a36841fe44098e622b8a202ce750e2a2aa424b840885df2d2c1c1803e85d7139437042e7824a00ea105cfe103270b3c4ed88451142) (q (ReplayFast.packedGroup 6 0x8c4ec8bcd13b630fc57a8aed15ee2b9c55c8ae9002a01a45c19211109906d6468831b063a25320d6c205002e1b3413441878bde13020bfc5651d49057e1c38dbc82bb3a6408c4143957a0e1c5734137a44a1fea060c0a51dee221a00cc73115a10056573854b15d100262a68ddc800f00240c3817f000e21946718dbb0ee6069c7d88d7f1759001e00483950032050c130854d0596001c0bf86e3030e1a4c0af80c1100600544ea82050f16000418c86cd026e49a427d828d05220a3c4908931136a0a543cd82a711723a4475d88ef252d050e00480070032057c00a80a50286174452a41438e4a2c4209bd1130e91001e0048395003204dc130854d02fe061c349880910ce25742ac815f10060d0c1ea82050f16000418c86cd036a19fc7a190e5000e081c3ff852306fe035c35e862b1ef504de09b8c81001104de0ae8009072a15340c3869310ce05fc4ae89d5063220242ac83d5035a0e043fe8fc913b627646088c89125e250c0298137187a0d1c1a4829503e203440a1840f1e86217433086cd0da62c7c43e88c51d7905760d680191009050e49783bb02ba1ff44f288970876077c0a188e2833b06743fa84f0838f08541a341b58632153416884fb1a2e24c44da8963052a04dc154417f801232040bf41ad82be00220cbc683066a1edc85340158b9e002440488671e8643940038015085614f4659417d872208d40be89dd142d063619283911b11061e004860f001220242c9832e82ff07f40afc8031012214c3d887b682b7322460889a901ae32c2081c7f9145502f6196801a80ef3bbc91840479dee2b0a006ca49158d002600c800d04c20ae4004887302be01dc2e7815b040a005c05e804706863b8408140bd8032098405e847282b701dc00682b90012057c00c8d3b0b9e21cc21b85470d82078c0f28d5b036a1f5a03bc00d057200240af801904c221cc023834300ee081400b80bd02061984332924104ed040e2a686cd082a000416881ad1eb2212c318831f064227f44d9826e817b0814366801702be00044058a2f04120c641eb80bd080219d42b284c31d4a1d1c10387bb136902f618c82050d9a105413b84fb0a9624c44da8f591a321d1c33081590986149203bc00d008e0d0c03b80bd1a7600341eb8319003209842a682b9082a00240af887304ee199408182030ee63c2c50e883b058a119439c878b04d2212c36a86d313fe27f44b3892f126a161c1dc836f051a1f8a081c319057210543638e291a263d6418882da817b34ec00680090412164c18a804700ee0d0c15c815f10e609dc05e883b199a366a05ec6650b260c543f5815b0bf20064130841510e606d40bf80bd12e227f41758dd2817b15344d98943063e0c8413785470f162a5203bc00d068634ec006800910e60ae40af880b0c9e080c2fc8a2f0412006413082770206152c71582da803b0cb4139400d801221cc00c800d163202f43b981870ba2175c03b8b27003a2b320c3c019001a2c640048873017a1dcc0e3854d1f622c240c3882b02222bdc1eb818d168a1b343948d1714722b8c49080c9154232e48d3820f072e1c0c2a388d908ee17ec02487d5163506360068009017a3ec4584818715ee0f5c088882b00322c644398773038e153478586d7143a083c232887919723e6c49480d718322b342c18e610c5620ec1628986830f00240c680bd801a2cf405e8721168902f600680090172204203bc5d11a762c9a00ec54711b2043c3f086a3134635c2006c00910e600343b981c7003a3ec403b81970a9a02f42e881870a8e23643f086a305d2004c01b8344830f076c92e8f85163d02f60c382250ffa02f4737422593b227945e6889723721984112841511421e2c96192870fb10896580872915a2151c46c85e30ce21a8c799418783b627fc63a87fd1cde061c02741c79016190c4194197801200340c6c77310e6071c2c940778012003400e8fb10ee621cc00c8af91622372c20a9231140a225c3948ad312b22b9c92f82f9175900763b980191e161b5c380801d10e61dcc36b8a1d10f21fb42e78d0f00ed007643987730dae287443c880b00323ec40ad8f0b041e1fbc12d801d0a9a11943fe89db13b230445e685830c5620ec16287390f162284510822515f5007657c8ae7082a0c641eb8cb91f5a248417c8bcd0fb21e2c918400d808e00740068009003206340e490770f9a065c2e885d704ce1c8458e834194262b0a133cb1f14262b120cbc54d1c72065c4ed8e3715fe1c84580418d808e0074006800910e600642c987ed0392063483b839108b2151c2f18d0f179e32cc36090a71052431a0c6c1db13fe31d469290770ac2063456141dba372199457d8f6d163d07265878721162106e658e92c1144104de2a6863124c1007600488730c8606e40238009145e00343e08019026e00740cb85d103332c743908b1e832f1ff40cb886e803b00244398643145e076c40589d9179a46e433082670ad6383c769801d036a06640cf852515fa135a09bcaf915ce372c20a82cf2461011e7d88008801b34ec00481c9001a3ec4023835b1c3a0d048bd8415026e2b921adc25706b60d04207917b082a1b1c57d8665185e3f3c07c933e86b70dec0aa804e8683153402b8ae922e6497457d83d71c6e3f2446f893b13fa24c492f843b1142313c68c82d309e9011e00c8af915ce) (ReplayFast.packedGroup 6 0x4de0038b7b0575011e0228ce1008a04dc576838103fa04ec15490831fc2011a09bc045026e07f20a9c00710d104de02281370702054c09d83ed024a1cac563888701ae27b43778cdc82a7001c0228868826f011443b4047808e2c72040cc8f13b501160038081008a080c09b82050d8a098410482bb02a612ec1be837f05b6081c50984fb13e218920a9c5470102054c2e78045040604dc10286c504120cec19c837d06fe0b6c103804909821194000817b800e0aec5b786f4810304dc0a980450406081436282610102001c10482bb097605ec1a48ff3124215cc68b417b8afa15d46024081800e054c02282610412080c15d82d1063a0204234846b0afe1bb437884bb103a0eac52b4081800e011409b82050406054c39182db04120c641a187e70a8e173c15d800105de01bc02492bb072e46342608b1b1c22124c1638c570976207404086b902f627da177c00704c2082415d8437040e035c25d881d13e2259c2c4862f10260c2a0a9c007008a080c09b82050d8a098410482bb02a60e54436862f0002076c02a834307c6335441180d713e2081c87284fa83b7001c18c8a7682a704dc022820504c2082410182ef03b6054c2a4854b0a9a09dc2f186751ce6025a0a9c37b04c2082400386c51a2e27ac15d872305b6054c68086ed16f1054e06480d7040e17ec02492bb1426054c244827701f213a20edc0070a8e0814362826105761f9c18d831d06760cf419c872305b6076c3b78c1708ca0dfc10385fb14260f0c8c641db800e081436282bb0002076c4f888230c72253460b41db9342259c37a81db0b090bbe0038137008a080c10286c504c2082415d82ef06221dbc1f9821d068e249c49089251726345c4f886f50aee208a188c2ef008a04dc1018007040a1c8c16d826104120aec18884bb06420004506432181ae284c1034311800e0aec15c82050d8a0b4413b84fb0a960b7468b8963013a266a177c007008a04dc102820304c21c8c16d85470d8a082415d82ef0ede0fcc10e8f8313e2268449286f5069e119406b82070bf636fa177c007008a082418e831b0fce04dc102820304c21c8c16d82bb05a20bbc4a684bb0622284c10380d70b0e25b44b3892b13e20d3c377881c8623001c16882bb0406098417787e70572081413b82dd06410bbe18d87e700b6018c31c80d905de0c42190c007063a0c6c3f382db0572080c13082bb05a22534190858712ce27c44cd8637192d0c8600382770fce0ae42a3826105760b4406480d7040e17ec02492bb231a0e5c0a984c10912124c07c84870b661374125899a862b0fd431c80d91fe50bbe1fa863905de1612188cc8b13190c2e315862f0cea05fc0ad42ef92da259c49589f1069e1bcc4114045808a04dc0e442eb800e1a4c18c805515fd0ba63178cac8287001c3c04045808a04dc83b82eb0286175c1a041438286011417442eb8286011458e85d105d30e043fe82a993b6080661f81f082b7159433a85e30a8e1ae49218622808b04dc022811b02b6169483b872104cd06d633a817e82b7050c02283810bf6151c09b815b20ee1c8402492bb231a2c7c2608b1b1c22124c2e8848718ae1ff428086b913ca1f6c1f6817b83b2225c99e415fa422266a0adc007026e0552022c143026e056c2f182a920ee1c8456285d701ae420c4ed89e31822001463f8fff1602159423d82a71026343c6aa8495093203e408a801302be0804185804502f5056e21b82a90e422b1458f8387111e152c4ed8c11187e056c7a68f8303690aa600381558e422d0a0a1c7cd026f04dc0ca813703120aa400381430412080c09b826905b6086c13082bb000217e40aa84bb103a27c44d089250dea15fc68142c38a9642445c78bc08553050c1048137055205561bd815514c10aa60a185f9000209841048203026e09a413b82db05720aa44b889fd000e086c2a582bb00ca0bf45bc89f113d6268449286cb05c21bd41a58469023d0aa600387430575050e09b8143032b21b43d385fb0a8e0d7c3ef87d7066a0b0c0ca4143828604dc587872f04d22b4a147c7fd13b2014c5e680651395050e09b81430312174458e872f04d22b520a1c14307020a3a153c6750aca171a147c28f028609e4985428f826e0894134c39702a908960038824828704dc57b81430ba22ba40c4ca8d1d56356c6d44143826e06244ed8c3f04d22ba400a814283132bb43fe872f06f605545674143800e2bd45768a1f13b6276461f8bcd00a648440328069109904de0038189072a1a4c03a828f026e0aec130820700020d0c31780d707c64374411413783120a3c349813702860892147c86d0f4e10dc8359164826f0e5443680750d26166c2a6828f026e0a9c561872f156d0a9e67882ef15fd0a3e0038b3b26462b2c583838701ae0c647f4427393a205da112c007044909a60038af504f240a410ac67508a9062669d800703120aec101820904c2081c13b800101ae0dfc1f68b79141a27c418d831d12ce24947ca8f4d202e076e31c894c8313001c027843703b608540c48225962e0fb42d84215817238220c4c437009e1ff44ed8c3f1a5a001c21b804f0ffa276c61f81f113c631fc01189e5112e27640298bcd191230445929323159645ac94a91972422250c06b8f81202e11ac0c4844b082e3b120f8c0071a5a2cea0edc007086e013c3fe89e318fe))) (q (q (ReplayFast.packedGroup 6 0xbee00392fc85d7001c29542bd800e2fca15dc00725b10aae00392948553001c5fb42a3800e20ba13ac007247109c60038f0284db001c2304243800e46c2116c00722ed089e0039130842f001c5214201800e0e120f8c007057507760038af4839b001c56541cb800e2c5a0e2c007169106e60038b42831f001c5a84181800e2c920b1c007080d0556003840c8227001c2054101800e2cea073c00715c103760038b0680631dbc23c4011802200c459a8b55000e00c40088aed1676011406e839505d638e413c8b7913e2237c2a98b9b16390376003803100222cd45768b3b008a2cf406e92c11c7209e40f88f6713e627ac57f89b7179a1d1c0dc8bf10986157c31f8813045903760038011167644bc59e8031166a2bb451985a5258238e413c81f113e627ac4fb89b7179a225c3a38ca117e2357c28881851126133430480f71a2d01565078129219d0046018804500221a4c390805480eb001c080405583fa001c5a1886d04f20fb483b89ed0b9e151c6c2833517961afc1868c310026078c0e28c2311c1004601881fd0e4201d402a8031008a2bbc5a280dd1276276c3fe85cf0a8e004431f80e70cea1ae40ec90cf22f2204c338815a81cf151c2e788e1231a19dc4c94011806201d45a280dd13b62bbc3fe87c100aa098c02285cf07da15c413c801081bb00c465e8aee80eb001c018815480ab41dc018c00700aa2cec0188693008a09e403a8b370b5608044ed8093022501d60038b3b00ea2bfc4fd81950126239202ac72b00a902e618c8bfc8137001c04d4055817200c43498395008a037413c80931642154c0038055160648f433340dd800e011401880b901ba1e9c03a886d04f2039c4f88c750ffa173c2a3819511b226543ef830d0f11039e8e2881c81bb00c408e813a8173001c0188693008a2d2411281630171026e4ec9269013502e60039323072a01d458380b90aa649a44ec87fd0baa065456540b9800e21b43d38b25152e0af45eb871d18461fac75f91f2806302e413a80b9008e1cac018820113f900c60038045008e02e401880e701ba1cac3e08ea1042a2c74895863f0abe23fc4b281210cc219bc8bd83a71026187c261818113b630fc4d987470e9a1b547a0839a830302e43e08113824a089a018c0b9008a037401880e6820f19944ed89d9187e2f345058f41103a04840e58ab480631cac3e0846f0bde1f0475084f9163a00c467a849d0ace227433090731892044c69b40e7800e4bcc05c40dd8b5602e606e8b4b0172382406ec0e701ba08540038b49008e0fb4083912b030227b2073c10701ba01740738044828b18fc2af86b92486188c29287eb09e635d42cc40e78bde151c861863f0abe095c07480e7028a356c63482fb050d051633d91170d71039e003825720ea17bc2a390c301d21fac63485991ab635d40e6405d808a17bc2a390c30abe18fc0218d5b1026090c0bb80e680b3001c5218b0722ee0c641eb82cf11423854627818324be357c21d82d30a322454183805900ba0aac76b82a28087204c0214107800e03740238045028a2cec59b8ad9225e063c5bc89ed13e227dc2e78925112e085c071c5472186041c31f88130abe0774071421795fe45ec92f826d1971051682c80dd042a011c022822504f218fc2af85470bde430c13880e3028a204c0eec29702ea05dc6ad86df1e61051690991c5103a27ac5e6872f06561b1c56892690b4e3852071c5ef0a8e430c09b85a30096051451f80e28257432461041138c560a1a06ec04701ba04ac59b804502260aa43fe826911c904ae06e812b1a3d06060928594825706043fe85cf025603741318047008a15c41f6821700232de44f889a1124a0c845bc89eb179a1bac1f689f1124a0e3c4fb8897123e27cc4db86c7030e238c48a81dd0162016c26281df17621d3c09487a10f3e24dc008830707363fda10bc27902550606095804713b630fc696412b800e03740228b4902561ff40038113164a17541348aca8257001c5a489d90256044c592412b800e014c5e685530cca2884807878b081e45dc1968257232a0de42448dec822717bc2a390c3113a044c19f40dd800e011c022812b16762cf456c818f225e001c59d8b7913e231d44f58bcd0dd627dc44b891f124a15c418885530cca325406e81810c66131447440dd80b2085c1808c9b069e110418e81df117a0372188cd3b163906060038b3b1466154c33283110c6a144c309826d03021102188ca33030e1e520c7c00704f22cea095c811008e01142b88311044a1cbc50d85ef07da2de44f689f113d627dc4d0892518ea2f3448f88970dd6061c4718915064202c40ee805b03be063c69d812a86430a8410e901720763e2406483b70de9077648a897b0f2a02c431a81dd030217642a986650c25061e3758186862309e4112418792ea109453241378a8e061a089c3b50226356a023caed0e562bdc5768af10e5e2b3c023800715ea09e4877825720ea287c02285711a7609a45748ab90baa223c4f689db07aa0fbc8e28c3f1366204c53d839f15020a2c270874e808f34ec1348ae91572154c33285d5111e413c4ec840f00a630ec6994045808a011c09b84b885df001c02a42418bf2076c68b4137808a011c165813b04c20824101813713e2090410a844d04ed0906003892512ce0aec120862f0a9a035c62a86f10b11) (ReplayFast.packedGroup 6 0x1c0a08cc1750cf61b5c021852508be493c69140af80fe356c36b8547023202bc5b48b22823324240aa40af8a8e356c40986d702ba012c67e924f16d201cc0b78119015e188a0aecd5b1026060c009825524161e0c3ba815c8307204c83a8677035e09440f0407f80fe078c0ba867b011e204c2a385fb241a281c35c87830c822c8c26b826b17be15aa0aac9d10ad501fe2a385fb241a01fa057c67709ad01fe36b89090dae167c3d54059803e007402c818f15ee2c2400289db00fe2c9c4478fe1159a02bc58c4059803e007402c8ae5042a142c076cae915ce17447f089db13b2304461f8053179a07740798ae9143e2b9c00a88b324223a8c03289cb11f239f202cc01f003a1f0403f80ed042e060406e822d00b20f5c1678e1511421e5c18c8c4f0306497c21d8519125a238c0aa81cd0baa1ff44ed8c890aaa35bc7b984ae82ab060408d80af03be072c151847481db01fc00f801d238a064c8e2801d0a1610dc3fe89db000a0552057cc990abe18fc2f980af0b3a3a2c6f880ed1cd9064e08d85470a1605fe0aa8005127627f420a925f087622843d08c4f05f213d43c58c0121d505565118af903ea2bea03fc215003f036c0c983a7102601fc0f8820905720814130801f04ee0cb400080170d9a2de44f889f313d613ec4db8bcd063629743cb87a310860e6c145840f05420f2c1e9816f02a903fe61f89b310361d1c3158a6880ff064c06d801d0dc601fc5a28b19031e291c57b83ed02fe2c9c75785d11fc232b44f689db0c7232243b289c91c4a231c478831b063a03dc24688cb1fe206f407f8c550e5208820bfcaf70cea07cc4ed908302fe2b320f9c18f15ee204c169407f81b601fc50f8ae703ba2bbc0f98ae9002a17447f089db13b2304461f8bcd00a63a8c0328ca11a16272a0f9c07f15de036c57386751e7607cc692817f157107ce36685a503ba287c4ed89e113b230fc4d989ab179a019c65088431082106444987290a2214543a38751178627240f98c4480ff036c00e801f00fe28dc0dc8b11163e0fb40fac8b30ba23f840c5c9ed13b6276463a8765187e48444cb8a4a80ff062c10b81cb03020c041518fe105ba1b344f089d91f9e26ac5e6831b063a32843cb892300fe1ca45e188fd03e9062e3e0818b06121ff415685cf05fa10da184c3ed13b627844ec89e518ea304461f89b313562f3444b810300c62de464b8d5f09de1e6417b8bf1139229c418488a911161ca45ff89071236239c0cd81df0161062e3e08a271616062c3fe87290b9e10dc56982fd8a8e04b495d80490cee14b47438a07156201ca0c5c3ed13b627644f28c3f179a225c5bc8c9705ee1e8c650879709de01fc475891b03161ca405842d3987e0c2c64b401f803a064c40985e3003d087610e80a0855b3f843948ad4825b151c096419381b6064c58c818f05722bdc584800513b610cc7f081b5164d064e06d8193041208141308343048307c400289fd12760f8c18c82d1062a26fc20a88a11abe10ec62787a51385071e3fe89e5112e27645e689db187e30448e289ed038e287c5738aef15ca2ba400a8ea31942105415641c7800a06c20c9c1c701b61f042a3824103ba072c0c080dd045a3f841eb8192848347141208a1f15ce2bbc5728ae9002a10542e88fe10d9227b44ec89e5179a225c86b82ad94060a3a120d1c5003a06c4002893b13b627f43fe85cf086e105470a88a1087219843c582f9140e42ca0d8d1c522322c045118afb15f222cc2e88fe106920b744f689db13b2279463a863913360ac41568c89179a225c04f8c55036232844e141c781b6071c2b2867503ba072c06e831907ae3f2475281cc838f178c2a38675238a071c5778ae5082a3cec32e821d99b218ac93141c7a38a159433a85a501b60904169821b000a087449d89fd15b645e417e81c685a7276c002821a8483178c2a38675003a284c120847b0fd6126424a924f26a6135c322852524861ae2120c5e30aca19d4509815b08f6171c32086451d32361c135421d8e522b4c7529083156d086e580872915a1071e6af8a6681c7001447d40db8eee0072038ca710f2a18cc40d405d8396001457c401d803a26f400881f10412080c00e82050e460b6c25d804505d621b41ca81f10a8e17bc6c28423066a09dc35b85530c5609048e7401d81b61f0400882b90412080c0f882d1008a12ec10e8343003a017413b82db043617bc0718665000217e45bc89f113d626844928bcd123e1bd4681843f0a25017600882d103e2080c10487c1097608741a18045003a0174000827716f219944f58bcd077a26b403840db808a004410182050bde0ae410481f101b612ec000801703862de45d789f113d627dc4d08925179a225c1908d5f10822f84288839b0636071a06dc7c103e20b441f1821c803b0cb42ae85db0e3a0074687850d01b6004c3528c9107310abe2a38049231a099470892a0843b0c640028415127627f44228ff71086297c6af851905a6086c10e82ae86b709dc2a9824080e31c143e082630e65001e00380708343001c0d0434f800e197a1a6c0070c4d0d2e0038a4c8117001c04541c3800e070a03cc00700f1008600380208693001c1d04345800e0e8a1a0c00706990cfe0038c64867b001c303433b800e3a5a19cc0071c990cae003904c8623001c6c84307800e1792180c00722d5)) (q (ReplayFast.packedGroup 6 0x16457b81dd15de2b9c574862f0cca22cc02b85d10666232c20b8419017101663bb8059031e01fe593807f163101663bb800900b2085c0dc81810546072c332805705ba0d2c02a841708321234384818501ee3f3a02cc77700b2025658f8b1100ff174417440598eee01fc02c858118820ab203fc77700fe18bc6568035086d01fe3bb8b0b006a2af43cc84f8806b151c2fd812d257601241cb852d1d0e0b1c03981e503d1009e01a89da801700740058027003e029c03f8399011a045c210809480ff178c3bb85470d0202340f188b1021a3a6c35c85cb000e0d1403f81ff0956274c37f86db0535029e2f1808f865a343c08b8421267243f203fce8724aa053a005c00b168a063c57b801f003a1ddc58c862f0a9a32bc0aa8acc8017002c577807f0e522b3a03fc01f003a1ddc0058ae70a9a2bbc0ee8a1f14262ae44688d2513b6276461f8bcd011e40a2005c5e3003a1ddc2a38027003e01fc050800b0732012c25f8499092a029c00940a98e522ada053c4bd0a3d02860dc8b11158a18bc2eb8cac8017098c3bb86e30142072c0e68d250a9a175c06b86cd13b627844ec8caf1a2e30444d58bcd0c5a0c6c18e858719423dbc375800b188e110c5e140a184c6178c054862f07da16043cc89f113d602844928831179a103c20b8419014e04f405740a98eee178c05487fd07da2af431d8a2704c60e9c3e080a7059a107c09e84eb124a20c483080af13fa281461f8935112e282c64b8b7905ee18cc5388a6311522354456891b02c219a4058861902523c8a057cf6f17e206143308bff0b8a12240f58bc2814f178c2a38013006e32cc24c8917014e11dc3e582e30a6102a651389db13b230fc5e68a0b16f2023e6508cdb14e101fe2f1801d0eee009c00f807f03722c44317854d0b0227ac48f832d021e268c009841f027a05a41bc8e73092a0bcc12c82e50cc216f4309878302b20eca03fca1300fe021639480e680ff007400f8a130bc61ddc01380590e5216044f58bcd021e268c009841f027a39cc330887480b31ca45694035982200d47ff40559a423f82013c01d004e082415c82050686090409f4027804e007c00e8055168a063c57b8b090222471400289db0ffa1ca42e78ae30eee2c6421981730c5e078c0868049010a3fca02ac05503ba01641eb83190372009c00f801d0eee072c7e4807f039a1a04394867101cd015602c801f00aa00743bb8ae70c5e3cec32e405580b2009c0d5801f000a27f407191c5003a1ddc02a80a916ee023a054c00513fa0c648e28b1122f218bc52088a10e8a113a047c00513fa038c18c90d71ede229c4bf85d90c5e400c7f989f113ea00940544059803e2b9406e801d0eee057402c81b080ff060420a8056804f009c1a1801d003e08240f883e30632081415c877704c218bc0008017035a1b344d8402780fe18ac00f801d0a8e1ddc01380af03ba037418c818f0302199415181cb0372023c2fd86cd058502be00f801d0eee009c004807f0c561b8c0578af715de2b945748ae70cca22cc02b85d10666232c20d841d01730b7424681b2815f009c00e877702e6009c00e87770a8e071c0d8805502fd009e00e8777003e009c5a2818f15ee2c240888b1907c61b3452040278bc600743bb807f003e009c0ee81b901ba072c18c854d045a0f5c057843b08723f240ec82f9039a1ca407392bb0092126424a8e8700260d340d2816b049a08ac9994027803a1ddc03f862b003e009c5778ae7238e27c43948c75159e34945098ab8804f169400e877701da0c64071800507c634c40358ff313fa27c44f589f5004e2fd48dc866b00aa19a40548b1122f2290432e8745017102a600289fd21ae02a40c240558236175c02a40a9928e231c1f18319015217644558a410da208e2076c01d0eee01640ae407f803a1ddc03f811915ee03b4572411980fe00743bb801f02e6046421b81c7030208b402b81ca82e7063c5848b19164e00140b941198bf6046c00e87770a8e05fc08c80dc82ff47140bf408f886e023c0c78b09159a33c458c408f886e0024047831901c6085c0dc8181039a072c138866501ae1b348488a3911be3d6424783e107be26141b788f8811f2aec57d923509f101fe00e87770a8e007c2f1808f15ee07745728ae7238a18bc20a8e1700fe328a047c01d0bc61ddc00f808f030610cc0c74183803a1ddc0ae83190232471400281f913b61ff402a862f14821c1c32e4055800a24ec18c8a27157a105402a415d81ba2be455d862f0bae0d22047c08f168a05563948a1315c5023e00e85e30eee007c02c831902324714002808f13fa1b0c5208dcb2461046618c87770a8e06e411681cb07ae1534057843b03b21ae4330899c815f24f449c88df179a1c1c450408f803a016400289fd1d12178c2a386b903ca1e0c5418bdf16090166580872914262b4200fc01d003e01640aa8813015e023c0ba832d0a1a3e44591811882ab0164104801d003e07c41a1800512760ae42a381550c562c8c18384151fee1e2c17c903282ab142c1308215057207c40aa89af040d05562a381f1000a27f449d82b90bf6105470a90cf00ff19849314059803a007c02c807f015e05d433d808f003a085440985470a1610dc3fe89db182230fc08c862b0c82191459182ab103e1e0c1ea8d9d0ad609ac0aa804b19fa135a0aac2331aea) (ReplayFast.packedGroup 6 0x1f941ca805b04c216044f889250cfe02ec338820703b6324a02dc035003a1f9402d837d06fe0b6c2fe820680b700d41028007059607c425d801d0fca0e545d4867f068617841038a4f067a09b42da86cd0f1a0a444f980cb01a626dc1374035800e03b401a801d0fca0e5402d8095000e00741ca87e50e4a01be58980a505d1016e00e87e5006a0e54037808b0142016c05b408b8e4a01be00e87e5006a0e041ca8007167e2c4c04b8ac7248a016e33f8670803b007415c8007059608143c984b90412016c1bd837d06fe0b6c103806f019e01242fd8e87011627ac5e688a110860d0c207832d0622055c0f2807304660a244e6930e80b7007415c8007059608143c981f10e3e12e425d820905a20804037826104820d0c196809f04ee17b44098727017603cc4f889f313d627dc4b38925138a2f3444b87911092210c09080a7081e22b418888e312be036426e805b0c6e3e5410381df00920e5c2fd844102ae0be40f292b90511036629b80d90ed60c0c3e440d991de221474880d922e103ce00e808a814f1e4442481211171027e1968261000e0b2c3c981f10412022c4f889eb124a2f3442088430cc2103c05d90630bc6081c0478c551e66083c29e8013027a437c2e2874b092a476c08a408b83e212ec0038a4f103901be00e82b9000e0b2c10287930972022c13b809f00de27f204fca210131022e00e82b9000e12e40f884bb0412029c045406f841207c4003803f987e293c5bc401d800e01ec00380ed003a00d4003806f007e027c0798313100903ce037809f13b6276463a8c3f1e821c9451b8b11163e28a40af409f800e2cfc51d8b13223a2c8405283ed05ba3f844598cad13da276c4ec89e518ea18e46448bcd112e266c3cb8ca1013e0ac44568c550b7501be0038800807f03cc05b80f3006a001c0378725100a00fc6928ac480df098c0798035008a1b8c4ed8c3f191200147a08725146e2c4458083ed1452019c03781f9114a2b1418d88f104423152079c035000e2cfc07987fd110e491401fc045000e01bc01f40f3800e0fb401a8b13167e276c4f089d913ca30fc64489b313562f3444b80670b02325c5bc8ca11abe06d45638e5118aa262c42082b111ea241c0cd88ac81db009c0dc4035800e2d7c01a80b7000e028a01ac3810069036e177834281af001c54940bf863239a2057c43701e5020e24e8ced08c6020a04bc54d017d018e7a08a2900c62212045c55d0c7e28f203cc66f1ced01b60308886806b001c0308010804f1c940e24007800e009c3828143006a082430a837d06fe1e2c3d38d5b05b60f1c1038001057243542108f67068500d6003802704b60cc470e4027800e009c349838106fa0b6c1bf81a1040d009e00380790412025c01380790412001c1be82db006a01e4104800706fa01b416d4079800e013c01380071c3a00d40038e1d00db009c02285f3025a099432a82ae804f001c01381f104120ae41be84bb05b60dfc053823f040d009e003801d8702022a005c24f24f1001e00589bd000e07c425d800b00021a4c0ed8395040a1b3400e82770aa63e7a00ec00b003a0e54349800703b6000410286cd03e212ec5208a0d004e0982003c00b137a001c0058693003a01e4036877705461ff203cc00700161a4c1ca801d01b602bc21b807901e502be06d800700161a4c1ca801d05de00d48e2807513b6086c18c87fd23ae1b343948a4115a501d661f900300b9001e00580070f4e0d945eb400780161a4c057886d174603741eb80750cfe0e5400e81b90d9a036c0e5854d24d228e449080d7068e07349208c29041e001c0f2801e815f02bc005886d174619fc3498395016a036c07680f381c60572076c5cf1a1e04e2057cbe3001501b61ca81810372154c366809a804f03240df401f8f060efa005c0db015e002c00f801d004e01b421b80df01da0e64025832d147e1b5c2a3864d19fa108478d40ed865a002436b8c6904ae43346d08379091203e40f68ff10571037e004827703022ba455f8b0b017f18bc657406d804e002c036801c8163060451084851ba501b6014832d0dae151c48485fb241a193408584211b5a0de45f589ef02e21fb41b580df06822852014c6d718d243341cb8da11c0d009e06d80af003e03cc013802901d9009e21b80f700da041401380b08053007c005834f003a433424b84890dae31a46ad833104ae445c3c580db015e03cc21b80f702c6493c3fb93530ade02fc06180c5035234cc315840f06920c1c22b802903010416116900f030103de15c817315ed03ce00f80af01b6002c13480ed003a17ec2a3920d01d20d3c36b87f70ade02fc06180c51cca074c0f1810502a212ac38c871506ce1e2c0eb8661153621040b982b881db27fc4fe8c75187e017407681f1054639ba076c62f238d017602e8ae6805310dc00480e300522b9c4688ab8805310dc00480ed01c600a45738ae9157203cc02b84f905be0a3a058c0b1068503b60138ae715d218bc19940b18412081c6788260815f002c0578681031202c205cc421001d02c62a385e3093a053485440af93ce0072013c0e30ffa288c0138af88017007c00581f104120ae425d80a7840a0b440f88001002e1b345bc89f313d626dc5e68a5d0f361d1c3758bf117c20b5c2668603030a03dc4d840598b522102005c00b003e007437187770012)))) (q (q (ReplayFast.packedGroup 6 0x14006802900b62be410d862f046a333c95a83d517de0104655405b8eee0032014c02900b601ea02ecb110bae2b1202dc02900b64b3c580405b800a00a4027c00d009e1c940518d47089204c2027c72505b100fe00287290e4a240c56e4029801a013c01f8b0907ba2c645238b450d9a016c7578b271fc217447e789db13c227644f6831f187e26ac029802914e223d445b83c1091a232c7f881bd0ce601f428b870b0e52092202dc3dd036a2b342eb8d2513da276c3a98c3f17f618ac0da86750aca178c2a3830b0b8a1ae43f5849924862b0437d403f809e016c51b8b0122f22c441ee805d163e3f8445985d118de276c4ec89e5007e24bc5e6889700f20aca02ec3dd146e06d456285d71a4a27b44ec89e5007e2f3444b8a711086357c4ba405b8e52016c027800d00ba2b545698ad11e1e05e202ec005046a0e442b08ccf256a240c6e382750e0610dc1ea80f50fd632ac315829680b7003439480050cea178c2a382a70e96240c5688f0f07ba105410e404f81320032023d365000901160818a268083175c55d403199d20012006c01d002200140068031166a2c7483b80410ffa3f8447283b1161d01068bd8c0a806300343908a37160245e458f83dd20ee010458885d11fc231bc4f689d913ca00fc0188bcd112e24b421c4041800a0f7458f8a370ae20ec456288e1111e413c65589ed007e1dbc3b688ea807f10543644035800a17bc55340298c723d12006c01d000a003401a8aff161e0f7483b845900522b0a01ac00d0b4a1c845808b1107ba07f483b82670053175c084400d801a41da00ec1b90e42040200ac005046208a481d82c880230afc5a2400d800a15742ed8f071a1e0e440fe81350a8e375c118848b0026459c93f8086800f0cdc002c007003a0034104845b001a004415c8395000e0b2c0f884bb04120b4400e801505de0d0c18c8005019e24ec0ce827f04ee154c01a8261200618bc18a868f13d602fc035820717ea247c068935d052a0b6c18282110882077c47188ad10f6198c2638610802b003400382cb041207c41018b7b13d6004415c839506b6003402280110572024c00e4011800e00340f88209002200fc4fe4011801a07c425d8011000e007400a80290a16098416582db060a09dc10482d10f2e04843c888b900c627dc44b844103b2001c00682cb04120b440f887910f2e048445c806313e627144f88967111a258441e8201008221043308a4f0f9214cc29b86bf0b9e1392020c00d01ad00a600e86d7001a09dc00382cb04120b440f88c690f1601041a18029006a098421b854b00de25c41258c3f13fe018c0534041801a082434e81f0802b0034008800705960e94067813b002a0d0c0068007059608240f8820316f627ac5e680450bde09dc41e8201003a1c1409283c70082103c2868421201e19dc42c4041803a0cc40038125008a0cfc13e83cd07a63e441a289cd139e0a1c2d1932f050500560068007059608240f8820316f627dc44b8767082a01047b34011801a001c067801d008e004416d8015017a0d0a023c01d000e011409d90c91b050056003800d059608240f8800522bd004600e8007107a0bd2006c01d000e003470e8125009d0036006869315ee001c57881dd143e0074023850b15ce004457480151fc217444ed89d91a1a30fc5e6806700ab1e441474011801a00740038693008e2bc43988d95159d00360038381002200340e2805b039601740c08fe10e62039c02a8075031d01560068007038a1cc4073805b03960e0402e81811fc227640298bcd05460c04008801d00de015203ac39513ca225c4ec8053054606041808007038a0074866935d00de12240e680dd01360d2c2d983d704fe1b4c36a8663000501be196935b04ae43346d08489150901760068007038a00741c080110dae1cc46c180e680ab007400380dd05522dcc45040418f8a3fda006c055001a016c020805d05de01fa02ec05b001a01541f68381003a001c03a80af13b60b9a020c00700aa003402d806f07da0e04398804100ba00ec4608a1b020d0176008801d26b600a43c580df0bda13e455e4041800e0154006805b00de1cc41c0801d015e0494050400d8702004400e800d00ba1cc4045804107ce2b8a045c00d07021cc4008801d07ce02ea02ec00d00b601541c08011003a20f439880bb00822b4c5248097156d01069ad90cd1b420102006c05b00aa0e0400e80071626025c0064055800e0e5402a805d1dca2b8a02ec381000e016c04a8055007631d44ec805d0e62022c56a8a1b0ba213b49088d0d1335015602a8813065a02541ca801d0702004436b800726b6095c8668da104fa0f4c683871a8117025402d805d0e6201541f68381002200745698029086e37d202ec3ed0702001c51d8b13164202947f084ed0315015602d8095072a0e04008801d000e03dc045873101424d6c3c5812500ba022c1c084370bee1ff468680e309da015463a8a230cda266a02ec05d13fa48c204ac395003a0e0400886d70aca027c398809501770e0405d80a115c502ee00e8d95002102860038d8c813f016c2b28395003a0e0400886d7000e2d2c045809590263552045c381003a001c58191b50182038a02dc381002200d6285801d803a0e5401a805b04ee154c10287e5000e076c1778a2d04d9016e01a8205000e0b2c0f884bb003a) (q (ReplayFast.packedGroup 6 0x4c12052c075024a0014224807503f9028629d849b090203ea04fc6410cee1344292403f807e42aa04cc09f000901d603a800906f6021491b8099000a3f9c35a85470bf6193490681e3013f042c07081508133002403a8085246e01dc15a80050d6a0c941bd85470bf624243268a3f17d6078c08581d5081e054435c80e10c56125c38a878b0672225203ac00900ea0ad403b80050012026491b832506f641dc5ed87291fce4b5c2a385fb249e2b44039813301d607940d381b70d7248ac3308db70ea6396204cc38b15b5025e83e85d1012b0e2c569408d800a0c940778b8723be17cc13d89d7044e0b1419581fb213a01cc2af81e50a8e0dc435c808d1b2d01d6002832500120dec04a804101061c842a3808700ea333c11a92b5044e2e6450b81a300e638fc129830d22b640ca04ac005064a00241b185570117020c3908087871a2b0a041c38d158901ee002829d0bde2a9c783824f045204d4186828080ef0e2c07340578cee10b2006c0050bd2268a004c057001201dc00689bd00f6001203bc009001a015c0028e350449015e002800d00ee002402b807b838a063439880e680ef002402b81c50e56040202bc005001a01dc004818f0a16072c116807b00ae06041a78325003501ee0048077001a063c06e850b0396024436b924f00e6193404181811fc227645e6809311423a6403d4083893a159434585be80ef00240068055810a0892022c79511f21a1a01dc08b103500a63a980288013003400480870a1601141ca8055012e00ec4ed8c3f237e18bc57c87c316250156006808707ce011600680870a16002404180970076276c4ec8c3f179a46fc04a800d010e142c0048083012e00ec4ec8bcd13b630fc1218c11008a46fc03b863900aa3854330862b0dae026405082fb0a490266041800d010e142c0048097007627645e689db1822011461f91bf048601dc31c8055103a4a6404f8098814300143a982bd0dfa120423b8237045e05b40394097800a021c0c6800c8107003404386d7001212747828f5f224214bc0414055801a021c285800916122c0c04b8054810f00140438009065d026e0028325072204946d78c390b820da409390ad13d9021e04d8009001a028404384370147049409d40a1801210c202acaf915f644646868054813f25cc04b409b8012003409d8089800a0c941c882b71b5e459c61c825706ae44848f481d109620cac044822280330064581409987ca06443fe89d9179a276c4d9878f11fe25941d484ce8013001400680091c6a0472048c0050dae4b5a043c279010d0236048808d0c01021e4f6808723f1025e69f8af8811718bc9a24079800a40ec1bb8072801300142a3800d1a76021401980790b82012c3fe89db13b2304461f8bcd01161b5c96b924f19fa1934484807309ae023418780930012025440d8753143a1f6c232878b0b0648c458c40958c5e2c6457c8b771615024e591867b0e81022e006803300f217043fe89db187e34ec13c808712e62c22043c7fd13b6304402289d9187e25cc5e68af915f61ef457f4079800a003404283250a8e1ad42fd83930c9a28fc04681e32636042c2078d9702a21ae4070862b092e483452882790f1622544084033800a021419285470bde01e4025813700660a14043834f006a40ec2c88597258a3c343fb870d0fb500d600285ef064a151c01a86df04ba274488b8c530d72263c6d640878bde151c31f8145006a19ec4e84085800a095c1c884ac80f30014285832504d201e203dc78b104d01e60778393147e275a010c35700090036006802101d900360108085001a0e5403d8079086e1ff44ed8c3f01160214010880480f30014006808500f601e40be808680ff2c0c589807f158d021e0068085072a021c05b8021029101ee002802100f20214006844900f600ec4ed8c11187e00141ca83250726024c80688048127001457c8afb0c5e400c5448fb8811718bc8df4085804201e403080b7000a01e40108d47167d01e601081fc80d709ec00240298a9a2262010c02903720214014800d00420014224800d009300141ce886d0a8e17ec95d80491b0a13042289309066a2f2c83340418ac20012014c06b008200341ca8777005210dc03c80870e522c0458887fd07ba42d2043cab715a62b4403fc62f2132349203cc00d00f2010203ec005064a08d42ab8903256a333c1c88b99044e068c71f80730f6e0c343d6853f206501ee037800c80f300144368903032e1fac0e74075a0a20012037c4e7000901ae020800d00b721b4027c0050bf6151c19281bb0726183492792d7048a3f74099832b0d810106002800d04f221b483b85471b0a0cd4020872116020f744f680b50ac2009c4704041800a21b413c8aff07ba27b405a8561004e2392014c0b510da19fc013cb2b0271003601481b9004e00a406e800d00b6063c0dc808500d609c45f687fc8053010403d8005008200a4006804f146e2c0459f82ff0ffa02dc224806100b9013e002804f008300a40068041168a2c241ee87771632400c4f8872918ea2b8c03587fc80830014014800d00822c048bc83dd0eee2c44317805719562c7c2eb806b079e2b12020c029001a016c0208fbf0ffa1ca40358f0f15a618bc32e406b800a173c19282350722333c95a890303462fbc80887f1086e02cc5cc8a311a1e018e4d18a988083) (ReplayFast.packedGroup 6 0x30fc0148395005500a63178029103500ae005802b02c20042012c02b004a007c01c402b8016004400480910dae02cc927864d01c201cc21081670bea025467680ab1b5a03dc253867c804b0084005c01f0276004402d8279004a1704105923713da002c1ea862b0c5e0044004802b0dbe05240ba864c80570044004856b0086050c32686dd02ed009600f805b246e09e409d804b00220024059812b0bde04dc142846508fe00d4070862b0b2e206c00580bb13e2239410789a10d8e1bd200fc025003d00862858010803f007c00882790042026c02d80870e5601c2010c011001201fc0a780210202029c09a4025800a004200fc0850023002417780110012007c0dc87250e52071409680e6803f0044032801f025e2014012802b008e27c40639002808f259c7ff80c9021500ae00f8011025e00240158641008d00ae004802b008f03840aa402b8012204c240813911da011c3f886d902ee13dc0284025825e004402d805d0e4a01b200fc06500b6028491b8079003e1534317809701461ff460f8cab13b6276401283f1187e2f3401540a380f2016c02e85d70151007e050806500f2016c91b8011001202cc40980a3003e02fc21b87fd13b6304461f80a5103602ec098875306a2022c0bb401f80120384320801e814b016c00480b3019203d42c5835108ca0482051c009102601e402d9237002202cc315815b086e1ff44ed8c110146007c05d813106a205bc0bb87830115007e2a3805b0096002407080af003e1dd47438095011625bc35081e08147016c004881302b610dc05980c901ea028c0a183510a923a0409040a3814a007a050c0a10021007e00480af014e007a050c12d0011025e75b8b4481171b646db406580220194030812e80cb1ddc00840238abe025a00ec0cb02321e0c0874011803a02840e4808b014600441ca862f00150046051808b003a02840e481fd00b6002400887fd13b627644f18c3f179a014c63f802304f229ec81489ed0c56204c0ad81990a96484403283ef1099028e05080a30e420172006c00d0025022e02d808a814341dc05081fc8163016c0e681cb0bae063c00481511a7602c2038c38d158d00ae0c3807114e200aa0b0c0090166204c36b815f81a615ac04a825d041a0a642b6415190261b5c05980d30ad6025412e8ced142a049c38b80a71b420f32063c3d502a902fe05988130aca057c50886d90e9605dc063812d02a202fc30d82ed05e1057e40985651aa9025e04b85a0806318fc0184149902602cc1ba4143902602cc17680570c4502e6059807f1ab202e438e8012826711143a340318abe204c018829f02661b740bb82d4824f05d483a91bb23ce125c0bb405d80b60172051c05b24e10286004807f020240ec03d405b82c2016c00480b300fa051c05181490286049c0af800509fa1be407d90a1014236845f5414982c2016c0048147014621fc0a4416180b607f40a2812e812f191c32580ef012e01ca0afc4210211045e08b814701c6046c1e28d54800b0634002415d86a600120acc32f0009055e7e8800482ab333c00241518fa600120a7c29d000905360f7800482931cdc00241478d6a00120a2c4490009050e86d8004827f2a9c002413d888e0012055c0ab000904e65b080048267368c002413186520012096c85b000904a64818004824f4864002412386c60012090c8630009046e21e8004823330d40024117970e001208acb7f000904467838004821f3d3c002410d8b720012085d2b50009042698d8004820f4b1400241059e1a0012081c5210009040692c800481fb47bc00240f7a2d20012079d167000903c680f800481df456400240ed9b8a0012075d0a70009039661c800481c742c400240e19fda001206fd001000903767f3800481b3048c0024007800e22d206bc0070645034e6ae800481a322bc00240cb81e20012060c325000902fe1aa8004817b001c10f40bb86c2001205bc35d000902ce1938004815f0fdc00240a787f20012052c3590009025e11b8004812b08bc002408984620012041c23500090206114800480ff0e44002407d8726001202dc05b00ee002203ccad30e522c4203bc0050376493c39b4075800a18fc2af901e80c700141c9832713ba397408780b900c501ae00291df170e0b141fc807880b700240209077007f001435a864d08424c6a00cc5450d71002e04087fc80130014004837b00ea0e5400c923700b600fc11a92b5199e063413a81a30106044c160800b00d601f4392807e80d7051c002405b803200241c681cc807f002400c8087000a002400c8075246e38d439080828077001414e83250d221edc1d790a7093e0dca00cc007000a01d41ca800906f602240538077064a06ec03580950c5e01bc04b805b014a006401f80e500760f744f88cd512ce03241ae82271e72119419d405b8112016c03a406b80d60222053c005089202260028075065e0014004808900ea0c941bd907701fa1934484842b17d5022600280751c6a06840fe4075814e00240448075014a01dc15a873107ba3cac5b240a7811200241c58ad0814b0e2c56e4089800a002405280a7199e4ad40d18113058202241bd8235064a2e6413a80750402240c0238e3f265a0a2425a87ff04a612cc6cb86be814f00240528075014e021c395845c811300142ab8009014a01d404480a7871a))) (q (q (ReplayFast.packedGroup 6 0x206c4f88967001a081439382db0216051400380c9086e3ffa00ac00b07ba3f4c410401180160024001800d040a0ae43c9800f000a3d9c1a186a70012002c130807f0106042c0aa8103028a037406f80c901ea0f543f5802b086e356453f8cd5013d003e00080030012081400680610d4d003600081fc800f001c03f80c100de005c006842b001d001e21480ea800b00040058009149d000e00080090595000600a89bd0016002400e8261000a18bc15c800704ee199470b834300060054000801f00ee1702002c0090006005404886d7249e01cc15c80050c9a2424000809300423a646ba804b2009000e00c8003000e004400fc00b001209dc00a8085003a0984317881b13e2259c1258cfb08ca151c08e80fb144a0ae2008c0090032007400a85c1032a008415c40079a760052001c009001600440118207004a007c16d8389072a0ae400e80150b82098413b854b1706080c003846b0006009c4f889eb13ee259c5e688971d8a210c2718a18804f0024005801d072a0ae400a80230b82009413b820704c2152c5c1801f05b60e2401383430a8e001c23280fb0936143424b88130002207453d83d50c5634bc5798272800700240118025003e151c00a800708ca03ec2448203003a098423485f9000209dc2a583950b82081c15c8417005227c44f989eb0496237c4db82e10b5a16cc41f800303ee1d22003c0090016004400e83950572005401185c1004a09dc10382610a962e0c00f82db0712009c2fc8001040600c4003803313e227dc4b388971d8a027427187948067002c008806900ce00f43ca4007801209844ba884313fe26844b388df0dea161c0568213000d00c600485f90002008c012801f05b6081c1ca82b9003a00542e0826104ee152c5c18203082e00a44f889eb1342259c17086f519f622e410c8042805300240058011081e00741ca82b9002a008c2e0802504ee081c130854b1706007c16d8389004e0d0c4098001040601a440e8a7b007a265c1ea862b0a0e0e7c6978af30476049c12f8012804f00240058011000209842a582030b8610547b389f113e627ac4fb879f12ce38c45e688971d8a02740224025842a0052011c00b00120e5415c8279004300240058015018217ec03e8147007e28fc326834303c602645568f66803b0054285801d137a005200ec0090016008c01080b3057200741018015010a04ac2a385ef009609dc14284c10cca00d4315903b0b2e34e4083810519fd008e0108031002900860198014803f021400a401d803a065400a401d80d6007400a807d029a023200ec0090016005408d8075024603c400085f9062e03a4315814b0281006600482ea802b00241028015072a000400e8277003e0064103843701b6002c008800904c218bc2a986cd07ba207466a89f113e627ac4fb80d5019a259c12588df136e2eac0e08bdd063e1e74233811f051a13343a740198032005443682ef009d007e3bb80198012002c00a886d003e0074000839504c2080c00c85471b0a0cd4024843701820bbc03f834307ba335406480f3016e02241958113033e059200cc0090032081200fc0090406081400c801510da00a481d865101120c340768bac803b0054436867f016a4394013401780fe177401d40158012002c15c801d003e098400a82770cca008a00ac0090016007400f82610c5e153401083a7002a1b8c15c82050002005c366805920522254123866b0cd227c44f9840f082e259c4db8115030a229c3a48747040e253c0fb84c5099a035c06685ae8047000400b8058803f1ddc00a401d8012002c00a801f0042204c00e80010572005c10286cd025a01dc0118025081e107c42191b7112a015c4fe84c30c5603fc29287f10ad605bc04a8a14804b03844098d2f02de03d407e80728047151c3ba86410902022c0ab80fb14ea078200ec021002a120c00e8022803f005405f8020802b002400582b90406005413b80250cca00dc130862f003d00de004800b0022005413b82b9004a19942a9820504061b142b88001002e007c5f8899d0c6a18cc4ff89fd134230fc4d98069009a1d243a3805f11e607dc266895308da1c8c05e86f4804b002410282030032002400582050572080c00a80370042000400b827704c2152c40980b30d8a0104103843717060b7401c88b9059a105c012805717c222548db856b13fa18ac2618081187e149440e80f507aa02ea01cc009001609842a582dd0002080c36289450072010c53d89f113e6259c4db813319f5010e00580110c6e18e444240398016002400082030d8a01a41f789f313d6070c4db8bcd054a1d1c5f884df02f5009600582cd082e015c01240378012081410180190c7e00a603f807a802b00241018205002a006639182da802b00a4010802b0bb61574088801500fe023c0808d5901be079c81d8037003100ae2f180b300fe023c6ac800c8053018c010402597c203fc4fe402180120d0c004800b0572000400b8f66803f002400582b9002e34e2008c00905a1002e0f880098012016c008800b003e07140a98731021a1b5c07380d9010603440108501027a03bc23281cb01c203243fe82bb13b605746088bd91025007e00482ef00b6002c0e6838d0022007c08680210ffa27645e680530161007e00580550021002e008805b003e002c08686d7004a48dc3fe89db1822) (ReplayFast.packedGroup 3 0x1c15c80c1001a003c0088261205227ac5e6802f019e006c13b4011800e142c006400f800e000400686d7001e0304409815e801b001400580070012003c15c800d002e038c207801104c2334413b8ef700550046000800700120014005800d002e038c20780e501f201fc00782b91526045c008829304ee211c44a85cf0c5604fa00bc0010275004605c8006801b000409d80050016000c00080070012003c00882b91526080c07280e3001a103c33b889523c218ac2618525024a00b2008c215000d003e002800b001200041a182b915263d9a006c007001214340714007800600240058011072a003c130862f000a)) (q (ReplayFast.packedGroup 2 0xd0c00d80cf0022005c28582610c5e34d44f989c50dae04a406982db0ade0c143e4853300321ec43d987b700261634084820700960e2467e8015018603140ec8688803700040048007019e005c36b878b0033001c00690cb2141005e000815900190046006823d000d003e1ca800d8016001400080030012) (ReplayFast.packedGroup 0 0xd05de002c000800f000600240038005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476677 : (runProg 6 (evenMask 217) (s2476677,get4 s2476677 0) p2476677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h48 h52 h53 h58 h59 h61 h64 h91 h100 h112 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u116 := (R u52 Z2647 52)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476677 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z828 65),Z3884,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1525,Z2276⟩,⟨⟨(R u71 Z301 71),Z3321,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z999 u116 116),Z3978,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u100 Z1731 100),(R u112 Z2415 112)⟩,⟨⟨Z496,Z3509,Z496,Z496⟩,⟨(R u32 Z1174 32),Z4084,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1950 70),(R Z2592 u122 122)⟩,⟨⟨(R u6 Z635 6),Z3733,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1388 32),Z2135,(R Z2800 u117 117)⟩⟩,⟨⟨⟨Z35,(R (R Z3182 u61 61) u64 64),Z35,Z35⟩,⟨Z868,Z3908,Z868,Z868⟩,(R u91 Z1572 91),Z2324⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3372,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z4002,Z1057,Z1057⟩,Z1786,(R u112 Z2467 112)⟩,⟨⟨Z533,Z3563,Z533,Z533⟩,⟨(R u57 Z1235 57),Z4128,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1993 71),(R u52 Z2649 52)⟩,⟨⟨(R u70 Z674 70),Z3778,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1417,(R Z2168 u122 122),(R u53 Z2821 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z3934,Z897,Z897⟩,(R (R u32 Z1613 32) u64 64),(R u112 Z2357 112)⟩,⟨⟨(R u65 Z405 65),Z3417,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z4023,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R u100 Z1851 100) u116 116),(R u112 Z2487 112)⟩,⟨⟨Z563,Z3619,Z563,Z563⟩,⟨Z1275,Z4155,Z1275,Z1275⟩,(R u112 Z2045 112),(R u53 Z2710 53)⟩,⟨⟨Z709,Z3827,Z709,Z709⟩,(R Z1454 u61 61),Z2211,Z2859⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3263 u123 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z947,Z3958,Z947,Z947⟩,(R u65 Z1685 65),Z2382⟩,⟨⟨Z450,Z3467,Z450,Z450⟩,⟨Z1132,Z4046,Z1132,Z1132⟩,(R u6 Z1914 6),(R Z2537 u117 117)⟩,⟨⟨(R Z601 u5 5),Z3696,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1320 u122 122),(R u121 Z2098 121),(R u53 Z2760 53)⟩,⟨⟨(R u112 Z769 112),Z3862,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1487,Z2253,(R Z2911 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z3132 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z835 65),Z3896,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1530 u96 96),Z2287⟩,⟨⟨(R u71 Z309 71),Z3325,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1003 u116 116),Z3982,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1746,Z2420⟩,⟨⟨Z504,Z3519,Z504,Z504⟩,⟨Z1193,Z4089,Z1193,Z1193⟩,(R u7 Z1965 7),Z2606⟩,⟨⟨(R u6 Z644 6),Z3741,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1392 32),(R Z2142 u58 58),(R Z2804 u117 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3192,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z873,Z3918,Z873,Z873⟩,(R u91 Z1578 91),Z2328⟩,⟨⟨(R u1 Z370 1),Z3378,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),Z4008,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1827 100),(R u112 Z2472 112)⟩,⟨⟨Z540,Z3569,Z540,Z540⟩,⟨(R u121 Z1251 121),Z4133,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z2000 71),(R u52 Z2656 52)⟩,⟨⟨Z682,Z3787,Z682,Z682⟩,Z1430,Z2177,Z2838⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z3236 u59 59) u64 64),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z919 u27 27),Z3938,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u1 Z1650 1),Z2361⟩,⟨⟨Z421,Z3427,Z421,Z421⟩,⟨(R u70 Z1103 70),Z4029,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u53 Z1864 53),(R u57 Z2496 57)⟩,⟨⟨Z570,Z3631,Z570,Z570⟩,⟨(R Z1292 u58 58),Z4163,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2064,(R (R u53 Z2722 53) u61 61)⟩,⟨⟨(R u71 Z721 71),Z3832,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1475,(R Z2220 u123 123),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3295,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u52 Z960 52),Z3962,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1701,Z2396⟩,⟨⟨Z457,Z3473,Z457,Z457⟩,⟨(R u71 Z1146 71),Z4053,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1921 6),Z2548⟩,⟨⟨Z610,Z3712,Z610,Z610⟩,(R u91 Z1354 91),(R u121 Z2106 121),Z2767⟩,⟨⟨Z792,Z3868,Z792,Z792⟩,(R u32 Z1492 32),(R u100 Z2257 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z3144 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3900,Z847,Z847⟩,(R u32 Z1536 32),(R Z2297 u61 61)⟩,⟨⟨(R u71 Z313 71),Z3333,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u53 Z1022 53),Z3988,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R Z1769 u36 36),Z2425⟩,⟨⟨(R u91 Z512 91),Z3531,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R Z1213 u96 96),Z4117,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u7 Z1973 7),Z2636⟩,⟨⟨(R u6 Z653 6),Z3750,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1403 91),Z2148,(R u53 Z2810 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3204,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3922,Z882,Z882⟩,(R u32 Z1589 32),Z2336⟩,⟨⟨(R u1 Z379 1),Z3385,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z4012,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1836 100),(R u112 Z2479 112)⟩,⟨⟨Z552,Z3593,Z552,Z552⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4138,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z2005,(R u52 Z2665 52)⟩,⟨⟨(R u7 Z694 7),Z3801,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1436,(R Z2193 u59 59),Z2849⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3245,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z928,Z3944,Z928,Z928⟩,(R u65 Z1670 65),(R u112 Z2366 112)⟩,⟨⟨Z431,Z3437,Z431,Z431⟩,⟨(R u7 Z1118 7),Z4034,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1880,(R u57 Z2503 57)⟩,⟨⟨Z576,Z3639,Z576,Z576⟩,⟨Z1301,Z4167,Z1301,Z1301⟩,(R u57 Z2074 57),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨(R u71 Z729 71),Z3839,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1479,Z2226,Z2895⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u112 Z3302 112),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z972,Z3968,Z972,Z972⟩,(R Z1719 u36 36),(R Z2404 u48 48)⟩,⟨⟨Z466,Z3491,Z466,Z466⟩,⟨(R u71 Z1153 71),Z4059,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1935 70),(R u52 Z2557 52)⟩,⟨⟨Z618,Z3718,Z618,Z618⟩,(R (R u91 Z1370 91) u123 123),Z2117,Z2779⟩,⟨⟨(R u1 Z802 1),Z3876,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1497 32),(R u112 Z2261 112),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3178,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3904,Z858,Z858⟩,(R u32 Z1544 32),(R Z2302 u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3341,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1041,Z3996,Z1041,Z1041⟩,(R u100 Z1777 100),(R u112 Z2463 112)⟩,⟨⟨Z522,Z3547,Z522,Z522⟩,⟨(R u57 Z1223 57),Z4122,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1978 7),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u70 Z667 70),Z3757,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1410 91),(R Z2164 u122 122),(R u53 Z2817 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3209 u122 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z3928,Z892,Z892⟩,(R (R u32 Z1609 32) u64 64),Z2348⟩,⟨⟨(R u65 Z396 65),Z3408,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4016,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1847 100),(R u112 Z2483 112)⟩,⟨⟨Z558,Z3614,Z558,Z558⟩,⟨Z1270,Z4150,Z1270,Z1270⟩,(R u100 Z2038 100),(R u53 Z2703 53)⟩,⟨⟨(R u7 Z701 7),Z3808,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1450 u61 61),Z2200,(R Z2855 u117 117)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3258 u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u91 Z935 91),Z3948,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u65 Z1679 65),(R u112 Z2371 112)⟩,⟨⟨Z440,Z3445,Z440,Z440⟩,⟨(R u7 Z1126 7),Z4041,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1903 u69 69) u117 117),(R u121 Z2522 121)⟩,⟨⟨Z580,Z3661,Z580,Z580⟩,Z1312,(R u57 Z2081 57),(R u53 Z2756 53)⟩,⟨⟨Z739,Z3858,Z739,Z739⟩,(R u32 Z1483 32),(R (R Z2245 u36 36) u48 48),(R Z2907 u116 116)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3317,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z983,Z3974,Z983,Z983⟩,Z1724,(R u112 Z2411 112)⟩,⟨⟨Z474,Z3501,Z474,Z474⟩,⟨Z1163,Z4079,Z1163,Z1163⟩,(R u70 Z1944 70),Z2586⟩,⟨⟨(R Z627 u69 69),Z3724,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u91 Z1374 91) u123 123),Z2124,Z2793⟩,⟨⟨Z814,Z3880,Z814,Z814⟩,Z1513,(R u112 (R u100 Z2266 100) 112),Z3052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3101 u122 122) u123 123),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z830 65),Z3885,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,Z2278⟩,⟨⟨(R u71 Z302 71),Z3322,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1000 u116 116),Z3979,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u100 Z1733 100),(R u112 Z2416 112)⟩,⟨⟨(R Z500 u27 27),Z3510,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u32 Z1178 32),Z4086,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1951 70),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3735,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1389,(R Z2138 u58 58),(R Z2801 u117 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3183 u58 58) u61 61),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z870,Z3911,Z870,Z870⟩,(R u91 Z1573 91),Z2325⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3373,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),Z4003,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1789,(R u112 Z2468 112)⟩,⟨⟨Z534,Z3564,Z534,Z534⟩,⟨(R Z1237 u27 27),Z4129,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u71 Z1994 71),(R u52 Z2651 52)⟩,⟨⟨(R u70 Z676 70),Z3780,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1421,(R Z2169 u122 122),Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z898,Z3935,Z898,Z898⟩,(R u1 Z1644 1),(R u112 Z2358 112)⟩,⟨⟨(R u65 Z409 65),Z3422,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1099 70),Z4025,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1852,Z2488⟩,⟨⟨Z564,Z3620,Z564,Z564⟩,⟨Z1277,Z4156,Z1277,Z1277⟩,(R u112 (R u100 Z2048 100) 112),(R u53 Z2712 53)⟩,⟨⟨(R u71 Z714 71),Z3828,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1457,Z2214,Z2863⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3291,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,Z3959,Z951,Z951⟩,Z1687,Z2393⟩,⟨⟨Z451,Z3469,Z451,Z451⟩,⟨(R u71 Z1139 71),Z4047,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1915 6),Z2541⟩,⟨⟨(R Z602 u5 5),Z3707,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1321 u122 122),(R u121 Z2100 121),(R u53 Z2761 53)⟩,⟨⟨(R u112 Z772 112),Z3863,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1488,(R u112 (R u100 Z2254 100) 112),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z3137 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z837 65),Z3897,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1531 u96 96),Z2289⟩,⟨⟨(R u71 Z310 71),Z3327,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1004,Z3983,Z1004,Z1004⟩,Z1758,Z2421⟩,⟨⟨(R u91 Z506 91),Z3521,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1196,Z4113,Z1196,Z1196⟩,(R u7 Z1967 7),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z648 6),Z3742,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1393 32),(R Z2143 u58 58),Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3198,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z875,Z3919,Z875,Z875⟩,(R u91 Z1579 91),Z2329⟩,⟨⟨(R u1 Z373 1),Z3380,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z4009,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1829 100),(R u112 Z2473 112)⟩,⟨⟨Z548,Z3570,Z548,Z548⟩,⟨(R u121 Z1252 121),Z4134,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z2002 71),(R u52 Z2658 52)⟩,⟨⟨Z686,Z3789,Z686,Z686⟩,Z1431,Z2183,Z2839⟩⟩,⟨⟨⟨Z188,(R (R Z3237 u59 59) u61 61),Z188,Z188⟩,⟨(R Z924 u27 27),Z3940,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u1 Z1653 1),Z2362⟩,⟨⟨Z424,Z3432,Z424,Z424⟩,⟨Z1105,Z4030,Z1105,Z1105⟩,(R u53 Z1866 53),(R u57 Z2497 57)⟩,⟨⟨Z572,Z3632,Z572,Z572⟩,⟨(R Z1293 u58 58),Z4164,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u57 Z2067 57),(R u53 Z2723 53)⟩,⟨⟨(R u71 Z723 71),Z3833,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1476,(R Z2221 u123 123),Z2887⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u112 Z3296 112),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z963,Z3965,Z963,Z963⟩,Z1710,Z2398⟩,⟨⟨Z459,Z3483,Z459,Z459⟩,⟨(R u71 Z1148 71),Z4054,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1923 6),Z2551⟩,⟨⟨Z612,Z3713,Z612,Z612⟩,(R u91 Z1356 91),(R u121 Z2107 121),Z2768⟩,⟨⟨(R u1 Z795 1),Z3873,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1493 32),(R u100 Z2258 100),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z3150 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z849,Z3901,Z849,Z849⟩,(R u32 Z1537 32),(R Z2299 u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3335,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1025 u5 5),Z3993,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1773 100),Z2427⟩,⟨⟨Z513,Z3540,Z513,Z513⟩,⟨(R Z1214 u96 96),Z4119,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u7 Z1974 7),Z2639⟩,⟨⟨Z656,Z3752,Z656,Z656⟩,(R u91 Z1404 91),Z2150,Z2811⟩⟩,⟨⟨⟨Z88,(R Z3205 u122 122),Z88,Z88⟩,⟨Z884,Z3925,Z884,Z884⟩,(R u32 Z1590 32),Z2337⟩,⟨⟨(R u1 Z382 1),Z3386,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1077 6),Z4013,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1838 100),(R u112 Z2480 112)⟩,⟨⟨Z553,Z3595,Z553,Z553⟩,⟨(R u121 Z1260 121),Z4139,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z2011,(R u52 (R Z2672 u36 36) 52)⟩,⟨⟨(R u7 Z695 7),Z3803,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1440,(R Z2194 u59 59),Z2850⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3246,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u91 Z929 91),Z3945,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u65 Z1673 65),(R u112 Z2367 112)⟩,⟨⟨Z433,Z3439,Z433,Z433⟩,⟨(R u7 Z1120 7),Z4037,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1883,(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨Z577,Z3641,Z577,Z577⟩,Z1306,(R u57 Z2076 57),Z2753⟩,⟨⟨(R u71 Z730 71),Z3840,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1480,Z2227,Z2899⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u112 Z3304 112),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z979,Z3971,Z979,Z979⟩,(R u100 Z1720 100),(R Z2406 u48 48)⟩,⟨⟨Z468,Z3495,Z468,Z468⟩,⟨(R u71 Z1155 71),Z4060,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1938 70),Z2560⟩,⟨⟨Z619,Z3719,Z619,Z619⟩,(R (R u91 Z1371 91) u123 123),Z2118,Z2790⟩,⟨⟨(R u1 Z804 1),Z3877,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1499,(R u112 Z2262 112),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3905,Z860,Z860⟩,Z1549,Z2309⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3351,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R (R Z1053 u69 69) u117 117),Z3997,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u100 Z1778 100),(R u112 Z2464 112)⟩,⟨⟨Z527,Z3550,Z527,Z527⟩,⟨(R u57 Z1225 57),Z4123,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1979,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u70 Z668 70),Z3763,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1411 91),Z2165,(R u53 Z2818 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3210 u122 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z3931,Z894,Z894⟩,(R (R u32 Z1610 32) u64 64),(R Z2351 u48 48)⟩,⟨⟨(R u65 Z399 65),Z3410,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4018,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R u100 Z1848 100) u116 116),(R u112 Z2484 112)⟩,⟨⟨Z559,Z3615,Z559,Z559⟩,⟨Z1271,Z4151,Z1271,Z1271⟩,(R u112 Z2039 112),(R u53 Z2704 53)⟩,⟨⟨(R u7 Z703 7),Z3817,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1451 u61 61),Z2201,(R Z2856 u117 117)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3259 u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z937,Z3951,Z937,Z937⟩,(R u65 Z1681 65),Z2372⟩,⟨⟨Z442,Z3446,Z442,Z442⟩,⟨(R u7 Z1127 7),Z4042,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1904 u69 69) u117 117),(R u121 Z2523 121)⟩,⟨⟨Z590,Z3663,Z590,Z590⟩,(R Z1317 u122 122),(R u57 Z2083 57),(R u53 Z2757 53)⟩,⟨⟨(R u32 Z745 32),Z3859,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1484 32),(R u112 Z2250 112),(R Z2908 u116 116)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3318,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z991,Z3975,Z991,Z991⟩,Z1725,(R u112 Z2412 112)⟩,⟨⟨Z478,Z3503,Z478,Z478⟩,⟨Z1167,Z4080,Z1167,Z1167⟩,(R u70 Z1946 70),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3725,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,Z2128,Z2794⟩,⟨⟨(R u65 Z821 65),Z3881,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1514,(R u112 (R u100 Z2267 100) 112),(R u52 Z3072 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z832 65),Z3886,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1528 u96 96),Z2280⟩,⟨⟨(R u71 Z303 71),Z3323,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1001 u116 116),Z3980,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1736,(R u112 Z2418 112)⟩,⟨⟨Z501,Z3512,Z501,Z501⟩,⟨(R u32 Z1181 32),Z4087,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1952,Z2594⟩,⟨⟨(R u6 Z641 6),Z3737,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1390,(R Z2140 u58 58),(R Z2802 u117 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3184 u58 58) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z871,Z3912,Z871,Z871⟩,Z1575,Z2326⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3375,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z4004,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1798,(R u112 Z2469 112)⟩,⟨⟨Z537,Z3566,Z537,Z537⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4130,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u71 Z1997 71),(R u52 Z2652 52)⟩,⟨⟨(R u70 Z677 70),Z3784,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1427 u96 96),Z2170,Z2824⟩⟩,⟨⟨⟨Z141,(R (R (R Z3234 u59 59) u61 61) u64 64),Z141,Z141⟩,⟨Z902,Z3936,Z902,Z902⟩,(R u1 Z1647 1),(R u112 Z2359 112)⟩,⟨⟨(R u65 Z412 65),Z3424,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1100 70),Z4026,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u53 Z1860 53),(R u57 Z2490 57)⟩,⟨⟨Z567,Z3623,Z567,Z567⟩,⟨Z1290,Z4157,Z1290,Z1290⟩,(R u112 Z2051 112),(R u53 Z2713 53)⟩,⟨⟨(R u71 Z717 71),Z3829,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1458,(R Z2217 u123 123),(R u52 Z2866 52)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3292,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z957,Z3960,Z957,Z957⟩,Z1693,Z2394⟩,⟨⟨Z453,Z3470,Z453,Z453⟩,⟨(R u71 Z1142 71),Z4049,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1918 6),(R u52 Z2545 52)⟩,⟨⟨Z607,Z3708,Z607,Z607⟩,(R u91 Z1349 91),(R u121 Z2102 121),(R u53 Z2762 53)⟩,⟨⟨(R u112 Z778 112),Z3864,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1490,(R u112 Z2255 112),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3138 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z840,Z3898,Z840,Z840⟩,(R Z1533 u96 96),Z2291⟩,⟨⟨(R u71 Z311 71),Z3328,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u53 Z1013 53),Z3984,(R u53 Z1013 53),(R u53 Z1013 53)⟩,Z1760,Z2422⟩,⟨⟨Z507,Z3522,Z507,Z507⟩,⟨Z1202,Z4114,Z1202,Z1202⟩,(R u7 Z1968 7),Z2632⟩,⟨⟨(R u6 Z650 6),Z3746,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1394 32),Z2145,(R u53 Z2807 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3199,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,Z3920,Z878,Z878⟩,(R Z1584 u96 96),Z2334⟩,⟨⟨(R u1 Z376 1),Z3382,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),Z4010,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1832 100),(R u112 Z2475 112)⟩,⟨⟨Z550,Z3589,Z550,Z550⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4136,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u71 Z2003 71),(R u52 Z2660 52)⟩,⟨⟨(R u7 Z688 7),Z3793,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1433,(R Z2191 u59 59),Z2840⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3239,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z925,Z3942,Z925,Z925⟩,(R u1 Z1659 1),Z2363⟩,⟨⟨Z425,Z3433,Z425,Z425⟩,⟨Z1110,Z4031,Z1110,Z1110⟩,(R u53 Z1869 53),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨Z574,Z3633,Z574,Z574⟩,⟨(R Z1294 u58 58),Z4165,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u57 Z2070 57),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨(R u71 Z726 71),Z3835,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1477,(R Z2222 u123 123),Z2888⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u112 Z3298 112),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u52 Z964 52),Z3966,(R u52 Z964 52),(R u52 Z964 52)⟩,(R Z1715 u36 36),Z2399⟩,⟨⟨Z460,Z3488,Z460,Z460⟩,⟨(R u71 Z1150 71),Z4056,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1924 6),(R u52 Z2553 52)⟩,⟨⟨Z613,Z3715,Z613,Z613⟩,(R u91 Z1360 91),(R u121 Z2109 121),Z2770⟩,⟨⟨(R u1 Z798 1),Z3874,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1494 32),Z2259,(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3155 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3902,Z854,Z854⟩,(R u32 Z1538 32),(R Z2300 u61 61)⟩,⟨⟨Z315,Z3337,Z315,Z315⟩,⟨Z1032,Z3994,Z1032,Z1032⟩,(R u100 Z1774 100),Z2434⟩,⟨⟨(R u91 Z516 91),Z3545,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R Z1215 u96 96),Z4120,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u7 Z1976 7),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u70 Z661 70),Z3754,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1405 91),Z2152,Z2814⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3206 u122 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z3926,Z886,Z886⟩,(R u32 Z1595 32),Z2339⟩,⟨⟨(R u1 Z385 1),Z3388,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1079,Z4014,Z1079,Z1079⟩,(R u100 Z1840 100),(R u112 Z2481 112)⟩,⟨⟨Z554,Z3596,Z554,Z554⟩,⟨(R u121 Z1261 121),Z4147,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z2014,(R u52 (R Z2673 u36 36) 52)⟩,⟨⟨(R u7 Z697 7),Z3805,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1442,(R Z2195 u59 59),(R Z2853 u117 117)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3252,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z931,Z3946,Z931,Z931⟩,(R u65 Z1675 65),(R u112 Z2368 112)⟩,⟨⟨Z434,Z3441,Z434,Z434⟩,⟨(R u7 Z1122 7),Z4038,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1889,(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z578,Z3645,Z578,Z578⟩,Z1307,(R u57 Z2078 57),(R u53 Z2754 53)⟩,⟨⟨(R u71 Z732 71),Z3841,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,Z2233,Z2901⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u112 Z3307 112),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z980,Z3972,Z980,Z980⟩,(R u100 Z1721 100),(R u112 Z2409 112)⟩,⟨⟨Z469,Z3498,Z469,Z469⟩,⟨(R u71 Z1156 71),Z4061,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1940 70),(R Z2566 u58 58)⟩,⟨⟨Z622,Z3721,Z622,Z622⟩,(R (R u91 Z1372 91) u123 123),Z2121,Z2791⟩,⟨⟨(R u1 Z806 1),Z3878,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1500,(R u100 Z2263 100),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3906,Z863,Z863⟩,Z1550,Z2315⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3352,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R Z1054 u69 69) u117 117),Z3998,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u100 Z1780 100),(R u112 Z2465 112)⟩,⟨⟨Z528,Z3553,Z528,Z528⟩,⟨(R u57 Z1226 57),Z4125,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1988 71),(R Z2646 u123 123)⟩,⟨⟨(R u70 Z670 70),Z3775,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1415,(R Z2166 u122 122),(R u53 Z2819 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3211,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,Z3932,Z895,Z895⟩,(R (R u32 Z1611 32) u64 64),(R Z2353 u48 48)⟩,⟨⟨(R u65 Z402 65),Z3413,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),Z4021,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R u100 Z1849 100) u116 116),(R u112 Z2485 112)⟩,⟨⟨Z560,Z3616,Z560,Z560⟩,⟨Z1272,Z4152,Z1272,Z1272⟩,(R u112 (R u100 Z2042 100) 112),(R u53 Z2706 53)⟩,⟨⟨(R u7 Z704 7),Z3823,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1452 u61 61),Z2203,Z2857⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3260 u123 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u91 Z939 91),Z3952,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u65 Z1682 65),Z2374⟩,⟨⟨Z443,Z3456,Z443,Z443⟩,⟨(R u7 Z1129 7),Z4044,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1905,(R u121 Z2528 121)⟩,⟨⟨Z596,Z3682,Z596,Z596⟩,(R Z1318 u122 122),(R u121 Z2093 121),(R u53 Z2758 53)⟩,⟨⟨(R u32 Z751 32),Z3860,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1485 32),(R u100 Z2251 100),Z2909⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3319,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z994,Z3976,Z994,Z994⟩,Z1727,(R u112 Z2413 112)⟩,⟨⟨Z481,Z3505,Z481,Z481⟩,⟨(R u32 Z1168 32),Z4081,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1947 70),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R Z632 u69 69),Z3727,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u32 Z1386 32),Z2130,Z2796⟩,⟨⟨(R u65 Z824 65),Z3882,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1516,(R u112 Z2268 112),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3104 u116 116) u122 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z834 65),Z3895,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1529 u96 96),Z2283⟩,⟨⟨(R u71 Z308 71),Z3324,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1002 u116 116),Z3981,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1744,Z2419⟩,⟨⟨(R u91 Z503 91),Z3517,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1186,Z4088,Z1186,Z1186⟩,Z1958,(R u52 Z2595 52)⟩,⟨⟨(R u6 Z642 6),Z3739,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1391,(R Z2141 u58 58),(R Z2803 u117 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3187,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z872,Z3917,Z872,Z872⟩,Z1576,Z2327⟩,⟨⟨Z368,Z3376,Z368,Z368⟩,⟨(R u6 Z1065 6),Z4007,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1826 100),(R u112 Z2471 112)⟩,⟨⟨Z538,Z3568,Z538,Z538⟩,⟨(R u121 Z1249 121),Z4131,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z1999 71),(R u52 Z2654 52)⟩,⟨⟨(R u70 Z679 70),Z3786,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1428,Z2171,Z2837⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z3235 u61 61) u64 64),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z905,Z3937,Z905,Z905⟩,(R u1 Z1649 1),Z2360⟩,⟨⟨Z417,Z3425,Z417,Z417⟩,⟨(R u70 Z1102 70),Z4028,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1863,(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨Z569,Z3629,Z569,Z569⟩,⟨(R Z1291 u58 58),Z4162,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u112 (R u100 Z2054 100) 112),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨(R u71 Z720 71),Z3830,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1462,(R Z2219 u123 123),(R u52 Z2872 52)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u112 Z3293 112),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u52 Z958 52),Z3961,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1698,Z2395⟩,⟨⟨Z454,Z3472,Z454,Z454⟩,⟨(R u71 Z1144 71),Z4052,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1920 6),Z2547⟩,⟨⟨Z609,Z3710,Z609,Z609⟩,(R u91 Z1353 91),(R u121 Z2104 121),Z2764⟩,⟨⟨(R Z786 u96 96),Z3866,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1491,(R u112 Z2256 112),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z3143 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3899,Z845,Z845⟩,Z1534,Z2294⟩,⟨⟨(R u71 Z312 71),Z3331,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u53 Z1019 53),Z3987,(R u53 Z1019 53),(R u53 Z1019 53)⟩,Z1763,Z2424⟩,⟨⟨(R u91 Z510 91),Z3524,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R Z1210 u96 96),Z4116,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1971 7),Z2633⟩,⟨⟨(R u6 Z651 6),Z3749,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1395,Z2147,(R u53 Z2808 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3200,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,Z3921,Z880,Z880⟩,(R u32 Z1588 32),Z2335⟩,⟨⟨(R u1 Z377 1),Z3384,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1074 6),Z4011,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1834 100),(R u112 Z2477 112)⟩,⟨⟨Z551,Z3591,Z551,Z551⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4137,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u71 Z2004 71),(R u52 Z2662 52)⟩,⟨⟨(R u7 Z691 7),Z3795,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1434,Z2192,Z2841⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3241,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u91 Z926 91),Z3943,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1661,Z2365⟩,⟨⟨Z428,Z3434,Z428,Z428⟩,⟨(R u7 Z1113 7),Z4032,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1874 u5 5),(R u57 Z2502 57)⟩,⟨⟨Z575,Z3635,Z575,Z575⟩,⟨(R Z1295 u58 58),Z4166,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u57 Z2072 57),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨(R u71 Z727 71),Z3837,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1478,Z2223,Z2893⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3301,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u52 Z970 52),Z3967,(R u52 Z970 52),(R u52 Z970 52)⟩,(R Z1716 u36 36),Z2401⟩,⟨⟨Z463,Z3489,Z463,Z463⟩,⟨(R u71 Z1152 71),Z4057,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1925 6),(R u52 Z2554 52)⟩,⟨⟨Z616,Z3716,Z616,Z616⟩,(R u91 Z1365 91),Z2112,Z2771⟩,⟨⟨(R u1 Z800 1),Z3875,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1496 32),(R u112 (R u100 Z2260 100) 112),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3158,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3903,Z856,Z856⟩,(R u32 Z1543 32),(R Z2301 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3339,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1035,Z3995,Z1035,Z1035⟩,(R u100 Z1775 100),(R u112 Z2462 112)⟩,⟨⟨(R u91 Z519 91),Z3546,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1216,Z4121,Z1216,Z1216⟩,(R u7 Z1977 7),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3756,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1409 91),Z2161,Z2815⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3207 u122 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3927,Z889,Z889⟩,(R u32 Z1601 32),Z2346⟩,⟨⟨Z391,Z3390,Z391,Z391⟩,⟨(R u70 Z1086 70),Z4015,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R u100 Z1846 100) u116 116),(R u112 Z2482 112)⟩,⟨⟨Z556,Z3613,Z556,Z556⟩,⟨Z1269,Z4149,Z1269,Z1269⟩,(R (R Z2033 u36 36) u48 48),(R u53 Z2701 53)⟩,⟨⟨(R u7 Z700 7),Z3806,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1445,(R Z2196 u59 59),(R Z2854 u117 117)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3257,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u91 Z933 91),Z3947,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u65 Z1676 65),(R u112 Z2369 112)⟩,⟨⟨Z437,Z3443,Z437,Z437⟩,⟨(R u7 Z1124 7),Z4039,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1901 u69 69) u117 117),(R u121 Z2516 121)⟩,⟨⟨Z579,Z3651,Z579,Z579⟩,Z1309,(R u57 Z2080 57),(R u53 Z2755 53)⟩,⟨⟨Z735,Z3854,Z735,Z735⟩,(R u32 Z1482 32),Z2239,(R Z2906 u116 116)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3312 u96 96),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z982,Z3973,Z982,Z982⟩,(R u100 Z1722 100),(R u112 Z2410 112)⟩,⟨⟨Z472,Z3500,Z472,Z472⟩,⟨Z1158,Z4062,Z1158,Z1158⟩,(R u70 Z1941 70),Z2573⟩,⟨⟨Z625,Z3722,Z625,Z625⟩,(R (R u91 Z1373 91) u123 123),Z2122,Z2792⟩,⟨⟨(R u1 Z809 1),Z3879,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1512,(R u100 Z2264 100),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z3907,Z866,Z866⟩,(R u91 Z1571 91),Z2323⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3353,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4001,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,Z1783,(R u112 Z2466 112)⟩,⟨⟨Z530,Z3559,Z530,Z530⟩,⟨(R u57 Z1234 57),Z4126,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1991 71),(R u52 Z2648 52)⟩,⟨⟨(R u70 Z673 70),Z3776,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1416,(R Z2167 u122 122),(R u53 Z2820 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3231,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z896,Z3933,Z896,Z896⟩,(R (R u32 Z1612 32) u64 64),(R u112 Z2356 112)⟩,⟨⟨(R u65 Z403 65),Z3415,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1095 70),Z4022,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R u100 Z1850 100) u116 116),(R u112 Z2486 112)⟩,⟨⟨Z561,Z3618,Z561,Z561⟩,⟨Z1274,Z4154,Z1274,Z1274⟩,(R u100 Z2043 100),(R u53 Z2707 53)⟩,⟨⟨(R u7 Z706 7),Z3826,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1453 u61 61),Z2209,(R Z2858 u117 117)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3262 u123 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u91 Z942 91),Z3957,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u65 Z1684 65),Z2380⟩,⟨⟨Z448,Z3462,Z448,Z448⟩,⟨(R u7 Z1130 7),Z4045,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1912 6),(R u121 Z2529 121)⟩,⟨⟨Z599,Z3689,Z599,Z599⟩,(R Z1319 u122 122),(R u121 Z2096 121),(R u53 Z2759 53)⟩,⟨⟨(R Z761 u48 48),Z3861,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1486,Z2252,(R Z2910 u116 116)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3320,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z998,Z3977,Z998,Z998⟩,(R u100 Z1730 100),(R u112 Z2414 112)⟩,⟨⟨(R Z495 u27 27),Z3508,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u32 Z1172 32),Z4083,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1949 70),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z633,Z3729,Z633,Z633⟩,(R u32 Z1387 32),Z2132,Z2797⟩,⟨⟨(R u65 Z826 65),Z3883,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1517,(R u100 Z2269 100),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476677 ok2476677)
