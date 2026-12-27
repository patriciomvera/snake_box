import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 141841429446660) (lf 13422805064) (lf 141841429446660) (lf 141841429446660)) (lf 8855301943827497320592) (lf 186923151433748) (lf 3227907)) (node (lf 1450129) (lf 95507501207548606221221916) (lf 69825498701915) (lf 3342673)) (node (lf 123708011454621) (lf 111063963566275) (lf 130307900137643) (lf 12483338298)) (node (lf 102815948431523) (lf 129207314768067) (lf 62129856716849) (lf 16107315312))) (node (node (node (lf 1122437) (lf 138553095848026) (lf 1122437) (lf 1122437)) (lf 103366442524820) (lf 15034163400) (lf 3260685)) (node (lf 270345) (lf 139101174472861) (lf 1585320401457348640) (lf 3514795)) (node (lf 55528357437477) (lf 117111747289283) (lf 62129722662989) (lf 16107044869)) (node (lf 7315365933) (lf 15906480331) (lf 9445818464106941382832) (lf 11275272232))) (node (node (node (lf 368669) (lf 16107044966) (lf 368669) (lf 368669)) (lf 66524816023593) (lf 51133398294605) (lf 3309863)) (node (lf 1286173) (lf 12953575599) (lf 9445746396616225063072) (lf 3342703)) (node (lf 8412526040113556504708) (lf 6912811079) (lf 139104127639725) (lf 14630838362)) (node (lf 4228243495) (lf 13893198023) (lf 876603) (lf 105565599039546))) (node (node (lf 1433745) (lf 103366643761306) (lf 121510733455565) (lf 3522881)) (node (lf 14832345237) (lf 141300197744825) (lf 1062977070777794724) (lf 3416479)) (node (lf 10920724719606218145828) (lf 128107668971721) (lf 69826572574799) (lf 12886089792)) (node (lf 62125695688745) (lf 101553310987325458780586000) (lf 8523735135) (lf 125357211287616)))) (node (node (node (node (lf 1204359) (lf 14227914836) (lf 1204359) (lf 1204359)) (lf 33538930286629) (lf 121510330671253) (lf 3449251)) (node (lf 1220629) (lf 106115557187757) (lf 6376087631) (lf 3490133)) (node (lf 2617548835) (lf 46734412128323) (lf 1071986469458493610) (lf 13422862408)) (node (lf 129204361715875) (lf 1679437) (lf 1657386792527724592) (lf 16912621692))) (node (node (node (lf 1122439) (lf 128657893703776) (lf 1122439) (lf 1122439)) (lf 1564857) (lf 121510733373595) (lf 3211535)) (node (lf 87421711769747) (lf 9298023808194401632412) (lf 123710025179345) (lf 3457381)) (node (lf 95119098552483) (lf 125907840344261) (lf 68726792429613) (lf 16912449541)) (node (lf 15906218155) (lf 14832738501) (lf 25233924152) (lf 105565196386356))) (node (node (node (lf 1417361) (lf 131957099724906) (lf 1417361) (lf 1417361)) (lf 12416622761) (lf 53332555767837) (lf 3211569)) (node (lf 4093878293) (lf 864796144299262110) (lf 195720318328868) (lf 3482023)) (node (lf 56628003266595) (lf 113812943986883) (lf 139104396091597) (lf 15704580202)) (node (lf 11879702695) (lf 16040714439) (lf 8389500989) (lf 123157785346106))) (node (node (lf 1695879) (lf 35738222026797) (lf 139103053766813) (lf 3342661)) (node (lf 12819112095) (lf 141300197728417) (lf 1612349146650951718) (lf 3441023)) (node (lf 128104447402149) (lf 8560262142083443769480) (lf 61030076833839) (lf 14228267092)) (node (lf 62126769446953) (lf 132505178595529) (lf 141304224686305) (lf 12885884992)))) (node (node (node (node (lf 1597587) (lf 138552693194836) (lf 1597587) (lf 1597587)) (lf 1387139475112755220) (lf 118761551593620) (lf 3383707)) (node (lf 46732801187861) (lf 103916399665309) (lf 123710025195727) (lf 3244381)) (node (lf 11476983971) (lf 55530505183301) (lf 62129722712165) (lf 14630821978)) (node (lf 1053937981860438178) (lf 7315529805) (lf 132507057856721) (lf 102265856147496))) (node (node (node (lf 9740205152083120300036) (lf 15033417824) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1515577) (lf 999920078253801626) (lf 3326223)) (node (lf 120409073885339) (lf 69823350956091) (lf 141302345490593) (lf 3408231)) (node (lf 125905692565667) (lf 8412634141899923931268) (lf 132507057873125) (lf 1105937)) (node (lf 12684992677) (lf 1695823) (lf 1040509) (lf 123157382692916))) (node (node (node (lf 1417373) (lf 16107110512) (lf 1417373) (lf 1417373)) (lf 1531963) (lf 105180088500219139439820828) (lf 3506485)) (node (lf 10805813403) (lf 35738356162593) (lf 130307766132933) (lf 3424633)) (node (lf 11745435815) (lf 1477224663142154308) (lf 8855504637150434525356) (lf 1106046)) (node (lf 12819226795) (lf 53331750412365) (lf 141304224653501) (lf 131953878499386))) (node (node (lf 927837191354318982) (lf 33539064504349) (lf 139103322218701) (lf 3490121)) (node (lf 14966841503) (lf 9445602264933595480224) (lf 132506789159081) (lf 1187845)) (node (lf 128105521225897) (lf 113813212455107) (lf 132507192090831) (lf 15033573472)) (node (lf 106114751783085) (lf 132506252353737) (lf 141304157569248) (lf 119860189937736)))) (node (node (node (node (lf 73733) (lf 14630568026) (lf 73733) (lf 73733)) (lf 101716973625493) (lf 22952001606) (lf 3326217)) (node (lf 117110136348821) (lf 106115557138605) (lf 1843297) (lf 3318163)) (node (lf 55528088969251) (lf 97926681079912863791333380) (lf 68726792478821) (lf 835589)) (node (lf 4094042157) (lf 100344827939109294114947140) (lf 141303419117745) (lf 123156577386536))) (node (node (node (lf 368657) (lf 15301804132) (lf 368657) (lf 368657)) (lf 3825639465) (lf 53332555817045) (lf 3178789)) (node (lf 120409073868947) (lf 1432213954964701230) (lf 8302034753247350751392) (lf 3195245)) (node (lf 125906229469349) (lf 1630279) (lf 139104127639781) (lf 12483354682)) (node (lf 1433647) (lf 6375989319) (lf 1040491) (lf 131953475846196))) (node (node (node (lf 385041) (lf 1032312) (lf 385041) (lf 385041)) (lf 105015911211163) (lf 123709890978005) (lf 3309887)) (node (lf 10805813397) (lf 11806208974138999439392) (lf 129757943210180) (lf 3539321)) (node (lf 26940786663461) (lf 128106595147973) (lf 69826572574827) (lf 12080783412)) (node (lf 16040583343) (lf 53331750395977) (lf 140754468831420) (lf 109964048269376))) (node (node (lf 401425) (lf 68723839311925) (lf 9298167940976408625308) (lf 3178833)) (node (lf 6509830173) (lf 4765294659) (lf 131957033337000) (lf 11275378728)) (node (lf 8560118009301034107016) (lf 129207314784459) (lf 1080995317913600174) (lf 1187942)) (node (lf 132503030833321) (lf 8855446076609772716176) (lf 3162371) (lf 128656283091016))))) (node (node (node (node (node (lf 1204357) (lf 119860995244116) (lf 1204357) (lf 1204357)) (lf 8855301943827497287824) (lf 186922681532436) (lf 3326211)) (node (lf 1712273) (lf 95509714830349899919622172) (lf 6510338127) (lf 3391829)) (node (lf 864779649745649808) (lf 1613893) (lf 131407411765419) (lf 12885426181)) (node (lf 129204227498147) (lf 981897982156300482) (lf 1657386792662171728) (lf 983057))) (node (node (node (lf 1220741) (lf 14630764634) (lf 1220741) (lf 1220741)) (lf 101167217803412) (lf 1794139) (lf 3293453)) (node (lf 2214764553) (lf 139100905971885) (lf 1585320401457250336) (lf 3375461)) (node (lf 55528894308389) (lf 125907840311491) (lf 62129722662957) (lf 16107217008)) (node (lf 11879686315) (lf 14027432133) (lf 9445818463007429755056) (lf 138549740404776))) (node (node (node (lf 630813) (lf 983142) (lf 630813) (lf 630813)) (lf 8120705081) (lf 51133398294557) (lf 3457321)) (node (lf 2214830101) (lf 12953575583) (lf 1876069) (lf 3408241)) (node (lf 1368103) (lf 6912794691) (lf 139104396091621) (lf 15033491552)) (node (lf 7449468967) (lf 14966972619) (lf 745531) (lf 109963645616186))) (node (node (lf 1695889) (lf 104466155389082) (lf 139103053766869) (lf 3490115)) (node (lf 14832607389) (lf 141300197744801) (lf 196819964190790) (lf 3441021)) (node (lf 10920724715757726105608) (lf 8560262142083443769540) (lf 69826572574767) (lf 13422362641)) (node (lf 62126769446959) (lf 101553901283135817486237712) (lf 8523735103) (lf 12885737536)))) (node (node (node (node (lf 1335431) (lf 128657088397396) (lf 1335431) (lf 1335431)) (lf 33538661720085) (lf 120960776315076) (lf 3482023)) (node (lf 3557007381) (lf 106115557187741) (lf 8523604059) (lf 3359063)) (node (lf 1306066984232058915) (lf 55530505150531) (lf 129758144315562) (lf 14227767301)) (node (lf 129205167055019) (lf 7315497035) (lf 141303419363561) (lf 1032209))) (node (node (node (lf 1368199) (lf 131956428636256) (lf 1368199) (lf 1368199)) (lf 1515687) (lf 122610245001371) (lf 3244303)) (node (lf 120407194837147) (lf 9298023808193998979228) (lf 141302345490649) (lf 3506533)) (node (lf 99517145063587) (lf 125908377215173) (lf 110016382146554406048989228) (lf 16912523388)) (node (lf 11879686309) (lf 15906480325) (lf 25233924152) (lf 109963242962996))) (node (node (node (lf 1679505) (lf 15704457322) (lf 1679505) (lf 1679505)) (lf 12953526441) (lf 68725987057741) (lf 3309873)) (node (lf 6241361941) (lf 1581121) (lf 195719848296484) (lf 3252619)) (node (lf 1324083581899038754) (lf 113263053914246) (lf 139104396091565) (lf 16107233392)) (node (lf 12819243183) (lf 16040845519) (lf 8389369917) (lf 125356808634426))) (node (node (lf 1433759) (lf 35738222026781) (lf 123709890928845) (lf 3162439)) (node (lf 14966595743) (lf 7121298999747529801888) (lf 132506789388489) (lf 3473791)) (node (lf 128104984289447) (lf 8560262142083443753096) (lf 69826438291535) (lf 14630469649)) (node (lf 91880723694654925561987088) (lf 123709085556937) (lf 141304224686273) (lf 138551351017536)))) (node (node (node (node (lf 1597603) (lf 14228111444) (lf 1597603) (lf 1597603)) (lf 11363464596172608667668) (lf 120960574849172) (lf 3178761)) (node (lf 99516339626131) (lf 139100906021045) (lf 123710025195679) (lf 3277149)) (node (lf 93469629776035) (lf 55531042054213) (lf 68727060930667) (lf 15033475168)) (node (lf 1053944579064430763) (lf 6241755205) (lf 141303419347153) (lf 105564391079976))) (node (node (node (lf 756683911430455428) (lf 15301656676) (lf 756683911430455428) (lf 756683911430455428)) (lf 35737953542185) (lf 120960977551514) (lf 3490073)) (node (lf 102815008776339) (lf 69823350956079) (lf 141302345441489) (lf 3424615)) (node (lf 125906229436579) (lf 8412670170696942895236) (lf 139104396091627) (lf 1187975)) (node (lf 15906218149) (lf 5436465223) (lf 1024107) (lf 125356405981236))) (node (node (node (lf 1679517) (lf 138554572243056) (lf 1679517) (lf 1679517)) (lf 105016045559979) (lf 105181121531399715726983196) (lf 3522869)) (node (lf 10537361557) (lf 11806208975238779568176) (lf 130307766132901) (lf 3449251)) (node (lf 11745419427) (lf 1477220814650114056) (lf 9298240007367613317292) (lf 11274616849)) (node (lf 16040452267) (lf 53331750412361) (lf 141304224522429) (lf 12483231802))) (node (node (lf 1187857) (lf 68723570860085) (lf 139103322218653) (lf 3195211)) (node (lf 999903581619609754) (lf 9445602264933327044768) (lf 131957033566408) (lf 1089553)) (node (lf 6789194545579406164104) (lf 120410416455883) (lf 132507192090799) (lf 15301640209)) (node (lf 132503030849705) (lf 8265082710607389065360) (lf 141304157569216) (lf 123158724870216)))) (node (node (node (node (lf 172037) (lf 128657491050586) (lf 172037) (lf 172037)) (lf 103915996881045) (lf 123709622493385) (lf 3178765)) (node (lf 810733704834072708) (lf 106115557138589) (lf 53332690051153) (lf 3408225)) (node (lf 55528357404707) (lf 112713432342723) (lf 59930565189709) (lf 1089638)) (node (lf 7315267629) (lf 14027432139) (lf 9445818464107210014928) (lf 11275124776))) (node (node (node (lf 630801) (lf 138553766936676) (lf 630801) (lf 630801)) (lf 66524279119913) (lf 53332555817037) (lf 3227941)) (node (lf 837756402579759250) (lf 12953575611) (lf 9445746397716005191840) (lf 3309933)) (node (lf 125906229502117) (lf 4899528771) (lf 130307900350669) (lf 12886007872)) (node (lf 3288719399) (lf 7449731143) (lf 1040475) (lf 12080578612))) (node (node (node (lf 647185) (lf 16912466044) (lf 647185) (lf 647185)) (lf 104466222637226) (lf 123709890977997) (lf 3350935)) (node (lf 12684894365) (lf 106115691421873) (lf 129757943210148) (lf 3187075)) (node (lf 22542605918217) (lf 128107132035269) (lf 69826572574823) (lf 12482723857)) (node (lf 8781505959783715651750) (lf 62127843418185) (lf 140754468700348) (lf 116561118134336))) (node (node (lf 663569) (lf 68723839311901) (lf 1826911) (lf 3211601)) (node (lf 53330676293661) (lf 1450199766641705027) (lf 1925227) (lf 12080021509)) (node (lf 10994736881380318609451) (lf 120410416439491) (lf 131957436039342) (lf 15704342545)) (node (lf 132504104607917) (lf 1744981) (lf 3187075) (lf 131954818023496))))) (node (node (node (node (node (lf 1335429) (lf 123159530176596) (lf 1335429) (lf 1335429)) (lf 8855301943827363070096) (lf 1531274456545656852) (lf 3350935)) (node (lf 10403094675) (lf 95509714816837451367415836) (lf 8523620447) (lf 3424597)) (node (lf 1008894837821505680) (lf 46734143692867) (lf 130857723322570) (lf 12885991488)) (node (lf 129205167038635) (lf 1053955576194228418) (lf 1657386792662171696) (lf 1187960))) (node (node (node (lf 1351813) (lf 125359358771296) (lf 1351813) (lf 1351813)) (lf 103366241058964) (lf 122610379350219) (lf 3326221)) (node (lf 1261038684136964104) (lf 139100905971869) (lf 1585320401323032608) (lf 3391845)) (node (lf 55528894341157) (lf 125908377182403) (lf 68727060930605) (lf 983045)) (node (lf 11611234469) (lf 14832771277) (lf 3080313) (lf 11275321384))) (node (node (node (lf 630829) (lf 16912449638) (lf 630829) (lf 630829)) (lf 8120639529) (lf 53332555767885) (lf 3195179)) (node (lf 4093911069) (lf 12819325103) (lf 59930162274341) (lf 3441009)) (node (lf 56627600613411) (lf 6912860231) (lf 132507057823949) (lf 15301927012)) (node (lf 7449600047) (lf 16040714443) (lf 2072701) (lf 116560715481146))) (node (node (lf 1302663) (lf 1548349) (lf 121510733455517) (lf 3178821)) (node (lf 8117414157133615939732) (lf 141300197728441) (lf 196819964190758) (lf 3359103)) (node (lf 10920724719606218145800) (lf 7969930299079227113608) (lf 69826438324327) (lf 13422960712)) (node (lf 35737416605737) (lf 114912858317001) (lf 8523604031) (lf 128655746220096)))) (node (node (node (node (lf 1597575) (lf 131955623329876) (lf 1597575) (lf 1597575)) (lf 1387141674337476644) (lf 990910679573102740) (lf 3514795)) (node (lf 5704491029) (lf 139101174472891) (lf 8523604047) (lf 3424599)) (node (lf 11208532131) (lf 55531042021443) (lf 130857655943338) (lf 14228168788)) (node (lf 129205167022243) (lf 5436448837) (lf 132507192074417) (lf 1187966))) (node (node (node (lf 1630343) (lf 15033368672) (lf 1630343) (lf 1630343)) (lf 1564839) (lf 122060556427466) (lf 3260687)) (node (lf 102814874558611) (lf 1564735) (lf 141302345490641) (lf 3539301)) (node (lf 125905424130211) (lf 125908377247941) (lf 110016824881924623630434348) (lf 1032197)) (node (lf 12685025453) (lf 15906611405) (lf 25233924152) (lf 116560312827956))) (node (node (node (lf 1286277) (lf 138554169589866) (lf 1286277) (lf 1286277)) (lf 106115288703145) (lf 68725987057693) (lf 3391797)) (node (lf 6241624093) (lf 35738356260913) (lf 1603340847750348836) (lf 3375481)) (node (lf 96218610196643) (lf 1646665) (lf 139104127590605) (lf 1106040)) (node (lf 16040468655) (lf 8781650092566125297862) (lf 1711436585126035516) (lf 12483084346))) (node (node (lf 1695903) (lf 68723839311931) (lf 139103322218709) (lf 3227975)) (node (lf 12819095707) (lf 9445602264933595545776) (lf 132506789388457) (lf 3539327)) (node (lf 128104984289445) (lf 12175328519692063703115) (lf 69826438291503) (lf 14630920282)) (node (lf 91882494582086001678942224) (lf 132505178579145) (lf 141304224555201) (lf 12885934144)))) (node (node (node (node (lf 873787397950718084) (lf 123159932829786) (lf 873787397950718084) (lf 873787397950718084)) (lf 103916265447589) (lf 990910679573102740) (lf 3211529)) (node (lf 117108525670547) (lf 139100906021037) (lf 123160269275294) (lf 3342685)) (node (lf 1351717) (lf 55531042086981) (lf 62129722712141) (lf 15301640197)) (node (lf 1417261) (lf 7315497029) (lf 141303419314385) (lf 116559507521576))) (node (node (node (lf 900799099506311300) (lf 128658162139236) (lf 900799099506311300) (lf 900799099506311300)) (lf 4362543157) (lf 122060489179290) (lf 3490077)) (node (lf 120407194820755) (lf 1432179870104240174) (lf 141302345441441) (lf 3457383)) (node (lf 99517413531813) (lf 8412670172895966150788) (lf 132507057873101) (lf 11275395112)) (node (lf 15906349229) (lf 6376005711) (lf 1024091) (lf 12080431156))) (node (node (node (lf 1679533) (lf 16107159664) (lf 1679533) (lf 1679533)) (lf 105016045559963) (lf 105181121531399715726917660) (lf 3277117)) (node (lf 12684861595) (lf 11806208975238779568160) (lf 128108474179749) (lf 3473785)) (node (lf 783718705347707014) (lf 1477224663142154248) (lf 1957999) (lf 11275477032)) (node (lf 12819226791) (lf 62127843434569) (lf 139104127525053) (lf 138550948364346))) (node (node (lf 139273) (lf 35738221977645) (lf 139103053717709) (lf 3244363)) (node (lf 1318945) (lf 9445602263833815416992) (lf 131957033566376) (lf 1187973)) (node (lf 8560118005452542083208) (lf 129206509478091) (lf 131957436268750) (lf 15302008932)) (node (lf 132504104607919) (lf 8855378520966094717072) (lf 141304157438144) (lf 125357748158536)))) (node (node (node (node (lf 303109) (lf 131956025983066) (lf 303109) (lf 303109)) (lf 846777897163456660) (lf 15034163412) (lf 3195149)) (node (lf 954848892909928580) (lf 139101174472885) (lf 53332689952801) (lf 3440993)) (node (lf 55528894275619) (lf 117111478853827) (lf 59930565189677) (lf 15704342533)) (node (lf 4094009381) (lf 13758980293) (lf 8892402629997261095088) (lf 128654135607336))) (node (node (node (lf 237573) (lf 15301853284) (lf 237573) (lf 237573)) (lf 8120639541) (lf 68725987057755) (lf 3211559)) (node (lf 981871590655615122) (lf 106115691405487) (lf 9445746397716005126304) (lf 3342701)) (node (lf 6641602578041397330052) (lf 5302198343) (lf 130307900350637) (lf 13422878792)) (node (lf 4228259887) (lf 7449862223) (lf 1040443) (lf 138550545711156))) (node (node (lf 148439304618000) (lf 104466222637210) (lf 139103322218715) (lf 3408193)) (node (lf 14832378013) (lf 141300197744829) (lf 127558718357668) (lf 3219847)) (node (lf 26940786663433) (lf 128107668906181) (lf 62129856897103) (lf 12483436602)) (node (lf 1450033) (lf 62128917192781) (lf 1153060608667254972) (lf 119859653066816))) (node (node (lf 1187977) (lf 68723570810925) (lf 6510338139) (lf 3244369)) (node (lf 6510092321) (lf 13356277955) (lf 61030211084363) (lf 12080685108)) (node (lf 102816082665643) (lf 129206509461699) (lf 1974385) (lf 15704662122)) (node (lf 132504104607913) (lf 51132995510293) (lf 3195139) (lf 13422755912))))) (node (node (node (node (node (lf 1597573) (lf 125358553464916) (lf 1597573) (lf 1597573)) (lf 1482805) (lf 119311307415701) (lf 3416479)) (node (lf 10335977619) (lf 106115557187765) (lf 69825498701903) (lf 3473749)) (node (lf 1335331) (lf 55530236715075) (lf 130857723322538) (lf 13422362629)) (node (lf 102816082649251) (lf 1053962173398212802) (lf 1657386792661942320) (lf 16912449553))) (node (node (node (lf 1613957) (lf 15033221216) (lf 1613957) (lf 1613957)) (lf 846777897163456660) (lf 122610379350171) (lf 3162383)) (node (lf 1269787) (lf 7084401006900703232156) (lf 141302345490653) (lf 3424613)) (node (lf 88253503491431971867082756) (lf 117111747322053) (lf 68726792429645) (lf 1089656)) (node (lf 12684992683) (lf 15906513101) (lf 25233924152) (lf 102266661453876))) (node (node (node (lf 9887797121271134814212) (lf 1032294) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12953526453) (lf 68725987057749) (lf 3178801)) (node (lf 6241394717) (lf 12819325087) (lf 195720318328900) (lf 3457393)) (node (lf 56628003282983) (lf 12027736546106405347394) (lf 132507057823917) (lf 1106022)) (node (lf 11879702699) (lf 14966972615) (lf 8389501021) (lf 119859250413626))) (node (node (lf 1433735) (lf 35738222026805) (lf 139103053766861) (lf 3227973)) (node (lf 10805829787) (lf 141300197728433) (lf 196819494158374) (lf 3383707)) (node (lf 10920724719606218129416) (lf 8560226109437932765320) (lf 61030076833871) (lf 14227767313)) (node (lf 62126769446957) (lf 123709085573321) (lf 1720444884026638398) (lf 131954281152576)))) (node (node (node (node (lf 1335443) (lf 14228062292) (lf 1335443) (lf 1335443)) (lf 1387141674337476628) (lf 120960776315028) (lf 3547567)) (node (lf 5704687637) (lf 103916399665325) (lf 12913288357932669026382) (lf 3473751)) (node (lf 11476967587) (lf 46734412161093) (lf 1941613) (lf 14630469637)) (node (lf 837765199746654370) (lf 6241787981) (lf 141303419347177) (lf 98967321215016))) (node (node (node (lf 4899282953) (lf 138553498501216) (lf 4899282953) (lf 4899282953)) (lf 12752191654) (lf 122060556427418) (lf 3293455)) (node (lf 120407060603027) (lf 35738356244527) (lf 123710025113761) (lf 3359079)) (node (lf 99517413499043) (lf 7822338331541218279556) (lf 110016824868412175078228012) (lf 1089662)) (node (lf 15906250925) (lf 8707854109071898132676) (lf 25233924152) (lf 119858847760436))) (node (node (node (lf 1417349) (lf 15704506474) (lf 1417349) (lf 1417349)) (lf 105565532881064) (lf 68725718556701) (lf 3424565)) (node (lf 85837127663781805736280084) (lf 35738356228145) (lf 1603340847750348836) (lf 3408249)) (node (lf 11342766243) (lf 44535120437257) (lf 139104127590573) (lf 16912539772)) (node (lf 11745452199) (lf 1712209) (lf 141304224653533) (lf 128655343566906))) (node (node (lf 1695919) (lf 33539064504365) (lf 123709890928797) (lf 3457353)) (node (lf 14966579355) (lf 9445602264933595545760) (lf 128108474212521) (lf 1105925)) (node (lf 128105521160357) (lf 12175328519692063694914) (lf 110621361578709332567638062) (lf 15033171985)) (node (lf 97318524526761) (lf 132506252353741) (lf 141303419248833) (lf 116561655005256)))) (node (node (node (node (lf 1089541) (lf 125358956118106) (lf 1089541) (lf 1089541)) (lf 103916265447573) (lf 778311) (lf 3227913)) (node (lf 117110136283283) (lf 139100906021021) (lf 122610177917086) (lf 3162463)) (node (lf 29139809902627) (lf 97926090784102505085681668) (lf 62129722712109) (lf 15301910628)) (node (lf 3288703013) (lf 7315628109) (lf 141303419314353) (lf 119858042454056))) (node (node (node (lf 237585) (lf 131956697071716) (lf 237585) (lf 237585)) (lf 66524816023605) (lf 1810525) (lf 3359011)) (node (lf 120409073901723) (lf 11732696719620923932718) (lf 9445746397716005191888) (lf 3178861)) (node (lf 125905692598437) (lf 8412670172896167501956) (lf 132507057873069) (lf 12080701492)) (node (lf 8707709976289488486564) (lf 7449747535) (lf 1024059) (lf 128654940913716))) (node (node (node (lf 918828892453732484) (lf 16912449656) (lf 918828892453732484) (lf 918828892453732484)) (lf 103916399583387) (lf 105181121517887267174711324) (lf 3277119)) (node (lf 14832345243) (lf 11806208975238511067168) (lf 130307497435301) (lf 3506553)) (node (lf 1384489) (lf 1477224663142137864) (lf 62129856929895) (lf 12080021521)) (node (lf 16040452263) (lf 62128917192783) (lf 140754468831452) (lf 12483280954))) (node (node (lf 270353) (lf 35738221977629) (lf 139103053717661) (lf 3457357)) (node (lf 4362346525) (lf 1597507) (lf 128108407095464) (lf 11274616837)) (node (lf 8560118009301034123400) (lf 120410282221763) (lf 131957436268718) (lf 835601)) (node (lf 106114751766697) (lf 8855446076609906966672) (lf 141303352131776) (lf 13422608456)))) (node (node (node (node (lf 565253) (lf 14630715482) (lf 565253) (lf 565253)) (lf 103366442524836) (lf 14564360392) (lf 3244301)) (node (lf 172041) (lf 139101174472877) (lf 1585320401457348688) (lf 3490145)) (node (lf 29140078370853) (lf 125907571876035) (lf 68727060930661) (lf 15704563818)) (node (lf 7315234853) (lf 14832738507) (lf 9445818464107209818288) (lf 131952670539816))) (node (node (node (lf 368645) (lf 15704342630) (lf 368645) (lf 368645)) (lf 4362543145) (lf 53332555816989) (lf 3227943)) (node (lf 981886983952621714) (lf 106115691405471) (lf 9445746397715736690848) (lf 3285391)) (node (lf 8412490009117514285188) (lf 56630151028807) (lf 139104127639757) (lf 14228185172)) (node (lf 7449485359) (lf 14027448523) (lf 876635) (lf 12080627764))) (node (node (lf 1302673) (lf 855787295844155546) (lf 123709890977949) (lf 3440961)) (node (lf 12684861589) (lf 106115691389105) (lf 129757741613220) (lf 3391869)) (node (lf 26940786647049) (lf 128106595131529) (lf 62129856897071) (lf 12885426193)) (node (lf 35737416622121) (lf 62128917192777) (lf 139104060407996) (lf 123158187999296))) (node (node (lf 1319057) (lf 68723570810909) (lf 53332690034767) (lf 3260753)) (node (lf 123708011454623) (lf 13624713411) (lf 131407546245323) (lf 12482723845)) (node (lf 129204361732267) (lf 129207314800843) (lf 62129856946257) (lf 16107044881)) (node (lf 7084346957107568115856) (lf 186923151433796) (lf 3219847) (lf 138551887888456))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e324dcc24705d51a7e350869e930b004405c8984936f0d943b249b58a221322477c8ef0b9926ce28f84c69363045426449af8aae138a4d6c2651357143c2ec498d867226324d4c1230991269e28784c69347268c304c6090b492696047821093470f7c24f46b38da61aca4d0c08f11d12306040807f1181267e031805f0f1a125424b899d88ba1a6e2d887888c0f1a0c303869b0941266e121899981fa16a425086098c121b424cbc1230995265607e84a0932722f436648e9880223a434149918daa22844ad498f83d216124c6c55509c517ee2fd862700b9262e49a84c8931311742ed49878b521b3c352c6070d4a13224c2c3850869198646182128c1f183c330498387be160a4c0c3df0b1125fe12382f492fb09142d7497b886e104a4bcc311098d25de2f485d692eb0c0c20949738a1e177a28dc51b12e30c54263496f8112088a2ffc511098d17f62ff830d0bf918a6314805c90df06740cb82d88d5f1b9c43746118b4a1b3430886af122925b6045820e92d7023c201495f92be1df24b4c0fd0945259e0a5863d12cb17fc2fe4963846e2586133820c8c37186c023495f8b721e324aec08f0801256e18984c692b308f42d446a98d52131a4abc3410831254e4a9868292ab1b5c344840090e321c436649538c0e1b3c2d2495185fe0e7419a48f18bd6253c470854911e1253e2ed85d908ee18ca470c2a111c1252e4a5894d88e215342eb494b91e6175c2ec847311c125264448382928f0ea4197494387520cd249fc93f0a9a153c4a14945927e152c2a48943912e015c4a0c2a10bb524fe2eb85d9053e225a49ec239005e029244bc469112d24ee14e8220927307f41764937846e16aa49ac8ad0b4924ce48185a48cdf1b24337493191b61b3a480c1b100ad238e34584188d1b1b4c34648bd8dce1a2a351c8bd0d45006e37880170e4a006c118823d04861bec381872d120216f42d885bb0b721bfc394870f0e3a0a4c05880b9044221b4496809c899b247438a401b8e4a1cb400e801b0b7a16c42dd85b90dfe1ca4387871d11c6007c00e82930b521b3c30386830d4a23b438584630bbe143c29c84cd0e290ad602e82b50caf18b435f8656925f0d04271492d88c6177a34bc6db0d2d24ae143821e8c6309340fe82ea8c0b017430286308b030b5c2c084a292530f7c2514927817210d2492c6830dc21a6a491c54500ad248614e85da923f12142f3491d803e0074265491b86561362485c2bb04b918ce2a4890a8c1b0294319860d0dae16aa48cc341122f156c27149158682139a489c55b09c924460ea80708c13182434e490f8672138a326c6e10c99243637086a49217152c02b49098d4218ca483c46b120b0c9c20549038c121b4232fc6d10da6197a480c90305762402481c9030e5216c4396490391fa240637f85bd0e5923fe28f84c891fb0a3412e48fb8526097247cc21b09bd23de2d486438daa2244272460b8c16190a47ac321081523ce2a7805691e311d42eb48ef8d9e1b7e37086de91db007c00d840291d7230c10648e98c0e1b3c2d448e7870210d2472c459085d238e46f86fa8ca7183c32948e1853e015a46fc5ab0d9e1b8432682108d13183434446a988061aa4364868691bb1a24350865091b71b8434146e58dce1b9246cc4e311af22f436648d5803e0074469c4cb115a16aa468c6d10da61b1231fc6cb0c7d233e00e801b0421232e321860b1195233636685aa91971b542d546718dae0d4c3068670919314e42ec48c7868a10641de84e28cdb1b2c33648c589120d1420c48c1848e2302461c5ab115722ac32648c1853a0bd245fc273041922f637386ae91770ea402b48b98626132a444c39f111122de26e84db0756151c02b48b5831a1432459c0891163045411248af874210ca444c3a10bad21ee444887b105122b635288ab8dc21b3a448c6c90d69219e4338000911f02242004889911220c2446c11509bd2226448882f111a223c0c5818d030a1dc43a187130b76222440a838106fe0de400a807100ae02e423488a984ba03c421748a7817210ba452c2bf04b9228e36a84c71143182c354489f86260ffa44ec11d10fd2236447818b030a1dc43a18713111a20c42d885bb105e205405b80b100e221b402b850508ce0f2c2164899875a1412446c88f030a22343b88713086620c42d8882f113211a402b45fd8bfa000244dc08f041d21fe000812510fd22662338432912f119c02b488f911e20c244ac29710d9223e44787710e2616c4417889504c222262d8882f052e222244ac50b10da0a5c130488f8ee21c4c44780d5106216c4444882f10da142a449c5070a1a06d41d08056911f1dc4389888d0162096c447850710da20bc448c5b11061223e07687710e861c4c0ec8071078a20c428585b10b7620bc40a80b110d9223640a888b8b7620c2444c7710e2616c42dd882f102a0a541bc80568c5318a4443c0470c3b17fc30e48858aae13922fcc5fb0bf20002441c3810a152206000887f808e17e436d861a90fb000433c86db0bf121ee2dc883090f301741f0887390e6189a43bc41910eb1a2c30886cd0b4921ce36d867890e318441a0886f8d5e138a436c5410a7e015a435c28704b921a61a4837b0601219e02e85fd0dba18a2432c62900b9218e17f850490c3090c2d4485f8272137242ec023010a034c05d805f00ad) (q (ReplayFast.packedGroup 6 0x23aa535c123099d27c62ed85d713e210ba520ca3908ce11a45204a6990da1762533c3c313bd29962248445110d298e11d826e94bb111452e4a618a5a011c35e4a5f8eee18a2332c5fb0cc929761ec849e94b707a4169426f84de047e08f820c8cd719ac33249498a7225244f785d694b307a42c349498a9e17640d881a709be141c2858325078a252252bc4391289295604784390801294e0f4823305a5294640081e91301293e1588a4d84ce286a525c23b0b4d29260f48854948f1cbc3c6884f14861fb2522c07b00ee128a521ca3908ee11d4520c86d11c2176251fc4e5147b051c0a288668edb1db400680090016198a18cc319000300043344a3b8b7a170c4114a398bae176c150886c946f111418a83fe946b28d412082370f1d28d63c9823b0f511cde1338736946716f42dd87c6946328c4242848b102928c6418847d104528be0bf8508945b06344914a2b87ba0f5c3144a2981320a6c1104a27848a00bc0b34a25906210f441146db8db6015c511c32d09bd28860e981d70225287e0c68a090a0d28765048504934301bc1e1850d0e66063a1e3c3c707860c024a5c3c7005923f647e8519909e146441e494781de02ea47ec4c710791d4628c84c68e9f0f2c2bd806b09291d36012802304451d2e034806509291d262c5858f0a091d1e2db87458b621f5a39dc99f08c21cea3a1c02b045d1d0602980ba8e7f141c39ec4df0e57043c395473b884a119439980568e73088c11081b1027d1cde119812304191cd61c083008e6714140d4850c8e6303f411f82d88e57069409e471f82421322388c5ed1295005639180148deb1c3439846ef8e0a1bba373c72b0dcd1b7638986dc8d971c9c36546c98e5e1b2235fc71f0d7d1ae638486b88d431bf435046998e361a6233fc7170cfd19de37c86768ce71c0433946638e22198a32dc2bb11f9191637a865a8c771bcc3224071802e18ea014c021005100d60108034803301d400c400d801a01c2005c00b00e100260048070802b1d2c00a47318e7e0052377c73b00291b9e3a780148dbb1d0c00a46cb8e9a0052364c75100291afe3a480148d731cf400a46a18e6e005234cc747002919fe3a280148cef1cd400a46738e720052331c7410029196e39980148c8b1cc400a406780ce0052032c065002900ae01580148c771bbc00a406980d20052023c65b008d000632d80008c33196c30c405d8d320172310c6bf0c41180e35f86028c6f1afc33f46018d96180231ac6cb0c75185e36586168c5f1b7435c462d8dba19ca312c6dd0c89042e373810a85f71a8417d40cf8d42033a1ccc6c90cee0e6217dc66305f5042e31b810a819f18d4067405d8c5e0172310c62d00b9011e31280468c3f187c02346038c42011a000c603000118063008000856f156c15b4945847a26824a1c5eb12890f8e2ab892e83db01e40f641eb80f207aa093c01d024d0c6600f8318862f007c18b43e180f60f82018c07b07c5006600c803087f3009c4a3434b804e250a016c02d06950cce013833287ef020c1fc43f381060fca1fac08307ed081604183f48137008c04d409d804602720ffc08103fd080e040820282070204102403380fe040a014c029006500d60148034820b01fc082432f804e0cba100c081040105560158154866b009c19a4331804e0cc219bc027066d05060128140827f009409f413d804a04f2179c07f05e5277e1ce89de92a3009c4a84a1b81fa08d416a4a1986fe10b250bc37f0a150ba615d82e8942b14cc2ec4a1386fe0f32508c47b09711b4e28084328c9f1b4c3274a0f863e0c02506c32909c1282e077825c941314d429b8056940f143c2c24a05830a096a501c1a9032128061d484de93ff022c13f820e8c47011c34c86228caf195c02e4649886e10b230ec1eb008e187432449fd808e0c5c30f86678d96199a4fdc511101521ce0d2825a856f15742af805d0cae0ada368c3e310e6017235ac18d04b5184613281150419168619c89fa85e7039c068810485d3092c1178143101e202417486110fdd0ba6404824b045e050c40788130ed21c342d286d50da21b2436986b50d3a244c272880d0aaa15940fe84f113f2202c4028923090a061417980f509460f3c2d0859d05d214d412e80d100ad235e46b85a493f70f3c1b249f98bde0fc42d049f786521362179c2f30bd627d62d888109247098c12d80d511251b6e2a389228c4f07ac02e86270c8d19ae36d866a93e7014c028855093e310b40da80d51112015a4f7c47708ea015a4f6c47108e6015a4f5c483094627a61d9841893cf014c02a82a693cb03c416449e38b4e235c27349e1825a136a488c02b1221189e36d862693bf0bfc1c246a389c61a8c26349dd8046037c31949db8046009c20948e38d361b863bc89bb08c611743b88785086e10743b4878d090a16944e286cd06061b9c4db88e28d071b84341895c93b316f43ae49d783d216224dbc08300fa0ce41a089b68d0b1b4c34249d58b621e32353c6d30d4d274e12582f493a303f425249cf846203f416a49cd81fa0b5a4e5c5af13931b34345c6e70d16255a4c9c419132616ba363c6c90d8d271e1ef8350938b16944e1c93107fd0d3e1a78166938313ac48d462b8c56017246cc34111b21692460c243047a1d844608758937726ec3b649bf868226f620c868f0d921ad427149bb8b76) (ReplayFast.packedGroup 6 0x1b9c2da866297272e4c3934b9f8b7a0aec3394b9d888e0ffa5cdc5b70dcd2e662b88504972f08bc5cac14312261cba5c9c2310046009411e86fd84461bf25c8c42d171f0f2c2824b8d83960802573cae70e5d2e2e2c28b8992661b12573c007000a000c2dc85b10d7e2b9c3734b87965e1b9a5c2c24904452e0e31e814a92cf259c5bec1c116f92e06379801711012dfe084820c96fb06ec1694b7b894a0ed40184b79852608921ddc6f3002e139c27283bb10ca221c18a84c716ef0e5c1ff4b7587be161a08fc275023d2dce13a820d16e3065c1694b6f84ee03ec5b44b6d8316098a5b5c19104c129de13b8a7696d316ac32f82d4961312345844b67861a18025b2c51f0b992d8e013802316c3118c2094b5f811e1bcc00b8945080603341c98b5d85062d6e3018654927317ac49c466d8cda0d1a140c6030caa0a025acc28d04b52d5e11e8afa96ab10dc2004b538ac212342f340c585ae03141694b51871a0e3c1ff4b4f969a0b5406380c308012d3606680c908012d2e36b869f0daa1b1c2c382d109492d262f685da968f04945a2c27504192d0e0c585069683001c0028003086e111c4ed86f4967f0ff41084b3d842213142024b3b81f2129259cc23b166d2ade55b8716966700840128b32966f048c4c34b3581e203bc12f4b3383fa05e2598c123117107260278021004a05d40bc81c904011c062de87008c0f03f4303895c965f16c43974b2d947a139a595c09115370c5454d4b29878610ca593c12509912c9629e853b00ad2c8e1a1834510cd2c8615182a500ad22ee2ec85d705460a9445d49018bb2175c26d80e312012c7e14a829713de015c1d585d6963b06a41304b1b84ba069c1314b198b062c5e46885a6962b039c25c4a0384ba09840e88a02962704e426d40eb81d600ca588c87b0f912c3e3b8800b00121b72586c3b910c92c2e26984d5075d2c2619e8418960f08ec5364b058046009c20a4b038606102a580c1fb0b3d2bfe2f485da95fb11b422c882095f7023c461439987b60e6244dc23511352be61ac82fd06612bde22c840e95eb09941064af388e6176a4dac12313692ba633c83e0947328e42398ae895e301ec03c858691e715344794aef862617fa576ca8d02461dca575c30f06a12b9e29c8025004e137a4cfcae700fe020c4cf84c095d328e4534829f13d92b9e03f8083097d2b961f08ae3808e1a02570c44111012b7e20d845915412b7651a85a695b708fc4e64a9d84de2a7256cc5230b092b5e0a284e495a30bfc54fc39d0661292e55c841284df2a7c137497586820d42137c5bd0f4a216411d826f1026292c367864d12ea20f455bc123134928065008ab692eb16f442d826f12e92b3621b8944958b0f741ca8582950f045454349758b7a25d255bc4df09b6162c2758863065d25d63d288591026292c367864d15a209944a28437156a19462e0884e84df16f43d288590476216c32889750bd61fb41338a6d107a169c367864d04de1fb413387a510b208ec107808904a211ec518846315ae2ada137c5bd10621e9442c885b0ca225d42f5826f0fd90cee19d8418950303ec06584a084df08ec133878b0e5a25644cd80fd0d9e1b3436b86d90c9a22f434f860f09460b541c782af04de27ac43249758b7a1e9442c823b0b4e1b3c326890d10b62a0441e8123042202244ba8a3a950316f441888590f4a08ec42a85a70daa19bc367864d10b619445628a8104ca1744446820c950316f43d2885510b208ec2d386d50d9e19341388a630d8e170c42d882308c62ad42ef884f0a1e1e943c5872d10622a042ab8846958b0c0c1958acd100125d6231897515892b5e563841295ab118c2074ad3873a10ca568c239113510461958410945701ec5154acf87be156c2c1426f847209c4137888694a7099c5294acd87be29c2565c33906012afe55f842c9593137c395850a958f0cac2104ac5847629b45358ac384ca25ca560c02f06a52afe0778432957b128c1c784a095770e4c24f4ab981a6021404d4ab788c6276c205840f085e10b404480d3010a02ec17f839d041e01b402f8265070a21b42ef4ab58a72177a559c117042125b629c84de84e309c44b64ab18a521c7a557c7590012003400586a0955b20242ad880c9557120c432445188a2180c34948c39186083a554c00b0ced2a9e00586ca87a70f4c25140a18142059a552c5a90f052a8e19584e095430cac20546518ca22a7e12887468ca3194454ec5bd0f7d2a6e30d830d0bf12a6618a8628952f1ee42ad87b4952b1edc2ac87b8952702340524a918bb617642a788968bfb219453285fd07fd0c26046861b06122592547c3bb0831194632885bd106119463288a498b7a216a523ca6512b92906088818e8ca3291c51d85bd0b821cbc3c687a5109e08e40478a8f0ca21934344865d12ba10dc52085db0bae1fb4132853314921cc2547c20f0422099409188c910792a3603a807902cd2a2e0df81c302c12a262d486cf11b617ec31588650c362994300830986120ffa543c30309bd2a162ad87e2950720dc2ac8834950316142c181e1145529fe0c1850694fb112453dc091080129e611a879294ef02441074a47947616f42e087a510b6204c42784630bb6175c523885904ca14e41198a6d107929d60068009005529ce29e84de94e300bc1ab4a6f8a420f742c14a6d8246))) (q (q (ReplayFast.packedGroup 6 0xc242f385bb08f6198c05882610a02225c218430980060a4c01582ad11f6034c117822505f7092409f427d8b721afa10ec485093d079613c85cc82c70c54186889c82c305940b181df02c1058e264871f02c5058651e886502c2066c44341df828e2a2c27241c98bda28e20e1c4c9024204640e1858902be029406388808387220406380a502be18042c2867d002d05960908163823222020adc1230421013611e808f0c9a00b446d8403061a0c5457d8211169a21fa016c11d0421008e125822e804324c4201400380061c6a00bc3b707c1001e13e88ea800b048c46f400395ce1c5c5c9804d0e0a00140018007005a008412486a10d961694367864d00461c34047804f0db2183c36688bd0daa224446d86f3002e231c2018315061a084408e8b8104ee2d3c07b82d912ca06f4432404f84ea049410940278682009623e84188047000c0038005004a198c026870500461c4c0ad86ca804b001c002800316c62e1a011c007000a000c01680210d96169436688bd0daa2244367864d04921a840ab804d0e0a2e4c3798023160a106c384834113c6138c0e180250cc62d8c373827916fe052c32088c700b900964ab848b0e5d008e0038005000611642368ba08043001c00280030cee01343828ae70e2e009c010804f0e26008c1fd86cb0b4a1b5436686d70cde22f434f841d01fa072435c8025083216842514025809e1c4c242872e8047000c00380050dea013c389804d0d96169436b86d90d3e183c0b1866316c61b9c003800500061b2c33b8705005a2e4c3798023004a093c07e8b41094a08944cd85b7076a0994242873105aa077c32b82b882c7001c00280030d961c4c382815b804e008c4bd404f800e0014001804f0cc6056c37a8007000a000c0138023082611b42da86e682b72e4c0b2815b1142058a0b2cb930c16058e36a85af0e4d056e5738717000e00140018677009a1c145c986f3002e058c09081190d96169436786d50d9a1b5c36c88db112222f4484860f118e056c4f184e506860594200844315c1059637980171646077c0e2816501460b5a0adcae70e2e046409086f3002e051c0ad88650bf6087404683090882221a0b1c72715ce1c5c0038005000619dc265830d062a01343828b930de6005c2d286cf0daa1b3446d8891117a231c17d84e503ca058c545840110ca110c44342fb8b4a1b3445e8007000a000c33b86d51122231c37980171479058e04f8162809f013c3868ae70e2e108c0038005000619dc026870517261b2c2d286cf0daa1b3448688db0c1619bc44888bd118e0bec1b684e50aaa0eec1b381190992058c0b0850f013e07740f4838b08021c8c22789750b3e17a437343bb8ada1cba0f2c1e5024205821c5cae70e2e1bcc00b81e503be057c54c84ca86db0bec0038005000619dc0a3814506cf1bcc00b8b2285f72b9c38b8007000a000c33b85a50daa224436688bd118e1b3c48686d717261bcc00b89e309c6051c51e8865061a0bec31684c7071613f41b6421d95ce1c5c201830d0de6005c05280f7147a058c0b2812103be0eea0e4c34106262b02027c45913b501363978ae70e2e001c0028003005a1b2c2d286cf11b6091c3508b93049619dc59b812305962e4c0038005000616c42de85bb11d61b9c33181a116be0132016c02d0e5e07240038003000a1cbc016804f043a1c8c2f58ba4843b001c00180050d321b2c2d286d511222e5a027c0070006001434c86cb0b4a1b5444886cf0c9a24343a686a1005a2e4c59786e7043a1be40278b97002908765738717024626a42878af50bb1013e0108025043a07f438481730682013a10ec4f11665072615d8700809b2d8c37a402d8e0a001c00280030d961bf40168015039219dc5c985af0daa1b1c448804c809f050c4f1404d804e0084003800500061cbc34c855b122e0d0452c83390d720f3c1b3402d809e013410e874d054e00b210ec599005b00140018007004a008c10e86a10dfa1b2c5d1870d1726009c01085a90e5e1a6436786d50d9a236c33788bd0b261c4c4ba8a6d0d720d9c19c802d129610641e0848b12ba19243314a6d97461c345c98007000a000c36585a90d9e243434c86fd0042009459883410df2278c0a1817492eb2b9c38b83cf07e21c2418989748b272e8c3868b93000e001400186cb0b521b3445e86cf11b61a6439780250046087435086fd004e00842d8848512ba1b9c20c8957086e0ce435c85db0bbe164c1b345998dfa001c00280030d962e4c027804d004e008401282650e9a16a439786990d420aac36786cd11b622f453685550aca1afc299850704a6062c55b85e90e26121420c895706721ae4117836702aa16640bc4ab7800a000c003874d0d422e8c38685d7086e2572536cae70e2e2e4c003800500061b2c2d486d511221bf4010802509ca050c0ba8a6d0ced1bf60118025156e1bf22e3c5c713892ade5c98007000a000c36585af0d9e1934573871717461c345c68723156e1be427887090626023c46d8402956f2b9c55b4b3195ce2cc438b4b8d95ce15f427a8b93000e001400186cb0b5e1b544488699172e001c00180050afa1a6436a8891009e00840128b8d172a05ca5d2c5b10dcd2e8e0038003000a2e1c5d18027004611b42094ba3800e000c00286cb0e0a009c0118713165e1b9c5b1866312f711f44bd899a9743) (ReplayFast.packedGroup 6 0x19d63c2804b0ee2169436686e5123d192612085a68c83148c30d417782f205dc08681408c2b14cc2eb404b80961e32229c48b12ad107e0f1894886df14940f385848097012c34d41c3877a2a3a041c09d044901361da83bd0b05012e03f89bb01060dbc3c285e9172a11ec25c878d00c2017c02480630096122c3b68ba30eea1694367890d12be01343b4842f083610b41c083310c92104c28785d10a022ae442e8a99045226c410f404d86de17b43b0878500c6018402f85e9172a1e34245876d1746013457a807f1376020c23d84b90eea16942de875d05262abc11b826507f6107c1a68614809b070c1b787850bd22e543c6805f00c2018c245876d17461dd428785d10b4a1b3c48680730de2132408a821f0099070e1b787850bd22e543c6805f00c2018c245876d17461dd4287898b06de1e142f6876100fe26ec04185e9172a11ec25c84990f021e3402f806100c6122c3b68ba30eea143c2e8864104860d342d286cf121a1b5c48486d50d8e236c03986f1022a114c2018401062a0c340e18755049201360268aae88a7022404784528c830fec20f4453844a1d621ccc38108590dbe3c288c106de1e343208ba686df26ec2ed878d06de27643ac436f8f0a1dd4041807f137612f4031805f092e176c13284230f1a2e9c287847b133e126446689650ed2106c3b285ab0d9e1b54486864d099222f419d850f0b8a1bc44af811d024a13ec29986010f0219d4471836f041e1a443b480730de2022404584130c3e114c181839892cb1e142d589bb0bb609945d3850f0d9e24344ad86158dae2424367864d11b601cc378808f12ba100c109802d061a058c0918965018e185400c80a4974f26ec2eb4af59376177a324c07f1376020c25c804b08362bd43244ba393762e5423d878d085e0da429c8ab50f1a018403185bd0eba095c2bd8506937711744dd4ba18a1e263a5cac78d00fa169436686e5095617b45ca85a50d9a22f42dc877d08321d84158875d05661b84039806100be1bc403185bb0eda1916216842f0ef20e0405c8b23020e19125cbc29312e52e563c085e70ab61de25c9c313170d2e360cd82d2970f16945c0c8ad09952d8e299897696bf118c4dd4b4191ae0f8a59bc5a50f092cce05c82609663254c2004b2f84fe23aa4e4c9c90b492ca6210840a95c7030c5718030964b19ec0184b218a3e2c7e49a84c693b30a4c4ec4b0584ca084a57dc9d50f1128fe05c84328d470d0435149b788f626fa4cecab30c01238e45e8b088c8314e41b4c5b90ef901f63bc808300fa01cc378899d0b4a1b543668891117a1904345876508320ce41a1834506d213bc27587550f02156c51f464191c619024cec4850ee2017c030806309161db403f847b0106267425c46418eea19043b884850eea26dc320c641133d26de3ba85a50d9a22f436788db00be018c3b88495136e103c58185a50d9e2434030805f00c6131c28785bb0eda1a6c57ac0490096177c217885d05262ae24dbc06100be018c3b48419136e0c0c4a883ff087210b43b64ae7890a266a320c5a50d361b5444886cf121a2b9c3b0808300fa17a43c08913122e0ce41a089b70eca0c0c1b484cb02121902573c5ed0d35190636686e50daa2244261808300fe01cc37085e909721e0427a847b0ab6244c48b81570bce0d14159805d0c82052a570c53b064614141e48300956f0aec55b80d310d52ade1238220953f0a843804a998526096a548c863153d2a2e0c6850a94d3088c10f80df14d129d610f8a6d851e0a4402b4a69836a015a523c18b04b607642834a4384ba098c07181a700ad28e614580b101c928b60f485ad11a2161250fc3ad01c6015a50ec9f108e61d343198a09852a17624f8c5db0bae0a5c31949ef8e020a942ed49ed87e2106c25b49798a4e25e24f1c65f0b51276e1f885ef09811af600f801d099d14ae32686df046e09e40f285b311d6171c53b819f02c60e5402386bd0a5525ee2d388ad0bfd25d6594842e924b02444a78925080108761ee84450439253e07d84490941252e06f809a9293079c3144007824a001a45dc2f90831000e00188ba9287000c58f493f80062c82479c00311e524c60018b249247000c53449018006290a478c0031201238600189f0916f000c548489d800629d236dc0030db5225e0018948912b000c50f4893800628b2033c00300cd21fe0018a1c8e77000c39d4065800601923a1c0030e8501a6001806890db000c4f7474d800627b23a5c00312451cbe0018a088e4f000c4a74633800618ca391c00311e11c6e001893e8e23000c388471780062382389c00312851c3600188968e13000c45b40578006015a382c00311251c06001886c8dfb000c44a46f9811e03f402780a5148e185400c46f381c6035c12f467d8136104a32bc3ab0661192619884128c5b1b542d245a187420e122ccc303098d164e1ce838289fb06b4100444380061d2a1e0c0d5017500ae001802b0d92091c5cf822e877706940c7438b81b20bc21b6c0dd02090d9e11080e10bb50c26001864510da1b2c28785390a8214cc00a83670dde090c36485a70612156c34c43098d921b34372830886cf1b2436585a50d9e24341b385bd0ce50d9e1528367049a04fc11280e101a6176c17088fa86cf19fc4d8892a8393000c0e44309800619142de8673052609f429c854110da)) (q (ReplayFast.packedGroup 6 0x25d421989df08252fde12081e917ed196632381ea8573196415c4bf7962e260252dc24114b52fd607782631416069c0c84bf3816e1a2a5f8c03502e5129e25584a708152fbe07e883097d72f9c5f54bed8e2e17720e5c1cb0b3d2f5606c810495ff175c5ea8afe97d703c41e581d917d3002400686c897cf0f2c07881d900152a4e07b8a928c6b18d430f4be581b600ca5f1c057065a102a560c49315812bae5a88aea937f15944df429b8b2e163c0db429985360a6402b4be1885e10b4058837900ad2da612180fd16d1281614a8a0494d309245344bdf84861f92075c4c101d612da5eec72717aa2f6e2ec85d708ea24fa5ecc12b043d2f5e2ed85d717ab152449f41898312002a5e9c14f09f12f462ca84ba979f098407680bc979b0a2c14480569797177c5e4c297052a015a5e3c5db0bae0a5c4794a2391e6288a50ec5e914392e360d08b8c96e306745b84bc58302096a54fc5710ae60022024c049153d287e0248a1e948701245214a69809229a253ac04914e928760248a1c93e301244f841c980920722001c0490005250e0248942927f012449f48f3809223ca498c0491261248e02489229203012448048f1809223c2470c04911c122de02488b68db7012436d48978092225a44ac0491129224e024889290ff012443f400b8092002a004c04900110036024800c90db0124436474d80921d323a5c0490e951cbe024872e93bb01244ee472780921c9a319c0490c651c8e02487228e37012438d471180921c4238bc0490e2d1c4e02487128e1b0124386470980921c22014c049005100d6024803480af012402b470580921c12380c0490e011bf602486fc9787083410884cb01920e5430f4bc1824a13240d0820c977f14cc2844bbd8092119423080569777012449f85d9177306cc1124aa7809200345534bb7809204e458984dd075629a2536c04914d92ed602487010a0d2ece02480570e1a0ddc2164bb180920a5c14a825500ae1c341bc8430955301240068aa8941703c4505446f881e104c20d833088d70124235846f00ad2ebe2308432975b1b9c5d5c5b10d912e8e2ea885b15f716d441145d58b6216ec410436790a616c442a42fb809227bc5d185390baa1c042a080d701c22bec1b38261044a063417d4ba9903e2e9e2dd885886130124004800d06112bee4f78afb15c22e525d1cafb13de2b842ec8293172b28cc3eb4b5f8a1614140e9818e95b3079c56c4b378092002c004800d0ce52bee4f78ae114752bd60e8818e95c301242338469127e248a4f7c04913de175a1b3c04905260d9c4914ac180920de402b845f015610ba547c0d900650d46189835094bf02c41304a4181e22806076842e93b3090c3d449d58abe2c8a4e3c0e1010d12be02484af02021cbc2cf49c381ce00ca31cc1270bf218e24ddc3130d4526860dd8b22933f0e7c1c249998f96048c3c8491180a211e21fac313138d0e6e1df839b07e922764a88435085a035c1d484788f1b037c15547898092002c00680090dcd1e160eb805f8092017a3bec24113311dd628e8b268aef012406980568aeb15d4037857682cb00740b24163803a058a3b8c53114010dc61b88ae084671c6452f411f8466047a3b2c3cb1341073e0e78a408777043c1dd468b8092002c004800d0d31018e024800b0012003437740618092244202fc00b1139012e4e185ae80931e3402f87750d161d94025878509d613bc031806100911cfe14685da80fb045447540498af6017c3ba868b0eca01242dc807d0efa0d743b8873e8ec30d0c27143698656104a024c99f0ec2012c3c2805f0eea1a2c3b284eb00c2018c3c6857b06d226ec2dc85b10efa1e245af804886d31a2c3b2878d06ba01f2025c7850d161d9402f877500961e3403e8369065610721b4c05f0eea0da426c499f9376017c3ba868b0eca0cac3c689d50f12267c1b4c77106d1267e02f87750d161d9426c84eb05961e344ec899e93771e14025878d083a01f24dcc341158126c62fb85d6933f012c2fb85d892cb0f7c58c4755846e1d524afc02f047e059a345c68b0f091de622389448ee3017c3ba853915f51a2e02587710ef21694366878d090a1a2a4a4c26511d5247e007809a921f004405d404980be1dd403080490a72141c55a84df021e0a340c748cd86a2126c4ab48c18492087a42ec10f027d1da614985de850b2d6c1424365921e0d923aec8db07fd017e02f878c8eab09e447541ed85aa0b640de81ec8dc3090c04688e88d37157431385888003000418b426f90de132203fc109099101ce288898a80bf018c030805f0ed22abc025807f04de1d743aa8b370d9e243403987611352143c2d887890dc20a342ef407f8b7a1d7434d80730ec20a3403f408187ae158458c407f810201fc12582bb05d51e061ca8b5c8ed31a6c0398761010201fc14e89b90f0a01cc3b0829d0dc21da4287892105c21db63ac821e8ed301cc3b0829d0dc2177a3acc11513151bc612382268d23004404d46458c9a084a039c04b0ee21e143bc85a50dae1a7c322855b0ada15ac039848500fa1a4437884a308420d3436846f1809603f43b846918b4a1b5c34f804b0ee203f455e4675872e0e4425243d3890e0f4a322c04b0ee201cc030805f0de2018c33a82b105661d743c285a50d9a22f424285b1092a16ec3c485b90eda1b8420c86450ef9) (ReplayFast.packedGroup 6 0x324c50c4a0199020b8c0308399114e2eb23a0ca6d04491bbe17186ef0bbe0a5414b825515a6015a377c6ef14820b8c3a08a01193e32040308b9b063a2eb25cdca4115a2286628283cb18222faa500c2c505c51d0652082e3190201841cc88a7085e019c03482550bbe2eac3c446ef85c632040308951185e28fc21686ef0a0a2fac1e5800d174a142c12985de8ddf0764431806685c732043a08c6d05c629041968a010e820b8c19280611482320463686ef0eca00245cd8b368ddf31b42178a19017619cc06a85df17350b8e640874118da018417180f10eca003454883290dde1e24500cc6905911bbe0788cb285c732043a08c6d00c20ab4181839915220d741ad84ef065213ac5008a190cee1b2c00a82e3156a31a4132893f0dde2b7432f8a5a9433286400442e3855a1bd437380690ce619dc36585a5138a1b64223860f161e12e425b80f505c61bbc136824105a92a466498ca5065d1d065208caf0e82177c2eb82dd05911d06657806119021d045208cb1196a00244ba83cb01a230745484cb580c232043a08a41196a0c7465bc7470dcd32d65688433017601445af4cb38b6e2cda548ca910a0932c6216842f15a2034460e4caf98da3202656c231192232ac2d386cf0c9a16f410787a69957230c3df4ca990b2329e2d888568e8325446178ca30e821d94216474192a21d042194ca580aa2d7a651c1d90a0932066408c749943229c63e842c993f00241e18a3e993b0c8c1148a7499371f4c2db88569933213c40088551682211a338c85910021e943df884706822564017867093731fe43ce89b9107d325e61a885a992b2fa42de8b36952b2a543df4c93873a0bfc1974c918fa616f442c4c8f94921f52646c84f0a262152645c6e70b661afa644cb370b6e1e221f1c7d90fc60f8c3f34c87953a1f5a642c26716ad320e2dc87e49903300412a85df184531fe2fa859f09e531f64ef82ff00d126664cc87a68e73091c39c4c7b8842103a254c4a90956167a624cc4918f30d6c1d183f298ef22f4456c5b90ff2255c41f47518b4a22b43a842db8bd631dc16d85dc8e8300340048741066931de2f5859e87830f042ef4c758ca231ce2de85b90f9d194632887d698af20f442785ff10a903460428c56806703440194c7180d6318e037849483270d6c1d1833680c301840c98a4118b503a609781b680c3064c520800b03a2018407484d502250756080805681d331b403580e90026003c60080bb18ae014c60e833081d3064c00980e918c613540ea800b016e03c421889df06f20634197850709d615ea0eac1d518d7061c0894c6381d2064c4a88c6301e2316a631c431016e316e162800a984730dc6114bd38f4a19243f640e98326316c1ad835d060631ac26a84eb17a6277c636800b01d231b400582c30bee175c6314c6f8fa62d5c3e24c6d83b207442834bd397a631bc0788c6c98df10c40558c6d801601840e8811298d7004c19a895100a62f4a632c5ef0b3d316e009832f00a60e745e9cbd3185f03c4076843097a7003c05d8432832730bc5e9819306ba01b4007897518ae103a3a2cc5b153a1d1262bc0d30175064e0368c2f00de003c62b84d518ca0f0c1e585050325319650c806d00de003c0c9c975017601440c98c3898b72a743ea4c5780da30bc009800f0662014c05d8974922b211c48a8800983b0d742074bd3985e01bc036801306062f4c1b9837f077e0f0c197835d059231a460e84b705c612e2010c0210b492f4e6178c5700da01bc16484d50606316c6328491079614145e98329183a31a638b85de98cf0a6462ec247043d2f4e009832f17a63172632c06d0026003c18184310176014c06a80d1065e0d741ad84b90bbe318e6288c618e8e317e2de87d498bb044c02a819298b701b4617806f0592315c009800f060613ac389832f00a6015405d843109220f2c6078c1c98b31d1c6114c57985e01bc0368951001e004c19a805301760b24181843109220f2c2828c1d0bbe0b742eb4c2f92ea096461784d518713156091879c985f25d412a85df18aa0f0c61742df85c20b7c2cf4c5592ea0954216837f0606177c47e4c53906a15944194c5190b230ce42d8813186620c2426cc371099313e2dc884a90f71b6430785b910f61f9450d87b6989b31343df47798ef22112625c8430f36312c4194c4d90b21e9441e8c4b82462e1a624c5f50b3d1de6413884310121de43da4c4796721efa622c85b090a20ba621c485104d310642a8485105530fe2dc883e987b15944de4c3b8b7220d261cc22d022530de2d88c358b66213a60ecc23183a169436788db0b622e764188b9d102530ce22389c4986312144164c2f86062a2c47ecc2311fa228436a85a5185b212c2dc88589857177c2eb828d0bed053e0a78112985312144124c278b6220f2612c5b110b1308e42d884d8b722132610c813183f16e440548fd8b6223f260ec5b31095306e01984b89833212c2d98856982f0a5c02b40e9892603a425c4c158162037c1304c138b622fa2608c5b10f11303e02b8c0d86f221fa52fca6d14bd302e0a1814f0c87211c3d286430c912bce09c824d044d1c462f68af30e2130260a385698ad213925f4c00b17d1301e28f898a980b0c4c3ae4c038546152c2ec4c0192ea277c2194bff88262ff604488c297f7118c45b85d70a7223cc06a80df17f3)))) (q (q (ReplayFast.packedGroup 6 0x75455f837912a22b444dc835d04da163428184a9045603a420744a981fe276a074c099012e0a6402b80e900c909b663a81d5157e2b441ae8379137225441818745085e103c249822b0132025c25b422b953a1f4c3e5879113321e9c11d88d283ab02d463a81d5137213c40fe805300aa0e741998c9d08662cdc4a3840f001e2a7c25482238a12318c0c741d598ea2c1c63a84f706b60d7405a812f064e32c42078b3706fe12542f789db160207520d1c1890a0d04be4a88504816b31d4181826d07520d2c2048bbd04060cc44dc835b1816068c05a84290a0633245cd812f022608ac11140b59892019405a80869893060c28541a38bea068a605c5f503462c1e2b88c888347167c0d1850684db31d413689b909e2014c02a839d066632742198b37157e251c0078a9f0a12063c207806f03e612a46244745815602d425bccc500ad09b663a84f706ba2c1c193840f166e09b465b85550a06162c25b84930e8a025c22180991816015a25bc327085e12dc2bb808500ca1d14605c12f022632440a185a50daa22446638c0b09ca1f32663cc610fd9302e2de8c0a996f0c0c6638493196e332654e87d30f96266451a88d284db31d427b835d160e103c59b837f064e09b4644c573191109b62838cb7031233240bf826d0f11332602b818f012a019a65bc099012e015c53f8cb6966f10b46608432960f0cd44a8805300aa10b42198947155f003c5af426d80122aa459b8aa7155e19fc1368b06998f10bc6588577010a331653f8064998721144ab87fe998303bc0684cbf89ee09245c28cbb82d208ba25bc35d06b612da65cc7cb05621f8264ecad106620ea42164b6b8faa0ac43f5456582461ef2116c4630695080e22c834a8397072c2ad8559107d072e420856510910186116806104062dac386845d052a22dc0e58259857617da0e5c1cb045a096410184d500c22dac192831f086e0c0c2768713193a30b451a88fd19712dae0e5822d04b2308a39cc2c516d5080e11681cb04b2080c65d831d09e5096617f850b18da218c12c843501e21ce265dc061040610dc18185ff8d1232ec403880d0bfe202a65dc6890d56271442585ff10a1080e0e582ff045a01841018bbd197a018410184631845080e0e582ff045a0184101870d197632f60c2850a9977080c11680610e1a11a422e819303960bf417f843706061c4c14a82c500220b1c00685d90b1608a41e6847b013a088450c880f0fd220b430387ba840708b40e582ff040610d412c8883184532e6025881298f30f340064203839603c46118c6d10c615c400641cb845a01841d4820308c62ef40e589b9196a308a573c83d10aa26cc42d4273906221643f6885b04e61efa4dcc4ed09e20cc216fc4851051072e0e5820309ea0cac27c41cb845a0aec030820308c60ea4116840905be13543a0832b08b22ef421b83030bea072c163867111fa061450b850b0a0e0dfc54f8063161e2b9c36548fd985a169436a866f0b7226e20e5c06f18f2072a16fc22d057601841d4833106b6080c5de846308b208b421b83030bea072c16388fd030a285c285850706fe2a7c0318be9161e2aa416f86ca9833142c1bf8c128407018411683a906060d2c1fc84d509de13ac101845f00ae306465acc6d030a141c285837f0af5306622e8437183228664e28c2084070d2c1d4820285bb271437a4203943231b416e820285c7096421a4203858e0aec10182e308f202c421a837f17e3304c3c44a19857617dc61187658e1a0a5445b42e38e1a2ec40c281b6845b018463a8c6d045a004c171876501e20032116c061143211641164a1980c210dc1818a01138a324216ec4250a0a0f2c2bd422d98ea0b7426a8061196a0cac2048463177a31b465c874509da2864164824b03ee08b45f84cb98452088a65ac4d507520c0c1fc84ef09d610dc5f58c67185e17dc570847885c700441c082e29967117c02b4caf8006319c2fb4ca58b4a21625d5cbab0b4a1b3c46d85b707fe2042651c5b9102532064e28810985f0384071822497d7324454e8bab938a1f12569c11300cd28063e285bd10251bbe2de8be885bb018463a82dd01e2109465186ef10c61ce61e5800c8ddf31d403082dd084a328c07886ef177a285c2048459084e021c22146ef8696004c3b2800c85bb31d403083a915f21bbc1af835b140211642048463177a0c7416e8739143301b40358bab0af629fa39cc5f10e7215540ec82c9142e32dc004837f09ea10d40fb824b05e60bd40d88173028628642d28c9a94331b5444884e518c2211a50bc183142e002a39ccc6d15a50b765de846308b210dc27882dd0ae615c450c82c3166e002c39c8a9c943328645d58183187204bc54e87c90f821f4c3c887d705bf12143be42dd942629fc5d58a1905822c0416f8b3705ba088454e4bab81da2e6a139c27916d109b6139826d0f512e6e043806495a7284c64446ef87521bba50cc2c90bea072e0ec81ca8ddf2b4437783308d57201c4e288388d131aac45086890daa16941ff880e940325441a586ef80220b8e21a80d701da02ea030c06119020b8c37784d518da2864500832514822b4c64f8bac95a731b44538be1085e01a40c282550a0e06dc2c6857a94332ad414a829704a6015c1ce850a940332043778c6d05c6018450080f1193e286418f8bac943328040788c8118da) (q (ReplayFast.packedGroup 6 0xbfc21980b10886054a289c32308850d2e2d286cd117a330a0f8c17d03e10cce0be834b036d054e02f82ff184603a655f8aaf03a6003202fc0e9016a018402f833301d202d403086b500be02d403085df02a50cce0a6839d1792095e0a6842b02e2098c0c2805701be021c5d6415382a628fc5d6416d9816054e215825c829b10cc12b850a80bf03a405a8061085a10bc5f0839d06fe061402f89b904b6061405b88a70362234a02fc14d00be03a405a8be1030a10bc05b842d06fe0184181825b114e0a240d881531126288400541538d961a8433f867715ba048c5c0414d81d202d4216837f085e02dc5f081850a0e1e1426a8565114e0e8c3738067183103a60a68513020e19c402f80e908f6308c0a9815709e20ccc2ef872304ca05b461686dd8b4a18c663b86cc82db21643f689db0b4e1b6430786cd117a1b5444888010e5a11ec48a833b12cd054e61180b50ce2017c2ef8303051a31346278add0d9e24342dc88350f6e265c3ce40e9829a02d4289867100c23274216842f0c620d741ad80e9016e02c40c0825b052a06b4144859f183617d20a6cc230bbe018405a805f0ce2144c36e8a67157e10cc611857509ea095c6158491001605340b681528dbb10b42178951016213cc1ae800f0136103a338c05f06061b7427684eb11fa19c236ec0b50a2613546118c2b0bbe0a5431884910926054a318c42d085e0e7405880568a2702d46508a67147e144c35f44438886015a2b2c0b508862f82289c5b90d91110e14a85de87470604089434b82d2076a115c5650f4505b60b681da830f1fe4497883e82e30634131405f816a01841a5805f075210245de816b94da21cc3a0405f8696017c1ae80b5080e05ac0308cbe82d71354196874080bf017c1a5840f012e026405a876900c20c0c28986dd073a10b422180b506960c0c0308769081e026404b805f0a261b741ce842d175e0bcc193803509ee2afc1d1822b0256061c1e5816b0c62087c0b88c7e82d713dc143821718fe05ac11746dd94da015c12d8181030a1b2c3a8867e8a2708ac26a832d0db629b45f5422b8606144c2798327045629b45e280568a271354195832d14ea29b402b823104b606140c086cb0d721b9c36e8699002a1afc1ef85570a262c6202fc061016a0d2c3b4840f1912025c63e8c8f15a213dc01a8c9d157e12440c380670492017a0c3c12b0016061c0a681f304b6085c0b94c8f881e02641938a6d00ae096c645c185184531f66448097013213cc1938c7c9913025c04c832d18fb29b402b8beb84b606140c08c8a869702d40308beb07520d2c53684d504ba089461780b9013931be2d8883a84571b2c033806900ca08aa3a8c6bf0ea21b9a635cc6b00152fae05a806117d61da46118a3f15162eb20a9c00b030e054c0894c63951601a4605c50503a615ea5f5c39d12a229b426a825b04ba1d0405c8577030a060463e418980da034205ac0b509aa06241b6846307f213bc275845d08c610dc1818beb08ba0ea46574b9b908a24bc3ff4b918606326c21b8baa9423211c4008831119b204c2d286cd117a1b5433789c5068223320c4cc75016a0db42eb85df14220c0c5c884ed03120cb464885df0e2e24fc1328b9b0b7a1f0c3e687d10f4e1f042ad8871126d2e6e42388010f7e276c1a085a711861b541a9c66f013f027c1a94b918bae177c50884d509f21c4c2c585e90e92141c1ce8c93034e24fc36d80d5085e324456e86cd117a2a743e187cd171f11ec4ab4a1184ca0c0c1ae835b065613bc19484eb127e1c5c2fb8c9114022844529ca350b4e1b3c46d85bd12d61e9a508ca350b4e1b6430786cd117a1b3c326878b0e5a1f5c42a88470f4a1efc3f68a53041a07a4157811705b22c8c07a8a110831017e02f822e962b02241124b078b7a1f4256acc3110b12b4e64c8858955f0dfc5c8417f82fe07c60f881b695230dfc5c74a85890a1f224edc7bf046e1fb24e1ca850fcd26ce24d85868313324c1978a910a0a142c0e98053001e0624036857a928f0dfc248842c91a7141c3c28ad30af51d3e2de87d28337161c0cd85828e87092c3a1463f9012255c3f7438b81be0e2a31ac08f004112de522876e845b31bc3d341278c6a049a111c0210196271205ac36d045a02d4111806d157e277c1bc8ad10bbe1c5c1ae835b0bae17dc2498b15085d088e1b6822d016a31d411184b70bbe175c65882650956124457b8089166e037c1bc8ad100ae24fc1af81ad0362069c27a8bb50f0a32b40b944b798ea0db4116833512a2014c02a8433155e02ea111cc7506da08b405a84f304460c9c254c5d718d217da111c22d12a2088c2164189817606241e5843083a714140e9850a86db1d1c647422386960cd44a8805300aa10cc55f8947001e1d3c111422b926a08aa136c15103b508ae0048789001619fc4d98014840718fc0a541fb80d615ea0eac135043d04be2f989c3097903a61e289de816b31d405a822d01d226e42788053073a32742198abf128e2a7c28240e998ea13dc1ae80b5045a185438985df0b1604bc1938ad5127e037c15381a7176902d663a8061060602d407483a9069610245de8203137207ec115829903aa09b42c5824705d909b63a28a7f173507561d4829906962ef40fd820318ea01840ea858b06da0bc20eac3a906962ef428381a518cd03a605a8c750606) (ReplayFast.packedGroup 6 0x75c1e481db0e1a2ad414b805706f228fc63141db836232d44b38ab483af13b42c5872b0a0d05a63b285d68207040c12b816909de2b4a0b4c10310b205b402f84df042a095c3d2872b02d230ac38681b1116e096412d4169842a1efc11d811508ba25242ef410384ae072c0b6805f09be05a4421810309de04b409b87fd0e1a175c61585df052e015c1bb86cb136e229a081c16902da017c26f821504ae15d427c872b020630ac38681b1026222dc59985f703ae1b2a081c2150e5611742eb85df0bda0a5c14a810300ae04f41f5810d075e0dcc0ed827d858e316a0b4c16d00be137c12b81cb04fa13bc09b816902de1c342ef822f055a0954217847b0bce1ba434688ac86ef12ec1bb84ad161509f60b6805f09be085412b857509f21cac13e8131021a1c342eb8c2b0bbe17b41328297146a040c02b85a707d61b641d7860f06e6076c15685b91906212452d879c84fb137c10a872b027a06c42ef88b7166611742fb827d03af1cac09e81b116660d740eb82bf057a003212bc16d09da017c26f82150e56095c1e68131021a1c342eb85df0b2a162c2cb829700ae0ebc1b984d503b50f360b6871310b213b402f84df042a2b7436a88910f4a211c395813d036222dc59985950b161b2428983c70799144e0eb84d5858e0b145f443cd85ee1cb43c583b106f60f3419c8b2c84af313c276805f02da137c10a8a1d0e2613ac56e86cd18ee16e416f41db84c6076c05b800a842b1da409d870c83af04f40d8872b04b505b602f82151846075c289825707921b2426a8a9102da31b40788be88a27144c548816d18da03c41ac41d7951606340eb837906fe141c09880570af602c463681708a270f2426a86ca84af308c10a8513152205b463680f1182105b65488c0b070210941bc825702d9144e611821500be169436a889106ce16c4422855b09ca050c1e484d518c61b9c1bc837f031a044c098850717c2015c2bd8c6d0de5135605c8443114e10d465a8379138e015a1e4c381060214141e48c0a83af2a2c0c6811306fe141c0eb857a897f2ef420944bb885e10b4058837700ad110e05c88a71636097421a8bbd03de038c1fbc39f08f10d865de867c85fb07bc17e435d90d201a219bc05f09bd0bf625e83610975085602f84ed09d6308c10a884710b2200417e833588f6272217ec19305362fa419b819305360d745f4421585fa308c14d84ed00be0fdc26f813302aa0cd40788a0b042a08ba1fbc29b03261cf4285842b182203c413142fd98460a6c0c984ed00be0bf41ac83f7066f137c09d833687ef064c14d835906bb137c05b872b06ba04f4163817086bb06c4130435980122a9a17ecc2300be0bf426f813b066a0cde05b8be1086a0de41638a42866b0a6c0c98c1085fb308c27584ed00be169417e84de866707bc5f042fd8e56141c2aa82dd8daa22442d88b9a853715cc5a141ef88b632ca0c9c37f1731051622c840a822f11843a0410b822e0514085415380aa244205dc73904b902d600680b708690186400883116ea215202fc873016a254402f83a9066a144c0a9843508d2004421b830300c202ec0368193181617fa0c9c873016a254402f83a9066a054c030870d18ea220c0d3867e80c321cc05a895100be0ea419a851302a610d4386819315f2018414a8cbd016e0a6c27a8575079a00340f78332853721cc05a895100be0ea419a851302a610d405b870d052a0cdc0c98af9086e018418184f10536000c34482fd05ba1aaa17ec7a11072265c3dd42dd89962714338429b8b1623f412d415380be0ea443980b5066a144c44e845f12a210d4008833706ba064c21b8303088602ec03680e7097e054c3a48c0a82a72eac61640b582a602d4008805f053611a417f8513086a02ec03682dd181631d216ec87300be0a6c0a980b509aa1c3463a87711106069c2ec429b82a6017c4398b9082a70a6c26a88730a26017c1d4843700c2110c386846908ba0a5445b85f702a60bf41ac835b12ce15d4469831f0606261416e42fd99260cbc1fb8cbd05fa15d421a83cd016e0032221c05f0752018422180570162038c12e48d391a60f32221c06100be259c61142dd85ba02dc221806485bb2a9c00582dc85371354439851300be0ea42758c93065e0bf421a80d7016e015c4dc8295116e16542c588fd053526e643984eb1926017c1d48513086a035c02b8cbd1845259e4698cbc91fb05f463c487380be118c5de887318460bfc65e836c90e7017c2318061016a21cc6118bbd0a16234e2148b1a90e7118c6458bbc8ea3069c2854677979a097a289c05f0cee1c34289842700c22c6c63a46778a26308a2b2c42716362ef2289c5130026017c21283a90606220c54881d30782159433b8b5f00a2069c23c8c0b0cff1d242ec4677886e06143868c510b6215e664088568acb144c02f846311062ef40c2836c8a27017c21383a900c2290c05a44438302098a1f1c3cb0af10f062488493001907c61f187e4838f096c0e382ec82a72f340f8805680bf017c17f815308590c6e5e884b882a7017c17f801102a60c6c2198abf07810c6e02f815305fe03a462c415382a6017c17f8443086602c4289831b0aca13ca338c7ad02461e522b2c05f05fe054c0748abf0606110c18d83210aca287424a456588f612442b2884b10b2210c4df87fc8acb1b74508444380be))) (q (q (ReplayFast.packedGroup 6 0x234e2de8b1083bf077c43cc5b11089217629a805f0e71077e0ef871b8b621e8a0efc1df0b1b16c462241df92fa018427b83f10e3611ec09e86cf0daa1b64486860b1122183c35b81df0e7221742d888ad01fe1fac455824110f103fe2f782990ef216342b885730f1203fc4bf48ad828e15b427248ab855a2dac536825b0d6a09740c2813f0aee089243cc6cf121a247436c860f11b619f4246881110e715e45a786288cfb1b6430786cf121a19f22bcc811062a15e4434c397098d2176122831b951a045418d8c670ebd0c6e03c807706360b5a3bcc3f10bde1de429b8b008ef3015c08082fc8ecb0a6415d8ab704b61cf60c280568e7314d41bc845b075d0c6e03c8077055a0ac416c875b04ca096c35a825d030a02e40f783990c75077e36a88910d9e243448e860b09f615f438f85b10f7a2044115823b05ba2ce40ef84cb0ad60e54186831a8e3f1d5c11d8aec8e37018409e8c6f0d5630a2379c70d17c11aae22e8b6285bf0de41d7413d80c204f42dc82df0d56308c2318bdd0b1e16f43b487ce828b106c0a246b78606269c02f46ab8f3a20fc41a871d0ef6202c2d286cf0d9a1b5c36c890d0dca1a7c3078c230bfe1c4c41487e5048216f44a787cf0d56179c2b5856d0d6e19f431446b7862a111450c46ab85260ab454c88fb016202e4041868d834a217216fc5b9027a308c2ff82de8cfb2e3438f4627862a149c26345ff88ba17a457f413d80c215f461185c50b721dec38e8835107e1edc3ce8b39024608ec28785a700be1b3c486864d099604f41ca880b061a0c143f285eb09a60654531870d0f9e0a342ee44d3847614b435b86bb0c46024455985f885bb048c11d85a70d9e2434265830d0daa22443268b3915ae2f0416e4305824608ec2d386cf121a132c1868b39072a1b54448860b03be0c142b5831b847617ec35b852d00820582182c1230476169c367890d09960c3436a88910c9a2ce456b811f05bb18045e1413d88c6104c2ef80891609040e04882770425039e472841b08b20c6c019c0e70065018609e82dd06e60c1438d85ed00c214e408184df0b2e321c09b812d0e1a2d7c1bc8c6880c30b7418284d3027a0b74182871310aa211c42785570e3617b441882cb10b21e2c2ff8c8702ae13bc40083df0b4a1b54363889100c2066c4d78885067e06ec31345ff85ba0c1408188f30162196a182c13d10b20b741b987ed060a14e408184df0fae04542cb87bf126e22ac4b144ad812e104a182c13d095a13bc1828ad2895b04f41828855108e213c2ab87ed10b21e940f484ad0bfe143c5c545ff827a0c1442a88470aae1fb43d284f9069a21643c582dd0cfa24fc1c484670bae17dc24c85a50daa1b1c4488a59181226bc2bac3b310f112b609e87ed060a21543d281e910b2211c42785570f7e24dc36a86c70b0a143c2ba4305827a216416e837309da150c2568103190e17fc18245978d561bca182c84709da1e943f6824109d6200425688310b5e1b544488c870a861cb43c58373109e165c2ef84df122a086c49784130ace204c46683051479165e2a183730e1a04ec26f413d8b2e1d3c1b982dd0d1a14e426f8597027a04e4096813716be1c341bc8ab500ae099406f841303af16f4116413d86e60b74346853909be075c2cb84f9027a072439c872b0a160de4634843708c6280454e89450f4d1ce614e86f382761c3455a413d8a7219f40d8870d0bae17dc56f86ab0e5604f45838a010a0e142c0838add0aaa0dfc36a857b14a61b1c44881b9003e2bc42de87cd1646138a355c1b10a7204cc49f837916bd1a362cb8c7489a7091c14e821f09a604ec38685de8d1316f43e2467f8b7a1e9a33ec5df116e11742fb459783ae0b74081850f0a7223cc2a684d301620a5c45b867d14ea23ec11882e114d2313c0e585968cfb0b7408181d70a72072c33e84ef185a16e441f88d90ff119f616e810311e602c40eb85390a1e313c0e5865b146a165e2d386d50d8e16e46418849131e1e720ebc2dd06e6150c08181d70b2e17fe26f813b02661c345af8ab506f224fa2cbc2dd0a8615d60818c7483af0b742a1810306e631d42a184df03ae175c45b81b10e1912b62a1845d12ed0b76256885b05ba16dc3eb4513855a08ba268c1db177a292a25fc7c30f9a1f445a087ce8977026425f44ad85ba31821b9c4d100bd0b76081850f09a60dcc611853b126214f406080b10aea096416e84ef095a144c1328ca915ba1b3c36a86d90dbe1934363860f09761e2c396884710b61e943f687bf10aa17344eb81e914b60e3c2c2811f038a157431444bb8daa1b1c2d888450f461fac42981e90ab61612256c0b1086e038c23281ef04ba0ab42568add195112b636786df09761b3437285b10ef2214c622855b0bcd0b7605882590aea143c2568ca90aea0b74423880113b6169c36688bd171e2f8216ec5b1108a1ef43f588530ab60b7449b44ad8162038c232890b195207bc25685a513b60b743bc855b06cd15d60588a6d185e144e369826089ab2f84219850106fe19dc59a82bd17e112b62d386cf0dbe10dc0f784ad0977216c3f681e50f7d12b62d888450ffe214c417855b12c90f36123892a825f04bc2184377851206a412d4373820614c46114259979a242a12bc4471061076e5de842e82db327c453416986821ffa081c05f02da040c26f821502d2) (ReplayFast.packedGroup 6 0xe040c180b108ca10ca16ec2dd01ce13c42d8834a935301ec03a834106a9265e3d582370c921f624cacbcd11f921764e487f487df0fbc42e42dd85ba329a4c2c185166604a436542dd85ba308a4bec28f03a92596147894b826a23024a4c83318a623643fa48ad826a020a0d1c193001615cc0d142dd85ba31820c1c3810602263443f41298252060c0db477987021cca16ec47b00c2039c27882dd0a1e14dc12785a50d9e24342d8883b0ffe256c40842dd80c20b74637473986f22a2a2c6c37901c2015a16ec06101ce13c42c682dd08f6093c0c2877908f6093c0fc818500aa1e6c5d280b908862ccc21a828906fe17d41f9859f058e2a7a16ec47b0f36116447288a717c202c422c82dd00be0b8c04d846e8b1b1ce42c648ab8f2a0de4285479b8702064c14d80b48f2b297c02b473988f6039c278833308f606144418739114e2e943bcc129029d1ce621b85b10ffe204418989c48def06dc599811502522e4c35c42e387de1ce216ec28f03f2061409a81b681cf039c16e82e30a66313a16ec0e705ba313a2c8c94f093e221c1d9886485bb039c16e874e89ab10dc4ca42dd80c213dc07382e300be254416e84c18e3603c4162819306b10b7607382e300c213dc02f895105ba1c6a171c0e7194d0b7616382c506b20dfc2b882e30a1104f62b5834509c503fe45d831681cf018409e80e701fe14cc63740ff81ce018427b813d01fe0fb416e84630d561bc43ca86f685bb01840738c6e849f2ef45f040e780c213dc09e80ff07da039c23187230a66185402f85df0de2104c2f48ab9049e252c2178975001e12546388a410457055411740e780c213dc09e80ff07da15f4073822b0a1e14dc2c785910e5e2ef4260877905ba1e6c59c87b485bb018427b8779153a2ef428788ab09aa0b72455c7a716721e4226ac0b1051613523bccbbd0976026460e44c18836130406c8af6845721e409e80ff0ef2039c03084f707da15f416e82cb18c216f42d887290f0e1e8c3b287bd045608ec59c85a70d9e243432684cb17820844106839501922d72324cbcd057623f216ec4fb0b62234c39487870f461fac32486d5112222b416e87bd0456259216ec7a30fd6192436c860f0dae1a7c12087870e5222ac4cd80fd157a0b5406682dc8f3329b447e477980be01840a284f687db14d41bc83ed064e11841d740e780c213dc07f847b01ce1632182c19500ad0bc603b807905ad077e16b8a6d055a23f2073c45913da17bc07340ff827a13ec03084f70afa03fc3bb87190f3620cc40488790b8a14cc02f89510d56209c2d286cf11b619342de8a370f9a1de43da812304762ce462588eb061a068426940ff83be018409e84f7069a15f407f853300be254417887150ee6201c35588250b7a1f2c1828795979214cc2ef43058b4a1b5c34f86d511221b3c46d8437138a127c1c6894906091bde54e87ca85e314cc02f89510d560bc43ca87990b4a1b3c46d85bd146e1e443bc878f0dee1c4c3c9496780122aa237bc5a50dae1a7c367864d121a1d4c37b85c509f615f44a782371782188c35d852d0ce3131c0b184c885e31aac299805f12a2171427d834d0afa16f417887670e161f143bc87ad0ce2259c4b2cb3904821924367890d0c9a083408f84cb04ee0e5453047798a6624fc37882fb0e1a162c0c28965177d0bc6469853309f615f42d286cf0daa1b5c48688db0c9a224434f891d146e12dc1788779086e0c1424f89498ad621ce1d984e28ef317142be86f11292247451a87a91782048c59c8779170d0c1621b870d0802128424f819515c50bc62d286d5112222b436788db146e243448e86d70d3e16f42e284fb04820c144a782dd055a0bc443949778766127a4b3c7130fb52596214826092a314cc1bc83ed08ce0eba4a4c5eb17d924561f683ae90e71bc43d3871b91fa281460b46f1927e177a178c4370ef903fe0308c6f0e36077c07f82f10c1212da178c9f505e203fc030813d09ee31842d888d30b4a1fac367890d11b61adc51b86f1046208ec3de876505760a1c02a86b5027e24aa378c6cf0c9a243427d857d10e60a1c3b280550a6a0de41f683af151610dc09f88e901121bc2439c7290f7a08ac4d48bc109961de618684d28e3f19e401842f181fe077c030813d09ee192436786d7121a1a7c35b84b713ea192436a8891115a1b3c486891d0dae1a7c46d8241059613ec1a6857d0b62234c18287bd129e28dc16e85e31156138c29a837907da0ebc21b849f07661b4216ec6cd0dca179c33e856b0c5103fe122813d00c213dc1f8885d01fe124c248831b05ba0bc2257c2990e3e21aa178cc610b621fac3c485ef179a15cc0fa82bd095e0bc218dc5b10f0d0b762be89f50b4e1b3c486891d09f631842d883050f121ef40c58a6d058a096a07fc0610b4e1b6430786d50c1604f427b81df063621cc4fa85a70d9e243448e83f110ba16c43f580ff0ef21ef42aa82dc91fb097438fc25b01621cf218dc3f110ba0c6c38f487393ea0b2c2d386cf121a24741f8885d09f615f44398ab111fa19f2439c5a70d9a1b9416586d5112222b4367890d123a1b6430788db07e2217427d857d0b620c143de88ab0bce15ac43948fd91560c143de41df827a23f40ef49118a661bcc0c282950326291c5f982608ceb1b5c34f86cf121a03f433a84a5071a131a47ec6ab090a)) (q (ReplayFast.packedGroup 6 0x31d21b0c85908c6119c49f85f484af05840d680e700c2211c12b81ad02c20a5c14a870d114e2f242a4805f05260d8212bcbc90a920a5c14a8bb30e1a229c364873910b20a4c4ed87ed0ace28744184161835a058412b83b507ef16442ed43b581ce20c43f68061107a211c42c843708c61c3440981950b4a1b3c48685f5076a146c2cf85a50dae1a7c36a88910e5a1e2c2be834d09e21e9460483f70c5203ec36884a48beb204c3eb87ed190a1efa1dac859032a1f5c2e287ed076a167e4a584f6876b20c440985a50db2183c36b869f0d9e10dc41e872d0f1615f41a684f10f4a090433a84370b3e253c07d826b094a0b541da82af0da1167e48684370c461aec296875d09920c340b24257835a058407388310fda2164423806104ae029c08189db0ace1c9c2c8c58f0bbd159e3df883d109e21642d386cf121a1dd4326872d0f16204c28d80cf0892187c1f984f110020c4c46643f38f7e20f439687a5189a0c341fe899c819f216442785a70d9e243441e851b0f7e1dd436b869f0daa2244305864d0e5a1e2c06741618bd22622081c7690b1e27c2053c0e7109e1fb4030883d108e2164396878b086e118c233870d08d2117440981951062169436786d50dae2434326860b11221a7c28d80a70f7e276c067cc05100213c43d28c4d0246302418683f702060582053c0e71026018441e88590b4a1b3c486851b0db2183c46d819504a2171410383f3014e097413082ad034a273c53a40a781ce211c030883d04a2204c0ca88590b4a1b3c46d890d0a36081c1f980a70172033c45684f6819f169436c860f0dae1a7c36a8891032a1cb43c584f10f4a090460483f70c5203ec06782d501120ab40b543f78ace138c1dc859087e71cb43c58b4d0509095e299885d0e1a1b742c585d8835b039c030883d108e216c3a286e307ee1d1c42d82650b66213c42c8257049e14dc0d881ad051e1e6c3df89db11c221642d386cf0c9a216c2d9884f049e14dc3cd805508b217d4461820d0112048c3d284f1116210d41bf83f30b3e15542b988f717d2021c0a183a300c922c621480b918921b2212bc85b04ca16cc4278859102622c4488850f036a173419982569223216c2d9884f0732238645386c9031a068c05b82c704c522c642d82650b66213c21b80e30e5e1e6c4588a6d073e2a2c49386c891631efc4ed85a70d9e236c326889f041a200409184f10f490fde073885b0e8e018407383f710ba039c64b485d914e0e64364818d0d6a098407680b10e5e068a1fbc85b0fda20f442c8c970b6e0fdc3eb474581ce24cc42c43f7886e216c396878b0afa0fdc28785370e5e093c07088130b4a1b3c295898b11621efa1fbc7450f360fdc0d1885d0d920dfc49343f7816e0fdc0ed88b9830a09821fbc0b704c206343648087086a03841fb485d83462fa4364818b16651d1622f81ef0e5e1b740c285710ae62fa405b82608dbb06143cd8a7f16661b22355c45d13e118fe0e8825c8c6318542eb863313ba03545fc4595801a2c3a16ec72f0ae628ba16dc00f0139039e16d8c4f05b6039c16e84f10b4a11ec31842dd85b6039c278806112920b6c63a80e709e20b6c16e86dc872f16e43fc42dd85ba018407384f105b616544538397085e10b447080b115a2163c209876901350e5e278857d0c7e28742d285b90d9e243448e85c50ef620a44058b9312b6067c1cb8449088a298231fc9bf0bd227c22cac43708c6169461d86cf0b721fe4602880a872f1b3c46d89bf0b72227c40542db85ba0b6c31f83970e9d1306299805f0de227bc2ca82de872f14cc02f8397138e14cc260463f81ce0b6c16e874f14321bca16dca1105ba039c27880610d560b6c3a243978e1a109465e42db89e2217416d87f70dea1c643bb853300be13ec2e2857d0ed224443da88270b4a1b3c36b890d11b61a7c1cb88090e46177c3f1841304ca08dc5fe439794ba22e216dc4f110ba14cc02f82db0e46177c2eb841304ca165406f82df0de2015c14a867f0b7a2ffc11b87c085b713ec2e284f10afa0b6c2de86ff0eb61f0c3e285a506262e4c3678223138a24341cb895a85b7217448885a50d9e1b3436b890d11b6193437288bd0d3e12dc31f891111a6247427d85c50afa28dc45c82db0bce0ab44cb858b0c29265e38d8a0500a6303a16dc5550ad615b416d805318190b6e29987690e3614141bf83f305b6265a45cc89f12b622e422489b8932f1eac4cb87d9146b2f0453b8628938f0de41d785950bad244629985e907de2f242ee485d8a6610dc3868463084a169436788db197a28d2355ca1105ba039c27880610d561d1642e88328d571aac48886f58b7a1f32355c4f10e8a1bd427d85c50afa1aac2d286cf0d9a1b5c48688bd0d3e247425b85bd11a629043e187c50626256c5c98a5d138d290627885330bae177c2c58bb10732229c44989570d711bd62d286cf11b610dc37a8a358b7a1f0c44f87c494230b7450886ab186128660fc85330f360a544c24a1185ba284407347458a66017c231842f085a177c1cc85d708260de42c585770e8a0a540684a1194221aac6214a118b4a1b5444884f10d5626fc4e4c5e1125d271e11189b8937f12143f94397872e26e60cf8a60936f01ec03b84a48def24fc4a546f58a661e6c379829503f2061409486f716661bd216ec2dd194d008e0a180228697) (ReplayFast.packedGroup 6 0x29c11e80eb1026116420d840d01122ae4461826512150366011885b00c220f401888550d9e243447f811509ea0364126811392561d1a06cc02310b6018441e884700622154367890d11fe1b6430786cd117a1b5444886c70932147c396878b195213cc1a687ed0be603644098627118e090c09781130832056c1b7811b13a9056e30d88870bf619ec2af83e11631044e24c842308f6044c0ca886f01ea0bf2097c44f0dc1044e30d8697091d03ae5ab85cb1289029e3df872d0f161fb44ed827903ca230c1c980cb07fa1142011c879014e00c40308ca909ea16c407585a510a6156c36a86cd11221b9448985e7055a008a075cca90b4a00c42d888530daa224420b891681cf011c34a845481b7063408940a78062018465484f309ea029c0738c6f10f20d340ab85b110a61ca43c387eb105e156c06d87bd046e24dc36786d50d9a1b5c486864d0d8e224437289090d3e29bc5e08c450bce0acc09e85fb0c26186c00c8a8101f6029206dc5a50b62214c2ad86d50d9a2244372891318be050c42680eb08f6036a075c965049d039e0308c6f00c200c427a8ca9014e039c43c89f50b4a1b3c36a86cd121a193436388910dca16c4429882f0ab629bc3f587bd046e1e1c3948a771782186c62285e7027a0acc2fd40e790f216c442985a50ab61b5436688910dca244c0a18c4501b7179c1248512814f00c42f98061195213cc05380d918de16c43f587bd02b624da06cc41b08b22bdc205809906b603aa053c03100c232a427a80a70922124c43c80d918de27d42d286cf0daa243432686c71122247409e83670b62156c57887eb0af21ef43c48237037228d206ccca90b4a1b54448824906ce31842d889130f12050c162822e814f21e40308c6f18c2029c0188ca913ea036445385a50d9e1b54486864d0d8e224448e8367109a16c42ad8af1122e0e643f585790f7a0d0c5d68237020e2f0453b888081b332a421b81ef032a16944e286cf0daa007c18a830d11b61b1c4488401027a0d9c2d8855b15e2244c3de80910c3617e40a485fa814f029c63040cf81b2036c11040a780c200c465484f509e6169436788db13ea029c0678a6d05220fac09783791845033e61188a707322eb4095818d0106305411240a7886e116c0f7840114da04d458a403180621c4c01880a708c60fdc073858f00be17a406784f11651039e2318630814f039c06784f11002018441e885910260c4c05386350f7d029e03080e7107a211c06784f11002216440981610062057441885a50d9e24344ad857d0b8a11ec36b869f14ba2e4c0cf872d0f161fb44a786230d7614b427d80a718e9057623d85ff13b6272a067c0310e26039c030885902c200c427b81a310620d343d2847b107a211c3c587ed0482169c36786d50d9a1b5c36c890d112222f4484869f0c1e1adc06783fb08c6104c1fb808904ca03f45b48731157a128c05281bd02be057426584e511760edc081c665062d033e03080e710b200c40d180cf190e130401880e706c20ed2067c0e70fda018442c8161006213dc0d188310f4a09042d386d70d3e11ec409894f107a211c367890d0d6e19342e2872d0f1615f405387bf189a2ce41ca830d019e13ec08184d3055a19f2067c859107a1e943df8b39189a0e5412085a70d9e1934486872d0f16213c067877507e6187a081c9510e35029e01881610526040c3868425014e152c65e41a38f4a20f42ff87bf047616ac36781a30e261fb20d1c5ff0f7e17a432687370d561f5a0c1c23d0f7d00c601880e702c213c44008847066a2162018c0e710b600c43a3415b8d9e243435b81448063018427b834d01ce1e9442d816108f620f442c872d0f1600c40ad883103060fec0d187bf024608ec59c85a70a4e14a436786cd121a22f426588bb165e27f20d1c83d108e0a1c50585a50a921b3c36a890d11221adc256849507860f2c61b834b116a1b220c1c16100c2039c41e884710b2204c22385a50d9e243435b85b3109e060c3df823b0acd060e2d286d511220a1c50581ad016202e4397818303461b220d6c2871215056e01880e700c213dc42d816110b2124424985ef07e22fa40d687a5107a056c62341ad83ea143c28c857318c9056e248849317d20af41438247038d00c603084f7069a039c3d2885b02c211ec41e884710b21cb43c5857d0fda1d145e9869d0d9e1b5448688910d6e2ac40ad8831133603f4225844d0946221c33d8031076e21ca0adc85917a61b3c3f6885b028a12442498be90afa204c61b83ef02b629b40d6415b907a19343d2885904821cb43c587bf189a14ac1fe815a835b0fbc0c582610f2a10ac05882dc82c3058438980e710b61d1c073885b02c206b461b88a710ba0e645e686c90a6a1ce20d6c0e710b605840d68813177a30dc1448537030a1e6c12b41ad886e039c0d687bf10b6018441e88590b4a159c367823b11b61e94278889f1001159e41e88590b4a1b3c3df8c05100213c43d28b39024617244754549908e11945de85a50d9e1b5448688910d6e16cc427834b0e5e061412bc8b104c106b60b0828701ce216c0d6885d186906b6073816110b616cc427828705761d9448586b5075a02e43cd86c882c3039c030883d035a058412b836104ca21642a487bf13b6169c46186cf0112243435b84130be915260b081ad01ce095c1b084c18982))))) (q (q (q (ReplayFast.packedGroup 6 0x2c45f0847b0962179c07282cd17f9057e22e805f029e2f2a0aec15d02be00f62de87ca805700f40158c4e810311240b1402b807a00c4011802b01021c0412b80490e9e02c448542578bee1d3c0e3c70108d206f637e85da8253118c2098c2b18d20de459b4081805600f40188023010230ac3a74081807a017c018802300c213d404083090e9d02060158031007a008c2fb83350e9d00ae01e8843006221442ad802b0f76008c03084f30102143c380812908362bdc0a28ab9012a0d7c18e88e50d96095c23d85bd0bce1f4c156817082531c04060850f09321e0c39285c50846203c09481c90fd104a604786a9062a156c09486b10d86244c2c281bb03ce186c09e85fa825308d404788db0c9a257402780e68103008c22e803d00620184279805f029e177c5e4874e807b00f461f802b007a00c4420806109e6008c09482fd0a1e1c04060827305d21ed411e85a70daa1b1c2c286cd0dca02040de81c685d3008c01e803102520184279802b05fa2104139850f0e0203042b180818f6a08f441380810b4e1b5c34f86cf121a1c644c384c7024a310c5158abb046509ce38080c10f6a08f42d386cf121a1ddc28781d71012106c57b814515720254181831d08661bd426786990a02045461c817083af08f4045c5a70d9e24344c38163098d00f6030803109ea13cc1a6802b0252143c0ab82730396075c07582e907f6169436786d50dae0dbc01e890d1122242402184c7122e08f407c808b05f2029418b80190c3219a2174c5a503960dbc01e82e90892307a01ec6cf0daa0d8448686c7112200f402184c9098e160c48b811d07660f8417c887c84e7018401884f509e60d34011802b0252143c0ab8701018209cc1b285a506df156c36786d506c224343638891123a13242c28583122604940dd8a2a86cb0dbc018806109e613d40ab8023005604a42878701018209cc17e89590d9e243435b84c706ca104c55c80df085e25d421984950a022cd458343658a1e262c3bf870101820d921b7c03100c213cc27a8157004600ac094850f0e020304139834d09320dbc4ac83618ab61b3c36a890d0d8e224448e84c9098e2bc42c18917024a0e341b0436f8efe08f42d386cf121a1adc26484c7028a0d960b1880c84e71ee454b87570df609cc3d885a513161b3c36a890d0d8e22442c28a6f1226065c03f812684e71bec3ab834d09320d943d6841b028a07241af87a904e621821b2c5a513161b3c36a890d0d8e224426385850b06245c18a819706c30ecc57242fd886e118c386854105d104a6015802300c200c4279805f02520bf41b08c2b18e90d860a281d70bbe09945ab8c1e85fb04a40158023086e118c174c1d7128a307a0ebc5b90f6d04a602f8061006213cc09481d706f20b7c1f28c0a83af018401884f3004600ac02f812918d2075c0a789b083af26c40a285df04ca2f240eb41298056008c030803109ea10dc23184670e1a169436788db05d21c5c17e812912ba19fa094c185110604a2174c45d0b4a1b6430786cf08c610dc2fb83350cfe1a0c40287db149e1f12094c1f702520ba41a589450d410d6e11e87a686970614599433588ce2f242ec4309851a1c340fb83c913090bf6174868885bb119c2eb42578dd21bac35386b30d8e095a139c55b0d9e1b5448686c71122095e2c183cf0ab61adc1b241f58fc608dc3da41c79886179a089c3c50af500ae0118061006213d408981c702da313c126829d043e0934095802b1275071e0898c4f022600c4011806109e6029c2fb815d02be1d3a0b0c11502c1044e0118061006213d40898093853a09340b685df0a1e1db2015c29d0bbe14fc3808541035a024c59b8381005506b605886d30f2905b6126829d03aa1c32089c02300c200c427a816d0bee029c08981c70bb505b6011845d00c200c427a816d035a071e1498c74835b177c287898b0347045446040838106003c05c8a0282db018401884f509e6008c22e815d00a61bc4287875902c30a94460415f88ba014c37880510e361e545f081d1031a1244249830882bb1174380805f02b7177c22e89ef127e17440a7c3eb05bd044e23386f70e1903ae2dc8848814f2b844f7402380c200c427a8ca90046211c41e885510b6147c053883101d6044c3df8117102608f44ac89870b6e1b3c36a86cd022a1f5c4868891117a1adc611811b029e1b2405c815b179a0de45d7415b81722ccc12e81d1030a0afc5de816c829f0e0418083390832138c23d8555025f1ccc127411b831a053a08bc51f088e169460386cf11b61b7c200820b0b99044e42a883d10b632a41268c07022a044a075c023014e20c4018885500c220f442d851f108e1cb43c58ca909e60d343f680eb0f7e276c49b89870d9e1b543668125121a1b7c44888bd15ce0794223844b089a187c4438667062e0be4139841909ce070455540eb8046029c418803110aa018441e885b108e32a4279834d09ea03f42d28243180e1b3c36a86cd0dae1b6408a890d112222f4484860f0d6e16dc3eb80eb1026231c08d8089022e104a08dc78b02ae029400c8613118217ec13281e305b103ae2d286cf0dbe236c6038115088e10045b2808904ca092411340a79952029c2d240d984861fb2053c4990062008c42a8061107a216c28f8ca909e6108c367890d0dbe2b9c47f86b701b21efc2db81250fae) (q (ReplayFast.packedGroup 6 0x62c3a541418366050214dc53105351a760c289310a151a6e26e81b309b1110e05a80b7088605c403240b580d601b405a463f8e3a1dec31445a38e2a1dcc314459b8c7e09820ffc5a30b3607340ff4699904a20ac3f98aef10511a5e21a899f085d1a0e2ef83af17910f3e1e787b88cfb11a438688f3026e136a155c1b5055519c60d88a468c27184c65e432386461362334c37f0865191e0b680568aa7154c1e488ae8a8b15144fb4639947e1b22318c53b0f29085629c82150c33137c02f84da8c2710a412f45ff963606422fec41f13010b7645b82dd179117d607c84a085a31ba4362869d0946179c16885868b1f243446d858e8b97078c2c240b5870202d210ec9bd068a1a7436286e9043a113c2fd8ad90c35054e0a983c88b930d7c10645a18cfe1efa2cfc89b0fd9164e2db8a488b230024006800b0d71163e51b8579110e299453d45798a462c9a2bac241145914ae078852a876b15f41da456797f6225a2aec5e918061d345eb45498bda1c444a687168a6f08d437c45298a5209ba0d6c1ad00ad14d605c80868a5701ac5fa452780aa2eea28cc449124905ae02a816a8a2708dc5b744f788c6102a273c2471275134e17f8592898306d450f44ad910e186c43284ad0bf112ee2c3849d05ad12c603b807905b112be29c84da895b157c0a484e4891f157c5be84e488a31574432444f856615b42f3442b8b7a1fb220bc53103250fbe29c84d907de136a206c5d1141a24fa1fbc13911810fce1ef89d087df324c1f2c1d30776142a04ec08501a602721e7c7b30a221eda16fc2df0de107ee03681fa87930eb42a943b58396155c42743b3862620021b2c313125e1a8c35885230a420d921b7c37908b610b21b2c8db07fe0d9420142dd8a9a0b721b2c0cb01cd0d86200835f8122058a1a5c3c507090cd647c85de861303f441442fd82722e12174c2a312950aa655a842f0362035402b4273872621a212bc8db111d07de09b8a7283af1c140d382a8838f0324140416d86f22262097c8a10daa24da094c1f705d5040e525842e81d30dfc09740d18e5e064a04dc77713521d8a049c7cd12ae1f0a041c833125e1fd2030c42f01a2104a018c38101d100ae02884ba804700c4015885500c220f442c8847004613d40ab81030596020c42781291026118c04987bf02da27cc11e897b0606104c55c809b12ea10cc00885a082db00ac04987bf0046018401884f502ae211c08182cb010604a4409846310b2017c2ef841304ca022411e8caa825321544278557107a144442c872d0b4a1b3c36a8073121a1b1c448815f18ae1614442830d032e07ac08485f90c8d020e08182cb0056020c4188061107a211c018885510b21cb43c5802309ea055c04987bf0252143c38080c1047a25644c586d5024a1b1c0af8a2b0d362c620b0c90d0ce1057e44886c70abe13940dd85848253040c04180230062017c094802b01261efc041803100c220f442c878b0046204c2d286cf121a236c326808f047a057c61587d704e2053c338415f8f7e2b34409414f842213142014145830a0d2c44186c88127040c0158061107a21640118031012613d2081c02b010620c4030883d108e00c442a88590f16008c279834d09ea055c3f685f7028a213c2888557029e1efc4ed893712f6261c58c86cf0daa047409283dd07ae236c36388910b0a26bc0f182f902061cb43c585fc829f21544278557107a144442c872d040e012440985a50d9e1b54039890d0d8e224462b8585110a0c340f381090c7105163f6883d0f16029c3df89db126e1b3c48686b7028a143c38081c7130e131c06084690fae099c655808902c6104c4094145814e1efc49b86d712121b3c32688db106220f4396878b069a055c37c881308c6175a041c061005620f4423803110aa2164396878b004613cc22e80830bda24843df823d0b4e1b3c36a890d0c9a1b1c44886b7028a204c047802d029e213c2888557135e22144d08584829f09cc28787010182075a041c49900c200ac41e88470062215442c878b004613cc1a687ed029e213c288855702be020c3df89db126e25ec58c86d5071a0582041c84f0fda215441e885901060514181824312f5020e3f6885918ea27cc41e8855109e14441498243130e0454041415f909e155c28887ed09321e2c1a6805f028a204c0af87bf13b624dc4bd8b190daa0c540b0c6c7112216144d781e30ae9057e22e876918e9053e01587ed00c220f401888590f16008c279814f0a1e1c04060815f0f7e24dc367890d0d6e0514338881282bf008c030803109e600ac42c814f0e02143c3f6883d09ea090c0b08986829f1fb422e805f028a053c40986f10f7e276c0af808f02bb1f5c1338caa8093118c2ed85d7052624fc1d583a1166e104a015c061005630ec0158061006213d42798023107201240ae816d0a7e1c0401e80b104b105b6030803109ea008c0158837107220cc2ad84f30092169436788db0d9a1b940b68257185600f212bc7b3086e118c4ae880682db029c2fb829d02da177c29f8c290bce16f415684af0f9505762fb85bd0f96071c19a8c2a809330ec41988370ab605743d9823d0b4e1b5436686c70dca095c3f085ed04e6143c38080490b0a04040ee89d284e717b422e805f029e2fb212bc23d08ba20cc41b855b0b7a1f2c0af850f0e02150437e81c70b0a) (ReplayFast.packedGroup 6 0x20c44418878873f02c412c85b10f7e09e43f6435d82e22f9c45a427d85da24c4058853d04f9021e0d685390a620bb449880b10a7a14ec429882f10ae021c408827d977a10cc4ba8501073e098a043c7bd08f602c413e825908621fac3348237086e038402589a306061ffc043835c886302c4377800914160b1c07182630a0202aa13ec171031a2f9c28683c304f90bb649880b105da05c435f80e308620bbe1bf827c85db24c405888e7073201940708534835b24c4058853d05da140421a853d126202c429d8a6d0b36282c0d6800885db18c445541ad952214ec4988a6d0f3206b40708229044106be2ef84e104ca1e6a0d0c0e110da118c04b81a50341037615d828d0e7e17641d682ef05da03740d7805691ff23e414a86fd10da175a47cc5db08ee248a478c7ed106229443d248ef81be06c410d82a691cb1f942dc87ec8f1f1edc2dc87be8a9f2f1c436854f14110c3e434884f0b7e208a0f0c1e1061e29c211cc78f047229e23c7c7a9047e1e3a470c8251052144441548cd8fba0ac43e348b1810e0192042c29316f2098404280d303411516275854481af0eb426080d6915b08f43c748a7853a17b42ee43f3854a0fca424c4850f7d0e7e078849480e301c429c89ef1192000c071839e8e4f153c39347818f2a12b2388c3cb092915ce2b885730011084e5608abe819b013c016821304ee2a6a010c9590d9e193404785230042023c11e802d098a084c0668a9a8de7141c1e2850a8ddf0b145b6406383d2275c28780628dcf16ec42a41598af2148c0ac43f393e617621bbc8310fda0fcc42a40d784ba0ddc06b8056812b025403243998732229c03240cf819e041235fc18d04c112fe25f87d28d1711ac5f14673836604fa14cc6bd0e29074657a81d103ab0afc0044067902e206c039881c80cb01940334069849a28a414c81d480cf01a40338008815702ac219466388362a8231dc24912fa21b43b445958b7a1f022c8c4ef1235122e2458c3c87e314e42eb84d9075223c21acc5e70b76156c40e42c98816103c1d5857683430a4c5e78a98829b16ec3f64071852617642ed88c911e6153c06b8c2f026602ea031c95f150e29c200ac9fb100d002e47584c9170e084406481a10f0100263458359001a002400580150dde018c5f480710592259c12085af0daa22441f88ad70ec20acc31d814d091a219a0a6c3f106b20b244b386ef00c609045f485af0d9a1b940a68c1087e300542f18be8802b0d6416489670dde018c1208be90b5e1b3445e86d5112200544e48956802b002c00680090592259c1ac8be90dde018c12085af0b7a19cc2dd86630b621b9c36686e50b721afc2c880150b2a12142f385550de507fe1c983fe802b0024005800d17d216ec33180230b7a19cc2d886e705921bbc2dc86bf08ba005429985e907e2177414a81fe802b002c006800917d216c437385bb0cc611741ac82c912ce1bbc03182410b5e1b6430786d50d8e00542ad87108ddf0024005800d17d216ec331884918261b9c3778673051a2334324484991622fa21f6c3ed0c911d0e29c8ac885930b245f44201835e080238dc8490f110b26608800b001200344708015115a1b34372871b0b2a1d0c2dc86bf0d16156c0a685bd08f616ec33986630592281419942c988ba0b24345855b029a11ec5d885df0a822f82470c71b0b2a003400580090b7a2874339471b8b721afc004800b001a16ec331871b192a30442aa84990de7225c24a86f28e373044242814d0dd2240c456461385260fda0a6c00d0016002464a85e70b7616e415686630d7e1c6c029853f08ce0de40a68612919b14fc23385de8e872fa4006800b00122e7c3a146138c2622de38085de916316e435f48af83fa13c44fc48ad8b4a0d62424c6fd109118562368614913711b42074899883611b4550489780a206145da488f8bd62852441c813088e216a43ec4390902181a43cc8ef0b491d4626080e30ea121ce26080e309be1d461d482ff0ea2015a31cc0310c710c2618487e490df289442d478d96361e3412e48698b7216ec40d41d583aa015a42ec735131a1de2320c5210c8121262ed85410e99201645e80268f3704541094795887e17d20acc4c90b0a01fc0cb8159024d1e4e4f785df053a17da3c4c5d90bae0a543a6476d89822f6a3b2c40310251d8e02b88f313ed1d761108a75013206cc02b474582c6100a1cfc93109be04ec0998b5f073e015a16fc40701a62ae438082de8e6f17a44f64731969a083a1d9c813076620f2393c13b09b51afe006800900161afa389c2450f25022e53b808a8d2f02dc34b45478a8e16722e4c8db0c9a17241ff4711931e2b0c52d4191834a064237cc3450df1145e0f385170b091c2657888ed0b0a160c5a8841e8df7112404684008df3120c20c462981122de2187c30f0c511bde3fe831310711b86384813700ad0bc6178841f110e09a416943378a720cdc25745fd867a17f2000c11d1176000236ec7fb12b620da34cc699100909b63ab8aed0ea507ce0f9826c8da713045dc439387260e3424f46d1827629ca19fc3df03362dd447b8a6f09c606ec30d833f0bf51b2e4a185da8d9303ec16a428f8e820a3c0d282608d732b4428646b780d617fe2ff82628d531aa440646ab83020982354c5591015184e2338bc90e1a11a438081850c251a8e1948bc88d43))) (q (q (ReplayFast.packedGroup 6 0x216c28f883d0a1e200442c82571746169436788db00460c1e26c83031739095e42d851f107a079e287891b037b008c5d1406380921fb442c8855069a169436b869f037a20f40f3850f04ae1efc031861910de0dda031c8310b4a1b54337860b0d8e0f7c3f6813900c61e9212bc85910b6095c08a875484af18645d141e7837a20f442c804910b61fb42da882303ce1efc4ed82790b6623ac427811504fa18620f3c1bd107a2164418804910aa169436a86c7069a23c409c885b0b6a208c011898103ba00d41248178837b2164418804910aa169436b869f0daa1b1c36786df10b61fb42da851f0b6e208c4c08bf70fae079c59083070622301c12b81bd186d095e0f3851f0f161cb40f2811d089a22020dec34d0fda20c43c5872d01fa0ddc2ac8437089a11ec09381070731020604c88f2809301243eb80811475029e1a3866b062d020604080490bee029c63a408180921f5c3f685f710b21efc4ed82670102204c49b86cf121a193410781bd011223e42b389e7107a28ec5b084a90606269a0dec04918e902063eb87ed04ce2d5c42c407d8a7223241f8896d0bae21cc27783f88093216403e883d0092213c41885f701021e2c47f8813138a169436788db01b2100417d87bf0b920d7c13289ab130d01f6024884f0bee21645e388c900e209945e487bf13b60ea403e896c809317dc42c84fb009220f416e830e809313ec3f68855098606f43df829307e617642ed83ad00ae06cc36981a9010a0984024809c837b144427d878b046e16b44bd89870d9e0c0c326830f037a083c0448b6106be204a0dec25104ca095c40984630bb5020642c88550f1610dc5e3883d037a175c2ed884f0a1e09945e4829307561efc4ed898712f602045ff8812837b06f42eb40ab81c6037c055838111611cc622c80b7092610ba31bc1b101be015a1ddc4af0a720f9426c84d306520c7c03783bb070518763778615858e0022308c639197a2ef22acc83112522152293c7050d7d0e0e283850b078a0e0a27bca210af511fe12d82c7058a0022228c06f00d6125a204c855130620c21e8c81d0ab2206a1dac3b5108d0dde1bb8800878f0f1c2cd842f08660f0c00443c7816e22a212bc25707a21efa12bc57d05960f1c21b845d0e1a17dc2d2852704ae1b3a1e8c5110f1609dc11b8163130d0f1e2e283150afa0b2c13284230f161cb42ed85f709321694367807311b606745a6828501ce0d820cbc5830b12065c0df861c866b0cd41cdc86d05460e6a19ac33511e60264152841309ae089219ac3d1078e0cd21e8c413078f0cb4378439b90da04ec112886d027611dc479840909bd0dbe23f843b07a2127a1adc91f08290cde2af845085bf023c40142c186060f1a154c2c105860022108c5e90c29056e2008b2b07fd022e05788b080bf23e43b689ee802f0db463a87d70392171451987d302b617a4015808b0f4e005c3e58597066d005e519845d00be17140e487d302b617a4015808b0f4e1bc41bc87c5002e27141818313075e0fac3e1408b8f8a1f042dd82370115056e02f8a3308ba175a02fc1c90fa61f043eb8a330a721f2c299853f0a1e00ac3e2801700be1e9c49f8243130e22cc474405f846e017a00bc017126a09ca00bc5c50dfe1d6c24c85a50d9e243400b82230996131c0cf80e70b761f5a00bc5a50daa1b1c181831307fa005c3d3835b0421005e3e184370b8a1bfc3ad84990aba07243e887c10fae28cc2dd801701821c040ad401781ce115429181e70d2616242c28637002d08462d286cf0c9a236c3ad80610e8a0842045c7d50b561b3c46d864d00c2243437f875b09321f1c22e8c7501161f2c109805f01ce049459f8b8680bf16ac3678c750c9a117404587cb0fae236c030875b080227142e4816304ca262c287805f0bb9084e13983151389022e19b861115690186048873080bf16f463085ed0f8208dc2d686cf0c9a236c3ad808b011e053a015c5bd18ea28cc630846300561f240e4805f0bbe175c0308213066e0cb415488ef0956226a109c4630bbe09942eb803103921f041b78b3705be0de411b821286df118c237889b09560dba16fc089166e230c1bc82138de21e9a030c46316c213dc25384b305be10ba02fc1c90f82118c287827d0a821c043e58213048616b4367890d098e0c0c5b084f700c2037c2558988805728cc63084630b7a1bfc3ad8c750b62126402f8b6109ee022459b837907360b7c217847b0952143c13e870110f21f2c06080df0056262c47c87a706b6169446185f7024a1b5c165869f05060e4c5ad44a988c612a202fc46318ea0c0c43c87930bbe175c02f879b0f4e0d6c13285f711d61c5c1738115064e0cb401a8179133121e6287827d163e1f2a3cdc5df0bae0b942fb4799877a06fc2fd4737862618d235bc1370e9918c604488b0815302a44584159808a056216fc46305bd02f62238878816702cc35b409788da1cda032c09700c902b60568064815302a403240b38166019205cc0b900c9004600880bc817f004405f400f801e02f229dc7a70f221f043e88a5b0cbe24da29ac5a510ad14c6411881d1032205456787f08863220c418421383de084a1cfcb8915e10bb6385895311d902be057806484fb14e41b6808785da24c40588087092612440d6c6ef0011021e0438c2504fa021c29c81ad126214ec287839f0b62) (ReplayFast.packedGroup 6 0x30dc13e8747000e060c397819d037a0ccc1e0818b057a096a0dec0550c91067605c82610352154a0c1cba308be060a0a2c2890289065e24982bf088502f61c08031197a07ba003c007102617142c98ba3186e1d1c1658859106200bc21880bd032e16944e286cf0daa0c0c46d8891080202240178ba3014e2a2c0af884708f205b42aa857309c602dc07ac3390e6a22c2053c379179a015c07a80a7142e05120cbc5c5186e1d1c5d180530c9102f642c872d0f16143c13e872f107a03044c589c5017a0c540ce8281023a040a003c5c5174630dc3a381c7000e00bc3978465030702c414583c6800f21642d287470b8a2e8c3988c3708b2251c00482bd031606e40de87a50306200442c81c704fa20f428782cb0e5a1e2c36786d5121a193436384c9098e25e408a830303a21efc003885505c61cbc0588676800f08f44ff8007110e065c1ea886483a3093449541bd90b217145d18c370e8e071c13e883d0a1e2ce43df81bd1315071e07a81c706f20dfc5e680a70011071e5458610830717145d18c370e8e060c1f6802e830717145d18c370e8e1164398894717d20af44ca841b120d058e02b846b1209057e5458638826310b41bc80688233147c07441178bda2402081c5a50d9e236c4e28a7d153503fe07f885910b6040c21b8117005e16b436788db0e8e30dc14d841717d20b1c05b844302e211ec212856510262e7447489930606022419c83011161045e07f836d01fe308c22f81ef0d3a0614214837f0c3a098a07fc0230e1a03fc34d410390b2060c42c8103027209143d241038462087c260861881ff0dcc386846310260c0c21b867d0e4e1e943df88590476012a053c0b71149000642c88550b4a1b3c486802f009220c426484c7022a03fc08c83df07ae000408b88590b4a1b3c46d883114fa081c18185a50dae1a7c41888130206108c02185a50d9a22f436a88310f1628c401288bb014e0c5c0af86648207208c231810308f617d2000c85507be010c08a88590b4a1b3445e872d0936112403180010f7d046642c85a50d9e243426383030992045436b869f023210dc063843f0892128c411881308f6018c08141198b4a1b5c34f8b3a81ff215442c85a50d9e243426484c70dae1a7c36a86c700920b2c418878b0e5a03fc022830b071a29bc1c980e9009a06fc315805d0c9607ac08c860081ff216442a85a50d9e243426384c90daa1b1c0178049059620c43c5872d0262048c09281970c3e0f7c30b801901fe058c40940ff87be1cb43c5861f0cce0c0c2d286cd117a0fec18b82f9038e02242d286d712121b3445e823d01fd071e5b08025104504c642c85a50d9e24342648115005e012408bc7bf00c70a7462e402f80920b2c42c885510621e2c396885b005e147c65286cf121a236c0318813086202f44c585b7042606742008117038d018e42a8049005e329436a86c70d9e1b7c486885b0a3e216416588310f161cb4031880107be07443df8131180e2ce44bc819683a3216c42a802f0092074442c406390b62154017804910b2018c0e8cc07037b04541e6874680c701240178ca50dae1a7c48486cd117a1b54367883110b6215428f86df0f7e04c448688591316048c03187a4826309fc22685cc80c71cb43c5851f07f60d344c5812502ae1b1c16584c700c61734105820902620e34537839301d21e640df86588263055c1a683fb0d8e0b2c3c5872d0c3e065c30b866700320c5c07fc8bb093a0292031c44b0c3e065c333849b01fd00be41e8063005e079c41e885b00c621642d286cf11b606f42878306825b138c42340f5857a074c1bc8994805f2154024806310b6323407a830310b220f42878ba30c3200bc2e38812805f216c0318c8d1062215442c88010b4a1b3c5d1883d009203d41b986d50cde0f7c18183570c9a143c192832d022a00bc3d28b13026e04b43df8057047a22fc05782590fad03d641e885b0a4a143c07a81d110dd03d641888591002169436b869f0daa19bc30586cf11b60f7c41e89a3094a11ec42d8747174603d4409824f0c3206c4098814481eb1e2c39684010112030c04780a30f7e0d541438af3044a0ee43d2811503c2289a031c85b15f620f407a806303a3008c26c40f584fa325a074c5a511a21622031c5f10092216442a883100c621bc2188325065a0cac40085a50daa1b1c2048555076a169436a86c71302077436b869f086e09f430c8507155e043c0d281d100ae0e2c057842f08f624a407a8a3906d9018e181885904ae216c42a8859009224cc3718c37106216d4411827d0b9a09943a386c5065a0cac47e8801148e0afc4d18409001211ec2aa80e88093216402480631002077c41e822703ca0cac6194257938a204a0f2c83d03ca216a113c83d10b60c0c0f2c5b5104630dc011827d09b1077e42a804900c6095c42d87ed10b220c42d286cf0daa1b5c36c890d11b61b7c363869f0c1e16dc2da87d710460d1c1bb898b03ca173461b81150f7e099413d81df1026189c18684010112089c3c5816504921e920efc78b0e5a087c11880fd1336129423d804d071a093c02a841f03bd0dde3f685a50db2183c36b89090d9a22f436a86c70d9e243442d88310862112c2268447086e0c0c3c5872d0826090c07e80890a52029430f86170cce006418b89d7093622ea1a3cb1f10b1095e031804910aa)) (q (ReplayFast.packedGroup 6 0x16420384de8573017415c41eb84861c4a074c04506de29bc29083dd087603a425281bf01fa07ac1aac05d0c950d465e48ab50d6e12ba192cb8d16e2262a17fc137154507360e6850885cb2e843ce42e18d22195a161c28505a5086618a844107fd07361bf8008838f082438f417f818a05561f080470d010436086815482ef0bfc26c4117893a0b62082c3510afe256a011c901022e008c08285cf0e02044e04c8c7a820b008c14e85df10da04140d28062820b008c3918117053a177c23b886d0226139c283850b03f60f14082800902fe073410c82ea82271c8c283850b18da044a034c29d022e240439183d500d230ac4368185140a021417081a1127501a648085390e0214fc514809900d20b845bc868d1531008e1e6828d07aa2ea4011811711a61c8c08b890100460f3414683d50b4a1b5c34f81c710da0e640c285cf0daa1b1c0bb88910b761fc440c870f05ca0f7c2ad823d0b0e0b0c0ee881706aa0c9409b84f8838f1c8c08b83cd051a169436a86c707aa30ac28781c70a610f5623188b701620f1a0bbc7b90b761ebc496850f02ed0f36011872300561d3a172c28d185624b421b88150fe20f7c59d41c78b76008a0bbc7b10f562a5c4c14023806a0f3448081170e46008c19280010a1e24b40e3829f05ce0b940bb8c86856b070415a43cd822e2164418880110460eee42385a5100a1b321cfca3b17290e66373881c864b045c29c84af09b20cb4192871709520e0c55a81a510d90e2e41e884f12f62152002c23b00090dde2dc881a86e7158410a43658b8a2e8a101c20304150d8e1a0848a83c3078435d852e86c314443f040a589de11dc47980a486bf04ac5c2435780ca103a1aac5df036e21b21a3c29d16910cfe1048ae8842f13ac55141db85ae06660cc826c816b082433c406d83b601b405a8381157e2ef40c28cbd036a2cd20edc06d002602dc088c06b058e17fa059c85911ee211a036c0b700da076c1638b1a80db01b40788565066e2afa036c06d0d2e03c42b28abf070a014c05b8263016604446008a0b0826247c10b822e866f02dc12e8b1b06f205c405580568667157c2e5431b817210ca18bc2770d910a063878281102d040e10481d0806f00dc081430b806e1e02183c03710cd056e01b815a85eb00dc19b42b5806e0ad20acc03702b1008601b802085c700dc3204161806e0582066c0370199002e01b800a85bb00dc3a242c3806e0cfa093c037024d0afe01b858e856f00dc2e4429b806e17f2145c03709590a2601b8a60843b00dc10e4285806e107a140c03706c909fe01b835e81cf00dc073427b806e14da136c0370509059601b816484b300dc1b04257806e2c3212ac0371645093e01b8a64846700dc5444227806e2aaa10ac03710c9082e01b862a841300dc2fd41fd806e18120f3c0370c41017601b805c83cb00dc30141e1806e188a023c037008d077e01b861e83af00dc44341d1806e186a0dec0371479065e01b82b682bf15cc43f41458796125a098c4f106c50006000883c82030bec43440dd887223a206bc705031a075a001c13900061382052caa3026e21b204dc06d08fd00de01b878280ef0a3444740758aae2c6202dc0990e8101661cd8413065a24fc1124039851a1cfc06b85d8806f00e42d586d5006e1dfc02c878a806f01d43af80370eae00e42d586d90c1e12c4133875b032e1e1c50e805a80eb00e42d5878b0dae242418d80370eae00e403a81010efd01d603a8077014a023c391876680f3092c06e4037806e016e3b7805b0dae1a7c52284850f15016e01c85a8806f00dc3a9803900ea01dc02d877303be0bf202dc0370ea6092401c807500ee16ac36b8909014a022411080390b561b64307826500f21dfc04d8144807300e402d877f0f16040602c862c80f704e403140598d8e0164578405b80b608f43ab405b806e1d4c118805b02021e1c3b7807700f6057c21b843d088e1dac3b385a50dae16cc34f877b094611ec098415f80b607443b7410183fa139c14e85eb12720bd41618bd480b708f412187570ebe016c04d839f0efd026e01b87530f16040418d405b806e1d4c02d877f0aaa22bc2d286d50cde026a080c5ef03fa018c14e813512fe1d340808633114d016e3c580598ab61dda01dc4ef176d00e6121875e806f1e0c122878b006e057c18d40378f16016401c805b006e00ec11987830efe156c58b8af082bf1e0c4658783037a1d5c0f089e302bd078603a8783151a045403b822503bf022430641bd82ae01dc03d8207154a1b5436b86d90c161a7c307826d0a8606f42f585e90ebe1dbc25882650bbe10dc25241bd8f1606f43b785bd0eb60b743b58481096d06f63c58a1d0379074630489b6837b16f43ad419d811e24f20cbc2790961060e18e840a82bf099414e814589621d7a08cc4af02321c9c29c84d907ca0eec1ce8c9310da1bc208cc2150b2d01e6132807900f605143af829d02321e1a0a2c5ad0cbe12c2096c115180d029e5bd84a0800f17143a38c371746001c0c1812d014e2a2c0af814503dd04b62e28747186e001c0c18ba3032e04b442c827d107a067415d86b4833b063428784c10e0a251c3c2875918d504b642c85c5174630dc13e8747000e060c3978197033a2f3414484c10756154c4a38255017200242d287350daa1a8419c88910aaa04b20cec5c51746) (ReplayFast.packedGroup 6 0x10dc43680371005059640c836510420fb40b28823051a223c1bb416580b6207c40e85a50d9a1b940b2882314620d620b2c05b102a207c2d286d511220b2c36688bd07da09440cb86f9056a1392086c287044a0884126813e819b169440f40a3846e16b4367864d14ed025e0c2874c8123045409a84c90e9a2e5a02dc0cd0f5e0d944108097102e208c0488389127e207c02d85b910362ad421b874d021a271204bc0cd0f5e0d944108091071224fc40f805b057a1f7404b8521062a16944e286cf0daa0e3c48686c713ae133c0d187968123207c15e87dd0486028c287881f00b60af43ee81af0b4a1b6430786cf11b6243440b8365019a1ebc04884990e1e2d3c0b3879702ca132408a8b7101ce25bc2004167903e016c15e87dd012e06bc2d280a30a1e013436c860f01221b3c46d8b4f0daa1b1c486881709321c3c4eb84c912b62dc40aa4165819a1102051c81f057a1f74121881f00b60af43ee8097035e169436c860f0daa182c36788db102e02445a78255086e012c200830d04f21e5c0f482d7014605940b3427986ca208406687af05d21d3212ac365104203343d7876907d906be40f82bd0fba090c06687af06ca20844118091103e016c15e87dd012e1c3c2d586cf0d9a1b6446d86e50c1e2d4c2dc8b4f10360a141698265156a10dc3a6804b021b0c0c36840cd86ca2084048881f00b60af43ee80970e1e08dc2d586cf0d9a1b6446d86e50c1e2d3c0d780cd102e0434238854d0bbe208c1328b53058503360d782bd0fba207c11b805b0122025c2d586cf11b61b643078b4f121a0d9424c870f0af203320d7c81f00b60e240868817062a18d2086c3d50f8e0d944108bc9104616e440d8ab50a7211cc3a6843f030a1a741be847e81230af404b82550afa17cc02d881f07f216ac36788db07f609e43d78091086e0b7c20040cd81ce2572048c2790f5e0af412a8823119a1f742e2805b103e025c1fc85ab0d9e193446d890d09321c3c14082650ba22f241c481af102e04342bc809101ce03320d7c4c307121ebc40f80970b561b5444886cf1032156c3b081af15ae24bc46d805b0e1e0c644b541af8f5e016c40f80970b561b3c32683fb0f2e0adc3f8832909de0b7c0d742b78ab621c2140c5df0a1e043455a830e821b09e43d782bd10461f7415983f9021a205a13cc2bd104623343ee82b300b6207c1fc85ab0d9e236c156829304f2177c40c850f0b8a016c40f82bd0fba025c2d586d50d8e1b3c46d84990ab6013458c82090e122d4433c80c107c223cc1404279886e1d34200808902d509561fc836510420bfc13c82550e9909e641182ff04f20d94410805b103e0af43ee85ab0d9e193446d890d09321c3c15988cd178e0a4c5e488170f5e0e240868091025e013c066c2b7080102461118091098a0332086c81f00b6025c2d586cf11b60fec387804d0d4a043410542ff86ca208417f85da821b047416f810c85ff0d9417f882084f30d94410827905ff1d3415682bd10462334502830e84f309941b285db1041025e1b280971041060e3268a7711b62434109812f009e100412c82b7131609d4144404f87fa013c073412f938a132c09280e6821b2d9c2014097903a28741cf405b87f2208c401805b102e0e7c5d1886908da043429c8ab50d9e1da41328bc90c9a04bc3d7405b8b620af43ee881f0b7a1f1c410805b0f5e025c3f88a1d103a08dc2d686d51122246440c406783d229ac091834f13ad016e2de87c71006208450e881d15fa025c3f8881f09860af43ee83f305261da42d6850f0daa1b1c30580670f2e07a44c78a2707a2045445b853f00b5019e149881f049223043ae81150a7e019a0a2c2e3098d04be106832d1119025e4018097028a0c3c212841b103204bc0c1846b012a208c2ef85bd0f8e1da45e48297064e0d6a0c1c0510306208457e88b704ab0a541f6412f861e04bc2a08424825f0c3c40b881d025e10920c1c5b1104504be235850f103e0af43ee841b0a7e1c04411855b012a04bc2ba8796812b060c04a412f903e095420a835f06061ebc09784c684ab15dc06f86bf07d90516401814504aa14f420f425584aa200a0a2c14504ab11ac331414586560af43ee881f028a1e5c12084df08360af43ee881f022a04ec3d78899082224dc41080890d9e09e4322414589de0bfa04bc1451006025c212414586ca05120dec18306ad05164108145104616f450e87c6828b208c40f881908f620742ad88d90fe216c415e87dd07c6051440185a50d9e1b5436686af0c9a224437284e5089e050c1fc822f068a0d0c3878255037a04243cb89a5088309243d7414590420f8c0a28afd0836102c18e85b9103628cc4498a0501290f8e1f1806f01e2125a1f1c2ad057a279441183e3103a28742ea43e388f60fe42be881f1046169c36686e506b220620a2c823146617540a2871b143a11441f143f9857a0fe20a2cba30bd207ec0a2443f8e7a0e0a21ec1d901e20f2c004443192b2207a212c36510410af615e841f903616e441142bd86ca072441041d5857a0752086c5ad103d033e12382a905d6033c035810d045d102647a835687f3207c12187dc87e7090c40f43f18b0e16140cf839103ad0fb63e383d58b7a208a1e6c4371335013636688bd0daa1b1c0e1804d13d22c621ccc47b09a228c204ac40b081e0c9c04a805686df)))) (q (q (ReplayFast.packedGroup 6 0xdb4076808504ba098435f8185078e03d406b808a81eb03c421a858d1161035e1b6808504c2061435f83c7177a10dc2d888591026169436788db0c621002042c0ed06da02142d8800701ea29b4148837901ae05b418d40f586da03b409080850b620494132863101e9049604285b110b2049400389da824b02142d8885906da0a1c06c408590ae02143f58243010a215c076836d024a29b41488379175e035c18d8811086e18c4474408581da0db45e68379116a0212092c0ed06da1bbc09088b101be1e341558253058e0732090c8b505de05c2076c36d01da0dfc28184ff04c631b430a40f599562162076c43506da04841ae831b086e2ef465488b1011203d42d88007102603b43f64121830a09840da850a80db0e04036843281a30db4058842901a2048405c40e18d9e1b544868891098e0c0c42e40d188520db405b80b110b6215c0c688b50a1615cc1d6885300ae06cc1d18143108a235c489408b80da0db404580b9085222d2045c36d00da034407180e10d7e022a068c36d01a2063429340d1886e215c04287eb024a0dfc21a847b09220342092c1ad06d901b61b6838100da02c4090c0b702be0db403680ab084e10dc42b85a50daa224409081ef08b220444e2830310ba2112090c8570b4a1b3445e8853105e31144d184190ffe0ce439a831d113901b6009843710ae021447387eb08f601b424980d1933620ba036c8e706da03443bc873b03de01b424a40d18e2207bc1e080bd030a06d40ec825e815702dc0588381010e1a740e9805706e20022042c36d01a20214055843701e902ae068836d10ae22c4473806d03aa09743a88875015501b6473806d09222a4413e815281eb204442b8089166103461b6885708660de41c088b1078e02241328bcd14da1fac3de8237118502ae23d80f5083101b65d1885b109a15f442b8729076215c420b837f0cd201b441d8435086e1e8c23d8491105e169436786d7121a1a7c24f80d103261cec060850f1022262c4ad821302420932036c85b109a2e8c1b6806d0ae60494004837f02ca02ac248843481570db45d1806d0ae6049400481650cd2215c4228417107602ac2d2833902d21b3c1f4890d1426064c39d850f0b3204c20b2c0b101a102ae42b8c4510ed01b64228857058e01b405b844304ba05c458d847b09260cdc0558abf0e5e015c1d483a50262264c20c82310d1e08bc44881430a0a15542744131867205a420e8130824b062c16281f2821f16ac42c41018736176a04ac10f032102162308bbd179a22e202dc86d0129011e1878365104202143d784310d9e19340b287dd103e016c1ea87c7046e011c40b8539020217dc61588c904ca2f2410683a9022a25b2080c30f02ca1f7440f80850f5e0f543e38047102e0d94410853908621b3c3268237020209945e4820d0a8a06bc08a84af12da0ea46498749178d040618780850f5e0f543e38047102e04040c28365104214e421886cf11b6232455a843710da200c3b883ff0e560c0c27684d882030d94410830f0a7202143d784310d9e193440f81650fba08dc02d850b0a0e0f14269896d09b2045410682651192162c2fb404780b620540b287dd103e02143d78365104210c4367864d061e0f543e3870f00ba011c2fb8101023a04940b388ff1005059e08e8037086e30aa092c16500b617dc187836510420f543e385410dfa176c40f81650fba02143d78365104210c4367864d00ba016c40a870f02cd040640f816500b617dc3ee80850f5e0d9441084310d9e19344868237041a26b426440cd8a16141c1e2847e808f207c0b287dd010a1ebc1b2882108621b3c326805d061e0f543e38533008e0e245e485df086e05943ee805b102a207c518899a80bb08dc5a340478afa017402d881502ca1f7440f80850f5e08dc1b284310d9e193436b869f0db2183c41180c90b72242446d870f0512011c59c86810d2a03f413d8457014d032613b8317041e1794540405d904616e41878365104202143d784310db2183c36b869f02ca1f7440f805b102a0f543e382370e1e1cdc40188ff0bee15f429980c906060c440d1886d019a065402e40cd861e05943ee881f00b602143d783d50f8e0d944108737100608dc47f85f70a66032418181a310da06142e9898b167204543cb81f9036d03260b2805b061e0d94410870f103e20543ee80850f5e10c4367890d104616e439b880307aa1f1c47f85f70afa1b6430786d70d3e08dc26584c7024a0174139819680bb0a24296831701f61aec15983d300b902360918b39000a083406482e2810b207c02d8815010a200c1b28821073e0c3c0b28823020217dc2998769086e1f740668293044208c42d486cf11b60ffc36c860f0dae1a7c4748a3b040e1c3c124879701fa02344cd84a50bca0e3456d819905a9033602d808510060d9441081650112208c1cf830f020217dc2998769086e100446d86cf019903b612188e8810b03b41b2882104aa21b41cf830f0342061404240ed86ca208412a886d08ea11dc1cf830f02d60a3c0c2870101da00441c1425586ca208412a8099073e0a4c45b830e84ab0d9441084130606016412a8769073d095640b850f1146033202cc41300b20cb426b86f0849b075c592402d846e00b408e807f17822a045c38395051106be02a886d065a068e2ef826517fd065e1ec89d082cf) (q (ReplayFast.packedGroup 6 0x16ac36688bd0b7608fe4008027804e211a089c113030f2ad42ef8533116e0264029805f0bee08941108249062219ca089c5df0bb6044c2ae8ad3027e04d42d786d5112215740b5c1cb0b72061a040c16b052101660408058822717dc089863282a32c7c41e4101820205442fb413f863630b411f82c908da177c45b8ab50a8214fc04c82250442092409f8311802611ba164c5f700bd08fe29988590bbe07be2dd816280cb092417488c10256088403280bb03de004418c421b824206da0a8c54307361bc402c85df00a6015410d86da826b0b2411f81eb026a11d40a8805305260c8c31d42c9847e090c120c42b0f8105d63f682410f490546164829308da08fc0f58151022a23bc09c841304860c0c5c387e082a304d40298055046208fc0f580f1059215740a8854d06de1a2a0a8c03509e605e40ba815109f90b262ae846d026a014c11f8231043e22dc08a808b03d604e412187e700e61f8209ac23f046224fc110821f0132015c09a81ea847f1fa4118823f0f420ba4164893f00ae026411042c984621fa411f87a105d221b4190831105910c8602987e9047e1e84174886d06360c8407885df00a60c8e319827886431fa411f87a105d221b445b884b108608c43fe83210c6631d42ed88590bee0d8c18c43218fd208fc3d082e910da177a0bcc03509e605e218dc29319210b2642c87e9063616ec164431b847e1e8417e813907ee0264511893e862308842098327127d0b2642c87e90462058c1888099047e1e841648319036e16e442588b7024224fa18cc09902c60a4c4be822f0bb6019402b83a10642129c0b842c982c610845948ad1036e011c4be82c90ed10c460b18859046208842078413127e2b441d5804702e2175c07784ab0e221414627430f8b861f5a07bc0f705090c2e1838ab9008e05b41ce84a6860f103c20984ab073a05c2180c4df022a198217fc55100ae21b420780df0bbd034e0b188b7156a034c568841285f7115c0f2c1e50d250bbe093817080cb2f6403242ed8242142a16fc0b105be225405c42df824a141216bc6f30587061465e81d502ce19da141c449088a0a0c0f2865485831114562840483a7074c004815902e104b6093819302590af62b18372856b141409080568557169421c8954825b04b4093829182a605c2147c12102e10a1e1508762850302c4023427d88fa0c2a11dc20704760212052c0a5185909e62fb85da814b09e400380a506d20cac27784dd022a217c04488df0f1d09e600380a506d213bc195885f157209f413c803084fb001c052836909de0cac42f8ab90f7608d43f482798cb631d2131c3b510a9097e098817084ab02e40b640cb8196039a0a1cbe5097904b6096814300ad094e0a984b8845f04c43b4416582ca02e42ef8323179105de27689e1045e02c405c817709b203b41d48170845f13b40b6802f02d2057c0bb83850696015c1df81f90a8d08765e385d902be2f220fec4370c0e12040f9c16903e507d655c8413158e103a0f9c15f00ad0256130859b012907be0358095013507661498a9911f60274110822504921a320a7c08f046a053a0e6c5d90bae057c38b41b782e23304023418994ce277c0c4816c836b040c16a41af8bfe31c40b6410381f6040a0d6c7e706c21f9200ac015101906865be85688333136426f84ef0e55065e2d286cf11b6100421b86f0823716141c885868083121408d403f808200fa0c9c0510d3906462118496801f108c00740118846004205fc423017d06362118386808f10cc0234171885a011a0b6c42f008d02e605c8046815f02bc023416b86f6011a0b4c469008d059e214804682cb109c02340b18162011a05bc0b7008d058e231804682bf119c02341598926011a0a9c491008d050e22f804682631174023412d88b6011a093c37f008d04961c0804682430de4023411b8ab6087201fc03f02b103fe00e83f081eb14ec3e940f18836058a076c4ed0dc101661cd805881c3006c18340db803a049a06bc01f063100ee124803a81a30bb439240bd83ea210a055c9db10b1022e5ef884a810f23543924085915a1e82036c2fb000d00c611e89d8805f10d402340079846001c5d1400d8ade07f4360400786da003401880b9031a001c28682ef0e95001e1b6800d006202e40c6802f0852001c285402f86da003405b857306ce021c01880b90b620214036802f1952251c004812d1441021605b80b101fe0212043c00d06da00c405c80b7016203440458085810e0212045c00d01a20db405b8573195200c405c80b100da021428784ff085a0f2c3ac84f6810b1ce45578057001219c4510400784fa0db400680b70ae6155401880b901a20f242d881b310b2001c06d811b0fda050c321403186da003405b80b1070202ac036808510b200c421685a501ae15542b9802f017a022c42340d78ef2191a018c08510b20db400680ab00da0e04058842700621cbc01783c10316143442385550b4a022e28783810daa0384448805709c60eac565408586da0034055806d070202c42d880d10062143c39783670a6a1b3c36a890d1122131c18183010672245c422406d984e20ea006c00d010a01b42d883810866239c23d836d04ba1d4426083010a0a0ce42aa89bd108d0036042806d0b6221641c08433086e239c1b6843d01e2143439d818b1026003416089c4810b) (ReplayFast.packedGroup 6 0x231402e86d70d3e03f40148795049a128a02cc859002220c43f6872d001e1efc1fd85c500be03f402c82ad0a2602ec50d406f802201bc05fc5bb00d501be62785bb0022004c035800f00620fec2e2805f0b561b3c36b86d90c9a1a7c307808100de006c02c82ad0b7221ec47280c9061202ee13a801e80b301ac0b1800f00b22f2414b832708262ae448f81ae80b3058c02c809b81620972040c01100d6003c3c7406b82c623fc2fb853300d6177a037c01111a501ae02d8bc880bf058c007847b02da02c402c829517920c9c1cc4029887619d200fc4a1157a0bea009c01f00260c3c2dd8012804f017c3ef4013804e058c00f80130022003c29985df01760a9c0d381f11651009e0b1801f00221084014401f8022003c00f816303de1efc42c87ed1062200449b86cd117a009a033c5bf109d007e0098011001e007c29985df1792016c5d3805b006216ac36688bd00ce08fc41840678b76016e090804700ab0b7c05b8572803f30b402a884f0b7e015400787bf002200c42d586cf0c9a007c02c8265041e022463d40558b76004463d8011001e014e2108ab904f2102a00fc0b104f22ca2009c011009207bc00884210bee003c207840b0bae04d438080df11f100460088a1d042231d2008c011001e004c648800f0022004c20d889b0112034a009c46d0836226c44c840b064e016c55c81c68023003c00988590e9e216400885bb00a5004642c85bb08da038404085df13e60042009c01f002601542368ab504ca003c3df87ed01562004423893717fe0d0446186d506060d4a00fc01f0055019615b814c80ab31d400fc01308da003c029801f0a722ad414a8bc9052e0cb4345809b0825014e2a7846d01c22ad42ef80f100a302c4479401f8b762b4a009c055003e003c2d286cf0c9a11b4032805104ca279c029841308de0bdc00985550b761efc39687ed01562154400883d0fae083402e811d04e218042fc82e3027e077a009c01315a21ae44318733031e1744037806b040a06440a14053801e015402889e701be1a44198806680a3007c02a8065001e169436a86c70d9e243423688f9116e177c02980c100a2143c14c80d50112104c207846f096a004c07280bf00d6063c35c85550b761fb405588551002044c58c858507b60a1206ac055001e034e01587bf0fda02ac0ae406780aa11b400780d30f7e1fb405580670fad034e02a802a80cf099c5ff406588da003c03380bb054e1c040d385d703e2104c25380648177037c06a841315a2011a033c46d11f2019c56880d30201019e0db81710956103a02ac00f003e0204128846d00ce177c1328bc9071216ec02a409b91fe11b425a84b30956026a02ac5a50d9e243426686d90c1e1b5444887ed015621544238113091e0ae402a409b8bbe2f2455c84070dde1a0c1ba8009058e03ca033c01f001e0204236850f0dfa019c55c815080cf143c2d2809b0daa182c36386cf121a1bbc35f825d040205043738229047a05e42dd87ed1002019c41e409b8b761efa040c8ff08da038408388b6803f003c2d286cf08da007c0de8b030175007e63a800f0b4a1b6430786cf121a11b404087890bbe12cc07080bb003e0c0c2098031013502ee48685bb18ad026e2ef8bc907120a5c132800f1572101c348891f0d06063403783b10bfe0ab402a40818a1e0a644f9846d001e004413280e10ba22f243658389074e104c55c891f02222a3c25e819100de0ec42ff82ad0062015607b86e68023004402a83ab08262ae448f80ba8023015c0d4826108fe026c55c846f002202020f8cad10a15071e5e482ff163a177a02dcab9038e037c14a891f00b5071e45b86bf00a2016a0dec46d0816226c55c827880cf019c3d2413f87b62c6209ac9f305c1041e14080b115a20406253816c81e305b413c84a681c311b45e4830b1112250c525804680cb2ae40b6405f90620ac43e4400f801e0a4c12080f100ca003c49f80e1069a0e241498265027e04d42d586cd0dae040445e869f18ea017c2dd85f70fae20c42be82af08fa03f44f581c7094503c6007893f01c20c9c23a8293082606dc0908c7481c30194007893f08ea0a4c132813f026a1084204810701e216ac12086cd117a04042dd87d7100220c4157847d004a0cec19e80e082031b6430785bb17de0b52078c4750052086c2074065801e0a9415180f10aba003c149813f026a04042d786d5112201940c3c5bb061d053642a82b10fa10196007829300ca07c456982b1097d0406007893f0712099409f81350b5e1b64307801b02021b9c08980f7829a0b4c07b82d4822716bc36688bd0b76200419e8489083104061498c7500cb24fc23a8293024206dc03240298052103a032c47508260c1c1d58bda801f04fc007846d04a5003e0c3810110da058c21b8113001e01940de813e82a3104c18185bb02a10406089800f00ca040409f85df0826143c1818225022a05444c58c3a84f3011c533816c80cb11b420d840e801f04fc007806504a710dc0b1886d037b252c2dd818990621fb43d2847d0ef9019604c800f00b309e431985de80670c8c3b4400f822611b420d800f005216ec3284029836e0624205400f822611b420d81bd01321da450e805900ca00a4007855107560e9c27a836a801f0604355809b08fe00cc00783e704a5044e089846d02c604fc09a888b0523))) (q (q (ReplayFast.packedGroup 6 0x23aa05ec39516ed01fe04b801f0146027c00a85a50d9e1b5436c86c71122183c32688db121a16ec10980310262003c0688017069a12642e2807f0f6a04f407b80c1169e088c38082ad0606281402b83eb011b04841d7407f8af229dc0738944803f028c04f8017069a1264007870b100e025c3d680310b5a1b3c36a86d9121a1b1c448860f0af2202447b813d003e0acc0f18587023605fa00fc5ad0d9e19344868209011a080c03f801f16fd028e04f80170ab6025c05188330ac2156c1a684990b8a169436786d9121a236c30785bb0bc2178c38c8a97017a2d3c2bc8993042604bc0ef830d0cd9028e0078808813f005427d8499001e1714390880d106e025c3dc80310b561b3c2dd8182812f00542dd806f852604c411788b70a8202c4037859b1416054c0044015802a31d2041cc4f0b7220d43db8b390f39005600b8499001e1714041804d002a213c42a85111079005604185c5001e126400b804d185a0f3c0188015035a30ec61685ab0d9e236c326814e809f0b345bf404d985a013439687ed109e204c41e87bf01560e2c2d68987062a09fc36788e90c9a16fc53b804e809b2394075834d1876025c60f85a50d9e1b5446d86c70b0a160c0f18b510062013204bc0d10d522a542d280310d9e243446d864d0af216ec10980611316131c07382588107020c616401185260042041c083045e16ec03340838526003c4f98097002e003c472834d0106072c4f9850f0932027c15682b3153206a402b83890b4a1b5436385830b0a0b3c026c04d067d027e0e584991842169436786d50d9a236c36386e50b0616145a98b5103c60cfa041c9f30a1e0a4c41b80831315026e15681d8812f213c42a883d00e6020e08a801180222de2032c67901a9014e1498769012e033200bc05300ca005c42c8081192101960078017101e1ff441c86f710a2216439284990b8a210c2ad85bb125e26ec35885230a42236c1ff80cb0805017e11a87e8802f003c00b88010b4a1b5433786cf11b6211c1a0808300be0ab402980650a720c0c4b684d909f205bc65d405f802e003c40085a50d9e236c36a866f108e0d0402f83030107027c3b2405f802e003c40988551002169436788db0daa19bc0298065108e0d0457585390db2183c32687ed0e5a25b426c811509f204e40fb87bf01561d340518963156a1f5c132806b00be0b4a032c017001e20f440988551002169436a88910cde1b3c4868847125e0d04082405f82260a1200ec1c510261cb411182090289005e02980170fb2026c3f0800f0fb61f9c2d286cf11b6243400e402980521da200bc05300be005c15885a501021f0c03287cc80bf005c02f82b305620ab42d286cf0daa1b3446d86c71122178c07280830f961bfc08087c281071b3445e86d511221b1c367864d11b62434007849901061c1c3fa87f7118e07643d5803114ee084c07b40838d9e243446d86d51122020c00ec4990b8a16ec00e410186260402083c209050a0b8c2c2410191c6088c10480f185c61c22072c00f01ca1fba00bc053002e026e04080e0802f026c00b85a50daa2244041401780a6017c04d80f1093217142d286cf0daa1b3436c890d11b61b1c372860f0b7a16ec1098017026200743838b5301ee03045a78701046e1da43d540f78e120a1429180f382aa161a00ec2130626227c4ad8b9304461154291801d03c903c600787ef0b4a1b5444880e5925e2022070c5bd002d035617180bf87c20a142c4409b80be156c419805300be003c05f800f0ac615842aa82bd0136090c10485a50db2183c36788db121a03445a782e313221f0c069c97105e1026e2dd809a817f156c40440bb8e020ad204dc89700de05640a9800903160b143a5406f8262097c09081251792015c12a80b10d7d017e583800f00a6017c15682b3048628142d486cd117a01bc040c5bb00d501be3fd880d093220dc189880d0b8a2c2402585bb0446079c349845507122f2404d805680bf003c029805f0dce01aa02fc2430ff6203427d85c50b4a20dc36786d90626243446d860f00bd01ae29c812d026201640e981211791017e44f8223106e1fec3908b930dba09cc5b8828880b304c42ef4053985a2b4c2d286d5112205aa028c051045d00a63a68b55002704ec314401185b60274501400f801e3244008800f10b202fc616800f801e1fb40298594801f004c02c85431382014c02f801300b2003c00880310b561b3c014864d0fae321c4b184ed022a12bc63a4029801e004402980310b561b3445e80290b7a024a029c01300b2150c4e08053001e00c41488053001e00440188831104e1fcc2d686cd117a114a029c05f002601642a1800f002200c40b1806b0bbe09945e4832d082602243308115042e014a02fc00f0f7e19fc00787bf0b76020202cc011002617dc2b3854f18e9007e13b82e28027004c02c883d001e02ac3df87d70fda004408786cf0c9a216402e86d90c1e1b5c34f80490afa321c0ab88310b86099c39683fb0b8a03f45268271003e07b4157848306a9016602c80130e9d01662dd800f002200c42d586d90c1e1b5c34f86cf0c9a004c1fd85c50052168446788d30b7a1f043e580c900ba03f400f40298b7a2a12009c00f002201bc055883d021e1b6430786d70d3e1b3445e86cf0c9a01242be88310fda1cb442c87bf00260d3402c847d108e) (ReplayFast.packedGroup 6 0x1b1c53786cf11b623b436c860f0dae1a7c32688490192179414284ba8053121c1eb82d08033169436788db11da1b5c34f85630ac217840148523003100a62d286cf11b623b42f085e30b4a1b6430786d70d3e1b3c48685630ac2084c4c38b710206160200fc9ef02d2057c49f892280371c2c2d284850d9e1b5436b86d91206179c486864d0d8e1a7c30782d100da0acc53783d700621eb410a85790192075a00cc5210afe005e08184a28023004442580030b720122008cc75000601242dd80030bee004400acbc7043a05a44794011800617dc00b816902be2f242ec8057179200540018049001e171428781a9002200c42d586cd04b6006437282ad150630a42f3401980362392008c0570366003c0084017802a000c2fb8049001e171400b87690bba099461d80310b5623943c786cf11b6006c4708a7d0031005e00a80030092003c2e2850f13e6005c4728c3b00370124018878f0b561b5c48486d50cde1b1c367864d11b624340418157003e0d34026801b04f5007e35e8699072e03ac51b8a7d05360fd200bc003052600ca00ac003003e0122001c003002e2162001c017000615743df80ab001e204c3f685ab0d9e193400a87d7003b099c2cf4017802e000a00cc08f05ba198200bca1d01c1005650e8003802a005c00c801d192200c40f584ef05fa04e41fb80df081a23cc001401d8032005400b801d0a7201ac0298238803b00641188015003a1fa442c8029046a1eea014c293043e02542dd8050803b006400a80310c2607aa00cc01910b2038400c8859002a02046168019802a005c1a68499001e00fc39687ed102621542d586cf0daa1b3436c864d0d8e22f430780190fae00a4423801d118a00ec3d281e9008a013c4c78a59023603345c683e1055e02d201dc4ef007612bc3df811512c101162af85ab0d9a22f446286d90c1e1b5430586c70d9e236c0f4804f041219e402c804504d202fc16c819f014101660e88065017a275a00ec5390fae16ac36a86c70d9e193446d872d093217140988059003a099449f87bf14ee083408a84af12da13bc18187a507fe298c07380bd16a2275a014cc750033003c01f88130b561b3445e86d50d8e1b3c32688db10aa1fb400a84c3002e0d3424c85c500be018427d85390052211c00c87bf118a155403587a503d2263c52c811b07c219ec317811f0a5d01ae29c84ef13ee0d42030c81300ce017e2d586cd117a1b5444886c70d9e193446d88550e5a0d3424c806b109e098c4238885118e145c02f81e90f4a184c3df806100ca01d428a828480cb2d440aa405f8b561b6430786d50d8e1b3c46d811b0b0e03341f08b4f0cf20704104403f81c2005404080e111ca16ec00a801f01d6130c2e281cb0b561b3c36a88db0c9a1b1c44885b90e3a20fc09e803f0f1e29dc384850f017a01640f08265019500fe149802907ee0b9200fc00f183d00761f583290119006629c88970a0e1d340cc86a31569005600f88590fda090c00f88590b4a1b3445e86d5112200544638846802b007c41e8015003a1f5c42c800f10aa204c2d286d90c1e1b5c48486d50d8e1b3c46d87ed002e2164396834d093200fc5a7804f055e07a4105861700322a4a01fc0f70a421c2200ec7d710b2003c42a88130b4a1b6430786cd117a1b5436386cf121a1fb43968017069a12640e188470abe00743d281e9007e013e13582d90186031c474403f8412028c0228064803b1f5c0ab8499108e157c42c88130b4a1b3445e81c30db2183c36b89090daa1b1c36788db121a1cb41a682f50416082430b804f0032007418a8a9300c9005600f87ed10b2090c128801f10b2003c41e88551026169436c860f0d9a22f436a88910d8e1b3c46d890d0fda1cb400a801700de211c05988c7007e017c3d281470121017e42c88130b4a1b5436386cf121a00fc36688bd1122231c12886d90c1e236c396834d0932017c3df809103c62df413b80cc81230ae45a780a280df094442c88130b4a1b6430786cd117a1b5436386cf11b61cb41a684990386211c2af80910f7e01bc10c820905722d3c03240918abe216440985a50d9a22f40e186cf0c9a236c486872d0af20184051405f85260244460401f803e0382027cb4f05c6034a00fc017003e20e404f8097009e1ba437586ed0d8e183c060805f0f75030639286b310861fa43dd813d10a21a9c2bc864f001e203c1a68499018229dc05140c18566078c06285850a460332027c7bb001e203c41c88510fd2005400b82351086013c24683451379013e3928843069a1264068865d0d621b0c489804f0566078c5be80c504ea0332027c5bb069a126410480d50bce0ab450280c10d5a194c53b82e3131e161402782028183082433c8131069a12642bc80a3008603041f0870100ae161c1f58121075e07a418182030212132a06ac2090bca035403280f1008a1a1c45080a281ab29dc46e8b4e81a32434326857914ee028c0f180cd0d8a1acc3b0828b062a148426340cd823603ca051c2150412075c1718970813f007c03fc8510ab6210a00fc251002a126400785c5003e1c0c3ed87e70fc21694367890d11b619342dd806f00621ea42bc800b00c2084c08e80e702b5007e00a84fb0b8a027c051801f012e01fc38a87b3006216ac36786d511b6193436388911066018409e8709017a078413a80cb833e)) (q (ReplayFast.packedGroup 6 0xabc41e85a50dae1a7c36a88910d9e243442384fb0afa171423d8049086e05a40af8057032a003427183b904ae082400b862f0cf2010c07d852d12b6029a006c3bd00190066409883d0b4a1b6430786d70d3e1b3c48680410fae00dc192801909aa20f4396853309f615f42e286f10712048414484c7060624541d94019907a169436c860f108e0c9402087d7006e081c36a88910d9e236c396853309f615f42e2847b003202cc27183b90092005c0a381490051006623d85a50db2183c00c8437003606fc4e6401b877a013200ac011000a010427d857d0006003c2e280150562009c65c82b30dfe1f1402780310f4e16ac36786d70f9a243446d864d0d3e29f424285e30426017447b81d7051200b400d404f80820ac43e28243056201043e685a50daa22441598533150a178c271804b008b1bc40248121008a15cc0778046808b0114378404b8b4a1b5c34f894f086e25dc00b40498a660062022c1210a09005e21b816902be0c1402640158022001402084fb0afa011400a8049006216f42d286d90c1e1b3c48685c50f961e9c37f8325062e084c00b40498092011400a8011000a000c12180410b8a16ac2de804a809b08242d580870cea0742025c6d90c1e1b5c34f86cd0dca1b3c48682070f961bfc1928213150a113c2f3894f0ad609b40da40498022001402086f480330064378404580220014020800f0d11010629980550082057c02d40418dde2f2412e8261058e06140048057024e05a4140403f803205b401dc16900ad00a651b8028806f03ec13582d48053036c144898a803718f401f401785120582009c44503fd0016616801300ce0012009c5bb000b31d41288003002620a4007880b0fca213c38e8011000a150c242883f002e00c43db85ab1326146436786cd068a0d0432686e50ff2113c00d82150f3a189408f817b021608ca00bc3cd0ed1004e63a85b9002e211c00188310fda1cb40088005002600c43df85ab0d9e1b5436686d711b6193444888bd0d3e29f437c802912ae200400d87a51812085408f824f03ae0e4c025401b89d6150c4f0801b0a56059424a871107d20f0c2ce804703f207ca014c5ab0d9a22f437c86cf0c9a1b54448872d08f6006c3d28c09042a047c1278944802700442a186130ed205d421b816902be23a40098056803f07cc2ef401b8a8605da00bc00f1945001661685a5001e005c0018831107a213c3f68011000a006c3df884710261b3c486872d0dae1a7c4a7851b0eea1b3445e857d12ae1be412689688037003c00b80031062036463a801b0fd9001636b89090d9e193446d800f002e204c0018831107a213c3f6872d003e1e3c002873704f5007e00188310fda003c12185c1040e1b3c4868813107a211c28d86d90c1e1b5444888db0e5a171407e86fb003e09b40eb81a1044d007e36c860f0d9e243428e826e800b023c002401b902620f436788db146e1cb410386d90c1e1b3c46d85c504a207641568b4f01fa076c5b440179906218461d80030d9a1b9400b800f183e006c2dc883f089e1b5c34f894f117a1b3c32688db0df228dc00f87b700ba18fa00fc00f0006005c36786cd0dca1b5c34f801b183e31d42dc883f089e22f446d8a37129e1b64307801f0136179a00fc83f0bc6022c37c83250c7d006e2dc8828802f121400ac00311a50046001800f009217dc00880150fd220b440780170a7201c446485d70f76006c14a81fc80370054648401982be0a3a00bc015108620e400b800f101e2144001882d0fd21c9400885f700922b542dd89bd003e0d0c1a287bb0a3201043428a370d4e15e4359828a802f000c024807f002b000c2fb8049002e00642dd80150b29006600185f70022005c00c8555001e01c401885ad0d9e236c29c85d7086e232407182650092234c2dd85bd002a1a243e886ff0f4e0a9c53e8195034e06c4379807d0af603d40dc8a2b1695006629c85d71192038c2838505034e222402b40178022000c2fb8049001e171400b87030fb61f7c3f387e113861f8c2d285bb0d9e1b54366801f121a193444886e500621ea448980190b7a179c00581c1057e04740918b8280331694367890d0af21b5444889130d8e193446d84870b7a002c53e811d014600dc0dd89b2802f004427d80030bee012400785c5007600c42d686cf0daa1b34481890d11b61b1c37284cd11a6006400b801b005220cc3d98a7d008a179c168844f009a0f5c10a8a2b050a03fc13a88ea808b16b436788db0c9a29f436c860f0daa1b1c24385e516e601140f1833302360782022c215008a093c56283fe809b11141ee8b4a808b168c142819b04ea045a014c00f00060124008803b0062234c2fb8019002e006c2d686cd0dca00a200dc0310b5a1b34372801b100d005e46985ad0d9e243426688371082005c3dc403f9672052a00bc80d0b5a1b3437286d511223104227813d002d00660078003009200ec01888d3155a00fc2ad8019106500fe01d800300922a5c0078aad0062234c2d686cf121a133441b88410ad615b400bc5ad0dae1a7c36688bd0d9e193446d890d1882255c4a78a371782093400b403b800617dc008801f0b760122019c5390a0e14143958c9312d900a600880030bee01242d285bb1206007c01880290b4a1b543638a6f0d9e236c47686d70d3e00cc2f3894f0566041a019c5a50daa) (ReplayFast.packedGroup 6 0x7000600042f5800f18ea000c000800500ee061a002c001000617ac0024001800221640008c4f000216ec00a874e800b07342a5863303e62502000c003001a001442a883100120a7400084c30016204c00887a50b4a1b3c36a88db0d8e22442738063011204ec15581f3156a1d944278263108e26bc17c8b4105822b5c06b40118002000c03d80088017000419a80088003000c004829d001a001442a883d09ce022400588130b4a1b3c46d80010a1e2d542ef400b8006018c08a84e7053a0264039884f0e0222dc43682e9034a06ac37980ce8013001400680110012321c0148009000a00343df823b0b5a1b3c46d883100162954409400b801200140068c87003e1cac008802300cd0026002800d0022006400580130012007463a401380262b4a005c00b002e2b4a00cc005001a20c43df80110032200400b8a571025005e00b80a48033001400683bb1061004600680050f7e256436788db0022204c326823d10aa20f4396801900010046006800510aa20f4008884f0a220002008c0050f7e08f40068831107a2154001801b190e00840b180110002143c2ef81a3064e1c5a008c1630842004200dc01b000500863df89590dae1a7c36688bd0daa224436386cf0c9a243411e872d02ae03a401288471782231c1a1827c8033023c0108b3c802714e4009802f000614e455a8717053e0a8409080bb181607ec38882ee802714e4001801303e6057c013400b82c6000c00b8ab50e2e0cb40908742800b002c001800500320a74031813b005607cc55a80ea805700140058003003201ec3cf824509ce0224006882b01ba0cd44064019800a002c00685bb00322c1c014c0090059006600280290b76002c00e80ea800b002c00680030056001403d84e700c6091c04e8133027616ec0f9804702da0f0c63882a904550016006800b000a16ec00c8c730013000c32d801f016202dc4798c2b03e6059c0be8181001202e41a48a0e803316ec00c8005001631d4016c0030cb6007c058872b11e613e426d40198b7600140e5800d0b4a006436a4005801a00ac00585390b76005400e8005153a28042d587a70f92023c36786d50dae236c3638909005a00c45668ab48063000c132871706520c02016c7910f4e023c37f84fb0986171401987c30aaa06741ef8983058203e40cd81e0803b0054001824b005a13bc257813703e60072016c5390006073401a802d156a00be0f9816902be07dc649832f0a0a302c0fd83cb121e00ba016c0030e2e0a7c17382ed0242073c1f281728057002c19a8029801600342dd802b02c6000c0fa865a8047000c4b6832b0045009e1618127032500761438ab4802f14e400185910045002e00580eb001616f400e87d08017005c005800300c6009c346801f18e9009e00b800d005900663638028802f000c00580630032005c346801f0079005e00580190006018c0958017007900662de80030016018c08a84e701120a7400c868d003e262c28785bb0bbe058c0af81970f89007e00182bb16b100660018063022a0a744a585bb1316143c00f401780060aec03480188017003400b800b104a1ecc403808f047a03742de87cb002a30ea005c00d0b4a1b3c486864d004e00c40028a9d001500c60068027005b169436a86c7039616ec014cc750006092c14682bb0cb60bcc05882eb0252015c0ee815f12e61612013c00d002e169436788db121a000c16585c511a6133400e85bd045a1e9c3e2895d0af20a0a00ec5bb0029005e00e80171875006e32d8ab90035005e2dd801700550076015800d0006196c55c82f30036009c0028b890039009e00680030cb62ae400d82f30b5a1b54363801d0b5a1b3c326890d04a2002a00ec00305760a34125812905d6072c43681dd140e30aa00dc0030cb60aec14686b5140a21b445b841300460c74056400b923a000c16585c50b721e3c62a800a8033000c4358a05013a043200bc16300250056009800302d2057c3808057030a0b5a009c003051a177c45b8281024e14040ea8b588023102c2078ad1036d003600185490006072400185ed002220f4427800d0f7e256442a80030d9e24342e089b50fae01e43d2400d8b7e0032008c0030bda000c2de85b90f9e003e15d8038801b000c0988346800b09140424003801e000c0028011001a1fa44168859101e21f43dd400d8022000c002800f001a00c42d586cf11b6204c4188a550f7d00460028ba7001a1fb41218005001a0c3c0078003001a0014409883101ba022421c8293044209240c4400d8b76001600280110006003c0068041002a005c54e80130fa5005e020853309da27841f784af09b215141f28137063e03b40938169015e177c01f863701521252009c00f002200140068041002a000c01885ab0dae1a7c36688bd0dca1b3c32688db0fae1f043e487a7150a1f3422787c514fa1f3437f809300261be42758215095e075c08a8b44802b14cc038811909d61d240908c930de21b4401d400d801a2164008800500821d3a006c00d002200140208240801b00440028041001e005440987d70b4a1b3c326800d003a1efa006c003002a20c40078813000a20f42d286d70d3e1b54448801100821f5c423824300320abc006894f003610dc0258017093e0edc271401b8a660112006c0410fae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  intro h11 h12 h43 h44 h52 h58 h59 h61 h64 h91 h122 h123 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R Z4112 u127 127),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,Z1213,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3321⟩,⟨(R u71 (R u70 Z344 70) 71),Z1502,Z2385,Z3696⟩,⟨Z781,(R (R Z1687 u105 105) u113 113),Z2736,Z3912⟩,⟨Z1035,Z1895,Z2869,Z4008⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4138,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z1318 u89 89) u122 122),(R (R (R Z2274 u76 76) u107 107) u124 124),Z3376⟩,⟨(R u12 (R u11 Z532 11) 12),Z1523,(R (R Z2458 u44 44) u64 64),Z3763⟩,⟨Z858,Z1724,Z2765,Z3931⟩,⟨(R u6 Z1077 6),(R u70 Z1941 70),Z2910,(R Z4045 u124 124)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4154 u115 115),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1393,Z2334,Z3505⟩,⟨Z633,(R u91 Z1565 91),Z2487,Z3825⟩,⟨Z896,(R u43 Z1754 43),Z2788,Z3962⟩,⟨(R u7 Z1127 7),(R u71 Z1997 71),(R u61 (R u57 Z3123 57) 61),Z4077⟩⟩,⟨⟨(R u71 Z302 71),(R (R Z1479 u89 89) u125 125),Z2360,Z3619⟩,⟨(R u70 Z677 70),Z1620,(R Z2593 u122 122),Z3875⟩,⟨(R Z973 u52 52),Z1842,Z2814,Z3990⟩,⟨Z1170,Z2033,(R u61 Z3225 61),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4117 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1280,Z2161,Z3333⟩,⟨Z421,Z1509,(R u43 Z2393 43),Z3713⟩,⟨(R u1 Z795 1),Z1698,(R Z2750 u125 125),Z3916⟩,⟨Z1043,Z1905,(R (R Z2885 u52 52) u64 64),Z4012⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4142,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u123 (R u91 Z1355 91) 123),Z2311,Z3384⟩,⟨Z607,Z1531,Z2466,Z3780⟩,⟨Z872,Z1731,Z2771,Z3935⟩,⟨(R u70 Z1093 70),(R u70 Z1949 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4050⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4158,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u91 Z1403 91),Z2342,Z3546⟩,⟨(R u6 Z650 6),(R Z1584 u127 127),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3830⟩,⟨Z911,Z1773,Z2793,Z3970⟩,⟨(R u71 Z1142 71),(R u71 Z2003 71),(R u61 Z3167 61),Z4082⟩⟩,⟨⟨(R u71 Z310 71),Z1483,Z2365,Z3641⟩,⟨(R u71 Z720 71),Z1629,(R (R Z2620 u49 49) u59 59),Z3883⟩,⟨Z981,Z1850,Z2819,Z3994⟩,⟨Z1181,Z2043,Z3304,(R Z4099 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4121,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1293 u25 25) u58 58),(R (R Z2167 u105 105) u122 122),Z3341⟩,⟨Z440,Z1513,Z2410,Z3745⟩,⟨(R u65 Z830 65),Z1705,Z2754,Z3922⟩,⟨(R Z1053 u69 69),(R u6 Z1921 6),Z2897,Z4034⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4146 u127 127),(R Z164 u3 3),(R Z164 u3 3)⟩,Z1375,(R Z2326 u125 125),Z3390⟩,⟨Z616,Z1538,Z2471,Z3786⟩,⟨Z878,Z1742,Z2780,Z3941⟩,⟨(R u70 Z1100 70),Z1958,(R u61 (R u57 Z3106 57) 61),Z4055⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4162 u124 124),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1428,Z2351,Z3569⟩,⟨(R u70 Z661 70),Z1595,Z2579,Z3860⟩,⟨(R u91 Z929 91),(R (R Z1820 u44 44) u52 52),Z2802,(R Z3978 u127 127)⟩,⟨(R u71 Z1150 71),Z2013,Z3199,Z4086⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1487,Z2369,Z3658⟩,⟨(R u71 Z732 71),Z1637,Z2692,Z3900⟩,⟨Z995,Z1879,Z2835,Z4000⟩,⟨Z1191,Z2054,(R (R Z3311 u124 124) u127 127),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4134 u115 115),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1309,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3359⟩,⟨Z466,Z1518,Z2435,Z3756⟩,⟨Z849,Z1716,Z2758,(R Z3927 u115 115)⟩,⟨(R u6 Z1071 6),Z1926,Z2905,Z4040⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4150 u124 124),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u12 Z1389 12),Z2330,Z3488⟩,⟨Z625,(R (R Z1560 u15 15) u27 27),Z2483,Z3811⟩,⟨Z886,Z1746,Z2784,Z3952⟩,⟨Z1110,(R u7 Z1976 7),(R u61 (R u57 Z3116 57) 61),Z4059⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z4166 u124 124) u127 127),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1468,Z2356,Z3611⟩,⟨(R u70 Z670 70),(R Z1613 u64 64),(R (R Z2588 u113 113) u122 122),Z3864⟩,⟨Z952,Z1828,Z2808,Z3984⟩,⟨(R u71 Z1156 71),Z2022,(R (R Z3206 u122 122) u125 125),Z4090⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1494,Z2381,Z3689⟩,⟨(R u12 Z752 12),(R u1 Z1644 1),(R (R Z2698 u115 115) u124 124),Z3906⟩,⟨Z1003,Z1886,(R Z2856 u127 127),(R Z4004 u115 115)⟩,⟨Z1202,Z2063,Z3317,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4114,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1214,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3327⟩,⟨(R u71 (R u70 Z345 70) 71),Z1505,(R u43 Z2387 43),Z3708⟩,⟨(R Z786 u76 76),Z1693,Z2742,Z3913⟩,⟨Z1037,(R Z1900 u69 69),(R (R Z2880 u52 52) u64 64),(R Z4009 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4139 u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R Z1319 u89 89) u122 122),Z2276,Z3378⟩,⟨(R u12 Z538 12),Z1525,(R (R Z2460 u44 44) u64 64),Z3775⟩,⟨Z860,Z1725,Z2766,Z3932⟩,⟨(R u70 Z1086 70),(R u70 Z1944 70),Z2911,Z4046⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z4155 u115 115) u124 124),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u12 Z1394 12),Z2336,Z3512⟩,⟨(R u6 Z644 6),(R u91 Z1566 91),Z2541,Z3827⟩,⟨Z898,(R u43 Z1760 43),Z2790,Z3964⟩,⟨(R u7 Z1129 7),(R u71 Z1999 71),(R u61 (R u57 Z3124 57) 61),Z4078⟩⟩,⟨⟨(R u71 Z303 71),(R (R Z1480 u89 89) u125 125),Z2361,Z3629⟩,⟨(R u70 Z679 70),Z1623,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3876⟩,⟨(R Z975 u52 52),Z1846,Z2815,Z3991⟩,⟨Z1172,Z2034,(R u61 Z3226 61),(R Z4096 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4118,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1286,(R (R Z2164 u105 105) u122 122),Z3335⟩,⟨(R u12 Z433 12),Z1510,(R u43 Z2394 43),Z3716⟩,⟨(R (R Z814 u25 25) u49 49),Z1699,(R (R Z2751 u113 113) u125 125),Z3917⟩,⟨Z1045,(R u6 Z1915 6),Z2890,(R Z4013 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4143,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u123 (R u91 Z1357 91) 123),Z2317,Z3385⟩,⟨Z610,Z1533,Z2467,Z3782⟩,⟨Z873,Z1733,Z2776,Z3936⟩,⟨(R u70 Z1095 70),(R u70 Z1950 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4051⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4159 u124 124),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u91 Z1406 91),Z2343,Z3550⟩,⟨(R u6 Z651 6),Z1587,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3854⟩,⟨(R (R Z919 u3 3) u27 27),(R (R Z1798 u107 107) u115 115),Z2794,Z3972⟩,⟨(R u71 Z1144 71),(R u71 Z2004 71),(R u61 Z3168 61),Z4083⟩⟩,⟨⟨(R u71 Z311 71),Z1484,Z2366,Z3642⟩,⟨(R u71 Z721 71),Z1634,Z2685,Z3884⟩,⟨Z984,Z1851,Z2823,Z3997⟩,⟨Z1184,Z2048,Z3305,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4122 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1295 u58 58),(R (R Z2168 u105 105) u122 122),Z3351⟩,⟨Z453,Z1514,Z2412,Z3746⟩,⟨(R (R Z840 u89 89) u113 113),Z1707,Z2755,Z3924⟩,⟨(R Z1054 u69 69),(R u6 Z1923 6),Z2899,Z4035⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4147 u115 115),(R Z188 u76 76),(R Z188 u76 76)⟩,Z1386,(R (R Z2327 u105 105) u125 125),Z3437⟩,⟨Z618,Z1543,Z2478,Z3787⟩,⟨Z880,Z1743,Z2781,Z3942⟩,⟨(R u70 Z1102 70),(R u7 Z1965 7),(R u61 (R u57 Z3110 57) 61),Z4056⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4163,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1456,Z2352,Z3570⟩,⟨(R u70 Z664 70),(R Z1609 u64 64),Z2580,Z3861⟩,⟨(R u91 Z935 91),(R (R Z1823 u44 44) u52 52),Z2805,Z3981⟩,⟨(R u71 Z1152 71),Z2016,Z3200,(R Z4087 u124 124)⟩⟩,⟨⟨Z315,Z1488,Z2371,Z3663⟩,⟨(R Z735 u75 75),Z1638,(R (R Z2694 u115 115) u124 124),Z3901⟩,⟨Z998,Z1880,Z2836,Z4001⟩,⟨Z1196,Z2059,(R (R Z3312 u124 124) u127 127),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4135,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1312,Z2260,Z3372⟩,⟨(R Z468 u76 76),Z1519,Z2437,Z3759⟩,⟨Z852,Z1720,Z2759,(R Z3928 u115 115)⟩,⟨(R u6 Z1073 6),(R u70 Z1935 70),Z2906,(R Z4042 u115 115)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4151,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1390,Z2331,Z3491⟩,⟨(R Z627 u69 69),(R u91 Z1561 91),Z2484,Z3816⟩,⟨Z889,(R u43 Z1748 43),Z2785,Z3954⟩,⟨(R u7 Z1116 7),(R u7 Z1977 7),(R u61 (R u57 Z3117 57) 61),(R Z4060 u124 124)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4167 u127 127),(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1476 u89 89) u125 125),Z2357,Z3613⟩,⟨(R u70 Z673 70),Z1615,(R (R Z2589 u113 113) u122 122),Z3866⟩,⟨Z954,Z1837,Z2811,Z3987⟩,⟨Z1158,Z2023,(R (R Z3207 u122 122) u125 125),Z4091⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1497,Z2382,Z3690⟩,⟨Z755,(R (R Z1661 u41 41) u49 49),Z2700,Z3907⟩,⟨(R Z1028 u5 5),Z1889,(R (R Z2857 u115 115) u127 127),Z4005⟩,⟨Z1204,Z2117,Z3318,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4115,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1215,(R (R Z2143 u44 44) u58 58),Z3328⟩,⟨(R u65 Z399 65),Z1506,(R u43 Z2388 43),Z3710⟩,⟨(R Z787 u76 76),Z1695,(R (R Z2747 u113 113) u125 125),Z3914⟩,⟨Z1039,(R Z1901 u69 69),(R (R Z2881 u52 52) u64 64),(R Z4010 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4140,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z1320 u89 89) u122 122),Z2304,Z3380⟩,⟨(R (R u12 Z553 12) u44 44),Z1526,(R (R Z2461 u44 44) u64 64),Z3776⟩,⟨Z863,Z1727,Z2768,(R Z3933 u124 124)⟩,⟨(R u70 Z1089 70),(R u70 Z1946 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z4047 u127 127)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4156 u115 115),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u12 Z1395 12),Z2340,Z3519⟩,⟨(R u6 Z647 6),(R u91 Z1571 91),Z2560,Z3828⟩,⟨Z902,(R u43 Z1763 43),Z2791,Z3966⟩,⟨(R u7 Z1130 7),(R u71 Z2000 71),Z3158,Z4079⟩⟩,⟨⟨(R u71 Z308 71),Z1481,Z2362,Z3632⟩,⟨Z682,Z1626,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3880⟩,⟨(R Z976 u52 52),Z1847,Z2817,Z3992⟩,⟨Z1174,Z2038,(R u61 Z3227 61),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4119,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1291 u25 25) u58 58),(R Z2165 u105 105),Z3337⟩,⟨(R u12 Z434 12),Z1511,(R u43 Z2399 43),Z3719⟩,⟨(R u65 Z821 65),Z1701,(R (R Z2752 u113 113) u125 125),Z3918⟩,⟨Z1048,(R u6 Z1918 6),Z2892,(R Z4014 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4144 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u123 (R u91 Z1366 91) 123),(R (R Z2323 u105 105) u125 125),Z3386⟩,⟨Z612,Z1534,Z2469,Z3783⟩,⟨Z875,Z1736,Z2777,(R Z3937 u127 127)⟩,⟨(R u70 Z1097 70),(R u70 Z1951 70),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z4052⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4160,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1412,Z2345,Z3564⟩,⟨(R u6 Z653 6),Z1589,(R (R Z2566 u49 49) u58 58),Z3858⟩,⟨Z925,Z1799,Z2796,(R Z3974 u124 124)⟩,⟨(R u71 Z1146 71),Z2005,(R (R Z3184 u58 58) u64 64),(R Z4084 u115 115)⟩⟩,⟨⟨(R u71 Z312 71),Z1485,Z2367,Z3645⟩,⟨(R u71 Z726 71),Z1635,Z2686,Z3886⟩,⟨Z990,(R Z1876 u5 5),Z2824,Z3998⟩,⟨Z1186,Z2049,Z3306,(R Z4101 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4132,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1306,(R Z2169 u122 122),Z3352⟩,⟨Z454,Z1516,(R (R Z2433 u107 107) u127 127),Z3749⟩,⟨Z845,Z1710,Z2756,Z3925⟩,⟨Z1057,(R u6 Z1924 6),Z2902,Z4037⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4148,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u12 Z1387 12),(R (R Z2328 u105 105) u125 125),Z3456⟩,⟨Z619,(R (R Z1555 u15 15) u27 27),Z2480,Z3789⟩,⟨Z882,Z1744,Z2782,Z3946⟩,⟨(R u70 Z1103 70),(R u7 Z1967 7),(R u61 (R u57 Z3111 57) 61),(R Z4057 u115 115)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4164 u127 127),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1457,Z2353,Z3602⟩,⟨(R u70 Z667 70),(R Z1610 u64 64),Z2583,Z3862⟩,⟨(R Z947 u115 115),(R (R Z1824 u44 44) u52 52),Z2806,Z3982⟩,⟨(R u71 Z1153 71),Z2017,Z3204,Z4088⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1492,Z2372,Z3665⟩,⟨Z739,Z1639,(R (R Z2695 u115 115) u124 124),Z3902⟩,⟨Z1001,Z1881,(R (R Z2853 u115 115) u127 127),Z4002⟩,⟨Z1198,Z2060,(R (R Z3313 u124 124) u127 127),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4136,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1316 u89 89),(R (R (R Z2272 u76 76) u107 107) u124 124),Z3373⟩,⟨(R Z469 u76 76),Z1520,Z2444,Z3760⟩,⟨Z854,Z1721,Z2760,Z3929⟩,⟨(R u6 Z1074 6),(R u70 Z1938 70),Z2908,Z4043⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z4152 u127 127),(R u6 Z258 6),(R u6 Z258 6)⟩,(R u12 Z1391 12),Z2332,Z3500⟩,⟨(R Z628 u69 69),Z1562,Z2485,Z3817⟩,⟨Z892,(R u43 Z1751 43),Z2786,Z3956⟩,⟨(R u7 Z1118 7),(R u7 Z1978 7),(R u61 (R u57 Z3118 57) 61),Z4061⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R Z1477 u89 89) u125 125),Z2358,Z3615⟩,⟨(R u70 Z674 70),Z1617,(R (R Z2591 u113 113) u122 122),Z3868⟩,⟨Z957,Z1839,Z2812,Z3988⟩,⟨Z1163,Z2025,(R Z3208 u125 125),Z4093⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1499,(R u43 Z2383 43),Z3691⟩,⟨(R u12 Z758 12),(R u65 Z1670 65),Z2703,Z3908⟩,⟨Z1032,Z1890,Z2859,Z4006⟩,⟨Z1207,Z2135,Z3319,(R Z4110 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4116,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1269,Z2158,Z3331⟩,⟨(R (R (R Z417 u75 75) u89 89) u105 105),Z1508,Z2390,Z3712⟩,⟨Z792,Z1696,(R (R Z2748 u113 113) u125 125),Z3915⟩,⟨Z1041,(R Z1904 u69 69),(R (R Z2884 u52 52) u64 64),Z4011⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4141 u115 115),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1321 u122 122),Z2306,Z3382⟩,⟨Z580,Z1528,Z2464,Z3778⟩,⟨Z866,Z1730,Z2770,(R Z3934 u124 124)⟩,⟨(R u70 Z1091 70),(R u70 Z1947 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4049⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z4157 u115 115) u127 127),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u91 Z1402 91),Z2341,Z3545⟩,⟨(R u6 Z648 6),(R u91 Z1572 91),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3829⟩,⟨Z905,(R Z1769 u3 3),Z2792,(R Z3968 u115 115)⟩,⟨(R u71 Z1139 71),(R u71 Z2002 71),(R u61 Z3166 61),Z4081⟩⟩,⟨⟨(R u71 Z309 71),Z1482,Z2363,Z3635⟩,⟨(R u71 Z714 71),Z1628,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3881⟩,⟨(R Z977 u52 52),Z1848,Z2818,Z3993⟩,⟨Z1178,Z2042,(R (R Z3236 u59 59) u64 64),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4120 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1292 u25 25) u58 58),(R (R Z2166 u105 105) u122 122),Z3339⟩,⟨(R u12 Z437 12),Z1512,(R Z2406 u15 15),Z3721⟩,⟨(R u65 Z824 65),Z1704,Z2753,Z3921⟩,⟨(R Z1051 u69 69),(R u6 Z1920 6),Z2896,Z4032⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4145,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u91 (R (R Z1369 u75 75) u89 89) 91),(R (R Z2325 u105 105) u125 125),Z3388⟩,⟨Z613,Z1536,Z2470,Z3784⟩,⟨Z876,Z1741,Z2778,(R Z3938 u127 127)⟩,⟨(R u70 Z1099 70),Z1952,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4054⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4161 u127 127),(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R Z1427 u76 76) u124 124),Z2348,Z3566⟩,⟨Z656,Z1592,(R (R Z2567 u52 52) u58 58),Z3859⟩,⟨(R u91 Z926 91),Z1812,Z2797,Z3976⟩,⟨(R u71 Z1148 71),Z2011,Z3198,Z4085⟩⟩,⟨⟨(R u71 Z313 71),Z1486,Z2368,Z3656⟩,⟨(R u71 Z727 71),Z1636,Z2689,Z3896⟩,⟨Z992,(R Z1878 u5 5),Z2830,Z3999⟩,⟨Z1190,Z2051,Z3310,Z4102⟩⟩⟩,⟨⟨⟨⟨Z35,Z4133,Z35,Z35⟩,Z1307,(R u43 (R u11 Z2188 11) 43),Z3353⟩,⟨Z457,Z1517,(R (R Z2434 u107 107) u127 127),Z3750⟩,⟨Z847,Z1715,Z2757,Z3926⟩,⟨(R u6 Z1069 6),(R u6 Z1925 6),Z2903,Z4039⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4149,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1388,Z2329,Z3477⟩,⟨Z622,(R Z1558 u15 15),Z2482,Z3810⟩,⟨Z884,Z1745,Z2783,Z3948⟩,⟨Z1105,(R u7 Z1968 7),(R u61 (R u57 Z3112 57) 61),Z4058⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4165 u124 124),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1462,Z2354,Z3610⟩,⟨(R u70 Z668 70),(R Z1612 u64 64),Z2586,Z3863⟩,⟨Z951,(R (R Z1825 u44 44) u52 52),Z2807,Z3983⟩,⟨(R u71 Z1155 71),Z2019,(R (R Z3205 u122 122) u125 125),(R Z4089 u127 127)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1493,Z2374,Z3675⟩,⟨(R u12 Z751 12),Z1640,(R (R Z2697 u115 115) u124 124),Z3905⟩,⟨Z1002,Z1883,(R (R Z2854 u115 115) u127 127),(R Z4003 u115 115)⟩,⟨Z1200,Z2061,(R (R Z3315 u124 124) u127 127),(R Z4107 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4137 u124 124),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1317 u89 89) u122 122),(R (R (R Z2273 u76 76) u107 107) u124 124),Z3375⟩,⟨(R u12 (R u11 Z529 11) 12),Z1522,(R (R Z2456 u44 44) u64 64),Z3762⟩,⟨Z856,Z1722,Z2764,Z3930⟩,⟨(R u6 Z1076 6),(R u70 Z1940 70),Z2909,Z4044⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z4153 u115 115),(R u6 Z259 6),(R u6 Z259 6)⟩,(R u12 Z1392 12),Z2333,Z3501⟩,⟨(R Z632 u69 69),Z1563,Z2486,Z3823⟩,⟨Z894,Z1752,Z2787,Z3958⟩,⟨(R u7 Z1120 7),(R u71 Z1988 71),(R u61 (R u57 Z3122 57) 61),(R Z4062 u127 127)⟩⟩,⟨⟨(R u71 Z301 71),(R Z1478 u125 125),Z2359,Z3616⟩,⟨(R u70 Z676 70),Z1618,(R (R Z2592 u113 113) u122 122),Z3874⟩,⟨Z963,Z1841,Z2813,Z3989⟩,⟨Z1168,Z2028,(R (R Z3209 u122 122) u125 125),Z4094⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1500,Z2384,Z3692⟩,⟨Z775,(R u65 Z1673 65),Z2729,Z3911⟩,⟨Z1034,Z1892,Z2862,Z4007⟩,⟨Z1210,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3320,Z4111⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
