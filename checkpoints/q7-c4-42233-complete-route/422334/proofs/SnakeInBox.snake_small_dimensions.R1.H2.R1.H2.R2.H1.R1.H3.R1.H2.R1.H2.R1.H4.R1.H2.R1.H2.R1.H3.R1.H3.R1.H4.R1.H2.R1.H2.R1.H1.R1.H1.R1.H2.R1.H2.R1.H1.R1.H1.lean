import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s1835470 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3408231) (lf 286739) (lf 286739)) (lf 102816082649251) (lf 56630687899719) (lf 128658297077922)) (node (node (lf 47830836387863) (lf 138549740404776) (lf 47830836387863) (lf 47830836387863)) (lf 1080969475564863656) (lf 5436448843) (lf 7449960495)) (node (node (lf 85837127663781805736280084) (lf 1785946) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101716973658265) (lf 102762974726248130400632852) (lf 3195139)) (node (lf 99517413499043) (lf 4228341807) (lf 120960977551514) (lf 3506485))) (node (node (node (lf 147339658756124) (lf 3359091) (lf 147339658756124) (lf 147339658756124)) (lf 12684992683) (lf 1035941177416278210) (lf 132506789404873)) (node (node (lf 819742003801809042) (lf 116560447045686) (lf 819742003801809042) (lf 819742003801809042)) (lf 93091568025196665124454420) (lf 15906611405) (lf 62129454063665)) (node (lf 6375612447) (lf 104466222637226) (lf 12617996332616565440534) (lf 3293453)) (node (lf 96218610196643) (lf 860289795624386718) (lf 121510733455565) (lf 3408193))) (node (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (lf 7449468967) (lf 119310502125705) (lf 16040943819)) (node (node (lf 6789122479188201341064) (lf 131953878499386) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015777091735) (lf 16040714443) (lf 8389566517)) (node (lf 8191210140627843104918) (lf 35738221977629) (lf 48934106505241) (lf 3424537)) (node (lf 31339370061861) (lf 12953559217) (lf 778327) (lf 3162443))) (node (node (node (lf 10182981046451145187346) (lf 126454038577176) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 62125695688745) (lf 58829979639883) (lf 139104127639757)) (node (node (lf 120407194820755) (lf 128656283091016) (lf 120407194820755) (lf 120407194820755)) (lf 35737953542169) (lf 131955422773452) (lf 16980484285)) (node (lf 2885984291) (lf 106115557138589) (lf 977398781112287384) (lf 3227943)) (node (lf 8560118009301034123428) (lf 46734143692867) (lf 6376104017) (lf 3490135)))) (node (node (node (node (lf 1597587) (lf 3391851) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 12027664488512367419458) (lf 1612345848116068390)) (node (node (lf 10256632915856673923090) (lf 109963242962996) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3557187603) (lf 7315529805) (lf 132507192090799)) (node (node (lf 14832345243) (lf 138553095848026) (lf 14832345243) (lf 14832345243)) (lf 12953526425) (lf 119311307415701) (lf 3350935)) (node (lf 98967590576290) (lf 96111964126363120197550110) (lf 8389369947) (lf 3473719))) (node (node (node (lf 13691617436) (lf 3252619) (lf 13691617436) (lf 13691617436)) (lf 15906250925) (lf 44535120453701) (lf 128108608430249)) (node (node (lf 1253401) (lf 126456051843126) (lf 1253401) (lf 1253401)) (lf 103366442524836) (lf 5436465223) (lf 13577312605488242360368)) (node (lf 4228112407) (lf 104466155389082) (lf 122609976533143) (lf 3244303)) (node (lf 127005338443943) (lf 35738222010401) (lf 139103053766813) (lf 3547567))) (node (node (node (lf 10403094675) (lf 3506559) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 119310502109321) (lf 1941613)) (node (node (lf 7969822190145161560200) (lf 117660629778496) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104465954168982) (lf 8781650092566125297862) (lf 1777849)) (node (lf 35736342732825) (lf 68723570810925) (lf 5973286937) (lf 3195163)) (node (lf 89464347826477860678582280) (lf 4765294659) (lf 6376087639) (lf 3178833))) (node (node (node (lf 117108525670547) (lf 98967321215016) (lf 117108525670547) (lf 117108525670547)) (lf 62126769446957) (lf 12175328519692063703115) (lf 1080994218401956012)) (node (node (lf 981871590655615122) (lf 119860995244116) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107974313) (lf 5704933443) (lf 25636487262)) (node (lf 11208532131) (lf 9298023808194401632412) (lf 12765570287955625001034) (lf 3506473)) (node (lf 8560118009301034107016) (lf 117111478853827) (lf 6241853473) (lf 3391835)))) (node (node (node (node (lf 40134926082057) (lf 3342701) (lf 40134926082057) (lf 40134926082057)) (lf 7315234859) (lf 118210990497987) (lf 131407143297191)) (node (node (lf 118207768879251) (lf 1474612) (lf 118207768879251) (lf 118207768879251)) (lf 3959840787) (lf 14027432139) (lf 1080995317913796782)) (node (node (lf 12684861589) (lf 2064508) (lf 12684861589) (lf 12684861589)) (lf 34638576115739) (lf 118761551593620) (lf 3514795)) (node (lf 30239724216359) (lf 106115691372719) (lf 68725718605901) (lf 3391803))) (node (node (node (lf 1433759) (lf 3375485) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 99135754527523827993837576) (lf 1080992019110232232)) (node (node (lf 84628054252196339615170568) (lf 105565599039546) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 846777897163456660) (lf 7449731147) (lf 16175177961)) (node (lf 12819112095) (lf 35738222026781) (lf 999917878962077846) (lf 3195157)) (node (lf 127005875364007) (lf 11806208975238779502624) (lf 995415378645057692) (lf 3162439))) (node (node (node (lf 29138736029715) (lf 100065759117336) (lf 29138736029715) (lf 29138736029715)) (lf 12819226795) (lf 7969930299079227113608) (lf 68726792478797)) (node (node (lf 50031738740763) (lf 128655746220096) (lf 50031738740763) (lf 50031738740763)) (lf 1515577) (lf 5436448841) (lf 68727329366109)) (node (lf 10625612834976808796184) (lf 106115557187757) (lf 119311441764505) (lf 3178785)) (node (lf 101716168335497) (lf 13356277955) (lf 6376054815) (lf 3391829))) (node (node (node (lf 117110136316053) (lf 109962437656616) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849709) (lf 129206375243971) (lf 7584211051)) (node (node (lf 1946378261) (lf 131955623329876) (lf 1946378261) (lf 1946378261)) (lf 106115288719513) (lf 5839151123) (lf 210014103650366)) (node (lf 1368227) (lf 4362592315) (lf 12765570287405265141786) (lf 3309867)) (node (lf 58827831894059) (lf 116561655931074) (lf 1585318752055590944) (lf 3375457)))) (node (node (node (node (lf 13423018121) (lf 3441009) (lf 13423018121) (lf 13423018121)) (lf 7315234853) (lf 118211393151171) (lf 62129454243881)) (node (node (lf 100615985488019) (lf 138550545711156) (lf 100615985488019) (lf 100615985488019)) (lf 93089501971846011145191444) (lf 14027432133) (lf 62129856946257)) (node (node (lf 1302559) (lf 131957099724906) (lf 1302559) (lf 1302559)) (lf 105016045559979) (lf 47834326425623) (lf 3178765)) (node (lf 56628540137507) (lf 864796144299327662) (lf 8389369933) (lf 3162431))) (node (node (node (lf 1204243) (lf 3473789) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 128106595147973) (lf 1630363545496281130)) (node (node (lf 101715094462613) (lf 119859250413626) (lf 101715094462613) (lf 101715094462613)) (lf 11437233557518980268054) (lf 14027448519) (lf 958515)) (node (lf 14966579355) (lf 68723570860085) (lf 48934106603593) (lf 3227927)) (node (lf 1384489) (lf 106115691389105) (lf 1826911) (lf 3375433))) (node (node (node (lf 46731190542357) (lf 116558433779736) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 8560262142083443753096) (lf 13429734148749316948012)) (node (node (lf 120407194837147) (lf 117661166649416) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558569) (lf 114912858317001) (lf 1711436585663037500)) (node (lf 105563922088088) (lf 139100906021045) (lf 14564368585) (lf 3227941)) (node (lf 128104447385737) (lf 1630403) (lf 122610177982622) (lf 3359063))) (node (node (node (lf 954862087519248530) (lf 1376296) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030833321) (lf 129207314768067) (lf 7584210991)) (node (node (lf 4093911069) (lf 126458199326806) (lf 4093911069) (lf 4093911069)) (lf 12416639129) (lf 48933972369429) (lf 1974465)) (node (lf 29140078338083) (lf 4362592287) (lf 122610245001371) (lf 3375413)) (node (lf 102816082665643) (lf 47833655337027) (lf 1892547) (lf 3490145))))) (node (node (node (node (node (lf 548883) (lf 3424615) (lf 548883) (lf 548883)) (lf 129205167055019) (lf 47834057990211) (lf 1892455)) (node (node (lf 47832447000599) (lf 100067638165556) (lf 47832447000599) (lf 47832447000599)) (lf 3691421747) (lf 5167996997) (lf 7449927759)) (node (node (lf 10805813403) (lf 126458467762266) (lf 10805813403) (lf 10805813403)) (lf 12416622761) (lf 102762974726246480931749908) (lf 3219847)) (node (lf 99517413531813) (lf 4228341791) (lf 122060489179290) (lf 3359031))) (node (node (node (lf 1417373) (lf 3391859) (lf 1417373) (lf 1417373)) (lf 15906218155) (lf 1035945575462789314) (lf 132506789404841)) (node (node (lf 963857191877664914) (lf 117659958689846) (lf 963857191877664914) (lf 963857191877664914)) (lf 93091568025198314593222676) (lf 8707854109071898132676) (lf 13577312605488510992464)) (node (lf 2080595991) (lf 104466222637210) (lf 122610110881991) (lf 3326221)) (node (lf 100616656707747) (lf 1581121) (lf 139103053766869) (lf 3440961))) (node (node (node (lf 3422773267) (lf 3408255) (lf 3422773267) (lf 3422773267)) (lf 7449600047) (lf 128106595147913) (lf 16040943787)) (node (node (lf 7969822190145161576596) (lf 138550948364346) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107859607) (lf 14966972615) (lf 7852433461)) (node (lf 1318945) (lf 68723839311925) (lf 5973385289) (lf 3473689)) (node (lf 57728185999397) (lf 12953559201) (lf 6376054815) (lf 3195211))) (node (node (node (lf 99516071190675) (lf 128653061865496) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446959) (lf 58829979607107) (lf 139104127639725)) (node (node (lf 120409073901723) (lf 131954818023496) (lf 120409073901723) (lf 120409073901723)) (lf 31339638497305) (lf 131955422757064) (lf 16980353213)) (node (lf 2886000675) (lf 139100905971885) (lf 1794139) (lf 3309863)) (node (lf 8560081976655523119240) (lf 46734412161093) (lf 6376071249) (lf 3539287)))) (node (node (node (node (lf 1597603) (lf 3457387) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 12027736546106405347394) (lf 1612349146650951718)) (node (node (lf 10256777031044749778962) (lf 116560312827956) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3959873587) (lf 6241755205) (lf 132507192058063)) (node (node (lf 10805813397) (lf 1884262) (lf 10805813397) (lf 10805813397)) (lf 12416524441) (lf 121510330671253) (lf 3416479)) (node (lf 1368103) (lf 106115691405495) (lf 6241869853) (lf 3506487))) (node (node (node (lf 385055) (lf 3449251) (lf 385055) (lf 385055)) (lf 12684992677) (lf 48933166964805) (lf 16175145161)) (node (node (lf 18143619768341) (lf 128655075131446) (lf 18143619768341) (lf 18143619768341)) (lf 103366442524820) (lf 6376005711) (lf 13577312604388730732592)) (node (lf 6375596055) (lf 1548349) (lf 122060287959238) (lf 3260687)) (node (lf 127005875314855) (lf 35737953509409) (lf 139103053717709) (lf 3178821))) (node (node (node (lf 10403111059) (lf 3539327) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 128106595131529) (lf 68727060930667)) (node (node (lf 1269787) (lf 119859653066816) (lf 1269787) (lf 1269787)) (lf 101167352037526) (lf 1712209) (lf 15638143161)) (node (lf 2214830105) (lf 68723570810909) (lf 12691760790363645214744) (lf 3244315)) (node (lf 89464347826477860678565896) (lf 5033730115) (lf 6376087631) (lf 3211601))) (node (node (node (lf 117110136283283) (lf 100066832859176) (lf 117110136283283) (lf 117110136283283)) (lf 62126769446953) (lf 120410416455883) (lf 1135039063399170220)) (node (node (lf 981886983818403986) (lf 1736788) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107974297) (lf 5704933395) (lf 25636487230)) (node (lf 11476967587) (lf 9298023808193998979228) (lf 12765570287955625000986) (lf 3162411)) (node (lf 1400875) (lf 117111747289283) (lf 6241787937) (lf 3440987)))) (node (node (node (node (lf 145140366901257) (lf 3285391) (lf 145140366901257) (lf 145140366901257)) (lf 3288703013) (lf 118211393167559) (lf 1071984270166769830)) (node (node (lf 100615985504407) (lf 126455917625396) (lf 100615985504407) (lf 100615985504407)) (lf 1482805) (lf 13758980293) (lf 1080995317913600174)) (node (node (lf 14832345237) (lf 128658296356966) (lf 14832345237) (lf 14832345237)) (lf 11584834534455804051498) (lf 120960574849172) (lf 3547567)) (node (lf 56628003282983) (lf 106115691372703) (lf 6241820749) (lf 3440955))) (node (node (node (lf 1695903) (lf 3391869) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 99135754527527676485877768) (lf 1925227)) (node (node (lf 84628054252200188107210760) (lf 109963645616186) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1499191) (lf 7449731143) (lf 16175145137)) (node (lf 14966595743) (lf 68723839311931) (lf 122060220711062) (lf 3227925)) (node (lf 1035923583082487970) (lf 11806208975238511067168) (lf 1135028616763703452) (lf 3211591))) (node (node (node (lf 46730922074131) (lf 102264782405656) (lf 46730922074131) (lf 46730922074131)) (lf 16040452267) (lf 8560226109437932765320) (lf 68726792478765)) (node (node (lf 50031738707987) (lf 131954281152576) (lf 50031738707987) (lf 50031738707987)) (lf 35737953558581) (lf 7583965261) (lf 68727329366077)) (node (lf 106113677893785) (lf 106115557187741) (lf 14564384969) (lf 3211553)) (node (lf 128104447402121) (lf 13624713411) (lf 122610245099727) (lf 3424597))) (node (node (node (lf 117110136348821) (lf 116559507521576) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783081) (lf 129207314784459) (lf 7584211047)) (node (node (lf 4093878299) (lf 138552693194836) (lf 4093878299) (lf 4093878299)) (lf 12953526455) (lf 6107586627) (lf 210014103650366)) (node (lf 1400995) (lf 35738356211743) (lf 122610379350219) (lf 3326251)) (node (lf 58827831861283) (lf 116561924366530) (lf 1585318751787155488) (lf 3408225)))) (node (node (node (node (lf 13423149193) (lf 3457393) (lf 13423149193) (lf 13423149193)) (lf 7315365933) (lf 127008023044291) (lf 57731273269289)) (node (node (lf 118208171532435) (lf 102266795671606) (lf 118208171532435) (lf 118208171532435)) (lf 93091568025198314593337380) (lf 14832771277) (lf 62129856946225)) (node (node (lf 2214846491) (lf 138554169589866) (lf 2214846491) (lf 2214846491)) (lf 105016045559963) (lf 12617996333166656897094) (lf 3195149)) (node (lf 56628540203047) (lf 864796144299327646) (lf 8389369885) (lf 3277119))) (node (node (node (lf 1543675923) (lf 3506557) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 110514274869385) (lf 1630363545428901930)) (node (node (lf 119307280507029) (lf 1523770) (lf 119307280507029) (lf 119307280507029)) (lf 11437260579666835849238) (lf 14966989007) (lf 679987)) (node (lf 12819095703) (lf 68723570860077) (lf 48934106603545) (lf 3277079)) (node (lf 26940786663461) (lf 106115691323553) (lf 6376087639) (lf 3424585))) (node (node (node (lf 46732801155093) (lf 117657945423896) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715651750) (lf 1663051) (lf 13429788191944845393964)) (node (node (lf 102814874558611) (lf 119860189937736) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558553) (lf 132505178595533) (lf 1711436585662906428)) (node (lf 105563922071704) (lf 139100906021037) (lf 119311307448473) (lf 3309861)) (node (lf 101716705222793) (lf 1663171) (lf 122610177917086) (lf 3408215))) (node (node (node (lf 954862087519273109) (lf 126455112319016) (lf 954862087519273109) (lf 954862087519273109)) (lf 864788446912544936) (lf 981897982156300482) (lf 7449960551)) (node (node (lf 6241394717) (lf 128657222615126) (lf 6241394717) (lf 6241394717)) (lf 106115288703145) (lf 51132995624981) (lf 16913400000)) (node (lf 29140078370853) (lf 34638576148527) (lf 122060556427466) (lf 3391797)) (node (lf 129204361732267) (lf 56629748359235) (lf 1892515) (lf 3514795))))) (node (node (node (node (node (lf 141841429446674) (lf 3457383) (lf 141841429446674) (lf 141841429446674)) (lf 129205167022243) (lf 56630687883331) (lf 1612349146718330950)) (node (node (lf 47832446984211) (lf 102266661453876) (lf 47832446984211) (lf 47832446984211)) (lf 3959857203) (lf 7315497035) (lf 7449927727)) (node (node (lf 10537361557) (lf 128657491050586) (lf 10537361557) (lf 10537361557)) (lf 12416622745) (lf 102762974726248130400518164) (lf 3227907)) (node (lf 94569275629730) (lf 4228309039) (lf 1810525) (lf 3408183))) (node (node (node (lf 1679517) (lf 3424627) (lf 1679517) (lf 1679517)) (lf 11879686309) (lf 1035945575865442498) (lf 15638257865)) (node (node (lf 963870386419859607) (lf 119858981978166) (lf 963870386419859607) (lf 963870386419859607)) (lf 103916265447573) (lf 1695823) (lf 13577312605488510992432)) (node (lf 4228112411) (lf 855787295844155546) (lf 122610110881943) (lf 3162383)) (node (lf 127004935774371) (lf 35738356260897) (lf 121510733455517) (lf 3506497))) (node (node (node (lf 5570256915) (lf 3441023) (lf 5570256915) (lf 5570256915)) (lf 91277957943850287122169894) (lf 114912455598217) (lf 15772246187)) (node (node (lf 7969822186296669536392) (lf 109964048269376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015642742935) (lf 16040714439) (lf 1908953)) (node (lf 2214846489) (lf 68723839311917) (lf 5973385241) (lf 3490073)) (node (lf 89464347790445215167578120) (lf 7121298999747529801888) (lf 778319) (lf 3260747))) (node (node (node (lf 117108257235091) (lf 131951596797976) (lf 117108257235091) (lf 117108257235091)) (lf 35737416605737) (lf 12175256455500821782594) (lf 1135039063399416012)) (node (node (lf 120409073868947) (lf 138551887888456) (lf 120409073868947) (lf 120409073868947)) (lf 35737953443865) (lf 5839167571) (lf 139104060407996)) (node (lf 3422871587) (lf 139100905971869) (lf 52233044189211) (lf 3424553)) (node (lf 8560118005452542083208) (lf 1459208065542299714) (lf 6376005665) (lf 3277145)))) (node (node (node (node (lf 13020446866) (lf 3195245) (lf 13020446866) (lf 13020446866)) (lf 3288703019) (lf 12027736550504854511682) (lf 15638257863)) (node (node (lf 87421443301523) (lf 117659824472116) (lf 87421443301523) (lf 87421443301523)) (lf 3691405347) (lf 7315497029) (lf 132507192058031)) (node (node (lf 12684894365) (lf 1917034) (lf 12684894365) (lf 12684894365)) (lf 7084382990303170461848) (lf 120960776315076) (lf 3449251)) (node (lf 30239321546787) (lf 106115691405487) (lf 68725718605909) (lf 3522871))) (node (node (node (lf 647199) (lf 3187075) (lf 647199) (lf 647199)) (lf 15906218149) (lf 57729796874311) (lf 16175145129)) (node (node (lf 84628054144109948558278664) (lf 131953610063926) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 101167217803412) (lf 7449747535) (lf 16175194321)) (node (lf 10805829787) (lf 35738222026805) (lf 122060287959190) (lf 3293455)) (node (lf 100617059360931) (lf 11806208975238779568176) (lf 139103053717661) (lf 3227973))) (node (node (node (lf 84672462880915) (lf 92369177608216) (lf 84672462880915) (lf 84672462880915)) (lf 16040468655) (lf 119311039013001) (lf 62129722712141)) (node (node (lf 50029725442067) (lf 1572928) (lf 50029725442067) (lf 50029725442067)) (lf 855785096552431766) (lf 5436465225) (lf 15571026104)) (node (lf 4362346525) (lf 95507501207548606221221916) (lf 119311441764553) (lf 3277083)) (node (lf 97318121824421) (lf 5033746499) (lf 6376087583) (lf 3342673))) (node (node (node (lf 99516339658901) (lf 102265856147496) (lf 99516339658901) (lf 99516339658901)) (lf 11216124835161333678124) (lf 129206509478091) (lf 1957999)) (node (node (lf 1286173) (lf 126458065109076) (lf 1286173) (lf 1286173)) (lf 12416639157) (lf 6107619411) (lf 25636356158)) (node (lf 1351843) (lf 1564735) (lf 12765570287955624935450) (lf 3195179)) (node (lf 32438613270563) (lf 117111747322053) (lf 1585318752055656528) (lf 3490139)))) (node (node (node (node (lf 110512261243017) (lf 3375473) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 127007486189767) (lf 1908841)) (node (node (lf 118208171548823) (lf 128654940913716) (lf 118208171548823) (lf 118208171548823)) (lf 33538661834773) (lf 14832738507) (lf 1080995317645164718)) (node (node (lf 14832607389) (lf 131956831289446) (lf 14832607389) (lf 14832607389)) (lf 11584834534455804051482) (lf 990910679573102740) (lf 3383707)) (node (lf 56628540153895) (lf 105015911309487) (lf 8389369941) (lf 3506491))) (node (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 99135754527527676485861384) (lf 61030211084363)) (node (node (lf 84628054252200188107194376) (lf 116560715481146) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 11437260579666835947558) (lf 7449862223) (lf 8892402629997261095088)) (node (lf 10671579287) (lf 33539064504365) (lf 1777753) (lf 3277077)) (node (lf 1035927981128999074) (lf 11806208974138999439392) (lf 1135028616763637916) (lf 3227975))) (node (node (node (lf 46732801122323) (lf 105563317338136) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 8560262138234951729288) (lf 68727060930637)) (node (node (lf 10404224882845128286226) (lf 138551351017536) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772813353) (lf 7583965257) (lf 68726792364093)) (node (lf 88521290514584) (lf 103916399665325) (lf 119311441666201) (lf 3277089)) (node (lf 101716168319113) (lf 1614019) (lf 122610245099679) (lf 3473749))) (node (node (node (lf 810733705035423890) (lf 117659019165736) (lf 810733705035423890) (lf 810733705035423890)) (lf 132503030849705) (lf 120410416439491) (lf 62129856897071)) (node (node (lf 6241361947) (lf 119861129461846) (lf 6241361947) (lf 6241361947)) (lf 101717107875993) (lf 6107586579) (lf 2072817)) (node (lf 1351717) (lf 4362592311) (lf 122610379350171) (lf 3522863)) (node (lf 10994520702001000833058) (lf 116561924391109) (lf 1585317652275527712) (lf 3440993)))) (node (node (node (node (lf 368669) (lf 3482023) (lf 368669) (lf 368669)) (lf 11879686315) (lf 127008023109831) (lf 62129453998121)) (node (node (lf 118209782145171) (lf 105565330604086) (lf 118209782145171) (lf 118209782145171)) (lf 93091568025198314593337364) (lf 14832738501) (lf 62129856913489)) (node (node (lf 2214846487) (lf 138554572243056) (lf 2214846487) (lf 2214846487)) (lf 103916399583387) (lf 12617996333166656897046) (lf 3244301)) (node (lf 10847144907794660253730) (lf 864796144299262110) (lf 68725718556749) (lf 3350935))) (node (node (node (lf 1812111379) (lf 3539325) (lf 1812111379) (lf 1812111379)) (lf 7449468971) (lf 114912455614601) (lf 15906726059)) (node (node (lf 101715094462601) (lf 126456320278586) (lf 101715094462601) (lf 101715094462601)) (lf 11437260579116744491030) (lf 13893198023) (lf 203417436438578)) (node (lf 14966579351) (lf 68723570860061) (lf 5973401673) (lf 3375385)) (node (lf 31338833174565) (lf 12953575601) (lf 778331) (lf 3457353))) (node (node (node (lf 46732801187861) (lf 119856968712216) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 58829040083011) (lf 132507057873101)) (node (node (lf 120409073885339) (lf 1638472) (lf 120409073885339) (lf 120409073885339)) (lf 31339772715033) (lf 132505178595529) (lf 1711436585126035516)) (node (lf 1335331) (lf 139100906021021) (lf 14564368537) (lf 3162407)) (node (lf 128104984289417) (lf 1613893) (lf 122609909481630) (lf 3424599))) (node (node (node (lf 1237015) (lf 128654135607336) (lf 1237015) (lf 1237015)) (lf 1080969475564880044) (lf 1053955576194228418) (lf 61030076833839)) (node (node (lf 4093878293) (lf 131955757547606) (lf 4093878293) (lf 4093878293)) (lf 106115288703129) (lf 102762974726248130400632900) (lf 3162371)) (node (lf 1315075283132653602) (lf 34638576148511) (lf 122060556427418) (lf 3424565)) (node (lf 102815948431523) (lf 47834058006599) (lf 1925315) (lf 3539297))))) (node (node (node (node (node (lf 1335443) (lf 3539303) (lf 1335443) (lf 1335443)) (lf 837765199746654370) (lf 56630687948871) (lf 1612349146718330918)) (node (node (lf 47832447049751) (lf 105565196386356) (lf 47832447049751) (lf 47832447049751)) (lf 3557187619) (lf 5436448837) (lf 132507192090831)) (node (node (lf 12684861595) (lf 131956025983066) (lf 12684861595) (lf 12684861595)) (lf 12953526441) (lf 121510599237781) (lf 3326211)) (node (lf 98967322140834) (lf 4228309023) (lf 6241869909) (lf 3424567))) (node (node (node (lf 1679533) (lf 3506547) (lf 1679533) (lf 1679533)) (lf 12685025453) (lf 1646665) (lf 15638257833)) (node (node (lf 963870386419851410) (lf 1490998) (lf 963870386419851410) (lf 963870386419851410)) (lf 103915996881045) (lf 5436465227) (lf 13577312605488510795824)) (node (lf 6375596059) (lf 103366643761306) (lf 119311441649815) (lf 3211535)) (node (lf 100617059377319) (lf 35738356162593) (lf 139103053766861) (lf 3522881))) (node (node (node (lf 10134659219) (lf 3473791) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 128107668906181) (lf 1071986469458493610)) (node (node (lf 7969822190145161576584) (lf 116561118134336) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104465954168998) (lf 16040845519) (lf 1908921)) (node (lf 4362346527) (lf 68723839311901) (lf 48933972287513) (lf 3162395)) (node (lf 89464347826474012186542088) (lf 1597507) (lf 778271) (lf 3342667))) (node (node (node (lf 99516339626131) (lf 138548666662936) (lf 99516339626131) (lf 99516339626131)) (lf 62125695672361) (lf 12175328513094859710530) (lf 1135039063399415980)) (node (node (lf 837756402579759250) (lf 117661971955796) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288719541) (lf 6107603027) (lf 7449862207)) (node (lf 3422904355) (lf 7084401006900703232156) (lf 51133398212635) (lf 3457321)) (node (lf 8560118009301034123400) (lf 1459212463857246274) (lf 6241853521) (lf 3359067)))) (node (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (lf 3020251173) (lf 113812943986883) (lf 15503777959)) (node (node (lf 100615582834835) (lf 119858847760436) (lf 100615582834835) (lf 100615582834835)) (lf 3691405331) (lf 7315628109) (lf 1080995317913796814)) (node (node (lf 14832378013) (lf 1966192) (lf 14832378013) (lf 14832378013)) (lf 1531963) (lf 120960776315028) (lf 3482023)) (node (lf 56627600613411) (lf 106115691405471) (lf 51133398294557) (lf 3359035))) (node (node (node (lf 148439304618014) (lf 3219847) (lf 148439304618014) (lf 148439304618014)) (lf 15906349229) (lf 99135754527527676485877828) (lf 15638012073)) (node (node (lf 84628054252200188107210772) (lf 138550679928886) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103366241058964) (lf 5302214727) (lf 16175194289)) (node (lf 10805829783) (lf 35738222026797) (lf 118761685827734) (lf 3326223)) (node (lf 127005875298467) (lf 11806208975238779568160) (lf 1135028616763703500) (lf 3342661))) (node (node (node (lf 1220629) (lf 98966247473176) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 8560262142083443769540) (lf 62129722712109)) (node (node (lf 50031738724379) (lf 126456722931776) (lf 50031738724379) (lf 50031738724379)) (lf 104465886920854) (lf 7583965263) (lf 2072701)) (node (lf 4362346521) (lf 106115557187765) (lf 14564384981) (lf 3522845)) (node (lf 128104447402149) (lf 5570617411) (lf 6376054863) (lf 3375445))) (node (node (node (lf 117108525703317) (lf 105564391079976) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783085) (lf 120410282221763) (lf 62129856929895)) (node (node (lf 2214830107) (lf 128657088397396) (lf 2214830107) (lf 2214830107)) (lf 106115288719529) (lf 5839151171) (lf 210014103650366)) (node (lf 11476983971) (lf 35738356244535) (lf 12765561280206010400794) (lf 3260715)) (node (lf 58827831877675) (lf 112163609419970) (lf 1585318752055656480) (lf 3318163)))) (node (node (node (node (lf 11275534473) (lf 3408241) (lf 11275534473) (lf 11275534473)) (lf 4094009381) (lf 127008023060679) (lf 62129454243913)) (node (node (lf 118209782161559) (lf 131953475846196) (lf 118209782161559) (lf 118209782161559)) (lf 64325524299813) (lf 15906480331) (lf 1974385)) (node (node (lf 8117414157133615939732) (lf 138553901154406) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584825526706189451290) (lf 1761367) (lf 3227913)) (node (lf 56628003266595) (lf 105015911309471) (lf 6241820701) (lf 3277117))) (node (node (node (lf 13825851550) (lf 3441021) (lf 13825851550) (lf 13825851550)) (lf 3288719399) (lf 114912455614661) (lf 1630363545496281162)) (node (node (lf 84122774184073) (lf 117660227125306) (lf 84122774184073) (lf 84122774184073)) (lf 11437260579666835947542) (lf 14027448523) (lf 958547)) (node (lf 12819095707) (lf 33539064504349) (lf 5973401685) (lf 3211543)) (node (lf 1035927981531652258) (lf 12953575613) (lf 1135028616360984732) (lf 3342663))) (node (node (node (lf 29139004497941) (lf 109961363914776) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 8560262142083443769480) (lf 68727060930605)) (node (node (lf 10404368998033204142098) (lf 116561655005256) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772813337) (lf 12396716465226540220488) (lf 1711436585663037532)) (node (lf 105563922088092) (lf 103916399665309) (lf 14564384921) (lf 3178789)) (node (lf 128105521160357) (lf 13624729795) (lf 122610177982670) (lf 3490133))) (node (node (node (lf 954848893111279762) (lf 119858042454056) (lf 954848893111279762) (lf 954848893111279762)) (lf 106114751766697) (lf 129207314800843) (lf 7584211023)) (node (node (lf 2214830101) (lf 1753174) (lf 2214830101) (lf 2214830101)) (lf 12416639145) (lf 1744981) (lf 2072769)) (node (lf 29139809902627) (lf 4362592303) (lf 121510733373595) (lf 3178801)) (node (lf 10994736874783114616866) (lf 1630279) (lf 1925351) (lf 3473761)))) (node (node (node (node (lf 630829) (lf 3506545) (lf 630829) (lf 630829)) (lf 11611234469) (lf 963883583378350274) (lf 16175145191)) (node (node (lf 118209782210711) (lf 109963377180726) (lf 118209782210711) (lf 118209782210711)) (lf 93091568007182266614972436) (lf 15906480325) (lf 62129722695729)) (node (lf 4228128799) (lf 105015911211163) (lf 12617996333166656798742) (lf 3260685)) (node (lf 10847144912193109418018) (lf 864796144030826654) (lf 68725718556701) (lf 3375425))) (node (node (node (lf 3422724115) (lf 3359103) (lf 3422724115) (lf 3422724115)) (lf 4228243495) (lf 128107668906183) (lf 130307900137643)) (node (node (lf 119307280507017) (lf 128655343566906) (lf 119307280507017) (lf 119307280507017)) (lf 105015777091751) (lf 14966972619) (lf 8389566549)) (node (lf 14966841503) (lf 35738221977645) (lf 5973401625) (lf 3408153)) (node (lf 57727649128487) (lf 12953559225) (lf 6376054863) (lf 3490121))) (node (node (node (lf 10182836931263069331474) (lf 1245208) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 35737416622121) (lf 58829979623499) (lf 132507057873069)) (node (node (lf 102815008776339) (lf 126457259802696) (lf 102815008776339) (lf 102815008776339)) (lf 35737953542185) (lf 132505178579145) (lf 16980484317)) (node (lf 2617548835) (lf 106115557138605) (lf 14564270233) (lf 3211559)) (node (lf 6789194545579406164104) (lf 42336097181763) (lf 6376104025) (lf 3473751))) (node (node (node (lf 30238650343447) (lf 131952670539816) (lf 30238650343447) (lf 30238650343447)) (lf 1080969475564880040) (lf 1679437) (lf 7449960527)) (node (node (lf 6241624093) (lf 138552827412566) (lf 6241624093) (lf 6241624093)) (lf 12953526453) (lf 102762089264516544363790356) (lf 3187075)) (node (lf 99517145063587) (lf 4228341815) (lf 999920078253801626) (lf 3473717)) (node (lf 129205167038635) (lf 56630151028807) (lf 1925283) (lf 3359079))))))
set_option maxRecDepth 524288 in
private def p1835470 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b76041885895b725d450f4ad9843e0c8256bc1990c0d2b5633d86e895a7135c49ac935005d2b461028320959f10442974acd84ba062c0f34a5582d20622096c3f714a9040e096810302a9295626584508fff29543ff4acb89da23a2333c833102d199633280270ccd1ec641687b0959306ac1634ac785160dfc18a4ac5925e1bac561c37111392b0601280230cd10e6e09d813f12d10e661cd803107312afe41b87f50b361b6c07c85ee957b0e1c2e886ec9577295c4974ab9950a1baa401c8031056211437541d78b5a16ac01441d583ae075422c4ab78b7e17cc254851a956b0efc1db82c69567009401383669563031c557c4430a5d2ab609f839c9557135433786170c961a8a554c53714352a9e15682a9022201da552c2d905162a8e1b782b49047208c35e4aa1850a0a0c44d4a9f8a9e143a54ec13b0a651c96416872495370f4c23e4a9991222a5e36188ea8e7700bc044872b10261cea54ac28505352a4e141895295231b5c4d784fc8fa720ac3e94a8f8a7e28da3a0c82b0e812a165428846951b19142c147bb90561eea545c54d12552a2641b8787056d2a1e03582aa8f1b1ea43c64a85900a1812508c00900962842541c64506512a06025832294ff146c3028a7d900a1f7a518c53d146129ee51486e894f319cc3024a7786861b0436d481b903a206a53ac53d080213542174a7386e21baa538c673080227464e886e894df020c16d8a1f06ea289415b495d856e257415a47298e5200ba536c9a70bdd29ae3768a2b056d1fe63fd87f894d3192c36b4a67801203945084a65829e287c531ca5b0bdd298619586da94bf0ce436d4a5d80fa013252dc7d90fe1296633986e894af1a8c41fc83f14ab210440a4a5380e20322528c9db0db5293e4ed86e8949b17bc36d8a4b90661fca524c2f9018d291e03e8984948b0a0c14d4a43819615aa520c06b055d278e04b89e2947f190c1944a3d882e18942a984569477154c3664a398a8a28de0a785ee946b06543034a338a8628c626a85ec945f0dd44ea8a2d856a28ae422878790561e1a514c845144f20ac4014a258fc21fec3c54a23800e002430049cf939e284a510c6c313f5287e041851c943b09ac3524a1b89ca13f250cc6710dd1285e1fb8452942b0bdc1654a1389ca14024e1c14f1385284623e8582941f212c3d3c3af0e271c4c3d34a0d8cf61812505c5c10dd1282614582b6940f0bb41544a0589aa1a8a355c4d50d55280e33d8606940316141ee85128f071e0c420873c8e0320bc3804941928200ba4ffc283056d27f602b829c8e331c6401049fb89ca1bfe02d85008dfb1bfc37e49f98802146a4fbc05b053927d60f781f30ad615a406780d313e7118c22f893893e30dc437747c1905a1f024f7c3d309260fca161c16905860ab238ac6db10621c5441f892e93db06ac0f349eb893a0fca4f4c90f11ba279e30e887893cb004405a49498b5225224f1c5510a5d259634689648f7b20743de49e186fe26aa4efc18b0595277636b89db92fa20c24ecc6490d4d275e2e089d586ea1bb24e9c5c1135627464ba851a8fbb20ac3ee49cf929e146a3ecc8410fb127364a586e8839709ac0e549cb8286031a3cdc02f07121cac409879a9393100430244ad80d6039402644ab895612b24e3c27307891cbe1a782a88e1300bc384872e938b0ce418a49c389aa17ca4e0c7ff10821ee24dfc0e50b051f463e888350fe526f61e8842093771a0c37449b985da1b324dbc0e506511d964158764936b04fc4d9c255073926c636d8925924a1df24d7c9250fa526b61c582c89357170437649a98dd2269e4be87f08faf095401b47118fae1b6c388883a9297252c41f49a58ef61e82256c4ad0dd11dee41a877a8e8b1fec3a249a38cf6182a4d0c78310821e7a3a3c82d0e8d267e19583ae8a0b18bc4bf44b58dda12d437544ff89fe1adc282499d805e035c3938749905e1d224cdc51b09661ba24ccc3590645265e17682c88ecf0ccc36d470f8e1e1d9a4cac5d308ee160a4c9c749105e1cda419c83510651c2e38588330db526462a786cc931f24dc3bc498d8b7214b24c5c2e70591262617482ca930f1c443eb498587ee14ba4c1c29f0f031f5c3fd8780930320d43e8497f86061b324bec841107d1d862c486da854720a43b0429985321ae4151497b86261e3e38a878e92f3105c4b9497787ee25ca3dfc7110f7d25d63ee882b10891ed641487b492e71534297497185da0b2a3b7c8130edd25be1428339053525b642087fe92d70d7c01449698a9e14b2386c283107e211438a870d0ef21e7c3c3829d075e02ac15b4235846a07d24b3c7c1105a1eaa4b2c68b006d258e12c8036925b1b04496496181c600da4aec087010a25724afc789100b2074402495d8332066c494c9290009256e027850092b304541914957864604fc2be495581ca15f24a9c083056d25460ca82b4929f252c3ec494d8e161f44280494b8e2a1f3a4a4c5a70051251e1ae8932928b0d741ad8028928711cc01449418e4e1c0e01087030e3524fe33786068dfb1bf4002493d8bfa24ee2ff800c9273001401086fd105a1c6249bc8410f0524d6392882d0f9124ce3318661005124c61a78322925f0dfc375492d86861b62495c4170a5524a60178701105e1c9a493c727005d249638688369247025c297492180e2144248fc1050051) (ReplayFast.packedGroup 6 0x25ea5cbc83b0ff217ba55bc599172d1d4e39b8753124e054455b4c0b807613c428e4c038e06300c4934ab78be62adc25484f10112147a604c17b0541301e26685f288bb0e041c18285067217143738729124e1c143818bb908ba194431b4c058a9e157442d4c038b8a2f3c255859916b217ca600c721101e1962022c38107061c7c493874d14be166419c86d9161a0e0c142870304220c5c06b80450e452ffe450885917ce239a5fec8450f26297c2cc8b0d07020e0c1428339152a2f145fb81770e061c8418b89270ee217140fb871b0dd12fee54a8bc502ee24e25fcc4f1008214725fbc285178a0a74383803d0e9a035a5fac11f0bdd2fce390877103ed2fc61428bef8e5620da5f6c7470e3125ee5e2821112f61de25f5cbe711912fa602e82a097cf155c5cf4be5854214040bb8bda97c713ac02a85009337173c4cd4bcf8b8a2f3a5f0c8970ce6224a5efc05901692f762e08bc097b713a42758700931b1e1442182b70dda01f44c64bd98ba62f5e1c88036934b0cb44d24bd5812e2f425e9c5d3006d2f462aa84170a5d1ce620e803684830904020831484830adc120873901152f3e25585ec979b19cc4674bcb921e19c44864bc986120bcc4284bc786e223325e2c33502f62a525e1c55308b1098635286a304c2133a4d2c05b162e269414e4bc189ca14725dfc08310992ef6142833700ba0a723acc75902f92eee14e80f106292ee63a4876d03ee0c5c01e80d6976f004421a4bb582a217c25b9c84b0e26210c3c888450efa0a141b8832d16e5267611e899c96e300f45b84bb3897e2a6a5d8c5970b261c0a4c1c05b13061bfa5d7c4e909d61bf25d6c593172d2eae5198864975313542a485ec8dff151437f4ba78b7201f44b444f589ea1c12408c021102110361e4840c974b16f44804ba389aa19c4351442b8022053c0594429885610a42f64ba18aa22e7e04b852c973b05442fa4b9b8326063c4944b99865a0a725cbc4d10bd92e5613583ac9727025c1644b9184d61fa25c7c19514052e3648c84d511c12e2e23387c10e312e262728b5a970f1fe42f64b858ce626a45194b8394b628c25c0c5370a7a235a5bfc4e514e12df64ba86e896f726ac58b8b798e26212a5bbc40114fd2dd613582df07592dce14e8315162e0ebc077803d02362dc606b80610e661d2a5b7c37f056d2db633d87e116d7210c3744b6984c21aa25b3c383070225025b2c0d312712d8e29b88f68f3b09ac3ce400587ca00143d74b61850a1f825afc11d008203bc06a47398e721ca25aecb2d16b71f844214b5982a22d5e383875496ab12bc20580050f6d2d4e47485bb11cd2d463a88150969f1d244934b4d8b7a170447a4b4b85160ad20fdc1fb0c8d2d2628883d10a5d2d1e25d84c308ad2d1600683d90a5d133e26984cf12812d0e039836105552d06041851e967f04cc0aa4b3d827a029259dc14f0be12ce65618b2e966f0dc41bf889c95871bb45968ac2966b2cb44568a1911552cce3378636966304e40734b2f9162275444d4b1b9636243a596c37f0dd92cae26386950bb300c42ee45d78bb200cc2eb4b29827a028a593c3ed08a12c961f48450964705b41544b218a22143c24e85b5021e0324225801a963f2c7443582db10992c7617282d910a12c6e325890c9083039c2c04835904a20be2c48900904f162447a4247904e091a416c82b0b6a1432415c51102261432414c09d0591209e41286d9067216244474813800e204a412ca5f1121208e01280e68a33146415c4821914e0be442f481380d6203615682ab0ff708ac0c24247848e1b5a3f7c5590fdb189436647e9829e0b941da479d85160dbc16c8195056a26841d642478b1222e210ec247043900863ce8020800b1e7400247738f3a1dca017c7ef005d1c7e409871e8e0f204c38347c590261f12382c8290e091d6641487588e7320a439c473390521cca38bc8290e2d1f9e417880c8f8720bc3e1476d905e1db2398c82f0e611e6641687988ed720b43b5475d905a1d72395c82b0e551f8641a88228f5320d43f44791906a1e42391c8410e451dd642087e6848b1ea412241018f5204023a7c7fb0fd91cb63fd87e08d7b209c35e472b904a1af2391c8210d7909163ba824482031d3c080402f8e5a00ba38fc72b005d008639180208e3b1c7401047078e3e0082002c70700091c1638280048e1b0b5c3864b058d822c12586c6c116192b8e1858ae294bf1b0452f496f8d8225ba575c21f15d508d617f872e841b083411a4a9b89262a6a58cc17f0306082210ec21d04f92c5e0a782e1075d2c2e08a85b7103b009c1b5480b934e17ca404c81d101518fe31f85808efb20ac3be4727906a202238dcb0d0cfe00bc393882f0e362c2c329865100412c5609c83229627197432f8028962307fc19047258e4a00ba587c22304112c362cd834b0db52c2e36c86d706960d242cc80208483090c12082b496130e1c583c5c70dd92c1602b834b05391c8601087ef0e412c0e2e484ed0a352c0606f800c95ff192c36c4afd8b1223a252bc4d514ae282a57dc28301060b5c15c8a250a3d2be641987da95ef286457ac9db14d12bce03e82b88e031c0400247ad90521eb2578c04f05392bbe35d8a1e95db0124082807895d705ac0c44ae989962b9e1fb845695cb20fc3524ae3802a157c0634ae18b121b5a56fc5850bdd)) (q (ReplayFast.packedGroup 6 0x1462e385bd0df20ce414282e3160a046c2178c0d106e20c43be878f053a25bc5e28315062601440bb80d70e9a1dbc4be86eb0cf219c40fb442f85c60a145828339085e297c41b883910621df4404878f053a25bc5e2805102ee16f422e442f8dce0a141718b050b8a16642f083cf98462d9c19b82670cae1dfc40d86a682a301440bb845c82370a141718b05015217042e285bd0b7223f44ce854f0a5625a41bf8c2307ee22b4179809d0d9a30cc30a85850b42169452f8075005220dc288820b0f760f7421c870311c613442a4842e808b2ed402283cf07be1ba433986770dda0e041c18a19165a2ed4022811b0bce0e8c27b8339050a091c41b883110761df43c787f902a212ac2a5c71f18461f943b6854b18a6048a2a5c5f10bde13542a5875389da1caa255c24710761fe41b6885d114a12ac5c988db146223d20a8c24710761fe41c0838306da162442e88a509561c7c5c988db0eaa209c29e8150848f0c3c52f8b0d048e166432b8b668bcf2f24184837f182621721efc6f9121d046e37c8339050a0b8c582811b0bce0f7c42288430efa20cc14e8a5f009e01442c28599153e209c5fd84ef0e550f7e37686e9143219dc62683df07020e0c14282e3160a2ff43be8bc5099e1e542c48a5f149617b22f3c2f3037a0f3e4218833106906f659688a682370a141718b050672241c2c48c1314be0e0c1bf8381106e20c441d88ad0efa1dd44be87f905e60a744b78bc50dd23134028817711c6152460b40458df20e8c5da8563008a313c4228843108e21243be87dd144e20cc3c8881b0ff2243c62a83390db2195c3258a5f0b321614586856309ee0a143a9802d062a0c4c16a811b0a1e013c15081c3037a07041e786730c0d0f3e2c2850f009e0a840bb856309ee1e4c35485e70e3a1c1c399874d079e30523c9c67917e51d4e19c86d90cae192c52f85850b322c34142838307021d4c602850f099e013c14e82a10386070435486770f251d4e1c0837f07060ce414287530a1e013c14e82a10382133c0e186a90ce62ee23a9c5350e061d4a62ac4f705a22f241bf802c98a7007414280f701de0a84628c31702ee07da60ac4d518291e4e19c8792989f2cb45e486f9121e286437486731772157443185f710c12ee625586cd0c6217dc486479394be2c343c944ab8fde242a022c5630df213dc5da8339050a0b8c5828045108a210c3be88330f2225bc14e8bc514be00b436c8177009e01442c2859907060e0454f8bf70e320c5c3b581f70fc2192c47e84ef17f501165da86f90ac6313c59688a70dd2011433b8a190dda0bcc6268bb907bf152446e40458dd22cb4376828505c60ce445688fd05e6153c62686cd11c618542a48011008a1df43dd896f053a12ac0bb805118461c0419b83df09a210d2627c6ed0dd214fc4878a190cee2ee65fe877d0f2b0b8c4b78177178a0ce4142829d07020e0c5828c23099e0cdc5dc8599170e1e525fec38107060a141718b05067220dc52f87938db21c942cc86570e3101163c9883717fa1dfc3bc87bd09560112626c7ef1897243c624c6731215269617089a4976b21e45da8910986b139428d4bb5850a1bdc37a890f119a0dc419682df04d60eb43d187a10f3e1df43c8897d053a2a545e283150dda1bac25a80f102ee049c2de86790ce22ee449347ed8abe1fb2524c0970aae29225d8c9270e3e2ec43aa8bb482a313542f98c3502a124ae2a9892a939701f44e5433785c60cdc5e28702988f0dc45bac32d16e931161b886ec988705144a04c418972138261bcc37119930266148a9e866b0a1419a8c08987f1bdc4664c3d87a210e41f74c33953e30a42be4c2d985a15ea5abc58b186504762f785ed023a05442698b5698770dc458bc32d162d30e626185da986f0b7c5b94c3589aa28c407d85f29867033c2b5452180c2000c01d840b0a4130c609c804c985f30a42c04c2d827216025dac4cf176930ae0d682c6985304140248074881b0044219840d0869309e44e885517422322612c8ad174223f24fec48f0e050cde142833713f9269614289a4973b133c5ce421186761b64108831296d319e45b44c2387060e0449344ab895612cc2194b6f85162dba610c371183f0ccc60ec14f075d306e05585ee95fb165457e4c1989ce1caa5a8cbcf0bde1c9407b8b50982f16f45e785ed124e1c0c380848109e615a260ac85f114e23dc46e8bd51215304e2c485bd14be1d464ed86ec8247054439287508083048c02080d6982304945fb47598eb21c724bdc02b03ed046e29a8c050e3a1c1c399874d079d00b65dd82850672297c36c85850b3225ec60686ed108a210c42487410efa1e443fc8a95053a0c541898177009e00f428785350e061c743908bf70f961ccc3b8802b005a048c08d806103ee192c6084c0d981a2eee1428339177530462f980b30022135a1e7cbf900c2035c150812302ee147c28e83cf0e092eee586883710621df43c78bba981f158c1428339181e1bb442288430efa1e1c4198791056e297c18a81230b322fda607c563050a1704606899d11ce20cc42c855713192c165868925160926762e285c7050a0ce4606883710621df43c7897d053a0c5418986eb00a22672606c5c50b8e0a1419c8a5f0db216644bd87030e42249c4078c0d0dd62114421877d0f222fdc18a4c0d8d0219e432c497b850a) (ReplayFast.packedGroup 6 0xe0e1c18b068b9f0ecc07c83ac87fb173c1fe4bf18b7628c25f5c1a707220b325f4c37505692f9609f813906492f6e04a8156976310045d84bd5819203140978156979313944fc8a5b14652f1622a8c4108b127ee29b814f13f62ef63e885ee977718bc366494f8a6e139450f894f0dfd2ee625f8580976b04cc0ab4bb18cde18125cec30516e701c41554b7194fa18224e0c9c108652d46315845896431014203892886cb0d8c1b28028960b127c014442587a21092544c32304420ca2542c23b02c607d2525c37505062a2449649f785da25c41638047072e028a4e8c2ed058d1ffe3ff86a48f031b0c19c858d053a1e04280499d826a02824c9c5f9130f17ec006497b83560bdc0f24835968625aa3f2c52f0f9b130c4de47ad8b9223da3cac4e70ad51dbe0b0820f03ed0ff633b83fd13a11d5641887750ad11c7e4c386bc8e2f0b844fb45e385be178a373ca2713911a763748a190ce6244a2f3c81b0d450e061c086790dd5178e1b885e316f21bb22f1c32d172917864678a8b1191155630f86cc8a970b94610440d8a9210321e7c3cf0a421c642cc86550dad14862cd833d0db513e601b8c2b0019117626a854917522adc2f9859b188510be1f387ad0e390f3e19d83378cae1b62055c7dd0fa62f040558a12866b211442487d30fba1fe45098c1b1781004e009889085470b940a783b2847b15545cf41c5832a2d2a0c7c18f0c0d070e1e9849307dd07066148512833f0dc460e408b8ff217c2022c3f900a100ee01d808a805b168c287401d8efa0a72009c879176a0ce4142802d0026304c02286f9003a165452f88310f1e25f418a86ed096a1bac09381c0803b007460988c711d20b7c5b98bbb0dda26ac60785b917fd007619c8285003a0b8c60988c7066e2dcc376404598260ce40cf85c70b8a01142ca8a5f106225f437581c1850a20c43c78313047a0c5441b877d0e3e249c3a68bf109d62f6c06b817717d10116022819f0b8216e460988e917fe0b545dd8c0e833f1bb44218151906610ba022cc13008a0cdc376401d8b2a007402ac92514bd01161718285160a0ce442288430efa20cc3c8801d12de2f1452f86d9062a0c4c47881770b32192c3908bf70ee225ea009c3390d9e0a141c1838106e2004c37d88c7166e165452f8837106220ec3e9877d12fa1fe400e8855008a2f3c6118be516a216e42e08bea808b0be429a8543118a18ac366401d85c627da009c37f0df2004c2dc85c1003a01145ff837f0b7216f42e081c1050a0ce452f88370efa20c43c788391012206c3e986e70b8a0e0c611874902a2067c02a805d01ae0c5c0e181ed0f29070e1428a5f070601742e283810e3e1d5441b883b0ff20dc45ce84f90e550706456886517ce23f20cfc2a1038607040bb8bdb0a02178c354890e82a30a1419c85bd12de0a745e28bbd02ee015422e40458b2a2ffa00fc9250539007614282e3160a16f419c801d14be20dc41c88310efa20243c7896f053a2f140a8401d850a0b8c58286e70b8a16642ca85e1079e23c2009c37f067201145e4842f00261624418897d050a20dc41d87f90f1e3064374877d06e20e041c1828511e2286433b854a802710bc41d87f9106225f4374878f106e1f743be876506e20e041bf838306720a142f3801d003e05ec19a876f16a2148402a85370a861f9461187090e52048c3a487cd0e2e0a8c2f880d70026135c18b867304ce1a740f6819f03891f9633b8683115a219447188fd17aa2452290c37107020dfc1c1836d114223c442c86770ce6308c38481230e621edc2f88b9300c2135447384f10a411dbe1c0837f07060db42ca88a111e2216433b867318461c2439887b71726018447384f10a4214f460545e7885e20ec3fc883112fa1ba41428339106e1df4475876f00ba0a840bb87950bce308a3cacbdb0e551dbe374837107020e0c3b74793824617ba3b7c5e71762243a2f3c677121d10be52f82478b2a23aa022c339050a0b8c02288370efa0a7402d88ea808b0a141718b0507020ce452f86d90b3216542c488f10c96195c5b387210cee1dc4374884510861df43c8896f18223142016cbb506720a1427b8045048e16e42de85c70b822f1c19b842f177600b441b88310efa1e3c14e8b71062910be16f82d5184d0cde14282e3160a16f44ce424789ee2f1c6098c370dd9046e34183ff150a26ea028c4ef0a3501165da83390d9e0a1437c80450b7216f40288b4d120e153c08d85e710ba1b345d08b21114a013c1bf82d5053a1dec4c6411b8b7a17142e3828505c62c144ce837f0dce091c61188a5106e20e4179877d103610bc19b8bc50caa0982028c5c10b8e16f437c8339050a01443b7811b0f260b546068bbb106e20c43be87870f1e0a7415b8315007a022c4c980408f2717142e385bd07460ce41428bc90f26297c41b88310efa1e3c4be831506261bac33c8671005e1c7c3b8874d0f2a035c00e80f103ee05dc1504795800200f419a81f68f271704602842f0b8a171c19c82850b0a16642cd85df0bc2143c02787930dd62114423877d10360a7415081c10d511e4e19c8679124e1e4c36c8837106220ec3be897d0ff20cd460147938cae1c0a08dc5c1180a16f42dc828511fa046c16a8c0d0eff20cc4c6476f86fe17042dc885f11ee2e8445344ab84ce195c352442f8c2a1b3208dcc2510c9))) (q (q (ReplayFast.packedGroup 6 0x35ce3608d149ae308ac6b7c11506d135b6117822d056135ae014894908de15ea672c6bf19c9199e33386a29ad304246924d678a5a359602380a0962b04fc58a44cd87fe13342194d63800e25c417680471019358629e89f89abf16842c04d5d86ea1bc26adc6470bfe09441034d5982260aaa6abc805108e19cc5054a718b8229c26aac1950c361822618c13d1861354e25e83d708f5354604e82ce9a9f00240514d25826a34926a5c13f1a9535362c686d69a9704dc2be4d4981ba0c9a6a3c4130a551d7633d88948eaf1d743ab4d4589d61f826a1c09b0019350609d804c83b7076c00b4d3f86fe0a2c15e4d3d811a003269dca4f0dad34e60a384ce9a6f29cc4ed8cca834b06940f24d358136038402646f38fc2210c3794d33999634c64ed8c449a5f221414588829a5b125423e4d2b8a6e16ec2f64d2997de1b5a693c0230b6d349602580e69a47221c441884f110a348616d836f183d347e1008320896f12dc24884e09a3b27bc2c1857b021212742db4d1b82862b8a5dec545029e2ef437f4d19834e0b1a68bc15702b2042c00a80c4998f04441b54c5785ee0ca40b781b29527115422b849907e5095e12b803686930d0c1a449fb85b6331a348c6c318ad1a3e16b8a928b671a3c01a86908b5f16bc01285b286930d2c1a4453b8d8627ea055c53b01553456149801293071b0c4c14c8b8cde322a3c0c2850f01292e1698a4a929f1b0c4a749a58d8626925fec2e117f90cde360833682f70b7c0bd46ff8d861bfa5d6c54317592d561e68b549763185c5d84d138cf61baa612c6bf18492f8e3618be297d70bbc5f54cd9897a33624cec04b1339344622a84b908b131660258c589a1f23cc5ee88fe95cf2b9c28d4d0d8656013c15547658e821d940598431038d29161698a4487570eac2f94c118d823042685c5bd0b1217b2684c5c11431341e28f8d0592ea26aa681c09705d60b2a680c00700e933fe5538cc1000e31325d1c61d174533f602d82d7053933ee1ba870d13a926ee2e289ba99f301c418082ac99ef1b0419c86d899eb2a7c02389688a33146450f4cf382d60612678c3590dc933be0d182c694130dbc5044ced800e05a45534ceb85060ae2674c00900e9339e52886ea99cb165436b4ce38aba1552670c21504360ed2603c5c5180d315e1708c5697bb14dc5ee4cdf8fba2f0212fc25f0e4933762c489dd19b529560f48a5503cd336e2de89d499b30f5c2104cd78fba21144eb4cd58d820d0c141829c99a713b42e489f899a31bb4094851c8b3f1afc1a3859f0db5167635f859d07c613f2667c2f90d990f2613183c8999b02042e8851c93371f644be899a8397187400882e50395332e19986d899930d141d64cc786ea254a662c4790af5322e30b8c8a998725f43764cc1855a011c5534cbf828a17ba65ec3d9084132ee10a83ac8d37192434d86e506560eb265cc0e5064d2a4632586bf152132de4028847141532d62ed852c99672754658c14f14d932be1ea83f2995b03942c04cab8d7e2aac2ca8817106629a2654c3d507dd329e1ea8c6c994b1f843c28952994713b45ad8c5299430e1433c86f0814f03240638047014d327e038850e993b115c212845899370e2c64d81051261326e17382aa99330d6419045198d761462626c2cb189a0b22649c2ad055204446494c97855232561aa83570051324e11780289923189c4bf4c8f86060c1400b4a218a762882646c74f1091322e2a08b7699131754070857c990f153c2864c858942045401444f589e613d2641c9790f3317e404889868713193422f863686930ce41a483890f321c62640cab70bda17bc26680f9128131fe5458979027a028263ec6eb096a047c11c8926954723544618aa3115d13ae275828d0e0931ee035807301d12ee65dc857c80bb14dc361805d18ee1f4450947c588ce1f143a64c7985060b4c15a44d389a6164c62d4c77829a165c2f74c758276028a639c11100e931c60e282b5056e065404188608f3b21a44498883112e221c3ce8884838b23e40e288b683bf078c36581de879309a44a0405187920142637c11502120c92636c49f07dd31ae2e486e898d3124c23d4c67844e09f2632c10701cd318e08480e898c30aac15783030309317e26a8aba94df13945374c5d8ba20de43784c5b8b8217b24b7c2ef07162b22057c083015d015602a896e98b304d405149df8b9228621fdc01107f510c603e89de87f70fec2184c578b2a2ff435d86fe98ab0de44a04c538b921bb2628c4ed0b7614724bdc59514350486313897a823f047c09086ec989f092c13e42f185e2025c4d64c4d84aa06ca621c8330f4108fe11f8237075913ae14784eb0fc131061f08938986f14ec50f4c278d7e163436d4c2589ce16342804c2384d6307626a86a882f70cfc0bd829a98370cfc14d8213075930662ca8a5e933f1c4c4cf4c1784060ca260ac259073d30461a1837505060b4c422884b03771df43c3871305360ad40dd8c0f86860eb2606c209064d0dce14182d306e6021c15b4c0b8ce21baa097c12f014d300e31386cc97fb0d0c360805b0b2a0a743be883714ed2bee0ca840115f524de49b87f097f71b0400f86d897ef19fc392433786920cda03fc38700fe0ada5fac5bd0dda15ac1b680cb06452fce2ce86d68f03139c3c047978b862fd21a6c7070f2e0d323c0c05b0f01) (ReplayFast.packedGroup 6 0x71645181c510e938ee32588fa9c7333041654e2b945228325d8c8c9118a233c5d888d298bf0a14196831487eb0fd41dc8e2b1b8d2f661e9800c87eb0fd46a58bd91b8e380c362802c97b30fd46a583b91c82392c5ec83a11c76352c5ec83a1006a177454f8e4f1c2e185462f4bd99c7216e46a5836d17b238fc2238e510c4e37a2728ce171ca138fe6a58e3e9ca31bb44238ba390362e8a724c0131c8f36344884ba391ba243443c8ba3121d38e61c88d4b06da18547248e4705e639442238e389ca3394428783d3038600343178047189939263128e489ca339442bf4e478a9e391a3aec75d11253946701850e9c9f10e41f489731c9b011c0064e4b8df23902724c1c30af5391e296852b006e027420c800c9c8b01ac0064e43813a0032720c3f51a960e7471d80351c8138fe71f850e9c83177454f8e3f9c06371a71ec8bb119a21e442f8e199c32311271dc035153615ea71ccdef1c1d38de48d867b122d38d618082aa9c671604718c0e5001938be0ca893e87eb0fd4716c9ef07721604715c0e51c2b0f5400643f593de37b41dc8e1507ea38a637b839c87eb27bc6f683a1073a38a41fa8e0305e618bc488880d1c1138a64f785809c2b27bc2c08e1500620fd43128a2318ca1b9270ac03113de16041fa836d0c2a38a471583911c29380e0248e029c5738741cc4e29806218ac1fa482396361b621fac3f107ea00244114e23804a009c1b44e0d88720f441f843b98bfe38341dc8d4b006e371c18d86e5153615ec2dc8395071a0db42fd8e230c2a384c316891116363634713c6ed108620cc36c8e25919a0d0c4484e238d8e2c8a706c3b91a96383401b4afb922a21fc47188ad10ca2bec47e4e218a46107a70fc26b119938761c886fa9c372334486887910be344c70ccb790a95385e58d891098bf22ec48788a7121a23743388c5e9c1b17fc0188e0d0016001c6e380e71c0600946fe83ee9c1b38341dc800b06da18544f783f10bfe385c09f8037072a38563128e149c2f17fc1b686150afe038c01b83950bf638563178e1390f2242c48688a71a2638465148b8e9c1f1bb437583bb0ce6376a706c00b07e627bc6f68025000e21026e7cdcf122138066ce88509bdb04fc09b857e87730ee46f68e01088e00cc0038bb91c06143a705c9111c133634703c013117538166fa8073030200a2701c10501cd37ee449888d112e355c6fd4e0180660ee4005800707de00940738bb89bff246c53d89169bfb111c28749c5850a27126fdc893111a22545d8888880f30314063810b00f137e646088d3112e26944324df791e2139447e4df586c20b9c1544df3916e139445a4ded877200d4019800b000e0db41f989ef07e2009401380e7073a18ac2bf85b9098e356c37b89111636373c37688431066091c36b43b98772002c31583ef092615ec2e9861f0b7217fc315836d0c2a37b46f8c8450dd937be4228ded944e37ae48688f7121623742008a0c9bc30bf45b94dd1921a19ec48543b99ba217ec5dc831b01ba0c7c0038de10b72174c2ff8de9088e112c31783ed0a1e0ee40144d9b8606366a6f4c90f0d3a2114513890d1bcf23dc4858de5976223726f1c303055137866e88bb90636037418f800b000e15ec23584bd07de00a46d28447089618bc28783b982da0ee26efc5c111fd37762e088f69bb7170447c43bb8b8223f21dcc035006608c413f83b907760e2c11a80a700e937665bc8d9c9baf355c5d84dd5922a29ec48c4dd3922a10044714dd1801618541f989ef07e2126421c86250c5e37442ff8581063616e4372836d1ba61bb44228a27121a242c43c8b8f114d374e1c586fa9ba317fc2d984c89b9f1afc4754dcd9b9a14dc29f88589b9b239c2a2885a9b970d740144d49992a35226e4c52f0a5a130c65e467d832619f430345198fb61e1428c4dc797722a6c2c041a582fe06926e2c49d06c1370e04d85328aa3154469c80710a1e12740eb83651b83060c1584d3980e2360a5b2cd390765033e0678b648973105c25c445393de114a110c13906522c5411082089aa300dc0d88d509b7f161c37f4d4787aa14322a6c54d1a8d36f6288882b00e92c3e0b98b0e9b77024c1664db986860eba6dbc3951b6b0e5c01b4db38ff217ca6d8c38b06452f7e04e899292c7131c09f8962829305245ef4daf813a14ca6d6c39317ad36ae1748ac89b530ba43594c7d83ce0794112827c981f0ba468c4bf78bf20032582caa70eaf01dc0118184897318a4309420f8972107a0afc15f0476083c3ab496b8d022fda359c1ab05951ac635986b104610d861b0896a93fb2a7c64381111609250e2be857b01ba250a3abc19d0eae05f207dc3430f4620dc4228c0f075e24b453b821518fa03ec4fe4da785f20bdc00b4da58a9e14aa6d1c35b16213686317855905ee1b326cfc1a3001929ee33d8a7b1405367613582a29b3705fc1544d99802e11426cbc327026e03a21a9c35306a200a26cac45f1281364e1c582c69977086c65d4d9181d200a409b835b1b1f07f41904d8d8d822242344c6870d1200da1a6c21b0699318e1938321026e318a6c5c321064607fc6c4c0dd0051361e310868b082a184a6c2c5a50b4200a26c1c5510a213606038810f821e143a6bfc22b031135f611682ae9af7127c25085129af30dd44694d778a522cf24b6c96d1aa935d635c8375056d)) (q (ReplayFast.packedGroup 6 0xfb464a80291b1e0032337c34f1bc10fce4f58687074227bc6568cf10c2a0fcc1f880250c5618bc312800d0bfe205c1a7866e902f0c840b58ecc8cdf385c6e7890b1222243c43c88cd121a091c337826b12c6205a27cc99705da15fc27c479d91421afc457468787421a1c73f86e50d8a1b1c37a86f706563b8455983f307de00b472a862f0c4a3a5469784bf0b723a343ce88bb166e3b1c425890f10f23b2c4664e8d9d1a17742ff813d18993b863438e7f0d8a1b941b284931dc23a540164ee18d0e39fc372836509261b1c1f8862f1d2a3b52706cbc71c251a1e70686870c4e382c31281c307de12743138edd0a121b2c76fc5fb101939862bf80a28d0f3834730862b1cfa070c0128027093a3b742a7857b0b0230b459885dd000e288c01a8687040d176601a85d89cc3383473081c307de0094013849d1dbd37a66ee8de89dbf3b742a7857b0b0230b45958b310bba001c7508a22840f081c3234edd9d2a143a730c62f1c161bec70683ed0c5e0bfc1b088131dba142c7308d849dbb3834223850f153638342238ed30a1d3a8e0d882c69c1b0fc4312862b088e0fcc0128e0d13de27ac2bd85811d46288c5984edb914e0dfc7094ed982da0612744caa11186245c48e8881113222bc74481950ce624bc16a8a2c9ae735cc44b889310d2213c44181950ce60b741bf8a2d125d2a6e74a8dc7153600cc7014ed785da3b56156816d10193b4e2ff8e4495f7238c47e88970a7a2bea768c8eb0b2a244240bc8170d492e065c088d90a86239a767cecf11d93abe75788fe9d9f165448b4ecd855e0aa418280769d971c4c5ba4d319a621d9a552c1951549399636d8e65110a29dc45843179cca0c5c4424ec996f229ca763cc45179a1ba2762c8bf1236234443e854b10c53b0e459837111893a063768e810cf63aea760c52d1d6b130c2104b35966a3ad445f4ebf8096003275ec8c30b2a22d275dc8bd06e2233a2bfc13d0afd3ae61ba88b08aff04d42bf4eb79d4e1ba275aca19118109be1378230979b2f344694b9185d20aa20f9c31503e60dbc27788c886fb23e450f8860842b1aa410a86a286f721644398b91118d0c5e1a188b083e70c5418b837b06fa07cc49441c5916e228c464836f03893ace44f89f911513ac647688e71ac2235a757c59511cd3aae75588a09d5b1a9470fce1f10f13aae1b788c69d5322ec49788a69d4f3a9433988ad165a2302752c8bd165a22a2751c9eb07e627bc01280270b0230b46928b31000e14bc59585dd1d43191c01a82069a5f34bc287469580621a5274fc8c114be225a747c1830551395672a8dc71d1e143a74ec8b106ea226a74dce4d0a5d3a662978e97813a24ea74ac57b1d1e1602697c57d009224ea550caa11a5d3a4e47d8e8113553a461bf88a09d1f04e47014e8d8ba61754745c82909f13a26461837f115d3a1e1bf88ba825f0324409812f01892f1e5e388ba9d0b070c1f7849d0af53a0e461837111a93a0645f837111a139fe2d189ea9cab15ec72a8033153538561b788cc9bfb230c46a8899162e219a4dfc9bf0ce619c448949bf922a19ec48c4577946623121d0c3d507410ee617f82aa874338541dc849d1cfa0e842c2836d187a0fcc1f785a31b0a18940ff85ff137e15cc2bb8da5064e0cac64a8e471222294470749bf8c8e09646fe84c7137e00325e9cbd31b4938561dc849d1cfa0e842c283f307de142c2d18d850c4a39fc70a4b3390722024486890f1666242a73fc3f50302180270ace1706da391c70a89109cfb18ac1f74e7b84a2092c1184c0d872a303273cc4c9006d39de2e088fa9ceb00dc34484770c8d39ce47984e511fd39c645a8d15111539be52f889714d22252736c113022a0aba735ca69117d39a62ff8e5c9ccf004c70488c29ccb0ce419988869cbb01340064e5b91761d9c46643a18772127472d850b0b46397409f8e650bba00d41ce83a105e60edc654862f0556382a732ce5d027e0ee472d85a30a1612742e980371cca38741cc8ca90c5e382c17f8361055539961dc8e63893a18ac6544e5d8772396c6c285a30a16127472e83e90c5618bc70586fb05fe0d844098e61856206040064e5d877212740e183ef001239724b1ce1712c5397621c85829cb70ee4716c49d195d385636b883112fa37b66e886ea92c720cc36b89108873042409b80e687eb325415743b99c5a352c21c8e5b1bda394c1fa83b91cba070c4b14ded9cb616e4716843907ea0ee41b68259071a09441ca8e151bda039423981c3064e111c64a850f00d200a41ad862f12221bb445388cd1122304443c4e5f9822275272dc43907ea0ee472bccc512aa0032716ce2d0871258e4b18dec9bfb18ac31286949bdb191c18f8580887310e41fa8ded1a96395472d8009006e2ee42638e031bfa395a72dc3b907ea37b46a58e5b1cbb0fa40064e5b838616040738e59804a32a272bc1c31cae0fba72ac57b0afa070c7018dfc88730ee41fa8ded1a9600d472a83d50386003422384390a1e380c023857d12e617726f6c9ef1bda395401b857b098e32bc72bc0271ab5395612c81fb1ab528a65148d1297b325545ec857a9ca700dc25f8cac9ca32a7c2a780470a5d20d61738835055138ee6fb84e51c75393e36d859511de2bfc4784e4b9c9623cc36188989c971b0435f888a9c8314cc2958557133938fe45e86731181) (ReplayFast.packedGroup 6 0x38f47c2812f80e20c142ae812e9f23153c7c04f8f8e5a1af27c6cdcf0c561b1437c8f8111763e2e1238f87919a377469849d38802274a7c0cf810a593e1617685ff1dae31342fe8e4c9c57242c37c86c50c56185471588c31236239471b88d514e621145138a0d13920fdc29588fe9c571be431586151f0e3e1446e8e2b080223da7c2cda507ee38ae4868e2b1f093e265f38cfe9f0f373c7b1883112fa3e164868bc71a253e0e00480a09d233a4445a4f818a5633646b44f7f8cf623ba6b4c57b1ad2160a7bec91511a622b4552887e9ef7053c4314f7989ca23da7bbcac10dc9039e019800908ea039c2c14f7586de254a7b9c43f1ee2026c01b4f718bfa00327b7c8a111061bfc4284b9192921b8c0c18b909423012c5088583092a15f2737cd270af939ae7378e6b1d3d3db6098813b018d3dae08383689ed312542c14b4b916a32bc5a588a083030d540c04f659eca23723bbc5750eed3d9e004847c9ecb242c47583f311ed3d8e1238e5a951b03945468cb89e03008c7804f3191ca3c147984f6191fe22dc60f88c89ebf0244006411d823a2f027aeca0f1a253d6e2728f549eb330a46e34f5783fe32e27aacb6116d53d4e1bb84ce9ea311cc4a2463f81ba18fc6a44f4f973e340c5c985d30baa1f5a7a6cd6d1b09371679a8d848ab734e42ad8dc51bc13d2e295841105de20a4677800c821b042c08682aa8d63214c42a876710cd156e2ad8c9e830307f40c086b09e9309441914f4783f20c827a2cdc70a253d0e27288a0930b025c4c24f4186b63cfe0ff83268297052c5b34f3d910a31144434f3b87163ce61a98d8a9e6f069c01b4f278cbe3c9a79ac3551d1d3cce45e8767119d3cc6459876711893cbe08980289a833bf46a080369a9335240144f2786aa09e40ff818304611f2e3e58f269e5b039477e899506523cae2ea8203006d3c7e1bb8f1e9e531a0c20386049e4f249c26b81470be13c966c289429e4732546c54dcb9b16368c6e54e8b86ca1b9211ec5b9113a21542e0823d11910b9e1738413082236b47454f218b8a171c49387030b360d1c36d4cc988e6128a132c265199133ce10f8cf29e3f167c62a40b380fa02ca78ec09d08220032501c9151406246278dc06b0a252e3648c8b8d0d453c66460892f11593c5e40488469e2b36245398f138b822322788c55b12413c3e047800c887f14cc21f852c9e0301cc7804f0d86720a14189496b92d61c622f3c4d50bcd205e37686e9102e19cc3974aab90362aaa785cd8517713c266c2857c9e0b3c144724f0788fa32b257ccaf914ed3c162ca88d69e0706545c7828312be2fa273bc97d1986376c6898e7692c30ca412d896093bb27743754f019b0a144a77cc0e51df2255277fc57d0af6037423780289dfb03944aa8a890646160c6c28115092a16da77dc5a107e91dde5448d8484db1c943bb826c9a4f009c6934ef98b06125464a8e2d86460c9c128820887430bfc40640a78742029c24e862519512e8e5d1883887430e8471680a69def21d447c8a3511453bd626a88d69de70eec57d4e63992a3b32657c873032a22824b1c89514ee2342343c18305590e861d083d50d0d0e8665780a7093a30f46d28e630b4636142858585074213e47238ef312c6210c6ee8e129de717f46c285ff1c622a226eac87f122a22b40ca8dd49de312746544eed9532381a657c0a7093a32bc0538d8507aa3bb2777c6c707893bb6053857507422a243434e639cc6029a775c8b310e2237c44f8aa511893ba60fe8328814f0f540534e0381ce380c632802318c13b9e2ae8c9e9dcb174c2ea80369dc3131c3494bb197622342746c59511413a0600988c29cc3091c36d4e1591ba23ac2a3885e9b1f385445d4d899d021ba2137c35104dd2cce37683f11432205a137c1f904dd10d646689d5114d0fce27289f887e323444ea88aa814f1a1c1f98e611b1e0cac053857b17b2362422d84930bf60d6c73e8e471c2e24445998822814f363c1958e610d0e0fcc1d086150b722ecc6568581185a037418e8e8d0dee0d6c36286c70dea2ed400685fb02e216cc16380a70ba600dc12d825d050218bc4df86e9108e212c40d871307e21aa426a88dc87e3225c456881711a60b4c1d640a786b600a430a80a707e218bc69740a787ba00b41f68c73014e003c21a87b991ee243c6ab8dea886b245447c88df0e5e135429e8cc30f7210d2746c6871b1e39841f9832b1d1a17ec2dc8ee11c8e26fc3748ee3908620cc41189109dc3398434383f31b1e2ecc2c080dd1cfa009c37c836a9b1f398434383a11dc22f646c78d889dc33a34765c17306413a365d98e329cff37443744e618d0e39844aa893a9cc31a1c2ff8e3307421a1c541c579150539560d0825a9c2726fc3744d898af615f42498d889af322ac1ba88d095cb28643388ae495b326fc5274a7191c229c448c48179af222b2397c8cf06ea22a2365c34315fd111e102832887e71a1c1d083f3088e12742858d8509f3325456c83f4888f0fcc34384f9088e142436581c3055a32b40b6800c89f30fcc287806b130e0fcc287806b193e1a1c1d0881703860fbc7428d5f09f21cbc00644f98ba6108427c899d0a5d1cbe34383f319e2327c1d0850f102e070c2ff872f0c5a01ac30a8e61132e05b411a8d2f914e23341ba8e128e5f18c4181817f0e5e1bea40bc06b00e6)))) (q (q (q (ReplayFast.packedGroup 6 0x242c0a58910887323fc6ef8f5a82970e0c21c80e70d0e1ee41c188bb1b9e23ac2ca814b17ae19cc41a882497af2a8444b88ad10ca3a7c19c82d700b6007a3dcc0e707c7155c366414b870623ac2ca88bb1b9e399c5f387b9121e19cc4128837107220c441d88dd10be385444887d3103625f43fc84d50c2e016c37584ff179e17d410a83e302951ee62a9852d0a563d2c04f841317ad1a1e7c68edb11d6373c7d4443988723dcc48844398706373c07386cd0aa610e43438aab19891a1e07386cd0aa60e0c69386870f7212542db83611ab13dce1c18dcf11d63dcc7d4cdcd1f33165449d88f710be377419a8a0a9ee70e0c7c680e71db7157c36643839b9e1be41c18edb1f323cce16889171d9e3aec7998f7310662f9c2ab8305154226344544f9992220e0c37c8b4b9f320b446e782ed06060c145a58fa911753eae2a9899d0a593ea62ca88cd0ece20dc41e87870e2630844288aa510992d2e5a588b49f4f1cac07d401d803a03ea7d1c28b0fc21e144fd43839db60e0c37c80e71f221b32780cecf1e013dae2728c4516c32d8442143838df20e0c76d80e70d9a155c2a98f6b19893b6e48882470df23b6a7b5c57d1d420ab41558ed703063daa750c049020a01da6b7c2ed0d9a154c7d14b518aae27ae18586cc8707039c1c186cd0df23e6475080e707061b342958d270df235bc6478f81082227ac5a8849b0b6e044c736816d18c13e965b7886a870722ec75085570df2269437c8d271ade3a8436485530aae3e8c2c28dcf166e244472d88cd114e217c41e833305b6053c3d34331829e2cdc3d187f5108a067c1d98bcf0bea0e0c562832f066208e4268894092b71aec4ad82aa9f470aac0898077001236bc04e8829084225c412a803307393e86590851a9d4322ec37c85851d413e7e44688991e22221a7ccc8bb1c920c2c4d24f918aae26927c3c9af0d213dce45e8917119e3aec4308f331886307a5a5c8f31d5621cc42c88c7169626842a54a6f851629ba78ac2db183d3c462e08d309e0322f448b8ddb1a62233a76dc8bb1d43373c7c389109c7b392445a41b58c3621e2073c0e7036a168c362850f0afa143408280a712662a6a6fccdf911e1349604e8c4c836b06d43178f731a49269646688bb112223ac42f8371134937665bc8c3a9a4b06d431780e71702242c46e88eb11ee1bdc2728bc713a506d60da8eec96ff1c7c27e4a9791222a5c68a41b5836a242a501c23d087f2e0446e8ddd11d62dfc47b41b5836a3e6407386f70c5e2e0446e8bc711d623dc27289d2847b1bd448741b581ce1bd431881b5047a1bdc71e843f0aa635a429583d7097a11f401285a71a4a15f211ec1b501ce376411e8a029bb30bb407386f50c623b6c21f8d6902da0f6c320423d8dea26fc37b86310c2a22ec6ec80a9047a185453988450fba289c303818b12e201f44758cdf97ba23da11ec2b31192231c468823d1e2a14dc7c4884500fa337a6ecc8bb119a21e45e3885f1bb229ca501c0e70dee06d437a86310c2a230447888d3123226fc53988450fba289c5018a0d03160fdc4b88ea10aa614aa750c07d17ba23f20dac0e70dea06d437b8f851c7b22ec706c8cd10f23774453828b032a0b6451740e781ce242a171c2d505c62142081c0131109039e0738e47020618bc733410382063e440738e0d0c5e382a715c0a70a1938367158615121e237447b893b1aae272221cced1087133162be857b19b23902555ccc50af633642ff8daf001910e670b89110dae20e448788dd15562432081c439020535b612a81b6923b19cc48e493b8ce6243a34ac0330d2920d6418897d1d5110e63178e2b1ee610e23ffc8c311e6219c46a88991d0626923dcc5ff1ad214cc65e84c51d411a1e250866a88733e3448841039c16039e073862f1c7a38ac30a81031f221ee2081c3030c5e38ac08181c31d0a029c2bd83eb0cd6142c6b64103860617f4343893a81cf38f441a86151f3e383417f8e3d1c5618c42ac8f9f0cca029c288806b0a1a168478880171e02385c41a86150df60d84591800d01ce138422883f708220f5c2c1810308723bbc12e8fa1137e1ffc3024fa1877637527cfce2b0c623e7c05383ed07d219ac117822d148224ea7cfce2b0c6215642888f1980d624f241ace3d1c560bb478c8665014e20d42ac8da11e22143428888130b421bec7028c4d1f3e028c1738da49f3f00c41c98f9d8366274241acf190cca029c30a86310f72321c2d08d850df6060c41a4f1985da17fc7c285fd0c5e3a1400686879e3601ac3438d849c23246443f88ad1c223c624e0c9c10c093e6e4ed8ce49f1325c44cb818b06da28a449f4e3d9c7a244276dc2ed1f1138f671e8e2b1176243c3398dcf1f3238ac30a8631036a154c21f8e171db614ac69b809f05ce23327ccc62f1ee71b147c046419c9a20320dac6310aa614ac2088413087e3e142ff8d691ee606d472686410c8a0e841cc825b05023e5e1128227055d3e567c288a68ccf199c36b4e3d9c7a24427c9c175009e0ab271ece2b1f1a18bc45d811d1c793e365c088dd121e23ac1238ddd179223da71ecdcf15eb243c486824711ee2bd4684411d9b9e3e2c6e783a31f0a243c47582471bba23dc45386730a6e13945968d3b0e2a21144248657067a1f743fc8a1f023938ae4888e2b0c5618b400d8f8d1f221be445d8ddd1c92) (ReplayFast.packedGroup 6 0x18ac2af8d58952f0a0c1ba82d31f4d280e3158eda8f070a0c4534439914e0fce1458b5c849307a40f28249036d02be0a782db1d3e1e0c057411d88720fcc485889111761bdc37c891111ee23ac37b814b0b723e345018de5023a384c70b8f9a940723ac29b86bf1f310fce48588bb087223ac50188f70296176455683f3152e27440b881b287e70fcc0a585d9155a303c4cb807d09ca16e429b851d0fba21147634c0f89ca221c1b889d3111237944d24b978fba2f72501ce0d0872052c47583f3172e243c5018de51aad2e5e1f986fa94df217c4538a61943e289474f495b930220cc3f08a6112b520960a78b9687e7052c37a85d9155a303c1f9899700fa209447f8e831a0a343a412c6bf10490fce2dc8a6f07e6379467e88d5115e22045618a2b154933f659b86bf1bf21afc67e84e50e5637c21f9cb3707e623fc47284e513a50fce35f8cfd07e637e61458df894df37346fd88ff11aa22bc53788669bf7373435f8f1119fa13946f98df9913a3a346984df385163e3c50f4c0f9132392c2ca8f9e96c3062c4e8491d981e3e121f9c4e50d7a1f84396884307e631144624717919a1c5c42f48259f16244221cc439121519d64218c448873209447b88bb11d61be437b8675123a10e233ac4e50ce9209645d814b104a23ac2dc88f70d8613945b04de58abe00543178b470bba04f40998ae296c32d847634dd789f60a72412c8bb029623ac41285b90dea1b0c46a8f6b11fd2b7e3fc8ade904b209445d4cfd8d9e3abc69888c8904b0a1436088251ec51c6e3618cfc86630e8c19846818d021c6a075c00701d534960038d24844304fc1104d918c3238ba4bdc53712f5326e2fe8e688aa30c042a8422f8f7208ba1abc35719352e263618b8888731b0c21c41f38d7607ca31fc63f005135060728d4092b71ae44ad49d38a7a274a075cd9101d52f262a18bc89adf0b7c781422180620882275c6b909d501762cb805c89a714dc26943fb8c360fea38bc6c30e2d13e601384f89537142c54d4d6989ee38ea4bdc6bf12f5353635f8d4c9a57161c69542eb85d63d3a1f9c53907e527f67298954845f08bc4fe4c8589ce36fa634c53d19a52fbe0d8873895b70e8c78a49ef8b461432442c4c31c410f4e1e98c688f7308bc642443f8e061c64493843f0df919d614286c30b2a2fbc52f45e5828e17947d045c38b86051c2f7443f8cea065c303437d86ee1a1437841d58b822b520a5c8bb02961ee437b80e71f5207541be843f110a27bc59b8cc50b0a3e042ab85351216039c3398fae93df3ea448748859f0a2e44555443f8aa614b43668d69191e12dc4f7845883ab039c0a58fa90f720df437b81d51f223e020edc8c5111230ec42b41d58dee154c29686cd1ad212dc4f78bc31b4e02f4186899d03b607542be89490dc61b7c322823086fb3ea41be890f087e242a1bec0e7110a0df41828eda86fb052c44286f71f5237344878d6f06fa22f445b8df31162214c44d86730b822b6c6ae437d9b9a2cdc6ab8e0f11da23e46ed88a9108a13943ee837c9adf052c3dc82ed1f0a2e442be857b1d4211cc1b282aa9aaf19cc56288450f0e3ccc47b8673158a21143ee8d5710aa3eac44e4d578f0e217c74f88a6910b039c7d688851dd929c66fc88c0910b0c2c76d47b981ce35bc3dc83e306160c1477647b99ade052c37b8fa901ce1ee417c86cd0a6a157c4858dd71aae23dc6eb88eb110a26fc5398845144e13946f28a709baf23046fb88fd11a6238c1b889d29aaf22dc45f8dd7116522164648d5717611ee648580e7029635bc7aa8aa10f7222d444286c31bf51ee67d4814b0dee1ee27d9c32b0c921b927d5c08317b935be6b78fad1f6615f42bd8ea11f560bb476b82ad02fe0f6c3004fab9f5633127d9cfad1ade3ecc176857d0af63a841ed860102da0ab27d9c14b0dee3ea44df8fb3158a21143c388cd114e217c74f88f69f67373445b8df31182214c44d88bf0b822b6c6844fb186fa22a2799c8e7118e216474f88a09bf722f445b8df31e6535be0a580e71bf635bc18283e312163d561828edb140535be6fd814b0dc6161437b8fa901ce3d546b788bb137e2cdc48788eb1f5e151442f4faf919a2b14425871310921fe442f814f1b3a17d426a887911ba154c4bf4f558dc616a42c286f71f6622ec4df8dcd1eaa3ec47d74fb385da0aac51180769f6323dc56288490ff221143ee84e50b8217bc42f814f143e22727d7cdcd11ce231c42c88ef0b8232c46844f5591a621941dd8cb114e53c762a9852d1e3a14aa6fdcfaf1f52039c54c8fad17ce0be4366855f1bf626fc47588f709ca22ec6ee8f549bf3234c1b88df89f5f052c37b8fa901ce3eb4776830b07c622ec3dcc9bf15322a8456287b910893eb60a586f71349384648a89bf1c213ea637a814a9eeb1d1c06b4add95ba239a621c767188630827b9c3c103d13d6e7ad861b0c2e21fa7adc8e30c3221c27a5c97513c13cce45f85c116d93c565eb82db109d3c4642a885b0b2a3c42780cc3b16f226aa755ceab1142231c42c82db11ce231c4508859183e26864d08e9f85160b6c7ba4d5987ee132c2274bd785a60b5c42a4b4b918e3aac78a88a0906b0a2c44e8c1f10a1209641b87b98e560e0e7bc88ea8297373c0a5868707063ccc78043839222373c3438b4a82970e0c0a586fa8d0f0bfc1838e668297)) (q (ReplayFast.packedGroup 6 0x15e62dc8119108a1e1c2bc83291c5f229c448836d13ff0b4c4ff4e218a5614b46a48421012a1b8c01a839f064137ee4df81191086211c393881b0c6e2e326f8c5f3134e2b526bcc0e51a2e02741ca804d0646044403d411982321cbc08c8ad51af13796467886f11a2065453d4d5d8a5614b41eb8d57933a160a6a4c52b19b215ea664ccc91a831b3c37d424d849a079a666cccd17cd33260468cc91221345e5f382f9199b2e4c2e98db6999324f40728cc9132a0c9c7958a8c99931b8c4a28473195932ae17b85fd0bfe003441480e5013a0e5c4ca87d7059528b62ab8be7012e174c38fccbd0a5d023604688f6869328b4375401f803e1b6a08ec71f0dfd023608e86f901190476485808d06921bdc475853705fe04741a782ab009e373c655859514261f3c4be8cc39276282a655c08d18b71bdc488434986922a6462d8e1711d624442ca86d7106225f458c4c5b8dee02321a4c08d0dee23ac4888a99023a0d2448588a7121e19cc505889105062e221a4c3a3061e0acc1c582f3135a3ce403e847f0b2a14dc2e08bdd0fb61f7441987f5108a2afc67286db0bde282c4d5834d023e090c1a44b198b82384a4a5c6bf0b2a1704376894b14251e9e23b858082f715ec2c180dd0b6d023604688f681630dd458489d5124e3c84381883d029a0d1c3d3408d91d605ec05886f5011a316c58c830518bb14dc46688a71222377468b885e98b705ec05886f5011a0bb458cc53709ca24446e8859518ba282a4aec9551dfe00324a1c28f0e092476487890b12222374655890c8163023405888eb1c2e26fc2e086e9108620cc6728910816302c4046811d02f60d646cd84b3016205ec08e835905da2c8a058c0b10df51f661538326816302343ec84b3011a1f6408e817b14460d6405880dd1d9a33cc64c88eb030a08b467885750b0a038c30083d907b616cc1768c4d072a01f401b84c9099614dc6ee8bc10fba1fd42f647d9811a180408e817b06b20c0c6f182ab030625247168eff1d4216e42ec8de516322e0464c89bf06da1f263788711908a1f747b244b39216243c43c86191a5d04664df86f0816338b41938027004633cc731408d8bfe05ec08e8f71039a17646f8811d02f61bd40588f851ee21a5c6e7808d0d120734072839f006e27f45448323097616143dc827b06561ad46fd862b0d8e2e04488880d009e1c44509408d839a16e40728119011a2c5409f8c311b9a0cac64a8a83009e11fc65685851bf612cc27289cf142610043e787d91f6107360728a8d1aba160a058c17b1be204747938f7101ca02c42ec82030b0611cc6a440b1823a05ec6f886f5039a3dc407283030c5a1b3429a8dcf0d2e02c41cf89fd1e463bf4191858508fe16e41958dfb09ca1f2412482ad1aae00640278427142612cc3e787d91782333404388508f930a9c026807d09ca2f043ed895b122102c608e817b1be21bd40e68f7101ca0c0c31686cd0a6a3c9c6e786970066046404689431a8215846f18249192e013c21384df08920cac007847f0cba11cc66485830b0a16e425988c711422b7442c837505b6330c39e80b0896713944ae89cf142612cc3e789810fb21fcc7d886850e4a1f2426b8c5a839b17f408e800d039a0e5448e41cd9c1a1a2418185fd006e27f423b81cd1bc60ab43dc8e4d0c8e0c644cb41cd9c1a00dc07284770b0612ec344862d060617f47108cb9055618f472686b5039a25c2710ce0d006e039423b8583097627f4344862d0f7239d435a8319039a2742706c3970132265a4e7c4e5139d37ee46388a111e629444eb495d94261f3c3e9897d106e1b6c4ae494381ca00cc0468d41054e32e458a89429a8303940268b3d1a810236031808d009937e61958a5092bb23544ae88ae9be304740bd85fd0bfe18fc37d4dcb99e606141158cb88c7f0d6431f8f57001918fe4a48cf10cc218fa6aec4731929250e07289431dfa160c18c84731e5e0aaa6abc063017e013268bc4e50b2a2992682cef901ca2cf471682a5009932be64a802901ba38b262ec84312b71afc4ad4c1d8c2e30724ecc287000917ae2c283ad07660cac2f589d90dc92d76544820892bb377c6ae46a1880a18122f2c0311a2d15fe170814f0be61a841da83b3067e0d041bc8f528a7721cc16f88a1195e0df61418be882f722445ae8d050d9e2a6408e88eb121623dc4668ddd1276243c29b805d0a7621e430c817b108a0e9c6848c5d06fa1bc448684cf06da082c6e589490bfa11cc2ff8e3282f709ac30c82df00ba14dc272877d0fba289c28d818f080a1ba442388491096206c3fc87130d521a94269857f197633840bd8377051217922bfc7210e32203c37e865b05122db229dc8f70a7621146848d5d0de22434453836d05ee368c6e58cef0bfa0b24163894908e600342bf8d568a7723dc02e853709ca242c3c387dd1eca2f7428d862f00fa101c202895d114e0bdc36682c90abe0db442f86f105c2053c29d8ccd1096164c1e4871307650e9e42288190fea17cc37883a70d51355e0d389fc92bb0a0c1ba82d312b934164488b5d122223ac2ca890b11ee233449d8a7713b6282a67ec55f13d718bc4f54b5d8dea2d725cbcb970fe9315e1648c57059d303e16482cf05ee06ca5aec891122223dc47584e5119a37741238537177a29dc42f883710761f4c3ee87f912f63d9428d85ed07ba) (ReplayFast.packedGroup 6 0x217c5d68890850302cc37a808d199a006417b83c70c5a1a5c65586cd144614d41408d490a66027c01b84a51a5a33040c1817f195e0034012847f08d6136c77f807709921614155866d0d5e0cac0f3818b1216373c48886db1066210c37485c70dd6244442f86db106e20ec51387f90c0e182c4668377029e17d42168ad29a930bdc1e38ee49a5b023405986f5199a1a4647588cd1222165442f8d19106e1f4c34888909a3329dc4484ccd85ee33325fec3f10e5e1bb2558c8490ff2210c41988450e821f4c5588375199234642ca8bfc9a33219c44c814f00b602d25fecbfd0bdd3326725885911e6222c1a1870c84d314ac2968d5d082609a260ec52b0a5a33646ab4bfd829e213c53b8866975b0a0c5fe4ab1915e2284428869111050fc656a83f0875722bc53b8882835b1abc0f340b3875606b455880b3029616e4378884510961e1c3898cc9183a2eb222ac45708aa12642704bad919e3aec43d8d9d10c12ac65d6808d0aae0eac0d680b3029616e437888450f0e3bb418286cd156233267be88c095631bc44258713108a1e1c5588c1d954a22ea558c8cf1d7621ec45488bd05b209ac5b783b300fa050c5584aa5919a229c5528878975b0eac059808d0c623bb4576c30507c50eae059808d0756154c2828abb9006269215bc2b716de3ae2557ce91118e21644458b1711691bc67538ac31d3a1bc2401c62f16a10eae1d586fa8b4f231c42c82db11410eae05983ab029606b42dc85a7118e23c442c88a11dea235c45a814f165a152440545a78b4e233c752891511be21840a788490a8613546d945a7921e19cc42f8545119a2374754814f09aa202a1d5c0b3029606b42dc808d0aae0c2c1f185a70232229c4df88451216289c40183f70a5e01f447588cd121e26fc08c884510921fe4423881b0f0e22ec5b788dd0a8613541d58c1c9023046442287870cb7196c4534757918e27fc445465b95da23322d3c6cf119a242c475890f0c66185433988bb1586211c424881b0ff2229c46e854309aa2eb463b8abb042a204432d41ad8df602cc04685a7035a29c477682ed19fe349476b816d0ead29c62a9809705f20f8c5578b90835b169c0d6808d0166052c2ea85d30b7233242ab852514e227064e089709993169c00d81ad0166052c2dc808d172229c4662c2ed0c621b32538ca71123b231c44386c3123929c65388cc511da23bc42c8ef511ae053c2a48df0998b26fc2938e13108e212c40d8713198a004c0ed86c3184621a2662c8b3184621b25c8c2eb012e0be469280788b4f0234059814b0baa174c2d385570a4a2694542c98913831f5c4cb45a785ee02cc0d6808d029617542dc8ee50d9a069c30a89bf1216384c4228a270c0a0fdc297809d012e26945c88e3902fe180470183db0b0106b604680b30296169c2a98ee50e3e3e140d689a4923b004c45841ad8aa6025c17c852f0596349420881ad00191c7e17b8bba8b4f02cc04685a71f0a18c44d282f907c5169e04680b3029617542e982f70b4e16a62928f370595169e04680b30296174c77281a70b4e26942ff89890bfa390a2d3c0970e3d149e7ad891510f6187446f43259236226448b88811ade22ba134c99d036f160c696857c816702cc37d4167923a23aa059ccc91446059c05984b3011a154c48585570a6a0c940db40b39992023451181670aa6242c2ab85350b6609a405983258b720832059c08d137e242c4f488cd121e21e442f88dd0022053c17284d51846270440c83f70e8202cc299420d919a243c486885f11ba053c26a8df0836f02342a98557144633142d385a91292077c4a2807707ee06da0efc9bf1216233448788a711ba0dd430b820c836f155c2a980191c8214cc050803102760c9477484f915d608740db81de84d30bdc1e382811dca09a2140c52707b2367c50a426985ee0f1c2ab8553003214cc04f803704d20f6c00681a30d8a31f2134c57b0992169c2714167999202340b38269050216e42ea80a10a5e0fdc25989bf02322114424884b144e1fe4389880312fe23ac4df890b119a243c448885f0c0a15142bf48038c2a181448542818a5a35744ce80a10b0615f40198d2c84d3059c66485b3011a09a41408ee5072a2d14294808d1dca16e400b8803150a1b1c5494b45968a05c41674a9388aa0f545494a85872a1b341638615031628b64858a7b1219200e4df85b90ee72334232c9e9121e243446e8879143220fc61142818a560f64006817102e611942098db712c20c84113828088cb14b43188d490d9a1b8c160832084d3023466482f70d9a18541e38ee504d10f1e1ca8d1884d326fc29583f707b20034677836d041b242c48688031419059e664808d02ce345c25941dd85a60b64434416799920c3c046856306160f8c30a862f145a26fc46681dd06b22c8c71a8de3001a2d140368183078e01f44a48caf1ad633c423f85b90c9204646fd88451086211c3c3872710362e3431c88a706ea243c35286a304d2129c23287c70ee62a14106816705790776664808d06160f8c31788cd145a077400583d9168a14ac03e85b9023221143c388a715db0dd471945798dca128c4a241dd919a16cc300816d02e638842dc85d30baa046401b8cbd108a14bc3c3807d0af207744a485750dc61b7c73d8a8883bb23342c08aed01ba055c06481dd1c5e3952719c9ff1121))) (q (q (ReplayFast.packedGroup 6 0x22ea23ac83112fa3ada210c5fd084217fc54643f1801e0234100814b0baa174c17983bf806e0e444148c2b1ee10c9601280230cd5080604682010baa174c2dc84df0aa60fc43488475064a003c37c8dcf11d6385c5118037071a1ffc30a86cd077e0c2468f8ace8fff1ffc2ca88e4922f289c51a48e595b21b5a3ffc917110222bc0ca8dfe8fb30efc2d34201811a137c2a983f1064a003c134852b0a5a1be404a84130822284401b85b3001a0e341008321078205c44b0470b9efe23b226fc00f0df21a440b383f18d22003c04683f10ba6175426f46918dee003a2d4c38f071a00da23ac08d001e1bdc183841908ea1be40b3808d001e17542e986f709bf17fc01b838d1e5a3dc223ac08d001e0c1c20c86f707e21be40b343f1801e1bdc2ff83f08833154c5dd43f1811a0c9400788e5001a3cb4072838f071a265401b4325811a0fc4192800f0dee392c007838b07e21bdc179808d1726005c163818b105205c400681b30bfa0f541ec824f06420cac37c816711d6154c78e8a9308a216e430a84cb1bfe393c2ca883b0ff217b42a2886314f621821f8c08d001e0bcc4d6809f071620a46a483c719de00dc00684750832160c2bd80dd0dee16dc24d84c90bfa1be42d9410384ea069c0f340b3832a21ba007c10301661bd4007814b0b72373c0d0c1cd1671040e05981030dea003c0a585b9034236246e781cd908620cc7b1891083430234059800f0296174c2ea8f850c5a25fc2928a8482070234007814b0b7202cc0d086f51c9607341408e810026040c48e886d1136304459c42818c5a2d420e6ce4b0ffe2ce4421884b10661c4c7328595155d068654c808d001e052c05986f5039a3a040d08a71123a040c71e8e491562214a0d0c00f011a006c0d089a4839b17542e9862d05ee16a436641a18aae2e42007c0b3050218ac04685530dea1b341f8800f191e0c145498413082205ec1348a23122218042dc85d5006e05b40d0832b1c65068676680dd0b4d05ee2ff800d01ca07342ea8d77006e013415285a6801f0fc414080b3011a154c31586cd0dea003c18681a1122205ec2dc8bfd108620cc475847d8b2a35aa0bdc5530c561b3437a8d1d0a5a14ac05e841308222f0c26f847d02f5169e7a48326834302341408553016618ac36683f1001e0c3437a85ff034216e42e985d50bfa0034796836d1c9624442d385951d1a1bb446388731822222a2d3cf2d006e0db410186ed1bf232e2248c32b0e150fc604682810aa602cc31586cd0dea0bb46d383f11526288c2098411001a36dc0b98321168a2c2c294857b1a3a11f42488bc287e302342ff85fd15563c72140c0b30dea169c1f8808d001e0a04192869112c616e45fe88451092289c3fc88cd0fb223724b1c08d14460c9460e88e50c0205b43648aa691cb0f6c1ec8e028fb31f6447688ef10e625b445047d99c2a16543ec85ef029e3dec430896d10a11a4648b88d51102239471b891b115e186c51a83751451169e1f8808d001e0a0419280b30dea17fc2fe8dfb0b72174c2ea89110d22231c42c88a10b4e00dc006814f06ea2754101884b133e32e2348c8cd1b9e1a444b1872f10c23b3c70a8ad399621bb24b1cb1f1c2a16543ec88a713aa065442288490fa61e1c51387f917d2355435d842909f91f664358cb310991a46782889f10ae385465943f1811a003c14083250aae0c1436686151a5e17fc2fe880d0757018c00643259a2e0bb467f8ed719e63a843ec4281850202cc37a869085030a04007808d0aae345c1d5832511da23bc43988a111ae222c30d8d6e8757233c44e88c510de2344443867b0506186c16a8195146a379440385b90f1a2bcc2964325801e02cc37a8281011a345c192859507e216e45fe88451086289c419896314ee0eac4498869111225b630d8b8e87e3003c05986f50502023468b83250b2a155c725852b07ee34644538db31062224c434896d11110c9648b88d51102239430d8324850302cc14088eb0dea34b404685fd0bfe2aac1f84ab18b2a2b4a555c5d50ba600dc6bc800c87e302342fe8aab16163332140c0b30dea02342ff800f1a2e244414085b907e2231c43988a11cbe222a546c00d085b024429743f1919a165445389d5108620cc68c4281811a155c0d0c52d01223dc2007ca8d011a02cc31682810aa625fc5a8871f0d9a288c37a826905a216e42e985d5159e00dc0d0827502da078c0078ab1085a23b446388a107e20dd46644ab191e6245c43388d507e215145584a8d811a02cc31682810aa625fc54c8b51195617fc37a8911151a16e42e985d5159e3cb4072803706da094419386ed0656210c41986db0b2a3a3466488c6959f00340508ace995f16544418ad310a12a366ae800d12aa2c2c6ae8a8c850302cc31686f5011a0a046ab830316a2375c5118aa7030605fc6578601004a0f6c1ec807705560cac6cf8e030b7238ce71088311c5f25f45fe4e219b9e3982701ce410b05367e48b886711aa22bc48d814f05b6367a6ebc0190bfe17f46eb4dfb8bfa17fc0e6800c9baf003479680e5039a26542ea87d7006e09d40f34d578502355c0594db385060d0c1ba82d3131a20cc3bd87e11bae1b6a6cfc3751eb935ae68c88cc9aaf23ac046862d16a21bd4696c42d122133362ff8a8d951a0032216c42d11992eb60c4824895a73e1c53b442d914e) (ReplayFast.packedGroup 6 0x203264bcf6d0ee52f0630a89e90abe26e23dbcbcb1d511cee09e85dc8e131c243db84e51782146c39d8003081509de0f381e504ee0622207c411081e17720d1c763034614023b1c4e709ca23d23afc1a904e6079a2dfc90118a223da0d1cafd0b0e24220bfc17f03460792201c073060a15746c080c8833b0aac64b8073045a00a2017c19d0ebe1d8c380802f09de16fc201851a83772ce44ed8e6481f70d0c360837514ee03ec0dd883c9a331e1c07d4d178b4616f445c4cff8316182a5cdc6a11735333632886530e392fce32a8bf2999339b47664cb985ae007a659c0e3036d226641987911ec622623abc757114132ae463888b162e21625b2c1ff0c8d173e2e78b6489d7182c15a840509d5319632782670d4912de0a7885688a712dc2294c5f916a3aac47940af815e0132314c6291615317677a88f087af0f5c2c14c37886e1ad2615c24f06412f0e487885f10f2387c3f488cc8983130444843d7897a0f5c0db4baf828a133a245ce8b06ca35f2243c48b090e17b2260c8a71b1e13020f0c62903c107060e0857c971f09e40c181e891332e3c44c42b180e20ac2598c27903d208b435a4a23944631947bb8b30972303840db48138352204c3094b8f9186317c46a4b5d80d62bca5adc5a30a252d160358992961706a43094b05829a0eba579c3f506aa087c1934ad9829e217a057c04f015e2332409c5f9083d1096409899284af109422a410f82ae042c087424d806e095c1264ad7801a2abe03285109243157464f8071060a3d342ae83051242029c3664519906e20cc3ee851916812aae0e18580954f156428249a193423482549c1c3194e191a53dc3031e6902be42f88a7117602bc47b49b7994e029a00fc6c1003d2656582880c878b0f1446347d9860a1fb227fc30309fd1dce08681568a53387c1d6446586f623c2129c00f08ca17ec2fb825301c604fc542425384a61be429482530dea003c30f85f70bf617e423287730ba6264c01b83951aa11dce2ee85d9001a130c25d84c701ca27f43098a5f1a4e06ac13d8c0d0f721ad2349c1b10c2514a612986f904a61bd4007861f0bee17ec2fc84651326039451480350d1a17642d386930a52184c3eb89b68a5314a4291804d054a1b32349c68716163c1a05ec4170aa62a4c29786cd017a005a129c693001e17dc23282530c4e18943b985d31326039401b85a70dee0cac70b8a7b1221094e349800f0bee17ec2fc84650ee6174c129800d0a461ce407287d90d991dce349800f0bee17ec2fc84650bb2003407289fd14be1bdc1db8d2713291a4e3b9869293ff1e1c4ff4773801e189431385f708ca16e43b94a29873e297a349c00f0bee17ec2fc84650b721a4c261800d006e177407284170a52148c2d3804d0d9a0a94088807b06161dce5e587728d27003c2fb85fb0bf2119412980350ba6131c006861301ca27f452f8585073e06ac6e586fb0dc628a2129c2530fae1a4c309425384a600dc309800d136f093c4db42539dc2094c546c9b700192a160188a5e94a329443744a7b9746388253cc83114e325f421a4a679c4a1b6a52fcb5d065126561048cb8903b1ffc00644c191ee229c347885e88cb003c23286f50bf617dc4c980e512aa1ffc2c18d27006a11ac26047ff81ca26544aa4687804a2072232c00f0d0e00d42fc85fb0bee003407289550b0612542328d27098316dc104811519711196343800f0bf617e400680e50b0612f42608955092a16142fb803500661ffc4a489451972087c37b839f1b5e1194514c36d0c260b1415f804d05521b34027853511d63de454c88eb0a022f2c3e7897d0dd5284618487ec88cb189c3128bcb08c9267e0fe83268d0f003c2fb891d0d0e03944cacf6914cd1a4e12c869292db18dc78b86ea92c7239c46389d7114124764c9800e91cb0c1c0d4827303c1210637b86908fff003c2fc85fb001a039477e8955151225223d9cadb0c111e0e62e88ea8d23373c348471b8f062242232c8cd1bba1192348caf512211a1e007866b92aa264a304c375069113fe366844103cd13a617b8ac889c300dc1e3c2f7078d137e1ec800c88eb3a8419344218c322872204c19506910fc61418b5a878b232444e8855077f139461b41b591ba06d448543918dda276c36c433d8296229a19dc22d031108067a188a282cf0a0c38d414b86ea2332046c72b05062242007c08d0402052c2ea85d30b72003c19d81670aa61be434888eb006e385c3328dcf0d0e10643668615014e1ffc5388d250722005c615800d0822114425b84e1093600944204167801e1be419d800f0dee059a19dc08d0402052c2ea85d30b72003c28b86f7067a154c37c8dcf11d61a1c20c83bf0d9a185470589110bfe17f4406800d009e3a6c03183f71d6e0cec4228545144e218453c8864867723ac2ca8dcf06750cf600786f9001e1bdc6e783f1011a08040a585d50ba616e428b88eb006e1a1c26f85ff084238541e28527101a013c4888595067711d448586db0dae22ec19e833b0b2a3adc45383f3108a212427487d3144e1fe427f848d0e061c643d98baf03322b5c3048683085210221e2c2730bfe16e42fe800d1222165423a86db0dae0cac32482ab0552019c0c18b3f00520f1423982591ab5108604682010296174c2ab842089bf003c37b83f10402052c2dc889111d624442ca847514be)) (q (ReplayFast.packedGroup 6 0xcac6cd8b1513fa2fda440c97d19b51ac642287870fba196a2cfc5850662167c5a2850e8cb72bbc4fd459f86621b2421244b58f762eda198c6f50255097e53887f08257187c5408aed0df204ac68f83310df2233430f8aed10be187c5768b1f1a3e373c45388eb06ea053c2a2825f19b6240212fc8431092212c41987f90e26167c36b85ef0bea0ecc2448ce10b7a17142e3871904be21da198c86711aa22bc4798909029e1514120c5bd14da336a095c61f0df2373c5408aed04a62b2c0958837108a1ac472d888111aa22bc47988c3163a27542a285b9066224ac798412b922222ec6e787870a2e23344de8b1f06661d9c32d8c430e2a20c41458b6f12fa1e3c698812b096a0902565c61f0df2094c5408aed1d7a24442ca8acb118e1e8419988331c412b2e2ca8b4b10b12a0647b86f91502094c5a686f51596233445389d710be21243fc88450fba1f4c68f8763060a1f645c0801b0a3a17bc03e81430182013c480898f11d52b2e54082530dea347c37c8b4d119a2abe0548dcd029e17bc3f8897d155e27544514aaf81521e0a540c6f90dea23dc6e789bd039a26aa51bc5c9186927fe1938321026e30523cec36d064226f23b1c79d0ec6239a4decb371d39263e61289108f5b1bac37487ad102322941ba88ca8f3b1d8c565477990b628dc46446f186661b7232dc89d115e1e744288c4311350d96316897e859b2a246638322853f1b5c36d8485042f03cc1a641db93aa0dd44ff884481372a840ed85b912d201f410b8e650b0a2a7c619804f013615442de88a481370b344c7809a842f20dc32d883c83b7153c0ed804f0a1e06ee2c281ba80ff153c03f81758a1e144424e83ef00120f445a480a1027a14aa03fc54f00fe16e46d28969008e36f403a83d1004a0fba03fc07f0ef225f42a786cd060e10d203fc54f0d9a0c1c46680910a9e1b341688307009e01fc72388910032085c1a18867115e053c1418375053e0ecc0ba825d03c6062c5f48787108a0d9210bc71b053901fe3cf897d00fe221c4ea888280ff1c6c723804f0f461df43d287f90f3e25f43c38c29053e0a7410b836511aa215444e88c500fe15243768385190216142c48c871556232a1b2c34313aa22ba0edcaa103b61e8c2a8877d110622745cc889a83b72ce4422877d01363a0c6fe409b9542348c14e8343067222c2048c54f0dea1bdc04886cd16a225fc16882f7013634b41b285850b56168c37185f70bf217ec65485111c9a3a6c4b4841d0b72176c58a8aa10de22ccc42487f910be35dc0ed872f9752243a378c7a50ff21544452889f10a222b42de8ba88aa31e7c4be87a30f0e2ce45d382b686cb02445a8854f0d9a0bdc04d8d2d003225fc37b86f5190e2a7c0e18c2f06ca15441e8841d07de0094013807519ea176c018827d0c1e078a32dc7870e260b322a8c52f0a5604f46ad4365995200940138075000e06220efcd5d1ac9026e2a780910d9a0bdc4bf8b510dee1bd404d8c870a2236f40eb8c29000e002402389690b7218047a08550813702445a8854f12fe1b3417b81df0dee1bd41f6809b12e625a420985b906ca176c1cd81390aa2251419143658b72077c1f686f70a9e00b461785d518522ecc1b285519176224442f86f110961c4c61d88cc859b2a841664365928a362c08cc5a7073d026e2a780910d9a0bdc4bf8b51013600b42d18c33027a359204dc09116a2153c4bf86cd05ee077c1f482d10dea0d9404d85ad153e33d463981191c99137e5628e9d0dd504662d686e50bfe2b0204dc1df07da0d946d28d530a9a26741f486f70052046467a809b006e196c37185a7073104664ce807d0dee153c00680750a1e1b8c2ff899f137e137c3c388450aa2046232dc54d00fa1bdc0038cf5013600dc36f8a890c0207ec33684df0f0e211440b8551958a345a26fcaa1056e229a1b2c07d0dee153c2dc813d1aca02842ed850f006a1b8c1cf8a8115421bc4422884b0f0e1c4c166c2b71106214444e8c3b1135077e2a78d571ad61f92048c6f70dea153c31786c70c4e0d942a88091012e2e844f187e5098620ac4f78bb50bb629241cd81d30599024630a86f70122075c6438a9f0fca01bc032807d00520fac00685ff0cb626fc3c48787100a211408c85b91b4a0fdc302872f0dd5024637b854f03be14bc295807d012216e449e881083bf009c37b83f7187a2abc0ef85ff09bd0d9631386c70c5e153c1b28c87137a355a1b2c6270d8e18bc3f28d6b1ade0d944dec1d70dc63a3a1b2c54f0dee18bc36386270fca027404f89bd0a562a7c0398d7906ca35f674780289af3127c1f580a719e200342ed8cef006a2ab24decc3d07a226f400685ab093e00d46778cf1073935be2a7862f0c4e1f946b58d6f0a1e16ac6544d7791662ea44604d6f813a396403a4c2f805a168c61747e58a9e1f944b44d6b8a9e356c6aec033027a26f46d24d5b9aca028428780090b560fba6abc5111b7a011c0048d5192d23ad42974d49810614fc6284d2d98fe25e45458047013600b42ed8b47098e074425c4aaf8aba2aba693c8eb0b0e240268fcafd1212161c4794cf99122240427385871779110e221801a992f0a1c3f0401d8686007255ac2f9173a01c42ae8cf90d9a073c0ec82c7156a325c0644d1d973a01c4371836507da1452161cc0303561acc31380bf18f902ee05d89d10586) (q (ReplayFast.packedGroup 6 0x97e2e0825e8f2f0a0c7c7401d8d820dd4169828300391e0e2e48a2e825704ac3b9c30301751cd6366862d0df51ac6261841318391ab6295852f0baa174c4ce85a7006d196e288849d153d06b647f88670a7e06b22f0c32b184d15561b68b608a9716f4519433181760bb419844d18a9e0c142018071034a031406486f717b512361828a49172604c43b943f597be36a214acc9507ea247c19385a70c7a2c3a07ec8331302139c61386d709fa086c07e848d0e321c1c01087350f5e13442a5805f052a1f822a5c00307c913464c084e709fa0f84268805f007e1f82268c98117c6325c37e414d829a03cc1da4491970e2122244c8a90ce616f437442658ce6185c120ccb7139106962ae8403124234e464f80f9893a16d2058c6cf01760c1418182ed034a1be409580b1048203e447b88cd10be229c12fc53f0d610906182830305da0b4430185b90b7a170454585e111ea216c62188b70bf617dc2fc800d04ca0d546824239804616d207cc0bb06060bb4367812b0162323c18282d10c3e1be451e8a8b082e25e463f84dd0d5a184c09e8e510fae176c3bb825f106203e44be8b2e81631be40d280bb05da0c0c367812b016208e418288cd10be237448088a7029e152412043b19a92217a132cdcb148108e62fc85fb001a196c0358dcb1df502c605d830305da1b3c095830505a2069437c89bd04be20c441d883d01f225f43fc871310a622cc458889b10da15240a782a304ca17d460386eb04721344058425f834a1be472d40f9937a20c441e883312fa1c4c4d5883501f2216c602898d10a103e64de86cf183e3d8444e854f131902ee37a89110df2233412f88bb0c3e02ec576885f0dea03e46e7861f034a1d9c41e871306660dc42aa8aed0aa600640a7854b1a420ec412e88a713da21e205dcddd0175097e05d80f90247094c5d240bb81f223ac37c81a50aaa1bd407c89111b9e14d409189810fa61fcc41b85ef0bda1b5c2448e5b0c3e1be40d286f501f202ec4888dcf0fa620dc36d821b0f9e1dd44be825311ee2bb42fb890104be139c2b484610c6a233478f86ee84bf3dec4684123817623dc30f86f9034a155437a80f9122214d45768dcf0246094c466885f1202053c61285ef009e1fcc24882aa8247373c07bc8cd10be209472d40bb8dea244437c81a50aaa14d407c86f51b9e097c05485170c061e0c41b883110761f4c3ee897d0ff22f3c50589ab04860db407b8963132e2b2405d40f78f2e17bc61a897b142610a407b870906ea048a3c1c1a50dea03e46e786db0656097c1a6c2ab00c6264a12fc6f9119a1be40d286f501f2097c28b834d155e21421a6c6f9034a1bd42aa853501f2097c1a685170ac2373c3c185ef029e216469888530bf61fec6d581ab078e0e5c6c380368ff719ac4068997009e0db44a5478381f21bd46e781a50fe225f43f988330db626ac195836d05522b244e8899702d219aa1a6c5171b9e219c46a88af11e6053c2f787f50fa61f745098d0f009e01f415682ab1b5217ec3fd425f8a2e0acc3c140f98aaa153c6ee88850aaa153c67185350dea069437c899501f206b6484886681f3187c37c81a50aaa14d4671854f110a26543f78019084a2e3c149825f0bde17b4408884510861f74419891b0db61b5c07c848915b222740d6830f0699246e35b851d10be020c4534811967226ac48d88111b0a196a48dc8cd19b6246a12fc6f904bd265646488a30ef2269c4ea4885884a338c3f780190aaa153c30f85351b5606ac359836d0bee17e40f3807d18b21abc30983f7110a0f5c5a68d0711ed25ae56c85ee8ecb00442f787f50e821d947c980b492bb269c66d491b829e2142484c8d514da22ba2dfc54b117506960d282ed121216fc2124827904e23fa2dfc1a505da242467187ef0032187c4dc854f0a6a161437c8dab0d66040c1b6813b132601f41ce89fd169a1bb442287dd0b7d242637a8ed08e7704ec4e8466b901a011c4ca459f85da176455689d1132e06bc320800916510ad6359857d0b02149425f873a834b187c2cf897f034a153c123859f06061bd430f897f034a153c3358d1f04a63af414586f9137a2d442a980190b0a219c46a88f305b6053c2c9859712ba1bac584866d12d6062c15a8787121217dc48d496b8c3e079c309827513261074644803692bb2354422884b0f0e1c4c5518acd076524263d18845033e1bac197896a834b1bd4488861f0b3e25fc0d2855d048d19ae74688ae834b0694453465b93263c6c0e18cac834b187c37c859f0dea196c48481a504a6347a0d2c97f0a6a0c0c2c28aa714f600640d28a7112ba27ec46a85890cd6232a4aec58510ce16244ae885c94e3161447f858912ba23d2536cddf0d61242630f86f90b3e1bd44bf853512123abc62f8ebd0b2a139443388d51bbe2982484c61f12fe14d418186f9154e00640d6885f121222dc4fdc5c10d631ac44eb490991ee230e4eb8a2b1d3d06b642a88c91162170404189e1108a1e1c3ee81ad1a7d196e30f86f90b3e0c0c37a897f0a6a16e459e865b11aa215446485950106231c5538019034a230c4de8b391162211414587870fba0af40d6cb4103160fdc0d686128cb7167c2dc89d50bb2175c30f897f0a6a1bd437c865b10bd230e2eb85f9095b12b4006465b90961c4c42287dd0f0e0dd42dc858505b6053c32d83af1ec2) (ReplayFast.packedGroup 6 0x165a689df000a241c471891503aa25d466949df8c662d3446c8e131213269c51e4005800a240c46f8bf10b87269c4ef40058d862f2446d89df16da21144248289050e1f4c3ee87f91552134c02880048aef232453788d28913094c3b185af169a1b8c37a89950b0a12241e38cfd0aee0b0c48485c3119229be4628bc9119d2426129823d0b5d0b0e18582c28b872d3418785c314de236451e89a7121129be5378bc911b529be02e87c58ce631aa2e1cb4d061e240c47c88df17e201743f987a917e915de47888ef138217dc47644898616094c3b185af169a1bd44ca80630b0a122446388e911e2228447388ef19b6210c42487a90ff215ac51880cb11ae17fc7a087ed0c5e00545d6448984a616bc3b18b4d0dea26542c2830f0aee22b444e88a5114622ac02e85f70911017629b805d0d86211442188490fa61f743d487f915522f8c02887950ad2134c2e1457784a624041298585132a16bc37a8763169a1f143ed87f3108629b429b851d0bde01f40a18ae319b615dc4694a6d99b623223e2c2530ec61b0c14187e08b87170c2f680d5094e1f124a7c8c9110e22744a7885494cb2294441885109ce2ef2520c85f19f2233251eca3311f927fe14186c316da241446889fb11f527f637f89810fe62ef42bb49fb85062e2466d49f7911e232c5de885c9383235c47488e70ec62e045f88a5b13f1266644b884f110e2224457c4d5115d265612986f70b5d260e2de8d3a92d71694007406980d20032414c8291ee1258e3ee87d30ec62e040d18eb0926f23a462e8d0a922f3534479c9af18491ed61768c4d006204ec7ce410d821a0552029c6bf09ce151c61284fd0b3a01640298c408eab16243aa8ae0889f0fa42274717845a0612330c85d0fae216a31fcc5d0bd917d61c783208b6304fc54e44a985f6189c7b9448b9236229c7a588ba88170bec5a183611af90d6649b85f481b303642c0429595d6078a12bc8bd119e22a474f8860848716f4584819d1901087e629897518a107f624e81cf822a16d20cec6e904861bb20b5c6271a29037e26a85890ccd01b6196871711d501ae47b88cd14de22ea031c3590dee1bd40368007001205ac301819d00c601ac10f82ab18c20bb464786c70d92009c2888b5d07de037c12b8067806a0e7a031c19d187e05ac301820900da001c37a86f700c60d6414a8ea100ce011c19385a70916102c014893319e2161424a849b0c8607f40e7839f00662c546e1849f8a5a154c65e41cf86b2018c036820902d630fc0ce836d052a011c0038ea10916019c4998cf10b0a180c17689711f0a0aa40e7897f0a6a2e9437688490ff225aa0fec603169a175c6e6876311ee07f470689c109920fdc28d87db0fba1ea44228bf51201122e1ac83271c5a008c205416b82d601b4104800700c60d6410f82951d42019c193840b1c5a11d62fb890a8817009c11185b119e10a56104806d000e0d646308027004616c4245421f833a01b410486f706b201ac520854f01220e6c76b8cf3073e0c9c01a804b196905ae0b588f6843b0bb4155416b841201b437a86f700c60d6461f819d06da05aa104c06d0012001c12988f312aa32b478d863f17650676036800706b2266402484f918c105ae5a68039061e08240b582ed055606744fb416b9b9a1d8c0b5885d11d21ebc45242098012001c0358a410556318418182ed0d92009c116821f15e6143c4ff80cb01be16141cf803508f6191c10e8295120e219410488ac852b3424421884b0f521c4c127887709da15aa127cd9d10bd087643189051156082629f84ed14c906766e68763061e05ac42e88e912061ebc45282ed058a36a415482ab19e611d20b5cc53108a210c424884b0fba1ea43fc87130a36147403e807710b223c456e88ed1b3a22846d4887280ef31dc2c38d2b0b8615ac2b485ef095203541e6814f0e9621943da8bf1081501b637a806306b201b4678816b033a0aac03b8ea1158218f419341fd83fa373410488e911e2228456e86730fad082645387af10bd07f60fe8860833b05ac0368cf106b20c0c0ce8ecd004a008c14a41fd91f223b43d788a8833b08b476c416b83fa01b4678891702d633c437a819d0cd2127c286419d926601cc287416b8dea1bdc10e806306b21b2436285590552067400c816b19e61984104824f03cd245e61f81fd00da33c437a86f700c60d6464c832706da04dc48b82ab033a31ec3308497093e15ec64389ef0b7214d42ac8b23001a17e473b87f1041b08344a5c861122a270c46f4917864e1b24286850f093e247a0fec06d19e21bd437b8359004e198c53d819d05da264c259406d8dea1bdc031835911e6318c03681d714f607fc10f81fd0552003417685f9096501b6664816b043e01b403b8c6091e7168c129406d8046044c630406386b20c14155806305522dcc129806d11e605ac006821f0dee245c4b180311295258e07485a7073e0c8a479c35911e5245e1ac8305055601b41548b7304a6018c48b821f02d6003467983c7129717f4104491786b23264193839701d1242652c88f891e7365c64c48d58a9e105c3128a8b08ab2d1c22a48af829e15242fa453195da155c2468d03012e074c2218530910b16f46224229845209f241ac9330dc91e4e5e78792904b161c273898290231bac3fdc91710891f5e62885c916f91ebe0418cd717b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a9e2008b7113f11a7e16482c71652001c0d9469b8b7a23a2311c90309ce23b22fac8db09ce235a2f5c87709ce21ca2cbc8f700d613b448045939202139c475453986fe254a21fc8cb06e222e21e4c9ab11ed0ea6618899287132d34035432f977a218204cc09900190a8e18182aa848b011445a88e71be622820f7c9d118ea25c20cbc371110a2de415140d38bde2ebc2f6404591d61a9c466804511ba2a646e780631176065c485800f1202349c5d28885108a21243c387dd0ff207bc42f855f01a62a943178803002a23dc29b8a3715d234aa069c8eb1532373c03186a7032e003c6938623008a23745d281ef10be240445d86b7119a221442187a90ad6034c0688845144e242c34b893b04b233f45e088f710f2181c7948b9a83df15142fa41978bee065a0f6c85f0c4a229c3d788f70aa6105c282801708a9065e47586a7119a011446e8a991b9e018c45d86230d2e1adc5e58bc714e6212c38981970fb2217c127854510f20c0c20c84ff1bba01aa0cbc8eb0c461a5c5e58a991b9e018c45d890d0d4e233453988430e4e07bc3d48845144e212c5e386b71216003c4808ba51a4e0e2438b8b5713ea15ac38c846308c210fc31c80d1019e1c9434f8197048901166e788eb0d562a6403186a7178e2334311869b11ee1adc29c83fd1176377426a89ab0922211442188471092212c2c985970fba1e4440d87f90e2601142f98147079207b419783a9128219e42f541ed8d720c541898bf901ae1d2c3a6870503da1c1a355ca991b9e018c3538bc70c461a6c47b856318a621243fc8d2717e11a9e37b8dce8d37373c37b862311d6233454c8dcf00c62f1c21388bb0d2e13542a18995136a24044ef85850b26165c3538c45108e2124425881b0ff21c4c2f9814f10be2bb412c833b0c2a229c43c8e1f0d560b6434d85308d4f373c31188cd1532018c5e388bb0d2e1ae42dc85c50b8e27042be83c90dd6032c42188470f22206c18a8fb30d4d277e4758a991b9e018c46686230d2e109c4ca8bc713821bac423884910361fe429888af10f20cec42f49c18bee2f2a248c491188926d644285bd0b0e12424cac00f174a349c2d7498f8b82223249ec08305ba287c5128b6e921316ec5e4445588aa14aa47ac61d093d1c5e35b85870b7a36246468568896f12dc46246238c46243a358c8d319623112311c6f51b9d17d64668bc715a507be32781ef0c7110fe1c486050d6e15ac2b489f501a2034c25784630c72193c21f45b184421772298c61d184512d641f8a18893f308c41f8a728677189c5a8420f80fa26220f0c4b50fe902760d5862315921acc09d8965132617ec309809d011e07841078019166206240f241e18356188c3098d87006e09d408181e1087a0cec35a42f585ea36ea1c6c6cd0c561bea12cc2f91726340c4da853080cf00cc033420592be28d20bdc17b0bee08120bdc0350406169c190839504b226741c682af055617fc0bd81850e2e17f42a7802703f6094c23d417b806a17fc29781850e2e17f40bd802708f607ea1c6c5a7009224f2102c20505520aac6798321064e04dc1c68036840b08d417682c319e6081415785fd001a393402483230bea00dc09f849f0b6117d6019839e871b01240828ea101d2153c2e98f851acd08d611a834f05fe33cc15583210bea0c9c1c5838d006e01240828ea1133a03a42a7852f0bee1ac21f8c3f113a9229664a82a50a1e20a624e85108f070e5460b452380de0454287424d8ba61754291824d161600da2f2c033006a0e722e1cb8318d113fe05d87d90c5e36a46d581ab198204ec0c1839d189e096427f86128b5f242c4878577970a2372244c07d12e110a63fa87f30fa620cc4c78d0d184d085e214830708321bdc1d18253061e23745d28dcf1202085c519890e842f139c2a187f50fe61f4c41987a91222167436b8c27042e15aa214c89100c61bea002c2530b5e018c4ca88eb000a2e94520400591d6001412985af0dea26542c2830b1006155c6018ba503aa1bb4709881706da17fc41441d5921e21243fc805d94662372002c2530b5e1b8c37a899500c616145a68763000a3734244805d118e23a40ea885880bb2d344fb805d119201de5de885a80bb1b0c1878577108a210c42487d30fba1ea43fc8a2117c62aa428d886510aa01442438077085201744ec8b6c8aef31ac629836d0aee0acc1ba894e8aef15dc44e84e9179915de5de8a6510ca0bdc564867310c112266e68763109e223c44381d5829e17bc3f987f10f5225f45fa400584a61d8c2d78b4d0dea26540318585061600144458897111e221c446853703aa336c6358c5311062f841b68ac883ab211442487dd0ff2147451885ef00fa346c44440058616094c2d78b4d0dea1614244800503aa1fb42bb88f111ce170c46b457784a616bc5a686f5132a16142bb87830bca234c4fd89068f0723d4536890911b117962e185e51189170e51887f112fa28622bbc8ad114a228c44f85c314610756002848904a616bc37a89950b0a075467e86330ec62d342bb89df0bca1e0c4ff8bc911591e0e48189fb1151179646d89fb113d0b0e1938321026e0e7a0eac30b169a231c47488f11142239c47682d3050627043c181db0c5e00542af818b00fa031c2f28c7c800b122412987630b5e2d3437a89950b0a0f1c67e82c31702001447889c111d9) (ReplayFast.packedGroup 6 0x11ac30985b70316044c0f6804d108a01f43c3872b057a08020d0c9bd039a210c1e44183801e01ac12980450096060c2dc81a083db26f41e441cd808a22620c1c08f132503960358047001e094c025866d01ca25940af8045039a137a0afc30b01261aca072c06b016f012c37d406b808e003c19d804b0df21a42023c06b0df2011a057c62705ee10642fd801900eb04844f682250311011e023807480d701ac0258e1704a6011448888cd179634dc45d406b923a003c3138307015e01ac05b80e503d2239400c80370baa24aa072c307000e011c00786270312008c03d841900321d7c69a8036816f02bc183891d000e011c00786270096174c20e892b1b5e390400c81e91cde0622057c307123a001c023800f0c4e094c022804b04e60ef45648691083202bc00c8911114e00dc39c82770ba614cc720818b00fa15f42c28e6b106e1e1c69f88ba815f1754047c00900662e42035c04b0d21011e0078993001e01ac003808f18c2011c6d487730096244470b82530f6e210c4198ce511d5023e025800f0ee6189c37d80af1c2e0c0c129804506560a9c1e083b71b56023c20c80191222079c36c818b106e20c43c3878f114e22ec5638d3f01962972047c08f0776377c2e08045114623ec45b8eaf0ce21c52057c06b001e3244313804b0ee6199470b830304a601146f18cc1055a0cac6d48ea102220da401484a911ca0edc1e180190882113420c8449011e16e46ef8141006e11ac25184c90b0a19b44ee85c111460dfc45b408f808a3b8c59a406b801e1dcc02580270306378c1b086fa8097012c4a480b706c601ac0c18de280d701ac37b86f5001e094c0478625092d023e047801700d602dc37b86f5001e094c057899301ca3b5c4dc859f1ac63a842b0860f08a6160a072c06b0dea003c05b82530dee02bc04789bd041a23ac24b852503da211442a88c9113a1f747d540af8dea01ac05786f7041102de37b80b7011f1bdc0f7804b129201ac007808f06c60d32047c04b01ca161437a806b04a6023c1c1890f1702233446e88bb1bba1354248408f81ca1bd4035800f0c06094c04781b9121a243c5508891117626f445388cd181621143c38c7910861e443be8045065a29140af831283df039403582530dea0c2418582f9060a023e4de8045002607ba025c24d009601ac007825305f2264c04782c90596352c12a8e2887070be400782b58aae248c30683e2849b01ac129804b049a1bdc37a800f0676039424b424d80d60e0c0358253117601ac45380451bba0fca104c253092d07be45f88c1116221b44598671181620fc29840e580d6003c12987d919fa3bb2057c06b001e189405e404b8dea01ac007825303de1bdc07282b5137a127c181824d0832083402580cb0092082419582a2809701ac12986f7001e07bc07282b5093e09341818419192214d402580ae8413149442187910cd2082445a885311361ebc45b466991622b1c44e452598163a4a126c06b001e039424f8c910606189c37b825303de0ad400c8561049a15f4065804905460cac37a87b710861e4410488ba893f01ac00781ef0dee039415a806b04a61bd4007849711d607b4466420d841a234a24bc90f117623744f488cd1796127c43c404b80d61bd400781ef0dee039415a825300fa012c023857d0b722cf42928c9111763b7c1688b33108a1e1c5b788a6856b001c12982ed092e19ac0258627056a25fa24bc99712e2352c4d9446f85ee300a106c045118223f443288ad1bee3e8a104cac7114d07ce4258713178507be035891c81cb1bdc05bc06b00eb094c4d2406b8b4602dc0358b5b1d2a07bc372849713de157437a81f31852039403a41f38dea01ac4f780b70b4607bc3728b5b1d2a125c334822d0d92324a0f7c06b13de15742ac80190b4602dc5ad8e950d921b1464386f70dea1b8406e81f31e363a2c237800d02e217ec0f281ef096507ce2d18e95185201d455980e597723d9a06ec11104560a9c1b3406b816e2a6c01685590b46371c37a81c3185a15ec51185a3016e2a6c0168559038615ec54f8c2d0bba1bdc2f284a50b72371c2ae8c590d92032c61f86f50bf2329c4c382c90dca00e4195806b117e23ec43188c3115501ae29a8b3310861e4403588bb03e6229a05bc6f7119a243437a890f0412168c37a80b70a9e157406e8b5b00ea168c003895480eb01d46398f7681bb02dc2ac855d0a6a168c37b86f51b8e03940e1857b0b72264c70988490ff2083205bc5a30dee082437a850d005a371c06e80e31852055c4da80b713be12cc0488ae3038615ec2dc8e13108a289c6f349df85f21b34063844b136d02de10485a30a1a371c071802d18521bdc06e8157136a1bd405c80b713be06e4135890b0966186452486cd1bba029c3248ae493bf00b410485a30a1a371c61480b90d9a26dc3178878936b168c2868dc701ca264a4cac5b90af6070c0e0495581ca25545dc85d90bba352c52f49538be6296c50f46098ce61822408c603110e21a45f083751021253614180fb85be03ea479cafd0e7f23cc53b458f86fe304a0a4c1490b1e253439f48b9808a39c243bcb1716ea21323e8c8c70dfe21523a6c00b001210642a9841105ee14ac297813d159d1d2e467886112062454476862311be1c1c2c387d1115d1c5e56d8bd7110d1c1e43089031b7e224a355c4611b29)) (q (ReplayFast.packedGroup 6 0x23dc02288eb001e23742e084e50802240439c86bd139e1f6c3ef803f13021ea4402897b0ad20df431a81650c150d1e58d86f91ba2242c43c86cf114e06543d988eb001e24042c686cb008a2434466833d1a5e344c6738615108a210c1a383e30f0e289c66684eb11ed1ece58d8ce3121615740168a030df2185431688dd1ba234bc120836911ed1e6600780e904a6011c705478f90be2c6c3248585048e1574286850f193e029c02788910df2233400e88210d991d7e2fc8e428e5b106c2fd8e428dc3243432989408ba3174466846bd97021d8c02286bd0e5a1ce2365c6cb0dc11ce65a68f648dc31b841688e1710f2233416c82df114e224405d87179406006c0da88dd121637442468715848223da201c0710aba100c5ea46e190f2217c17288cd0d971be470b41358d9604d400346cb9d7e04d400445cd8b9a0de437646c385f21fb234ec05b11e511562a9841708aa005c1838c028d231f64097409385da1fbc026855d00e22e7400d80c50806294c04983c302ad1a2e17682c712e204ec6a746818276028a338c55d19d101e62ab80788cd3161c48445a59c861f9228fc6730b4910c656a88450fba289c28f843113451756170892d1b7233841bb89408b7716241b3c5bb14c631a206ec2f70e69026e2a786f505020d9437c81a9013500b62ae86cc802b15741d4830b00960d8c2d189ef005a3b7449980dd06ce029c11381e9002a070a2dbc921001d169616f828306ea10222cfc5530a0a005c312841708a915462e38cbe81fb260407e8c248a7317e42fd8e4c896b192c33885bd096a2812299c2b30aa101e6153807887070b4c1c141498d822a5a02cc05902911496022896289ff368427f41a389ee068a036c3a300d90476361811c88a7145c22942bd8d820af228ec53f12a514662e08d0689bf0a2c29c44c18d7e2fca198cb01150903a63b9833081b71b04365400d81b60032032c06500190126024800c807300e40064009801203a2003c00701d1028600380a08147001c05144b9854e02be1fa80ae8953185c4e4449f8dd23b1c71f442d90ae10b45d544979196139c4634491935e1f42245c8f90c3221d2235ca05143a2312229cfb11d6614744fc808310ad110e58f885510de0b7444e4441922a22f4481887b10c2233c0cbc26b032d10ee2de8902885b16f442e43c194221bea1ddc51707750ef61658171189901e604b82f9003634942468078875301bc2d2850e825f006c268812e8733025c3f243918b12260a1c1cd1918f10df62b5856901e20f2c49c4369812e0be4491836908860f8a1b4c2c9018e03147b6806f02ad0d8e2ae804b0b4600b40378834869b1e645e842b58aae0c2415a86cc857b26c414d42b59326183421642a785f20ad214ac00f04ef17dc0d642738122074212dc1ad0c6109566c2850d0a1e371c1f6891e849b15641c6420d8a9e0a046ab81cd8a9e0d920d6c06b008e012c70b8665035a185431780a7039a243c7238303137e2374502881512fa2c6434e88f70b72321c6e280e6839b012c70b81cd041223dc64385850dae20dc41c8831144e206c4be8e17137e23745c68a05122a057e56a815f1419082670b89bf11ba090452b8914835b012c10482f7114e0c0c448830b10be0c1c0238e1703a206b447b808314962332104c04b008e01ac0e886cd0ab237a20f7c90f04ca242a0f6c14b1c4d07462a786cd060e1bea0e6c04b1221057e2dc83f71b4901ae023804b0c4e013403585350a9e156400c815f0ee60c0c70b86fb03120684195834f122223dc6ee88a71176122c1bf839083432a1c4c9418993da0ef46d5415f808e013403585590032189c0af8307031206ac313804700d61564026801902be0c1c0c4818b0df2153c448885f179623dc6ee88a705ae1ba404181a0831317ec13b415f808e013403585590032012c0af86c9031106ee4b286128313189c0c486fa80eb189c17b807482bf01ac023804d031606ac2a788a70226012c2a781ad0a6a06a40af88a71c8e06ec468885511921704041851919d61a043c38845157906ee2a7837d0f0e21146ee89d483531c5c428888305c222720c4c1e703ca17ec13c818882bf229c2a7815f03060a0c3d988551192020c50581a1945633aa0c1c375110d057e1a482830227221c072c84f04be2232047c5c1114501ae023804b1922300c7238307011e1bec346868b00d503867238a66811f011c601830700963244723862701c2023c03584150c26074422b84dd0df501ae0358036811f0384023862718060bdc1838c91009a012c01a81a90c5212e44c989110df6176413a87ff0732023c12d843b05290386313804701ca038401a881281cb300c17b8c91009a189c03f40e1808e300c17b830700963244723804d122217e44c9806b073e023c0e183ef0b4232b476e408f9c8e1434288858518520b3473288370f0e1302035c9930bf6012c601830705ee244464880e1011e16e409f83a914be2a6c0dd850c809b15741858c02808f003c023830b0fda01ac023830b001e094c0728113009a057c1ce8ac88227189c01a81a90c2617e419d841e809b060c035800f04a601140258037016e1dcc550804d0b72174c59c884510861cac4198f631ce50136129800f0c4e011c0358183006e02dc3b98aa10bf626f40728045009617e4006833b0342032c2c1857d07ae) (ReplayFast.packedGroup 6 0xa0c02c84e711d6153c2c4810a80b3229c4488283070623346c6872b106e162453b4053818a229c106890107f223dc1c188cd00b214d42a788eb00a62bf4273830312b6210c66d405996360d9402c410b914e0e0c19e877f0db5016601c8427036a03141cc4053807e217c43c8011018a229c1c188cd05b60f8c106890101c2011447584e70b1a151c02c890d0ca6333438c810b07c2014c6a2880080a7083448088eb0b1a0f8c06288a7008a139c01f885f01c221e40088383119a0b6c2a380590072243432980530fd6109c0da8d55146a19f41ff86350dc215a4093856e8217151c5bf84fd051a0a3c3ea86fd0f7a0fea062c3f911ee109c01c82eb018a042c5cf87cd1245042e42f82eb049622441068901070623342c4814f0a9229dc41d87f902150bae367820d12020fe447b8383119a14d42a7855711d6217c57e814f0d3a22441768429021716f42f740c587f223dc213838316360bac1408b9f05f2025c00d80c7018a04cc085815685d7092c448820d12020fe447b84270706233401c885f1aae23ac02d858d0a8e1cfa125c6cf041a24041fc88f7084e0e0c466803916360bb41b288790d96006c0da848d0b7a162442f814f0a921d92106c3f911ee109c1c188cd00722c6c367800f0a9e092c1068c870a2221e436585851b0a013c20f842b094a0bac42f814f0a92004405a87410f461fd461085ef117616e40c08da507b23912252c039163608342a7838306d2355a215c54f0d9a26e417c8d56883f00e400783f911ee092c2138b1b041a06d41ccc3831a5d092e1fc88f700720e0c125842707320cf46f643998072003c2a78649014e1b343f286cf070603744dc82c11c9222ec1ea8ca91c861a1c765424b908a107c3a083f911ee00e4007854f084e0e0c46686cf01ba21e4365842b07321f9442f8549049510ae367838307f223dc01c800f0a9e211420f80dd0d9621e442188330e82233464385110b0a013c53b889105d6217c0a7854913c9107e01c800f07f223dc2138b1b00fe0e0c367833d114e289c3c383e307f223dc01c800f0a9e21e436581951aaa291c15d407f8c5a0734140807e87f30e0c466803907f2229c12f84de882b1004218890c87f30f8c48683f905ee14f420085c108610fe62138039036a0f8c01c8dd1048100fe01c803e87c7242c01cc039114e2c6c37c88cd067a0fe442f814f05b60f8c480858919b6210c42588330e2629dc1d788910da602c21f1cb1b0c3e0f8c37c88cd0072229c1fc885f04be23dc2a786cd0bf20b6c0a7833d00d60c3405886b90da60ebc3d185330f0e35d42fd807d09590fe636783e3163600e437c833d119a229c30f804d005a21e418288911c92304445d89d719b61bb447b89010b7217e46d285fb1c620f5a1f1c6cf16361be44668039114e23ac074879908fa2404095c8811061040e586889080730e0c01c40e18ca2243204ec4c3097a15ea01cc03916360384081842707c623dc04e85f90c3e107c2fd8613025606c445d85b1006d00e658d837d1122363404e88cd07c623dc08184a50bf617e401c812b1176105448085c909da14f42c484e514ee0fe441b88310fba1cac4be85d1050e06744944415806a2c6c1be889107c623dc7188bb914be16141b68a7713b626aa04ecb1b0bf20df417b809c87c710541f1842b013e183c167442b87c610545f7872d059d0f8e20a841d085600dc1cb83e288570e541f1cb1b06fa22ec1f18890882b2c6c5ef852f07062334153837d0a9e217c4488ab111d5092e03e80970856217a070cb1b12ca038447b809f054e0df442f889107c622ec1cb82c9059e0bcc30888cd0a5e2ac42a788ea81c32c6c1be88910d9e1a344b2866d07c6282c45d8843072e20cc37c80e10b12240407185fb14bd040e58d824b11ba137420a81030c420df437c86c31122233442f80171562115c2ac88ea849717e458d88dd0c42092c27589650d2600da275c4eb112218a41f188ba8c5317ec2d8c397066113ae1be8b1a8497237436183f711ba217c12588f70a7e2c6c1be889107c622ec37c88cd0b82139448085fb1c6216c40db44e589da162457c851a849717ec3af84170aa614ba081c64916360bdc0d58d870c422b24359813b006e259412581030c5210f435a44df807e217a1f1c6cf07c60a4c72443e38d822c6c187862d09d623dc1c188cd07c62404272804687c7137c1f182e110bd13ae2e084eb0b12240435e88a706fe2cb442287870d1e1e3a35ec4eb0b2a23ac2c4890100d62c6c316830f05ee00b437c885f119a37646c444eb96361b04698814887c72c6c31686c1061e0f8c46e84df10be15243c088eb09cb153c36682f70135137e1408b1a87c7162419c82850d820c3c2a9801f07c623ac02d89eb10bd0f8e58d8da1013504ae37a812b114e39241bec2ed017504ae28b86f505660df442f8e490d2204aa1bec6f5114e23dc36584df068f28ac4f040538fa61cac146805282931be4466403f81522c6c01f88a7068e1be4316830b119a1ecc02288eb001e164c12389010292336c448884315da2d8c07e403f807e2c6c17c87b3008a23ac00789010b1a0e0c1be8e2506ca1c5a1c1c6f916350df66e88a510b722e7c5a6434790f2242c4538347032a0c241828891119a229c19e838282cb163407e403f9216243432886530a6a155c2ae855f048e))) (q (q (ReplayFast.packedGroup 6 0x63c260856b0ad212ac281829f0796033a0d1c6f705fe28ec42080450d9a14d42af84df001e23ac42f876303460e4c4e8848d132d068e5a688f7114e287c3ed8981034617fc1cc44df85fe28ec2fb884089af140447544d38b7a241a262c86511a622b474f88fc837f21bc44e88cf179a06fa25ecaa90a6e0f742f68d591869014642487f9108a1f743e98aa90a6e134c0288be313b22e2203bc0771119116628884591852137416687831b6912b60eb835b03fe17f419385ff00921442252c8a502f51236676866a87270bfc1c9848d1a9e122a246c2ff059631340b4c169076e281a245c0a30c81042e2a78da50a5e04f4085448780ca143a21bc5fd086d113e09b8006886f17fc4528e45055d027604e86a8886736dc190442f89163bda215c0b5103d107e3ee891a835711bc0d581210ac202fc50a42e58c962b8205ac2e5002218740a7854909aa1d143df87f9016a2edc457804f1401104617c802c824304840d582f713da0b1c1128c4e881b0c24016440987ee1ab2201c54f153e0ffe778851087f712741f743f98a921c0c3e543e79bb222121f1c54112790e8627682d70506329219ec8e3122a241c19e88fc8733013c1d04383860a100a19ec4ed0d4d081e5a28ed683c317dc2ff81c307de3a142d280271656176410341678bfa17fc72b8e310f0616045dc80371a962a0a010c33902cd000e480855710be243c29a854f0aa6155c123800303c2145c26a80450b7a342c3fa87f30fe21f4c3dd88330f5225f436d86d714d2086c32a802109e617ac27386e90c3a0f9c33986770f561ec42064021865615ac2b480f3079610bc26a8c85184a013c10e88690042004430e87c7086612bc2334003808a238c2de85f511ae215c001833d0fea1fcc3e98833190a309436d888906b3013c175400391ae17d44718a9100050cf61ac87d3190a3094444804f043a0cac613883112fa1dd450c833c86b31fac41b8a690679000e02281e111c616f42fa88d710ae13f43e789810fa625f43ba87f3106e2afc3ca85690bda154436d86d70982129c34c821b0e321bbc3a387c116ce119c00180d483c301141ac885918ba23c443989370c3a07821acc4e709fa26043f9842d0b7a1cba19ec5bd0ad2342c5d484870796129c1f2896708cd091e2a7824685d70cac10e42e385c6169c2be8581097e00da171c0e312ad0aee355856f0ad203542e58b4e851f27a4104427198520b32125c4010a822d02120cf230bfe11cc2d0820d8b0217f471841bf85161022093c95f12a103864498869112e1864070410b9aca3e0c1f7851082070a0c1ba877f1259040644888a7119a21e428f890a81c3224c4088882818b0b8c42782dd1105027641f8c6a80b3233445d8bc7066634dc4b68a730d72210c41987910de2159c18a40578b1213b469440539216374438a88dc807f229c2ae82f90df2338c3668a030c2a18b400d840311ba014c01f88cf11a219ec12083691191014e2ae82f90d9a18543ae889304820da4446403f8aba0be43668615007224b441b8a27121a242c6f58985141900e601c803f10bd00e602b805311ba0e0c46683e300b2229c19e82db013a23ac29f88f7007222445538879032a243468988450f0e289c15d89a300fa25da01cc0570a7e23dc1c188cd00b2229c16d833d0a6a00e4360834305061c3408585df17f902762a2805680b3015c02c854511d501661c188cd00a6237458d862b00ae14d44dc889105c20d0c6c683e30152038434b86491b4221e4009814f0a7e22ec47b8059120216242de8a7714a2040c41886850d062cec4be84d7018a24d202cc62b1372095402c8ee5072a07e419487771811016601183430c5626e46d289690a9a3c7461983f7013e34042c280370a2229dc1388437106e20f435a8a270e2619b41da8605037e182a02bc0a900a6237458d862b07062334070812711d615640a7809d041a016412585b90b8e16f42e289690a9a240414789b9013e224461980370686161411981b714ee1b84065883d00ae0402147c05311ba049c47580a9070623340a7809d049616f448085b90ab209a2125c05311ba156458d862b0d9a0b441c188cd0072040c2f785850daa162454f8c871202092c19e8a0f17f9092e2ac89b91eb1040e1c188cd07c6014c46e8b1b0c5600e407087f30fe220cc4be819d17fa03144dd86e11372040a106c05311ba049c4758559163618ac04e86cd05a20e0c466814f07c600e4265824b11222a9c4dc8879114e0cf40ca828f0b7208342f9428f899636944b4843700fa321c15d858506b1092e265812711d6027402988dd0ab202a41c188cd07c60384149824b0b7216f46d28901086e0f5c61485108497053c2f987f30fe21ff4419897d0e262c3406289bb0ba902761c188cd029e0f8c47b85c1013a132c6f8890c813b2c6c02988dd024e23ac1c188cd11ee097c4538da10c5615644dc8891068602a400b88790b82053c01c864908ae32741fb84c509ca1ad4480825d0fd2027456f87a4824f014c46e81270aa60e0c466803909ee003c480858d163618ac34e85bd029e22442f789b9041b38bc3f841278706233401c84f7001e2404273858d11ee172434e814f0f5e22442f788a70fe60bb44ad40c586f22c1a02cc411089d014e1c188cd07f223dc1068901018a229c01f885f05b6014c6c688910686) (ReplayFast.packedGroup 6 0x104437b81cb040e2a9c00c8120839717ec37b804508221bd43678075002e072c46a8593119a217c43c88dd016a207c17785308397011420885fb00ea072c448407580ea368400c41cb808a1b3c2c986f7119a104442f86f510f2093c2ac88dd016a1da43d281cb052e2f0a127c6f70d9e164c70f80450822005c47b885f0a7e1bd4037845b0d6e30bc5a6890105de027437484cb09aa211446e87dd15cd064648083b1114d03960728886819f033c2b541459cf63d1a072c0e5110501be0a286cf0c2a116c022824f0dea164c44883fd13d221e44f385590c321b3448586f705a2233470f846901522084037834d11ed01be1ba86cf0b26011435c86b70b82275c0ed8a2f108a210c4258085010e06340c887dd0f521c4c5aa8c470b620ecc1d6851b1176050c195833f0bd20d8c48082bb0ad624340658f4103ae01bc41a44698dea0ff402289e90ab21bdc46686cf0b2621e430c890b1122005c42f8c2f11aa24045a688f70a7e0bbc635884910961fe4389857e87fb01143678593012223dc23488dd0c2e242c02685fb10be006403a83fd114d11a602285590e3e33f4223c8a710be0ff637b825e849f05143678615008a1ae403186f711760ff4048854f13222bb446689b905a20dc445385330b26093c43c43fd8c2a1bdc47b83fd0d9a26e4182843190be097c45343fd8dee233402286cf0b26018c45d85350ab2157446e885f09aa053c2e0880b1889051630a80451222391c21888a7082e0c0c553897f132200b446e853511ee217c0a286f904bd051635b890f09aa17041fe8a1f0a3a1f740a287f5108a2adc6858d09194211a43e18926882f391c223830510be0bfc46682d110f210c44538615008a1ae400e890b036a06542ac825f06ea2fa41a488f70f0e37443d184a50b7d0076182885f05fe23346478879114e011412f88f70a9e17e423a8a8b082e25e405085b9027a2d1c74d8e190bb62a7c00e88ba88eb011417f830510be097c47b85fb1c8a100a223c615008a1b342ac81b5017627a2218ce470c2a011417689b91322156447b8431036a0df44f44431808a18544dc855911ba104400c885f0a6a0bb44c88241121e185c48581890241090617680450d6e1dcc37c890b119a10040a78ddd13a610c42dd836d178e2434120890087f3053c59d85ef0902129c1fc433199b628ac5f4406f80de045a177c93b08ea2f2a09fce310919038e01a82ef1b5a271a06cc0d9006d00766c285a10aea0d54579899f1c89002e198801d0016038c0188447027e297a223c0e3003a0f6c2c143d79dca0f5c6d243318bfa007206cc39714bd023e01c86d6803b038c06c857d0b463c24544838f066207fc0cc83551c8e0cac1cb813b06da16141cd85ff1cba013c48886db106225f4376808f1e26275c00e40d9866204fc09e877701b230b2198c0e3006632cc09f832902e60cc206cc0e306462a24239844701b200a22facf750e3112f63fc84bc84bf097c466429f89da020c12f853f053e31422efc67313522ea22eac5590aba215c14186c10b1214f415045cb85061b04150c4ed19461f8439583870fb61fcc4218d4905410a7e3ee829e8b930f342578b8a84af095c47c44fb89f623622d8c341160915be44684ed111d0efe0dc852715f619cc2b7426d91762a841df4213842609b214fc7eb106e21142b58569165a0a7a2c9c90f0dea244228fc90b119a21e428f88908b1b2bf407d401d91fe0074446454191be23e44818861010615043eb456f832a1ba44228a270c0d159e0da80528acb233447b825f10bd151e16e88788a472e34489861711c113ee462825f10ad123e3ee824b10bd11564468875119223fc4a688a281f72244453871b119a21e407d8910879f21143c38aa512150ed61658681058d0ba64be8b38858717e42fd8d428543067455f8792851b1894508845483ef0a344a141e18b0e239a0cdc2e91b5214e41554199806200cc21982c282fb24bc04786e88267006c37b8382821f15745d08a490266043a0a8c3e90a1903e616f83b481b70c2c0388b73193e2484288852301f1031607486fa80830a4c062886b05ae2132015c04100560522020c0db10661b0419c86db0b360c3c3b0858519ee19240a887911202242c487882312762bfc19b83cf0bfa34543a3876b008236840f088dd190e058613288f680830ce418788a71d522b1c1bf884500823c343c38d3f0332066c0fb40db90661b0419c85f71045035e366850f05a22bc2015c02b0d2e20cc53b879106e2271407a892d091e1b0414282110e42203c32c8633007100ae4198a770f220dc44e280f5125a123c78686c1050a08443bd8339054200f4390871d0e321d6c3b887330e8e00ac54a82e100c213ec3f0402b82c205f453b80f506e2243c06d8b750ede1e7c015867912fa035c2b289f085431b0414e82a105be05843ac44f39b0a1ddc544899d12d113ae1f48ce90a2113962fe8e4489bf38c4193448d97b22ecc2c040a1951625e409e80a0822330b42ee857a81b3045408880d908f239721dfcd731d1108ae115811100510b8e71885811ea20b8a0d1c1a30df50e662af84bc872721143ee8b4d10be229c1df88f68347068c30a8625001e1bdc4758d1f174a2444487800f07460a4c0228901121621e42c9867314a21ba419588451086211c1dc87d3144e20cc3d4881b009e)) (q (ReplayFast.packedGroup 6 0x654723885f12760b741a4837f046a22ea094c09d121601bc47b893b0ff6330a076c90f00de2f2c1028a35144e20644028847100e1e344008833032a05b40e58111008a1ae47238e170d4a0974133820f10be233416e82ff12a20ae41b6807d0252020c130859b11ee03b436e896913222cfc1958eee841f011435c886705ba0ae403e808311fe25a42dc86e8840b0274485416d82da072c1598b1d013a01bc48581950d7237441028be882db083c0e582b3163a06e4088809d00de116c02286b91c8e242c12787850f121e444028a350cda0adc32f865d162601cc1598e4705de01140b687b9045e143c2ac83b082db31840b682ae85df17fc64a8c60856f011435c86470bfa17fc0f58cf31c8a0abc406832b06ea0c4c45d86c9086d093e0ca8be8841f072c1598b1d013a1ae4487890b032a18220e5c1110327391c0228071032615744f583ff0a1d064e0228e47060a01c476a41118dea044448786f7013a04cc46681cb10f209ac037820f1122242c49d82df0dd62114423884b144e206c38986070d5228740c98cbb0b9d072e04e8111026601142ae86b7012227ac47b88dd041e274c4854133808a157419881330472327a088c6cf0b2604440e5820f808a0bbc37b88cd06da1bd404e806f178e0dd445385fd1b46075c0b389010b7a242c49d86e9108a289c303860503160fdc16386c70d920bdc74c824e83971bdc0318bc682230bbc1a0845b013a1bdc21f867300de1bac4228a270c0a0fdc303818b10961c4c42487f90fba1e1c15b8111041e232c46488550a7e35243eb84891139044603180450d6e168c20f81110af614d42ac85e50b72072c4e88452841f217c02282ef0682027422d86f7087e19cc37588450f0e212c389806f144e18141fb82b7169a181c0c588490ff21f7435b845f154e12344e9853f08c2236c10787d6891b2364245c5490395118629f845288bf19cc375884b0e26367443c42b7808a018c45d86f70dea1ae4048854f0a5e3e1403e8443037e0adc7008fa4887f018c45d80450dea233c21f8e0f110a153c20f8902887f218437a884910961fe43898d9d10f6024455388f91bb614fc4a54341813a242c02286b70682024447b844713a60ece6d088dc868319cc375884710361bdc0378ead090a0bbc37b86330dea01bc44888cd10be0b8449d86eb108a212c51387130c0a16c465d85c8824f049c6c842ef808a0bbc048834107660f8e198813287671bd402282ef06821bdc0318091009602740378bcb0766201442386e90dd616f421f43b3888201142a78bcb0c0a181c1fb818b0a5614bc09e85db0bca27446974341808a0bbc048804b0dea2f2c367809d00de164c486890108c2117c2de8e13108a289c1d986f7121a21e470988471036319442587131122242c4668a2d10be2f0c0c98d9d068231521d9c6f5008a153c0488bcb0dee242c69789850c090bbe02586f5179602740378045169a0ecc37b8e13108a289c1778063154e0cc42208607121e22ec1f1890511a2218c0cb887c87c7062c69782ed1f122744345813b09150cc62ac8d1c85df1bd404e8e1310961c4c423881b108a1f7437b80450ab2012c5e586cf00de164c486890111ee0f8c05489eb10f23194448851f121623346978a2d1c3e20840c982ef05be062c19885ce87c7012c480890d0d9e1bd42c98bcb013a01bc02281911b4221e4632889112162334516885f1786064c6ce834106f21aaa1d9c04b169a1bd404e806f1bde384a198c36d058d0c065f285da847301c40eb86e3060106260ca83308243009c11c40b58d6e2dda04ec1210d8a0f8c090862511ba363430f85930c4e21e424688cd04d6391c037845b031202d41d982a711ee135415d890113820272177c26b00de0bbc04e43b390f236342c98e47008a30bc48085bd11ba217c26a8549029e17cc17787f7103614c205ace471b1a164c43c826b0036011445381dd076630bc48088dd10be336c05a884887670dd41d989c10dd50ece1ba884510961e1c3898d7513960eca246c3e30dee391a180c3011b8110c6722850e883f01142d18edc87c704840228627031210921d8c8f70d6e22ec42f8879114e23746ee83e283131b1c090c121076206243668c911372007448841898762107c0c442978bee0a5a20fc2ed05fe01142a788f70aba10c20c4c3b10176011409086fb031209de1a781a0831301142a783b1091a15642ae80190176048437d8277169a062447b85350bee2cd420f884484ef02ec13b448d8762109402243b18242391a14bcbcb0dd104860228121052e0ec423a8447888e23da23ac091132211a637b830c8763011414b8121081a00b416884690172168c48085bd076102e6022855d0a1e02e4297841b0bf60192234c045081a00b41688297024223dc2e083b1808a01342ae88a70dea1adc2fd85f90bee01940c3804b1666143c42288430b0a075c37186df0f0e1ea41d888bb028a24042b580cb145234f472e43b18d6e2dbc03e8e5d019615ac4804297808a0a5c182802c852f1bdc09086f5052e167c15d8b4d0bee2ccc1b1c8450fba064447b4297852e01142fd85f9084a39141b185ab07de0e26364851086c7011419fc6c90a1d0aee2fb804a852f1bd413b80450dee018c090897f01220a5a088c5a302210a5e29a86b70711072e42d88c913862362090c6f5008a) (ReplayFast.packedGroup 6 0x1afc34b88dd1216150c2ce89bb09fa249c1f087c30fce119c2b487550e9e196441d821b0db5016e010890100b6001c37c816b0b7a0594374819d0256243c2ca86bf0db61b5c10d86770982229c4488b09161a2502095c5bd0b2a04ac41d416b8b7a139c27b859505fe03a40b286ed06da243c0b5883110761dd43fc856b1466032c44f89311d0d05ae2ca86bf0d9e1b6c36b821b11ba229c2a18429048505962ca81d482571fe402e890e81ef2f2c527808e804313dc00785950d7e0084421883301a717dc0474021914e13dc12988bb001e1afc5968ddd01a622440098c1902d620dc3be8b510042217a069c253001e03a42fb87b680b7001c36784f70b2a016c07b8901001e094c06988bb137a20f441989ab0e26229c46688f70516348442f8557131a0b4c062889081ef016c2de843480b71654421883301a6016c48040d38d7e13dc1298e5a80b7165435f88431066023c31986db0dae086c42487f90f52139c2de85690ad61214079804191ba28cc60040078b2a1afc27b81bd001e24042de80f7000e34c4466400781ee06f427b800f120216f445d8a7901ee016c09581bd008218ac27b800f120216f436785950d7e309c19580d30abe10d411a8455060a001a069c4f7037a003c4808c270656165435f808f01ee016c2de8dcd03be034c07286ed0bfe0db43ce832303fe3a8463040f7837a04ac37c804081a7165435f84f7108a210c42487dd0ff20f14045c5ef029e059202dc12b037a010427b800f12021b3c02d88a701161be42c6408b90be15142de85950d7e1be446680f70d7e336c66e8843007220cc2f0817a80b7010431584f7001e1b3c37c8aed0b19010627b800f120216f436785950d7e068c453889105060104054890f10f20b544858673032a062469d8a510dd20d2432b8655069621241c2838716b2133c0454041914e0a0c2de84e70b2a217c020854500b61bfc4128917003e1f3c4c08219069625f43f980d3121d06f63678201037a1be417e41bd837a1be4100c12b0d9e13dc2ca8201034603ea100c6cf09ee165407480fa837b17dc35f84f715e904ae09584f70402094c48085bd037a165414f83a3114e23dc29b85ca853f04ac0de8cfd03bd04ae27b820104a624040de812b108a1f4c6428cfd10bd04ae09584f70402094c48085bd0c5e0a7c40b830714750a7e2de86f9086904ae27b820104a6240427381bd05261654367834d05fa04ac37c849108f908060de86cf09ee22ec015884304020a7c2de804712010a7e14f86f916710a7e17e8eb6840306f460c88370fa613dc01588430fe61f6c149862f0b2a1afc6ee8b2d04023dbc1cc88a2837b13dc0238cfd0c5e13dc48085bd053e0c1c51d83930dda0db40de833d112106f62de81bd11750cf6498834f1d420ee214fc90119fa165414f85bd109e220c443895d14710a7e48085bd19fa18bc2ca86bf12fe154c19e8855113a0a7c464433d914e0e4c66d412b8526165453b812b195d077e14985951bba253c53b8ab1195e20c40ef885a81a7067406943259c3e1aa2185c4ed11ed049e46888d3113a233c437828b024d0bf614686fa846b211411a884885df17340ce8926808f003c2fb8046856f2c4c0ff8e310c8e1e0c23b803685630d1c5b7416d8ab22eea0aac171185606ca071c54f035a09cc06e85ff05621694053816d07d630f4117832502aa038c5e942b18a9e321c6ab85a108150aa623d864684cf157c667410780561f6a058c1070269007630f877301760074058425d80b225b2112c46b140a21c20f3c2fd056107962698673087506662d68ad701d716ac0eb85a3128a03ac4cf410583ca08940f3400997721772003c2ab055233cc19381991d4204140038009075504e62ac85fd0bee3a642ff84131e3a390c2ed8031072e04e2127c3590db508d63e987dd09790276643809d153d01d62fd8074841f0c2c01642058a9e321c41585b483bf25f44eb41cb96d220fc1c0415f944e12a209cc13918ad052616e8950822320bc4668901029e0d9a076c89f10ae23644d088c4815b0eec19e409d83be1f92037cb2d174e2dba02cc1111222044472380ed114e0bb404e8059039601bc46e80ad121e23744858e47008a099447b899108063c640a440ad90be391c176890b008a152410288f70df207347c28ed7119a21e448683bd009e053c008807d015a1d0c39e880502bd081635b85c113a61554353415f92fa057a039ce43189901660888911008a03b40e58111013a391c4538aa700b20bb40228ed7077a01cc086ce450f6a353a039c0a302e21cea02cce47008a15644dc862b05da2a9c7c28ed7121a2f2c3328e17077a01cc08683e907da029c300802912022c8c702835500b104367238045154e3b5c0228c87013e01cc55380170ab20bb408682050b6a126c22882e7071908160228559137218ac12a85a10df60d7c7028df51e3a3b941128e1d1ddd03b608880ed1c8d05b66ae87e482c3153c39a4129893a30f408540ed825203b415981cb013a01bc0228879154e0584088891082c3242c48788dd02c22374022885f0a9e24ec0b68c1d0b721ba42ef88470da2179a0b6cba5105e177a0a4c8dd121a096c25a890082531be40e581290ac9044e3608112825303b408880450a9e391c1b2887881db05b40a4816d119a03b40dc81cb0222027435c81291216)))) (q (q (q (ReplayFast.packedGroup 6 0x161437185ad0b5603ac30083d907b6083c2d380d90992132c27185590e3e13ac208890f0c2a0c92107c90101960c2c2b542018b0a158c2fb8201169a08f462488dd12161ba4422815f11ed08062fe8c870bfe16920fec847103608920f1c1d701e107561658ced189906ee590828903a906161a782af05560bec0c24151883a06ea075c5ad01d503c60a880f083bf054421840b1886602c419441d589e21f820dec38b13160d5c09a893083470c84194835d02690676001891082f330a4115832681e3143428783ed00d200a2030c5a30bfa0b8a02ac4690fdd007e53b892506860af402a82990d760a1c2b5856914a203c4258801e807f18b41074021807e003a000c2ef0e621d2453b883b0ff220c43ba88370efa1bb41bc819d06861b0400f8001050e035414e829b0ada01840bc83f8803f29dc41887750dda0de40ce834305de1ca43a484f50ad6008400f412584e2143c0928510803f007c14480d4823f1b3c46683430d820a4c001873501ba0b440cd811f034616e46ee852b1aae02741e883fa8347000c36088cd0686066c0d1884510861df43ee883314ee161404e850f009e335414e88a9113e228c35d8d608347000c36088cd0686066c14989d5113e21440a78549149a16142c4850f0a1a24046148aaa8337003c42c88a10d3633ea08fc6cf01ba1cd416888cd0336377408f88bb0346161453b8831107625f43fc89d510a22a3c45141a386860a4c367850f009e09c41b686ed108a1df466a885116f6228a0cdc6cf0df6037439a82d1119a1b04149809b025600e408188a682f700dc2ed852d1aca2674287851103fa169a095c74d0df603742ff812b1ada019c1cd80370d1209d4101817b0c5e35fc11781e30d6a10f42228e9b0a2105ee26f85a706023afc296412b84e2143c28884f3024b12742da810912b1047e36786c105260c3c009802b01ba210c59c40fd801617fc34481670bfa25ac15b8d8481d300ac33a40d392ea2c0a055c00311d5022e141837505a6263202fc44f064d011e27b8dcd0bda1de42658a17186900f62f787790156217a003ca771199000e00186f9000e1b3c27b80e9008e240406982ed007a14d42a1854501ba0e3442b8079170100f614985bd0b2a1afc02f86ed033a173404587f30bde2f3c1d28729184e1ccc01e408b89ce16544ad405f8b2a1afc42188490ff2022a01ec4e7106e20c441d87d30eea1fe4280856b147231dc01e805e81a7165435f80e9008e24042de8d3101a62242023c0030d7e13dc02340e980061afc27b80fd1202011e007825301d222ec023801281fb165435f84e70b7a03f4187811f12fa1dd4376856b06221c8a08fc0070d9e165435f87cf10621b6c732832b023d03f62de84e7000e0acc36785950d7e016c3e788310db60cac07e8887023f0bb4155804f0a0214d42a1838d118903f62ca86bf10621b5c27b86db04361fc43e785bd09ce000c0038c850fa22c3417c8a03118a150c2ce80fd0bde210c08f8b5880b725f43ba86ed00b61ba2069c5bd09ce165435f84f714ee0d0c41b883114a21f4c4be8775033a17342b4856b09621c9449387ab0e92008447985030a860f2c24183e480b706742b4856b024a12c43cd4003800e000c6ee805b025605ec27b800f0ec6240415985950d7e224447b80d301ee14dc213819b0dd206740d1883710621f4c3ee899b121e32142e887c50e11068e2ca86bf0db6306453b832b11762f341908ad105e626b46c98203064606cc67e8c588337165435f8051121d05ee001812b00b637742ca86bf06da383c42487f9121e28cc0b5c89100a223da0b2c8490ff228cc46c8051111104ae2ca80031bba1afc2fb80f681e71f5c47b405b800e13dc367805b01e603146d583b7033503ce02d8003000e1b3c27b85950d7e068c5c080f3108a210c3e988330dae1b6c195821d009e14042fb8d6881e7000c02d8ddd052d016e00380031bba1b3c27b859500b6068c09580f3121d04ae27b800f1bba001c36785950d7e211442185251066093a079ce0f0dd20db4339899711be23e403e8b971465016e0018ddd0b2a1afc47b853701a633f442f833500b623da069c16500b7330c4854003800e13dc2ca805b05da034c00789010b7a000c20c85ae8007003c36781a300063312069c05b000e1b3c17e83f50b2a1afc2fb808f00722e8a02dc0070b2a1afc27b86cf00b6034c41b883b0fa61fe407982a705fa01041298e0681e7034c418897d106e1f4c02d800709ee1afc0078901121e139c2de80f314b21c1a079c6cf0255034e02d80070d9e1afc06980f302571bec1788e6681a7165435f80d281e7165435f86cf09ee1b6c1958007001e240427385bd1122217c7058a77190a23343e78db10eea290a02dc00709ee0bdc20c805b015e003c48085bd01e6237c471888910ae19cc4e68c8481e713dc00789010b7a139c2ca890f14661fd43e98b850e0d016e00384f70b2a0a9c487829511ba2e945c2890a80832404487842d0b7a32145198888804300f407880d4800f001c010890100b6229c2de84e70b2a1afc0958843109220cc3d487f90dae023c36d85690ad6121431980f304360102095c5bd09ce165435f86ed165a0db445d812b0f9e1f4c3ba88370ad61b6c065816a825716f4374812b189505ae1958322825716542de86e91ba218cc584819d09ce) (ReplayFast.packedGroup 6 0x1043764117803e17f40348e4d005231340ff82790c5a05e40f440f3803e1b2441640d9803e09342ac862b05f2369c22c40d3803e02b436780bf0bfa0fbc73e824d1b4215642088da7024a0e5c1ca8689006e137422b86b51aa62d9413d40cd803e17f400086cf0272169410240bf815a363400f85fd0d9e2404324865d16262b84418897d017e04e46368204817f17f46ee85ff0dda00341b6863d065102b6367801f05da093400f85fd000217fc7698f8508060a8c2eb8423192a02b404c84e10d1211b405ac4db099102b64cb831b1cb9010642288490fba1fe462887788003240400f8041015a00044b782f30df21fbc2fb80b19b1a2e8c57040018bee240402080ad1b1a1b3c570883b0ff220c400f8d410c3e104403a84f705660c3c0588ddd0b12000446484ed00b500062c48d8d0002213c547888c8003162443c88f7121a13b400040b1803e187c208854f024a187c00f8991072e0e5415f8151006d02b6367837d037a1bea023c0f3120101062fb8038803f0104055400195ee29dc1a182df106229444be87750cfe00042b58569003e0bbc066846302ee1c02020c8eb0082011c11e86f51796018c1298901008a161c0568b4d0dd2242c5c2816a806300cc01880d8815b011c12980b4808f094c02087630dee018c37a80bf1202045c2fb85ff015a099c5a6890f002e37344758587008e2f345f08673065d011e37489a7008e161c3bc40ad8dee018c37a80bf04a624045c080ad06da05bc47b821f01a601f46e98c4d0ce60be43a540ad8dea02fc4f486f700c6094c5a688f7034602b416382f90376243a056cb81017e094c0c581b3006a080c05882c905f202b40ddc6730e95068e5c087110dd105be5c0825306da2d343e4414d8dea1fc44be829681a7034c62941178bee094c02087630dee018c05f89010bfe17f43638b4d077a045c03e8f0f06da373410f88c911ce078403b4117817e094c0d182c7040606ca021c4e70b7a2e1444489fd10ad010637b80630dea02fc1298901008a010405e8117179616f40b7815d11d6161c48584e70dd22114421884710961cac3d4881b0e26243c3ca856900862244466890d10f2387c16f861918ca05344f9416f808202f408b8553017e094c78e82210c02103c2ed83d5124612ec6cc41178082154c05e82530bfe17f478e8e431d32104c2ed8031072e2c0462b40d58bfa18f400683268083035405f86f700f2018c37a82531202045c2de8e13108a21243e987f90082161c4754041920216f470a80410c7d045e129811681ab02fc2fb81650d9203520acc1fd121d045e05a88ea81ab17fc2fe8072817f094c17b83c701561bd403186f7000a03540dd86c5017e10645a8801901f220d437280230452295207cc35b18ce295205fc0ab017e33f408b8c59000a03e412980d503761b1447586f700c61bd41e382f7120201140ac836d19de368c191827d14aa25144a38449089a05bc2bc803708e202620acce0f007b211442487f90079045e05580bf19fa001407c8253169a03540dd86c50a6a240447584e70dee018c37a83c705ee0114164836d072e383c2708159108a210c3e987a902de24cc4a38d270a0215ac02780cb022d05be372835b128a319c52a84d908da11242bc40bf815603e41298b4d01aa06ec36286f700c61bd41e382f70ac205bc05f8c7d058a368c13e8a54837702ac07c88eb04a6035437a871f02ca2d345c0816f00fa2404485823d0b0e2e1433987d711b105be5c082f705920db43888e0e82cb17fc2fe8e431d823a6207cc2f704a624042fb84b908de13a4359853506da01f410f80b511cd03d63b18eb0815702ac48840d5808a23ac48085bd0dea2f2c37b85870dd2211442487f9121e28cc46e803d8b0e16f417b8cfd0e3e18bc51d8535007902d600189110dea2f2c37b80631202139c27b80b50d86189405e8b4d1b9a035417b86b300fa1f5c33088c9111a07845de40d58006244437a8bcb002e23dc023c58709ee37340228c6b108a21243e987dd0ff2286c1ee8046817b189425c80bc816b000c48886f700c602d4153889110be2e9400189110dea2404273890f09ee349c4fe40b58006244437a8bcb00c613dc0228901169a23dc635890f0b0e0592044c2930096240427685170e4e1ea41d186f51796022402c890d0c6e2d34326863b0c9e15c42b480f50e321d1c05a88dd02de035429f85e910be33f470f80f910f105be30c83fd10f1035653f8407128207c411d80d5127e29f45fc40b58a7a185c05a40898096240427685170dea2f2c3f08283050e0a245a68e13108a1f740af816f0a6a1f5c28d840503761c041bb82630e6e0eb4170808882df012c48084ed0fc20a0c453828511761bd410d81eb075a05bc1b6835d15820c8c08486e483d7229c16f81ea82df012c48084ed0fc20a0c45382851176145c5a686f51c2621145138287045605bc693805111d5051e0a38379075d08ae37a8bcb0096086c1d6836d06ee068c0dd8cff059d086e13581eb91ba1c7c43c416f8dee012c5a686f51c26210c39388471036083c03182190c02017c195884b0e2605bc18c82c705ee0be45e1405f8dea2f2c02586e50c92017c0f5863911a2246448984210a46368443e405f80be0c8210cc3d50a1a19c4289420f80962d3437a8e13108e206c42187a90dee175c2d98bcb00c6)) (q (ReplayFast.packedGroup 6 0x16a43d385a11b0a0d4c79f401f8bfe002c1b6800100ce0e7c60a80210afa160423c80990bee17fc030800b0002177404e854f003d00862ff8061122200042c28d850bfa169c6c685f706561ee436d81fb106215cc4be86ed1bba153c4b4852b1ebe336400fc12b061a0932000c01f000200840b385f70b46168407e8f3b0df50086000801f0096008417682f305f203341388073151236147a240738002012c00f807300420bcc17c82ed019a09c42018c59059e05c471883d50711033601082ed0002012c4888d8d00e60be400f800b06da0e5401b80cd1852100c6ee80ef067d033602589111b1a0f5c5dc85851bba03aa039c02100e61b1c06640738002012c4888021003e0bb417c855904aa008c0398d011b1a143c2c2808f107220240b9817102ba00e4105800b061e0ca43bb82cf0642316419582270a9a258401b866d0466034c2e385c5124e1db40fa86391219034e6c68a50819b000402589110042007c17682f90ab2095401180731a0236342878585011e20c44be8da706da36dc1608b470a5a0f22039c02105da0be400f85590002095401184eb1b4e002c3008e310c4a2a241ca82c1006e39745dc850b1a21008601080010096007c03985590fde0954013824d0716364c1a9815480e70084000801f019a153c4c889b7190e14444158d8501a60f643068cbd098601cc12d8be703023402069c01f0002002c5e98da5072a1dda066c001009624446ee8021003e002c06685fb0bf2081c7188d8d01a60db41ca8037177203be2c280eb8ea2023a069cea314bd03362b380218042007c6d082f7000203344c886cd00161384208801901a61acc6ee853511ba23dc20a890a81b3244442f88f704822372069c2c518b2041478540cd8c5a189c12d4021878e0bdc000804b1222007c00582b309d233bc1648a5f1c620f640d68bd30042316202fc85f11ee242c08888dc808f04541b540318f422f0a000c901003e000448886f500c6017c02385f70bf22f2c06688f70062026406987d700fa036461480eb0dca0c9c1918223181903ae000891100c6007c02380750062017c2fc89010dea17dc5e586f7019a23dc04c8c6b10961c4c1958bc281b3007c28785131cba156465386c90dca0c6c16440998aba121a03ac04d00e900c60008911003e16b42c280cd169a1bd402385f71796017c2fc86f7120223dc2768c6b10861ea42b580cb0062055c04c82f91e1e01942ae80c28133000448886f5003e011c2fb8bcb019a23dc0eb820b0b0a240418780d30131033600f805f008e17e42fb854f0199034e00f80470bee217c02f85f90a6a14fc47b80cd9c8625a42978221187102662de84ed18d621243a785690ad61fe43eb85ef0bda03bc5af848117d9011e02f800112221bdc37a8901003e033429a854f0aba2d3406c80470b0a1b8c0eb81ff1b460c9c1b680cb1c1e210c42487a90ff215ac2768778808f007c000891100be03342a780d90bfa034c02388350dca01a46538512808f007c066854f0002244402f80d301b217f421186c50d92157400c85d70a6a25140758c4d00fa316404c8e4d008e1e0c01b85130cda11b424c84c881d71bdc03186f5078e03e206cc01f00c61bd4300820f04320d747bb40cd8002244400f805f019a024406c8601041e351a06cc01f019a0004488805f01a624042fe820101d6143c03280d881d716ac65484ac81b3007c2fe82f70d9a18541e3809101a61bdc03186f50a1e14340348e4d106a303c50a832b06da0c640c58e0f15262114424866d144e1fe43038999119e23e45bd8860819b0004488805f01a6007c37b80630dea061c318841101b217f4066816503ae143c61480691c9a1e0c41a8c0f06560db40f98e0e81b3007c031860107aa355c107850c81a7007c37b80630dea36842ac818703c6008c0668601043213ac1b4820e819b0d6c33181ff0462051413f405f8bf605c400f800112221bd402f80911b420bdc5a683b501a610444228615144e17fc6f5405f920216f400089110dee23340b8800112221bd4069805f01b2033443c405f908e206c42187270bfe017a06cc35d063604d416740d38bfe384a066c5ff0002244403186f51c26210c423884b0e4e206c389805f065605cc194836d11220b7c5ca890e80bf007c07586f70dea1b94560805e815b28b402dc5931216186443c4001815a1be405681bd1b1a0bcc6c9818b135a0004480801f174a162402d89910c2a28b42fe8e9680b70bcc4d6838b07460acc18788f701ee13b42fe805b10621b6c1958ad11d7e36c2056c6cf0df6000448080ad0b7a240401c80bf108639fa05fc8330f52162457086b700b215a205ac53d0a92216a056c0010d9e007c2fe80ad0bfe033434380b507da070c24c85a50bae108c05f83210646080c75f8c0e817f0e5c1ca80d2816b033400f80ad0d9e17fc2fe800101b202d456b850d024a355c24d8495072e0e542eb842301a502d636780ad01b20334343801f017e17fc2fe80010a9e15742eb8423003203cc2898c2904e21e0c1938397006e191432180b481e7007c2ae854f004e17f424d84950a0e03cc72e86c9189a0b243168a55063e1abc32340f398b202643c180d38d1239e2066c01f015a1b3c2ff85fd000224040668ddd01a60364416853501e6157400c81170a2616142da8109022a3974191807d06da) (ReplayFast.packedGroup 6 0x17e003800100fe1bea024c54f02e9011e2f685ef09aa12da01dc00500d6001c0268001114e00844888113000a240401c8ae1106e1f7401d888d1a92213a01dc001114e001c026802112220014089890100722b8441b82830ea623da010c007009a0244006c001000a1bd45e5804b06c61eb2003c8eb0006244437b88cd11d6000c4888001114e018c129890109ce01142de83f11121001600280070155001600382530002229c00686f700c61bd402380210dca001402f88450f0e240402285f701c20a0c39584e7092e14ec3114021808e001c0108001007617fc37b80630dea0cac1ae80490bfa17dc0328061102d01967af806480c3210c3d4884504a62404000804500c2032c3ca888b0336231a032c55710063722030c7870fa6094c03d8e5d00fa018424b87d1110d018600088a706ea076c10b875680930cac023800700021bdc03186f50092017e2fb88168093094c00088a710961c4c48788cd008a0dd40ee83ad04d621a42f583f0808f001c091403b8042145c00686f700c61bd4003825312020004453858500661b94195894508fe0dd401d86ed0dd617dc0f2403b8066212c38988450f0e1df41ba80450b16161c445875705060b4c60d870d053a051c3818737007500ce2c388c680430094010800704a61d8c0228001114e0fc461f402580c62242010c00704a62d32006c5ff128e03544994007804a00cc33680070bfe011c2fe800d009238c458086430d120c84010858506562d3402f80610b5624447238a5080c325142da405f80c613e40c286fa804317fc02385fd0092009400088a70132144c287855907de009c01081850ac900862ff85fd0132011c024850f0ab200640128e3100662c045a6851307ba24040038643064200042fb86890cda229c6bf80210dee1b2436287ad0a82092442283bf1eb63bcc3dd887514ea21c2010c5351222008447b83750051011e0198007147d00a605287d6804b00cc00380010bfe00a4012800d147d00962a7882b004a0fa41e8810b0a5e14ac1d48095098e176a014c5ff0066001c023802900e628fc2fe8048808f17fc00381ff008e018454f4047800e2c441ad81ff004e17fc03385b48067001c2ff80470192080c0ff80010bfa17dc32280d3064600cc04c805f0862143428780f119521264726809d084601a434383c30bae0192034c0070bfe17dc00080330bfa026402381ff00be03c404e84230a1e3934034850d1952126406986450192080c37b85d702b601962648141006d017e2ff85fd00660264000854f088e001c2ff8047019217f4069805f1cba3b4c03282cc814b020c2ea884e80cb153c48889010a6a019202fc54f122237742ff80470192240400085350bfa00cc04c80d303fe01f4052813d00be01962c480e480bf0004453805f0296087a02fc8c914e201044ea4033800e034c19185ff0bee17f402380c9040607fc2c2811503ae00a4488849d006600dc0328e5d00e6144469e85350ab2017c072c9111bba00044808007114e0e8c4988e4711ee224414182a080cb011c00385ff03fe075c48880d30646161419585fd000201944534033800e17fc02381ff03ae24440698323022a00a42c2832b0bfa0004453803301ca01960278ed300ca224442f8283197103960668e5c81a7011c00085ff0bee17f4064890103fe229c0068049063a00a4630807301ca075c24e8e471bba144429a85590aba034a072c5ff0bee00042fe8049008e07fc006802900e60c74630863d0192240445380990a1e1b9429a85591c8e3774069c8f7112213b43cb84528193080c0ff800b1e4a361401b84bf0419011e00385ff008e019e2fe8a8c808f001c2ff804700c317f40248328808f032402384a1092a191a023c007019231bc00380291b4616d406440078002001c18f81370bfa17fc7188049001a011c60a80c900c224cc2d5806705510186000804700ce0182064c50f0a2615645494061808e0004003831f0bfa17fc7188049001a04dc60a89110636229c03086470c9235ec014822d055e391c5d281ec80c311ec1e984950a25011e00385ff0bfa38c4480800d00920c6c1b68001114e1bdc1dc80470043391c448802111ed011e54f80730b6900861418ca2800f17fc003401f910e22242988868800f17f400f8645064e008400380010dc602642234021803e19141938007128a1b8c2498c86803f0324030800100ce001c7a081d7003e00dc09d8c9b00d224cc41a83190c8d007e12885a7128e191a003c0610002019c010801f06da244402380070a9e0e6c0bd4007920237743a88589000e0392023c00100ca026472e81210276011c08c40c98bee0184010801f06da00043368643182a0c9c34a832b0dea244472389010b12339a030c5fd076e0004453801f0dee0e3c2d4802106da0c9c0ff863d0c8a018472e807d019a00a4064889110be2e9414182d714d50326184855d005a054c41680c908960fba066c073014a1574414809880e7153c32d406192020db40348e4d00ca00a403084bb098603342838072819b128c28480739d36175a030c9111b1a25a4448885f074223da010c5fd00420d3c76983b8804317f400085ff1da6397409d8021182a01840ff831918c1018619386471af63252010c645064e325424a84930a25007e000800b00420e7c00f8251064e32542398d5e8043))) (q (q (ReplayFast.packedGroup 6 0x289c487842f0076244400280070012377470988431066009458680290b0a16642c489010076244400280070012009c6ee8e13108620cc0128337004621143c386c10016000445382830cca21e4395806905aa13c4277885f01061c7415c818d0e0900a601d8911000a001c6ee80250d8203da005c00b119a00a401ac8eb0dee0672014c0250526002c0038005006a157402a88cd0df206b40144055806a15642ae800b000e002400286f50096240437b88c91e26234446788d310aa23142768c8a806b00d4488803b801630fa01ac00b000e002400286cf119a0c1c37c86cd02da23dc30a8208804b009437c802780162332012c00b119a1bdc0028891006a244400280070012377470988431066008c17f8025004e1b32011c003000a094c477802311d1009e0008009000e24446ee80050c2a37545e58e13108a289c77b8025108e206c3ee88a70cde005c01d8039004e199442f86a31202029c29f812d168100ee0048630804b244400180070012001447588f70ab20a3a005c00711ee002c004890a8017000445380050016244402589010012001c1ba86f51c1e210c276802505062f2c01d890d04ba1f8201dc06311221924002804b120213b400380090002229c1ba86f51c1e212c38988430f5221143c3890f169a0dcc02c85850dca0cac044400b8016001401c400b8002229c1ba800b001200146f6400b801600044538375001200144868dd104b9002e42188330006000445383750012001c00286d70db203fc1a2800b04a61c2c47488ef11ce25b42c88463194607dc38e400b908620cc36c832b125a0e8c4488b9d000e00042b288a6800f00240028001114e001c00586f5122200e401d854f00aa23346e88d2f10f2242c1ba82d90c2a105c0ca89dd0dd6040c4c88585108a2244182882f153e289c15284090c15015637c800a8077002c01bc6f50155002e00480070016001400084b2801700145e580070012002c2a78553008a094c0da86f71222385c68f800311e23174333400b8dee244400188eb0002001470b866512222f2c00388a7004e2404005890f081a19bc03488790c2a029c4488e470b0a361416a8d830506277436b820b009e0e1c41c8bfb10360d2c130400b800a0004005826904aa174c772835103f216a4190400b8012000404e8c1d09e6174c2d44007800e02440058005006b06b44808027800a2f2c488803900bd002e0138009000e001404889110072153c00088a70df200fc1b281a91c8e22543ae8183001627744b689010b0a116c6048580804f001c04889110a9e002401386f9007e047a013c00701222444360800500722f2c0d683911201008e478804505c900862a78d5080170024000854f000a229c00581031199002e3ae805e8013002c00486490076001400088a70072244437a804b0dee1b945e58891120216142de86e910861ea401088f709da01644664021800e001400480391222002c32486e50b5a1bdc01d80210002153c0118511004e1894363812900362f52013c475069a100a011c0070bf6153c00580090c921b9401d80010a1617e40cc84750c1a3a6a005c0210016189400280090072244430a86f51796012c48086f70b7a1ba4423881b11ba243c006c4d50649002e00280090072244400389450b56000445386f51796012c480802100761bdc2de86e910961c4c422877d11220cac005800d121e00b446682d106ea14a2005c8a70506153c4c884750172035a004c0010012187c00380050046240400585fb0df2009c01a89910bba17e440e4035801217e400080210df200ec18680070d92002c00285fb004e00dc37a8e310b4e06dc56b86870bb2320c6544027806a17e47188a288047002437c8001114e00ec00486f51c8e244401380230c3e0084003830d11222644141805708a9009e01d80090dea008c30f8021000e000420680fa8047158c00486f5105e2442004c0050012012c0328bcb007600840038001114e2d3437488471036009c02a8625081a23341ba802304ba243202cc56900b20fc2013c9e911ba2814487402380ca0004002800900962d345e586e9108a240401d88a711ee13b4046400980ca00ec0108007000a24447238ddd00121564312806104aa0f042fd8027004603dc00b8bc509d6161409f406180ca24446ee803b1c8e001441780f68013008403289111bba0014332803b1c8e2f2c07b86e90b0a211c40d8067001202c448040098076001c002800b0bf601a40308513038230a400440698aba38ac2064065800a0194480804b05fa01a401d8021000e17ec0c3800500961994005854f00020ad40248c291aca0f5c297826f0836361409f850c80d301944808005016d019e4f48225121d0196002803b0042019448882fd01610196003803b00420004032834d00a901960028bcb004227a437b85bd02b21ba2030c5f9027d00ee003803b069e0bfc0d0405f8b7a02fc5b5403b80c62444000801d0df50086003802100c61dcc18182770df500a600289111bba2f2c37488431066240401488fb111a23f441386c114d100a629a80010052229a010c0070042189c18389910002001437b89111bba1be45e586e9108620cc6018535074601344538d8d00d6023c4808029104d0086003804d000a0004010803b00be02844bc874d058601ac29c8ebf019a28a454f81cf0b4d) (ReplayFast.packedGroup 6 0x263476288330cf609741a48ccb016500ee01d804111d615644dc86150c56013e0028bcb05da158c00e80010b7a127c4228a270c0e18140c583f712e227442f2813b0bb63694051802880832a9c475403b8ac600040138303154e141420c88590a6a1d8c5a98244804f21e42b1803b0dea009a01dc8a7000a2f2c01d8a350c32243a01dc0011176201c3c68aa4800b0014475801d000a003c480803b008a139c00088bb114e16f41f9403b800222ec00e8005001e2404022803b0082385402786f51222347c00188c710b20ccc0a785bd1499013e020801d000a00ec023c00f1202000445d80470b7a38542c3803310b223c41b8814f00ca269c3764047801e24042de8e150002127c023884880830bb4000801d000a003c48080450076018c37a80690ec637347c28b4d093e21143e9804100fa26244cb81a7073a04dc64d804f1a4e135a020c8450fba373462881e1008101a600e82ed08323e12031c045000222ec4888d1f0006231c1998767107a1c4c0318419147618ac2324063808a000c00088bb118e1d9c41d87f910b2053c6e68ddd0bdd0016034801d000a00ec553806300f737740044063800a1564553803b003a000445d806900c61bd401385fd0bfe10c47698d850a22197c7cb83cf0c56000445d8b39158a16e43368c371b49009e0008911004e22ea034c005154e00747c24063800a15642ff81df0df6000445d88a7051600ec0028aa7088600742d18901137a11040df818910f1001601d801d000a018c04885ff1f0a139402440638002001437a803b003a17f4031849f10921fe403488cf11be23e429e894a80d30074002803b0dea00042fe8063047a006446e40638b722d347428ed316b50066339849f108a21240af87f90031015600088bb003a229c4de84fb1c1e211442487870ff2131412b8ddd091e0066245885a800b00ec00e86fb00aa00140128006800b244401d80631192001400c88a680c7000445d8911003a377401d8069108a1e1c4668019114e03b424782568033000445d89111bba1bec01d801900c6015439a853500d2210c419862d02fe03643b385850bfa3914289821d1c460fba034c0011176311446640639bba007401d8f85001300044de844300110156000801d05a20c0c1768007137a3774004c00914562ce2023c7f9008e243a016c0710aba0c1401683830002112c5b982ad1ae2145201dc001003a00ec2db8cfd120216f402a8b39108a21243ee87f900c61bd4487806700bb23ac2c3805c80cf08e4773405980b22402031c01d0b6e24042de8cfd060a244439a80030aae157407a4055803a16dc48085bd19fa000445d8259156a011402c86f51222347c001805480b32e042de80010e22127a01dc01d1f0a00ea02acd31118d00ee01d800111760c1400e80551222000c6ee8b39108620cc37d8a03025e011400788c71a3e1d9a02ac001137a007401d83050dea04cc1f1890f1c1e003c422884912022d343e987870ff223ac47b85370b0e28cc10f8a130bde3bac03e804f0286157c061403b800222ec182801d04b200ec37d88a702660f8c00789010b7a23ac27383f2803b007437a89c100a9015e48085bd1c2a000445d86e910921fe402b8587085a011c358405780c623c202ac01d0dea243c02a801d000222ec02b80590fb20a9c453892f10921fe42fb806080c7231c46b88f510e5018602588eb11ba24042c3854a80b3015400e86f50b3e17dc02c804b12021bd400088bb001b23341b885bd0dde20fc0064059803a17dc025890100aa1bd42cf80571c2a000445d80af114e233449785bd10921fe40328047029e161c42c40578bee007402a80910dea015c2cf804b120216f4006881512fa081c599400d93d2003446e405580aa23da00ec01d0df5015602c86f5121e145c02a80631b9a01843b189010b82000445d806700d221644638a61114e0bb427f819710e501a603089010b0e018c2e088cd10be053451c40678a2e01540318dcd0dea018448080450b82158464888eb0b0e011c3fa87fd0fa61f743898a13009e06441758bc280c7015428b80610ec601142e080011176018c21c40658be617bc2c38ef480c71bd42fb80550a2e1f645c08305000201844808bcb0fae01f44b889971b5206bc0d8839d003604c406085f90755018615d8059818a015600e80550bee02da02ac5f700aa015e049804d0d21015602a853f10bd015602a807d00ae36a410340578b82145c0008596803b007405d4055920231443ee884500aa1dcc5e58c6a80ab081c4808c510fc61e3400088bb114e110c50488cc803b1bd448882ed003900ee37a80070aa60e32014c80d021a3132012c09102c1008e62386731d91001e37a8911000623ac48586f50046001c0008bc7003606944888f850049009e466887910be2e9470c40258002386c45d4007800e229a011c6f5001700047054009800222ec453828b18e22dbc5df81c4800f1bd415980011176001c0048442800f1bd400088bb0566001c004c12f1c91001e00088bb051614cc159809d0b0a217c34b800111760dfc1458007118a21bc2a4861b032a052400883490f121e2c34286830e1e1fe40e381c90aa2084a003c6f51222000469088ba800b0acc464885b05b6000445d88c9066637740cf8b791585000601386f9000e37740058009000200145e58e13108a)) (q (ReplayFast.packedGroup 6 0x264888c491416017c42288430cae195451387a912161a840c785c1000222ec2768589019d001e2e080011176229c003837f0dda210c41988dd000a103437b8911000218bc7048de112420cac48081930ec1001e00388a7000222ec42f80830a8e0ac2003c005060e001a002c0051199001e0b688dc800b00244538007004e0b4c00088bb065a0dbc00a81b9001a001455088f7121e377412f89e1056228bc42f88451086212c04380850fba1e443898313047e058c67e88dd0a7a00bc339815e802b007c006c001002a0064301800f1202002400680070b7a243c59c88490ff2017200cc90b002a01140198015000a000419d89a4802b2334013801510f2002445382d3000222ec1b7854f000a2a8404889110056263200ac007121e002445382d3000222ec1b78b750f461e7c3c3897d00dd003600480050002005400686251c1204042c9400d800a002400a800d000e2644186890f069a040200ac00d000e18bc139400d8002001445d80451576004a004c005000222ec004800d09ee011400a85530e3e004a00ac00d09ee006400789010b0e0024002801d121601e40218014803b002400684f70032003c4808587000e00742ab890f173e16e42bb890a803b002417b8019000e010200cc00511220024153885f001a000c48880190576240200cc007001a002427b80bd121e139c2c385bd13f900360048005000222ec00e8015001a222c46388ed050a0cb415384b906f600643d1400d802a00744858009000e001400088bb005a0a9c0068911062e22440158030801b002400382a7005a005c46a854f000222ec01185f7179600344804023800a30bc0e189ee803b007417b8009004a23aa00ec009000a008c2138007000222ec00d88b9021e005433988cd06e200745398b7910ed008e47583b3000a002c00480910d9e001400088bb0b26233443c802311210056003890e801300244758015121623dc0048015001e2404003890f000222ec01380450b8219a42c380511d8d00560048015008a001c0198627035500ce00280011c0d00560138009000222ec3618015120200e400182bb1221005600088bb004e002436180370b0e00cc00a81e0806f00243618027000222ec01b8039918e239c00ac859065a005201bc6c30012158c3b180011176009c1428005169a00dc03b837117121bb201bc0090ac61d8c00088bb004e0a1408e885480331df40364009800e001400f8da1005a00dc0048887111a225c4c788890a7a185c26a8be102be0e9a004c0070012243a00ac37116f5002600088bb006e007c0168da1000e001400486fb002a24045a68ec7108a1f7447b8c6911b9002601b801f005a368400380050002002401c89010b4600ec4ca80188077000445d8857118a23647618f008073000445d80070b7a006442b83e7118900de00f890b005b001403a4027800a224200fc0011176001c002890f11ee170443c88cd0bc6224200ec8691112213c44b842b003d001e37a80011176001472486f51222000c00088bb000a001c44588c700560dc43d08843195630ec62289ab0b7237745ff85570115001e003800500ea001c02680010dea244400288a7154206a401d809b0a661b04691400780021bd44888005006e001c01f8009114e2a840d4803b0a9e14cc08f8d22801300140008911062e22ec06e8da10a6a153c6ee8009110e224c4278889111a3cf41b8814f13a6100442188490b761adc35d84f10a3220cc3c887f9010214841088315156e17d2004c001117603a446640078dea002c002c001117600740048305000a1bd45018911004e000c022800f1a3e23b446b88c70ece240441b87dd18d2239c1408006800b002401c8005066200b2002c009003a00e467e8005000222ec022800f120223ac00184e70b7a0fcc4538259015a384c0c5884512e21f7403e8cde80730074013800f001200e45768058807318544878005004e0074007890100722f2c00088bb119a16f44f888490ff2018201cc0451796244470b800301be235a013c0090706157400d806701b5002600e802700120c0c01c803d00830094023403d8072002400e800111761bd41b281cd1222091c022800f0006231c34d8d30807300240138005000222ec01e8ddd00821bd41b289110a6a00e406c8d3311990106002801d000200246ee8d8910921fe44228a270fba009c5d881ad1202237405a88f719a6252a01ec0270076244437a8054807723dc00088bb114e23344d0885e8013007401381b5003a00140138009000e014a004c6fb000222ec01d88a70516110c002804b1202009c00e86f50a4e2f2c4de8e110b7a0d240938057088200241748195013a1fc442688710b0a22ba01dc01d1216001402589010076009c00e86f50a4e013a01dc0050dea2f2c02580270dea015a013c01d12160074002800111760104480803b09ee000c2c384e7008a244437a8bcb004e0bb401e81d500b619ac0ae8ced13a20db409d839d046616f424f86f310860a4455c87a90f2a15a406883cd095e24a201ec2ed0006244437a84f7008a240400e800108322d3401e849e804f001402089010076000c48886f5179613dc02284e7000222ec453828b0e5621140138303083205f2013c041004e2402020c005003a000445d800f00962a9c2ac8911049a00e416882ed114e26f403d828b0a66) (q (ReplayFast.packedGroup 5 0xc17f81ad0849001e2fb80019216002c00384270c0600340dc8631000a000c00482ff13223774301800d0372002c000800f108a384c7c28eb6801f001c00880050006002417f89911bba003c006861b0372180c00587dd0dce092c7ca8bca8023001400180090dee244417f89911bba1b3429a800d000e003c008861b0016000445d88fd0ce6135437481cb108a211c42487bb10361fe426684ab08b9003e00580050006002417f8007121e003c1328c050d99003e0058007084e00340dc86030c610036002800300120bfc0038427001a004c60286cd11ee217c03884d100e6006c0ec836103cd00360038015001621fc26a84271eb6180c00786730dd2046c42288471092289c40d87f90c0e00343548215122208dc22e40158152180c003800f0026003447b8911002a24042c485df003d005600180090016180c0038427035a038c78c80488027002c0038265121d003e2dc80050006002417f80011bba26440738ba48007001437b80ab001e000c00280011176006403a86f90dee229c55089111c8e0dfc6ee87510dda17dc41188430fc201ac19c856e801f001462d80031b1a000445d86cf0026001437c862703a1000e00286f90005002e37c8004800700740018001001e00540738ee5002e001437b8911000e109c45d8891001600ac4218eb701c6025c5f5401d800e07bc47b40158006001437b800f0002005200bc003000a1bdc00780010b7237740738015881a264413982f304d9000e00188eb120216f400a8007000a000445d86f70df224442c4801711ee170c6348107112d005e4808589000e000445d889311f2245401587f317e100564808007084e001400088bb0a9e16f400a82f30dee1be44c889110b12005c4498915005613543f98ba90be221840a1809713c62e8406384c30036074c6d682f50bb5005e00280150dee1be400b8901122216242de800710be177c4874017800e109c04b89e307b2008200ac901000a000445d88a70dee24442c788908007000c0068910800f001c004c0350009001e002800711ba1be447b8009003a008c0128015000a156c00b85591b5a0edc2a6841309760ee44b98b27164a38147264025800a005417f89910c2a27444cb818b013e0b9c6d285b91f0a28b2011c0050df2002448580011176229c1bf828b000a00742ad885f002a007c43c8673032a0b741a4401f87be001200ec015003300340054015800a0c1c0b6400d8dee0012004c28d0009001e28b8005000e0bcc46e86f902da15643f786f70d9a18540068901121e002443c400d800a156437b82f3000222ec0b687ef1c921b3449080e70052176434f81690769) (ReplayFast.packedGroup 0 0x1c0058bcb0002240400286f71222385c02f4001800e00040058009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835470 : (runProg 6 (evenMask 217) (s1835470,get4 s1835470 0) p1835470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h50 h59 h60 h61 h63 h89 h105 h112 h114 h122 h123 h125 h128
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u48 := (R (R (R Z4140 u50 50) u112 112) u114 114)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s1835470 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3786,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1041,Z1754,(R (R u113 Z2537 113) u114 114)⟩,⟨⟨Z481,Z4046,Z481,Z481⟩,(R Z1215 u72 72),(R u6 Z1909 6),(R u63 Z2821 63)⟩,⟨⟨Z656,(R (R Z4133 u50 50) u114 114),Z656,Z656⟩,Z1415,Z2140,Z3319⟩,⟨Z876,(R u63 Z1549 63),(R (R Z2327 u105 105) u125 125),Z3569⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3833,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1091 70),(R Z1795 u67 67),Z2679⟩,⟨⟨(R Z521 u67 67),Z4066,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1294,(R u70 Z1951 70),Z2878⟩,⟨(R u7 Z695 7),(R (R Z1476 u89 89) u125 125),(R Z2196 u59 59),Z3378⟩,⟨Z925,(R Z1586 u127 127),Z2360,Z3615⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3881,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1129 7),Z1834,(R u113 Z2738 113)⟩,⟨⟨Z574,Z4086,Z574,Z574⟩,Z1354,(R u71 Z2000 71),(R u57 Z2953 57)⟩,⟨Z735,Z1493,Z2232,Z3434⟩,⟨Z962,(R u128 Z1628 128),(R u63 (R u48 Z2388 48) 63),Z3661⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4026,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1170,Z1866,Z2787⟩,⟨⟨Z619,Z4108,Z619,Z619⟩,Z1387,(R (R Z2061 u72 72) u112 112),(R u128 Z3199 128)⟩,⟨(R u1 Z798 1),Z1519,(R Z2271 u112 112),Z3501⟩,⟨Z999,Z1695,(R u48 Z2437 48),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3803,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1053 u69 69),(R Z1768 u3 3),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R Z495 u3 3),Z4051,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 Z1226 57),(R u6 Z1921 6),Z2836⟩,⟨⟨(R u70 Z668 70),Z4138,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u124 Z1420 124),Z2158,Z3328⟩,⟨(R (R Z896 u66 66) u114 114),Z1555,(R u48 Z2332 48),Z3577⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3854,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1099 70),Z1800,Z2683⟩,⟨⟨Z527,Z4071,Z527,Z527⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1965 7),(R Z2884 u64 64)⟩,⟨(R u7 Z703 7),(R (R Z1480 u89 89) u125 125),Z2214,Z3385⟩,⟨Z931,Z1599,Z2365,Z3620⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3885,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1142 71),Z1840,Z2753⟩,⟨⟨Z579,Z4092,Z579,Z579⟩,(R (R Z1371 u89 89) u123 123),Z2005,(R u128 (R u124 Z3097 124) 128)⟩,⟨Z751,Z1499,(R u48 Z2241 48),Z3443⟩,⟨Z976,(R u1 Z1644 1),(R u63 Z2394 63),Z3689⟩⟩,⟨⟨⟨Z454,Z4032,Z454,Z454⟩,Z1178,(R Z1876 u5 5),(R Z2802 u114 114)⟩,⟨⟨(R Z628 u69 69),Z4114,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1403,(R u57 Z2072 57),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨(R u65 Z821 65),Z1531,(R Z2297 u61 61),Z3514⟩,⟨Z1003,Z1721,(R u48 Z2448 48),Z3735⟩⟩⟩,⟨⟨⟨⟨Z161,Z3817,Z161,Z161⟩,(R u6 Z1067 6),Z1774,Z2639⟩,⟨⟨Z504,(R (R Z4056 u50 50) u114 114),Z504,Z504⟩,(R u57 Z1235 57),(R u70 Z1935 70),(R Z2854 u127 127)⟩,⟨⟨(R u70 Z676 70),(R (R Z4151 u50 50) u114 114),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1440,(R (R Z2167 u105 105) u122 122),Z3337⟩,⟨Z903,Z1565,Z2337,Z3591⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3873,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1105,Z1823,(R Z2696 u114 114)⟩,⟨⟨Z551,Z4077,Z551,Z551⟩,(R Z1321 u122 122),(R u7 Z1974 7),(R u128 Z2896 128)⟩,⟨(R u71 Z720 71),Z1484,(R Z2221 u123 123),Z3413⟩,⟨Z942,(R Z1611 u64 64),(R Z2377 u112 112),Z3642⟩⟩,⟨⟨⟨Z424,Z4017,Z424,Z424⟩,(R u71 Z1150 71),Z1847,Z2761⟩,⟨⟨Z596,Z4097,Z596,Z596⟩,Z1375,(R u48 Z2022 48),Z3175⟩,⟨(R Z760 u8 8),Z1509,Z2253,Z3469⟩,⟨Z985,(R u65 Z1670 65),(R u63 Z2401 63),Z3708⟩⟩,⟨⟨⟨Z463,Z4036,Z463,Z463⟩,Z1193,Z1884,(R u63 Z2808 63)⟩,⟨⟨(R u6 Z638 6),Z4119,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1407,(R u57 Z2080 57),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u113 (R u65 Z834 65) 113),(R u63 Z1538 63),(R Z2302 u61 61),Z3524⟩,⟨Z1019,(R (R Z1743 u66 66) u114 114),(R (R u48 Z2459 48) u64 64),Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3828,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1076 6),Z1783,Z2654⟩,⟨⟨Z512,Z4061,Z512,Z512⟩,Z1290,(R u70 Z1944 70),Z2862⟩,⟨⟨Z686,Z4158,Z686,Z686⟩,Z1456,Z2185,Z3372⟩,⟨Z913,(R Z1582 u127 127),(R u48 Z2343 48),Z3606⟩⟩,⟨⟨⟨Z368,Z3877,Z368,Z368⟩,(R u7 Z1120 7),Z1828,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z556,Z4081,Z556,Z556⟩,(R Z1346 u59 59),(R u71 Z1991 71),(R u57 Z2918 57)⟩,⟨(R u71 Z727 71),Z1488,Z2225,Z3425⟩,⟨Z951,Z1618,Z2382,Z3652⟩⟩,⟨⟨⟨Z434,Z4021,Z434,Z434⟩,(R u71 Z1156 71),Z1851,(R Z2776 u50 50)⟩,⟨⟨Z610,Z4103,Z610,Z610⟩,Z1380,Z2038,(R (R Z3180 u61 61) u64 64)⟩,⟨(R (R Z790 u72 72) u112 112),Z1514,(R u124 Z2263 124),Z3491⟩,⟨Z993,(R u113 (R u65 Z1682 65) 113),(R (R Z2431 u112 112) u127 127),Z3716⟩⟩,⟨⟨⟨(R Z472 u66 66),(R (R Z4041 u50 50) u114 114),(R Z472 u66 66),(R Z472 u66 66)⟩,Z1202,Z1895,(R u63 Z2815 63)⟩,⟨⟨(R u6 Z647 6),Z4126,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u124 Z1411 124),Z2121,(R u128 (R u124 Z3308 124) 128)⟩,⟨Z850,(R u63 Z1544 63),Z2317,Z3563⟩,⟨Z1032,Z1748,(R u121 (R u113 Z2528 113) 121),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3787,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1045,Z1757,Z2594⟩,⟨⟨Z484,Z4048,Z484,Z484⟩,(R u57 Z1220 57),(R u6 Z1912 6),(R u63 Z2823 63)⟩,⟨⟨(R u70 Z661 70),Z4134,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u124 Z1416 124),Z2142,Z3320⟩,⟨Z882,(R u63 Z1550 63),(R (R Z2328 u105 105) u125 125),Z3572⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3835,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1093 70),(R Z1796 u67 67),Z2680⟩,⟨⟨(R Z522 u67 67),Z4067,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1295,Z1952,(R Z2880 u64 64)⟩,⟨(R u7 Z697 7),(R (R Z1477 u89 89) u125 125),Z2201,Z3380⟩,⟨Z926,Z1587,Z2361,Z3616⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3882,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1130 7),Z1835,(R u113 Z2739 113)⟩,⟨⟨Z576,Z4088,Z576,Z576⟩,Z1356,(R u71 Z2002 71),(R u57 Z2956 57)⟩,⟨Z739,Z1494,(R u48 Z2234 48),Z3436⟩,⟨Z966,(R u128 Z1629 128),(R u48 Z2389 48),Z3663⟩⟩,⟨⟨⟨Z450,Z4027,Z450,Z450⟩,Z1172,Z1869,Z2788⟩,⟨⟨Z622,Z4109,Z622,Z622⟩,Z1389,(R (R Z2063 u72 72) u112 112),(R u128 Z3200 128)⟩,⟨(R u1 Z804 1),Z1525,Z2276,Z3505⟩,⟨Z1000,Z1704,(R u48 Z2440 48),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3806,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1057,(R Z1769 u3 3),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R Z496 u3 3),Z4052,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 Z1229 57),(R u6 Z1923 6),Z2838⟩,⟨⟨(R u70 Z670 70),(R (R Z4147 u50 50) u114 114),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u124 Z1421 124),Z2161,Z3331⟩,⟨Z898,Z1561,(R u48 Z2333 48),Z3578⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3861,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1100 70),Z1801,(R u124 Z2690 124)⟩,⟨⟨Z528,Z4072,Z528,Z528⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1967 7),(R Z2885 u64 64)⟩,⟨(R u7 Z704 7),Z1481,(R (R Z2217 u105 105) u123 123),Z3386⟩,⟨Z933,Z1604,Z2372,Z3632⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3886,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1144 71),Z1841,Z2755⟩,⟨⟨Z580,Z4093,Z580,Z580⟩,(R (R Z1372 u89 89) u123 123),Z2011,(R u124 Z3098 124)⟩,⟨(R u48 Z752 48),Z1500,(R Z2247 u60 60),Z3445⟩,⟨Z977,(R u1 Z1647 1),(R u63 Z2396 63),Z3690⟩⟩,⟨⟨⟨Z457,Z4033,Z457,Z457⟩,Z1181,Z1880,(R Z2805 u114 114)⟩,⟨⟨(R Z631 u69 69),(R (R Z4116 u50 50) u114 114),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1404,(R u57 Z2074 57),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R u65 Z824 65),Z1533,(R Z2299 u61 61),Z3517⟩,⟨Z1004,Z1724,(R u48 Z2450 48),Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3823,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1069 6),Z1777,(R Z2645 u123 123)⟩,⟨⟨Z506,Z4057,Z506,Z506⟩,Z1269,(R u70 Z1938 70),(R Z2856 u127 127)⟩,⟨⟨(R u70 Z677 70),Z4153,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1450 u61 61),(R (R Z2168 u105 105) u122 122),Z3339⟩,⟨Z905,Z1566,(R u48 Z2340 48),Z3593⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3874,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1110,Z1824,Z2700⟩,⟨⟨Z552,Z4078,Z552,Z552⟩,Z1322,(R u7 Z1977 7),(R u128 Z2903 128)⟩,⟨(R u71 Z721 71),Z1485,(R (R Z2222 u105 105) u123 123),Z3415⟩,⟨(R Z947 u67 67),(R Z1612 u64 64),(R Z2378 u112 112),Z3644⟩⟩,⟨⟨⟨Z425,Z4018,Z425,Z425⟩,(R u71 Z1152 71),Z1848,Z2762⟩,⟨⟨Z599,Z4098,Z599,Z599⟩,Z1376,(R u48 Z2025 48),Z3176⟩,⟨Z777,Z1510,(R u124 Z2257 124),Z3470⟩,⟨Z987,(R u65 Z1673 65),Z2419,Z3710⟩⟩,⟨⟨⟨Z466,Z4037,Z466,Z466⟩,Z1194,Z1886,(R u63 Z2811 63)⟩,⟨⟨(R u6 Z641 6),Z4121,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u124 Z1408 124),(R u57 Z2081 57),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨(R u113 (R u65 Z837 65) 113),Z1540,Z2304,Z3525⟩,⟨Z1022,(R (R Z1744 u66 66) u114 114),(R (R u48 Z2460 48) u64 64),Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3829,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1077 6),Z1786,Z2657⟩,⟨⟨Z513,Z4063,Z513,Z513⟩,Z1291,(R u70 Z1946 70),Z2863⟩,⟨⟨(R u7 Z688 7),Z4160,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1457,(R Z2191 u59 59),Z3373⟩,⟨Z916,(R Z1583 u127 127),(R u48 Z2345 48),Z3610⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3878,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1122 7),Z1829,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z557,(R (R Z4083 u50 50) u114 114),Z557,Z557⟩,(R Z1347 u59 59),(R u71 Z1993 71),(R u57 Z2928 57)⟩,⟨(R u71 Z729 71),Z1490,Z2227,Z3427⟩,⟨Z952,Z1621,(R u48 Z2383 48),Z3654⟩⟩,⟨⟨⟨Z437,Z4022,Z437,Z437⟩,Z1158,Z1852,(R Z2778 u50 50)⟩,⟨⟨Z612,Z4104,Z612,Z612⟩,Z1381,Z2040,(R (R Z3181 u61 61) u64 64)⟩,⟨(R (R Z791 u72 72) u112 112),Z1516,Z2264,Z3495⟩,⟨Z994,(R u113 (R u65 Z1685 65) 113),(R (R Z2432 u112 112) u127 127),Z3718⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4042,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1210 u72 72),(R Z1900 u69 69),(R u63 Z2817 63)⟩,⟨⟨(R u6 Z648 6),Z4127,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1412,Z2124,(R u128 (R (R Z3314 u112 112) u127 127) 128)⟩,⟨Z856,Z1545,(R (R Z2323 u105 105) u125 125),Z3564⟩,⟨Z1034,Z1749,(R u121 (R u113 Z2529 113) 121),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3789,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1048,Z1760,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z490,Z4049,Z490,Z490⟩,(R u57 Z1223 57),(R u6 Z1915 6),(R u63 Z2824 63)⟩,⟨⟨(R u70 Z664 70),Z4135,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u124 Z1417 124),Z2143,Z3321⟩,⟨(R (R Z894 u66 66) u114 114),(R u63 Z1552 63),Z2329,Z3574⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3837,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1095 70),(R Z1798 u67 67),(R u124 Z2681 124)⟩,⟨⟨(R Z525 u67 67),Z4068,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1307,Z1958,(R Z2881 u64 64)⟩,⟨(R u7 Z700 7),(R Z1478 u125 125),Z2203,Z3382⟩,⟨Z928,Z1590,Z2362,Z3618⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3883,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1132,Z1838,(R u113 Z2745 113)⟩,⟨⟨Z577,Z4090,Z577,Z577⟩,Z1365,(R u71 Z2003 71),(R u128 (R u124 Z3095 124) 128)⟩,⟨(R u48 Z746 48),Z1496,(R u48 Z2236 48),Z3437⟩,⟨Z974,Z1634,(R u63 (R u48 Z2390 48) 63),Z3666⟩⟩,⟨⟨⟨Z451,Z4028,Z451,Z451⟩,Z1174,(R Z1874 u5 5),(R Z2800 u114 114)⟩,⟨⟨Z625,Z4111,Z625,Z625⟩,Z1392,(R u57 Z2067 57),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u1 Z806 1),Z1526,Z2280,Z3510⟩,⟨Z1001,(R (R Z1716 u2 2) u50 50),(R u48 Z2444 48),Z3729⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3811,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1060 6),(R Z1772 u3 3),(R u113 Z2623 113)⟩,⟨⟨Z501,Z4053,Z501,Z501⟩,(R u57 Z1231 57),(R u6 Z1924 6),Z2839⟩,⟨⟨(R u70 Z673 70),(R (R Z4148 u50 50) u114 114),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1422,(R (R Z2164 u105 105) u122 122),Z3333⟩,⟨Z900,Z1562,Z2335,Z3579⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3866,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1102 70),Z1805,(R u124 Z2691 124)⟩,⟨⟨Z549,Z4073,Z549,Z549⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1968 7),(R u128 Z2893 128)⟩,⟨(R u71 Z714 71),Z1482,(R (R Z2219 u105 105) u123 123),Z3388⟩,⟨Z935,(R Z1609 u64 64),Z2374,Z3635⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4015,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1146 71),Z1843,Z2756⟩,⟨⟨Z587,(R (R Z4095 u50 50) u114 114),Z587,Z587⟩,(R Z1373 u123 123),(R u48 Z2016 48),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R u48 Z755 48),Z1502,Z2251,Z3446⟩,⟨Z978,(R u1 Z1653 1),(R u63 Z2398 63),Z3696⟩⟩,⟨⟨⟨Z459,Z4034,Z459,Z459⟩,(R Z1187 u8 8),Z1881,Z2806⟩,⟨⟨Z633,Z4117,Z633,Z633⟩,(R u124 Z1405 124),(R u57 Z2076 57),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R u113 (R u65 Z828 65) 113),Z1534,(R Z2300 u61 61),Z3519⟩,⟨Z1009,Z1730,(R (R u48 Z2456 48) u64 64),Z3739⟩⟩⟩,⟨⟨⟨⟨Z187,Z3826,Z187,Z187⟩,(R u6 Z1073 6),Z1778,Z2647⟩,⟨⟨Z507,Z4058,Z507,Z507⟩,Z1275,(R u70 Z1940 70),(R Z2857 u127 127)⟩,⟨⟨(R u70 Z679 70),Z4154,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1451 u61 61),(R Z2169 u122 122),Z3341⟩,⟨Z907,Z1571,(R u48 Z2341 48),Z3595⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3875,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1113 7),Z1825,Z2703⟩,⟨⟨Z553,Z4079,Z553,Z553⟩,(R Z1344 u59 59),(R u7 Z1978 7),Z2908⟩,⟨(R u71 Z723 71),Z1486,Z2223,Z3417⟩,⟨(R Z948 u67 67),(R Z1613 u64 64),(R Z2379 u112 112),Z3645⟩⟩,⟨⟨⟨Z431,Z4019,Z431,Z431⟩,(R u71 Z1153 71),Z1849,Z2767⟩,⟨⟨(R Z601 u5 5),Z4100,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1377,(R u48 Z2028 48),Z3178⟩,⟨(R (R Z787 u72 72) u112 112),Z1512,Z2258,Z3472⟩,⟨Z991,(R u113 (R u65 Z1676 65) 113),Z2421,Z3712⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4038,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1196,Z1889,Z2813⟩,⟨⟨(R u6 Z642 6),Z4123,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1409,(R u57 Z2083 57),(R u128 (R u124 Z3301 124) 128)⟩,⟨Z845,(R u63 Z1541 63),Z2306,Z3543⟩,⟨(R Z1025 u5 5),(R (R Z1745 u66 66) u114 114),(R (R u48 Z2461 48) u64 64),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3830,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1086 70),Z1789,Z2666⟩,⟨⟨Z516,Z4064,Z516,Z516⟩,Z1292,(R u70 Z1949 70),Z2865⟩,⟨⟨(R u7 Z691 7),Z4163,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1462,(R Z2193 u59 59),Z3375⟩,⟨(R Z921 u3 3),(R Z1584 u127 127),Z2346,Z3613⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3879,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1126 7),Z1832,(R u113 Z2733 113)⟩,⟨⟨Z561,Z4084,Z561,Z561⟩,(R Z1348 u59 59),(R u71 Z1997 71),(R (R (R u57 (R Z2929 u49 49) 57) u59 59) u61 61)⟩,⟨(R u71 Z730 71),Z1491,(R u48 Z2228 48),Z3432⟩,⟨Z953,(R u128 Z1622 128),(R u63 (R u48 Z2385 48) 63),Z3656⟩⟩,⟨⟨⟨Z440,Z4023,Z440,Z440⟩,Z1163,Z1858,Z2782⟩,⟨⟨Z616,(R (R Z4106 u50 50) u114 114),Z616,Z616⟩,Z1383,Z2043,(R (R Z3182 u61 61) u64 64)⟩,⟨Z792,Z1517,(R u124 Z2265 124),Z3498⟩,⟨Z996,Z1693,(R (R Z2433 u112 112) u127 127),Z3719⟩⟩,⟨⟨⟨Z474,Z4043,Z474,Z474⟩,(R Z1213 u72 72),(R Z1901 u69 69),Z2819⟩,⟨⟨(R u6 Z650 6),Z4128,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1413,Z2138,Z3317⟩,⟨(R (R Z868 u2 2) u50 50),Z1546,(R (R Z2325 u105 105) u125 125),Z3566⟩,⟨Z1035,Z1751,(R u121 (R u113 Z2531 113) 121),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3792,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1051 u69 69),Z1763,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z493,Z4050,Z493,Z493⟩,(R u57 Z1225 57),(R u6 Z1918 6),Z2835⟩,⟨⟨(R u70 Z667 70),Z4136,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u124 Z1419 124),Z2156,Z3327⟩,⟨(R (R Z895 u66 66) u114 114),(R u63 Z1553 63),(R u48 Z2330 48),Z3575⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3840,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1097 70),Z1799,(R u124 Z2682 124)⟩,⟨⟨(R Z526 u67 67),(R (R Z4070 u50 50) u114 114),(R Z526 u67 67),(R Z526 u67 67)⟩,Z1312,(R u7 Z1962 7),(R Z2883 u64 64)⟩,⟨(R u7 Z701 7),(R (R Z1479 u89 89) u125 125),Z2205,Z3384⟩,⟨Z929,Z1595,Z2363,Z3619⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3884,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1139 71),Z1839,(R Z2750 u125 125)⟩,⟨⟨Z578,Z4091,Z578,Z578⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2004 71),(R u128 (R u124 Z3096 124) 128)⟩,⟨(R u48 Z749 48),Z1497,Z2238,Z3441⟩,⟨Z975,Z1640,(R u63 (R u48 Z2392 48) 63),Z3670⟩⟩,⟨⟨⟨Z453,Z4030,Z453,Z453⟩,Z1176,(R Z1875 u5 5),(R Z2801 u114 114)⟩,⟨⟨(R Z627 u69 69),Z4113,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1402,(R u57 Z2070 57),(R u63 Z3231 63)⟩,⟨(R u1 Z809 1),Z1528,Z2285,Z3512⟩,⟨Z1002,(R (R Z1718 u2 2) u50 50),(R u48 Z2446 48),Z3733⟩⟩⟩,⟨⟨⟨⟨Z141,Z3816,Z141,Z141⟩,(R u6 Z1063 6),Z1773,(R u113 Z2636 113)⟩,⟨⟨Z503,Z4054,Z503,Z503⟩,(R u57 Z1232 57),(R u6 Z1925 6),(R Z2853 u127 127)⟩,⟨⟨(R u70 Z674 70),(R (R Z4149 u50 50) u114 114),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1428,(R (R Z2166 u105 105) u122 122),Z3335⟩,⟨Z902,Z1563,Z2336,Z3589⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3868,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1103 70),Z1820,(R u124 Z2693 124)⟩,⟨⟨Z550,Z4075,Z550,Z550⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1971 7),(R u128 Z2894 128)⟩,⟨(R u71 Z717 71),Z1483,(R (R Z2220 u105 105) u123 123),Z3390⟩,⟨Z939,(R Z1610 u64 64),(R Z2376 u112 112),Z3641⟩⟩,⟨⟨⟨Z421,Z4016,Z421,Z421⟩,(R u71 Z1148 71),Z1846,Z2757⟩,⟨⟨Z590,Z4096,Z590,Z590⟩,(R (R Z1374 u89 89) u123 123),(R u48 Z2019 48),Z3158⟩,⟨(R u48 Z758 48),Z1508,(R u124 Z2252 124),Z3458⟩,⟨Z981,(R u1 Z1655 1),(R u63 Z2399 63),Z3707⟩⟩,⟨⟨⟨Z460,Z4035,Z460,Z460⟩,Z1191,Z1883,Z2807⟩,⟨⟨(R u6 Z635 6),Z4118,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1406,(R u57 Z2078 57),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨(R u65 Z830 65),Z1535,(R Z2301 u61 61),Z3522⟩,⟨Z1013,(R (R Z1742 u66 66) u114 114),(R (R u48 Z2458 48) u64 64),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3827,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1074 6),Z1780,Z2653⟩,⟨⟨Z510,Z4059,Z510,Z510⟩,Z1287,(R u70 Z1941 70),Z2859⟩,⟨⟨Z682,Z4156,Z682,Z682⟩,(R Z1453 u61 61),Z2170,Z3353⟩,⟨Z911,Z1572,(R u48 Z2342 48),Z3602⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3876,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1116 7),Z1826,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z555,Z4080,Z555,Z555⟩,(R Z1345 u59 59),(R u71 Z1988 71),(R u57 Z2917 57)⟩,⟨(R u71 Z726 71),Z1487,(R u48 Z2224 48),Z3424⟩,⟨(R Z950 u67 67),(R u128 Z1617 128),(R Z2381 u112 112),Z3651⟩⟩,⟨⟨⟨Z433,Z4020,Z433,Z433⟩,(R u71 Z1155 71),Z1850,Z2768⟩,⟨⟨(R Z602 u5 5),Z4102,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1378,(R Z2034 u8 8),(R (R Z3179 u61 61) u64 64)⟩,⟨(R (R Z789 u72 72) u112 112),Z1513,(R u124 Z2259 124),Z3488⟩,⟨Z992,(R u65 Z1679 65),(R (R Z2429 u112 112) u127 127),Z3713⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4039,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1200,Z1892,(R u63 Z2814 63)⟩,⟨⟨(R u6 Z644 6),(R (R Z4125 u50 50) u114 114),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u124 Z1410 124),Z2117,(R u128 (R u124 Z3303 124) 128)⟩,⟨Z847,(R u63 Z1543 63),Z2311,Z3545⟩,⟨(R Z1027 u5 5),Z1746,(R u121 (R u113 Z2525 113) 121),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3831,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1089 70),(R Z1794 u67 67),(R u124 Z2678 124)⟩,⟨⟨Z519,Z4065,Z519,Z519⟩,Z1293,(R u70 Z1950 70),Z2872⟩,⟨(R u7 Z694 7),Z1468,(R Z2195 u59 59),Z3376⟩,⟨(R Z924 u3 3),(R Z1585 u127 127),Z2348,Z3614⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3880,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1127 7),Z1833,Z2736⟩,⟨⟨Z562,Z4085,Z562,Z562⟩,Z1353,(R u71 Z1999 71),(R u57 Z2952 57)⟩,⟨(R u71 Z732 71),Z1492,(R u48 Z2230 48),Z3433⟩,⟨Z958,(R u128 Z1626 128),(R u48 Z2387 48),Z3658⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z4025 u50 50) u114 114),(R Z442 u2 2),(R Z442 u2 2)⟩,Z1168,Z1860,Z2783⟩,⟨⟨Z618,Z4107,Z618,Z618⟩,Z1386,Z2049,(R u128 Z3198 128)⟩,⟨(R u1 Z795 1),Z1518,(R u124 Z2269 124),Z3500⟩,⟨Z998,Z1694,(R u48 Z2436 48),Z3721⟩⟩,⟨⟨⟨Z480,Z4044,Z480,Z480⟩,(R Z1214 u72 72),Z1905,(R u63 Z2820 63)⟩,⟨⟨(R u6 Z653 6),Z4130,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u124 Z1414 124),Z2139,Z3318⟩,⟨Z873,(R u63 Z1547 63),(R Z2326 u125 125),Z3568⟩,⟨Z1039,Z1752,(R u121 (R u113 Z2532 113) 121),Z3784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835470 ok1835470)
