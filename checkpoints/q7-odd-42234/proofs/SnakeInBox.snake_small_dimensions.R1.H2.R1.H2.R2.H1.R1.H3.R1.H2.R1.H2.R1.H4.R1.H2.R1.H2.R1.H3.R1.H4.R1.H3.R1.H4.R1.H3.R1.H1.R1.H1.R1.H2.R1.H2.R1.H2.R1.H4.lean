import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2459416 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3195179) (lf 548869) (lf 548869)) (node (lf 97318121824421) (lf 136351522422836) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933327044768) (lf 9445746397715736690848)) (node (node (lf 1302663) (lf 3277149) (lf 1302663) (lf 1302663)) (node (lf 62126769446953) (lf 138552827412566) (lf 62126769446953) (lf 62126769446953)) (lf 129207314800843) (lf 13355938164155175485482)) (node (node (lf 12416458901) (lf 1187845) (lf 12416458901) (lf 12416458901)) (lf 66524279119913) (lf 12544182333624451366932) (lf 1153054011731837136)) (node (node (lf 53330676293663) (lf 16643981319) (lf 53330676293663) (lf 53330676293663)) (lf 9298023808194401697948) (lf 12765570287405265141786) (lf 141303419248833))) (node (node (node (lf 873787397950718084) (lf 3424567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102815948431523) (lf 105565599039546) (lf 102815948431523) (lf 102815948431523)) (lf 97926090784102505085681668) (lf 7315693605)) (node (node (lf 1543675923) (lf 3539303) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 131956697071716) (lf 3959873587) (lf 3959873587)) (lf 6376005711) (lf 110016824881924623227781164)) (node (node (lf 102815008792731) (lf 14228168788) (lf 102815008792731) (lf 102815008792731)) (lf 12416622761) (lf 122609976533143) (lf 140754200232120)) (node (node (lf 6644080675) (lf 13422362641) (lf 6644080675) (lf 6644080675)) (lf 69823216672799) (lf 8389304349) (lf 3449251))) (node (node (node (lf 1237127) (lf 3408193) (lf 1237127) (lf 1237127)) (node (lf 11611234469) (lf 123158187999296) (lf 11611234469) (lf 11611234469)) (lf 47833655337027) (lf 7449665575)) (node (node (lf 10182836931262867980292) (lf 3424627) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 101716973625493) (lf 8781650092566125297862) (lf 7584211051)) (node (node (lf 237589) (lf 16912523388) (lf 237589) (lf 237589)) (lf 855787295844155546) (lf 66526963769417) (lf 208915598770236)) (node (node (lf 88255274378863047984037892) (lf 16643981329) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551833759) (lf 105785658228184424664121374) (lf 3293455))) (node (node (node (lf 1417349) (lf 3342675) (lf 1417349) (lf 1417349)) (node (lf 4228243495) (lf 139651399532616) (lf 4228243495) (lf 4228243495)) (lf 114912455614661) (lf 6778593321)) (node (node (lf 10256777031044682629126) (lf 3416479) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11437260579116744491030) (lf 5839167571) (lf 1144046262788374734)) (node (node (lf 6375596059) (lf 13422362631) (lf 6375596059) (lf 6375596059)) (lf 106115557187765) (lf 14564368585) (lf 141304359002353)) (node (node (lf 3691372583) (lf 128654135607336) (lf 3691372583) (lf 3691372583)) (lf 106115691421873) (lf 9371954918371161129118) (lf 3277083)))) (node (node (node (node (lf 548883) (lf 3457325) (lf 548883) (lf 548883)) (node (lf 828759099802173604) (lf 105565330604086) (lf 828759099802173604) (lf 828759099802173604)) (lf 6644359235) (lf 6778806339)) (node (node (lf 1695903) (lf 3318163) (lf 1695903) (lf 1695903)) (node (lf 132504104607919) (lf 128657491050586) (lf 132504104607919) (lf 132504104607919)) (lf 5167996997) (lf 68727060930667)) (node (node (lf 828750302433935496) (lf 11275378728) (lf 828750302433935496) (lf 828750302433935496)) (lf 101717107974313) (lf 118761551593620) (lf 1153054011731607728)) (node (node (lf 10805829789) (lf 17046683655) (lf 10805829789) (lf 10805829789)) (lf 35738356244511) (lf 8389402715) (lf 9482770506746634698944))) (node (node (node (lf 303109) (lf 3211577) (lf 303109) (lf 303109)) (node (lf 1053944579064422562) (lf 119859250413626) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125907571876035) (lf 15839568068)) (node (node (lf 1812127763) (lf 3359083) (lf 1812127763) (lf 1812127763)) (node (lf 3959840787) (lf 131957099724906) (lf 3959840787) (lf 3959840787)) (lf 7449731143) (lf 130307900350669)) (node (node (lf 120409073868947) (lf 14630821978) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184553) (lf 999917878962077846) (lf 2089213)) (node (node (lf 87650737709102135901454371) (lf 14362001425) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691405471) (lf 69825498701915) (lf 3383707))) (node (node (node (lf 13490266249) (lf 3391811) (lf 13490266249) (lf 13490266249)) (node (lf 12684992677) (lf 136352327729216) (lf 12684992677) (lf 12684992677)) (lf 5839118407) (lf 827465)) (node (node (lf 14295408787) (lf 3252619) (lf 14295408787) (lf 14295408787)) (lf 101167217803412) (lf 101553901283135817486237712) (lf 69826572574767)) (node (node (lf 12684861595) (lf 1105937) (lf 12684861595) (lf 12684861595)) (lf 68723839311931) (lf 136903762043093) (lf 210015244632158)) (node (node (lf 125906229436579) (lf 17046683665) (lf 125906229436579) (lf 125906229436579)) (lf 9371810785588751483038) (lf 123710025195679) (lf 3195157))) (node (node (node (lf 1679533) (lf 3473749) (lf 1679533) (lf 1679533)) (node (lf 11879702695) (lf 125358553464916) (lf 11879702695) (lf 11879702695)) (lf 114912455598217) (lf 8120770601)) (node (node (lf 14429708439) (lf 3539325) (lf 14429708439) (lf 14429708439)) (lf 101167352037526) (lf 6107619411) (lf 62129856946225)) (node (node (lf 10805829787) (lf 14362001415) (lf 10805829787) (lf 10805829787)) (lf 103916399665325) (lf 16711950553) (lf 141304358904033)) (node (node (lf 100617059377319) (lf 139649252048936) (lf 100617059377319) (lf 100617059377319)) (lf 141300197744825) (lf 6510338137) (lf 3277089)))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 1335429) (lf 1335429)) (node (lf 828759099802157192) (lf 119858981978166) (lf 828759099802157192) (lf 828759099802157192)) (lf 13624713411) (lf 811043)) (node (node (lf 139273) (lf 3440993) (lf 139273) (lf 139273)) (node (lf 132504104607913) (lf 139652607492186) (lf 132504104607913) (lf 132504104607913)) (lf 14027432139) (lf 68726792478797)) (node (node (lf 972878685320429704) (lf 12214902838) (lf 972878685320429704) (lf 972878685320429704)) (lf 12953526455) (lf 52232775721043) (lf 679987)) (node (node (lf 12953329821) (lf 12080021521) (lf 12953329821) (lf 12953329821)) (lf 69823350956079) (lf 8389353549) (lf 3195139))) (node (node (node (lf 1351813) (lf 3391803) (lf 1351813) (lf 1351813)) (node (lf 4094009387) (lf 131953878499386) (lf 4094009387) (lf 4094009387)) (lf 125907840344261) (lf 129757741613220)) (node (node (lf 82814444134824463330082835) (lf 3309933) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339638579221) (lf 136355548954736) (lf 31339638579221) (lf 31339638579221)) (lf 14027448519) (lf 132507057823917)) (node (node (lf 1286173) (lf 15301910628) (lf 1286173) (lf 1286173)) (lf 33539064422427) (lf 48934106603593) (lf 2089195)) (node (node (lf 1351717) (lf 15033171985) (lf 1351717) (lf 1351717)) (lf 140200686117047) (lf 69825498701855) (lf 3244301))) (node (node (node (lf 630801) (lf 3342661) (lf 630801) (lf 630801)) (node (lf 1433647) (lf 117661166649416) (lf 1433647) (lf 1433647)) (lf 118211393167559) (lf 925737)) (node (node (lf 14295474325) (lf 3449251) (lf 14295474325) (lf 14295474325)) (lf 34638441930775) (lf 132506252353743) (lf 69826438324271)) (node (node (lf 846764701413228692) (lf 12080021511) (lf 846764701413228692) (lf 846764701413228692)) (lf 68723570860077) (lf 15101272279) (lf 1720444884026638398)) (node (node (lf 125906229502117) (lf 102265856147496) (lf 125906229502117) (lf 125906229502117)) (lf 35738356260897) (lf 140202833862863) (lf 3162391))) (node (node (node (lf 647185) (lf 3424599) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 138552693194836) (lf 16040452267) (lf 16040452267)) (lf 972891882211819656) (lf 61030211084331)) (node (node (lf 118209782210711) (lf 3441023) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558581) (lf 6107586579) (lf 141303419363565)) (node (node (lf 10671579287) (lf 15033171975) (lf 10671579287) (lf 10671579287)) (lf 106115557138589) (lf 6376087627) (lf 141304224751841)) (node (node (lf 1384489) (lf 109963242962996) (lf 1384489) (lf 1384489)) (lf 106115557105825) (lf 12986944728738332016672) (lf 3227941)))) (node (node (node (node (lf 1597575) (lf 3506485) (lf 1597575) (lf 1597575)) (node (lf 58827831861283) (lf 131953610063926) (lf 58827831861283) (lf 58827831861283)) (lf 46734143692867) (lf 7315693667)) (node (node (lf 1187977) (lf 3457381) (lf 1187977) (lf 1187977)) (node (lf 3691421747) (lf 136354475212896) (lf 3691421747) (lf 3691421747)) (lf 15906513101) (lf 68727060930605)) (node (node (lf 50031738740763) (lf 12885991488) (lf 50031738740763) (lf 50031738740763)) (lf 16711622839) (lf 12617996333166656897046) (lf 206716306915384)) (node (node (lf 8265006124671624773776) (lf 12482723857) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216705591) (lf 6510256157) (lf 3293443))) (node (node (node (lf 188423) (lf 3277119) (lf 188423) (lf 188423)) (node (lf 4094009381) (lf 109964048269376) (lf 4094009381) (lf 4094009381)) (lf 8412634141899923931268) (lf 909383)) (node (node (lf 84672462880915) (lf 3408241) (lf 84672462880915) (lf 84672462880915)) (node (lf 11363464596172608782356) (lf 139654620758136) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040714443) (lf 139104127590573)) (node (node (lf 237595) (lf 16107217008) (lf 237595) (lf 237595)) (lf 11584834534455804051482) (lf 66526426882121) (lf 1925307)) (node (node (lf 55528357437477) (lf 15704342545) (lf 55528357437477) (lf 55528357437477)) (lf 105015911309471) (lf 69825364451359) (lf 3162383))) (node (node (node (lf 1286289) (lf 3457359) (lf 1286289) (lf 1286289)) (node (lf 7449485359) (lf 128656283091016) (lf 7449485359) (lf 7449485359)) (lf 963883583311200390) (lf 8121098341)) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (lf 11437260579666835947558) (lf 132506252353737) (lf 132507192090831)) (node (node (lf 4228128799) (lf 12482723847) (lf 4228128799) (lf 4228128799)) (lf 68723839311917) (lf 123709622493385) (lf 17114718431)) (node (node (lf 1368103) (lf 117659019165736) (lf 1368103) (lf 1368103)) (lf 11806208975238779568160) (lf 122610245099679) (lf 3293463))) (node (node (node (lf 9961593105864873607174) (lf 3178841) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8781505959783715651750) (lf 125358687682646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 58829979639883) (lf 61030076801067)) (node (node (lf 10805764233) (lf 1105925) (lf 10805764233) (lf 10805764233)) (lf 66524816023607) (lf 48933972369429) (lf 132507191877809)) (node (node (lf 14966579351) (lf 15704342535) (lf 14966579351) (lf 14966579351)) (lf 139100905971885) (lf 6107521051) (lf 141304224555201)) (node (node (lf 3825541159) (lf 123157382692916) (lf 3825541159) (lf 3825541159)) (lf 7121298999747529801888) (lf 1153045214564909264) (lf 3309863))))) (node (node (node (node (node (lf 155655) (lf 3244331) (lf 155655) (lf 155655)) (node (lf 92919941079177) (lf 138550545711156) (lf 92919941079177) (lf 92919941079177)) (lf 9445602263833815416992) (lf 1153045214162190496)) (node (node (lf 1433735) (lf 3342685) (lf 1433735) (lf 1433735)) (node (lf 91882494582086001678942224) (lf 139652339056726) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 981897982156300482) (lf 1071986469458493610)) (node (node (lf 14563942549) (lf 1089553) (lf 14563942549) (lf 14563942549)) (lf 66524816023593) (lf 119311307415701) (lf 1153054011731837104)) (node (node (lf 53330676293661) (lf 16644104312) (lf 53330676293661) (lf 53330676293661)) (lf 9298010295745849426076) (lf 122060489179290) (lf 9482770506747171700960))) (node (node (node (lf 1089541) (lf 3473719) (lf 1089541) (lf 1089541)) (node (lf 129204361715875) (lf 109963645616186) (lf 129204361715875) (lf 129204361715875)) (lf 97926681079912863791333380) (lf 6778560549)) (node (node (lf 1812111379) (lf 3211625) (lf 1812111379) (lf 1812111379)) (node (lf 3691405347) (lf 136354743648356) (lf 3691405347) (lf 3691405347)) (lf 7449747535) (lf 132507057873125)) (node (node (lf 102814874558611) (lf 14362001413) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280873) (lf 122060287959238) (lf 16711876792)) (node (node (lf 2886000675) (lf 13422960712) (lf 2886000675) (lf 2886000675)) (lf 96111964126363120197550110) (lf 12839366270349736509468) (lf 3482023))) (node (node (node (lf 1368199) (lf 3440961) (lf 1368199) (lf 1368199)) (node (lf 12684992683) (lf 125357211287616) (lf 12684992683) (lf 12684992683)) (lf 47834058006599) (lf 1612349146315407398)) (node (node (lf 10182981046450943836164) (lf 3473779) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 103915996881045) (lf 1712209) (lf 69826572574827)) (node (node (lf 499741) (lf 17046683653) (lf 499741) (lf 499741)) (lf 1548349) (lf 12691792317210438565960) (lf 140754468831420)) (node (node (lf 99517145063587) (lf 16644186232) (lf 99517145063587) (lf 99517145063587)) (lf 7084410014100092207262) (lf 123710025195735) (lf 3326223))) (node (node (node (lf 1679493) (lf 3375445) (lf 1679493) (lf 1679493)) (node (lf 7449468967) (lf 117661971955796) (lf 7449468967) (lf 7449468967)) (lf 119310502125765) (lf 8121098313)) (node (node (lf 12282159251) (lf 3441021) (lf 12282159251) (lf 12282159251)) (lf 105015642742935) (lf 6107603027) (lf 1144046262788374702)) (node (node (lf 4228112407) (lf 13422878792) (lf 4228112407) (lf 4228112407)) (lf 106115557187757) (lf 16711885013) (lf 141304358969585)) (node (node (lf 88858040197222780681601030) (lf 131952670539816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691421857) (lf 9371954918370892693662) (lf 3178785)))) (node (node (node (node (lf 548899) (lf 3178801) (lf 548899) (lf 548899)) (node (lf 792726454291169416) (lf 109963377180726) (lf 792726454291169416) (lf 792726454291169416)) (lf 5570650179) (lf 6778806307)) (node (node (lf 1695919) (lf 3342687) (lf 1695919) (lf 1695919)) (node (lf 106114751766697) (lf 131956025983066) (lf 106114751766697) (lf 106114751766697)) (lf 630859) (lf 68726792478821)) (node (node (lf 972865490509791368) (lf 12080021509) (lf 972865490509791368) (lf 972865490509791368)) (lf 12416639157) (lf 14295793812) (lf 1153054011597390000)) (node (node (lf 12953329823) (lf 17046757502) (lf 12953329823) (lf 12953329823)) (lf 69823350956091) (lf 6510305309) (lf 9482770504547611443392))) (node (node (node (lf 565253) (lf 3227961) (lf 565253) (lf 565253)) (node (lf 1417261) (lf 123157785346106) (lf 1417261) (lf 1417261)) (lf 117111747289283) (lf 15839568036)) (node (node (lf 3422740499) (lf 3391851) (lf 3422740499) (lf 3422740499)) (node (lf 1482805) (lf 136355146301546) (lf 1482805) (lf 1482805)) (lf 7449862223) (lf 130307900350637)) (node (node (lf 837756402579759250) (lf 15033171973) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711688377) (lf 122060220711062) (lf 2072811)) (node (node (lf 11208532131) (lf 14362484822) (lf 11208532131) (lf 11208532131)) (lf 140200686117051) (lf 53332690001999) (lf 3227913))) (node (node (node (lf 7379454313395251101828) (lf 3424579) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906218149) (lf 138551351017536) (lf 15906218149) (lf 15906218149)) (lf 98530627489893313900199942) (lf 827433)) (node (node (lf 117108525670547) (lf 3375481) (lf 117108525670547) (lf 117108525670547)) (lf 103366241058964) (lf 114912858317001) (lf 8523735147)) (node (node (lf 10805813397) (lf 1187975) (lf 10805813397) (lf 10805813397)) (lf 33539064504365) (lf 14564384981) (lf 210015244632126)) (node (node (lf 99517413531813) (lf 17046839422) (lf 99517413531813) (lf 99517413531813)) (lf 9371810785588483047582) (lf 123710025162959) (lf 3227925))) (node (node (node (lf 918828892453732484) (lf 3490133) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12819243183) (lf 128657088397396) (lf 12819243183) (lf 12819243183)) (lf 972891882211819716) (lf 13282196226605524254760)) (node (node (lf 14429905047) (lf 3359103) (lf 14429905047) (lf 14429905047)) (lf 855785096552431766) (lf 5839151171) (lf 7584211025)) (node (node (lf 10805829783) (lf 14362402902) (lf 10805829783) (lf 10805829783)) (lf 103916399665309) (lf 16711885001) (lf 141304358904001)) (node (node (lf 783718705347707014) (lf 100067638165556) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197744801) (lf 6510338081) (lf 3391779)))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 123157516910646) (lf 32438747504683) (lf 32438747504683)) (lf 13624729795) (lf 7181459523)) (node (node (lf 270353) (lf 3490145) (lf 270353) (lf 270353)) (node (lf 7084346957107568115856) (lf 125359358771296) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13758980293) (lf 68726792478765)) (node (node (lf 972878685320413320) (lf 12482723845) (lf 972878685320413320) (lf 972878685320413320)) (lf 136902151184567) (lf 48934106587159) (lf 203416228479026)) (node (node (lf 15100813469) (lf 12080783412) (lf 15100813469) (lf 15100813469)) (lf 69823350956063) (lf 8389353501) (lf 3219847))) (node (node (node (lf 1613957) (lf 3440955) (lf 1613957) (lf 1613957)) (node (lf 7315234859) (lf 136351925076026) (lf 7315234859) (lf 7315234859)) (lf 125908377215173) (lf 909411)) (node (node (lf 10134659219) (lf 3342701) (lf 10134659219) (lf 10134659219)) (node (lf 33538661834789) (lf 138554572243056) (lf 33538661834789) (lf 33538661834789)) (lf 14966989007) (lf 139104396091597)) (node (node (lf 2214830107) (lf 15704342533) (lf 2214830107) (lf 2214830107)) (lf 34638576050203) (lf 66526426882133) (lf 2089179)) (node (node (lf 29139809902627) (lf 15033573472) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117039) (lf 52232909938767) (lf 3260685))) (node (node (node (lf 368669) (lf 3342663) (lf 368669) (lf 368669)) (node (lf 3288719403) (lf 119860189937736) (lf 3288719403) (lf 3288719403)) (lf 118211393151171) (lf 991305)) (node (node (lf 14295670933) (lf 3473785) (lf 14295670933) (lf 14295670933)) (lf 31339772698647) (lf 123709085556937) (lf 8523735119)) (node (node (lf 1302559) (lf 12080701492) (lf 1302559) (lf 1302559)) (lf 35738221977645) (lf 136903762043081) (lf 17249067247)) (node (node (lf 6641602578041397330052) (lf 105564391079976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356228129) (lf 140202833862815) (lf 3211543))) (node (node (node (lf 253959) (lf 3473751) (lf 253959) (lf 253959)) (node (lf 12819226791) (lf 139652204838996) (lf 12819226791) (lf 12819226791)) (lf 972891882211803272) (lf 59930565173291)) (node (node (lf 7896026205551422750854) (lf 3473791) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 31339772813353) (lf 102157552558725185994768402) (lf 132507192107217)) (node (node (lf 12819095707) (lf 15033491552) (lf 12819095707) (lf 12819095707)) (lf 139101174472885) (lf 6376087579) (lf 141304224751809)) (node (node (lf 26940786663461) (lf 116560312827956) (lf 26940786663461) (lf 26940786663461)) (lf 141300197728433) (lf 141302345490641) (lf 3309861)))) (node (node (node (node (lf 1335443) (lf 3522869) (lf 1335443) (lf 1335443)) (node (lf 10994520702001000833058) (lf 136351656640566) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530236715075) (lf 6778806309)) (node (node (lf 1319057) (lf 3408231) (lf 1319057) (lf 1319057)) (node (lf 3959857203) (lf 138553498501216) (lf 3959857203) (lf 3959857203)) (lf 15906480325) (lf 68726792429645)) (node (node (lf 50031738707987) (lf 13422362629) (lf 50031738707987) (lf 50031738707987)) (lf 106115288703145) (lf 12617969311018801217558) (lf 141303956054201)) (node (node (lf 1335331) (lf 12483436602) (lf 1335331) (lf 1335331)) (lf 69823216705583) (lf 8389402701) (lf 3326211))) (node (node (node (lf 319495) (lf 3309887) (lf 319495) (lf 319495)) (node (lf 7315234853) (lf 116561118134336) (lf 7315234853) (lf 7315234853)) (lf 8412670172895966150788) (lf 909351)) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 11363446580124630417428) (lf 139654889193596) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14966972615) (lf 9298240007368015970476)) (node (node (lf 2214830101) (lf 16643981317) (lf 2214830101) (lf 2214830101)) (lf 11584834534455803985946) (lf 53332287332425) (lf 1794235)) (node (node (lf 55528894308389) (lf 15704662122) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866551) (lf 69825364418639) (lf 3211535))) (node (node (node (lf 1417361) (lf 3211601) (lf 1417361) (lf 1417361)) (node (lf 3154468903) (lf 131954818023496) (lf 3154468903) (lf 3154468903)) (lf 1646665) (lf 7584129065)) (node (node (lf 47832446984211) (lf 3219847) (lf 47832446984211) (lf 47832446984211)) (lf 11437260579666835947542) (lf 8265082710607389065360) (lf 132507192090799)) (node (node (lf 6375612447) (lf 12483354682) (lf 6375612447) (lf 6375612447)) (lf 68723839311901) (lf 136904298930389) (lf 17114587327)) (node (node (lf 30239321546787) (lf 119858042454056) (lf 30239321546787) (lf 30239321546787)) (lf 11806208975238779502624) (lf 140202699579599) (lf 3162395))) (node (node (node (lf 1302673) (lf 3277145) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 128657222615126) (lf 1450033) (lf 1450033)) (lf 58829979607107) (lf 13355938164705535475786)) (node (node (lf 12416458903) (lf 1089543) (lf 12416458903) (lf 12416458903)) (lf 66524279136297) (lf 5704933445) (lf 141303419347153)) (node (node (lf 14966841503) (lf 15704580202) (lf 14966841503) (lf 14966841503)) (lf 139100905971869) (lf 52232909905995) (lf 141303956250849)) (node (node (lf 3288670245) (lf 125356405981236) (lf 3288670245) (lf 3288670245)) (lf 9445602264933595545776) (lf 1013431976446263456) (lf 3408169))))) (node (node (node (node (node (lf 286727) (lf 3260715) (lf 286727) (lf 286727)) (node (lf 101716705222821) (lf 139650057355316) (lf 101716705222821) (lf 101716705222821)) (lf 5033730115) (lf 827491)) (node (node (lf 1695879) (lf 3162463) (lf 1695879) (lf 1695879)) (node (lf 106114751783081) (lf 123159932829786) (lf 106114751783081) (lf 106114751783081)) (lf 1053955576194228418) (lf 1941613)) (node (node (lf 12416360585) (lf 1187973) (lf 12416360585) (lf 12416360585)) (lf 11511308769138242404392) (lf 14497259716) (lf 1085498367919390896)) (node (node (lf 10625612834976808796176) (lf 16912449543) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1564735) (lf 6510305365) (lf 9482770506747171700928))) (node (node (node (lf 73733) (lf 3506487) (lf 73733) (lf 73733)) (node (lf 837765199746654370) (lf 116560715481146) (lf 837765199746654370) (lf 837765199746654370)) (lf 112713432342723) (lf 13134568224772871192612)) (node (node (lf 3422724115) (lf 3228009) (lf 3422724115) (lf 3422724115)) (node (lf 3691405331) (lf 138553766936676) (lf 3691405331) (lf 3691405331)) (lf 6375989323) (lf 139104396091627)) (node (node (lf 120407060603027) (lf 14362386518) (lf 120407060603027) (lf 120407060603027)) (lf 16711622837) (lf 122060287959190) (lf 140754200232120)) (node (node (lf 3422871587) (lf 14227767313) (lf 3422871587) (lf 3422871587)) (lf 106115691405495) (lf 1826911) (lf 3514795))) (node (node (node (lf 1630343) (lf 3522881) (lf 1630343) (lf 1630343)) (node (lf 11879686309) (lf 128655746220096) (lf 11879686309) (lf 11879686309)) (lf 5839069255) (lf 925797)) (node (node (lf 10537312403) (lf 3506547) (lf 10537312403) (lf 10537312403)) (lf 103366442524836) (lf 53331750412361) (lf 8523751535)) (node (node (lf 10805813403) (lf 17046741118) (lf 10805813403) (lf 10805813403)) (lf 35738222026805) (lf 123709622509781) (lf 2089087)) (node (node (lf 125905424130211) (lf 16912449553) (lf 125905424130211) (lf 125905424130211)) (lf 9371810785588751548590) (lf 123710025195727) (lf 3490067))) (node (node (node (lf 1417373) (lf 3391829) (lf 1417373) (lf 1417373)) (node (lf 7449600047) (lf 119860995244116) (lf 7449600047) (lf 7449600047)) (lf 119311039013063) (lf 8121098281)) (node (node (lf 14429642899) (lf 3473789) (lf 14429642899) (lf 14429642899)) (lf 104465954168998) (lf 5704933443) (lf 1144045712696787118)) (node (node (lf 6375596055) (lf 14227767303) (lf 6375596055) (lf 6375596055)) (lf 106115557187741) (lf 136904298930377) (lf 141304358969569)) (node (node (lf 96218610196643) (lf 136350717116456) (lf 96218610196643) (lf 96218610196643)) (lf 141300197744829) (lf 9371950412022486253726) (lf 3211553)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211569) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 828755251310133384) (lf 116560447045686) (lf 828755251310133384) (lf 828755251310133384)) (lf 97322144410151951708749891) (lf 876643)) (node (node (lf 927837191354318982) (lf 3375457) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 132503030833321) (lf 136354072559706) (lf 132503030833321) (lf 132503030833321)) (lf 7315497035) (lf 59930565189709)) (node (node (lf 972878685320429716) (lf 12080685108) (lf 972878685320429716) (lf 972878685320429716)) (lf 136901614297269) (lf 118761551593620) (lf 811091)) (node (node (lf 15100813471) (lf 11274616849) (lf 15100813471) (lf 15100813471)) (lf 35738356211743) (lf 8389353557) (lf 3162371))) (node (node (node (lf 1122437) (lf 3277113) (lf 1122437) (lf 1122437)) (node (lf 3288703019) (lf 125356808634426) (lf 3288703019) (lf 3288703019)) (lf 125908377182403) (lf 15369535652)) (node (node (lf 5570224147) (lf 3441003) (lf 5570224147) (lf 5570224147)) (node (lf 33538930286643) (lf 138554169589866) (lf 33538930286643) (lf 33538930286643)) (lf 100949364644900102929465414) (lf 139104396091621)) (node (node (lf 981871590655615122) (lf 15033475168) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711622825) (lf 1777753) (lf 2072795)) (node (node (lf 11476967587) (lf 14630469649) (lf 11476967587) (lf 11476967587)) (lf 106115691372719) (lf 69825498701911) (lf 3178765))) (node (node (node (lf 237585) (lf 3178821) (lf 237585) (lf 237585)) (node (lf 15906349229) (lf 139650862661696) (lf 15906349229) (lf 15906349229)) (lf 113812943986883) (lf 991345)) (node (node (lf 117110136283283) (lf 3408249) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163456660) (lf 123709085573321) (lf 7449960527)) (node (node (lf 12684894365) (lf 11274616839) (lf 12684894365) (lf 12684894365)) (lf 33539064504349) (lf 123709622509769) (lf 210015244501054)) (node (node (lf 125905692598437) (lf 98967321215016) (lf 125905692598437) (lf 125905692598437)) (lf 9371806279240076607646) (lf 140202833862871) (lf 3277077))) (node (node (node (lf 253969) (lf 3359063) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 131955623329876) (lf 16040468655) (lf 16040468655)) (lf 936859236700815496) (lf 1925227)) (node (node (lf 100615985488019) (lf 3383707) (lf 100615985488019) (lf 100615985488019)) (lf 104465886920854) (lf 5839151123) (lf 7584194609)) (node (node (lf 12819112095) (lf 14630469639) (lf 12819112095) (lf 12819112095)) (lf 139100906021045) (lf 9150593986187843240136) (lf 141304358772929)) (node (node (lf 819750800968704134) (lf 102266661453876) (lf 819750800968704134) (lf 819750800968704134)) (lf 106115557171377) (lf 53332690018337) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 125356540198966) (lf 58827831877675) (lf 58827831877675)) (lf 111063963566275) (lf 7181459491)) (node (node (lf 401425) (lf 3514795) (lf 401425) (lf 401425)) (node (lf 8855234388183685070992) (lf 128657893703776) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15906480331) (lf 68727060930661)) (node (node (lf 1269787) (lf 12483338298) (lf 1269787) (lf 1269787)) (lf 12416639145) (lf 52232641470487) (lf 2039929)) (node (node (lf 123708011454621) (lf 12214255633) (lf 123708011454621) (lf 123708011454621)) (lf 34638576148527) (lf 6510256205) (lf 3227907))) (node (node (node (lf 1105927) (lf 3506491) (lf 1105927) (lf 1105927)) (node (lf 3288703013) (lf 138550948364346) (lf 3288703013) (lf 3288703013)) (lf 125908377247941) (lf 811079)) (node (node (lf 10403094675) (lf 3285391) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 139654083887216) (lf 31339638464533) (lf 31339638464533)) (lf 16040730831) (lf 139104396091565)) (node (node (lf 1946378261) (lf 15704563818) (lf 1946378261) (lf 1946378261)) (lf 32439015923739) (lf 53332287348809) (lf 2089147)) (node (node (lf 55528894275619) (lf 15301640209) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117023) (lf 69825364451415) (lf 3293453))) (node (node (node (lf 630829) (lf 3162443) (lf 630829) (lf 630829)) (node (lf 3288719399) (lf 123158724870216) (lf 3288719399) (lf 3288719399)) (lf 927851487757353094) (lf 991273)) (node (node (lf 117110136348821) (lf 3506553) (lf 117110136348821) (lf 117110136348821)) (lf 34638307680295) (lf 132505178579145) (lf 8523735087)) (node (node (lf 2214846491) (lf 12214255623) (lf 2214846491) (lf 2214846491)) (lf 35738221977629) (lf 14564384969) (lf 141304358887647)) (node (node (lf 8412490009117514285188) (lf 109962437656616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738221944865) (lf 122610245099727) (lf 3227927))) (node (node (node (lf 385055) (lf 3490135) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 119861129461846) (lf 16040452263) (lf 16040452263)) (lf 1663051) (lf 59930564976683)) (node (node (lf 10805764245) (lf 3506559) (lf 10805764245) (lf 10805764245)) (lf 66524279136309) (lf 1744981) (lf 132507192107185)) (node (node (lf 14966579355) (lf 15301640199) (lf 14966579355) (lf 14966579355)) (lf 139101174472877) (lf 6107586635) (lf 141304224686305)) (node (node (lf 2751782949) (lf 117659824472116) (lf 2751782949) (lf 2751782949)) (lf 141300197728417) (lf 123710025113761) (lf 3162407)))) (node (node (node (node (lf 1597587) (lf 3359031) (lf 1597587) (lf 1597587)) (node (lf 10994736874783114616866) (lf 138550679928886) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042021443) (lf 59930162520101)) (node (node (lf 1450129) (lf 3424615) (lf 1450129) (lf 1450129)) (node (lf 3557187619) (lf 139653010145376) (lf 3557187619) (lf 3557187619)) (lf 1695823) (lf 68726792429613)) (node (node (lf 10404368998033204142098) (lf 13422862408) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953526453) (lf 12617996333166656798742) (lf 17181909208)) (node (node (lf 2617548835) (lf 12885426193) (lf 2617548835) (lf 2617548835)) (lf 69823216705567) (lf 8389402653) (lf 3350935))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 7315365933) (lf 117660629778496) (lf 7315365933) (lf 7315365933)) (lf 1630279) (lf 7449894983)) (node (node (lf 46732801122323) (lf 3359091) (lf 46732801122323) (lf 46732801122323)) (lf 11363464594523139899412) (lf 16040714439) (lf 9298226494919463764140)) (node (node (lf 4093911069) (lf 16644087928) (lf 4093911069) (lf 4093911069)) (lf 11584825526706189451290) (lf 66526963769429) (lf 2072701)) (node (node (lf 55528894341157) (lf 16107044881) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866543) (lf 69825364418591) (lf 3244303))) (node (node (node (lf 1679505) (lf 3342673) (lf 1679505) (lf 1679505)) (node (lf 4228243499) (lf 136352864600136) (lf 4228243499) (lf 4228243499)) (lf 5436416071) (lf 8121000009)) (node (node (lf 47832447049751) (lf 3375485) (lf 47832447049751) (lf 47832447049751)) (lf 11437233557518980268054) (lf 8855378520966094717072) (lf 140203907735759)) (node (node (lf 2080595991) (lf 12885426183) (lf 2080595991) (lf 2080595991)) (lf 68723570810925) (lf 15101272277) (lf 1153061708313116862)) (node (node (lf 3691323431) (lf 123156577386536) (lf 3691323431) (lf 3691323431)) (lf 11806208975238511067168) (lf 140202699579551) (lf 3195163))) (node (node (node (lf 1433745) (lf 3391835) (lf 1433745) (lf 1433745)) (node (lf 35737416622121) (lf 131955757547606) (lf 35737416622121) (lf 35737416622121)) (lf 12175256455500821782594) (lf 13355938164705535475754)) (node (node (lf 14563942551) (lf 1106053) (lf 14563942551) (lf 14563942551)) (lf 35737953542185) (lf 5704933397) (lf 141303419347121)) (node (node (lf 8191210140627843104918) (lf 16107044871) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084401006900703232156) (lf 52232909905947) (lf 141303956250817)) (node (node (lf 3825541157) (lf 128654940913716) (lf 3825541157) (lf 3825541157)) (lf 9445602264933595545760) (lf 1153045214564909216) (lf 3457321))))) (node (node (node (node (node (lf 286739) (lf 3309867) (lf 286739) (lf 286739)) (node (lf 6789194545579406164104) (lf 102266795671606) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570617411) (lf 7181475939)) (node (node (lf 1433759) (lf 3277151) (lf 1433759) (lf 1433759)) (node (lf 132503030849705) (lf 125358956118106) (lf 132503030849705) (lf 132503030849705)) (lf 1679437) (lf 62129722712165)) (node (node (lf 14563844233) (lf 11274616837) (lf 14563844233) (lf 14563844233)) (lf 106115288719541) (lf 14497259668) (lf 9445818464107209818288)) (node (node (lf 10625756950164884652048) (lf 16912539772) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 35738356244535) (lf 6510305357) (lf 9482770506747171569856))) (node (node (node (lf 172037) (lf 3522871) (lf 172037) (lf 172037)) (node (lf 1053937981860438178) (lf 117660227125306) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111478853827) (lf 130307497435301)) (node (node (lf 5570207763) (lf 3260777) (lf 5570207763) (lf 5570207763)) (node (lf 3959840803) (lf 139653278580836) (lf 3959840803) (lf 3959840803)) (lf 6375989319) (lf 139104127639781)) (node (node (lf 120409073885339) (lf 14630469637) (lf 120409073885339) (lf 120409073885339)) (lf 12953526441) (lf 118761685827734) (lf 140754200232120)) (node (node (lf 6644129827) (lf 14228267092) (lf 6644129827) (lf 6644129827)) (lf 106115691405487) (lf 53332690034775) (lf 3547567))) (node (node (node (lf 9740205138888510980100) (lf 3547567) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12685025453) (lf 131954281152576) (lf 12685025453) (lf 12685025453)) (lf 5839052867) (lf 991333)) (node (node (lf 12147925139) (lf 3539315) (lf 12147925139) (lf 12147925139)) (lf 103366442524820) (lf 62128917192777) (lf 69826572574799)) (node (node (lf 10537361557) (lf 139271) (lf 10537361557) (lf 10537361557)) (lf 35738222026797) (lf 119311441764553) (lf 69826438225983)) (node (node (lf 125905692565667) (lf 16912621692) (lf 125905692565667) (lf 125905692565667)) (lf 9371810785588751548574) (lf 140202833862875) (lf 3178773))) (node (node (node (lf 1679517) (lf 3424597) (lf 1679517) (lf 1679517)) (node (lf 11879702699) (lf 123159530176596) (lf 11879702699) (lf 11879702699)) (lf 119311039013061) (lf 7583899689)) (node (node (lf 12282224791) (lf 3506557) (lf 12282224791) (lf 12282224791)) (lf 104465954168982) (lf 5704933395) (lf 1974385)) (node (node (lf 6375858207) (lf 14228185172) (lf 6375858207) (lf 6375858207)) (lf 139101174472891) (lf 15101272265) (lf 141304358969537)) (node (node (lf 100616656707747) (lf 138549740404776) (lf 100616656707747) (lf 100616656707747)) (lf 106115691389089) (lf 1843297) (lf 3244321)))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 1204357) (lf 1204357)) (node (lf 828759099802173576) (lf 117659958689846) (lf 828759099802173576) (lf 828759099802173576)) (lf 13356277955) (lf 811075)) (node (node (lf 1187857) (lf 3408225) (lf 1187857) (lf 1187857)) (node (lf 132504104607917) (lf 138553095848026) (lf 132504104607917) (lf 132504104607917)) (lf 893005) (lf 59930565189677)) (node (node (lf 972878684649324680) (lf 12214255621) (lf 972878684649324680) (lf 972878684649324680)) (lf 106115288719529) (lf 1761367) (lf 811059)) (node (node (lf 123708011454623) (lf 11275477032) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956087) (lf 6107602973) (lf 3187075))) (node (node (node (lf 1220741) (lf 3359035) (lf 1220741) (lf 1220741)) (node (lf 3020251173) (lf 128655343566906) (lf 3020251173) (lf 3020251173)) (lf 117111747322053) (lf 129757741613220)) (node (node (lf 5570256915) (lf 3457387) (lf 5570256915) (lf 5570256915)) (node (lf 31339638579237) (lf 139653681234026) (lf 31339638579237) (lf 31339638579237)) (lf 14027448523) (lf 132507057823949)) (node (node (lf 981886983818403986) (lf 15301640197) (lf 981886983818403986) (lf 981886983818403986)) (lf 1531963) (lf 53332287348821) (lf 2072763)) (node (node (lf 93469629776035) (lf 14630920282) (lf 93469629776035) (lf 93469629776035)) (lf 106115691372703) (lf 69825498701903) (lf 3195149))) (node (node (node (lf 368657) (lf 3195205) (lf 368657) (lf 368657)) (node (lf 8707709976289488486564) (lf 116561655005256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118210990497987) (lf 925769)) (node (node (lf 12147990677) (lf 3424633) (lf 12147990677) (lf 12147990677)) (lf 1499191) (lf 132505178595529) (lf 69826438324303)) (node (node (lf 12684861589) (lf 11275395112) (lf 12684861589) (lf 12684861589)) (lf 68723570860085) (lf 136904298930391) (lf 1720444884026638398)) (node (node (lf 125906229469349) (lf 100066832859176) (lf 125906229469349) (lf 125906229469349)) (lf 1581121) (lf 123710025162911) (lf 3293461))) (node (node (node (lf 385041) (lf 3408215) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 136353669906516) (lf 11745452199) (lf 11745452199)) (lf 972888033719779464) (lf 61030211084363)) (node (node (lf 118209782145171) (lf 3408255) (lf 118209782145171) (lf 118209782145171)) (lf 1515577) (lf 6107586627) (lf 13577312605488510795824)) (node (node (lf 14966595743) (lf 14630838362) (lf 14966595743) (lf 14966595743)) (lf 106115557138605) (lf 1794139) (lf 141304224751857)) (node (node (lf 819750800901554310) (lf 105565196386356) (lf 819750800901554310) (lf 819750800901554310)) (lf 141300197728441) (lf 6510288929) (lf 3195173)))) (node (node (node (node (lf 1335431) (lf 3473717) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 128655075131446) (lf 58827831894059) (lf 58827831894059)) (lf 1613893) (lf 1876069)) (node (node (lf 663569) (lf 3424613) (lf 663569) (lf 663569)) (node (lf 8855301943827497320592) (lf 131956428636256) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14027432133) (lf 68727060930637)) (node (node (lf 50031738724379) (lf 12885426181) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297257) (lf 12617996333166656897094) (lf 8120901689)) (node (node (lf 15101075617) (lf 12215001142) (lf 15101075617) (lf 15101075617)) (lf 34638576148511) (lf 8389402709) (lf 3260675))) (node (node (node (lf 73735) (lf 3522875) (lf 73735) (lf 73735)) (node (lf 7315267629) (lf 139650460008506) (lf 7315267629) (lf 7315267629)) (lf 7822338331541218279556) (lf 811047)) (node (node (lf 10403111059) (lf 3375473) (lf 10403111059) (lf 10403111059)) (node (lf 11363464596172608782372) (lf 138555109113976) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 13893198023) (lf 139104127590605)) (node (node (lf 4093878299) (lf 16107044869) (lf 4093878299) (lf 4093878299)) (lf 11584834534455804051498) (lf 66526963769431) (lf 1925339)) (node (node (lf 29140078370853) (lf 15302008932) (lf 29140078370853) (lf 29140078370853)) (lf 105015911309487) (lf 69825364451407) (lf 3326221))) (node (node (node (lf 9887797121271134814212) (lf 3342667) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4228259887) (lf 125357748158536) (lf 4228259887) (lf 4228259887)) (lf 963883583378350214) (lf 598057)) (node (node (lf 7822230220957683957892) (lf 3539321) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 34638307581975) (lf 132506252353741) (lf 140203907735787)) (node (node (lf 2214846487) (lf 12214919222) (lf 2214846487) (lf 2214846487)) (lf 68723839311925) (lf 16711885015) (lf 141304358756543)) (node (node (lf 8412526040113556504708) (lf 116559507521576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11806208975238779568176) (lf 140202699612375) (lf 3277079))) (node (node (node (lf 647215) (lf 3539287) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 123159664394326) (lf 16040583343) (lf 16040583343)) (lf 58829979623499) (lf 61030076801099)) (node (node (lf 14563860629) (lf 3539327) (lf 14563860629) (lf 14563860629)) (lf 35737953558569) (lf 5973385299) (lf 141303419363537)) (node (node (lf 12819095703) (lf 15301927012) (lf 12819095703) (lf 12819095703)) (lf 139101174472861) (lf 6107586587) (lf 141304224686273)) (node (node (lf 3288670247) (lf 119858847760436) (lf 3288670247) (lf 3288670247)) (lf 141300197630113) (lf 141302345490593) (lf 3227943)))) (node (node (node (node (lf 1597603) (lf 3408183) (lf 1597603) (lf 1597603)) (node (lf 10994736881380318609451) (lf 139650191573046) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55531042086981) (lf 7315693637)) (node (node (lf 1712273) (lf 3457383) (lf 1712273) (lf 1712273)) (node (lf 3557187603) (lf 128658162139236) (lf 3557187603) (lf 3557187603)) (lf 5436465223) (lf 110016382146554406048989228)) (node (node (lf 87421711769747) (lf 14227767301) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184565) (lf 12617996332616565440534) (lf 17181909176)) (node (node (lf 2885984291) (lf 12886089792) (lf 2885984291) (lf 2885984291)) (lf 69823216672815) (lf 8389304397) (lf 3416479))) (node (node (node (lf 1122439) (lf 3375425) (lf 1122439) (lf 1122439)) (node (lf 90673421238059478307651620) (lf 119859653066816) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 43435608825923) (lf 7449894951)) (node (node (lf 46732801187861) (lf 3391859) (lf 46732801187861) (lf 46732801187861)) (lf 11363464596172608667668) (lf 16040845519) (lf 1957999)) (node (node (lf 270365) (lf 16912449541) (lf 270365) (lf 270365)) (lf 11584834533905444192282) (lf 66526426865737) (lf 8389500989)) (node (node (lf 88253503491431971867082756) (lf 16107315312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551833775) (lf 105784551419033653416149022) (lf 3260687))) (node (node (node (lf 1286277) (lf 3277139) (lf 1286277) (lf 1286277)) (node (lf 7449468971) (lf 138551887888456) (lf 7449468971) (lf 7449468971)) (lf 5973286921) (lf 8120999977)) (node (node (lf 10256632915856606773254) (lf 3391869) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 11437260579666835849238) (lf 8855446076609906966672) (lf 140203907735727)) (node (node (lf 4228112411) (lf 12886007872) (lf 4228112411) (lf 4228112411)) (lf 68723570810909) (lf 136903762026697) (lf 141304359002361)) (node (node (lf 3691307043) (lf 125355600674856) (lf 3691307043) (lf 3691307043)) (lf 11806208974138999439392) (lf 8265145767599913156766) (lf 3244315))) (node (node (node (lf 1695889) (lf 3490139) (lf 1695889) (lf 1695889)) (node (lf 35737416605737) (lf 136353804124246) (lf 35737416605737) (lf 35737416605737)) (lf 12175328519692063703115) (lf 13355938164705535279146)) (node (node (lf 14564139159) (lf 139269) (lf 14564139159) (lf 14564139159)) (lf 66524816023605) (lf 5973385237) (lf 141303419117745)) (node (node (lf 1318945) (lf 16107233392) (lf 1318945) (lf 1318945)) (lf 9298023808194401697964) (lf 50033349713947) (lf 141303956119745)) (node (node (lf 89462576903014139050622984) (lf 131953475846196) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9445602264933595480224) (lf 1153045214564843680) (lf 3162411))))))
set_option maxRecDepth 524288 in
private def p2459416 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x191453c4c0d981a278c32789d4981b195c3288a5a8d7b016c02e809f0d7a1c2a605c65712393026324864b13a9301e394872d157216a454644658a4a11942954c0582d605dc1ff4c038dba133c3844bf7864e065c0884bef8ace18025f6c373058d2f8e2a5852697a7172c2fc4bbf85220fea5c0c2ff0e31246e2998b8090db1c2c136870090d7070c432c1e50419218e0f382e89033172c409c4510a511fee34286288f5324cc345892e8f4b09641ee479f871e1d2a1e9c3250e3d0b5e49d82d707a62f6a2ebc7a910da145a1e9c2d712760bbc1e98bef122d0f4e1778be912461c8c29685630ad615a42eb891f123624ac432879f111e165c49f876f0ebe24dc4a184c710c616b41e985f08dd32cfc46e42d792760b5c5f6890b07a2248c38f8029004e0c644878299057620643d2886b0e3a175e2968563177d0f462ab871c85af24ec5f6890b01b2175c16b83d112561dfc3b8877b0eca245c49f893712861ba41c2838f05ce243a1e8c2d707a2245c3b98bf687a32fb44858029004e204c3fd85630ad6247c48d8b8117a6165c435879f127e1e94447876f0ebe206449b8943057e131c43185ad07a217c25b3c7a911d62eea409c52d0ff71c8c16bcbed121600a4013831906560cb44878917120e0a6415d88130f3e1fec42082d712860e3c0ee8b6685af00a40128763126e0a040ff82d70ebe2f8c1eb4c018b5a2ffa5e9c02b0052009c5e945d79276248c5f4855717da242c06c8029004e0c64195832d121e245c48382990576204440987a90f3e23ac42085d712561dc43bd8765127e24dc4a1835705020e3c1eb45d78a4a16945ff89430ebe175c49f8589124d2ffe1c7874c97fb16b45dd8bfb9666145a5fcc8d110e12fb61928bed0e3d2fce476886c97db2fb448b832517df1dfc3b98bf897db0c9438f8bf317da0c945f7894316361d7c5fcc92b17ef24fc39185630b2e247a5f7c32501b22fbc39188638ac615a448f892b1702218c5dd4bf5864a1c9a5f9c52d17e30c943914bef870a0e3c3fe890e97db248c5f5c32517d3155c3914be782fe044241cc07907461efc45a883897cb136459b4be386ae24fa5a9c029004e0a645a94be1839e2f7e351862a89470d2419c44a18942128a442c8d911092f761b082c491170c6c14883f88f87222c3cec0790f3a1f0a5edc2ef0e3d2f661a7833897af0c4c38f4bd586261c825e9c81310ca0aec388850097a3103c22a4bcf8d5e01aa5e6c6a30e091b4e369874897970c5c3914bc98d5a2f1e2198628978b1acc3854bc38d5e1c2a5d3c6b3174d2f061d88b5e977f2e0448f4bbd874a0b9a5ddc5ad0e992ee659f888c976f09cc046486390c623aa5dacbad10812ece2d78bb18be2128e2518748975f0c7c3904bad91c2204a5d5c54d0a492ea62e18524974f1ad40354ba586521c8a5d1c4330c592e863658642973f10bc282481d903a23b441f47a18f42233a5cec80b0fb723643ed4b9b919e23444214b998a5a1c725cbc74d09561d2a5cac079023a1eec3eec8db0fb92e4e2af872297132e244084b918b5a1c645c7cb410e992e3628b84a90e912e2e363874897131ea4475874c970f0a4420046e98052009c1ab82bf1022204c3748814970300ac0138b808dd31ea43cf87a111d62104471874b07ae1ba43a04b85861a1c7a5c1c1cf0c552e0627085008ffb0c3417347a38f461ff25bfc713102223b445e4b7d8d7201aa5bdc3290e3d2de6322892e96ef238446f4b758a9e2dce3bf871c96e315243914b6f8a921c825b6c30d0e452dae3b3871e96d3154c38e4b678052009c14c82bb05b22d9657a881096c716a43a64b618b4a14925afc30705cd2d762a285cd0a492d6e3d488eb0e952d663d3881a96af0ca45aac291041d2d4e15d8b5190261e7c5a7c8cd0e312d361ba806a96972d0438c4b4986120ba25a3c7a510d522663b9872090d3140444c88bb10d12d16470886496870c8c3914b4191962cfe47688ea8fef23243fb4b3d866e20be3d4882e96770a6c59cc029004e0aea59bc43308e52cd62af871c966721c4598c8d111e12cbe18f8b2d8efa1c7a595c60d0e2516ce27485b30892145a594c5470a4d2c365868812964f138c48f4b2586e6100a591c30d05d12c863bd871c963f1f84402c8b510092c7614d834f056d2c6e3b28b198ad21c8258bc5490a49213642a88d910992c56316862b09361ac40354b138c5a18ac24d84369623181c345867a961f181c3458aef0cf622a646e88ed11512c3647088cc9617037406d8aea913f22ec44f4b0396062a5a584c7a311312c1e0ee82d8960b15ac52a4b038c8a2a4a580c44514a92bfe3cf88130571218e3d4886295fb1eec57dc0570f271e4c3d74af98f1a003257bc00d00ae1e3446c87ac95eb23b440e4af387321d2a578c69515df0d5c3a04aed8c8e2a4a575c1df03c22ba600680790f22236c3dd4ae78f7601e2572c7a111c52b8e18a811095c303ac2934adf8c9a2a5a56ec64d148d2b6e17c871895b3073c3164ad78c9a27fa56ac2ff14112b4e5048ad18606273a567c64d14d92b362968abd0a0a10cc565cac914ee15045284ac98a6e14e452a4ac7958a282417f89ea958b0bd417c89ee95832b04561caa30c8a2ac2560c6470c9a2a8255fca790a6e2a4a55ecabd157e298c29b8a66957f14f42998a76957b29bc53f852f1531) (ReplayFast.packedGroup 6 0x1d22113cd3114de191c5348469159e1bc44b389a7124218a43158429086207340e2802100d6048c113446988d234d452789a71242193c329864914da29bc53482910e060ca4358836507f534d669a82911ab934d669a8363134e24841b2806b08d234e46ae4d61969630f26aec4691ab934d62348d351abf0a446aecacf14de355e19487249a6b11a41fd832914de0ffc56786470e0634d4534446988d20a445678d3114dd11a66988a6f08d2342269bc2ef05ea34da234cd3114de269c490846906ca0d8c6ab806a9ab70adc6acc8d11029355e4d38921159e191c26a8a690d621c126aac5b514c911a66988a6f064e191c53483f9159e269c4908d350e0a13542344d35934e24840c886b091572384455446987f21c1423481cd032201aa234c21108d218c2698c77314e21dfc69a8a668f771eec1488d309aa705141fe4d4f8c9e293a3ddcd4f0d7e1eec1b289a712420d8c0358d391a6329b439a8d308f77353c3d7c32707f50d7e2ce86cf00f21eec46d87af06be1a4c34880569a9f353c536876b14e61ce43658a6a9aa310c431848df91be23326a7cd310dce1d9c6a6cacf14dd352e2748a629a93135c2ff47b98f7201e21afc74106be0d742cd80569a8f099413182d89a8b0e846a1c5b10e9935060a082b88f6b015c44487b49a7f16d469ec4e90a2d34ee34487409a731c0c24c87089a6f34044f94d358e7634ce2c48a649a631b145394d2f8d8a29b2696c19507fd1e463c8800c8f27015c3c9880c9a57095c12a82d89a530d0c42dc0bb0571213e42d88db109d1c962b587249a4f02d40a380d69a4b06b40eb4d2380920422690c0490ad6044268fc56b0e453476024847291bf238446f87409a37125435d4d198aaa0124087811101760fdc15d81b10421345e2d48d158d961d22687c4290c5134060e78bdc99f705fc2f84bbd8092083a438c30f1a0229bc38f8d1514c60c3c5de8d0114de1cd45398d0f01b21dfc67d8a6711e216b446888710a321cec6834d15861e34045378c67149e193c5968a6c9a2719145364d118efe1c92687c52d061e1c8a686ca6d0c8a29a2685c0eb177934263298a4e9a0f13a45324d058f02340e26c87089a030c3c17281e703d22ef44b389a712422b3c323865314d2293c071804919ce0084046844d0852133c2364cff8d621c2a67ec44d085211ba5e7c4310c511ac63588bce99f71df43bf876714da299c53986c5187933e61508399067133de579874b19eb0e2c50443c782ee05ec58b43c5878e021c1e24cf38e32313428e4cf1874233be2de874c99db277454b8a9d14560a041c583d6844f0d0439c8271044d16ae2d585f1093e145a675c06700d20df2674c17b0791339e1d780e705cd3396399873b146d338e5488ce18e6a28a266fca2f06922912589cb1319bb00cc3164cdb85ee3366150838705b1335e45f871299ab07143154cd39812334652b865713bd2ede0218bb6999f0a1c36f8708999b00bc019850899970cb438f4cc9848e0df2663c76307a1331614d8299140d330e2a485069983260c04647b991b21ee2242c4110909314e3898c530a2d32fe01780330a1532f603c80df0f7e22d43eb4cbb85360ada1ddc3bb05d932e63b1871c996f193c65189a2996b157c59b486791a2219a44bc8d1112d32ce32489b69963193c4df4caf87b2207416d4b6d96da264a656c0eb0a492f365e689b69957238c62f82da904f211c4134ca9919e2344478874a9933191c32989b71346151c64c4ca7839e081a652c32707f1328e04f8099129601fc2388473084e1162650cb410e91327e36589ba96632cc44604c9d8d7e1d2a64dc6c50e95326659b8af8992f198c4e14b37813e026459b4c958eea1802620c6ad013e02746204c9387161d2a648c6c5088a2fec3a44b25813a026c18f8b24983f307c63d4c8f85b62c2c16c47bd8f7a01e260fc09f013a307a646c663137d224e44a889299171c644e148a9915219f2644c42d0c51321e3b2876918f6270a642c6850e09320e2af8c8186321c8a63fc09b01320c942b18c7698fb1a143154c7b8c9a26fa63cc5630e3923ae1888400916f23ac47688b698ef034c0894c7585320ada639c0eb17c531c62a4871c98df073c1084c6d8ca2263a635c6c50e9131a632289b698cf154c3914c65871e2ffc631c2d918c323c462fc8d110412276468889c98bb19544c74c5b81d60c440884c598d8a26fa62bc0eb022131563af871e98a721bc47088be98a31d7c325871f065a263a60fc70b0d5a307a627c75f0e3931365f988ca98972d9416d4c498d861d22623c3230e3d3116397872d133626bc621c38b16c531063b7870a987f23dc422c3d90f4f1e9c4224c3d8b5a1d22434c8690c4930ee15082da95cb2b9444b4c39861a0b1261bc09d01320c5c1084c358c92268a619c307080530c6275878e985f0e1c16d4c2d8d161d023c8c8db0f212bf657e8078985719144df4c2985320b6a246c6810cfa123423e479f8d961e7a613c34507b1309617f829b068a0ada3d6c7ad00ad308e32389c29843194c4e14c1f8c8e26da60ec56715f3194c4d1478f8f1e2be260dc38506860ffa60cc4450a2d2156057811c8703236442a437f870201941bf4bc389ae2f0a5a6c3771699305e24c84970c51305618782e4982706542fe4c11982229542a78a509823154c2b28a76981f)) (q (ReplayFast.packedGroup 6 0xd2c3c785950f59360e3258aa29b03197c4ec4d7f93ee169c4fa4d7d8e52279a6bdc60510b135c66b88a6f153235e62c28a8c97130e2c5c488ec9aef1f745734d719ae227744eb8d758b0a276a6b9c9f313f216144fb4d718cbe35be5348d6d952616145434d6b9766165457e4d699ad20c0c17f89cc9ad3274c18089ee9acf161451f4d659aca0bec18089ea9acb273417a89ce9abf284c2c28a1091db0d144764d5d9aba357c5428d638b6a29da6afc5a90b5a29d26aeca9d1506169c5484c07980e2a626abc2a105b1353654c8589151934de2ed85dd003134d625984bb08e134c61c3834907ad349e38c8abf0cbe2774692c53713b1348606a8371058d346650b868b142933fe4ee854113a933d654e8589152133761388275035d335e02280410a4d262e25d845893072a542c48a8892e7260c4b9498787160e6450449838e9a25ac67a497f955e1a2c553497b92d628646248a1692ef1b0433d497394422ffc503495392a62aa43458aa092df00c466e496b87321d324b3c0870bc5258e04280810bc5257e0bc80f292b71b0454a4957813200da4a9c6890d2a2a7a4a5ca930b122a1a46cc94b11b1253e07782e692971d041a789f9129316244fb494190fa162446048f9803623e249ac9f913ea14dc5004929863227aa482c1bb163923f618c8a1491f3033416482c704920752476c29b05fa06ec15b48e1870e0bdc1eb48db85420e1c17b81dd05b220741eb48d994561624514402192720082468c92511b1232649088d0918f246446448c59222231a461c9411189230649688c2917b24f446048bb928a22f245ac9351175229e48e88b4914b2434453489592622292444c909112921fe48a888890fb24a443f408d920a023243ac90510f920f64818874807f00b401f403591f600d2048c0231079012e0188cfe806f00b40254025812200dc012408d91fa023200cc0190119005e00b808c802b0054046402192fe008246cc96b004123464b380209193257c01048c792ae0082462c9870041230e4b980209183260c01048bd9316008245dc97b004122d64b18020914f254c01048a592ee008244ac94f004122264ad802090ff25bc010487d9296008243ac9490041020e0418020810302040104045808a0082021c043004100fe01f8020806b00d4010483d91f20082042c08500410106020802080af20f402b400d907a003203cc88900f11e6644487988fb322243ec47cf91121f3a3d9c8b50f651e6e45a879a8f2f22d43cb4861916a229a3cac8c90f29217e46488a49057232441547f191921fc23eac8c90fa91f2e46487ca8f5723243d5480191b620023f7c8db0fdd1f2646d87c88fff23643ff47f591b21fd23e8c8d90fa11fae46887ea8f6f23443db485991c2335a206c8e1081906a647081a8908f238443e483191c220c23e2c8ed0f8920de423883681632254058484b912a21fa424c89510e912b645d84ac847f22ec11f4713918e1c4a404c8c50e251fae46087128f8b22f438947c191861c4a279c85f09e51efe43084f2895b2164256440d909210323dbc84b081908fe404823e83531fac0d440b18f8a02c203cc7c100f11ece3df807880af1edc02b47b18f62015a3cdc7b300ad00363cd800c8f331e6400647978f2e00323cac79500192c2e01c8b0a95d700ec5754acd8e2a2b323c6c0290f1934262af8ca28d7b027435e4ba18c1a2e82680c32d0e49339e1968d2098270c446734b818ef2304a5a9c2f516a5112e29b8b8081c300e40704283812a0a0a0c2c0930309061e04981868187009c06141bf805206fa0e0c0290381037e01c80de83c700ec0f14423807a112a210c02b0845011e0158420804b009402344c9812e1322060c027018133fe1208d2497bb0c7c5ee4b258ee62c925e8c04517a11166022845888af011422b4455808a1152025c03f0095136e04f84da89bf027c26f44dd813e137206bc02f01ad0a5604e82948527027414941ed808607b2079c04101e510de0198436852f027414b4199813606620f7c04303dd07ae02181ea887700cc21d4439806610e20ebc03103ad075601881d483a700c40e94ce5805e349a242c4930909338e6728ce28f1b18143078611001a07043c688d90fd92cc62da8b2b96562cc43a848bf8092044245bc1970c0520860cb85fe87d322dc3a543ab91c222fc5954227864e0fa414883ab044e259c4d383a70752023449088211a6229a424086b106ca233e0c8840290430eac38f4815897e12cc38444818e0612d438543e99a9a2dec1d5c22707d20e9450683ab14e6259c4d383a7075202341c28cff14de34d45348d011a6e27cc5678d090f02299c14c8a6f099e120447888d1102a208446782db0e32036468c8abc9a6b33fc69844c1809211c2240c74b17761d3435f86cb14c616942d48a6b08a2299424084c09a63191c5374cff844e0fa43be88df94da1c8c2b58d4e844f089c527864f0ca629b453788af86522cb2438c8bb115d206e46f87188f771e8438c44698092044a113c9a71242089c234836506c601ac6ab8a6f159e191c14884d519fe29a2234c22708d229bc56782910f5d11a61948d5f07f5089e4388a0d08d21eec4d389211a6229bc56786470ed61e043788a6914e6299c69b822706860d841b2836313e601ac14c84310c6206c415b881b108e235c47b87190bd2) (q (ReplayFast.packedGroup 6 0x29ea6e4cdc91ae5376e3a6896b071627ac5eb89ee9b931cac6ae829b1bb63794270852f1b9137965328a6b1bc713a46d34ddb8e5635746ed8dde9bc3284c5eb8a409bbf0a6c5328a891bbb13846d34ddb85361cac6ae84e91b4e376c6d08a589bb713a414d84450a2e314c42488f50c661d226eccdd914ce14c452a4dd98a5e14d45274dd7992229520dccc79037137566cb8dd39b9e28726e8c7a711ed373e4b5839905e607746e54dcd9922297a6e5cc611aad19de0d886769b93369c54a4dc787322c1a6e2c28105fa0f5a6e1c2b906720f6409980a302aa370608e80c30f961f7a6dfc39905b536ee17882b89b6f1cac6d7c9e11b4f183436588591b3323bc3a44d818e562aa233bc6ad0c5506e60dc8d5d0cee2a3c54d8a03156e2a044f38abb09d20a6c18085370e3223344658859167e366233bc677139a28046c0866513fd36063568629086619a44f846778cee2ae45418a9109d20a6c4f48301153a14dc38c88cd10b218346d746778cee29fc5c4c65513b12b263658a7a8cef35746c086770e5618344f046779aba360433b88f10f422e2454c83010e3219945648bc9152d2e2647887a117120c0429b87189a4f1ffc3c7861304392e2630681da8cef349c4238bad171219dc395860d151119de1808b3b0e9a0e6c1ce87490e1a36644b889b10e562a5430986150cee1b3c2c087bd02361e526ccc3010e921c3429b871911962fcc31e85169b030a6c6c089dd13ca276c29b84e918a6216447786390e91360614d8d2710b213a45428a8d0a6e0c0438c88cb167e1d246b7c72b0d962a22693c8ef0caa2e266938748837335740dc8aa513f62a9c53c8a87053613a45c488f10fd61cac5edc60d153d2e263a4872b12531b2c54f41b9865e2f6c27a8d5d037235bc5478a9b14062adc49f8a8113ce2aec2748537171206ec4944d6f9ade360453f4d6f9b3235743028d6f1b4d36c61ce839b15f935be14d84e90f8a232c6b78ab9171227a26b7cd6f1b17191c4f24d6f853613a442c88ef0e921f144658b891a4f1b2c0ed4b898602349a5b3cb67119524a646688cb11aa2eb45f98b3f1126145c28c8db10e99076e3958aaa837313d46ae81b915062a044ec892312d229d44fa8b8903760a6c3958a7b0c0e34544788d5918be1fac27884ef1252076c507492997ae28f20dcc4f503722a44493896d13b627dc5478b8903760a6c3958a890c0e34544788d5918be1fac27584ed125228440edc39905e60b6465d82bb03b60d3406187970f9924a65eb8a3e83732e640dc423f854236420dcc4e91ade24a41c281b914062aec14d8d8a83730e142748dbf140a27345dd8dbb11e223cc5fc87eb0a2e0a9c15082a913d6242c4a884470f2a26442c585871b5a1ec44f78db703720d1c13f8215047d36fe1c284e90536181442c88ef0e9a36f632589e89b2f158c18c8720925313a46cb8a05140636ec6de8bbb11e22fe43f58519054203644f5892905cd36f61cc838b13d627bc189872b13fa34544788bf90a3203641734dbb8c0e36de39589fc9b6b046c57b4d9789d20a6c6da89e90c0a202442c88491b2d36d66db8db49b17362c5dd4db5853613a427a86050f8a202442c888d102221244778d710a321d346da4db98ac636526dbc1bb053613a438a84f50c0a1f14404885918a62234408884911de35c428c82d71b6236d64768a4d0e2a0b5c0dd829b0b16161c5eb8a1f05e6036c65d82bb01860d2c6d9c7cb0f6136c60b18d71007a0e6c3a484a90f661ee43e6829b0b16161c3d6834b057a02840614daf8e562aba6d6c3131b57158c3904d71812e024c2f84d6f953a2a6c4ee89f917120a6c520872b152a181c42c8c5311de35bc4b58a129adf0c4c390855f16012f6e5ed83851ae235bc3948a349b530bbc3904da793b6197c54649af935e006400a801710f936664e6865f1401236e14088da9adf36646b7400d884200344284d99870a36644eb8a6514c627cc274829b0c0a1f1442c8811103e23b451d83b1141a0bcc5834d879b0e29d26cccd991b4b1ca45474d998b0a36626d1c7c7018136862b5871c9b331ca454d4d719ae236626c2c29b10b135c66ae8d8514e629a45328a6313e61d342748d709b17362c4784d859aba361453c8a8314ea27d43a684e31ae136162708d8515222a1c4fb8a8f0e9a0a6c47887eb0c0e367e3958a889b0b36142c28a929b0b361432589cc9b0b36143a68d9d8b0a2a726c2c4e11ae336144774bdb9ae22f6c3948d9b94e22a3c2c28a9a97b72f6c6ccca2b144a36362c28a28847f1a3c11f4d7b86321c7a5edcbdb139a35b632589fa97b70a6c6ae8bdb14e629a44eb8a63171228ec6b6852d1b2935b653284e91af62994274886f11de14644b580d91b1a28325edcbdb1ad932f61cd8cbc9b1f1f543de4bdb853635745ed84e31b1e27a46bd89dd13b214bc271886f1b2f23bc28c874d12d603641c589cf1b1a274a6c7cd5d1b1e14b46cb8a831712365451e4d978a5a14bc54e8b891482365619587209b2725ac6c8c85911dd363e2718d5d1b0e161454e8b891482361443788ef0a3225ac06c8a131b1b0c4c1734d8b8c0a1faa6c4c1850f361fa26c3c58514ed361614d8d7a97b735745488a8513b629d45ed8b89147e13840dd89ad12da249c6c288ef12d62f5c5084d8585362eb442c82bb1976182430580bf017a) (ReplayFast.packedGroup 6 0xe6414d81ff10aa13ce50d8a0d0e32152c4668bad08bf216c28341ff91e220cc2cd834f0e8216741cd839d053617a43a4835f03fe0cf411987b50f36201c10e800b800e002c27941ff87360e74057811d0fc21b4c3d9402583fe117c012485590660e2c1cd839d053639fc7418e7d15f608cc42a833c9cfb23c444887e51cfa2b9a741c39b073a16942d78e1715ce29bc57d8e2996a238a273fc8f111221f843ed87b30fc616bc73ec4a1030a17c26f0c1b91bc239e62cb8a9c9bc30a6c0dc834f1bc2165c49589b113ba381c73c80751cfe0bf45208e1b14ee13842de8e7d0e9939fe14d834f1d061d3447888ef1ab22fe441882b9067213f427f815d0a3239fa741c5bd1cff0f4453b4e799c0e27742b7829b069e39e473f82fd1482386c53b84e10daa1d2c47888ef0fd62ddc4188741066e19cc740c737152939fe4d8892b05360d3c36a8e7f0e9539e670389dd0ade39e273ec8f111de1fac5bb88310e820cdc2cf85a10ce6069c11987b5100e087273cc971125626c473e82fd14820bcc73c4e7d85360d3c73e8b971cff23c44778d59106238fc1a583390b3e39c43ed87ac9cfb0a6c1a787b30f721f8473e87410b3e16843d68b3d869608cc59e88109cfb0a6c47188dd1ab220bc73883389cf7155c6564e71853638fc15c80bd023937860dc8399071639c42cb8de09cf32f5c5094b8d8b762e3273bc4a90a2d2fee2dd8bfb0da539c67388e758b2e2772739c65313a939c62cb8df69cdf0c0414d834f119a232c5bb8bad10621d047148cbb1c7e0ae424781b3017a13f43d687b10f2a1f143ed87ff0c260474131c21d067906e60dc82630e5a280a736c60713f939ae36289fe9cd316b472342638372098c3968a9a9cb71b2c54a4dd585fa0d141c5829b10222eb44178b3f10820ce419b874b0e9a0f640b0825f095604ce0998dcb8f7237263f1818684c706e46ea8e6904c62aea65ec4e509ce1e425b0c6c503ba372c3a5427f873a32f2131c9e704c60c0455b82f3143a0bf46e4426393ce15bc1318ab716c2292c1c583d115022eec47888ef11ee20c43d38e4504fd374e4088bad167e2eec3a68a810b4a155c29282bb01d628725b0c56f13ce098c55b8e1b150216b46e942bb903e23bc16d874d01b22d82131c9c5130a14f438c88cd175a098c525838b1cb63092131c93f138a14f438c88cd175a0d2c1e789851cd6098c1cd839d11962cfc46a88931c7e0aea735c53d0e3223345d6834b1c7e235444988cb167e396c1ce839b057539a639681b89ccf192c5534e658d4e18aa731c4e1150539865268387143d35ae3348a60857714f46b54263853614f438c88cd175a0aec05e834b1c7e2ce44658b3f11a61e8c418874b0e9a16c42d78e5704b2097c13181ff067e047433487df0f56009272fc6c51561397612f8afc9cb714f438c88cb167e1d342d785b10e9606dc0148e2b0daa2b9a72cc64713bd395e7158ae69b1f0b6c6a38d8f01c135ae6b581851c561f92729c8f10f42394c5248e558a7a1c62729c8f11ab223dc3d38e0187160d1470048058fbe1f843ca88051ca3392410e4e4f9c3629ea726c6c5148d2c7e08e8b1f0439392e3038a7a9a4f165427e87ad1a4e1faa13fcd591c7e0a6c59c8c5f07160d141eb8cbb05720ce419b827d04fe07cc0d980bd023a355c3ef87e1100a087472487951af62552724c4e50c261faa721c38b1c861d32723c4e10a3139161a2818107b1390e4788d591c7e23bc418829b07160d1419c82b9014604743f085950f35390627087ea9c7f0a6c1a680bf057135de47b87a711de20c44788d5905360e2c1a28339066e0ae41eb80a3023a094c6bb4dd58372375471ec72d1c0938ee0b783fe9c73006400a80429c6f1f74400821d067a028c08e4e358caa275a6c1c29b07160d146c14dd583721cb45388abb1baa16b46388a809bab279c6ea8a709ba72f5c6e94dc391ee1e9c477883111e2356414d838b068a370a719c25f1729360e15c833907ae0f64051813304fa030c3e587bc9af3028c6e04d739bce0ce20dccd831ae635e40dc8e069c6319544ee4e2f8da21d2a0dcc3d1037138b63618af29bcf20dc47b4db7882e14026bccd831bce360c0dc8db71af138ae2cc859515f538a6180834b85360d2a6dbc6551b6d389e3628af296cb2d944764e2581d60c441734e23947638865eb8a0c9af30f446bc8a6e9c3f1394273878e9c3b373c5044db78536279c4eb89db09c616a46db4e1b8aae36526c5ce1310b2361e27887949b07361c0dc8d8313be31c46c54d839b0e06e432a8c711b0538663348a5691c3238418c8a1e9c2f152c6564e158caa2a32709c6131c2313bc42c4e0f9572383632a89e89c17152c2824e0983623092703c9dd1bef195454c4d879b0e06e46fb8e0593ce380e32a8ab69bff273432a8a009bef37dc6ff89e49c030f5c0fd8cba9bff37ec6fec65714b937ee2198df98a8e14126fbc6550c9a194c4f18bc913a937d63958a449be706c43154df18c5a18a412581d29bdf305c26d4ded85020f5a6f4c0eb05cd0d2e1a58ddf836e0ada6c3cc71037306e46c38d9a9b932f5c5254d879bd237246c38a629b9335cc6ae8dc90e56377c14d84e91b4e278432a8aaa9bd70c0438c45d78bae232a6e4cdc91bd32a746f3ca731bcb16145484dc99aba37245318a7513ea138c14d872b1b4e)))) (q (q (ReplayFast.packedGroup 6 0x6cc28e8519080e1e52254c4a9141a2cf62ce85ab934a247c2b7829b069e16ac3a688f111de356462f883105b60ce40ae859b10b516ae4b289a5123e15bc14d85ad10ba298c5bb8557057512a62b785ab0a5a2cf45dd84a8967b370c5ea8a3a90bb16bc2d8829b069e1d042cd86eb15f61ed457388b110ba1d2c47888ef1ab220c442d833890bb0a6c1a786d104be1b2419b869f1066356448246eb85362cf22d5c9a5123e0a6c1a784a90b5a2eec4788d5917f20d2c15c859d0b56166c262cdb3018512a6167856f1d16298c2d28e1b0e9a370c51d445d8caa29ba13fc29b069e23344658bad10622cfc2ce83390e9a166c2d8885a84c737840dc83990716098c4e789d304fe2f5c4f2427f8732273c1c284a105de13144eb8399139e18641c5894d131a0e6c1ce8385093e238c46e88e717f22cfc44987490b3616746f489d9030b09fc5d984a9030a147428b87e309da1f4406f427f87160e6c1cc839d0f661e743f4885d030a17c437584c908ba147428b80ad04fd127e4eb89cf0c322534483898d05360d3c2ce87410b363a443a488f111ea35645fc88931bd2276424f87c915f608ec710449f8fa61f945738185093d3a464a68907131a0d7c747c73713c139f63e98e7d15ce2fe42548e878a3a145c05680de8c3316942d68e1713b112861cc89cf07160e6c1ce838513a62534483898d06221284262c5371bd22762250c34f0e32233446588d516ee2eb459f88930b3a1d0465d859b04761282131cde10372186413184c505de36aa710c2bd0b56030a572cae50e8116ae05084ed0a31128657d84a115cd13161c58a3b0732388224fc5f10b56127c27680df0a39098e0dc8de10c320c041778399070a0a6c1a78a6f098a098c73fc8e31ab214b450d8de914fe14d452e8acd154606ec15e8d898176141a5ccc6cb1555098e2968a6f0732286c74489c1130224ec1cd839d070a0a6c1a7859d0e82166c6f48a7f0a6a29745668aa3037630b434e8afb0f361eb457387cd0ffe1b4c47888ef1ab220c415e80c3000e028c13144c58372378430c830114de0e6450d8e89071627044c0893b07360e7414d834f16fe35645fc883511ce224c2cd859d098920d61808a6f16fe2fe46ac839914363a241c5839b073a0a6c1a7859d0b362e644468b3f106a1d225ccc3011382260449d8a6f098b07f42b08a5d098a1f2457d8e83036e0af2262c7e515ce061426285f083fb0c0474380bb03fa0af241ac9c1130224ec1cd839d10692dfe1cc8a1b1d1227044c0893b07360e7447188f10e9220d61af88548c3300945cc838b073218644ce8bd71329186630c838b073215bc5bf859d106a239c44988dd167e20bc6ac834b05362ce41c5839b073a39fc250c5af0942166c6c485f09cff0d3c6ac8cbb03660a6c15c834b0f662b9c3e68e370186029c5d8c60d0fd520d61a78d59197606cc14d82b906962ce41c5839b073a16743a0859b10b61eb457d879b0ffe1f943e681850186000c05387b90fd616bc727833d106a20dc44988f71761393e339821c8c330e2c1cc861916ff25744b28dad12a918662b78b7f1022238c2cd834f0e821674478883307160e6c1cc839d1cfe393c73e87490c323a3c48b8dad121d3a3e2cd834f0e8216741ce829b15f608cc19e811d015e18cc3e24619871615bc48f8a3b0c32386c5314e4f87160e6c1ce85af0b5a2b9c7478afb0d261cdc7278a449d1f245c70d89229d17283473d8a6296ff238c2cd834f0e821674478883307360e7414d8b3919760d2c15c8b7f10b606cc3d680bb12ca0cf43ff8cc3043a25a43388c3c9d0b19544e04025869e0a6c01288e31ab20ae405d89050f422fe41c583991d0a19547454e8d886618c2745c52d14de286c5248aa30a1210cc4ab8a5d0a6a0c4453f80eb021d3a162ce859b1d093a262d285ad1c2e29fa012c29b069e16742cd8cf3004a35645fc87a1057202ec742852d0caa3a1e2838a6e9d0b33cc14d8b3906961e6c3e6834f057202ec57d839b073a1c64537898115ce16bc2838e8394de030c05380a10a96146453f4cf385360d3c4e089a50cbe26d4679852d0a822b344d04cf38e3223345d682b90176142c219866913412dfe47888330b3616741cd839d05360d3c65d834b10b606cc57d87b5067a2b9c40385af043a0d7c3a44025804a0a6c2d68cf316fe24ec59c853716a133ce01e8039130214dc6794b7f91e216b4287859b069e1d042ce839b073a15bc30c852d157a14dc29a8a5d159a2a8c34e8afb0da62b9a566c4330a091eae65d834b0f4706cc57b46198b5a20cc1c5839b073a0a6c73f8e7d15f60d2c1198811067a2fcc08e84f389da02a428c40258b3616741c5839b073a009453f892312d2197c53c8acd0e3223345d6834b15f62b9c2d78e7c804b0e2c1cc838509e600944ae8e2512a913ce48b8e25121d07fe2168504804b23c4419859b069e1d042ce839b073a15bc14d81ff09e617a43a4835f004a0cf41198afb0f6a2b9c40388b10d8e087434f81a716fe2412012c74907360e7414d834f10b6205c40887a30f8a18640db82370da61ef43d5863f0049186657d87b515ce22c436386190d3d216e14d834b05721e6c05187e1023913ce1cc829b069e13cc1ce839b07161674478859b1d061d2473e835f15f60d2c5ac88d70e32215639b8aaa83ff166c1a787410b3a) (q (ReplayFast.packedGroup 6 0x25344c6859b0b3a37a44ec8537093e238c4738bf91126061213fc80f069e165c13f88f111de35643d08b77163a1c643a081b10c421a1432a89d719fe3a344ef427f901e19544a68907131a12843a68b970b6209fc2f4871884ff16741a788cd16ee1d042cd84a8804b167427a802504fd203e7038e5f0372203c58689e5156e394c17e8e011491394e0dc8e5f101e2c3455b89e514de394c700c7771d7d376e6b58338961b23c43d08b0d13ce29c429e8dea961b23c43d0865513ae14f438c8eaf1ad1203e72f81b9101e279455b8b0d05fa376a586cab711ee1e9c4788d59161a1ddc7008a489c7b2aac3038aa2901f3b0472f8e3d09ea06e432a89db0c9a203a762c4bb0bc1203e47b87a711de20c44788d590536278c3bb89d31ad20e2c1a28c2506720cdc1eb82b9046a045c08d82530506030c3e7880e9d870bf46e14ebf95623a9e32889e49cbf381c0dc8ebf0e9a1d241c58e5f1d823afc3a4874d071606e432a8ea69ae335c438c4ebf9d7e2adc2d4872d15193afe75f8ec18caa279a75fc5a90caa3af639689da9d7728f470b8986869b0a6c1a64eb987323ac272bca091c2e28f2719c29b05720ce419b80bd02c238ca6b8c8d5112635c26a0cc6b13c50d361a68d4084630cfc19c823104be395a75bc48f15f53ad63968a709d67200410e4eb183ba355a757c7771d5719344f14ea793a61ddc36289e29cbf2adc52487771cbd38a63348a4e9bb729243bb8b0d8ca22ac24a4c72d156d128e1808719161a38fa131c3011c5106e60dc826313f2252413181b9140a3a5c4f989f90ade3a9c6ed88f111de317c5bb88311d5627ac15083991d5a158c2514ead86a21d04119833689470e642ce859b1322242c3d687db0e4e0a84177832b05b627bc6b584a29d57365c4f94ea9873a0e6c5734ddb84c606e45028e9713e63a9c4fc8ddb0b5a31c44fa4dbf854236fa753c2631bfd3a9619b833b05520472751c56115993a8632989f09d3f19544e64e9d8922136a74bc59713f13a564c980150032005c452490f8e6e27f2131c1b904c633d413181b91d2a243c177871f121e0c040dc82631a99243e13181b9121e3a564ee8df78b12276a487c263053606e41a78e95150a243c6fb8811105e3a5a6fbc90f1bee3a6c533829b069e32ec1a582b9036602ec46c88dd167e1d346388d5c91b32a144d8892b12e20a6c1a7832f11b2123c2c987b11986357453b874d09d223c447787eb10620ce408d860f0f293a6e2c68a849d33233446588311d2f2cfc19c85730e993a5613181b91d2a162432a8a8d1bc2162474b88dd167e2eec1e88a749d2f162427a82d69d2b378474a85890732365c5084e958b1238526f0c5890b2e299263cc31918cd098e6f0826313d229cc63c82f30602287c6cb8ab89ad70574054811c98f337841318a9d037227a46b58ab918f229ca749c65714c136b62b185069ad7197c5538a731ad62d6446b87190a5a15045668a609ad70d3c539865f154e0a6c15c80bb0a1610cc6b542639bc215bc0dc826313ba299c4878b9505e60c0417e8a13153236b45204b95936224ac4b8829b069e3a2447188dd1ab220bc59f82b906721d2c3a68b97026a028c36a816117293a463ee811c9d130a6c1a78741091e1bac22e813902820ce472ec2b916df3564419490f871629041cc8a130caa2f5c54c445d8b461e6c44042639bc215bc14d81b9069e098c22e89d7131a241c4878b6f0e9a23c44778d5916ee20c42ce874106720cdc2cd82331b671ec43e587f11b65388e00b88889b6708cc71180c3057a067c6d94e23800e028c15e8db38c4207025b7c2ef0b5a27646d58b6f13c936ae30c8d64921f241c4c6829b069e1674487874d11e223bc6ac8b77106232ec15c8339066e08bc0cf80a30b361ec43da879b0fe2201c3f081c1023a30b403a821c921f16744a6898d05360d3c2d885af121e238c46e8d59105e2cfc15c8339066e1d2c0518e32921f16b44ec85af0b6216744a68907131a0d3c3a0859b0bd212a438c8c7113c912a614d88cd11962eb44188b3f19760cdc3a5823b1cb9117614d834f08ba12a417782f306020bf4487874d11e223bc6ac8bf910620ce419b8b7705360d3c2ce87410b3608cc6d584078ade286c49d8981138229243d8879b0f961f845d98a7f080e14b429a8a5d159a2a8c0dd8cc1857a312e05180c29767270c70b8de90bb217541d68cc095ff005c45e490f9b5621767448a1a895311742b7829b069e167413f8e2305af167414d834f0e82166c37582d70e9a23c447788f51ab220c44498b3905720ce405d80a30a0e14b46b884c485af1c5414d834f0b5a12a416b885d132a26a42a48cc3057602ec57f42d785ae2ce4625890e90bb16c41a787410dd6166c2ce829b10ba1e6c001803912aa1f8416d811d103e20c419c44a98b5a16942548bb319e7385c4d44bb38b5a16942ce885d1c2e25a213fc56f05360d3c5d98e230ade0a6c1a787410b361bac6798db304fe17a449d8b5396a6243a5d9c56f05360d3c5d98e2391c623746ac882f167e0ae419c874d014616c46e04e218f96030a5d9c56f05360d3c3a0859b0dd633cc5d98db38e9a23c44778d5910622ce415c83390f36028c3e680c2976716942d6827f0953385c491427f8bd209fc42e87191301117622e84a905e60bf4711440789e6030c08e82bd02ba) (ReplayFast.packedGroup 6 0x162464d89db069e10222d5c2d7004a06e41c589d30efa0e644e7831302ba16ac2d68b7113b116ae1a789e30b12276c6a0840991de2ddc3a086891d1d0b5e0ae802503720b5c2048b3d0efa165c2c48a3b14ca0bf46e1859d0e9a2eec2d585a51d152cf62cb8cc10b5a16942c48a651d160bcc59e4cc1869e0a6c3a688f111de35645bb8831100a16743a083391d5a320c2cd85970d0a1ec453687cb0d2a29a431581b1198110261c584090b2e28ea204c77d0811349e2cb8d2e9907165c4d244098b2e194453642d782ba0d3c012829b09ea102464185a50b5216c42d68d271ace167416b88e311ba356441782b91af20ce26b3c2fd05e6395a693c38b1d75320e27a8c830b121d344778b770ac60b5c692c2ef0e45320e41a898698f310cc2844be789d6145a5d9cb77057520160138029057913ce29a8a528813009413ec32b030b158c391415d804a0a6c0dc818513ce26344a6877313a60e2c1a2827d13ae05742d285a90b5e16b44ec85571cf614944e780d905e20aec16d8bad1062209c71f8e3311ee1d2a0aec7731aea274c1c5874d05360d144778831066e0ce4478894d120e26342b7815d13b210242ab82ef05e2273c73d80eb18f217644ab84a1821e04440a5819888130a6c1a2838b0e9a23bc418833711ee1e9c4788d59197639141178e42878f19144ef415d97f235641a2829b0a5e138428b84f31c8e1fac204815d034e1e443ca87d30fbe037c1788e7084fb06144f3827d0b523af213ec4f5030a06e401289e70ee6274c1c5876f13c62534483874d11e223bc47a8d5917f2224c2b1872d13b609f44e783191906255c4ea84c717ce276470b8de901d6149c1e38ec484fb0a6c1a2838b10620ce408d8117066e0bc46328cbb0572096c0d1822f17650616012829b037206144028985138a29c46928a4b07160d1417e827d0b5216c42d785ad1502374c25085571c7e28746bb8af3057620c4719427d85fa0e2c1a2893f138a261414d874d11e223bc47b8d5910621e9c1a58e3f19760ae419c833707ae06cc051827d1a4d2c3618c8be8901f138428b480585361dcc3b78805101e2c341c5834505fa0a041eb8843108220fc6ac8831167e0ae465d834b06721d343a58b97026a06cc0b085a90d921b0c4b689ad1c6e2b9a586cd671475203e5368585151520162b7880f11e223bc47b88310f4e20146d588f118be0a6c58685a50b5a28f473d85570a4a261c50480d905e60b6a586cb0d1c3a2c7e18c8d1e900b356414d8a6d12fa24dc523838b068a0bf472283d7057232ec19c8337069609f405181b3100a39c2407c56f0536203c63585a50b6216b46d9838b068a0bf4140874b07ae1b24361884310823564418834b057232ec19c8337014604d40d98b1e9b6728f473d86c519ed203e2b7829b14da25f44de8a4707160d1417e874d17761d2c5cb85a514fa39ec2ab8a1905762eb44188e3f1c65061614d84f5030a203c4c2893f151e16a46d98a4b07160d1417e874d11e223bc47b8d5910621e9c65d82b906960cdc19c83d70366045c08d827d17652f9e27485350a3217c406c8be69b6700940c2880f037234963be8651156533fe3338a5e901f13d401281b90ee61dbc40788f111de23dc6ac87a719fe34946d5c38b1b070d146e24d258ee628fc2d488351c3933fe418829b151625f449b8a4707160d1417e83d907ae0ae465d8339066e0d2c0c1827d014606cc5d9c0c30f8e1ffc3c78e130439203e0dc80250ede1dcc14d8bb3101e0e2c1a282fd05021d341eb85a50b5235744218b1718be385c06c82db1421203e0dc80250ee61dbc5d9880f147d2ece5458c43148d2dfe1c5874c961b199c51c480f8b5231aa0c2c02509ea06e42b781850e5a2c34761880e961b27144c284f505361d345dd8b970b4a16c45408549162e036470b8a1d05e60b6c15d8dd315ea20c441f8d83101f292c3be832b161912862d285ad094106160dc802507160e644078a4b0efa0614586cab30cce2e4c52f480f87161dcc3b7880f148d20d62b18c80901f199c32d8a39148612a62af8acc894339ec540418586261dcc50e4025901e06140128a6f080f165c54c4025830a203c0128d4c83fb1a8c3144025830a279440781b90e7a1e1c01282f31532217427a82ef079e0d3c14d81fd11e223bc6ac8bf916ee20c42ce859b09423ab42038338894306140dc880f0e7a1e1c4f2802505e6286c17781fd11de2ddc5d98a7f1532166c1a787410b3a23c46ac84f5138224ec14d88350a5a14d452e8acd154606ec302869d057a21643d880a71c4107f60c289e5101e06e439e8787004a0bcc54c885d0e9a0e1450d82ef069e0a6c2cd859d176629fc0fe852d0a6a297473f8acd154627044c0893b0e821a7457d86d31d5107f60c281b9101e1cf43c389e5004a0bcc50d82ef176629fc54c859d0b3621743a6839b073a1d2427a89c1130224ec1e7834f05362dfc73e8d5917f21f2457d81b7057a3a0c0fe4025953200942cb8a6e804b2a644f280251a9909fe3c88ea8830b381c407827f0602061424fc59713ad061613f83010372203c39e8787079e37dc27a8301120e263417a8d6505de0d3c14d818511e223bc6ac8b77106216743a0859b093e3ab419c8db3066d127e27a8385073a0e6c6f48d25093d06161808dab05ea3594177874d07360e741c2874909ea))) (q (ReplayFast.packedGroup 6 0x13fc38c4dcf8a66391a6cbc19f045e08720d3c907131a179c64d834f053623c44778d5916ee20c43a08d77066e0ce434b869502721e6c3da845d0f9a1fcc2bb87eb034e07045ea82bc9a230e641c589cf13a6394c2b48d10834306840e04d8b9be60af2470c53309c2146462687188f5737cc15b407985ae06e403c88e08dd704e422e445f836231f203cc65100f10d2e3bf8db880f3362c6ea8569137a24dc4be845f1ba60d3c14d86eb11c623746ac882f167e2c7415c834b066e0ce43a58b97036602f40b0825f0f7a01e43ca88071ca11bae1a7829b0e82167c2d086eb0f6a2bec45887ab0d3e2414408882f167e0cdc19c874b172e058412f8ae68f570a6c6cb8d591c920ae405e87aa9b2f20cc4788dce88bf29b422f82fd05e6291c50c85738efe365a22fca6d069e0a6c2f3857311c6356422f457394da26f449b834f1d1216d42b98a7c9bab15a46ea4d8b8ad219446c54e7f8c1e1faa6c5c34f0536179c4be8937137a37543a688f111de2ddc41887411d5a0cdc19c8d8b1ba70bf41798dd29b1704e424787b511621ec46ac834f0536241458e82b90d3e06cc05186730f2a362c724845c9bab0e641c58dd39432291c688c3131a21373e19b86710e9533b627080bd09fe33b267fc83711d12f5608d811701850b5e0dc8e5705ae279c67f8bd4968f14045a3880899ff1dc439689db0b6a33fa6e1c6070fd536a60cb85fc97ab15a43b88da917aa33fe1e889d897ab2f544e9834507160a6c3a688ef10620ce419b88f11ab2253415c8cbb0176028c117850713ae13843c687ea97ab0a6c6e18b7513b12d8627089d685af395c14d81b91b9e2d8473e8985138a2acc525838b068a0bf416b4b618efe374c5598b610aca33fa5b0cbd5143a0e641798b609ba7374c2b48dd48f871f0c2df4dd58efe36a46ea88f118be3ae472f877f17aa39926eac72b1cbe1dfc5ea8dd50d862bcc7324dd59c4e285a6e9cb730a9e29f42da8dd49b9f395c0dc8dcf1cfa2acc6e98a4a9cfb15a47334e718bfa180c25984dc9ba70bf46e94e678ee21c726e7ce57037219446e74e658cce282a72fc77f1bdb159438e4dcf8efe2acc6f68a7d0a9e1c841898dcf143137b63958aa9053637b46d34e5d8ab61c8272bc8e11ca7278c32689e49bc7173c2e58e389b871cb439589db1bc6278216bc2d71b85393e1cd86c90e952df635b8b7c9c87065c71bc31107f93876395872d1511381e01780330a1a2482700c09b013e180a6ffc03d0072146a6fbc4c30c0537b62748dd58e5a2a2a6e9c38b1b86372e6e8874c9b8b0c0417e8a4891c3194447042d79086210441f8d5910622cfc1a58cbb06720b5c19b4dc3868a37b26b6c8ed150d238632a8ab091b3156456641b991b206e447089f9139a35b46d9c65713e135b62cb89f3095235b26bccd770b3a166c3d64d7786a2359e34c87409a8308ec3a041b991b206e450188e10ede08c611889fe99db037c28c42318ca22732054c2a105b6363c054823096b3155465648e19bfe23660dc802511b227a432a8ab911c20bf4526877d156a0bbc67648e193d2399c4f4865515720d3c4708b5911d21d0454e859714e61a144e589450ac6141c28280c901a210b421a88bb00d634be0e3862a91c32a744708be78b2e29ca470c9e90caa2ae42b1834f0536117a46cc02513d206e455d88d90ede2ad46bb89e90ee629343b78ab505020d145f38bad10822384676cd1f19d92f9e4f48773149a0bf41a28cbb03620a6c15c80bb153a1dbc55a89c91312250c6978a731a8220fc6b3829b057202f471f834b17cd35064f482811a8215ac6764d2f9a5e27a26bbc65b154d35d62708c189acf39945574d4193d2272c1ef88e102fe044c68f80369a5f142c2198ced8cce29825f3c4fd17ce18543e24be78b2a13f43d887c5172b184c3ca48d9804a383a42dc44117cd16ae3e8878f08823a1a24fc0a101c110262a58506804b0a6c0dc802502ba25c449589b113ba102454d834f093e1df4520838b05fa16ac533885b0e9a2e5c3a586d511b2238c46e88e91ab220bc3d38e3f06720f640b08dca91b326c417e834f12e21d043428dd511da2c746f98a9290b70bf41a7829b11e223bc47b8d5910621e9c71f833907b216342cf815510b516ae17e838b069e13d45ca84f505fa0e2c1a789b112560a6c3a688f111de35645bb82b9163a0d2c74480bb036615bc46c449f82ba06e401284091536277454b849f0b56326c533834f136224ac14d88f111de35645bb88310e820ce419b8ead0b1a167c2d086850d2a1e6c3da8a9319831f84403862b03620af405e84fd023a1fac03a8b3d834e393a2d5cb3d0b5613d41a78b95972a15bc6ae8573853615cc66183390176397230ccd59057116ae27a834f136224ac4b8829b0e9a23c44778b7710621d047568339066e1a5c09c845d0f5a046c2bb87eb034e183c3c7449f837200940ae84090f122a5c1cc8a130626057401289dd1a3e199c52a440993ba26c44b8829b065e1dcc3b78a41152e0e2c1a282fd19da210c420883f1ab220c459f834b19760ce419b874d05af2e5c3a581b302c2097c57386c31d6505760ae82d7093e0b5c0ae834f004a0a6c0dc85ab0b1210244f1877d13a633043a68bbb0b4a276458b80d90c32273c17882db15ea17ac41f83d899831df44e984f51b862cf617781848813) (q (ReplayFast.packedGroup 6 0x15342394b1b84ea07ba452ce9900260044007812e80c71ddc5df40619222018448a8063163625140098011001e22f44618ef1114a0bd45b380a9125a065c017802d1c0e209c46b8ec511a2154408983271112395c019802d1dae302a762c5330e313a661938ed49c0f065c008800f00263bc445282f507320a84017802d05b603640848eeb064e3b12054c399120623ec011853d0e3223344658831167e2bd45dd8eed0e962e5c0544b678022003c0098ef1114a0bd44a28399054200bc01688c9198224b40ae83271c0e0b6c06c810f0a5a152c38c8b671249381e41388d70e3214b46664cc1801e004c00888c90aba381a58dc00f0022004c03188c30ee62506195871e8eb7181462947598ad20cac4a04063922a1d6448880610eb6018c486475b8bce25141cc82a1120623ec00980110046003c1a7875b12be22f458d8cc1057220446ac8b3f15ea20bc471874b12d62e5c16d8d4706723ab43a081650f72123c09c87ac998314b40098011001e13fc5b9cccd11912c6e1a783990542240c47d802310361c6446688cb16ee2eb44188b3f1d5a1d2c4b58b971d320d342478e3308b9257e2b48b72928300bc0168cc08eb700bc01682ef05ea24f42b48cc08eb33b7c496408d86522fa2031c02f00620232030c0630eb6018220fc40508f90186007801100261ca43ac88bd083e00bc0188061121a023618e82c880c31ccc0098011001e1ca446189410e6a018402f872905560e0c00780110026018c3ac88bd0ba217342e9808d12be065c77583ff123a0a2477a47598e662c6c007801300222504461406380c6004c008800f0eb23bde39488c28eb33b7c49687590eba0ecc1da808d0022003c0098b1b117a065c0098011001e17f42ff856709a2247477ac66300412c6e1958b1a8eb3004400780130ece1dac3a9c12f1179107e3b5812f8c9a0082031c0130022003c39487331186018c4a040ff9caa22f2031c73300be003c39a812f0eb21d4c20f83b50112018c0c780ff02f91be62ae8ccc81ff17fc2fe856701fe137437c8400883f107c36f826d04ea004c0078011004200b4018820b0ca22222779c7c51195107e04686dd097a12d40098011001e0084019802d00260044007864f083d3bc6017803106e60b2a777c645126139161c48e449ddb0e746a14eeb805e00b40cb8567021504f61ee813d07ad3ba60a18ee7827e0f62363c6c70b5e1d22772c34f10353b8e0f483ad05d53b861cf8d470e953b7e0098011001e165c65f88c89dbb05fc06c802f005a14b40854edb871e0b6276cc64712613b5601680311da93b5e26c8472995f00bc0168113021e05fc06c8cae9dab0a441084baf8efe2eba305c05f005e00b4089810f01d20662304c6090c161e3a769c32d0e413b4632780209d9f192c4444ecd8ad21c72765c113021e05ac0cc441f88da229a20ec41f083a2bda764c28111113b1e3e288dc9d8b302c4444ec382de06621bcc3790e86092c1624ec18a8a141a355c6ab0d5201aa75fc3251d7b034c1634ebb888e11245744eb986f20dec0354eb385b63abe41387129d1f19444f44e8b8fd6238c3a04e8989b211c2741c40f08b139be27487ea9ca71afc3814e518692236a0d1c25b0346086a655c38f053232ac5774e438e1e0ada023c489008d23064d98017002a2302714c35d0d3a1d02701c60b053a21626f5c30d05c9059e01e8afb094e059c5734bd385b6098416e44a38efa2f5a220c04908dd076e2178df8806f076c0d381b9088200dc197873d06fe1e041cc8385094624f44e18a1b0ace15740cb831112ae29bc200824705120e0c0a7810901ce038c2c68a8d100a13442e28820900b005c00c8040894714b41a7839b073a0a6c6f588cd175a2014251858d0ace19a44d089611cdd128e2b3855d1c5100de0d381b9065e076c39e844106fe1e047008399070a128c01b8a1a8947069c0dc832f03b61cf4220837f0f020e641c284a312ae19a45e98a0a89470cbc39e84a306fd33060cb811297a70c440cb84010226091c0a783828cef16dc36945ab8b962f42220c38b07320e140d381b90caa29243c08440894706e40d3878109b222da220ce4314350b5e2688bd284ff149c25d8bd083b7069c0dc81db04c715a459041db87160e640d3829b037233042968e030686076c4c289c5127e28745258ab7060237ac46688cb175a2fcc15b82b9036602ec16b8a71017a159c2a881970622255c52f8a810212138406c8e470a3616ec220827e83b70a6c13181db14de1cb43958a8d1556138c2a884a314fd076e14d854503b61cb453f8a8d09d2128e2da8da684c71dd41a1852d07160e641ce829b060237ac131865f119a232c5d68bf316720adc15c81b31ca2128c05e8677148625d449889b5136e2d342b38551032e121c26b8a5714f217fc3d685a50b55394632f86770aba29a233bc34306020a6c2968deb119a2eb433b82b69c07394470142d78ab20b5a728c38b07320e1432a8e51149133061c58399070a069c0dc8655127a270c55b8a490eea39446608b4c9ca3286c3ba8e42806f065c1888401048e0e0c0a786030226136401b4d1189ae180a660c4d7116d0b5e3348a5e834f06e416b807913c634440d38c9b120e26341a7829b11e223bc6ac8b7710621d046bb8337067216342cf85a10d0a1a543cd87b51982277a6eac2b91ba7) (ReplayFast.packedGroup 6 0x244606c838505cd24361c98afc921316d43a64903920622f2412c8250041240e4b78ed891f7138428d482592de3bba3d2c60f0c221e5237cc15902b61d32320c665111115b61888d0a84ab03ac2a88ba8846b09cc0f541a587ae03ee3a0806196ee210202fc309059100c61308030806706940ce82b6806309541eb402f854a139c42c402d81422bda011c023121a00bc018802d127a0c94164402d805e00c4011890d0592195419089088047018448c8911005e00b40098011001e0bc414c80fb128a0e3c011803305b60364085817f0df223dc3d38c270ada21fa019c05f124a00cc49680fb128a018448c891118be23c4600402380be2494019892d01f625142d68061123224441c7829905e2240c47d802f005a008c29682350c82112c49e85630ad6248448e84e1122a207c4128c5f175a212442188f11dd2391c76a859501fe1d3c06c80dd15f60424573817f0f49245600780130022244414c805f124a00cc4968061123208d4320844b127a158c49080fb128a161443e838f05e200bc01682db01b204240bf86f911ee1e9c613873b10fd1be603080331222017c492891901f62514600892c8c83018448c891101f62514019892d00be24944658b3f180115b60098011001e1cbc39d88c3197e3bd211ac56d046a24722b6c52d00be2494019892d01f625142d68061123224441c7829905e2004c008800f0ad6158445e89210e3213844658b3f15ea2fcc3a782d90c82145a11ac05f0066116c32b8909065a32fc2b6415d86a6377a07fc353056e02a611a83d680bf00cc49680611232244417880130022003c657892100be14b42ab88bd0e32235c3d380ff122a0e1c1a280a9184e25140bf86f881ff24440098011001e017c2ab88bd0a5a018448c8caf12420bc438c873502ba251202fc061006603fc074805f005e00b40858ec30a49182e2a5850881ff004c008800f01fe32bc464415d91962cfc030891912220e3c019892d0a1e35143a58b9700c2246448882f111962bd414c8d47119a2eb41c78033125a240c47d80231b1e2b9c05e8e2b06a60ae207fc0611232244407d8945071e00cc496829905e2240c47d80130022008c00780ff0a5a155c45e87191196235c59f8af50f4e35143a6874b172e17ac6a383d915ce0d4c71540ff801e004400980611232244407d8945071e00cc496805f03320a64178802f005a042c06c82db18be209c47888d70e9603fc03080330c1624b44a282ab00260044007832d02ba21fc3658739116933061c38eb2995f152c6664b738fe2070237cc03312220a64030891905e200bc01680130022003c5b982db01b2042c2968557117a1c6446b87a70df12dce4968919002600440078c5f104e210c46b83d7195e22f438c852d0a7a2dca657c919002600440078557198e182c010832d1d911be6030891912220bc41ec83d7053200bc01680130022003c06c8edd0216155c45e871911962bd476b82d881f700cc49680130022003c3948cbf1186165c4904033998225140198061123224440098011001e0e1c39a887e8067244414c806112320bc40078011002600cc46183570df223442a88caf198225142e68efb01b203ec16d881f104e2eb446b8ccd0bfa24843b28dd511793bee2a880130022003c5ae8ba91deb24842c6887c9983018448c800f0022004c01988c306ae1be4468855112220a64178890311f600bc016838f19820b6c06c810b02fe0f64421883f1ab22cfc15c874b172e302c0508d8e99830d5c48188fb0046207c62f8b77175a210c4788aef056e3bb41ec874d0e962e5c11d848f027e09640ad8afc80671ca44a2800f0026004437c88d100661694030891912220e3c2a8829905e200bc0168bff11e223dc62f87a705b60b6406c810b02fe3b5c1ee4033801e004c00880330ee21dd43a9403380c224644888729128a0e3c660800f0026004437c88d10aa20a641788ef501b20b6c41388d70e3a22f477c864d0066229a77cc53f0e313bd6007801300221be446888a58aa2149237cc6f90ad2229474c89449de315a474cc7650e3907ce1ab838f05320bc447888f71ab2317c3d382b705b207cc77648a58df2018448c8911071e004c008800f0a1e15a474c832d11120a641788b07114a207c5d682b7037625bc4984eed86ae0f5a37cc0130022003c45e86f90ace3bb23d1c29905e20e3406e82da836f06dc3d14eed8ca6247276bc27b03b200b401881f7041624225cdc71917360f6276ac5bb0886145a37cc0130022003c45e86f9124214cc488806112320bc4017802d0e32232c46b8af50f4e3b547768ed702153bb603089191222004c008800f02fe1d64613c2f1070e309a775c6c30e953b56030891912220bc437c89210a661c6446b87a711962bd4017802d0026004400788c306ae3b5c085817f1daa0f6276bc9110532018448c82f10026004400780d905b63b561c3838f10fe1cd44a24e99805e00b4007810f0226395e0b580f29c0f1d345cb87c2927305fc2fe48a5802600440078357068a230c3acc72f10fd00ce019893880c30184007801100261d6439788c28eb300440078013114a24f43ac88c90ac633323acc8a5127a1d642cb892c9acf1df439348a58026004400788a50caa2222626c6cf0f71302e1d082db02ca1d325dfc35d1acd2d9e38c8c4d0a3500ce019802d09b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4c30b805b0c9619244c789a3062e30dc5b681d70ad62d0a5e6c52f1cd1264e4788bf91c8d1e4e3c989018c96263a3c9c997013e027404c807d0c8a26fc4c986bf0c8e270c38487050ede1a144e38901071e1e4c4718aee96db027404c82110356083a4ddc211041e06ac0eb499b8b522ffa4c9cc23132e0e3c3a58997071e027404c807d11e21e4c480c9930646084410781c303dd1e4e62f809d01323ac40ec832d041d023e60e89a71e3e023c4d18c7713861dec65a8c68811f31fc4e18c1d134e023c5e689aa811f30744d389bb1336023c14d899301a63b02047cc7f13863c2c4dd899b1e3e30744d3809f013615742fd85a5011e23c45bf89cb0ed23232047cc1d134e157404789971e1631fc4e18b6d183e271c4dd899b0692026c04c8d59196e044c3348315131d023e7858c7f13862db460f89c71376266c1a48c1d134e026c04c83870542023c69888431ab2317c3d082db0e3203642968cb70215023e4dd899b05423c2c1c38c7f13862db460f89c70692179c04789010f2626ac29c881b0e3208dc46688310672123c09c879b0fd22e6c0aa8186996f02ec15c80d313251e4e4dd899b05423c2c1c38c7f13862db460f89c7079e3c7c60e89a7013e026c047807d00f6240403f850f0a8a3c842fd89cb0f0a16942e1896b05761b9c4d788f116ee20c462f8ead1a5619a42c885930f260a0a63fc9bb13363c2c78f876513960e2c04d809f183a269c2ad85fb0b4a1dec4df874d11ee1e9c65b8dbb131e360c63f89929b7730744d3855b179532de4dd899b1e163c7c3b289cb0716026c04f8c1d134e156c2fd85a5183e271c3a688f11ab201fc03d850701760d2403e8997054231fc6dd8e9498ef30744d38c77193226aa63bcc1d134e2f362ae8f0c93773c7c4dd89cb0ed21d947004b6d983a269c04d809905de0bfc4c9855d18ed26ee60e89a70ca6270c2ad8d25183a269c32989c30ab63c7c3bd89bf196e026c04f8c1d134e194c4e1855b0bf6169460f89c7179a3c2c03e807b00fe330c05d874911e223bc6ac8b771376265c5b68c9f1d292db660e89a701a6330a4ddcc1d134e3c7c3bd89bf0ab6307c4e3873913761a245778b6c993f0d5c62cc29905712f365e689bb1e3e31644e587690d8226fa62ccc9f179b1afc62c8f1f0ef6270c04f809d0cba2f3264bc4e90b6a306262ccf1f137e31644e58765192d3c2e78f899f0efe1e04700cc8d1385321e3a681630a31307660e8c87133e307c4e3807d00f601fc700877f1e16270a643cf230ace268c6438c209e47321c4e18c1f138e01f403d807f1e173c2c2c689ae990f026c2b48c1f138e13d464389cb013e17ec2d28bf100fa01ec03f8e9500b20c641968997131e07cc5ff40598136026402c8113022202cc06b4c87990e3c7a790c09f013626ac2e685fa9e3f380460ec569183a270a78ec39f0e9539de2558e76971b2fcc59f8b8c9e371b543a54f1991e21d2278bc4370c5132ce1a48740983f307c3b88f171385307e6598c1f138532ce7008565134632cc4d18c4119613c5e3ba8c7a9e17027c04d85fb0b863c2a78ac0c702113c4e11b83d698d331a44df4c51988231444db4f1189d236444844f0f8226044405980f29e1b143c785c09f013201fc3298e8313453c2606985069d0711c474184729e0f0a443814f05862e1c7a498c93105d13bfe16482c5029e3bfa781c2c506d30da41b5806a9e030b24162862b0c5a053c24d8eff849a01aa77ec5490a09361e2778d869df705140964ef58b061cec0b4814502553bbe3a18ee98a16189c1654edf89b215642fc4edd932e005c00a801911893b663bb8ed785221c2a767c5eb0bd22e6a764c74b172e1be412c8ae69d8713643c086029d73015c459869e9d671874721475b85321d6a758c29905e20b6271cc9f10c9e27fa6f1c6c113f9377e7588a269bab0d0c1ef400f801e3ae266bc00f1bc52016007880496fb003c5be46ab801e1aaa666c00f1c71020e007808292c7003c4b14081801e0202020c00f0081021600780848087003c0214cc7801e335a022c00f00891ac600786b0974f003c5d34b4d801e2d3258ac00f162901ae007806a997f16d43a44caf885e1d4e2b085048cb314d460c46418926120a1bcc247052d0906120822483ab07541bc87730ea50de60ea80210c82003c65781d506e6020c1bc8295058a2dec0e78659117932be0078043008232fc174800f198e02040418cae997f0754320802087cf0dcc1f38cbe998f0754010837307f6190618f831b0c8222f2657c7290e5e0f320eac31d001e1ddc1b98081008601040418caf05220a3c3a186ad03aa0b12657c77706e61cbc65783fa997f052c1634caf8e520ba41e64ca78636329a32cc0210cb22252253c51b094e146257bc17f0bfd25be007804300820a6414d88c5077621fa4a2c30f05d524c611a82e6922b15946b348258b6a31221a9c6f30bfd008e1a981bd057d004e222801189d2169c28b400f92de24c40098011001e008c4128945062e24524a2c96f1262004c008800f1d9d24f62dd86d2925b063c200490389d2240a492c6cb0e95248613d8704923309ec1eb49158c8e22f2481c5b50a31209600780110026240c48a892d0022003c00989190ef6209248ec5650e4d246648a8b191259245638f800f0022004c76f88c30ede004c00780111049) (q (ReplayFast.packedGroup 6 0x1ac21a85049eb3019c0a584dd0bf50a5612282949eaf15742834f5592ae04427a9c6db050e1c127a8c4e118a531363688c4c9e9f033c163436f86e20dbc035463f81a201aa016c38f0c7e183c0164eb786ae210c47188f11dda0f6457782371d9204fc75b4f4d98be1fac3078c8e976b0f5c5da82b69e97157c5e54f498abe32e2016c35705e20a643a588f111de23dc6ac8c5f16ee1e9c16c82db15de03fc15c80330282123c0164f47831a0f04073817c9e8b070c1624ddf941e377c4ec4f43839218aa111c223002d3d060bf879286c70d941b1806a9e7f11dc57e4f3d8cba2942789c607185a1a2c4544239847a3c4a054c23901513cee5a08c929dff191c32a89de80b3016477f4f0380b23c0a780c0591e01003e02c800e99af016466b4b7d80b22df2355c0590d55005e02c8016802b016400a401980b20062358c0590d612e9e02c8ba6969b01645a64b1580b22c52035c05900d53ce62708ef31d893cde27284e715d5315e18a8c569e6b053475e4f338ace3c22798c24903ad34de18a8de895ff016400c8afe917b016445e85dd0bb6005245ec0590bba176c00b8d3711793cbe02c81cf170618b424d8efe9e5b2ad41c78a469e5707745094f298ef62da21b4c05906d101860308cb28de3155429143538de20d4a711c0590032388a793c059001e1ab45e74f25871e1d3a791c65513a13c8602c8017002a006443f4f1f8f921f4a78ac5ad1921359e1948d6699bb071466e46fb8bfa1bec2fd4f0d8cba27c2771c4510a453aee0248f0e9d3b0a446824e9b8f023c1a734c64713f5378e0cb86009b7705ec2ff4d9580b21c0426b8b4d0e85360e0c68600999b0cb42344cb58542216415d4cab895e3a7263fc8ef15e531ee1cc82a105c131be0dc89ec98db07a460a4c5d99261ba46594c41873230d642c8c2f91de1d42610c4bb00f530765e68a0482c716f43a681630a3d2f3636589fc976f32cc3748b7e9397272c4fd4b3d93da0a844f54b3785e230ba592ca310c8a28b257cc2f105fa273a4e5c64513fd201602c80151009271e6f189fe9387378474d8a66937f26cc55089b78c9e295a4d9c6450c92296a4d5c0e90a49269e0bf8ce6934706640a58049021d267e270852f18a61c4c2248447104e323a4cbc8c71549263e3248a5e918f1914559487580b2005c00c801511851b8e32589e68dc3116435ec46f08e2125c21d440580920842120c27500b903c6078852480bb016402e4037855600da03cc1f100f105763a2815c804b0aac01241ad8dc2022c371403783e200da03cc74500f1069e01e8eba82bb0aac0d340258e8a009204fc2f11955027617e815c81370c3c7714047880a011a04cc2331679023e0d6824080ff11bc258847280fb016400b80150032231a03dc059176d017600b8ccc80b729c455d8bcd1501016602e807f00fa01ec02d8e9500b2023c17f8098811f016404c8c7f138e017403f807d00f6016c74a808f136602744d38f211356026c22540998132270a04ec08f1366017463f809f138d016663f89c700ba01fc03e807b00b63a544cb82f100b2270c35e852d01391af602c86bd136e30844d18b37132e017463f89c700fe01f403d805b1d2a0bc44e1808f1366269c04fc53d013b1c6404dc8cb167e272a02ccc7f138e016c61089a30d7a26dc65a8c41137e15ac02c832d18d902666108b1f1345017602e89c3133e0cac02e89c31842347c4d1405d80ba2be44d3405d933e30744e38c7b013e02746ca8e6880b72c9478f89c3186a263c02d8303133d016e35e89b700ba072402d405d813230844d186bd136e21d421486bd136e017431440999e3e270c5928c35131e0bec4cb82ef013602640718f1480bb016c78f89c30d7a3c344db405b964a0bbc35e89b700b60174162862b06e636546dd86ba986b2c9417786bd136e027404c8c6e964b317461a899f164a360a62ec9c30d7a26dc7918b8318b93c8e6ca8c7a9e4330844d186bd1bf626da645c2a1075531161cc8d56986b30d462288f10f423c7c6454c4598fe271c4e5c08f13661ca462289ca9e3f30844d18c67864a347a61acc2113461af44db808f136630d44e18cb5134e14bc4d5832518cd3c360e78d95131e19944df4f0b861a347a658c35718eb0bc463a4c219842271c04789b300f601f403f8589135e194c4e18cb11b2a3c2c3b1809d013e1c1439b86e498431af44db8cb118823082785c09f013a1c2a734c7770e15380615b82bf053e030a6ddc6bd136e1a9c6c14db981d60c2c1744d958d7a26dc3568d8398fe271a3ddc53d0f7531fe63f8c1d134d31fe63f8af9196e270a369c5af0da5328e0698c9986420b2257ccc9915f215846514d2b869e1d02684c1cf06360b1265bc56318a131fe63f898e991b0e3c7584c7f8d7a26dc32a8657138632d44d14c778efa3652634c7671b7131461968722987703ac5e04c378ac2141a61ac08f136614b429e8f09134d0b960f382e49857006c06b4c23870e30ea3c9c3210ac2034c23446d787b20f7c12b82828d7b19144df86bd18461e4c62889ca8d7b19144df87931396308c3b187931396185c04f809d0e121b5c35e4c1f85320b72480c3b118291e4e6118c351202269c3c9899f18561df45b48d0892031e4c4cf8c1d138e1dcc480871e983b023c2cb89b292030ca44804b6d846e08f41ef47939846) (ReplayFast.packedGroup 6 0x43a61a7829b066d439e2de8750a1cb1d343a486c51e59438e5a090e1a03a1d2a85cd0b91571437e52f8a4f0b2e295286ec29913e2195c4e650db98be3ac286cca5f088a2a0286bc6dd0e0d435618e8f4e95ff005457f50d38aa20e5a85dc0d30a1542d685d853d2169434652483571401433e4c38e60a19b304c83d50cb8ca22772864c9d703ba2832863c68b1485431602280410a51430e51189d51416336c51c50c19426165c506509ba1362a52856c7490d9642b285fc291061e0fe285eca6f09c229fa85dca4f0a82299a249cb3f17e641f45308a831cc6124c60c501fa03e28b283ed07d0e9142e650d838f149142de5218bff142942d629f8a5495a72b4c859c2f905f6274a858c539147942be25984bf0e0d42b65228bff142d258e663896284f3079413c50ab8d962782854d01d0e91408636f876b2041429e50b838f1489429611081ae9d273a4c4f450a394b22aa478a8a9491531a244548d3a9e5b3cb450c50a1a11a29b284fc3571a754276521868b1489426e2cb8a6aa13328b432589d092cf022c4b35097a1222aea84ac15d13f5424e6308eb085c3318417048db939a27bc46d89eaa12328dc55a89e9149a394450f4dd993be290c7288a148a773764528853b14c5423e8298a80a11b2acc845c597152d42263628c9299b7077466d4d53a00a354c4f650879ba2324a842cb7f1c9a1d22841ca2b204a2902840ca23071628e283fc55d1e1141f63a686cb204541ee02e880505d540c625d845492f725ec8188a2ea0f328c40ae89fea0ef28bc0ae89fc816f02dc0204e619cc228da83aca3520e728ac2cb8a24a0e30e3c5104f8b9f162ae27f1ca37157629347f18cb29cc7398c5395031989228c280ad03119264054515506f871e3b3a836c0d10a0d41ae0688f56928b01040218944a0d328ac2d68a26a0cf281417f8a4ca0cb01f47908b7f1175418e18482c4a0c3091c1c1505f94763dfe7bf8a4aa0bb0cdc82dc15f0239416619e833904ba08726a9c357144105260a48d529bbf289c5078a3d070e377a82bc2a118a541565318a670cb2293a829ca7720a3165c53141bf9ebe06fa827ca47070e2862825d04b141941361508a1a834f036c0d340b381660102825c387147541265168af31429411e50c89ff05ea0ae2822c6951a55410e3238aa4a083072c162503f942a191450c503d8c8a291a81dca21071e281a81cc18f1d8540de1a7833ca06b149c0598cc6a067038c0205031949a28f461e8a40a05f2a0460c8a5e967b331459e502d94f62a548118bbaa057288c2a08a2a9caf28d41cc8a1c91f3044c47c8e57021d40a6516838b1485409e51a838b149540963658c92a04728bc1c58a44a0430a24383501f870e290a80ec6c50d962aa280dca1505ea27ea725ce4b14f140660bb8804a02f285c3448a18a02b30f4513501394a2193c53e501194e21384540500f94d62494539500d86160b12805c9eb179a2bca801c089200540265128a7302ba27ca803c30b059140161a7834913dd3d8613b8f60a007022c1e65001946a28745258ab311b6279a7ffc2a11e713ff61b482ca9f233e4455a4fb794662aac55b8ab11f6e28027fdc65314c13f967d384e11fc93fe62cb8a6b1a7629b2747ce8f15693fde118815d1feb27447f9c65114613d9e14d8f669f6328cc55c8fb113c93f9e29c8533149d124e7f38a72886f124c20884369fe32adc3268ab29fdf1b145184fed9466280414d83389fd728d455d815d14053fa6513815d13e93f9e530853115053f963448a7a9fc72abc3448ab49fc3288c32b89d09fbf293c3278a6c9fbb28e43278a469fb70a6c1a283389fb318346c889249faf183479c4fd5837228da59dcb3b12253f4e4928a449fa31b2c3a84485890a10440424fcd9f9a160a7e7ca1f05ea28127e6c12b0a0d3f2e3658aac9f930c841634fc7802a008256ac8ef0e9914ee29d8a76958b2b1450d82f114912b165628ad49f8b11147a8412b816a04aa7e1c9530e813f063248a609f7f296429f8a6a9f7b290c1ab89fa9b7b36f45534fbb95623ee63278a5c9f6f1a246954fb594d23ece32589d69f6301e45004faf8f021c1a095c14702553eb60dc8a349f572b2c52e8a7f0a6a2a625ecc29b17b13ea608781110296035a7d3ca6d09c229f27d2c60d14d53cae79589dc9f470dbc7d0c30705893e7e51384e114493e767c38a689f370c7475e4f4586463d127ccca5f1f2f193c5594f958dc62a927c9cabb150216b454d4f899f1229e27c8c645154d3e3e55a8a7d0b5a2a5a5f3cbe715393e36530864f15692f6e3028bda9f1729fc2d68a98957f2afc5514f898b5a2a4a7c3c59715253e1619082c49f072bbc7c0ca3b1eff165c5204f7d88ce125c21b4de380ce01a41c143978f02378a1cac395072e2b9a7bdc1cf06360b3245dc017117534463c08d109ef3125c3014f77850a3dd61d6840096a3142c28280bb0a5a2d4415c4491884a11b424884149e9f01ac1b78f4e9ee7125c26e4bef89b22fba7b8c4e90b4e14dc28b4f6f85521f12589c1c516253db62a58f089ed7072c1664f6981a6182a6dac1171b693d9e1a78d2b19fe0ce2452c0eb11493b8e2a38ee29ecb07a41764207850a081a7b1c0e705d53d8613587069177005400c88ba9ebf1fc43d84f5d8d621c12468c019002a005c4684297841e083412282969eb7))) (q (ReplayFast.packedGroup 6 0x35d428d879b0b7a1f5c06f44938a76299c5318a3b14e6293c1a4838b0b5a45c45fe849311de1c4446e88310b3a166c7568dda9ae71cdc6b9859714ee284c27082a1209d430e5c189d8a12b1ccc83a856f03720cb43918fb30b2e29dc88d84e10e6e413e54e9171152a412e1d588ee9f6740145338a63147629cc4f9838b0b5a16742cd8ddb17762edc11988ef106243a26b9ca6714c628ec53985ad1ae62edc08a86850b0610dc3144ec78c1a3b1a72fca550c9e2a5a6eccc5f0fd618348ab4c0998ce41d439988c703712c6632889d0931f45d4463c32d1a3d1a5e2b58cb884271a5c5528213118e2a944c7856522951a5e109869716ea1ccc58c8b251812290c553917d18ba1cdc4a94c098d2e084c2a7852501b22c6460487651f66191455a893712fa26f45238a19209e37645f889fe9bb30a84178919499a3192c4f14c098d2e334410946979632084c34b8c091542397c4db4c09963226cc1098e5f0d2f2c641098c0920962a8453c86970aca26da34bc4e1145a290c1a48b19154226d449782130ade37643b28aa722fa40a43a58c5d11e223bc34b86990b4220c43cd87b50fc2201c8468fb31429423662f82a119f21fac19b8d6b0132078463d4dd996322a846ec8726a0972c64592904b163226ca825c2130aca32041098565163231448254fb38e460c5c1869094981f303c53e4c099a1a2c6658c832b04261dec6048cd18a9e1c72604cb1919a20b3c47e82130ef61c7458c8cd1062e084c2b28c0899a3084c58c8fb30ad20cb48a58cd09f67084c58c908d1f660cb48a5917314a13ece3028fb309c20c941968b3d10b2207c8a586492185452e3bd84d90bf142362b482129633084c3bd8b188dd73ab43758338a003292c51a8345065a0c64800504b8c0a452a6ecc32d063237627d9ca69065a3eca109c73304251b8e1508eaf19b5084e1098997211a084e10986e31456462c19191868dc7084c8258aa50dc60cb47d646e386461b8a8cbca431f03192c4e94c118fd63ada109c21318223e028caceb72327317c59b46198c323ada608c50f15261c8c3248c109f03084c54e8a9b165a1cdc8b886e91f01084e5f48213165a412c51a8a71154a2aec5408f931496280c302919189c245be5bf8b239b0a23ba109cbe904250cee4c78aa484272cb42b7904b146a24fc4c289c514e22a9455d8a811f26292c81386050a5e13845bf88f111de2fe43f588310b2a016c28b82a1054e0aa42cc80d9088e112450e87fd16461e5c3ca82730fc21ec41e48d6b068e054c19d82130f79412e59685970e6e45ba6edc91f134a1eb43ed8a731476423c2d68b7f11de20c44788bf9071614b42b5908f21be415422287111bb614726b9c597218229cc51d904b054230041a48d72965b0cac596518f8aae31428c6c9e91b7e273a8c5c32d03714626530866113d144b65118a51223244b21e9c77307a5461e549864b13b9319617b8c64976b0a045da5185900a00547d451838c92288a84ad181164a42546de5181a0f22ad284ac645212945fe55986c5157545f655086c5154d37666ec8a2ca2f740743608aae9ca327745098e51148145e68ba8a249f8f005c7e351778c9e29828a5c645229544f600a913ca297278c50c914b148e207c66d517594da275c5068e51147542367ce8d130c8a423247cc0d3064a158c47c51738cc227625fec44517f92d865b089d8a2e340b43659014a2df29c451d8a2514d629a453991690d163172564cac9150545b652c86cb14c145ae4948aa6a2d329ac3658a72a2cf297c8b2c65713cd458e527865713ad4586122824907fd457e2998a6ca2bb0bcc500515b87660ed457f4e419c8229fa8acca471432336c4f15157948a285c66d89e080bf073c02f5155948a0be450b51539d2a01f46128f20a2a301f41c38edca29f194c511514d832617ea4bbc60d12ed05b60b681770221452e7d391431431452614583f8a28f1b7c1d9875ca19328948648d571419451666d8a1aa2870a8442c51418dbe2012482c301120944fe5388533150144f600b8019112944ee84d8aaca273289c5118f9f18310f0e044808b0dba0f0c3ae4f81a0ea3e7484d868b19663e0289bc1950bfd44d61938400a26740143a04b9d823a2e74141513181ca0102897c157030d30fe61f8924a25b13846cccd851b3144ae2b38321019e064c2345129839601aa103c1e5040d449e17a8c28a1132acc5259089146944960a5814d058d1ebe1b383a70f5d448e05380c2a2431ddc3a1840303222e9a784c5611e113dbe70f8f6f0f1d445e00382a7033e0cdc19e8389023938ee0bd8e3a8d6b0a6c3e243758d6a0dd43a148c1803223024a7c7ff034525161c2838b0732292488b8a1a85cb0c3c172894f1289447e1a282ff07ad4476513829b13e9446e515829b13f1446652885ad14a9445e5a6830f00c544564f68b7f13dd444e1938197080544460a685fea21f3adc486c39112194436049809507b9442e0dc8a2c9c47005471151098d3a0d643a051078b5e16c4573859d15f5441612a8a089dcf235c3d3835b1dcd24362d0890ca2071e040cb8beea2031dd43a150ff89b215342fc50fd83461a0287dc44f008943e6511853f144943de3658a2ea1eb28946498a3aa1e721c447950f18b42167c3d642cd819e0b32877c4f7075543b64f882f5141543ae4f982f51419) (q (ReplayFast.packedGroup 6 0x15ac1969166a0e72c1475a4e518ede332a582d073160a1cf42d291ab211e0a6c39e84e10b2e216454b886f1aea437c58f8d1f065a39428d5cb05131d3ece24c84de931f29b46a78b1f131d2c1639e8b0520e92c0614d84e10b2e2c046294b058e7a169415591ab211e06e41968fb3160a1c8a7d9c73d055615bc7d98722a35716943b18cb92356414c582c52d053613842cb8c53088a2c128d5c71f1b420cb48b151a7813e2154396809f234e2ada8d4c28b039a10128d3c737013e29bc519829b14fe13843f588f10f8a23744c089c112762aac3998ab9069e1d042d08925127a1a4c3488db0a34b21c43e043f187e21c2a8d1c4d92343159c2fc44c18ace1364260519987123f6a42ac60d10a92f1626a8bc4a327062c200518d8d8a36624a4ca990b2e25221afc6d106bd45ee2f38024a28f1b9c8bd4e33895638ca80ac745202900b601d802c9d93025476447af850a1eba5fec53517f900de3a2803697f711245fd4079855601e26cac7811b2935d62988d74a06f0a6c81b4f478ba63d1a7bbc30f1eed433e2e688a4802714d40094efb865e433a1bac77706e931b63b59146958b0eb4636448985562b1220fc489083d19060b48efa882310443204405864e10128c4c093012a0f7a896c64d146143263a4863d1e7141de3238a42a09f191c5534ff58b5a345273dc925205926de0519058813f1cb404f49b3936626da6f3c38b1926379c7ed4b3797b621624d3cc5f167a28ec4f98a0d1cf6193c59b8c27149e03644d34e7b947627cc57c90c896eb4624553448d8e16120426d421385721ad4408409f842612342a7873316ea1c7439185250ef60bbc06c809f061a0c8c39b9097203a3fd467b88f118be36fc8c68d1b8ca2286204fc2131cf6084c246854f0a4a036438e877b0e462dd43998737167a0bbc19690971fd6460483b8d1b0d1228844f6809f140d346e80e912d19ee413c62e88f12326405a246c48d1a360c7c194873323321c743be918103722c628ccc48d1a36084c3998329063e154c8cc519f8cae297a8ccc1b91fc144b64c38a091fa631846df4d1b9a360c942464d1b9a3644b48cc4d1b9a3646661e88212a25b1ccc3c44d1b8ec6123419681b920e910563148d1b0829428e32889d49e2b3c040e78211041a0a140f74e5f943a336c4f347d79426336c4ee448d97d2084a189c2190919084e109895f0626084c18f8b6b0fae397c5388a9b15022acc55d8f930a5e13846488d1f14bd397e847821306261f5c46f8f15163e165c72f4f1584260c4c3eb88df1e2a418e2cb8a2a9e2b084c18987d711be3c5484584e10d8a4664477859714260a841d58e8091bf0c7c46f43e587ca3fe60e79062986313b46184f0183923c027fbc65113ad3c561098313063e2dac5f3431384263fdc251831317ae1c8c3b3877f0a5a3c545388a8115662aec7c984e1192235ca78ac2131fee2f5c3bf908f04263fdc5eb876706261c8c296877f09462c7c7fc89f313f228144ff89f109c23c527fcc2131fee2f5c3bf876709462c7c18987230a5a3fe473c8ff90e6e138480e90a321421834327912c9ff328941a78a6714e629b42d686c50e9223bc5bb87371ff13fde109895f1fed466e1cc8fd8923b0ca448e4ff7967a084c7fb8a71150213843eb8ab323362aec7c98da7233b1cdc556519b8ece2dec8cac65113cd3fde3eb91950e6e3fda846c6c507321d2c477883116ee23c41a785a10b3e4232666c56b19993fde59e8ff7211e466c5338a7313e629b45359169187a0d3c3748d3aa337138473c901d233223bc1d5913aa33330f45798a12a32b084c4a0c767128145d62b58c769fef28ac5138f9f146e28bc2d68da68faf2cb4109c7d7042628d45258ff70e662aec8b8917f192623c462f9195143a0c348ba8722a32b336c4f3918b8ad22d0a8bac5651f3142562b48ed284271f5c8ab87d71fee1ccc8b88213144a289c7cf8a37140e1cdc510838f14621b143a588ef16ee168445588f1113a25644cc8913145e167c3448d3b0756183433e8359054a0a8c3da87ad100e1e3c0d18fe5888e2e82109c7d71fee1ccc8b88213147628f45048a4d1c9a13841508af311de0eac39b8a449d8f19444e9421384261f5c7fb873322e21cdc7634fe38ca2273a763d0951fca3766763901d192631744788685202e0a845c18dd89d8f287c5578fe305423b1a8b8c77b22e145ce0e783231e01394e1c583491086238c47883d719661d2c13d86851ca545c62b48bf49fef1f5c7fb91578ad232027f2cfa71cc63f948bd8c5ca11b2efc69587ad0fb61ffc84650918c5606c463a5001a002452c0ae5001a29642427fbd0010e663fdc3eb914b8ad23142827c9ff140a271c82789fca12b29cc5368a6b22d2413e3448c5c9fef3fdc84b500184c61f5a6edca390cae274a647c77b1bd91f5e3eb8a3514e22a6c5408a4b0a5e13843998abb1f26409c5bf8bfd11e2297c62f8bf90a2e111c2248ddb191e28726edc7d715361ccc5408abb14e214bc270902717fa35ce58f8a5e991f27144c2893f0542323c1778d1e98132acc80087230ad6193c52f47d78e66302429d87370fae28ac5138a370b5a45c459991388faf084c60490950e6e1ccc29d856f1ae60b3c18687230926165c49589b114ee290454e8a55152a13848b884450d96413c4788c5d05522fe434886930b42) (ReplayFast.packedGroup 6 0x3e4211fc23f013e171c50289f50b4a27cc270911505b223c44f58bf91aea2c7c4f842d98542364a02dc05b05b1145e0e7840d9e020f96108820d04d207ba0facdfd13c9016e20681f500b61cb4306919d03ea103402d851707ca183446f85971d010f960fa840d165e145a11fc60d121d016e28b83d320ea0f4c20c8b2f013e169411f853b15362aec559917f0e9223c45fc805b01b21ff43228aa50ca22e141f289e68a770f4c84788df013e16942708be71e1614ec6eb423f87a61064597809f047e2a045388a9b15762acc72b84e117fa297c8d89194847f0f4c8478419013e2cbc2d288df09c2319c29d8be721161b146488749047e282a387c657149d106618f8b6a881b10343068b05081a07d43ea87330a2e1cb404f85a50f1210648478b850f1218347408efb0e1e1c342978597127e27144c28abb143a42246e68bfb11e23d3417787248fab181404f85a50e66259c67485170e5a10643ea908f0ff20c346f58f011e5e07aa3fcc7f91efd21b62cb8a4a8ff318143ea860d0e1e1c344368b8311fa1fe454e48fd9df614bc2cb893f138a261455d8a1d13ce2dfc5fd82f71e9a23c2436c6850d462ab45db8aae8fab3e1c552451793e61cb43ea440d881a145a3fcca1313ba3cac1508c64881b07d43fc840c90ab3b1c52347f9813e1ccc396896719d21f543fc87fd1bd60c3468f90df0c921c8c4d38f0101ee017c0f547f98b4a319c77d87f915022a6c55d8a5f09c22ff23fcd05312820a8486047d593f2124e2cb8a02881b07d44f9840d0e5a106604f856f0e6e29c420c830d0e46347c249441994e228ec53985a516fe23c462f8a0d064a336c4eb91b109261c8a206ceb5131e1d8c623869722c507d62b791a70b4a069c5378a7f1276270451984e1053610342e485c50b8e2bfc55c841903ea18143068aa31556387455b834f08fe2ac4362908d02ba1d2450d828501360c3c47881e901b208246ac8bf90a3206c427f82bc88ff1e0414486a30db61c0a0fac29b14fe3904456872d0b8e2ae42e485c515fe13842d28ab703ea463455841f5869e13846c2886f1aea297414d87c5102223bc44d82511302270449d878105121364682870b0d7e1b6c3428751155619f41cc839d0b3e168410a82190f6a1ec46d887f90faa11246768643057a07d40f14419834e469c20685c7146629bc53f84e10b4a215455c916f149110360d382d9929229ba0d3d1a7034e103416c860d16090b664af872d0ade16942f385c705b2183420c847f0e6e408c53d8a590e9a139e5998d7488ff1cdc55744198b4a171c2e285c90aca106423f815d1a0217dc58f832d1d7511fe55d8b1f200110662b2860d0c0a0aac3bd8727083211fc27386850d462ab45db8a4489cf15943bd872709b221b4385862b002e091410281d288ff0bbc302870f154a290c4da892f1ca623f462f802d805a3b6a20cc8bb154e2abc351886c881b469c0d385c70b8a17242d284e7144e3e7c790895f146e28942b7872d144209444cc891312b228d45918a23088a14c46ba8f5117f621bc5fc829d053e23c42cf874d1a2a0e4c3ce8ae710ae1e4423f841908192c8e1558b2314621b143a488f10fd6455c59e4b238aca288451a82ab0ef621b4342872715de238c46e87eb167e2cf483e83170d464262273c72d09cd2506270880910b221244778d751281139e8d381a70b9217142e385a512be0a6c2f3856f05b22c8c4d48a83124625a451e8a8107160d142cf85a116fe23c44778d590fd62ddc41884e709ca13f47568337057a1ec40cf87949647138414d82ab23220d3c40487c510b2212446e881111de35d489990650d0a25044368b23156a293434a8aa7163e424450f486d8ef61364436494194722dfc53046eb850e1c0a16cc29b1476269448f8a7314e20d141c58bb716fe123c4778b7710621baa0d3d1a7034e18343968b05211e1c34399894105b20aac0dc8c090b4a46c429d8dcd1cf2375e2cb8dd7152d37363868abb1b9a2aca604c5a514e629b4362874911e22fe48d8905485b30aac0dc877d06520b62582c737145d2c0639b8a7a92831ccc306870d0e5a0aac4a08737155a165c54a49a79f3a2a924a0ca251476298c5338a7303720e2c8d88bfd149d128e4778b7e834f469c0d384a320a61cb454044a38946145e39690748947128c4a0872d0b4a0aac0dc91b10a76269a251c94109460aac536864f149e46c480444a38b4a145c5138f9f144a28ac2979175227221bc2518cc510b1145e1558516934f0a6c5808fc514bd145e195877d0e6606e416cc291102a178c0bd9192834f469c2d28b0520e6269c5138f9f146228945158a210a5e302451b81a70632347c6488a22834f1b144cc8913198a281c1c782f11e4a23c462f8bf90f460b6416d851703c2077c0d34c09946a1d7c6d08ccb1fc1269e8d39073134e16941558c09037246c480984e116463e328d8c56b009234d42f1817902de339a591cb23210930268d39073160a30228d7c4fd05713026604875f1b42332c60648a7802a006400b88a6a35b285432589ce99a3334455049a78b4a0aac51d8a6d235a29cc1c5908511e223dc32787a7149e2c7c4d351ad960a29c43af8da11a9d46ae3608a6aa0e7469c58290730e5a28d2839d1a720e62c142d291ab0e5a46465258a8123222aea8d5d1a7160a1d8c3968cb90e3e)))) (q (q (ReplayFast.packedGroup 6 0xc9c0248285080a083c0e181e908b2039422785211bd502ce07b83270092034c06380cf01ea2c6c05980fd08de1134227880501e60a146e64b1b803e070c7808865002e47c422886bc81fb02cc212836f00d60a2c7bd40f780920c9c07b83f30ad603f456043f380be3c5207ec0fd064e01241488bbd080a06ac7bd836f0386073c07b856b163601042128ac1009213541f9846c9637073c07b856b064e01240718ac109aa0fcc0e181cf08da126c56082910e0a2c6c10751f585222b027bdcf6b041e0fe417181ee9ed7022c0438285041e01ec1fc4ccd864e0124234847108de064424b886b86de3dac03543f3864e01241f980e508a2113c074804110d620121f9c32700920fcc10784050356116460980e303d2201422691f088b307bc045808708b10fce14891f507e60fdc7bd8ccd158147d6623829123e7423c56051f1808203cc8f7c1c303ce08328f6c49b0e162b0222cc459003a03ca8f5c7b11b0e11728f4c31f1a41119e8f38629011609b42338700a3cf18a4240870b08cf119c6f751e598be3ada8f1c7751dbd055e0ac815705b504f6140813d2399478651e85331475477e47887a11d891eee47882f90f7547760e78ac0a3b7074431551d9899a34727e3c0191f8d2d26402805d1691475e5c18990a3ab047482c51d3919a3b12099c155026547463298a38a39f1a4434987b0916b006400a8017116947360c383dca39729ac2998a7aa3930d2440d5135831644d28e3c219066d4716424851aa3872f4431451c19462198c5114f87802a3e1a878c11d033e0cf26bbcd7721e146fe17c91b4a37b2ef420281ab03dd46ee1138e34a367286417a89fea3630bd48d94bd38f621eb43ca91b101b62f4a8dcc11d06792c9600a8b24a36f423c4eb51b58c8e28528d9c2991e7123ee01e803911f625a28d8c7b90f1e036c253501fa03e28528d7ca250a7a28aa8d3c65513c51bc622786f0a33b012428b519594562a546458a12a3272c540e6806a95a30be45684b499d2a2d24711519187f610041b1836f049a05341c1518d8c8e29e28c5c64714d1460e3298a54881b073c1908049081945e63238a2ca2e309ec1ef410187fe04041fd516f8c8e2bfa220c5610881082e024820a9baf35a438c48bf862a01246eb484d80923a0a20fcacd15810fd62448ac714010fbe19388be808f011c426841e84cf0fbc1fa8f0e811f099c04751599862216282dd05b0679454686386530caa1a8c5c189d4a27315746d450f3851a072c10850dfa266117e22f8b1ca18f191c861c65314ad426652e864915454246146821104961c12847c3211e5d42363269070a1170ff48308400a0e70efc7b250718ca6296a652c18b194941965558aa30d162ada81ec65d0cbe2752811c18307b13c868a88f20a02f158c5f850138abe2d0a800c65714453f7e2b18cb89fab1a147b04fc586522daa7d6cc5f17cd3ea6525838f14393e460f9874a9f1b19ec879874a9f0f006400b8dea9eff27ec14c8a149e9b0cb45de475b888a1d6a795c049065a3ea204fc05b034e170c39d809e9e17153c5904f038ca2278275dc60d0cf93ad632880209b230a646c84d2d9a5a1ac2740c8f121591ba63a686e90e8139e668c90a7071e431a123c2470e15397e3bd9094847f195c71141a780b61c5439d81a7047d394e6288c0c9c3b0234314849500d5386e37c83d8811b18b4125862880b71ccc02d8b011821016e02d8c11011a30343be8e1a95fb24cc4bc89b915f937f64978975136a2bf26f5c045008214aa046cc11011a016a6ecc1ef041d375e1438dcd83d2083a608c05b17d630426c9cc6112e51f5e51587d7148130a651a8e5f1495304602d873b013e1694608872d231e3eb47ea81b918de30a44e88a0703e625ca6b9c1b91e413546385870104da0a4a682c68b13f933b63a0913b0d163e72674c29906ae0e3c17882bb175a46bc42c41d783ae0f9226fc47108de125c26f4cd1a2b228c2632c2db1b7e41c2631c3230a2d0a5e02e8296985306e45104c11961a016a604c64b13c12fd617882f713992f9e1788c28977317c45dc8d14970b2df40e6862a90c703ac4314b258082010c1744b2398c61d2a582d1951565264e4c98d1496030cac68f49a7808e18922e3ccd10c8a171a4cbc2a50f29263e3578bce92cf01940e88b149293195c50549419e061abc6a8436986d23c0c16381d1019e01aa02dc7150e76016a487c8c70c9e29421ddc05d100a0eec76e48dfa32a237a47ecd731439237e55989e70cae1a5c52f402d85320bc4016853a8ffb14b462847d5963e293a0c0c1810be1171e32889de8a770a641c782f118210c363748c2c847f257c11f89ed061a45c451883251e5e2c62186ca2d164a237c8c1423f847e14ec3969157061a45c404f85c70c1a1c3439b8a451bb22ab2186c7d5013e16948b8908511e223bc5fc8b7711fa0c343fe8fdf121e35d451e8a8114fa0d2469d8b00921f296c52f8a39069234ec39b8a5891fb45c404f85a50faa42144788c5f11fa243c51e8a81141e2edc66d86852185243e39b84e1210a23bc5bb82d91412287480b8cb291fb29c48c5917891bf1dec2b28bf48fab027c2e39171156a1f5418691770ffb159439147d5a2e6425a29dc23f1cfa027c2d291710a76265c84288ef16ee1f543fcd03d14851f561a487258e6e3f0a29dc09f0b8e) (q (ReplayFast.packedGroup 6 0x22562428e99118121f600b8015003208fc75a46ff890a257c46044df89d216d464844858bce005400b8019047e12144538045007e15ac26f45e1914e121600b8019002a3b4411fc019002e005411f8cc70bc108fe00b8019002a011401f823f114e37ac44a855f1e9211bc37f887d0e6e121237fc019002e005444a823f114e00fc022855f08de10cc6f588c11e921bfc6318589118623e43978d72912b005c00c80151192011401f823f114e37ac460809f0b0a26ba37fc23f114e005c00c8015008a00fc02e856b1a023d3437f84708bc308fc453801700320054022803f1bd620142a9809f0a5232e42f0423f8032005c00a823f0cae398a11fc019002e005411f8649112908fe22d8b571d2a45cc11f4b57802e006400a809f135e23245ab82ab0b1a230c3b786ad0e5e1d0c6758f169deb1cac45a4b57a2ea229c02e8019002e005401f8b57047d39862af8c76998f15246634deb8aca3a22631c319164b006400b8b2491130e3c1788299040d1ff6068819302151af6296801700320054022803f0d7a2bfc32386530c9a37aa35ec52d002e006400a8045007e201435e80210c8a193c328913d114e22242378bcb0866318c79546bd8ffa229c296801700320054022803f1cc21af444a864b1cc732dc4444e618ffa229c296801700320054022803f08e21364460846f100a10cc65c809f11921784297852911a11ff600c8017002a195c3fe88889bd73f1c89e88a708de11c421984d9119214f44604b558032005c00a803f00ba1c641778b5500fa0c0c17f88891d2a191c10681cf22792d561778019002e005401f805d0c9a19547e38b5511112c6e24b85fe81cb1554024832101d2039458d80449bb3191c3298a43233a28e26e6c2f91ca9366e53985971575348e32889da80c301846984d19897a11c2366c4790d9a19ea48ec77f1239341e4d68733139133d62d685a7143e1ccc5084ccd8ab6141a653c217066d303e67a8aba97ef29dc540858914e92f068608a1c92c72cfc4cd4485890a258c040873b1f992ee653b84e114cd2b662d68bbb1666203a4bfce630e66186630c80f314c524067308efb2075222e68c8a1c90d725fc55d4813950e2a3c3458a888dc3135c6a8464194220e3c51f461981e6341a304ca4b0bc7163451d449b9df6355a248c08b05250dae1b5834088c717342fc419983d224020b4c14d02d2066222ccbff071e3eb4478442599ee40ec3a54413a08201aa13fc54904fe2c5a203c1d100d50fde4e18d9a87e71824309869e87d7380c14e869f04df185442c420786ae1862100c42f0a190756214846c820301ac5be8bce81c7010c0e58413020215ac100828b00d6081c06380e303aa109456c8ac0840f0c9c5f642018086072c080856b23ba10120e5c373064e040e1489120808704042b085670ad60c9c024804307e602cc07eca6f080e2ada059d18b15da165c82140438202010c231856b064e01240638103040e2b6405981c305860114226801901fa080413781ee816715ac8fa84048087423c08083eb0206031c20983f70396022c2b3856b01660c9c02491f5041e099c20281ab17820b0c021878318650fae20983f70396022c080856b01660c9c02483f310d6348c8fa84cb04ce11b45af83eb23d9104e0598327019e064469143f7864e3cbc0598049064e062c0848087020215ac8fa840504ce0b0c137c3af1949099e19391bc839704042b583270092072c063801507e621ac142820f04822b0426a8705093611b2103c0b300920c9c08482851ed60b0c20241cb80920c9c10381010ad602cc0218ac1039e3c54202809b201a0f8483d4043864e0124879806b064e012414884d5177a11b42128042820302cc1938049021e2fdc22c83ef018e062c2488267040e0fdc0808e8308de137c24b90f300d5040605983ef00920c9c08780c717ee116406981010922099c0c5820707ee01142098ef50c82006404d8285087a05fc74183e5041e3c5426181cb058601ec120826f00d60d0424c84d50d062b045ed8b6b1aba303c581903f1a1a1384297913b1772415c51b43f78a52113c8624267892202cc409808b01660fbc0c583270092178c5e58d0104ce0fdc7a28dd88bc702cc0248327021e031c8f9832700920a44267820f080a11c40d5844d008512460248d3501660fbc0c58049064e043c0638bf70bbe081c87d8049064e02cc1f7818b040e2fdc2ef84590922178a103c1c3040e005a2f1c049064e02cc08780c701a6010c6dc8f150d79124600f801901360f9424891288bbf177c39985e28203012419380b3021e031c07181d506e60fbc0c586e1089a00641428101177a09cc031410181660124193810f018e038c0ea83ef0316113400c8285020201ec6538f4d1581040605983ef00920c9c08780c701c607540c5844d00320a141b981010ee6477402483270166043c06380e303aa0fbc0c5844d00320a1420246e180920c9c059810f018e116407181d50dc201ac0e5828b08091b86212846e88b30c9c06780f7832211a2079c4e309c229d2071c1c306e63e12059c0f7064e0124059808901d2039c0c58f150f26038c00f86e081c702cc07b8327031611a402480e707ca05dc161888b1e2a2d0c56040b381ee0c9c02480b3199a0fcc5a180f3100a114422691f10036038c0f780fda3ea083a079c0f7199a) (ReplayFast.packedGroup 6 0xf841fe836713a21cac14d8dae87c316941c283a507c21d344e886ad0d4a23c414d89df1b8627821f0c74307c242ba680c2891ee9331e0cb85670c050b3619082cc99530dcc652c7790e8532464fa8d7f0b5a1ccc50244678ebe3682149c467048a0a4a645c83d0d5a2cbc3b7871d12ce31948f384670525318e0678c6298cb1dd46a8874309ae003a631c30b058d1ae635c91da975317445d44c57897e177a3b2c52d0aca1d942a78a4f14e6137c5314be3880e0b125d4c5d3002905e625d817900292e1e8e2880896f70c547b14b5f9e623292208c55b1641023e380870309a2104404786828db31b6436d801496b727dc5abc58d13e52d561508eaf1aad2d265ad88dc964b23bc5bb8aee9617191c55c4aff9b222ffa563c17b0029268e04f8de4930f027c6ae496f8ee237b247cc6c5197d234652988c98c9e2a2a462c77316f5230e4f88d7513e9032e065808091831b541cd874a91771e0489b48b58c1e3842453c3b50766005244ac62b0c52074421a806a90ff05e478743a98752005243ec779031e36ec1fe40838d862ac2040c0810105021618d8d2106de104a041c0850106005243ac1970ace0fba37fca6f0b1a2a322eecea921ce2b9a2d9c779169a0ff228ac3fd080205248304513969625aa24dca270542283a16cc30b1bd10aee56e8a090576126c50482d914961cbc51082a10e522934480872b148a0aec8258fd285b31cf416c8a3d0c12162452085450ca621fa15dc2bb14421cec28942bb857629343998513947e138c51d8653147216cc43e45118ed217343ae42bb85b228f42ee8a09130e0aec4658b3f15ea25ac6df85a501b214948e885b3147e1cdc7e942bb930e0cbc38882d9147a177450487190a5a0aec2888a390a2621f451d45138a5a1c4416c8a3d0bba2824271853d147e290439b8ba91fa603644788c5f18c914465d68b770e220b6451e85dd0cba19a42a085111486274c5208a4b0dfe1dd443a89ee8a23177432e86691486274c37f90df13dd0b662ee8a0905b228fc399873b149a288415088950a2a232c38c85130a22364c6324515967e2bd44b585151b7d225650482d9093728fc39d8a2105421ccc4808737148a3f6452642d9912a282427482d9149a1cd43988a211916291216cc4e9112a16d416c8739148a3a042ee8a090f423b1438c8a3b0a5a14e429b8a3914822b34521860710b23ccc14c89ee85b316d43a284e90bba2824510897305b223c462f8637093522562ee88cd1d8a28ec38c852d0a7221fe51c887d959a41da43ac6ad0e5a28fc3958a45175a0eac2718a3b1d8234a43a1483d8d5a2e0a3c6c0d916b91d6632e8a388dff19748478a428bbb28248598ac705de3762072c44f01c9176e5268733147d16ce27484e3147a151c51d416f809232b40758c5702de268a242c5dd0bb600521e5c0390076307c4aa43c18e9209943a643bb864e2e1a18bca1f197e283a14bc325172508fe146870a81230f0400a4045947e35b44ed403f9e2227d201ad1ab14d90086349835d0e8100665af81b8802b005471180210caa2bfa00bcdb520b1005601f83170dfe04bc03e82971176006400b801512de008457f86bd0e32235c3d388cd175a03fc41882ab0e6626bc0f88035008a13a404883bb10fe454c1a28fdb10b20ae4051878c808b005c00c8015090a2324022880517c62342048c8cb15ea00fc0108aff062e04bc03e8eb103c2449c5f988cd175a2ddc14b88bb0032005c00a896f0dfe1ccc4d786bd107a024401a87a30b661ee458583cb1c263bd4461403f847e44f474a81cf002e006400a803f00ba0c8410646ff825e01f40f8802115fe006400b801505f20bfc5a488c48bc306d46c38858890b0a5c45d80170032005439989af0b1a3bda18bc385025e201402e8485062e3c82242c2970e6a22ea1e5c83d012225bc1ab8aef0b26164415b823b0f590a5e097807d0032005c00a880500ba1bfc00c8017002a00d4048883d00422bfc097807d090a1e842f0887505da1d140f8829716920f2a176c2ff1d6d0a5e0108aff025e01f42f08875052e1b5424288cb167e2e5c46b87a7119a20c41768019002e005441e803510fa3b7417c875910fe0a841a483d902660ce23acc7590e7222d243ec5e110ea12143d0812f00fa006400b8015107a024401a880500ba0bac17783091d6e3a523acc48511962cfc492812f00fa006400b8015100a017437fc385071e0c5c46245e1825e01f400c8017002a17841c587588bc312144658b3f124a3bd2242c02115fe1af45aa42ed80422bfc35e82ed16a90c5e18a82ea85db04bc18b88cb167e01f400c8017002a201402e8bff0e9a23141c282ec862f16942d68f8711a10a5e0108aff0d7a32a45aa423f804245ba0f9c60d1de504be0108aff0032005c00a81f3052204ba0f9c019002e005401f805d064e083a010c017002a006411f802103e6194471141f383e63a5437f823f0032005c00a803f06460a5a0f9c5e111761bfc03e84851182006400b8015107a00fc0488035100a21f43b8887503e60c5c76e888901760cb42b4810e83e7178445d8485118221f43b888750dfe01f400b8015003208fc010880500ba388c14082fd112a0e3c0f98c9a912b231417686c5070a1d2c6e88eec90fb225443e8e22912b121484a88c0862f0c5c59245e1890a230444a85650bc1))) (q (ReplayFast.packedGroup 6 0x2da62d48e6691d7065c475484f895609643dc44c99b7222940f48cd68843108442784c891770ec418783fa825f0a4426c8e9d0e162e9c45d8195097e38ec1ff8277025d0b3658a8371059922a62d0859f0f5a2434626874a872b1b541ca46c9872633ba316c6c9072b0e443a5431b862a15540b7411f9a5633fc874406580ca2ae43948ab70e66047c37f42c185421e543c887bd072a329a08fcac100ca2ae43998ab10e522adc327811f14b901965608ab11d4e0b045378ab10c9e2974032872b0e6e2da2032cab10d8a38cc555860d00ca3cbc5c1831b06121a145248a1b19ee317415088f1156e1fac39684e315190196555860d15621b14719832f127626044e08a010536019455b8fb70d120d3c47188e511ba22a43f58871167e086465e8977215243842528ea880cb0a6c3968a8d09c61fac6cc88f10b4a301c2da8c9314fe29242a6806517020402160cab105823ee220fc50701a207fc5be8f5b1a5e0322160c2c115561cdc3958ab71582047e77b8acc8083010408f80b885831d143168a7f05823e2c2ac841e8c5b151c20f42c1956231244778ac1086618b42858f0f05823942787cb770cda38cc1978a011f6e0a6c3968a8d1df713a41d54ef58aba141c0ff80c89c672ac47198efb0c9e3bd452e4efb94661cec3978ab71f723bde54685590b122a6277acacd15853bce2b889769c6728cc39d872f16d31bfc55b4ad99c7e38ca1f9c2f116d1000600083f28a5f14bc56c4e518c9a3942589c715006d25160e989448d9b007c58941298c1a1b32066d1512119020606680808247048c040411f823e0202077c0ef0101031606280808193032404040c7818e020206bc129010102d605a8080803b007406b412d803a04b200dc01b02593ad62c689d69d030eac5544e6d82fe17ea731c64d234d339e0688c7895c701245714c298e6e1aac35386a30d0a398c6148e6d1d020fdc75a8ef314062a3c5388a81157645fc2da8cbf11e22fe46ba8a5f0aca24745e58a4b143a116406c819319cd3bce586895f22ae2d6c76e86c50c122bbc46e8b3f0e960e3c18b86408c13182451f4edd95223b462c68a729d6b1a9c39b8e6d1d5f3bc41fb4e99951e2a6c2d38a8091f32cfc47c4e81a31e30a2736ccb71851399e3a490851fdd30a67368c291602399a738c1951ce1364e7d48aba98531a8c3538e630e621a1439c9181212e30a46a9874111ba1b146c94e6d963e399e3518c0c9cc745cc3518c671819377e4848dde852b100c14a83fc985330a463090889cb7366c54e4e518ca23cbc4f24125824a02022ebc4e10a66175c7624e238c9a2ad2708c4e10a662e326e4c59f11ae1e9c3d0910f0f7237245b64d818ace36026f2c1970ace17ea40cc54d10312e165588de513fe0dcc1628ac1039e469a032c0651709370e28785e70b4e370c7c74de5853637663978a309b0333442b090a0852b09ac14a4cd194b62c343298ab0961b3764536809f15162c342b48585152d2c365868c8114312c367088ab51bca376404f8a8b14da2c3452d82cf1b021dcc3b88a471e5a2a5c273899b14fa23c462f918f0e5e33426c0ce11156a37946ec8a6d013e2a2c271872705de0cb4192832b13c6291c0ee8d809c23313c6f24ded951637ae2c68a6c89cf16d427389089bcb376404f8a8b14da16345594dd9961a32dc6064dc38e662a2a6ddc0d3200d1d6e274875a961b2c044638b0d1b861ccc545856b1d3236ea6e1c9e3163e28640ee8a4705ee2c344de897d126e2ad47968b6918ce27fa5b4d1e51d612c366e18a7d161a2fac4ff4b0d9b8629f45b48299161a28625b4cab316d21dc454b875f156a1cb454585a91b8629f48c789e3148e0bf45868ab514323cb48728c61160d2da66e18b6914f9370e6e18ab29b0327fc14c8edb1b02207a6e1cc671b8627fa6c0c3ab1b01370e2878a470ad6314458f84671cce278c50c8f2d156a3e3c0ee90930e9936ee2c48a969ab73adc1ab8d5a9b5f396c54e4d678ac6359a6d5c32d013e1c8c2af89be98e31524638872306521e2267aca1319ea283a6c9cb3f08490b0e0a7824905860df26c8ca530cce276a0f6c27303d935fe0e98c0c9afb21046d54d738c9e294a23cc4791e7d35b614d880896eb0e1c5aa476f950e138c53441d38ede1c742b1876f0e3a1c7c395872f0e5a1ca40e98569064a0cac2ab856b06323944885861916ea06e44f68a071ada28825bac72916e935b65158a29145e16a43038afe8cc319844e74d578112021c3724c8b947e0e2c51440b981720202608ce6d13f50fb63248a5281db28dc14d8a04808303b4020429387323f42102c7331821074e3b7871d03a6355c356862b0ede1c7c102832b0525074e6ab86ad0c560914314876f0ab61d0c645871f040a0fb40e98d51003e3df26abc6ad0ede1c742b491e69a5309d413487028527479c149862a9827065c3c0840296c30a241d9840083d707ac5b089db182627440dc89dd0b1235f2609cb6113b607ac4ee872f0b12279a5b0c1eb0e6606e439d89d087c3278434589de83d735a41778d6503d61e0475541eb9d56065c68089cd07c22d8400a83af01ce0ff41758c130ace15744ab8109029e035c00d81ea9827065c7618f5496c3279c0cb84d10c0617fc2ae85c513ae16344ed43e1832e3404609801509a2180c2ff85510aba16942e88b6113d2) (q (ReplayFast.packedGroup 6 0x1a6e39e80e520ca09e4733869712a5039677f873d01ca21ac39988130d36162478a469b84f2399c2b3873d01ca21ac4a982791cce1da426c8ccf17521a1438086dd089f360c00a40e59dfe039478a8e1b089d0396021909d01ca232c59f83950d361b4c2fb859d1e5517de1c98d42889f010c84e80e511962cfc1ca88d3113e23344558bdb0f521a6c3238a9f136a24a434989251a2a324c1c9844f0f5a3cac0b387ff094a43f45d0444f84f2399c021909d0d361ea43238a9f0d2625d44da80e511962cfc1ca8d15220e3c542d08ea70ab21e4a0ebc6f91e99039677f876f1d4e33b4021909d17b61ea439e864712ea26d407283150642222c682853b09f22222072c76f04f2399c4a98ea719da14f478a84d90a5a012423985331dee1304227843b00d2019c342874518ae031c68280e5021e044461585f7114a075a072c76f1d4e33b42998ef70a5a010c84e8bdb0e7a03ac674888a818f113c22880490a5a03940878111018e06340e188650d79386e13c8e67008642744a9873d05de0be417f888b186e3412676c043213a1dbc75382791cce254c39e871915b63bfc17782ff1116341461b8c5b8b2e3c5261bc04923de13642b384c108e6103c0639033021d1dbe021909d04f2399c77f8c370e320bbc17f8d050ac21dba61bc7170a5a191c49489b5153e195477f87450e2a09e473380430e7a30dc3c38abf18b6334e18a816e98b71a4c3a28043213a09e473387a90d36254c342873d111639e43cf813f11ee2bec3d3880d18b63b4c13d8eed07ba3d046824c5b84f2399c021909d12a61b9c3428251050e34a41418bbd1dda0c846824c578a5a1c0438584711aae12f413686bc986f1c5c29686470f263bfa5afc5cb1dc503c62e780f08f2709e4733895309b2179c54f84f5008601242398427085e41fc7de8b5f062a1e4c06880c900d6079c1468bbc96bf010c6828a9f0d2624a44da8975213a2f6c3d4869b0e7a222c73c8cd30a7604fc0ef91ea8f27254c13c8e670982012426c874500864274234817f032630fc0358e79212222fc25e86e48edf1e4c02480d31e6a41fc76542798e7a116c13c8f3320c914661c98e1a88930c2c75e43e18a92320213cc6490631010e39e804320ca0c644a991750c92399a025c64b07c1010e863876f1e2a1cf47a2886b0c8e2a7c02588cb167e34542d886d315ea3bfc2248ef70d36254c02184b920363dfc445859d1dc23c82025cf450c8e45ac4a98eff0522112477b873d10d61dbc78a851911163d8c1338555080a010c02483271caa022c043804b1efe083c753807b048209e40ec8f3116460e647a48341088202dc37bc0c9021d110622784270881146677f84491dee254c25cc555009222fc62d818b195a34d400a42d585aa2162224c73f0e7a1dbc77f86471e8a21ac78a916b1ac23c5c54f8d151ec623bc5bb89530522143c3428ced0b12204c22487051aae315c45f86e50972160c39d812b186d11263d48647153e1a4c34d89b50ede3c547a2873d10d63c5c68a88ef0b3a2bec3d6858910263bfc8b58d6111e23d8c47a889310622fe417789750a6e254c34284c3099e13542f8817f1eaa1bdc5af8e51217e03641b185190a3a3d243888c3108923aa48e34f638086406a7aac2911e0e3b4c13b84009e8b1dbc78a873d0e6616244094ed78f020a44422c4d90e151dbe4a987810d0a1dbc4a984d91dad0d6e2688f44827f0d6c3a588f7027e21127a6c28307b93d26517868b14591a6e34d8691153d358629b8d609e8b1dac86b4b5f92a61a14148809b1e8a1c1439e9065061e3cfc7338405177a133c0f38e51002a038c5af4f459ace027a76bcf331ccd3b4e38184810dc91dbe76b8efe86331c544a983190ede397c19681851f390c6639e83191e991dbe1f0873d20ca254c4458f5503ba0cac192876f1a0a334c43587331e92204c2c68ea699a7290c39e888b136a24bc4ba8e7907e51dbe39e90651e8a1cf48328185013e1dbc7698a79231e334a7a2c32d19a53b4e7338f75153e254c39e84451e8a226c5d0886b19a61d8c7694f4597b63d14753818506320c947b14f458e7a13d47a24f758ad2158c7ce4f639efe21627aac73d20ca3d360c28ea71e8b027c2c6881284df0a8c1374f3f88b63cce32e90c29e2b3c545494f2b9e422a7c34e8afc9e431a4c3458dfc9e2f143c2d68f891e2b1a2c54a4f0f8ace3b0a643c5bd190d3bde53d868b14f13a9e535868b14d1399e52c868b14ad39461d683af0029341668289fa9c671e041b783fd07f60654147806a9b1b2ea43ae41718b52144a096c12d02e2006a096c0b702e204b21cbc39720422ea267fc55115c1335e17a8299181531561c782ec96832d044844b8b8b720e4c3a64b69832e1e041dd41818b6206022ddc5bb17152c6662a8cd716d22c6266bccd7013e28a45128a3103a6163451a4c5592be31545154cd7996e27448008b1f19ad33de7d98bc699af32dc4e88ff3196e274466b8f492001335e66b89ed052e32dc7f04cd783a628d465b89d1140e077466b877d0cae2cd45114cef8ac631da66bca37140e244c4cc8959144224041f9427f84fe142262ac27d144a027c6c64b69865a335c62a8b6899af452c5158ca71452162451a4b69946e452c5158ca71452074c5b488f117f2463c5138013118e288a653c32d030a027a5c0d017013d) (ReplayFast.packedGroup 6 0x34944a3421d834e10440c241a7834e011410e8a4119de061210ecb771a561a1410e8df3069e06145d6829b057a02ec6d6421d96ee34ac247859d034e1b9c02282f310620a6c021866d043a290c497877d1d723ab41cc8bd7142908765bb8d2b008619b4247859d0b12069c0c2804505e638a410e8927147e1ed43cd88070f9a15cc0dd8d6713b515ce27a8831175a0d3c14d84df88de0af210ecb771a561cdc02141a796ee069c8228b0c83c301d408e41a796ee0d3c39e87451a56123c342818509ea0bcc5d6829b034e24ac5498a970c162efc0128a5518e218ac53b81b1057a02ec0a0850708ba14b426f41a7834e06145bb834f05362eb469586851b0636b20d3cb77069e1d142ce8589030a0bcc418892f154245f469d8bbf1af200943ed87ff034e3d2c4d941a7869e0cbc50a904919f20e644788d6b21d2317c63d81df03c208720c2c09f008a069c0c28a3e834f01142c68a3b030b1cf44af83f6808b20c414d838b17b215cc0d386171106011404f86051b6e2992022cb7715de069c30b80430e6e20c41c581a717b20f3c0c28617175a0a6c6de8044830b15cc8c784110e8a1cf46ae8bf7106a2dfc4788c5f034e2ddc418838b17b204e4577848f21d20a6c75682f3175a0d3c0c282ef16722c7475983cb0f5a067c8ac4883879e13d42cb858d013e2eb40228e5f1509069e2b986e716ee20c41c58bd902722bbc247829b1d5a0bcc5d6834f034e2ce415c87b511621a7c44184fd1fb1220e5bb8aef0ae61b9c14d883107163ab424782f317b204e45d681a716721ed4458869f163a43a433987f3033e07040f880571106168e5bb883107162f6409c8aef091e0a6c01288590bce15dc2d141a78ae60bbc17e88ff034e06144eb41a78ae60bbc39e8e5f17d206140d383f691ff1cf427a859711fe397c578c09f07ed23fe17e826313b915ce5bb883107162f6409c8aef091e43a414d8ead05e62eb41a78573004e028c3da87b10f5a201c3e587db0186163427e811d00ea026442c457385720af417e8029033e2c343da8af119d10bce5d68b77069e0a6c049809511fe26946c589c105e626747338aef071615cc34283db137a20fc5788b3f136a360c6664e679392341c7788589136115ce179899d11fe26946c589c1175a15cc7324ccd998626a45dd8ccd136115ce1c5807100de01b40288093009a013c1a788ed05fa26d458e81b117be30fc57e42f391fe26946c589c119de362c4e088ff134a2ddc4de8573132a26f447f89a51b1627045d68b771a561a1434a89b5128e0bcc732ccb7131915ce1a785731362162469d8e53935a1cdc4dc4e1b8cba26826dec6051b6f15dc42c4d8b80a201340378071009e01b46c58d9b8c8e37f26c5c8ff134a2eb45bb834f053634ac3428d830a1610cc6aa4d838176362a6aac6531341350e33189a09a832eb44a3cdf3163923fe27a858d135a23fc04f89c091ff16344d6859713622eb41a7829b11fe138427e89a90572095417a899491ff0a6c1a7858d16ee34ac34289ad0b2e26c45d68b4510b223fc05e82b9057a0bd40d8861d132a26d412a89a90c6214cc6db48ff853621645bb8d2b00de01b4026883111fe1f7c401811d013240da47fc29b10b2251c47f87a4834318740d04509886615642844d33813e1ccc65b88fc9a0b158c04f4cf78e863bbc06a8b7c99db0a9c3e24ce98fe6070265cce23157132062a880f098b72c0413c4c57951216345354b4989a610c423947a99aaa298a13ccc6712de09e45868b1f0e721ea24b7c72f18ce2c644b781b891fb256c6de88fd1d25268e54e89a314e52cd606485068fcf1f9c0c348fd8ad62c842b58cb9153a074c2548d9a84f32c3413c84f511fa231c04f8d2284f309e45388b93065a2c1213ccb3518ae257c4ad8035163e09e414b8b93065a2d2450b8a45214e27f47c889e096932e4c1968b0d12be2c7c7f1895b006a316c763838f1692427a62dc297046109e65868035163e28345358a3b0d120e3c3a588ef16ee2bbc633827898af182c5334b358bce182c04f8d3314e123f62c2858d18ce256c59a84e3006a2c7c22d88fd1536280c4af82991b26412c3a54b358b1a2ab2305cb3504fa1e22082c43316e20414305495b956a45dc4638e8e8d831cd458c4035961a1b0401a8185065a3c0a01acb0d228e1ccc778803512b52ece84f8982975f138c1d540358d8200d42c28a8896eb156c5d74b5b947e162452549b7951625de3338a5280b7016c4e1495386ba350472148db8aba29f407580f11c2e026c2e580148e370dcc14a82c48bb7169c2d685da88df030c00389b686f710cc2af847308de12c467b42cb85962df406a837b1dd10b2e31482cb01aa10d435c806a8597141c28584350866003c51c82c70e860b2c38d81cf149219a44e9488b885a18ba435ce65139d132643184c890cb0a641c78bb315dd204e2a78e528f532c6484b8feb02ba401446d47938b261ec23b7c8ab0aea25da393c27720311af60c780148d37305c26e468b8cae276229dc64f16190c660ee8b7484f3027c5ad40e582ba27ba025c8e311e235141af40438e7a03948328043063232dc02540438086427439e869b10d6039483283190d1626e44bc82791cce15ac4a98bdb0f523a9c04f881309c61af429d8d05064a1c9c3bd8c5a8d7b1cf4072906504f2399c2b58c811115)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x78415c83010382001c230c19f20b907865bb85a11a5620c414d84fd017a216408e815f03c10fae5bb834f01ea34ac2478bbf1a760bcc4188bad05360af401381410f361ed43d887e10f9a201c23784fd017a21640f0809913121e9204cc39b073a02648dc41e1a1d22f640f0809887132ddc1a780f50dce34ac2478bbf1a760bcc4188bad053616342c98a73123e25943cd87b50f621f34403807909be05ae5bb85931a56123c179883105361a6423040f585e620c45d68b77069e1cf414d873301ea05ac695848f07d6145459c8b1d05720d3411d879b0f6a1f843f988070ae618246f68d3b1266028c1c4811d0aee1d721c4c075071224b66cb90e88ae72eb414d8b770e66005c07a816b07d6145459c834d05e634ac2478b1d0476015c45987b10bce13d422e892d12fa291c09485730d3d24b65bb834f01ea05ac5d6873307d614541a682f305362ce4695848f163a08ec3da8807106234ec49689328ebb1d7442c4933869e0a6c19c903704ba365a496cb7701ea05ac6958bad0e66005c1f58515163a08ec1a6829b1672123c17984f50bce11742bb8859175a2ddc39980f502d60fac28a8d2b163a08ec1a6829b1672123c17987b50fe61d7633281a08a2b34ac342873d05fe291c304869514862f1c3318a3888c3069c42c43eb96ee03d439e804505560cbc3988fb682d7011407a816b002e0a6c230894707d511863b687330b9a1bfc2a2852308c6141423084b11ee50fae3988aaa82d72eb41a7829b16ee005c07a816b07d60ae405d8b1d16721ccc17988310e622aa454489791f8634ac5df848f069a315c3d885090d32296442c8669034d0fae3b682ab05de0c040f583eb17520ecc142819708010fae3b687330e6244e462b416b802e1db407a8b77069e1cf4155832f1a7605ac177830105ea278c50c83b1032e14547bb8f47175200546c684b50bfd05ae39980f5069e2ddc69d8a8b12fa24dc5d68b1d02530bcc5bb8d2b0b2605ac8e740f5802e1ccc1798bad16ee0d3c14d86e71a561a1424780f512661a4c094875d16722c7415c834d239e015c459892d07d6254c4b6858d12c9254e14d816b14ca13f405e8b9510b10fae349848f000a0fac0b584fd14c924b600b8b771a561a1407a81290bc21d763b482ab05de0c040f5829106b61c0c36f8015076a24b22f0c34f175a0a6c288c2b901763d5a0b5c48f05e620c41a7829b02d61a6442c412996ee34ac34280f512660d3c00b8733008a2eb414d86ff0eba1da4177819722722d845d440f596ee34ac00b8733008a0a6c28880f50e622aac34985e102511d7615c80bb1d821d722f0c733219e1d72094c04505e620c41a7829b14360e1c8748bd9043204a207ac51101ea2ddc1a78d2b091e1b9c1798bad05360bfc42c8b39069a254c75983ab1d71144607a8b77069e34ac247873305e60a6c48b895d147e21640b58731148905ae30a86930bc103d61a780170ed21ccc418873d053603d43048a3f09d215dc51e83390b9a15145ae838508c617f428884d102d6450207acb77069e34ac24780170bce1ccc02282f310622eb414d80f50dfe0bfc6128b3905720d3411d84fd08ba1ec44b2869881eb005c3b484f5135617342a28b5d0bfa03d476049ab802e179c399804513562ddc695848f05e620c45d6829b05fe309459c834d047611743d884e912d21a624d5ca8d09d229fa4c1ca690b1a2a1a4a5c55113550b064c0893b15d104a64558831130224ec5468a1b1c26046408d8db505821a4409449478e661d763ae8a8c9267005c399804505e620c45d6829b12961cc4544897912662a7c4a38b1d0b22164c0de87b10d322cda4a5c017008a2eb41a7862b036232ec39889478ed2065c1558aab06020bd40f58a1707620eea3aecefb14fd117e18883b118da1d7436e90cc802f1ccc02282f3175a2ddc1a7873d053634ac34283f71a9a005c22f8927150a16744a38689239e2a2c3e5894b05720eac27a912292971ccc155830105ea0bfc0f58a1116b60a441d88f07090244d436f89ae928f1ccc22f87311511220e373908c88bf1ccc0228d4d08be252c39e829b0b12220c17782f505fe284c52083b11bd22fdc27483ab0e62260a441cb771a561a146a045e19062384c33985e08d3315dc6c3819f206d005e5bb8d2b175a005c58e81b10e66117c63e894a802f0d3c5bb88830b1224ac4b885930e6601146a6873d1a56123c179883105360bbc17a82ff142629041d8876b1bd22a5c5fb88b51a761a6427487b510b2201c308801691071cf439980451a9a2a1444182ff16b61dac47fc64d1515220e5bb8733150a1674493873d069e0fdc22f84f51a56123c1798831175a0a6c58e82b904761ed43d888070f96220c3b58a8b1a7611ba441cb77150a1674493834f1a56123c1798bad163a08ec3d687db0f6a1fcc0228d4d0e7a20c45ad91170caa070222fc61708bd17866da833c8ae72eb41a7829b05fe309475985e0808b01140c2845f96ee34ac3988042834f08ec7af81a0808b117c0d38185008a2ddc39e8aa71a56303c34a84111569117e0d380451dba069c39e8eae834f01146994185830a34140d3421d886a12320d3c045030a069c778873d0ac60fda0d3c73d0ad2303a0c2cbad16ee1c8c177845f1a5501160c281a7069608740c281a70ab601145d68b77148e34ac34a86851486) (ReplayFast.packedGroup 6 0x13ac2769028856b2ddc0398d2b069e123c04c823b00520bcc418829b0f36069c3f0885902d60e741c5895d08de001400390f082d7026441890e917b2067c2bb800482bf2ddc02280731a56123c04c823b00520684179883105362604524838b21d22f640cf81390f6a1e6c3d688b11102057c42c85771c3e00140f885a282bf08ec30e86730d3d05062ae8551217904a62e7801480e701140d080031302026401482f310622ddc695823b091e01cc0a090e9033e057c0f881bb1d7219cc04c802916ee34ac247823b05e61eb407a829b055604a442c81b91c3e15ca0afcb771a56123c04c823b00520bcc3d8804513020a6c0d3816b000a21620a0c09900522ddc695834f091e08ec179800300e61e6c41687cd008a0f3c5d6829b073200dc0d383050572216427e912280e701140d08ab110622eb41a7873d05360aac19781310b3a04e41a68a9906720bbc3c08197070a422a001c3cf013206c44188bad069e0a6c15581410006167409c834d07120ce40f583850522137c28a84052305000e5bb8d2b069e123c04c823b00520bcc418829b0f361ec43da87e10fe2201c15a802503e2069c42c800308de0014003819f066e0cf41ce811c800b02645bb8d2b04760d3c24782f300521ed440387b10fe21e6c3f08831053607046169059015e047403a815f1259000e0018073000a25c40e08589185a475215ac09900522ddc695848f04760bcc3cd87e10f5a0504418829b0556179c3c081970712069c230885903d60eec1c290e917b2067c057857708ba04740398e1e82832ddc695834f091e026401481a105e62eb414d82ab12fa01e42378a8b0c122a5c0a084f50b4211840d382b510b2411c12a8fa68283068454b897d065e03d4155918116ee34ac1a7848f013208ec342802905e620c45d6829b14da11742ae81410272411c81b88db033e13ac55084ed9b06141a275c23b005220c45bb8c2d0c3a416442c880709da13ac3cc4609834201e44be846f15161cf45bb8d2b069e02642f390a10c12185c39246098d0a06c45508e8d19a117861a6846185360bcc04c802916ee0d3c695848f034e216411d85e7175a0ae427e845d08de17844b2438981322ddc695823b069e123c01481a105e620c45d6829b120a2c4c1808bd905720d3475c846109fa0e22237c09916ee34ac11d848f00520bcc0b5879287d70424086856712ad07860cb81e0871315dc22e41e189a21204384881506a502665d6829b069e0af401381a105e620c45bb8d2b091e050404c861703c20e243cd8eb90fc21f3442c8673066e0cf40af80a307d60472230cb771a560114418829b10b200dc33990e887132eb414d834f057a2ddc0a08d2b197603d4022883104663ab419e815f014611bc2c6811d0fbe20ac1c48ab907320e2c2304389975a0a6c1a782bd16ee05044188d2b04660cf40518ead02be11bc2c6811d0fba13fc2cb838503c20e2465d80f505e60aac1808c2505ea07ac26f84f5070a1cf434c8665149a18244ae91051d522fec51e46998b2e13d41c28a9d12e23aa469b8bfb20a5137e155830103d60bd434c446f975a0a6c1a782bd10622ddc6958233067a028c08a8ead02be0e1404c81410d0a0e2405d8cbb0e7a0aac2378301184a0bd40f580c30f8e1f6c08e856f0b12137c34cca1316d2282226fc4df14760fdc332c2910a2b1e0447544df8c5618a40e2842d098b40cc05c446f975a0a6c1a782bd10622ddc6958233067a028c7568141197603d40228ab907320e2c06187c91052118601b830483c32eb414d834f057a2ddc0a08d2b05e620c427e80a703c208cc756833d02be15dc6e041e1814e13f40a0848f004e131204ccbad05360d3c15e8141004e026427e80a701862ddc1a78d2b091e03d4179883105361f1c3e687db0f3638a41198ead154e0cf41ce85770239026614d885916ee34ac021866d175a0d3c15e8141091e009c0d080f505e620c40f08975154e3ae41198ead067a028c308860f0f2e1e643f087cd100e02641f5c58d018507865bb834f028234ac247802705e620c414d8e291c061e6c3da87e10f9a201c23790590b1a07821c4c1a1069e2eb465d804515623094523829b057a03d439e832f0556460405d82ef071242840cb90711b0211a21c4c5070ac233420d0c2f310622eb45bb834f053634ac69d8bbf091e0e2427a83eb0b26068415e802708c106861f5883116ee0d3c02280f50dce34ec5df8d2b091e0bcc2c980290f6a201c49985770fe60a6c155832f10b206840f886651f610fae1c484f516ee03d4695848f177e0bcc5d682ab09be0fac014851503e20c040dc834d0ae7179c22e451587d62ddc6958695069e2efc69d88310a29137e5bb80451a561a1434a834f071213d42478bbf1a760bcc4188bad053624ec551862b03620af40a084618f361ed43e6880708dd0e265bb82f3008a137c49d80f50dce29bc6bb87ff0fb6168455c8389069e34ac4188bad053601e423082bd09fa02f40f0885901320ce226fc38916ee03d43738d2b0d2a2efc1a78d3b10620fac26f8a7300f214562308139206e24cc0cf8b73100511860148b771a561a541a7848f177e34ec179883105361e6c3da81a70fc21fcc4038859038224cc057846089bf0fac0148b771a561a541a7848f177e34ec1798831175a0a6c2d08d770f6a1f6c3ff87f31266)) (q (ReplayFast.packedGroup 6 0x272400189950f3212240ec8003132a0a2c230898d012a024c1ee884318be3ac42328990892f12240ec8003132a0a2c230898d0f4a0e3c4218c5f0f423ac472a8991134a11960e78ca2810b26c40428777138a165c30489a51352194c6fd89a0810b11844c6829113620a2c23289c50c1226a424b8597134a37ec4d085410e3223342c489ad08c226340428991000a1cec4cc41ab835618aa24bc461131a122400186af1a521c2c24b8631038a07ba232c461131a1ab476c8c17091211844c6829109023c1c1208ed9136212345a68c051c76182423289a88f93134440a85f8891312246aa47a580062654145809501260e3c1ee47938aba107a304c5370c111a6626c8ccf17523a7436e8015031e17fa244c4890c6e26c43c98489133a18dc4d886991392000c4ca828b012a024c46b87a707ba1e661c3873513311e4e1458e550e3226942968647159a26d234cc003132a0a2c1c7910d107e2cfc4cd879f1ca518de2b9899d0006265414584d90c6e271434c89c9071e443441f8b3f0f3e1cac4dc4699933a15cc26c86370e52271231bc28b08c2263431b8843107e317c3d08b3f0e3214b434c89c90ed21d766678725975217e234cc647136a000c4ca8461131a0e3c3cf874b137218ec3518eb123ad18de00189950516025404983dd1a620e3c237c46f1331168e31b87ea891319344de8461131a0bce14882f2825f3b5c09783618d662d32179c3271779000e001899d06c2264414582f30e32235c3d39189068a2664244872f13890bce230898d0b4626a429c89a1009214cc4d2852d05e6191c32689b517ca26f22d1c2f3000626741458461131a03ac64088a50b4a17342e589c9002a3d941c28dcb22190bce0018461131a26c4179852d0a8214dc4d08cd313510bce001899d051611844c6809501261c642d188d70d321e9c4d483dd012f0e1469b4003812e26a417980031362182634c85a3851635c2001c461131a168c6aa830f0c9a1c944de89c505221e045e18ed7000646421d1c197061e159c43a804908d246a40738b4900d6053c7b58015099a34d46f242f3812e26a42d18461131a14b42998539134a268467391a91eb5025e30489b1074611844c6830f06c2264404b89c505e6342c4cc40978c1226c4145871911aa025c2b942f385160bcc5a746098e4a271430480038b460d844c88461131a0e141d283b11ca226644e480030c9a23bc4de892505221e0424086a313711c962d18461131a193432989bd13421ab476b460988c234dc4c645a3809e0144036806f00e201346cd43a388c2263429b85410a7a26a44d089a501d634dc5948e17071312ec72840979126024c04b83a30e4a17c21b0c461131a0e241b0899c871311844c683090712168c4d8828b0eba0254049809711aa235c44987a70be246241ee8343070a112416c89a513521614304475d87120a2c38c46998b4e18262d68d068b570c247974389871226a429b8533136241fc4d2438988c2263418484c9071226c2145c28b133a0bfc4c882ef08c2263432385aa879b073c28a428b8ae60f344c882f5132a0a2c4e2877708c226341488653134222fc32389b50e561ab43858ed309aa2d3445d43a38e5227242d4872d13590a2e1e6899105ea265414589b10c1227241d1869919050e8e14589b1079a264417a89950c1227243928093012e17c414589b105ea26541e782ef00de01b4448888f111a2fe40018b3f13321d343a48d0b074626a441d85370fb218e4743472588c2263429b8541135212e44d046998b4a16b467946098e8a162468343cd88c226341b0c0e31aa90a2e1778461131a18244ca82f505f226444ce81970d320a443c08b6905160e141a1836f06e60d8426b89c50d3e27242ff85a502f61ba47ea83cc8d3f135c3c08b61175217fa34cc9bd08c226340718d428c3b1adc65441998eda0ec40cc8d8c8c1315cc17785a313220bfc4ce8461131a178614887810569168e230898d0b46386c2d5cf2f1369168e230898d186e15ce32689bc8a2b0dcc7d044ed995a16ac67f446188c23a1226fc30708be2ea40cb8d0088c311844e281d309bd13ae2d28e1688c3118426fc651137912261ab918888df1cd44e4446180da01bc0278071009a0144230864b1bf9118639e84610cae2682230cc8f09522bc21ddc4270a0903ee07d9188871314f42a089a51e1226821a6c96d197e25a2145c31d1825068654e853d14e505ae0228cb882732a9c0228b0a81eb0a2c0354099973e01aa022c04501321dec4ad409991fa4254022c8fd18a2158c4d14007a0d61ac2002c0f5004a00140228e0e800300a43da88b10f5a06cc70f80bd10b200040db400581ea01140128ab9055607c409c80050342419c2304005827207c407a8025013200a4179883116ee0d3c14d8a9d0b1234ac11d848f0f36069c3f0885902d60014003819f20b50ad633281e11ca1068607a802503422ad404c81b1008a2ae415a8ffa867b197453042b5852210120afc4170a1904e607a81a1004a2ad40228ab910622eb41a7829b0556167409c834d153a0ce48338fcf070a1992012c02503e20cf42d082b4804b057c0398bad055645ec6b480250712178219ec15f16ee0d3c02280731a561a1404c8831175a0a6c19781f1056a167409c834d067240dc177848905fe0e140cf8a3b12ba29042ae8de9147a) (q (ReplayFast.packedGroup 6 0xa2c4a8409381d607bc22f408f930205bc4c4805912d2257404782f9060625544a690cf0355023e4c082cd12e2191c4ba809305fa2554047805912d206ae18d81aa85fb232c57a803b00720b3c3298655183e25844a6840d12a10b364ae898100b225a40b7898900e21734867873512aa25641c382cd0e522612166c039130200ec16f882711ae317c421895d15b60d24296893907b107be04d848482df02140b78955059a25c40f782f505f20bec4a8895d129a0a2e0718073218d07be047803b0c8e25d40b7895500720a2c16f8c1f071e07bc4a8428b807a00ec32389751046209c44f88d717421c644bc86530a7a1a8c1458960859b05bc4aa8071007600e401e82cd0ca619543238961129a25d402482fd069a0b7c4118c5f113e23c45d089790d463274380434d870a0e3c5b4895c85fb255417782f50a2e2542166c4d9035505be0d5805912d203ac2aa816f103219544a68ae3031a0b3400a42e1862a218a0b7c05912d2155457084510caa253418a8d371ca205ba166c64d0caa25f445f894c83df2574039c1cf059901c603889810c8e01cc4ba40fb86121322039c071130201cc4a88655211e253204ac54718f101ce038898100e62624399896d0c9a25f43b4876101f625c2039c071130201644b4809512ba01cc17a830112aa2534326897d0ca612e44b040858c9a25f2039c09512ba00ec01e808512fa1e043bb8971130a07bc46688d300e6227c1a6895883df01c44c080938c8e25d438c8e550a5a15040498964812b1d14038898100b225a401d803d012a25c40f7808512fa1dd4170897917421b2c44f88f30e9619541c28d3712990216038808485c301c44c082ff079e26143c282e1119a001439c895885c301c44c0864712ea1a8c02c89690e3214b4329865503fa18ac4b0894d038a13642148f5301de03c440c801483df02544b8803d007601c44c082ff0c8e25d44aa83cb103e208c5d6889f174219344bc897d0d461dd43158985036232c204ac03d007601c44c082ff079e1d142f38787012a0f2c0f78822812b0f3c3a280710bce1e1c1708965012a01644b4803b007a2e8444f88f309d63452170c3cf0e8a01c42f3803d0076260417f87871caa234c0f7c89f174202563958978811f19544a6407180e225340f7808f00e2253417082fd0efa025217ec745129a01644b4803b007a19444be8f0b03722c6417e834d97421ce44bc42fd80b225a47858971129a25444ae82fd130a228441383cb0b2e0f844b242e180e225340e9809483df26243b180958ca225f2047c05917d625a2038c059231e25a202cc07112da023c4c480591de225c404a875f01f50256038896d09d200e401e8059012a147c43b8827011e26240f7894d0ca2195c4be869712c107be38f82ef1e0a311c1e5895080b3023c4c4807112da13a401c803d13021934329897d12c207bc4c2834d00b237fc28f8f710a6616944b88edf12c901664c0864712ea19344be808f131219544a681ef130a0b84357886f00b2254400284618e6a256202cc1cf064201621a6c7690b1225c2170c1ef130a191c4ba865312c201c44b6858d05172f1c4b241ef811e1ca44c4408f80e225b4274803b007200f42da851f10e6227c5d08979011e260432686530c8e25f44b089750d462f1c4b2858d0e562612047c03d00e225b427480390b6a147c5fc88f1011e25c4635897d03a603ee2c48984811f00f4038896d09d200e42da851f17f223c4287834d007a00ec038896d09d200e42da851f10e6227c5d089790d7e1b144be808f12ea192c72f894c811f1dec61481fd17be1ce404740958b6a169c0228ef112e101c60388981012a25c429b8733131200f401c85ad0a3a00ec07d41ab8ca6258204ac07113021ccc4c4850f007600f404a89650a6623ec07dc873113e2e8439b8978812b01c44c0865312c223643238974810b19344c04071813e01c42ad808512fa1914327897501272b344b040858822027a038c09f0e6626244b885ad00e22fe44788c6b12fa158c41a895518ee30044ae40718e6626244b885ad013e00e401e851f0a3a1c4429a8961106a2554038832b172501c64c4803b007225745ff838f05c101be151899680db28342998a0e80c33f9c528853f14c5014664889f8809f18a4560404d9516074c5464003809e269402689c50006270404f858d13590136026804f800627042308e64809b000c4e0809f135a26940268585136101360018e7d1381000e038806f00da0144026804f1b3615cc0018995051611844c68095012626940f7899d010a1a1435686af0d62271407d806106ae26644c881cf01aa3ff2042c0850912000c24b81ab1391125e0f7899d08c2263424b91d683571da40d541ef810a122400187810f3206ae69481ab03dd1e6604989a5000e021231bc8cd11962ddc59f874118361d2a1a9c6bf0de60d4c30185a50a5a2d2c3a446098d5a2d348804093810a11844c6848900060a2c04987190a7e26842378636892f12240ec8003132a1e941c790db108511be1488e9d04eb09d41334093810a11844c6848903b2000c4ca828b11962bd4049899d05221e045e1846f188a26641b1911288df272468387290b1a2712049c8d70f4e232c57a848903b2000c4ca828b19b21e942374085936202144ce84971a0e024c2c289a4812726c4042899d092e) (ReplayFast.packedGroup 6 0x2b2c38a8abd159a2bb216fc38b1e2109a638a8abd159614b4566918c841f012418a81b3002a07a41078098848b039c57141b380920c540d9806b00fe109c10781e720661bda107c20d048a083a0d9c42f099611ca0d2c1a51522002454683030e32232c57a8b3f07261d340b281b303ba0b7a0d9c009151a0c0c38c8a910726232c59f86c90e9a169453a88a5142106960048a8d06061c642f38a9111962cfc0d283950f8506960048a8d06061c6454888cb167e2dfc3a68a290b3e2a440048a8d124e1f841ac881b0d261ce4544417986b22db440d41079d8a232c59f86c9119a2ddc2d084e10a662e343d082ed15de0e4444041058eea2a3c07c8c8f151a13642b383150092130445f8ae30326063400a84bd212201ac5a48647130503e65328c8f151a03640758a750c3214cc0828781147e03e44ed8315098230dc21e89f705fe2d9a07ccc8f151a299453a85330c32036426c8567060623845b385a5087a11c407c85fa820b323c5468a6501d629d406c84d90ace04144ed8cc70bf228fc2d2830311c1041626c8567098222fc0bc85f8814f1a5414081a48013029c4ed80090c962a1a053c009150e231c1f64009801228fc5808965001228fc3be88d0813b25940048a3f0ee61df43b3877f0c162342004c00913ee0f946338a52809b1b340e78b4304d2041c64c400992ca013402287631de2002453a855718a2276c04e8105136d02764b2804d008a1d7c757400986f228444b2804d008a1d7c54783571de22a1405388e31ab231d40d883f700122e8c2794009814e238c6ac837914220a644b2804d008a1d7c5478ef1150a249c2cd83f70b2e167465b89db013a0022053c965009a01143af8a8f0ec62a2c7788aef07ee1a1465b8bc71b21002627587cd05320bc41ab8d5918be2fe464f8c750f46030c0d98009014e20ea1f2c965009a01143b188c886f3259402680450ec6236c545404d87ca15a44ed804d151e405c41a837913ed0f964b2804d07ca2a2c3bd83f687cb15a46914379879e249c508864103ba0fca134c1cf06460834108826906f230e41f247718b2e2a122b4ccb7009a31442b483f6809b1c540268745079e1dc48c789db12ee463c0e982788ee31c540268d230ee2284438a804d11b72c7c6b947718e2a0134362874512ca1dc46ae8a751e4a23c462888c7196e2fe4296861911b525966d08a530cae332c4ed49618c9a2a323fbc6970fee078a4aecb4d1949256e10b821508f125660bd8c2087030e04230495594a6169c52a49538102141a26dcdc314f91246285843506dd0dee10c87de820b04141bd448d9aa2123424884da926710d449949519336318476d494d939a27c433389fe928f297c54d85410ade3a648174407880e3e8a048c3bf0121149e29380d91b7d18be161862e928319544ea450da22a28120a8c0d102a1020e2b0850c806b00d40414939839e0c244a049338d5e18c2496caab13fa0bd450b408381062aaa48ecab7185a2a8a45ec0eb20e622f248ac1ef0f892436349869108c1241654c8a7f1f16169c3998a8c91fb16043da858b091123ee6b289e522ba286a25ac4b51a31236e60c8a5286ab0d54811468b8d16294246ac31f123a245462d48b185e21f6c62f802c91531d8423048a187da2a1a448c5db08c1139e0bf83dc80df2a046c98a8f14be139c53840398c0a3c42001c03900dd000601c800300010b0600182c0834f000c0d3488f80063ae2446c03900063152444c0390006381a025c0390006012a440c0030072372223cc003007211e2427c0030072213a41cc039000620e21f9c03900060fca43bc0030072356a439c039000622a22eec003007217720dbc003007206da176c00300720bb220ec03900061072431c03900062222103c0390006081a099c039000604ca0dfc003037d20ee01c800317a520ae0018d769053000c8e74827807230c2006c039001900b601c80030059208e01c8f6e902b00e4001910e8f87000c01c87c28fc300e4001890c8fbf00e40018db48fb7000c01c8eb68fb300e40018c4c8f7b000c01c899e8f73000c79b47b58072361a3d9c0391d91059e00181668f6300e465e47ad8072387a3d2c0031c551e76001803915b11e6e01c80031d511e6600180391b611176001845c8f2f00e40018d8e8f2b00e43cb479180721e423c7c0390f291d8601c878e8e3f00e40018ae68d2f00e400187bc8bb7000c01c87b88ae700e4001879c8a6b00e400187b289d7000c3cd449780061ed202bc00300ad122600187b0890b000c57d446180061eb21afc00300720d7a1f0c00315d50f463228b0c8797032405c434d9482176c51e42fd83722c6217dc4bf0bc90b3681e8e1913bd07be8268a3282df065c2aa8ec282531dac5b04093831603a4086408fa2620432042d15f14f901c625f8700807b195401e40598b9604a201ec0e31cb2038c01e831d058a074486a898f1d5500f601e836f01c60dc45e786b11d5500f60718efe8077065c787403980b225a401c807107a100e64c0807100b225a401d803d02de2624042808f0e6225e43068093035619544a68327052200e4411889f0c861afc32986471e0e1c2469c896112ea1ab426788a7232100e64aa803b00720b74150846083570c441d88de8812701644b48093129a0bec180895518762542049c05912d201c4049895505ea)))) (q (q (ReplayFast.packedGroup 6 0x2a2c26c84c108a2245c5488949002a22fc5088955147e11bc1794955911a356462f8c9f09f200b24a4c5510b9e06342fd491789b21da42e68ccf17de063400a451780122a3426488e113b601241908517121f191c54348e180123852264c009151a0c2c26487889123194c529486b8e462a1a3c4c65513b51c8e004864715191c7600489608d9b1c644658b8d0b3e2242330c31900dd032e2828507085e032c035465b8656194c50d455f8656191c50d432b8abe158c19587228abf283418c833b013e357a195c32d139e0cac504832513d6158c38e886b143a2384399865b0f121b3450a855f0cc11b362b1906d065a273c3588bc71291196e3998a1f0ef6286432d8a15030a1b32470c32d139e238468d486b8e5a158c62788e1065a316c4708a19065a21aa470c1d3143a0c64506856314221c743bd85891425198650581d3143a0c645068cb70cc1157e18c8a0d0abe31448d648df886a42ea46dcb65228923465d78a6e90e72c9c3da47e98fd216442c6891f09091fa64938a65071b167c242415791ae1e9c4658af5071a055c1ec415987ae05641ef41a794ca16842cf8b77124e21640d387408ccb0e94332477d8d5a1bfe32e8a8684af1df42ed88d70f4e232c59f848f0d26163449385a109d61fa418c86ff110a1cfc6f088730b82238489783d904ae0f7a3bec77d0b1a1684493890c8efb247c3be8a64919f235c3d388cb167e1f8423084850e96213c3f291cc91930be414c88cd175a0ae446b87a711962bd407f91270912028471045ef91e223dc3d087a70e3217bc1ec47658eca0cea450c1b3117e0052440c0cf1629207619388ce8f470c1c26b84d11ca238ca32fd01d03a62e643bb8745103a42ac32f901d0eee1d14359874306e60d9c5e690f722f636bc0cb87a31a21207680e87770d7e0a4419391211a722d3232fcb4d0e861ab432f916a8f47407435f87a30d6636523d1c7450ace45b480e81d3173225743568f328c7f0a448894375832e157468883750c7e141a37ec3f90dfa0ff23b7c64722d51b8626c87750ace180c0bf8193174e1c1c3a1827b1ba90f863c082911a5a3c1a0aec15d118e0c6451d815d0abe2b348cb415d9bb60c6465b8a3a813b1d940ae86e10ab602745e5885482bb1044370409d8dc210443b28a090ede0a6477880450dc2156c3fc815d16321cec04e873907c11dbe65b86e087c329147268a47122e1dbc2da83e114791dbe34490a91b4e1dbc47743e18c1a16942dc85b70f46148c44e87eb087a190c27784f107c11d96370855b1642207477880450ece1b842ad91570ec920ee5998d3e8ecb40fc57c8764903b1b842ad8b210ece20745e5903e903b3bc4022855b0ec62de458647678dc232dc37084110ab61d9a3bec59312191d9e5668c0c830b06146be476586ae0a641c78763005224dc5da89068ec7362443146e1813e1b821f9c38f07e51b8618c8a3b0dc21c3e18c89d70ec629b4647870e8ec70c647fb46e18632299477880451cbe37b43708a0d1e0a1d945e546e18632247c1c788b1231e1862360cb8b0cee176a34acef1008a14b42a78c9714c5191605082da80d301a43704627831a039c088456b802a13442e590d28833007489843198832098c18c8c0d2296106218cc4190aca3bc459083188a0715947788b431e52316a26dc7391799115e62d8c0c823b04743ee871e883313d402d433b9cfa01ba046c47b08ee0854454406f80de231c046431f863e061a037c06f067510562a48c76863f14d43f4420589760ba403dc17b00f502367ca806f811a106422b8abb082a081418f809f00dd0c7e1028a5f063e10447cb4457863e081452f84570ef63c148b24457840a3e6218fc31f143a20d4578431f811a106420a8a9b14962aec540820514be0e3c18f89e7196e40445fe4419840a3e644579166882b463c4f3831f840a467a18cc8c718b5081658f808d157628742b588c718ce2c0468f89e7160a280c52582ef03ba323c14c8a9b12a22a3c102906d05931ac45e3408d811a231c46f412b984e2074611408da2ce1ccc65b8eae810302044c3831906561a52040c31909b62cbc26d86c106321cf42d284191aba0114322860b0e760c7c3918f0123d2225416480810a06023470e84150b0604ac044845685930c7c16486270a15106626d84190631136e18c84db18d2357234acb6b0631136e18c8733008a1a5419488af09b62e4c32791188d2b1ccc0dc86cc8c8b3e2432284da8ad3200438f431986321d9c6ae87630ad2136e26d8a968ad30c8c328856886471d9c00483191aba1d8c3be85a7152e1a5402883230c9e25545c989c28f471a244568ef28d2b0d3415583190ece35743b180090efa169c54b84e90e621a545d9860d11ba1f1439a911a8efb1d9c6ae83190ec6243c53e4773817a02fc4544767994e1cec58c8733170206e237bccab0d051b3639d8b1886330c6434a86c18e621cdc6ae4319869a332c6bd8cf50d9a35743608735163233d4150834d069200242b482f70c1a336c40f8831067215f418c46c1870e1b02366cccb0ad21ccc022871d013e157c32b91188ad327742b489d88d2b2a5453d85698b5a169c0228733001114de1da913489e722847fd874911e22fe464b864714ad132e0da82b687db03241f2d131021d03de068832701ed0de618a903305d109a613485370a5a) (q (ReplayFast.packedGroup 6 0x28fc07785a5027e28443208bff11de23dc5bb87a706a60d5c4fb88e10a2e294a1a9c74107ae1a1413d82fb8e0617cc382413f80b204fc0758009151a3d943c4417b841e28fc0bd89f704e704ac0d6c72f145105ee4b6872303f620f4543413f92da04fc0048a8d02f61d5c0d68a5304d713646678788835b002454680ef027e05ec3ab85cd14ea1bfc0048a8d041e28fc1df8a1105f20ef4514826b1a06294c29c87030d0a1ab48e48a8e82f704fc139808b02f6083c51f85e5035a28a41e2812b1b7227da0d6c009151a22441c28a91041e28fc2d2813f02f6022c2f2872f0e9a23bc5bb8a8f04d603bc26c87050d0a2bbc28b89f6827f0e142d28ba900b22a4438e8a8b10d6083c51f8b8f030503be25f847d00122a340778a9117521b7c47f40ef83f6083c51f8009151a11bc35f85a50bce249c0778a290e92322c47888f70f421e9c0d68a8f07be04fc1a48c5d07ae1a1411c848f04f61bb422e8a8b1df2211452941ad841e28fc0778a29025627dc3a2886b0e5620f40d640ef841e03bc32082fb0b4a1afc3a788f10f4216ca17dc46f01de28442d286bf041e19043a788ef16ee12fc0048a8d041e28fc17c8745035a1b941368271041e28fc0048a8d0c8e194c5438a530e5e211454786850d622bbc4fb8353028a0daa077c009151a1d1425f86bf0b4a1cbc54783df0e9223c43d087190a5a16cc0d68d570dca191c32982fb150e294c7b28cdd09b21484077842908d516ce0048a8d041e28fc326864715162a1c36d8059030511be3aa8a910d7e16940048a8d0e9223c43d0896d121e00245468775151e0f7c1078a3f0306194c32a8a5313b637ec532851708de27da23ec277158d0f8621a8628841f25b4107878107c21bcc2d9847d0bfd16ce10785b315221b7c5d445b3841e0f841ff8a8f07be1e040048a8d08fa0d4a1ffc6f30dea1e043598ba7169a06541ff85ff04ee05ec25f801488fb0f840048a8d032a221a1f0c009151a23845298ed70f110ece3c08d4912b90e061488bc2841f083c38e8a8b07020ecc1f081fa876b1364380436184ba0d821d9c3b3150d0e0638e8a8b070213642274381876a2a3c1ef871d15161e040048a8d114227dc1c0868507662a1c358819506ca180c514852d1dc90ece38e8a8b041e192c5b489da87031c7454587810e010d8633e867f0c26122c252838108f903d63bc8b4d0b660fec0ca80f4841f002454688a113ee0ecc10782f506022a3c50889db0ef239441b08a8b0eda1334441476d80122a34663888286c31de414884d11f5e0d8431f43b3870a22844fb85e700122a341d98a91076a2a3c3b6871d1516134426c8e510752294c5088a29198a001440f88cd11de335c77087190a7222223b6c77d00122a343b688fe8efb002448b8a8c8edb258438443b592c21de44ba871d1516002454684d914a61df46ca43a9874e0ea21d9c961076a0ecc00a876d12e225d6384896c92e3002454684d1099a42324b6c71d151525860048a8d12c223fa4b2c00515a9258614881fa91c300243298a8c9143002454687890e3a2a2c0048a8d00e6243a443c6b1121d187630e806a89a7134c663482b832e1574688836f1f351be672785db105517b632e8a5287bf07ec10782458e46423c543420f80122a344fb82ff06020bd44ed83df142228fc22780f78ac203dc122820e8bc31584450424583160912227c00911222a32225c2610fed0f7e4e18009151a0bfc51f830113b60bd450885e111fd097e1488c1283f723844ed418380122a343c4818300122a3417f82f913ee284402fc1cf1102017a0c1c009151a29d438c8ec50a5a14e45328acd14a504d61978ce282571c741a2829b065e002454682ff079e04ac5488c8b02aa324c5bf8b97023a0f641eb86f9109e09643e38535110e04d44668965175a20c42df82b90f3a3f6c0c18c4a826b0024546812b15220cbc1e78c8b02aa324c1a282ff16fe2e5c08e83d90e3219540fd411d868a0a6c42188411ab220c415c83371fb6097c0b080a3026a04720fdc009151a04ac548832f079e322c0aa8b9716fe324c1a282ff0df20f7c0fd884107ae213c12c87e310160a0c029818683f70d1414d8831066e3f6c12f813282ab0d1414d82ff11e223bc47b8d5910621e9c61282b9066e3f6c1ec80ff07ae07ec09d825302aa028c5ce412b95160cbc0048a8d025616944b08a850b9a2ea453a844b050e1e22095ca8b025605fc1978009151a0bfc3948a8f000a233438c852d07be2a143b4860109b222421efc5ed12c104ae1a2832f00122a3417f8971089e1ca4547800510820f7c13d844b14ea04ac5328e55219e2a12227ca11184e25b4420412b94ea0cbc0048a8d05fe113c54289610b4a25c438c852d0a4a385c06c812b1421113e0048a8d05fe2d7406c812b01d62842225c009151a0bfc4b2844b0e322a1429685390ed2294c26c8c030e121b7c5d4844e92cb25944ba897692f3202c141497780122a3417f8a2905360d144668bad0572235c3d388cb167e20c41e78a91191616f41eb83d91fb604ec3d980a31d2125d65148971919a25b60028da492c328a40048a8d12da29d44b0844a92db002454682ff12ca1c6472a854114ca25a652986471bf62a1a4b2ca2912c323344658005167e2a3c5bf89498e522a4248bc78111fd11be0048a8d124e1c6429f8a530c9a) (ReplayFast.packedGroup 6 0x458c00dc01b003e10b480b8cb71be1006e04a80b5038e4294110801b009a32dc0f68341049a18aa05ac0b50a923d6a05ac54920d9025689883cb0037152400d80b5016e025413f401b828e1cec096801b02ea2c5a1a9c31906a31cbc03740e19e3e03821a3c43d049d0b162c48b02828f051c661404d906a0132139c5890e8227e41ab8a40809b1cd402642618cce29b2026c09f009a1cbc037831907ee098c5368c5b1a9d093e41d8908809b1cbc0378319044e01345788a3b0ef6311c122c76513e501360378319009a34320fdc735025501360378319044e2bc45e58f0500de0c642b2877b0ece01344f941ad804e00a415f418381860af209fcb19146504ae0228ab881df11ec23b88a880130a341274001800227dc00480ef151d041e1ab82ff0e32206c2ce859b11961e843498b3f0fb612142fb8391027d02962f7874a801300240d64001801228a4397800080eb0294322400180020fdc0838183025619045478f6d00e904ae0fd812b039e21aa095c30b19460b140048a2900020db41fb400980122a340838a3f025627dc1308303048a276a135c00f18c6104a116c38b0f660f543ee8485045a3a92132c30b001e318c5f14261820e28fc0048a8d00022a1409589f703060e2c130874d11e21e8472a871914ca3db41344261820e28fc0048a8d00022a140d38347025627dc1c58745124e35742d885af0bd217ac38c88cb11ae2cfc3d38c9307ba096438f87a51eda29920d3c38b0bde3b3c5bf418383061c8c54381a704c227da0c1c9490305098623281fa84af158463c420f88a200520ebc0d31f91069e0838a3f0256338a0d2c29f0f1d060e00083f6827f04fc2d7871e827f23344658b77167e0d7c3a44107820e2a3c3978009151a243c09f81071b4904fe0838a8f114228a40048a8d000206e44708a530c9a2a2c3bb86ad05222f145a68742820f22844fb80ef80022a140838a29000a165c46680ef14c9041e0048a8d121e1cd4004810714ca03bc4658b3f0e3a2a2c546813f1121056e1308838827f2a44000843303fa37e45448d5d1a2903be0048001150a2a34077854112d209a209ac6f12261032e2b080ca820f00043b84105873e3c6a07cc69306a2206a079c7d915e503be0048a8d07be1c6204bc26506c101d61ef8001150a00245468a7504d22e42000c009151a19340048a8d027e13d41078a3f151601d41ef8723150e000454887350e6228a4544834901de29d40c1853311ae206c3d386930b421fa440680970caa1b5a04bca8b00ea083c51f8009027e1c8c54380ef0306168427a800115221cd45148a8d0e622a241ef834914ea14cc40d86930fd21f944658bf301e6179c89784a71b9e056c12b40018e462a1c545807507be083c0048001142204fc51f85e7151a249c329865514a6276c04b80ef14ea060c08380f9127227da077c001142203bc4524097820a2a241078a8b0002284451f88e311ba1e8459f836b012e2492082c20f151600045088723150e1a8c03a83df001204fc27a80ef147e179c546892703f62e0c4fb810714ea194c52984d90a9a04142fc40f991ae1e9c4658b3f00ea083c51f813f0b420f7c27a8a2919160d241354075951e01d41078009151600045088a8d147e0bbc18182ff13b627dc41e8c370bda2a1a03ac7291522083c07c88cb167e01d43978c8a81f300045088a8b0eea0024546813f09ea03bc7628ef90e3229d4529852d03f6136445f860101f2132418a8049031a20648c240758e522a444928d9e80032a2c0048a8d041e28fc17c800113ee04d438c88cb167e069c03a8a8f0e561e7c5444075841e28fc545800113ee069c1c78009151a0be409f81350e32235c3d388cb167e23345bb84f50bce249c2d08bff172e09ac1ac807519e2167c4674075841e28fc0048a8d027e13d417c8a8b000227dc09a8719119a2ddc4658b3f11ae1e9c0d3838f0b4209ac1ac8b9717fe1d142f38927034a167c2308485110a20342df807503ad09ae1ec874107ae08e43f487b2834f113c5488729151e1da40048a8d041e28fc17c81350e32235c3d380ef09b233841a4838715ee0f6209ac13f00122a3429f8a530a66145c53a400180022a3c1078273147d00061078a3f025628a40048a8d05f204fc493800112aa04d2000c20f147e0d5c14c8009151a0be409f84f50e32206c46685a10b3e2eb464f8c7509fa08ec00081a682f71fbc0e0413f80122a34448800904d62a32065c3bb019503be0048a8d0b4a25b4107817b152204fc1a9865501dd0dae0048a8d0306243a1a9ca3f00122a345088bff11e2191c3d08183150d03be07789f7089e25b44ed8309861230da077c44f01de0f7c1078a3f00122a340bd8a91027e29d42f38927020e09ae53285590c8e2b3454340ef841e28fc0048a8d02f62a444b6813f14ea169454780ef14220d4c13582ef06060bfc4ed89f7186e20f46b784f284d70d4c547826b11962cfc1078a3f02f62a442d28b7f03590d4e547820f147e0024546813f14ea14cc532872f145204ac83f89f681df2a3c1078a3f00122a340bd8a9112da04fc53a80ef0b4a0b3c17c83530a72294c39789731ba21b821a9c17b1522083c51f8009151a0be42d2826b11962cfc5ff426b80121c64546417b80122a344488009151a25b43b4826b175104fe4b6817b151e0f7c2e68a91041e))) (q (ReplayFast.packedGroup 6 0x3a0a0c4d0c7030b000c84c4175800629fc52e8a010eb62a8a0b6c735027d05760218272818b000c55b8aab1e262a8a05bc0031fe102d606280b8814f1b7c00a409f89b2159c392407f8006292432a89d30ace158403f8a210e5e417a03fc8bf0ace29042b08a3b065e0f24394886c80fb155451e8561147613842b38a41069a0c5479789ef011201f41c2809107722934510852f0c7218d46cc407d862a0b9a037c049063622fc037807f03ce01f425081110112062474184d5232501f6073807c80ff012410682eb16f6071403ec07d19fa40ca037c8bf009205b403e84a1099e01fc1718471081e08340e29032809b0bfc3998a410e522d6a025c6470ca627ec12b89f0808b0a846604003800614ec5968044800701140018b1900960134527831900de0cec04f80a7118a06e2053c04500960134527831907a601ba04fc045009a012c527831900de074c52d8fc5214501365808044809709f4022c045009a02da022c715008a012c0954045813e0cac0018b19008a25ac05388f0808b02d43a280b7008a0c8c6ae872d00dd029e04f832b02ba0bc40538003167a317c76d81d91ab22c641a28387016e25ac47b81750f4e24620bac00316320cb410481b11975057605380b5008a014400180b702ba14344788cb7118e2fe446189f282bb029c05b8cb7199627cc3af8660816f02dc025c7330002012c3948174816b463c0ae80b5181905d62c4806e82bb057439980010aa605d4627806e82eb1624025415d800601140538b19231e06e204fc0b5106a2c3404f864f0fa9027e41a809f0002161402540e5888a13a462940b7814e011407240b5816a32dc05b4147800a128a05bc045016e029c072c00305f902de7ef80b583a6011457840a7808a029c0e9901715e1029e1928d1f161a012c80b809f000216146a7409d8e66000204ac58711f9016e33e895b0cf5012e022804b00b6231c52a81d30a75016e022804b03a6432c586404b809601140378319196e299a025c04500de0c6453380030096207c41a87d68097011418c8a670ac6000c58c800517e227e2022c33b06323bc402280031632012c51d838b00b602544f9833b06323bc4022809f00022d0c296854f0aca298c5278445049d025604e833a80b70cec18c804b14760914025833b0632275c02d8503149e0984785805b80960cec18c89d71476016c17b91570655016e025833b063228ec4eb833b0632298c778800316320d24022838b1d9a1dec536828107ae027c41f88f90001012e2ad8b21196e405c04a80031de2011483c804b0eca2732025c00316320cec04a8ef1008a016c025818512990256778804500062c6480b80e480b71fe4586809500062c6419d8ef100b6011204ac55b1a49016e1a4838b078e029c14083d722fa421a025c33b052e0274118401b91e2012c61e4003816a1cbc037800304fa016a001c01b0006057403781d310a9006e001801b009b057403781d3118e3f7200dc01b06a6089a00dc563016e01bc19687390e5a0004001801b028e28f42748a45016a0d34026832b012a0a64390875f1b4e01120a3c329113102de0018ba502b902d604a833b013a0c643bf80b5044e0ca472e40b58676025404e834b0e1e0cea04ac0b7012a0cec18c8003016a28ec2ad8b4313dd02de00180b5012a0cec18c8a3b13de274c32b8297147102d604a833b063202d41a589f2816b0cec18c8ef116ea089c46a9162812b02540e9806f063202d44578b2f13e627347308db2816b02540e9806f0632000c4f79017147502560018095148e27bc397806f063228ec7ee90131d8d02563978735016a2f7405b81cf012a36ac00040b78e6a115a05ac06f063227cc3058e388007000c18c806f03a602d2001c0b70006051c0e98d12828f02dc00186171a1a02dc04f826307ed02de65b80b503a601bc05b80030c2e461c0a1c589025b1cec00040b7882202d61e88002810315a410d40038e2a07ec1a8804d06560e3c1e7808111e2356462f8bf9000602d405b812d05320bc459c85630ec504b639c80430d0a0134195838f196e2f1c4e68bf521ba2c1a05bc3cf009a0cac1c7808111e2317c5fc8003202e02d639c8319009a0cac00d809f14ca247c53586190f5200b434489f314da319c52790550d2a2c82001c3cf009a0cac1c7800301030c643a2804d00361ce4870900f215a1044040400391de2ddc18c804d06560e3c3a2801b0e721d040a18359016a027c8b48a65123e29ac5318fa51f1a164423d8f110006122205ac8ef16ee1d041ac814306862bbc45588f1113a0134195838f1d7e1d1400d8739065e30744fe89fb13ea242c3068ebb09523e344f8848b088a11844a78ba080371ce4026832b0036463c05a81d30e6a01bc0228043025a152405b81471486277c17b886516e20c944fd4147a31e1ce439a8045028e192c8554147816e463c7c080b503a601bc09685490e72006c021804d0e6a01148c78bdb06560e3c3258c090e963e3448388f111de122c77e8763112e2ddc45584170e82442433e86250286067c0df40b7816e04b600d80b503a601bc18c918f1f6902de20a80b5a31e006c2e34095858a01ba00fc58914cd006e00d801f016a01ba00dc01b016e155c628809f012a0fda05bc55718a23bc4590895f04f2204a05ac55718a235fc04ac46712dd007e2ab8c510632) (q (ReplayFast.packedGroup 6 0x1ed438f841b087e1eda2b1c12b063204fc1c5860704c20a6c2b18831066e3f6c33885771869158e0958319027e0c942adc8ef1885155e30b87290795154e32583288a9f0bc4162868704ad11b61788689058909c6540827f0bae29c2114c2611cd2098404887290a9e27cc1648ea080130a34697870304520734004422984e208a2164c46d0591153e50185498b1a027219dc9f904c20cec29e8dfb13e5122e4fc82610a7a1504245453b861e0a4456286bd080114be5b484108a43195403e42f795a20b8c17b8328821b0c9c201814f0219145e178865f165508160758ae1040a32b2109c29b0425144e02683f51ad22b742898a3d0a0622fc8e84513809a35a456e82ef0a1e194c51c80490982159c26c8e83097a11344c590910ace0124239914d00d610c483b450380b22292241c56f0bc9035e2b784828003035c0004125824a0002093c127000113ce2ec800089bf172400044cf8b8a0002264c5c3000112d62ea800089531cb40004321871e22c2063c321018d06ce2b081b283c31e040f0446b80ce39c220ed18b04c5074e0e982728133156404c4027804e1dca0dbc56708d500a601481b6805700ac20e44a78ace4762006c02b001909ae185826a88bf1dac22f44a38ed61a62250c76909bd11b62b08ce6825f1de409744218aba1ff21edcb53064501b603682e28773173c4a5432ba3060c92175cadf06490ba68f0831885cf46bc09f42bba27e09fa12ad15505e10836876827c83d7406c12b41e9a1d6098a0f3d0f9027d07567e7812a838b3efc1784181a05604fa0a2d06702550306567826281232b5c130407f85760c6203ec1eb0651014648d8322809b014417f804d23a101ee69b807b05d101be395907c80bb160c000404d9ad20fd402882ff009a07a40f3805d01ce2014819844d00922b74267846d085241da02ec05105fe2b7402e80511ad20fd417f82ef01120124250807f05cd01760268d6907ea07a402e805105fe2b746b483f500a20bfc1778647148601f4037404d80a20bfc6b483f506360d3451e82ef15ba22fc06082eb070a0514048801520ce01341dc847712ca28820a2c2ef07ea35a402882ff01820bac56e8049011201fc25040c195ba22fc024820d01ce2014267907700920714819844d03a90146750805115ad013602683f505fe35a417790670ca628e40608561147641dc073850f069a2904270814511e22fe432c8a3900fa03020a2ca411fea37d2060c0c100de41da060c8bf0092189c26c84c10eea060400a405187ea35a445f804905de051402880c10c4e136426087751d2a060625d85f881830fd46b4814500a21ca4833872f063627d44fc8c91067627bc02489ed0a1a0e2c47888f517f2224c32389fb1d4627cc2978e47087a03642388ae3098633ea028c0510e522812028c55513ea15844f984e113de159c4fc80510a5a242c373845b07ea0b3c39589fd1a2a264c6d38bfb11e223d4055886717f2224c40786470b32111c39789ed054e1e443b087d30f8e037c06081810a021654210414584aa0514398906713de0fd41ed89ed065614341c580010b4a242462189f5114a27e212ac14513de11dc1fa8d69117e23c412a87a113f20c6c13481ed0d462f1c2cb89f287b71ce40a2432b8e6e051212ac25507ea35a40a282ef11de23dc5bb87a70ca627c402485670c4e3a5439884cd0ace35a4024814508ee419c69a873913de27b46a9838b22661a142fc85fb065605fc382827b07b509561fa8d6905de194c4f880490ace189c25a8e94828b35a41fa814504aa07ee452805903d20ba20a2c14503f6000212ac1451ad20fd412a8c1d138e027c7504145828a2b5a12ac9f51ad20fd412a8000891727cc23ecbc713e1095612a8a050ca627c456b809f917e1da404f4255997e23c43298bf913e201242b38255087a3a2456b42558b6a1c5c69e414593fa27bc23b8d6907ea0bbc399906704aa11f47508049098213642b38e8308e6171425b84bd2122160c2fd814500d610c4734447d93ea0cec4fc8ff50b2e23c44f987a10ca607b475189f084ab095418d8ea088ef280c13f82ff14950ba6075831505d111be327827c88cf0b1422ec6510651115e382870105120a0205ad131016900964b5802511dd000e0018b98889f000c46d441580062342209c00312590fd600183f48823000c47d43f7800624121efc00312390f76001891483eb000c0fa43d5800622f20f7c00303dd0b0600182c08283000c0a0404f8006013a1e9c0031c790196001806487a3000c5c243cb800641921e4c00322890f1e0018e40877f000c8ad43bd800642e21ddc00321a10eb60018abe86d7000c561436180063fb21afc0031f6d0d660018e0486a7000c7dd435180063eaa1a5c0031b8900de00180368683000c42e433b800624d2196c003180d0cae00187848653000c4f2432580062a62191c00312750c660018a4885fb000c3c542f180062aaa171c00314350b160018ab0852f000c3c1428180061e1a13fc003156d09f60018a5c84f3000c53f427380062af2131c00314dd09860018a0084af000c551424f80062b0200cc09b075a0062122c2f90a2503f600180fc846316a4110c7370001082639c813e83f7280c2c489f883db1c6432382ff13f5074e18d90b4838f0c6c86340178e6600042c48a2b002e27e20dfc0490ace) (ReplayFast.packedGroup 6 0x2fc000813b0dce07bc09f800904c60b8c19186170e5212a409583990662065c119848f033908f63f588f107c108ce342823d04660cdc1d988310b4a30ba198c72906610f863388af2833b163c2b4413b827e0b8c236827f0e5204ac00484a9058a07bc178841511de38b205fc19d07ea0984171813f06320e1c004826305e20f841e5827f000a23bc09d809d09c6001440f86930c2e0d14171838706463ac41e4860d03be1ad41098811017e113c65843e1895204fc18c819d04c20d14171800904c60bc434284e30c1a0f744088c7503621884315825686eb1834371419d85c604fc18c838703de0024131800105e20c8c342819d0796095c1e9854f0eea1ca4254868d0d1e04ac27187eb106623c41ba83430e850dd619c83370232045c338821708c21d442db85da833b04fc004826305e21a140ce8b83065108fe77588ef082a12a20cec2e306320e1c1e4860d0dc6317c27188f1013a04ee492812a801300241ba823f0b7d0026178868500020b8c1ba83e100ca0b0c13f86910d260c6430b832304c20eec1fa8299027604ac04e87690e6a04fc1bf8387000a207c0ce8cb103620f2466c832903be00240e0893300d61fcc0988496833b04fc1918811105e0ce419b81170ce6086441487b507b904ee17182990d26185c191838f07e6218c43b87db033a317c61f8b070276113e0e087f110510b0e880872f0aba141c161814f16290f861ba80010d0a113c236827f07c22572227c68506ea113c31445c98c1a11145c3444f800208fc227827d0ac6171e3c0863e889f00041ba823f089d155e14985a52271113e3c0827d0d0a155c095844f17521b7c293c6570a4d155e21a860904fe0dbc1308363027e001447782e312d6169422745279e0e0ca2227c78122710dd611f80010d0a0f2c1e9854f06ea12a4394812b2202157428284398e5e141c05d80d3027e0d0c171826107ea33ac21f821308722044274840f15ea149c13c423f80021a142ac85570796095c2a7877522021cbc26c85050a0e053c09f842f01322574007823f0632098422783288aaf236400043d587aa385a279c64f05891176847845c898b263c4b38f4e87371dac14883339e0e120436f88a7226a0052072c3f704fa09e41a880e4843b2f1c148821d0c510006000812b065b02742ab8324862731cc8188e1685b313cc1924235861608d2140c5730582215c189419b84f20fdc6ee40fd8666098a04ac58509520b62000c2f1050200041318095065a0e6c254409581fa000604a825705e21a1400084c504fe11b43498691033604fc13f8325178e18a413e84350ac60c8c039919304c204c4002848511de2494369879a84bb3fd44778657000a0ca403982608337131404a828105e2066c096408184ba02020cdc27f064a345c47783ab116a13a4278819b04f117161948bc70b01066e12b83230d0a16744868761033632242a58b34898b131425445c3995e11ba262c09504ae0a0417883250b52369c27484c48003025412b82f1064a0c64000827f0b8a23c45fc84a90b863a8c13e45c38026131613c854b083d000604a8281064a0bc419186850d261a4439f85890b3a12243e587f1063213d41788257064a0c8c2e182610c1a171447888ef1ab21fac002813f2246218c15e82b905c606c41a5888b0382066c0648001098917164928d15071e0d022e1cbc70b7f09f423285638cae0ca2140c325050202742abc7290aad123614d816c85030ccc1318325091a0a047b68261053604fc248c563025912361998263012a095c3428bc6850309e41928281059e0ccc131812b06821c4417882a304f90a9646f826485473fd4599865885030ccc13184910632025412b82f10d0a0b8c0f7829905460a94130846501a61cbc13f846d0d261a445e3827d0e6a04ac140848d1ed20d442df448d886a3ff40e8848c8b7f0c94191827907ee30042ce88f109122fe442d878e8b67048c05a452584c2423c1944135826a14922c1c3f5081a0bda2c0c65704f90cce2b2833304fd15e6394812a8adf1cbc13f456980ae22cc35045658b2e0c92248c3250922098c2b282d98b2e09fa11ac2d91b723c0411a45658666098a279c58504c5124604a8257064a13cc24885638e5e155e2c4827e89e7025412b812d092304fc0f7829b0622098475e80d3092111e63bb82910f5e3b4a1cdc4e31b4d0dee27984b50029025630b83cb012a0cce19281db8b0a12a204ac6170796153c13180950e5e04fc254832d05e2155c095868f0d1a181c19283230d0a000c2b1834306e62d34130829b06f60e6c1ce81db1ada1fac42588ad0b1611e434083330b01076e27481db04f10dee3a88c3511de13bc418833906f60cda2b1c7770e85156e0f78c4083b7076c20d40958c2e0f2c04a84a8887f098417183f518b1106e324827c812b185c1e58263012a0cd6397813e8663000c0954095864a155c09583190ab6155c095831907160c94178868f0d1a0c8c04a8847106216a436786d10ce219bc2c584850e3e04642c08711067d025645588471062155c095831907160cbc19285a905e21a3c30383230e9e23c42b286810432162c04a83350662158c20d843e8acb20c42ab812b06320e2c19282f10d1e0c8c33a858b0af20cfc15482a701dd10fe784827c88371a343478489090a181c19b83390cea085c10c81190fbe))))) (q (q (q (ReplayFast.packedGroup 6 0x4642234c049011611442aa826708d211c469a827b19ca130c25786ef00ba105445c44cd87320a3a227c3990669049e09381f7089d12d602484cd0ace34d42fd4475858a11b6751846e889f049c03243b386ee2072093c685055610441fa82910d5a1ac435786a30766049c22781e10649113e20883f505220aac17a81e113f1049e0ea841308220fd4148808b0556049c13383f18ca60832093c2ef04c209fc0c8858908320fc425a8003124a18344778f8d000a11d402e8127027d10661c2839907f20d8c09f43f18bce0fdc3748343069e165c09f8263024e05421d9c09d04521dac36e82f50e1209fc26885890649029e3b582911e0e120405342ab8556196c106437f9eb6034476043698f022d341bb8367174e135c8018f61158e0eca180c11110fe17f215fcc2b08310aae17181f70556104415f8ea307ea0c043568bc086033a8c13a8f070eee2f0215fc55f03d509d6179829104e90aae17181f7048f10441fa852f220613044ac82f283ef19348d941b78ca2193419440df85560c0403e40718e6a28d2013c52d01bd002646c846e8003019434280010012039c0388027114a01a413f84c9033a0b242a280df83fe0c4a013c685000200240738071048e009c13182c904fa037c095876917521b7c375856281bf09e4164827d0b4a01a413f82f10632000c68a88f117f2195c1948cd506fe32241e5813f192e04b2013c0df004e04aa06fc68500020024073807100d200a62a4827e804f09e434280010012039c038806904fe091c2d282f10c2e0c8c0018d1511e22fe46ba85a11052009c42f86e70cd5009e13c8d1511e22fe46ba827d09b20c641678323089e009c21e80de804f04fc68a88f117f235d413e83190b4235642708da70d221a4c1678323036e10c406f844706d209841dd834b053a009c14f8029057d037e68a85a1121a1f444788bf909c2369c28f81f701560e4c06f424785e21a14000800901ce01c40348319048e1da4095800307e20ca4250846d04c51286164858088db09fc0958329089e07e61fe813e83ef249447888f7113a1e9c5d081f703f21cfc1eb444f84f2183419183490716324c47888f7113a1e9c32b827d0592098c1e385a105520a9c4868761088e2e840fb81f907ad0fc6095827f06321a141f882c904c60ff41bf813e87e309fc18c837f027e09fc66a83f11912113a1f8c27d04f204b465f858d11e2098c5fc83cb192d0dfe64988ef000a2e0c130424784f20bc434280010012039c038806904fe183418c837f07e204fc1a4846d025602742748247170618ac13081b105361ad440882bd01763d5c0ce42478002002434280e700e201a413f82f106fe0fc409f846d025609e404e84e906320d243068329048e098414d834b0d6a20443d5446d8632000c64988ef000a09847fc824687e309e439a812b0006468c13e8445025a16d465f88f117f235d41f8826286ff09e4034837f027e1cd4095800308da11148d1827c88db04fc13f83f1089f098c1fec58d02590fc613c82c9191209f432b832919aa04b42da8cbf11ea0f2c4248d3c879714b459a437f80d20cbc1bf8b83048f0ca42c080f3970603ca034c2f10c1a0c6439487750e861cbc095813f000612a41c5879304c6138c03482790b6a1d4461a88f105362fe413083831e4e09f2034c2f10e5204ac00188a50e5204ac18c872f027e0e2c25485a50ea223c44778bf900d20b2413e824704f2325c296841e848f172c04c40698eea12a4397813f0e86105414d8261001e20f4034407180021a141e582570eea091c03884d10eea17e42b3841a848f095c342800107961dd412387290dca0ed420d424780020f2c12b86850eea091a1f0c55304ad091e3258649065209f4143884481331dd43a185451d8214140a78cff17a2026426c8246870716d46ba436986160da21b7c0eb10310d6e6768822851f04b409f40e786b600043c0800901ce0a3c2ff84d11ca238da147c1970001052623884bd1d05039e1ad80010d0a039c268838281cf002400081490e6a1284073813e829300240008685029209841b987a306de0a3c1e543838f020fc42ff428f8f022f0c38082890dc905261ad8001029204fc1b18367079602fc1948781032e2fbc2c041498556039e0048e5106b600043c0832f07c2065c18888eb1a020a3c00a838301ce05240be43e18f022d3426b8820872f263c4ae43818a5a22da1adc0090d0a00043c0807106b60054144870b09b217d413e8f770ac501c6268807086b71e042e98d571e0e0ed40fa40bf8f020e02004c0bf001204b2198c3a907f908f626884cf0bfd08ce3c08411052212041d48b68801302fc2b78009033b1634131413b8f020a445e183630b8d03ce4b384d91aa102fe0008685017e04ec079819d05220d6c1df8b68833b0ca432b823281e703cc13f800904c616340ce813f05c604ac1cc82f103de3f620cec0f3079602fc000813b0012098c34284e104f206743fd84c90c56065c3c08b1b00d60a3c8b0870304ee3b4a0cec0010012098c2708279099202fc09d8781032a04de2a885fc81e702fc000813b03de04fc004826305c60bc40ce825707a612a409b84e301e504de1cc857881e71fac4788713106e1a3c3468323047a0cfc19b81370232118439480f3025508f6342823d02561924119c27d09b2159c1cb419d8e7a) (q (ReplayFast.packedGroup 6 0x50421b81210c0a0582090c6bf00960fd40a882ef0822097c0cb801b013a2da41b4827f04c2023c1b1813f000a226c0438ed704fa007413c82ab053211145c3809385a6190a047c7811bc608f41d4401b88220fd40a8804b010e0bbc00d827f0eee04c4047819704be2da45a6869f06d1023e025801d003609fc39584130c1a0aac130829901c9006e025808f027e006c306873905e1006e025808f027e0fd404382ab04c20a640a8801d003608cc16c8ea301c9006e025826105560a6400e827909d21fac478808f027e0fd4208808702a20e6c0ea829106460bbc04980491dae099c10889bb064a09440d8822b003616742cd86d30351024e13c8261053216d40728175032e097c2968d1106c5023e025801d04f20fd42088087055609840a8839b03aa16d4012401d88220fd40a88291010e00743b58332803b05bc20883f502a2012c04382ef03d6087c090855116d21e040cb82911e0e023c23f81e10db21c9c02c80930a52043400e8454843f012c0fb81ea8353125c2448485100e1c7c10f8d4511e223bc3f587b503be06a20fbc3250e56066c13f41eb83aa012c1558261000607ac09f81e902a2012c043841107ea09fc0fb8197194a0da45b441f782a20fd4025827f0eee04fc2088291010e0bbc123840303ee0fea123c04b064a05441fa827f0826075400180e705560c8c1a184a9041b18342d4829311de20c4455858b19f2046402d41f78eee0f8c3a141eb809615bc025815107ea021c0a18233064905be20883f502a2012c1308087055605bc13a8f07064a1dac3bb81d504fe066c0018589051e07a60028c7e83371624110418ba3523a8c03581910161060e0c5844e82ef11a405841618c52095a0a8c04b00c9053e2ae8f790a0902be3da8e7f0f1d023e6448cd50192023a025c0af08220aac17a8087029e322466a80c90095053e32381ea826309d47834127832e040e25a80b0815f0aac17a809103d2104415582f507ea0bbc14880af182627e40818492815f0aac17a83f5015e280c5a683f50eee10441488bc507e102be0f482ab05ea3a5c12383f0810f10441fa82ef010e07ac057829101ea049c32e820c824f0bbc1fa8411010e02bc14880f5024309f432481ea82270a445d38777076503d602489bb04960842057c08706d60aac17a89cb010f0aac04382f50452281405780f50d4639aa07ac0af0556021c17a8229183902be05781e901ea3a8c10640f58ca6021a057c0af022603d41064113810e0aac17a8229140a0bbc1fa8385073227b4089811f8d6206441b286fc8227198c8d940f58556021c17a8411045228141cc89ed07ea0bbc0fb804905221ac4133819106ca3daa057c4110556021c17a83f505de02bc0fb40b18aaa01241f7844f0226005415f814f1ed502be1148a050d0a0a443568a030e9623bc2cb8b7713f21d041a18c12810f049c30b82ab08220fd4177826105320efc0ea808705221ab435886af0d4609fc0c88419082604c4191868503e202c41d4813f000a0d3c6958f67023e23bc37488e302c2085410c82170e962e5c6ac85db0e3e19e43e387ed0fd607043d880af030502c60c882910d0a0fe41a1874111ba2cfc001874a810f0efc0ea82ab024e1a1420883f505de0b1407a827f010e0c9414b80b10316064400a86ab050a104c2c4812111ba2cfc716828e824309fc3a0835f06860ea41fd40b181ea0efc043829704fe0984093868507ea0bbc05888ef16ee00143a0813f06860cc2058c0f5077e021c192827f058a075415580b10b121332058c3251dd61d3411882f0810f03d413f83bf058a075413081270d0a10441fa82ef032e021c00a8285024223bc05883f9070a326a058c2ef07ea1a1413080f5077e09fc1558197024e021c00a8411050a048447782c503aa05441df80f503aa1a1413f83430e82239c46e88e305de0fd413082ab032e049c043801508220a1409088ef04a20b1414c836506c61aac24c849508263bac62482d1074216942fd852d0aba15440a081e904f22e343f58e490b1a185402e82c1022a02f4058412196ee00143a0813f06860e9c1fc408785560fd407a827f077e0b140ea8685010e0d0c3a088dd167e0484354836302a3389c09f4121877e03d40ea868504fe021c1a1874111ba2cfc12682ab04c20fd40cb82c50532104c35d8eeb1892126416885a51bca17ec13e852d0aa205042e48278810f0fd420882ab024e09841df81d5058a03d413f8177032e0bbc8a480870d5601ac2098499024223bc5bb835f025a163423a8262824338b4624813f0b4a04b42fd88250aa209e2043c3f505de0aac0cb8411024e0efc0ea82c501ea09fc043812111de05442a88059089e3d64049415184f21b145798cbf051d048613083f5032e001409f8121025a05442c681e882ef0ea409f800511de389a07ac12708220fd41778b7d0d6e0ddc07a819b0ef2444c142801510fa05dc43a84dc83371a9c1df812701ea07541fa8b7d03220ddc162846f070a0aac130829908220fd417780491d463dac0f48015089e09e41fb84e10a2d03d61df81d50d4e104c1fa82ab04c22df40c8803506ee1adc1628299024e104417780f507f20c9413d8285002a0fa4263827d1d4607a40cd844f81d20fba1f4c6850dde113c1f443ef8aaa0fba1dfc72907ea049c1df841105de019414886af0ed6) (ReplayFast.packedGroup 6 0x20c43d38c25057203fc7ed833706aa067c0e080a30fe61f3c06140e1952e198c52a40a18012003c02689f113f215045a5808e80731ca401c409982324662049c34505362eb441888b510b2309415c8fdb066e13c408b819f0f2a1f34891403f868a1c642c38172807304e43978189001e002427a80930632098412b813f064a0e2c01c850f095216a43a688f11ab223b4194831b003600fa01cc0090126098418c872f027e0e2c14d825704f200e42544093a0ee0024007872f095239a402684f5012623c447788f71ab220c43d38b3b22f20a6c1c58345184a3f6c88f82b9066e067c08d825317aa1f1c3ff87611c26365a049c00f0e5e12a404985a915d9024e3a68647205100fe2d48319027e0e2c130834512e60b8c01f88f111ee116462f858b0f4e02840ba8e4501c1020e1288a40807f0c6421f82e312c62042007c729007e003c04180931d822d7c04c80d1174d024e2a284ed0a09020e007855d0126107c0414093895215743ba91e309b2180c0c9818d174e120c25f83b481070024395872f0952024c1018009021206a40418f3d14f1020e00784a909d20024397872b02123d5c0688ba722020d0c05d80830a72296452b8a230c0e084a0d7c71911962cfc83e85b5147a289c5648c9281270c64095826104f204fc1e9829b05bd020e004871911962cfc46688310e5e1cac0418093041a1d32049c5b5147a289c725834507161ad42be8092810727d42da850c801f020c00741a985fe144a01fc7290012157401f81a90eea1cbc8f184d90c06064c0c68ba722021d4c1be8cc9048609242138f57215e1c1c0648241035d06a601f808391b2093a01fc55d0012006c007872b0eea1cbc2548b3d120200fc191831905c609f4095826105e204fc04182790812382c0688ba722020b0c1e9843881070d142f389090b6a23c447788f311ee116462f88310f4e036c76d8fdb066e0f6401881170266086410a817f01de1b3c2218df7095900fe01f8a610cba1e4c553403f801e00fc2ae841f0012102404181099e1a27ea01fc00f0e5e24040048b3d003600fc5028a4d14c22a0c51b8539068a1c644668bad0a2100fe2ae841f00121cbc59e84a90e56157401f850701071cbc0048b3d0eea006c05d80d1174e44041a18cc9057220443818b3f0d7e109201fcc11007d003e2ae841f137d002639481c3001e002404181a903b61cac08480090386003c0d480831eda41fc1a8871911962fcc59f836d0952093412882111f82087a128ca9d071628aa126c8cb167e07ac1014247a0d241f2115cab5071628c20ebcab5121229f20e1c7290386034c123822b03ae3bfc004424b997e1d242d48a76848f156428342338422420c54a422b99ee2f2417e408f811e05aa10fca57002629e20e1c72b0e5211240e142118b5241f20b4c16911950836814865d2101070e83f81c283d72d8c4848a7683873db41a88009021212a47fd81eb1ac6070a101c33d154d07de4808b631b5e10920f5c5a903872d2c856408381a6020a0d4c00f06da1adc21a862f0a15002600480d308920a940078083030905a659f907c80130024784818480131ca40958169058a00243a282fd19ee237c007416985c60c6408487290d5a04ac161872f064a07bc254883d12a20774194410983ee41fc0d482ef1b76034c22481eb0386142c2159033017205a4084820306f107ae0fb80d3010607ac46f82cc8403293418189e8810710bc04141f78352003c22441eb83520a940d4818501a611242b08201001d06a678481a90311076e3ac8a4283ab0bdc569831883530b2c23282f682eb01d4061417385fe235c3d38355119102363368001064619ec046867c82df098c271866d00020c8c3e08c3510e20e742c7805a82c30b8c2ad813e82a31dd40c282930b4a43fa05fc15104fa0614356895d017e158a0a8c1510d5a095c097855282a304bc19483970c96095a025c2c500961de4269846e80970c94025812183b6098a025c121064a012c2e182c4809712a4025815106220504397813f0eee019c5d3874306e6098414d8caf02421cac178860d01c90546395804b05e2039c397813f0e5204ac191877700ce2e9c3a1834309520b8c001820c809732bc3948ffb195e12a4397872b0b5205445178a2300960c440a08a2709d20a8a025c77700ce2e9c3a183730e5e27b46578343167a012c5a88435218d05463bb8067174e1d0c1b98caf0e5204840dc821d218d053e5628ed28283385c6f4838918e504863bc8197029d024e88e8339144d023e5b184a8810f20c4709859109e215dc244878f04320cfa00ed1250d61006e1fa84110556021c025826102a2007400d809d03aa023c1fb809306a204c43bb827f004a0a3a049c04b003a023c1fb8325003602740ea841107ea05441488261010e0aac1778093009209d413381310e0a1ddc26184d504fe0484110800282431d240f488f5027e224c1b185f102fe3daa049c04b04fa048400e808f07ee006c04e81d504f20aac0a08003088a3c645fc889d012614720a0c08f009607da090c04b003a023c1fb801b013a0754155826105321c346d3822105e1023e1fa81510822021c74d804b07ea0544177841104be065c00d809d16d20da413f8261011e0d8c09f800511de400c1c28781010e3b5c0ea86bf04ee1d4400a85a502e617f489c805d0a5a))) (q (ReplayFast.packedGroup 6 0x3762d485af0b621cbc09f81ef042e392414040db99260cd204cc2f10c1a0c9413c8ff509c21cbc4778173027d01a6034824f0c9a002400782eb14da395432a804d00ff423c4f1406995ba232c59f816b203a324c3268dd8808b28ec29e8a40801f1cac03f812b001e00241318319008a1dd4397813f000612a404685a50b6a09e487f827d0c92095c3568068811b138c178860d071630d43a8858f054e0aa447788ab011901fe395800900fe29cc007877501321ab425484e30e5e28dc5578a4d008a046c0a280ed140a0d1430686550f8a084c4f4881101763354612865303620c54530863109b20ed4214856700920f940a4407f80fe003c04c872f0eea1ab40d786550ca6274c51c8845050e13641da86e50e8612fc8888cc880ff003c3ba80990d5a12a4022872f001203ec08d84e301b614cc29f811700fe037464988ef020213641da870b1aae09b41b78014820327c408081c481bb079c452865500b222fc4e8407f80fe44748258a7a81b7036c0a887191bae06a406e8ea082a3232c59f907d0b4a229206dc07f11e21e8438c8dd70352036c750411b801e06bc04c40fb801e026439786ad0eea00245129169071643d447b87a70caa275c41e89f3223e09ec3298845149d026683b872f0952011400780090132462c77f8e69218e03ec299864714f2046645f850281f7138c5ed81ed119a36148bc4099808a026400740af81f63bfa04cceff0612431a03fd07d0b6a29ec8128a2680db29e48b58cbe80b728944f991690716055487a40458e560114171800904c604ac18c8323001e0004178806d0d5a1cbc0d2813f03de12a427180030c1a0dd40b083dd0fd60ca42dc8811115a2e0c02d8e3f04c101b602282f105c60024131812b001e0f4c001872f027e07bc036827909521054477815080db1dd42708161030a16948d140458e5601b4287800f00121cbc48084a900fe29345398a1f155e28dc17c84e305420dd430687c50e2627a45aa8045102220dc0ef904f0c2e20f45028345184a02641098337093e08540bd87d280ff003c254872f120200240cf807f141a285c271860d124a23c43f58b3d0caa20f44e7407f80fe003c0cf81a50d5a12a439789010eea179c00481c1167a070c05784e31df2045c59184250b4623c208bc6bf076a45b2057c91f14d628944f99169201e0d146f38b2311e230fc08b81190236077c05787e6838723344658bad167e109431590f71c1230720e0c00f033e06be356883d0d7231920cfd1b5033e0be403f419f97b61cbc480806d001212a40cf841d0e32138c2968cb522f1067e48088cd11962cfc807842509c6450c87b406d8e5601b206dc4d9076a01242b3814880db003c03681a50e5e002406d8a731506287c557860d033d069600d883d03a9036e007806d0e5e240435687750012036c26c83b50e161afc6ab827b04da109400a88f111ee12fc3d087a70e3214b417484e71929036e007806d0e5e240400480610e3223344658bad10622cfc807874d084a3f4c87b81a5035e036c60e41a595ea2cfc397883d1bbe12a2036c06d209d067e7ff8a3680db003c86384d90eea0024036801b033e232c59f872f20fa16948d0419f834a1072036ceff001e431c397890117b601fc2548009033e1d2c47887a1083a138c0d287eb05f2126c260806d068d0696762918c833f13643ba86bf0e0244ac5d340db868a1e72007c009049e003c06d831902560b140cf872b038209840d2813f009e06da0d2c38b053606920e0d08f036d067e06d82c5025600241de82e3033e098414c872b034b08fc178419f81b60b1422e824e81b7398c397824f0012423c39580da8313132445240dd81d6229440c807a81b7193455a8a4714da08ac4ff901d0e9623bc5238aa9146218340aa84e31b09019e847824e809f34dc1db8502801f003c12780db0e5e03743958009009e0c64095826304f20bc401a813f09c2324c477806704c204063068d84809f061c13286b70862013a033c6b904ca019c08041878352024206ec24f01ba1cbc395812b063204fc1c5800904c609e427082c505e23bac477860d02e719446c2852481bb0374711413d82aa23343a68c93175a20c43ce40dd8e562b743978009159e193453e822b21c63b1206dc24f01b6006c84781d481b7093c2f3800902e60c6409582c504c609e41de82e30e5e04fc0f780db0e560bc206dc4e106463bac0c388f111de23dc1308c5f1c9209bc3d38c2301ba036c3b0908f0fc604f419441879dd613840bac8f105322ec20b9c4a900122b3c3268a7d1e5a477c0eb4169869607ec194415b83f635a2084c18716d90386270874b190e46c40ad40c396823b12050d1df192501e617c8cd880df27540fd8a0a807f179c444400fa11a0d4a004c7290e56003c095800904c20c6400082f10e5e04fc14d838b0006324c3068de71f1a23c43f5857f0951003e394800e80730e1c01f400f8012003c026803900de29343978653147237ec134834d0e321cac0b4406f807201e43568bc70e5e028403c84a91ff600e43568009001e0134037881111961c640c08df3184901be007832b0b522cfc03740a3853a0692050c03900f20024356865308f901e601c8ea300f1023e326907880f30024007804d0072185c27a816b0e5e47041c580a105360d1403c80e1011e23c447788f71ab2) (q (ReplayFast.packedGroup 6 0xd4031c6551ce5012e004802f0eee03941b9806301de012a031c02f01ca00241b9877700c603be356874281cb00bc04680e5006a0ca40778bc90b0103be072832509521ca409585a904c21cbc09f829b0e560bc4001860d02dd039639780350e5231bc07287290e5e00d4706917b1e45039601a8e30811b012c031c0351dfd012e01a83e0805f00bc2338035806a012c0a2808d001200d402586ad1db20a440318170811b002401a804b0d5a3b643bb829109020c3c72883fb182e2d32031c0090eee044c098404b80961ca409c404b806a012c004812f218e0232025c0350096072c004404b8952023402580630e5e09a400d86470235018e25480ef006a018c004830f011a1d141488777009603941b98c33224a2e9c0a7406380120c3c1b383a500c503be04680350d4a002418782910eee120476c8e5107f62d3426a90c681cb46345ed87450ede16d4274864713f63664516408d8e560f4c04680e5009609e413184e1006a002439582f10e8a1b2c05f83f702c2044c23c40e5811a098c39583d304ae0024187804b04f2138401a872b05e20a443bb86cb0c9202fc13e83f7178a2d340318403070a0e947288c35027e120414d8ba707ce0982046c72f027e1cac1e980e504c20a6c04640e580120dcc7cd408d806a00243958003017e012c13c84a90b6a13a4397813f05221ddc61a80e5178a251201ac02f0af2012c017827901de098c270872b05e200d4046804b005e09e4306872f095216d40b0408d805e002412783cd04c21cac01a82f101de012c13c860d095216d4397813f053605ba025c00900961ddc14881510d5a3b640a2808d02e300243bb86ad090237ba0a2c0090eee1ab40a28f0682a30024025877702260234863800900961ddc0898185011b0234098414580120ffc76c84d712b902fe05f80088243063c1d7840082372a4c50a81711459012e004804b06e63424127404b8e5200bc162800900960234237404b849e00bc095872b006a0bc40008261058a0024171829901de046c13e8327009646a4035819102ed046e01784f281df00bc058c475049d00be394802e812700f4846402f895200bc3268a97012616145364093849e023e751908c811b03ac04681830136083a046c55515c100be711802f0a5a0024127808d011e024c0778311040a3892049c08f005e14b4127808d00122b141d1850300c1023e00487790e5e02c40cb808f01260022080ca6d0a7e296a058c02f0a5a093c04680090ef204040cb83270236180c2fe8121096602c2090c009032e1de430185fd09661a6a08dc009064e065c296877900c20124180408d80121de446c850508d610d404640ef805e00243bc819706221c6c39790090a663fa2049c31d0e3500be711824f0e5e024c01780ef011e1cac254864d00122b14187901d14da2aa41e884e30c1a202442c884911de046c2818a7c823716d448189110ea103be08080ee805f093c39584a90e5e024c06084e3005e398c080801b167a44b4326901d14322aa474083990c1a207c16d8c3501b216945d5908c820300241b98d08805f12a4049872b0e5e0304271901d005e286453e8aa914620a841cc8b3081df00243bc83730a2a0c1c0e88295032a1872017c009049e12a4397872b005e23c43d0871905de006c35c8bed019e1872017c97b0b6a29ec0178a2681bb27cc27089f48157138c6a5402f8d8600ba04cc5b514a1024e12788d9211902365be895c805f38b418b400fa34a19f2004c7290e5600bc0078009063212a41318325025616a4001808d066900be0078009005e024c0e98e350a7a38c2049c4a9001e00240498d9d14e5024e39784a90132003c00480930b0a003c04c8a4101561c640268303211e2772055c00f0e5e12a44658b3f0465024e5338a3b144a310c47887a10e32013418191b6805f12a401780990d5a003c00480ab216a068406e811b123e28ec7d28a0d020203bc2c18655071e23bc4eb8093211e27ca08dc53d09c629045098daf071e1d2c306865511e227743f5908f0532122a077c1a1216a037448f8a67147645a47d28a0d020216a42c18655071e23c447788f713ae356462f88ab0f4e423c2458c8d05322bfc1aa80ff03be13c443980ef100643f2055c4a9001e002439780ab149a29cc5578a9d143e28dc2718dcd054207ca055c11b03ee23c43d0871904aa1614055411b94ce28ec5068a250b520912080ca671476266c506405b9476016c32a91b681bb29ac29e8a948157290450982f916961e7a04cc00f01320c9400481208133413c83b8bdb0132003c004918b0202046c576853d1caa07b417f8eff1e7e191c4978a9f01ba345453c826b11e213844c9848710ce2fe43f5872f101e02ac2cc8a2d088e0a9c00687611b46140208dc09911962cfc3238d15153d045e68a8a948203462c0808aed0c8e373450a410191962cfc85640fba16e1eec50a4099813241da06dc7b905a9026606d8099001e00248c5876f01ba03ec1c791b481f7191c50a87bb0e9503760e38efe81b702642d6918c8133003c576402f8e5600ba034c3db121501460288922805f003c0b5800900d20b14131824f01321944194802f0c9e0c6c13e402f80d20004007831902d600d417880db11de22ac75d88f10012098c306832506460b8c01780dd0e5e04fc0b08219042a1eb42cc859508c1) (ReplayFast.packedGroup 6 0x95c08a802883e71f6478e85da822b1924325827d022a0ca20f6c005103e07a431d8c44804b055400288ef0e9a00941c282e505c50026004827083cb002423b40b7801202da0edc00908ad075e0049042818b002406241d580120f7a0e8c009128d072e00490d8838f002472d41c38012364a0e0c009202106be0049190834b002415d41a180123e4a0cfc0091f95060e004907482f700241ac41778012395a0b9c009204d05c60048de282df002449f416180122ab20afc00914390556004827e82a30024525414f8012280a0a4c00914e104e60048ab2825f002454d411d80122aea08dc00914bd03fe0048a80817f002455240978012279a046c009146900be12780090c8e27ec5528029005e0274398808d17b6010c05f8a4315de238c62f87eb09d229e404b8b5d0e6a433c06c8a2d1846285204bc009012e027205fc647005e027405f8eff0946431a05fc009012f2a94036c589152500be004864713f62a9455380bf1486046c04b916b008600bc62e88dd145a2cfc036812c812f191c08d8a79017e025c553802901fe21bc46688ef1dfe1c64863852d09b21304024884d087a022411085b509d242dc28f85e101b2108208dc0090c8e2a9405f8fbd1486025c2f38aa713f624bc287811b22d62f6c54f8043005e239446e88e910e22cfc3d3867b072a345428c84a50d2e1f0c23d857b01461f1208dc0290a1e191c05f8a43012e179c55384f501fe23344778719072a3cfc11086c110f2150a07fc0090c8e27ec08e8aa4817f025c77f80bf218d03963c080fe812f00243238aa5152616240048647154a046c7de8a4315262a9c4fd812f04d207b404b81a701c904be5538eff218e04bc5bb8221005d04be5218a9311de0c6c50a906f216d046e004864715262a9455389fb023609a453c87191ac22334494811d800a039208dc0291dfe0454863409780122a9c55288cb167e1b4c4668b770b3a22ac497916b153e010c3a4874b0b3600842d880971bf904562a3829100920c9c17980f70882099c0f283ec8227333c5d48ede81ff132489c40b38f021b64380870309a202ca038c00911961ad403840358e3201a446687a1000a00d202ad0b11471014e0048a4b127e28d4813829b068a05546498b7f172e047488f851907b20964427880b0506014c02a80ff16de08b2077c1b50c360acc4138858804706f40118e430176057c31240b385120052014c029049d00b62cb826280530024016827f04c600a42b2409f8ada28aa02ec4b904e500b600480b3005300b412b80290835013e3c081971a02140a014c009009e006c014852d005a095c302826304c209fc19184d901de044c18c83bb06960ca408c809f009213041e3884d025620cc471849d1a6a12dc2c683df1c520174178859f022a1ce43f0836081df136402780290a5a00b412b860504c20abc156811306960ca40248473082e03bc004827f15ca1892027c02d04ae106c014802d04ae1814131804f02260024130827f077613fc15c881109ee1f12089c02d04ae03d63258329017f03d476b404f801200b412b80290c960ca4130829905c60a6c09f84d90a5a09fc077804f00920c5442681491a6a3a74848831907761d044dd85fb017e23a2087c781074a3a74148830f182a04843e4824081df0a6c015c11b027d00a60168257083600b4131802b001200a2015c02d04c6098412b8113003600ac08784e109c603bc13c410f80360bbc1318261001218143e2881111ba09fc3258329021e2d1c30f862315de0af418c8343069e1e0414883fb074a04fa087c0bb0ace01242608119021e10f413c80d9170d00ae00484d90c0a098c13f871105360a7414f82af056204fc325832900561a7443484170ace0464253884c80570024302827f0056046e39c80008057168401588688227002401682570c0a098c130827f0236044c34e835d037a0adc40b881116121f1427d86248227046c016811304ad03d6148832701e9044e004812b0c0a098c130827f064604bc09c84e3028a0c6427e886302260b8a0a2c4c9220504e6004826304c209fc3e288dd102204e41dd87410c420ada09cc7810b1a132487f412f801209fc2d0812b0c0a0c8c13c83c709c22fec478885910de321c2cf8485102a1c7c18c83c10b4a440a08dc009005a095c325832909b21814130827f02361a740de8e2911c6225c31284170ace347208dc02d04c20a6417182570c960ca408c800904fe098c2d08711025609e45fd8009053e0a7438883290256095c131827f064600ac08d8319025e1404433859f102904be004827905320b8c388812b09b2098c13f83230176159c02484c1109a0c540878473087a113406c843b0a36121c5fc881482370a64171829b027e199419441138b1a03be2648b58805b462c004802d013a191c2c68aa4811b08a414d8735145900b686380090c8e2a94553892f1cd23bfc089808d0076290c077881f0232285401684f910c503be00480ef154902360048e690c8e2a940468719119a00142c6812d1459044e0048e690c8e3bfc26c8aa514f214cc2b3808d00921c640a488cd1d3a03be5bb8005005e039639c8a2c817f05fc3d39170811b06a406f910309820bcc4ac8b6880971c644658bf3167e321c366403585da2882017c00914862a940218aee801300bc02580bf0012012c04686ad072e)))) (q (q (ReplayFast.packedGroup 6 0x9c0128e31004a011c0058025006b165c71a4025801603f400581c70046002c3738025006a017409783fd14cd017637380230016009401a8617008a020438c88cb167e23345d68b7713e6052448f8a3b1f0616743698357020e0e542fb859b0bb6223c3e3823b1c01011629e804503a627cc0a4891f06ae28341c783f30c76029201ac03513f2299c097892b010628ac88d8a41040e00144668dd2806b07c401a853d008a42d4173833b02920d5c0d340358e32233401a80510b0a165c029405182920014512402580160f3c012832f044e01741398719119a234c4658b4516ee227c59f8bf300a201d44fc812f14ee2ee42d0859f1c221ce46d78a950c1a00841d580e109123f9405140818b0a04b203ac00b004a089c02e82730e32232c59f87390b2e044a02ec00b004a089c19782910046017404088f10f421c641958075013e0e9c1334081804a002c113805d0e722a546d7892b025e27e401181170e960e1403a8719119a234c5bb889f0b42167c01084610ada284c14c81050756059c3d681df174101d61978291216a027c193826704ea047c04581db09aa062a02ec50f0a7a1c6446688d31196227c59f8af5028605bc0a786d30e7205843068d15124a16c42b6815f05323b8406d88590ae62e8427288530ca6108a012c00b00ba009404080ad04e61c644658bf3167e0a6c03a80ff03420524864880e810328942cb808c80bb27e40978a2b000a233438c832b03da017450940258016009404080ad93e6165c0a74081830601d40b081490a7a1c644658b3f124a05dc32984b90235009600580250336053a012c02500ea0046008814880eb165c00288cd0e3207b485a805d1419009651280118b0a0882005c0110046098400581b9004d002e192812b00160c640128027804e04fa02bc73905e200045928ff4804f1244192402582aa00141c588ef177601d2005c1f1064a04ac19181550c2e1b9c012832f001609e439c82f101ce000c7fa860d11e223bc44e8b77115616742cd8021004e19f424287ff1146068c5d084450cd5002e012832f064a0c8c0aa84f50a1e15b4171819905320bc407380030c1a162400588f111de317c3f58b77115616742cd8021004e19f433d80570ffe102c0d187bf015a0b72005c5890c1a0a643698d45124a07cc1cf8535004e238c4728d590fd621c4005867d010208bc1ae82b6804f16742cd80f4804b0c940aa813f000a23bc01282791fea066c1784025827e055400288ef004a0bc40018d1503d20d02012c6a3191208c401240118022383400881b9004e38c4791873904d21c644658b3f0caa27847fa89d8804f00440dc8027008f195404b4027804637ec19581431e4500460238027002228144fc89f5006a136c6b04011804e09a438c88cd0022047454e80050405004601382690e32232c5f98b3f008e07c43738123030204bc0e580ff0226004439c80528303048c01382690e32232c59f88cd008e00140dd8a2b0336091a089c1a11a2a0582013c0231bf6009c750403593de27e40a789ed1aa6069a013c0231bf604540118dfb1ff6008c0238dfb004e044c0dd8901030200d2013c023004e075454e8203828628da0eac023008e37ec01381bb03a907de2968ae10626103c70541d59442244c5158181020e066c5174047808e06f60918ea0808f008c023811d037a0684134871911962cfc68a81610d462f1c08a41bd808e008c7058433022b194c08d40478046011c08a8123037503460118e0b086a03420ddc1b5025903468c980d1081106d62c4832a83331a8c0fe8cd5191210d42d9919282473a8c01141159d46453c089c005119a1c64195854114c2043e0f68a0a81eb008423040478046011c05cc3a5061e047c66a8c892066032405c8629024610d48c94047808e009e00288cd0e3214b41348acd004d011e32980f71445008e0178023008e1da412b80290c960ca4324827d09b2044a062c769076214ec36e8198804700bc095826104ae0554191802305c60a640628319077a0fcc43b863b0c422c943a540c5805e011c12b864901ea09f2011c047005200bc12b864904fa15643258329025609840aa8115027e043c18c83bb036a00041788003018a2bbc58788e311ba23a444b8d59167e1e9c01185190e9224942528081053a132a0dac26102560ca42ac81150411043e2ac810e822b13643738155064600141a788ef022a0c643c08e9d0d7e1d242d285f883671364024884d036634d48a64115853600141c5884111de1d34776874b10ee14644278259037606f44bc40ef8b721d32023c02f064a05540158589013900ae077802f0256095c014815507760c94130832309ea00ac47888ef1ab22ddc714859b0b3a1d0427586210f9a3802015c31900560fdc5bf8749027e1ce4001402b86320c942fb86d30c9218140aa83bb04c213d4287807500562bbc4718897022a0bc40018d17124a2c3c7898391008e1c7c3128801037a06d410d411584c20c9418c850f00ea0822015c50f005601d62fb815506460a6c0028c9307162dfc40f84ab040e0d0403a879681df00bc08a8261005209e4095832504ae055419184f50c0a19240fb800105e2000c7fa88f111de166c2ce889716ee22ac0ea8e291622118402b80ef10a2269a0fbc2090c960ca4324827d025605540f680f705c50456017836b005e) (q (ReplayFast.packedGroup 6 0xec08a403781fe136406180370ace213404b406f80620384037806081db194c2c68a4e81c314b481c40dd8592045416480890062001429688cd01ba022c5b4865303da394450540dd831e1e042e785fc80b3023402c858d144902662e7854d0c01016601182c9229d014e007800b0bce014c0aa832304c204ac09f829b000a23bc02c831900ea0e2c1318909040e09e405d8ec080b3003c0aa819d0046002c0078261013209f40aa800510de04ac02c827901ba325a06bc32912ae04441888dc705c5016600587810046003c1308099025615140aa834f05363b0428281ff05ae02ec21a845501ae0ae402c881710220bc4000800310e2183435a85750cf502660aa82c903390206329810e80a7003c005805301023a847fd8115229e00c4002806111de037402ac05516fe194c04c40dd8f020e042688483227102060298ea100a63fec029811500a6002c8a7806f8ca619540f6806e80b31a8c36c8683044640d2029c0230c2e1b9c1648059020a014c502814f13da27bc6a980dc80a7041402c800b00460b240078053023a28dc5398a83000a474a029c56700460b2426c85e700a603b4046405380460204070805d1aa60ba4420805307163bb435186d91241041601d800a80b3008c164800f00b203d65ab814e80b3008c164800f00b2039e768811c80b3008c00580590a9a003c07280e701db0a6c16484d902a205cc0a4834509c603b488f83d904f605fc2fd85a51b4e058435186d905f503b6421883f0fd62cfc3198c9281cf002c007802300b20394164800511de039c2d28b7f0bc5039e2a684d90bf6064c35881351a5e263c03540e580460b240468913144a288427183210caa281c08c89d080b3153426c87811d8617e40ca80590d620a2442240dd871627d40a7890b13e6167c2998ec51036232c46b8ee70f4e037411c888e81bb2fcc59f814f01f227d448589f301ba167c70885a1190e1b343cc8e2e80a7014c0028841119a23bc38c82e923960e2c88f83d919261b445cb827b02661afc6428f6680a7244c5128a271442014c517400f825a003a041c1450b01014e2cf85331d8a206c46587a10d2638443f082ec80670c7c0bc40279d8a2e22012c4d9037d003e013800b0046003c539811d0256281451b80ed000a207c466865314c213640128a4d1d8a19542b38a8313d213245ac8049229a287c5a4806b19b2073414681d904150096095811d0ca629840a2805312fe2abc30687c50caa20444f48b1d052206c4202400f804e002c2f3803302aa0c8c1308263027e0a6c002886f113623bc03a803b04fa020c13c84e10a62111476a85a1004a0bc407380030c1a2e84007825b042a0e342ee402580461a8c130803b04fa1e040aa800511de00943a586bf0a4d00963c08399006e0b8c1948291061e048401240838992143c130813f02aa179c04188a505c5020e00288ef103e0a6c1cc81e91816351c444407582aa00144778841069e0c642d0838b192614641ec8b970daa0c7a019c027006601d404140818e32235c3d388cb167e23346a9881b01c2242c4f989ef13da27d406e85a1072a0e2c04040e1800a0172041c1151d42018404140758066009c00586e709b200ec03a814f02a2052407f808d02e63b141a2813c80eb354c03a890b13e627bc4f689f501ba0e2c2998ec51dce206c46588d7167e1e9c46080818472012a03acd530bce008c02e80051082233447787190a5a0ba41c58b7f19260f5c2d286bf04f645347ae405d9aa628847cf8913144e28942cf85331d8a2fec40d88cb11ae1e842d08815046e2cfc3d3817902b20e5418f40538f021364012818f09be17fa019c6e70066014c02e8ea10dce002c019805300ba354c264850f0bce453c452807480a7053c02981f102f50176040800b00ba3a7a059c38b1196055c59f88c11111020600584c90102002c02ec05d004501d6480807481033c8c0f68655114a273a02ec54d0992017203ac00511de21040f688c114121464444405d89b2263c8a691928067002c0a28ea10016051408a800b04421e04264803300ba1c642968da880bb23340028f228067002c3c08023052200cc34286b1032a1bec296805d0e3100ce148800b0f023c1c769827716d100c60028b4e804f002c01182c9004e02040aa8261025609f418c83bb016601d439c827905e2000400184450e82238c46e88e91ab2227459f87a71742195c28c874b127a00c4019838f0fed02ce0aa831900460984191813f05360e2c002887711de06c46498bdf0005020601182c91ff604b4013800b00460b2405980e10116233446588d716ee20c459f87a70102242c0a789ef13da27d44f88d530e821b241c585391736123c773822d07ad0206040811481c3008c06dc00719aa3bd2059c00b004601d62a28ec109923bd403a85451a5e0dfa03ac6b102961bea013c00b00460b240968075027e0554130812b04fa001447785630f02009c11082e30aae0bc203ac0230592045400580e500460b2403a812d1d420b2404fc08101171c6434585391281020e040871880eb002c01182c9004e088403a8719119a04b40418a37000a2812041c8cb167e020480589ec80eb14b403a81ff1eb6001c69783ca81032334002914e80eb14b4836405d9dca43dc31b402785220c3c0cb8781047a394420040258d4602ca005c0250372) (ReplayFast.packedGroup 6 0x1c00d8009002e09840b4800700360bbc02740178012001c00d82ef009e056c00d400980120c941308155000e006c2c4832502aa00b470b8c7309760dec00b834b00f60ca200bc0eb0ada006409f400f8d461b643824009800e013400d856d001231bc25c8ea08013001c00d804d0ada03ac004800f05de037c25c80170656007e2c48114802f0b8414880eb06f614ac6f48e51097a114c25887050d62049405a400f8052001c026801b05de0502004c04d0036026c00c80df13d9001e0038155001e0eec004873100020bc4114848d013a183400b827909d23a2a00bc009000e055400783190452027400b8735219e04fc1718005070e163440f8be70f1a098a00bc009065a001e003800904521cc40118017003e194c08d82c9034a1c6200bc009013a00c407680090e6a005c2b384d9006a00c400380090ed2003c04e805d109a17441e140358062001c00b8009013a008c39a805d004a01845a7858d001500c600b80230592001c00482290e6a036c04f40078012001c00b87690b9a194c87f811a800f002400b8769001e173404e800721fe03b2003c0090b9a1da439a90cf0786154401182c9000e470c2914017801208a4398801704d21c64018801f813a03fc0b084e90c1a01c200bc017008e00d400bc017001e00241148731013a008c00f815102be0584097860d006e052427180711ca900de0b7809d09ea3a8c08d854100721cd4046401f8012034404e858d003d005e0078017008e005c01ac02300c619544ee8dfb0069005e0048735063600dc38c88cd002e045201bc1f703a5003e004800f065a005601d827d0cae0054194400f801e00dc01d8062806f003c004801585222da40f088a6801f005401b80090ed608a4398809d04d20144055800f0292057c0b0812f053203fc2d3815f02de183432a8c530f7a025c0e5838505220c9c09882751a7206ba007c009013a0054028805d00120274114800f0b1a089a028c01504d2002404e805101fe04bc2d38009045200dc0af8299013a005407f84e90e620584011860d18a63a8c0e540518012027409181b4802b002404e805100aa002402c80510012027400a81490b0a04ba00ac00904521cd4028803700460054037c0351c6100563b5809d05220c9c29b80a70d0a1ac40c8812904ce42d400a405180120274037805100eb0c942c4815480a30144037c00900b3173463683b90ad5014601180090ed637ec2a58063043a41b435840378012027401b805100ab06740aa4051801201441d887350ed608a401180550caa025c148830f07f610040b8814d23250156018805388be0c440cb8129175101460d58008806f00243988735045202740d5803702aa09e424682f1000204fc274860d069e3a2a01bc023001208a40d58735006e023414d8051018a0b2404b86690235014604e80ff09d21cc40b0860d10b221bc75181d0806f008c0048037018a01261648062806f002411481ab00631cd404e800f84d21c644668005001d0056772800f8b1228aa005c05113e50026007803100120984095800b06321ce40aa82f10002000c3068aef11ca23744388b3f0cf615c468a400b801200c40058023007609f409d85628013003c00585e70046014c00a8009022a3a8401b80610bc616340248a72806f3fec8e885e701b600dc04540498e3200de1ab88cd1196235c5bb8bad167e1e9c2c98aef035a2e2c1ca86c10b221f8c084846080130054029800f0016008c16480f50592039c16480ab006e05bc0a880ff034a05242da80c317f6002402c83910726111c31e869701463ce201bc2c90bc601742c682c90156247c1908a0d004b13642b380250982012418a84bd1692424403581930969005600583b9002a3fec08e800f006e008a00ac055002a018a02ac015001e002c08a802301b603b200ac015001e008c16480f4802b008c005800f00a600540bd80230016003c0298055002b0b2426c845b0a1e179c08c84c108a2005403a806f0292070c0af816109c605d4492406f80de1c642c68a3b123e28342a1832107e621e427884ef03be1d82037c7a10b1a01ba03ac6a31ea501be51d891f111a2832029c0530062002c011813b00c501762c68e3480a7002c0188053004604ec023405999423b12029c0230062014c00740558b1a0b2471a4053859216348dd4031801e002c2f386e700a600c40aa832304c204ac09f829b000a0d3c40f884111de015418c807519260e2c43b82630daa0f5c48480a90d8209e44058545050603c41e44055806204fc0aa8261000a21bc40f829b0256014c007800b00461e040c7803b04fa015413c85b509d2111464b851f0a5a036468880d7052204348c94055831e1e042e781368063003c0118031023a194c530803785923b42018c031022a00c40a7805d00b2014c044800f0016008c1648149006e173c2a6818d01d2195404b88a500920f140858ce502f900c6007809900ba01640298153001e002c01880050a5a23bc037808101e20152037c00511de00c42f3802308b60b24037850f0b6a2dfc174406f800a23bc01888c10cee14d443d858d0a85017602c800f0016453c4f6808d0bce008c16480e500b90166029800b00b23fec04484d900de19542b3884d13d101660078059029e02660de8b5680df063c3c084d901310166029800b001e008c02c80dd00de))) (q (ReplayFast.packedGroup 6 0x4e0028647002619344158aa08027003453c8aa7152635841108928801b0034004850f03ae003c4808647154e290c5168a1514d219341a482a115423bfc86380171526004c2c680b2802700140098718802f290c76780fa8027031c26040119cda0f62007c005007a431a006c005015e075c004800b8c8e3e72004d0c7000f3c24002c005013a001c0aa819d005a001e0038009001e001c002809d0c9a37aa002c005000e0192002c0071c461934009800d000a0fd40058017000e24dc5238a6d1432004419088630f4213e438c4013803e00360038e23000e00240038005030e003c00c80130c9a00342f38007000a24dc5238a6d1f4e29f40428bfb1d8a167c46588d70f42168459f87a7102a1b241ca80328033001c0484013801a001c0fd8e62801f001c0488005035200c2006c007001a0dac07e800708e9003600382eb000e05ac002804d001a005c005800f0046011438c80690f421934008c005000e3cb43ed8a46801f001c002804d003100360118005009a00bc003816b001e004475180b7000a013400382690e32232c59f801b000a013400382690e32232c59f8013001a349c61e4013800e004c53e401b93f239ac61e89f48027001402682690e3223345bb8bbf11962cfc53b8923147a167431685f70041003e002800706364232002c00700260b14237800f0026001c162802b000a006c1d181b68057004c003836a801f004c192800706d6003c014c09504c5003e003801308e900160028735000a0274009800f005600a413c84e9000e0b141308155027e0d3c01a82f10c1a084c32780bb04fa16342848262806b1cc40024029813a001c00982c502aa00a40ce402b800a027400980748053193c6fd827c800b004c0aa803504c616340098261000e0b14095803504c600ac14782790646055414d8005069e23bc0148e4f0b761be44718d59078e0ae43078611017a0b02015c013000e0b140db8013006a001c162802b006e11ba01ac013005b001c058402b80260c940aa802d0026001c162846d005500961ce80ee80431b1c38f859b0909004e00380090c9a001c73180070026008400d8035001d008600389ff004a1c644668005146200c40104037864e049a01ac3a3211900c60038018804b001c7318717004900a62de839d0e990096003802f004a29f404285391d46296a012c007002600bc0478007064e065c08181008047193400391a6803f001c00d8019811e00ba00bc00715ad004e0098007016d004e007800700223a8c175859701810046003908c801f001c127400d800e0baa005c0070013193409c4007800e006c004809d0e6208a439a800b001a07940d4831905e2000409f860d219e09e427486b511ba2bba006c00b0012001c029801a8017001c00d80090e6a08a404e800b001a01340f2834b064a04fc194800510de003c13e801304f20f540ce400f9d460b62006c007001208a404e800d01be01d2006c00700360bbc3b583b10e6a0032005c00904521cc404e8007003600a45ed800b009a07941a5815d091a0ca447183d51cde09e2005c0070036002439a82ef0ed60ec400582570c960ca4006c291117605c40d7800c8017002c863400d85221dac0d5845f0a6e42bc2ef400b800e006c004822901be03dc01440098012003c13c812b04c20554005800700360b3c006834b06320ca4008802504fa111406d82630a6213845fd801705e200043068aef11c623745fc889d078e2cfc0b18ba1053a112c492401784c609f400b886f0706088200bc155000a07e2008c00f04c2001c006834b06520024005801b0052095c00b841a801b003c003800b001a00442c0807c802300ec005400f801e00240058007003600446b48019004a3a8200cc00f1cd1005e2ae81b28023002c003800d0a41003e005800701be06a4006c7810522001c15a801a8017002400583f704f20c94095826102aa003418c814700ae04fa006c00d0012002c13c812b000e006c008827d001e195c03e400f864a055400782f10b2e097413180b9027d003e1928155001e00b2008c00d00160c940aa800700360bbc00881b9027e0e9408f8bc70059004622d83cf0c2e0b3c37381f1060a20b4430866a801b002400582570836095c1fb8279064a04ac1308155001a0c641dd8147027e1ce4178830d1fe9003612b8029000e006c07b864b00f9002e0058ea10c8e27ec4fc8ea30159002e00b800701be0024026801b0046002c0068ffb01be0064113832b0b2e0452006c00b0656007c110400b800e006c004804d01be005c01181c7000e006c004804d002e004406f82f303b2116c011861704d2002c0d080ff025e0524089819f02c20704478860d1b4e219c44e8643053a0ac414f8595088e0034280400b800e037c00d804d002e00240088023001600861fe822680170024134800b11de00c44958a7714562a545dc8a6717f6183449286b511ba1684010859f0f3100c68288ff52135002e005800520c5004606f8023038e037c0118031002204ba018c0df00461ce41348183053600144778221049616240f586330c7229dc53387471ea1008e05c8ea3001e3fec00cc1150656453c00288ef0ca629447fa8a58801f3a8c05c82910d4607f4644862b19aa10d481980c9039a464c04d822500821b6437b800e802f001c06f804d003600a407b90c68013) (q (ReplayFast.packedGroup 6 0xbc43068001013a0034131874109c6237486783dc801b005c00240078012001400a8002800b000c006809c800700240058003033a00240088007000a004a008c0090016000c0ce8009027e001c00c80110631006600480070036004e2508328800704b4004813f0006006418c401180220024351801f0b89000e004801304f2000c13184e104420bc4095813f00420b8c0f7919a80430024003801b065200ac2c04003801204ac1108003000e006c194813f00460b8c0f7839903ba2c8c1778020802704b40048013063204fc00cc2210021004e0048013000e006c194801901060c9200cc0090051001e0058009003206740034019800e005c006c00900e9001e09680090016001c131800d063204fc008858d04410046004800b025600040018c5c800f002412b80070835003600482570aa6002412b80190835002e0048154800b002c00289330d62003400840059706001200fcbe10009006e03980048033038c00240119ffa0012006c0d50009002e0e78004801300240058035008d0026004801f0015002600280090016423c751805c8017075c863800500123c2400c4009825a0034008801b0016009c01785490011002e00680110036002c569401b803600cc006401ba18e075c00280091e12027400cc58d23150046002801b00220064002400980120092013c031147500260048026804b0024127401981c64232004c00d05de00640048ad3004a00b2019c2ef004900b600691bf20ed002600c800d001200b4100802f000a00341778eff00c61954780896709b2159c4c789d313a201ac067819307d617ec81985a51a1e1a145db40318606275a016c005001200341778309004a431a004c019001a0024016802f82a20c0c04b402d801201bc005c02f1dfd002600280090c8e423c05f4009801a0bbc00480250015002600285ab001100660088018804300140698005058e0dc4016401980360012008c28b000900360028011211e003473140119dfe00140068066801f1da426c85670eb900360068047000a003c0e788811931003e0eb800d800a003c0198005001a003c00c801100621cc484782c9004219544eb89d113c2273c4ec82a11fad00c63b4801d003f00d40314011801e0034398809d006209a438c88cd003e1624008401f800a007c019d08f00c500c6002800d013a3db4847805c805f00141858dbb01a60724498850b085a40ca012cf2f000900862b384d90ed2118a00ec0050ace136418580f3003a180a00fc0050616259c780858d0b12032c5334019800a007c007401194ee13a48ca400f801a1cc400780110ed23bfc86384d9199e2ea4323800509b21da43988043145a290c659834911d2206c3d3852d0c0205fc1ec8309203d005e83f80048023010c8638647000a28b45498a430692206c29e8f0914d100360028011001a423c0bd4011800a005c0028011001a006432a89e90b1a11945394019804200944808011001a00640178031006600dc46e883f0b1a32cc48f8a0d14d6403c11c8593054223bc0438fd8806700145f0805c806300340128f2303e200e48a7402f800a28845048a3b0542138c32a8fd913a62f845224019800a00840128901002200340188033005e006438c80370a5a2374659868519123d0c4a9402f805e0012019c005001a11947914031800a0084006865508ca274a012c011001a009432a8eb500be0012012c005001a16ac02440198716233446588d700322ddc59f87a7196619dc4928025118208e42478afc805f1a8c5e380cc802300140088017802e0032013c005002f1954326807e80230014010800d005e00c40088a37002e19544f48653081a298200bca4d069229cc4a185e7059e0884557860d031225fc5418ec50a663ce446988cb10360a9c44f8bf30b4224343fa888506b6111c2eb8b6702ca170403b8e770c8619540f14011800a00840198901005e1b9c0068011044200dc465908f004e016a008c02100662404018802f0a1e132411086530caa00dc41f88cb0e32005c477801103ce07145058a4f054243ba008c021120200342a684d9007200ec1a480108077001420689d28073001420689d0802f10944928fd30daa337c00b4037967e2bd421289251fa618ec87b8079142d00ce002802f004200dc329803900c2453c06680328073195401b8031005e0084110803913b2275c4e989d12156028201cc309000900de0c48030806745b451c8f3b0e3100c601781c7004200bc01880371202195401980391cea275a01cc005081a003201bc00d006a08d40024035a11e0012017c00520fe0014006802f0caa11944f4402f804200340178901006637ec219826903fa1c644658b3f1cf500ce00280210ca628e45118a55019a0d248b680a4805f001400685ab004200bc018c2690e32232c59f90150d960884816402f801a37ec031402d800a1ac444a402b800a0c1c2624023800a0c1c69088df080d00860028093000a003400fc073003700f403140139eda0012006c1d7209e0014009800d0c8e29e4326801b0e323b141d6907f14d1006e814892f145a290c46688cb11ae00645bb8b3f0f4e32cc4928239091e223a00cc38b1dcd005e28c803e8027075c0068647154e28b453c892f002629a4762858d0a6613844658b3f0b42230402580f904422a7a009c0050c8e004c036882b049d) (ReplayFast.packedGroup 2 0x480650012000c04e800104f213a400383190e620bc400282e300160ca41ba816c801700d400540058012002c00180050ed2001c01a801d03e9002e0048003000a095c0c2800f0012154a000c00b0012001c18c8003000a1cd409f83490e62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459416 : (runProg 6 (evenMask 217) (s2459416,get4 s2459416 0) p2459416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h46 h51 h52 h58 h59 h61 h64 h76 h115 h122 h125
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u110 := (R u46 Z2329 46)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459416 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3519,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z978,Z4060,Z978,Z978⟩,Z1638,Z2486⟩,⟨⟨(R u71 Z308 71),Z3746,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1181,Z4130,Z1181,Z1181⟩,Z1892,(R Z2726 u61 61)⟩,⟨⟨(R u76 Z565 76),Z3900,(R u76 Z565 76),(R u76 Z565 76)⟩,Z1390,(R Z2141 u58 58),(R Z2906 u116 116)⟩,⟨⟨Z749,Z3973,Z749,Z749⟩,Z1530,(R Z2302 u61 61),Z3310⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3575,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1035,Z4077,Z1035,Z1035⟩,Z1715,(R u52 Z2554 52)⟩,⟨⟨(R u1 Z370 1),Z3792,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u57 Z1229 57),Z4149,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1967 7),Z2779⟩,⟨⟨Z609,Z3918,Z609,Z609⟩,(R u76 Z1415 76),Z2214,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z802 1),Z3991,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1553,(R u46 Z2348 46),Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3615,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1089 70),Z4094,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1748,(R u51 Z2613 51)⟩,⟨⟨(R Z442 u12 12),Z3837,(R Z442 u12 12),(R Z442 u12 12)⟩,Z1309,Z2005,(R u51 Z2807 51)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3936,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R Z1475 u89 89),Z2240,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z868,Z4009,Z868,Z868⟩,Z1579,Z2406,Z3388⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3706,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u7 Z1127 7),Z4112,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1826,(R u52 Z2663 52)⟩,⟨⟨(R Z496 u12 12),Z3875,(R Z496 u12 12),(R Z496 u12 12)⟩,(R Z1348 u59 59),(R u57 Z2067 57),(R Z2853 u115 115)⟩,⟨⟨(R u7 Z701 7),Z3955,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1508,(R u76 Z2264 76),Z3292⟩,⟨⟨(R u51 Z916 51),Z4043,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1615,Z2432,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3531,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z999 u116 116),Z4064,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u1 Z1656 1),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z312 71),Z3756,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1198,Z4135,Z1198,Z1198⟩,(R u6 Z1912 6),Z2755⟩,⟨⟨(R u76 Z574 76),Z3906,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1403,(R (R Z2167 u105 105) u122 122),(R Z2910 u116 116)⟩,⟨⟨(R u76 Z766 76),Z3977,(R u76 Z766 76),(R u76 Z766 76)⟩,Z1537,(R u46 Z2332 46),Z3314⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3582,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1056 u69 69),Z4081,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1722,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u1 Z379 1),Z3801,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u57 Z1235 57),Z4158,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1977 7),Z2785⟩,⟨⟨Z625,Z3922,Z625,Z625⟩,Z1419,(R Z2221 u123 123),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z814,Z3995,Z814,Z814⟩,Z1563,Z2385,Z3341⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3623,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u70 Z1100 70),Z4099,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u51 Z1763 51),(R u52 (R u51 Z2650 51) 52)⟩,⟨⟨(R u76 Z451 76),Z3854,(R u76 Z451 76),(R u76 Z451 76)⟩,(R (R Z1319 u89 89) u122 122),Z2034,Z2815⟩,⟨⟨(R u70 Z667 70),Z3941,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1485,Z2252,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z880,Z4013,Z880,Z880⟩,Z1584,Z2412,Z3413⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3712,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1142 71),Z4116,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1838,(R u52 Z2667 52)⟩,⟨⟨(R u76 Z507 76),Z3879,(R u76 Z507 76),(R u76 Z507 76)⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2076 57),Z2863⟩,⟨⟨(R u71 Z714 71),Z3959,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1512,(R u76 Z2268 76),Z3298⟩,⟨⟨Z929,Z4047,Z929,Z929⟩,Z1620,(R u46 Z2436 46),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1003 u116 116),Z4068,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u65 Z1673 65),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3760,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1207,Z4139,Z1207,Z1207⟩,(R u70 Z1935 70),Z2761⟩,⟨⟨(R u76 Z578 76),Z3910,(R u76 Z578 76),(R u76 Z578 76)⟩,(R u76 Z1407 76),Z2171,(R u57 Z2928 57)⟩,⟨⟨(R u76 Z777 76),Z3983,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1543,(R u46 Z2337 46),Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3591,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1065 6),Z4086,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1731,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z391,Z3816,Z391,Z391⟩,⟨Z1272,Z4162,Z1272,Z1272⟩,(R u71 Z1991 71),Z2792⟩,⟨⟨Z633,Z3926,Z633,Z633⟩,Z1436,Z2225,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z845,Z3999,Z845,Z845⟩,Z1567,Z2392,Z3375⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3641,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1110,Z4103,Z1110,Z1110⟩,Z1777,(R u52 (R u51 Z2654 51) 52)⟩,⟨⟨(R u76 Z460 76),Z3861,(R u76 Z460 76),(R u76 Z460 76)⟩,Z1328,Z2045,Z2821⟩,⟨⟨(R Z682 u110 110),Z3947,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1490,(R u76 Z2256 76),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z889,Z4034,Z889,Z889⟩,Z1590,Z2416,Z3422⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3719,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1152 71),Z4121,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1850 u116 116),Z2704⟩,⟨⟨Z519,Z3883,Z519,Z519⟩,Z1376,(R u57 Z2083 57),Z2887⟩,⟨⟨(R u71 Z723 71),Z3963,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1519,(R u46 Z2278 46),Z3302⟩,⟨⟨Z951,Z4051,Z951,Z951⟩,Z1627,(R Z2460 u64 64),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3569,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1022,Z4073,Z1022,Z1022⟩,Z1695,(R u52 Z2542 52)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3780,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u57 Z1220 57),Z4144,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1947 70),Z2768⟩,⟨⟨Z596,Z3914,Z596,Z596⟩,(R u76 Z1411 76),(R Z2193 u59 59),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z789,Z3987,Z789,Z789⟩,Z1547,(R u46 Z2342 46),Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3610,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1074 6),Z4090,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1742,(R u52 (R u51 Z2600 51) 52)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3827,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1292 u58 58),Z4166,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2000 71),Z2797⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3932,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R Z1451 u61 61),Z2231,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z858,Z4005,Z858,Z858⟩,Z1572,Z2398,Z3382⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3684,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1120 7),Z4108,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1798 u115 115),(R u52 Z2658 52)⟩,⟨⟨Z474,Z3866,Z474,Z474⟩,(R Z1344 u59 59),Z2054,Z2835⟩,⟨⟨(R u7 Z694 7),Z3951,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1496,Z2260,(R u125 Z3251 125)⟩,⟨⟨Z898,Z4038,Z898,Z898⟩,(R Z1610 u64 64),Z2421,Z3428⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3725,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1158,Z4125,Z1158,Z1158⟩,Z1866,Z2713⟩,⟨⟨(R u76 Z558 76),Z3896,(R u76 Z558 76),(R u76 Z558 76)⟩,Z1382,Z2121,Z2895⟩,⟨⟨(R u71 Z730 71),Z3969,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1525,(R u46 Z2285 46),Z3306⟩,⟨⟨(R u52 Z960 52),Z4055,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1634,(R Z2482 u110 110),Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3521,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z980,Z4061,Z980,Z980⟩,Z1639,(R Z2487 u110 110)⟩,⟨⟨(R u71 Z309 71),Z3749,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1186,Z4131,Z1186,Z1186⟩,(R Z1900 u69 69),(R Z2749 u113 113)⟩,⟨⟨(R u76 Z566 76),Z3901,(R u76 Z566 76),(R u76 Z566 76)⟩,Z1393,Z2158,(R Z2907 u116 116)⟩,⟨⟨Z755,Z3974,Z755,Z755⟩,Z1532,(R (R Z2324 u105 105) u110 110),Z3311⟩⟩,⟨⟨⟨Z35,Z3577,Z35,Z35⟩,⟨Z1043,Z4078,Z1043,Z1043⟩,Z1716,(R u52 Z2557 52)⟩,⟨⟨(R u1 Z373 1),Z3794,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u57 Z1231 57),Z4150,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1968 7),Z2780⟩,⟨⟨Z612,Z3919,Z612,Z612⟩,Z1416,(R (R Z2217 u105 105) u123 123),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u1 Z804 1),Z3992,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1555,(R u46 Z2351 46),Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3616,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1091 70),Z4095,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1751,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R Z443 u12 12),Z3839,(R Z443 u12 12),(R Z443 u12 12)⟩,Z1312,Z2011,Z2808⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3937,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1481,(R Z2245 u12 12),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z873,Z4010,Z873,Z873⟩,Z1581,Z2409,Z3390⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3707,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1129 7),Z4113,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1827,(R u52 Z2664 52)⟩,⟨⟨(R u76 Z503 76),Z3876,(R u76 Z503 76),(R u76 Z503 76)⟩,Z1365,(R u57 Z2070 57),(R Z2854 u115 115)⟩,⟨⟨(R u7 Z703 7),Z3956,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1509,(R u76 Z2265 76),Z3295⟩,⟨⟨Z919,Z4044,Z919,Z919⟩,Z1616,Z2433,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3545,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1000 u116 116),Z4065,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u1 Z1658 1),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z313 71),Z3757,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1200,Z4136,Z1200,Z1200⟩,(R u46 (R u6 Z1914 6) 46),Z2758⟩,⟨⟨(R u76 Z575 76),Z3907,(R u76 Z575 76),(R u76 Z575 76)⟩,(R u76 Z1404 76),(R (R (R Z2168 u105 105) u110 110) u122 122),(R Z2911 u116 116)⟩,⟨⟨(R u76 Z771 76),Z3978,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1538,(R u46 Z2333 46),Z3315⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3583,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1057,Z4082,Z1057,Z1057⟩,Z1724,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u1 Z382 1),Z3803,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1269,Z4159,Z1269,Z1269⟩,(R u7 Z1978 7),Z2786⟩,⟨⟨(R Z627 u69 69),Z3923,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u76 Z1420 76),(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u65 Z821 65),Z3996,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1564,Z2387,Z3353⟩⟩,⟨⟨⟨Z190,Z3625,Z190,Z190⟩,⟨(R u70 Z1102 70),Z4100,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1768,(R u52 (R u51 Z2651 51) 52)⟩,⟨⟨Z454,Z3858,Z454,Z454⟩,(R (R Z1320 u89 89) u122 122),Z2038,(R u51 Z2817 51)⟩,⟨⟨(R u70 Z670 70),Z3942,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1486,(R u76 Z2253 76),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z882,Z4014,Z882,Z882⟩,Z1585,Z2413,Z3415⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3713,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1144 71),Z4118,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1846 u116 116),(R u52 Z2673 52)⟩,⟨⟨(R u76 Z510 76),Z3880,(R u76 Z510 76),(R u76 Z510 76)⟩,(R Z1373 u123 123),(R u57 Z2078 57),(R u52 Z2865 52)⟩,⟨⟨(R u71 Z717 71),Z3960,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1513,(R u76 Z2269 76),Z3299⟩,⟨⟨(R Z947 u115 115),Z4048,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1623,(R u46 Z2439 46),Z3479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1006,Z4069,Z1006,Z1006⟩,(R u65 Z1679 65),(R u57 Z2505 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3762,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1210,Z4140,Z1210,Z1210⟩,(R u70 Z1938 70),Z2762⟩,⟨⟨(R u76 Z579 76),Z3911,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1408,Z2174,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u76 Z778 76),Z3984,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1544,(R u46 Z2339 46),Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3593,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1067 6),Z4087,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1733,(R u52 (R u51 Z2595 51) 52)⟩,⟨⟨(R u65 Z396 65),Z3817,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1274,Z4163,Z1274,Z1274⟩,(R u71 Z1993 71),Z2793⟩,⟨⟨(R u6 Z635 6),Z3929,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1442,Z2226,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z847,Z4000,Z847,Z847⟩,Z1569,Z2393,Z3376⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3651,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u7 Z1113 7),Z4104,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1783,(R u52 (R u51 Z2655 51) 52)⟩,⟨⟨(R u76 Z463 76),Z3862,(R u76 Z463 76),(R u76 Z463 76)⟩,Z1330,Z2048,(R u51 Z2823 51)⟩,⟨⟨Z686,Z3948,Z686,Z686⟩,Z1492,Z2257,(R u125 Z3239 125)⟩,⟨⟨Z892,Z4035,Z892,Z892⟩,Z1593,Z2418,Z3424⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3721,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u71 Z1153 71),Z4122,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1851 u116 116),Z2707⟩,⟨⟨Z526,Z3884,Z526,Z526⟩,Z1377,Z2086,Z2888⟩,⟨⟨(R u71 Z726 71),Z3964,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1520,(R u46 Z2280 46),Z3303⟩,⟨⟨Z952,Z4052,Z952,Z952⟩,Z1628,Z2469,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3570,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1025 u5 5),Z4074,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1696,(R u52 Z2545 52)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3786,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u57 Z1223 57),Z4145,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1950 70),Z2770⟩,⟨⟨Z599,Z3915,Z599,Z599⟩,Z1412,(R Z2194 u59 59),Z3097⟩,⟨⟨Z792,Z3988,Z792,Z792⟩,Z1549,(R u46 Z2343 46),Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3611,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1076 6),Z4091,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1744,(R u52 (R u51 Z2601 51) 52)⟩,⟨⟨Z421,Z3830,Z421,Z421⟩,⟨(R Z1293 u58 58),Z4167,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2002 71),Z2803⟩,⟨⟨(R u6 Z644 6),Z3933,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1452 u61 61),Z2234,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z860,Z4006,Z860,Z860⟩,Z1573,Z2399,Z3384⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3690,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u7 Z1122 7),Z4109,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1799,(R u52 Z2660 52)⟩,⟨⟨Z490,Z3868,Z490,Z490⟩,(R Z1345 u59 59),Z2059,Z2836⟩,⟨⟨(R u7 Z695 7),Z3952,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1497,Z2261,(R u125 Z3253 125)⟩,⟨⟨Z900,Z4039,Z900,Z900⟩,(R Z1611 u64 64),Z2425,Z3441⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3729,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1163,Z4127,Z1163,Z1163⟩,Z1869,(R Z2721 u61 61)⟩,⟨⟨(R u76 Z559 76),Z3897,(R u76 Z559 76),(R u76 Z559 76)⟩,Z1384,(R u46 Z2122 46),Z2899⟩,⟨⟨(R u71 Z732 71),Z3970,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1526,Z2287,Z3307⟩,⟨⟨(R u52 Z964 52),Z4056,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1635,(R Z2483 u110 110),Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3522,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z988,Z4062,Z988,Z988⟩,(R u1 Z1647 1),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u71 Z310 71),Z3750,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1194,Z4132,Z1194,Z1194⟩,(R Z1901 u69 69),Z2753⟩,⟨⟨(R u76 Z567 76),Z3902,(R u76 Z567 76),(R u76 Z567 76)⟩,(R Z1400 u12 12),(R (R (R Z2164 u105 105) u110 110) u122 122),(R Z2908 u116 116)⟩,⟨⟨(R Z760 u12 12),Z3975,(R Z760 u12 12),(R Z760 u12 12)⟩,Z1534,(R u46 Z2330 46),Z3312⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3578,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1051 u69 69),Z4079,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1720,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z376 1),Z3795,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u57 Z1232 57),Z4151,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1973 7),Z2781⟩,⟨⟨Z613,Z3920,Z613,Z613⟩,(R u76 Z1417 76),(R (R Z2219 u105 105) u123 123),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u1 Z806 1),Z3993,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1561,Z2382,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3619,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1095 70),Z4097,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u51 Z1754 51),(R u52 (R u51 Z2648 51) 52)⟩,⟨⟨(R u76 Z448 76),Z3840,(R u76 Z448 76),(R u76 Z448 76)⟩,(R (R Z1317 u89 89) u122 122),Z2016,(R u51 Z2811 51)⟩,⟨⟨(R u70 Z661 70),Z3938,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1482,Z2250,Z3211⟩,⟨⟨Z875,Z4011,Z875,Z875⟩,Z1582,Z2410,Z3408⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3708,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1130 7),Z4114,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1830,(R u52 Z2665 52)⟩,⟨⟨(R u76 Z504 76),Z3877,(R u76 Z504 76),(R u76 Z504 76)⟩,(R (R Z1370 u89 89) u123 123),(R u57 Z2072 57),(R Z2858 u115 115)⟩,⟨⟨(R u7 Z704 7),Z3957,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1510,Z2266,Z3296⟩,⟨⟨Z925,Z4045,Z925,Z925⟩,Z1617,Z2434,Z3470⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3546,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1001 u116 116),Z4066,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1661,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3758,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1202,Z4137,Z1202,Z1202⟩,(R u6 Z1915 6),Z2759⟩,⟨⟨(R u76 Z576 76),Z3908,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1405,(R (R Z2169 u110 110) u122 122),(R u57 Z2926 57)⟩,⟨⟨(R u76 Z772 76),Z3981,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1540,(R u46 Z2335 46),Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3585,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1060 6),Z4083,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1727,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u1 Z383 1),Z3805,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1270,Z4160,Z1270,Z1270⟩,Z1979,Z2790⟩,⟨⟨(R Z628 u69 69),Z3924,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u76 Z1421 76),Z2223,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u65 Z824 65),Z3997,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1565,Z2388,Z3372⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3632,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1103 70),Z4101,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1773,(R u52 (R u51 Z2652 51) 52)⟩,⟨⟨Z457,Z3859,Z457,Z457⟩,(R Z1321 u122 122),Z2042,(R u51 Z2818 51)⟩,⟨⟨(R u70 Z673 70),Z3945,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1487,Z2254,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z884,Z4032,Z884,Z884⟩,Z1586,Z2414,Z3417⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3716,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1146 71),Z4119,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1848 u116 116),Z2700⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2080 57),(R u52 Z2872 52)⟩,⟨⟨(R u71 Z720 71),Z3961,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1514,Z2270,Z3300⟩,⟨⟨(R Z949 u115 115),Z4049,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1624,Z2442,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1013,Z4070,Z1013,Z1013⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2506 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3763,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1212,Z4142,Z1212,Z1212⟩,(R u70 Z1941 70),Z2764⟩,⟨⟨Z580,Z3912,Z580,Z580⟩,(R u76 Z1409 76),Z2183,Z3052⟩,⟨⟨Z781,Z3985,Z781,Z781⟩,Z1545,(R u46 Z2340 46),Z3321⟩⟩,⟨⟨⟨Z88,Z3595,Z88,Z88⟩,⟨(R u6 Z1069 6),Z4088,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1736,(R u52 (R u51 Z2597 51) 52)⟩,⟨⟨(R u65 Z399 65),Z3823,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1283,Z4164,Z1283,Z1283⟩,(R u71 Z1994 71),Z2794⟩,⟨⟨(R u6 Z638 6),Z3930,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1445,Z2228,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z854,Z4001,Z854,Z854⟩,Z1570,Z2394,Z3378⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3661,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u7 Z1116 7),Z4105,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1795 u115 115),(R u52 (R u51 Z2656 51) 52)⟩,⟨⟨Z466,Z3863,Z466,Z466⟩,Z1333,Z2049,(R u51 Z2824 51)⟩,⟨⟨(R u7 Z688 7),Z3949,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1493,(R u76 Z2258 76),Z3245⟩,⟨⟨Z894,Z4036,Z894,Z894⟩,Z1601,Z2419,Z3425⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3722,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u71 Z1155 71),Z4123,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1852,Z2710⟩,⟨⟨(R u76 Z554 76),Z3885,(R u76 Z554 76),(R u76 Z554 76)⟩,Z1379,Z2117,Z2889⟩,⟨⟨(R u71 Z727 71),Z3965,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1522,(R u46 Z2281 46),Z3304⟩,⟨⟨(R u52 Z955 52),Z4053,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1629,Z2470,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3572,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1027 u5 5),Z4075,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1701,Z2548⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3787,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u57 Z1225 57),Z4146,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1958,Z2771⟩,⟨⟨(R Z602 u5 5),Z3916,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u76 Z1413 76),(R Z2195 u59 59),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u1 Z795 1),Z3989,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1550,(R u46 Z2345 46),Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3613,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1077 6),Z4092,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1746,(R u51 Z2606 51)⟩,⟨⟨Z431,Z3833,Z431,Z431⟩,(R Z1294 u58 58),(R u71 Z2003 71),Z2804⟩,⟨⟨(R u6 Z647 6),Z3934,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1453 u61 61),Z2235,Z3158⟩,⟨⟨Z863,Z4007,Z863,Z863⟩,Z1575,Z2401,Z3385⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3696,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u7 Z1124 7),Z4110,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u52 Z1805 52),(R u52 Z2661 52)⟩,⟨⟨Z493,Z3873,Z493,Z493⟩,(R Z1346 u59 59),Z2060,Z2840⟩,⟨⟨(R u7 Z697 7),Z3953,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1499,(R u76 Z2262 76),(R Z3262 u123 123)⟩,⟨⟨(R u51 Z907 51),Z4040,(R u51 Z907 51),(R u51 Z907 51)⟩,(R Z1612 u64 64),Z2427,Z3443⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3735,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1168,Z4128,Z1168,Z1168⟩,(R Z1874 u5 5),(R Z2722 u61 61)⟩,⟨⟨(R u76 Z560 76),Z3898,(R u76 Z560 76),(R u76 Z560 76)⟩,Z1386,(R u46 Z2124 46),Z2900⟩,⟨⟨Z735,Z3971,Z735,Z735⟩,Z1528,Z2289,Z3308⟩,⟨⟨(R u52 Z966 52),Z4058,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1636,(R Z2484 u110 110),Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3524,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z998,Z4063,Z998,Z998⟩,(R u1 Z1655 1),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z311 71),Z3754,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1196,Z4133,Z1196,Z1196⟩,Z1905,Z2754⟩,⟨⟨(R u76 Z568 76),Z3905,(R u76 Z568 76),(R u76 Z568 76)⟩,Z1402,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2909⟩,⟨⟨(R Z761 u12 12),Z3976,(R Z761 u12 12),(R Z761 u12 12)⟩,Z1535,(R u46 Z2331 46),Z3313⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3579,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1053 u69 69),Z4080,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1721,Z2586⟩,⟨⟨(R u1 Z377 1),Z3797,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u57 Z1234 57),Z4152,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1976 7),Z2784⟩,⟨⟨Z616,Z3921,Z616,Z616⟩,(R u76 Z1418 76),(R (R Z2220 u105 105) u123 123),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u1 Z811 1),Z3994,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1562,Z2383,Z3339⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3620,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u70 Z1097 70),Z4098,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u51 Z1760 51),(R u52 (R u51 Z2649 51) 52)⟩,⟨⟨(R u76 Z450 76),Z3841,(R u76 Z450 76),(R u76 Z450 76)⟩,(R (R Z1318 u89 89) u122 122),Z2028,Z2814⟩,⟨⟨(R u70 Z664 70),Z3939,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1483,Z2251,Z3231⟩,⟨⟨Z878,Z4012,Z878,Z878⟩,Z1583,Z2411,Z3412⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3710,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1139 71),Z4115,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1836,(R u52 Z2666 52)⟩,⟨⟨(R u76 Z506 76),Z3878,(R u76 Z506 76),(R u76 Z506 76)⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2074 57),Z2859⟩,⟨⟨(R u7 Z706 7),Z3958,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1511,(R u76 Z2267 76),Z3297⟩,⟨⟨Z926,Z4046,Z926,Z926⟩,Z1619,Z2435,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1002 u116 116),Z4067,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u65 Z1670 65),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z315,Z3759,Z315,Z315⟩,⟨Z1204,Z4138,Z1204,Z1204⟩,(R u46 (R u6 Z1925 6) 46),Z2760⟩,⟨⟨(R u76 Z577 76),Z3909,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1406,Z2170,(R u57 Z2927 57)⟩,⟨⟨Z775,Z3982,Z775,Z775⟩,Z1541,(R u46 Z2336 46),Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3589,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1063 6),Z4085,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1730,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u1 Z386 1),Z3806,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1271,Z4161,Z1271,Z1271⟩,(R u71 Z1988 71),Z2791⟩,⟨⟨(R Z631 u69 69),Z3925,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1428,Z2224,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3998,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1566,Z2390,Z3373⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3633,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1105,Z4102,Z1105,Z1105⟩,Z1774,(R u52 (R u51 Z2653 51) 52)⟩,⟨⟨(R u76 Z459 76),Z3860,(R u76 Z459 76),(R u76 Z459 76)⟩,Z1322,Z2043,Z2820⟩,⟨⟨(R u70 Z676 70),Z3946,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1488,Z2255,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z886,Z4033,Z886,Z886⟩,Z1587,Z2415,Z3418⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3718,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1148 71),Z4120,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1849 u116 116),Z2703⟩,⟨⟨Z516,Z3882,Z516,Z516⟩,Z1375,(R u57 Z2081 57),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z721 71),Z3962,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1518,Z2276,Z3301⟩,⟨⟨(R Z950 u115 115),Z4050,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1626,(R u46 Z2448 46),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3568,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1019,Z4072,Z1019,Z1019⟩,Z1693,Z2541⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3778,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1213,Z4143,Z1213,Z1213⟩,(R u70 Z1944 70),Z2767⟩,⟨⟨Z590,Z3913,Z590,Z590⟩,Z1410,(R Z2191 u59 59),(R u52 Z3072 52)⟩,⟨⟨(R u76 Z784 76),Z3986,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1546,(R u46 Z2341 46),Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3596,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1073 6),Z4089,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1741,(R u52 (R u51 Z2598 51) 52)⟩,⟨⟨(R u65 Z405 65),Z3826,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1291 u58 58),Z4165,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1997 71),Z2796⟩,⟨⟨(R u6 Z641 6),Z3931,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1450 u61 61),Z2229,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z856,Z4002,Z856,Z856⟩,Z1571,Z2396,Z3380⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3670,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1118 7),Z4106,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1797 u115 115),(R u52 (R u51 Z2657 51) 52)⟩,⟨⟨Z472,Z3864,Z472,Z472⟩,Z1339,Z2051,Z2834⟩,⟨⟨(R u7 Z691 7),Z3950,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1494,(R u76 Z2259 76),Z3247⟩,⟨⟨Z896,Z4037,Z896,Z896⟩,(R Z1609 u64 64),Z2420,Z3427⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3724,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u71 Z1156 71),Z4124,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1860,Z2712⟩,⟨⟨(R u76 Z557 76),Z3886,(R u76 Z557 76),(R u76 Z557 76)⟩,Z1380,(R u46 Z2118 46),Z2893⟩,⟨⟨(R u71 Z729 71),Z3966,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1523,(R u46 Z2283 46),Z3305⟩,⟨⟨(R u52 Z958 52),Z4054,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1633,Z2471,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3574,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1028 u5 5),Z4076,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1710,(R u52 Z2553 52)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3789,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u57 Z1226 57),Z4148,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1965 7),Z2776⟩,⟨⟨Z607,Z3917,Z607,Z607⟩,Z1414,(R Z2196 u59 59),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u1 Z798 1),Z3990,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1552,(R u46 Z2346 46),Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3614,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,Z4093,Z1079,Z1079⟩,Z1747,(R u51 Z2607 51)⟩,⟨⟨Z440,Z3835,Z440,Z440⟩,(R Z1295 u58 58),(R u71 Z2004 71),Z2806⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3935,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R Z1454 u61 61),Z2237,(R u46 Z3178 46)⟩,⟨⟨Z866,Z4008,Z866,Z866⟩,Z1578,Z2404,Z3386⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3703,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u7 Z1126 7),Z4111,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u52 Z1819 52),(R u52 Z2662 52)⟩,⟨⟨(R Z495 u12 12),Z3874,(R Z495 u12 12),(R Z495 u12 12)⟩,(R Z1347 u59 59),Z2061,Z2841⟩,⟨⟨(R u7 Z700 7),Z3954,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1500,Z2263,Z3291⟩,⟨⟨(R u51 Z913 51),Z4041,(R u51 Z913 51),(R u51 Z913 51)⟩,(R Z1613 u64 64),Z2430,Z3445⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3739,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1174,Z4129,Z1174,Z1174⟩,(R Z1876 u5 5),(R Z2724 u61 61)⟩,⟨⟨(R u76 Z563 76),Z3899,(R u76 Z563 76),(R u76 Z563 76)⟩,Z1388,(R u46 Z2130 46),Z2905⟩,⟨⟨Z739,Z3972,Z739,Z739⟩,Z1529,Z2294,Z3309⟩,⟨⟨Z972,Z4059,Z972,Z972⟩,Z1637,(R Z2485 u110 110),Z3517⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459416 ok2459416)
