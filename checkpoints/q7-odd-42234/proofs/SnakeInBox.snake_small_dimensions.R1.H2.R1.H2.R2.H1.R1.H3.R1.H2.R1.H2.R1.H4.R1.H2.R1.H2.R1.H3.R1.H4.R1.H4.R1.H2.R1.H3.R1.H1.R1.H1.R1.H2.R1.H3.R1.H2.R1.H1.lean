import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132507057873069) (lf 286739) (lf 286739)) (node (lf 10773348923200854310916) (lf 3219847) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11658900734477227884572) (lf 138553766936676) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 8855446076609906966672)) (node (node (lf 647175) (lf 132507192107241) (lf 647175) (lf 647175)) (node (lf 128104447385737) (lf 14362001415) (lf 128104447385737) (lf 128104447385737)) (lf 35738356228129) (lf 120960977551514)) (node (node (lf 118209782161559) (lf 140754603065534) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819243183) (lf 14630977560) (lf 12819243183) (lf 12819243183)) (lf 1026932878448541828) (lf 7181475939)) (node (node (lf 14832378013) (lf 3195173) (lf 14832378013) (lf 14832378013)) (node (lf 855785096552431766) (lf 136351925076026) (lf 855785096552431766) (lf 855785096552431766)) (lf 129207314800843) (lf 62129453998121))) (node (node (node (lf 172037) (lf 1957999) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 12214902838) (lf 56627600613411) (lf 56627600613411)) (node (lf 9298023808194401697964) (lf 139654889193596) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1761367)) (node (node (lf 270353) (lf 8892402629997261095088) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 16912449543) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744825) (lf 139103053766813)) (node (node (lf 3246879172297385738248) (lf 141303956119745) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 62126769446953) (lf 14631108648) (lf 62126769446953) (lf 62126769446953)) (lf 127007083520195) (lf 486445941139456068)) (node (node (lf 12819095707) (lf 3260721) (lf 12819095707) (lf 12819095707)) (node (lf 101717107974297) (lf 117661166649416) (lf 101717107974297) (lf 101717107974297)) (lf 14832738507) (lf 136904835899561))) (node (node (node (lf 1122313) (lf 69826438291503) (lf 1122313) (lf 1122313)) (node (lf 100617059360931) (lf 15301910628) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705591) (lf 66526963769431)) (node (node (lf 10403094675) (lf 17249018089) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 13422362641) (lf 7315234859) (lf 7315234859)) (lf 9445602264933595480224) (lf 17114554583)) (node (node (lf 7969822190145161576584) (lf 3178761) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8855301943827497320592) (lf 15033860192) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 44535120437257) (lf 468430992672604198)) (node (node (lf 88521357631641) (lf 3178821) (lf 88521357631641) (lf 88521357631641)) (node (lf 136901614182553) (lf 16107044948) (lf 136901614182553) (lf 136901614182553)) (lf 14027448523) (lf 495455339819909162))) (node (node (node (lf 630829) (lf 140203773485231) (lf 630829) (lf 630829)) (node (lf 26940786647049) (lf 10200743943) (lf 26940786647049) (lf 26940786647049)) (lf 140200686117023) (lf 123709622509721)) (node (node (lf 30238247673875) (lf 17249050813) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906218149) (lf 16107044881) (lf 15906218149) (lf 15906218149)) (lf 46734143692867) (lf 436899747296051232)) (node (node (lf 981886983952629915) (lf 3326223) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34638441930775) (lf 126456051843126) (lf 34638441930775) (lf 34638441930775)) (lf 128106595131529) (lf 57731273498697)) (node (node (lf 3422855203) (lf 3342673) (lf 3422855203) (lf 3422855203)) (node (lf 105015911211163) (lf 15705260138) (lf 105015911211163) (lf 105015911211163)) (lf 62128917192777) (lf 59930565189709)))) (node (node (node (node (lf 1204357) (lf 139104127639757) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 1106053) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557187741) (lf 136354877866086) (lf 106115557187741) (lf 106115557187741)) (lf 5704933395)) (node (node (lf 1302673) (lf 132507192074417) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123428) (lf 15033171975) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738221944865) (lf 53332555767837)) (node (node (lf 6715326495144419672198) (lf 141304358969585) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040452267) (lf 128653061865496) (lf 16040452267) (lf 16040452267)) (lf 56629748359235) (lf 6913024067)) (node (node (lf 8117414157133615939732) (lf 3162407) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953558553) (lf 12885590080) (lf 35737953558553) (lf 35737953558553)) (lf 1053962173398221003) (lf 136904835916005))) (node (node (node (lf 1220741) (lf 62129856929839) (lf 1220741) (lf 1220741)) (node (lf 56628003266595) (lf 12885991488) (lf 56628003266595) (lf 56628003266595)) (lf 9298023808193998979228) (lf 396364601467912214)) (node (node (lf 1319057) (lf 811091) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 10200743953) (lf 129204361715875) (lf 129204361715875)) (lf 106115557171377) (lf 1135028616763637916)) (node (node (lf 84122774184073) (lf 9482770506747171569856) (lf 84122774184073) (lf 84122774184073)) (node (lf 91882494649641645356941328) (lf 128654135607336) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 127007486173379) (lf 486445941139210276)) (node (node (lf 1564831) (lf 3277107) (lf 1564831) (lf 1564831)) (node (lf 136902151184567) (lf 126457259802696) (lf 136902151184567) (lf 136902151184567)) (lf 15906513101) (lf 132506789159081))) (node (node (node (lf 79791760605864921497911300) (lf 132507192090855) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6715398561535624495238) (lf 15704563818) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216672799) (lf 66526426882073)) (node (node (lf 46730922074131) (lf 141303956185273) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009381) (lf 14362001425) (lf 4094009381) (lf 4094009381)) (lf 4765294659) (lf 17114521807)) (node (node (lf 87421711769747) (lf 3326217) (lf 87421711769747) (lf 87421711769747)) (node (lf 3959840803) (lf 16107602032) (lf 3959840803) (lf 3959840803)) (lf 3837319128084159971336) (lf 131407277777063)) (node (node (lf 123708011454623) (lf 3342661) (lf 123708011454623) (lf 123708011454623)) (node (lf 9150449853405299277976) (lf 14631485526) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 13893198023) (lf 131407546245291))) (node (node (node (lf 1679505) (lf 9372026984762365821102) (lf 1679505) (lf 1679505)) (node (lf 3837174995301750325256) (lf 1474567) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 140200551866543) (lf 136904298930377)) (node (node (lf 47832447000599) (lf 16980484285) (lf 47832447000599) (lf 47832447000599)) (node (lf 3288719403) (lf 16912449553) (lf 3288719403) (lf 3288719403)) (lf 46734412161093) (lf 15101304993)) (node (node (lf 2214830101) (lf 3277077) (lf 2214830101) (lf 2214830101)) (node (lf 279253966913945638) (lf 138550679928886) (lf 279253966913945638) (lf 279253966913945638)) (lf 8560262138234951729288) (lf 62129454243881)) (node (node (lf 6644097059) (lf 3318163) (lf 6644097059) (lf 6644097059)) (node (lf 103366643761306) (lf 17047437438) (lf 103366643761306) (lf 103366643761306)) (lf 101553901350691461164236816) (lf 68727060930661)))) (node (node (node (node (lf 1335431) (lf 132507057823917) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 1187973) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100906021037) (lf 136355146301546) (lf 139100906021037) (lf 139100906021037)) (lf 51132995624981)) (node (node (lf 1433735) (lf 132507057856689) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034107016) (lf 15435874311) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 292768064666468384) (lf 68725718556701)) (node (node (lf 7896026205551422750854) (lf 141304358772929) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8781505959783715651750) (lf 139648178307096) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630151012419) (lf 1876069)) (node (node (lf 4228128799) (lf 3326247) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136281) (lf 125357211287616) (lf 66524279136281) (lf 66524279136281)) (lf 5436448837) (lf 132506789404873))) (node (node (node (lf 73735) (lf 69826572574799) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 1089620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823350956091) (lf 14430036119)) (node (node (lf 1543675923) (lf 2072825) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 1474577) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728417) (lf 17114603739)) (node (node (lf 101715631349911) (lf 3162371) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030849705) (lf 139649252048936) (lf 132503030849705) (lf 132503030849705)) (lf 8486466157489772093574) (lf 128108474179749)) (node (node (lf 53330676293663) (lf 3309881) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288703145) (lf 138551887888456) (lf 106115288703145) (lf 106115288703145)) (lf 8707854109071898132676) (lf 9150634525732254580904))) (node (node (node (lf 7379454313395251101828) (lf 140203907735783) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486322024707295297670) (lf 16644087928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691405495) (lf 66526426865737)) (node (node (lf 86321931657363) (lf 8389492828) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686315) (lf 15033171985) (lf 11879686315) (lf 11879686315)) (lf 5033746499) (lf 1144037465017401502)) (node (node (lf 120407060603027) (lf 3260685) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416622757) (lf 102266795671606) (lf 12416622757) (lf 12416622757)) (lf 128106595147973) (lf 130857454854310)) (node (node (lf 123708011454617) (lf 3342663) (lf 123708011454617) (lf 123708011454617)) (node (lf 34638576115755) (lf 128657222615126) (lf 34638576115755) (lf 34638576115755)) (lf 16040714439) (lf 130857723322538))) (node (node (node (lf 1417373) (lf 62129856946281) (lf 1417373) (lf 1417373)) (node (lf 92919941079177) (lf 12482723847) (lf 92919941079177) (lf 92919941079177)) (lf 9371810785588751548590) (lf 1117015867454570696)) (node (node (lf 84022336846697872777953286) (lf 1040494) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228243499) (lf 92369177608216) (lf 4228243499) (lf 4228243499)) (lf 97926090784102505085681668) (lf 15101206689)) (node (node (lf 6241361941) (lf 3277079) (lf 6241361941) (lf 6241361941)) (node (lf 279253416822489110) (lf 12482936890) (lf 279253416822489110) (lf 279253416822489110)) (lf 1486246156383649867) (lf 66528037642341)) (node (node (lf 11476983971) (lf 3342701) (lf 11476983971) (lf 11476983971)) (node (lf 35738222026781) (lf 131956428636256) (lf 35738222026781) (lf 35738222026781)) (lf 132505178595529) (lf 68727060930605)))) (node (node (node (node (lf 1597603) (lf 9298240007368016167084) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 11275378728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139101174472885) (lf 138554572243056) (lf 139101174472885) (lf 139101174472885)) (lf 414379549934633028)) (node (node (lf 1695919) (lf 141303419314353) (lf 1695919) (lf 1695919)) (node (lf 10994520702001000833058) (lf 16107044871) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691421873) (lf 123709890977997)) (node (node (lf 31337759301653) (lf 141304224686273) (lf 31337759301653) (lf 31337759301653)) (node (lf 62126769446959) (lf 105564391079976) (lf 62126769446959) (lf 62126769446959)) (lf 98531217785703672605851654) (lf 55531981545509)) (node (node (lf 10805829783) (lf 3309867) (lf 10805829783) (lf 10805829783)) (node (lf 66524279021593) (lf 136352327729216) (lf 66524279021593) (lf 66524279021593)) (lf 7315497029) (lf 128108608430249))) (node (node (node (lf 1122439) (lf 61030076833839) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 1785989) (lf 127004935774371) (lf 127004935774371)) (lf 69823350956079) (lf 48934106603593)) (node (node (lf 3422740499) (lf 2072757) (lf 3422740499) (lf 3422740499)) (node (lf 1417261) (lf 12482723857) (lf 1417261) (lf 1417261)) (lf 141300197630113) (lf 15101255839)) (node (node (lf 6789122479188201341064) (lf 3227907) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132504104607917) (lf 13423247432) (lf 132504104607917) (lf 132504104607917)) (lf 48933166964805) (lf 61029808365639)) (node (node (lf 53330676293657) (lf 3309885) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614280857) (lf 15033172052) (lf 136901614280857) (lf 136901614280857)) (lf 7449747535) (lf 61030211084331))) (node (node (node (lf 237573) (lf 140203907735727) (lf 237573) (lf 237573)) (node (lf 22542605918217) (lf 17046741118) (lf 22542605918217) (lf 22542605918217)) (lf 106115691372719) (lf 53332287234073)) (node (node (lf 702645114753925252) (lf 68726725247036) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11879686309) (lf 15435874321) (lf 11879686309) (lf 11879686309)) (lf 13624713411) (lf 53332488683600)) (node (node (lf 120409073901723) (lf 3211535) (lf 120409073901723) (lf 120409073901723)) (node (lf 12148056213) (lf 117659958689846) (lf 12148056213) (lf 12148056213)) (lf 128106595147913) (lf 130857387475110)) (node (node (lf 8265006124671624741008) (lf 3293515) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 279255615845777434) (lf 139652339056726) (lf 279255615845777434) (lf 279255615845777434)) (lf 62128917192783) (lf 1941613))) (node (node (node (lf 253969) (lf 508967238281003088) (lf 253969) (lf 253969)) (node (lf 128105521160359) (lf 13422362631) (lf 128105521160359) (lf 128105521160359)) (lf 9371806279240076607646) (lf 14832853195)) (node (node (lf 100615582834835) (lf 8523726910) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449600047) (lf 105563317338136) (lf 7449600047) (lf 7449600047)) (lf 125907840311491) (lf 123709890896033)) (node (node (lf 12684861595) (lf 3178785) (lf 12684861595) (lf 12684861595)) (node (lf 855785096552431766) (lf 125356808634426) (lf 855785096552431766) (lf 855785096552431766)) (lf 129206375243971) (lf 66527500738601)) (node (node (lf 55528088969251) (lf 3309935) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723839311917) (lf 126459138850916) (lf 68723839311917) (lf 68723839311917)) (lf 132506252353741) (lf 110016824881924623630434348))))) (node (node (node (node (node (lf 548883) (lf 139104127639781) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 57349) (lf 95119098552483) (lf 95119098552483)) (node (lf 11658900736126696652828) (lf 139653278580836) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 8855446076609906933904)) (node (node (lf 647199) (lf 132507192107185) (lf 647199) (lf 647199)) (node (lf 128105521225897) (lf 14362402902) (lf 128105521225897) (lf 128105521225897)) (lf 35738356162593) (lf 1810525)) (node (node (lf 100615985488019) (lf 141304359002353) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040468655) (lf 123155503644696) (lf 16040468655) (lf 16040468655)) (lf 1026932878649892996) (lf 6778806339)) (node (node (lf 12684861589) (lf 3227941) (lf 12684861589) (lf 12684861589)) (node (lf 104465886920854) (lf 138550948364346) (lf 104465886920854) (lf 104465886920854)) (lf 129207314768067) (lf 66527500509225))) (node (node (node (lf 303109) (lf 62129856929895) (lf 303109) (lf 303109)) (node (lf 30239724216359) (lf 12482723845) (lf 30239724216359) (lf 30239724216359)) (lf 9298023808194401697948) (lf 47834326425623)) (node (node (lf 401425) (lf 9445818464107209818288) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 16912539772) (lf 129204227498147) (lf 129204227498147)) (lf 106115691323553) (lf 139103322218701)) (node (node (lf 3246879176145877778440) (lf 141303419248833) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 91880723694654925561987088) (lf 123156577386536) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 118211393167559) (lf 486445941139456036)) (node (node (lf 1302683) (lf 3309873) (lf 1302683) (lf 1302683)) (node (lf 136901614297269) (lf 14631370824) (lf 136901614297269) (lf 136901614297269)) (lf 15906480331) (lf 128108474212521))) (node (node (node (lf 40134926082057) (lf 110620845065368920025317422) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338427555) (lf 15435874309) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705583) (lf 53332287348761)) (node (node (lf 10403111059) (lf 17249018073) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 13422960712) (lf 3288703013) (lf 3288703013)) (lf 9445602264933327044768) (lf 14698602655)) (node (node (lf 7969822190145161560200) (lf 3211529) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959873587) (lf 15302295652) (lf 3959873587) (lf 3959873587)) (lf 48933703852041) (lf 495453140528185382)) (node (node (lf 106113677910173) (lf 3195205) (lf 106113677910173) (lf 106113677910173)) (node (lf 9150449853405433594024) (lf 16643981396) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 14027448519) (lf 486447590205374506))) (node (node (node (lf 9887797121271134814212) (lf 140203773452495) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 2066251531580122365960) (lf 10201653272) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 105015911309487) (lf 136903762043081)) (node (node (lf 47830433718291) (lf 141304224653533) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906349229) (lf 16107315312) (lf 15906349229) (lf 15906349229)) (lf 55530236715075) (lf 15101305049)) (node (node (lf 1286173) (lf 3178773) (lf 1286173) (lf 1286173)) (node (lf 34638307680279) (lf 128655075131446) (lf 34638307680279) (lf 34638307680279)) (lf 8560262142083443769540) (lf 57731273498665)) (node (node (lf 6644080675) (lf 3178845) (lf 6644080675) (lf 6644080675)) (node (lf 104466222637226) (lf 16107913328) (lf 104466222637226) (lf 104466222637226)) (lf 101553310987325458780586000) (lf 59930565189677)))) (node (node (node (node (lf 1335429) (lf 139104127639725) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 139269) (lf 125906229436579) (lf 125906229436579)) (node (lf 139101174472891) (lf 138553901154406) (lf 139101174472891) (lf 139101174472891)) (lf 5839151171)) (node (node (lf 1433745) (lf 141303419363537) (lf 1433745) (lf 1433745)) (node (lf 8560081976655523119240) (lf 15033491552) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 2398355985748246003744) (lf 68725987057741)) (node (node (lf 7895918115861830975622) (lf 141304358969537) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226791) (lf 131951596797976) (lf 12819226791) (lf 12819226791)) (lf 47834058006599) (lf 6913024035)) (node (node (lf 1302559) (lf 3211559) (lf 1302559) (lf 1302559)) (node (lf 66524816023607) (lf 117660629778496) (lf 66524816023607) (lf 66524816023607)) (lf 1679437) (lf 128108608659657))) (node (node (node (lf 1351813) (lf 69826572574823) (lf 1351813) (lf 1351813)) (node (lf 56628540137507) (lf 13422362629) (lf 56628540137507) (lf 56628540137507)) (lf 1564735) (lf 48384350666774)) (node (node (lf 1450129) (lf 811059) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 10201735192) (lf 129205167055019) (lf 129205167055019)) (lf 106115557171361) (lf 1135030266232406172)) (node (node (lf 101715094462613) (lf 9482770506746634698944) (lf 101715094462613) (lf 101715094462613)) (node (lf 106114751783085) (lf 131952670539816) (lf 106114751783085) (lf 106114751783085)) (lf 127008023044291) (lf 15906709733)) (node (node (lf 1318945) (lf 3309875) (lf 1318945) (lf 1318945)) (node (lf 101717107875993) (lf 128656283091016) (lf 101717107875993) (lf 101717107875993)) (lf 14832738501) (lf 136904835670185))) (node (node (node (lf 110512261243017) (lf 140203907735787) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486285992611741450374) (lf 16107044869) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 96111964126363120197550110) (lf 53332287332425)) (node (node (lf 46731190509587) (lf 1153058409375531192) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315234853) (lf 14362484822) (lf 7315234853) (lf 7315234853)) (lf 5033730115) (lf 17114521759)) (node (node (lf 102815008792731) (lf 3178765) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959840787) (lf 16644472952) (lf 3959840787) (lf 3959840787)) (lf 3837319128084159954952) (lf 128108608413863)) (node (node (lf 106113677893785) (lf 3162439) (lf 106113677893785) (lf 106113677893785)) (node (lf 1531963) (lf 123159664394326) (lf 1531963) (lf 1531963)) (lf 1695947) (lf 130307900137643))) (node (node (node (lf 1286277) (lf 9372026984762097385646) (lf 1286277) (lf 1286277)) (node (lf 3837174995301750308872) (lf 1474695) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 140200551866527) (lf 123709622395033)) (node (node (lf 47830836371475) (lf 16980353213) (lf 47830836371475) (lf 47830836371475)) (node (lf 3288719399) (lf 16912621692) (lf 3288719399) (lf 3288719399)) (lf 55530505183301) (lf 17248821465)) (node (node (lf 4093911069) (lf 3162391) (lf 4093911069) (lf 4093911069)) (node (lf 279253966913945622) (lf 139650191573046) (lf 279253966913945622) (lf 279253966913945622)) (lf 8560262142083443769480) (lf 66527500755017)) (node (node (lf 3615787041520735256611) (lf 3342697) (lf 3615787041520735256611) (lf 3615787041520735256611)) (node (lf 104466155389082) (lf 125359358771296) (lf 104466155389082) (lf 104466155389082)) (lf 114912858317001) (lf 62129722662989)))) (node (node (node (node (lf 1597575) (lf 139104396091597) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 10200743941) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100906021021) (lf 138554169589866) (lf 139100906021021) (lf 139100906021021)) (lf 46734814781461)) (node (node (lf 1695879) (lf 141303419347153) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 15436144742) (lf 1400875) (lf 1400875)) (lf 292768064398032928) (lf 12839366271999003951132)) (node (node (lf 1253401) (lf 141304224751857) (lf 1253401) (lf 1253401)) (node (lf 1450033) (lf 12080971816) (lf 1450033) (lf 1450033)) (lf 56630687883331) (lf 57731139264581)) (node (node (lf 2080595991) (lf 3162411) (lf 2080595991) (lf 2080595991)) (node (lf 35737953443865) (lf 126456722931776) (lf 35737953443865) (lf 35737953443865)) (lf 6241787981) (lf 132506789404841))) (node (node (node (lf 188423) (lf 69826572574767) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 14362001413) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356211759) (lf 118761685827734)) (node (node (lf 1812111379) (lf 2040037) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064430763) (lf 1474705) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115288670369) (lf 15101288607)) (node (node (lf 119307817394327) (lf 3187075) (lf 119307817394327) (lf 119307817394327)) (node (lf 132504104607919) (lf 12215287862) (lf 132504104607919) (lf 132504104607919)) (lf 8486466157489704943750) (lf 15369543845)) (node (node (lf 35736342732825) (lf 3178813) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288703129) (lf 139651399532616) (lf 106115288703129) (lf 106115288703129)) (lf 1695823) (lf 9150666052578913616040))) (node (node (node (lf 237585) (lf 132507192058063) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 16912449541) (lf 1384489) (lf 1384489)) (lf 106115691405487) (lf 48933972287513)) (node (node (lf 99516071190675) (lf 8389492796) (lf 99516071190675) (lf 99516071190675)) (node (lf 11611234469) (lf 15033573472) (lf 11611234469) (lf 11611234469)) (lf 6644359235) (lf 1144034166482518174)) (node (node (lf 120409073885339) (lf 3293453) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996881045) (lf 105565330604086) (lf 103915996881045) (lf 103915996881045)) (lf 119311039013063) (lf 1071984270166769830)) (node (node (lf 7084274890716363292816) (lf 3162443) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 279256166205636650) (lf 131955757547606) (lf 279256166205636650) (lf 279256166205636650)) (lf 1958095) (lf 1071986469458493610))) (node (node (node (lf 1679517) (lf 62129856946257) (lf 1679517) (lf 1679517)) (node (lf 128104447402149) (lf 12483354682) (lf 128104447402149) (lf 128104447402149)) (lf 9371810785588751548574) (lf 1117015867454570648)) (node (node (lf 84023517438318590189256710) (lf 8523726910) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449468971) (lf 12080840728) (lf 7449468971) (lf 7449468971)) (lf 97926681079912863791333380) (lf 17248821409)) (node (node (lf 6241624093) (lf 3162395) (lf 6241624093) (lf 6241624093)) (node (lf 105015777091751) (lf 117660227125306) (lf 105015777091751) (lf 105015777091751)) (lf 120410416455883) (lf 62129454227529)) (node (node (lf 93469629776035) (lf 3162479) (lf 93469629776035) (lf 93469629776035)) (node (lf 68723839311931) (lf 136354475212896) (lf 68723839311931) (lf 68723839311931)) (lf 132506252353743) (lf 68726792429645)))) (node (node (node (node (lf 873787397950718084) (lf 8855504637150434525356) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113757855876) (lf 1474565) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139101174472877) (lf 139654083887216) (lf 139101174472877) (lf 139101174472877)) (lf 414379549934632980)) (node (node (lf 927837191354318982) (lf 132506789224625) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736874783114616866) (lf 16107233392) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421857) (lf 139103322218715)) (node (node (lf 18143619768329) (lf 141304224555201) (lf 18143619768329) (lf 18143619768329)) (node (lf 35737416605737) (lf 109962437656616) (lf 35737416605737) (lf 35737416605737)) (lf 98531217821735768159698950) (lf 59930430971973)) (node (node (lf 12819112095) (lf 3178801) (lf 12819112095) (lf 12819112095)) (node (lf 11511056563710617518104) (lf 138551351017536) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 7315628109) (lf 136905372803301))) (node (node (node (lf 1237127) (lf 69826438324303) (lf 1237127) (lf 1237127)) (node (lf 100617059377319) (lf 15033171973) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956063) (lf 66526426882133)) (node (node (lf 5570224147) (lf 1876149) (lf 5570224147) (lf 5570224147)) (node (lf 3288703019) (lf 12483436602) (lf 3288703019) (lf 3288703019)) (lf 7121298999747529801888) (lf 17114603727)) (node (node (lf 7969714099905612644488) (lf 3260675) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132504104607913) (lf 1474644) (lf 132504104607913) (lf 132504104607913)) (lf 40136939708425) (lf 61029808136231)) (node (node (lf 87045020344130017658339344) (lf 3277119) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288604825) (lf 15301640276) (lf 106115288604825) (lf 106115288604825)) (lf 5302214727) (lf 59930565173291))) (node (node (node (lf 368645) (lf 140203773485287) (lf 368645) (lf 368645)) (node (lf 26940786663433) (lf 1187847) (lf 26940786663433) (lf 26940786663433)) (lf 106115691372703) (lf 66526963769369)) (node (node (lf 810733704834072708) (lf 68726725247036) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685025453) (lf 15436226662) (lf 12685025453) (lf 12685025453)) (lf 13624729795) (lf 53332488683552)) (node (node (lf 120409073868947) (lf 3244303) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163456660) (lf 14631223350) (lf 846777897163456660) (lf 846777897163456660)) (lf 128107132035269) (lf 1908841)) (node (node (lf 1335331) (lf 3342667) (lf 1335331) (lf 1335331)) (node (lf 105016045559979) (lf 15034171488) (lf 105016045559979) (lf 105016045559979)) (lf 53331750395977) (lf 62129722712165))) (node (node (node (lf 385041) (lf 508967238281003056) (lf 385041) (lf 385041)) (node (lf 128104447402121) (lf 13422878792) (lf 128104447402121) (lf 128104447402121)) (lf 1581121) (lf 14832853147)) (node (node (lf 118207768879251) (lf 17249067247) (lf 118207768879251) (lf 118207768879251)) (node (lf 4058562945784431853606) (lf 109961363914776) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 125907840344261) (lf 141302345441441)) (node (node (lf 14832345243) (lf 3211553) (lf 14832345243) (lf 14832345243)) (node (lf 104465954168998) (lf 126456320278586) (lf 104465954168998) (lf 104465954168998)) (lf 129207314784459) (lf 57731139051561)) (node (node (lf 55528357404707) (lf 3342703) (lf 55528357404707) (lf 55528357404707)) (node (lf 68723839311901) (lf 128658162139236) (lf 68723839311901) (lf 68723839311901)) (lf 132506252353737) (lf 132507057873125))))) (node (node (node (node (node (lf 548899) (lf 130307900350669) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 1105925) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557187765) (lf 128658296356966) (lf 106115557187765) (lf 106115557187765)) (lf 5839167571)) (node (node (lf 647215) (lf 141303419363561) (lf 647215) (lf 647215)) (node (lf 128104984289417) (lf 1785863) (lf 128104984289417) (lf 128104984289417)) (lf 35738222010417) (lf 53332555767885)) (node (node (lf 118209782145171) (lf 141304359002337) (lf 118209782145171) (lf 118209782145171)) (node (lf 11745452199) (lf 125354526933016) (lf 11745452199) (lf 11745452199)) (lf 1630279) (lf 6778806307)) (node (node (lf 14832345237) (lf 3309861) (lf 14832345237) (lf 14832345237)) (node (lf 1515577) (lf 139650460008506) (lf 1515577) (lf 1515577)) (lf 981897982156300482) (lf 108807456308923179341512744))) (node (node (node (lf 565253) (lf 69826572574827) (lf 565253) (lf 565253)) (node (lf 56628003282983) (lf 12483338298) (lf 56628003282983) (lf 56628003282983)) (lf 9298023808194401632412) (lf 48384350765126)) (node (node (lf 663569) (lf 9445818464106941382832) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 17046683655) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744817) (lf 139103322218653)) (node (node (lf 3246879176145877762056) (lf 9482770506747171700960) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 91882494582086001678942224) (lf 125355600674856) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 127007486189767) (lf 468429893160960036)) (node (node (lf 12819095703) (lf 3162419) (lf 12819095703) (lf 12819095703)) (node (lf 106115288719529) (lf 123158724870216) (lf 106115288719529) (lf 106115288719529)) (lf 14027432133) (lf 136905372803273))) (node (node (node (lf 79790579942186610048679940) (lf 110621361578709332567638062) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875298467) (lf 15436128358) (lf 127005875298467) (lf 127005875298467)) (lf 69823216705567) (lf 66526426882121)) (node (node (lf 84672462880915) (lf 17249018041) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094042157) (lf 688145) (lf 4094042157) (lf 4094042157)) (lf 9445602263833815416992) (lf 17114554575)) (node (node (lf 1269787) (lf 3227913) (lf 1269787) (lf 1269787)) (node (lf 3691405347) (lf 15436513382) (lf 3691405347) (lf 3691405347)) (lf 3837319128084159971396) (lf 495452590436827174)) (node (node (lf 106113677910169) (lf 3227973) (lf 106113677910169) (lf 106113677910169)) (node (lf 9150418326558640242840) (lf 16912449620) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 1712335) (lf 495454789460115498))) (node (node (node (lf 1286289) (lf 140203773452463) (lf 1286289) (lf 1286289)) (node (lf 3837174995301750325284) (lf 11274616839) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 105015911309471) (lf 119311441666201)) (node (node (lf 30238650343447) (lf 141304224522429) (lf 30238650343447) (lf 30238650343447)) (node (lf 8707709976289488486564) (lf 16643981329) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 46734412128323) (lf 15101305041)) (node (node (lf 4093878299) (lf 3195157) (lf 4093878299) (lf 4093878299)) (node (lf 30239992635415) (lf 131953610063926) (lf 30239992635415) (lf 30239992635415)) (lf 7969930299079227113608) (lf 66528037642343)) (node (node (lf 2886000675) (lf 3195229) (lf 2886000675) (lf 2886000675)) (node (lf 104466222637210) (lf 16644784248) (lf 104466222637210) (lf 104466222637210)) (lf 101553901283135817486237712) (lf 68726792478797)))) (node (node (node (node (lf 1597573) (lf 139104396091621) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 1187845) (lf 99517413531813) (lf 99517413531813)) (node (lf 103916399665325) (lf 139653412798566) (lf 103916399665325) (lf 103916399665325)) (lf 5839151123)) (node (node (lf 1695889) (lf 141303419347177) (lf 1695889) (lf 1695889)) (node (lf 8560118005452542083208) (lf 15301640199) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 292768064666533936) (lf 68725987057693)) (node (node (lf 7896026202252887867526) (lf 141304358904033) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16040452263) (lf 136349643374616) (lf 16040452263) (lf 16040452263)) (lf 56630151028807) (lf 7181459523)) (node (node (lf 2214846491) (lf 3227943) (lf 2214846491) (lf 2214846491)) (node (lf 31339772715033) (lf 14631305280) (lf 31339772715033) (lf 31339772715033)) (lf 5167996997) (lf 128108608659625))) (node (node (node (lf 1613957) (lf 62129856897103) (lf 1613957) (lf 1613957)) (node (lf 56628540203047) (lf 13422862408) (lf 56628540203047) (lf 56628540203047)) (lf 35738356244535) (lf 14564384919)) (node (node (lf 1712273) (lf 679987) (lf 1712273) (lf 1712273)) (node (lf 129205167022243) (lf 11274616849) (lf 129205167022243) (lf 129205167022243)) (lf 106115557105825) (lf 15101288663)) (node (node (lf 119307280507029) (lf 9482770504547611443392) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030849709) (lf 136350717116456) (lf 132503030849709) (lf 132503030849709)) (lf 127008023109831) (lf 15638241477)) (node (node (lf 35736342749209) (lf 3178809) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614297257) (lf 131954818023496) (lf 136901614297257) (lf 136901614297257)) (lf 15906480325) (lf 9150666052579048063176))) (node (node (node (lf 6198790635083801870468) (lf 132507192090831) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322021408760414342) (lf 16107217008) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 96114251527134608856825886) (lf 66526963769429)) (node (node (lf 46731190542357) (lf 2072701) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315365933) (lf 1785873) (lf 7315365933) (lf 7315365933)) (lf 5570601027) (lf 1008926177661403294)) (node (node (lf 120407194837147) (lf 3195149) (lf 120407194837147) (lf 120407194837147)) (node (lf 11289668611578869858322) (lf 16912908412) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 114912455614661) (lf 131407143297191)) (node (node (lf 123705863938201) (lf 3211591) (lf 123705863938201) (lf 123705863938201)) (node (lf 34638710399027) (lf 125358687682646) (lf 34638710399027) (lf 34638710399027)) (lf 16040714443) (lf 131407411765419))) (node (node (node (lf 1417349) (lf 9372022478413690945710) (lf 1417349) (lf 1417349)) (node (lf 97318121824421) (lf 12214255623) (lf 97318121824421) (lf 97318121824421)) (lf 140200551833775) (lf 136904298930329)) (node (node (lf 47832446984211) (lf 1153060608667254972) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228259887) (lf 17046683665) (lf 4228259887) (lf 4228259887)) (lf 55531042054213) (lf 15101272225)) (node (node (lf 6241394717) (lf 3211543) (lf 6241394717) (lf 6241394717)) (node (lf 252231819058266134) (lf 105565599039546) (lf 252231819058266134) (lf 252231819058266134)) (lf 8560262142083443753096) (lf 66527500754985)) (node (node (lf 11208532131) (lf 3178861) (lf 11208532131) (lf 11208532131)) (node (lf 1548349) (lf 126458870415456) (lf 1548349) (lf 1548349)) (lf 132505178595533) (lf 62129722662957)))) (node (node (node (node (lf 1335443) (lf 139104396091565) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 10201636888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557138605) (lf 139653681234026) (lf 106115557138605) (lf 106115557138605)) (lf 51133264076869)) (node (node (lf 1433759) (lf 141303419347121) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 15704342535) (lf 58827831877675) (lf 58827831877675)) (lf 292766964886405152) (lf 12839492374438441746460)) (node (node (lf 18143619768341) (lf 141304224751809) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737416622121) (lf 100066832859176) (lf 35737416622121) (lf 35737416622121)) (lf 56630687948871) (lf 59930162520133)) (node (node (lf 4228112407) (lf 3195179) (lf 4228112407) (lf 4228112407)) (node (lf 66524816023593) (lf 128655746220096) (lf 66524816023593) (lf 66524816023593)) (lf 7315529805) (lf 136904835915977))) (node (node (node (lf 319495) (lf 69826438324327) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 14362386518) (lf 96218610196643) (lf 96218610196643)) (lf 35738356211743) (lf 1777753)) (node (node (lf 3422724115) (lf 2039989) (lf 3422724115) (lf 3422724115)) (node (lf 1053944578930204834) (lf 12214255633) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197695665) (lf 15101255887)) (node (node (lf 88520954912905) (lf 3195139) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751766697) (lf 12483723322) (lf 106114751766697) (lf 106114751766697)) (lf 1646665) (lf 1062977070777794724)) (node (node (lf 53328528777241) (lf 3195197) (lf 53328528777241) (lf 53328528777241)) (node (lf 136902151184565) (lf 14362001492) (lf 136902151184565) (lf 136902151184565)) (lf 5436465227) (lf 1925227))) (node (node (node (lf 368657) (lf 132507192058031) (lf 368657) (lf 368657)) (node (lf 26940786663461) (lf 16912523388) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405471) (lf 66526426865689)) (node (node (lf 99516339626131) (lf 8389361724) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992683) (lf 15301640209) (lf 12684992683) (lf 12684992683)) (lf 3615931174303144902723) (lf 1843297)) (node (node (lf 102815008776339) (lf 3326221) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685058213) (lf 109963377180726) (lf 12685058213) (lf 12685058213)) (lf 128107132035271) (lf 127558852591782)) (node (node (lf 8264866511433774596240) (lf 3195211) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 279256166205636634) (lf 136353804124246) (lf 279256166205636634) (lf 279256166205636634)) (lf 1712209) (lf 129758144315562))) (node (node (node (lf 1679533) (lf 62129856716849) (lf 1679533) (lf 1679533)) (node (lf 97318121824393) (lf 12885426183) (lf 97318121824393) (lf 97318121824393)) (lf 9371810785588751483038) (lf 1117012018962432152)) (node (node (lf 84023517546408279781031942) (lf 1040446) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228243495) (lf 100065759117336) (lf 4228243495) (lf 4228243495)) (lf 112713432342723) (lf 123709890961569)) (node (node (lf 10805813403) (lf 3195163) (lf 10805813403) (lf 10805813403)) (node (lf 105015777091735) (lf 14631256122) (lf 105015777091735) (lf 105015777091735)) (lf 129206509478091) (lf 62129454227497)) (node (node (lf 1351717) (lf 3211631) (lf 1351717) (lf 1351717)) (node (lf 68723570860077) (lf 138553498501216) (lf 68723570860077) (lf 68723570860077)) (lf 123709085556937) (lf 68726792429613)))) (node (node (node (node (lf 1089541) (lf 9298226494919463764140) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 1474693) (lf 1368103) (lf 1368103)) (node (lf 139101174472861) (lf 138555109113976) (lf 139101174472861) (lf 139101174472861)) (lf 396363501956268052)) (node (node (lf 1187857) (lf 9445818464107210014928) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 16643981319) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744829) (lf 123709890977949)) (node (node (lf 18143619751945) (lf 141303956250849) (lf 18143619751945) (lf 18143619751945)) (node (lf 62125695672361) (lf 11274977320) (lf 62125695672361) (lf 62125695672361)) (lf 113812943986883) (lf 59930430971941)) (node (node (lf 1319071) (lf 3211569) (lf 1319071) (lf 1319071)) (node (lf 106115288719541) (lf 139650862661696) (lf 106115288719541) (lf 106115288719541)) (lf 14027432139) (lf 132506789388489))) (node (node (node (lf 1368199) (lf 69826438324271) (lf 1368199) (lf 1368199)) (node (lf 127005338443943) (lf 15033475168) (lf 127005338443943) (lf 127005338443943)) (lf 34638576148527) (lf 48934106603545)) (node (node (lf 3025491222364862709779) (lf 138555109966004) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3020251173) (lf 12885426193) (lf 3020251173) (lf 3020251173)) (lf 9445602264933595545776) (lf 17114603679)) (node (node (lf 7969822190145161576596) (lf 3326211) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7084346957107568115856) (lf 14362771542) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 57729796874311) (lf 495453140528414790)) (node (node (lf 87046200935750735069642768) (lf 3309887) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 136902151184553) (lf 15435874388) (lf 136902151184553) (lf 136902151184553)) (lf 7449731147) (lf 495455339820105802))) (node (node (node (lf 368669) (lf 131407411994831) (lf 368669) (lf 368669)) (node (lf 57727649128487) (lf 1105937) (lf 57727649128487) (lf 57727649128487)) (lf 140200686117047) (lf 66526426767385)) (node (node (lf 810733705035423876) (lf 17249050861) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 15906250925) (lf 15704342545) (lf 15906250925) (lf 15906250925)) (lf 111063963566275) (lf 53332488618016)) (node (node (lf 837756402579759250) (lf 3260687) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (lf 114912455598217) (lf 62129454243941)) (node (node (lf 2617548835) (lf 3178833) (lf 2617548835) (lf 2617548835)) (node (lf 105016045559963) (lf 15302606948) (lf 105016045559963) (lf 105016045559963)) (lf 62127843418185) (lf 68727060930667))) (node (node (node (lf 647185) (lf 508967238012370992) (lf 647185) (lf 647185)) (node (lf 97318121808009) (lf 688135) (lf 97318121808009) (lf 97318121808009)) (lf 35738356260913) (lf 121510733373595)) (node (node (lf 100615985504407) (lf 17249067199) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702699) (lf 10201235480) (lf 11879702699) (lf 11879702699)) (lf 8412634141899923931268) (lf 9445746396616225063072)) (node (node (lf 10805813397) (lf 3277089) (lf 10805813397) (lf 10805813397)) (node (lf 104465954168982) (lf 128655343566906) (lf 104465954168982) (lf 104465954168982)) (lf 120410416439491) (lf 66528037642313)) (node (node (lf 55528357437477) (lf 3252619) (lf 55528357437477) (lf 55528357437477)) (node (lf 11658630518499585654812) (lf 131956697071716) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 8265082710607389065360) (lf 139104396091627))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 130307900350637) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 1089543) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557187757) (lf 131956831289446) (lf 106115557187757) (lf 106115557187757)) (lf 5704933443)) (node (node (lf 9961593105864873607174) (lf 132507192074449) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 6789194545579406164104) (lf 1785991) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738222010401) (lf 68725987057749)) (node (node (lf 118209782210711) (lf 141304359002305) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226795) (lf 126454038577176) (lf 12819226795) (lf 12819226795)) (lf 47833655337027) (lf 7181492323)) (node (node (lf 14832607389) (lf 3326245) (lf 14832607389) (lf 14832607389)) (node (lf 35737953558569) (lf 109964048269376) (lf 35737953558569) (lf 35737953558569)) (lf 1053955576194228418) (lf 132506789404901))) (node (node (node (lf 1122437) (lf 62129856929871) (lf 1122437) (lf 1122437)) (node (lf 56628540153895) (lf 12885426181) (lf 56628540153895) (lf 56628540153895)) (lf 9298010295745849426076) (lf 48384350765078)) (node (node (lf 1187977) (lf 9445818463007429755056) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 17046757502) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744801) (lf 1008927827197264028)) (node (node (lf 88520954929301) (lf 9482770506747171700928) (lf 88520954929301) (lf 88520954929301)) (node (lf 91882494649641645491191824) (lf 126455112319016) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 127008023060679) (lf 486444291670442020)) (node (node (lf 1302679) (lf 3227955) (lf 1302679) (lf 1302679)) (node (lf 106115288719513) (lf 125357748158536) (lf 106115288719513) (lf 106115288719513)) (lf 14832771277) (lf 136905372803241))) (node (node (node (lf 79791760533807327459983364) (lf 110621361574202983892762670) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875364007) (lf 15704342533) (lf 127005875364007) (lf 127005875364007)) (lf 69823216672815) (lf 48934106505241)) (node (node (lf 1220629) (lf 16712016057) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 1187924) (lf 7315267629) (lf 7315267629)) (lf 1597507) (lf 17114554527)) (node (node (lf 1270031589472165906) (lf 3293449) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 3691405331) (lf 15704948842) (lf 3691405331) (lf 3691405331)) (lf 3837319124235667931144) (lf 131407277777095)) (node (node (lf 123705863954585) (lf 3293509) (lf 123705863954585) (lf 123705863954585)) (node (lf 9150449853405433495704) (lf 17046683732) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 16040730831) (lf 131407546245323))) (node (node (node (lf 1417361) (lf 8855513644349823500462) (lf 1417361) (lf 1417361)) (node (lf 3837174991453258285064) (lf 11275395112) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 140200551866551) (lf 136903762043033)) (node (node (lf 47830836387863) (lf 16980484317) (lf 47830836387863) (lf 47830836387863)) (node (lf 1433647) (lf 16644186232) (lf 1433647) (lf 1433647)) (lf 55531042021443) (lf 17248821469)) (node (node (lf 6241361947) (lf 3227925) (lf 6241361947) (lf 6241361947)) (node (lf 34638307581975) (lf 136351656640566) (lf 34638307581975) (lf 34638307581975)) (lf 8560226109437932765320) (lf 62129454243913)) (node (node (lf 3422871587) (lf 3277149) (lf 3422871587) (lf 3422871587)) (node (lf 855787295844155546) (lf 16913219708) (lf 855787295844155546) (lf 855787295844155546)) (lf 101553901350691461298487312) (lf 68726792478765)))) (node (node (node (node (lf 1204359) (lf 132507057823949) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 1089553) (lf 125905692598437) (lf 125905692598437)) (node (lf 103916399665309) (lf 131957099724906) (lf 103916399665309) (lf 103916399665309)) (lf 51132995625029)) (node (node (lf 1302663) (lf 132507057856721) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123400) (lf 15301927012) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 292768064666533920) (lf 68725718556749)) (node (node (lf 7896026205551489900678) (lf 141304358904001) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16040583343) (lf 138548666662936) (lf 16040583343) (lf 16040583343)) (lf 56630687899719) (lf 7181459491)) (node (node (lf 2214846487) (lf 3309863) (lf 2214846487) (lf 2214846487)) (node (lf 66524279136297) (lf 123158187999296) (lf 66524279136297) (lf 66524279136297)) (lf 7315497035) (lf 136905372803303))) (node (node (node (lf 1105927) (lf 62129856897071) (lf 1105927) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 688133) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356244511) (lf 119311441649815)) (node (node (lf 1204243) (lf 6577340466) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 11275477032) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197728433) (lf 15101288655)) (node (node (lf 88520954929289) (lf 9482761497348356702400) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783081) (lf 138549740404776) (lf 106114751783081) (lf 106114751783081)) (lf 7896134315035445444742) (lf 15638241445)) (node (node (lf 53328528793625) (lf 3211577) (lf 53328528793625) (lf 53328528793625)) (node (lf 136901614297241) (lf 136352864600136) (lf 136901614297241) (lf 136901614297241)) (lf 15906611405) (lf 9150666052579048063144))) (node (node (node (lf 7379382255801213173892) (lf 132507192090799) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322024707362447494) (lf 16643981317) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 96114251522628260181950494) (lf 53332287332377)) (node (node (lf 10182728842672787832836) (lf 68726792364093) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3984766962290204688420) (lf 1786001) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 6644342851) (lf 1144037465285836958)) (node (node (lf 102814874558611) (lf 3244301) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685090997) (lf 17047126142) (lf 12685090997) (lf 12685090997)) (lf 119310502125765) (lf 130857454854342)) (node (node (lf 123708011454621) (lf 3227975) (lf 123708011454621) (lf 123708011454621)) (node (lf 34638710399019) (lf 126458199326806) (lf 34638710399019) (lf 34638710399019)) (lf 1695943) (lf 130857723322570))) (node (node (node (lf 1679493) (lf 1974385) (lf 1679493) (lf 1679493)) (node (lf 101716168335525) (lf 12214919222) (lf 101716168335525) (lf 101716168335525)) (lf 140200551833759) (lf 136903761928345)) (node (node (lf 47832447049751) (lf 2089087) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449485359) (lf 17046839422) (lf 7449485359) (lf 7449485359)) (lf 55531042086981) (lf 17248821457)) (node (node (lf 4093878293) (lf 3227927) (lf 4093878293) (lf 4093878293)) (node (lf 279253966913847318) (lf 109963645616186) (lf 279253966913847318) (lf 279253966913847318)) (lf 1486230763086635074) (lf 57731273269289)) (node (node (lf 11476967587) (lf 3195245) (lf 11476967587) (lf 11476967587)) (node (lf 35738222026797) (lf 128657893703776) (lf 35738222026797) (lf 35738222026797)) (lf 123709085573321) (lf 68727060930637)))) (node (node (node (node (lf 1597587) (lf 9298240007368016167116) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 11274616837) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557138589) (lf 136355548954736) (lf 106115557138589) (lf 106115557138589)) (lf 51132995510293)) (node (node (lf 1695903) (lf 141303419314385) (lf 1695903) (lf 1695903)) (node (lf 58827831861283) (lf 15704580202) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421881) (lf 12839492372788570325020)) (node (node (lf 13745439023113) (lf 141304224686305) (lf 13745439023113) (lf 13745439023113)) (node (lf 62125695688745) (lf 102265856147496) (lf 62125695688745) (lf 62125695688745)) (lf 98530627489893313900199942) (lf 59930162520101)) (node (node (lf 10805829787) (lf 3260715) (lf 10805829787) (lf 10805829787)) (node (lf 66524816023577) (lf 131954281152576) (lf 66524816023577) (lf 66524816023577)) (lf 6241755205) (lf 136904835915945))) (node (node (node (lf 581639) (lf 61030076833871) (lf 581639) (lf 581639)) (node (lf 100616656707747) (lf 1785861) (lf 100616656707747) (lf 100616656707747)) (lf 69823350956087) (lf 53332287348821)) (node (node (lf 1812127763) (lf 2072805) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064422562) (lf 12215001142) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197695649) (lf 17114603735)) (node (node (lf 119307817394325) (lf 3219847) (lf 119307817394325) (lf 119307817394325)) (node (lf 132503030833321) (lf 12886376512) (lf 132503030833321) (lf 132503030833321)) (lf 44535120453701) (lf 1892455)) (node (node (lf 53330676293661) (lf 3277117) (lf 53330676293661) (lf 53330676293661)) (node (lf 101716973658265) (lf 1785940) (lf 101716973658265) (lf 101716973658265)) (lf 5436465223) (lf 61030211084363))) (node (node (node (lf 630801) (lf 140203907735759) (lf 630801) (lf 630801)) (node (lf 31338833174565) (lf 17046683653) (lf 31338833174565) (lf 31338833174565)) (lf 140200686117051) (lf 66526963769417)) (node (node (lf 99516339658901) (lf 68726725247036) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218155) (lf 15302008932) (lf 15906218155) (lf 15906218155)) (lf 13356277955) (lf 53332555735073)) (node (node (lf 120407194820755) (lf 3162383) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685058197) (lf 12214501430) (lf 12685058197) (lf 12685058197)) (lf 114912455614601) (lf 1071984270166769830)) (node (node (lf 8265006124671624773776) (lf 3244363) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 270248416591036442) (lf 138552827412566) (lf 270248416591036442) (lf 270248416591036442)) (lf 53331750412361) (lf 130857655943338))) (node (node (node (lf 918828892453732484) (lf 62129722499121) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289447) (lf 12886007872) (lf 128104984289447) (lf 128104984289447)) (lf 9371810785588483047582) (lf 9150593986187843141784)) (node (node (lf 87421443301523) (lf 8523726910) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468967) (lf 102264782405656) (lf 7449468967) (lf 7449468967)) (lf 125907571876035) (lf 141302345474257)) (node (node (lf 10537361557) (lf 3277083) (lf 10537361557) (lf 10537361557)) (node (lf 105015642742935) (lf 123157785346106) (lf 105015642742935) (lf 105015642742935)) (lf 120410282221763) (lf 66527500738633)) (node (node (lf 24741763391523) (lf 3285391) (lf 24741763391523) (lf 24741763391523)) (node (lf 68723570860061) (lf 139653010145376) (lf 68723570860061) (lf 68723570860061)) (lf 132505178579145) (lf 110016382146554406048989228)))) (node (node (node (node (lf 73733) (lf 9298240007367613317292) (lf 73733) (lf 73733)) (node (lf 30239321546787) (lf 12214255621) (lf 30239321546787) (lf 30239321546787)) (node (lf 7084401006900703232156) (lf 139654620758136) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 414379549934518292)) (node (node (lf 139273) (lf 9445818464107210014896) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 16644104312) (lf 129204361732267) (lf 129204361732267)) (lf 106115691389105) (lf 139103053766861)) (node (node (lf 3246879176145877778452) (lf 141303956250817) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 62126769446957) (lf 117659019165736) (lf 62126769446957) (lf 62126769446957)) (lf 118210990497987) (lf 59930162274341)) (node (node (lf 10671579287) (lf 3244337) (lf 10671579287) (lf 10671579287)) (node (lf 101717107974313) (lf 13422461000) (lf 101717107974313) (lf 101717107974313)) (lf 13758980293) (lf 132506789388457))) (node (node (node (lf 1630343) (lf 69826438291535) (lf 1630343) (lf 1630343)) (node (lf 127005875314855) (lf 15301640197) (lf 127005875314855) (lf 127005875314855)) (lf 34638576148511) (lf 53332287348809)) (node (node (lf 10134659219) (lf 2039929) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 12886089792) (lf 4094009387) (lf 4094009387)) (lf 9445602264933595545760) (lf 14698602703)) (node (node (lf 7969822186296669536392) (lf 3350935) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8855234388183685070992) (lf 1786036) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 44535120453641) (lf 495453140528414758)) (node (node (lf 87046201075363972919820304) (lf 3350935) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 136902151184537) (lf 15704342612) (lf 136902151184537) (lf 136902151184537)) (lf 7449731143) (lf 495455339820105770))) (node (node (node (lf 630813) (lf 131407411994799) (lf 630813) (lf 630813)) (node (lf 31339370061861) (lf 1187975) (lf 31339370061861) (lf 31339370061861)) (lf 140200686117039) (lf 123709622509769)) (node (node (lf 1237015) (lf 17249050845) (lf 1237015) (lf 1237015)) (node (lf 12684992677) (lf 15704662122) (lf 12684992677) (lf 12684992677)) (lf 1613893) (lf 53332220182560)) (node (node (lf 981871590655615122) (lf 3293455) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638441930791) (lf 125356540198966) (lf 34638441930791) (lf 34638441930791)) (lf 128107668906181) (lf 66527500755045)) (node (node (lf 2885984291) (lf 3211601) (lf 2885984291) (lf 2885984291)) (node (lf 103916399583387) (lf 15436824678) (lf 103916399583387) (lf 103916399583387)) (lf 62128917192781) (lf 68726792478821))) (node (node (node (lf 253959) (lf 508966138500743216) (lf 253959) (lf 253959)) (node (lf 128104984289445) (lf 1106004) (lf 128104984289445) (lf 128104984289445)) (lf 35738356260897) (lf 14698504347)) (node (node (lf 118208171548823) (lf 17114718399) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702695) (lf 117657945423896) (lf 11879702695) (lf 11879702695)) (lf 1026930679425286276) (lf 6913040483)) (node (node (lf 12684894365) (lf 3293473) (lf 12684894365) (lf 12684894365)) (node (lf 101167352037526) (lf 131953878499386) (lf 101167352037526) (lf 101167352037526)) (lf 129206509461699) (lf 66528037642281)) (node (node (lf 10773096719422698307588) (lf 3187075) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 11658900736126696767532) (lf 136354743648356) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 8855378520966094717072) (lf 132507057873101))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x32a440e88a09b5b0b2416184949b5703a41b64da98bc221e26d3c7c50f7e163c2b74da583721b7a6bdcd7b1b4722e45594da1910223b2654c0ad0156240c6544d9f8c0a18926cec7990e9d366e4a580629af72b1c6b88d7a9b330fb446a4d978fba23426cac28f047e2ada6c9c7df11a135ee5758adf15ae1f7c6bd8d9195a6363e34388d09b1b1e641cc8aae9b171ddc6b74d7b8dd635ea6c4c2f30531361e21583e29b0b13b45634d8389be159a6c0caef1aff1ac45674931926624c26bec42b07da13026bdc0ad15be02ac0348067159e1ac457788f11042209457188a3114a1cac40e4d798d5a2b3a6bbc50f0c4935d63b88ae29ae71f644684d7191762aca6b7c4ed0e4135b6043884312be27a44fc49d393fe274a211c4d90b3e1402210c42300e21082692c5f91a4935ae1d28d69847e0a3a665c41d1995359e12187549acb215412187509ac70e941bd4d3d8a5a34f26b0c5af00ee1a9440e4d5f8b5614026abcd571abe2c6c3ba8ba69abf1e043b98b249abb21544524d5b80ce01a4056881d114d355e6ab8bfc9ab3010c0924d57975a1dec5954c6f8d4231ba6aac5cd0b8222926a9c3bb03a205026a8c5250e9d325642a8c949a9f1e443a84d4d867612f26a5c8a7060622726a4cd07145d351e1028d45846a0a326a1c5230c65350611b837e9a7b214c3a74d39904223c2687c21d0eb1341e31d8ce899ff110447a4ce3948e1f7c51f4cdf85de124a66ac43711e5334e10e875099a320ac47849bb810e112c4ae89f7137526d650089b499871c1c3b28cb58a1e1cf202ccd0f00b233a451742638d3623b202cc059143e098c51380df1436334c66c4263996a293c1cb8a331a1e008400f8cc30249016602c826314ad329e1d88cec84c7337c5194059943601641314ca387623342131c01f004232d452783911a1e328c5138125035623d4011801f08560d9c2208a23080a130425f83130762098a651c3911466008400f8125037228ec651801f00420e4409281b9147628cc21b8cd480b3286c5198d39194e016467f4cd7865e12ea505c0250042338a02cca1b003e008465a8a4f0722343c0928a2701ca01645058cd7147606fc4918979149624cc4ab88f11416280c6834cd791de007c0108cb5149e0e4468781250356233401186d5124a23d4478842b06ce11044108a23080a34fc50b8cd704ce34f4521875b0e9d34fe1d8833b097534f6011801f19ae099c52187830a4e28aa69cccb51a1e34e269dc43711e924fe043893f12c134e600f8021149e0e440928a33198706e46614d37885623d269ac5e10dbd343e6878a33145e193c6614d3382b60faa698c80f00ed330e6618a3a9a5f1fec4504d2d907e23c2695c6b9013534a629386329a4f204c4534d25901e229a680c8131a01348e22e8cd89a431bfc4574d1f9056347637f873c9a37143c68cc6ff0e81345e37f882b0eba1cfa68ac45106f9344e11f87509a23119c1f24d0f8c7a28ba686c5270e9d342e11f8cc89a130c2c04d4d07906220cc0434d058dbe340e2dc88f09a03205403b4cff99be295a67ec3ed07c91d1641a874499f70d0c1b4497393fe25ca67cc1a908ed25d6500897499a710ac22e8cd299ef1fa43ae8c9c99eb160c3404cf38c4a33c62df88f099df20c44784ced8676130a131c263142d33a6012802119d133ae383873e99d3181430e4ce787e62352672c40b07c9338e343861e99c321444804cdf8d8228da66ec23f06fd336e22b8c4c99b30e741be4cd78eda008c00f826699ab1adc669c8f514ad334619d84c4999f1b24666c6cb01350de61cf83789997106c03b4cc9873e0dfa663ca3f197a290a662c5e10a95330e3568a36998320ac4794cbd8dfe32f265fc7e9147d32f601280230e4932ee286873c997310ac1c1498d93fa263265bca4f196b22d450d4cb3926625cc0a34cb18a4e1d52657c023003e09aa656c95b139f27f44e74cab8a2a1892654c85111493296012801f1949329e45c8a52994b151c2db854a99471adc52b499792ee27dc4cb4ca18e12182c4574c9f89da1c9264ec6ff0e45326e1748298991f17446474c99855a1f5a64bc7010fb61efa64ac8530135324e42487d699231c043ef87bc991f0c3c04d4c8d8e021f12645c5a30d013226113873e990f0a741f34c858fb61c82641c0ef01da3206115822d188b31140034c7f82960f9263ec18707c931ee0d483e498f3139c3904c7781d20daa63ac22706d131ce36386c5013531c649a800698df1a7c03b4c6d88d20faa635c413101531a63e887d705c6168c03b4c67861607ca632c1f503e5253603181bd129a28044bd4c6392b231860318c5f926e253262ec8230e7d24c6498800698b7160c3ea4c59800e018c4988c5793fe252a62ac7710e453146628895698a70b5c1f14c5193fe2772627c93f13c1202e405880900ed313620283e4989711044794c4989da2e92623c57d09b93116043893514022562621c959010d310626c87ce987f04043194c3d8a4e30ee11f8754987322e45a04c37968a1d945a44c3596a630ce1ca8b1498632ef43b28bc0985f30bc5e58657174130be3208645174930b65998c2b87162cda614cc2917fe30243ae8c16985330a45fc876517f930a63af8771180d309e5e6864117d5308e6118c25984a2ed43208bb8984b193431d8bca98472f0c5ea863717e5) (ReplayFast.packedGroup 6 0x1cfc0fa8313043a0a1a77ac91f12163bce5e08ef199a22f1a772c5051dc93bbe2fd81cf1d813bb60cb817503a93bae02581d10cd60502774cbc3176a18d4611864915fa012c6a94ec99d921cf2773c4df1dcb17542b24ee387da234a770c7e911a53b7e48f8bc11dbb1d7476b4edb97763b663f4887a9daf22cc5dd4ed58d7e2eda769c4050812036a768cbbb1d9f22ec59d4ecd8afe1372761cec3178e0e941bd823b1a2a069c765ca7f158e026c3628bb69d9322a43144ec394622b1c53f83a51a2a0dec11d823711e2208411f8bbd10562f0441a8bbf06763b0c59d4ec7924617ec4524ec5958e28c426184bb12320fb42048407178a234c03b87d90bee2282761c405189a12ec1f1819f02ea0a9404d8ebf00ee1ffc3e74ec19022229a75fc5750afe01dc00d8409029e0f9275ec0df07013aee1f583e302f231a275cc2ff060a12ec2048c689d6f0e1475acb3b1a63101425d4647963a08f45de8305061a08743238bc7105634c2323cb1d047a2ef4182830d05ce08745628a2f14fa34c44168819176a143c3a08549115222ac314864706d2065402280871cf62502698c8790e7e1f6438387d1177d20663608bb6902320446984817902e01d440c49cb93fe272a759c7230e521c0c2784eb18dfe20ac39f4eaf847e0dea756c23f1ac53aae3ba8dea9d530d0c22083d49d4f10c45a94ea5848a0e0a751c07300e2206a239c5250ea911c6239809508e1255e287862a929725444fb897d129627fc4ab88f511e20be422480871a0a16fc0dd8ea181d218aa74fc68d11aa3a760b586da9d37112447a464781d2191c31446a58d461a9403b4e998b6e189220fc07300ea107a74bc1a908e93a5631b8de49d271d7c3a04e9188b63a3e07e837c9d1b1c1c4574e8b96fa0fcc5ca4e898b5217f2743c6ff1add14e61a1842d06d114de29c85370db1342601e8d089d0b216423489009d070cc442c88a49d032a1c04d4e7f953e026a73ec6ff0e02301273dc9ff12ad39e626c85869cef214457149f393fe27ca73ac08701e225744fb89709ce7119c1c14e71864221fa737c75d0e4134be05680ab109234ba736c68311a139ae6fd8ae69cd302b405587d91146229c424878715be1f7c56b4e678e0e20d46444e659042343a731c42b11e539865558101156d397e21584c09cbb13b42a24e5b8dfe1fa46b74e598fb220843e84e57877612ea72ac1091ca7030c1f24e518856124a727c1b90dc1393605680ab104220d445187fd15bd383631f8e0c9c9702b405587d90fbe22844248ade9c93010c1334e47904223ca722c5050c49390e2f085449c8310c44794e3f8fb61c043914e3d86d6320c1b4495b92b6021a71dc50f0c5138e606f81389bff02b4055875b1bfd38de3cf8aae9c6b20844514d95873236545574e338fd21c82718c90b015602a422e83a9098538be23389009c5b2b7c42588a29c571e443ce8adb0dfe2b5a714c6ff1b75389e43587ce9c4b1fa44684e238152029c08083af028138864118e1b8e0e1cf2705c5e10cae1b626f9c5051bc524ce23f86da91c7196c6fc46e389be1592353c06900ca1b8c47186b70d821a9a471cdf3158e01a40328aef1c162b4c35386791c362b8c49988e3015602b43fe8e1f9a72228a471c8e30ffa22143e748e39a72238a499cadf15de1a0c52d8a0d013a23c447a882105f220ec41a8adb1c3e2b9c32686db0322021c4ab89331296238c3ad87870f222b5c56187010fc213b464f8d8b0c3e0b2c0b4806291c702b405588a511c6228270fc0ad0156244c70ec78f1149386e5778df31c1601a403286a70cf2377c56f88e71c3334e43e74e178fb21c82656ccad010d385605680a70a4e1e54331856a9c27193c6fc4e118dfe3222707c64b1c1b178436c4e0b9af21b8a704c101074e0502703c101028137ce371806900ca1aac35686a88dc71a0c04680891c0e2bbc36886d30dc61a6c33d8df315d62afc47a88d5085610c41f683e51575381e03480651b461aac35886a89c0b18146bb4e03815a029c0468a5f00d2284429985010acd380605480a7070a0e5c0a08aaa9bff22944538851101a2b6c3af8ad69be738045638acb1bf62b9c6f986831bfe2aac31d8605015602a46f68ab715660e7426283ed083223545754dff8c7602a40538dfe9c032b1c5658dfb15ce18ec6f986830152029c046808900d201943738ad30da21aac4838abf1bf22aac6ffc13b018e37626fec32104d137ee45a8ab29bf306e436d4df3958e37cc5594df7916a2b9a6fac8bb15ad37ce06f8acb116a2b9c6f8c63b1bdf18143134ded81d2189a6f5c32110f537a627686189bcf20844504de58c0a18626f1c8210e79378605580a7075a35a26efc82511e1377628285669bb71ddc64f4dd98c0a186a6ebc1af0dbd3756031856f13a6252a6cac0ab014e0e141c88d949ba709143ac4dd1848a1d526e7c8350e79373630286870c3533162768cc49b970d0c1b54dc984aa21ea6e3c5e110fd371605580a7075a0a426e1c8350e7d37061ce84c49b7f13ac3904dbd8c1624c26ddc2270e8136e6303860918b11f8638087e109de1c826dbc7df11a536d652d8a0d013a03240668c589b670d0c4574c718e021f6c3b88720926b280449a4937926e139c6384db1836e318e63180869b5f14143144c5780c6315c4c44ca9815a02ac034806710a2)) (q (ReplayFast.packedGroup 6 0x270a086cbbb021a3b0c5ab899f1e1a2bf40748f1306260cec1978bc11da62f0c3248d1f177a1e647908eb09e470db445686289e1b2eec0868f1306260cec1978bc11e2a347c5de87991e422f1c78684bf080a102c45e4f219202208442d887b0fb62efa78ac7ab0cde232a789c10d1dfb3bfc25e4ec58f563b12775c8211dd53bc6060817701b53bae3158ee98a0a1d4a72ac1ef043133d60258138821b04347684ccf8b7221fa4b0c1f107c504364b0833b17820cbc0868ec316ae267c3108e551da63ba467a8afd01d2333c758cbc711e220ac7898bbc99eb04344b08e551da60cec5e084af09720cd41978a7f158e28c40258eeb0272333c5e389251bbe2efc778821d1d622ef411c8efd0a421d3c42e809b176e31bc0ac8cf49dfb3bf400d4f1391e218ac4108f038a0a1d3a778cccf178e347c5de8d390ea13b4e45a8b3a9cab258419d8bc1065e1e645de8d1f9de2333e53f8ac71e0525867678eff12c1313e5dd891f1dc22f024b0cbbb1caa04347618b57133e188429a8ac514fa12ec0d58ed317863ba468f828f199e2f1c7898bc11232248c5e28bb911e2341474d88f505f21b7c36d80870d16258462785e49e2708747588bbd047a3c3457e80e907220db445686269e1b29fc56381c5013614946ef8bbf10ba1d3a667ca7f158e243c5e08ccf177a08f4781cc73176d3b4e5dd8e55158e28c44908ec51e0d39563d48bc11caa0fb42058ee1178939567618b57133e1eac5e18621021a3ba43d48bc10f322ef425d81ab1a3e3bc4667c907199e2f1268fc04100962bf407483910245333e3f48c9d03ea29fc5638287176e3c0c639410d9d9e04342578a7f133e18847618d1e821b2eec667899f0c4204347898bc714fe3b0c4cf8621199e3b4c5e08e5511e13b4e53f8ec3133e188478a8bc5146221bc3f489251e1a012c33581d1028612ec05f8ed29e2b102c25d8e5303320442789cbbb1d8629fc518891f122a2f045e287e91d8a3c3608781991dc612ea762c04b05220a3c45a81ed04320b7c16983e29cab208476281990962394c088410d9776333c06f8ec3133e188453f890b121e241c4888bc1178a308c3f48e550e4607d4148804b021a030c765cc4d167539564548626999f267c3108ccf095e3b0c53f8d1f9ca6069c0884ccf9a3e333c5e34d1f8f522f043cc8cd11779333e3d48bc10f322ef4761899f0c4229fc4838bc50fd2333c025810d1dc6394a667c6ff0e4607d43108a7f050e069c0888ecb01860c141f5499f9d9e2ed44cf8bbd0a4e2b1c6678d1f0c66199432f8f13097a130c204819d03a9347e5da8ccf158e29fc4cf8bbd0f323b0c5dd85271462395419d832f1782347c7868bc51e163c3e410874e9cab1e6425e84c31e1e10142048407033204240ea801504320a2435a823d0135333e5da8f13199d347e53f8ac70cca012c07f8d1f0ad5333e5dd8bb5133e2ef43cc852714fe2b1c6678f0f1caa3c5c78a8bc51e422f044918f0707da12c46db8ec510922efa78acac71e293c864378bc5124a1fa478fc8d307da3c6637984ba9e2f198c3194e55958e29fc5da899f177a3c3c76187991e2e2f1478c8bc11caa3b1425d884907da3c766db8bbe9e2f102c78b4f1994fe2f143f488d307da3c5e72a84ba9e1f1e64293866500960a3c2b5823d0c6603fc68fc5c50135333e5da899f177a29fc563890b1e1e1e64025828f047a333a4cfcecf133d3336115870b0e7d267e5da8a7f158e28c45dd899f1a3e33345e38f1717820cec3d484bd07da102c2048407178a01dc2fb88d30fb2229a78bcac7146220ac7858bc5081612f425f8313066a21ec3ec88ed0d4a3be677683e4999b24042e986cb0d6e333419784bd098610240ea4ef58f56198c4654d1f933e2eec77c8bb51dea347c40c8bc71e2e2f0419d8f189e3720d44784f199782248c48c8bc5158e3c1c1f684b11b6e3b145df884f1da9314662880869e2f2eec37f8eb1043a3c4c5dd8ac7051207d439187e9178a3c56205891b1e0d347e5dd8ac70f522f0440c8bc71a3e1414319865f124a102c7838f13865e3b5653f8ac71daa026c3618bb69e230ab41f14f0f920e24445638f071e13101445e4f0787ca3bb425d4f0599a22f024cfcbbb1df22ed45188665009605040e2899f1e0e2f147848bb51e0a20645e3499f8cca012c0a08ec30e6e29fc25c84b1133e1ea4147829103da0944781c30507c5267e332804b028212e47618b5708f62b145178bc11032267c5e34f0191722cea77bc5a90ac9267e41586ff0a6a094c77b87eb0fda3ac468f821d045a141414381f50e4a137c26484f10aca27142ea89fd10fa267c1914efd81820f9277ccecf1d8629fc5638bbb1df22f1c7818efd1e1a2f147878bc106761ea478084bd03320fb420488d303aa1f642fd88a69e1f20ac7854f0d881612fc729819902113c2e3f4887b11a60c4c1f684bc9e132f0419d87a9097a0a441478405080e07b410c4f078096199453f8ac71462102c25e84bf065e0cd40e5809b00ee148c2f5856509ea357c2d688ec9e0b20ac3f48ef69e073b0c77c8a7f1dfa3bc45e08e551e030cec75a4eff880a2cea72ac1990962395277ecbbb0dfe2ed453f8a310cca012c07d8efd17820cec3d48291051e07d40f6801b0a3e15a426f87249dfb3be47784efb9d7e1f3a77cc81917693bde37f872310f6) (ReplayFast.packedGroup 6 0x313a438c10d0eb629fc5638a31104231fc438833b066a2f047698bc318621df43b88901173e2eec5e38825177e3ca4204807709f6201439a826d0ea13ca61978f3a9df705d425f4ed78efa1dcc767ced7178521c60868c7f10421d6c7678409158e28c420380771e662f044388f289da3170c3a74ecf98fe3cac25e4c7f9dfe04347678bc1123e2f0c63f87771da131fe5cf8ecf1782248c4878bc706762084086875b14fe2b1c5188c7f177e20d45de8f2b1df622847a08961047a3b241f14f41851e012c7834efb86763cf411e87530aae0a3a63fc821021a1d6c53f8ac7146231fc77d8bbc9e7f072c7834efb87c60aac79e4c7f9d9e2f044878bc7123e2f0c19d810d0eb61d7c63f8bba9d9f2084086875b14fe2b1c5188efb065e12bc7678bc7105620945de8bbf1e722f0c3be8f3b173d3cf63a8874f12c23cc279dc3e3055a3cc43a74f398eb629fc5638a310ea21d3c4b08f0b1e6314942908f309df704344388f29021a20847678bc710562ef477d892117863cd63b88ed09df73b3c437810d1df62f0c49287711e853bee086875b14fe2b1c1de84bb0ea21d3c11e8efb1e172e7c3b98ed69df7149404d8ed5832e0f92767c86f021a1d6c53f8ac712162f0c618877d173e1d443a7823d0a4a026c761c1a307c90436795810c92b31ffc40080768c8f0a941f1410d8c8e3b5459d8ecf17723b4c5e186471d862d5c0868b9f14fe2b1c20288bb097a12fc5dd832f035607240e8809b15fa256477d8f0b11722f1277dc8731e761ad45da4ecf8c8e3b3c76acbc106763bf273dce7b010d3b3e0868b9f0bc22cec4acc9590c8e29fc5638a31080a12f425f8313065e0cd443e887f189a208441287d9032e05d45df809b00ee15d43e74ec985ae0ac24accbc71e56256275ac50f1d9125664ac8b3a9c37143c70d49599da62f0c323810d173e29fc5638405189a12f425f819706760cbc0d58bc10136252c35d8bb89297195c69a46479e562cec3238bc1121e2f1c7618b5712322f147698bc3021a2e7c4918bb90cae25645da88f5088e2b1453e8e9f08f6252c4788e9b145e101469f88bb03562eec68286df1d6a021c2ed88d312be018c4f482c913f232743918eb98e02210a4acc6471782243c5e388f11da62f0c3238bc1121e2f1c4918bb912322f140868b9f0cae20844ac8b3a9d6b1fcc3fa80629a570be417b836892b32ee419d8ec316ae29fc5638a31080a34fc45d81ab177634144ac87d90fbe2efc1f18f07054a0ab415581c51df6026a4acc405177229fc5628a7d158e28c4468868b176e3c1c62683e3038a056c14986bf11ea026c223844905560a9c0438bbf0036256438084c714021f0c4ea856e8c8f3cac3238bc711e23b0c5ab810d173e34ac5da8647178e3b3c5628a7d106620c475c86d512362f1474d808712b228044f28eb506263cd4469887f11a205cc79e4eb59d862d5c7698bc3021a3b540e88eb49dab2e7c3228a7f158e28c457e804f01d20e44147821d1bda3afe456836c9d73191c5e38825177e20ac5de88211da62f0c0868b9f1a562ed43228ecf10de29fc5638a31177224942f0840b0dbe06ac25d8313066a21fc3ec83e30f9e0ab43a78ebf1e8134ae3238bc71d9e3b4c5e1810d173e34ac5e2840b12362ee432b85e11d723b5443c4eb994fe2b1c5188821105620945de8bbf0e9e1b7c3a8852d0a5606ac4b08eb91e633cfc04d4f1f91762eea695cf351d9e191c5e3886f1da623344928d2b1e623c7a695ca7f158e20844158bbd0e9e1d44296823d1a553b3e7698bc3021a2e7c3238bc71d9e2f14205891b1772195c2f08f3910fa0c4c25d81ab0dbd3b5676a8f43916e2eea79cced3178604345cf86570bc2102c53f8ac7146220844158825177a2efc79c86df035612ec189833504ee21fc3ec83e30f9e0ab475f87591e83136c2974f3990562ef44128bbf10423b4c5e1810d173e195c2f08a7f158e28c436f81ab1e7212ea79fc81907c9254e03189e912a53b3e4378ed30c8e23344928bc717863b0c5ab810d173e3b3c5da88f11d361b5423d8ac514fa20cc4158831177a021c3c6895912ba2eec50089f70fd227944be88d311a20fb40b981bf1e762bf40e884bb062621fc79ec5dd0d253cee32280e90722048c31586270a763b6e45487209d9f3b4c3238bc7119a21bc4928f3b1e7a0c4c767878d1db53b3e769886f021a3b3c3d64f3d9da6191c466886f124a3bfc78c4f3b94fe2b1c5188821105620945de8bbf0f1a3c2478c8f39865e09dc3ac852d0a56026c75d83e5055a20660aa801a8c8f3b4c5e1810d173e241c4888bc51772195c40c8bb50c8e178441088790fba2efc42d8bbd1d6f143c639c73d11521892323cec316ae3b4c5e1810d173e195c2f0825314fe2b1c36f81ab176e31cc19784bb1d6e0fb4323831105562efc79bc7dd11a53cd63f48ed09e67227c2d488a49bc7143c37f8de312013cc6189887a9e5f1fa443c4f2d87da3b82086c10d1e570ec459d4f2987da102c793c8d317893c9637f8bba9e43149c6ce4935926a001a789cef90981271e4f489c698ff208453f8ac7146220d45df87fb0fa20a9445082ab0bee17c403b8c7f0135317e191806318be26724e2c9fd13893b563ed8bbf07c60aac76a4f0d85da0bac1b44eb185560f8a086cecf0219347e1f683e2938722b46f6499f9402))) (q (q (ReplayFast.packedGroup 6 0x1252543c343085a0e1c63a4a8383fa327253fc6391c0929ee3af8cbc8037293400d4a77946a29ea539ca3114ed29be5148a7294d728845374a5594aa29aa533ca3d14cd298e5288a6294bf296452f4a5d94922972502ca2d1409280650e8a0093ff28544ff49fd948a27f24fbca4113ed27be50c89ee93d328944f449e594722792508c45119c9026e508809a93b328444ec49d5941e275201cc027007100be503802e937f00744df4a0980563952028c02700a10136013804c809f009c0274047813e011a022c09f0089012604f8048808f00c4023404580620112024c0310091026e504809a8027004c04d40118022026a007c00f0135006e54d801a94f72a0c00d4a7794fe006a539ca77003529be537801a94d72a8c00d4a679516006a531ca9f0035297e553801a94bb2a5c00d4a0594f6006a500ca6b003527fe531801a93fb2a4c00d49f7951e006a4f7ca67003527a6539801a93cb2a1c00d49d994be006a4eaca5d00350246048801a811f023c00d403f807e006a01ec03d003500e601c801a805f00bc00d49bf940a006a049c093003500ee01d801a80c726fc0314007937e001a4c3c9bf130d26464df8990929326fc4a4408793d2021a4d5c9e913b125fe4f4897e928f27a44a3495193ee254249ec9f7127924ee4fb893a934327dc4d0495d93fa257249cc9fd1271260e4fe898292df27f44b7496793fa259a4a2c9fd128926a650089ee934f28044f249a5940227524caca0113292606500898092cb28044b2495f93fe257a4c9c9ff132526264ff898892d727fc4b5434d93520d324afc9a5069925764d3834c92ab26ac1a6408792be021a4a8c95d010d018e4aa8062929f253c031493d92a2018a003c93d000d24ee49d8006927324e40034daf872236ba4abc64512ad3a1e3b08e86990700cc6414c81806a320272dc7671cb53a4e37f8e929ab702ac6ad4cc39046330a3a2c7070e890f061e08f149df30e9c7484dff920637fa079c03301e50c9e0518326864b028c192432981460ca20ddc0a1037506fe05081be837b02840de432381460c8a100c023040107fe01181fe81eb00cc07a40f1806603c2118c035046108be01a822e846700d41194517806e145a28dc0370a35146601b851889e7009427944f1804a13c22f1c0a50bc5011e00f8046808b007c02245e7814a179a2f2c0a50bc917a605285e88093007c02440cf8042033a72ac2d31ca93a260568e889c47199c7114d2f8f0e34ba6f0c7971bc1357e0168d5e8c0702b43014533807e14ca297c03f0a5d14c601f853089ff00b427f4051807201422fec0ad0bf9180605686008bff02b42ff40d98052036206dc02901b50cfe055833e867b02ac19e41d38152074a0ecc0a903b1013601c804c809f00e40274c9b8576326a0eac0a903a9323e01f8c8e821300ec084410b8076042a087c03b021d093e01e824e849300f412441118076044206ec02901b90d060558340843700ac10d41d78152075a126c03d0499094601e8250849700f41254501805a140227ec02d09f9140e0168502843300ac10c42158056085210bc02b042d3bb60548eec9de300a47784e798b3e39e2211c02d084536be32480e906de0dac10e88ad1b5e1d5a777c6491bd93b76455834503fe1c8a76bc1870d563b4e03a84289d9f012c0a04ecb8bd6159264ac52d0eb1313e0e584c490e3174c2e288a49033227c2e388a68abb160442e87ce88e73c3c479410d821a115c69b8bc6877b012c2b5410d821a0ef45cf847306763b5c5e044739e5615741de8b9f08e62ef4086887117861df45e08ac714fe325440c819d098521c66278819877a2e7c2398bbd0aba043453f8ac71da62f0c3be8bc1192a2edc0ac8eca88e704343b587611d9d0ef677f8f2b158e29fc2ae8871103212fc25e832f1dba04343ad83bd17860cec5e0877117760cd453f8ac7146211ca76ec863033a026a1dec3bd097e232c78a86691df1206677f881912463cac5638a7f10e2157464a833b0976071478348199da62f0c0868f35178111ce76e83e507c6206443482b1047211ca40cc7c910ba0ab439a809b09ee206276fc44711e53b76103826d1e621d52769c90b1e522f1a760c04b028521c6086875b158e28c45de88711da60fb42058409080e2f1403b8edd178630c43af833b0bee3b045dd4edd8eb63b745e0833b0bee229c40787ff1e3a2eea769c871177a04343ad8ac714623b4c5e18c310ebe0cec5dd84c11dde12f41dd8f129da70ef478584bc90e321c40868edf17863b4c6184f2990e223c277ec20f05213b7e5de8edf02191576438855d12023b12627c3bd1df91576086855d06760cbc2578bc11e52313c5cf877d1e722f0a627ca3114fe04343ad8f290aba12bc6274f298aba3c2e19d8bc1021a2ef4618875d1d9d24563e586808abb21c40868915178615745cf877d17823b4e4878ec591e22f1a63fc15907c9157677f855d021a28c453f875b189f2b1c3a8823d1e79157648a8bc3021a30c44918f2b021a2ef43af8bbb097630c4438875b14fe2b1c5188c4f177e1c1c63f88a10bee157263fcac714621f64408817507ce0a4c3df455d897622842ae820f1e7e01da2aec2910aba1cd2627c7fb07c61f3c45082ab054a17042fb809b038601da48ac10d123e2f047858915178a0ef44908ac7146222cc7628f0707da) (ReplayFast.packedGroup 6 0x2cdc2208b330d0e2acc5798667167a18dc36d504596821a1c32688d511a240041fa83f7208a23d2823d00909da1fcc0fc8db90c3141163268687156229a450d84450886310c63085950db1064e3438bb6816f064c05b8146a08706540c88122a0831bfc3b18724a07f1a4c81ec93d13cd40ee00889eea07300445314fb98d163ee281bc62b0c4a02ec078503581621834313502f98c240bc6215033906a3022818c5d70dbd40be8008d0300b31a2c7ca86de803f008400f8059024140b6080813e8467183405b862683d307a4119502b83221b6a814c5bf0c49100e59f8b4f16762d3420188b11695409e2778c62a04b2d244158b44a0472d1c4128b489fdb0334092440396822c4c20188f48197193473d8c431fa6406430d861909de139c6cd80cb126924de27685468e271e4468644038c9a2d345588a69143610ac2228441088610c45998b37116e2d0c7f68af30e260e6420181f903fa1392389cab3143a340c47886d9104220c441d868316922d1c3fe87cf0af6332c47644e58c9a39ec6218fd309ca406430d44e5819a03246cd84e51269100e5a68431166e22dc5a1877908822ccc2218445085619345588a691436100c7f68af3204623c441090250c36187434484ed16721c4c69688310b7e2d145a486250f22343459e47139886021c8018937131e27e41a58712a04b22a43028725204a183c800502592b625bc6218975115222b4304872301ea047c0da9003028e0b041eb50238ef219345588a69143603243098937188634146818d2d11e2045408e8b45104216fc31382670a922cf410e8b392043149c3ac4937a03e22bc3928349126d407e382870312693fb61d3901f06f9100e3bc8431166e11045998443088a10ac3268b4d156229a450d83ed079a408457988f10806408c30d88af0d061a2438086ff11da2d1c3fe8b491062021c7f6898f13f21c4a811c8a90e461c94166860f0db61b640b58d032005100e06680c90c2622bc3828703126a24c44c589b308060b1416682650e4632743828232a0430e9c25e831304ca08741c0901f81be040480ecdef1679406e41a8beea033181c3048934a02f07c41574667877e199c4658ef9020218cc1be837f0d7e1d2c22c8011049540563028bd8a0272e742168b6aa0230404694500f848a1afc7f74d298cca34a2806c2450a5a3fba805c4ed0c391c4e30e88af0e021c1437f87130466210c18e8264a01313b43bd86191152327a803c2ef05ee0992802c4cf115d400e73d8c431b363f4c277861e89cb181c27286189f2f0dac6958f9701e5400668186d89c472adc5558e2315953ffe27687289ffb20ac5c94997828e265c14d4ffb97fa20945fd4ff9972a20945cb4ff78e022f427fac2a30fa13fce0d8848e9fe306742604fef8026003c01e4fed9886021c63089f910861fac2ef872910fe165c1898fb70db93fae02182688f8b1efc2c787c49fd3176c7f3c0430a953f963f585df10f13f8e2e58e789fc31c247efc70b18893f7641e88f29fb721243a74fd9904a312a7ebcbed10562fc27eac5910dc13f4e344868518c1184e45486130e493f464158c4a9f9f181c30489309f9b1a147dc4fcb8bc2196436c4fc992b625bc07a4fc78ff2018c4f84fc595b22a446314fc38f062e9a7e0c1b902453efe112822118893ef62ea86d89f7739ec4e04fb98bb61b627dbc1ab09813ed6190848c9f670e9c7d8c10106f93ebe135826903ba08ca7d6c32115153eae60785e117553ea6220836a9f4f1e243a74fa58b8617f27d1c31710f93e86222844318c50b3e21888f4852b07f41f7831b052a0b3a7cfc967129d3e762f08548995b00dc22188f10b7e32b428c4f9b814a028436f4e81959e3a027ccc4f3000e2722167c7e3059d3e5e4b7895a9f2b06ec7c9c93d12f93e4601b85bb0a32001c4e84f8f8d0a3e3627786189f171bfc5ef4f89966e0e545894f8796260e3c5994f85853e1f4a7c1c5c50b9e15aa7c0c42d07e612327bfc2ad1d753df62ef85d918c53dee4fb8db714b93de67bc8b1507322bd27bcc391071e2bc27bbc4d90d013dd65b187df16bd3dce0d1815e9ee30e64021826a9edf300c3bc8b309edb06740ea4f6b86120c340f94f6984861d627b3cb67170233fc60f4f65855a25643e84f6392b21f3a7b0c0990b961f5c54782ae9ebf1e443a74f5d807e00ec319410f834e043a7adc5c50c053d662e785329b871c1c6e14f479e8e3d5e47a8ea799fe3a9a7a6cf4d1eab30543ef8c029ea733fc5b28ddf16c53d4641187bc9e9f068c0ae4f4d982a3d0c6014f4b9cfa3d263ef87209e8f2db469d8b509e8b29744fb8f438e021c82798cf31181e1f7c5fe4e2998062cc46068e2916d53d0604a86d09e7f221444687ce9e7b069c0854f0b9e163cf432b865d16053cf65d2865b15f53c2e5f98b0d0cb22eba77fcf0b1dfd3cee0d381109e731dd43bf8bfe80a3029c0284f359e6a2c541c48af09e6b0e4c1c38af49e631f743f48bfa9e572fac32d8b049e532c040748b5a9e173c2c5e5864916053c76082837c9e2b0cfc16e8f1385a21f42785c6410cb62bfa783c8d10fd22d0a77fcbf317aa190c5864e5596822cf43208b4a99cb01cc0ae4aa7807e00f43ac4aa38dfe089c54fc8af0e82188e311836c95371f3c547881e952f07c41bd4a938b061372547c7cf05ae1f5a545c1b90726)) (q (ReplayFast.packedGroup 6 0x6ac09c514986760a428a3cdf11469451642c88570135450e3a882ff067945063a7875510aa092289fc7030e0a24c289ec06d004e00ac146829105fe0d0289dc32104c944e6415887aa26b44d400d51378d0e28f289accd113f944ce2878e20a2631814897c63d1bd944b63fe87cea2571b1c4f251298d8a2792893c7510eb21e542975125921629ba891c74101ce3efa890c7e90035447e27784e718b1447631b911b8c0a37b288cc029004e071407e8138a22f1b044f25115833a075a889c7f507f2236a888c807100a01da887c07300e22072886c7a50ad9442e2898515188944260a98680a20f135c299510587ca0b541f5510387ca0fa41838ec8a2030c843bf887ca1ff1dd47a150fd87f606cc24a50fb8b2640fa853c8d311a20fec1fc8593214d074e0ce81d2a1f3119c1f150f795a600440078a66a1eb22bc1b583690e1203840728c80a1e7067c08450f186d60bd41b650ef8c16141c31450ed8f46012c2b44c5d8e0e3172875c011002600ea874c66b15f9439e0e88142959f21243a84a398d362b3c51c50e5814a027c2a58ac0a1c70c9c7d74a3994721a92870c5f90df9437e32e8fe6a1bb0ce445150db8a3218a286cc7711649435e06f8df0a1ab20ac85a50d38fd221fa868c2db067d433e348868f1f4143364b980b6a19718ec6cf50c981e60daa863c605163942c68588c42a18b136c2e4852e8bff1bf42e285fea187143c5cf50c191e242fe6ef882b180942f64ee85e2a1771ae435a8feea173031c30e50b78fb621e285ac0a5014621f2859c443214942c680f88ae8d4f02a405686a70df942be0e886611c1142b62c28a9aa15700dc0198628a153209447950a78bc641fe03189e0a09b1c04642492b8c8a40da201c97d037d07a62018b4103d24134495891f166e41fc6734eb78c7e3ada852c83311e541ee84f8fcb1b3641e634587ef11a13f2e3468fa787ee2352495cb4f125623d2783c5e10cb23f2c7dc86df0d1a41e2495cb4f11e22d3c2208b3308562c4c5a081e9209a100c466892b169241ec7d38b3d214a3c1c57950a587523ec2783c6591e0d428e18e887e9f4f18fc221844514d22ac44188e7b1436427c8504f07a13e20ac5a28831104217843c08ab114d2286c0218fe70a9214147d38b431e0e13ac3468fa0a1433a7c7dc8d9aa13f0fd484dc7f111a541ee59c88f50856110459983a911e22acc50e882110562d143ca87510e9e091412385210a4a41ec01e504d83d223345a7840312524134492509585de0bdc134504da09a23d283bc3f511a541365a58ab114d2286c5a0904d0cae4252826cb131672426c4788441166610ac5a58ab114d2286c5a09077070a0e64579904d212941de2208b3308861114215886f08f62d2c5588a691682428457983a720ee20fc73d895b1282266c4b78047213e09a413382c3064d427e5798b33043a1cec1c081011caa40dc59e507795e62ce42208b3308861114437847b156229a450d8b4520ee39ec4ad8941133626340238faf064e0174030909ea0ef1e444108ab3143a16cc3a8824520ed42865588a691436196c84a509f8886111449f8fa113f60fd4421909d8fce234a84dcd3916262d2c3b68b450eb62ac45348a1b1682343472a90959d3e413c83fc687167507a65a688b103d132b61c981b9092507a65a68b4f080607a484c8b4b16822cec5898ab114d2286c23d8919169217843c1864d1f9a383c47a88f10d1241fc4188fa1063a3dc4165887e83d32d2c5a08b4d167619345898b4f080607a41c28f891f0e0e3c1cc891916922bcc5588a6911ea23c42158445088620ac418895b1f6225bc59e8def206e03c40018cac83d32d2c5a08b4d167619345898b4f0806425447a8431166e24645a4877f08622cdc579844116660e9c221844508562ac45348a1b162623c44158831116e199c4ad8b431f6225bc4c68b3d03d2181481b8fd30c321324656509596962d0459d8b4f0806425484cc2cf166d42565a68919212a2d22272c1f909c9425e38582210e7d4256589877f0c9a2ac45348a1b19fe23d44788445088620ac4188c4312b6263445b8b4303d213947e981f90e0a1b64439872283d30c743f681fd04ca07a4391509389b2167c27e507f91ea23c436f8445088620c40b6907ea123143c2a2508f8a0e420a846c1b702e21b6a845c0b101e5422637f8c0ca10f18147225085864621fa841c60b0c49420618e87f110f53df60528f7ca0ff3e6c83586dea0fb1e54686507b9fde040c1be44d389a6146228dc4e10a3541e60d78c62a0ef091c77c8feea0eb264c14d507398221c045ff4f938db61b640c781bb0bbe3e4a838c63f0bc238340b686dea0df010c2a3506d83461a02835c1bb12a225f2834c6df0b261b6a829c7830086414a833c2470eb14196120837aa0c716fc2a25061844e33ea82fc78b1a19417638287030b36316282dc2bd07ad41664a080450a91415e05280a10dc141561fa88d305820f4a7d1c8331f45199e22284431885100e2018b4f0cce2cea829cd030b7e1522828c7f515053ea61a18fa8a09f23d4221844511aa234436c900107ea1654631504d9f623952333c667167d412e2ce85fca08b0fcc0dc848e8ccf2d048228b4b0cce23d2824cab3001e004c0088a008ccf10c459b844116660ea4215868711aa0fb425f81ab0cce193c36d46678862) (ReplayFast.packedGroup 6 0x3bba8e9ca1d22be0034005800914e60024005800d23a229543f4915d14c607ac5148a2104ba18d423f9169141e281c00e91d31b1622ac382870311a638941b583fb07f21a3c0588c58a3a71fa48e751d1917228728e7c4ed1b164656454861c9ef700340058009143a46547b9c8b914a911fe50e8f7b14620024006800b03d628a423f825d0c6a22e452a8f73147a472e34386da9ee73dcc7bd51618a1e179289bc7d911a53dee006800b0012287445c8a55226e22ec7bd5137a26e29340f58a29144210dc52c842b143a212c480890d22be0024006800b14e628f40f58a29144210dc52c9137149a212c006800b0012287421689e911722954215868711b6472c3ec83e513ca19fc3e75137801a002c00481eb1452288450e88b914aa10dc52c88bb146229048b09137144909760f58a291442097469d8a58a2bf22ec520425d8012002c0068a1d1172295412e8a310d0e457c51e425d801a002c004825d14e5464e4ff80e906dd0976004800d0016288412e834313d228748e78a3d11a222ec52091930fbe293452e890d1d0a212c480846b0d76026a8e7ca2104ba0d141a388ad143a07ac5148a0f140e0034005801d0012235446883fb07f222d445d8a63148219343f9894f127247362738618a3970fb4006800b0012236c5128db70fb2293452e89e510961b1c362809b18da0aac8c6c67f0fa50976006800b0012287445a8a63231a28f451888b914aa1a1c0f58a291442097421b8a5900d600a4013911511c6285409d89e50d823cea8c6c1eb1452288412e843722c229627b9c009001a002c51081eb145210b44f4843714b210ac03583ed1ee509768b4825ca29b1aec8a65169943a07ac5148a21071646328aec8b51439097650e918d14420dac06f8a1d03d628a40358029004e0034005800911722954518825d147a1a1c88a88e322b93e7e2778f9f019d097650e88bb148228c4004800b001a22e452a8a2106d60da40f58a29141e281c014801d005645a4247849307da0fec1fc825d06b627943568a3501d203b431d8a15076e27bc10f8255223e41728b4c0df0052009c006800b001206ac09d89ff01d245a453b51c98e7618928e3c321238b178443e51c3858612328e0c70b115d1d5e11e8756a37f06dc24751bd8f261d428ddc2ab07d545b6431916ca3730c143e851b785561f5a8dac30f08ed31b61558c6c9ee70f943588f7284bb0c4c10e802700561d6c12e828b143146c62858624a0bb283c503801d1bca1ca482e8724a22f24f44f38694944b1fa446d41eb8016002400681eb093f294445a8a0083d728941e58a21222e296423d8029001a002c004802b143a22e42028a5506b622ec1c283b1076628c452089ef13fe1de424f89fd0dfe089c8d8873f0fe61fd43ec86ff0796283c503800d001600740048821107e20d44208a5d0fa21f3c14982ab03d6235434889e518c21604621818b013507ae3f987f50caa283c503801d119e46d4066816b0c36187c08f88ad0e3e03940f59019188546c63bc88d311a22a0c34786912369127e510847b222e296451283cb0012002c0068a1d117229540158029080a0d6c1c28a31117629041d889ef076627fc8db8a4d0ef219548d8849ea36f1de45078a071c4a1fa4343868f0d22234c8da81fd058a4204803887f1ee220c42f18e9b18a146d6507801d230946ce4128c96a36301b4006800b001246c4502879123660ac442a83050ea146ce155884904921d428d8c00d001600244f78a4109da010c2a38505235e0aac42482490eb146be520800d0016002452491ad8fbe3d1224fd11714b2002c50e88b9005600a4512840506b60ec445d88bf00da01bc1f1842b08a61154250849f11e6092404d88210ea21d6429285c90b861ecc649881d114546ae68f88d2a3530fb434188d4a34f20ec73d51a58b2e23428d1c3e3060a0ac28d0c02d004e17ec32f856c8a8304942a085e4a33f24f44db519d923235328cbca55117228028c6c8b514a1462e34788d0a1cf00a401390e6944b445c52c8a2519fe288288bc00d001600248c58009001600348c69117120224444878a3d232e006a8cdc67f0fad46662de84cb899615ba8cbc0090016003452a919594621a1c006800b001228048c9c8bb1c4a29028c8cd9907c9463688b8907001a002c004918ca31f00a4013849b092e04e28c6c9012317117c2309129a252026a895c0ef0c4d445e88b800d0016002489551898d0e38928c2c93d136e0ff288bca2123120c2443288611492445c8c2800d0012002c74689fca22f0034004800b14e6003400580090c0a445a8c4c5d30135461e20583e2a30b003400580090686461422b89e8a30b00340058009068627a450e9183880a0f8a8c0c303067d451e06f8101228d45fe22288f4a2fb3c3443e517b8c7637628bcc49302d612328bbc5910b2637928bad173091e05b40b48dd8a2e705cc0b78dd8a2e3132428c5117a22e29da8b7c3191a5621ea8b6c865013545ae11d8459070145a635689e4a2cf111c69588f2a2cb0aac3e851638012002c00689e4a2c30034005800922bf1ac44f2515d827628528adc43706d145662b38a04a2af453c46851559152283c503801d0d1e1a4430787210e4a1fd40fc8db8a2a71c6430e515190921c4a8a7c8af0e2a186272cce5914b94526013802b2291453635e809aa297)))) (q (q (q (ReplayFast.packedGroup 6 0x283c503806d00d600a400e802b0eb628741ad88b907da109452a8db714ba47c48fb88d311aa1f643f487f50d0e1a445268a3d13ca366c8f2914d14b247e451684ed193e22a438287030dfe18744988a450192212450a87d107b60aac1be80fd013547e63d4879123f247ee69c87d0a3f307ac00583db0556092c1bd514d921a45328fbc00d001600240158029143a0d6c1f688b914aa01ac0368425079628c48fb8a05232629043ad91f103d60d74507800d0016007400488d311aa1fa43fa87170e3e1a445268d9b0f5247cc4f791550c3947de8c98a4107da47c41e581eb06ba283c006800b003a002427688d30e2e23543438691147a27943fa8d9b23e6187430291f58d5a29da8f9c611115e02d40f0895ea3e31fcc34788daa3df250402251ed8a12151a8f5d193148207ac004821d0476345c52c81a7228e026c3648f3ca29b07ac233890106f60c348a6516d8d0e3a528afc43b18c52526006800b001229cc0058009001a252424f5145801645b48af511983d6446422e837d121601b446581331202130c8a29180a2b31a1c6f2513d8b0221343e74f7b92123dea23fc02700560a3410e9193148207ac006800b0012006c89e8d1708fd25264a49159147947a61ad8a00a31f18144575159870a452e014800d001600240158a1d11720d6c52a90e787da396634388d4929322fc1c29193148207ac0368029004e003400580090056439c526918f13fa1d7c37f894914de28844ff83991432287419d914911720d6c14387a914aa0fb4202821d047628b46db82af0e7e39646c54949a326290437f875f149a1b541c28029001a002c004802b072a0e5c50e8a19142a22e41ad8a5507da452c3d48a2d1b1613b43f991590e7a15142a385b90bce01144a489e0a2b307ac006800b001214142878a7702021984319514ba326290437f81eb005a009c006800b001200ac148828d06260cc410e87410a0a452c1be810101fa28d404d850f0be645628a5c1eb0052009c2158377229612428c7c38503d6009c015918f14520e5450c8793047e0a328c7c38503d647ac22c845b0136214c8c78a190f2645228c7c1eb08b2116c04d8385005200ac1cc8a1d142a47a41ad8377231d47ae0f58385001a002c004837d1d5e27bc1cc9147142947a60f5837f0eb2037c282852d146a479e3028628a1cf464c520838500520034005800900563cb650e88b906b63cb452a4a2183d6009c85790e70cd628828f2c58111a61f648f1c5d30f9d4786006800b001228028efc19111e90d061808340a3bb0e9c8ecc1011a29474e270861ca3270024005800d117628028b4c30b0495457e186824a9ef7242c89e4e39874e37760e884ba98af08741c146d7921e1b5a510ca31145a00a40138a350cea19c4302850f03a238e431446d788ba240223fc45d14b1097617a825c85d7315c117425d85d612320f5ca1d22be003400580091ef6293423f8a2122d228740f58a29004e00ac6ee848d091e0c4c36b8a0523c228d412e87a923b20a4410e83b7232509760f58a2922d211fc006800b0012097431a8ddd091e1b5c50291e1146a12348e982c7141e007451891dd23c628543358a3d23be253c2ca859b0db1477e006800b001245745318a2104ba18d48b481eb145211fc6ee848f23a61b5c50291df23c228d44f78a3123ba478c3028779140e00744a28967008e033c30e871f09ce099c10f8938a3c71814510800d001600248ae8eef14c5478612e81eb1452003400580090cca197c4ff81b91479477e23f8a21001a002c004825d22d20d1c1b580e101da28543328a76a3bb0034005800904ba18d48b4847f03d628a40db9175147a197c53b51db868e182445751d39bba474a8ecc02700561ea414546d79bba1b5c8e9c00d0016002450e88d31ee51b5e006800b00124574531877703d628a48b4847f1442097431a8ddd091e12345078a07003a0b1c8e9816d0b36253c6cd89830dae0dbc1b4818f11560d1c1a2893909c61c940ff8261062a152c2a385b71cf51b5e50791d30b3600748b481eb145211fc006800b00124574531825d0c6a377424682c7091e05b463089df133a1ddc7bd82eb064a28c412d84ed0a96151c36b91d78b6e179a8e9d16903d628a423f800d001600246ee848d058e28748e987f31ee5474e006800b001229cc006800b00124574531877703d628a48b4847f1442097431a8ddd091e283c503801d09da187c30c8169115a18243038613129e0da40ee89389bbb2884006800b00124574531825d0c6a45a423f8a1d03d628a45078a07003a22e452a8a3107f60fe48e988cf0fe6366c6ee877709da187c30c88ad0c263f3c0ee83689bbb283c0f58a290012002c0068a1d07da22e452a83fb003a0fe48e987f3129e259c4678a3114424574531825d0c6a28146ee8a3d11c628543328a350c0a37648a78347019d474e004800b001a287445c8a5511a207ac51480090016003450e83ed117229541fc83fb146228848ae8a6304ba18d48b4847f141e281c00e86870d1e28f44a78ddd145a473c6c588ab0e0a1c0c1b580b11271377650e8029005628c4004800b001a0d6c7bd8a4d1442457412e863503d600b4013865f0cd617ec51a89ff078e181407487a91bba18a27bdca21001a002c004915d14c609747bd8a3d23a6281432f866b146228d44ff91d58c0a) (ReplayFast.packedGroup 6 0x1f643f48a4d109244a4189825b0e4a44d451684ed14e544d601581eb143a0e74514806b148a1e4445085d50bf628f40dc847f0dc1096e4a4806b148a00340058009005607ac50e83a314c60e7c4f7919314821de46db8a5d11a61fa4526884922520c4c3ec871511aa11fc51e825b04ce010c50287910bf6228212dc21d04b61d643a885050f22151c5165129a32629043bc800d001600247b88265140a08746a75119801a002c004802b03d628748c98a41073a28a48e88a5521231fd482ec3f911a5409e48289009ef721243e74ef5833e042a772c7931a25232e4108cd280d700ac0f5800d00160024035839f14011ede10e83c181be0e0a035c8cb146a0034005800913de0f045149193148200b4013806b147a3bd43028f7b0f6e27fc33981b914a228143128ee50dbd3dee006800b001200ac0f583a314013bd6006800b001229ca035c00d0016002403589e494b3038c31447b7801a002c004802b0b1e07aa035c00d0016002401581eb146201ac2c7c3a1140101ae4658a350c0a464c520800d001600244f78763078228a437f802b129207ac4ff91e10746298c655858f0f6e1cfc4108f7b01ce038c52c806b03f2327413382650fb2045c18983211dea376452686912122228c48b8a5494b321043588a589ef7232c6f78a349ee70c6c0fe82649deb464c5208a0f140e007418d831504c2409c82e47b78b1e232c51a800d001600244f78225044237bc035ca0f140e0074035458f919628d4302919314820034005800913de1d8c37f8cab141e281c00e86291d261cf407380e3044a3efc62184e709aa2694390858f0f6e15c2528c7630a1e2886276906e9197458c46586ad1479232e006800b001228041e08a29005607ac006800b00120e8c1d088b914c627fc52a88e308ff003400580090d0e29ca212ca1d001a002c00483f31ee50f06006800b001200ac0f5839d140101be083838280d7039c071910a805701ac0f5800d00160024212802b14b211741be837b078211fc53188cb00de24040d3914480df08748c98a41005a009c006800b00de00244878911144227f41258e93013214145284a2183d6091c5104a518c02159a510c00d0016002451048cb80d607ac0158a5908ba00340058009084a0f0423f837d06f6464c465890f0f5e091c510c1a72251232e03581eb0056296422e800b084a0f0423f837b144229343c888ca944307ac22e837b232621bc3d78749120111fe00581eb08ba0dec485847f0f2a232e125830d120111fe48581eb08ba0df400491191196198c79e43c183d601ac0158a5908ba0df4212800908fe29443d58f7b07823bd479e447f801a0024005806b03d600ac52c845d1d5e27f42128a2100360dec23f837c94431ea48a4447f801a002c00491eb14e500ae212806b001a002c004802b08fe1ea43cc91349433334400d402b801a002c00491931482288400d8a190fd200a401588d307da47a2510c00d001600242128a210f2228048c98a41143201ac0f58029001a002c004802b06b60fb44698db70fb229744f291e5228e0dec22c845b0135451e8dc824a944328648c98a41084a01ac014800d001600240158a1d06b60fb45188db711a6439c52e87d9147a248c8fb4a19801a002c004919688ff464c52081eb004e0034005800900560a348a4823f043a006c68b89fc884b28c4212914b14791096518800d001600248ae8a6300d607ac0148027084a07448a38138884b28c48c98a41145a13b4006800b001210943ad8a19146a181403581eb00da00a4015847f143a22e41ad840514aa0fb48d788d30fb235dc52282470e920abc3e84a19945a28c4212875b03d628841be837b020e464c52084ed0052003400580090056287445c835b14aa0fb48d78a1911a6026c3ec91b9861a46e2510c06b03d6116422d809b1433003400580090d7e279224fc4bf09762264492447f83d600241bd837f08b6042a212c00d0016002424f8a2d00d6464c52081eb004e003400580090056109450c828d047608fc8a4821d13fa006c68b8e9308fe2964287837d14ee041c364809a884b464c5208a2d0eee22fc0358a0f140e00a4006800b003a00240158425143a22e41ad840514aa0fb451890e723e2235434888d31b6e13b451e91550fb21fd452e861d1b3647fc4fe86ff2082288445781f913fe02d402191ed126147fe0f5806d001621243a887d1048e0aba8fec83511e545362ea8f2d86262282212c00d0016002400d8029001a002c004802b084a287445c835b1dc62952212d1931482003400580090fd2465a035d193148200a4006800b001200ac0358f2d003501ae8a6800b00120034500806d00d600a4015835b117210928a6c029001a002c004802b229a47a2848d193148217542fd8a2d09da42428a6d1d1229947de0168027001a17ec8d08567113a17444248532a3eb17cc44e514d87da003400580092326290452a914d11a61f7c524514d801a002400583ed14aa453450291f7146207ac016802711a61f6446a8687147a27942fd91a123ca159c51a85050a661814314884901be1f441ed837ca29b21bc8fb800d001600248ae8a63232629045188a0f003a1ddc27691f111a61fd446a86870d2228f44f28063229a278452c91f90a8a14147ed89fd0a1e47d28fccd030bcd47de006800b0012464c5208a3103d6)) (q (ReplayFast.packedGroup 6 0xde456d8a5b015a029c506853523fe2b5c901875b0f321e445578ae3240e18ac31388f10a0a22a4306860b1062159428c84df139a1c940fc8934a40f0de48ff920301be2b6c3c88ae30f322abc3ad8ad7015a02a40539209155604ec9068ab701de03b490384df22461592903c0c7240e1874563520d814e02a40a0808b01120234905c3a12091482606f8adb15ae02b405380e901ce038c55b920b24121592905c74b1a6e0e0a904c79115c61d6c26f88f114b6027450688331062310c80f87210fd2368c575520794b6027450688a90c1623c43928833106207e46225203a3fe02b405380690ad615b4900c4d70a0147fe1bc8adb015a029c3c5856b2247421c5634e37870a05046ca8aaa86f3188405680a72246249c1bc8e3715862b1c30286250a0a15ac3ce91fe9c6f296c05680ab013a28342878d770c5631cc454860d0c1620844158835107e23d43a08ae315be06543fd8fbf1c6e2282891c737015a029c046875b0ed64814561437995ae448c1bc86a6a24723bc3108089011a1b42493c63b158d0de69008abf1a762adc45f875f1b4634b490088ef124e2acc55f86ff14b6027450688f511e210ac21d8439104220d44a88adf12e2480c561850f0c8a255c3a0892b2246037c10e8379155d480e39b8621015a029c0469203240b15ac883856ca4071cdc3108711015a029c0468069111a480c2b28c410a01480e29984db0f9d480649191ff99a22b8a698c0ab015234c28fbc45123ee05dc62651f7917601c4228839d06b60dec1f183e503e205d410a826d097547c61f98b50a3db0cec44f51eb883a202a8f4c7db0f79188e45686229bd319446f451e596a22e147338b7ca3c30dfc8b4837ca3a3005c06c51cf855a1f528dcc40d081e01da8d7c93f13f5468647886250b7e1462633c7c705c2319c545519785da42928c9c8d111aa1fbc1fb8d9aa24731cc312862b107e22a4305860d224535be3ed8d6ea2cb16bc0c38076a2c705d40af515d8f26455611e87509b7f1fcc6df514b9f721b6436d85d702d6318a8a4c5210ea94516483914390ca44a622f8900a2332adc008800f002629aa888c651239d43ae2fd89230df942ee01280230e51420e8ed8345127140b603189f10fed39962208c4b1cca0da2807caab0022004c00789fe8bbf177c34286d8a01b06dc34486da9fdf208c5a34dff979e41845b94d759bfe35d27bfc31f18c53d9626490828013002485d4f63801243aa7aec00922213aee004900c9ac300247f74d018012403a665c0091ec931be0048f7e812300240484c6b80123d8a047c009011d00ee004803a81270024049403d801200f2634c0091eb900fe004803e954f0024553481180122042352c0090d492a2e0048eba92b300244ac4a5980123582526c0091a0129260048cca948b00246374077801201da520c00918d1202e004880a947b00246354a35830e05ec1f34a318f321d52516c17902b928a64108758943b0b4c1574a15801220844158aa713f9283e0f28230940f10ec47b4949801200f401f875b0ebe27f442487528bd332ac2c7c513084b15c426a425b8dfe00ac014825b084911fe2fd87910acd00a664e8a83005110967df8c4304ca0b1c630425b844a401c39f41eb81ce189a015c1fd005307e462c4027874a1144757401d874a0e02006c0e9023d002e083837c801307ac006800b0012007450e802707460e8453189ff0caa29ca013ca1d003a18d40f58029004e00340058009116a298c51886550c7628548168a76803b07ac006800b001200ac00e858f1429026e42f916480db08747b9406b90b6240200ed1d1003900b64818900803b4464006800b001200ac0f58a1d0746298c8c98a41073e27bc3bc839d145201ac5228a0f140e00b4013801d14aa096c1fd8a3100da2524502842508fe4554347809b147a31846cd8a49235e277c38084e70bd21c8c73881f9149a24c43c885fb2342159c51a850514b110960368009001600344688a5481370034004800b129228140368a1d04b60fb4518802b03d60e74514842513d229541fd91190746298c8c98a41073e27bc3bc806b148a283c00e847f0d1e279463089df0bd239c452688490f223d7c3a8852506e6091c63f809a8bd3464c5208a0f003a17a485385b91d5525260368a1d04b628c4004800b001a295401581eb073a28a41fd91190746298c8c98a41073e27bc3bc8a0f140e00746c584ed239e1c143818fe7019223442c98c5880db287412d8a310012002c0068a55005607ac1ce8a2907f644648c98a41073e27bc5078a07003a1f7c4678a5d208e01b4502425b8012002c0068a552232252401581eb143a0e8c531919314820e7c4f78779073a28a4507801d1b6e297412d912921fa2a2c46987e90fe61c7c0368c61145a277c89ac0431fce475c2a3406d80d629140f5802b143a0e7c1ce9193148201b43ec87e9149a21243c89143226944a6006800b0012295401581eb143a0e74514919314820e7c4f78db714ba01ac52283130642293442488d30fb244a489a8a04a2530034005800914aa00ac0f58a1d073a28a41d18a63232629041cf89ef0ef20c8412d82610e3e3f9c2a385b714e6464c52087f32232283c00e88d508fe1a4483f85e684b701ac522800d0016002452a802b03d628744a483a314c6464c520839f13de1de46db8a5d11a6) (ReplayFast.packedGroup 6 0x27429a85e10cee1b7c08981b112b625bc81b85050e9e1d6411f87b2a4af2b9c08b81190c4223c4410847b11de48ac3c88670a45735fc6bd4f7f8eb61de49154c3d8eb61c440339257187a2b9c92c8adb0ec62abc1d68dc51efe086292ccc3d15ce378470a8aaf0ef62b0a61ec75b0ef21d7c3bb8aaf15b630f456152578eb602ac05388b515ce1de43af8aaf15b60e7c6b440658b06019292ac6ff0e7d494e3f48ae30f1e392a91fc6371bdd48e60f68214a4531fb46cd4e4d8dfe1d8c644491390562b8c4898e4ca19f20947554f7f8156029c14881ed051d39a605580a700ce22d44628d9585220a3c0f6821880cb02240328d8d002a0ab40ae4d8d8116019c4ec815b055d35fe08c80ad0156229445087fd125134be3438ce695af34ec55b46a783ba1c8a336cd8d1b2919a60b6848e892300540ae4119958e04640458089011a181491c41198d4e35fc57786691efe19b457386611596368c5758491157e19ac5618cf315ae022c044808d1a5e1a447348ae30232433c55b9229247e2aec6989048a4a323d4927c1950c4d48fe506809d14b63e8447a5229a13e2acc55d8d3188a234c2867c77d19e6296c04e8a0d1d360c5c6218c610fe22acc46982c91ffe37d208cc08b0112023408c4e699b462bac2488abf0d4e19a47bf866b158635fc5778661159602ac054892311ea35dc2158adb098239a47714e1d9042398a697cda315d61a9c3348f7f0cc22b2c6bf8aef15ae296c04e8a0d1a5e2b8c67788d111aa23c447a8627059a45cc419819518c534be6bf8aef09222afc6d18aeb124602ac05488d51afa23d2353c491157e35fc577808b011202343534ad79b462bac3478ad711a11a9e31a86a7124248a45734ad79b462bac3478491157e19a43f7859915c6248c35386350cc2379456544919b462bac3348f7f0c6a19843358acb1586181428384e90921141e1fd869111a912463348f7f0cc22b2c31a86051afe2bbc6d18aeb1bf62b9c6798e1d02261b5452d809d141a124456b893d18c239ec4be9243247e06f44798adb10660bbc5718493072a0e2c5578ab70f26141a56bc3f914b6027467988d31cf61fd43f387f108722b5c56f8ae311e634bc4208ada8923433c3348f7f0cd62b0c3308acb0c6a35fc5778dfb15ce38746d18aeb02261b5404e8a0d128225e44ee8d9b037a0fe4905839507162abc0228ab7249e2b6c757850708561e4c571831f0921493e3b5850f11a615243f891f8a4170fe446982c70929433e3348f7f0cc22b2c302866b158618d46bf8aef1bf62b9c70e8da315d6044c36a8a5b013a28341c28cf3219e10dc479917515660edc557878309d2482c6218e7b18c20c6c248520b813a283418a900709261234164894c89d31a3c2748618a19f19a40458089011a482c55b4f7f9afe2bbc6fd8ae70116022404692289c3b35fc5778df7887623d26c0c38b06dd12466d18aeb0daa027450689791b3606f41fc849086330c647bf4d79a4160df24aac0ad0156214470e46699b0237dc3538d790c0a2aac31e86211b462bac52d80ad01560274506924f15c623d4478882105f2228c45287d90eb619a433a87911c561ea43ce8adb155e2b5c4578cf30e46414446881eb1bda189c0fc90cf010e038c4aa46699af22aac31e86690f361e9c3c78ac315ae2abc5288adaa49f35e46fb86a70c0a2aac31e86211bf619d46798ab3249e2afc0f5853514b6027447a88f11bda189c31284310872208441580e30a0a256c0438adb0e9e273c3c5851915ae00143818955115d493e5558d790c7a18146fb80ab015223d46f6842b156e0e74261524d811a022c0449048a48b22d48244df78112022c0469049248a37da925c3f921354926162887ea48f1fc446982c510f549166bc8d7f15de1bac08b524394b6027421c843b1885490645d87aea47f296c04e8d2d188648f621c923b908223ca91cd21d159548a69148e809af335e45654db591521c0c3828db50c3948de27687771b16444446988d10e521c0c382868f059236d2730c5831cc148d61f988d2a4670fe42465231886e31da61dc78d187548be45c9048a45b1dfc6f5522b9a262aba914c6ad022e2b2a730c1db13b138061c58e01072e3982913c2c7091909e61c1827906f948960ad83e8a4471f7c391522189da2b0a90fc967019d48763568e80a43705a483fd07f0bc948664ef85e4a42f19146bb52158d0e365a6b7c7731add484e0ad86809c5b02b405587d90fbe38b2908c84b15bd480e08780c4a3ff258412451e781be189a6b8c3f31c6d24ee28289278c76479a08bc927022d141e05580a7047e0eac14741179ae2045a1bcc0a9014e0e840a04317888e429217dc44710660c5c11182fa82330ecc824411786f22b6c283875b15ae47fc5619203158e037c05480a70c0a13b48d886190c3a031c0b88ab302762aac08c80e901ce045c55b854b0b2624ea71bc8b915d524ee52d809d141a23d4478842b05f20e0c66c8c43043a08fc55f8c611ee62aba1a6c93b0699141e8ff8ac306f22b6c90180df1c6e35c456b8777158e037c52d80a9014e0274506860509da189430c861d0a0a141c0638171206a04ec55580e9022e2adc2a585930eaa087411f8aaf0056099a781cf030c4938de05480a71c6d483e0a18141017e0442904c7d91141481e2828f0f11e1480e6f88ac6a3ff))) (q (q (ReplayFast.packedGroup 6 0x2afc22e8eae8cdb08744898ab713da2b9c336811915a6019457784e515c627b4573865b0dc630f406f83830856117455f81b909262acc1908cc9155d1b8e0328aef09ca2b8c05680a70dc530f628285270c562b2a4f6c06515de13945718e311bc21e5455f8aaf0ea20c843ba882110b627b456f491392260194577821d09ca2b8c0748acb0a4e38543aa875915ce1d6c3cc882110b62abc56f87db1b921502371c75910b62b7c6bd86e318e12b5e26f856c938f0e44735491380ca2bbc10e84e515c62b1c4e38ae712261dc46f88acb0a4e1d543ac87991042216c5578adf04aa27b63ed887a938f01945778711015a029c03487950ea21d5442d85210a0235ec2b6491380ca2bbc2728ae302322b4c32d854115be216c3ac85050a4e3a8456545418ee238fa272c8511a9d01960458089011a0194824437992621a246cd4117908223cc17a925480cb019456340a98592318a032c37915ce046456988b915d61a1c7128ae3022e2afc05484e5080a150455b8d371a7e2abc3bc88d11b261f6456f83e3189a01943e788211092384456d40658116022404680651d0115061ce8d3089cb046445c8aeb15a61a1c1bc8ae70c9a2aec08c8ad314b602745068fcb209d0ed64e389a287470b147834379958e0464569837915b622c457592531b1d0de61bc8117157e022c044808d19a22b8c48f83a3076a41221d1c0ab0152398c2614379822e2afc05680ab104220ac571891f114622943ec87a51d0e2b0a08bc711015a02ac56b88f11042045c1bc8de115b620ac57187a71cd222921bccaaf07462b2c08b88f10e2202b40538069158e0de456d882b15c6139456186630f4a4434900856a89cb045c478837915b620ac5718821015a02ac74387d911462304450437995ae0d7408b83a31c462b2c61e88f106f2208408c8ad320fa2b0c02184ed1fce151c2f0850515c61e3c3a743a395ae23c408b83791042046456984e515560e8c5618541155e32b45638ae314a22b6c3c790870e9d15061d18ac3022e23c44108ad7015a02ac6f08adb10561bfc3b08ae30f4e371445081f50fb21c8a1d1c11915a6139455581b915ae23c408b8379011602240468ac7122615041d19048922704645698de115b6244c8e58aea8a832b1c272862115ae23c408b837910421c442a0808915b620ac57187a51c06005c00c8677821647822a0c6050f2a3c0a272cad711e2045c1bc882102322b4c2728adb0a822b8c56386770e77462457546779162045a2a0c78f22461d3a272c1170c4223c405680a7011a1cdc4158ae3158e29fc561866f0f4a4434883856a86f3046456983790c6e2b1a1bcc35d02322b4c711864f158d045e56b811915a62b9c08b86350c82196c5658aab0202483208bc11915a62b9c1bc8adb11de11ec4788821106a2b7c4158ae31afe210441f8ad706ba296c04e84e51596045c2a0873b0dbe27b408986770a6a179470089dc93db046456984e515962b9c1bc8adb15ae0d74478883f108220ac57188ef08f6208441a8adf1afe150439d86df1bee296c04e895b127e25bc4f09161206d1cee3af811915a6296c04e8a0d036e06e40d8895b1cf625bc6cd90370e76143c56187a9155e0e547b9454182322b4c56386051f1d139608c8ad315ce0de456d875f0dfe139455581b913da1c842a085971fa9150608c8ad315ce0de456d875f09ca2aac1cb81b913da32746d688f1108220fc52d809d141a150475cce011b3515061bc8adb0dfe04645698ae70ebe27b439084e515560e5c4788841107e20ac52d809d1bee31440dc86df211a15024f6c11915a62b9c1bc8adb09ca2aac0dc839711e220ac5718841107e20d4410847b11de296c05680ab013a1f644ec88a3125223346c687f913da38066fb8e7a9b1b0b1c166849493b3166c2ca86e089cb2b5c080920d02322b4c573837915b623c441f86ff013a28343328ac3158e376c6c588f50596490c8068fcd18c10de657388f115ae0464569808b0112023492b8acb09ca38046bc89d908720bbc24981b9155604041bc90489af30464569864d158d27664ec88f49a6b0b1419249d9a4ae2b2c57384e51c022b1c2188abb087623c408c8ad315ae20847bf873714b60274506900d13b234d456184ed1f9a35e449f8e7b13f6366c16582c31b16371c75c4d798bae418a69ac11915a62b5c47888211efe296c04e8a0d0a4e343438987590f322b8c10e8aaf10623dcc0fc80ca93b3276456185271a1a1c4c3ac879915c6087489d8aae93b3022c044808d09da327c7ff88a90e021f6430e8adf018e3a043e887cf055a160c4ec8d8d020a0312272d25715962b5c0458089011a1394555810111ea10ac6bc44e595ce495c56584e5158618d408c8ad315ae23c4410835d08f623bc0dc83971a6a2b8c9158793155e010c0928123016237dc8188fc90872337a7e4ca5b013a3f2269ac11915a632b60dc8d3489cb04645698ad711e220847bf8a5b013a28342938d0d0e2619943ac879915c62b1c555821d155e20c44198397064232b47b982650876139292bc11915ce2b5c47888210e22188408b925715c620c4419925924b6044c339525b95860464569864115ae23c44108f7f013a28345638605201a177c31285050e9e1d643cc821d155e0e541908f7304d231844a18046a4b32b8c08c8ad315ce1904310835d14b6) (ReplayFast.packedGroup 6 0xfa440f8b3500e20b8416e9235166e3f345009127124222d404682470982074406e92029f9b090c0f94fc9916a22c45a6830505560c1c17e8751166a23044639235097a2cda7e2c8f1169d3efe45a8d391f3f2d3c3588b3e9e931c047a44f9d8d662cfa7c9c50f1a393e4628787611a393dfe6cb8b469ee32cd41a18b329ec70d0c8ab4f61916a3d2e59d8ef58c0a2cf473bc6c1167d39be2118e230ac6136c2994e6b80e21aaa734cb49166e2d045a18b3b166a0fcc3f488d78d0e235a732cb7f0fd22de2730c0c302b9392e45a8b3e9c871dcc276864b1c8538fe032800f1ec538de37f8e6e9c632d247f78b449c5b064c5ed4e2b854e0f8a711c5c10b3a180270ac23b06f538460eb81d902fa012c09f4e0380ca0aac5454e018b9e17142e58563153616b43e74dfb88da37d643089009bc318dc7024dcf80ca0044009800f14a9372e2998dc98ad215ac2d285009b8b1f643e78f309b6b06946474db180960a426d1c04b051d3646186808b80ca022a6c2c19311a12a8e3b18aa29aff0d0c7324d7b8fb643fa6bcc389246135d63da8f4a9ae33e6c7c94d6f9156420a6b0c7731b5100ae011802a9ab700dc8854d51806a3efa528c63d14a1353e050906a9a13290c7e24cad8e0247a2654c64b1f992a0e3b18a8295df13447c84aeb8ba63d82573c7831ee12b8e3838dce95bf1d8c8284adb8e0235ba56bc85522b92b4e42d875895970e948b54ac7860a405a50ec1ef14392b0e06190f2957f0194008800f002627f255dc0650022003c0098a6e956f35445574ab381863bd2557c065001e004c0088aa6811b0194684408b80223582044cbc5247e2f5a032c08d0112022c032904895570d0c7464a5b888233ea506c0c70c3d271e0d88db092271d9c89948db88ce0dea032c0651be91cee08083a106fd19664118878880322a430d4119802e0572055c2c9058a0992032c08d0116022482488b500c902767ff82610a9501a60f7821480cb368c0324067a33e1002032c06515d61fa448940658cb22b9c0328aef15c6243c55f8067072a271c5574067a49a2b8c57589c70e7619640328aef121e2afc48987f50fe61f7c56f80ab1e7e01a45558ae71af2236c08c8aaf110a22343e8871114b602740338a0d11aa339c1f683fb157624f463082ad12d2250c10a835b07422adc56390471586011c715879123b62b6c06782270c3e1c7c133411980d22aac08c8ad314b602740458089141a023406380d3158e1a1c283861b1b363f3c7308e80938f01a45558ae7249a35e45758ae30156236c3c987a9076e2b6c56186ff0e7623541f68ac7193e13b44a4c1f50c3e031c1ad40ad855a1f42055c91300ca2bbc05680ab0fb21f7c90888a091b71964573806900ca2bbc388811915a60274506875b0ebe1ddc3b88d750ef22b6c5618ae315d62abc7258ca91fb6243c27285270a422afc11c8acb129219040578ac70d0e236c8898dd91d2a0fec7cf46599b46196457549559dc6131239dc1190e762b4a32cc6591227046456988d10e771a1c56346e3846e0dea336c42d1b9519660328aef0fd238b457145d78cfe0f92271c48f092a0bb4192444d9096243c059c457120101a66d18ac701662b8c0348adb0dfe01945778aeb089a242471684e30eb61e94910872089c701945778711015a02ac452884b1ab51136563811915a61a1c0598ae300ca2bbc573844d1c5a243c4718abe889b04646c840b3958e04645698da30e7501a65598e3702322b4c0598ac300d21e445719189158d029e76d861880d337ec57380b31586019457781130e2202b4053806910a2216c5718adf1af62b5c63842bb80321402034c119015a029c034874f1a1a148433980e58a0215b2059ce6b1b462bac0598ae30fd20aea059c06515de0394573844d12062bac0598aaf0f26392c15dd237158d02ce15d844d00ca2bbc0728ae7121e2afc1cb811915a606e44818aeb0cb202cc0218f73024a2b1c08c8ad30cb2296c04e8a0d019a1a1c82388d0889b019457780e515ce214415d811915a6196405980ad0156229445187930fb22abc1cc804304ce07f45638d8b09da3fa46da42bb80ca2bbc3bb877315ce2b8c072c90912a902ce0328aef043a19b456180b30eb61dcc73b875081671b8c55b89c702322b4c3368ac30cb2087448987590ea2141465687930f1e2abc573821f0446010c2a485470bae176c27180e50166048a072ca5b013a283407280e1188902ce08c8ad30cb2010c0328a5b013a28340dc81af036a310c0438c61126a26f40fe80e1068e3dc4090836b058a0aec05983d7089934c64c081fe995b19b4561811915a6196457185e1043a244c3ac85051b0a1512353c7050d4d30f68d7884692270194577866d15860464569882110a2216c5718adf0bc242da371c11915a619b4561806515de1b8c5738e311bc22afc557877b1226208442891c715c5244e3368ac30dc62b9c6f08aaf00861dec08c8ad30cb208743ac87510a0a1e3c7ce8ae28dc7023404580890dc62afc10e806515de11741bd839d20911b8e3368ac31226010c129806515de1b8c45f811915a6196410e811308f606e409180df07060dfc21584670792123c6b88aba93db11746b14913811a022c0448aaf2092019457786e302322b4c10e839f06f610ac233845d15762afc8228e368dc70e141cc8397155e)) (q (ReplayFast.packedGroup 6 0x48c62169074a457019440587d0a0770194009903a9b6b01941bf87551b6a1d42910c1a91d8548461868248a41b005c00a850100ea0862901c63f1aed48063ea87cf06120aba8f4c0650022003c00989e8a38f10b41c58e3ca35f0c1c157476f844e1dbc3a0519f8b92136c2c2457f803215fc1584cb18f3232c28c8c105070545ae1038f6aa2bb025404c852f002e042a730c19f1cc1449e3c387509cbb19443bb8e5ca20f1e2c3a84f4b82a60fa272ac2a50fa11a963528d37169d39163af8b449a8704046a14da3906a2d1a615c7a91b451eee1c88b328d4b391447f81a90d4a412459b830708d22cd43dd8b470fa21f646159235169930ae0d49049060e23fc3dd8b470fae1f442d187d9224e2ccc2348b35068603745a586a5185602342158ab1143629a445b8b3b16863bd48838f4b0eb22d1437f872109ce2cfc36086b1167a39546558e3c9e97141426d85850d821ac459e8e550c491eee8938b33035241242348b3506861eec8ae8b4c8f7706a48248469166a449c59983430d4a2cdc21583f3246a0f4c3dd8f4b115d45863ec9234a2bb22dc59d8b431dea1d22893c46f08da4122891c227045607fa885c3f9063e123276ecd9b129e39ec4c18edd22dd41d61f9834319ce48d484f8cfb07aa0f4c2cd81670fba366c12e81e520e9441e06e8b4b0eb61d7c7cf8b44a0c71ea4453501d80961592441c32d11451d2638088ae8d4b118422f904884c701943a48263168a1a9447687fd149a2d1c0e788351cc612fa352c0650d4a1ba419c84c48e93019420588e914922cd42fc87490392126c25684ab114620842e98d9106f6418a3a4c06508162cd452485f911d223ac45b8b4301ba2d2c1318b450ebe2cec37e86350e92228c41085d31106125c92a88f9203a087488548838986449c18790488e93019452485f911d61bf42058b3511d222dc5a180dd168a1bfc59d8333067612a48918b3d0c0a1d2446190490ba6172c88385b10abe1ec23a4cdb31665098e03288b716862cec13188551092214c5a390490e021d2419c88830d4a23b420584a92246230c59a8b3d166644ee3028db28e93098c42a885320920724893874916721e442fd88a711d206a4260512783923c0e0d484c28e93019445b8b4301ba2d2c3bb8b3b09da098c42a8853209221245a3870110421c843ec8f0311da102c5248497166a17e445381a70e9223e4885c3831fdd098e45b8b43167603745a582630f222ce488587d90ffa2d1c886c7011b15442e06e8b4b1676098c3c88b390ca222dc5a184ed221644343c98051114623b419984ad09521bf480e9123167a19d430290b90271448e35a86b92091407606f862d2039443603288e721ba1a92885c065111e17e452488ed1e071a6c59f4263967603745a58263167a181431d8f0284c7441c3ec874f116e2d0c59d80dd169634f4389852b167213b43bb82631e862d1a883c065113e227419c85f90d4a2924476426380ca1ff43e7889d0b3a16145248262a1ff363c5a64d738d0e35ca879cb35210733fc5994443888648ea83ed235166d41ae2e0904aa0c7312c5994fef88822cca737c44106860dc2707c0f7011d037645a88b1169a22cc5a18fef01ba38945a4492183d22cd248fccd11691230e0d383ad83520df206ec0dd104222d44908b4710963f1206ec8b512422d1c4588b4d11662d0c70787d90fd21f3c3e888c31692172c7379049034e247c06e8b3306fa231c1d483ad113e3d86168833c81bb22d406e8b4f1ec23f5667f8b349ec322d44908b471c1e1f643e785cb1cde41240d188c311622d347f79190923f22d44908b471c1e1f643e785cb1cde41240d388b1169a22cc5a187e91692230c06e8b4f118a247c1be8e77966e34ec5994e6f916a22cc4908b471c1e1f643e88a0911622d345a187e91692037418282fd05562cd47ea81e90f4e227c46282889cd3019437881cf12b2228a707c8b511622d347f788d09c0308ec6b140dd9fde22d44588b4d01ba24244808d73118706a445a8921168e1f3c3e885cb060e412206ec8b501ba2d047f78b3b1692230c7078b38918722d406e88c303523804722c6c5167d380645a88b1169a22cc824846908be39a2461c8b501ba240446088c320c63d8473b88b3116a22c44908b471c022d0459d8b3d1cde18dc3e78a9b0b5216b47228562a0c722d448088c101ba2d0459d907d0e9e2cf42829016924322d47f78920a0a308e414650479b1e2d0281bc2470ea13f5645a8fd49fdf22d44588b4d16761a1c7f7503195b62ce206ec8b50d6e037459e50178c6e367a7f7cb411fab03747dfcb3f0d5a2cf27cfc1a90ea21d3c7cec5cf0119392e3438d92924322c45a688b31b262d0a06ec8b51f3e3efc45a80dd168a33445a4891d1676392c4908fd51fde3e748244fef8d5e2cfa7cec8b51f393f5645a88b1169a33445a4833306022cdc7ea889d0fb23fbc701923516693fbe45a8fe99e362d1a7eac8b511662d0c6688b4906622c4c17f82fd0602231c448837b0fa22ccc5a38fc9906a3932490c605114a1e944904e4b8c0a17ec490cb390c7235da06ecfbf116a2cec30280dd123a1e3c3a8874f0a0a173c72586b320920bfc45285fb167218e431240dd916a3efc3108b491bbe2d1c59f88b50d5e1acc82488b1169a22cc5a18b490fd2234c1f68fc90fae1f4433f857b0b06) (ReplayFast.packedGroup 6 0x7a49d7cb8516f64eb66688b7ea75705dc0ae53a983d22e0a31fcc2f175e2f5431f8bf2a74f2d1459e8b4712262ce29afc72d26bd4e963ee887aa74704fc0a0817d01b54e865e0860517a54e7e5df87071779494e9298b22a73b18145e8539b977e370c5de539996e618145b85365a6ca2eea9afd35f012e108c00a80190a0201cc9cbc15d0d014e562118680a72730546108d7518054e465fd8bcd17f22e9c9c7c50f15c54e3669b9386a71735d45a35389982247f460453879e9a30829c2d37911e54e0e73e88f30e4a4de2819d03318214de65fd883517f14d7e9af801926f24e063d2879b09fd4de63969378a6ff30845e3936d17ed4de69af801909be1d6c280842309fe01d42d287910f52473c73e809908561a041f086af0d8a174c9bc81f303ea23d49bd537d8e4a30029bdc72518054de6127845126ce4dde19e892911454dd6603850f17594d7e06e935e990b30646098c85180139f673e8bfb0e0e2fe29b9cc211826370c6055371a6e22f629afc72d26bd4dbe9b78c16a6e32fdc8b68bc6a6df30445e1921517e54db63438618984f309c5ff535f89be108c9af536b983230749b4cc130a8230029afd1cf0d7e1abc9af936791721a929afd3570eb64d7a9b2c68717d54d7e9af9360a6c71c04392536197762efc5e08c7117854d7e7988c2326be4d843438619115218147198bcca6c32fac5f78c7117e54d7e6c78bf0a6bb2f549adcbcd17a631c45e8535996822d345a48b47242a2cea9abd35318394d563438b8ea6a34d445a553539832304c6388c00a6a32d245a3934f98e22d0a87ac41300ed3f8687a88af088e3f829a6cc8106d14d2e3f99349859a318a9a3c077268b15ec63553438fa21ffc4ac9341a3723d2a99fc30b08ed4cf60cf80c302214cee0398075084d4ce63af9254a66f193431d8bf70d5a2f6221ec43d087e310a99ac21126670ec41ad4839844a20e439f52d580224b52870c92321c14cc62d285ab0df94cbe3f48722a65b1164261532b86761e4c147532991722d3a993c84d109e38fa992c8a3113a0bf4168879f06794c8e6f28bc8a64313d42b3931f8b3a137298ec20520a14c6e1a588aea6331d3c3ac878d04914c5e3be83211b8d4c56106835a889f26f4227531382d2353a988c78d0ea14c3e1ca8fb4a55f149c957530d86160922985c4230acd4c2606980c4a60f0b348a5530581f20f22981c7dd1bd501be123838300de18c47b4530188da496a97fc3770eb14bf642c802ca5f708ec1c152f988da11bc00952f784760e0297ac32f050d49964319264a5e711bc07e8380a37b21448de52f18b061f3a977c52b007d01be037838323224ab4971803aa5db19543288afa80df11bc03752eb83722fda96bd2d325ad4ba66c88754a5cf1e343aa52cf8a5a116c22c92cea5cb273c4a752e38a561d62970c3a519b94b7e22883e4a5b708fc1d2879325b54b7652488eca5b736d475652d98602228a96bc1a90ba60c3c96ac00f0026297a969c5d303520c3c0084fed83663fb2968c45b011a0e7422c8e3f06fd4b3e00892bea59b032401552cb90be217471f52c990a6215471f52c7914a227416e833ca58b260c4a752c38b064802960c39f1d5d4afe295852d001e00fa95ec013001e004453b40f5816203d295dc41703a9475e2a391d70a954ae61cf8e14a56f2e9c5d88db717554ad61cc8043024139261cc8e48a5671d441238ab6a5630b6419f52af8f321d4a956c86310ca38fa955c0510ce204fa954c35b027205fc0eb46fb80a204fc09c86fb0ce14a9e45d8c02a54b213c951c33111414a8617f833ea34f20f48d3529f874e345294ec4611201215e742890110ae38fa499c6410d0e235449988f4a5371cec7d88ef925331ad40465297913222341725295882e105403b5293951e2b1a948c4110c8d4a3e9478af907162bd2947c39707222d4a946cb09072e2e520e9c1d30df90ace16a82b2a51701342b25075885a41d2944c2a900214a1e3ac87510f1614ba942c86512014a0e204840700ed4a06209841100ed49fe228837aa4fb2c7c1ca8b8aa44f0b3491351c38592470a93dc387068a087c8ad527987c246ba93bc84d109e003a93ac7cf0faa0c24426903aa4e749c4592876d17f149c63af8779164d47ae6008779165d019603291ea98cf0194633516580ca4592004c06500113d760328f5c9d77019475d4d0180ca3402665c065199531be0328c6e98d70194635401180ca0042007c065001d004e0328012902301944084a8b80ca2a2a4acc06512b129660328a58949b01945264a4980ca2922522c06514890136032804c809f01940274c8f80ca323a03bc06500ed29060328a40901701944054a3d80ca28f2937c2cd230949b606e8b4b11762ffa935c6070c123202934c06507c60f94152815300ed499e3c8885324cb14943a9526380ca022c0078013002200fc3a952618dfe1d7c3904e078756381a71dc6451c75488e3809222a4bf0b7c10c525d87563ec281cc065002640e273fc0650d8a1b1c73f4e878fbe3a1a92dc9011b220e0a92ccc1b086e2e5a92bc631021d494e5ae822717d941d61c59074a37301948dc524d85c60b841ad52438c0a190430d86db206a05a408a81bb019e25944bd5237a47e1814320868711e2234430c861b0db63a7c47a88d50b32045417c82cd205d423636c908d20fd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f145fa8c0b183a2cbc5eb937d1d26503c0fe81f90a260de2a0fd41f1aea2ffc5dd8bcd26ca503aa0fce8b28132efc72c8beea71b1e4427f50bf885a2e4233bd41711aa364c74544718e5a11c224bd0bf180e20d46074471a87619dc23884970b561a0c26f875b0a061e943ca88b1271911c63968470a7e30c1c18082e4a7d3304460b8d97183911c6a1d84710cef4ef462081a9283d11c624b85ab0a06157c33b943b08e21a0c26f875b0352502434d943d27d24fc4a2284530d7e004aa22ca45082211dc18394438cf60fa29f4c46327d24fc2a1ec6c127e3308c826d36126ba5054a078c11209a305a9c6ce7d18c923ae5ff8c110e0223aa9b1c469288519dea1d84d908e2125c9c68a450cee237e15287d48cef4e342388497148a1a8434d85ab0a061ea43c885610abe4f44a1d84df035219dc229941f11bd19de20894450eb64d8ca1e84770032005c23281d71172036c9f883c90ced4d8e215830706024d8a9c6c4712876511426f81a9271a4ef4620884d00255116234846b28871b1400954419806306c7198c20a87f1e7c3d484fc9fef3fdc5e6543d99f24fa623286bf00224fa2a1dc49728731cb46af5437834a38faa1ad40f14e550ce4118dea88e31cb423854318cf21f3c2e9886aa85f0e3c63a542d8d3a01daa15cbc50c0a2f5a7bfcf7f1691509e59e8b3b284e2ce2a14cb331b46312aa13c6391bc94e0e04b9382a74f4e9c5a454259846508e0f48b7127321862a10c6550c762bfaa0fc5d3002511c623884970cf2502c0d48d5f00322bac009541d87e62cdaa0dc6ff1c653cd67c48f35173150665c18b6918164184597541796f2339c5c85397a6be23449ab52d9861e4b629c1c09908f133966e780130022003c67250c18eb239f2475cbff183a38cc60b4471892e16ac26f93cd27a2357c281855f0ac25024458875b11d606a45228471002611d42e9939711bf0ce49f544718d3629143ad830f06160c043ac88df0f5e0c3c185875906020c1c21590c108e229249b1c2e503ea4e0a860c30f061606a404c86d10eb20c043198375050e22e40fa8b4921824d8a46fc8df114523ae0d4869b148a1a0c47e88ff0d821b14009808d060e0c043ac88a31cfa23ac17281f51162308c9ae8725282b37945dd5409892e357c9e893cd0856137c3ad94092785504e9af88d0a8232f145eb8c1d281f181431d8618a8131a0c3ad81a911fa23fc362808d00261d641808e7d114631969af88d11909125e3968c65092e108c3ea83e10d0131963968c64a7b7003ca044c6598ca4f6c24b53d7983e4f5c604540d96be0e4458253db884606a4a058aeb08464f6aa05c30f0f9d125e3968496a81323d452f5407801e172c909540598262da46058e67165d4f9e59e8b3516662d1c59d93e71689485e3029216a3cb2dec8f28b16a807308c35794018026003c95e863b14e54ffe322863b173d4fee9fd8bc6a047408c5a753fd96f620ac5bf4dff96b237fc58f53fb976618e45ec53f997662f647028c0c803f007c50953f7982a1f7460d53f5a7322dcc7778af6a7e72e2c5c38b9312262e5a9f8c13b06ea050a9f6c1e91709368e6d18b44a7d31afc009800f18d14e363ad938ca7bf135c29753c98186042a9e0cc1326cf20d460551ad8ab616942fe4497a6ce125a1eec3dd11d9231e340815b118e00ec8f0449798ca125c8d693c8a72b29744fb8c71003546b60d484df0eb61b14009800f1b9e339652e91ad13ed125e24b842b08d24d9c9e0449783524f4426f849727be4fa423a939519ca174c9f688b1272f10ac9cb53ef96fa2de45c08c7116fd4fb648c93eb093223b29f4c42303524f729efc1a90856137c3ad93c308464f7636293db8d023396009800f19ca140292fcc0118261c046424497a7a24f342118c6501320254187830b06021a049e9855f0ac24f749ef93e908b24fac92f86d11162125a92fc91b11da126c37e44978eb21ebc9ed88b911da497c24b8286a7b7128425393daa7d7246445153e9a7ba22c404a842318ca1a049ee93df08e24f4c2af8301061e02649e893cd0856137c9cb93ab11461ea448b86d10c660dd4730807102f208541ad86a4a7bf025422f88fd083f23b445c841f02f2046428053dda7ba4f7a9d5c0c127554f7e9e4830b061e1ac49ef53e78686181474653df89be1d6c9ef93e59cfa4f8e6428f310e424f865dd8d8f17d54dbe9b78c1ca7bf4f343ac53dd86020c3c9e884df27ba228a9edc63301864f6c56153dd8eb610ac47e93c2a7b74eac0a153d99e62234a9ebccd1182d4f565d58651177d4f4e27f8503002e33929e8c55b0b4a140a9e7c5a511454f362a884d709fd4f2e10482e4a79310ac9e0c4df0eb64f0a9cbc8f5277d4d7e79893c1180131969af939718ca1cc49e481a900214f2618593c7854e07ca9e2c46908d60042632d39726be006426f842309fe15440d492d300223da463253c391ea4e1a9e0cc130fb63062632c1a9002211a4153808d18c94efe9da8c1e87bb0f7434053b5980630546388c1a98cb10ac8e78c6527694d8e601936318294e5e3969396a77b0c3c18387d0a72f0064280842300e64e5a9ddcb311842300c6068c15173a306c19088231db14e0e73e9382a773248c4515337a66e2f1a9dbd23517394ed673e875b27071c949c18c02a72f06a400a9396a76711bc2368010a763) (ReplayFast.packedGroup 6 0xefe1bc933b077e506e3c4879509fd4cee4588378877f11c41bc86b109be1d6c396850109fe01cc03a87a50f561b04a0d890b116a240499d86c7230212f426083bf03a9506e35894ff1d2b22d474a8bbb178a2ef4a0d8bc09d2b2d04a778e9517ad53fe35888b516762d043438b4ca9fb52845de54fba95e2f5aa7ccc190d0e2fc2a50d4a118150de63968378a9ef2c745438b56a9eb2dc4a078b72a9e72e24a078b8aa9e32e945e58bed1c362fbaa77c8d5283b507459a54ed81fa38faa75cbc5281e2f5aa74c2cf28f5539e0748fa8a9cb065462154e39e362d12a70ccb5167104ae1bd812b0705537e5b78431170d53760b68494a9b718fc8acc8f1299620d46058bcf177a45645f654cb98262f445f79159177d5026a048c12a7bb23d4a6593dca9b3022c71f8380a99720d4a674f539ea6532c5be54d7818600eaa6ac1e916ed404e8098b84a9a72e0c5bb868716e1534680a937ea99f2dec2188b92a99b10dc5b65015a02a2f1aa4cd49911e1532e6ef8b7ea64b4c943e854c9a102318a141c49f05061302a63c29f298b0cac172547386860e3ca3954c3a51207caa60c03b007a0072a5fc58123c53ff67fe8b96a97b2aec8f482cf25a939e634086c51cf10b1e43e82c710f1519ea108bd5178618f45865421a8422ed43248afc9df75074a3383d282f305e477d54bb878604e29b6c01121ee373c9b68a72a97309041c154b7977a2ed45dc9203173d52d65f78c5d17d952ce038815101220abaa58cf9b15a152be5e58687176952b625e84c107763bb2962d2c503fd52ae5cb842d16c95296a528b56a95318740b88618a94f0d0c5b34aa7955e3da455353f581da356a7abcf5718cb2f545e18c6516cd3d5e9fa8f5728d72f645e38b6b23aa2c429fad3f516a10de6a358378817f02fc01d54a5885a2e22a51d3bf1ea64fba632d13116190de6632837909be22e49a854a18d0e2fb2a4fc7cf06121f52a4ec3050eb1526e5bc8c4b16bd3196a358c64a927524c8449499a92a20aca4bcb6519fe2dfaa4acb7b19fe2d82a49c8f1211151060079492a113300c8449440a9272afc0088a1925a951ae6af8501084601cc03a946aa92308d40f9548f801e373c55f801113ee006ca46c7e924c15216430829f0fa1055e0ab808ea88b157403586c711f62b4c3e88305155d50f614f8ac698cb0de423884df0eb6357ca228c65290a1acc35786ad1cf21a04a3c93c9a79250f2a45d3bf2913125c478548598ca357c26f875b0a0213fc21193cd117a01cc2af86811cc218cca4253c984760dec1c183ab2791520e432823d0eb151161bc87b30aa2157c3d784710eb6520ca2254879ed63da2a22c4df0a02108c45e80730d0241b47308633277e5214357944528b23d22a42d361277e4d5c9af8c2327de41349e192350d0e11045c78cd916b9520e3609481a6be137c3588c2326de41349a993650e423d0c4548bbf26da2fbaa3fc8f1270d51f66688b64a8f72e4c6688b9698cb4d7c26f875b09fe1e6473e86b118ca32143909364a8f33d249df547796da10dc5a8402d909600b2a3ac1c921d551ce2208c749c9b4a243e843799abe0de4726943f00e601d42cf946b8d023d3c00a92009c9b0de42388f7b0f223934211906c89fb41b42bd809528d6069c35980c509fa4ddaa35c14d02ae13f403b4e4da8d620844279277109a3644993801120762afc4fb83831c9a4462982c38306f64c1401d547191e22e12a37d4550d013dee8498f7b0f6151b64878900a8d7108c3e75467885a2cda27ecff5011d12ae5eb8c0b1aee2ec220fc37d06f600ec1208e3e86f30de423884df0eb613f46af84ff0abe156c3c887a91cfa140421180730d023d3c73081a3015e519c48b86fd11da107c45c84ab06fa098c21e546988822d5aa33c4fd09fe0de43d494639172248221ecaed14ae2a946018b85183e30345988b6b178e0d0c113838f115e1c943038e2924aa0da40fc89350b7e10f2a2ac1a3275513f61bc875b28aa13f42ad879128c551965ff8c111aea3072a31c4df1abe1acc35793871cf214043408073288a516c49183331c3d516e9e193dd28924d9e6ba936711e113f61bc94551abe11c426f84fd00e6516c3ad94619e924e1aa2fc85506664ee2a2eccff16cd3d269e18f49289d516e3578e790d66516c3d886811cc24beca22545b8d023984a229459848e0e0aa2ac37908e21d6c27f855f0aa2156c3c887a928aa137ca2654579cc21a02a2acd5f0a02108c340807300ea3d3c73081a3002a18cc36880990ba6092c9bb838128a70e74490544da89a4e1aa28cbf3161a193c5e1544da89a3d2447a544f970611045b44f49a89611047a4544d9706302c6098b69106a312a7a4cf4916f1512ea258b5e9e933d245be544b96c63dd47a1544996f210c45c8541f970610c45cd53dd96fa10c45ca437988e20de46af92fd08461b1c9ee437989fe156c35883790d821ea426f875b283e243c6728859288f0ccc4514ce58d8a1b1c6725445801e0572a0fd38d0eb650ec26f941ea8772e0c60e8b2f16d22e6c1c7842d28310de623886c70d8a0de436b88591b2250ea1bcc4710d8e1b141bc92fd287b022ca1dce3f07050de6238938d0eb613fc3d486c106f14df69c58b4286f339f426f8d5f0a02108c363868100e6162c358815d1cc202bc1c1821d283e30045298aa115d2)) (q (ReplayFast.packedGroup 6 0xf8c15380110b9e174c35787590e5a4d7c73e8c8511a24e2c9b2455b9fc6484c26f875b14ba295400d87dd1e8a484c52f875b0f121e842ad47a78f1e1e9c909875b14ba297c2adc9fd13de231c7338a6a875f156c1bc83af2a191f369c084fc8ab713f4458847106f23c4426f855b0d621b04a808d7a8baf1d0445492028ab7156c23883791e2213f42eb92132836389a2adc47106f23c4427e879b06f21e94849921305f6280227ec9ff142a0de4238872d09fa156c26f950d0b3e4a043e6950b2a024e222adca150e5a13f4238837913fe1f3426f94bf0ab6484c98187cf11f623b49c4455b88e2175c1bc44fd86f227fca2284fd287e167ca8644fda88a11c41bc89ff0f9a1cb450a82fb0f62156c27e47cda39e19fc9c744fdaa1a167c94084fd2a02280227ed50d0cfe0fac15282ab0f9a01dc2048183140213f4a03544593fe0de42388f1113fe0de423894451096175c3e75445a88a167c934550baa1a19fc9c783eb054a0aac03b81831c4e542ca03550f8bae4c0aa22d213288a1f3aa86c68107be1f52a85c1a701895406363815b18da501a4ffca1513fe0bec9cacb4f26fb368c4784f7b8eb62d3c26f927527162d3273cc6bf0d5e4f824ffd50106f239e40ac89ff0e5a285417d84710eb61b147bd92fd00213dee26f937d1699339642c890f288d27fe50a83791fc6484c4fe8a5d1ef60de439684711fc6484c17d93950d02054c0498091007200ec83684df0eb61b043588a7719ca240c476925b081613fc53980db14d644c40eb855f13fd4e567f192132729542635f86af29b718fca6d94d0a71b2d8c21b8b949ef73c6c52f4a1586f211c49c6855d01361cb47bd8a15055a0044a83c15907d53dee3c887931ef5511669c8a5e942b4e34a22872d06f228542119212942b006c52f8a1511e151162ae8471288a1544360852eaa0b4b5488c8d3b15754e36396938d2a01540e2e785d30eb14e5626f9394aa031cb417d84df26a153269e3824300214e569ca8a62a91f0a840f9544b92021b147b58866a7c34f84a025441a4b22d929f1cb93086e2d829cdd4f9178127fe09d89fea71f0ab41f5538596be2e4421b9384a6db512c469843723e72e443ef8b9485f750e417d855f0e5a13fa88dcc2118162f5c609938f17610bee45a82fa9e7b1a1c5df4d7b94e62954533916d14ed0bee39693cd09fe0de423883af242622e426f911b0f220bec6bd91f3239e4db49af875b27364f8435f8f3ca7c3308c9f1870129954e6e9f08c00a6db025c04a815910d20fac0f88758a3e729cc4fb801b14aa46245334d7b8e5a13fc88d879111724f34238875b0d825114a4042fb8e5a13fc88d837908e20ebc90986b305f61e643c884df0d5e3cf44f78a5d13ee35ec00d4f3d8022090c15393c706aa0f8a17dc37908e20ebc35986ad09fe1e643c885010b164f3490988b909be1d6c2ae9445239e026c95e8a5f0f9e1f545318a73007a27bc01789bf13aa006c52a86050c7620841498f3d295229ac67982fb1d36532288dc72d0a02162c1bc88b909fe11c41d7921309be1d6c8f9939b0f524db48e7911b288241b435f8011054e0f8c1f6938724ea4d9ca0454419172137c90985010b164db48e7938718464562a0ac011278e3dac17f88a28483004412093c6a2371cb42388379075e1d6c26f88b9242614042c591f309fe4e6c3d4936d239e39f42b086c50d8e1b0400882a707c64aa40fa911aa5531c94a02511b880a50141f6801118464f1c120811106ae0d3c95494091b6e2f145b48bd722362c3aa02cc2318022f349b29414a6db298c53989ef13fa02444fb802f13aa2954049808f14ce1bfc326868726da1c94303860900564f9630f816f11a94e6e8f9872d06f222e41d7921309be1d6c9c491cf27c94e2653180910126023ca4751f38e5a14042c58379117213fc1d7921309be1d6c35686b328821ea435891f327364e2279ec41f07060e8479e539b9cfa07d43929456a7131d6c26f837908e20ebc45c92130e5a14042c586ad0d66510427f87a927a21ac48f98073271243ac20281d107c60364357835b09664ee4184886ca7131ac435986ad24261d6ca2b93870d5e4e2452e8d7514a94e2600893c7043a09049cd95010c0a39f49c494ff2a0218ec39294a919e650140118d750e42512c8558add180a1fd474d811718c554065e78b1f17a23f245ac54ff977a2c745df8fc916ad4e265cc9389086e2d9aa2bcc0324eb4de447851f387961ed48e7927514c629cc4fe89f7005e26fc4ea8a5514ee1bfca07863b0c0a1c94348861d03fa253c0318d9b115e276c8f985e91add51061bc83af0d661cb490987af0d62389c10286af278e08d4a2053f9977a18ec5e753c7a78e00429ddc84b268d4c0e3e7949f10d50ebe396842286f30de445883ae9e8302647a04e278122024c0479440877f091c1bd43af8e5a0efc1bc84ff0f4a1eac3ca93f927624fe41bc872d09fe1e543d2850100e6108c6af83bf08e2137c3ad83af1c4e42249818b349c4f0ea4a2b43afa7f20de439684ff0f2a1eac3d2855f0a0201cc21193d11abe0efc23888c90eb60ebc9dd8e2728090ebe1d79457a8ae0df29fcc8b506f14cee9fc8bc6a6072d245a28fd11665389e7138b4516262cdc5438b329c4f2c5c5bd8b8516fe2db45be882b26052326a4f94bf1c4d0ebe46483af03a5) (ReplayFast.packedGroup 6 0x1c416a82d10d561584981872d0a061e6434184df117250922b0d20100e23cfc42488b71172130428180db0abe15843d4813b04960e0c7ab51d598461b1c1528a4511e253428c0d4390505242e48584c1230224028d1c8b52761445645a9114a24b1afc3618012a22b39e49f650bf8ba621a2849c6af0d66004a7f1d3f317293dee5ae868716ad3cf679e8bee850703741414f4f87c60bf425e44fda50613f403b44d9866613021abc6390c7a2bea17dc7df24690a0e17d84d9002e137c1ab82830d0241b41d78a2d11da1cb445c93d326a2240c3c893949e930e3c5ab4f45973e195c5dc437987be0de2784c6b30d5a3c2494a8b4b169e538c398428385f613641d782831e8a1b043ad872d290136ae5ab8dab15f93d1614186b10d8a46b417d84d920da004c36083af06ae005c3408f4f02c601cc26384df0eb6339439685030f221ea473e92a9280a008c6bd8b8315422ba460e8bc5165e2fd45eb94eb03fa07e43428d9b12620d2c8c74d7b9aea3a2ca0448c7a17e2de2141c2fb09b21a041ab83af28de41b4238872d118e0a0c26f935726be1d6c7a688d311ea3a2c7a194488507005c7a7817500e228b400c84df050608549df8e791ea60e741ad42838eb635ec49282829af71abc009832f09760e94a3c48c789be11c417d835709b241b41d78681002e28b47a781750e5a127c03884d70eb63d143c993871e9224a4463809910aa46b46bd4f498d5e004c42a90671e913d1626f875b28b64e4a743c3f31739127e3ad8f09093e3a1c3c887a912420e74a264e87893e1d6c7438793270e514c7a44f0992461abc260833300253a1e3ad87b1067612ec1d294609cf32d24733cddf168d0f7e9ee88f086af0bec26c835711721cb41d7906d08e2137c1ef86c500264bf49a843df85f613641ab872d11720ebc26f83df26a1389e69c87588f4f0c14184875887bf0bec3d3807509b20d5c39693d1075e41b426b801908e20f7c3c98e271cce21543ac82ff11c2228a733c40b11c2231a713c8ed110a468c3ac47a785f61364340815306ae1cb445c83af20da131c23884df0eb601dc28182b9082214d41f1829d002616cc35f86af18461e9c9b0904d277e389ca44873726ba52c468386050c4a14645a08fd31399389e6088bff182e1f6c71347a78f220f7e17d84d906ae22e41d7939486af0bec26c83af0eb60f7c360872d06ae520227cd4830f650d5e17d84d90d02054c1d783df0d821ac483686c5002646b439684d708e2137c6728859222a13e43c8879300a21d641828247267a501433883e3117a0d5c1f6813b28121e9c6db8c1c8f4f36dc5eb8bc516d2475458744f98e5a137c3ad8e7d18464aa40fa84f909ea1e9c719cbd7178a285630284aa8f4f50143d38c1118122ebc7438bc28f4f35d439844f980ee0a7419682e5237222f21efc2fb09b20ebc340815320da11c426f83df09f21cb43d38a1509ea1ecc45e92c10ab64efa50ac75b09be1cb473c801308e201dc14e88bd23720f8a3d3c72d1e121d6c26f81530e5a39e40098471118201dc27a87b3065e4e1c3d38e2b07622852715d02311e1389e6088f4317fd285678c84bc8f4f2494a56455b91ea156c6ef944089fb0a74a6244f987be0bec26c83af09be1d6c3d343df85f613641d7906d0d0211c426f875b09fa221444c84f90f0e389c1f683df1c56101450a4e2b8f0e22f250ac9290d5e004c18882471429389e27c87910f0e221426b801908e20f8c2818075293a0ac26f1cb67086e2e624ffcb911a762d7a3d0c84313e6428227cc899110a054c23884df0eb613e41ef872d28ca3dec8dc840509ea24a4a8486ad00261cc41888e27043a35d49b944f988e2137c3ad84f90f424e1c27c84df0eb651941f184f909be1d6c4ff84f50f62378c49486ad0e624d9c713cbf9174e2f3490b8bba9bc7248c0868d3f035649d49b38de29c3f19445d24de398262fbc9ea91ca93ff006426f8077053a004c35f86af280645623d0c4f91ef51cc65d58bbf180a2f449ea8e0489f3137c39884f709f2542403b8013053a4a5a27ec2fb09b20ebc340815320da135c23887a10f2627fc27e91b9081a10142d288c710aa35ee45182ff0eb1285650a9386986b30d41c5838f163128569e1936d173634ec5b448c780260cf43e644fd87c6231c17e84fc918f006446382b093ff1cb445e48c793fe004a3d0c2fb09b21a0483683af0e5a054c23887a1118e13d403b91b907c60a7416887cd0025231e23884df0eb61ec44638013066213f41f191b92726169470f49ff8f9a242616883e2918f137ca8448c1853a0f8a3e6c5c50ba6228a3d0c2fb09b20ebc3968f7a8ab72e5469d8b6289fb0a7418493cf00ed0ebe83694bf293e004a1bcd3fb26750bee27e88b106f21e841d78fe320da0fb427e82fb08e2156c3e686c50022231c396941b1182512c16f84ff0f56086a463c9091d091f3627e83af2836137c3ad87cd0f4f1cb43c4d4892725156e7f19213012629542ad86c114ee27fc3c493d88ab73f8c3d3855a8f430ebc27e837905f611c445884df1fc6484c83688c70d8a1b043d08e2b00211e863ad8a5d14aa29dc4ff801b0f1227dc3808e328f13297400d87dd01221d6c3c487a113fa219c4f78823120237ac89249ff8eb61e6c3d2878f121227dc5028de313f9231e7f1906d09be1d6c9c0855b12c2))) (q (q (ReplayFast.packedGroup 6 0x3de29e9cb7f18962d9274ace9523014f3e348868f1b354f1e78e841ea77f03e401d4e9591763a529cac0d706b54e4e384873c9d2b3a549c5d02511e13a568c088bb1d293fbe0478a6f01220e74a6c4e959d2a2d2a75ac93f13c24e4a74ace9527161fec3ce879f0eb64e5459a8fef168a2c4c75a88210fa24ec459c86a5167a2cec287838301be249a9d8c1f1228d3ad6479842b088a10c45588a1b16722cdc59e850f0c8a32d46968eb50e861c2406f821d1aa20e0407183a715e53fbe5a28b131f0e3dc47f78c7516654e569ca8b34a72f0e6457953958d5a07a29c9c5470a9216442f3538b91764e523e2c3f507ee0f3c3e28fa0a7132c5c1c78b509d2b1cac74a5381a5064b7a9b6c68126af1f2c1f4535191ea23c4a20882b27c5125e24b88f298a7101c6294de3924a1312632cde3183d1cbe9b38bb08aa3143c6bb87410c0a154237dc58724251ba63ce879f1d2a4d5c39788bb0dd211a423586c520911ba6141875b0d8a1b1c37d86e900224f1c74282a712c2243c1f5815308511ba636286c10a621b1c9c486e9121e3a14a0393508dd30fb435886c10d8a10a40398153030605fc1f586810562161c18280170dd20e0c06f8b3d0c7e37bc315936d17791ba679d86e918ca485e3989381168a18fc2a8936d242e367ca7d538987c60f94158815b0cfe3bc626e80908df71ac436086c50a621b1c03a91050bfa056c778867f09ba280415081f323460904a0a83e3043a0f0c79d86fb07da31949c0c731168a1c1c3a0936da5522cf446a850f26cf2e7c3438ba4a6c321641998310a6af3a5445d93571eae4d844878ed70d4a4d6a9b0cf571d0a1b149b08ed708ae19ec36383eb00220ac29b0c6c526b64f1474282b128854d6e33d83e4a6af1ac46bd535180262802954cbb10a1e2f5a90bc8d518162cbc5d88b690e0e1dba74ac8b71d294756232846300213a5674a91d5255252fc90b93bd03524b5299dd3bd035240e2954d1d51d2a52fc98186790b06485c9de81a9157e501c0088a18a42f52fc98185830cf215eca85950ea3ab47548c051fb8a3e13728eace95291146b67ab8c86a347101c4b0948e9d2b3a548c0c8bb169d3a5674a879d0f3e3d148fd82a5055a092c8c086b30d86488431f8e3307da3d1489e88d511e21a0c410950d268e15ec20485fd26ed460689e8f4523f60ab415280131c7e23c441093db0f9e4d1c215867f07ca0e0c2049504a073003c81c51598c0a38ea88ac38314d542769de8eb09eaf1a64a164f45a77a3a9e4278e029d2b3a543ce8bb30f3e305460f8c0d266e3a9c5ec8f09a02a35da753cc0d0eb62cc43838bc7183e4cdc41c8c21154a295c57683cb0d5a2fdc74f8fb90d0e235446886db0fce452c0d8926e89b3114c26c4e9591764df2735cc091e36304270fc7e718b10c9e73d899b064d35ee03a8e6a990f3d143268e1e98fb0f941f48307056128d686e807692170fe484e48eb82b631323cdc7f311a11e565de940f179d1e261d0837a8e5b3a9c80946e980a252ea372cb8119ce2e622b0cbb90bc22e7a24fc49f17a1157e81c8011286a4af22a8cb1d044e2d5a24fcc11281e2efa238cd9714b910f65d5865717dd0de63ef8b9085070de4141867b0b5611c421e849f0d5a1b0435f86c30ac2157c2a887ab0f2a18cc71f91a30dca1b9c52246e598fa1aaa2b0c2830b561cb428143e7a5060f9a24fc3791162127c23883790d6210f4141867b0b561a0c26f875b0d5601c40c081870e5a140c3d5879512160f9474a449f86f222c421e8379050616ac238872d093e3d0428085030d5600643d5879500e250c41588a352229127e396843d06f20a0c33c85ab09be1d6c6af90930a06527c3ca8788887b0de414185ab0f361e9428143df96ee339c5c743798ac210f43608471050619ec1bc8a452302449437383df09ae137c396948b277e3d4c478882120cd10f614183790d36308c1ef85610d06137c3ad872d20990f7e2b086e508e20a0c33d8379148a460424f91250dce0cb434d86a109ae16ac341875b0e5a140c2af87910f521ba421e83df183d10f673e84df087a220e45c937c887b2fdc5e39337173a18644718609162230fc21e46e99232292426084bd1eda04c431946e78822321a24fc6e505060de434d8a450cf616ac3418471093d1b9614183790d3629148c086c50d8e240c8d6801310b2220a24fcc2309be1cb428187a9220a22e4a1143798ac20a0c34184df06f21cb49cb4379850616ac1bc86ab030e06042b091810cf611c426f875b0dca1b04361872d0a064e1c3c883e5093e516a372c2830b560de435581870ac2460433d868308e2137c3ad86e50d8a1b1c8d6801319ca1cb42818791282250141f28d7a8dcb308c26f94d10dca140c3c891588dcb137c27b878729b50de62b082830d06137c3ad86ad06f21b949b088eb281e4d6a372c4df05061a0c3568379282216ac34e80770dd21b9c8c090930ac211c427b93e91eae53d4a138ce729e60cac94a84c086f30a0c2d5869d00ee1b9437391812126158426f875b065a228c41083790d6251fa1bcd18121260a0c37386e50b561a7403b832d114621542b086b10d5a1ba423884f71eae3c241bc4f57850616ac34e80770cf611c48824561a302006400b82830cf216ac23884df1882316ca5f949f1042424c89280130d8e069c0ce91d52402) (ReplayFast.packedGroup 6 0x2fb4a50864d1d3e363c47888f520021fcca25c7f505f25132440c92328961f64448888111ea234c7348d7ca897248c2fd86b30d5e23c455f8821288d47261678b7b11ea10ac93491b9168918b674a89bd0f6218b43fe828329ea512c8e49460a9d74a043fe88ed110a49a489e8f3f213a06a47268583280e27daa30c8f50856518452488b924d207a45bc5461885643d4a2451c98ffa0a0ca7a869b122e17ec47686b30d5e29248e4884f24ee424c00889f6a8971ff414194f50a6a21bc3ad944b28c22c74591864d29d55406007903aa9d72c8c5568a65142e1bfc4788d2d11ea210421594eb0d0a1a2445c944d03d20ae458b8077082649a2a30d44b0ffa0a0c3ad9460a9ab16dc39e5461a9ea1ff4a3094d51712246452488b911da07a45228b71054a237c33e83e8a9ab0b3c5b888f5085643d2a30d4f50a6a51849c086ff11e22104a1394d4a8c31bfc4788841197a509c9c09460a9eb1ff42bd85f70d3e16c2a6ac8f5085634b437f87fd10de535432694eb0d0622e459b92dd92324b72a75c6db0db2477c73d89dd0bca13bc2ca8720a9ab2e3c52488b924d25352a30c8f5085634b43fe8535059e10ec61c946129d653ce2bd85f70b6153ae45c8b3521eb49a494890f4a8c3193473d8941072a1a0c52286db11c60ae42418047019607e4135544b8ffa1d6c34d89170bf622e447694bb0d661abc52491c91042213c93b8d9111ee49548498011207610ac113930514d5472645187d105fa0b6c19e462d9d2a26f43d8853510de18b451f8ad5151a2eec60091c917d64d943268e9f1b1e23544788d2d0db20b344208595289947262fd94bb23922e4449185fb29762a3456a8a3f11e234b447a8821108228d434e81cf0d5a43ac5e686350c0a112c39c8624a3930b3c5bc88f5085649a48dc8b428c5b3a543d8853510de1d6c3168a1714ca2ab458e8b2f23922c8c3268e9f234a363c08b8d2d0fea51328e4cb1d0dfe47245568a65142e23c441f884111ea1ab42258b1ea3932c745568a65142e43a6478883f10824244a6d88f48c5b43a49c091c921d226f43168bc5171223c4410934514fa28bc5dc88f1107e469456f88f5278e2dc4215946116754f1e7e58fa0a7531b7c758c9dd0bc918b68e490e90dfe3a544de87b10eb623c4410883f108232f4a1388f50896512c9a288f508561bfc70b875b29d62f5c35f86c31b9e18b49d492831d6118b636186bf1b9e0ccc215929528c2513c1ce93c71f62336425e804d0c5a225c2b2534580e64d12a75c8f508561bfca138cbd234a2b7ca218b4128c2538e5bb94819f423e9e3488fa6a8971bfc65e942717362e3c8d29442a39343a437f8e95137a1ec429a886f0eb632f4a138225270247245e28bb92122469469688f50876310c73d89dd28954e06a589377958a193456851c988f624a44789481104201d43ff857b0bee46369bb88a305fa1f4a874c6ff1d2a26f43d885fb297646341c28395071e0e6487486ad0d661abc8e49381157943a65c48b3b15fa43a4491929503a243ac26283391ead47268e49381924617ec47888f5104210ac51a869d039e43ac261866b0666403a8e4ca7517162aec31d860519e60b9c6f788af11ea06544ad80b912de03c28c6c9bd1d2a1ec42fd94bb0dfe1d6c65e9427044a1ab435986af239246344788d2d11ea538c4108bc51712469456f8923146a058c7d08c6116e2310c0a9844927022d5a51ac9591469518694a94611899538e11286ff284e32f44788d2d11ea2084215844b17164af449183331cd2130494a8b3ca393027c0518ac5159209a431d8605239223c28c6c2cf044a1bfca138cbd29022f145b891a515be34b447888f5104210ac21d8c4318c2058c4ac8077054a4634882548188f623d4a718adf290151861f1815328c1538e23d82250dfe509c65e8d2d11ea536ca40d4811699536e8d2943ea9a306e432d89d90dc2164493054c591722ac2176d2911489099680388f305da0bd41324db983f21c7c30f861902de36e2a5dc7ff0506516a3cacbbd09de1a3c3ca549d8bca1b829e3c39d0a46147c96893c6a91f1a34a45c3fb11a90896112884124a95206215941f28ff46e49345479978a13bca0894658b361c82a30c2a500ed516e3ff857b28a71a642d8466987f619a446a51a58fe646949305427806e00d43a052338af616c218dc31b24654df62cc88d0937b3a543ad937d284e26f2a26c06318c2278462185e523be1b7a70bc75b09be385c141544b98c2179434681b70db926f65948c0517f639f445c89bc80cf31840338ff3188551161698068937b2efc60988f511e221046968a47152a2b7456f9435287e510c5f78add152a291c69688f511e2210456f9435287e1ab45e8844b9be218ec8c78605032a02e43128363010e356c4de83490895510e3268d8f0d0e3a7c8279441a4de2352a1fc50722bd50e6348917311a950d627787f30e41509e9be8e950eb63c6c5938bf9284e290c5488ad9244635d46c98db703fa165ca18c173285b24f44db8d9b11e223d441d91a71f4210ec1fe54279172302aa12c8b9165d508e1ce837aa837102c4765415939213c2a04c45107c54fee5928c8916bd4fce06f8122a7db147c01f52eda5da2bf432e8b9ea7d34b441be53e396de19445b84af1872a0e5c57853dd96f620d45be53db8d5a2fca9cac385272a)) (q (ReplayFast.packedGroup 6 0x2f0a1eec7fd050623ac531857b2466484c44b888707ba4bc2531c7fd250249a489e933a935329143508a7f17aa0b3c53145db887a18b43d48e950bb62fe45d389a916f22eec32882cf19fe23d47028b9116be10ac6b18bcc93531ff414188eb29d601cc03a9233110e4d1a475ca450cf2237a2edcf1d0bb643d45bd87fd1951176e3d490f50eb63c748af88f110424d143fe85db16e20b3c96e8b888bb71ff445c87b5297e321c4788841104252c469688f50dfe509c466886f11d617f40c58c4312ca26a45a085db29be0cec9f5515fa1ea3c743fe891729761ab435786b311da292447a94bd1e8e457c215823b0781457ea1f895716e60b3c5c550f591e223d4410842b21ea4a44a86511ba50223b278eca450cf223c44108a8e99530b3c4788b931042246419d88ed27d61f3c2ce8a4891d717f464388f5085623c442088211a5a52c437f9427197a23344378ca9059e33fc333896513522d042ed88eb170d32a66438b6f23d2362c6ed833105964faca588b7716e22db4654900d22bd39ae45c8b428ff322e459e45db997a1bfc6ed8d8b05963f4c37f84ed1b16186430f87f90c12017c2ed89d90a96047406748eb96aa29241d2919c887b23ac735875b1d2a18b43d488eb087a446c9c88e7d1e3a2b645488a43175230146df952b1b2650c46db4f1d9e3a34b493a86450a1e255c06f8c73197a52045718d1911ea423c641821d08562d8c1c0839f1b4550b60b684e2a4eb3c6c5e84f1d9e362eaa21ec8eb0c5a1ea474a92750eb63a5435694e31cfa10f456c8a9114862ea46028bed0cae3a7c6df952b285a36da21ec75b1d2a1ab4a718e7d11e223d46968835108210ac56e8a95148e2eac5f7843d2a56428473d844908762d8c5ca8d63874a3c746b186e30476449401e552b8fea1c8c16488d2a9c74f044784a639732200447888f519fe20842158b671fea0e9478e8a630b0631aa9e3c8f111ea0b3c67f882108562e649e38b66a133426459a5481814a027c564850f0a9150fe3d48b6f11e223d467f88210856537c9e38b5491d73a54316948118122ffc4758b4aa78f0e9419d87a92976248c26184bd039e07240e88077146a013c16f85f3050e08ec04548eb983a2f0c4758bc30dfe2e043ad8d2d286a54a45728a9d149e23d4167842b278e2e64a718bf291d730743ad87a9175e1bfc69684ed193e50d439082cb0fb22b9454e8a4f11e223d44108841085650fc97888eb1731520674a94811179544e6df88a909d152063da8e950c5a1ea4437952b29022a845748c0b18022ec45e2951317061bfc6968ddb059623d4215941f0cce538c4d48bf519521fe2a40d52b1d2a18b43d4952f29022b645488a4317522ef45bd86512a5223c447a842b05f2533c22294e329422fb48a588d4aa5f1ea451f8ad5151a2e9c5dd8b7911ea0b3c215944929c62fac6549442a9c752eca985481aa5618b43d4875b0dfe54bc6969481190e469465e8117284e23d4a5894e317722dc4a96d529278d538e47a91a50dfe362c3fa94db2886538aa40d52f2a5618b43d4875b2976520403b81631a5a23c447a8841085654c4a968b71059e2e22a96c6ff0ca213b46ed8023234a362c87294270fea3e84a995481857234b447888f5108210aca969533059e2e2453a8abd144e4694a40553396e2288c5388ab929b62db2a96c3372a5954be37f952b0c5a1ea43ad8b6f2a5e52ec16788f5170e10aca98c33b0762248c94a84bca97717e4a5d552f973e2b0453c8a2b0e5e2e946739435288554b61d88415124612f2a95c62d26da23c447a882108565434a3f479b8d161e6a9b6c80126d954a63fa9076aa4f250c4ef804523ad549689e952500214b0e00c92c2aa4b213c72655239246328a6f9c58309ba37cc635420384060a8c172552187760744262551f8b062a3aa8ecb7b2a37339c5c9551996de339c5c3551793d2023c0498039007a339c14383b115755456600951398162ec45e284ed24c154462bd91ceaa1f29cc3438a66aa1b01cc9a35341a68201daa2ecf450021516e2fc945aa6db103419b82a5231b0834172462da31a18b4a85518d8c5a39ac316936d183a4634448888d0fb22564a2e8bf31b1e2f0aa2ecb81246a2e640e78b4b1702105c6e0945ca6db18b4735862d231a20044ac87ff183a1f645e1950d02a63d5c5a591b926d954366c78bf28dbb1b6463085b713be1b728c6c62d231a542e45c8b4aa31b18b4735862d231a2d2a978cc6f25e2298aa84d1cf1e2254162bd9282a9eb10e4a1f4dd780c631844f08dd6a89720fc28a873c9baf310c2f28dd6a88f3d94278518d8c5a307474a8bff18122cb43d8875b17864634a23944b170234b456f86ff17e650d45728a9d149e4f1c47a544d843a0deaa25c405289a51fc62683e30af6512c0ac82ab227a004aa26d13d08a6115481c54478bf6248c35986af2072213ca23518d973246341678b80a31b513469b947f00ea15ec2fb8d3912524632a30c46508c640e236ecc430bca06c436e544d8bf652eca3f86af2675512e8e7815b14c54f2e15193ca937b4a0c93448818142028c249462d937a3a543d8862d17f222048e4c8b9168922065de8a4315222b6429a886f181622042c587ff0af617dc14185b129761a0c5f6864d1d3e363c47888f52002512a440cc0b177a290c5488ad90a6a21bc8e48b931102) (ReplayFast.packedGroup 6 0x316c45c944329bf1b1ca92544381ae01c415794b301221b040628c2301be03e4a1d937b1bde2ef45c494f716e14deea7d8b8b19ce2dca44bc3dd12021b047ac8897288538f65338c5b07ba38f4688d3bb1172212c7fa820d066e44f43e794850b06344452a950f2a2d38f61ee884b050642343d894f300ee3fd45338c5b117244f43e794850b0629bc688c6c7001d29de30290ab26ca528434394d315a24dea537ca5513d229bca878ce694cf423462d83dd1172212ca6f807302c601c4207815328fe4d046368d11085611ac3e782ad280e16042c18a5514e6299c4fe802f137e275453789f714d6543c32686c1071629dc2af860509de139c8898cab129e35bc71e54df87ba212c9dd82a52685536e4878ca306b612fc10a84612a4952f655d88e321ed527607d803aa88719cc2b2533b96a62db48308b18a11b0f7442586790f9d42267cd8a7b15be32ac8464c5b8d620f72225c2a52112316c52f43dd87ba112c5a75333831e06f24d5c9ab134528f640586a1147a2452912c65b0caa2ee2844c2a524493d2e18281f104a10f7622583dd16893a5678d8bbe87bb334422583dd169124560a989151e95385e33583b701ae0734760444b9172112c74a83dd1c2e2fdc60d8c0318421fa46c78bc6a09718ec5ec4e178896308474a8c03181a0f7460d8cf70eb6422436a87e90dfe2a9452b8aed209611ec46988d1059205cc2cb8e17207d412e22586ad18423a546018c0d07ba306c67b86ff0fd2295c57687af04a61d6c5ce8bc7202a50d44698507115e0fe44a781e1130607fa68fc42b1a3d385e46988d105921a448c2933b1b35112e74a844b07ba412a225ce9507ba4f5c70b844b266550fe6688c0aa6ff33445a25333a66633447fe533398322fc423d8c071532292c57091a528862f0297accd117e1112e1ee8e950896412a3cacbbb0caa2c12225c44b168a3a541ee87af1c2e112c3d693d71816301c3f486ad179e1d6c46888d311e223d40b9883310624bd45838bcf14862a4456c8bbd0f2a37c40ca80e31a12310c80f952aa5eb0ec40e8866b00962ef486b8140a493178c9244f058c2e1c8211ac23525e9282650482868897385c1ee93d708f61d6c08b88f51a5a1ab47828cd11532292c57086ff08962362921c2ad03e5412e5fe8cd117f13c2634588d09c2f3a541ee93d71c2e3c247fecc0717f2302c5de94a11c493c26825875b1e0a334454c8d2d1e11385e36a83dd1d2a4f5c3d685350eb61ab47fe8c0717f2302c70b8b929ffb3ff4825ccd117f93ff637f8f0511b2509ca258f09997a1bfc47888f51ffa20ac4208ae1183254aca6d4e178fd22ef45218ad9179e181431d8cf311a6429c43f847d11e936e657b8af919ce2c3a46cccd117a51bb62058453295a0f921eec3dd169e22e474a83dd1806303437f8c1f18421bb43d48bb311b22fdc6dc8bc70cae1a1c2768ddb11aa187c0fa83ed018e4ccc5a74db987ba3a5437688d91b7230326f9c8a320961f4a6dcc75b18061ea45d98c210dfe36fc5ce8c1f17ee195c6108a5715da2f1c343900d09da238c889894f26fe187c4b38ca98c12033a46cc6ed07ba1ea45d98c0d0d5a2f6460f86451e111bb61ee8c211d2a307c3d88b310dda2e1465488d917ee2e145e386871b72235246ccc030eb61ab435786b30bf64b54a4e8bd9181a2a9452b8aed178e4cdc80a86ff115e2b7ca1a926106964dec27388d907ee00a2654c3dd0dda2e146108e950f6214d46018c0d183e21bc3ad8b9d07e6235446987f5287e1ab45ec8b85181a2a9452b8aed178e4cdc80a937a8ddb0f745988c2119521bb45fb8e9507ba300c60686ff183e1d6c5e393370d0e385c6c986db182a2d3c20292212486054c0ad89591be6549452f5243880a488423d92df07ca2dac2158453071e089c96a836f0d7e063c9218bd88ddb32a41ee8e950f621abc35989230bf64b5419986ed169d527619987d91eaa213c9dc46ed8d5e1acc96a84531806303437f875b080a3d3c376839d0a0a38a2654ce950f6214d41ee8b311842300c6068c1f10de1d6c5ce8adf195250fe5fb86ff14ae2bb45e39337286a1a1c80686d918c2277c2f285b929a932a65ce8c210d5e1acc96a86ad17b22cc460f875b178e4cdc80a8df10c4a144ca1f94bb169e46e4654543f98061bfca1a8aa514ae2bb47aa8507115e02e40144ca9a9760aac1f493410cfe054c6545431a636366a9bdc6ff115e0d241a594350d22366c4e9933b126235d42f44db997ee2f1c3ad8c1f1f96300c60686ff286a295c57683f51b36272c468864d154a1ec459885351b724dec273931b04420d2484b8d1922ae16fc3028516a6373f3c98d8930a78f1ffca88534585921a448c2533b89ce183c457834b069224c2978cd9b18c239ec4ef81b129390a861508209252d051e1e983d7085e051a96ec2a507d148ce17e88a29fe306a47f8515f9e96054c87ac30707c93e16199884f1cd11bb626086ed03a2013470b85649e3b18145ab4815902a106c4764d63802643da654c959109e3e12531d28308a613024d4c01501b110f61d8820d050d0f761ee8883087923ae78d8bfa910f22e46d1462d8ca2176e27690e487bb10f431687a90bb630245d783dd1702221c1ee8b810ffa0b3c67f88f5278e2e645b3842b12320cec1d288c311da1f3426186d11f6210747b648879352)))) (q (q (q (ReplayFast.packedGroup 6 0x395242bc46710ae496a72ac0ef1ab50a061ee8067052a1b1c3628e852091019e14a83cb005a39f443783dd0eb6240c48686c50d8e1b0447e8c2327020a0429a87a914ce39545298aa1181630045cd8bc517ea2f5ca3c8b2f201a18146f78395107232ac7c98c6129ca019a7c9c7e3150539566118e3d147e2a345fc8b2517762e445f59405179a4d9441c86050a0e1b6446a88d11956164416692f09c7b364c6ba8db70fbe488c012859707da05cc16483e31b360a4c4e987bf23321f0a533ce7d17f630146098b9517de2efc5948bd1140250d430290891bb10a063ad8c231cfa1ec43988a41112e299c14094fa948329045d34a67912e36dc39794fb07da299c9e483e48b0f005c2c34df391022af262dc8970e5e53ec533828185022fd2533cd751b6e488c7bd8dbf004a13b40b982c9177a2b144a7850f1306448c3a04a019e7a304a44bcd93178a2ec42769410852b0f7414a88970f521b1436388b9166a2d145898b3720922a1c97e846d1665225e1ee8897052a1d6c36086c50d8e280445c86a5120129065fc8bbb1c0a2f3250acb7b16e62dbc9cc8d769403208442c8abf0022003c00992bd140a3e4c4fb429587ba1ac401688971cfa0f743ad889b00d2294c5508ae9181630045cd8b8317ea304c5e286c126f60a0430287a9115e32aca1d8b2f069220e414a86c50196062c6e789ef90b22456236890091371b046114897805a39f41ee875b120624343608c2300d24dec9c08a531542302c6008b9b17062fd46098bc50c0a51e48068281115e18943d483490696144c5978939052a253a210cb430fbe2d1a140cbc50c9a2852034c67729a64d9479e87df246a2e247258b8e805b0f744258069005a223414083dd0d8e1b14894904885ab0eec261428187ba00b416a895902a631b4034828086ab11a4637809085ab00b43fe87d900d22d3483e8b34830f53bc5a6402d87ba212c01687a9030e243c19d88a3042e1ac451a421780e601d49dd418786aa00b43d483dd1096061c10b8c5b0d8a24043639525084223b43e882d5235d1086522869f066e17f4451421787ba212c0c386c106aa00b43d4806918b6321c9bd888f0d8a1b1c1d7952529de1a0c0ec8a6f001e0cc44518df30bfa0a7c10b43af981638145e241d98b060eba0c3c3dd00d2240c45e402d80d20f743d8802d03b2212c48786c72a4a108496186c51202117c0c3455f8db22d02210c84b121e1b1ca9290dd0be2240422f8013030d076622683dc805b01a41ee884b03b20d54210802d0fa206a4a9291ae884301a445e435580d20f7436386c510961f441559048842f01cc9dd41d987ba212c03881d912061b1448086c7042e19e447682d51481085ea05904883b30f7435881d910963fd410b842106aa1b1448086c727e2004c0078a6e86ab0f740ec842110963fd410b9297053e0a0636286c7209107661ee884b1ca9061e0078a0080d30f7462d8897111a22444ac88010ffe1b0461181870d8e105c03487a90762328c25e817d08be0d6c10286c5001e004c1aa406983b2212c36382812472085403487d70b020044235c45f26c10a0620b86c70dae240436293950856117c007903b23d22afc830911883b3115ca3f418787ba22e462d884b112e22343608c230ffe20044ac87d9030e1ea4338846b0abe223ca8a88d307da076410286c512021b1c04694c283b3226c360937b120246bc363891501be0a040ec919b03110a061db8281027d24564ab8df11779226e06a946f0b0629ba447cbb10e5e54622afc801111a212c48086c50d8e19e43eb9289235d0a06140835a88d71ea40a9947f268231b4156846b0d821b149b1800f06ab4af455f8a731c0a28120c3c75b07ba22e462d884b112e223436087ff1002256444787d90f6214d42af8187122a006428089ef2876234c1f68355009a19cc533435581ae0d5444d49ef92021b149d9489b86b60e141d0889b28762404a69842b246a4cec5c9435583ea01a43eb858106aa1b046118901276619fca1d8189035627bc688c6db07bd27bea699365246a32745c949158d822454026867313de1404533c5650d8a14ca48ac91513df160c3eb91af1201061e425818700d219e43eb491581ae29bc0a880c501be03ec07c8c2326f650ec3138df1273248d45c441879172212c3418185030e0d6c44d83a11bf624043628db925f211bca5e489b91a250ea2afc7ff1002256445c840f02a651fc9a08c6d055a2454235886f0d061b14360936328062aec00792bd1b9e2afc87b86d914e627dc4f7855f1bb216443029088912f316c1ee884b14ce243c3639525112e1ea419d88a3113601cc51ac6c50bf9226e2268d10912f0f7462d8a67050642343d894f3252a226c51a804d089a01c4961884b112e1f4251ac0710766035c0e594da9137299c141908d0f6253cc94a83dd089a243c62d88b9109628d403b85d5113617c42aa8ff50d82308c71e8a93121e4a7436b89011ef210ac22f9419001e43dca8786d89c7b0ecc26284bd0356071422f8dcf0026003ca8786e121ed299e62d83dd1172212c5338e3d00e24b0c3e894430f52321ca6f90c394de0354a598a6f018a1b0406f937b1bde18ac8618bbca6f74dec5eb544387ba212c3e88a671c7a01c4961828318b6510ca6f804d0f6201c444bd1af112d510e71e807107ba212c3e88a672586) (ReplayFast.packedGroup 6 0x10bc7f9540b8142028c24a540583621b6a114c82f04521cfaa01c82d18854f2673e88ae9ac31f6c6b04dbd8c1a36f29ddc1f506b54ecea4f8a1d0fa94116a528b5717122bf41c48bb91712411457e4c77885a0d0c1c48c76a75b1a1c5a052f597da4bd45fb40d9a9fa4eb2060c0c102ee03629d8cce717394eb65bd951b18154da65a187db168d4d8e5a18b131d562cda9b0cbbf17a248fc5f7535b9c7e003c9d15341a6ca505a99dcb49264b33445a753078616094297ccc1910563082978cbfd1056300a94bc5af103d4a2ea4d8c02a43713b45d95217a75a2e128e3cbfd2337377c5fd519983da00f2863d0c7163d107e968841ea253430c4785123a8d22dc2890cda3169d43de9bc8c02a1872efc41a8bc6a11b18ec5e04987930e07fa844c45f08c240e281dcb790a822dfa80ecb9507162d8a7c9cbcf10462f4a4cbc5151c410ba6246848f05d206344cb4f518b2e519277dcb430dfe2d1275bc3a10215395604b809510cd38ce339928a9c0b1c1c7a84db395724612672c581153530be2898c82984f0d0c8e34a9f8fd248d213cd4d901fa09e253bca3f15aa2ff45bc8b9120ea2d7a537c19b034a050251ad41711a2235473287e907e62e5a4d5c9ab0645285673288d0911f003c008912113ed215e1d8820506b51dbe16491848e5f4e846d98b648dd30cd425d463f83320df22afc635203a519a2a8cb7f246a2e5a1d7cb83178a2f5c89d8b68842f4da460c402d87ba00b43ce821718122ebc36086b117aa18fc7028bc2842f00b43cf879d07ba1d6c10b88b70d8a1b1c36086b1185e157c1d787310dd2203c408815310ae154423483e507da46e490b45518022004c95e800f157e1544502455f8f3a1fec53b945d00264af487b800f157e29cc6f08a04875f22dc44686e8842f00b445b83dd0d6200b43ce86c1185e1b1c362879f0eb60ebc7198c2f042e1cc450a8281111e157c8468a6f0ede0b9c54f8c27146a1cba613c33311aa23441f687d9098212f467283b30bfa01cc0ea4a9f985e2f2c5198a8129f62e845ac8c2711aa234421f93068edf1dbc95e4a6f8856117c613876f801e2afc88c8a9f2075157e61787310ede157c36b872f29f628d62a894fc842f212c3fd8217146a1f44726932521ba3394157455f91a2157c82487d90baa33923b7c82110b253c495e800f157e00440098eb714090ebe1ee86b1005a1e74360879f0eb62234487888511fa0ebc3b7888f9176223a2a8c7070aa1223e447937b185e53bca7e8e0516751dbe6178c0b18262cbc5d88bd70e0e143c3a0876f0c5608741e08b68875f1ac43608c2f0d8e1b143e887cf1c9a0a4c9d8858314de003c14f888f26f628549dd83af218653bc9828f711df63dea6d0c68717792a7e3838a9e984f37fc58f838f16b1019e45d8b4c805b0f740168067184e39fc62dc46925f9309e01683dd00ce39fc53b8c1108d230746048bff0dfe2b943ad8e3c94ef3d144ac815318d90a867258c10819710341504067805a0f7403380cb25fa39fa065c02d01962ffa44dc7fd2779032e1ee80cb16ce1b0460486ff17aa2f0c3028db31701019e01683dd14ee243c44d83dd14ee00b4230845f00cd2a8e4ac913c94ef0f74358802d14cf2fcc5c08c1d17320fcc72c8bc2913739fc44bc8591201032e237846d00cf1b1481c402d87ba00b473e80670d82032c5fc8a6717f5032e1ee86b107ba019c4878a7708ae032c205935b1b422402065c06707ba29dc22b875b11361b040168e7d184e41f444b86c50d8e4e0471e8a531542302c5e28bf5165e373c3028def1f2620e442c8cab0dae2da41c780ef15460d140654897a0fa1ea40868897294238143974c278eb639f44378c0515ba291c5df8bd118262fbc50094cb0e6250d4302861b09da1ea46558b2915be1b6c90d86d894ef0f740338a7711721b14363904908be4bf253bc75b07ba019c44d86c1005a39f4613907d14ee2e0c5e28605115e0d0c5b48b4d1a461b5c36286c710b238fa53bc75b20fa1f7c9118d751b2636dc85d94d30b2e0fb416483f714ee2b1459d80631392316c3d88535288d316e487875b0f520cec1d88c5b08ba12f2613cadd152a291c5df8bd118262fbc50094cb16fa50d430288d109ce3f2c8ab87f5069250c2533c6b1179a2b5451f890f0eb6309c8448b7914ce2e9c3d48b250d8a1b1c72a885716bd395641c838f044e3952533cad5147e386c2878821106e1d0436b8a6716bd42263ad9089174e1ea459286c50d8e2d0c54f8b5f211b0e7422e94d910b21b5a54fc38f044e0d0c54f508995aa28fc70d850f104220dc3a090890dae2d7a844c343115e182c6418956a0c321648944a6792ae423c641406787ba1ac40334295978a18ec5eb428195b25204560406787ba0a54033828111721b040168e7d0eb6226c83087a914ce1b1436394b110ae422451f8a8d17f22c945dd8bcd16be4feca0288390c0a37bc41b8f651d1a03bc6b7895aa11352c484494b120fa294c5508c0b17362f145fa8b2f28f22da43028def201a20e47c98cab01de318a844c6c70d8a364c71e868308d24d8c9e294072a1d41f65da8bcb1c962f5a533d0610f5214d43ad83dd11360a04360802d10de22e4533506187ba226c3608a410eb600b41ee80670d821cc414a82811cfa1b1436388571172316a72ac7410c463a343138345068e)) (q (ReplayFast.packedGroup 6 0x2f3c5f68c0717f217843ed8e0b20e242dc43f86df1ea2209cae1c1b10631374e03a8dd31de31b1436393c508d243d40ad83e507c619fc77882b0ab830cdc14882e111414f1600882a7278a0f8aadfca4315b22e4c83a8c0a92272ebc5ea8c11182e244c6044f3f90b63cfc2c1852f15a60234182806b111a1f4279fd58f1e7e0c1c03544f989f23642adec77d174d56ee3b98bfeab7330643b88c0084df0cd425d826f05c956de60c8b2f1bd62e6aadacdb716f956ce4879142856b005c26d874b0d020c440ae8071056956c643291549eff2d2c7bf95b09c1b2ebc5ea8bf31c1a305aad8cc1917ea382c5d855af8d8a1b1c5574c47988e004aad2cb412b4a2d229efd3df1b21395e0e28e56885355d4abb83eb07c6054c2148dd30bfa2282ad6cc1117fe1f7c60e55ab8eee1de458d55a9847a4c42ad3cbff174e2fac98b8b24ab4b371c59c55a398222fbc7058baaab432ffc5d38e0b17d5567e2908562ab271b143639592ab3b11b4a2c559b95660e0aaccc6c50d8e004aacbc7e916bd565642f9154ab2714bc6c855919b6a3aba897cb7316e24e645a8912f15ed5556aaa8b88ab1f217c3eb558d8032004429788651ed1558600893c510ca5582ac5c865012214843a755898a521d3a76bc2470ea51bee6e98ed70df5561e1828d32a20b025488255859aca0042ac1c2d1056156065cd843716d155feaba8d32aafb173c2e9874eaac7558c5df557b97a64e8431255798cfe0faa882d10507d555de18182ff0ea155d618283090ea1555e9af88d32aad5596ab28bc086af0d5c6f24dab9b562ed2ab9c2a510021f42ab3d2232acd55c65d68825175555be7fd8c029da71d344504dd380e63b4a2e4c5cd0b92374aab6cd91011a323c3a8556b861e21a2656c825195955a601e803f0ea9558e5f79563181d311e2948c46aacf3ffc5d55565904a2efaab1cbab1c862feaab0c751048607c4a839262aabf2eec6cf8bcc9b231d546c8874eaabb17342e4874e8ba31d442e88754a64f4c9c4ac87d2aab7306c72d8c02aab31c1c3df55579842300460c8b9b165e433c609555597162d4c8988af8a71b0a4c18843799eea4e3421b8378aaa70cf416882db07c555464608076aa9f073c0c44f1d9e3a2d62aa6c8d9179d552e5838cd1161551f65b5947d16c1552660d87e918054cee99d8b44aa1b0ccc22c950caa8f01cc038881ea187430c5de5545948e2a5456e8c62aa8728fc5468ad518c555060348b4caa5f0cc46dcc23b051d34463438db9037234428dbcc0b18021bfca9750f5a1ea0fa2892c583224a213c8db553f914e2274181833caa7b2e3c69d8b5caa77041c71f553991aa234ca9bca010fbe4d92a9ac331051d54ce4f085e4aa5f1d8464f551b860a0c2c1f155198ad615a42d28600a99b0dac7d494ccaa2f2fac5f88ba515b62fba70ac4631c2954563ed8eaaa6d34da45a4421b85be086a214c2e3085135060808d40aa2316b428148e591ca4a042bd9212aa1b130c25e817f03a953de4fd8842a9e73bcc97a863729fa3762a78c5810d0153be2738d6ea9d732ac2b754338ed250caa6fc34712714f1e9c28c02a6870ab4a6f9343109a00440ac83e9278e46e2a72c0d301ee0312a6fc84f05564d0a779cef31779322e40f9297191547168dc807702a631f252fd21314bd1d9e3b391c4a9b73d9428c4e73811638fc7399118a20b441415853938a264e4a636cc6d0dbd53660d886de98db23dc241887c86ab0d540ad8c6c86ab218415583550b061f5a65ac75d0dfe32d439e8fe50a2613c2a65cd7b252d530e47a88f10856208463754bd978e2fdc6108f551b1d44a68948bbca977131418084bea7eb03bc9fa4f858666213c7c284c5252a52ec799547992b24ee2844c0dd2112307c5c08b4b11762f0c6118c0917fe51e4a59c8b9183951e65ea86051a5a2fcc54e8ae5149e23d47c7952ca11351e406e8b4b117622e45ff8bc32966225e48786c51cfe422444b54b3983a2fcc8c48c16a8f303745c0947917855206148828d05fe0942a3ccb9917e62d2ca34c8b91a5e3072a32cc8318b94d5691a935511a1352e65687e10add24761d592f69137226c97e47a5923a1e942fd8d4aa8bb2294744ce89113d37d622f8df4a8872c446f68b6aa877003c009943a9ac3208c6b04a05801e004c0088a04a877004453954318b521802a0cc8cd00d1505e19a820f1b610ef633585fb0779349e2fb8d2680531d8c0145193a13e464a867c7db219d09e695c827884c7246c131406f88da01ba95ac65d25694e563c18e48a3ef103c8fb534d86d603bc076934c9dbb42ec76e425b8ec6096a827cf9b209d375e7cd8dd6a2973e6c8a54029a17600a28d0c6412341429e05290a6a0a719748295237926648da2adc8ef0ab53ace85d8eb28ddb0cbc3764279876e09e2131c8b904c5107e1ce841e9b67288c6d9432781460c9a7a7c4531e9d01be432806e9cd31bcc7344c67855a319a997c75f022d4b5e31b85de84531c2c114488f8026223a7c2c6f31f0908963b18224a5374e547c34fef81263fba41cc7071071458e1d0929a9d771dc49974d01848e34021aac86106a910f619a843c9a8719946a14815848e3aea396c3cb0e59163648c88148aff02642bf44cb8b1a132a47fc8ff25ad065e0cb9162a2cb0b8c8b2541198c2366c6218229126136c61dd8db09fe7) (ReplayFast.packedGroup 6 0x1c0ae88bb178630445f98bff1c9652ca003c15d1176001a463d4fb1b2e2f5a2ddcded01de03b46218965133e033c30e95dd09e50bae6558c2f18b903ae30688ad0716573c9a640078d8203ac6118c292702001c5e78a33176a2f2c5e88bd31f262e2c5e6935d1ac2403471090b71fca1f6c27385d910f6145c18f92e4800f03ac61486c118464e0473e815d05ce1b1417585bb0c0a33a46cf8df12156141406f8007181e2fbc5ca8c0517f640346558f8f0f822d8c236837d25720e843d78673009a54623e0c51301de03b4a088d5b0fda1d5e0fd8722800f03ac614815d0b76001c5f88bfd1c9622e460c400781d630a43608c230b7637c406f8d9f19d218149c0800717f232ac2898c5d19060874aef8b5e800f03ac61486c1184605742dd8df101be367c2828ce90c0a0b9c17593811cfa1f843ed8c7109be139c3e0800708da0df497d83a10f5e19cc0268568800f42ac3ab88af06960d0c1a4800716c2276ca758e048eaf2dec3ab8b508f8303ac73e8c290d82057461186c70d8a11a471e88b901be302c5168757995651922ddcbb9177e2e245e08bbd17761f6c2a08c711046317465a8deb10f61a9c4e4831f130d0bae9c095171fc62904ae28731197a44cc3028d9f1be240343f08cab26ea144c3ed882318ba37ac43d86a719060c7c17544f18f1a56c2075c0eb02ba30dc5c08bc3173251a45f940eb82ba1b0461180eb09e22f4c3b888bb179913c627885bb0eae22ec5fe475790ca1ddc3bc8bad1aae2caa2ddc75b0efe1dc445d88650ead13c65e087711e3d03ae0ae8c370d8203ac9c08bbf148e303c5e88b9516fa37c406f959d203a2d8c91888b9182503ae3608c2302ba30dc43280eb17822f4c5cb8b7f1b3e37c428280df2b3a2d94a55838b0686343c1b440eb82ba30dc36080eb11724dea075c15d186e13c43608c2327020b9c36386c50c0a33a46cf8df12156141406f959d01d62d4c5b6834301de03b445787010e1a1c3c6c88b91126a1e2c621850b170d03ae0ae8c3709e21b0461193810d8e1b1445d80ea89f317842858dc72b861b7a075cdf101be56746cf85050c0a42ac67488650b76403407584f90aaa1a5c5928b5f072a0d0c463918f06d2087486046978e02150463887e1115e139c1a583430056567458a40eb85ce2de481d87db15b631c43f08b6f09ce155458b802b1ce207f40758f7c8b772fac5bb8701115e0d0cace8b5c89e31b04611938117722ed45c48b711e3e29f451787370fb631c491a95dd1eca1a5c27889c1139216ec7068e3108da2d5a2ddc9cb0c4e18ac6de8519052e209c2dd87c09c6329f451780df1c1a51645ab4e0d87160d0c21680ed06d21a9c00346979c1641c46e38697063e40f261bc86508d2240445c892e82bb2d2c3608b3d02ba30dc0ae86c11676308c6748d9f1be24e0406f8b471c622d149c98ceb0a2a087464195df166528b6497925b16d1238606f8bed296a1454289821d19060e0c5ae46e787062d5a15ac313271905765a582b510ca057436086c70d8a1b9c883808d250a22dc4974757a2aa2c92373cb3b168e2d0c59e8ef50e0237c445780df2b3a3dc215ac86508d2240449788b7169611a40ae86c70d8a0ad43ad8a2c856b2d243608c2308d22194480892f02ba1b9c15a8b468aab1e643ab42b58d822cec23488650d8e1b1415a95612b1634cc18287530a0a15546cf935c8aab183caeb42b5a69e11a4432890109be11a447082b5118215547784d578c0a1e6411e8ee90c4928b6ab08913aafe562a373c86508d2240449786c11846413426f8b410db2175415ac6e711ba57e20aec6c1274e1b040ae8683056a22dc7bf42b59c1a0ad43ad95b11aad0ad6611904d2a2e1b647d582b5148a56845168701122529165d685372af528b63ed95a09227244c7058b3892272eb46c58bfc856b15845e0415da6b2244c52282b511fa22dc36286c10d8e13e429784db002e1a040ae8a2d1d4623b2522c8b70d8256c402886c710ca244c3388c230ea2564c3a7821d048e005c2828f7102220f0c9d18b49168e3d6c79a42b5916e1b1436086c72b1a21944898c230f6608f43ac85050a5e0ad45228f5baac62d0c3ed957a948b1d6c18995a492271b044898865274d244e2348901125e1b9c81889128dcf291433d86e6922724bcafb86c1125e3d6c2348c230cfe237445b95f3122630a42d884df26ba3f8c3988a412b8a44cc6388a7f175940c6aea8469120224bcaba88e107c53cd679a8dab2aaa40c4ad355d588d2575423489011eb657c414195f9abe616c433f95f791c243d2899cbb517822e7c8998bbcabeb2fb45dc8ba514fe2f2aa8bd517177157ce940915eabe311a446e8900abdf1e4401654b988da52e2af6c3ab009654baaf5c3c3027957a63bc8b2aabcf2cbc3f48b2aabcb300468e8c0a985b30b45a552fb88da4bea3ddc7bb15e53b3e1dd8ece918311a446055e39dde2da2af0c1af1ef9577e2368382a6a74d7c4689352abbb165c2c886d8abb7304c3808c00abb3148426e55d78c4a2cf2aa8cb490ee22d0a8afd15f2aa157564978900aba71e641444d1b97622f5c68d8c00ab7f301c5bd8abf2b7e37ec5b055d187420df2ae7c435190157361158dbc9dfb0cd477e55cb866e08341484de78baa379aae4cc051b262fe2ae3c75f0ed62e9aae2c2811cfa290c5488ba9180a))) (q (q (ReplayFast.packedGroup 6 0x576c5a68cd9075d02f60a38007228a56cc360847b0d8e1b1405e4147800e451403495b30d82308c22f82e717862ee45df8bc116e22f140a38535158a28bc74f909f1b2e1a2c59d894f117627145dd944718e1051e3ee8bb914fa2b145178b9f0ac21df484f8f371b8e21e436f83ed16760c4c41381ab09763c1c1d98afc80d3001c8a295b326de01a4003914510ca56cc3608c2308be11ec36386c51b3e4e042828f69017a051cac595870ea5051e6cf850519d20f2c23d875b0f16205c9af828302ba2d345a38d8f028d05767b48c4d02b6267a0a3cbf117ea2fac6cb8f370a821f849a240bd9846367c2828147017a1d6c6c84147981e2804ad140bda70218148558df11b3e219405e81470d0e45b46cb8a44828f367c2828605215637c41738c19176241c42f0850b0dbe063c83395e31a9d02f62828ce90c0a21941738bf12a2e2e945fa84f11b2e13a42858f3720ce1d6459186911ef608741c780ef0156318a034c3cb000e4514ad986c11846117c23d86c70d8a2f0c5178ac517722efc5e0810d178a2c7474f8d971e6e1a2c1f693c500d202f45dd878b122502f63b7854080d31dfc79b8bb91b2e1a2c74f87dd158a28bc23d8b9f1b8e0c748c2400781ba1b0405e80070ff24dea003c0690d8202f48448c23000e061c0a3853701b237c49c0815d17de2e545be8d2f18250576289851519d200dc30282e70e0e22bc05c815d03ae1a1c8b686db11aa577414b8e9f1bb20a860c781151a9d0a5e343900d280a39ec1fc8d9a83af02e406f82e717060ebc1a4846d1ab60df407383a1161d05765c78b7717ea0f7c9aa83490a0e1a3c70f4147945e2b1453e8bb9177e4e7c5c48bbd16e22f141f98e9f246a1f9c3f28d9b028e22bc312834b069205720a3c973115a18346de8297028d061e00380bd030e2cea003c0070d82308c03480bd2112240c45c8b3b0d8e1b149c08b45166e367c28985151be2037c30290ab19d22cd46139301166502f60038c5b017a30445f98bc3183a2d2c45d8e4b17fd02f60038c5b08d201a436080bd179e2b245e88bd70e0e2cf445d82a1179902f60038c5b017a14d43608069184621bc0eb88bb08d2127c3028e7d05ce33a46cf8df121564e0425585310a2a161c5f78b9517f62804806875f286a444c36e4587a7020a845c88beb26ca141c8b688d5280a57741fc95428a635284ae444ab81be39f41738c131736302c5fa8c01201a14543af87e109562da497d837d07062cbc1c283a1043a3dcc6eb8b0e89571d7c28a80ed01de310c6ad8c610fc61d5a24fcac5177e4e7c5de8bc517760a863af8e3c83af001c43786c118462cec30280bd0a6a0b9c6cf8df121564e045a081d70d0e45b436c86db2bba16dc2f2818f18a1075e0038c5b169905762898930817b1b0405e88b902ba4dec3608c2300d202f445c815d21120a840eb442997da1dac5d241d7945e2b145dc8bb5177e2e245de8b71173e2f141f9876b12ae143c6398e9f11a652dc3dc87e7115a0f5c86690a082bb01a436081d702ba02f445c86c118460b9c2148a3315022f2c5c58ba129f62f5c46a86db07f206c48a5442983ae02f445c86c100d2308c150c60511760a821e1d5c717520bee3bb8bf885431cc4afa84ab1c9629020ebc469017a22e40348bc3158a2efc9cf8bbd173e2f143b58e3d1e3d02f605e8b3b03ae061e5a693ad030d075e0038069005a2164362890328ba0c0497e415d97aa302453f8bae817b1b0459e800718b61b040348469017a308cafa84690d821b14298860509561a1c8b688d509be374c1f6915e817b308c5e18a2f158a2ee45da8bbf273e2e245de8b9f0ed6255c28780df18e61d04901908f106e087407586e680d31b0461180070d8e1b1403487871aca55b46c892fd0a0a02f445d958b0b0e14dc59d40bd80d222ec36286c10d8e001c03487871b2221643a882472ada4bf42828ad718460f0c21481d70df614dc8228bc480d31b04003815d117202f4af78d652b160a840348c23093e216417d45379b3e4dea17dc9871b3e2f445c58b7305f62f5a150c85908d2056c69983e505fa46e42fb88a122ca168c90940bd82ba22e436080bd054201a60348c008543127c150937b00d237c4aed80df2b3a0eba24fcbbf17122dc45dd82fb178902f63608007017a091c46d815d2b3a0e8442c915d20cd0a865f982a1183902f6003846925fa1b044b28c23017a127c5e68beb174e300430286870c3214dc6cf449f8d82001c4b2846925fa02f45168bab140213b424f4a2d800e11a497e86c120fa1b04362800712ca11a497e80bd0d8e56346118859185e4f7c5168bf31c963072617c6c10d8a001c4b2846925fa02f474286c72b1a308c42c875b111a0a0c5168baf2b5a13b47a14a2d8c0a37c46cf80df0a0a267c0ad80c507ca031c1f6861d09da4ada4cfc0910eb213741829578817b308c5e18a2f158a29f45dc8bb5177e2eec5cf8b1d178a2d5c38095ab0fbe234c3918e9f07da0b240fc8dbf211e0f94850802b028a36f481a80ed068e02f24c3c5051ebd1bee61193990c4a2dca2c3c01708d2056c97e86fb21e90576003898702ba11b497e954082bb2cec3608f7102ba2d1a0ebc0510d8219c436386c5241e075c0ba817d00e6060495586810b0e3cea4c3c46925fa22f24b2c7932b61057659e8605115e1c045a1400781ba) (ReplayFast.packedGroup 6 0x2d5c83d81d70c4e22a46de8b3b257222ec58e8bbb03f23aea0ebc0df1a462cea0c3c0070052019c5e2806917721b0422f8c2310c205764878333005a075a02cc3431d3e427c83d80590a2a39ec077843f0c4e57341b84069800e00a403395b300d22fcc5e18c17183a1a1c46880e78fd249b2034c0292b66001c03386c100d203665e994fb17ae38945e688bb167901a603480070d82308c43080d9210e419a06cc0690c0a001c01480670d82308c43086c70d8a367c6f8850501be2b4c18287d10fae1f642c1867f154e03646c78df101be18145b48ded161e4c245a640d996ba2d046f69309160501a600380292b66019c23d86c1184621841aa8bb9176a2f045e28b711d3e427c03490670a0a18ac06f959c80d30d545b886c1176a29f45628a2f10c20b9c36386c516ae0d0c02c850515a6520c10e8305163a1f5c1c785830cfe36ac1b68aa701be4c2459d40598c563a840778d711efa0162033c9071be900a63608c23000e0d5417386c70d8a01a484480e702ba00b4119802917262e6c5c7868714ea2e2c29b8e9f0a2a0ebc6ec40298d82039c003835526f61b04173800706aa308c034908901ce1b14363815d005a061c1ae823301b20a5c4378537006e14142898df101be00a43af876d076a34bc0338c00876b4bec591402981be52e49c08ce90c0a11b427883b5201a34bc06f87b5169a4ae445d8b2f070630041ca821d1f1e3dcc7e38028876b52e42368bf5246a1f6497d914707050bae45d8b34852f2ddca6988e3157229c429b85151bb237c4a0283de84671b0400383552112061c23686c7145e2b1453e8bb9176a2e245de8bc516e20fcc14b82330a2a144c74f8ce7246a1a0c34587d903b2549453980af16764ae445d8b1d17760e547f9825a852f1dac3af876d173e2eec58e87fb2bda4a9457e85d51b4908ce3608bb508da189445482ea830f1ed40c3937b05ce18141198b8f157a29d45b68b5317362e4c1a18687194214dc8ab8e9f0a2a143c2dd8626846721bc173823301b214dc01b85150a2633a49c0829684672ddc5388ab916f62e0ca6985370a2a143c8b694050db224fcaee9532830f2ed45c48bc516e22d5c1f994a507160d0c334905507a60f5467d81e504660ba20aecc2305ce24bc6fd95bf02ba14dc01b937b270218146f88a7f0a2a144c0c38b8f16da2d4c5cd83430d0e3f2c8ab85ba830f33a49c08187052f309c5b48f7b19cd061e6748b7716fe2e0ca69900d22da501436c95dd1efa0a5c84d415d976a2f04618815d16e1039e003889b1e021b040348c2311720ed459b8007030e22e41aa86c1211212ac59e8505006e11b49c08ce91be2037ca5c8b41168a1454278842f01ce2d22217c38525ee3e22073d00d06ba0b9c0738c431cea238c0dc86851fa60c641f7849481cf037c0d8842f01ce1b7c2498af310ee21d445b891d26c513c630280af206a024430e84df152512ae6cf8b3c876b001c45c83551669061e00383550d8242249c082e7076a061c2558b8b144e2d4c5c986051be20d0c07680ef2382356a255c1870d821fe401b86c105ce001c1aa908927020ed467491c90a2a144c613849f91722cca1efd0351ce90ed69cc8a2316f62dcc5a886250c4e03b40778d5b0e160d148c742eb8c561edc3a0415d971229f45628a2f16ae52941c5834319f60dac11580ed01de356c6398625105a182c61340698d82308c003835502ba226c533800705d6141444d83550d8214dc03442eb90c21b1c36286c11fb63d7c79f4069913621841aa86c50d822e245e28b7107e6234c3ec94850fa201a4961830509ca14ba0aec0070d82308c1aa815d125e01ac18593bd15a61f64282853717122f1491a8b7082bb3c0400386c1184605741858ad30a0a061e6cf818682bb001c3608c2300d605743fc41878d821fe20aec00710c2367c2828ad3060a23743e84069971221845699067043a2d5ca52838b19f5001e06e80070d8201a40ae9089030e225c9b7415d80d21b04611800708be05745e582eb25fa21644878333005a2f5c0ebc89f114a1f642ea81d685d71b040ae8bb517a22f2c0348bcf000e11ec1738bd31f261d944638c5d116e2f349ae87db0a8242dc273887b2ab2095415e85d91356352a0aec00708be057442c946c82ff12f42619283252a0b8c0bf842683af234c36f83ed1f6d057636080691846001c22f847b05ce05740eb82eb15322fc49cd8c19180e181474f8dd919560ebe6f882a10db50bae23d82eb152a2fbc6028a011bb237c46cf86db022a14540c7931285d70bac3b28bed242a302a175cdf11b3e4e0406f8ce90c0a238490a8c0b18ba315c60582eb16d1075e003806905ce1b04611815d1be2001c03480df075e061c36081d6875f241c22f86c70d8a496a0ebc8b927cd061e483845f08160f8c184890082bb11ec5178ac517722efc9cf8bc1177a30c44118c730a2a144c0ae88b7178a1f7474f8d971e6e1ef49d2868b058a37520aec82317761f6c2a08c7110f6317465a82c304aa0ed419140698d82001cad9914500d22f444638bd280d3001c8a295b300d24dba0a3c4e70eea00ac91140bd87620cbc11e95d280d3051c03486c1184602f4302800710ca56cc36386c50d8237c48558d9f2702037c28285551b2218148a2845f0eb61e2c9af815d27b223448b994f91402534c34b936482bb)) (q (ReplayFast.packedGroup 6 0x351c108812d02661994335866f1c7e149421192951a961b141ad4d4ba52a1e646a38e3f0a4a22ec6b58111002e22e428084c50ace17c4492442381d61e6402584230b75351e11e832f051d317607b808f0a424c82483c12d01d61e641dd804b263a04cc1ad8ce91c7e03dc0d2808f09761484362c26d0ea916ee292854f8bd6159a211c12d01d622ec10887990776012c98e81330cd619bc27a854f0b5600ec61780c31172108c1ad8ce91c7e17443a7826d10a6378a211c42307da1a044644211825a19ac1dd8007042231741ad421181d61e641dd804b263a16ec197826d042116ee3cc828f047a069c9568ab68423499471f80f72292023a075c1330cca04b41dd82111a8e0d6c2dd845707ca12ec729933d033e09b407545bb84220eec31a866f0cd604b43328133009622ec6a38d57120e352c1ad80071ac212ec13f832f17ce38b43638d651c7e1b147fe85bb17b93596003872f0b8a173c6c193229ac322ec47e8d579a960d6c0fa8857000e131425f832f08ae118471f88b915d64dac71694129a97243c6514d478422001c3358c5d87da1064464cbe71c5a2352108c0df0c6a199446481330776012c19d87a9185636c40f68d0f252a0814332863501be084401d84f51192012c3d485f718ba159a108c6650cd619bc31a80df0776012c07c88c90f5217dc62e8210919331646f78ef284230814108856709be108c2d688b911920cec450828f061a0942464cc2918b23bcc9eb93e1281e2324699ce2d17cd343e674828f09760ddc1284ce981320254197828f011a12ea65ec3bb00963b042b585690396169465ad295262a01da62ec3bb0096317407d85230a3e03fc01d8d471c7d31761dd804b18ba0a3c6d881ed0a663be407c823b1c7e147462b453384a2026404a853298bb141406f88b50676316e9eb8c59124e3bca62cd54d17b1315e01d811118a3081411b828c9893137c21185ad2402229c61493e08a6714cc61bc017022130ce7128c1a9863069423c4c2f81ee071467a4ad39d5e08fc6da4a81816a05bc62c4a6781f64bbc3ac4a5d800e2dd2522c21d0ea5290680a912b17b128b60c8818f06d5261e00389871842304c6ef8c18938b001c5a74987930e05724d5c2990f85267e5c5863b1711265eab7928a930f22e40038973968e25966ef8b4e923b2f1c90d8c02875f0ebc5e1438987122c32489c8011e26227a481c2dd05c61302470cad511b722ec55848c7816e0f62114d24b0451051e3ee87e1028e3d0a114c7650ede08a244dc7e50fce253a44bc013001e004452e487796320e6457c40e59176039241bce9910f11dbe3f7918a8453141c31d8605129e1dbc6b788ab0a2608a2413c8bb16bd208e8538e708ff306f424947c18ee23d0ca7787488f732efc31d8bd08f6f117c25e46b18c0a2cf2003c6b1000d1dbe302863b231e1c24385842e8eaf21e44cb90a685ab071416a473189b614ba397cbc5178238945dd46fb8f0e1d3a373cbbd1d262eea36ed22515fa193458146c796fe2de45c194d31c491b161d38e8e8d83322458b4697a13e4f3c8c945bb8dfe3894397458783e209222b0cdb103da0942217c42f1b3514de16982b08a6314546cf44f191762d12255d0b519d221ec43c9177063111c611f9310887f03f4ae8442f926203b431343ef806e00cc4938a8087bf0ed460b95e917f90ed679c90d916590a861508c1717fa1ddc5d642a1854256ec5d743af975e13b45ff4371977231245f5436596e219345bb43559672390c5a142a18ee256f2119c8bb169108a631483650e81075e1c58c32831b22e459b415d91722d22075c37b1d6e0e0a06cce23261501a6289851501d6320c313402d91020c6463083ef0919001e06e86c70d8a001c0089599001e358c36092bd287639fc06c80691b9e543c01691191ce647a46978abb083e4122016cabf28760044007803f13aa26fc0178039031a057400d802d0c6e181453f8619140a137c7de856682bb18dc30287651c1618647b295dd1bb237c46cf8ded206a1b6c077851502d2353c0ae82291f31063655f86370022003c01f89d5137e00bc30280390c3645b46f88a7f1b3e40d480686d9280a137c7b295dd140a14542ea85670eb600b400d815d1f3213cc1148fba80d3001c034415d81da145428980ef19021d9431b86050dfe3e3c3e0882f24a9036600386c50d8e0044acc800f007e022c56980691b9e543c06c800f002211c206cc01b10a256ba034c6c70d8a48ba033ce25172101660198e74800f037400340298f2e5652003c00710c21b04014806702ba1b5c06c8029000e057402c83550d8201a4844847b18460b9c0c68297000e1b04014806700d20d54844805902ba37c406f8d23169906366f880df1a462d020aec00706aa1b04034802900ce117c611886105ce075c5e58b7329f62f5c5ac818d02ba2f4a0c6c343150228cc74f88d1213e1b6436d87d91efa1f4421f818d05260f620ebc059000e0d543608069211200a40338c23046611ec17381d7052f1a1c3028e9f1bb2367c6f890ab0db21b6c2db82a083af2ba46058a531706075c5b4423380b2001c1aa86c100d2422461182e717da28ec5688b5d16ee075e1a181878c0a22bc3858d9f27ea37c202cc00706aa1b0403490890052019c22f847b18460b9c5178ac514fa2ee45da8bbd178a2dc40c38bc100b2) (q (ReplayFast.packedGroup 6 0x4662099c5f70b76214c2d688a081b3012c09b87990776351c06c80d3185e55f400740d998b609e403b81370776012c3cc931d1a8e108c2dd80d90a4204ca211c79909ea024c09940d998b609e403b81370776012c3cc931d1a8e16ec06c8133811e27949318007104223c496a40d98266012c09b87990cd622ec06c95d884f304dc3cc8278826f22e4099866f0cca316c335863501d60eec09b80c7117632d467a80750356071428e86d10b4a07d4211833b1856087424d86cd018a153c3d581611a2a546c2b047ab8bee056c8448c4913fa1d7c3d54c498f561b9c4fecbeb26ca1b6a3d5d4fd0db62fb2373d255193a2084904454f9816300460e8be70ebe4dcc93b9346884704dc06383bb01d604cc31a866f0cd622ec67a81ab0da216940fa8c290846302c6008bc517ea1bfc39286170db5108e1dd8137018e04cc33580eb19ea06ac31a8423000e3bcc8e592f488470eec09b80c7117604cc33580eb0c6a33d40d5854f0845147607583bb026e031c67a81ab117604cc337866b0c6a1474368c7a907ba108c5f3854f9c5a1b6a28ec0eb077604dc0638cf5038a316c65a804b117604cc33785a503ea08142a7828f06760cbc614851d14aa27f44fb8093111e327228ec4f50a3a004a2a7c0eb077604dc0638cf5038a316c65a804b007a13d4368808d0a3b14742a746d1826619ac07583bb026e031c67a81c50b4a09b4366866519b23d042b046cd8266199433580eb1a461b3224dc137018e169413680eb077633d40e281330cca19ac24d8cd90d9b158404c80f68b4b03ac1dd8cf506b612b46d8413782661994335866f0c6a0eec09b85051176169419d8c2b043a1b345ea8bcf1d262f32366c6cd178630746e68bf28d9b1b9c30286cd0c36557c3af94fc8d9b186caaf8d1929f9169662b80071de6367c62c4137917604cc624813701a6316c3d585a501321994335866f0c6a03ac1dd804b0d9a1b4414785611b6207b469183530b1224946e04c4998b61eac2d2809902661994335866f0c6a03ac1dd804b117632d467a86cd0da201d42f5828f0ac236c42b38cd9253e07b42538c4898b703ac1dd80d7039633d23d5c8bb01d6012c1dd81c50272025409986650cd619bc31a86cd0da236c42b0835308b6395a368c6cd06260cec62b8c29000e3bcc62c92f50c0a53cc30e84df0c36159c9cd86870baa4be443e45618776012c2b0828e8d9b0f7462b45898776012cae5858900ed1696099866b0cca03da2c4c3bb00960cec2fb8c2b0ace13d401e4279841a0cd46d84133917203ac76781ab00960eec09f80c71aa604cc7c187a30f521e643d583dd04f21b246118423120e1b6c7168bc484f32fa45ef823599a22f8a099c0eb1d9e071402583bb027e034c6a980f7046a4fb402580eb1d9e07146a98132846b081411a8010826718cc07b412d8a3e147407bc6cd000e1b42075c8b9025a162413c80ff01f603dc09987ab07ba03ac2d2815f02020eec0258c5b190a0cbc1858287087a081403b803b09ea15e48fd4c859c7e11e4291840507d20a941568077007613d47654c5b88be1b2471f4589825a03ac09987ab01ee09e43d180ff01f60f743d4875b0776012c40b85890076316c10284df046a38fc3648e7d27ae1ad49a98e2d1909162607585a504f2040407b81330f560f743d1804b0032147c2c4856509ea4a5403b820d087a4fc412845a58776035c0e58ec08b134f4426e859d0b821622096c27901fe03ec07583bb0096169462d851f0aca4c7c07583bb025a3b040e58cb4825b0eec06b81270259316e01d8205046a38fc29185c50ac9169613c80ff020203ec07b81330f521e8c3ad83bb0096169409381cb18b638fc65a84f50076081411a4c5b89be026462d801909ea094462ec43d00ed316e01d8857080a1b24a4945a584f204cc3d184df0f5603dc07f83dd0f5203ac1dd804b1d82031c06b812d09ea02fc0ed8205046a38fc3648ef327ae1ad449292f5097e1934202861d0d8e22a43038be7150a2b3451b8be3263641ea13cc0f702661eac1ee87a90776343c07e8cbd018e035c09388b918ba351462d84df04f23bcc9eb8c590c7616926a2c5ef0bea38fc22c812c98b7012c07581331a1e22e462e87ab0f5203dc06f85650a0a316c13cc45d0d7609e262eccbd018e03dc09987ab07ba317265ec0f702661eac1ee87a90f4603ac06f83bb009632f47604d0f81ee04cc3d583dd0f521e8c07580df0776012c0d3920f197b06ac0e888b9176e308c2118be51792249c2828be71c5a45b477386e087bb001c1ee4c5d9846315e5db89078a6634cc30d45a58c3a14ce3028bc888472fc45fa8beb1c5a3892108c3ed119104ce07b80eb009604cc04b80ff1176084400c8dca842303ac1dd8133038a3b0407b80fd00960d64a40413381d6012c09982111f0638fa108c0eb197a03dc1dd804b065e36c41478205047618c4299413381ee03ac1dd804b01a6035c0938211017e04cc2b4851d0a3e38fc088832f1b71084600c8205117635140088c570a463722099c0bf09ea4a5403b83351a1d03de07583bb00961e646a380f71c7e149465e856b01a6171c6898d0d022103de3cc83bb00964c7407580f7034a07140478ec10a42035c2b585690b4a04b694a86e900ed03ae1dd804b01d61e6498e812d012e241c62e9294825b012c1dd80eb0f32) (ReplayFast.packedGroup 6 0x2aee48d8a49097d2abe429844d0b96540c9498c92954f14947af4a738ef2310c49f8c6113f61fcc8d2884311a229ae2c98e7094ab0264a81957d0f26092251ec911228528665dd877117812816168833e93ef0e847d849e990a21c4a054c66b009602a24f2c9352032132430e49d580960404703819d1c2126fe2388d57047e30ec64781a506fd225e47882f911e9107e1dd8cec864f11bc00741f789da2bea045c8f710562f8a00dcf832a31004e606800717bd003e634800f011600440098e3f03ee2afc00d841f064d223e34787338fca234231ec76f18c1006e00d863c883f2084557401ba09222ec9178dcf083e208451e950103ee2afc04580110026003c01f88ef0e6610ac44b87550eb6212400d9081079627544df89f7111e3894469887902e6164c8c24897801e412400880131fde0f2c0fb8abf147a540401f89d5137e225c43491410eb61e1c3c889f7140a36dc6c992230e0236fc0b981fd23091cce0098011001e27a431e842b0882375a31ec013001e00440fb8abf007e23cc4108aa6883f07dc50c43278e6623ca0fbc0130022003c71f808b03ee29ac65c83268773577430c43278c7a23d496a41f7805e2aec31e8d3b25a900be0078013002200bc9178a54805f18f496a8a3d2a02491481c80130022003c01789e9209251cc20f402f8c7a4b5447a80110026003c71f808b1b7218f496a924520720ee447888410022004c0078a7313aa26fc0178df106c6061a017d245207218f496a83b9147a54043b68d2d11e221040098011001e275401784491886089c1c78cd11ba6273c4b78a7308f626fc95e8e0d0e82476c4f288ad2032181c1b6851701e6010c9ca826903ee0c9a4f2c3b9248a40e451e95010eda0044009800f14e6089c3a089bf005e22bc6b784c913ca1862706ca73137e00bc45488ab0e161c241b689390162186c4f2c9e50d5a543a6ebca6b1fde41226e9cdd3209136e66dc8a6a9ba718f496a847b11ea18f496a80130022003c4ea802f08563fbc88c8447089234b44ad4db988a20e0a6b1ccd903d128f663480391576004c008800f1c7e022c39988f49463391c3a94733885610dc88a4039802600440079049117627dc01c8d63248a40e431e92d51172373c3998db9223128665578abe8e6718f496a80130022003c69b94c08acf40046a786da807300e490e92bc815317ec3d4856a807331a40098011001e00e404580a914320cec2b3828f076241222b3d2451ba602a62b38a0511de188436a83b90022004c007803f1c7e022c3aa8aaf25c21e4c3c6882110d2446400d89f719de312c4f480a914aa102c539860509da1864341891b11da28f436940a99d3602a22b3c0110026003c01f80390116159c5188a188acf0cec49185fb0f520a2c2b388a70e66375a50ccabf002600440078a189bc70cec3d48ec69baf16b428040a988f6094c71f80130022003c0548a6b1a164122054d2452072223c46980130022003c4fb801b1c4a05cc3bb89d5005e0c5c6218e7b134e266c054869300c2177484240a9911e234c0098011001e27dc1dc801b1c4a05cc30284e9248a40e40098011001e27dc3bb89d5137e00bc00d888f062e234c0548ffe98d34b5431ec0071d010ee66eb86350022004c007803914e631a495e863d201e0ee445a935a8773004400780131bae29cc63492bd0c7a403c1dc904898d3004c31a800f002231a26ebc011001e004c31a8c6920720044a004dd58bf6159220fc41f14d5374e1ee8e809b9b01c4152922a8e1b182c38688ae9b973ee474f90a1205e414c73d4db98daa003c008801313aa26fc0178a732a1e193447a8e9b088e3a7c6c788d520024d2a641c0ed19061d0c3a0882f1fbd36c65e386871841343ea2e8d0f258d36ae286957710aa3a226d2d57d1b0736440d386329af3033430d4d718bc21dd47f34d6597ce34cc7124d61a4221d526aecd290e2603fc9644d57987614ac11f878d0ba211c48c895691d4a45aca9d4d538ef2488a52fc1d914bd1b5e0038b5b171a2f8c5f0884b0dad352e566800715d935160038b5a9a1f17f403a833c997b19bc642c0070b49316e5d184ed17b9315e9338e3e985f2e6c6178b68989323d45f44c459ef62da2617cd3b1841270e4e18d7893fb2f2c3028bb893db4054003851c91172d4c8f88b688f570fa41f181a123691cb6809872d28ed1b465bc95b517051b367ba8b688cdf3d5461045a597ba2f9c3ef8be08b133ca45e44553976213b4600454f8bf254fa28ec533176d1436abb8d5c838303f40e080d7027113ee113850d105a1d0a24dc23b13d9108e5c6843716b50b7e3f5922885ab08fc65842798a1214346224255993a21ec35382c304aa4b12137c37f06fa1ae494c420f8e1e22ba0c1c1a701ed04de49f89d10c0a37bc3128e7500061462099cd131876116c64740eb8a4213dc2b340db80960eec6a380d906764cac6d8808b038a03ac03882e105a60b7c107826f098a29bc0d2813901b64834099874d0aa65702099c56711163d7a075c04b01b20cec1dd932b1b6208e407581c51ad6351c03b82190266466429084f70ace04dc16a84c5034a060c09c413791164c62099c3bb01a230ba075c07300ea17dc10c84fb10223b4c2b340d98776012c0758c5b026e1e646a3931d04f201dc06c833b265636c4099808b038a04e406985890a42))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2eb46688ba888ef10ac75741a187d20f8c0d084768f2f320492a47478d96003a372cb3914fe2cf236ec3e518a605ec03b46c5855a0fa2329cb5d19fe2dda017c46108be00ba31cc6e518390abe29582858d6a360a124cb0b0caa2f02084c27b28ce0a1431a8633034e1ab435a86b70492003c084906710422f9458086551d8909ee36e9450849309ec329879928ce18d41428633020a069c31c82af018600542e886c5117209243d390f50e8e4b2c3e84249801e0924a814747a6be3d4ca518bc70c2a0242362c633034e17441f681a711721b1420291b92aae4b2c3e7809b0aea003a362c1a70d8a4b2c57587d10eb250f400746c59ea64f6461046538c6a0a146d294668c731e4416b45d18f160b5a157d4670c6a0a1431981a704f60abc02682d70f1617442d68ef68ba3005c0d385011172159440b85c5259642b226dc2e104290b5eabe8d90855f005445c82af1176205a157d4670c6a0a1431981a725961d3c3ac8799047a00247854285a8ce149c13dd2ed161a2f0c3298bae84eb4f4c60d409191a2308201ec8b500524a542c5840505c60fb406c88b91aae3d743ec803d012209d45e18c8727fe1ab45da427584ea321c9ff86510d5a2e8213acbaf0c72192c9ed8bd4828b42ec51f40918fb23c9c04880250042008c51f8a531496293c8ca8eba81231f647938091226e0a8460085531db61b12048c7d91e4e0a84129913715d230745d88c010aa62e0c0538d8b1ffe05c4455870519164b140a2905a807b0fb404840299172355c7ae80d9076200a4069803d04ea023c11c820503e60b5c3e582ad0f921d4494b946f04f614b494482850cc22f746b28be2850b03fc0e2814103520a1467a427b8b9e14ba13ac02906b209d213bc1a7241d09d601e852909b622e46ab8f5d076209d4410885b10be1d1c3a6800f05120cd494b906d1c6109d61d8803d0a52024c26d852b003200a406388b91aae3d7406c82750ea22a6c3eb8a8f0b5e388c67a832f050a003c15781c520da04341f2851d04ed09d601e8529047a003c0e2809309b614ac00c8029018e22e46ab8f5d01b20ec454d87d7151e16bc7118ac720da12ec08683e50a3a09d413bd33d028218d4533403d8052034c06c88b91aae3d74a88827710ba1d6411c8ecd007909de01480d3018e036445c8d571eba54441d885d10e9e1d643cb823d047209dc13d803d18d2003c5378a93038a118431a84c5124a19845db851d14cf316c30e46c5978a154c30e45d18052036445c8d571eba54443e387c901a60d6426e808f047207ca13fc27f0d8903ee22a83e280530ec41ad80fb038a00a4739827d90ba217c007402981f607140e883b11172355c65a85a3249a173c42b83b1001e38fc42f832f047a00a4ac782ab097a2494003816101ee4bbc53380c481f70ec445c8d57196a168c1ad8f5d249a4a5c06c951101f60cbc13f826d04fa174409c8e3d834e003a718c8f117d103ee1d8835b10ae12ec71888b51c7a38fc04c885d0fae46bc93c810d280e031406f80fb1ce614147298be49ce71d3c13987589ca7249c5e44e3f9c46563c0074e3d83425392718c3b10976215c04784dd0a52388c3eb81a9191d388e8d783071c0f11540074d5780e601c420b80d7266a207a67ac4bb026a0a1a634c23d04ee395c0074a5596220e445b548e596ca0e44585471397ba1dc45f145c1904a305a2cecbdd17c215045f141498f260cec1444093a5a24b02048c8d317cd023e04780930122003a01fcd5717ee00fc3ec87fd184236c4468403f807e32e45b587931092307c8f6889d113e2e74189838b029230842e08dd30b3917065ce8b6b1f022e122cec8490f2600fc44f833700ee32e45b58c1f23da2e741c58331062622746ab8bf70f9e1704835800f029616741f2840f169d167621581a50336124c0dc8b4f16220edc06b8cf4829321243c9803f113e0cc419b889d0fa21f3c2ce85c1001e2b3c5639281244100fe3c988490e261ff43e887cf15ae2b3c3a7955d0472003c01f814900ea381a0a4c7930e261ff442487d10f9e2b3c3a7823915ae5574007803f043a32e45b58c1f12322e741c580771b9a14e45c2403f89b600fc03980710292467c56388e518f51c4e6108d57125231a43fd879319722b5c56782390e2629545f4800f0d86387e48e93708e271e4c424874f0a0a2b3c10e8d5719722dac60f8aa70e2531a63c9833b1bae355c65c8b6b1092307c4508c69043a1d3c28285c30bfa1c4e06d871316223bfc5ec839101d23c8a6ebc8490ffe22846e9c59d0f9d355e3c988491ba6375c6ab87ff0bf222826abcdd3122e375c61087931c461f6473687931bae2b5c711895910921d3c6ab8e1f001d355e6ab8be9029a1a02711c8491c431bbc4504e1f8d5e2fa26ebc895066e21246eb8e07a68e2fa26ebc793109201cc7038dd70f9d381e198800f0aba2fa26e9c7931ba60cc4703957d001d38467368c209c0f21243c98e070ea138363ff85f91139381e65c8dd306760cdc3c988491c0e1ff451c87d10f9e22744768ac70b3a4a02703cc1f06262dac5ce838b18423e045c28e0712b22d3c20792209c0f21243e7889d0b3a375e6ab8fda9ba721243c988a50be62b5c00786b317d136e694184550981355e359919e99db07443358ece997308fc634c793159d30ee42a8853001d2afe1d38e6306f9) (ReplayFast.packedGroup 6 0x1ea46f188a7149a073c2e98ff109820c3c01c50159f620df486b8b72a0271ddc7a14ff38d2235e27f7c0dd17023cfc7f7800308f62ae4538889713753fbe06e8b811f8f06546f84eb98d1e4df4a07400385d63fcc5bd8b5101ba2e045b68a5d170a3ae47f78621157e1b545118ab914e22de459a88b917062dc49cc863b1e7e42446fb900f16fa32e458b80031156455c3478fc680071de46fb850721223cfc31d918f286a366c630894f29ea272c73d897b11e60bbc17b9007092609a40fc81bd0086257408d800321b5403e283888f1b3653d48d388f29fe703745c08b6d14ba2cd45c28a23157229c445c88bb17062de48748b709fdf2e145118ab914e20e141ca8b35162e22e445d8b8316f22dc47ef90e916f53f8e84885071bee318a7efd2c1047e1e4c6da4c63a34a4cbc6314eb981ba29745b68b8116fe2dc45c28a23157229c459a88b91706492c3b785071e7e3ae47dec833087223ca55fcabf1c4f03745c04abf957e2dc2688c6311c4d34068ef86da957f3eec5bb8b510d0e193455f8fbd1fbe2dec59a88bb16f21d7c37f943511a21fd4680839711aa3a7c6d94d019f762ddc5a88abf1f7a3f7c59a88bb16f21a1c5bd864d11a21d7c37f943514462ae4680861b019a344423d94409fbf2cd411f864d0d0e22ec1cf92c116f236d43ad87930f3239945b784ed014d04ce3c681331d593ef659a88bb16f22bdc326868714462ae453888d10fe61fd45ba8007170a40047de8fc716d93ef659a88bb16f21934343847b01b22dbc46a877709da544c6c782cd1b6605bc30f4abf9f762ddc5a88b171f7a0e641ca8af7157e2db27decb1716ee3eec3438b51166a3ef457b8abf11a22dd445d8b790fe62ddc3438b6d222619345118ab914e2001c5c290011f8f53d447a4abf966a22ec5bc864d0d0e288c55c847b11aa363c3ec87f324de45cc5b98abf16e93ef67dd8b770d0e193459a88bb16f21de45a88a231572340430d8f8f019a23443fa8d1108f6461446a4d1182262ddc4668d109a03044c4668b770d0e193459a88bb16f2364c5be8a23157222a430786c711aa50d45ba87d90fea44f46808d119a222db266fccdf11e5340623d92d119b2461406f80cd1f792afe0038b85074e3be40808abf06fe208468091e127ba07c43e849d5875619944ea4fbd82d6047a6fdc9051bf61aea7ddcb831f6f22e459a4fab94ba2e127cccb5f0ee22d927c9c9111ce90a1632f8284990703bc6414f7f8c76061a12ac06104a913c646684f090cf001c4334a8191de4d423aec6ff0eb900860108a8094bf001c52f444b800e112a7b9c771216d18de00393028a6318dc2984f6782aa44120afc84918d5053e0039336811f053c047415582aa023a082c105011d0346068808e81a7034c047415b82b6023a057c0af011d005e00b815e802b00540af410b802a042a088c01502213cd61d88f349ecb23c4a7493fc9eb71b6c5ed45ff839e17fa78fd58118413c2e78f8b329dff2fd45cd81b9161d33f62628eff097d13c627894d2916710ac25f44f1a46a4d545c442d19b622fda154cc2125f223ca008c8bb0021090eaca82d08023200c00887d91e162d32119c0dd169500463fd8011046505460a8808e8023090c00884f08487001c6689180802322cc15485810f8e1acc00882430e561d42154c8b3100e33f435682a91eb61f5c56386af00324a1a7adc8b310ba1acc00842a98552563a7a0cf41002122ce459808f2126160cac7872b2ae922ce00388b3100e3d5c67e8f5d02a21abc34086ad0d661f1c007872b1b2240dc2828f5b1eca432c7b34f65978e3b6c47a4f5b97b22d6467f8b729e834a24ac74cfd9e823d743ec88d302a60fb43ec8cfd035239b4a788f55a1ea003a7a0c8bb10062d3279fc6050c7633ca176c4f72b3d0b46007885d156d065e456864d0c35030e22891871422102c7a784bd097e05e450282d100ee345437180c3011e0ac40cb880905da0762307c8a911a2183c39041818b5e12fc25e818105ba01da77fc30125610a5e3208897052d03e607e80f91dfd09be080826e9e77115c25f4f39a59e116c16b4f35882e12ea794c1a92ad93c9e5f6901b17ed3c8e61d87529e3f2cdc21b8b4e9e17411c59d4eff988e023a72ac52b0e9d219e23389010ba63954433925b061243e41f584130186057a127c30b049d3bde41982c69deb552c5884ef18fe244e2765cb491d962d0a774c30720ce1cc4ac74ee786664faa748ce91001d3b6e8918bc69d9b025c04a886c82072e342188b74818b0314047403b820600ea765cb3915b62cea762c1d11246131275bc73b1df23402752c0952a1927be4f786ba9d47001c5904e998666117c26144af914212bc44e4e8f96521f7c59246dd8b5e459436e490989762424744d2a106f539fe199932c9ceb0744729c66b0df91c2e38588af03ce1d020fbc1f715f935866b0874e9c7f1b6caf086d89c63246c4764e239806001c5ee4d57969e001c59f40d581aa023a35dc6bb1aad36962e980f69b0712fc2628301067d355e35e800e99eb173c71e4c95847e1e4cac844e39cf6266c2714c69909a213c007475d8eba20b4a6a88788c7b442c283863c8b9b1f442e687d498b7217464a45858fa21f5c2d1858498a706a40074aeb874a3452547c463237529be0b58d4e94cf025c04c847484ab1d743f682548f93)) (q (ReplayFast.packedGroup 6 0x7b40f88499093a12941ad82e501ae350c03b87b10bda391c45044998e7627dc8b481ed1f561f3419c849906b6035c6a180770f6217b42e9889c8f8b32143e2504d8fbe2fba3e2c2571fde41ec06e95ad24e639f4686847b19e219bc7f18d4907de181479f9251209a233c8b9940f202a16645fd8ad517f243dc93787c523f941367f183ef1fde35249af88d52a721a0c34881d1209941ee12b80dd2b5a18ec7f1504da02a4e44823c66b21d540563ef87f515ba318c6024fef97a21f7c5e64fe78842095a7f1cbbf0fbe2eea6e7cbab0fbe2e9a12bcb4d165e095c366838f116a56b212bcd0d19e20e149af8257121e248c3378d3717ea27dc1be80df0111095e1c28cf11a1a321433782571f6e4fa407e8dcf077e538a7dbc45908b6003a7d5d2d113ed095e12b80dd0ba64d7c2f887d9142a227468dc3dd0b49095e12b8c851841095e6788d0d070a095c68d8bd71df234dc1df8cd9001e037c5e28db3247e2fd26d9c6af0b49346e75b85a484af33c46868c131816095c4fb842b08ba47f4337425781ba56b48f58b2f178a302c5d88d1b04ae46da686cdb3165e34345cd4db39d1e36cc5c8839524d936ce74787df172a34361ca8cba99e3343455f8cf11d1d34365978b0f19e30e6465dc0dd2b592afe58487df16092ade4919295097e12f40e78a5d867201da50ac791138f17c444e40b3921e214405946c1a3ee0e742288d15189a067e360819f00291b06a6b819f002d13fe36c86db0b2a271a0f1cdb506f5000e7db8003166906fe8ef81be800703745c0800316de2dc432888bb16f213b450a94d316ea078c30e86ad2731078e5c18b71142a2dd40038b850d0e534c34180dd1702000c5b7865111762de43bb951309da1b045118ab914e218440f188d31b6e1f643f48e650fea2df40ec894f1b36018c27f896713062784a2d91f923ae39740208a5d16da4a5455b80c91fce44fc39288af03c207fa55bc923018e2bdc06783b303a202bc25f8139034a549252ec8f519e253d20f1c0c716e22dd40038b8500062dbc45d8b7909da03745c087770d82288c55c8a7107da233c7ff872103ea0b240f188ab0e060d6c4a78db3070a24e423d80b10192533457b83a116a1285606e8b8100062dbc5b8865111762de43bb8b832a2613b43608a23157229c430c80a70c3e235445686070c121fd4063861307da36cc5ba894f03ea00ac003893906b62c5c5c281dd070a0e7c8ad8b508d8303745c0800316de2dc43288b35117622e45bc8b8309da1a449f243a3907e32ea175c849159e244c56341878f260cec8f688a1124641aa001cb710006061c5bd87910f160bac59a88b907461b1a175c0dd17022dcc001818716f61e445bf8799162e1e2c5bc875b0a6a288c59a88b917061b1c732876f1c4a1b5452e8691170a2dd479f882316da28545a882eb073a2bdc1cc86c085d72db459a88b91706000c0c38b7b0f222dfc3b782eb07661b0659a88b91706000c0c38b7b0f161e4473288d316fe1e6458b875b14462ae45b691850156420410e88210eb20dec29292d085d72cd445c8003030e2dec3c5879101ba2e043638799162e0e149c4839516da1abc9689014830f0374001873707ba2dd201cc8e90071000e0018b7b01ba2e045118ab914e229745c28b35117622e45bc8b8316e234b47f18b3516e203745c082eb16e6000c5bd88bb16f222e45c18a5d170a46940c392170bf62db455b86c112461f647f78e471139061e1758b7300062dec29a8fab01ba2e045bb8abf06ba34ec44b904d16f2343445c818716e10bae0018b7b0a6a29745c283a305d62de47db8d0d81ba2e045bb8abf14462ae45388b8319a246949978e9b1a5a310c49f89e10bca3434630868d11aa05ac1b286e09a1b2e0c3fa8d8f16e1107e0e88923083d1b060018b7b01ba2e045bc875f0dfe11ec45c8b8316e2485c49185fb234a2adc3ec889d114e208419d86c0956f03745c0875f193a234446982c90d2236ca4f4c3a704dd0e8e3568b7480070e8c0018285166a22ec45c86c68747000c686882113d251c2142c5270509000e17583a30daa2974001904708f62dcc29a8ab71f6e285606e8b8116f22dfc3b88b851d36288c55c8a711706399418b8a1511a605cc5b8876f1e7e24fc8c289e12491416e2f1887e956f0e8c0019047156e1acc5ba43a394ba2e14001904708f62dcc06e8b8116ee19048268b7907462dfc5b88d9f0a0a34e47af504d81ba2e0445b8b71052e2e0a1d1cb8516e62ddc06e8b810e223a6c7db83a2a08f0d745ba80070ee73d1c5c2400396e61dcc0015045832a23d255bc5fb1246143461d8ab68ee70bac5b88fb701ba22f45a88b7301ba2e045ba877321ae33623b9cb51157e1abc968464b847e3ab41d28db48217069408544f98ee617843258cef1b3e31b436f84f9106606c473d82de9913032430e4c758ed231d44558c88830f18ec5118ab916a23dc40c3503d83a20e9c261503b8f523a0a81ccf511f193ace31d8b72906f40a441b43a3970a0c5c5bc87710c8221bc5118ab914e22e0c7598e651d3e34ec4698cef1296371c1d18d4e9d672de4320886f14462ae45388b831cca48dc7128e9f11a61a2c6778e7b1382366c1648eb2a0631dcc3f681fd1ffd407639d823b0011406e19d890f08ba348c80d8ca703324aea80dc45d074a12f201cc33b0bf6) (ReplayFast.packedGroup 6 0x22fc00487d9119a001c1ee86b30d5e19bc00783331a72227a004c8cd001241f4ad640bb921a3a1435d4081864a124a004c8cd00121b3404091f3119a34ec65e4081919a32f40408009119a23bc2d28169050602ea0b4c45502d2108218dc45518fd020646685a501022334003866f119a00243668cff01750a0e466866f19fe1b32040c0070fb23cc4040904d1876233400486cd0506114c00785b31a7a3fbc18d8dcf0be242ac50a42838842001c3ec8f310102413461d88cd00121b342028c4d05063fbc07b80990b660c6c6e792670be212748ff431b919a19bc29e87a10d1a0d42141cc3b1caa056c69e958482d305646264081919a0024366875b1e621e443c98e8f01f202047f380070cde0c6c3ec828302d21b4447888f519fe112405d83730fce1f7c41d954302c610842028c4d07c60564a22800f188e056c8d180770bda15cc2d89453235a3a7c29e4373919a00243668fe7000e19bc3ad8f310f263a3c07c8791010223d422488f106361cdc4378a9515ba0dcc00785b31ad90dce7f388cd000e19bc00486cd19fe02ec0b48159189a2d1a18dd167088e0d0c47980bb107a0c6a1a8c6d11d360eb218dcbfb1b9e459c111826505de22b413481f50e3e10840218405157e0ecc1ad8fe327aa42e20b4c8cd1a6e32f2040c8cd1e621e4c3ad85e50cde0b9c3c88dcf1d1e11ec45f80090d9a1b443ec88f519fe112400181690a7a195c74f808104ad05a6199892328be17e4531928303a2073c7a783c506a213f205dcb7d0fbe2de2040c65700fa020465288f11b9620ec3fa8bfa80133cc44668009017605a47f785e50cde3b9407c80dd2b5a191424c831b031623d40ca862b0b4a14143579067001d0c6e210800902d223342f2866f1fde190c36883a904ae0c6c1b98abe86370c6c1ce8f31001202ec0b48ee5119a179433780f91fde12644918ef903a239fc6d9800e8c8723342f288970cdd0dce3228fe30c0a3fca18dc1691fde23342f2866f00121b448f983731d1e03e483e95ad0f06126436a8df70c8601ec18a8439092619a4479831b05ee20f41348a4700862532321c3a91bee1b44321948b04ad1b463f987e517f5190e6fb859b075214b612b85071fc50ea679f8fe286e702ec8504169919a32f41b9864302d2041c1c1823f1d1e1d2c1be80950a5a141405d80090a6a3cc41d48107070608741be83851e621f6446695ad0da22afc4fb84208da31e0c32e804304d245342a4416991ea190c1b9852d0a0a002479888cd102a003c1c1837b05ce037c8158101070a1d6c3c78793157e56b4747865d00864ad42a4812320861654681816904ad0ea61d486b9118a343a321c3730a5a190c629466381ba24a2321c42b119a11b447a866e8c171ad435c800e8aab1ad4007446f8f2608fc3a943ad912e095a1b9c0bb119a419c84485a48177233405d8f3080133cc46e78009035f214c55340099b9e00244668f310a421e443a780bb90a234e433740099e62373c3c88009017630ec76b800e8177108479887911ba2233405d839d035e3d9c4668cbd0cee233c8f988cd059e1b420d7c42b08de0dcc518866e8177198c1d640099b9e002433188cd0b4a001c33788f508560df41d08420801314146e780091fde23342aa80f91d1e2afc3d2853d0c8641f4ad6801f21963a7c3158625035e52c401980bb1152182c3fa87f30ef200ac03194150e491e9679885fb0cc623343c887d90f4a2274486866f11ea10ac1c185a5048e3c5e359800e8f4b198c4668f31104221443a6866f1cc60e0a331c0091fde233479887910fb2198c28285250a423c5c55f907b2b5a060c3d28cf4a0f7037c324862a9e2f03f4ac293be8cc73cc43c8874f1042214446688f10cdd002679887910a4e3744004810720f5002646687d91e6200242939011157e18cc7f1865f0cc614f4ad6868711c647cc66c842080131e442938dd1035230ec3a9824706ee023478b8009142a17c436489292157129445045559e621f642aa839f084142867728f308aab08fc93387911d5e33740d2800f18760c04a9785550aae228284dc7df0fe62a5456e8a472a5a2df217dd5c705f5422636186bf001d206644f881910d932165fc87df180917964668c84835f2fec3f287e715aa28fc798886f119a3a7c0318d9b13c206bc2f28d03197906be56a8a8d17f6233436f81af0b4a001c33791a711e141364918c3b23ea4132842cab319b141f645a8420a0f730ec72a8104a09b30ec0078333113d40ae295852d020e56140824fe7919a16927dcc345041d343610281488f8b0eac3e24cf18c6603fc16b489b95ae003a3e2c10119b91e86322853d11ea225c8008fb920563a7c12b449d8676228224cc6450a7a52c474f8fb9093a400424c453da09a2faa24ec8cd2a6d126632288f1112e23d4798886f119a095c8bf91df1bee11240ca86df0d9a18ac4ab853f0a7a12645fd8a3f17222fe45bc87e711363184013898d133a438c74744998fbe1fd452387a084af095c5fd87f52a89095e3f387df2a8503e69af87d9070a33c468682571d1e3f9c06e95ad071e1b3424c8ef91876127466c83bf06f6003c12293bf0a521d3c2d2828301f1127668682571d1e0374ad6838f0d9a117469b866e89333f9c12b8e8f01ba56b41c786cd1a1a33c41c2935f0fb21f144fb873b1f5610ac22e91690cde))) (q (q (ReplayFast.packedGroup 6 0xf6c5c288cd14ae2a945768bc70232234446a8b4f0fe61fd41f683f71b360f846bd84910e2a139c33c931a8d9b425c1108d190b7e145a33cc1db0cf24802248c6190c3e181c65e861287c32714601868314ae2a947ab892306720f84a918dc109822cc46d98b6b08560d0c67d914f043e3f3a1f0c1c90df231a49dc417587663b1208cc0dd029e307a057c9c518061a0c61940118fb239b4008403d97ee19345e34011969e00f44ac80111806037460f86d10fb20f6c5c287b5119a02bc2c0811925aa1acc16888d082330ccc1738bc7082e058c4668a5715da183c46888d318f61a3c16883f512a624f449181cf2a4626644bb8dc1098236cc14d8b6b08560d0c463836a815f00f44ac841701ba307c3ec88cd0d0241b40ba88d105a2248c35786ad001e0ccc7c28dc1076651aa01ec01107b62e144668c7f169e0f845b58343007a1abc3408c8b0b061f2c35986ad001e0b9c5ec82e116d6037460f8a5715da2f1ca358f7f076630349268fcd01a500f61ed8b8507c22dac1a18b4f01ba307c00888cd18fe295c57686af015e207c35980732756003c73086ad05ce2f645e3946b1efe0ecc0e88c0d007a3f9a057c3db170a0f845b5834301ba307c0088c0318361dc43ec8a57154a2bb403881a3092204640578bc70c1e3ca434b43e1969e233463f83db073a1abc1f086cd082a0b749268a9701811b367db8011103e01cc225ce6119b10f861ce80110d5e1a046458fb70af6105416e8f1902fd0f6e22587d907b60aac22991aa87b7112c52f83db0dba26f42bd87ff0d0231fc849815a87b7112c3ec88cd08aa4b542c088ff0fae0f6c1f08e110d99297e22582ad14be326464292d518d21abc63f4c8588aa541a52fc7c70b02381c637444b889654248e78c8508aa160496a444b919a112c1688c7f11aa0fb418d8c690f9e16047a2800e8897112c8028f5702b6297ca8286cca02b0aac22983e28897101c22550058b06076446f8f569fdf0cd403b4a5fa39e297a7f3c139027a19ac0284fe38076003a7cfc9111dad3d9e5e087e917753cc674c86ba9e5b240422f86ba9e5344fc4574efdaafa3ca276bcdf50d753a8e3c991ec9d1f2b540998ad89d13001c54245478f06151a266c4cd20093a16199892303a23b14261916525b1395603a80710d51382639d91691f61373e1ad8dcb917608526d9c0dd183e2cc41c28395098a2e724e2c8bb138935b60278efc9acf026c0074d1b96d60e3c5984d158f260f72671c21f06d932f60fa8aed154a031c1ad83b107662cc49668b1081c70b24962802b01c6189a652d49d01893216229949f0af626f263fcc7f18364ca461082d11c4931fe8c08c0298f71c14628c349115d311e1df94ed06f92afe0b5816f02492a5e7db8e38952b213c3e8829f268d298e17f84ba948f06e41c98122946307246dc47ab87c61eac0d0830b0ea125361f1846508c6003a494c099012a1b4a475cf9f120123167518b30905f345455992de8f031e0418e87f11b8d20565f1882517c11f9697c8c0a8f4b04047d891e1055a475496985cb0fad1e867db83bf001d1e3e42487d08e8f035406246d18e2222fc7b7875f007e3032366c6cd21ea1a042e5800e8d9b056463d466f8f3235a22f2c45d074e074481e84bf05b63a222e8d5751ec2228229ec5270f161d546b081f11ace1264abe85d121123ca435c81a303d20fac5ba449d893a34a2271cd290a4e127682f878b01fe174c97444219e1623ca1d6cd4120390de6417940285f70c3ca1b4283920211a435d42578392003a07cc8cd197602064668cbd117e00244668d1b05f6373c79882570a7a17ec0b491f3050600243ec88cd01023a3c07c927306f234b41d6843b23be23cc24988211e590de604088cd01f20bec6e78f3104ae14f42fd816923e61f641fd88d502da12541898d391141020612b853d02d247cc04083970bca2afa12bc28302d247cc91e86d11a5a37dca47825681030a0c24e8253050605a48f9923d001239f43688f3110de509c696808108760de412b8abf00ba014c1fd81b309c50206141816923e648f467186d11e6221bc4408669244e318412b899d23be02021bcc66f084205a48f982831a5a48f417d8dcf0da23cc41bc843b0ae6095ca47853c8cdf0edc21045e585f6373c0b491f31e6223341c2838b0d9a10842b9c04b18a217ec33583bd0ada135c06993bf027d0bee2f288cd0cde05a48f98df705f514b6467861885f70a0c0b491f3119a0374ad685e50cde48f429a800905f639f41d186d10a590d463a082f70e7905a64668cbb001239f414185732b8e23340b4853d1b9e195ca1388bf19c63cc43ec87470fbe1e3c2f2866f11e23a7c47a8821202a0d44215909b23be1b3436f8be10baa0f74257889d11420f8c19c8333096a2a5c158478f8506002473e88cd074619bc0038be08e8f233465e8bfb1e360a0a2b9c283119a1794337849d0ae5190e332804b2bda38240e28f83001d15ce2f288cd0cde0a0c0048e7d284e23ac0b4853d119a179433782831a5a14d467186d11e6221bc3ef87f515ba15cc27e91df18c61a340b588d48ae705a429e864d1fc513f66968e9f20fe1b7a24ec75f11d512663648746878b248c19d8372875b002473e8283284e338c3688257202a20e45fd43a99a7222721b9c5fb20c50a0e0048c8482d323342d28f311246) (ReplayFast.packedGroup 6 0x18b224dc49b0d751e261428385096e2ac2316c82104062ab404f80a510562b6411f87591a2614143cc85491581176e1018aad0ee21d9474744b78bb612dc1f045db84062ab4051807d00f601e402b8053014a01542ed88bb2a8618b43d4879915c2342443f86d1216a20ac3ed8ae915da37ec56e462d80aa015c03c807b00fa014c1018aad1176550c2b98ae10da218b22edc203155a1d6c2b98ae10ee20f8225bcac515821ddc2ed4285870a080c5568285157a0e5c1c58aa9156a2ac41d6829e850b0a14560865115890a161018aad050a2ad41c88ab101b22aa2142c2851592080c55686f91552012c857428584062ab4324864515522b0406c8ab08407037457287891592080c05080a5050a1b7c568428581ba2b9425b8399155201e403d805500fa014c02b82851a121db43c48ab1072a2af445c8ae9050219ac0e8886b15c243ac3418923070a1f542158d99097d21ae6a5807900f6015403e805300ae0a1468480dd15ca1db486a47d591ea352a3c4c0dd15ca12dc1cc8aa9071e2ad45588d4b1a6e27da25bc07900f6015403e805300ae0a1468480dd15ca1db4051809f014209a410e8227156a12dc55487d5157a124c215878907051f5603c807b00aa01f40298057050a3424051809f01ba2b943b68269044e2ad43ea839d15611f5625b8aa900f201ec02a807d00a6015c1428d090146027c06e8ae50eda09a41138ab5043a02841bf878981be048c37cc655158912de6a588f500f201ec02a807d00a6015c1428d090146027c06e8ae50eda09a41138ab5043a10ac3c48ab087bb21f44158d4a850b2ac4316805500ae01e403d807d00a6236caa180dd15ca1de41ee81f5050a488caa243dd95620f7445a8ae487bb015402b807900f601f402988bb2a861de414288b915d203e425b80c707ba55143688ae1158a392c8888acd15a22b043568ac90df2421c7af46f98d6630ea36ed40b157912de31684b715520e641ee805500fa015c03d805300f20a14aa2809f0142049445d954301f20f6c56287790e023c1225bc4b7157a0e54a05888107da0d6c1d08ab5086e352a25bc05500fa015c03d805300f20a14aa283b311720d6c57488bb07da36dcaa143dd896e0a141ee862d91722ba21eec05500fa015c03d805300f2551445d954301f22b147a186151b250f6e07c88d0850b53145748ab107b622d45728679158a0f7431d865115920a1456043dd80aa015c03c807b00fa014c55888bb2a86531457483db07ba18b412988b515ca19e4051809f014a1b445708849159e3f6c4918e0d043a1414489929500ee09a42a49239039e0e1494d8ac1154e3edc25f46d181460294869467995a218dc562868720ad18de3268ac48c5b18b4245c48b15c918b655884b78ef20f82248c0e902450f7655883dd07c322ec56a43dd89162b94a628ae9014602943bc83dd01462af42458ae5072a027c3bc83db07c1122e45a8ab0882b1fec3c743e184d2087456743dba98a015402b807900f601f402988db2a861d6c05180a515d20f6c3c883dda1a62b821edcac500aa015c03c807b00fa014c46d954301ba2b943ad862d15810c0e05180a1085a122a172c3ed01460294a058abd0832434c574429f9592080e31d8ac482af1d64965837e82a3465c191414fa16a21ec16191848233234c64e860f07ee0fd463d92c4802300445a740af8da21dc460d40118232004405781d907b6037460f88cd02ae080c10693b30af64a5403b80d502a206240a781ab039e2fdc16886da840702bc0088157297e04641d881d9040631fc35992d5293e15ec94a835b298e035403b4203815e00440ab94bf02320ec40ec80dd1a2a0cec01f828904061054a6382e507ba0942101c0110232055c1d883db240215ec94a83e106b5055e08c83b10022037410281571a2a0cec14481f10faa15ec94a885704060f820abc20518fe1acc3578e4d1ed64b5208cc011015e076408c8c7f169e055c3e787d10af6160425b9295053d055e2488119002202bc63f8b4f0d5e21ac181830903b218dc2bd92950cf20b947b581568cf32d3c95381f50922046406e8c1f1836303437f8eba8923004408c8c7f0aba124442f8f16853f1acc96a829f02ad12de35992888923037460f83db170a046460d8b4f00221f3c2bd92950fa2157463f80af03b2295c5528aed11762f1c60194450d5a2f644f6863b1c4a31ec348868f213e0f745b58343115e1c0c21743dd873a4b4466c835b06f607c405f415780ee03540a8954e82332d3c08c801110921f3c2bd87d10aba02bc0ec80dd183e4a541ee83391fea0a7c00781570352069c0ce9089018a12ec069839d28d50f7608c801110921f4405783db158e0f8442493470f9e15ec94a81d9092254940a88dcf018a0ecc1ce92570eb1046608c8011015e076406e83db169e0f741f086790af6160403b929509224b54a928c69066605446e7889f096e062233cd06d2a4a4802248c077252a05340e1818887c3004405783db119a031c0ec946f0af6160403b80d52a4a0254248411981ba0f6c5a783dd002202bc466807500e20ce494a93cb02320f84063946f0b021244427889f1142248c2ea8bf705a21b62248cbc701ba307c00790890d662f64168917a87c3004405781d9227a2a540078157018a1acc3618182815f271460180dd183e02bc36886830022)) (q (ReplayFast.packedGroup 6 0x10dc53a840504da29e40a7864d02122a241d98ddc829f0a145488a7114ea149c45d8a8d080a29f450188b907c62a843d3805323fe1d643aa88210f222a6471287e90d22053c469426d87ba2a7401880370ca2151c276826c896f1e6424dc5270cca33c21f0c91107c1122e3bb893687c327bc2f243dd916a29a2181c0310066196c7e0429f87563502142c0dd153a00d401b8e93050329a4136c8bb151909461a294de84071e44286417796ae18ec5ac40a5807237c40768f3f11ea225c1b190b08147299c23a830f1dd102869ff8ba10ca22ed204fc2ad054a05540a5857900ed01f604a8097129a068203dc8b12a1501e63d491ec80af51742e188a480ab1fa45f540538d1e3e3201cc48b2702015402b807900f601f402988db2a86028c3b88ae10ebe2b643bb8ac104062ab401c8ae9013e2af419d89230cf2378c1e28aed104230ec3ec81c9053d027e01c8ae900aa015c03c807b00fa014c46d954301461dc40508ae08073015402b807900f601f402988db2a86028c3bb8ac10ee22b842fd809f04062ab43af8ad9047208f43ad826d122e00e455e8177113a1ff44098ec9014a094447587aa84a3015402b807900f601f402988db2a86028c3b88ae1122e080c5568777158200e455e809f043a09b455a82850a722ae2052c26d156a0a141f69281014905de02a805700f201ec03e805311b6550c051877115c21d7c56c88510db902961818ab88147352c69b849b013e087402a805700f201ec03e8053014a55146a58dc315b218b455e80a315c234e402a805700f201ec03e805311b6550c6db83ed04062ab43c9809f047a0cec566817715a213948448ac882ef248c26088a503920a02052c285013e08741368ab5014a2ae452d8d4a814b0f7455e805500ae01e403d807d00a6236caa1809f043a02946849339104209b47a580a315c2080c5568251260e332c2048ab107d205dc42b425180aa015c03c807b00fa014c46d9543013e08740528d09267220841368c6f1c0609421eec285013e0874052826d1e962ad429c940b096e347c55c40a581462b8431b809f043a09b455a8285014a2ae452d8cfb15da10ac4878ce0814b080c55687930676375c7ed8849013e08e411e9573250601dc0528ad109ca2b2491092be814b248c0e788a51b720a02051c05500ae01e403d807d00a6236caa180a3014a21fc3f4849a85cb1d9432c429f91a635f447942818be6003a04fc09f15920f8456886ad1599027e1ee8ac10c8a18841018aad013e01f403d807900ae014c0528055053e550c3bb82810a9214143aa879315c228a4373429f87ba2b0432283e115a2080c556809f014a0a7c55486f90a921dac3be8ad915c24c448de882115da23cc316842b05c91be61018aad0a0a143c9738ad887c30f7456086571f350f761f08ad107ba2b641018aad19622b24272c6411f350f861f08ae109ca208447086e78ee242d236ec62d15d913961018aad07ba2b643cc875087c3080c55683dd15b21e641f08c3b0ea10f861ee8ad909ca2bb41f089230c5a2af21f0c3dd15b213945768d3904062ab41ee8ad909ca2bb42fd92670f322b3c1368ab5220e378c452889d255e2af416e8ac9086e29646d783e1155218d40e386fc8cf31ea42fd8e830d750f761ee8637957a352c316c26d156a10dc25b40a184da2ad414280a30142124c7c08437157202ec57643dd814602943168ae10eca0f72316c49b0c5a2ac2248c33b092118b61018aad06761ea403e807b00f2015c029805511760ec4aa182890ebe07d464e87d9078a19e201cc039078912de142888089230eec61543e184062ab43cc82850146028414f84931552036c55e408f811e01da172c41f15790a7e1368ab5050a027c050849084db2ac41018aad073e0a7c13684b7296109ce1cf823f25821e646da426d84da2b4414f8f9a84db0a7c03e807b00f2015c0298055158a09cc45d954305ca2b0413681070d6a18da172c09f014a13b43bb854a84e70f8437c8aa9053e0a1404f80a127e609b6554829f04062ab41cf8285013e01f403d807900ae028402980551a1634243af86ff024a031c172835b117207d46648ae91d760874136827315c217ec37342e5850a0a7c3af8203155a0e7c1f682e515c218b436e46f995520a7c1428203155a027c05086f927e6342a37ccac1053e01f403d807900ae014c02a8d090ed60a0231bc28504062ab400792b908563edc6f9429f853e1be4554429f853e080c556839f075a4dda24dd4c515d10a16558828511722ba4568863709360a1482b8ad089371a1c5624285870a080c5568285156a0e441c58ab115522af40e8849b083e10ac2ed88f515d91b462d78e3511e5176e4918f308937080c55680d915822b843be807d00f601e402b805300aa22e457488bb0da2550a142c285070a028c052878915520e5c5588abd093618b457085db10f918b624d8203155a248c4f788b915da2ba40b4862c90d7214c049416992460cec479842b194e2adc25e81c907da31a446981690fab1e7c692462d9246080c55689ef15da22e4574833b093623cc2158ab7097a17e41f691371145126e1018aad1042126c570833b1bc62b04027862d0eb61dac6b58ad88c5b080c556849b15c220846f18ac100fa01ec03c805700a6015487288bb2a8613b4562449b84062ab424d8aed0bb6) (ReplayFast.packedGroup 6 0x1f3c63488891e0509a61d9830311720f742fa81d10cd639d42d085af0d06036420284bf08aa003c2e98a15113a1e7413480c70f9e100e201917b08332f1c74a8bbc88072f6493a8bce87bb19ac94a801103a21b5416e80d9076614d41ee85fb21d609fc35488bb01ae09a21eec8bb17d22f2401880391d362edc31d8d071e7e2c845f38be317ba1c4c75c9439062e1fa473d89dd1b36178c85143d997922fa45db8d071e7e2dd401880391d360d0c8b38be71cf61a5c5f1436797ae45ec5e2426986b604f4a22933d07d105961e983d902ca02da008c2dd07661abc359800f060600444c388b9184233fc5c18405202900461d986af0d66003c181866b03a2483c02082dd006e03640088cff11ea09a4202800284d310ac1da84bb16e62c5c5b88b7f062637c43bf836704d10ed622983e305fa12ea008c03900620ecc35786b3001e0c0c06c8b31178e00445ec8c1b27ee30546f8877f11a623440768173028e4a9a181c66b03a217ec74290ea85bb00e4018803701b20ecc23d8b1511722da418182dd076a2d6c0038b6b0d5a23c447a889716b23c740bb83dd205249444dd43efa2e649ba1eec039006223541fb8b5711a20b341f68a1f16b23c740bb917b1e7e3ae492880c71f4231841ad88f3188607d480343b596b60b74341800716d61ab433581d121d62d94089853507b90c0e06c8b150ef2209a16ec8b916d2036458a847b188a0c0c5ae8b570c9a044c5ad800716d6363c46a900111762d7c3f98483052e2d6201bc47b006e0e3c16e8b5d076a19945ab8b5916b6001c5b5829708050ed601b838f05ba03641d983b507de2d6c18188b9071e2d745ab8b69188a10646c74483807200c4166886f143e14d45af8f7522a22d8411284fd23be29ba20cc7d916ae193445d8f7508320d64a22813d0fa2037c634923f01fe2d6220cd13d16ae0d6c94d80c7152a186c88c86c31e390c0e5b288b916d2311418143ef806e0e3c1f7840391722da21f7c1ab006e0e3c16e8b5d16ae19347bd86da876b00dc1c7841916d20b741f68c4511a90b7601b838f076a248c5b282dd16d6044c29a83dd0d5a2d6a1eec03900622d5c5ac8f1d02ee334479f889724a204da1dac037071e19ac45c8b69076607441da8b6521d646a426283391eae2d6a1dac03710de0e3c1d9866b1172074406c83b5252a17d437e869916b50ed61408cfd1b0612fc9f881a9223217143578e550df90c0e45d8e2516bd0b7601b838f1a890a1648881d11e610a0626282dd1b0509fe33581d1124643ac74284bf00fe1aec9c181a90da5076672a8d82824307441d986b91cea1ad42fa800f252a52ea01bc0d9006e2c7431d8b1f0c9a2c8c35681d880ff17ec742860a806f0364a12807f117600dc06c8b25163a2c5459081211c4a2344595808122a24d0c8638f63162d04860188039164a2c840038b31119a2c7458a8a170a6a22fc34186910d1e1a1c59181d10cd61ab48758b1f218e2cacaf383b511a63cfc9288317127e310c4f0924918c100de06c8b1d164e2c840038b3119a234b45958037006200e45928007166233445958a1711aa234416687d9010254949a1818b162e0fdc631407f8072036445d8b2500fe2c5458e8a170766048445c835b165e07d4a2284db03b2001c598827f164e49c437f872323b61c9404084e71a5a1f444108e9b0f2d09fe06c8b1500fe22ec1d9812111722cbc1ad8dcf05b207640038b3109b651140fa8b2504fe488c59487d10aba208442f8c4b001e03ec9c4427f81b22c743ad87711ac22cac282852702ea2c7c80b8b2283b3036459041219176036403f80c701ae034c59080390062036445c8b2f164a2c7458a8a17117e001c598812103b22cacaf383b519a22c9c29086ad0c1e0c5c58f861d1e7e494426f895b15261f0459441d982ea0ccc8494121965e2c9458e8b230d0e389459588d101021f645518a9503b2003c6bd9221258501fe45d80d908322cbc1f68b1d164a234c46a95e7006f1a0c3438b23006b074482340338efa36a2018c3dd153a0a145488a7d1d1201fc532848314c200c453a839706062a242018a69006629b411f88bb073e342c9608a8d020e00dc53c8527255e055c35a8c3b2ad500ce1ee8a9d1d122a940188a75006a00cc2454031850229f41ee8a9d0906298432a807f14ca3a245528285152200d4018803307de00dc53c852705aa29b41c88e6f06de04840918a7114d210ac06381ab080a0ec41ad827f097513961d289be891710dc6c0448394fa0a14548807f14ca100c25b8a79050200de1ee8a9d0ca200c401b848a80ff0f7454e807f0ef20a02201c3dd07de2a72136cef9029f30ec959407f94fa0f7454e83ef07ba2a741428a9100fe0e3c1cc839514da29845348a751d6e2a1203fca690072053c5368031006a099c0fa8269058629f41ee8285152201fc0198a0304da29d41ce88b915422a1475b810914c2048409180cd018e0d6c1f6929511aa162c343893d080509b67448aa504da0b3c538426d829e29b4018803504ce07d41348e89154a0f741428a91006613944fb810914c2048c1368a75090623d2136c40504d913962318465001e1afc542426d873a476493f91f708a20d6c1be824523a204120a7c031006a099c134831304a63a245528a7d07ba2a741428a9100660d74737836d06de29c453488ad0856)))) (q (q (q (ReplayFast.packedGroup 6 0x1b2424c86cb08be08540e58077065612f44878601025e147c31888c102c2082409a80e484130d6c10480c4825f1994319812f0035085624c845f0d92199406c83b3097e12ec487832b0c0201dc06b813d06b618c42b1821391760aec10a40cb82f2004416e803704d2072c03b80cb039601dc06c83b3117e1b2424c832b08be12f448788fb0c02093419583b30396199445f81270c660b4c17082130412037c097819f062252742b28c4d043a137c620836d06864fba065c1c502f222e40088665076622fc0658c7f124a1b3c47a85230856049c16c84bc849b149c92040cb838a05e400883b30672032c36786650a46049c17087cc81970ce43c880110eb605e40e2866505ba03641d9888d094e221406586cf0b96049c16987d3049a0f8c8f2424d99fe2fa2093c12706b5032e442879d0f221414291833f001e032c14e824d062109a645c80110cca0ecc45f82690a3e148c2ac83630282050c07f80d7001e01dc1958209097613149f8845f111a2492134c1791172004406c83b3117e09a424c845f097e12ec14288fb06564a843ac924084d309a41598285897e226425d4269917e31fc4928223916623d20bcc8bf044657bc0bc4223876609a414292950022199445c86c304460d8c35f800f01b205e419984bb08560c3c1a9807701ae373a1a9c0072a3e22ec47a94bc8447004433288b9000e09a4142929504461b0c16e80d90766006445d849b0a02158c1a9831b076a17c42e38ce4876b180400795250666224c262431ba4e6479467f94bc8447001c00882dd01b2141429388bb067e0c6c111428584d20a140bc436381a6527409e428580220ecc142840506a70ed48444285802235742fb88bf2bde001c008866505ba03641d98285027a0d8c2b1850506a50d8e0398e610b3e16ac34042858bee22fcaf780070cca22ec19f85050ad604a43194269917222fc0088179050a00442938505117e57bc13482dd01b2001c1a9c8bb067f000c9398cff1c510a16af782690cca0a142fb856b054f04bc3194285839619941d992950d5601dc142835b041218cc0978e61293a3ddc2b442858cca049e093863284d307141119089080a03641d9845321ea0f8c14e82ab054e47146e7815b026a4c82111c4050a3e148c007845321ea0f8c153815a82f300448448007117222fc49282dd0766088c0bc800718fe526424e8cff0d8d088e45c88bf124a31fc00883b30a4e52640bcc4051e9d004645c803705ba004400380d90766044c29a82851a660d4c00b88c902f210ac22f8461001e2dd42d988bf184614741a18cfb06d6087493392531bfe44ac07682231d3a00e40188e7b12c6033c1344223844608b45934179800e23241f6890f1a6622fc61184bf03563d6a00bc90f000e0ecc2028cdb08ae0cfc0bc84bd038a0ce400b801501a6373a1a9c00717c60d4c1b143d985fa28121b1c00717ce2f240038d3308f62edc46a88d10ede09fa1a9c0391a6622fc611851d068623245f388d1213e0fdc3f78363176e341c1a94363807228cc5da835380c627241f74285800e03641d981d112220a141a983ed252a17d47c9868311aa2f9a1a9cd8319fa0a0425f93f10d750cfe2028f3a825b42345e94011807200c419f801105ba00dc06c83b3022611ec29a88bf18460d4c45c812d07b253ec5008e9b06c6459c38683dd17722f146ef88f10d1a1a2c41d91a71a9e4ea21eec0390062459c74d918f1e7e1814683870f0e0e24fc4ad89d1095e24e21b1d4fb117e308c45688f506c6189a1ecc8bf184611ec1ec83dd115a0d0c30d80c709060d6c45d84030005120e1f6840511aa2e0a096c8bf184611ec29a812d07da101424183d911aa0f741a18b82890733fca69412d917e308c23d848307b233fc47a94d308560c6ca61926907ca056c09684f51525120e29a88bf1846120ca7d8f3f1d36341c30288bb091618742cb84cd112e00e40188347068a256c621825113ca139caaf44cd807200c479f8e9b1a0e18148b3918f099a39ec49f8c4313822744279901f0dfe12be07690da891700e401894fb117e308c79f8e9b02e2122c8b38e7b12c640d4067448b806200e40b88347019e258c44b8e7a890722ec1ee88ad0686186c00180c706b6100ea228d3707c50f7601880391d36459c1ee8bcb17ea28ec79f8eb911aa2344a1c934887bb00e401891671d36400473d895b188627044b783dd14662c7c5eb8d8f07de182480c80f319c50fbe30c9157099a166427943dd807200c48b38e9b200239ec4e0918f0db218146838de5099e45dc05284f287b32ee45e28e9b06050d4e08988b900722f645e38bf714ae22fc611847b05a23084a0788d5012250e452082cd0b323e5436d433f80220b745f4811308f622e445f8c231a6623d42248be717b60c0e01888971d3e159a134c61b176d004616e803701b2074400888b907ba01d4134892312520cfc1d983d9080a12ec159c42b189109fe01c863b1a0e0fba134c8b907ba01d400881d105ba00dc06c83b304d2360c20283d884d30ecc00888b907ba17d4134827f060639d42d085af0cd607449988075080612bc2b185d319ea1b4c09e82b310923d6400c920085670d4c1598ecd0a421d340f980d2880709a41d9801111720f742fa8e7503a219ac2d085af0d060b7401b87910906100c063813d01be2fa47d480028907) (ReplayFast.packedGroup 6 0xc142c341ed83da092a49fd0d1097d24f64ca827480af0cec3c980570e9d24e672e88731b1524d65cb838b16c924c61d593bf06fd23fe10989a28be325bc13442d98a4a17c42b5428d851a0b64147419d9f06060c07b819d028123ee4158c748c0318046fb8be88c0303745f2850717d228dc4788897049e2cfc47d8061111e180447548fb946e1be4475c8bb17b923863af8bdc91b722ec59f45738f5215ca03fcb8d03a20ecc5f38b2101ba2f943bc8bb717d201fc5ad80111746014427686512a2623243308143018e187c30e86911152181c304802b1bb523265db80dd17ca28dc5e4851d079b3a6c052407f81ba2f945c681d1176e0d7403f8ba300a213b432890af1792147430e80c723ce3f9a03fc0dd17ca2e340e88bb700fe19ac8758bc90a3a1a0c79f863b24a2455c47a889711aa0f3434b48c7a77217cc2fc8a31001d230641882748c9f193c2768d70917f167c10448b59e1a15e2459c2dd1ce122c68658bb69133026404a80f6872709a44c6822e8277071c707813a824b292471840f583720e4c52380f50249222603189c8910b06a47ce4881820a4782428c85d0fad0c9e2368326904f093c85e48139a7a30ec81b800e8f831df44a587c11b8d1f4e84c8b4e8f9b2fac5828f2b1bf11f060d883188f6f4c3c59245c181ba17023d7c099074a3edc66b47a7a37243d23cbc2c90f1305cc1954755983e300c99c8c0c8b831704608474d9f0e2d2a386c1b7036232cc10446f9a122141c10442a3854601da373c29d04d11b765ef8d7717451b3e7928bbc8d9713b464f87210596170a364c24f0411094694184bc823303a41c6836e806300c412840a58062029201cc03902311ae601c902c81c700c401c80e28d5700e47ca46a9807243ea27fc031007213fa1bcc03100720de227cc039006213e234bc031007226ea333c0390062318a32cc0310072403a12ac03904a918f601889e485bf00e416f4637806238fa316c0390c7909e6018803904f11806018803914e500860188039004117ae01c80311879179601c8031190504de0188039026d171e0188039223d170e01c92c480d300e4034442f806200e4217402d806200b2255c031095516ae01c8696845300e40188228828f00c401c81468b4300e49a64059807201622cfc0311b7915e601c8c5e863300c401c83188acf00c498d45658072445a2aec0392309156601c8031184d151e018803929e9143601c80311d6913f6018913e89e300c401c91a6899f00c401c8fe0899b00e483a44af807248c224ec03924dd122e01c80311db9120e01c926a88d700c46b7402b806200e4015425b807200c412d44618072356a22fc03100723c1a201c03120310fbe0188fce87bb00e47e943b58062407a1a9c0390062400a1a6c0310072199a19fc03900623e82195c039207d0c6e0188039205d0c460188d4e85bb00c47be42d38062413a15dc03100723e5a153c03112690a760188938850b00c44984275806200e46214269806200e44ad424f807200c473d424d806200e449f4243806200e44a84087806200e40434215807224f2109c03912a5018e01c8062842300e44a7420b80723182104c0391b35076601c8d50833f00e46404179964e3344595416189e22342097c031069904a6ad58fc31649049e911812680130024468412798022f14aed85530e49048645192d90679042e1bf810b06f50396a538b8081975254606407197022dcc8658b70806f1e64121401591a209d43f4928a8023004400a86b70037004400a801b05ba00dc03884050d5a149c5f48d7f16e901c600880150d5a1ae435a800f17d2006c00883b301b200540e8852711e220843ac8f69261a298a00dc011002a1ab400a8011076601fc00d840500e224445f486b90d6a522447a800f0556361a03fc1d10cca01fc87540719172074406c83b303b2048200dc01500221adca4c8be8802b005445c8179042100560bc88b90022199416e80d9076601c400d835b01961414293851f0a46034c45d80e5026a005409392210d960cfa093c00f0d9e243c74c4015a4e601d445f8d83124a1b2c00a40e5a4e614140728015038a03fc0a0401580e6005400790f51ed6000c7fe834302c24f2494487d70b463932072c63102820714367800f121e0ccc3db40cb8766006c1ad807100ea004445c866501b222fc093863301fe04a40658363117637243ad80e50aca137c2d6859f025e1e44142842b049e4b4c0f987cf060e12649e1412f9b061ebc49288fb1ed21262072c5eb0bee003ca4387ae819713d498f8564803701c403a80d91b9607d410581ef03da0d64038807302f222e4008866505ba00dc06c83b301ca005406583e90932117c23580030686067c318801b255a1d6200dc8bf0cca49cc3d7812f003612ec02083131ffa09ac5958b2f19ee2c920cfc46b08be199409e8d290c6649cc2828ffd02c24f244308df509720c420b0c8a91b762c82072c1c501fe04f2065c01507d21b3c2e585d32a061f5c18d407182f2004433280cb01ca058403881c50d9e0a9c7c1407182c20044332863302c200440bc80cb01ca199406c83b301fe1b3c7c185c50252158c1ad821307660d6c0bc807105b20b4c0cf84bb07d24e0a0b0c01102f2032c07288b90cca22fc29183b30d9e18c40e281a9027a12fc25d80d714ba2492072c6650766)) (q (ReplayFast.packedGroup 6 0x1ac7978e250b260d1a035c0dd17ca0e2c23d88cd0d4e0d142f4915b085611f45f48db717c2216c035457181ba2f943b8838b0fd215c42dc887f0b7a17a423e8a6f144901ae545806b05561aec49745bd9c4a0d1c2d2c68f176d0d1e51b80dd17ca1dc43f488d307f20e2c7128173068e45bc105898b0b4a32742de823106d211f421a887b14ca21fa2dec0dd17ca1dc43f48eab1ce216e42b8434781ba2f943b887e911563894469872302e636141a3457181ba2f943b88a37099a3b841fd83f90b7a34ec2b845e98d4e0d141b445bd8fd2365c9118f430e0220a42cb82091326274c26587c303be0a622b8ce250ee20e2c77083f907f61fa42b888ab068a1c8c7a885a58106170a2b8c7e922de211c2f589f513f610d4105899106d229ac288c6a7046113563f480dd17ca1dc451b8d970e023d44457860f0f110d1e06e8be505921fa43b88a37115607841a38e250e42171c7a88788898f458c00844b382de1572256c9051bf60a0c43388650d75083e45c8b3e83a728dc165821512d2082c4ef820913a61c7c38e8711119a169438b87df17c62cfc0fa85c307de094c30c852d0c3a22bc34186871c5a031c05a820114f20a145e48113226a131c0268ba30cbe17ec8a88bdf041e14142888dd50a0201cc0e990eb28ea12b46348e68895b12b4259835a83a72e340e9890d0c01083e26a8d1d0b7a15c2100c0dd17ca2f8c46982cb146e08544b4820b13be08244e987d90daa23343028201041e1c443ef871d0e2e18742d288af03c202d42e1828514f217a45ef8849226a2e8c3c885fb113a24344918be9148e2e32100c2cb0426261435c820103c21c3c8c7420f946e234c165871f04261ae44c2820103c2083a470cbdf1176238254ec0dd17ca0e141ca838b16420eb45ad4a9981ba2f94328865517460044580452d8e3e14b238cc4e70e3200c44574a97967e2e3416480dd17ca1dc45468ba30fd2183c1ae8a3700222c0432a8ff300a608242ae8343115e1c6464484fc951b1fa406e8be50ee2183c0fa8a370ca213a446984ed2222362c1f682c90c3252a406387050e062cfc2e1802b06b6020c0648b8d07662c020c9c69103260d7429980dd17ca2f2431d877100a61fa451b8fff1d76234c5d18a8d07220e2c59f8b0100222e32546c70511561dc431d8837151a29f4162887f152e21ea54ac53301ba2f945e4863b0ee2014c3f48a37071e20dc71281930d222a5462a8fff11a622ac3828a8d058a29f4840887f152f34ac4134a9581ba2f9431d8a3703f207f4546872109ce10ba546c63b0e0610ba544c0dd17ca2a240418e24951303745f287e9179248d45ba863b151a14cc0298a371642417410488d1167e03745f28e2d15122fa47de8df71e7e093a549c0dd17ca1dc431d8a8d0fd2183c0298253106e2a4c1fc82ae95270e2c3b88a9194fa122a546c69122e62892544c39f1c2a1aea542c00711de2a7c59f88bb1c4529f60778df094f31874a5480ce94eb33cc75c86c894e70eec068813894e330ec8934a6daaea0ac2534c3771b69081e103878d20a128b642488a093130aac00743039a020c0a0cdc33b097a328c8f6819b1875113e043844e93071dac70d42d39d3e1b6446888d505a6165424e4877902243722a1caf110ed14fe51b8bb70d1e082a157c2af11a511ae21a8a2d091d0abe3f488db17b908862f985f9124654c494a8ca30336073c0468c5c835b197c1574083872a064c4668d330efe0c846578a6b0442020c246910b092611ac1f688cf07e6082c5ad8deb1ce225ec4ef85b90bc629a48ef81ad031e2fa4580853f16762dc41d090f908ce0dec18286ba8a7f37c45364083872a0c84110877f14d632bc0c988cd1a66020c84091011bd6082410588cf12f6277c24a8191037a23c429f8be90caa150c2db8d9f14d9150e12782f514be178a29fc39506421dfc11080831bd6233c24a819114d632bc840820b12f6064c0de81130412440446688f117d214fc28e8bb52842189431385b70236093c17a8dfc8a7f1adc699422187f65372041c2f908561dfc1ca8a6b064232bc0c98a71010606540c8843b086a12545f48b5b119e0fe47388823041208444c489830442010c29f8543160218ac59f89f7179108861ca83210efe23346998dfd04d63ebc11089570402396c35b8bb494d71fbc5354a7185f229bc127924b041129be5db88cd1a6620c42df8be9219629b635b8bc888d7064c5db83950efe0c8424688cf1bd639c42dc8593092645e48858a371046082c108865112f6259c53481ad145a22b41a3846b019e474a534c3210efe06f453282f714bd299643985b911a6298e12783f9041129863f880ab11a5297e1cc8fea921307441d0840508a212fc4918908855f149c3c88dd1055e04143194a5d99fe2dd252cc0dd1811291e6fb8f3f1483225c1274a318776313a514c39d0bf217cc7db8ab6912b12ec44a84be942f1d7c91391c319391cce3458732942b10dc5ab49d7853a275a398d55d0e61281618f8ef0940702c41b5454f80ea153a4f2c7d11ec2228a4e4c1c701fa05024e2c4ed0ef63d0a444cecb168d13ce44484f280df01bc24c49c19a8e003a4dfc3f7067d05560aa83e4937b08dc92149bb89e208224c3cd03049e3ac24adc45925fe3edc42e90be92a7178c03189e092a3173c1bf81a90119253e05880588b0f) (ReplayFast.packedGroup 6 0x169669c85a48bd70cec1d884bc82d30ec40b445a583262f8c491848701ba2f9423d8a370bd618043088175160229741e585a50baa17ec5d1804f04422c8486f86130fb2231c37884d88c272344469859702e6157416486128b4b121c2f5819317c618440ba8a5d07962c04491847b114a4ee43ec88d111a623ac0b98a370c660b242d2855c8c6705cc06e8be5146e32743948bdf0b2e1e443c9855d17462c84309c2c515cd18461f6929511a617e43ec93b88c03180446488ea8c03064c5f183330c1517d63f9820a8bd7064c5f180dd17ca135419d85db96421de447544d58eb6064c5f1892301ba2f944528f331d8e4a545d181750f06013c1108b20846b362c3cb419389aa2fa42ed8d3708f6121c26a8be90c022d6c18b86d5046a18846778e9b049e26cc4f181930fd223aa0c9cb5b11a2234c0b983fd00c20b24349819311d508d626a8be9090e17d4300886f179208d45d188bb17ba17ac5db46018bb61b045ba45db890e13545f485db11e917d643780dd17ca22ec38945db946e11145db859d99de10d22c8c911147a1af47968863001d1356475848708f61b5426a8f9f17c1135606e8be50ee228dc79b8c710e02488c6c9817305923d44195820909aa157427383490acd121e45c8be6846b2f8c11a8cd117bd08d632f823501ba2f940088527189a2b0c319423594ba2d6a0d6c8ef035a2f7c2c884870469164635a8fb6890f28a447781ad17be0e7406e8be506f633643608ab7043a041c03a8ac7090e2f8441a933911d5121e0398c690ffe4c9c9dc857505fe003a0d6c39d0cbe06b429386330c16256c1df43e1919a28dc5ed8d3305a50eb606e8be5075a34dc22e8be8875b1e0c1ce837b19b2087406f8e49256a07d406386111b320d6a111c2230a3a04044fb8d230565088e1d68ba3176e0204111861909da23aa111c487075a014406e8be5176e02041ce88cd146e34cc0e883e1121242bc5f48b7517923cfc928843517c6248c111448781ba2f9401c8bb701020eb45d184e916421e0c0288a3707da101487388d316ea23545ed869107c242bc5f48bc91e7e494421a820104ca29d412688f114fe1f9ca7b43ad8b220eb46cc84868b23147429fcd431f55121e06e8be5176e02041ce8b21075a186c063835b11763be40fa8bdd288a354c4688be10fb21fa43e88c6917c50eb606e8be5176e02044668a370d0634cc1f0890922c600d45f48b7517922f8c79f92510869020606e8be50c9a0eb45ed403980722eda03fc5f51ce900e60408b3f070a03745f2807f16b60e2c1c8838f171a2c045908011153207445d1848717c6548c45d929517ba17e42ed877700722fa2243c0dd17ca01fc5ad839116022cfc1c58b8d00222e8c3be88db0bd62f7203fc081167e121c1d6807f11d510d6859824f0b550eb606e8be50c76194432a8bc91746131c580407f890e10d45ba8081167e03745f2807f07322c841d68be312460cec51489ef17d200e43ad875f114a21ac5ef403996420cec0408923086a2dd459f8385146e05a46f188a511462e8c3c987d92a2600e45ef4169904205a21d6cb210e2203745f28a3710de1dc43f48e250d1e1a4484f80390c1e2f7c63d92c10b86116c2ce8fff006e2e8a03fc487119a10d45ba8081167e03745f28a3716020eb459083e10ef22fa403f8be30fd242cc2d5860f22c62f2479f9251049d01fe23d807e875b2c04243847b06ba10d45ba8081167e0e1406e8be504a60eb406c839b179214745d189af09da503ca5495290a7d121e21a8b7501022cfc1c280dd17ca28dc5c68395072e0fcc5908b01153a2f2428e863b11762f745448be30ae62e8c2768777281e52a46db868f17c231ec65c8f8b0d9510d659f88eb167e020421a83cb070a03745f28a37090e2c041cb8391171a2d6c2028451004e2f7c2c88be3124635322c8c6ff0ebe50d43f48e2519ee234c34882c90ab9121e59f8081086a03745f2848716b60e2c2c88b8d1746074420287772a462f8c2f5c7e9151a3ffa243c113167e020421a82530daa0e1406e8be5146e0eb45e4851d0c76121c5c68a8917c615cc5d184ed0eee503ca54868f212216f61059526890f03745f28b3f010210d406c81d1080a009c5d1952317be13b4a468be2886b03745f28b2107320e541c78b01171a24245ad4081967e0e1406e8be5119a2f6c2438b2107320e541c78b01171a2d6c46d8bdd176e35945f18081002e47645f482971791020646d8bdd167e121c06e8be516420e641c78b5b176e0e144668d3317b619343bc90e7086a13b45d188d10e2a139c3f980810fea35945f18b01146e2dd47e582090ace076c63d851d22a23822243cb3f11d62cfc1c280dd17ca121c3ad87770ebe2e8c5ef859116b64b045348d0a8b2303745f2838b07222e3406c8b00890f03745f28bdb176e19344668d330b22235424386da8b2323346998b8d11a21fa45f187f30fea2f6c06e8bb717ca19347258be1119a34cc59f8385146e23541f6843509da2e8c06c8b0107222d6c65c901b17be2fa49978d2d1a02261c333857182d61b8221ac6190c3e031c9dd861286f334b433342af86763b120fdc0dd17ca0e2c51b87710fd201ac2de822b068a498464e8ccd03f60da421a8379055e0fec23e820b0b2221fa1a3c43504e901ae43780dd17ca1dc43f48a37099a2dd45ef857110f6))) (q (q (ReplayFast.packedGroup 6 0x964141c0dd00de2f245f2845d19b2037c6f88bb684b301a45f38b8d1a66339a0fdd1df0925040e3918d8b2386254a077c82710fd02ee215925c811703e491a4083849e47bc28640818cba3562035c3ab192901a60408b8d00d2040c035808317d20b2c0458bdf01762f748488df7112e2edc06e8be5179228dc299863b0a0e29d205dc0dd17ca2f245db90cb0a0a1bea045c0bb00d602045c6808317d2040c494808b00d207ec1678df71e3634b45ba889717c203bc129955304b22f743ce87fb0405096606e8be5059602045c6808317d234b46fb8897049e28dc8d286f9176d07ee12c8b8c81df021c4d18b3f017601ac59082cb007202045c680dd17ca020c5f4886f146e0e7c2b98b0111762f74848832521fa199a05dcb3f01062fa40408b8d01ba2f940818bc91746191469d8b5b1bee022c05d92c1164203bc58083a106fa037c28e862681df03745f2878301062fa40408b8d00d60b2c01c81031792191469d873711e2225c6fb88f510de01a436a804320a61434134824d0a0a26344fd86fb1f5e210c5ee847d1b6d02ee5d180dd17ca19148478a3717be1b744ab876b0a1e34b4454860d01be1d0410e81d907020e7c590408385662f9c06e808100d62f945c6808316b60e2c35d808b00d203bc05d8b7481df10b40fd408380d62434041406b80d60a145f486bb17c6040c5e4808b00d203bc5ef8283120a2f9c15a8b751c062f9c06e8be501022e3436a8a3717c21f741728cc31c0a16d485342b581022a145c64283922a2fa2077c28517d201ac35d80dd17ca040c5e4806920ce141445840838d7601a448a406b850a2fa435d80dd17ca02045c68be302062f240458a3716b6020c5d1877d0c8a0a0c5ef80ef17ba01ac5f3890525090a0e847850f18e618ac41685e481df02045c6806902062f8c1428be90d762d6c0418ba3179203745f2864507161df41738bb70a3a44c48658df10dba141428580ef01da56a413487591642259c10e8dfd0a7629e2041c28516b60ad45f380dd17ca28dc5f18081171a0e2c5f48069095e2dd40818bc9176e147431d9131219637c4580850501be19ac14186ef0de60c1c5908083152a186c5ee80c7117657aa183c66b01022e34549804b17ba1e8c2b542b5850a2fa4159c08b00d2409a142c2cb11de02045c68be3059e377c47a88f119de2dd45f0842310562f7c03480dd01022e345f181030daa28dc14286d30b96540cabe87cf047e1d6c39587d916421ecc29a8822850b4884461834f167d040e045806901022e3430586b717d2040c5f182cf1bbe2dd47018be084b334ec5ad42039c42227a0fdc34307e614e47c083d3043a0ad2081cb3f0116182c35b8be9010223d421181030d6a07ec1c1837d060a0d3c4a641fb8116182c35b8be9010223c447a8423020601a43188ea717c220d48338bde82d351641238d10811701a40408b8d085606a40b4809906160c1c10181fb17d21b4c2568b5b19aa022c40a8bdf25c616120fdc20317c605a4236846916b62dd412c81fb17b909660408b8d116e2a145f341fb81022e3459f81fb090d080e0b4842b01ba2f9415988fd08da11a45ad8b75068609645d185fb2076080c590942f17bd096606e8be500d205a415988fd0d6e2f2426a8bdd08d22dd42368b5b068602045c6838b06020b9c2158a370a6a1ddc322853918ee19b484780ef01da09641428b210f262f7c36e8f910a1e1684115859f0b724162142c081171a03745f2838b16ea19b407680ef18ee14e436a8a37043e0a1459f897911722f9c1f98669037a123a12cd08f113e22943ec85d50bd20a1414e894104d2142c31285491152011412c872289ab02045c6846d16b611a45ba830b0602449c5ef8a8716421e7c44f87d9101a48d45f344ad81022e3423182cf16e90eb601c82cb841e2f9a034c5d3059620840408b8d0daa03745f28a371a722fa435b86bb17922164432886117c62f7c5f0876500d22f9c3ee8cc30ead01a65f180dd17ca1d943838081171a2f2451b88b717ba1f6c6618eab17462c841d68b75095a2d6c6388f7326721cf426f85d50a0a157c03443ad81ba2f943ed8eab16421d943838a37167e4ae45ad873d1ee616dc289855885970c3c6294265874e311a11ac33b0fa902060408b3e813f1f3c047c2ab054a027c00785750afe023a100c5a91ba506b648d8a49157612f40e78fee8327114c70341698d760aca040c19317c6248c243803901ba2f940408be913de2d6c0b48b21035a2f7c11386b70d762f2442c83330c2205d458085891d7e3bba0d6c0810b222fa20b4c08117d205a42c88bde82d3064c5f1892301022fa433c8ba3090e03745f286d50ed622ec5ee86ff02d203745f28bdd1b7e28dc5f080f907b636dc11a922282d3064c5f1892301023b5c5f4408183262f8c49184870b4a2d6c5148081067605a49dc88a50c221e4c2f5952317be10ac0e791fd12b22f82071d43914e9020624385a516b62edc040822316022c8406e8be5007213540c9847b0daa28dc45d8bdd05962e8c0d68bc90a3a07ac79f94391d72038c1328a7511ea54a434b40e3946e08040fc852d01c61c0c63c42cb976e02041118b01164203745f28a3709da0eb4a89861d295244d406489dd13be13f41058d8b05961c9226ac0dd17ca176c0c98be301ba2f9419d84d510d62382300ca99176d) (ReplayFast.packedGroup 6 0x3c232837c877b2cdc5a682ef169e0ef4335866516822cf44998b3a877b3e2402587a90b6a0e141de819d93aa06721dec5b51f121ea4af6804b070a0d064e483bd0b9e4122146c23f0cde0a341a08eae85d31d9439f41e583ca0ba22dcd43f18310316a4e80c48b6f0dec1ce83a503d1037606e90328b6b037461645a581ba1d321efc0dd07bd168606e875481cb0374072407181ba01c22c8c0dd20e500fe06e803e85430374150410981ba042213dc0dd04f50ebe06e83ae8b130374a30458581ba38ca2bfc0dd18c915d606e93d68ad30374a33455f81ba4c122acc0dd0ce10f1e06e83c6879303741e4453b81ba2cb229cc0dd17e514de06e8b988a670374496452d81ba19ca291c0dd1821147e06e8b668a3b037460b451781ba2492286c0dd1179142e06e8c1c89fb03745d744f381ba2f5226ac0dd1845133e06e8674899303745e144af81ba2c32256c0dd0f59126606e8bfe891b03743d9448981ba1ec2243c0dd185111f614583bb009d11b6102949088d72b2c22c8d6282b7037423d8bf3183a2f0c343863901ba11ac236827b004203745a59343224a056c0698ca488db03745f98c1d01ba2f0c34382ef04d6339c71388f508564004236847d0b1639641f69269004111f606e8469149e08241fc88d488d703745f98c1d17861a1c177826b149e308c2348ce71c4e008472c83f908d601cc2c5857b0412057c6048d2d08db37dc520446b81ba2d2c69b947e80d301a47274469836e1b6a216c513085a4e4a22ec22b199a3a4c2df8844889b037413d89d5190d10be398874e885b0d4442244238e061c1421743e18f52012c3359204871303749478b6707122e621d6cf711a422d0a04fc09f0fa1031606880c486df09344fd436b872e2c421b1c6550c32186c06685c6864f24fc26141ef83de14da14cc93d05310bde018821085df001c01042e7a212008215dc15b004106660cc81d484d7037460f406f94fa09d2034c20b243100be90f821080432cfc0178b8d00d22f6c0108b01037203745f283970cb601bc51b8df704d610e445c8be71a0a482c14ec24f1d3e41a4104426b91ea01ba12ec9d91e11087e10f896304ba033c0b791be84bb02d4501421f92d6093c84582f706dd065e326861b032e182415d402180d222ec5ee88b917ce34cc01088d480df2cfc03788ea83a71dfc135406f967e22e45db806917b600bc5c6806f160234cc70940f39152454a037c06f03a62cfc469848680df2cfc07980dd17ca01a45ed8bb70c9a01bc45488ab229e22e469940f38fe6121a037cbe9176e074c0348bdb005e2e341d6806f0a3a0bbc30386050c1222b40898b3f146e087c247922703621c3410883d512de2dd4079836b16b6119c4fb421f822603745f2802f171a28dc21589f716b611ac12e821112de0a74079836d0456087c0ee8bdf1642376c17342ef81ba2f940348bdb0c9a00bc8068b8c80df0eb406e8be500d22f6c0178b8d176e19340e98113167e2fa451b8f8f115e01bc5ad91db068a097480681da84bb1fd424341db8422171c4b38a7880df01a45ed80dd17ca19347c7802f171a28dc03783a117be076c5e4873b13ee087421583272672123c24692270b6606c40db82ef0d91076e0378bdf00d22f6c06e8be50c9a3e3c0178b8d146e32ac0ed825d0856435c1be425d891a489c8ba8209049e0974177933883b706c47e3848e83a72cfc01084868073148c0074021822603745f2806917b62edc326802f171a28dc71683f907f623443f9821112ce008430c8ca90c3d008659f811301ba2f94712806917b600bc5c688d100722c841db83f9146e0fec3f9821112ce08245f188cd0c9a137c27684e717461b6c02587a9035600840ed8001019e241c33283630a3e15a2010c8d10fe60fbc8ab80210c3500e60178b8d07f228dc1fd87f30422251406e8be5007201a45ed864d0ef20d3c0fc81d2869f402436d8047091209aa017c02f167d0c962158eac85bb0b7435586de860f283c0b242e7896e2e8a172c23f18b63edc75642cb8e7e1d0c3848516856b0b1c19142b38f9e41ac45040e181c2133a12cc4472475088e16689b31d3a0ff2017c02f17c60ad45ef88b917ce088c5ad847b11762f745db806917b61fa467b8a9711ad00be15982b517be22e45f3803904462d6c12c8be1146e1134425890f05062dd44808bc9068610ac0178ca10b66168215ac25917c20ad45f18849056656cc4878aaf253a3a02159c8b917ce088c300847b00d20aca15ac8b90569088e45c822317c60ad60348be71a6638944754223856a01bc5f488b917ce09645f0847b00d2037465c822304f60f8215ac0dd17ca22e45f3847b00d20ad461282b3056a2f2445c8be717be0d7412c847b00d22f6c36b8d230d82037c5ba8fcb213e2f9c0348bdb01ba2f9451b8bb71a6645b43b7892722b2389426484f2856b22e45f3835d01ba2f9412c847b00d22f6c51b82b517d21b5c22e89f70d822c045ba865b1f96427c24c82e71a6618da15ac8b917ce2f7c0348bdb1a5a03745f28a370d822dd47e5917f041e23aa058c0b1054d0ace1f08be8850b1f9c83b4283921e418424c42598f6a22e45f38069117634cc1ed420faa52199a037c06f05062cfa037cb3f171a09645ba846701ba2f94034806f041e2f245ed8bb71a6637c447180df2ba22c0212cc20f167e)) (q (ReplayFast.packedGroup 6 0x234c46885b51686180423e82c91ffe2cea23ec59302e62d3c50d847b077b33fc2ae4207858a15e402e8dbf09d6267438281ab9a621ca206dc5a504660bbc5a787cd01b61fec8128b4910062d342da87bb1eba072c0d587d9070a0ef4352820716721eb45a088d307da1bac25f42078f1a012c3358d47040e50c400780eb1c1e11f21dec5a505de16d43dd81cb169e0e141de8d370fa90ef60258ec11d9e081c05f852107791f565a685a505de16d43dd81cb16920e1459c87ad1682234c1f684bb0d660cbc00740db8b6a169459981ab04661eec17787cd20462d3c6d1880d169a20440b180db168e20f441d839108f61f54007818b06221a9459c8b3b0ca216d41c391cb16811f562d282ef0f9a2d3c6d188212b511f361778fc48f6703fc3328ece83570bbc0d542e3866a0b8ca9047ad8bc21df436a8b4d0a2e21fc189895483571eb43ec8b3b0356200c87f41ab83561ec64b98b488f47012c3d1866b1f051e5e3be88d30ede1e5c43d47ad8d5e2d023cbc317058a15e23bac41d146106ae408880f05de16942da833b04661eec2da81cb169e2ccc1c288f519fe10ac59a92830975064621585e10cae1ddc23d8e0b129606ac0b6819109760c4c43f887d0fda1fac41982dc8ed333bc8bf90b306211d962c087ce892312443d4833b061a158442980da8d57246c51c86fc81db1eec2d286d5000e11ec0898b49167619040c78b391bbe2d1c302882b205220cc076818b225600dc5b040ed9b3e37bc302813704d203b44b389cf29b629e20c7d2d70c821df42f090711296176c6778def031e1aac77b83108e87064c1f2437b877e1d0a098c9170bf64b641bd837311460c34098437b922e17ec96c833105fe04c62fd891711720e0c1bd83c90262394a3abc00f1876419a16dc0990be6214c451889d05b61e4c19e475598a2159a295c52b09b91d363c388128e8b1a6434e80768e87002c0074731839230ea395c6b30e4b1abc007401d847e007211ac92304691c76761800e8da71b4c93646dd820e18c21f5c00f2b0a55d41f540198dba006223ec1cb14e5052619d847d02911c5e2bf88f285e30a4c8c1429985e20a62389c54723f91c3e350870887d70aec1f5470d88a20f8c93f8f4f097a2584ac147098d3e01da0f7c3e921ea07ba03ec09503de01f2383c83b11e119ee20586ef0cf60f92268c91906761bb440c439384ea26943808c8d1b4e00142688ae30e8a1d8c1c946f9820251641c046f395ae118c12383c906f51bc627888f28ddf2464a0d46dd8702215481b46d7a582342c3c9823f14ce041c17d958525c60412369c71100f632ea368c6891af11b36a2a80208d8706dc0d886c88193032401246c18fd22e443db849880cf0fcc4678067172d1afe5a082330d7b193459d43878f76107c2d242e9843a0ba20ebc1d70a3e0e1c29d46bb811a29c20f1c79103c5165612281e2884721ec2ca887c86171cec18589f686a341144ab40018e820d441c9800100b10ca6155894c82a322a4211405d82a20ca202dc05d00b519d63b18674824f1ed409344698d1a11a20cdc79303351a062f2925e813f02b404f437586ea29a20e0c3a10381008634080208afb15f401046a18d42008233ec67d004119fe33f8020829b0534010467b8cf600820a9c153004105660ac80208aef15dc010469f8d3e008235bc6c300411ace35980208d5f1abc01046ad8d5a008234ec69d00411a6e34d80208d331a6401045818b020082353c6bf0041160e2c180208af715ec0104019803214ac6b0467990de121a12ac5a70da1016e02d82548ceb001436641278e22049a0cdc3b1033519ce3e684988ce302646d541478eea051a337c8cd2a7119b61fa89be86cf0d9c285426d8f2209b22ffc0730bfd197e1d38e908cbb19547f94217842e142a32dca770931113622684d48c871e0c52f40818732020231cc75f1939171e3c190de81f70e84704407d81f601f22b9c3a10ae5170e3d4864281b71e6406d44fb8ed213ea012c0250b8d008e01185c288b3116470042659f6e099216cc79105b118de3cc864a8c67243c33c4631873a4fa20c0d16503010a7e14f901c85db1e2c176462b8f46505a156c3b1196903ae3c580ea811f0ab40474613926a14720bbc1770a3d02be057826a8c233e6428f42498492147201fc2ef007d183650c84c88c0355441194429885214e22f8c99f0a6d0d961b28e268bcb56e42854295852a142a2edcd49196d175e9c48e268bab4f8c71345d3a51a148a2e5d1eb0a1516fe7b7826a89ef29ec65b44779a0e32da1dec4f721d90a3661d8ee4833b012c3cc828c800f3e242da8385166e0e5c5798477167a16fc1de80071672012c1778b4f0b962d140ce891e8b971e6466e828d2a5e315a003c477167a16fc00344779f1216d459b839715e61a9492e4381a1120082003c5b5070a0e045a28f890b6a0e1459f8007169e11dc47a438192ae037c35283808b7f2d047c485b5043a08fc5a285bf16721dac28785d68b7f3e242da823f168a2cdc1cb8af3033a2d241779324877b16d41cb8af301fa0e1497983810b6a11943e943418ed6143c639892b107e21042f8419d8b6a3e243d495ed00962d141c283bd0b7e0d041c285b51f120ef45a285bf00961ea40ce45bf9aae3fa43328b3d167618d42da8f890f5257b41c29099004237bc06f87fd227a) (q (ReplayFast.packedGroup 6 0x1efc41d856e85130a1c14487a9009d111e448888d09790c26ab588690612460a191c4050645106e0c387ce87ff160c3e743e79fb6375c7d28a2c877b07143d9435f8b9a0d7a1c3cf4b1411068e032857b240200840d18f4086bf0a9446f81930cfa0f9a1aac40b064702b404d885d03261c7213ccccd0e7e1cf411682788083010411942cb83a21abc0c982cb080e1ba2165c1d10e8a09dc2bd928305c601da13bd49f01db1acc00740ad813602b43e785810b0615ec0c9800f25060552042c833118101062d48113166616d423d82ef169e02145a68277167201045a080ed1692382c4a588f50d1a111c2248cef06210a3e61d874e80cb21743b24041870a16d42d285a900820fb41578b3b0b5216d40e8827716722ccc23e85a505de02145a6804100ca094c23d8b491f7e2d3c3b78651166a0fb450d917304fe15743cb82b91042408c3a282e301b7036c3e742778b4a0a3c2d485b5070a012c25b82cb04ee2d02165cb3b0b52169414784b7167a19042da82ef169e02145a68a1b08f60ad634382d284033cfc21a40ed851e16d42d485a500820fb419d80650f2603b444d86a51cad03b64298ed1114102161aa85a516660bbc5a785b50b52019402083ed05962d041478b3b0c9a021425b8b3d01da37ba042cb330b6a16942d4806500820fb41658b41167619341aa8b4905de2d3c466828f0e6e044c129847b16721df42f0818f010a208415a8200810b312c163887d07fe26cc4dc89b71396251c4d080450646152c2a480850a350d562d285b500820fb41c283868597246ca9088ed066a28e2147c2ef26762d1402083ed00ca16a42d285b5070a0cec147875b0ed61d7c59c8b4300961244315856119d222840e585f700ed0a3e59982ef169e2d141658b4722420a3c67542cb8b4a2ccc1778b4f00820fb41c285a90b6a0cec7628b4110de044c23d87b505961afc1c38b4d1a5a3a6c12c8b3b05d309344f8824f0d0e363c16682230fee3f2c18889d88597169459982ef169e01041f683850b5216d419d8ec51682286c23d8b3b0c9a0e1c5a691a50d0e363c9978d2d1d361fd4127820907ee088a147c35f11e506b63e7957301b715ec03b409f82b231a404f4041877a2d3406d8b49167616941778b4f0b520b2c0d68b4100822084812841b096e08063a78505116e0d52020c04116660ef45a685b50b4a0bbc5a78c4b166a0e1420d840b0d4a12ec197838080830ef45a680db008222dc30040418b6a0e142d285a900ca2ccc06d83bd169a06b45a08b3b0c9a0bbc5a78b4918962cd4205820109720b2c20d82e9116e2d0c1478d951672010466242e9916e16d41c285a50b52019420582010972129c5a4828f1d964a445a3428f809612dc1478b451df60ba2100c8ed0d4a12fc25e81cb066a1c220d6cb33077a2d341778b4f00ca16d40d68c4b166a102c36c41ad8b6a0ef45a6891b0b52074406d85a505de0e144109023035a1a8c100841b0cc21bf2165cb33077a2d342d282ef169e036c59d85a90b6a0e1420d8621056a2d040e8891b0cc20b2c4109023035a01d410086aa859723cc625842b166a102c25f42b596662d242d282ef169e0c5c3ad85a90226094c2da847b0c9a33bc74d8269010e25144e789a3008a1bac5a2902511e60ad41af82ca8dd71d6c2d2878d0f322d0c6628b38856b178415a876681db03b41b088f68db3246c34d88ec88370ef45a680db0b5216942da83850dd6074448d86d908360cd426246eb967a0bbc5a78b4101da23c236ccb33077a2d341778b4f01b62d2403285b5123628e409288ed00e6102c7b88b3508823f6462583d3168e2084149922a877b2ccc1778b4f01b62d2459d8a1b11aa1a3c34883bd167a181431d8cf311a60c5c74d87f10d910ef61de86ad16811b1679f8e9b04e90ef672c8b3a81b72cec2d285a90b6a0e1419d80db1d8a2d041c38e5916990e1e352919c81b72ccc1778b4f0b6a036c5a6840b1fa9036e59d80db1cb22d02170c8f11bce1b6206dc5b50d4a0e1a032c5a90b4a16d41c287d900ca0cec2ff8b4d01b62d047718ec481b708cc2d28b3305de2d3c2da85a900ca17fc5a68a1b01b62d0c1c2833b05c22ce43bb87d908f62344469879b0d1a0fb43628959168e488c16483bc8d8b072c35288948c4f1c8439487050592008a2ffc33b149a24643ba42e180961ea46ca82e1052116a63dd82328b270ebc390406580ca08ca16ec9d709950b0e0e586a105c5019608980db16861f6459985b508f616941c28b4905de2d3c50d82c300ca2d3499d84b7167a164c5a08c251c4a23d4346868b06c2111c22482dd0c4e234c16488a918a9164e25b804b04ef0744335827719d901965a48065168e0bbc4b240658b6a202c03281cb08fa1a841718b3488fb0bbc8418b4e85c7054c362818901a2160c01042c3870a16d450d80db02260bbc5a78b4305862d045a48b3908fa1f64019902300ca064447a42c388fa2ce406d86010b4a0bbc5a485b5070a074448d82e30b260b0c8118809035b1a940d645939472246c35585ff0b5201da161c5a505de2d3c50d80db16861f6412985b508f618d43308b3b167a13b4302940f0e5252a443c887b0586164c8cb857888fb0bbc5a788f116722d242d282ef169e20cc5a68a1b01b618045a187d904a616d423d88d111a605cc103887f0fb22ccc1778b4d01b6) (ReplayFast.packedGroup 6 0x1a7c35f4489951e4a041f283e908ca0a9400780770b021a8417343f187e234ec24443f196ae19345ae41b7836e0fc424745b199f20f922b0c67503f2376a2a7c8ad239a00c21dcc685077114ce78d8b92805b22dc01644f9887247f2016c02d00f513be3f18dad0e4511be185838082d3182430382090056272c1f78c9f0ce9045638087e309dd00b6994802d110501666fb88af130e02e436f81b900b103c644b864d0c0a494491f8d9f115e3e3c13a869706960d2405880590c7a261c08a86de805b0634735802d1e021ec407888f5085605a41c040f18e6e01b443780f117a223c444b8df71e7e0dba078c64d00da23d447888971bee10ac410883b048625c445c846f0e020d740898b3d247e463c05c80f088df2cf491f8d9f01be14141be846f079113be0fe8722893f261c36f402d91e200b4036953d17d62fbc3808821107620f424f88f508561a8c45c86f90de60e0224fc02d184a27f45e5835d005a2ee403688af1bee23d46f78d9f0856037c05c850506fa0164237811311720f221dac43b087213ba036c8b900da08ca17cd35705cd01b645b818d11722d0c0168c7f00da22e45a08487076a2d2459d864d198e3f9417c43b5805a31fc1da806d916e01b40c644138826054c23bd0f507010c661c2837485f323dc636900d087610e42ec831880db00b463f88f10ac23c040ae82f9005a14cc63f8821093e177c45c800708ee2d0c41988310c9a01b43f687eb10e653640428a1b0d8501b641988311042193485d900d11ea10ec127854f00c21f0459c82d5204201b458944779042177c45c873708ee0b3c5bc8dcd01b61a84209815305ce4d5c476447788ee20cc418864d09f21fb437544f98c9a11dc8068833106223d421d824f049a153c4e88b3d00c218146cf84f90b624682361c6c30e970f74370447788ee28ca24fc02d18fe34ec24f46eb8fd621cc36186de8bbf1d6c68983de8b63134c63c4561805a30e22a7d00d0bbe0822244cb890c9a2e3a227cc71099632b217cc02d11720be2198c56118fd0be67158c7e805b01ec01693288243493c22782f90dd500b645c8b37005a04843ed841082434ca445b812082632f343af8bce82431ab445c8b370262048419843738ebe2b8a198c8b90006448472041318d3600b445c81210f66245c39288ed250204c419884890a9d04c634d87250d661abc098800e866317e473e8331168a2cf489087dd29c10cc63d48373113a0cc4357886c8aef2cf45a2912129c104863d981210059157e2769134824322e459b812108230b3c00142db9dca09063598c3a84370e141d58f8919ba03f414641219172245c34d86b318763b9439288ed08224a0416d821b0bf2153c120875702421d2c9e6855f0aee16c2392c6b3149a23a40a990f50e491f7e072918e8fbb39145a147db8ffa245c34d86bf22351f5689d8b848f9b2efc3808bba8f6722e45a787b191721ca678588f48dcf0e2c5b5402d916e00b2300d17712a50ed645c9024805b1ab4016405f892634d4247402da65201ec478805f005a2de41678b90805b063402f8f6500be00b41678b72805b00b43b8860111e900b61da802d11720eac020819d1f1100b60ae8f010c0a18ec6fb88331062093c04285db11722cd42188c7b005a45d416f405f80be01ea211c4230f6513be13a824f04160b7c2778e3680bf063445c805f1685166e2cc859b1bc9017e45c8f010e5205743738b3d076a14d436a85db0d96017a255c57b0b61017e50386050c761dc479f88f31f7a10dc043824f131e2774255805f2952178c43c91010e2a22bc0f38d171689079e0f3822e8e531b9c45c86cb20491b9e45c87b083ff139c373402d930218ec8ba802d00c213bc8bb81ff0e511eb64ee87ac876b0ed403d47bf8bba166c43f473d8dfe3e442878938876b0ed499446cb8d961cf23ddc9f3108d1cf66e680db0d661abc20981531ea90ed61da818c81631944302908f1bde402c63d80b0814b181405243b5916e23d40ae873d0d5a10dc21c843108760ed44784767951e003a18cc24f06320b7c43d44ab85be12aa365c85f10ba03b21dac0a1104220c4042824f0ece1eec3658b7916e6288c5b7939907691eee0508b5f16b22d5450f8f1d076b13b480594a9206a0b7c1da47678ece2dc23d9c95310f91eb616f85e3063221fa3cbd2c11a16069405141ff9ce207fa3bad4a90d290ed61da8d8a8ecf1b2c5ab40db9016036a365c6b30d5e003c155846315150d1645583451ea21b2a1b7c36f10851d962b382088e7f52a42b2473d916e22e4444471d96aa2d945b18adb16ad1c2648e93b48dfb26a406091028a972e445fd8c0317fa152c5af46eb85ea1682351c6a3171d1afe2bd809f00410eae59b839715e506761d5819c8d570d2c15346a397ee10c45bb467d98d21f3a320c1e1004518ae24788f525d62c42300cc1b08622dfa2dacb9d162216d45b545c997661ddc60145b5970a31dc5ec45a98b9221422d2c75f180515be5fb8b8f1e4e33545ae45619ff223c22a5c437215115261778532851712b47a5828a8977081425d43759d5e33743cc83748a370e541678b16846f2e741ca8b30821708dc08544bb846e1b8c1bf8287034a0c0423a44b98e5a23d20ebc1d7186a14da253c24502150d1e219834689471b4c29184fd093227142644491839e128ca3c447d8f86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22bc38083bd99fe2d8a1d6ccff16bd0d5606187371cfa02ec03c88ef064a22e41aa83ad0eb61ea42bb43ad805a102c19d891909a2293447382e702a635543a143559ee2000c1de88ae818701e41928355075a2d8406d832506aa33fc0618b7a875b0c941d680db805a1ff434d86d90b1a1acc20e8c6901b50eb605d88b907a2030c03c88b907590ef667f8f1c80f30c9403c88b91fd200b445c92db168901e6192802d074a0cec48c807918d2116c31f84c280f30f3c3fe802d06762464451807920d644b2141cde10a7109e62c98498817722e445b832505062d3c016832504f217fc1de8433017600b444388f3085619ec25244338d5a0c94227843284f30c941418b4f064a0ef43568279089e00b448c849709421296a148002894311641c04497805a1bb41c0444f805a0cec3d489191a4e29243fe80791fe231a213cc32505062d3c35683bd064a0a0c016844f092e128413c810d177e2ef476d91fc894300b448c83a51d4a0e0213cc3bd078639f46638b3916662d146d191db1d3609e224bc49909fa0ebc369852314b21d847a1444f8d5a0c94219c3810ffa00b4427949f20d63b9a141c2830059104e016840b0e190f3e01687fd067624641d28459079a31a400785f327d50f360e4845b09850ef6192838795ae0e021bac02d0816064c260435f874a1f140278d6886ab00b448c88490ffa3a8a192c8b904950b0e56d84fc849708cc00ec2ef117200720a1c3b30396035c0a1401d803a2d3a0c7c7990a4e1adc16b401d916e00720a5cfb706f502c679f80b10699007645c8b491172007201cc03900ff3edc6234039a88a17342d484da803b00748cd801d029601fc016803903d20c94a4440bb82022b2c1c04039803a092c0a58b35291200b41d3807f23ba099494f927f01be09149df85290afa137426f8c7126c100765a1824b029601fc0168355058607a400e84d5190e04041af83bd159600e200ec01d02260d7423d90b322fe33bc05d8b3b19a22f3c0c78136817702ec47a401d874e044c23d87c506ea30941c3823f11ea23c42158821003a1d6406f85051bde390c5d04387976a2e7c4a590710ed10b0e0a582c316690d7e3328c3e86ab01fc5a0424b84962d0a161c35f0059092e03f814b005a0d5412581e9166a11448c382932046325c5a3424b80fe0d54016814b05860e1c24b8cef166a092c1a64387805a0e94205845114223bb48c387af0dd21b8c15842c3804e33bc59a90b322fe0b0a125c9a504950d5603f814b005a0d540f48b3506bf114450891870556023c0ac8153001e202c8f14355829600b49c58325864a23d2178c3cf2151052e45c8b4911722ccc03f814b1242052c020825319de0c5c74d827504d225d44c682191669052e45c8b4911722d0c45c814b166633bc18b8e9b058709344ed824b889e2d1a0a5c8b90296092c9bf880b06aa00b2125c02d08160b0a0a5c24b029601fca31424b9172092a15ed0a9104a10ac1788c9684972d2473388b900fe09ec0a58f79003e2ccc59d824b057a2bfc58283078c0a0f3215ed13116790a965fc882b27f508667e88a5b1f520d0c2208306829722e473c814b057a052c10c949911e22084790414b80fe030e016840b0186052c84e8381244236941528dcd01b5086645c821911110be65bc8b711b162dba10cc8b904310af6599828b99fe44ba10cc07f009e43cc016840b0186052c4768355043212842528193070e173210cc4ad005a102c7889291230e0864a4084b505150a96016840b05ce1604219414b818600b446e880b0dda052c1738581001d092e016840b0826202c84e8380818700b4350869f101601dc152835e80ff01fc0618bc70caa2c443288bb30c762f6401684c7169d01fe45b807f018600b445c824b13d22cec32a8af285331164305415da72e2c4a03fc07f1172092c35a815d21e5092e45c80c3167618ec59e407f8d5a030c05085691ea600b420581d112361a6c36c807f1cea206c2f7819312050576016891b03264a448c38a3902b909260968bc10492194425b8bac818722dc061419f85ea190a0aec14b1311030e35688b9169e22e45a18299057a067c016891b0186000c0ae82f911721b54466824a85f322e41e8424b967a42cc677925104ea121c63d8cc716763bec22a918e818700b420584511422030c8c38f11074e0e94155824b2b35067e01688b91692067c5fc882b29361a6c17c419f805a067c78e8cff0d364e6417cc40b0db2202c0a982f8833f22e459e88b91692121c6638b3b168a3bec8128b331a2e32ac9c98a7d23b6067a14cd32911722d245a183d105310af645c8b4f11722d0c45c8b490ee20af4365800321662cec1e885408bb30e9411f92e108b233d40ab45418d96000c63d8a1b0e6e1b544668b3d19e6494413a8269139e115445787030a8214d428c90ca8a832cf40588b3888ab269c455834b20720a9c2738775281d0af645c8b49057a377c9ce8bbe87a31ac459d42bd91720a663b88b4720464da459e85410e9242a464b883724a2077c1e882bd0531052e016840b08aa23b41f2814b1015123e1ef8bfd1e86303a016c2ef005910ce91080f682070e2c2198d2b1156040a0c6c6d1019101b620a8ad7143900b60c6932900da00b43d9848908210d4e12789630c9a13dc3af86ff06a6082481c94d1195112263fe809f0912) (ReplayFast.packedGroup 6 0x2cec5a28b35167a0f4459c943908863ae42878d2d24a238ec3b5824304ea0934146870b12ee27841fa80b70bce234c2a282c109c21aac1eb4671884a01b4338850d283a286c59d8b45166e2cd459e83d1086218ec33488d30886489c14646718ce214322a6c79d0a9919c6125879d14362cec5a28b35167a0f4431d943924a2110c53a8285168e153635982b28a7b489c8fe86b8884b1ab4036441d8b9a16842c9869f130618521dcc76d0ed62c6a159c7fb084901b61198b41169e0ee420e801904961e1c15985df00da182c3c38d3d0a9a14f4381867111e6208468742b38772107400c824b0d7a0aca399c29717151af630587871a7a153429e86711a1e108641084208a9b1adc3a6441d969e0ee400c850d070e0ace59d8b3712662cf200ccb4100321432036c41d0b25006612583b900da0acc3c38019169e11ec1d2c7751675006669e801903261adc1f542e189aa0e9464342b3924201b61dc8b4f04961ccc19d878700da0acc170810c85672cd47e581330d7901b619d878710921fec51682b3015a01b439a854d1b391cce26a8c8709c609ea35eca1b166a2ccc5a3917f18960a1439989ba85671e1c42482b2877308cc5a78b410ece1af459d87990a19016669685930de6022469d8d9f14fe23c41dc873900b11ebe54783808f33092c388886f0d0e363c5058d0111aa40041668b45166e141c91e8659049e1ae44b1859913b2186430f81b91951055604f938f0fa21f3c0d683ff05561604204815485c3363c34387d905c11d9e3b38b408eeb0a5c59e476996e23eec14b8b728ecf11ec50d8b3b0a1a1a1c32682d28a6714cc5ca42b38ff60aca3b2c00f0a52055a3b0c6b3013e1abc3b3451181322134463436990660214288844906d116e62788edf049d08c619d87930461007600e85b882b700740ad4743803a551a397c01d25510d9e00e8366824f00740934725803a1f92168c01d05a10aa600e82a88e1f007477f4705803a30ba381c01d1e3d024600e80908aa700742a946f3803a50aa377c01d11151bb600e8db08dd70074622417f803a05fa374c01d2bb51b8e00e872e8dbf0074af246c7803a1b1a36cc01d2995085e00e82168d970074adb45e5803a1792361c01d25f10a5600e82948d63007450046a1803a4e6a34fc01d27811a0600e86808d370074a7d4693803a534a342c01d26bd19ee00e93868ceb0074a274665803a5282331c01d283d172e00e85ca81130074044463f803a443a31ec01d153518d600e8a528c2b00746094517803a145a305c01d0cc517fe00e8b688a17007428545f5803a2e6a2f7c01d161d177e00e8bc48ba3007460c45cd803a302a2e1c01d17e916a600e8c208b4300745d84593803a2f5a213c01d084d163600e881c8aef007440f4541803a3002297c01d102d14ae00e8b2e89531fd42fa422d9a5608b42d04477813e11da230c75f022e469437f952b08c2477c21d866911fe017a230c75f1a5a045c1bc808707f6268ca1688d4884b248c634889d113e17cc25442a7915a0d2c9288461049a09d44ed8425054d143600e8b4c89a3134445a887a89a3084c4fc8d2b0af2333c42344b5803a377c609448980ca359a173c42f05cd0ff621c8fdc85fb1f6407c88490fa21f3c17e879120d648cc4f242fd8fa2244c44f82fd06790f9e42484b50fa10a6e2c187d684631f641f380f882ab0554007416b841615744c583430882296c8b385e9046105960b5849c80c305cc3f484ad11561c043828e9b091225d44ca89b5134e1a4c030829b07fa11040b28fa889830a4c4a644bf9bee13c2002c2090046274c00281df08f912d62fd87910ba112b60b987231ea20b2419544a98666003a252c3ff00ca14bc24bc6b30ead122613a80851a063cba227c6051e7e18047d1828c88670c5c4698a7d1e7e0a3412782c513ba416a209c539223a13ca205c01d18423a6c52980a517ad0f3e13d85c309a90e966ae827a86eb00745c1802716d10d566c78b2285eb2b8c6e191fd05ea118204fc15312b2027a192c6150e410a369288a7484c71ddc5cf424b803a1432092c5830a55036e42487911d8e01ee199872a80af248c19d83a5079a0a32016c33b0f2635aa00ec8b71172092c00e80db0466015c5898d5716862d1c59d87010ef2007403d8003005a286c13181150fc204943ec8a4d1e861c8c0b184e703f21d92092c69b005a1b6409284a90bf234e49dc43078326003c076c1c9097d007645c801c80f309ec00d8c86803b08cc45b82ef169e2cec03c801d1686286c59983071679007602b82ef003a00b40f4800301da1a9c0c940ed805a102c33d83e502a6293203cc8b900f1030e31a827b187e04041d389511f6501e6061832500ae0bbc03c892081870c9417780570912248205dc1af0f22149c35b8d9080f300b448c840b08a22844209815302b20e9c52681d50dde130419c870e80af22dc02b82ef2651015e192805700f201ee016840b0e4a1b6203cc8b901762cf4061832500f2015c016833b123202ec45c8f71000601ec3c98ad710e203b203dc8ef1cfa22bc78e86050882430c47c4057864a01e445c8355018600b419d891901760f3c376807b179e0dd442981af00ad0dd6016840b06ea064c76a800e80f70c9403d8079018622e41aa802d01760f3c0868b450f26107690390ca879f000c1e883ad1ee2)) (q (ReplayFast.packedGroup 6 0x18aa0b4c16116ee1a4c5b6836509fd033e003824b019e2fe46018beb16f22eec9b28d8f19a20f6c3ec8bfd03e231a442686dc819f092c9398cc70c4209dc6068bc717ee2e1401e8b3105a22b7c37f94351f9608540b4896918f622bc30d861906960634067427788f6092c9398cc7044654a413b8bed177a363c32686871f9640043cd87d901f20cfc72381f084ef54a48d286ff033e080c4108f271fae2ee40f887d912b24984307816309ce1d5410441f1800e0e741ff88810f9e1f442c081f11f6e16da125c253094209449a0875f02c24d043f48251198e092c132cb8505a24ec2125c7f5049509465f68da12a39092e2308b6d04062e3a111cb7b16e22ddc3498b7906ca4cbc6c78d2d11aa088c680824e846b16946064233aa52080c591947316b908667dd85a903d333fc2ff41bfa2ce34220b3c1671d51067e99c88f3043a10ac2db40579726289c5c88b6d173a2e3c00cd5290405001e11982ef169e001c5a48019166e143450d8b3b00ae2cf41e8863b2496057628381239f7a0a3202bc057000e0064177824b1692048c3be8b390efe2c4c5a782d50842417a091c123167a001c5a482ef169e006459b8fbd0a1a286c59d83d10a0e18ec925828c824700641778b4f0e52001c00c815d1626067c02b8b3716920c841778b4f02462ce4352813315e60f24a268642833f0bbc00c87d282bb0bbc5a78019049639dc003801916920bbc5a78cef166e143450d805708e22084479924716761dbc2a341559836295c5b584cd170904ce37c84630701048e0aa8056815b0c5c7de8b5280db020487e8422803300641194049900a15ec35782768083101c323401985de143400c8041009201b40ae404980ae04cc1254019969e02b40248057049608d400380190daa286c5a48b3d15e62c4c324877f01022ce43c58b3b2872113c84088cb14c1020632482b30086048c55f88d502da05c4040412399de010c12881e90416021413a88f3232e067a056c01903a2012402b824b046a001c50d8b49169e2cf4589877f19de048c59c864500da2ccc18b8e9b049e0f4459d94390b560a3459a82b90fe242043a288d31042408c1f680ac80db006403680568247001c5a48b130efe2cf450d805700321b5429a83d1167618ec75c9439089e1fc4219806d166502b605682e31eb901b63578264809308d40368b4f000e2d2459e8af319de192450d805704961e3412980190daa11ec0998b33062e3a6c074826900922ce4877803106da087477588f08093001c5a4831719de3a6c1278979128203a429a80491676048ca1c81be80db001c5a48057049600640998b33169e0c5c6778e9b048625dc134898d04a6086459a806d1c550b2e1058084858f50e4146414b8d6a052a159c7f1063a234c1648ae684a31fbc2ee88d10b2e171a11ac6ad0031086e695917c8033006428641e9a08623d200cc2ef0032001c63f847b074a2d0202ecb59052e2d5a00cc05d03d2001c63f805714362d045a48b3516261dfc677801915e6055459c85e10f023e8c22f415582aa092a00cc00716922d0450d8057049647742718b3316720c5c74d86570bc21e0400c817e80bb094c02b800718fe11ec12584e516822d245998e9b19de0c5c127899b02aa2ce42f0877d00ba2084ad4838082ff33bc13a90790415055669c905e80bb0b1c02e887c81a3380c39540b78bb628ca036c3bb03a20b2c4038f5d0e8a1024171405785de001c99d40198d1a15c446a4007846602dc0038041043601b2003c00700da02dc0208057162600649cb8232803302dc020806d000e03441254007816e00640038232803308cc177801880db0bbc119806d016e01041c28b4f168a05540ae83ab0676248c12582b3046a1e7c5a3825123fa10ac26184bd02fe073c21383c51ad905565a78425167a2d1403680b700820d7408983a71f12092c0aa82e716710e9e1258b3b169e2d14036842511e21b942a68da285cf1914173425188a209421a0cbcb08522fb45d28bef1e4e386a196cc250b26173417385a085db30945b98b6f05cf0d441a042039f9645fc1bc40b785de02da068c057124607441d38e7f01a2025c13240d18f0e30ec00787510df617cc1228529113a4efc40880d11fcd002e232800a82ab1e8c1eb40eb8a7a48d205bc233049602dc03681550d660bb43c38c3b01d61a743a288110d5e0b9c00740eb81d61abc10142eb847a54d2075c5fb065a013407582ea865b1abc44d42ed8d661e1c61d82ed0d5e003c101869d0e8a2044173c32d113e1bdc450420398761e1c00786ad05ce1e1c408957704050bb62fd866b05da0bae0d787870d760faa0aacb4f016e01b4125871110de143459a86ad02aa2cdca0e8431167a143450d8b3b1d7218ec469866907c2489c35c4155967a2cd41258155168e0bac579864907c314341428b3d14362cec1e883e085d72cf42868a1b04960bac0508b3b07a20a141f0ceb91e7e50e49288a75067e3f72175c5fb124600d4359869d0e8a30ec43b415592461e1c1758414816f08cc5a780b700da092c50d8b3b0a1a2d142128b3d07a218eca1c925102aa2cdc91e8a7507f2234c3f39227168e1d847854155968a05547f443d78bf60f820aac7fb0d5e064c0aa82c18d6631a205bcb4f016e08ca159c9230f3e0cec1e682b2816f01b421286710a1a028436a886f1436) (ReplayFast.packedGroup 6 0x4e6475c94390ee210ca01bc0cf0d6600da160c007019e04243638365058105fe63f8c25292e007c1e888d111a605cc0bf8b7715ee2d445b98b790f363bbc45482a682ff309400f82c1058e427c859917f29ce05fc5ae43d19cca1fa41d643bb819e0cde003839d00ca3edc31883bf1c7903b600380cf00360ecc03f80ed01c2001c00d80cf076601fc03880f911a21abc17fcc7f0d42377c79e40ed80ca033a038c2ef01da0f5403887d91e8e0f22159c5f1246a0bfa038c00701da033c0388109066e0acc1f386ad11760f42038c0cf056603b419b83e707aa17ec3c88d5d01c20f4406785f100e205da17fceb316e101c635986af1876003c45082ff06261d4c7c0850500e10cde07682b3019e1e4419b87d907ae0f844698e8b11a203841dd43e1800e17ec33588bb076e012cae5856d0b5a16321ebc0ed07aa1cb406788f5007d0cde00380ed0566033c45d833701f204ec4698e8b0cee0eee00380ed019e04241ea82b30d5a0eec2da413b800e17ec3c8866b076e012c054931d05b214841eb80d302750cde15985fb019e1e44516833710921f445638ace87af30ec951800e87ab033c1d582b287a303e433b88d31d160eec1e4d3b717090eee4698173016e0eec91a83f517162e248bf8605112e29d21ddcb6d16e22dcc5bc8df721220ee679f865887571e4419ec6b3029d078e003823f073e078a076c0e1000e033c15980ed0022036c07c88d307da0cf41d3c04d074b1acc19cc79118764134763863f06660ce403b800f0b5a16ea1a9c1fd0ab90cf60038de30e62548a076c2b3019e03840038923073a0b9c3c880f911a60fb40a7845b01d90ace17782b285af33d416b42b3800e0acc19e88bb019e50641a9836d9e8e00fa1a9c7730c16033c7a38b9d05fa48d219ec0070566182c06781610fb20d4c3c88849197240dc44f8f1306790d4e45d94188567001c067879108f60ba4008807906a60acc16088bb06c9017602e8b6a86cb0b1c1b28bf718062dac5e386ed13da3d8a1b2d4e700bb01745ae4353800e033c174915111760bd61ed82d10d2633fc7bd42e9800e09b405d852d0f22192c02682d9030618c2173c0070f220e742ca8fdb035e053c290803b0c610b8e5818d8f15f90b1e0c68bd885832c4467f8af485672e1457b8b5116e623c46f68ea1104214145228622819f0bbc067405580aa2fc2153cb79050b54ac2ae4277977a1954583422d906e18020ffc00703a20ecc330814083e323cc625833f050a2d8a039c007073a01cc13b41bf8cda1bc20b3c3b917521e0c59340cf81c2033a075c82b248d038645d8006819f033c07086350b9a3eec2d485410b261bfc0b340e181c2033c0758c0d14ae2f645c28c03173a1bfc3af83f319ce3d4454f92351b6e54ac4f68bc718f618ec3488cab095208244fa842d0acd03ae07081bf17f2512407541bf81c207c407080cf0dfe1d7c663952b265e07fc8bf83791f4e06fc5c441ff96e62db49cc8b710a0e37dc31d8a74837f10c433440e181c215042e686ff019e164c2d48fbb0c6a059e2ef86f3052a038e4578c7b0ebe1bfca25834b24a240e422182f503fe0a9a070c0e1045a038406780e3181a2f645c28b6b0dfe0d0c8c78bc681c70384a4a80e1019e1bfc3af8cc72a564cbc69680e322fe199c1fb8fa711aa059c5ab40e396e62d440df939916e229f4071418d99fe2d62070c00708f6033c1ce80e117f2300c5bc8bcd147e2eec14b863b0c0a2fac6968fa7088645fc146843507ea0a145fe88d317f61f640c68277956e07963578fb6831b15ec16087ce81c3033c00180e1148630345e78bbd1d7218ec3028cf32a523e9c12540e18006033c37f875f198e54ac0708bd913da2f1c63d88af286a3e9c31d834b0412009465589d30eaa35d42c740e18ebe1bfca958cc70006033c668932f01c23bcc62c812d27423e9c14640e18ebe1bfca95932f040603848d2818d01f206dc19c81e484970cfc47a41e58ebe469437f952b040606343ec8d2d22fe199c0b180770af63862070cbcb09aa2ee44fe82c6819f033c12580e10e5a07945fc8c0301d72e445bc8a3f01d50796067824b01c21cb413b8c0d178e2e145ce8b6b0dfe1d7c1f983430cd2476ca958db707a60f540f28cfa84ef033c12580e10971092e0678218845b300c1d68b7881c31ab407042238d2215720dfc00716e2175432a801b15ed0386003847b019e01e40df8bf918062fac5bc8a3f16be4a2c5dd936508863a6c6688d2d0686296c7d4883511aa0ba424180e0837f033c0df8c0d178e31fc5fb8a57170a2dac37f875f1c9621bc7e5879b068654ac0318209045a22bc4fd845d07dd06fe067822316f62fb45b08bbd2a521a1c7e58e9b0f3640041a181be8447033c37f875f09ee54ac11182030ca503ae5dd8cc119ce19a434780ea83e32dec1678b92836f001c5148923073a0f340cfc7d901f231a445140cf8d5a033a0c6c75f0dfe54ac46888d324c20fdc3c484e70412183c3aa40cf819e18d42e68fbb0b5215042e185df088645fc6968275031a17d433181b7142e0f741a9418d8b9a16a42a085c30bbe110c696917f04d2273c13a864d0dfe18d4310819f10421a7c39284a10a5607c42b087d912b2100c54181631f1e082a067c24b24e6331c06782512682099400381610fea4cbc696816904062e3c351846f07e6))) (q (q (ReplayFast.packedGroup 6 0x19e65f814480cb004417780710542058c51a80650fb215440a288d302e603b40aa80a100ce2e145b68b7116e62de49cc909102450556067801100e20bbc0b18a3500ca03b43ec88d304a602fc377815519fe0632032c07105de00440b18a3500ca03b405080b700ce2e145b68b7f16e22dcc5bc939921220572033c067173a306c54f8c0280cf004415080b7014228d4033855111a648d484f90b302e62e445c48b8b0c1e0a32033c06703322ff4a2487b7172106663f4819881db1ab4076406580e20bbc0088163146a033c1298065017e02dc0c6828b02ab05545ce418d9cca0b1a05fc797000d0196032818d0cb61ab405f418d800e4b0468593bd2a75058e177807100220a840678163031a1f640a288d311a20fb40b986830566123405082f504020a2c1fa8c1b18062f1c48e8bd916d61dbc15142f5800e0e742ca84db06b61b343e3842e85670bbc0388011054206343ec88d111a605cc0a280cf04a60acc163828b1836300c5e3891d0ede189a163c8d111a605cc1508b7f16de2dc45bc876f058313b431342b3800e4b0422d85d8831b058c177807100220a840678337014202dc0c682010516306c6018bc7123a2f645b5909f0ede1fa47d382a382a21c82145d17f051633bc21a8cff16ad0a2e67f8b648403004405b80a116fe2dbc5b88e6516a22dcc5bc82f9162e1dbca1c903102a1063612982ef00e211ec0b180cf066e004415080b70f6a1cdc001818d1836300c5e38bb316d638943f4909f1f4e1a3c1a284d0831b063467f917f16ae08045b2428198fe1b1c0beccff00b9058e356800700e2004406782ef05025444092800302fa123463f8163073a34dc1be8595020905f617782e502f90a06067807100060cdc177817d8d5a058e63f814719fe2344acb8b64829b0194356800705de145c30184ab252a044451881cb01ae0cbc0c4814d001d0446003929500ee0ab419a93cb01a501c6038801102220a2c3ec88d310de033c0be86d50502028405b895902c61bbc177800319fe3a1a0b1c1630006001c1f6812907e60fd45c38b9117122c64276951322223ffc03180c703ea27841ad913507422be2145c281019e044400888490f9e1f4486282a3019e212414080110f9e431403280710222125c0be4281819e01c408886ad02fb0bbc30582fd02c1044603880cf19720db2038c00705de1ed400880cf00e20a0402882b30ffe2564400929502fa04441458bc716222f648988b6a851721bc1454111800e0ecc0e580d7027222546e781a5022105f600387ff252a20044ac805105de0e7403985591c3e050c2538dcf1a6e05f444a42b380e20044067828110921f3c3e88337218a0a8e2c387588517004489780cf0e6e0a2c47a88f1112e2d5458a8af5088a414c1b74281800e01c400880cf10920ec465c8793067600fc6eb929504361f6440088d10502013c9958ac7085e324a140c007067611ec177817500ba33fc349421b9092106a038c011019e01c410d87d911a20bbc3568003028e0b4210dc007019e0e1c094884905de1f3c3e883ff0af651142c387590a0a000c1398109043633fc5d98b31123a41bc5884273800e4a541d9835b01a6035c151421b96ae2d5458a8b5f14422bd20a3ccff0dd501c600382ef073a0cdc3ec87ff12b2234494a807305a234dc2238d3d06f5004600388bb05de01c4008814704e6196c3f4821a84e709cc00880b7028e058446982b30daa1bbc163923519fe2e72139c0cf0a4e051c03880110d5a31fc3638a351afe1baa0a3c0710022033c0a3817f07be09cc0a2821b0792004415988d111a605cc0b086d50a6a0a0491a83f516322e2c2278b88850300445b68b7116e64e649258122843701c410d8b7e84e701c4067817f00223994033821b0fd21b04a248c02843701c40088c1b03330b3c5cb417f84e6001a0a3c07100221ab451a80eda68202fe0b080378fd21a82008c2ef006e01c40088007117614ba008c0071176001c01b87d900e211ec06780bf0022042446988d1003e05cc07682c10daa0b1c1fa836517b2300c60d89ed178e2c445b580af106e1a3c0748343041629f4878827481db033c03886ad031e0f7c0bf40bf800e01c401b8743019e1f641ce863711a21a0c46983ed007203b425384db06b6474436680bf0b0218c2076c0070c6e0e743568c7f0a2e34dc140819919b100e6003839d007201fc1ad85810d99018618b8060806f001c01b80ed08f6051c45d8007019e0424038801f132e086c16086d5058e0d945ec8c15178e2dac38087d484371ab417a4147800e22ec00380cf00e200dc07681090436007c29a80f907b64f640b9863707be000c1fa82ff0daa0eec1e88c03166230544f68bc7028e0d2c3a443d187ea05cc6ef8bbf17a2113c59443bb97fa2f049d08c0f091e1d24178cc7b0696009210dc6ad18fe0384037c3db27b21b1c9b286a11e7a0bc48d94037800e22ec00380ed019e0424038801f077611ec29a803707be05fc36a86ad058e0d945ec8c03183627b45e38b1116d61fa4029909f106e197430083430416086c0374365831a45fc1b28cef086a2d5ca738afc86cb2c2ca738b6482ff001c067810900e2007c63f86c702fe149c6bf8f7b16ba2d5c5b28d01200210d201bc071019e03b41dd847b031e00dc16042c780e214d45c28b7f16e239945a88b7316f2) (ReplayFast.packedGroup 6 0x241c281b711a60fb40f284bc82cf248c0e88e7f0e5500b6003822b11760cec00c892300120e141198a5504aa00b42fd87a902cd095e00392952a62548c9c1830f04ad00b60038019117608cc12a80090456295419d802d12460e141e1804f0442234c1f695230bd607249c18479011a0c3c144849103ea39f4391939084ab001c19d89230fb20f1402782210d66067a119c007045600b400c892300120e1420f82af0856105c94a85f90d6611e496c895911ea30345c28b6b13da2aac60a422b8032001c45d833b036e248c77181e50bd5059e46983ed02cd07b600381e52a6105060a080ff0aaa0ccc26284c3252a10ac12a90e083d32cc41cc8b1082cf229470e84bc8197331c36784ac81872d5c1c88afc805b1ab400cc02d003207a407080070012346c7bc801b02ce032c2eb80c3198e0e3c1198b5e83d3001c00c802d04a622ec0f4801b0786030c5d98cc7181a2e145fb8b6b17b2300c2878fcb06861bfc3a088af2a5636fc11588be8187030c32941e980120b1c064caf707222d42061c007019634b4612847b0012044c00d83c3198e030c7e5844322fe093c18889ad04ba0e6c18d834308824152061c00916e60bb45b788f506c2255a00cc007005a032400c88bb17ee2e146068b311f96300c37f8adf13da2f1c9b882f1115d006600388bb019200b423d800924e6331c06182b30ed20b041cc8b2700322c92061c0c924e600b46128cc7018627f45dc8bed17d62ddc5e592511f4e083a061c0c9005a30949398cc708f600241c28769018607a42bd87ff1df219f20f4c1e90b0616040038fb70cbe18c483293be83d3001c94a847b05f21b3469b835b284622640f640c9800e22ec0648bed17d62fdc5bb8a3b2a5245fc1bc8fa71771032600388bb06ba00b400481e9181a300c5c28bd90dfe1d7c7e5952b05ea2c444f682d1178e4dc463d80c922f50bd60038a5704a611ec08980d907362ecc4d78dbf041507a600388bb005a309423d8009070a06ec3b480c305ea160c2c0800708b2042c7f18630818703e40618d8f03d10bd605b847b05ea0be634182d285eb001c69b9085004106ee003825306ba309423d8009022603641cd83c3135a26bc4d8897f198e1da48bf8fcb0376341412e824f0416110ca948bf8854f2c8c1c78b5c805b001c1538003001222ec01682c794aa0b1c16bcb5d07222c0a163cfcb22fe0b041c88b61143e083c5af42c1a2fe3f2c5838a13160a083e696820e805b0a9c016865317ed00b6003802d11760a9c00d83c30226000c23d8fcb028e00be6638c0d18060b445b5891d178e1bfca9591db0c3e50d40174147828e0c0a153c0070942000c004838503aa0acc45d82a685672c8c1cc8b02854f001c3538fb7020e508c1829065061a220414d83db01860b4434381e99a5a2ef20eac46f000d041e003953b0c61030e07c8fcb07b6234c37686871e7a1a2c1fa917f145e0a9a016c0c300f2001a004c2ef000e22ec00485a9005a033e33a88f4805b033c004802d0ba2041c2d0877d0b5215047dd84b50bbe154c05381d4820b001c1cf823f1a161f14971804f09760412053c0070ca20e7419b87d90e863ffc88880a703ea031c341835b252a15ec69b844b0041041e00388bb001216a47dd81e9001200b42d48fbb019e041c0eac2cf0be9041e00385d10a8216a425a90b30bca14d439b83370e86041c3798cef22fe31ec126827513a2075406f8d3719b1075637982950b26177c31a8089124e1154269918e820f001c1ce817f0a4e1ab414590110d6e055c28b837703aa091c193402d81c2002401680658bea16a41678fba805b00247dd80cf00ca16a401681bf03d100b62a085df0b4219443bb85530b5202c401681e8816315042d486350b2602c447a402d8b420a2c08081070bde013c016852b20de1414353875680cb00247dd80cf0bbe15042d4863500ca1b5406d86ad0c2a1ba42c982950de6463c1a183491e7e17fc8bf86370b9611541a68fdd04e901962ef85a903d2170c23d854110de16a431a835d05ce1ba4032859311ea3cfc07840658f220192153c209067e1bc2145c46b07010806302828c80e310ac47a8bd913da510a032c007073a34f479c837a80232354259861e80130384177806500220554004806500220a84384806f27b211ec03880f9028a23440b980cf0d5a0284100848d05163bf4003839d19b20efc35982d68403001c12982a3189623cc100842b25810a8e15080f91ff65594ab895130581080638e899680130194008800902a905760ae80a082ab03e44698e8b02aa0fcc5c38b91221a2e220aacb790e020be2091cb870eee2e42076c7771e9900260088065024604a40b5847b00e203e446980cf001205540df80ec83e301ec0ba41bf800e0e740ccc6b30d5e1e820b5c91d1e99055607c88d307ea0fdc0a282d126ca1ac43808f510e0e45fc0df82088247001c06787930762019407c801111a60fb432583db024605540b1d3650eee4d9a0aec6ad05c1048e00380cf0f260ec4129847b00ca03e4008873700e2234c1f683f707ea048c0aac923055e548c2f5804f03924e0c4e0412381f2234c0a288d10d621bac168936526ce3d0c275816a81db019407c88d100ca03e40a283bd075a0fd40b987011ea245fc383820909e207c2038c0f9028a0f6c469817316fa2de43808f51054d)) (q (ReplayFast.packedGroup 6 0x19400480011ef205040e889231a360e1411541418002019400485d7028211ec04ccd1b02fa0b52000c007028201940008009070a1e4c19d80991246035409f804f044222944538c3b04ae16bc0e484cf21c104fe1208de281ab001c491833b0f26107c15792951e6606a461d409980020384004806501aa086404c82d701861a1c09ec3db11a21f6410d410187222d5204cc0650282000407080d504320cec00483850ab20b6407c81010132208461d88f3085609bc72b409981aa00241c281410ab202640a485a30b5e04fc0e286cd034e04f209fc09900020354004838500ca05042ac81490b5e168c19d87931e66060c61b86cd027d060e003809900020354004838500ca05042ac81490b5e168c19d87931e66025c069813f267a008209fc007027a04fc258835b04e21d42080c1011805052604c833b00021e4c45085a7051603540c38009070a05042ac80f7038a1b340c1813c826b001c0698e0f02790266003800101c201940a080d500120e142ac82d9012e1e4c94a80990c7e1634156820d2b96052409a823d112a06a423c4099800e4a5419d88a10bfa02649c182b71a7e072c8c6807685b3001c19d87930436256406b81cb1e6a04f4aca8c3081ab001c00080e1028201940048385003614b416c884901a90b66004806505ae08e406181c38d0e0f6a06ac793038603542908fda81ab001c19d87931bae4a5404b8f5f159e155c13888a106b603544ac41c3800e0cec3c98dd7252a038499582eb2b960b64563800f00ee070c65182dd0a421f4428088930ad90b762b588930f1d07963a380068283001c0328009070a07947bc8d1b0036014416e892303a219840a042dd800e002403281e5054e0b547bc81131a36175c23d8079028d0b56295838f0bfd0a2e42985ed114109be1f6866e847317fc1c885ee83cb0e1c0004101982a2ecc48e9012812f001c11c8d0c80cb001c45d80070012025c1c2800102023254032854301e208dc0f2805102aa21243578c470146071c07e81c106fe3f9c4ac824507fe034a0f2c007070a1e4433581af029e165462381c701fa10ac09e80d30a4211ca032c1010012025c1c28001192a03c493e823702c20e540324101800e025c0008009070a04042a181bf9f620c2c74b41018dae001a04bc001037e040201dc00705ce0ce404b845b0c622adc01d84f50a4211fa080c0010012040496d81e50b5207a413680e11c3d0796070800102024b6c00481e51f76177c00c826d016216820f2c00102024b6c23d800904de0acc0f28769016e3f2c3cd9529041623d4003842b069a33642d9818284df0004080826d016e23d40038009070a01fc215942319b209149df85290b6615f426e95110a060cdc2c580030cda19ba080c001001209bc16a8b8503d2040414542d5800200241c28d370d4e0dea163cd371f6109be3c982d506760d7a00cc52b073217ba000c00900320004132c72d11ea00b2071c6ff01c500b63738b9c800300640048385005a00042a1823704de49f412e80f1000e22ec00482c70bb60992163cb27072a2e4a132c0091a5a09941ca8df7247a2c5c58e8b2504ea48d4a1c84a884cb34b45b68b91171254a4221917f234a50e4364425da4fa18ec2f8824b872a2c72000c007005a0d7400c800904a6092c2e685a90bea0e5c2f78573053e03842ef85a10b261cbc2a083c31a5a0d4449386ff0001092e00c800904ba092c02b8169000e22ec05b8569001209941cb8b6d17222e2c5c4952922fe0b1a132c0b70ad22bdc57f8af9160a2bf4a948264858f50e41bc424b800e09740168019022615cc07083c30496028405b8b7b181a2fe45d48bbd179e2e4ca6783f31c8254a4a8986051e7e50e46fb8d0918f6076c179834b07a5092e050824b17b22ecc4f68d768497028405b841104950996a1c8df706f1092e1258b8684bb1ab401642519712195457c424b96da2e445c486ff2a2654a47d383a30495080e5828397172105a61b58b9c80af2c1c1cb8b92805b0064004802d00ae03c62fa83950a55015e0048019005a08dc02b80f082c32c645918933163903c6004927d0a3601965c782971711015e003800900ae150a016c019005a019202bc30b1d2e27da016c007003211340168057117609443af934080af001c00c825104ca015c45d934080af058405b86ff0fea045c696816904062f2c5dc89fd01c500b600c800903aa038402b839715ee2c0c6978afc803300241c280190b5203c42f78399072214ac2ff825d005a0a64003833b12460f345148073083a0b0663489591145097600380190b9a002407885ef073214ac45d85410ebe0e442ff833b1f7618d41c2802d12460f341e28de30fb2208463486150bbe195412e85930de60a2637f86250a2a144c45787210f7a0d2c1a482dc84bb11642aa402d800e00642e6800901e217bc1cc852b1176150437f83910bfe16a431a847b10de170c69685df094200b2078c0190b5203c433a825591ea16a2078c009070a059c003835d003200241c280f1022616a419686a71f5508ce003835d022616a40dbc46f065903c6003886f003603840b380070b9a150437f801b06ba16a431a847b0b86177c2378d2d005b164c07888f4803300b400c892300120e140db8f791a360744115c07b1a6e130a0dbc01901c201ec0db41e5964a0e6458241b79246) (ReplayFast.packedGroup 6 0x5c020852b0a82172c2ef804500a2154c05881f1000e16842ef8001080a170c0628615024e1f840fa835b018e402c30f86070c121a2401540c5800e00042028015013e102c96f85fe808b001c00085df002e16a423d83cb00360d748ee826d0b2617346968df111e223d40ca88410d2d010600380010012005c2028041025207c423d80010796011405fc0f907b619bc0a2936526ce05cc79e87012a5636fc2ae40b1800e00042028c870142074449181ff09b203fc2aa4041800e000400480170766101423d801b08a247dc136890924e602c40208f1112b2373c8a3812a8163331c00083cb01f20f6c73e88d326ca02667a881730509002600380010766101406c82af021a321c00480a7013218d42d485410bfe16842e185530eee102c74d80150c2a1c1c7a187e1024e1f8c2dc81f504120d6c3448a0c814f001c19d840519b6115c48794ac8133000408682530132058c09e83c28133011433780f907b6363c9b286910d1e0dc43134045800e000404f8015189a34dc70f4015800e101423b4009800e000406c840507660abc08691dd004e0bbc11992df013e03e46c7834080030bbc0004003977a1d7c5dd4001800e002400a8045186a150c1c281bf0012000400a8045046e026403f80f104ba49f42ed860519e6494421a80028133092c5c4407f972e0e545954045800e22ec0038009002a01141c48001070a026411f92c11a16299c17d81a508ea0c04053804f020a0a1c03f915d03ea055c10b40a780120054022838900020c6404cc16928f60e5c77a4045801200541328007002a000402287c5033a4b04215825500ff001c45d8015017e0552022c0071176001c1298001275e3bcc022829f18b2176c31d80ce808b00049d7801529d231fa00ac0071176005201ccb150d8a2c7a00ccf491639005600a800100120e1400c803903d23de40cc80448073001c00c86d50002005423d8009022600e42eb8d1b05aa006c03f80a7071e2d5c50f8b6500eb33bc03a407f8d5a006203ad17f086900e601c8009070a01fc35780188073001c00c86d5002a000400493af1de600e462c89e9098e346c16a947d0f920e3c0a640399de60f7c2ed86050c7600e42d48c0d1662300c60d8fa70e7a33dc56f87e904be32ac037c60110fd00e631d86050072150407185cc80733e9c0624019800200540048c7f007200647bc82b3008a01bc19b87d905c6363c1cc8b1c807300043638c7f002a11ec0048385022601d4612809906ba030c39b807f0b6600e42ef85d10162164c8bf90b3026d00e6004807508f60004363801501320e14061807f18fe01bc2c0833710ba371436c88d307da00e2061cc7f02924bd203ac11300021b1c63f801508f6002403a8c8701860b540a382a68187000463f8009070a0b1a03ac0070a7e006a022d54b073205e200ac47b0002002412980150daa011403a8a550472030c06488e501c2503408087e91c4a1dc429a88d30d221a3c1fa8145216615e4105887b10fe277c41885e2820323940618239054250343f48e2511a61a44347862709da04040fb4075800e011400a86d504a611ec08980d901c201d410c80a100020024150818d014e2f6460189ed178e2ecc48e8c1b28721fa42748124814f028405b80a7213e042c3b78fa7042626c467f839a821742cc84f82a10dc62e7c5dd87e911a60fdc10386a910fd029e1508bad17fa2f0427695132a523e9c2de409391a638941fb868f0c4d01d63568014808b001c03a8001117618dc15080450b5215042ef85530b42029c3404045800e000403a88bb008a18dc11f804f087a0a8404992c100120e140a0810b235e05ec0b5858110a105ee00381a700e9050600392c108564b8445d82e502fa391c0b54045800e01d404985b3258210ac11f88bb06ba0054129847b0002002408980d913d20e6c4d689af1362251c022817b1f7605042d4417b80020a8405080b7031a05045ec8c03178e2ecc60d94392a26427c1054141814223cc41087590a0a0504859917f049d05061508bad17fa24dc5e040c98192002203ac0e1000e01d4129800100124ebca3e81871de60364088814d028216a20a6cfa7027633fcaad413b890e301c5fc876f09da1fa4092c62711a504463e48bb280eb001c45d801504a6000400493af090e01d477a8ef30caa331c14c8c59019f181406785cd0b52038c2a040cf8c0a121ca1c80c5181a300c60d8cf70dfe014ca958c7b004503162438cc71e7e45fc21a8c07041e2ff203ac007090e0d74129847b022603644f4839b18b23bcc4d885db010e01d42e687250e5e1b7a043cc0d18062ecc39e8c1a80eb3cfc8bf8087086a110c6034015800e22ec23d81a9002a00041408218802b06a40008009002a08e416b940d01861a1c71288e4802b00040d48c7f019e001c00081bb027606a463f806f018a00543ec8ee3005100562bd807503461f3c34188210029031600392950a0600a4092814d022206140bd8857018906ee0c7813a8353001c09d800118fe069e69b92c082fb4b3c97f413b8002002409d817d030f51f41c88ef483070aa42e6417d800231fc23d92f50942052662c801d052e3bca0a0c5cd0cea0aa209dc13b000231fc9d78cff28f904ee00388bb000e12841ae800101b2044c63f92f503760cb2032c0070f26385c09d895907c10006004806504ca)))) (q (q (q (ReplayFast.packedGroup 6 0xbc076850701f60fe4a5786650c0a089414640fb82c22c7a076c733171d00be00383a1005d02a66638b89163a2eec5dc8bbd1bee2b7c234837880d7001c1d08001184a0b84017cfb101f6350c8ea40118002004431a8541005e1b5406485df0c2a1ba403585a10aa61ddc32887e10e421f8c35686f30e7e37a2035c5a900ca02a42e6850506e500be2d480090bea012c003802f0b52044c1ae806b036d00be2d480090bea00bc025cd3b0bfd00be2e180090bbe19342d485f510de01ac4ea85cd005323d421c805880230004008802f00960324014891d180603b45d940298002032407c80090052048c35688d307f60fe405b83db01d61a3c10480f30eee27fa079cb5517422eac74d8f3f0b7103ae1318bba8053000406480f90daa094c004802902ba234c0a283db0d5a033c06c80e397222fec5d38bcd1bee0fe430291b10cb1036634788d302e6189c307956709da139c30b80f305922d5417b88ae819f05145dd87cd095900a600080c90daa094c35680288193001c9b6809f0e8a0276010872b0af61e9a025c01100961ea4032866b0bf602a42b684d70d5a3d62017c0070002004436a82530d5a15cc04e876100d605ac014c0f911a60f6c0b98e7d2722032ca1a87232a56362c307802317562ea40f08e8c8023094c0048113002200a464380b1123a300c5e38b9d17ee2ecc3bb867b1cb200fc1fd802e816301e4055816307b502ae07c80010796234c05f83db07f60fe49b28f7b0d620e2c21b85e90e02488c7a8802280f3000404f80788053001c00883b7001200a42378e1e8053005c014409d800e0edc3ad8ad3078500a600380f907b64d949b386b10e02362c7ef80288107001c10289bc802f005c00d40298786321c6638b8917762e7c5dc86cf177a42441d18df708d2199a008c0010012044c008802914ae300c1688b6b178e2e7401e8bf7005a0244283911311aa0f6c3f984a904220fb404f896d0a9e0f9436d9157085606c43028609219100a600380110f520edc02595cb0012182c00080830052010404382eb263a0ac413781a0810f01141ed40418002027c02080608107004400482530052020c07c83db1b1e4d94348868f1ef61ac45c79091071610dc2f480232445020e000809f0012004403cc01700c343d42d84029801200665c48d3b16ad004600487a90a6a094c43789d5089a078c0088029008a08d4305801907b501169b2875f0cc90066000809f003201060038001237217dc3ff83a8805300240898cc700522f6460182d113da0244a1c87f522ae37640298211016a487a014ccc7002e006c29983db1cfa1ac49b2868f0cca1a6ca95944b0e25006e000809f003334dc1f24017800e00041f691b911aa19bc3ff86830d7d00465c48a2f178e2eec5dc8bbd08c223d48d28481087610e424f4009800e22ec00380010012005c17780110bbe150429583df0766101400c89090082006c2d085530052252480440298b4217442ef90310daa18d4014856529521ab437940298fd6177404e87be8033001c0008009002e0bbc00885df0a820ecc202851700523d3c2ff83810815004600380170002011448486d500120f7c23d83cb00320104033801118062ff43b7806111aa23441ed87d9093a0c8c0b7840105490186003801700020114484800908f61b5400c801117fa1dbc60183df00ce0f2c348806127b23fec923855c80c3001c23d80010012005c02286d512120064348801116be006c6018bfd062e1dbc592838f174e0f7c033848d07960184469855d210203ac055882119a62fe2030c0070fb21fc41918bf911f613ec22495428023001c004801707be00040228909003611ec36a80190082019c008806080cf019c525401187be544c276847b00020f2c008869100f203e49ec80832acd01e6a8984ed08f600041e580790fd2234c7ff808386a6189a03cc0072a2611ec00083cb16562d940158c0706461f6446983531ffd00ae27682270dfe410474991db0a1200aa030c6d507be2ecc5158b55175a38943f4876f0d22183c21986ad174101060038001002e242400d804080330f7c5178bc7177600645e08b571c4a1fa403088d2808b001c004801707be000423d83cb0a2e00a400d8079017e0114041808700020f2c51f8beb26ca2ff46c785e111aa1dbc0b286e0810f001c1ef847b00020f2ca89808706461f6446981451b1e23447ff81730aba07f4591408787be4bd466386870021020e5d68ba726ce3892022c001079628bc58e8bbb173e2ee43718bc10f021fa43cd868d0aba234a014c0070766101422884bd07b2502200bc2ef000e000408680d90052154c00485410d02011400385a901b216842a080170b9a1c943568f9111b1011600385a9000203642d085d10c6a0ecc20281130b86064400b818280530bbc0038029001203641508001021a094c23d83cb008a020c0b580f907b64f640a286910d1e157415182c9248e559c5fe4083800e036400480010052011436a82a1021a094c089801702221ab462c8605010e33cca1c92510276143c8ac80df15d651f412c8cd10105011600380d900831ab40504029800e002406c82a1000211ec1e580bf002e001c000847b01b200241508c8718fe043497a8cc70569005e003840500520c8a008c8d511a20b3400083cb0fe613b40084009800e00041d984050012) (ReplayFast.packedGroup 6 0x156070805511a200441778c7f03b24d947bd8095295e002474d85db11ea0294015409580221a8402a800905de31fc00081d9032e02ac4698ddf07da3cf41c080950556217c70187ab267e408424640aba6ca0044350877100aa0bbc63f800103b2065c12984b70156050e1c088d30556217c1f681c105360aec1f4405580220bbc63f8001032e1f64342805503ee026c0c58037070200443718c2503b2002407689332002050c5ac4037806e4d920ecc0e10002065c0d1800903e207a4008854903b231fc07d8c2507be019c0fb88d311a21a84a57817303fe2e3c5dc89fd040b3ef41fc828c83ff00246c788f51712225c21d83f9116507de3ec84890d09068e23281a283d30284008800103d23ec20f8c197002200040c381e98856119c47a8c7e832f0bbc0cb41d988ce38bc0d18da4832f00440048c7f032e3bcc97a8c59126651ea0eac75d1045065e008862100120bbc63f8ef325ea51ec343864d1a0240040a181d528f9050e089838b086e23cc10f8196800f050c00341d1857a001a0e4c309000d07161918006838311b400341bf8bd6001a0ddc221000d066e0cd8006836f508c00341b19452001a0d6d183000d05d60ba80068353373c00340d381a6001a084c109000d069e1568006834b070400340bd817a001a0d1c43f000d0686ae58006832b215c0034191aa46001a0c6d295000d061e9608006830b493400341838e76001a0bed1b9000d05ee8fb800682f3328c0034177873a001a0b7c417000d035e06b800682d33134003416586b6001a0b0c40d000d05562078006827710140034125840a001a07fc3b1000d038e1cf800681430e8400340898766001a025c359000d00461778010805f2f3c5de8c050c0a33cc4858658805728545c440298e8a0272008c0e1002200ac29585410b9600a401785df0b42154c2a085df0ca21ab43798de92952012a017c5a9001202842d480090bea170c6fb85df0b421944089800106ba08cc09986f30b2602248058cf3112e253a014c02b0012150400880f10a5616a42e58029005e028638188f480971b5431a80010d06027430a87e1022a1592017c5350bbe00242fa811300020f2c1ae806b0276173414a86f30b2648f437f8cf324a2093c1349039115e2504023802f0b260a542ef863506ce379405a84e703b225740f08266805f173491e8275134e26541ae86d500020f2c34a876102e605b430a869f092a425c64d8392805300ac00485a90bea012c003802b0bbe170c32680090b5217d4437800100d617342378028805700440048001005e03fc09480a101c6300c5988b9d176624745e38b6b1e9a141c3289513013a00ac34e8c0d12b221240d640e3802202840178001024a1ab40aa40a1800e0e8400880ff025200bc00480010d5a006c3b0816a8037028405b86d50002006c3b080f911a605cc067868f01c6001c1f680010796183cab381f505920d6c2ae80c722222e845d58f3f24a21962065c1290036049c36a80010ec203e49c88e7d11a6362c065413b800e0e8439d8fb100164a6207fc007005e0044004800101fe04ec2df8b31173a2f1c5b5850702ba027c04e86990e8a46e496e415d980603e460a8f4d0c1e1c0408a8fb923b6009209dc009027a357409d8155801202dc36a80010d06027407c88d302aa04ac0ae81578ef22c6458a8b29163e42440ab415581f20024067815502bb2e445af8bcd17f60fe40abca7d0771055600481412122053669d814996c62d640a3cf3f1bee19620a0cb5302022e5209ec001024a49cc663800107961a0c04e938501f239f4a7f860f1ea2234c39187212a561a442ae82110e322d840828b62813b027400340ff81fe000429a802f00220024356806b24e6331c0938c0316622e745e389ed17b23034283805315be018c1098cab13b626643b08c0315be1bfc00083cb01f230547a687231072132c0fc89aa824f049c00dc8d507b60fb400d4127a4e6331c1ae86d500021d8407c88d302e6033c3478127025f2e445fc8bfb07f20412093d27301f2234c73e8cc700020f2c391860f0e4254ac9e484e70aba08440f089cf025e02e40938f3f1bee249c1bc8518824f2f445e781059a5a1c4a07fc02f002203fc0828bc70c761ab45ec4105801204146ae812702ed04ee46881378fb20f9c07c412b963a1de45dd4127801234ec2f84105800249cc082812591aa0f6c1f68111813e042e87a872a820b001c3418105013b027c04e4105a70a03e473e832529fd03fe000802f0022002435685f100d603fc8258bc680d701ac00340ff800249cc07f876107b503fe66393f90daa00043b080f90f72234c69691fd019e0fe421d8658807b04047bd402f802200bc094803d00020f2c00b80f9017e0f6c3378f3d028a0fe49b2936702e61c046df82091bee024627888f0807b0024089803d180500be0088009022600bc60185bf007b2cc45ce823717ee1e6c52b82d1178e00f4048911311aa141c254820912860d3c38f81f907de1862035c79100d500be004860b002200bc07f82fd0f22234c02088d126ca3dec79e81010ef20d5458e41018e0223440b98001079642ec7a8952b1a76157207fd27307e202a403c80f91b1e15ba017c007000200bc3ad927300d7053c232843e805f01ac000801707b619bc1f6802f0f2248840a7402f80024d940048cc70152)) (q (ReplayFast.packedGroup 6 0x2e245e38bbb00222ef203fc00100ee027c06487af00f101de000847b021a0154000803300ee11ec038872b018501c600080090ad204ec04f92df00e205a203bc47b0002043402380559cfa03e400083cb11a21a443478cc711a61574a9582bf17f2300c5fd93792ab101260bc833b060e073c4ac8510808f000401cc3810067114c15581ac806338541c0401397fa466c6014011872e1182004c01100260024015c0e10bc900260048013005617fc2fa82ef1a7616a2015c0e100261504015835d0022174400485f502260bbc2d480310b26177c379829519e612d47de8df704d2090c4a2898d13ce00cc078852b0d960c8473886c322ee3ebc02393171bd244440b88694806702840008253010600cc11f81a31c2a1d94498403380560d7400980110e4a173492a863903ba08ba018c2ef0142004400985d100021ab409981831f62002c2e18725011a00cc6a185a08057038400980110d0a177c2a085d1001217d431a811305de16a401580f10a560c847de80310b261bcc14a8f3f1bee09a4127894505be52a4276871f008e074a018c0a1000204cc3d2402b80260bbc2d480110bbe15041ae85d1001217d431a82530056164c37982951e7e37dc7de8269049e263416f94a90aa61c540ce88af0e4a17340f3925480570bbc0508013002200040998fb10b9a10ac1544013802200ac00980e107bd00b641e8200802700ac02a82ef012a1b540048113018e30d405b8031002623444698173014a1dbc0168b9d118a2dac5ec89ed07f248b4190863b042a082c814897d068e124c9998df0805b000402a8009002200ac0638c3500262344341809511a60fb405680310daa02dc052876f02e600b40248fbd07f2082c01c922d064220c403f808480930f2c58c855d0572420403b80491ff102b60a980d7039a0622052c17317122c7453583f90655004e018802d012a015400880090056031c05b8c3500020bbc00986d502261f643f787f1014a02b45ce88c527ee141c1908049091208540be818b02b225f41f281bd1ca102b6004809505de031c0158c35006202943f880b701de18eca1c80ad040103be0048095018e2e2c69d8b58814b1fc43f780b717122f1c5ab84371f7a33bc6fb86690d9100c60088009018e0bbc0e0402d812a0154004802b018e02dc17780130e6e1b5401680ef0062029446888d30ede388c5ce88c516d62f644f6869107f23aac738815d0c76082481481030f6a1eea077c0950022002405b82ef1ece55243f487f117222f342838fbd0c760802016c0950022002401580c7016e30d4177811318362e5c5e08b2b16ca49645e993a1025a2ff40168eb9244e141c93d815123b6076a063c0e10002004c0d180a10056015417780950daa002400881f7005a00c40528e23173a23145ec8a5713da0c8431d887f11a620dc85383ed0a6a44442468709018e1654244818503510296018802d005602942ed863b0c0a234c79f91730ede49440f880a50c76002430292510ede234c8b98f3f00aa1b5400083cb17222c642ae9031063a420443f8833104d029604a8009179a2e2c519927d163e3894190868f0d2242449168e711f7a20c4532807f8a8e07ea018c02d0056015436a8009171228bc58e8bbb11a2234c8488a6b0f1100b6015805505de025436a80090022044c60d8b9717822cac03f8a4b17a604b44688eb911a61a441fc8f3f040208542a38df7062a0292015c00901c2048401581d50ee227fc711402b8242038412982ef012a00240cb81d5005600c47118b9d005a2dac5ec89ed11a218ec3478691249620dc54840318062176c31d860511a63cfc8b9876f24a207c4018863b0c0a0024928876f11a645cc79f80550daa00041e58b9116a615743138317058a13b4077403180261cdc04a8009179a2e2c5198b59071610dc46886690d1e18b4469909111e6262c313821100620da2015c1d5032e0484070825300aa0bbc36a8009171228bc5dd8bc716ae00ac1c588d10bd2234c84888f31bee1e2404285970355075609082ef001200440e0cc1b16ca496447a403189ce00c20cbc12101c20bbc04a800900223d9caa481970fd21fc451f8b91179a2d7c31d838b086e19a47de8200832f0004008801301c207dc0c582ef2a9201547b38121012a1b540048113172e292c5b292590c262f4c9d0824917fa19a43fa84a914ea25ec0de8cde8243004c0008055030e118c395401381c2004a037cbc71bbe2efa009c06f0382065c04a80550daa002400882ef18b23bcc2ed812103d2388c5ce8013118a1cf40ea4121832e00240088ef3012a316431d88d322e618142ed8c1b172e301c5fe8f3f24a20fe4333406f81c20254004801105de01bc0ec8c591de6176c0f48b9d0452004a037c2ef03b2015412981c1032e025436a80090022316477985db0c76234c8b9812103d2388c5ce80130e7a1d741fc848500dd07c67de8a628243002400881c105de025462c876f032e18ec46991730c0a00041e5883703d2388c5ce801302421bfc67b8a170c82463a0f4c1970012004431d88d322e61814102947a83b3065c004801118362e5c5258c0711a60fe41fd80e11bee0de45fe41c180220384243419781c20254004801105de316477995490c76176c302947b1e7e141c6fb80ab0fe23ef453a40ab97fa301c3fa8666814b25f43fc40958d5a) (ReplayFast.packedGroup 6 0xfe4245405381f24f6402981408103000400880130012042400d805d00e201dc46988d107da01e6910955504fa01e4395807f855643d433f87d680f331fca5786eb13860b8a03bc0010022004c3ec81f7013600dc46a83ed244100de395803680e308fc00080e3030e119470a9503001d017600d801300120044084806700020f2c23d810d004e00f407c93d907b605cc343868f0aba0b1416480550c1e54ac7ff92231fee303c5b18433182901565fd956f274a2ff2023d3d905920f6c347868702e603e4033860f2a563ffc9118ff7181e10cc5b1403d8002002401981c50fb22344343872b13fa52bc3758eef1605006e129803d07b6004c00d93d8807b004c0088001028600b600880010d6e07da00dc6ad0009005e0008009006607143a192211b4a3db447a8f151cbd004e00b80f90012004408488d307b605cc0a2803d10de00041e5801b005a1b54067868f00260fe4105820913be264c4e9805d00e205ac03b8009008e01547a18707099501c602e801701f200240088109028a0f6c469802d0daa033c347817300020f2c01e801b00260fe41048543009a01c45988c0317b230547a689ed02ba1d2491184df03c2257c23f80b9127501c607c88d307f20f6c3478173028a0044038807797f6051c5e640718a6a234c1fc820913a6082c4e68009009a00041f687370c1e01c43808f430202137c273814908fe11f429284c080e300245848b2917a2080479f8439062a23cc24990950236047449391710c390176356802c80ab002400083cb2ace011c38087c31922077c6c4404796122ca42af8baa805b002400b80f90022042446983db02e6051400083cb0d620b449b2800524461c047a182e3020204540fc8f510aba082c104896d13a600b4a578df70b3e13c467984cb0f7900b600481090c4202ec9b38371008637dc07a401b802e03e400480110212234c1ed8173028a00f412980050daa033c02a816b0d5a006c02380d907f205245fd8bcd005a335200dc0e30035015600b801107b603e44698253000a1b54067868f02e61ab40f1804707f2014c6018c150e0201fa029c0f911a605141fc814c800b05cc07c81450d620b449b292230e020b247a8800480272c645c880131729011e01e801701f22e740a08b90802f011c0088001109255cc01e80290c160bf4468801705a1011e01e8011197200040648078807b00240238053009a004407c88d307b605cc0a2847b00020f2c01e86d50d66033c347855d058a0b2419c9567160a2c945738ba6807b011c00880f911a60f6c23d8001079602fc35882d126ca0ba401e4053802203e446983db02e60514000813b08f60f2c3c980ff021a025c347855d057231f40ac82bb18761d3c53687510a5202340d6404780020054038403182b21e449338f232992148415d4013822a1572008c2ef002200041e5803101f239f4023801327b223440b98cc72a563d442ae94891662303460d94331829011e01880f9002200240298055008e234446983f902e6331c03b805d178e2cc46068b11182a27b45ec868f107232ac10581eb04e9017603b80550022014c02e813d024e14d4065405d806203e446886b126ca01743f0912880ef00c407c805300aa234473e94571ea21ab4168805d8022331c07c88d3008e0fe446886b1015204143324055806211ec02a841880a7002413d86ad0ad1011e5c88cc71cfa03e400083cb11a202644694031801200c477a8011008e31643248cc71de61814a1c80770a86029402986d500ba2cc46018c0d2a92306c56f8a51045a39c202ec0091dea19240089439198e01746038b2724960204227405d8c9250e491e805d2122080203bc031008e11ec061800100db00cc395405d9a5a2c945fe92f1064228140364047801200c477a80111de6195466380470a861ab4029c0a500123bd497a8c7f037237dc9058d05053a48f47de8c068063000404f8031013a014c3a2403180ba00440048543198e00c42b48017178e2cc46018c0d16222fdc5ce8bd905a24dc48bd85070dfe14c4a0294d1231e139c05a825a80bb000404f80090062004423d813b00664b7c0b4872b085623d402e8b31181a2c445ec8227023101be004827680d300243ca40318d5a00c2029c16125b900c60188009002e2c445fb8b9d05a2238a018c01500010046177825300ee01a407c8e7d002221bc0378013014a4f644688c5507f60fe4347802303c2183c457401180d239f407c807704a60024029803111a6331c1ed801102e6015434783f900c6276c03f812f01061c8427387230ba611f40ef802280ff27b403f8c02810701dc03480f90012014c018856911a6094c663801100aa0f6c347812f08c237dc017405380d239f407c807704a600241c488d1198e234c9e38083002205cc30780532a5601fe3918641115d01a6004807f0ad201a477a8c591de6181404a80851bda51f2052d47b1739025677994390c0a331c00083cb11a22354aa4859b093a0b346fb8cf30a8e080485280aa810b0004071868725ea1cac6f8846304763af2034c25300ee002403f8569198e21bc00880010192005c4f68c03181a2c445ec8b9d05a22fdc32e911300a637a4655806880ff00c403b807f1de6021446886870d5a4bd2042ca812a9100c600080e30061020e008800904a219545888b0508c22c1a008c00915fa))) (q (q (ReplayFast.packedGroup 6 0x555200cc0af1805005e0018001007200f2005c0e105de005c00480030212001400e80f90032048c075800b072e0f6c46981630d1e1a441fc86ad003e082401185c9000a052407984370eee23cc25f8bfa80470b6c0014019803a03e400b80090006042443782530e6e001429a81e307120f6c46983ed02e6007c01480190d1e00bc1fc806313d61e140198c1516d627b43808fb923b6008c01287268067002400f814c805f00241c483db0d1e007c07c88d302e6000c39b800107962e4457c8b5317162e542ae80e90c0a1c0415f8fb90c52476c57787c2803300645e340298006078c002875b0002149c0308159051d007600b8253000600143ad8001007e006c65c80b10c16010200bc017067600143ad80ff0012013c14881a10006351c04b80010276007463e82b100fa0aec0d68c3b2b1255b200ec00901fe0004001804f2656025c013813b002a027c10d816907d22564a8887cb021e221426e81e4802f000400181af15ae064c007815902d1004e0018001002a00f2005c00500122c143bb8afa800703841778029003a004c00280170006121c0048033003e002c01b80f911a61ab409886051e7e4944017875f17f62e441fc8658805f00a400b801d002600cc00280030016121c01b80090d5a04c43029251003e00bc5c9403780360002005c009005200740098017003e00140018679008a0f6c46a88d10f6a002c16681311d723794a1c871b0d7100a600280690ebe01ba005c033003a001400b800324e60f0c243875b008a182c46887d9008200143ad800101c6002c70a8c69138e003a00ec005078649cc2438001003a18cc053401d800a49cc243833b000204ec1e1875b003a00a44918ec7037e208421588f3006708d40024029800a005c0438002803b11ec0028017000649cc243800900020f2c023804504f600740988de511aa23442cc827e803b00040028015090d005e00285410ebe1732009c0050012080c3af8056800b03840024011872e2c2a006c0ed1711001617780050b52005c30a8011000a15042ef80170c2a1f8431a80130a56045400e800d0411007601980050b52005c0488614801b0024009804d000a14ac014801d002e1ba42ef85ef001a17d41cb86550a823fb40d980cd0086047c2d080df0f221ab42fd85930de600dc8ba94a906260984215870309be1c8c23f87d91da60e0a019c005001a17d46fb85a88027007400285a9001a004a014c0050b5200342fa85df001217bc00b861507fa150437483970caa18d42e1870f1bee1c1c277827507ba1b6a00ec005002e18542d48f1b0b99005e00280090bde15042ef8655001a17d41cb80170052007436a85a90ba23ef431a80330a560c8435685930de63cfc6fb824f13c600dc16f8e7122ee1a546f487ac806f06cc8b98494806716a4009c01311e900a62e885f50b5218d42e687251a2e34b4154821d00b610ac38183b5036603341e0811e803b00142d485df001217bc00685f5002e174400083970caa150431a85c30e1e0074014842b002614ac7d6864f07da16841f283e31e22056415d808f04fa576427a863c80533ef46778df704ea23cc249831f10ea1d2a00bc001002e006e01481610221005e4378001000a16a404f80170b9a23d421583e502fa05542bd815e802f00142d485df001217bc00685f50b8619543878d051bee0e5c2a0863500021bfc08b8059049e093413a86211336274400b852b0ac2100c3688f8f0412363454140178bea094c3d7870300bd003600285a9002e185400680119bbe1742006c017009200cc49186d5000a1ba430a80090bbe150400d80110bfe08e429591db0fc2045435680090bde177c32a86350b261bcc7dc83630aca05b4066800c806700142a085df002e18543f085c3009216a400485ef0caa18d400d85ff08163a6c38385b9070e14ac08a82090d1206d436d4017800201b400b401b800204ec0138036802f00142ef801b000200cc024813b0b5215041e585170702005c2058374809300142e68049003618540028f1b0b510126002801d803a16a2023c923006604ec07f8048803700142ef80c50a81004e21581870e05001617780048023000409d80090f26066c07f833b0c7e1bf47a78307034e214c79940058012004400d83db00264f641f6800500020174038804700ee0f1c2a5810b018205940fa855b24463052023c0010036004c23d8047178e2eec5df81d11781011e00480110026042400d83db27b20fb4038805d02e6019c00083cb0d1e157416282c900aa488c0238c1480e30174038407798fe1ac419880fb238e433c350407180020024029810b15661cac123846307050176356805398fe1ac46ef86a0806f002400092df281205dc060944502c9006e00280110026006c029803700ee234c46883ed000200240848078806f0004008803711a60fb402e86af06521caa02ec001244203dc02e848d2af901760008009244203dc6d284890b0217142e7863d0b5a161201bc00100221f640fb809b02b211941f283ed006e2352029c01b000200140088013027600cc016803d0e562f1c28b8016805b000409d800902ee20ba00dc0110002004c01688d307da0e0442f807e800b00240088109002602049ec83db02e6017400d80710a9603e41c48253000a1b54067868f0c1e014c5888bd918362dac5ce81eb106e) (ReplayFast.packedGroup 6 0x1264135800f0992462429c806d0d5e00542bf88f3000200240018499231214e435780150a3e01b40098536802b002c0008589030d003e000800f1c4e001c00084c9075e0a8400080090006126400682530125003e005800104d605fc007857f11e6002c000817f04d6003c26485370a3e1264009c003000a002428390910ede3a6c16540118a6e126454f8e26801f0004001800d001e01b40088538801f0004005817f003e147a006c00900060004073400b85de001c00085748013001c000851c800f0384000801309e6003425780090a3e001c1c482ef0a6e09ac264800b0932539c713801b0a46008400740098002006429d801509460004177826b000e14dc2648df7002a148c24c80090de2003e00180052122141c447820880130004001800508560bbc13580070a6e00242648019002a007471386d30a46126484888d3111e151c1f685b3129a0f9476194450062091c007401d8116000a00ac0010006001c29b800b0026002400d83ab1c4e4584004884909490036000800300160bbc0038537001200542bf800d1092006c713801d052645843e8401d8006000429b8e2707e603941e9400d8002000c26485370932148c006868f0d2242440028022802b000400980150016001c00e8019094614ea00ec00901420bbc4248cb900361abc0288c47014603f40e381a51fce0dfc4ac824507fe034a00ac00300020bbc00580070a6e09ac24c800900ca04dc00a801d0a460034000800309920bbc347869100020014001853700424244104402384120086000853704d612fc38b401d8002000c29b801b246a389a00ac00100121e4433580a100d616540a78e27038e04d472085211e1d004e356800b8006000400385370992004c29c400780020bbc135801d000e002c2798015095e008402780230a76009400d84a2804b000428f838d29ce389a011c92300121e4c19d81bb04822292010c015000e002406d83a7000e04fc00440158006000400389230932002404480d50a76005427e877b00f605d40b7818d0bf21acc0cf82c10b2209e200ac0890bf600d4742872a80171ab4003c0010006132429c868700160ebc003801506ae13ca00ac001000614e426482ef003a147c13584991c96148c00a801f99fe389a003c001000614e4264800b075e001c8b684f2800f000c0008089001614e424c84c90012007c0288e4b0a462124010875925c6008c0128007039618bc09c4025801221244ac8c6b0fa215eca2282728047002442480d70096034c63581f30af609ca010c0091092022400e85870fae1f442bd89591002063406b923902c9007e00180010a72132400580090462363a005c0010992007428f800b095e104c00180010012132429c868722a20f6a005c001000a000c0048791099214e434382ef08f609ac24d800a803b00040048177003a248c039814b0362059c96d84a700f614ec02683cd058200ec251401d8002000c24c84c9001214e472585231ae60cda00cc00901c63252004c2ef0011005e00080030023363c264400981c2000452c826b001214dc00880170a4637dc696801909f209d200cc0010006132400c83db0006001434786910415006600180010a6e424424c40178002006c0ad401382b6070a008c00104d6002429b82cf1c4d00260008a59093209ac00480110036148c009851f002e3f2429d40178276248c07f8f4f0e55004e00d813b124605dc386401180020044264800914b2126437f86ad0fbe13ca008c0050002389c264800914b21264135817702ce004429186d301ba004c29d87630d5a13cc2b486050511004e002800102ee059c71384c909321ab427985690c0a3e4414484fd0eb60f1400981ed0b461cac5658ab30041004e1e28de3124605dc19d83cd02ce06c40398699030245940d38c8f032247446af86f50ac500460d8807312461acc03d82c080130004001826b0a7200242648687001a027c69b8168801b0f6c0014009800229641358e270012147c0008539099211048bf8d2d11e621041278001000612643cd80010006001424c8fa72a520822004c003000a000429c847b04d6132434380090017135416940098002000c004853909921a1c1ed81770d4e041c7db884f036e4194182829b1101002600084c914b2002427e84a1050613ca004c001000a000c29c84c90d0e11ec13583cf05a500160008cb68007142c000c005001200ac17780e10002000c00480050b9615043bb85a103c61c12000c0e10002000c0598009000a0f2c2e5854106ea177c1c3840a80130384177800b000a04a429a83df000600242df800d01f2042409580131b1e234c1ed801102e61ab405b8017005e055c1fc8bcd17f60ff41004017800600143ad833c8027002c002812b0012000c00680f902520f7c0268d8f074a00460028beb0ef22c8a006c00b000a16fc09483df000600248a88011006e03ec006877926ca19ca008c00b000a04ac00183df02524544016801280170bbc070800b0006001400482a1002e03e4084860d003200440bf88d307b605cc343854b003e1dc460d8c0f172e2fc41fc83fd0d5a08045e94011800a0024101877100222e5a00cc00b000a0024001801705421d6c000813b07b6014c359810b0182065415d85210d5e364200bc00b000a0a84001817f0c22183400b80190012000c0bf818f1a76)) (q (ReplayFast.packedGroup 3 0x56003800f00120044000849904d61704a8a40138016003c0038177002649fc122845102f604ec013940925be1c341ec94450576145c71c91d102c9004e0008e27099200040048003000a01d41354011801e0004291400f81c20bbc00080090022003c29d801300da14dc00a842b0d5e16240eb872b1f6a0fb4005885f0016001c04d82ab21ea0a6c3eb82bb0af6319c2bb4015800e00040048003001e14ec19083df093203444108ed88023005400480010022000a00ac0010992389c13580150a3e000c00280091d36167200ac00b02ee0664009c0090002000c26484990fd2363c29c400f85de038400480010006) (q (ReplayFast.packedGroup 2 0xf7ca1a872303fa0004008800f000e000c00284991b26088c9ec4009801a00040088009002a389c00b853909921264161800b000e003c09d8019024a07bc15d86af0a4207247394019801602f439540158012000400880130a3e3f64135401381c2001c007800b0002004c29b826b0b82005429d8e63030d) (ReplayFast.packedGroup 1 0x5de0384000800f000e004c13585c10e2e003c00080070006003400a8591093211ec26480090a76))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h26 h45 h58 h59 h61 h64 h106 h111 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2783,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z870 u26 26),Z3868,(R Z870 u26 26),(R Z870 u26 26)⟩,⟨(R Z1506 u26 26),Z4151,(R Z1506 u26 26),(R Z1506 u26 26)⟩,Z2061⟩,⟨⟨(R u7 Z294 7),Z2886,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z993,Z3959,Z993,Z993⟩,Z1593,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z510,(R (R Z3259 u123 123) u125 125),Z510,Z510⟩,⟨(R u71 Z1144 71),(R Z4023 u45 45),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1744 u106 106),(R u57 Z2493 57)⟩,⟨⟨(R u70 Z674 70),Z3489,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1373 u123 123),Z4087,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1892,Z2666⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2806,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z902,Z3910,Z902,Z902⟩,⟨Z1529,Z4167,Z1529,Z1529⟩,Z2170⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2908,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z3975,Z1035,Z1035⟩,Z1620,Z2365⟩,⟨⟨(R Z551 u140 140),Z3309,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1181,(R Z4039 u45 45),Z1181,Z1181⟩,Z1775,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z726 71),Z3548,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1404,Z4103,Z1404,Z1404⟩,(R u70 Z1940 70),Z2688⟩⟩,⟨⟨⟨Z141,Z2824,Z141,Z141⟩,⟨Z935,Z3926,Z935,Z935⟩,Z1547,Z2229⟩,⟨⟨(R u65 Z399 65),(R u122 Z3089 122),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),Z3991,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1637,(R u111 Z2420 111)⟩,⟨⟨Z578,Z3351,Z578,Z578⟩,⟨Z1213,(R Z4055 u26 26),Z1213,Z1213⟩,Z1812,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z766,Z3632,Z766,Z766⟩,⟨Z1421,(R Z4119 u106 106),Z1421,Z1421⟩,(R u71 Z1988 71),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2847,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z963,Z3943,Z963,Z963⟩,Z1570,Z2256⟩,⟨⟨Z477,(R u122 Z3197 122),Z477,Z477⟩,⟨(R u70 Z1102 70),Z4007,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1695,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z630 u69 69),Z3390,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1328,Z4071,Z1328,Z1328⟩,Z1841,Z2650⟩,⟨⟨(R u1 Z800 1),Z3696,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1468,(R Z4135 u45 45),Z1468,Z1468⟩,Z2028,Z2759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2787,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z3898,Z876,Z876⟩,⟨Z1510,Z4155,Z1510,Z1510⟩,(R u57 Z2074 57)⟩,⟨⟨(R u71 Z301 71),Z2892,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z999,Z3963,Z999,Z999⟩,Z1601,Z2342⟩,⟨⟨Z521,Z3295,Z521,Z521⟩,⟨(R u71 Z1152 71),Z4027,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1749,(R u57 Z2502 57)⟩,⟨⟨Z682,Z3498,Z682,Z682⟩,⟨Z1381,(R Z4091 u106 106),Z1381,Z1381⟩,(R Z1902 u69 69),Z2675⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2810,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z911,Z3914,Z911,Z911⟩,Z1533,(R (R Z2194 u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z2926 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,Z3979,Z1043,Z1043⟩,Z1624,(R Z2380 u106 106)⟩,⟨⟨Z555,Z3313,Z555,Z555⟩,⟨Z1189,Z4043,Z1189,Z1189⟩,Z1784,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u111 (R u71 Z732 71) 111),Z3559,(R u111 (R u71 Z732 71) 111),(R u111 (R u71 Z732 71) 111)⟩,⟨Z1408,Z4107,Z1408,Z1408⟩,(R u70 Z1947 70),Z2692⟩⟩,⟨⟨⟨Z164,Z2833,Z164,Z164⟩,⟨Z945,Z3930,Z945,Z945⟩,Z1553,Z2233⟩,⟨⟨Z425,Z3096,Z425,Z425⟩,⟨(R u6 Z1074 6),Z3995,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1644 1),(R u111 Z2425 111)⟩,⟨⟨Z607,Z3359,Z607,Z607⟩,⟨(R u57 Z1234 57),(R Z4059 u26 26),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1824 u164 164),Z2627⟩,⟨⟨Z775,Z3641,Z775,Z775⟩,⟨Z1427,(R Z4123 u45 45),Z1427,Z1427⟩,(R u71 Z1997 71),Z2730⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2856,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z976 u148 148),(R Z3947 u26 26),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1575,Z2266⟩,⟨⟨Z484,(R u122 Z3202 122),Z484,Z484⟩,⟨(R u7 Z1113 7),Z4011,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1704,(R u111 Z2465 111)⟩,⟨⟨(R u6 Z644 6),Z3417,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1344 u59 59) u155 155),Z4075,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,Z1849,Z2654⟩,⟨⟨(R u1 Z808 1),Z3756,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4139 u45 45),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2037,Z2764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2792,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z886,Z3902,Z886,Z886⟩,⟨Z1516,Z4159,Z1516,Z1516⟩,Z2124⟩,⟨⟨(R u71 Z309 71),Z2898,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1003,Z3967,Z1003,Z1003⟩,(R (R Z1611 u64 64) u160 160),Z2348⟩,⟨⟨Z526,Z3300,Z526,Z526⟩,⟨Z1158,Z4031,Z1158,Z1158⟩,Z1758,Z2541⟩,⟨⟨(R u7 Z694 7),Z3506,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1385,Z4095,Z1385,Z1385⟩,(R u6 Z1918 6),Z2679⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2814,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,(R Z3918 u106 106),Z921,Z921⟩,Z1538,(R u111 Z2214 111)⟩,⟨⟨(R u1 Z370 1),(R u122 (R u121 Z2973 121) 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),(R Z3983 u26 26),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1629,(R u111 Z2411 111)⟩,⟨⟨Z559,Z3317,Z559,Z559⟩,⟨Z1196,Z4047,Z1196,Z1196⟩,Z1797,Z2583⟩,⟨⟨Z749,Z3586,Z749,Z749⟩,⟨Z1412,Z4111,Z1412,Z1412⟩,Z1952,Z2697⟩⟩,⟨⟨⟨Z190,Z2837,Z190,Z190⟩,⟨Z950,Z3934,Z950,Z950⟩,Z1561,Z2237⟩,⟨⟨Z448,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z448,Z448⟩,⟨(R u70 Z1086 70),Z3999,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1653 1),(R u111 Z2433 111)⟩,⟨⟨Z613,Z3376,Z613,Z613⟩,⟨(R u122 Z1310 122),Z4063,(R u122 Z1310 122),(R u122 Z1310 122)⟩,Z1828,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z784,Z3651,Z784,Z784⟩,⟨Z1439,Z4127,Z1439,Z1439⟩,(R u71 Z2003 71),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2860,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z980,Z3951,Z980,Z980⟩,Z1582,(R Z2270 u106 106)⟩,⟨⟨Z495,(R (R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64) u191 191),Z495,Z495⟩,⟨(R u7 Z1124 7),Z4015,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1715,(R u111 Z2470 111)⟩,⟨⟨(R u6 Z651 6),Z3427,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1348 u59 59) u155 155),(R Z4079 u106 106),(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,(R (R Z1876 u5 5) u45 45),Z2658⟩,⟨⟨(R u65 Z830 65),Z3817,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1484,Z4143,Z1484,Z1484⟩,Z2043,Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2801,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z896,Z3906,Z896,Z896⟩,⟨Z1520,Z4163,Z1520,Z1520⟩,(R (R Z2138 u58 58) u170 170)⟩,⟨⟨(R u71 Z313 71),Z2903,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1025 u5 5),Z3971,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1615,Z2357⟩,⟨⟨Z530,Z3305,Z530,Z530⟩,⟨Z1172,Z4035,Z1172,Z1172⟩,Z1769,Z2551⟩,⟨⟨(R u71 Z717 71),Z3524,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1395,Z4099,Z1395,Z1395⟩,(R u6 Z1924 6),Z2683⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2819,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,(R Z3922 u45 45),Z928,Z928⟩,Z1543,Z2225⟩,⟨⟨(R u1 Z382 1),(R u122 (R u121 Z2979 121) 122),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1057,Z3987,Z1057,Z1057⟩,Z1633,(R u111 Z2415 111)⟩,⟨⟨Z574,Z3321,Z574,Z574⟩,⟨Z1204,(R Z4051 u26 26),Z1204,Z1204⟩,Z1801,Z2606⟩,⟨⟨Z758,Z3603,Z758,Z758⟩,⟨Z1417,(R Z4115 u106 106),Z1417,Z1417⟩,(R u7 Z1968 7),Z2704⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2841,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z954,Z3938,Z954,Z954⟩,Z1565,Z2241⟩,⟨⟨(R Z469 u106 106),(R (R (R Z3183 u58 58) u61 61) u190 190),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u70 Z1095 70),Z4003,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1673 65),(R (R (R Z2456 u47 47) u64 64) u176 176)⟩,⟨⟨Z622,Z3384,Z622,Z622⟩,⟨(R u122 Z1315 122),Z4067,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1835,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z790,Z3668,Z790,Z790⟩,⟨(R (R Z1454 u61 61) u157 157),Z4131,(R (R Z1454 u61 61) u157 157),(R (R Z1454 u61 61) u157 157)⟩,Z2019,Z2753⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z2880 u64 64) u184 184),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z986,Z3955,Z986,Z986⟩,Z1586,(R u111 Z2304 111)⟩,⟨⟨Z503,(R (R (R (R Z3237 u47 47) u59 59) u61 61) u191 191),Z503,Z503⟩,⟨(R u7 Z1130 7),Z4019,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1725,Z2476⟩,⟨⟨(R u70 Z667 70),Z3469,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1369 u89 89),Z4083,(R Z1369 u89 89),(R Z1369 u89 89)⟩,Z1884,Z2662⟩,⟨⟨Z849,Z3824,Z849,Z849⟩,⟨Z1496,Z4147,Z1496,Z1496⟩,Z2051,Z2777⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2784,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z872,Z3895,Z872,Z872⟩,⟨(R Z1507 u26 26),Z4152,(R Z1507 u26 26),(R Z1507 u26 26)⟩,Z2062⟩,⟨⟨(R u7 Z296 7),Z2889,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z995,Z3960,Z995,Z995⟩,Z1595,Z2329⟩,⟨⟨Z512,Z3292,Z512,Z512⟩,⟨(R u71 Z1146 71),Z4024,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1745 u106 106),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z676 70),Z3491,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4088,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1895,Z2667⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2807,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z903,Z3911,Z903,Z903⟩,Z1530,Z2185⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2909,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,Z3976,Z1037,Z1037⟩,Z1621,Z2369⟩,⟨⟨(R Z552 u140 140),Z3310,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1184,Z4040,Z1184,Z1184⟩,Z1777,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u111 (R u71 Z727 71) 111),Z3550,(R u111 (R u71 Z727 71) 111),(R u111 (R u71 Z727 71) 111)⟩,⟨Z1405,(R Z4104 u45 45),Z1405,Z1405⟩,(R u70 Z1941 70),Z2689⟩⟩,⟨⟨⟨Z161,Z2829,Z161,Z161⟩,⟨Z937,Z3927,Z937,Z937⟩,Z1549,Z2230⟩,⟨⟨(R u65 Z405 65),(R u122 Z3090 122),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z3992,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1638,(R u111 Z2421 111)⟩,⟨⟨Z579,Z3352,Z579,Z579⟩,⟨(R u57 Z1229 57),(R Z4056 u26 26),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1817,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z768,Z3633,Z768,Z768⟩,⟨Z1423,(R Z4120 u106 106),Z1423,Z1423⟩,(R u71 Z1991 71),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2849,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z972 u148 148),Z3944,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1571,Z2257⟩,⟨⟨Z478,Z3198,Z478,Z478⟩,⟨(R u70 Z1103 70),Z4008,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1696,(R u111 Z2462 111)⟩,⟨⟨Z633,Z3412,Z633,Z633⟩,⟨Z1334,Z4072,Z1334,Z1334⟩,Z1846,Z2651⟩,⟨⟨(R u1 Z802 1),Z3742,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R (R Z1476 u89 89) u125 125),(R Z4136 u45 45),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2033,Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2788,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,Z3899,Z880,Z880⟩,⟨Z1511,Z4156,Z1511,Z1511⟩,(R u57 Z2078 57)⟩,⟨⟨(R u71 Z302 71),Z2893,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1000,Z3964,Z1000,Z1000⟩,(R Z1608 u160 160),Z2343⟩,⟨⟨Z522,Z3297,Z522,Z522⟩,⟨(R u71 Z1153 71),Z4028,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1751,(R u57 Z2503 57)⟩,⟨⟨Z686,Z3500,Z686,Z686⟩,⟨Z1382,Z4092,Z1382,Z1382⟩,Z1905,Z2676⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2811,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z913,Z3915,Z913,Z913⟩,Z1534,(R (R (R Z2195 u47 47) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z2927 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,Z3980,Z1045,Z1045⟩,Z1625,(R Z2381 u106 106)⟩,⟨⟨Z556,Z3314,Z556,Z556⟩,⟨Z1191,Z4044,Z1191,Z1191⟩,Z1786,(R u122 Z2578 122)⟩,⟨⟨Z739,Z3560,Z739,Z739⟩,⟨Z1409,Z4108,Z1409,Z1409⟩,(R u70 Z1949 70),Z2693⟩⟩,⟨⟨⟨Z187,Z2834,Z187,Z187⟩,⟨Z947,Z3931,Z947,Z947⟩,Z1555,Z2234⟩,⟨⟨Z428,(R Z3103 u123 123),Z428,Z428⟩,⟨(R u6 Z1076 6),Z3996,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1647 1),(R u111 Z2427 111)⟩,⟨⟨Z609,Z3372,Z609,Z609⟩,⟨(R u57 Z1235 57),(R Z4060 u26 26),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1825 u164 164),Z2630⟩,⟨⟨Z777,Z3642,Z777,Z777⟩,⟨Z1428,Z4124,Z1428,Z1428⟩,(R u111 (R u71 Z1999 71) 111),Z2736⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2857,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z977 u148 148),(R Z3948 u26 26),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1576,Z2267⟩,⟨⟨Z487,(R u122 Z3203 122),Z487,Z487⟩,⟨(R u7 Z1116 7),Z4012,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1705,(R u111 Z2467 111)⟩,⟨⟨(R u6 Z647 6),Z3422,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4076,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,Z1850,Z2655⟩,⟨⟨(R Z814 u145 145),Z3800,(R Z814 u145 145),(R Z814 u145 145)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4140,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2038,Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2793,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z889,Z3903,Z889,Z889⟩,⟨Z1517,Z4160,Z1517,Z1517⟩,Z2126⟩,⟨⟨(R u71 Z310 71),Z2899,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1004,Z3968,Z1004,Z1004⟩,(R (R Z1612 u64 64) u160 160),(R Z2351 u45 45)⟩,⟨⟨Z527,Z3301,Z527,Z527⟩,⟨Z1163,(R Z4032 u26 26),Z1163,Z1163⟩,Z1760,Z2544⟩,⟨⟨(R u7 Z697 7),Z3517,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1392,Z4096,Z1392,Z1392⟩,(R u6 Z1920 6),Z2680⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2815,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z924,Z3919,Z924,Z924⟩,Z1539,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u1 Z373 1),(R u122 (R u121 Z2974 121) 122),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1054 u69 69),(R Z3984 u26 26),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1630,(R u111 Z2412 111)⟩,⟨⟨Z560,Z3318,Z560,Z560⟩,⟨Z1198,(R Z4048 u26 26),Z1198,Z1198⟩,Z1798,(R u122 Z2587 122)⟩,⟨⟨Z751,Z3598,Z751,Z751⟩,⟨Z1413,Z4112,Z1413,Z1413⟩,Z1958,Z2699⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2838,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z3935,Z951,Z951⟩,Z1562,Z2238⟩,⟨⟨Z450,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z450,Z450⟩,⟨(R u70 Z1089 70),Z4000,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1656 1),(R u111 Z2434 111)⟩,⟨⟨Z616,Z3378,Z616,Z616⟩,⟨Z1312,Z4064,Z1312,Z1312⟩,Z1830,(R Z2643 u113 113)⟩,⟨⟨Z786,Z3661,Z786,Z786⟩,⟨(R (R Z1450 u61 61) u157 157),Z4128,(R (R Z1450 u61 61) u157 157),(R (R Z1450 u61 61) u157 157)⟩,(R u111 (R u71 Z2004 71) 111),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2862,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z981,Z3952,Z981,Z981⟩,Z1583,(R Z2272 u106 106)⟩,⟨⟨Z496,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z496,Z496⟩,⟨(R u7 Z1126 7),(R Z4016 u26 26),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1716,(R u111 Z2471 111)⟩,⟨⟨(R u6 Z653 6),Z3441,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1353,Z4080,Z1353,Z1353⟩,Z1880,Z2659⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3818,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1485,Z4144,Z1485,Z1485⟩,Z2045,Z2770⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2802,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z897,(R Z3907 u26 26),Z897,Z897⟩,⟨Z1522,Z4164,Z1522,Z1522⟩,(R (R Z2140 u58 58) u170 170)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2904,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1027 u5 5),Z3972,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1616,Z2358⟩,⟨⟨Z532,Z3306,Z532,Z532⟩,⟨Z1174,Z4036,Z1174,Z1174⟩,Z1772,Z2553⟩,⟨⟨(R u71 Z720 71),Z3545,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1396 u26 26),Z4100,(R Z1396 u26 26),(R Z1396 u26 26)⟩,(R u6 Z1925 6),Z2684⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2820,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z929,Z3923,Z929,Z929⟩,Z1544,Z2226⟩,⟨⟨(R u1 Z383 1),(R u122 (R u121 Z2981 121) 122),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1060 6),Z3988,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1634,(R u111 Z2416 111)⟩,⟨⟨Z575,Z3323,Z575,Z575⟩,⟨Z1207,(R (R Z4052 u26 26) u106 106),Z1207,Z1207⟩,Z1803,Z2613⟩,⟨⟨Z760,Z3610,Z760,Z760⟩,⟨Z1418,(R Z4116 u106 106),Z1418,Z1418⟩,(R u7 Z1971 7),Z2707⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2843,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z957,Z3940,Z957,Z957⟩,Z1566,Z2242⟩,⟨⟨(R Z472 u106 106),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u70 Z1097 70),Z4004,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1679 65),(R (R (R Z2458 u47 47) u64 64) u176 176)⟩,⟨⟨Z625,Z3385,Z625,Z625⟩,⟨(R Z1316 u89 89),(R Z4068 u45 45),(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1837,Z2647⟩,⟨⟨Z792,Z3670,Z792,Z792⟩,⟨Z1456,(R Z4132 u45 45),Z1456,Z1456⟩,Z2022,Z2754⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z2881 u64 64) u184 184),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z987,Z3956,Z987,Z987⟩,Z1587,(R u111 Z2306 111)⟩,⟨⟨Z504,(R u111 Z3245 111),Z504,Z504⟩,⟨(R Z1132 u151 151),Z4020,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1731,Z2480⟩,⟨⟨(R u70 Z668 70),Z3470,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4084,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1886,Z2663⟩,⟨⟨Z852,Z3825,Z852,Z852⟩,⟨Z1497,Z4148,Z1497,Z1497⟩,Z2054,Z2780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2785,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z3896,Z873,Z873⟩,⟨Z1508,Z4153,Z1508,Z1508⟩,(R u57 Z2067 57)⟩,⟨⟨(R u7 Z297 7),Z2890,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z996,(R Z3961 u45 45),Z996,Z996⟩,Z1598,Z2340⟩,⟨⟨Z516,Z3293,Z516,Z516⟩,⟨(R u71 Z1148 71),Z4025,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1746,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z677 70),Z3495,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1375,Z4089,Z1375,Z1375⟩,(R Z1900 u69 69),Z2670⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2808,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z905,Z3912,Z905,Z905⟩,Z1531,(R (R (R Z2191 u47 47) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2910,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,Z3977,Z1039,Z1039⟩,Z1622,Z2371⟩,⟨⟨(R Z553 u140 140),Z3311,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1186,Z4041,Z1186,Z1186⟩,Z1778,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z729 71),Z3553,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1406,Z4105,Z1406,Z1406⟩,(R u70 Z1944 70),Z2690⟩⟩,⟨⟨⟨Z162,Z2830,Z162,Z162⟩,⟨Z939,Z3928,Z939,Z939⟩,Z1550,Z2231⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u122 Z3091 122),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1071 6),(R Z3993 u106 106),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1639,(R u111 Z2422 111)⟩,⟨⟨Z580,Z3353,Z580,Z580⟩,⟨(R u57 Z1231 57),(R Z4057 u26 26),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1820 u164 164),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z771,Z3635,Z771,Z771⟩,⟨Z1425,(R Z4121 u106 106),Z1425,Z1425⟩,(R u111 (R u71 Z1993 71) 111),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2850,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z973 u148 148),Z3945,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1572,Z2258⟩,⟨⟨Z480,Z3200,Z480,Z480⟩,⟨Z1105,Z4009,Z1105,Z1105⟩,Z1698,(R u111 Z2463 111)⟩,⟨⟨(R u6 Z641 6),Z3413,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1336,Z4073,Z1336,Z1336⟩,Z1847,Z2652⟩,⟨⟨(R u1 Z804 1),Z3743,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z4137 u45 45),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2034,Z2761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2790,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z3900,Z882,Z882⟩,⟨Z1512,Z4157,Z1512,Z1512⟩,(R u57 Z2080 57)⟩,⟨⟨(R u71 Z303 71),Z2896,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1001,Z3965,Z1001,Z1001⟩,(R (R Z1609 u64 64) u160 160),Z2345⟩,⟨⟨Z524,Z3298,Z524,Z524⟩,⟨(R u71 Z1155 71),Z4029,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1752,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z688 7),Z3501,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1383,(R Z4093 u45 45),Z1383,Z1383⟩,(R u6 Z1912 6),Z2677⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2812,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z916,Z3916,Z916,Z916⟩,Z1535,(R u111 Z2203 111)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z2928 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1048,Z3981,Z1048,Z1048⟩,Z1627,(R u111 Z2409 111)⟩,⟨⟨Z557,Z3315,Z557,Z557⟩,⟨Z1193,Z4045,Z1193,Z1193⟩,Z1789,(R u122 Z2581 122)⟩,⟨⟨Z745,Z3581,Z745,Z745⟩,⟨Z1410,Z4109,Z1410,Z1410⟩,(R u70 Z1950 70),Z2694⟩⟩,⟨⟨⟨Z188,Z2835,Z188,Z188⟩,⟨Z948,Z3932,Z948,Z948⟩,Z1558,Z2235⟩,⟨⟨Z434,Z3158,Z434,Z434⟩,⟨(R u6 Z1077 6),(R Z3997 u45 45),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1649 1),(R u111 Z2430 111)⟩,⟨⟨Z610,Z3373,Z610,Z610⟩,⟨(R Z1237 u26 26),(R Z4061 u26 26),(R Z1237 u26 26),(R Z1237 u26 26)⟩,Z1826,Z2639⟩,⟨⟨Z778,Z3644,Z778,Z778⟩,⟨Z1429,Z4125,Z1429,Z1429⟩,(R u71 Z2000 71),Z2742⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2858,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z978,Z3949,Z978,Z978⟩,Z1578,Z2268⟩,⟨⟨Z490,(R Z3208 u125 125),Z490,Z490⟩,⟨(R u7 Z1118 7),Z4013,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1707,(R u111 Z2468 111)⟩,⟨⟨(R u6 Z648 6),Z3424,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4077,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,Z1851,Z2656⟩,⟨⟨(R u65 Z821 65),Z3810,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1481,Z4141,Z1481,Z1481⟩,Z2040,Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2794,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,Z3904,Z894,Z894⟩,⟨Z1518,Z4161,Z1518,Z1518⟩,Z2128⟩,⟨⟨(R u71 Z311 71),Z2900,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1013,Z3969,Z1013,Z1013⟩,(R (R Z1613 u64 64) u160 160),(R Z2353 u45 45)⟩,⟨⟨Z528,Z3303,Z528,Z528⟩,⟨Z1168,Z4033,Z1168,Z1168⟩,Z1763,Z2547⟩,⟨⟨(R u7 Z703 7),Z3519,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1393,Z4097,Z1393,Z1393⟩,(R u6 Z1921 6),Z2681⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2817,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,Z3920,Z925,Z925⟩,Z1540,Z2223⟩,⟨⟨(R u1 Z376 1),(R u122 (R u121 Z2976 121) 122),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1055 u69 69),Z3985,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1631,(R u111 Z2413 111)⟩,⟨⟨Z564,Z3319,Z564,Z564⟩,⟨Z1200,(R Z4049 u26 26),Z1200,Z1200⟩,Z1799,(R Z2590 u113 113)⟩,⟨⟨Z752,Z3599,Z752,Z752⟩,⟨Z1414,(R Z4113 u106 106),Z1414,Z1414⟩,(R u7 Z1962 7),Z2700⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2839,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z952,Z3936,Z952,Z952⟩,Z1563,Z2239⟩,⟨⟨Z453,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z453,Z453⟩,⟨(R u70 Z1091 70),Z4001,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1661 u161 161),Z2435⟩,⟨⟨Z618,Z3380,Z618,Z618⟩,⟨(R u122 Z1313 122),Z4065,(R u122 Z1313 122),(R u122 Z1313 122)⟩,Z1831,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z787,Z3663,Z787,Z787⟩,⟨(R (R Z1451 u61 61) u157 157),Z4129,(R (R Z1451 u61 61) u157 157),(R (R Z1451 u61 61) u157 157)⟩,Z2011,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2869,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z983,Z3953,Z983,Z983⟩,Z1584,(R Z2273 u106 106)⟩,⟨⟨Z500,(R (R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64) u191 191),Z500,Z500⟩,⟨(R u7 Z1127 7),Z4017,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1720,Z2474⟩,⟨⟨(R u70 Z661 70),Z3443,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1354,(R Z4081 u45 45),Z1354,Z1354⟩,Z1881,Z2660⟩,⟨⟨Z845,Z3820,Z845,Z845⟩,⟨Z1490,Z4145,Z1490,Z1490⟩,Z2048,Z2771⟩⟩⟩,⟨⟨⟨⟨Z35,Z2804,Z35,Z35⟩,⟨Z898,(R Z3908 u26 26),Z898,Z898⟩,⟨Z1523,Z4165,Z1523,Z1523⟩,(R (R Z2141 u58 58) u170 170)⟩,⟨⟨Z315,Z2906,Z315,Z315⟩,⟨Z1032,Z3973,Z1032,Z1032⟩,Z1617,Z2359⟩,⟨⟨Z538,Z3307,Z538,Z538⟩,⟨Z1176,(R Z4037 u106 106),Z1176,Z1176⟩,Z1773,Z2554⟩,⟨⟨(R u111 (R u71 Z721 71) 111),Z3546,(R u111 (R u71 Z721 71) 111),(R u111 (R u71 Z721 71) 111)⟩,⟨Z1402,Z4101,Z1402,Z1402⟩,(R u70 Z1935 70),Z2685⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2821,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z931,Z3924,Z931,Z931⟩,Z1545,Z2227⟩,⟨⟨(R Z391 u137 137),(R u122 (R Z2998 u106 106) 122),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1063 6),Z3989,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1635,(R u111 Z2418 111)⟩,⟨⟨Z576,Z3327,Z576,Z576⟩,⟨Z1210,(R Z4053 u26 26),Z1210,Z1210⟩,Z1805,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z761,Z3611,Z761,Z761⟩,⟨Z1419,(R Z4117 u106 106),Z1419,Z1419⟩,(R u7 Z1974 7),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2844,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z958,Z3941,Z958,Z958⟩,Z1567,Z2243⟩,⟨⟨(R Z473 u106 106),(R u122 Z3195 122),(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u70 Z1099 70),Z4005,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1687 u105 105) u113 113),(R (R (R Z2459 u47 47) u64 64) u176 176)⟩,⟨⟨(R Z627 u69 69),Z3386,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1322,Z4069,Z1322,Z1322⟩,Z1838,Z2648⟩,⟨⟨(R u1 Z795 1),Z3689,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1457,(R Z4133 u45 45),Z1457,Z1457⟩,Z2023,Z2755⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z2884 u64 64) u184 184),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z989,(R Z3957 u106 106),Z989,Z989⟩,Z1589,Z2311⟩,⟨⟨Z506,(R u111 Z3247 111),Z506,Z506⟩,⟨(R u71 Z1139 71),(R Z4021 u106 106),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1742,Z2487⟩,⟨⟨(R u70 Z670 70),Z3472,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4085,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1889,Z2664⟩,⟨⟨Z858,Z3854,Z858,Z858⟩,⟨(R Z1502 u26 26),Z4149,(R Z1502 u26 26),(R Z1502 u26 26)⟩,Z2059,Z2781⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2786,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3897,Z875,Z875⟩,⟨Z1509,Z4154,Z1509,Z1509⟩,(R u57 Z2072 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2891,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z998,(R Z3962 u45 45),Z998,Z998⟩,Z1599,Z2341⟩,⟨⟨Z519,Z3294,Z519,Z519⟩,⟨(R u71 Z1150 71),Z4026,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1748,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z679 70),Z3496,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1380,Z4090,Z1380,Z1380⟩,(R Z1901 u69 69),Z2674⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2809,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z907,Z3913,Z907,Z907⟩,Z1532,(R (R (R Z2193 u47 47) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2911,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z3978,Z1041,Z1041⟩,Z1623,(R Z2377 u106 106)⟩,⟨⟨Z554,Z3312,Z554,Z554⟩,⟨Z1187,Z4042,Z1187,Z1187⟩,Z1780,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u111 (R u71 Z730 71) 111),Z3557,(R u111 (R u71 Z730 71) 111),(R u111 (R u71 Z730 71) 111)⟩,⟨Z1407,Z4106,Z1407,Z1407⟩,(R u70 Z1946 70),Z2691⟩⟩,⟨⟨⟨Z163,Z2832,Z163,Z163⟩,⟨Z942,Z3929,Z942,Z942⟩,Z1552,Z2232⟩,⟨⟨Z421,(R u122 Z3093 122),Z421,Z421⟩,⟨(R u6 Z1073 6),(R Z3994 u106 106),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1640,(R u111 Z2424 111)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3357,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R u57 Z1232 57),(R Z4058 u26 26),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1823 u164 164),Z2626⟩,⟨⟨Z772,Z3639,Z772,Z772⟩,⟨Z1426,(R Z4122 u106 106),Z1426,Z1426⟩,(R u71 Z1994 71),Z2729⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2855,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z975 u148 148),Z3946,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1573,Z2259⟩,⟨⟨Z481,(R u122 Z3201 122),Z481,Z481⟩,⟨Z1110,Z4010,Z1110,Z1110⟩,Z1701,(R u111 Z2464 111)⟩,⟨⟨(R u6 Z642 6),Z3415,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1339,Z4074,Z1339,Z1339⟩,Z1848,Z2653⟩,⟨⟨(R u1 Z806 1),Z3746,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1478 u125 125),(R Z4138 u45 45),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2035,Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2791,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z3901,Z884,Z884⟩,⟨Z1513,Z4158,Z1513,Z1513⟩,Z2122⟩,⟨⟨(R u71 Z308 71),Z2897,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1002,Z3966,Z1002,Z1002⟩,(R (R Z1610 u64 64) u160 160),Z2346⟩,⟨⟨Z525,Z3299,Z525,Z525⟩,⟨(R u71 Z1156 71),Z4030,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1754,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z691 7),Z3505,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1384,Z4094,Z1384,Z1384⟩,(R u6 Z1915 6),Z2678⟩⟩,⟨⟨⟨Z88,Z2813,Z88,Z88⟩,⟨Z919,(R Z3917 u106 106),Z919,Z919⟩,Z1537,Z2205⟩,⟨⟨Z368,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z368,Z368⟩,⟨(R Z1051 u69 69),Z3982,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1628,(R u111 Z2410 111)⟩,⟨⟨Z558,Z3316,Z558,Z558⟩,⟨Z1194,Z4046,Z1194,Z1194⟩,Z1794,(R u122 Z2582 122)⟩,⟨⟨Z746,Z3582,Z746,Z746⟩,⟨Z1411,Z4110,Z1411,Z1411⟩,(R u70 Z1951 70),Z2695⟩⟩,⟨⟨⟨Z189,Z2836,Z189,Z189⟩,⟨Z949,Z3933,Z949,Z949⟩,Z1560,Z2236⟩,⟨⟨(R Z442 u26 26),Z3178,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨(R Z1079 u150 150),(R Z3998 u45 45),(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R u1 Z1650 1),(R u111 Z2432 111)⟩,⟨⟨Z612,Z3375,Z612,Z612⟩,⟨(R u122 Z1308 122),(R Z4062 u26 26),(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1827,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z781,Z3645,Z781,Z781⟩,⟨Z1430,Z4126,Z1430,Z1430⟩,(R u111 (R u71 Z2002 71) 111),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2859,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z979,Z3950,Z979,Z979⟩,Z1579,Z2269⟩,⟨⟨Z493,Z3211,Z493,Z493⟩,⟨(R u7 Z1120 7),Z4014,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1710,(R u111 Z2469 111)⟩,⟨⟨(R u6 Z650 6),Z3425,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4078,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R (R Z1874 u5 5) u45 45),Z2657⟩,⟨⟨(R u65 Z824 65),Z3811,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1483,Z4142,Z1483,Z1483⟩,Z2042,Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2800,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,Z3905,Z895,Z895⟩,⟨Z1519,Z4162,Z1519,Z1519⟩,Z2135⟩,⟨⟨(R u71 Z312 71),Z2902,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1022,Z3970,Z1022,Z1022⟩,Z1614,(R Z2354 u45 45)⟩,⟨⟨Z529,Z3304,Z529,Z529⟩,⟨Z1170,Z4034,Z1170,Z1170⟩,Z1768,Z2548⟩,⟨⟨(R u71 Z714 71),Z3522,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1394,Z4098,Z1394,Z1394⟩,(R u6 Z1923 6),Z2682⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2818,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z926,(R Z3921 u45 45),Z926,Z926⟩,Z1541,Z2224⟩,⟨⟨(R u1 Z379 1),(R u122 (R u121 Z2977 121) 122),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1056 u69 69),Z3986,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1632,(R u111 Z2414 111)⟩,⟨⟨Z566,Z3320,Z566,Z566⟩,⟨Z1202,(R Z4050 u26 26),Z1202,Z1202⟩,Z1800,Z2594⟩,⟨⟨Z755,Z3602,Z755,Z755⟩,⟨Z1415,(R (R Z4114 u45 45) u106 106),Z1415,Z1415⟩,(R u7 Z1965 7),Z2703⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2840,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z953,Z3937,Z953,Z953⟩,Z1564,Z2240⟩,⟨⟨Z459,(R (R (R Z3182 u61 61) u64 64) u190 190),Z459,Z459⟩,⟨(R u70 Z1093 70),Z4002,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1670 65),Z2450⟩,⟨⟨Z619,Z3382,Z619,Z619⟩,⟨(R u122 Z1314 122),(R Z4066 u106 106),(R u122 Z1314 122),(R u122 Z1314 122)⟩,Z1832,(R Z2645 u123 123)⟩,⟨⟨Z789,Z3665,Z789,Z789⟩,⟨(R (R Z1453 u61 61) u157 157),Z4130,(R (R Z1453 u61 61) u157 157),(R (R Z1453 u61 61) u157 157)⟩,Z2016,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2875,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z984,Z3954,Z984,Z984⟩,Z1585,Z2274⟩,⟨⟨Z501,(R (R (R (R Z3236 u47 47) u59 59) u64 64) u191 191),Z501,Z501⟩,⟨(R u7 Z1129 7),Z4018,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1722,Z2475⟩,⟨⟨(R u70 Z664 70),Z3446,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1365,Z4082,Z1365,Z1365⟩,Z1883,Z2661⟩,⟨⟨Z846,Z3823,Z846,Z846⟩,⟨Z1491,Z4146,Z1491,Z1491⟩,Z2049,Z2776⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2805,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z900,Z3909,Z900,Z900⟩,⟨Z1528,Z4166,Z1528,Z1528⟩,(R (R Z2143 u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2907,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,Z3974,Z1034,Z1034⟩,Z1618,Z2363⟩,⟨⟨(R Z550 u140 140),Z3308,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1178,Z4038,Z1178,Z1178⟩,Z1774,Z2560⟩,⟨⟨(R u71 Z723 71),Z3547,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1403,(R Z4102 u106 106),Z1403,Z1403⟩,(R u70 Z1938 70),Z2686⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2823,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z933,Z3925,Z933,Z933⟩,Z1546,Z2228⟩,⟨⟨(R u65 Z396 65),Z3052,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),Z3990,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1636,(R u111 Z2419 111)⟩,⟨⟨Z577,Z3328,Z577,Z577⟩,⟨Z1212,(R (R Z4054 u26 26) u45 45),Z1212,Z1212⟩,Z1806,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z763,Z3613,Z763,Z763⟩,⟨Z1420,(R Z4118 u106 106),Z1420,Z1420⟩,(R u7 Z1977 7),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2845,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z962,Z3942,Z962,Z962⟩,Z1569,Z2254⟩,⟨⟨Z474,(R u122 Z3196 122),Z474,Z474⟩,⟨(R u70 Z1100 70),Z4006,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1693,(R (R (R Z2460 u47 47) u64 64) u176 176)⟩,⟨⟨(R Z628 u69 69),Z3388,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1327,Z4070,Z1327,Z1327⟩,Z1839,Z2649⟩,⟨⟨(R u1 Z798 1),Z3690,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1462,(R Z4134 u45 45),Z1462,Z1462⟩,Z2025,Z2758⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R Z2885 u64 64) u184 184),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z990,(R Z3958 u106 106),Z990,Z990⟩,Z1590,(R u111 Z2317 111)⟩,⟨⟨Z507,(R u111 Z3257 111),Z507,Z507⟩,⟨(R u71 Z1142 71),Z4022,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1743 u106 106),(R u57 Z2490 57)⟩,⟨⟨(R u70 Z673 70),Z3473,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4086,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1890,Z2665⟩,⟨⟨(R Z866 u26 26),Z3866,(R Z866 u26 26),(R Z866 u26 26)⟩,⟨(R Z1503 u26 26),Z4150,(R Z1503 u26 26),(R Z1503 u26 26)⟩,Z2060,Z2782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
