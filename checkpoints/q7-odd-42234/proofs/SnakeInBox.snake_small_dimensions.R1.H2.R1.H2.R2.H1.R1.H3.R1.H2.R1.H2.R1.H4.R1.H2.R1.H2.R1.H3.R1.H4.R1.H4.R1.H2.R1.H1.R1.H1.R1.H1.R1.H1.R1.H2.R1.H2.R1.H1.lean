import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2442162 : Store4 := (node (node (node (node (node (lf 286739) (lf 11437233557518980268054) (lf 9445746396616225063072) (lf 3424615)) (node (lf 819742003801809042) (lf 6644359235) (lf 136905372803301) (lf 1490998)) (node (lf 1351717) (lf 6241755205) (lf 141303956054201) (lf 1351717)) (node (lf 3020251173) (lf 119311441764553) (lf 3375413) (lf 3020251173))) (node (node (lf 148439304618014) (lf 3825639465) (lf 130307497435301) (lf 3375481)) (node (lf 2080612379) (lf 117111478853827) (lf 7584194661) (lf 1753174)) (node (lf 99517413531813) (lf 14966972615) (lf 3187075) (lf 99517413531813)) (node (lf 7449468967) (lf 136903761928345) (lf 3408193) (lf 7449468967))) (node (node (lf 29139004497941) (lf 101716973658265) (lf 130857387475110) (lf 3383707)) (node (lf 4228128799) (lf 56630687948871) (lf 62129856897071) (lf 4228128799)) (node (lf 100616656707747) (lf 1080987069898670284) (lf 3293453) (lf 100616656707747)) (node (lf 7583703085) (lf 6241820701) (lf 3342667) (lf 7583703085))) (node (node (lf 954862087519248530) (lf 516143) (lf 66527500738601) (lf 126455112319016)) (node (lf 6509830173) (lf 12101532530700077023300) (lf 141303419347121) (lf 6509830173)) (node (lf 89464347826477860678582280) (lf 120960776315076) (lf 3490073) (lf 89464347826477860678582280)) (node (lf 417811) (lf 1843297) (lf 3359067) (lf 417811)))) (node (node (node (lf 1597603) (lf 104465954168982) (lf 6913024067) (lf 3285391)) (node (lf 1253401) (lf 13624729795) (lf 136904835899561) (lf 125357748158536)) (node (lf 29140078370853) (lf 14027432133) (lf 136904768684216) (lf 29140078370853)) (node (lf 12684992683) (lf 123709622509721) (lf 3506485) (lf 12684992683))) (node (node (lf 13825851550) (lf 66524279119913) (lf 129757741613220) (lf 3473785)) (node (lf 1286173) (lf 117111747322053) (lf 7315693613) (lf 1835104)) (node (lf 810742502202319010) (lf 53331750412361) (lf 3326211) (lf 810742502202319010)) (node (lf 12819243183) (lf 1558297154291384394) (lf 3547567) (lf 12819243183))) (node (node (lf 10182981046451145187346) (lf 833265998702641304) (lf 57731273498697) (lf 109961363914776)) (node (lf 12819112095) (lf 118211393167559) (lf 16175194287) (lf 12819112095)) (node (lf 127005875314855) (lf 5704933395) (lf 3260687) (lf 127005875314855)) (node (lf 97318457409704) (lf 123160135106716) (lf 3375445) (lf 97318457409704))) (node (node (lf 47832447000599) (lf 12819284142) (lf 62129453998121) (lf 100067638165556)) (node (lf 88521290514584) (lf 128106595147973) (lf 9445818464106941382832) (lf 88521290514584)) (node (lf 101716705222823) (lf 990910679573102740) (lf 3309861) (lf 101716705222823)) (node (lf 11363446580124630417428) (lf 1585320401457250336) (lf 3440993) (lf 11363446580124630417428)))) (node (node (node (lf 11275534473) (lf 3825655861) (lf 59930162520101) (lf 3482023)) (node (lf 10330428900450345582600) (lf 46734412128323) (lf 132506789159081) (lf 117661971955796)) (node (lf 10773132750418941878306) (lf 15906611405) (lf 3113052) (lf 10773132750418941878306)) (node (lf 12684992677) (lf 136904298930389) (lf 3424567) (lf 12684992677))) (node (node (lf 82814444134824463330082835) (lf 8120639513) (lf 13208364209916567371846) (lf 3219847)) (node (lf 12684861595) (lf 954875284611965122) (lf 16175177901) (lf 1867876)) (node (lf 30239321546787) (lf 62128917192777) (lf 3482023) (lf 30239321546787)) (node (lf 12819226791) (lf 794717) (lf 3342661) (lf 12819226791))) (node (node (lf 117108525670547) (lf 172627486720026) (lf 62129454243881) (lf 125354526933016)) (node (lf 14966579351) (lf 127007486173379) (lf 16040911023) (lf 14966579351)) (node (lf 819750800968704162) (lf 680003) (lf 3277077) (lf 819750800968704162)) (node (lf 3691421747) (lf 6510338127) (lf 3490133) (lf 3691421747))) (node (node (lf 118207768879251) (lf 175926021652528) (lf 128108608659657) (lf 131953475846196)) (node (lf 2617548835) (lf 8560262142083443769480) (lf 679987) (lf 2617548835)) (node (lf 8560118005452542083208) (lf 1540278906820018198) (lf 3408169) (lf 8560118005452542083208)) (node (lf 103366442524836) (lf 141302345490641) (lf 3539297) (lf 103366442524836)))) (node (node (node (lf 1417373) (lf 3825655833) (lf 13134568226422339960868) (lf 3424627)) (node (lf 7969714099905612644488) (lf 55531042054213) (lf 1958125) (lf 1736788)) (node (lf 125905424130211) (lf 14027448523) (lf 17249009904) (lf 125905424130211)) (node (lf 3288719399) (lf 136903762026649) (lf 3391803) (lf 3288719399))) (node (node (lf 1220629) (lf 136901614297269) (lf 130857454854342) (lf 3441021)) (node (lf 14832378013) (lf 56629748359235) (lf 132507057823917) (lf 136355548954736)) (node (lf 10846928735012546469922) (lf 132506252353741) (lf 3178765) (lf 10846928735012546469922)) (node (lf 1450033) (lf 761885) (lf 3424585) (lf 1450033))) (node (node (lf 117110136316053) (lf 12685050012) (lf 66528037642341) (lf 98967321215016)) (node (lf 2214846489) (lf 1035941177416278210) (lf 13577312605488510992432) (lf 2214846489)) (node (lf 26940786647049) (lf 1531274456545771540) (lf 3375385) (lf 26940786647049)) (node (lf 450611) (lf 6376054863) (lf 3424599) (lf 450611))) (node (node (lf 100615985488019) (lf 4765294659) (lf 132506789404841) (lf 123157516910646)) (node (lf 2886000675) (lf 1486230763086635074) (lf 25233924152) (lf 2886000675)) (node (lf 1342097980676988962) (lf 122060287959190) (lf 3522857) (lf 1342097980676988962)) (node (lf 1499191) (lf 9445746397716005191888) (lf 3457381) (lf 1499191))))) (node (node (node (node (lf 141841429446674) (lf 11437260579666835849238) (lf 6913040483) (lf 3457383)) (node (lf 963857191877664914) (lf 97322144410151951708749891) (lf 132506789388489) (lf 116561655005256)) (node (lf 29139809902627) (lf 7315628109) (lf 140754200363224) (lf 29139809902627)) (node (lf 7315234853) (lf 136903762043093) (lf 3391797) (lf 7315234853))) (node (node (lf 1433759) (lf 3825639449) (lf 129757943210180) (lf 3408249)) (node (lf 237595) (lf 125907571876035) (lf 7584194637) (lf 125359358771296)) (node (lf 125905692598437) (lf 16040714439) (lf 3195139) (lf 125905692598437)) (node (lf 7449600047) (lf 8265118743802991411352) (lf 3440961) (lf 7449600047))) (node (node (lf 46731190542357) (lf 136901614280873) (lf 1908841) (lf 92369177608216)) (node (lf 2080595991) (lf 12027736546106405347394) (lf 1648379043718479918) (lf 2080595991)) (node (lf 127004935774371) (lf 5839167571) (lf 3326221) (lf 127004935774371)) (node (lf 7583703081) (lf 123709890928845) (lf 3178833) (lf 7583703081))) (node (node (lf 1237015) (lf 516127) (lf 57731139051561) (lf 131952670539816)) (node (lf 6509830169) (lf 12101532526851584983048) (lf 9445818464107210014928) (lf 6509830169)) (node (lf 89464347826477860678565896) (lf 120960776315028) (lf 3522841) (lf 89464347826477860678565896)) (node (lf 1482805) (lf 53332689952801) (lf 3318163) (lf 1482805)))) (node (node (node (lf 13020446866) (lf 101167352037526) (lf 6913024035) (lf 3309935)) (node (lf 18143619768341) (lf 111063963566275) (lf 128108474212521) (lf 126457259802696)) (node (lf 55528357437477) (lf 15906513101) (lf 1153058409375531192) (lf 55528357437477)) (node (lf 11879686309) (lf 136903762043081) (lf 3522869) (lf 11879686309))) (node (node (lf 1543675923) (lf 66524279119897) (lf 1062977070777794724) (lf 3506553)) (node (lf 6241361947) (lf 125907840344261) (lf 13429734148748914294828) (lf 126459138850916)) (node (lf 1026915284316102818) (lf 62128917192783) (lf 3350935) (lf 1026915284316102818)) (node (lf 16040468655) (lf 1558297154291384346) (lf 3457347) (lf 16040468655))) (node (node (lf 99516071190675) (lf 1116994424628740264) (lf 57731273498665) (lf 116558433779736)) (node (lf 14966595743) (lf 127007486189767) (lf 132507192058063) (lf 14966595743)) (node (lf 127005338427555) (lf 712787) (lf 3326223) (lf 127005338427555)) (node (lf 131953275027628) (lf 123160135041180) (lf 3391829) (lf 131953275027628))) (node (node (lf 10256632915856673923090) (lf 12819284126) (lf 66527500509225) (lf 109963242962996)) (node (lf 123156108132508) (lf 8560262142083443769540) (lf 9445818463007429755056) (lf 123156108132508)) (node (lf 6789194545579406164104) (lf 1761367) (lf 3211559) (lf 6789194545579406164104)) (node (lf 1387137825643986964) (lf 1585320401323032608) (lf 3473761) (lf 1387137825643986964)))) (node (node (node (lf 13423018121) (lf 31339772813353) (lf 13134568226422340206660) (lf 3506545)) (node (lf 119307280507029) (lf 55530505150531) (lf 136904835670185) (lf 123159530176596)) (node (lf 10773348923201055662114) (lf 5436465223) (lf 25502253148) (lf 10773348923201055662114)) (node (lf 15906218149) (lf 123709622493337) (lf 3473719) (lf 15906218149))) (node (node (lf 10134659219) (lf 66524279021593) (lf 13208337187768711561254) (lf 3375485)) (node (lf 14832345243) (lf 1026932878649893058) (lf 15906676941) (lf 131956831289446)) (node (lf 56628540153895) (lf 12396644407632502292552) (lf 3514795) (lf 56628540153895)) (node (lf 16040452263) (lf 761941) (lf 3162439) (lf 16040452263))) (node (node (lf 117110136283283) (lf 172627486654490) (lf 66527500755017) (lf 126454038577176)) (node (lf 14966841503) (lf 127008023044291) (lf 1080995317645164718) (lf 14966841503)) (node (lf 1035923583082487970) (lf 679955) (lf 3211543) (lf 1035923583082487970)) (node (lf 434227) (lf 6510338079) (lf 3539285) (lf 434227))) (node (node (lf 100615985504407) (lf 175926021652512) (lf 128108608659625) (lf 1474612)) (node (lf 2885984291) (lf 8560262142083443753096) (lf 203416228479026) (lf 2885984291)) (node (lf 8560118009301034123400) (lf 122610110881991) (lf 3424553) (lf 8560118009301034123400)) (node (lf 103366442524820) (lf 141302345490593) (lf 3375461) (lf 103366442524820)))) (node (node (node (lf 1679517) (lf 8120639543) (lf 130307766132933) (lf 3473779)) (node (lf 7969822186296669536392) (lf 55531042086981) (lf 16040960203) (lf 123159664394326)) (node (lf 99517413499043) (lf 14027448519) (lf 17249009888) (lf 99517413499043)) (node (lf 4228259887) (lf 136904298930377) (lf 3440955) (lf 4228259887))) (node (node (lf 29138736029715) (lf 101717107875993) (lf 130857454854310) (lf 3473789)) (node (lf 12684861589) (lf 56630687899719) (lf 1080994217999302828) (lf 1966192)) (node (lf 10847144907794660253730) (lf 132506252353737) (lf 3195149) (lf 10847144907794660253730)) (node (lf 3288719401) (lf 6510321749) (lf 3457353) (lf 3288719401))) (node (node (lf 117110136348821) (lf 12684984476) (lf 62129454227529) (lf 100066832859176)) (node (lf 53328528793625) (lf 1646665) (lf 13577312605488242360368) (lf 53328528793625)) (node (lf 57727649128485) (lf 1531270608053633044) (lf 3408153) (lf 57727649128485)) (node (lf 3691405347) (lf 6376054815) (lf 3473751) (lf 3691405347))) (node (node (lf 118208171532435) (lf 5033730115) (lf 136904835915977) (lf 125356540198966)) (node (lf 11208532131) (lf 113263389532354) (lf 206716307046456) (lf 11208532131)) (node (lf 11611234467) (lf 118761685827734) (lf 3162411) (lf 11611234467)) (node (lf 30239992635415) (lf 8302034753247350751392) (lf 3539301) (lf 30239992635415))))) (node (node (node (node (lf 1335443) (lf 101717107859607) (lf 6778806339) (lf 3539303)) (node (lf 963870386419859607) (lf 13356277955) (lf 132506789388457) (lf 117661166649416)) (node (lf 55528088969251) (lf 13758980293) (lf 140754200363192) (lf 55528088969251)) (node (lf 11879686315) (lf 119311441764505) (lf 3424565) (lf 11879686315))) (node (node (lf 1695903) (lf 8120639541) (lf 129757943210148) (lf 3424633)) (node (lf 221203) (lf 117111747289283) (lf 7584194605) (lf 126458870415456)) (node (lf 125906229469349) (lf 16040845519) (lf 3219847) (lf 125906229469349)) (node (lf 11879702699) (lf 6376104011) (lf 3473729) (lf 11879702699))) (node (node (lf 46732801155093) (lf 136901614280857) (lf 62129454243941) (lf 98966247473176)) (node (lf 6375596055) (lf 118210990497987) (lf 16175194343) (lf 6375596055)) (node (lf 100617059377319) (lf 696403) (lf 3162383) (lf 100617059377319)) (node (lf 11216124826914795126824) (lf 123709890928797) (lf 3211601) (lf 11216124826914795126824))) (node (node (lf 47830433718291) (lf 4228309039) (lf 66528037642313) (lf 136350717116456)) (node (lf 10625756950164884652056) (lf 12101532530700077023240) (lf 9445818464107210014896) (lf 10625756950164884652056)) (node (lf 97318121824421) (lf 118761551593620) (lf 3277089) (lf 97318121824421)) (node (lf 1387139475112869924) (lf 1585320401457348688) (lf 3375457) (lf 1387139475112869924)))) (node (node (node (lf 40134926082057) (lf 104465886920854) (lf 1876069) (lf 3408241)) (node (lf 10330428896601853558792) (lf 1613893) (lf 136905372803273) (lf 131954818023496)) (node (lf 55528894308389) (lf 14832738501) (lf 25502253148) (lf 55528894308389)) (node (lf 12685025453) (lf 136903762043033) (lf 3359031) (lf 12685025453))) (node (node (lf 1812111379) (lf 3825541145) (lf 1892455) (lf 3539321)) (node (lf 6241361941) (lf 125908377215173) (lf 16175177957) (lf 131956697071716)) (node (lf 1026919682631049378) (lf 53331750395977) (lf 3416479) (lf 1026919682631049378)) (node (lf 11745452199) (lf 1810525) (lf 3490115) (lf 11745452199))) (node (node (lf 117108257235091) (lf 1116994424628641944) (lf 66528037642343) (lf 117657945423896)) (node (lf 14966579355) (lf 127008023060679) (lf 132507192058031) (lf 14966579355)) (node (lf 127005875298467) (lf 5839151171) (lf 3490067) (lf 127005875298467)) (node (lf 131953275027624) (lf 1826911) (lf 3424597) (lf 131953275027624))) (node (node (lf 10256777044239291965458) (lf 12819218590) (lf 132506789404901) (lf 117659824472116)) (node (lf 123156108116120) (lf 8560226109437932765320) (lf 811091) (lf 123156108116120)) (node (lf 8560118009301034123428) (lf 1540282755446358086) (lf 3227943) (lf 8560118009301034123428)) (node (lf 1387139475112755220) (lf 141302345490653) (lf 3490145) (lf 1387139475112755220)))) (node (node (node (lf 13423149193) (lf 31339772813337) (lf 13134568226422340206628) (lf 3359091)) (node (lf 101715631349911) (lf 46734412161093) (lf 8855486620552901755048) (lf 125358553464916)) (node (lf 95119098552483) (lf 7449747535) (lf 25502253148) (lf 95119098552483)) (node (lf 15906349229) (lf 136903762026697) (lf 3522871) (lf 15906349229))) (node (node (lf 10403094675) (lf 101717107974313) (lf 128108608413863) (lf 3391869)) (node (lf 10805813397) (lf 1630279) (lf 15906676909) (lf 136354877866086)) (node (lf 56628540137507) (lf 12396716473473078771788) (lf 3547567) (lf 56628540137507)) (node (lf 16040583343) (lf 6241820701) (lf 3375433) (lf 16040583343))) (node (node (lf 99516339658901) (lf 172626681348122) (lf 66527500754985) (lf 131951596797976)) (node (lf 8191210140627843104918) (lf 127008023109831) (lf 1974385) (lf 8191210140627843104918)) (node (lf 1035927981531652258) (lf 1744981) (lf 3277079) (lf 1035927981531652258)) (node (lf 3557187619) (lf 53332690001999) (lf 3359063) (lf 3557187619))) (node (node (lf 118208171548823) (lf 175925618933792) (lf 136905372803303) (lf 109963377180726)) (node (lf 3422855203) (lf 5167996995) (lf 25233924200) (lf 3422855203)) (node (lf 8560118009301034107016) (lf 122609976533143) (lf 3457321) (lf 8560118009301034107016)) (node (lf 101167217803412) (lf 141302345474257) (lf 3391845) (lf 101167217803412)))) (node (node (node (lf 1679533) (lf 31339772715033) (lf 130307766132901) (lf 3506547)) (node (lf 7969822190145161576584) (lf 11953868503918762827842) (lf 130857723052202) (lf 126458199326806)) (node (lf 125905692565667) (lf 14966989007) (lf 17248944352) (lf 125905692565667)) (node (lf 4228243499) (lf 123709622395033) (lf 3350935) (lf 4228243499))) (node (node (lf 46730922074131) (lf 136901614297257) (lf 1071984270166769830) (lf 3506557)) (node (lf 14832345237) (lf 56630151012419) (lf 1957999) (lf 2031736)) (node (lf 10847144912193109418018) (lf 1008921229322191048) (lf 3244301) (lf 10847144912193109418018)) (node (lf 7583703087) (lf 6510321741) (lf 3490121) (lf 7583703087))) (node (node (lf 810733705035423890) (lf 1564735) (lf 62129454227497) (lf 109962437656616)) (node (lf 6509830175) (lf 44535120453701) (lf 13577312604388730732592) (lf 6509830175)) (node (lf 89464347826477860678582308) (lf 119311307415701) (lf 3424537) (lf 89464347826477860678582308)) (node (lf 3691405331) (lf 123710025162959) (lf 3490135) (lf 3691405331))) (node (node (lf 118209782145171) (lf 5570601027) (lf 136904835915945) (lf 126456051843126)) (node (lf 11476967587) (lf 5167996997) (lf 141303956185305) (lf 11476967587)) (node (lf 11745452195) (lf 122060220711062) (lf 3309867) (lf 11745452195)) (node (lf 11437260579666835947558) (lf 9445746397716005191840) (lf 3359079) (lf 11437260579666835947558))))) (node (node (node (node (lf 1597587) (lf 104465954168998) (lf 6778806307) (lf 3309933)) (node (lf 963870386419851410) (lf 13624713411) (lf 136904835899593) (lf 123158724870216)) (node (lf 55528894275619) (lf 14832738507) (lf 140754200232120) (lf 55528894275619)) (node (lf 11611234469) (lf 136904298930391) (lf 3473717) (lf 11611234469))) (node (node (lf 1695919) (lf 31339638497305) (lf 127558718357668) (lf 3449251)) (node (lf 87421711769747) (lf 125908377182403) (lf 7315693645) (lf 131956428636256)) (node (lf 125906229502117) (lf 1712209) (lf 3227907) (lf 125906229502117)) (node (lf 11879702695) (lf 6241804315) (lf 3522881) (lf 11879702695))) (node (node (lf 46732801187861) (lf 136901614182553) (lf 66527500755045) (lf 100065759117336)) (node (lf 10805829783) (lf 127007083520195) (lf 16175194319) (lf 10805829783)) (node (lf 127005338443943) (lf 5704933443) (lf 3211535) (lf 127005338443943)) (node (lf 132503030849709) (lf 123160135106764) (lf 3342673) (lf 132503030849709))) (node (node (lf 47830836387863) (lf 4228309023) (lf 66528037642281) (lf 1376296)) (node (lf 88521357631641) (lf 12101532530700077006856) (lf 8892402629997261095088) (lf 88521357631641)) (node (lf 92919941079177) (lf 120960574849172) (lf 3227941) (lf 92919941079177)) (node (lf 1387139475112869908) (lf 1585320401457348640) (lf 3408225) (lf 1387139475112869908)))) (node (node (node (lf 110512261243017) (lf 1515577) (lf 59930162520133) (lf 3457393)) (node (lf 10330428900450345598984) (lf 55530236715075) (lf 136905372803241) (lf 1638472)) (node (lf 55528894341157) (lf 15906480325) (lf 3113068) (lf 55528894341157)) (node (lf 15906250925) (lf 123709622493385) (lf 3408183) (lf 15906250925))) (node (node (lf 3422740499) (lf 8120639529) (lf 61029808136231) (lf 3187075)) (node (lf 10537361557) (lf 125908377247941) (lf 16175177933) (lf 136354743648356)) (node (lf 1368103) (lf 62128917192781) (lf 3449251) (lf 1368103)) (node (lf 16040452267) (lf 6510321749) (lf 3178821) (lf 16040452267))) (node (node (lf 99516339626131) (lf 172627486720042) (lf 62129454243913) (lf 123155503644696)) (node (lf 12819095703) (lf 118211393151171) (lf 16040911055) (lf 12819095703)) (node (lf 127005875364007) (lf 5839151123) (lf 3178773) (lf 127005875364007)) (node (lf 131953275011240) (lf 6510338135) (lf 3473749) (lf 131953275011240))) (node (node (lf 100615582834835) (lf 4228259873) (lf 136904835916005) (lf 123157382692916)) (node (lf 1335331) (lf 8560262138234951729288) (lf 811059) (lf 1335331)) (node (lf 8560081976655523119240) (lf 1540282755446358038) (lf 3375401) (lf 8560081976655523119240)) (node (lf 101716973625493) (lf 141302345490649) (lf 3514795) (lf 101716973625493)))) (node (node (node (lf 147339658756124) (lf 3825655849) (lf 13134550210374361710628) (lf 3391859)) (node (lf 6789122479188201341064) (lf 55530505183301) (lf 9150666052579047833768) (lf 126458065109076)) (node (lf 99517145063587) (lf 6375989319) (lf 141303956250849) (lf 99517145063587)) (node (lf 8707709976289488486564) (lf 119311307448473) (lf 3359035) (lf 8707709976289488486564))) (node (node (lf 84672462880915) (lf 101717107974297) (lf 131407143297191) (lf 3416479)) (node (lf 12684894365) (lf 47833655337027) (lf 132507057823949) (lf 1884262)) (node (lf 56628540203047) (lf 132505178579145) (lf 3383707) (lf 56628540203047)) (node (lf 8781505959783715651750) (lf 761933) (lf 3408201) (lf 8781505959783715651750))) (node (node (lf 117108525703317) (lf 12685050028) (lf 57731273269289) (lf 1245208)) (node (lf 1318945) (lf 963883583378350274) (lf 62129856716849) (lf 1318945)) (node (lf 1384489) (lf 1531274456545771588) (lf 3326231) (lf 1384489)) (node (lf 3557187603) (lf 53332690001951) (lf 3408215) (lf 3557187603))) (node (node (lf 118209782161559) (lf 1597507) (lf 132506789404873) (lf 116560447045686)) (node (lf 6644080675) (lf 5302214723) (lf 206716307046456) (lf 6644080675)) (node (lf 1400875) (lf 122060287959238) (lf 3506473) (lf 1400875)) (node (lf 103366241058964) (lf 141302345474209) (lf 3424613) (lf 103366241058964)))) (node (node (node (lf 13691617436) (lf 66524279136297) (lf 128108474179749) (lf 3252619)) (node (lf 7969822190145161560200) (lf 11953940561512800755778) (lf 1941613) (lf 131955757547606)) (node (lf 125906229436579) (lf 13893198023) (lf 3162371) (lf 125906229436579)) (node (lf 4228243495) (lf 136904298930329) (lf 3375425) (lf 4228243495))) (node (node (lf 46732801122323) (lf 136901614297241) (lf 127558852591782) (lf 3539325)) (node (lf 14832607389) (lf 56630687883331) (lf 62129856897103) (lf 14832607389)) (node (lf 96218610196643) (lf 1080978823360118984) (lf 3260685) (lf 96218610196643)) (node (lf 3288703017) (lf 6241820749) (lf 3539273) (lf 3288703017))) (node (node (lf 954848893111279762) (lf 516151) (lf 66527500738633) (lf 125355600674856)) (node (lf 2214830105) (lf 40136939708425) (lf 141303419363565) (lf 2214830105)) (node (lf 89464347826474012186542088) (lf 121510330671253) (lf 3473689) (lf 89464347826474012186542088)) (node (lf 417827) (lf 123710025162911) (lf 3539287) (lf 417827))) (node (node (lf 118209782210711) (lf 6644342851) (lf 128108608430249) (lf 131953610063926)) (node (lf 93469629776035) (lf 5436448837) (lf 141303956185273) (lf 93469629776035)) (node (lf 95669055742114) (lf 123709622509781) (lf 3178801) (lf 95669055742114)) (node (lf 11437260579666835947542) (lf 9445746397716005126304) (lf 3408231) (lf 11437260579666835947542))))))
set_option maxRecDepth 524288 in
private def p2442162 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x184624385088c13038c11682748bdf061c09445e183b2097c10b813303fa17762c682708b3b042c37a41a5834a202200bc59d002d000e2ce80028aaf16742ab40218c120082294c6090a51149e30f85268acf187c2b3457b8c5e15ea2a6c6270a9916b631b86168b3318dc2cc45498c8215222d4c6410bc1158e2d485628a7f17bc29f40318bde00c22d5c5ef0bb90a0e308828289e71874279454d8c3213ca2a4c61509e5150e30d84f2850716ac141453f8b5a0a0a018c54d006100862a48020802f150c00b453d8a7a005a294c53f002d000e29480028a4f149c001480d855a109a12cc44904b11ff60c387fc901712242844809830a072a403c0e3044609ca3b3c45f0ecd201600782f09007085437148018fe613e2386c12f0e19161631385848c4b189c31284f88fe718d431144b1895e12c400f45458a8a00822f1c2bb0fe5068e0d181a103f9150600b85e30a811ffe27684128a47148c00147fd81fa04b23fdc3b10a1918d631b86350a1d1fe625e84388fe71fcc21847f7891214123fac4a10fe11e9624987a48fe713b41b847f189b2143c392860c896f12e425b45b38c5e16ca135c149040d08360a6820c84d309ac01182688fdf0b5c18d832309cd1fb60fa81f10176017a3f5c30b0679096620182588fd3085c3f3c1d904be07f23f2c48f0f2d185e30b84f28dc30d1437047e387060d8a2a2c62f0a891f86010806b0a9218242aa45f986ae17e420b47df838613723eec44508251f6e25082990a1a1d041ab45cd8c4e17322fbc6270bed1576313855c8fb30b9431c85b98c4e16e23ebc3810da116562d485948fab180c2ed47d3898a139a0a1c14308751f4631b86350a211f3e12e82068f9b11bc21d460f8c22183a3e5c2bb06620b823e4c4830e891c4e0928473084d17462e8871303cd1f1e14683568f8b0cc407183ea8bdb17bc2f646cb893e10922f2c7570bc914b629686348d871b0c25086ca8f1b100c3c647c38a2204343e0c63f0b1607923dfc059013d1ef636584f68f770f9c3dcc5110f6f1c942f347b58a3a140a3d9c23f01391ec60e881e48f5f00e43d645338a6617b2125c24b00b209323d6c28d06c91eae1c6875e8f530d5c2fe85c88f4f0b3423d838b05e11e961c585088c030cc41f245918c4e16422eac6270c0114de15d833106da175429b85e507c914ce3ca85330c251e8e0e181608f4301a4071836f0f3f175429b85e507cd1e762f384fb81c60f9a119c23308d613ea3cdc06906dd1e661a183568f2f090c28245a786860d6229ac5350b4d1b2636485f68f2b0cc426e4793888e13d23c8c2bb08650a5e14b841283ff01a412f81fe8f1f0eb414683668f1b04cc219478b86e20b7c0464631800615ac291c6310a4514ee29d80208f130ad41b8478780d20dc23c2c04103cd1cae022872a8f07089437c45398a72005a365c6cb0c491e061a18521808a0d6228fc5210a3d1dfe15d836c8efb18f438c83588ef701140f342598532104c2fc835684af096400c82568ef305240b9477786160c242114775899a052c21d476585aa1d923b9c30d05611dc621c876f887e13340a8476d8d1e118c358476b8d420e0c34c42cb859610e23b4c4c508711d9e39984f48b7718442dd4765899610e21f9c3f301391d8e15a84408ec30ab41b4475f848a141a3aec2450a091d6e097820a8eb30e34284456f8eae15ba2ecc6270bb11d5e32085d48eab070c0b14753857610c22a5c125090a12b4212452b804214ac2a5475181c602423a7c20f0a0d14be29785b88e9b13c41ad474b850a0b623a4c2390a1112de25b801e8af3057c29a85788ae7189c2b947478e8614423a2c2ad08451d0e36485848e831b242e6473f880610ca39ec2cd08711c6e0a4871a8e7706c4014452f8a5e17a239cc4750a051cde11c85068e6b16842c1c6370b0517d631b85f48ac317bc2b0459f85520d822c6c58d0c82167a399c52f0c491cc624987108e5f128422286f48e5b0abc00f472b86860d6a2bac239041114c629885748e5313ec393c5110c461c9631b86348e470e0c28447218292082a2c5c5350b151c7e1c386fa8a5b14b438ec62309f11c6e11a820a8e3314cc2e8471786b617e62fc86110b9d1c562e887138bde16222e5c6370b951c4612185088e1f1b942c3470d856a10fa385c3b10a211c262dd86110c511c1e290857b02f115b630f856c8e0b131421d45978a6e165a380c2cd0e011c0e23785028b7b14cc2de43d9872a140a160c34b07b20b041b6470187020dea37fc23904151bf623a86fb8a2e140a37cc1d303c917f632085fc8def0a6420b46f588061052379c38306f11bc62138425061e12e400f46ef884e109418782b08ddb0c8c0da80288dd7193c022866e8b27164c301c6110c051ba601c83588dcf040421446e58a6217e2371c06903fd1b8614c83568a8f193c034804506de0d642a385d48dbf14b42e583588dbb00fc1ac45478a6e172229dc5470a4b005c292853a8a3f147c00146db807e011c36cc003002e147c31785388daf07f431086d58c821632369c4a10a1d1b4616683768d9f0a643434137826a04dc00180210a4618c42a346cd8a8e0082365c50d0d9314bc31c46c780ee0dea362c44d09ed1b0e22c84f68d83086c27c46bf889a13d235ac6bf0d5e1ad422286b88d7f1afc355844d0d591afe22384590d65) (q (ReplayFast.packedGroup 6 0x68e0de81a309b122ce1e78600881f1c9428685cb0b5a103c1ab44ab82e205d40d381ca83d30a6437b81e909da12aa458c2470a0d22be1ff84fd07f5185e0e18616915b10e4455c43f09a20542454c10d08ba070c1fc85a304e1229e04f809b018e03aa452c3430a6d228e19880e307d622863db8514913f1524319489d8952145244dc37f06c5226625a84b3003d225e122889580b207ca3eac3710faa10ca137c13300d20aec22b800d0f0e176c2ef85310ac616540b0808f04de080a1d7c345075d224e1a180450ba20d6a448c34b0a99223e092842487f317dc2c2841505fb13bc0f240cb87f2100406580e8853b0bf414e432985320d141948412911b0494445c4b5096607c40fa80bb003d222620381d50a99221e09787ce910b12a428747158766079c38a8358869b0d3415b837090f300ec0eb81e690ef088c2c285f703da0794020803b09de075420a8417094e12a414786d890df0d8c1b280bf0e5921261bd83210e95211e22a84f6901b00cc02e411388b2197a07bc0f702251b2e08086ca8ef70c0c36ec54110ed0ea631985a907511b3638c84f28c1306f4138460784461dea2d3c7e306ca0f0c174c2e90a870a1415944ab8e2a0d6a1f1c3df07ba00a2194c6e50a850b9e086815e84ff02d420040e181c219ca0ddc4750a11056e252850e811717642e688490116169a0acc36102070a1c18282b281c3040c33382210cce038435881590c3d038607081598b1618fc09ec8110a21038633388850d7a1aa407086990776144431c86670df204041a285cd03a6079c01f884706ae1534146827f084e216c24386dc81c3038433388850d7a0d54354851d090204f41e7876a827b1be408081d303ce00e4406868f0cce1aa440883650a220a3431c863f0b7214d430481bb02b6056417182e7062e0f8c196827304be098c34086cd10de142411f865681c3147426a8667110a1af437c810103a6079c406868f06aa04f420686a901c20e643b586570f0a00ec07187bb077a150442d8607069a0adc1b685d70e4a12ac28740e18072199c35488110a2221e431e863f065a0ca42f6853501c20f9c304852501ba06ec366480d890e2032442c2291073204429646098cce182413a88390cae035c04f888100290b8643a82e091070d141ab4565856e21ea070c0e1015a0f9a072c56501c922061d086108b1f1c942c7487f884a10a424382b08e871d0c0f3487d855a0d9243dc34d06d921e628887b707c921de30384aa90eb1d5c2da4873895214e2438c46f0a1118661d086188f6701dc1c687b28da30e2c368486f844e1b5c09e852490db0e5442e4867895a108a3b1c12f0ec5215600682e2819b033401b45658042159241fc14f08812076031808c8f1b11c439e46d783a61e12081c1030ce51676254859c8a9f115409986d709ed0bd607182728207199c42a8699103a199c40885110c66165c0e9886704a2028c05288550d3218f42f685a90c721ccc2dc85850d521be409e81e70c3e040c35884f90d7a1e3427d8657009220fc2a785510d42147c294834b05ea0ea2433c66710aa1a6440e866710aa1a6440885110c7a17b431c87330b721614354861f0d6213e435e878d10ce21ae27d86568f1b199c1e68819107e0e0c41e83770886121c24082b50f19215642a86a890d302e404f481d842608a411386810d7a207432b452d8a5a14423c6c78d0d75219e1cc85e106252196201844b082d218e0ce8178830303cc0c081788d931b24287486180560d3c1b7485f86520fa2215c2ad08552176156836090b71be409e885982061b6242bc2a706c1215611083bb0a2218e439985850b9a074c27c86f9108e04f40f3861f0d7a0404081803f008a1ac432b883f0d420d0c3cc854d051a09fc213851f090e14e436ec2950d1d0d261a486dc8523151414886cc90a7010c04842918a720a442914851880e1014291484d87422132427c3430d410d1e13f85ac85230d1c148835685bb0e2c16e484d890e140a425c3a105b921261a1836e908f074c02381e6905f109c21180fb105d2116256884090870034173484188da109241fc38d0a06141c2378481047e1adc14f86ba8a4f08a409ec1d302790d4e1a98526907b0e0c28147af821a1eba41dc46b0d1120e630486170cae08fc34047af8bea160c20b87af03d120de03b8378906b0d442d6483382021092418c427084620be0c98128867b1ddc19e482d838609c2415c077041104f608481e481e3058c0b080f102790a7e14f868090530a340808426904f002407d86ee875f01141d78358904b070c110827090470c8c16b482188de10e240fc1c30f2920761cc85e1847e141a2d9c0a50db116c6291855300d50c4e12f868085bb11ec281429f83861782001c29f000616c2161c28106260d641ab803f05ba0bfc14f85af0b66147c20582c2903704bc0b0429b85360d5a336c3cf0cd9206635483cf0d41205e0ec81fc902b0c7419082f09027097c138481187621aa2407c6b108c2199a404c1af036603fa3c6c6570d52199c3478331001a0b9237ac6b10cce1adc3c686808cb7117423386ae8c83190432d82190c85190611682170c8d18de1b280bd06c118be03e82088c3b001430e45ef81fa17ba313c46709ed187e08686f88c3b014c0fa81f3032204aa30dc3950c3311ec284461784be085c1384615872a) (ReplayFast.packedGroup 6 0x1872101c78700d2087410185de8bc30e7c2f0499b8b5613ca040c0070101243e034821d04011fd61dd890e837b06f426087f49333049c2144997824a23124cac1910162007a4c9c6770cd21484323497b860225ea33dc6ad015619ea04ec0c9019e02722c9c7e90b260c7a4c8c2290c3d01c6038800a931f06440c6816a816f02d405b81f2931b180c37a498b872e2382387c4170e1e1ec2101c5950405262614b84ed052925ee1818412926706fc138488b926625944bd406f80de002a20ec41d11151dee20484308dcf160c392850f0dce1be2295c52b0b8e2622056c0ad0ef5262617182e505fe0cd2338c6630d5a19c432a810d044e118a4c3c3430efd261635b86670d1e1a84340826f0cad260e0a78206853f1adc35d829f0ccd185e25086168fd304cc3f4498186420b62384c709108525fe38383fc909f213c34c497d844a19ca4bdc23503e125e634e879b0ca5218e12a886304a125de181885a92eb19d43bf867c8b3716442cd41118ace044212fc25f0ced25ce09081f092e30dec45dc0330015187604f861d1176026a4b7c481091a0aca393c0cf0051153e39384f4843f087c2a7496d846e07d24b5c03700150a1e1828287056125a60278036859f0dfc1bc8377005201f4167800a92cf0a1416b49658036007412d48cf919e199a3c8c6a10d6e1e4434740618136027405a806092c325843504963848607c24b0c6a90d1e1a6435b83bb1149234635086a911a21a624afc09f1016005206dc0db07ce0314047495d86120c34200495b890a22324abc38f12ad0df603d837c92b301641c245b388e610ea051c0a30b6503962e5835681830304072495788e20c4207cc38101f101761b2863700b92556080846281270d9c049836087df0fbc1f6836092a70b4c005485388020f7419f40df81be214a267c4d1099e00a24a8c4cb129f1334014494d89d2138c0c781c88acf159c29e494b896e139a4a4c23504d5251e16a8028928b05cc0b8818b0395241611a89049287007c1578360928310ec0a782ca927f0c6c16b493d872624741b1493b823e07d249cc6b70cce19cc38986b08e6b09c439a81e4926f0e0c1bb493589260e5411e8508926708d446f49318462086c323492f8232109a411c43b104610fa055c25f015505f60be8028849707c412581f68cc3198432f84550d55198622384610cc124b6201844708250f1e1f683c6925702dc44a4929832607da446c1251119249e2fe86d5063e13bc10040ab843602ac27b4925832202fc12d48c7918e143a454c20b087e22a421d4923879a1802490c379123f00cc040491d87860f1400f4311855a217421184270c6e0c440c9801e863f04cc22b843285130c7c14482fa8e0f02d407442c988da10ea07cc2c906ed02ae31685350c421b5431185990e4a0764288850f02b6205c128824f060602ac29c819901f21c1a48dc07b001524661a187da922f06140e44915870e0dda489c14f087524461a18258921f0d0c486c89f0a19242e10c825f05e91f7620187dc92130ec41d98692920f01d41bc4905828a081a170c343088a0aec14c833105c21dfa454c0cf0dd906ce0d980288e2b01fc1bc42c389da0b0a1e4c3450e290f1e1e3801b07911e2e11088a884df085c137471583a61c522cec2230f150a76225859c82ff09ec14e40fd81fa05fa165c2cb0051240e2b185d2920318e4288452d844a14b247fc23f11011fb615683668eb7001408f87ec82bf15742b9808f0eb6057a3d8c2110f6123f603b8237041523ee002805c91cf1fb4473800504111ffe24487fe91f3016447bc24103e91ffe1cc8605848e142226cc4d90c09185e28788c70c2d09ce2e585f50ffd07161398275033607123ffc7ff06ad18c60e88200827318c409c480383a2200a47ac00700b923ce1cc81ba8dcf127c3734187830e204a1e0c3c10a210a561df829506ad23c611f8508838306f40e048ef88de1412476c4750ed123ae031857491d304042b9816283db01140f6475588d20034116875491cf07d401987ec8e9b01143a640d981b209ca372c4a10dc9239646382728dcb104c37288e38c761432470c05906c5232e247823d0a09082610588cb041102f605e8773000e017a46fc1f503e202ec46f430f83ea07c4212842701760c3c46fc195003d2236446842490f711f4388474784860914008462587060d821a9c311017e007a1a8c35106a5051e0a3843a852f129c14b453b887610e4163814d001507f60e8821103f907060e0853a84f309e443d41878c4a168a0bfc18702fd042e08581050db107a602281e88e2f123c37d44638e8e1be20f4c46305321c5c0f448dd8736140a46dc2bb06960f3c1b648d9837e042c0ae42b9801a0ae2020c04103d907a608681e909de1bda46bc28f080a105a3adc0630eb52356097817085730ae417148d386960f3c1b748d187761e62467c46109e923360d481ca919706c40a948c983861fc2463c7250b41231611a81f48333067c0cc827091870ecc28848c1868a0ecc1ac44db8662136a1c2c38506c922fe1dd8510917b1f442d048598212216245dc0c7010d217e23e85088f1701141dd88b887ab0f5442f4581808a0d0c44981e70b0216243ab85610f15174602285d10f0122e63a381e683d3043423181e8916f1d0c28748b5898a054421d4131826205e226cc5950401))) (q (q (ReplayFast.packedGroup 6 0x1ee16b8027039212b43f7403588ea002c3b2803500f6272401481b3059a272c25684e709ca145c19e407b88ea1d944d789bb004601ec0e48097019a03543c6833d129500d623a800b087610fc266894700f61bfc06680d5096e09a401a40d5814e25a2066c3df070e0de201ac47508460b343b289c1135e26ec19e8341006a03340dd403580f60e0c28083730562006c076803501a9025e03d843702a20df4069857480e701cc0738055012d07be3f284df111d03364208765023e07bc00580cd139200a416684cd13960d3a066c07b019a0de2303c48f0e2117c602e874b004a247a2eac3ad0c4901761c188490de500ce1b2805d0066001c379898106f516361cc858c85fb1ac417e87670d7913b61a2869885fb173434c82db05320bf4354834507760d5a17ec2fd05b60a6434c86b10b9a17dc35d845b13121284209841909da101c202810f0db60d6a17ec2db05321a6435885850bee17544e38667044204343b682fd0ded17562c285cd0cae1d343f5445d8a3a20f209bc5d50bb2164409b409989d6199c1f0851d09020c442848015047e02641d6836306c2013402b82af054e002c25b80b993a6007a04cc6810442270c28880390c720d8c2c285910f62040421286f109be02e404c806308ba10ec2eec12f0c61117634086b7026618c21fcc10d08ba12841fc45598b0a1a640e98606884311f4282436988fa19fa176c699109e0d6a151c2c705460bb217ac117028205c20fbc26b029222a205fc0bf072a0ab431b40bf80b6006434786cf0cae0bd405f868104320da40fb8963023e199c0068363075a247405986a901c618dc153841f0842002c28180370a3a018c04785590aba17a41f383eb079a2064193837700f60ad444f86b712a2251c4e584e686d30bd402d801910dd02fe02d82390e9207d40f9841f017e0da217ac6cf0cae1a3c02d839107061aa407187a10d02265c333822d001a20641d883e70bd217c42ae8535011e177417a47a187221aa41aa876b0d9e1b8e18f86568d9f1ffc00a809f80b609141cc892b013d09be276826e8d730f84350881911491ace123885e8d5b090c3398699047a1a041238657008a0ecc4e14137889e04da355c3e106d620641d887a08d47070c45e82708ba3088c1d985d085331a6414c86b08d13077428f466588e6223a32ec47d0f2d196e23684388b6705242d9446188ca119c32e411382261ae423086ac8227196c08986648bc71a4c36786a288bf11bc4e4426788fa051a0e3c6890d16117c355416d84ce1a2c23286b2827f1a943498687130e1a6a08ac1c7092204fc08a816c88c3118433144f1832a24a2229c48b125d064e238819286030c0417f83e485170b1c145434f867a139a1a6c12f0e7d099e22684530d1904de15d80690f0e0d342f184ed09e20d3c25f84330dc6099c09b49d3823a1092344c44708a61a224e8c241111924c649884f88e87117c230865c8a2b19e433781d10a29190e11086428a2b1d0c28a48d58bee1cba2c6c04d06c90c7e46a890a84df0c7c278826e89b31b8c2c682f487b3121c1ec431f857604cc10e806909b20c7a0a3c4d1028d273e377883102520074158467f829208f4454826a8c33205c33f460d848a1862075c60d0fbd02de05b80ea8eeb1dd4014452f8a5e18024e6c84f03d10c8619083250871116e35d86b108b61a3a4e5c1ab034e10ea0d7c1ad035e10ea401c6a10ce61a04401865692f31a644bc86a0905b20b433346ed93921cec376843a83d31a6434786730cce195c0f486b0939310fc0d98438864710ec191843e92bf26a44af49c78a2e123c4d541fd8d6e1aec34086730cce070c09981fc938b00244184193884e064c21149c383a2084445c44eb848e202a105c077047e082c415434189d6138c0d581c8815f02bc33942f1896e108a177c2f105de0c241a049c1848a1d624dfc6ff0e7615d24dec23d0fed02be0e880ae84171cec1054963824a258a4ddc019024e1bc24d7c489135d136e22784da8ef70afc3bd48a18902219a2a6c4fb0c890ef60e8854c865f0cbc1de88a107c926e61d08605892618124dbc489111d26d624487108c230e6c30849b389162232187c125061e05d40b881a702a91fae303865689d313a43f584e493631d0428649798f02195a4afc2230c8d249e12387f686170c2c1a04805873a0cec40248eb800a23aa0fec21103f906f622281bc910322044af489f8266249a15cc45705710d7e0e988b686a7074c12a40bd86be02f20cac19506a50f5e0e983bb113e144206ec3d701ba0f9a016c02d10c519f64bc867c933b1aa432b83130d02199c4ce82f4861f047c18749ab873e26aa4d7c12504860c3a4d6c39f048a142a478c39f11e126ae123850a9353084410c86448b6320a43cc40c585760d0c2c285d90a9a07ac4c383710812102c01f80c50b61269e08f86ee932b09144404677848e220212fc25f0cee192c10c86930d2219dc32582f511ab16340ff4877847214120ffc1d9043207fa074c0c701d107a611381e88b3b175443b873f02022352057c59d0ce500d601a81f303ea25944ca405f8322007a01ac035015e017a4d2c38d0c0916762ce86569347089c32b48eb80fa0822366c6cd06ad177612e88ea83fb17740fe429985321a3a4d0c18b031a07da4cfc101007207d24cec58d0fd1187602c82450732) (ReplayFast.packedGroup 6 0x2574174418f8a661f120bac013048604943328175031e12aa270c5090a0a0e1c28e405580aa21a2255c12509550bbe177837687ab00244d342d190621414124884b05ae273c1688966838b09141cf887083370e4437d40dd891e088c26a808902ae0d544658935047a145c34780130a121aa43b580e309c21ac426586b70576148c2ce85a30bd218e4403827507aa037444e819b0a8a15fc0e2459d88921672270c8cb0a2e123c11e8089126a004c11186b902ea138421246b990222552291c8cb0a2e204205cc6a910221fec3db88b280a3074c28180510cce02e424f84ad113212d428786390b0a04641b1891d0a39046601c80571346079a05cc4250202014433381190cae088423183ad06c6015c02680b88233109408080510cce140c353868f03a6078c11381e50b0e14c407080998a2e1d5435d405186aa0aac34085230846109415782a70202048c08c801f001601441b183ad08c6026435c45238d4e1a3c24f84ad096a1aec28786390c7a18fc2f685350a451ae610a86568d4f0e5418845238b2216143ff852310160e441c186a91022206430045238cae074c0f1820f047a079c34083130072242c40187e3123a1aa2264c5090a0e123428e443f864610fc41189671389131e26384c900510ea61d4850c8277100c203813a8527148c149852484db0e6412280590135026634c8399017e19cc28183c501321aa205cc36110ae0abc44c80b90015009e012802704d91a7e1dd86b88d0704bc03186fe8a9b180433589b90a99151e33785470d3514de34186930d22213c29b467f8d521f1435d465b872216241b188570cab014400546418d6e1a043f486668c2b0a2424e4409881220d2229c2ad08a50bae16381b785420baa0a5c029029605f426881b68bc7052c404843a8b370b4c2c7c37707ba0c861bd832106ed162648e89428a7700a426fc3df06f2031c1fd44db913213662128423024e1cb2266c05b078a0d8a257c4d1107d11ce239888c813b027439d41778d7a132c0bb849f04361fcc257421b84361a02257c4f90d7905de25781770d52132c3408479098a1af427281b904361a0440985a10e4a1c2a257c1770a35061e14c88d082ef11e426286bd030e05dc257833909cd05de35e84cb0d02086c23c8705025e05dc24f807b80f6163c28741778e0a04bc26284390d020a2424e831302ee076403d859b049d061e0dc84cb0d02086c0c344cb829211e4382448b8d3e195435383cf01c60ec43dd445f846e20aa21bc36106c60aa402d801e84ff09fc065442f89162742207c48b0e890fd623485310b761e8c38682e287b3121c30a82ad07b21d1c17983f510d90bbe40a82ee87d712843fd41cb831e072a018c1d306960294032803b10f200c42c443cb8f0e07444cd43a3848602121bec24711621424247851c86e70d941a7c30d0fc50d063fe81a502d50cf61dd869886430dd406889c881930c844e480d106f5025e0428239012d02de12287b31056032405b4327918e204a16bc8ab10410b2e354881101d90aae11e880a84bf1c9446141ef8fc60d9415783ca81db070c2278331001a038c1f585e90bd615cc2dc860f0f460b9421784da81cf0e6404f895911c20c341e540d589421e2a01ac0350d5202141228243047200d406a836b0d02076412f40d581aa03b41e68085048608e410780e7012e199c35080e30fae1bcc3478063001a023c0afc7d10ab503b607381ef01ab02141228656810b039c01a800708ea06ec0af808501aa20644e0838b002603b206ac5110c721734349881907160d1406a4085806a1aa423a80e7010a1a844e0865703df038c3dd408583de18341b5800702be039c01a808483df00d435480e710d6039c3dc415f806a1aa40dd8383006a20640af81bb070623cc07386a10d02195c07183e70bd216440ff415f83de00d43548007006a039c0dd88f30c360e0c0d988190cce1db432b868f045a038c00683e70bd215740af899f012106ce35481b30d01097e18986a90d021a8432b864109b1080e1d8869a83df11d433f41b38dc61a820a8c5df0b2a07fa073c0351021025e23a80971382004401a800701ce2424076c6990cae038c1a285110d3218e431e85cd0bda0d5c1f58299064e1e9a06ac6930bc60d5a04bc007006a213c04b860d01ce035432b40e7806a1aa206ac25f0d621a041dd890b03b2103c2d04097806a001c35486990776021614c88d100e71d04288403588ea1c7c28b88770f2e00d40048771056a140c1c889ad098a10ec097884f06261a0435086670406195a01bc87505c500d623a85170f2e1c7c281839b11da0b5c49f802709962532003c007023e2112003c475006a001c04b851701aa00dc3a482390cfe131441082c90a760b4c14282d1029e0e8c00a8423005201cc25b4037806a021423a865b03de00da06ac035054e2282058c64d09f61a6a04bc03508ea1e5c43b8037010b0a14450407b8626205a01bc76f0cb500d623a800b135e00dc011803501aa01e445a4035806e009401a8475137612dc00f842305560b5c3b44037806a11d44d789bb009e01ec01b84b7003e108c15589670fde009c0e4407b88760c8c4a7404f8cb6132c22f403788ea002c00d8035135e10dc01b823902a2009c0d782fb095a127201bc437009e26bc23a89bb03e602c401b807b132a0b2c04281b11305)) (q (ReplayFast.packedGroup 6 0x22520eec8e50a21076e366835703b607742e7851f0b760ae2177c383047e08e401940858472021216ec3c30fc501fe16982d500fe1dd403e42cb847601dc39042c386fe0b541bb42ab861a0aca14bc8a9040d0a561c886fc84eb1f140b085ea8323109426c8127023e0ffa095c52f1085001611c81f503e6064430d887b10e204ac0048005069e0aca08dc2390c361acc37b8897002a064404f8965003d001611c814d0009033e48e811b04e9001610386ff019e0012149c01b0612032a13cc3910c4a133406583090189073623487de825303ec0944161845a003429883f510521d52032c1610ec60b8a01ec065007a069e1ad8903011901861c68060832f121c3a240ff82f6065c07f81a7039909d60bd80fe84db120437d41ed80fa01720e0c3b1079e1e7c46d40418896100c2fa829711ae0102033c2bb069616dc2eb83710582019c29540418bea160c14e804110f21b6209fc33f004a0c744bf413791fa030c0a283e2820f0e2c398801105ba1e9c23d82cd05de0fc448a40ed90a2105420981070525020e1c0831080f301e4041896a818b0cfc18d83dd06ed030e1c4883680c3034c03040b583c61b7a021c043076902c610c8136814f08843514097844607b2029c3a3012d002e029800a8107029c005407d80fa002a026c04d0015012e025800a800b001404140a9845a03b2045c189093902261e2889b016a0ff2017c057078a1d82001c899015212b424f80e70182080c1368003091200bc478867300d60404213828d0d320ecc280406b8d021a641d981d104220832017c6990766143433986390b9a25e2001c6bb1212000c34b86930d2214341e7863d0a6e17b433b84fb0c95000e35d8909109e1224001850d0c7218ec39285cd0b0a183c03580890cee0d5c14684270202022c1e7866f0d4a1a1c3d880c5089e00ba045c69d0d361a141e983d1089e0a540e0879480d7213c1ac86eb0cda14841e7864c8007242428686390bb2173435d8909109e000c1ac806b0cde04fc02286770c9d01ae42786390b9a07e431e85ed0bb210341f28601065601ac47f86850cd60db416183d680d718e42e683570c7a17b418083e706b218cc2d485d901620ea41d588d310c209e404582f9018601ac2ab85c0800718e42ec8909109e09d400186ba84eb04fc33c86770a8d000e31e85ed0c7224242068601000619dc13a854c800717642e689090cea1a14282866b0d160cbc0e887f5069209e4205800284eb191c28a84890ff618e42e683af0a66167408087c7084d09b60608489040612b435684e08407030424480e7113212b40fe8203134a0e0c01982ab00ba11741e2889b0be2247c1ef8936840703043ff80c10912039c1018391010d080e0608203137a12b428e4203818207f407384ad093e122c136827504061a14451864c84eb0d2c1e7836f0bb217a420e83b1116509b632386a50cf21a1c327869b0a1e04dc31c41fd89121a9a060c1fd01ce226405484ad093e1aec35b867300a20b2c27686990766030428686390b9a23040228657071a0e7c13640c187661a3c33986b70d76143431c863d0b9a17b406086a90d3e18041d783cd106e195a060c50d0c7e14d431d860f0d761adc333845107c20d14464822103861a8c18a84c10d72030413a42cb8ce6014434784ad1132127c165841b0c6e0d5430886ba85970d5433980510d1e12b435d849f05961424308c39101721daa165c67300a21a3c33384ad0d76083c11f8657010e0e441654051893e121c308839500a1184647f86570d320ecc286858d8ab218e20fec0e7095a0c4c0fe45158cde193c02285148a0b2424282858c8aff0d5c2bf815c8b1b140434b4505921214dc280c9b11105035e31f80390a6a220406b8274883b1a1c32486ab0ce90dbe33e897506de1dfc034864887ff0f1432d43fb823e03fa1edc3fb0a020ffa1a2c4510fbd09b640c896081cf12cc256849f135e039c20e88df135e039c282851d0c2214241cf81010a1e18e42b986670cae026434741fb8132195a073c239053d02de34c86570cce19cc113804506bd021e0288672805f13bc15d83450bae17fc4c382c106e21d4c21983db005e07ec0d087e080c301dc11f801511d602dc030405f80b2091400a809f010e031c30e82af112a017c0fa40c781ce1eaa043c26d048a0e643df80c70b1a256404346f780b225b2109c1d10806084c22587ae85cf04cc109844b05cd1b1e10b86c68de30ecc3cc42d18e06249c237884d07321d741688827087d1b1e0e887c281cf09141c688e101ce0fdc3df462f80120b4c16b420d8f821442069c23f071a20dc36380d30c5e0832069c38d0d8e0b5441b80d3041508364a9837504190c8623d83208dc7016445346c9872a1322334c3830c0d106636484188c8f26a432382230cd11ace1cc86b286430c8439e46df8a1e257c3e046db8d52199c40f868e8bcb08f442f443985a610e21f4c3e90bca1e6a368c6bb0d1e1f6c35843f984421b4c1fc86388d9f195c45f87410a410ed606f83b50dbe156a35cc0450cb31df428846458d32195c1d986438a2218e42e685210ce5168e2d186430c89168e111822d0cb10ca620183288b3b144431c85cd0b0a1ec44c943fd90a60ff22bfc7190aed14ce1a2864a8a470d2c350432583a619ca03cc07900150c861c5847b059a1b4419283208957) (ReplayFast.packedGroup 6 0x141c38182ef0e6e0be415382af03da0274044801b1239019634c80650cae02841c384ed076602dc39b8642816f001435880a1070e0092050c0510d1e019432b80050d62199c350884f01421a044c2806908de23bc0b082490bb61e2416240a18d421a3c34c86570cce022c2378877087e0584339882f0b9e0a34395408b8cae199c42786a10d1e1a6435b82bb07661ae433982390eb6239c104810100c61d542b7837080eb1a843408069057604cc3c387d50bbe13bc2ca811c80cb0014358839f0bc20096381802389aa0a7a002c0510d1e128420680050d32008c35083b31231008e26a805100e20e1c028829909aa1a3c33384690cae02dc00680250386143c464822d0e9218e425e84950ae616e4032400580a21354347866708d21284206839100460a3408180cf004a232433987490472106425e84950202046c00281f100b6259412d818911be1272011c39100a21354347866708d2128420680cf004a143c46486730e9208e439b86390c7612f424a85730c1e046c0fd81cd0cae0d84080822d001a24741e181f111be008c144808a80a30f8433382db00a21adc03a86b1029e145c35d81c30942112c201850f119206f431c863b0c6612fc2fb860f0b2e1cbc14e841309ba041417f83330b8617142bd85450a4a05e413180a104a5032e1e180ca829f053c33988dd091a0e6c39b8051053d053e46e848d019e01d624388dd090e014435b839b0cce145c35d81c308a203042118197084a0a3434c810109da0ecc03a8681042e04cc2bf40e581ca15c203ac4870e9223fc33986570b1a1442028c05100ea053c0674075829e1aec1cd847b0ce61d2403a40518cce053c35d81c3073611ec438820f00a219cc3a483d90d02054424f832682a31a044ca865708f6109408f82d7056a0b34350884f00d205441b8405182aa23fc0288657032e05ae2ac86990c72230a0aac39b08f621c41078667029e1aec0e1868103a20c4c19386cb0e69053e1cd86fc829707442a44145877a1a020a0c613045a003423480e3066215842de85ed0122210c3e280390f1d04b6350852310320fa208ec6a1121e1a0204fc2450732027c371411788de18ba074c46f0845035633f868e819b147432e40c58a3a1082061c4f50f261b0446784590d6e1a0426586ba809311fc3bc402d83ea049c43781f280030124000802c810306bc48b84e6804712f426b881b0881006e08e8257113203fa00cc071070e008c040801907da0f0c1e286f3126e20342a183648033008c03886251136006414282b3003623ec45d805d019a251c133802301a900660388023113618940818081070e24541bd80c307ba0f7c00d80190052247c25d82b3001204b40628509047a035633980cf8d621aec1fc8666818b004c27f80c5028a05ac1a081ab093902060388387010224541bd83df019e01f448f82dc819f020448a83df07ba00a41c3883d0a0e08f4062c4af0929030e47a88fb12e1027603883870c4a226c383840112ba0312040c3870a0e083c41e802300e2030c01c809d047a0be4383808109561892040c3ad0d6219c4250808081870e1c2d3409d870e20f4038809d017a0a4c174409d870e141c41e802300e200cc23e824881030d7c339402380e20e1c011883d0a0e09e439b82430786125403e82e905a610d404e836480fb0e1c48a837b07be01de48f808105660d92011c387099a01c40098023122a0dec1ee83df07da0fbc014889b123e08e43a48077092a053c4c181b5088101de0a28905035205ac0908117003e0a9403e402380460e1c3888749004b01d435d4023870e01c400984ff00ee0fbc1b28361123a008c17c802501861252012c973131e05140a082ce80470f0c1448387123a13fc0098921004a008c061849505b20484004815502d6134c0e581a50939030e1698435013b033c005407780e20ba4142801d07860c2444d800b00ee0f741ef837505b226fc23e81cf04d2052a03bc387099a1bcc07488ae80e30e1c038875f048a270403b88e112b201641fb83ed07862204174893680ef01c41c380c309d6071400a829f048a01dc2ba88fd004e0272069c6b10d6e0a6420183b30dc9030e03889c108861aec06184950d3204dc34081d90d621a3c35b84a10651030e03889c10d7611f406980758d621a0430b866680e301c403a80d508fa19cc1c3844305ea1a0417c80c307ba082a17ac6bb03a61ac434786b70da6084425084030c7222dc2fb82fd0072104c146838481ab01d4038849501a61aec18986b10ce60354333407580e20e1c28489a511e2083c35d831300ea0b56287809589421ac203ac63f0a6a20b2038c38709d60c5428188f1053e163c2cd82d505ea0c6c04a83ed123a0de403a831d00e102561c385090b36163c16a87e3012a015c02683df0b120c76014811d0bc50c6e18a838709d623c414f859b0b1e0b5417a8503139e1bbc08e80fb039e1f3418d84df0dda052a04ac38706f202541ed431b878e0de448381b502950c561c384eb002a0c5427f831b00ee11bc14f431b87e60de218ac3870bc211bc275829e86030ee429e41b5836a1c9a17ac777067d0b1632e83d51159026e2fa87250826143414685d480df0904371404b801e0bd419d839d100a0bcc142804b00de026a0dbc2c5036d03e61ee80f885f30f7c38a41a18866068421842b9846e)))) (q (q (ReplayFast.packedGroup 6 0x8c15a80330d6e04cc0188637006e120417840378cce1adc22b800d000a1aa435d833101820b9421485bf020215e2018c033004600c42f887e28067006c1c180050e0614744388007049100c600d82af054e008c15a86670706001405e803112de142412480bf03dd00c61d6828d0d1e195c00686bb08d20b8c2dd80258bd60352011c01b07060014354868f0cae199c49b837b079a034448f87e306ca0eb414680230d7611a4198812a80470e0c1bd893701a2199c32b8681043a0014027800880370e0c00d8023126e0dec068891f06e5008e00d86670eda1ac432b8681043a0e0c347800d000a1aa415a802500460d9401c80310d76038c36380910ce6157c01a898c80630cc43ec83ea80470ad4354868f0cae0a3418682e30fc616fc01c8022804b0ad4354868f0cae0eb431287e3051a00e417185bf0047158c3a8401b8046006c1d685430c49008e1c1893706f6034403b401b8cce1db432b8681043a0e0c347800d000a1aa415a801b0d760cc417285b50b7e16ec2fe85630bd61bd416982b306ca00e4046806312460de200dc01b04920e0c0dd872305d200ca00dc6670cae1a0410e8005006a00264ce86b6800b199c028868f000a1aec28b8009052a0e4435b845700361cdc340805f0cae01d413684cd0d62100c011807d056a164a011c3390195006e028868f0cce001435d8009052a1adc22b85170ce6066c24086b1021a006c35082bb0046195c2f086810dea17fc2c187b080471aec14a86b70d420aec0cd84810d62100c086845707c20034113802503ca075402085ff0045009615d85870b06180c011c1a100cd006e3338673000a1aec004819b09021ac408682950d6e0e4428b80510a0e083c00d8033051a21942fd858b0c3d006e00480050d760a5435b819b09021ac42018667021a014434784570722145c2f0868104261c3c2b885ff05ce0b7c37a4009800a1aec28b80090e72006c33984ed000a1aec35b80090a2e0144333826d0d620a640f4810d080621942f985e102961a0200dc699000a1aec1d984ed0d6e002428b80510d1e199c39b868100361eac136874f0cae1ac414c800d0806096402181db094e21ca00dc0050d76145c00487370d320ecc27680510d1e199c35b84570d4201d415d8657135a120414c87a90de9002634c80050d76145c028868f07c2199c1c3839f0d42213c32b80090d6e115c03a83b3003619cc43b82390902239c35882990202100c2fc401b87660aec22b800d0f0217242e585d10bfa019c27781a08013199c028868f073e195c0068387109e1a8434c80050d7611d40298673139a0114113843f004620bc2e985cd051a158c2c58639007a069c0348681029a273c06f809704ee040442c8841077e127c289400580a21a3c33380050d62006c004838707220e7c27e884f0d32195c02681610b9e008c0188423051a0ecc1ab40238d4219cc21f872b051a20ba004c0050d620144347866708d2008c0048025006e00fc24f80c1096611bc158882f119212f43e6403f806e00940118009000a1ac4028803f08de03a42128773050e0ac42f780fb093a1ddc21f832309a214ea01fc025064a135401b86990ce6199c110802301de014435b84ed0766230c32280a71172118c31c807104c2098c01f8047021217342ec86a105820a4201bc4d5000a1ac400d80250ce6199c11080230386015c0608037020203ec192829f010e1cd427f87ce80af1ac42378086806f008c00d80050d621354212846f053e009412b832509fe19cc333822100a21a3c23480ff0b1224741b180570232195c2c38583001a14c42d087a3110e2092012c0230036135400286b100a21a3c33384690062047c212846f09fe24ec0f880390176009402c85890cae0a7c0bd800d045a0fec09787a30aee14c42b085a5105a097440e8574804b00244b2887e8047006c00286b1004a00c401180bf0322162427f8127005a10a4153800a8047135400286b1004a199c00d81c300a21a3c234869909da0ecc01b846f09fe008c32b800d045a0a7c46188e711d218e2026c08b1309008e35b84d500a21a3c03880230d420aec104806306e21f442eb40378d3200c400d80050d62014434786670e92108c212828d020200dc0e28022806f03940fd4031800a1ac4028868f0cce127c060889908de071405f86570d320ecc0b088e2804b199c0e180050d6201443478469004a127c0608899096a11bc1ff89cf10621fc414287f8804b006c33386730442070c00286b1004a00c43398325006e109427f804d0a22035c45c404d875a0ecc34c82a7009a0d8a01bc101083e1cd447883128063135402880050d62006c33986670442070c3478469106203a421484ff02020c9414f86e70e6a15c412e815d025e081a012c0050d62006c3398667044201443478657004a10a408080990dce15c2012c6570ce6199c11080250d3201141e44025851a199c028868f001a006c26a80050d6211a4153808708de13fc35b829f03da0824350852300c60aec01b83708037001435880510d1e199c234806507221c0c35b80c100361a8415d80250bc21cdc2d186570ce60034192803101120a3417185b70e4a160c20485110a1e1b5c4bb408988520d8408083ad08c5009600286b100ca0e4401240758d021a8413780748037001435880650722135402880250722) (q (ReplayFast.packedGroup 6 0x1402182470046217a021c0430cad011601e86bb0d520014244849308fa1ac434782e10d6d010e3548045067a010a022c023000a1ab42844043808600f4002848909261a3c17e85e901a9010e3548699007a008c00286730e6226d414c84ed067a0d5c2e585e701a900f601186a9000a00f434c890909da010c36786070ce500f600286a91022010c32b803d01c619cc11180dd06260772021c00500460df201ec005091e008c3348749036500ae1be865680471aa4002802306aa0e643b58657007a19cc01580dd063e1a02015c6a900460e6432b80e3072a1a3c1c180050d760cc4015823d025a1a02015c02b018a001201ec00500560e8c066402b8d52008c1cc865701c61adc1ca868f06aa07043b540238d5200ac1c58022805700f401585e700831c94020403d807a18e4020c9090a2100f63478005007a0bf2015c68f008219cc34786a900860e34350833d11661aec029802a80871a3c32b8013000a19cc12186990d520cf433f848f00a60c3c35886e10b9a18e409e40418ce61a64354800509da0cf409e86390b9a1b8437489970d6100fe3548811116500f62448699121200f434081d1007e1a8428882110c7208342e685b0807f1a0434c86a903c612244d280ae807b242434c803d091208f401f87590cae01142768658807f08f434786a9091207dc015403d8d520e541c583a10d32242442786ce806b1c24119400180861af401e858303a600d40f386670a4e264400087250a1e02b4288403d82ae00f4392850f03061444181805d060100f62c1878300861af2000c0430b32160c39281d30a1e14440ad8303009e0d541dc803d0df207ac29485410aa215f4000822b0d7900f62cc87250086056c288850f06060ee42a0857d00c202941d385690a52154402783550942160c0e981e30b5a01040ab86bd01c200d4358846710b6079c3138281007a00e40008629007e16ec42a868e80bb1c9428883b90a1e0c0c2cc81d300be0172030c1d304a20d4c0ce818080bb01742d6405f874e0d44079835280bb060c2b380408087013c02187250d620146002850f027a128435d848f0335013e39288c30d31013624780478d5a142a021c0430e4a04f446183910d31010e2c1872500861424107850f0d961be2021c4890009010620880f6807f0ab41c78364807b09f41a34035800a199c11486bc806308c432b40258d7a1aec012868f006200d4358803d055a242428686390e6613e427a86bf0d82083c11784430d6e1a040fb8666807b1af4354803d0c461c943fd403d89f21afc112822f127100d601886bd0fe6030a018c0250d76128424f868f0d7a00c448486b10a5a19cc2a7844308ce223c333403189421ac424f86bd081e1d143338443045e00b64088728804b1af435d8465002b13d431187250279002620381df0a91001e00483ea800b00140708007002a00943068035020d005635b8007000a199c00a8681042e00944ce838b048a1322012c007000a009412283a10991009600a80050365005600380050d5208e400a86c90992008e19e83a10fa220643ce8656802b08e4003800507161322004c8d50c71001e0128673002a195c00286a90d1e0024350866701c600b401e800708de1aec01180bf09b500b600280250ce6005432b80090cce1ac43b68031007e00d435d84a1005900fe0028009002a195c35480e30d1e1a8401ec1c10d6d00de34786a10d6e0aec2fe87570f221a0c1b840318d421a3c3548699109e061c48485c90da21d5c0298030804b078c01240338392007430a402d8d1e1aa433381410db500560028015005a017c070402d80120054002802d0d521a3c35d8033109e1a64484851d05a21b42016c0090d1e0014354802b08ea014c484802c806700dc34c403191b61ada00ac0150d32002434780050d5200c435d8033006f1a7c35b4033800a0054018823f0cce1aa434786bb066211a434c83bb0a3a23bc3588299094209cc075403180121a3c00286a9121200ac23a8085005b240433980090d1e00142e682fd11a20a34417843e80571a6435086b711b6097c2eb4015802a001404f80e0804301640164009802a00240108699018e009600280e08043199c004800506aa018434082170042242428886390b221904237811713821bbc4aa867280431ac41aa800512121a3c03986e080370bf431c400980361a6400286a90d1e195c1b586670056242400481f9004a1ac43b682990fa20082012c0051212199c11686a901c61a64347800d09021f442ad80250122018c0228673010a08e41ea82088013006c00286670056195c11686a90d321a040578053001100ae32b868f0d76008e0e184690d522424054818f0d6e1284358846f04e9008611680e3001a156c2b885a10b6e179c06f80250122036c171884307ce00ac0368317065a154c2aa8525004223640cf89328037199c3478657001a0014354838300360dec49b8063079a038c012855d0bd220441f3401b8cce1a3c32b800d000a1aa415a8023051a006c35b805d08ae018c17185bf0ac60096071822d011d006e00d8023051a0ad41c186670cae0014354802508ea01fc0718379079a1aa440887ba804b1a3c00686bb08d20b8c2dd88110049008e1c18365007218941d686670d1e195c00680050d52038c116815f0121006e1c186570d1e199c340821d0036) (ReplayFast.packedGroup 6 0x3cc1d3825480a7000402986f6805b00b404bc0970d6102960f1800081471aec347868108ca02aa050c3b7077214e4051857b10c5000602d897d0001027e4a88940813b127c3de400180b60004339409b89460edc3de409986fe11e42cd84c50ed2051c0a1894707c6246c1bc4081867611dc040407780ee13e204bc4470d6d024627a807784be188a029c07700a623f2047c4470ca10236117884681170b34220408988fe07da043c2bd05ee14fa042c2610c11003e11d800e8107195c34081ff0d4101fe117866680fb03241bb405f8052254441f405d87661ca2021c4610cc611ac346402f808600bc25b87c88087017c02e84b9008501ee23b829680ef23f40d8845e80eb006c028407387ba0b0a034c67b00d100161c78004806b11ac01a404b846e012a026c381036d00be1cb802e8093203c02d400f801e11fc0a48049009a233413540038006044a012c003004901c6001817680df000c125406d8006146a035c003092d01a600186ae80cf000c35a406586c20a344964063857e018c3bd40478016011c155836480c7068426140558006146402a406182b2127202dc0030d79004e25684c50592004c0d680fd108100861c982370041006600c804680a30e5c028898a8023018403184710e8a004444c82ad0e260c441cb8083093e016a030c4710e8a12b4156828b0936018202dc4530caa1fb4189805a80c700442388745093216ca030c01108e20ab421382c700c6059c21e405b875a143431c8591100500462388745095a11c418883970022018c1ca82ad084e1d14030811f09b6126402d8367032a02cc0f9896b08760814126406392ae0ab4238874505460a2c18c830a80c311c41568193084e04a42388745093210ea02fc483055a0e3c19d805d05e6048c008405d871e247442e40578702217202ac27f061204fa029c0fb02a50146007824100aa01ba026c171031605ca025c4910095004e2368012808f002c1b14045890a08d4446401f80b6266400f4043890610aa01fc7431076197a01ec49d060e185201dc91d071e10da01bc38110f900ae1df829a8003000438e4023846a26ca00dc05911f2048449e401985420d82009c4ad10ce131424e830505121da2003c51107720edc2a04005803e24742cf4003800e000c1cd8019000a004c34c88c30c72156430286568033001400380030026078c1cd8157005624d435d868103fa074410886b10942181432b850f116e18e401d859100321adc19086a1100601a44488265040221442b5813a8033004c0028007000600ac35d81fd0d62128428786390bee24d434081d1042222dc01c839b0f5a1f72009c0050006001c1cd87310ce5000e00380050026122400d8517000619cc4db80e7038a05d2001c013000e006400284890d5a008c32b839f11e2217c03580031065008e00c816a8037004c00287f7002600144de8681000e12244d58657003200fc1c386a100d21a64347820f048619cc0e885808027006400286ad000a008c00c82990d32001c00986bb0a2e271c3f2803d0996195c33983870d02074410a88930d41004e35884a10036004c32b8005004613541b4868104ce11f44a28219025e01ea00dc005004600643478007073e21ec339801b0a1d008e00c8007006e1a841c3803d00461aea01fc047000900f600380050a2e013201bc01909da1ac435b84030d1e112414c8699000e001415d80370a2e271c24787e50cae004c33983b3007a1cac2fc85c9020217f41a68170806f1adc34780190d321ac435d83b309422442011c6b10d1e1adc224801901a61a6200cc00700561aec1c88005006e1c4400c86d3010e1ac200cc005000e0e4401b8509047a1a0438886730056008c31c85850f6204042128007000a0e4401b8509048e195c3888673041e08f434081d10c7216143c288790f6218ec30785910bee00ac35d81570d62006422d84a1021e03b43508523034615ac0348145027618c201bc00700561aec34780050886122423e86b100321adc25086a10a4600fc33980510c7200dc2fb86570e5e016408088f6806f00ac003800509120064350868f0d761ac425084430a4611f435b803f0ce6100c31c8633016200dc340402b800e0e4438b8004804700ac34786bb0046103422d800700321a8429180430ce61adc201849f008a1a0401b86330a1d011601184030576127c00281d90a9213cc2f985ab082a1e1c08088f90cad010e01186b7093e00fe20182bb000a055c31a850f0bfe18e40de873f0bee2244444841303a2075c1478138807b0014123823d0cae0f2c340402b8046103400380190d42127c1c880050d6611f42f2885f10f6051c32b80130d02083c33981cb00d2074428780b50c7204042c885dd02dd008e00383910d62226400180bf00ad001e0028023007a001c23e87b4800f010c01e86bb0d52001435b802b0d42001c3588489040607f4211868f051a113c3e585bb0bd600fa003c03d0d761adc222840300561a8402183550d52001425088110a4602e440c800707522434372868f04f605fc07a89350b5e1a24340402b8d6e00f435d86a9000a010c22e84930d1e122435884030942110c01188110136179c3e2802a808700f435d80530d6e008c0028043008a13ac3588445048e1a643d280d2808b0014021824700461a6401e86a11032011428e850a80a7))) (q (q (ReplayFast.packedGroup 5 0xe0008019006e008c02c839700ea000c27b86230e4a14441d683628047008c49886210daa020a01bc00500460c4c00c82cd07021f5c380807d01a2110c267806909ee022c3118621025e1c9436a86d30c3100d627b8033809e188a011c0050032008c00184f70c461c942878019012a1aea011c001046a022200fc6b10d76007c34c4019804600b400c849f095a00dc01a4023800a00b40198022806b01243de4033867611dc26287d30ed202044e58032805b01c40024019805a008c002801900020cec23b80350fa600ec0c6818b00dd00d6000838f099a12c200cc0050046000419d8477071e0bac26281430032002c48e89a109e21f4a016c005004613e43118725005a00d419d8477098a1da448980370a1a127c3e98081006500de1d98698806b00040a4823500f500b6000833b08ee0e3c1758705013e053400c800b00f2247425889a10fa5008e0028477004613e431187250a1e127c3168535062601b400284c509ca06e4138402380da001427c86230e4a143c24f8477098a132c3b4891309ca138c0e48337030a185200fc3b30d8500764ad8000802f024432540058002005c00f86b7004a1aec22686c501561ca404d86230c4218b434083ad07720ecc39287570a6a1a64287815b010a008424f85390cae00742a28023000a0b043504023800200840928023132e10a41ae8054803f000400b86b7003e00b4017c0770d3100b600084d5081a01143338455011a1ca4311862907620edc1dc87250a621aa42878021005e195c347800d0dba06fc0c18162803f1a0418981d9043e152c333401d84c60362002c00106fe133426d8005003e01aa002c2af003a12cc002800109b210a4092806a803f00041568057006e007c1d6809c802f1ac435b844709ee188c2fa84030e4a2214369872912f618843ab86290c06005c350800706960b041dc860b0b5a002403185390053078428f401980020e3c00c4017802e00a403b86948053005c35b8699088e017200bc0290cc213dc31086d50c820004014866109ee188c2fa87250c5600b41bf84cd07c20be402986b70d62199c32b804d08060a7435d87290a1e0eb41dc83b7093e131c1b183610a7a005c14685c710ca04141a885ad03c2042c13b800b010e0cd401a868f000a0aa407c817b05f61272014c097005213dc31186210e4a166436a86b70d021ac40ec8409110a1f9c09a80a10a21013636184a1075a0192014c001005a0dfc26682f9046a029c2218067038e001419d80f90242013401488c5022a002a053c0a502ae13dc31186210bea1c942cc86b70d62100c4428511075a0ee41db8361051a105c08881df0012) (ReplayFast.packedGroup 4 0xc107807f000211e40a488a91291001e01984f4800b000c10d800300fe000c0188001000e00340028003041e012c00e81c7001613d2003c003041e00740008003000a04dc00380110002000c0028137001a08c400b4011888e08c4328400d8002000c002801b0061001e1188652800b000c03f8001000e00140228096800f00040018045002a071c0288231011e194a002c4f50082188a001c02f1002004400180a30002000c0088007000a127c332804309ee20e401081f90c5a14d431485310c461c94216851106060ee435d8657094a14f4333868f0ada00340e1808501e1004600380130009001e003800308b613dc31187250021002e31185cb0031001e0038003005a00fc27b86230c52188439285990eae1ac434786a10e52143c1a584a90012002c202828f056e15941d2828280170ee41db853900520282003c003000e00b401f8034800f0014001801f0626002c01f84f70c46188431687250b321b5429a86b10cce1a0428784a9000e076440b857d049e0664098400b8002131423c80990eca1c140a1843900da13a4005816902ca07d200fc003000a132c01f84f70c461c9409e8001098a0dfc03984cd05f212c402f82d3008e05f401e806080331a6414c86f10d41004616a86ba800700140018011005d000e0018019003d)) (q (ReplayFast.packedGroup 2 0x1bdc15c8925012500260008005001600240928997085e222c01c816d08520a34006813709ea188c2e582ec801300040058157000a1a64006813700121a82006c0050049002e000800500360092004c0a50686019c27a86230e4a172c2fa862107821adc35886bb0e5e00ac442800902210016001821b000a) (ReplayFast.packedGroup 1 0xb6000c03f80030062000c10d8001000a0024165800f0292252438d8027036a11044b3800b00020014001820f08e6116c003400b8002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2442162 : (runProg 6 (evenMask 217) (s2442162,get4 s2442162 0) p2442162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h63 h64 h117 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u117 Z3136 117) 121) 125)
  have u127 := (R u125 (R u121 (R u117 Z3142 117) 121) 125)
  have u109 := (R u125 (R u121 (R u117 Z3148 117) 121) 125)
  have u93 := (R u125 (R u121 (R u117 Z3149 117) 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u29 := (R (R (R Z4089 u63 63) u93 93) u127 127)
  have u45 := (R (R (R Z4139 u63 63) u109 109) u127 127)
  have u62 := (R (R (R Z4167 u63 63) u126 126) u127 127)
  have u30 := (R u62 (R u32 (R u29 Z1485 29) 32) 62)
  have good : Claims4 f s2442162 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1346 u59 59),Z2487,Z3787⟩,⟨(R Z521 u67 67),(R u1 Z1656 1),Z2684,(R (R Z4076 u63 63) u127 127)⟩,⟨Z845,(R u6 Z1923 6),Z3097,Z845⟩,⟨(R u6 Z1063 6),Z2251,Z3563,(R u6 Z1063 6)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u32 Z1386 32),Z2586,Z3858⟩,⟨(R u29 Z583 29),Z1721,(R u62 Z2764 62),(R (R Z4131 u63 63) u127 127)⟩,⟨Z882,(R u71 Z2002 71),Z3318,Z882⟩,⟨(R u7 Z1129 7),Z2269,Z3615,(R u7 Z1129 7)⟩⟩,⟨⟨Z433,Z1415,(R (R Z2646 u113 113) u123 123),Z3881⟩,⟨(R u7 Z694 7),Z1763,Z2813,(R u7 Z694 7)⟩,⟨Z926,(R Z2061 u72 72),Z3378,Z926⟩,⟨(R u32 Z1178 32),(R u62 Z2348 62),Z3670,(R u32 Z1178 32)⟩⟩,⟨⟨(R Z472 u66 66),(R u32 (R u29 Z1536 29) 32),Z2662,Z4042⟩,⟨(R u32 Z755 32),(R Z1820 u44 44),Z2900,(R u32 Z755 32)⟩,⟨Z976,(R (R Z2164 u105 105) u122 122),Z3437,Z976⟩,⟨(R u57 (R u29 Z1235 29) 57),Z2435,Z3733,(R u57 (R u29 Z1235 29) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1371 u89 89) u123 123),(R u57 Z2502 57),Z3823⟩,⟨Z527,(R u65 Z1679 65),Z2688,Z4106⟩,⟨Z856,(R u70 Z1944 70),(R (R Z3102 u122 122) u123 123),Z856⟩,⟨(R u70 Z1091 70),Z2256,Z3569,(R u70 Z1091 70)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1390,(R (R Z2592 u113 113) u122 122),Z3862⟩,⟨Z633,Z1730,(R u62 Z2771 62),(R (R Z4146 u63 63) u127 127)⟩,⟨(R Z892 u66 66),Z2016,Z3327,(R Z892 u66 66)⟩,⟨(R u71 Z1144 71),(R (R u45 Z2297 45) u61 61),Z3620,(R u71 Z1144 71)⟩⟩,⟨⟨(R Z443 u2 2),(R Z1422 u96 96),Z2650,Z4020⟩,⟨(R u71 Z720 71),Z1777,(R u117 Z2836 117),(R u71 Z720 71)⟩,⟨Z933,(R u57 Z2074 57),Z3386,Z933⟩,⟨(R (R Z1210 u72 72) u96 96),(R (R Z2378 u109 109) u126 126),Z3707,(R (R Z1210 u72 72) u96 96)⟩⟩,⟨⟨Z484,(R (R (R Z1582 u93 93) u96 96) u127 127),Z2666,Z4048⟩,⟨(R (R Z786 u72 72) u96 96),Z1828,Z2910,(R (R Z786 u72 72) u96 96)⟩,⟨Z982,(R Z2169 u122 122),Z3495,Z982⟩,⟨(R Z1293 u58 58),(R (R Z2460 u44 44) u64 64),Z3760,(R Z1293 u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u32 Z1376 32),Z2548,Z3830⟩,⟨(R Z553 u44 44),Z1698,Z2692,Z4113⟩,⟨(R Z866 u2 2),(R u70 Z1951 70),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),(R Z866 u2 2)⟩,⟨(R u70 Z1100 70),Z2261,Z3575,(R u70 Z1100 70)⟩⟩,⟨⟨Z391,(R u32 Z1394 32),(R Z2615 u59 59),Z3868⟩,⟨(R u70 Z667 70),(R Z1741 u66 66),(R u117 Z2783 117),(R (R Z4152 u63 63) u127 127)⟩,⟨Z900,Z2028,Z3335,Z900⟩,⟨(R u71 Z1153 71),(R u62 (R u45 Z2332 45) 62),Z3641,(R u71 Z1153 71)⟩⟩,⟨⟨Z454,(R (R (R u29 Z1451 29) u30 30) u61 61),Z2654,Z4025⟩,⟨(R u71 Z730 71),Z1784,(R u117 Z2845 117),(R u71 Z730 71)⟩,⟨(R Z945 u67 67),(R u57 (R u45 Z2081 45) 57),Z3417,(R Z945 u67 67)⟩,⟨(R u57 Z1220 57),(R u45 Z2384 45),Z3713,(R u57 Z1220 57)⟩⟩,⟨⟨Z504,(R (R u32 (R Z1609 u30 30) 32) u64 64),Z2676,Z4059⟩,⟨(R u1 Z795 1),Z1850,(R u57 Z2928 57),(R u1 Z795 1)⟩,⟨Z1001,(R (R Z2194 u44 44) u59 59),Z3509,Z1001⟩,⟨(R (R Z1317 u89 89) u122 122),Z2469,Z3764,(R (R Z1317 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u32 Z1381 32),(R Z2567 u58 58),Z3837⟩,⟨Z575,Z1707,(R u125 (R u117 Z2728 117) 125),(R (R Z4122 u63 63) u127 127)⟩,⟨Z875,(R u71 Z1988 71),(R (R (R Z3312 u96 96) u126 126) u127 127),Z875⟩,⟨(R u7 Z1116 7),Z2265,Z3591,(R u7 Z1116 7)⟩⟩,⟨⟨Z421,Z1405,(R (R Z2641 u113 113) u123 123),Z3876⟩,⟨(R u70 Z674 70),Z1749,Z2792,Z4162⟩,⟨(R Z919 u3 3),Z2051,Z3372,(R Z919 u3 3)⟩,⟨Z1163,(R u62 (R u45 Z2339 45) 62),Z3654,Z1163⟩⟩,⟨⟨Z463,(R (R (R Z1530 u93 93) u96 96) u126 126),Z2658,Z4032⟩,⟨(R u32 Z745 32),(R Z1795 u67 67),(R Z2881 u64 64),(R u32 Z745 32)⟩,⟨Z963,(R (R Z2140 u44 44) u58 58),Z3432,Z963⟩,⟨(R u57 (R u29 Z1229 29) 57),(R u45 Z2393 45),Z3719,(R u57 (R u29 Z1229 29) 57)⟩⟩,⟨⟨Z512,(R u1 Z1644 1),Z2680,Z4069⟩,⟨(R u1 Z804 1),(R (R Z1875 u5 5) u53 53),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u1 Z804 1)⟩,⟨(R (R Z1027 u5 5) u53 53),(R (R Z2219 u105 105) u123 123),Z3515,(R (R Z1027 u5 5) u53 53)⟩,⟨Z1322,Z2482,Z3780,Z1322⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1347 u59 59),(R u57 Z2490 57),Z3789⟩,⟨(R Z522 u67 67),Z1661,Z2685,Z4102⟩,⟨Z847,(R u6 Z1925 6),(R (R Z3099 u122 122) u123 123),Z847⟩,⟨(R u6 Z1076 6),Z2252,Z3564,(R u6 Z1076 6)⟩⟩,⟨⟨(R u71 Z311 71),(R u32 Z1387 32),(R (R Z2588 u113 113) u122 122),Z3859⟩,⟨(R u45 (R u29 Z590 29) 45),Z1722,(R u62 Z2767 62),Z4140⟩,⟨Z884,(R u71 Z2003 71),Z3319,Z884⟩,⟨(R u7 Z1130 7),Z2271,Z3616,(R u7 Z1130 7)⟩⟩,⟨⟨Z434,Z1416,Z2647,Z4015⟩,⟨(R u7 Z697 7),(R Z1769 u3 3),(R (R Z2830 u53 53) u63 63),(R u7 Z697 7)⟩,⟨Z928,(R u57 Z2067 57),Z3380,Z928⟩,⟨(R u32 Z1181 32),Z2366,Z3689,(R u32 Z1181 32)⟩⟩,⟨⟨Z474,(R u32 (R u29 Z1537 29) 32),Z2663,Z4044⟩,⟨(R u32 Z758 32),(R Z1823 u44 44),Z2906,(R u32 Z758 32)⟩,⟨Z977,(R (R Z2166 u105 105) u122 122),Z3439,Z977⟩,⟨Z1269,Z2444,Z3756,Z1269⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z1372 u89 89) u123 123),(R u57 Z2503 57),Z3824⟩,⟨Z528,(R (R Z1687 u105 105) u113 113),Z2689,Z4107⟩,⟨Z858,(R u70 Z1947 70),(R Z3104 u122 122),Z858⟩,⟨(R u70 Z1095 70),Z2257,Z3570,(R u70 Z1095 70)⟩⟩,⟨⟨(R u1 Z370 1),Z1391,(R Z2593 u122 122),Z3863⟩,⟨(R u6 Z642 6),Z1731,(R Z2776 u53 53),Z4147⟩,⟨(R Z894 u66 66),Z2019,Z3328,(R Z894 u66 66)⟩,⟨(R u71 Z1146 71),(R (R u45 Z2299 45) u61 61),Z3627,(R u71 Z1146 71)⟩⟩,⟨⟨Z450,(R Z1423 u96 96),Z2651,Z4021⟩,⟨(R u71 Z721 71),Z1778,Z2838,(R u71 Z721 71)⟩,⟨Z937,(R u57 (R u45 Z2076 45) 57),Z3390,Z937⟩,⟨(R (R Z1213 u72 72) u96 96),(R (R Z2379 u109 109) u126 126),Z3708,(R (R Z1213 u72 72) u96 96)⟩⟩,⟨⟨(R Z495 u3 3),(R (R (R Z1583 u93 93) u96 96) u127 127),Z2667,Z4051⟩,⟨(R (R Z789 u72 72) u96 96),Z1846,Z2911,(R (R Z789 u72 72) u96 96)⟩,⟨Z998,Z2170,Z3500,Z998⟩,⟨(R (R Z1294 u30 30) u58 58),(R (R Z2461 u44 44) u64 64),Z3761,(R (R Z1294 u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1377,(R Z2562 u58 58),Z3831⟩,⟨Z557,Z1699,Z2693,Z4115⟩,⟨(R Z868 u2 2),(R u7 Z1965 7),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62),(R Z868 u2 2)⟩,⟨(R u70 Z1102 70),Z2262,Z3577,(R u70 Z1102 70)⟩⟩,⟨⟨(R u65 Z396 65),Z1395,(R Z2618 u59 59),Z3873⟩,⟨(R u70 Z668 70),(R Z1742 u66 66),(R u117 Z2785 117),Z4154⟩,⟨Z907,(R Z2033 u8 8),Z3337,Z907⟩,⟨(R u71 Z1155 71),(R u62 (R u45 Z2335 45) 62),Z3642,(R u71 Z1155 71)⟩⟩,⟨⟨Z457,(R (R (R u29 Z1452 29) u30 30) u61 61),Z2655,Z4026⟩,⟨(R u71 Z732 71),Z1786,(R Z2857 u127 127),(R u71 Z732 71)⟩,⟨(R Z947 u67 67),(R u57 (R u45 Z2083 45) 57),Z3424,(R Z947 u67 67)⟩,⟨(R u57 (R u29 Z1223 29) 57),(R u45 Z2386 45),Z3715,(R u57 (R u29 Z1223 29) 57)⟩⟩,⟨⟨Z506,(R (R u32 (R Z1610 u30 30) 32) u64 64),Z2677,(R (R Z4062 u63 63) u127 127)⟩,⟨(R u1 Z798 1),Z1851,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z798 1)⟩,⟨Z1002,Z2201,Z3510,Z1002⟩,⟨(R (R Z1318 u89 89) u122 122),Z2471,Z3775,(R (R Z1318 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u32 Z1382 32),Z2579,Z3839⟩,⟨Z577,Z1710,(R u117 Z2729 117),Z4124⟩,⟨Z876,(R u71 Z1991 71),(R (R (R Z3313 u96 96) u126 126) u127 127),Z876⟩,⟨(R u7 Z1118 7),Z2266,Z3593,(R u7 Z1118 7)⟩⟩,⟨⟨Z424,Z1409,(R (R Z2642 u113 113) u123 123),Z3877⟩,⟨(R u70 Z676 70),Z1754,(R Z2805 u126 126),(R (R Z4164 u63 63) u127 127)⟩,⟨(R Z921 u3 3),Z2054,Z3373,(R Z921 u3 3)⟩,⟨(R u32 Z1168 32),(R u62 Z2341 62),Z3656,(R u32 Z1168 32)⟩⟩,⟨⟨Z466,(R (R (R Z1531 u93 93) u96 96) u126 126),Z2659,Z4033⟩,⟨Z746,Z1799,(R Z2884 u64 64),Z746⟩,⟨Z964,(R (R Z2141 u44 44) u58 58),Z3433,Z964⟩,⟨(R u57 Z1231 57),(R u45 Z2395 45),Z3721,(R u57 Z1231 57)⟩⟩,⟨⟨Z513,(R u1 Z1647 1),Z2681,Z4070⟩,⟨(R u65 Z821 65),(R (R Z1900 u69 69) u109 109),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u65 Z821 65)⟩,⟨(R u117 Z1037 117),(R (R Z2220 u105 105) u123 123),Z3517,(R u117 Z1037 117)⟩,⟨Z1336,Z2483,Z3783,Z1336⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1356,(R u57 Z2496 57),Z3792⟩,⟨(R Z525 u67 67),(R u65 Z1670 65),Z2686,Z4103⟩,⟨Z849,(R u70 Z1938 70),(R (R Z3100 u122 122) u123 123),Z849⟩,⟨(R u70 Z1086 70),Z2253,Z3566,(R u70 Z1086 70)⟩⟩,⟨⟨(R u71 Z312 71),(R u32 Z1388 32),(R (R Z2589 u113 113) u122 122),Z3860⟩,⟨(R u45 (R u29 Z599 29) 45),Z1724,(R u62 Z2768 62),Z4141⟩,⟨Z886,(R u71 Z2004 71),Z3320,Z886⟩,⟨(R u71 Z1139 71),(R u45 Z2278 45),Z3617,(R u71 Z1139 71)⟩⟩,⟨⟨Z437,Z1417,Z2648,Z4016⟩,⟨(R u7 Z704 7),Z1774,(R u117 Z2833 117),(R u7 Z704 7)⟩,⟨Z929,(R u57 (R u45 Z2070 45) 57),Z3382,Z929⟩,⟨(R Z1186 u8 8),Z2368,Z3690,(R Z1186 u8 8)⟩⟩,⟨⟨Z478,(R u32 Z1539 32),Z2664,Z4045⟩,⟨(R Z761 u8 8),(R Z1824 u44 44),Z2907,(R Z761 u8 8)⟩,⟨Z978,(R (R Z2167 u105 105) u122 122),Z3472,Z978⟩,⟨(R (R Z1291 u30 30) u58 58),(R (R Z2456 u44 44) u64 64),Z3758,(R (R Z1291 u30 30) u58 58)⟩⟩⟩,⟨⟨⟨Z161,(R (R Z1374 u89 89) u123 123),Z2541,Z3827⟩,⟨(R Z551 u44 44),Z1693,Z2690,Z4109⟩,⟨Z860,(R u70 Z1949 70),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z860⟩,⟨(R u70 Z1097 70),Z2259,Z3572,(R u70 Z1097 70)⟩⟩,⟨⟨(R u1 Z373 1),(R u32 Z1392 32),Z2594,Z3864⟩,⟨(R u6 Z651 6),Z1733,(R u117 Z2780 117),Z4149⟩,⟨(R Z896 u66 66),Z2022,Z3331,(R Z896 u66 66)⟩,⟨(R u71 Z1148 71),Z2329,Z3629,(R u71 Z1148 71)⟩⟩,⟨⟨Z451,(R Z1426 u96 96),Z2652,Z4022⟩,⟨(R u71 Z727 71),Z1780,Z2839,(R u71 Z727 71)⟩,⟨Z939,(R u57 Z2078 57),Z3408,Z939⟩,⟨(R (R Z1214 u72 72) u96 96),Z2382,Z3710,(R (R Z1214 u72 72) u96 96)⟩⟩,⟨⟨(R Z500 u3 3),(R (R (R Z1584 u93 93) u96 96) u127 127),Z2674,Z4053⟩,⟨(R (R Z791 u72 72) u96 96),Z1848,(R u57 Z2926 57),(R (R Z791 u72 72) u96 96)⟩,⟨Z999,(R (R Z2191 u44 44) u59 59),Z3501,Z999⟩,⟨(R (R Z1295 u30 30) u58 58),Z2464,Z3762,(R (R Z1295 u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1378,(R Z2563 u58 58),Z3833⟩,⟨Z559,Z1704,Z2696,Z4116⟩,⟨Z872,(R u7 Z1968 7),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),Z872⟩,⟨(R u70 Z1103 70),Z2263,Z3579,(R u70 Z1103 70)⟩⟩,⟨⟨(R u65 Z399 65),Z1403,Z2630,Z3874⟩,⟨(R u70 Z670 70),Z1746,(R u117 Z2786 117),Z4155⟩,⟨Z913,(R Z2035 u8 8),Z3339,Z913⟩,⟨(R u71 Z1156 71),(R u45 Z2336 45),Z3652,(R u71 Z1156 71)⟩⟩,⟨⟨Z459,(R (R (R u29 Z1453 29) u30 30) u61 61),Z2656,Z4028⟩,⟨Z735,Z1789,Z2859,Z735⟩,⟨(R Z950 u67 67),Z2117,Z3427,(R Z950 u67 67)⟩,⟨(R u57 Z1225 57),Z2387,Z3716,(R u57 Z1225 57)⟩⟩,⟨⟨Z507,(R (R u32 (R Z1613 u30 30) 32) u64 64),Z2678,Z4065⟩,⟨(R u1 Z800 1),(R u45 Z1857 45),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u1 Z800 1)⟩,⟨Z1003,Z2214,Z3512,Z1003⟩,⟨(R (R Z1319 u89 89) u122 122),Z2475,Z3776,(R (R Z1319 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1383,Z2580,Z3840⟩,⟨Z578,(R Z1715 u2 2),(R u117 (R Z2749 u113 113) 117),Z4126⟩,⟨Z878,(R u71 Z1993 71),(R (R (R Z3314 u96 96) u126 126) u127 127),Z878⟩,⟨(R u7 Z1124 7),Z2267,Z3613,(R u7 Z1124 7)⟩⟩,⟨⟨Z425,Z1410,(R Z2643 u113 113),Z3878⟩,⟨(R u70 Z677 70),Z1758,Z2806,(R (R Z4166 u63 63) u127 127)⟩,⟨(R Z924 u3 3),(R Z2059 u72 72),Z3375,(R Z924 u3 3)⟩,⟨(R u32 Z1172 32),(R u62 Z2343 62),Z3658,(R u32 Z1172 32)⟩⟩,⟨⟨(R Z468 u66 66),Z1534,Z2660,Z4036⟩,⟨(R u32 Z749 32),Z1800,(R Z2885 u64 64),(R u32 Z749 32)⟩,⟨Z973,Z2158,Z3434,Z973⟩,⟨(R u57 Z1232 57),Z2413,Z3722,(R u57 Z1232 57)⟩⟩,⟨⟨Z516,(R u1 Z1649 1),Z2682,Z4071⟩,⟨(R u65 Z824 65),(R u6 Z1912 6),Z3095,(R u65 Z824 65)⟩,⟨(R u117 Z1043 117),(R (R Z2222 u105 105) u123 123),Z3524,(R u117 Z1043 117)⟩,⟨(R Z1344 u59 59),Z2484,Z3784,(R Z1344 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z1370 u89 89) u123 123),(R u57 Z2497 57),Z3816⟩,⟨(R Z526 u67 67),(R u65 Z1673 65),Z2687,Z4105⟩,⟨Z854,(R u70 Z1940 70),(R (R Z3101 u122 122) u123 123),Z854⟩,⟨(R u70 Z1089 70),Z2255,Z3568,(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 Z313 71),Z1389,(R (R Z2591 u113 113) u122 122),Z3861⟩,⟨Z607,Z1727,(R u62 Z2770 62),Z4143⟩,⟨Z889,Z2011,Z3321,Z889⟩,⟨(R u71 Z1142 71),(R u45 Z2283 45),Z3619,(R u71 Z1142 71)⟩⟩,⟨⟨Z440,Z1421,Z2649,Z4017⟩,⟨(R u71 Z717 71),Z1775,(R u117 Z2835 117),(R u71 Z717 71)⟩,⟨Z931,(R u57 Z2072 57),Z3384,Z931⟩,⟨Z1193,(R (R Z2376 u109 109) u126 126),Z3696,Z1193⟩⟩,⟨⟨Z481,(R u32 Z1540 32),Z2665,(R (R Z4047 u63 63) u127 127)⟩,⟨Z766,(R Z1825 u44 44),Z2908,Z766⟩,⟨Z980,(R (R Z2168 u105 105) u122 122),Z3491,Z980⟩,⟨(R (R Z1292 u30 30) u58 58),(R (R Z2458 u44 44) u64 64),Z3759,(R (R Z1292 u30 30) u58 58)⟩⟩⟩,⟨⟨⟨Z187,Z1375,Z2547,Z3829⟩,⟨(R Z552 u44 44),Z1696,Z2691,(R (R Z4112 u63 63) u127 127)⟩,⟨Z863,(R u70 Z1950 70),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),Z863⟩,⟨(R u70 Z1099 70),Z2260,Z3574,(R u70 Z1099 70)⟩⟩,⟨⟨(R u1 Z382 1),(R u32 Z1393 32),Z2613,Z3866⟩,⟨(R u70 Z664 70),Z1736,(R u117 Z2782 117),Z4150⟩,⟨Z898,Z2025,Z3333,Z898⟩,⟨(R u71 Z1152 71),(R u45 Z2330 45),Z3632,(R u71 Z1152 71)⟩⟩,⟨⟨Z453,(R (R (R u29 Z1450 29) u30 30) u61 61),Z2653,Z4024⟩,⟨(R u71 Z729 71),Z1783,(R u117 Z2844 117),(R u71 Z729 71)⟩,⟨Z942,(R u57 Z2080 57),Z3412,Z942⟩,⟨(R (R Z1215 u72 72) u96 96),(R u45 Z2383 45),Z3712,(R (R Z1215 u72 72) u96 96)⟩⟩,⟨⟨Z503,(R u32 Z1595 32),Z2675,Z4055⟩,⟨Z792,Z1849,(R u57 Z2927 57),Z792⟩,⟨Z1000,(R (R Z2193 u44 44) u59 59),Z3508,Z1000⟩,⟨Z1309,Z2467,Z3763,Z1309⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u32 Z1380 32),(R Z2565 u58 58),Z3835⟩,⟨Z574,Z1705,Z2698,Z4117⟩,⟨Z873,(R u7 Z1976 7),Z3307,Z873⟩,⟨Z1105,Z2264,Z3589,Z1105⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1404,Z2639,Z3875⟩,⟨(R u70 Z673 70),Z1748,Z2791,(R (R Z4157 u63 63) u127 127)⟩,⟨Z916,Z2049,Z3341,Z916⟩,⟨Z1158,(R u62 (R u45 Z2337 45) 62),Z3653,Z1158⟩⟩,⟨⟨Z460,(R (R (R Z1529 u93 93) u96 96) u126 126),Z2657,(R (R Z4031 u63 63) u127 127)⟩,⟨Z739,(R Z1794 u67 67),Z2869,Z739⟩,⟨Z951,(R (R Z2138 u44 44) u58 58),Z3430,Z951⟩,⟨(R u57 Z1226 57),Z2389,Z3718,(R u57 Z1226 57)⟩⟩,⟨⟨Z510,Z1640,Z2679,Z4066⟩,⟨(R u1 Z802 1),(R u45 Z1863 45),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u1 Z802 1)⟩,⟨Z1004,(R (R Z2217 u105 105) u123 123),Z3514,Z1004⟩,⟨(R (R Z1320 u89 89) u122 122),Z2477,Z3778,(R (R Z1320 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1384,Z2583,Z3854⟩,⟨Z579,(R Z1716 u2 2),Z2753,Z4128⟩,⟨Z880,(R u71 Z1997 71),Z3317,Z880⟩,⟨(R u7 Z1127 7),Z2268,Z3614,(R u7 Z1127 7)⟩⟩,⟨⟨Z431,Z1411,(R (R Z2644 u113 113) u123 123),Z3879⟩,⟨(R u70 Z679 70),Z1760,Z2812,(R u70 Z679 70)⟩,⟨Z925,(R Z2060 u72 72),Z3376,Z925⟩,⟨(R u32 Z1174 32),(R u62 Z2346 62),Z3660,(R u32 Z1174 32)⟩⟩,⟨⟨(R Z469 u66 66),(R u32 (R u29 Z1535 29) 32),Z2661,Z4041⟩,⟨(R u32 Z751 32),Z1803,Z2887,(R u32 Z751 32)⟩,⟨Z975,Z2161,Z3436,Z975⟩,⟨(R u57 (R u29 Z1234 29) 57),Z2415,Z3724,(R u57 (R u29 Z1234 29) 57)⟩⟩,⟨⟨Z519,(R u1 Z1650 1),Z2683,Z4073⟩,⟨(R (R Z840 u89 89) u113 113),(R u6 Z1918 6),Z3096,(R (R Z840 u89 89) u113 113)⟩,⟨(R (R Z1051 u69 69) u93 93),Z2250,Z3545,(R (R Z1051 u69 69) u93 93)⟩,⟨(R Z1345 u59 59),Z2485,Z3786,(R Z1345 u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2442162 ok2442162)
