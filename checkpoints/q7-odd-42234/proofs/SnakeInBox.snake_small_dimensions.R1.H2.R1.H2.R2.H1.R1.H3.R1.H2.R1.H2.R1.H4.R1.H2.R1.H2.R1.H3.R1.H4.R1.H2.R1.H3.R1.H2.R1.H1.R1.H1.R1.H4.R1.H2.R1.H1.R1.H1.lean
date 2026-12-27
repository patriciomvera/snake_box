import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2465809 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (lf 106114751766697) (lf 13758980293) (lf 130307497435301)) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717107974313) (lf 12544200349672429617172) (lf 7449976913)) (node (node (lf 50029859676187) (lf 14228267092) (lf 50029859676187) (lf 50029859676187)) (lf 35738356211743) (lf 122610245001371) (lf 14020088513050138345532)) (node (node (lf 123708011454623) (lf 15033909344) (lf 123708011454623) (lf 123708011454623)) (lf 15235375299) (lf 15101321375) (lf 3244301))) (node (node (node (lf 145138219352073) (lf 3391835) (lf 145138219352073) (lf 145138219352073)) (lf 169328817643540) (lf 6375989323) (lf 8121032807)) (node (node (lf 117110136348821) (lf 3506559) (lf 117110136348821) (lf 117110136348821)) (lf 136902151184553) (lf 14967005335) (lf 2056403)) (node (node (lf 4093911069) (lf 98966247473176) (lf 4093911069) (lf 4093911069)) (lf 105015911309487) (lf 68725718605853) (lf 1153060608667254972)) (node (node (lf 1026919682362613892) (lf 125358553464916) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 8412670172895966150788) (lf 53332690018337) (lf 3473689))) (node (node (node (lf 918828892453732484) (lf 3424613) (lf 918828892453732484) (lf 918828892453732484)) (lf 11437512784544570728470) (lf 1712209) (lf 1024109)) (node (node (lf 12282159251) (lf 16644087928) (lf 12282159251) (lf 12282159251)) (lf 1126004373065261210) (lf 16711885013) (lf 1693419988264353848)) (node (node (lf 1302559) (lf 116559507521576) (lf 1302559) (lf 1302559)) (lf 35738356260897) (lf 121510733455517) (lf 1153061709118423230)) (node (node (lf 128105521160359) (lf 15301656676) (lf 128105521160359) (lf 128105521160359)) (lf 15638143173) (lf 141302345490649) (lf 3424565))) (node (node (node (lf 139273) (lf 3441009) (lf 139273) (lf 139273)) (lf 35737953558553) (lf 1728707) (lf 909415)) (node (node (lf 101715631349911) (lf 16644104312) (lf 101715631349911) (lf 101715631349911)) (lf 103916399665309) (lf 136904298930329) (lf 1040507)) (node (node (lf 12819095703) (lf 136351522422836) (lf 12819095703) (lf 12819095703)) (lf 141300197728433) (lf 1826911) (lf 1157564759124213952)) (node (lf 12684992677) (lf 981897982156300482) (lf 15369789635) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (lf 12282405043) (lf 14832771277) (lf 1062975421309026468)) (node (node (lf 46732801155093) (lf 3375485) (lf 46732801155093) (lf 46732801155093)) (lf 106115288719513) (lf 119311307415701) (lf 7047094321)) (node (node (lf 120407194820755) (lf 15033573472) (lf 120407194820755) (lf 120407194820755)) (lf 1432179870104207390) (lf 9224371956933029675162) (lf 141304224768221)) (node (node (lf 123708011454617) (lf 16912957564) (lf 123708011454617) (lf 123708011454617)) (lf 178126521466949) (lf 17114587355) (lf 3162383))) (node (node (node (lf 630801) (lf 3342685) (lf 630801) (lf 630801)) (lf 101716973625493) (lf 7449862223) (lf 7047258153)) (node (node (lf 7822230220957683957892) (lf 1187973) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 9150449853405433594024) (lf 122060287918230) (lf 1728691)) (node (node (lf 6241624093) (lf 116558433779736) (lf 6241624093) (lf 6241624093)) (lf 140200551866527) (lf 68725987057741) (lf 14093884496544902529118)) (node (node (lf 95668787273862) (lf 139652204838996) (lf 95668787273862) (lf 95668787273862)) (lf 1630403) (lf 53332555735073) (lf 3195163))) (node (node (node (lf 148439304486928) (lf 3359079) (lf 148439304486928) (lf 148439304486928)) (lf 105015642742935) (lf 14027448525) (lf 8389501005)) (node (node (lf 18143619768341) (lf 1187975) (lf 18143619768341) (lf 18143619768341)) (lf 35738221977629) (lf 15101272217) (lf 141303956185273)) (node (node (lf 4228112411) (lf 11275124776) (lf 4228112411) (lf 4228112411)) (lf 11806208975238511067168) (lf 139103322218709) (lf 141304359002337)) (node (node (lf 128104447385737) (lf 16643981414) (lf 128104447385737) (lf 128104447385737)) (lf 1044949476048404616) (lf 141302345490593) (lf 3359031))) (node (node (node (lf 1187977) (lf 3539313) (lf 1187977) (lf 1187977)) (lf 66524279136281) (lf 1744981) (lf 7449927759)) (node (node (lf 88520954912905) (lf 10201735192) (lf 88520954912905) (lf 88520954912905)) (lf 106115557138605) (lf 52233044189259) (lf 16980599003)) (node (node (lf 35736342749209) (lf 105565330604086) (lf 35736342749209) (lf 35736342749209)) (lf 9445602264933595545776) (lf 69825498701903) (lf 3350935)) (node (lf 11879702695) (lf 119860593516738) (lf 195720318353509) (lf 3473729)))) (node (node (node (node (lf 1351813) (lf 3375445) (lf 1351813) (lf 1351813)) (lf 12282388627) (lf 15906611405) (lf 1612349146718330950)) (node (node (lf 86321931657363) (lf 3473789) (lf 86321931657363) (lf 86321931657363)) (lf 136901614297241) (lf 990910679573217428) (lf 1657385143260282928)) (node (node (lf 981871590655615122) (lf 1187942) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115691405487) (lf 1810525) (lf 141304224653501)) (node (node (lf 8265006124671624741008) (lf 123158187999296) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 15369543875) (lf 17114587343) (lf 3293455))) (node (node (node (lf 1417361) (lf 3375457) (lf 1417361) (lf 1417361)) (lf 846777897163571348) (lf 16040730831) (lf 136904835899561)) (node (node (lf 152834129723415) (lf 12214902838) (lf 152834129723415) (lf 152834129723415)) (lf 9150449853405299277976) (lf 1777753) (lf 8121147447)) (node (node (lf 14832345243) (lf 10201382936) (lf 14832345243) (lf 14832345243)) (lf 9371810785588751548590) (lf 105180088500219139439820828) (lf 14093884494345342271550)) (node (node (lf 1333122668064800809) (lf 136354072559706) (lf 1333122668064800809) (lf 1333122668064800809)) (lf 15637995717) (lf 12986944728738600452128) (lf 3408169))) (node (node (node (lf 1302663) (lf 3539303) (lf 1302663) (lf 1302663)) (lf 855785096552431766) (lf 1008921229322190992) (lf 139104127590605)) (node (node (lf 48930482233353) (lf 12214919222) (lf 48930482233353) (lf 48930482233353)) (lf 1423172670715232284) (lf 15101272277) (lf 140754200363192)) (node (node (lf 6375858207) (lf 100067638165556) (lf 6375858207) (lf 6375858207)) (lf 106115691389089) (lf 139103053717709) (lf 141304358772929)) (node (node (lf 8560118009301034123428) (lf 139654620758136) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1663051) (lf 123709890896033) (lf 3522871))) (node (node (node (lf 10134659219) (lf 3473779) (lf 10134659219) (lf 10134659219)) (lf 31339638497305) (lf 51132995624981) (lf 8523735119)) (node (node (lf 119309428007061) (lf 12080783412) (lf 119309428007061) (lf 119309428007061)) (lf 139101174472861) (lf 104576584825608357357961242) (lf 16846119099)) (node (node (lf 53328528777241) (lf 125356540198966) (lf 53328528777241) (lf 53328528777241)) (lf 9445602263833815416992) (lf 12913153249393756454942) (lf 3514795)) (node (lf 16040452263) (lf 7315497035) (lf 128108474425541) (lf 3178821)))) (node (node (node (node (lf 1368199) (lf 3490133) (lf 1368199) (lf 1368199)) (lf 1387141674337476628) (lf 5436465223) (lf 1908841)) (node (node (lf 117110136283283) (lf 3383707) (lf 117110136283283) (lf 117110136283283)) (lf 101716973658265) (lf 14564352199) (lf 974931)) (node (node (lf 2214830107) (lf 16912621692) (lf 2214830107) (lf 2214830107)) (lf 106115691372703) (lf 51133398294605) (lf 1153060609606910140)) (node (node (lf 125906229469349) (lf 138551351017536) (lf 125906229469349) (lf 125906229469349)) (lf 14295867589) (lf 53332690051161) (lf 3227927))) (node (node (node (lf 1679493) (lf 3514795) (lf 1679493) (lf 1679493)) (lf 1499191) (lf 14966972615) (lf 7449976907)) (node (node (lf 100615985504407) (lf 14630821978) (lf 100615985504407) (lf 100615985504407)) (lf 105015911276699) (lf 66526963769369) (lf 2039929)) (node (node (lf 12684861589) (lf 98967321215016) (lf 12684861589) (lf 12684861589)) (lf 9371806279240076607646) (lf 139103322218715) (lf 141304358887615)) (node (node (lf 97318121824421) (lf 15033221216) (lf 97318121824421) (lf 97318121824421)) (lf 15638143175) (lf 123710025212113) (lf 3211569))) (node (node (node (lf 1695903) (lf 3457387) (lf 1695903) (lf 1695903)) (lf 31339772813353) (lf 14698586323) (lf 130307430383788)) (node (node (lf 88520954929301) (lf 14630838362) (lf 88520954929301) (lf 88520954929301)) (lf 106115557187757) (lf 14564368537) (lf 2056315)) (node (node (lf 14966595743) (lf 119858847760436) (lf 14966595743) (lf 14966595743)) (lf 141300197744801) (lf 9298167940976811344028) (lf 141303956119745)) (node (lf 8560118009301034107016) (lf 113813212455107) (lf 9445746397716005191840) (lf 3162431))) (node (node (node (lf 10403111059) (lf 3408249) (lf 10403111059) (lf 10403111059)) (lf 66524816023593) (lf 12544200349672429731908) (lf 16040706222)) (node (node (lf 7969822186296669536392) (lf 1523857) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9298023808194401632412) (lf 122610379350171) (lf 68726792364093)) (node (node (lf 87046200935750735069642768) (lf 139650191573046) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 15235326147) (lf 140202833862875) (lf 3211529)) (node (lf 4362477609) (lf 6241755205) (lf 125909316706469) (lf 3162439))))) (node (node (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (lf 797232803100295312) (lf 14832738507) (lf 1062977070778040516)) (node (node (lf 1220629) (lf 3539321) (lf 1220629) (lf 1220629)) (lf 101717107974297) (lf 119311307530437) (lf 7449747505)) (node (node (lf 155033153011739) (lf 14630469649) (lf 155033153011739) (lf 155033153011739)) (lf 69823350956087) (lf 138003676356763) (lf 14020088513050138345532)) (node (node (lf 106113677893785) (lf 15302344804) (lf 106113677893785) (lf 106113677893785)) (lf 8338874188302428700867) (lf 140202833862863) (lf 3260685))) (node (node (node (lf 11342651529) (lf 3440987) (lf 11342651529) (lf 11342651529)) (lf 1387141674337476628) (lf 7449731147) (lf 7047274537)) (node (node (lf 6641530511650192507012) (lf 3539327) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136902151184537) (lf 14966907031) (lf 2056371)) (node (node (lf 6241394717) (lf 100065759117336) (lf 6241394717) (lf 6241394717)) (lf 105015911309471) (lf 53332555767885) (lf 2089087)) (node (node (lf 1026919682631049348) (lf 14227914836) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1630279) (lf 53332689952801) (lf 3490073))) (node (node (node (lf 253969) (lf 3457381) (lf 253969) (lf 253969)) (lf 101717107957911) (lf 6510223439) (lf 893005)) (node (node (lf 12282224791) (lf 16912523388) (lf 12282224791) (lf 12282224791)) (lf 1126003273486450842) (lf 14564368537) (lf 13872496543862660726840)) (node (node (lf 2214846491) (lf 119858042454056) (lf 2214846491) (lf 2214846491)) (lf 35738356162593) (lf 139103053766861) (lf 1153061708313116862)) (node (node (lf 128104984289445) (lf 136354743648356) (lf 128104984289445) (lf 128104984289445)) (lf 15637979273) (lf 123710025179297) (lf 3473717))) (node (node (node (lf 270353) (lf 3457393) (lf 270353) (lf 270353)) (lf 66524816023607) (lf 1728659) (lf 1040495)) (node (node (lf 119307817394327) (lf 16912539772) (lf 119307817394327) (lf 119307817394327)) (lf 139100906021045) (lf 16711884953) (lf 8523833435)) (node (node (lf 14966579351) (lf 138550545711156) (lf 14966579351) (lf 14966579351)) (lf 141300197728417) (lf 53332690034767) (lf 1157564758855778496)) (node (lf 15906218149) (lf 113263389532354) (lf 15302680770) (lf 3375425)))) (node (node (node (node (lf 106662426886276) (lf 3211601) (lf 106662426886276) (lf 106662426886276)) (lf 12550840499) (lf 15906513101) (lf 1062977070777794724)) (node (node (lf 46732801187861) (lf 3391869) (lf 46732801187861) (lf 46732801187861)) (lf 136902151184567) (lf 121510330671253) (lf 1657385143260479568)) (node (node (lf 120409073901723) (lf 15301640209) (lf 120409073901723) (lf 120409073901723)) (lf 1432213955031851038) (lf 9224371956933029609626) (lf 139105067180253)) (node (node (lf 7084274890716363292816) (lf 17047175294) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 178127595208773) (lf 14967070879) (lf 3211535))) (node (node (node (lf 630813) (lf 3277151) (lf 630813) (lf 630813)) (lf 103915996881045) (lf 14027448523) (lf 66527500738601)) (node (node (lf 7822230220957885309060) (lf 10201636888) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 9150449853405433594008) (lf 118761350283414) (lf 137454121795762)) (node (node (lf 10805813403) (lf 119856968712216) (lf 10805813403) (lf 10805813403)) (lf 140200551833775) (lf 68725987057693) (lf 14093884496544902529086)) (node (node (lf 100066833784966) (lf 123159932829786) (lf 100066833784966) (lf 100066833784966)) (lf 1695943) (lf 53332287299617) (lf 3211553))) (node (node (node (lf 1302673) (lf 3408231) (lf 1302673) (lf 1302673)) (lf 855785096552530086) (lf 123709085573325) (lf 8389501029)) (node (node (lf 13745439023113) (lf 10201653272) (lf 13745439023113) (lf 13745439023113)) (lf 68723839311925) (lf 2040025) (lf 141303956054201)) (node (node (lf 6375596059) (lf 136350717116456) (lf 6375596059) (lf 6375596059)) (lf 11806208974138999439392) (lf 123709890928797) (lf 141304359002305)) (node (node (lf 128105521225897) (lf 16912449638) (lf 128105521225897) (lf 128105521225897)) (lf 1044953874094915720) (lf 141302345474265) (lf 3408183))) (node (node (node (lf 1319057) (lf 3359091) (lf 1319057) (lf 1319057)) (lf 35737953542185) (lf 48933972369477) (lf 8523735119)) (node (node (lf 101715631349909) (lf 11274616849) (lf 101715631349909) (lf 101715631349909)) (lf 106115557138589) (lf 51133398278219) (lf 16980598971)) (node (node (lf 53328528793625) (lf 116560447045686) (lf 53328528793625) (lf 53328528793625)) (lf 9445602264933595545760) (lf 69825498701855) (lf 3416479)) (node (lf 12819243183) (lf 1679437) (lf 1603340847951945796) (lf 3506497)))) (node (node (node (node (lf 1613957) (lf 3391829) (lf 1613957) (lf 1613957)) (lf 12550824083) (lf 8707854109071898132676) (lf 1612353544764842054)) (node (node (lf 99516071190675) (lf 3506557) (lf 99516071190675) (lf 99516071190675)) (lf 106115288703145) (lf 972894631594852500) (lf 1657385142991847472)) (node (node (lf 981886983952629915) (lf 16643981329) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115691405471) (lf 53332555817045) (lf 141304224522429)) (node (node (lf 8265006124671490523280) (lf 125357211287616) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 117111747289283) (lf 17114587295) (lf 3326223))) (node (node (node (lf 1679505) (lf 3408225) (lf 1679505) (lf 1679505)) (lf 828761849185206420) (lf 13893198023) (lf 15638241449)) (node (node (lf 152835740385303) (lf 1523845) (lf 152835740385303) (lf 152835740385303)) (lf 105016045559987) (lf 66526963769429) (lf 8523800679)) (node (node (lf 10805813397) (lf 136349643374616) (lf 10805813397) (lf 10805813397)) (lf 9371810785588751548574) (lf 105181121531399715726917660) (lf 115457101795695841518534718)) (node (node (lf 1333122668064743432) (lf 138553095848026) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 13356277897) (lf 12986944728738332016672) (lf 3424553))) (node (node (node (lf 1433735) (lf 3359083) (lf 1433735) (lf 1433735)) (lf 855784546461073558) (lf 1728595) (lf 139104127590573)) (node (node (lf 84628054252200188107210772) (lf 1523847) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1423205656265465884) (lf 136904298930389) (lf 140754200232120)) (node (node (lf 10805829787) (lf 12483723316) (lf 10805829787) (lf 10805829787)) (lf 141300197744825) (lf 139103053717661) (lf 141304224751841)) (node (node (lf 8560081976655523119240) (lf 139654889193596) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6107537483) (lf 141302345441441) (lf 3178813))) (node (node (node (lf 10403094675) (lf 3506547) (lf 10403094675) (lf 10403094675)) (lf 66524279119913) (lf 46734814781461) (lf 69826438291535)) (node (node (lf 6789122479188201341064) (lf 12214255633) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139100905971885) (lf 104576584816600607743361050) (lf 1144052860663316666)) (node (node (lf 53330676293661) (lf 12214648886) (lf 53330676293661) (lf 53330676293661)) (lf 13356277955) (lf 12913288357382577569822) (lf 3547567)) (node (lf 16040583343) (lf 5436448837) (lf 128108474425509) (lf 3195205)))) (node (node (node (node (lf 1630343) (lf 3539285) (lf 1630343) (lf 1630343)) (lf 169328817668149) (lf 6376005711) (lf 7047274597)) (node (node (lf 99516339658901) (lf 3408255) (lf 99516339658901) (lf 99516339658901)) (lf 136901614280873) (lf 14967054487) (lf 1007699)) (node (node (lf 1946378261) (lf 17046683665) (lf 1946378261) (lf 1946378261)) (lf 140200686117047) (lf 68725718605909) (lf 1153060609606779068)) (node (node (lf 125906229502117) (lf 139650862661696) (lf 125906229502117) (lf 125906229502117)) (lf 15369609413) (lf 53332690051153) (lf 3375385))) (node (node (node (lf 1417373) (lf 3539297) (lf 1417373) (lf 1417373)) (lf 1396180759832100919) (lf 16040714439) (lf 1630370142700273738)) (node (node (lf 10671562903) (lf 15033475168) (lf 10671562903) (lf 10671562903)) (lf 855787295844221082) (lf 1549291054346960920) (lf 66527500640313)) (node (node (lf 14832345237) (lf 100066832859176) (lf 14832345237) (lf 14832345237)) (lf 1581121) (lf 123709890977949) (lf 141304358756543)) (node (node (lf 92919941079177) (lf 136354475212896) (lf 92919941079177) (lf 92919941079177)) (lf 14564253833) (lf 141302345490653) (lf 3309873))) (node (node (node (lf 1695919) (lf 3285391) (lf 1695919) (lf 1695919)) (lf 31339772813337) (lf 14295916739) (lf 138554371571884)) (node (node (lf 84122774184073) (lf 15033491552) (lf 84122774184073) (lf 84122774184073)) (lf 106115557187741) (lf 136903762026649) (lf 8523849851)) (node (node (lf 10671579287) (lf 123157382692916) (lf 10671579287) (lf 10671579287)) (lf 106115557171361) (lf 9298167940976811278492) (lf 1157564759124410592)) (node (lf 11879686309) (lf 120410416455883) (lf 9445746397716005126304) (lf 3211583))) (node (node (node (lf 12013723795) (lf 3424633) (lf 12013723795) (lf 12013723795)) (lf 66524816023577) (lf 12544200349672429731860) (lf 139654017433774)) (node (node (lf 7969822190145161576584) (lf 12885426193) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9298010295745849426076) (lf 121510733439179) (lf 1711436586065690716)) (node (node (lf 87046201075363972919820304) (lf 12886425664) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 13624729795) (lf 123710025195679) (lf 3227913)) (node (lf 1369129474381381648) (lf 7315497029) (lf 130307766132933) (lf 3211591))))) (node (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (lf 864788446912544912) (lf 15906480331) (lf 1062977070778040484)) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (lf 136901614297269) (lf 121510599237829) (lf 7315726417)) (node (node (lf 102814874558611) (lf 14630920282) (lf 102814874558611) (lf 102814874558611)) (lf 69823350956063) (lf 9224371956933029675210) (lf 1711436585126035516)) (node (node (lf 123705863938201) (lf 1523814) (lf 123705863938201) (lf 123705863938201)) (lf 1613893) (lf 140202833862815) (lf 3293453))) (node (node (node (lf 6198790635083801870468) (lf 3490139) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 103916265447603) (lf 6375989319) (lf 66527500754985)) (node (node (lf 7822122132367603810436) (lf 1106053) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136901614182553) (lf 122060287918278) (lf 1859795)) (node (node (lf 4093878293) (lf 12483493912) (lf 4093878293) (lf 4093878293)) (lf 140200551866551) (lf 68725987057749) (lf 69827243663455)) (node (node (lf 100617059377319) (lf 136353669906516) (lf 100617059377319) (lf 100617059377319)) (lf 21878128711) (lf 53332555800657) (lf 3522841))) (node (node (node (lf 647185) (lf 3506533) (lf 647185) (lf 647185)) (lf 105015777091735) (lf 6510223437) (lf 8389501029)) (node (node (lf 6715326495144419672198) (lf 17046741118) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1126004372998078618) (lf 1843417) (lf 1693419987324829752)) (node (node (lf 4228128799) (lf 123156577386536) (lf 4228128799) (lf 4228128799)) (lf 11806208975238779568176) (lf 139103053766813) (lf 1148555359906676926)) (node (node (lf 101716168319113) (lf 138553766936676) (lf 101716168319113) (lf 101716168319113)) (lf 1044953874766020804) (lf 141302345490641) (lf 3506485))) (node (node (node (lf 401425) (lf 3482023) (lf 401425) (lf 401425)) (lf 31339772715033) (lf 14698569923) (lf 909391)) (node (node (lf 119307280507017) (lf 17046757502) (lf 119307280507017) (lf 119307280507017)) (lf 139100906021037) (lf 1794139) (lf 1007707)) (node (node (lf 14966841503) (lf 139650057355316) (lf 14966841503) (lf 14966841503)) (lf 141300197695649) (lf 69825498701915) (lf 1157563659344150720)) (node (lf 15906349229) (lf 119860593524939) (lf 1876069) (lf 3408193)))) (node (node (node (node (lf 1122437) (lf 3244369) (lf 1122437) (lf 1122437)) (lf 12148170899) (lf 14832738501) (lf 13208400242012188368966)) (node (node (lf 1243022086335823893) (lf 3416479) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 101717107875993) (lf 990910679573217476) (lf 1657385143260479536)) (node (node (lf 120409073868947) (lf 15302008932) (lf 120409073868947) (lf 120409073868947)) (lf 1432213954964668446) (lf 9224362949183415074970) (lf 139105067049149)) (node (node (lf 8264866511433774596240) (lf 116561118134336) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 13758931139) (lf 140202699612367) (lf 3244303))) (node (node (node (lf 147339658625040) (lf 3318163) (lf 147339658625040) (lf 147339658625040)) (lf 6936804533563976614036) (lf 14027448519) (lf 8121032745)) (node (node (lf 1237015) (lf 11275378728) (lf 1237015) (lf 1237015)) (lf 9150418326558640242840) (lf 122060287819926) (lf 8523817079)) (node (node (lf 10537361557) (lf 123155503644696) (lf 10537361557) (lf 10537361557)) (lf 140200551833759) (lf 68725718556749) (lf 14093884496544902398014)) (node (node (lf 100067236438150) (lf 125358956118106) (lf 100067236438150) (lf 100067236438150)) (lf 13893165251) (lf 12986944728738600517712) (lf 3277089))) (node (node (node (lf 1433745) (lf 3424615) (lf 1433745) (lf 1433745)) (lf 855785096552530070) (lf 15101206735) (lf 7315693645)) (node (node (lf 48929945346057) (lf 11275395112) (lf 48929945346057) (lf 48929945346057)) (lf 68723839311901) (lf 1777817) (lf 136904835801273)) (node (node (lf 4228112407) (lf 138549740404776) (lf 4228112407) (lf 4228112407)) (lf 106115691421881) (lf 139103322218701) (lf 141304358969569)) (node (node (lf 128105521160329) (lf 17046683750) (lf 128105521160329) (lf 128105521160329)) (lf 1044953874766020744) (lf 123709890961569) (lf 3424567))) (node (node (node (lf 1450129) (lf 3391859) (lf 1450129) (lf 1450129)) (lf 35737953542169) (lf 48933972369429) (lf 8523735143)) (node (node (lf 119307817394325) (lf 11275477032) (lf 119307817394325) (lf 119307817394325)) (lf 139101174472885) (lf 52232909905995) (lf 17114816731)) (node (node (lf 53330676293663) (lf 119858981978166) (lf 53330676293663) (lf 53330676293663)) (lf 9445602264933595480224) (lf 69825364451407) (lf 3449251)) (node (lf 16040468655) (lf 5167996997) (lf 195720049893444) (lf 3522881)))) (node (node (node (node (lf 1122439) (lf 3424597) (lf 1122439) (lf 1122439)) (lf 837769598330101906) (lf 1695823) (lf 13208400242012188368966)) (node (node (lf 117108257235091) (lf 3539325) (lf 117108257235091) (lf 117108257235091)) (lf 106115288703129) (lf 990909030104334484) (lf 1657384043480219696)) (node (node (lf 981886983952621714) (lf 16644186232) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200686117051) (lf 53332555817037) (lf 139104127525053)) (node (node (lf 99517413531813) (lf 12885737536) (lf 99517413531813) (lf 99517413531813)) (lf 125907840311491) (lf 9371954918371161129118) (lf 3227925))) (node (node (node (lf 1286277) (lf 3440993) (lf 1286277) (lf 1286277)) (lf 846776247694688404) (lf 14966972619) (lf 16712016041)) (node (node (lf 100615582834835) (lf 12885991488) (lf 100615582834835) (lf 100615582834835)) (lf 105016045559963) (lf 53332287332377) (lf 8523800631)) (node (node (lf 12684894365) (lf 138548666662936) (lf 12684894365) (lf 12684894365)) (lf 9371810785588751483038) (lf 123709890978005) (lf 141304358985951)) (node (node (lf 10920940896786848227336) (lf 139652607492186) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 15638077639) (lf 12986944727638820388896) (lf 3457321))) (node (node (node (lf 1695879) (lf 3391851) (lf 1695879) (lf 1695879)) (lf 1515577) (lf 6107603027) (lf 138554371768524)) (node (node (lf 84628054252200188107210760) (lf 12886007872) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1423205656064065564) (lf 123709622493337) (lf 136904768684216)) (node (node (lf 10805829783) (lf 105565196386356) (lf 10805829783) (lf 10805829783)) (lf 106115691323553) (lf 9298167940976811344076) (lf 141304224751809)) (node (lf 8560118005452542083208) (lf 6107553867) (lf 9445746397716005191888) (lf 3195197))) (node (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (lf 66524279119897) (lf 51133264076821) (lf 17047609550)) (node (node (lf 7969714099905612644488) (lf 12215001142) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100905971869) (lf 122610379350227) (lf 2072701)) (node (node (lf 53330676293657) (lf 136351656640566) (lf 53330676293657) (lf 53330676293657)) (lf 13624713411) (lf 15101321435) (lf 3383707)) (node (lf 1071961176731410598) (lf 6241787981) (lf 130307497681093) (lf 3227973)))) (node (node (node (node (lf 1122313) (lf 3342681) (lf 1122313) (lf 1122313)) (lf 1387141674337476628) (lf 7449747535) (lf 66527500755045)) (node (node (lf 117108525703317) (lf 3441023) (lf 117108525703317) (lf 117108525703317)) (lf 136901614280857) (lf 14564253847) (lf 203417839386706)) (node (node (lf 4093878299) (lf 17046839422) (lf 4093878299) (lf 4093878299)) (lf 140200686117039) (lf 51133398294557) (lf 9445872513899808129212)) (node (node (lf 810742502202318980) (lf 119860995244116) (lf 810742502202318980) (lf 810742502202318980)) (lf 15369674949) (lf 53332690051105) (lf 3408153))) (node (node (node (lf 1679517) (lf 3375461) (lf 1679517) (lf 1679517)) (lf 11437512784544570728470) (lf 16040845519) (lf 1941613)) (node (node (lf 12282175639) (lf 15301910628) (lf 12282175639) (lf 12282175639)) (lf 1126004373065261234) (lf 15101272277) (lf 1693419988264484952)) (node (node (lf 14832607389) (lf 12483625000) (lf 14832607389) (lf 14832607389)) (lf 35738356260921) (lf 121510733455565) (lf 1153061709118554334)) (node (node (lf 128104447402149) (lf 138553498501216) (lf 128104447402149) (lf 128104447402149)) (lf 15637995657) (lf 123710025212065) (lf 3375413))) (node (node (node (lf 927837191354318982) (lf 3375473) (lf 927837191354318982) (lf 927837191354318982)) (lf 66524279136309) (lf 14295916691) (lf 1135037413527748780)) (node (node (lf 101715094462613) (lf 15301927012) (lf 101715094462613) (lf 101715094462613)) (lf 139101174472891) (lf 16711950553) (lf 1024123)) (node (node (lf 12819095707) (lf 125356405981236) (lf 12819095707) (lf 12819095707)) (lf 141300197728441) (lf 9298154428528259072156) (lf 1157564759124410560)) (node (lf 12685025453) (lf 120410282221763) (lf 9445746397715736690848) (lf 3277119))) (node (node (node (lf 12013756563) (lf 3449251) (lf 12013756563) (lf 12013756563)) (lf 66524279021593) (lf 12544182333624451366932) (lf 139654017433774)) (node (node (lf 7969822190145161560200) (lf 12886089792) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9298023808193998979228) (lf 121510733439131) (lf 1711436586065690684)) (node (node (lf 106113677910169) (lf 14228602964) (lf 106113677910169) (lf 106113677910169)) (lf 15235342531) (lf 15101321423) (lf 3178765)) (node (lf 106114751783085) (lf 7315628109) (lf 130307766132901) (lf 3227975))))) (node (node (node (node (node (lf 1597575) (lf 3342667) (lf 1597575) (lf 1597575)) (lf 864788446912512144) (lf 14027432133) (lf 1044961022799544484)) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (lf 106115288719529) (lf 121510599237781) (lf 7315726385)) (node (node (lf 120409073885339) (lf 15033171985) (lf 120409073885339) (lf 120409073885339)) (lf 69823216672799) (lf 8191345281055680184474) (lf 141304224768237)) (node (node (lf 123708011454621) (lf 16644522104) (lf 123708011454621) (lf 123708011454621)) (lf 55531042086981) (lf 14967070927) (lf 3326221))) (node (node (node (lf 237585) (lf 3277149) (lf 237585) (lf 237585)) (lf 103916265447573) (lf 7449731143) (lf 8121032805)) (node (node (lf 7822230218758660702340) (lf 1089553) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 7084382990303170461848) (lf 999917878626533526) (lf 1859763)) (node (node (lf 6241361941) (lf 105563317338136) (lf 6241361941) (lf 6241361941)) (lf 140200551866543) (lf 53332555767837) (lf 69826438225983)) (node (node (lf 819750800968704134) (lf 138552693194836) (lf 819750800968704134) (lf 819750800968704134)) (lf 13893165251) (lf 53332555800609) (lf 3162395))) (node (node (node (lf 647199) (lf 3539301) (lf 647199) (lf 647199)) (lf 105015642841239) (lf 12396644407632502292496) (lf 7315693645)) (node (node (lf 1253401) (lf 1105937) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 16711950553) (lf 141303956185305)) (node (node (lf 6375612447) (lf 125355600674856) (lf 6375612447) (lf 6375612447)) (lf 11806208975238779568160) (lf 123709890928845) (lf 141304359002361)) (node (node (lf 128105521160357) (lf 139653278580836) (lf 128105521160357) (lf 128105521160357)) (lf 972891882010476680) (lf 123710025113761) (lf 3522869))) (node (node (node (lf 663569) (lf 3506545) (lf 663569) (lf 663569)) (lf 66524279136297) (lf 14698569875) (lf 8523735143)) (node (node (lf 119309428007063) (lf 10200743953) (lf 119309428007063) (lf 119309428007063)) (lf 139100906021021) (lf 52233044189267) (lf 17114833147)) (node (node (lf 1318945) (lf 12483739702) (lf 1318945) (lf 1318945)) (lf 7121298999747529801888) (lf 53332690034719) (lf 3219847)) (node (lf 1062952877965025444) (lf 119860459299010) (lf 1603340847951945796) (lf 3440961)))) (node (node (node (node (lf 1220741) (lf 3342673) (lf 1220741) (lf 1220741)) (lf 12550856883) (lf 15906480325) (lf 1612353545167503463)) (node (node (lf 1243039680132513813) (lf 3441021) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 136901614297257) (lf 8117540287063797563540) (lf 13577299093589848621104)) (node (node (lf 837756402579759250) (lf 835601) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115691405495) (lf 9224371956382669815962) (lf 141304224653533)) (node (node (lf 8265006124671624773776) (lf 119859653066816) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14295802051) (lf 140202699612319) (lf 3260687))) (node (node (node (lf 1286289) (lf 3342687) (lf 1286289) (lf 1286289)) (lf 846777897163571364) (lf 14966989007) (lf 16712016101)) (node (node (lf 30238650343447) (lf 12080685108) (lf 30238650343447) (lf 30238650343447)) (lf 9150449853405433495704) (lf 122059885166742) (lf 8121147495)) (node (node (lf 12684861595) (lf 125354526933016) (lf 12684861595) (lf 12684861595)) (lf 7084410014100092207262) (lf 68725718556701) (lf 14093884496544365527102)) (node (node (lf 1384489) (lf 14630568026) (lf 1384489) (lf 1384489)) (lf 14027382981) (lf 12986944728738600517664) (lf 3375401))) (node (node (node (lf 1695889) (lf 3457383) (lf 1695889) (lf 1695889)) (lf 828762948696850582) (lf 15101206733) (lf 8389501005)) (node (node (lf 48929945329673) (lf 12080701492) (lf 48929945329673) (lf 48929945329673)) (lf 68723570810909) (lf 16711884953) (lf 140754200363224)) (node (node (lf 6375596055) (lf 139649252048936) (lf 6375596055) (lf 6375596055)) (lf 141300197744829) (lf 139103322218653) (lf 141304358969537)) (node (node (lf 6789194545579406164104) (lf 138555109113976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1044953874766004360) (lf 141302345474257) (lf 3473719))) (node (node (node (lf 1712273) (lf 3424627) (lf 1712273) (lf 1712273)) (lf 66524816023605) (lf 51132995625029) (lf 7449927759)) (node (node (lf 101715094446217) (lf 12080021521) (lf 101715094446217) (lf 101715094446217)) (lf 139101174472877) (lf 104576584825608357357961290) (lf 17114816699)) (node (node (lf 35736342732825) (lf 123157516910646) (lf 35736342732825) (lf 35736342732825)) (lf 9445602264933327044768) (lf 69825364451359) (lf 3482023)) (node (lf 12819226791) (lf 6241755211) (lf 130307766132963) (lf 3547567)))) (node (node (node (node (lf 1237127) (lf 3473749) (lf 1237127) (lf 1237127)) (lf 1482805) (lf 5436465227) (lf 1612353545167495238)) (node (node (lf 117108525670547) (lf 3359103) (lf 117108525670547) (lf 117108525670547)) (lf 136902151184565) (lf 990910679573102740) (lf 1007735)) (node (node (lf 1286173) (lf 16912449553) (lf 1286173) (lf 1286173)) (lf 106115691372719) (lf 68725987057755) (lf 1153060609606910172)) (node (node (lf 125905692598437) (lf 136352327729216) (lf 125905692598437) (lf 125905692598437)) (lf 125908377182403) (lf 1843297) (lf 3162391))) (node (node (node (lf 1417349) (lf 3490145) (lf 1417349) (lf 1417349)) (lf 846777897163456660) (lf 16040714443) (lf 136355080077480)) (node (node (lf 10268893331) (lf 14228168788) (lf 10268893331) (lf 10268893331)) (lf 103916399648923) (lf 66526426865689) (lf 7986798647)) (node (node (lf 14832378013) (lf 139648178307096) (lf 14832378013) (lf 14832378013)) (lf 9371810785588483047582) (lf 123709890977997) (lf 141304358985919)) (node (node (lf 10920940896786848227336) (lf 125359358771296) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 14027382921) (lf 123710025212121) (lf 3522857))) (node (node (node (lf 1433759) (lf 3441003) (lf 1433759) (lf 1433759)) (lf 35737953558581) (lf 1745107) (lf 138554371768492)) (node (node (lf 84628054252200188107194376) (lf 14228185172) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115557187765) (lf 16711885013) (lf 1153058409375531192)) (node (node (lf 12819112095) (lf 116560312827956) (lf 12819112095) (lf 12819112095)) (lf 141300197744817) (lf 8265136760400524181660) (lf 141304224555201)) (node (lf 8560118009301034123400) (lf 1486237360290627659) (lf 8302034753247350751392) (lf 3277117))) (node (node (node (lf 14161191059) (lf 3375481) (lf 14161191059) (lf 14161191059)) (lf 35737953443865) (lf 48933972254741) (lf 17047609518)) (node (node (lf 7969822190145161576596) (lf 1523729) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 7084401006900703232156) (lf 138003676373211) (lf 68727731888189)) (node (node (lf 87045020344130017658339344) (lf 138550679928886) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 14161584323) (lf 123710025195727) (lf 3178761)) (node (lf 1450033) (lf 7315529805) (lf 130307497681061) (lf 3342661)))) (node (node (node (node (lf 145137145610249) (lf 3359067) (lf 145137145610249) (lf 145137145610249)) (lf 169328549208084) (lf 5302214727) (lf 57731273498665)) (node (node (lf 117110136316053) (lf 3473791) (lf 117110136316053) (lf 117110136316053)) (lf 106115288604825) (lf 14967005383) (lf 2056419)) (node (node (lf 2214830101) (lf 92369177608216) (lf 2214830101) (lf 2214830101)) (lf 140200686117023) (lf 68725718605901) (lf 1139548160517701820)) (node (node (lf 1026915284316102788) (lf 123159530176596) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 125908377247941) (lf 53332690018385) (lf 3424537))) (node (node (node (lf 1679533) (lf 3391845) (lf 1679533) (lf 1679533)) (lf 1396180759429439510) (lf 8781650092566125297862) (lf 893029)) (node (node (lf 10671546515) (lf 1089638) (lf 10671546515) (lf 10671546515)) (lf 9224227824150620029082) (lf 1777877) (lf 1693419988264484920)) (node (node (lf 8117414157133615939732) (lf 105564391079976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356260913) (lf 139103053766869) (lf 1153061709118554302)) (node (node (lf 101716168335497) (lf 139653010145376) (lf 101716168335497) (lf 101716168335497)) (lf 15638077637) (lf 123710025179345) (lf 3391797))) (node (node (node (lf 1187857) (lf 3408241) (lf 1187857) (lf 1187857)) (lf 35737953558569) (lf 1794259) (lf 1957999)) (node (node (lf 88520954929289) (lf 1106022) (lf 88520954929289) (lf 88520954929289)) (lf 103916399665325) (lf 15101272217) (lf 8389615707)) (node (node (lf 14966579355) (lf 12080431156) (lf 14966579355) (lf 14966579355)) (lf 106115557105825) (lf 9298167940976408625308) (lf 9482770506747171569856)) (node (lf 15906250925) (lf 120410416439491) (lf 9445746396616225063072) (lf 3309887))) (node (node (node (lf 14161240211) (lf 3473785) (lf 14161240211) (lf 14161240211)) (lf 106115288719541) (lf 12544200348022960848916) (lf 7449976937)) (node (node (lf 1269787) (lf 14227767313) (lf 1269787) (lf 1269787)) (lf 1564735) (lf 121510733373595) (lf 1711436586065559612)) (node (node (lf 123705863954585) (lf 14631256154) (lf 123705863954585) (lf 123705863954585)) (lf 14161633475) (lf 17114603743) (lf 3195149)) (node (lf 106114751783081) (lf 14027432139) (lf 128108474179749) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p2465809 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x28c65188896965f0e8c3064b2d850a1b4a595cb210fc92ca62b485b3164f10743944b258fa60b4a591c2970da52c8644687be963f13142544b1d8aea12a258dca9f0e552c66446883e8f4720e43d14b178cce1caa58ac66d0c2d2c4e2a3839909192c463e488990fc52c3e3b6887a8f4f22143d34b0d90f621f43f34b0b8c6a2aa2584c6b10d812c1e39684290e552c162c8805c96071bbc15f4b01910e1ea257fc20f05ba0afa57ec3d907052bee335872895f30b8c15f4af7841e093257ac22b0c112bce524861295e329243074aef891a1a8438b4aed873e0102575c209050a09323dac76f0f692ba61c9848c95cf194c0204ae585421b42571c6ff15c321e456fc88d11152b762638adb8eb21b3a56cca9f0f792b5e26086d495ab115c2554ad389961b3a568c6ef062a283a567c6e90a112b3641f860f15971dac4254ac98aca1cb2563c56109512b16104827f04992b0e22b84bd0afe12a2549ca930f692b062c584ae957f116429a85088f8f1dcc3e34abd85de010255dc879157322343df821e956f0824140824e8ee31dc440c4ab58eaa1b4a559c3a309552ac64218865102d2abe10f8aad903220e43e24aab911a204a554c29b0da92a9e51c87c2954b199c3628aa38e562a8643b8a9f9132225a54ec60d153729c443b4a9990f621f44304a978b1212ba54ac87f0d892a4e432887e952308440054a8f8eaa2a3614586d0951709fc1274a898e961c5a543c28b0da52a1626b86ce8ffb21d43fe4a8384fe29f2540c457097e12aa53fc751098a15fc2ee4a4f949e1efa53ec2ed06e129ee1048285049d29e6373874b14ef0bb438c4a7584b2087c539c6130f7a29c644c884894df10340204a6d8e9a13843694a6b85d20102534c6e508aa1a72523c403148d299e22b84c10951299644b889d0eea1db43de87e30f9a08741a38a63819208f2530c3ed07ae0e2c52fc801110a1fc24ffc43b13fd2976356872a9437191431d4a179132214a4ffc1f300b927e648488db11761b6437286e1135626fc4fc8a1714ba27fc0868a5f0a0a1d1450d8a0894bf1b944d588db117628b24ffc6d914be27fc1614a5f94ba285c4fc86e1137e1b744de86e513561b6448488db11760b9c172804114be142c1ed8a090e89297e52e8a170dc226fc36c82b50e8927fe52e89f90dca26ac36c8a4513fd297637289ab0dc216244df4a5b8bc2002a52cc6611371285e37089bf0dca26ac2c48a1694af095c30d869703f2183c52ac1b1109222643d74a1793f21b844df86dd137a1b944d586d91212236c50b8739141210dc28582b50e35291e2028716948b1aa415b8508942f1b844df86dd137a1b643a0874b13221d1c4dd8a170dba26f4171895b04de0b1c4dc8a37944627ca50bc6d9057a27fe4fc86dd137a1b944d586d90d521c7c50b850893f31b844df86dd137a1b944d586d91212236c45d85430a8a010417289ff141228dc3a089f90e8928de27c82c094130ca4193805c93f3197c36e89bd14121b844df87471376083c4b7820b12b61d2c4c8825713f221dc3ba88490d2e26e451ac6210c1d27fe504821311b622ec00586a90d4e1b944d586dd137a14fc4cf85110dc226fc36c869b0b1a0f7c28782b90e8a1d0421d89ff07060e1451b4a098dba26f437289ab0a86242445d854500820b9436c82bd148a1b744de86e51356150c48488bb0a8a010417286e1137e1b6446d831506520c94193899100ba25bc51a82c309fa043446d88bb00160bfc36e89bd0dca26ac2a189091176151402086e1137e1b6434b8a470e7a197c50489b894a720fc527c88d10f1282636c87190ca6078c4db861b149e095412b8a0894a324b4044895a949f1a5c526c23b0c1e292e3e78a4990ca213a523c7390e8e26ec35589ed04c60df42f086bf087e26dc4dc887b088218fc330876d10c21a2a522c6dd137a1b944d58543121222ec2a2804105ca1b6427f82c294870ca42c987449483020c10f4a3f827a0afa4ffc8130ed621e44088775109227fc3a389ba947b04342844a3b90fe179c51cc76f108528de23c84b1094928d62c7858d00b928ce3b5881308f528c63ba8810945f18243018631033928b62338465001528ae2a180409453084c0054a278f161d9e01687670efd2896330860e944721e4510c76b0f7e086a50fc23b10ee287644c87c8942f1b844df810d0216242446d88bb142e01742c6850514370f7c0054a178dc226fc34b8107121222ec1938a17080a14040208653057a26dc107871b0e8a25bc3a587470cbe26444dd89b913ae098c4f88a1990ee1dd4424860e942f1b8450989be942b1d1c39f4a138b121412508c6270bd1283e10582d7057d28363258a0b85961bf21d3c3a707be0e0a504c22f12b5281e3c58048940b1bec501c76d111d280614680fa93ff1d2c3a488bb11b626444fc825504c609ec137896f125a256c05e8209049a1cec4dc86210d5e27ec25789fd8746184a4fdc46108c6002a4fcc74913ef27cc4dc49f5817a12aa4f9c6210d5e1afa4f8c6270d7d27be04f849293db18844dc49eb8c421af24f4c1990c0d279e310895e93bb27744ed49df84de25a24eec9dd13be06644f2c96913c709e449d49e18c42268a4efc9dd04ce098c0cc893e93bb095411789db93b225a4137895093b30974131895493af27544e1861b1391275631386211381) (ReplayFast.packedGroup 6 0x1ca444e876d109a225c3ba887713e6245463a84cb0d9e1d5464c88fc98eb186430745b7923a24042db85bb0aea241422a86e318ea245436789110d6618643338acb8d3a183c565886c99330c0c5b08c978476325644e8c9390fa1f32648c62f1219323e3978c8d8c1e322644e8c7990fa213263ac91d0aea2414371890108aa1ab45dd8511120224742ba890508aa1b8c63a88f10b6e31e447e8c8911ea097464688e90d5a1afc03780690c320f342518911170218944764c8d8d5a12dc044847b19172ee44084c898d5a14446428c8911d212dc0448c5398a611ea644c06b00d2321e05e828901f52ece25b808917661b0a642c06b00d2095413a8c8098f31ab42ba89050dc6240422a85b70ac214441378c790eea225c6224c758aea241448085bb0b6e31cc2888c3118e931ee036806b009a012c541833906d931d648e86e308aa158463a8c7b11e9320e361886b90ee1dd44358a6898f729f4356856100da01ac63c8775112e2d8439688fd05fe0bb41b64c7990ee31ec63c4a7d80da01ac12a826314fa23f263dc877102201bc03580690d7e18641e683cf09460e1407a808308fd31d6356845500d601a454188fd18ea1dd443b8c7b18fa32064748c7f817a03ea63ec4b704f61b0263dc255050631e636084b711d131d635686e3103e225c278872d01fe0bfc63a4c77805e22a405e80c101492a0e036806b150531d61048af911f131ce019802f0abe15d42ae4c71806222a40ce4c6f91ea31b610788f898d700242f14c698c32184a409c8130ed620cc2d74c6786fa0de41e44c65864a0b12631c06b00d2095413d8c6181f623a262fc27b02ea1b042d78b31966221ea62ec2c70dfd316e48683850bd9316648e82418606090262bc3a3078d31560ba85ae9817302c47a4c5390261dac43c86c098a3020c044823111e1313e025802f189b01fc0884c4b981a1aaa624c1f90d19311e163821a988b198c3944c4388ce043a620cb410bd130fe2f48c3d977220f25eec28f049d210e4218bdc98731a6435e4bd3858e1c7a421c4b1108618fc61c8bd298770a6c3684c3998722474356862716f72dec2f44c398c4e01b403585e9107e1dac43c86bd0d8a1ac412a827b11ea23f418d8366986f196438c4c358dd214e438d4c2f8c7e30ba619c3e30a1d30c637588f8908718fc4214c1b8dce1c5a421c4cb122a0b1c04184b1183623c413a82190f861dbc4218c2f8bd230b630e891098370b1c1158227185617a441f88410ed61db443c888f18360bb447e827b18421b0a615c06d00d2186431581d911d930a62f186aa8ee71dcc3f64c278dde1cfa501ca03108130960368069051e0762611c6af0c3a1af2610c6af1221307e17f8bed06d930762b085049837246460bc6dd182d30661c28494982f191437e4c15841a002a323c647070e179a609c02f115208bc11b820d0149304644c879a981f0b8c47c4c0d841623e2605c32511f1302637582bc980f18fc31385e6944f289c0244c058dc219b41818a5c980705b4180834898030a6c0ec4bb580da01ac137825d176a23f25ffc6af0d852ff635786c317f721dc3ba884917f319b43074bf790f22fd63b5883f17e718fc2f44bf18cbe183a5f7c51308f12fb616e88f88efb1df40164beb8112087a5e5c5610aca2f2a5f4c4bf12012f9e036806b04aa09745f2c367061e23d25f1c6dd17ad2f863b5888b17bf190437d4bdd899a23a25edc88f17b31db43e0821c97af1904502ca0510f52f5618a836c97a7132c48a4bd1811211ea5e7c2cb04392f3613a86c0979714144824bc985fe0af25e3c879178b1dac5e1c83f0bd12f0632285e8977f13142af4bbd8d7a2eee43b8bb98eea2ede435869c976b2ec447a4bb391021dc423d4bb186360dba5d7c2cb0dfd2eb650c86c29757022410e4ba98bce28144204ba5974a2e9e55385e8974b0224138821e900322144004ba386ea10041d04ba188b214225cfc07b01892af61788abc973b102c203860297370a1c1254b95972a2e662a686510e2d2e565738b94972f061c2a785d8972b1c5c38c854f15792e4e39e8741063e27fa32ec4110082153c32e4b91881a0e825c7c06b00de242426385dc971b2e24328865310a601045c5c2f10e352e2638b871905de214a5c3c4c113512e1637386e913a215944d84a2b88be143c28284af00f2151408748538a8a28aa381c70311121dd4429886b0c7613b434e4b8386361b9c3a04b81853e062407d4b7f85da08c256ac4c315a92df61c8860696f7294c35e4b7983e2075a5bbc6e316c12dd6354824c96e7227458786bc96e315f41d584ac96df18f43014b6d955621e25b5c3030e552da614e86d296cf20f43338775112e1cca5b2c6fb16c72a7c4444b618d6a0c0c3964b5f83f206da5aeca7110792d6e02483090fbb1e3c42d87dc8fab221c3ea4b5988a612ba593c41b164d20be10582d7045d1e4e417876980921da43c94b5790361f1c10c4b1d88be2c725aac813111a20ca5a9c6b30ce61ca25a8c5610b652d3e14286d4969b04341624b4b85da1c6a3dbc7730f6d2d2643e87b296832a7c41e422384462d0437f4b478ad21cc25a2c39d0c052d0e18d8ac49683280c3e04b3f9406205259ec6670c192bde1878af69607083c1928b0296772c643d84b398e522cde54f8830966b2c843ce4b3383de0172598c76d1069)) (q (ReplayFast.packedGroup 6 0x35e631089109ae335dc48e8d65122a352c482802f006624242ab8d630c3235c44884d779a9616dc037806b00d200bc45488c90066357c2ab839d078e0e7422b83a90952124c038800a9aeb35946404c4f85fe012c017830311ea23e410782bf0222313c03c84a89ae7359448a8cd51a9624142db806f00d600bc01985dd0aae358c30c891100de01ac2ee89091ada24746b8c6670d5e01bc03486e30aca1ca444e887d109a0e746b7cb2f078d35963178d649adb1b9c39e4d6b913e1a4c6b4c86510c5359e3a985dc9acb352c01780330d9e1d4c2ab8d63873a01bc03483ce9ac31af45b684789abf1d242ee4d5d91da0a644784d5b8746356622b84a49a9713146a54d5790f21b125abcb5708f53556163871894fb09545da8a7d11e11e363c6804890db22344368a689aa7281435e4d51953a1af26a7cd3b15c21af2541c27b04d209d447e88f5150623c26a6c8e904f623f26a5c02f006612fc2ab4d498d622e0c47a4d47966e16ba598c1750b5e2cc43624d4599d2331447a88fd17071d2c5c14d43913221dc3614d3f85c60b0a41bc839106d1db6698832511ea0c5447e8511006600bc48c876d0ab61d3448a826317c634fa3b5c76b111634ea3b6c9191a620c9447a831511fa1db43a6891504c634f4445876b1a8321e469fc9f3122134f62888d3b8dba2f7a3b6c9191a620c9447a831511fa0bfc37785b70a222324019802f115224242af84591a761aac514820b057223c428782cb04ae0dd436e86ff1116223c3b5876d0fca21e43e08347043a05d404188e9092612c426d8b09122934ee698832511ea0c54377802f0066157c48c87650eeb11642db8511009e00cc3ba8d39801204346194775919222a448886b70eea296e52d890c8eeb198432086dd00de01a430d86fb1112223c3ba876d1092210430684c10bce0e8c6594d37846208d40cc82ae9a6b02b411e4d338cf21d12516c8c9115228b2698c6ef0b6e34be66a87449a5b083c695c3251a531bbc15e4d2784ae34964ea8d0a99cf01ac034829d09b6339a691c6410d19348622986aa9a3f1efc3b587b1036134763b687c104351f263ba87c9047d346e3a7806d00d60c6c145836e9a3323a404f829501f9345e36e89189a2b1b745d74d138d361bfa688c8791a1f1dac4458d0d8dba1bea685c6dd0dfd342610782c49a0f212c682c76b10da1a72681c6670e5134064f8864b140933fe644861499fb29c44444cfb8096232406e8071018933d61638cdf8dfe275644a87c7043516de4ea85b719be15842888cf499f3225c67bc89910b933d648e891919e71b6c678c64119531bec654888899db186467686d499df082c15f4ced854223b4311891099d70e744864ce980d601a412a825d04d223c447484c319cf027c07e4ce596c61bfa671cb630e51338603780690c320f3a66fc9d519bb31cc48e4ccf8b5e1bfc65fcadf10652f0e0358069017a0a4407d45b78b6e013c025853f0a9216524eac5b700d601a4019802f0afe16242ad89d514c623d45e188e9098602f407d829119012f0e53188f517863206610891497871b9c2bf8909009e01343a384c10da60a2c14788fd11da05d40fc8bc3181719e439f4bc38e8e1b4c14588fd0d9e186412a8b2d0dce00c401782ff064a0d2431782f70fca243438c876b0c7a2f0a531c6b71221275601780330afe16242ad89090b6e1584288806d00d6302c48a84bf13aa320447a8cbf11d2317c25c826911fa1d2c1b8836f058e0bb417f88f10d8221dc43c887b0eea1dac3b687c90f7e20d42d78a63043932fe2db84bf00de01ac0348cbe990301ac0348bb111fa317c6404bb180da01ac3a58bb093ab095466789d499b7244466cc6610c1927562bf89090a2216dc01780330b12156c60589150ac201bc0358069097e0f3c1e68385073a122c1d184a3121a03d448889d513e223a443b887910f612e43ba876b0eda212441f88350c1a179c66bc6810b59333e2db84bf0afe16dc01780330b12156c605891504aa186435f88790ed620fc43b87751092333c1d18c691221333e0378069078e0e141ce8c07121932e617f823a98171d1c26086cf181618d44764c0b8e8e13043678c0b19212ace0568ab2981724443a386cf0c321b4c12a86e719aa1cfc65c88fd03f2333c6054cb984aa1d1c373828b069a23d438c863d1972332a66ac04f009a19e2669c20f057932ee0418cba99a318fc34a4ccf99961dd43d781b0999b19843494ccb8f92212411d860f05fe197c39f4cc9813208d2663c20b05793316035806904aa098c13d88f511d202f426180fa998702f456a4cc194321afa65fc0fb01fa128c24583c698bf12e462f4cbd978e1afa65dc385092532e63ba8cb7907a17a265acc6b0d551dbe427876f0f9e08ea659c385078d16de019802f0b6e15fc2c485569963133c4744ca5899e2da264dc4b30d7931ce35989108b6f16dc484891d18e624042b08c9b11ea329448a86ad194e225c3ba8877195f32744884cad8d7a32ae43b8ca98eea225c653c6e11889329648e85610996244433386b30dc21ca444e876d109a31d40378069079a1b541d1828f0c1a328e31188ec9937247448085610dc2326a650c63d0bcd326e48886b50cce1ca444b889d0eea1db443b884d1936327448a8c75193f132c36a4c9d896627aa62ac4b518a9326e12a86b50cce) (ReplayFast.packedGroup 6 0x1f4611e87d10fde228c6cb4b8f8dd2012c464804f00661d5466e4775971e1dd266ec6d3054633725c7ca5b122a00bc01984c1098e157a3bacb8f1232368c6d388f10eea34c447c4da58e9e1b4a698c511019e23d42db845f095202b46d484a500da01ac45488c914520dec1b989110a1e124c35b82b7057233ec6988367123a23f436d830319d91dd60678a5b122a24645c788f50b6e117c2548da31b521294025802f009e00cc6d280b70d5636843ba810e9b531bc447c4da19b421aaa6d2c45f0952012c464804f006636940624da7819e368c52d89150b6e117c2548b8f0096232467380c508be013c0198da59b4a23e2588c347162208f26d2c6f11a71368e2db8a5b122a2e3c47a891900de01ac01780330a22157c2ee874d0eb2247447e86db0d6a0c0c331872b1b3b1dac44d4ced975e095c6574b8f94b62454067845f0b6e144467685970a6a131c5c78901095212945e1874d0eb231dc474891d11fa2464018802f1b3a23c41428209046208cc36a82f90de21aac1be85f30bc5367636d82cb011209b45ed8bae99db246452d8915019e117c2db802f115200cc288855f0982299c2528bc3018233b46ce891d1b46028c24983731b15368e06786ed08be16dc52d8915094a012c017804f00662cb4104876d0d56043c6d0c37d1865367648c86db0e4613045e188fd08be36746cfc7610da53676488802f11520a1414788f1014623b45d78493111e0e1443e8d73108224346c8c61f0bd933b668d891d18e613046768d1b123a0e8c4888d911ae624326c8c6db0c962cf467e86fa9b07083c69ac30f057934be17f8d34995f223c649823c98eb1fbc3e84c4f8722362a5dfc8e9017a23d252dcc4f097e31d447a86b1019e2efc29c89090dd2240422f85b7009a012c02780331b063644657887910f6223443e883f113a34bc6cb891d14b634e4197874b1b3719e439e4a5b91522324488862114b534be48080cf177e14e44848c7511ea1ac46c18caf10f621f444e8d910dd216dc6cb8d2f123936663138bf29b2f198c6cac6e10e55364635380cf0dd20bfc6c8891d060623e447e8d9385ba0af26c8c2ff1a6223e26c1c0cf177e1ba422f8d830d5616dc067845f095e31d4627804b119213345cf4d8f8332073a6c6c07d021d360e63a88f50d62033c5df8539121224044888c9d10fe219442789110c420e8c47a86b10c2531d62db80cf08be24045df8539121224443578c9d10f2223441f887f10ca213c63a86e91b05362e45488c9001531d648886210d5e22a44648c75095e030452dcbf314b536263418348952322a44648a909b0f012c017820f0422043a6c1cc6d0d552efe627802f00662efa6a7cbe30d89318610486aa989f033c22f85b70a2235e4627891918c212a405e88e912221abc6c18901096e353a6c1c0cf0a2214d448484b91a9d35fe5f189f29acf22a44648c150d55318647a8c61189e24646bc80cf08be16dc2888d67094935f617f823c9acf23d45f186b11152232435f826911d202dc6afc3a9001531863588c4f123235e403580691abe1afc12a826918c1357e2888be29a9b2cf44884d4b815a08fa6a4c079057d313e2db80cf08be14e4484853f120235e46278c2110fe21944278c75094933760628cdb801201e46194c758746336a627c4b319361b1435686b10952247447a8d49017a3532067c5b700de01ac034802f006624146a58cdd121a033c48085570aba17746af8d670eae1c4c384891d122a23f431386e30d5a313c331872b113a21f443d8c7d0d7e23a412a826318c603f463b88f4819f24442db8d4b120a33744868d7f0a922424067891518ea247422b84a5074635146a1c6270d5e27cc579caf310fd31d631386e30d5a159448886670e52227443e884d1ab618323d4c0490f16221c3d48102986f1b8c61b47ed8dca1fb261bc6bd183f2a843944bb79afa1cb244bc2150d551fb66a18bb6819f35fc2db8d83019e2474026804f0cf235b23e6c6b718e9033e6bf8c311afe15244848d8319ba352c2db8511120a159437180cf11fa1b4c12a828b11ea1ad43d9872d113a21f43e6823d015a299a3d9c06d00d6307a067c9050aca1b8c61b82c7019e23d41818b61112e22643f186d304aa0d1c1a2817503f223a415288ec819f2cb436986cf11e20954148828f0c3223a4476817503f20d2c3f387ed10fa1fbc3d987c1107606dc10c80cf0b5d30de0188033186d361647686350799360e6bf8549121233744868d4b120a16dc38987090e8e1d5448e88fd0dc6159422b8c4f094a0e8c488861b0d662cf4644872c9b0315946534d7f99ba35fc486861b122135fe48289190dbe337448685110c961bec6bbc88f1aeb21f442085e89acb191437d4cdd9a9616dc037806b005e00cc6b2855b0bba33746bb4ce995c21afa66ecd4b1aca00bc019855b0aba246466e85b70a2235d2642cce9190a23d26bac457094a0e8c6ba8d3a9af7199c4884d759222223c43e884d1629337666e85b700de01ac6ba85dc9aef24746bac76d11f135ce3178d629ae318646b14d659aea35cc38487131aca24546a589050b6e14446bb891d0dc635c42a48757120223f422a8d79189e35ec319891111da199c13c8a5d1afb2a8435f4d7b9af201bc0358069079e0e1448886671ac212dc4748a5d113a21f440a887b08fe27cc041825501f9))) (q (q (ReplayFast.packedGroup 6 0x388c4d4892913f625ac13486b70cce1afc43c887f111a219444588631c3a269c37582dd06d207dc346863d0e31388e377873f0e8210f42c9857f141207fc1b4836f05b60632710c6351c33132c36b483f8e3a37fc4d28e19134a27ec4b586b7125209a435f8879111a20fc4d0874b1782269a582c6ef03ee07fc346865f14862c143a24c378aca30da706c2c71bdd28a63548a291be30ea425547f98ac21ca238ec9a10942133401180fb02fa37c438e89a71bf626944fd896b0d6e235c48087f913521bbc3a085911c42282412e81ff12ae0b5c1b44df1899a008c07d83631c3e269470689fb12d61adc6f889a90eb61bac70089f104ba331c4ab4df181f605f407c813313f625ac35b86ef0e96269c710825d12ae283c0498df10222117c2544e218c9632f270fc6350da912864fd896b0d6e02b425086331082255c64f89a504ba1afc3e488769c370e443014841833220ba250c9fb12d61adc46b89a11bfe269442089a90942386c49482690d7e21e443f888d10ca222c4318e1f134e199c70e4e1f8dd60b741b58d4902aa031270ec6db0c961a3437e81f7058e0da270dc4a1134221044d48dff134a02ec38e87f9134d1c7601184cd11ae240445b86eb05ba0da41b581ff0402060c02e8041075611241e3838d1722103c38e47f993f625ac35b86db0c962f1c3fc89f1133e09740c4895705ae0daa250c9a11bfe210425089a51c3326a44fd896b0d6e24a413486bf1c0321fc432884f1bd535261098d488ff3199c35b87f9178e1ca435e859f1c01385e32584bb9c1237aa250c9a1108226a44fd896b1bfe12ec4d384cd134227ec4b588d7116e1b84250881d0d5228a46afc3a90949207616e8c088943133435b88d7116e128431f8d5e897726a433384cd018e269435b88d711fe22dc37a86db0c961d6c6af87f9178e165c22f8a5d0e521af425d899d060e20742b6876890831bbc4fd896b1bfe269435b88d71202210439f87410afe16442c4899f141226740f686e506d20b5c16e8957134e097428b8d00908337fc4d2874b134e192c4fd896b0d6e19845e388410d7937c63a589a70dba16246f88183022138562c4874490831d2c4d3864b0ea2267c2f4864b107e2104446887d10be223c34585a51a1937c63a589a70ea2267c4fd896b11ae24042c8858900ba26740ff85171be23402708c45f0d551fe6333889d113e384443e88650fe221344318885167a1a2c3fc84190749357e3338023016e385439485611abe129270ac667113a227c43e88651082213443185e7167a1a2c1c28e138746382a708c667113a227c43e88651082218c2f3868b07e60e22707c15302560632706c0230312137c07d4e0b88820f1a704cbc51095381e37882c49c0b18c43684e038c9637e24fdc28713f637fc4d24e019bd633de345884999ee21226ffc635193d379e30d8de69bf718d436b49fb850e083c12581a515ee37ec25888d7120222dc4fd80bd01860304494805d001612e41d6899f0afa12926fdc9e1050e083c12589a311ae24040d28af70186017435786bd10fe21944278dfb1352183c6fec66d134537ee377859117e21d126fcc68d1bef1bf46facadf10bd37ce1cd86029be3095412e89570f130b5c1b3465780921e243bb46558caa00fc32b4cb580fe32d26f7c6dd0df937b644287f89bd71acc5fc4de999fa183a6f3c87d109a183a6f2c63f0d5a189c6f1cc41194d37863148c489bbf00f401d86589bbb116429f871b1742376e28281e5025e291c020433382c2059453343318666015c1984dd9911e20d429586ff024216ba626c20f0d560af416183231899375e34b8dd594461b026e9c5530aa201026e8c54d0a9e01020e2c1c7038a0f3a6e7c35d069e092a6e6c03d007e0bda6e5c6410d153726119822f027202926e3c319017209326e2c6ed0de2262a6e1c9b50dde25fa6e0c0130c0d2cce14d89528edf1adc3b7860c94d300645994819903229a441c88729b7f003c00984929b7b115c6ddc4c10921282602e8a091b73164c3a04db59b6a17a26dbc5090a160dfc1f148df91be22fc0054789910a1e226dacaa7043536ce1ba83e29b63135c4d84b5d8c1a2d742f34daf801e004c24a4dad8e8a1cf418a87648ff71d9c3fd4dab901236a64428789009129f63a5825514fa2ec447a4da7864a094a6d1c7471ad9368636e8d649b371b6c37d4d8783f21a526b9c61b0bcd08a611486069a63183467fc76b109530564448d3a919322a44648c1499bb135c6b94c518df62cfc23c481590fa2052608c20f0d55296e43e88408eeb296c48a84cb0ee92e3e55c884a95230dec1f14775809a1dd452d891515221d1c06786e90b6e013c6cd4a91819e117c2db8a5b122a12941d184a9015a1dd429f89010a72242448e8b8f178623a425a8a9112221b4c3678b2d0d6619b412a828b0c3223c430688fd011221240ba8c1101a52a462db8a5b122a033c22f84a9171e03043ba86e9094a2a443558539121214fc4808bc311d212d463b891d015a1c4c3aa88fd02ea337417f824504623144478891104da1acc6cb80d3113a1e7e43e879e9523361c6988a9099bb012c017804f00661a9c6d082bd021d2e3e48e85b7019e296c48a877508be12941d184a911ea1ad45c788fd0606337436a86191b2e198c67f89109a630dec2874cdd923a23d435a80ad04aa) (ReplayFast.packedGroup 6 0x21be465800a90b723740054839919a002a416c8d30015208646c800a8fc3231c005405380a6002a028c0510015006e00d800a803300640054015802a002a02ac0550015005e00b800a805b1f840164049905a0122402c82d10091e1e42d87868f07216c3c1479990ea1e623cac8750f291dee43a877a9007221c40147d9910a1f623cbc8850f2d1e4643e8790903f223441047ef9132207a3d2c7ef0f49209641c88248d3b21cc34e479190de1a723c7c8710d3901263c880488f0f1e3c024402d8f0e00b23c1c78300593a5635b823a8e071b743814e938d6a08f253ac6b714e9299612d8a648fbb199c3ee4c998d6a3262515c6e914552ca63568b28954b1ab45524cb580fa32d261bc6ad186d336e2338cda976709d45d94d3988ce34e25c9c01b1725395e35a8e5698f70bb463d4e918d662cf2747c6ad0d7d3a36375871a9c670a947194dc78512371a57cc20b15f13a2e30f85e8972f1d5c5cb4bb584aa2ed257fc6eb15fd3a261318b0882ef018c0bb417b80c605ea0bcc06302f107ee03281fa888f019c2234a458d462912743c6db14153a1636d8a5c94371b7450d4e838c5e327a73dc7551cf53a0614b882e90830a4c4204bc3899e2f0a5c8c01317212e7e00b8b9e94871bbc521445180de1142051c00f0145029e00780a6814b003c05240a9801e02a2101c06d0405081e0368206831701ac0c5419180d60642012c0150049064e0358192831b01ac0c649ff803627fa062c0170189069e00c81a68157003c055420580da08120c7c06b031d06ae00c81aa835b00640d641a9803206a21d0c0130741068e00881a2833f00440cf41a1802206820cec0110339383e0358e0e9c5f003c7174db3880236ca6e1cdc51b852e8e0098ba29cff18c436a4e7d898e1b4a73cc17504da0d1a739c13d0abe394e01f82fc9c6f008c07d4cf98cc639ca43dc66305fe365242accf90e5521360fb868c86c3268c73e89a513c20d8418a89a90cce394c187896b0d6a0bfc42689a70dd621544d08e371aea39ca42ac361062a26a4187896b05fe39e2426c361062a26a4333830f12d60bfc36d8a5d113a21f4426887b13e6219442a89a09cfb394c72f4e7b8dd638d2737c663192b1ad411d8c951b29394e1b0830f12d60c544d482ff1cde269472989a11cf321544d186b513c2199c73bc6bf1ceb39d443d4e5393460d8418a89a90cce39bc4d2830f12d61ad417f8e531ceb21f4739c89d1b29394e30e8e529ce3117c2524bf797ee1af2737c9a306c20d4c187896b062a26a435a82ff0eaa269c33386db0e56227443e884d10ca26843188c9e90cb186c6f5485990ca2162736c6dd0c822c1658286c09cd713142524e69961e1b02733c02301f9397e1508e209cb30a847024df790020f5a42ac25504ba37da3e0c87d0f811e2e446885486c31e2c4d289e106c11e2e15083610c32327a3bfc6db1cba19c4024878b110e1dfc72f8e589ccb0e441c14e638736182a582cb0510f1398651186be988f15fc3a047bf90f222343df8c469cbf19240164e5d8a56396e16786fe9cb31bf437d82cf0a5200b272bc3071cab15ac3964e53909a37aa728c88f1c911e16016882d0f09393e09d85d69c9b1aa415f4e4b8dba392632086fc9c7f145c4ce4df79082255a66bcdf70d15222e446888b1c561bf24fdcd7510c10d861b089a28ff31fe4252484f8db61bf21b0c84f13f625ac1b0825505422694665c6b11c8e1afa427c9fb12d60d8412a82a1134a0a7c494884f1c7e1bbc35887410afe267c25c86c3134621dc44c8cca909f0d8415089a5053e24a44fd896b0d62095435f8879111a222c43d887d106a335c43f8865109e183c4d14e4790fe3916432884f1411390e28b8d3a9c8319b44d44cd799ae38fe6fe89a899af197c377874b0ea21d144d3899f0dba15842c484b9133a145c66b86fa9c7b0e943064781805a0e243c087f590ea1fd271dc02d0efe221c3dc81fa9c73020c10e47f3910e1fca71bc63d0c96269c71ac2dd0e3138ce31a8e3189c61b5a717c073025a02a2716c02301e538ae16382bc9c531a7c35382bc9c4b33e43464e238dbe387628b86fa9b571e0401646578cae00825bcc2c7160b223444586fc907f138c36a471d8c962dea1b0c361134512862b08cac86c327ec4b588d71202128438e86331082327c4ab89a506c220fc4d4825d0d6e1afc43f8865109e28a63338a098d6e183a431c63d0c1520fe377873f0e82388c2c88023141207fc5bc43618c66327c4d289fb12d621044ab825d0d6e240445b86bf10f221fc43d888d10ca21f43df8863113a20fc4948a2903ee08041b08b051352199c34686930c7a0fdc6d58757133e12e461b86eb0e3e214c4ce4dab9352269447f89a70eb61b6c2cb872914ba2c9c22381511b552c1646b89010e962c1432089a6945318cc420895713f625ac64f89a504ba1adc35f8879111a1efc41f887b10fa22744458e25193e240451486eb05ba1d5c70e4a299352199c48088b7134e1d6c36d84c50e52158451482c705b60d8c16c86ff0082144422785d6945313145148e278d4212a2514c8b711ae131451482bc9c4b18cc64f89a513f625ac420895704ba1adc35f8879111a1efc48086ef0ea2311c70e47dd8cd201243ee830a9c3b0d9c70782c0907f13340118a4101f11c7646b890113421c7441f8e21134a)) (q (ReplayFast.packedGroup 6 0x18cc80cc0230795405e51289cca02b17f42ff8412a02718ac35f501187323e92807c007002d40360c480fca01715b45a95009801e004c24b500789a62a1a802c3850919400e10f8aa71b2140062b687289fff2ee43de821e9ffb11542784ffb80e2028a7fcc8790d7d3fde2a4853513653fd610e84750d813fce25b8089179a3fc6527821c9fdf189c4a34fed8eb23b927f5c759150d3fa61b581e903ba080a7f3c64b0d153f9644487ef09dd3f8e5878e8e975709b45d54fe18ea6152424b85df077e1b3a7efc4590a6a12423c9c62917e515c63c985709fbb153c38d4fdb8eb213747994fd99012111a7ebc5810afa3c927eacc071fa72d046534fd19ad21a2a7e7c06700ca1a4a7e2c06b00de1dd42ed4ae78ca22b9a2dbc5b71f893f360078013116e152424b45b780d601bc2db85de9f9715247e4c45709213f1e0c484c9190d3f16035806f0bb93f0e29c85750bb1203e223802d101d3f0644d8ca69f7f18fc2f34fbd8a3211e27ddc27304d6265a7dcc4c50a923ede22b8f549f6b134429a84591ea93ece31686be9f6309dc0ba83489f5f117c7d6c4cd1e1132fe65f85b09f571dec6d54fa9873a3e927d3c08309293e9622b84bf09193e8e26184909f43116429f84909f3f116429f8f549f3b138c46b4f9b8c9e1a2a7ccc62f0c093e5e1388baa9f2b0e742494f9395be2b1a7c8c6190da93e165338dbd00e23e127c7c0671d8d3e3607c80fb0266063a7c5c42d08a13e261d183829f0f135c7aa4f85898211646de848d1eee028c1b98507007a3e0e21983e29efb3df42824f8188ce08443554f7f9eee14327bec15f0a1905de0bb87870f593dee2d983f50b5d3de678489309eef04b403980a296eb02f45ba8f089eeb3c645034f7387fa1d9a7b8c4b1096624cc7b7c45f1e113db626c8f549ed723c4002800710e138fe2928e3e9ed3115c2494f67826e03f2413c2891dfd14c62988783104d3d9625c8bcc9ec720dc2d74f5f89863d7a7adc7671eb6281a7b0c66d13913d7e05e824d15aa0944108848d06e600627aec5611e153d6e2b48f3d164e14a476e85b29eb30e743054f57817a03e27aac39d09193d4e1cb848c9ea3293c3604d079a0e219279ec5691e793d3e333895e9e9b1ba438d87190ca6214a7a5c17512413d2626584a8958f1f2c44d823d0e5a02b45634f479b561dec7a2c01f03653d0e2718f329e83133c7744f3f80c201940db4ee3847a3b8c0584f3d964e16b279dc4b30d812e263748b889e7323d479bcbc311d13bbe45888ab09c63bba79ac66713293cce31786ce97171ba42a28b8a9e630224797c8ab1e5b0a8c78f4f2b89960f3a595c0891cf22cac10e4f2981160872793c15906d93c96003800500313c8e32684450d153c863e08b0f043a1b0404184b10921376e374871b0e2e376c2844ddd886a36ca6ddc6e90a7e1c6c38b81e508b236bc6ee8dbb02720104523850d00e63aaa6ddc4590a7e36ea78fc4cf0da53c7633389b89e3707dc3494f198a4e148c3b3447388e617b278bc7a510a13c561d188c29e272a9c10f4aad955a1202788c089155e2f4625a8bd09e1f108c5134f0d921e289a65dcb19164217b465d821e9e17115c2618f09817a12a2783c4c309193c1660f86be9e07181c30181e303393c060fc83449dff02f41264efd83f2235277dc13d0aad3be6289847a9def19b477acd051de7226c3944ef18c5a198c61b4eef8da60a2c14889269ddb18642f44eeb89b63ba614886d29dcb136c7724ee780ce018c2d94905920a001c00288209dcb0a8c3694ee38f321e32770cd0511353b7e5238383081e103438b4edd82ee1e0c3d64edb8a463b661c384789daf2c045034ed59daa09e413789389dab24fc13989549da73b4c133827312a13b4e49c825d12753b46371897e970b2e144dd4ecf8b22164c0034ecd885e10e41e64ecb9d6a0df42554ec98c5224fa763c4450886289a762c0a105d608c2761cec3127609f44914ec384d2099c48f4ec18d7a1ab435889789d7f057c0884ebd82b2063275dc62b16613ae621c843507053ade01c80350ab636ba75ac01b002e12aa759c1750b613aa67548eb18c8a271a757c9cd1d5b198431d4eab82be043a754c5e7138d3a9e32285e69d4b25ec5b089669d47179c42d4dc180223702750c011001e08ca74fc6db13153a761c783c69d3718a431689c29d333a6449d8261123d3a6613b825f12453a5e4db84b9125d36d6249813b091934e6106845d0d553276060824c972b1b7c4bf4b159042145c43e4aff842a005c00c825095f300f40874aa58022003c11b48e58c362522471c971052224ba470c233046223760f0819e91b709ac10d48d989ae235e31786d491ab05d413b834a91a7260428b897e91a3187c6da48cf8eae2e52466c6211549232e3788d38918f1abc64e48c38c363a4245cc6b31629002e45b800a911b22d444648879162221a442c8c3110921f645d887c90eb230443a4873918a21ca438c8af10e121be455886e90b722f442d4839915a20e2416c8b31059208645c8820914b1bac57c4899861e2bfa02ec8a900b91f8645387e0802b003400a4025801a009200fc061003d0086030802080bb229402e4007800e0172002c00500b9002e46b800a911b2354005488791a2002a442c8e3001521f646d800a90eb2384005487391ca002a438c8cf0015) (q (ReplayFast.packedGroup 6 0x22d43a2865f0006000411288750d62085485a8881106e21fc6b48dc10d2642b41a18511216e16ca83dc8a71b5241ea856c881106e21fc6b48693068616d283dc8a720f6193410f808b0ef9426e0018001044a21d43588215216a21fc5248dc1213541ee6e085e8954b000c000822510ea1ac410a90b510ee2a7c2b08aa5194e2312751c29f1d792a967518215847228140018001044a21d412a907b04ba2234457821515493a8e75180030002089443a86b1216a42ac43b4ea39d46000c000822510ea1ac485a887f14921a8c39f865f000600046e08a0911bd3a8e0018001044a21d435890b5110220dc2b08a050d521d2c3a488b5117642c475181730b5e144429390ac9d47000c000822510ea1ac485a8a050e9622d43a488bb2162220441b856121763a8c2d650bba162000c000822510ea1ac485a8881106e15847c7816d0b5e3a8e75190af8b122082751c6a9000600042888513215928160008003110a281445d822510ea20b41058871041e22c412e86b1216a21e456f90af1a7528160018001110a1b740008003105a083c458820b10e2089443a825d140a22dc0018001044a21d4442882d041621c410788b104ba1ac485a88791b821a9c01b80130072004432d86091d4542e63ab871aa0d3069418b8250940b000c000822510ea1aa4009800f1b7e125429a84b10a221524410888520d22c2436f8a049b83000c000822510ea1a9c30c86271b8142de35182ff0ac21d1432f80030002089443a86b10a2614942cd8821110a411431e871f148a20b285ac0030002089443a86a7002600444f888bd0c0e186435f50698d4e004c0089068a167287c360507b80060004112887504de098c83d50b18006000411288750d52004c00784b10966124c00550af8d52000c00085110a4a42b66d7800aa1570bfc50e823aa1530c0c11d50a78c3a3302751c8bd15be2c6400180010c8a1bec751846f1a0911b6315846c9b83370445e50a58d52428e25f8dbea1430b74459509f8db62eba236c2730bd220f44238a3917721f1c43f821f08da1b0a84ec18906dd426e6f588dea13308ec45850938c5632f2832c58500b92c46007800d01fa03e40b380ad1621089611290649a3f131c539c75916450896001800114e6221411287550ea6347c45584cf20ba1b2483e505d806a003c006907e9a3f132c000800314e62214112875320fa417445b80890002000c5398885044a1d5445a826d212618d441c81f91a3e087a84bc7b50361425601b800d002207540ec81e90409424e001800114e6221411287530c324246265907c844b0894569502d83f21adc816860ea11f2e3c3074f318a221c6a797c2a50da5089630c8001000629cc44286a3099618bc31a86d3117a20e446f82551e5e211c745863d0e320b1c112821b042a1f0c45a87b514e93cbe12a905d116e1edc3e3821f01123cbc45a8a7583f206c2539d05d116e000c0008a730c3229d43178635117a20e446f90310c9617a446288d1108e0b2c3e3888d043e1d3c798508d8c321d643a688b5118a1b6c845c64b211335dc50550879e2617aa836c73f0b26164418e805c94eb29d412a8a7300060004369906d11564204458825704b2223445690250c624214462506d84e241b4456863111794206007800d1ead41b6001800104da22343a79083118929d6001800114e929ce001800114e6095436a8a75899e42044374a738d4e370445e905d116e004c00680030002132c1e586d50746237c53a808911560a941518291107222d4458861f05961adc539821a94eb000c000906d1072187c53a9062a0db417445b86a30d52000c00082a505420a3c45a82cb043a1f04447906d0a22146c2928821117615d428490211639421645e9083a062237a840c25b20c508961128037006a083c14582f6a0ff03f407c8155031d41f6009800d00723e2e1e58f8b079d41ee4438209115d41e663a823ea0ef016433c5075862a22ca839c3150e9e1d02831d063110d41c63b58832a0df07e441c506d8d4e004c0018001002220b41058871059641a4382506b8c9622f2834c63d0c96182445e5065a0ca22ba833cbb91111419610588b2a0c7083c4595061886a143282fc20b1059085600082ed05ba085282ec6a90b8713046df41938326062c2e181570e81416e0ac818ea0b30bcc38d87210d46078c1175057897a3f2282ac2f305ea0102537c7190e2e0bcc17a8a6ea0a70b941738dd30082103c38b50519b7614fc38d871705ca0b9c2078040a09f1154826c51317a1412e165821aa0933ddc16250478c363a2c468883d059629c450e860f047e08ec0a687dca08b1a2c54c86bea0870664302504183f218b43494caf860632bc743503f8c52198c2f3903d9bc240ee58c885e987b30f45f9416f859a05bc1a54fe18dfa1bec16683f5101d0d6e2a487170e3607947f08041081617542ef835b207305640c54fe1826a04e47f0438987da0e2271ac6a31c6940de4fc8980a06b2424002887ca063192c30d86b30cce40c4704860ca063186c32589fb0db6199c35990310e52109439581510c363f3c3b487ff206710941d250318c36192c620502f8ece407a816c8490d1940ae5c984a4a0531adc5dc5027852a20ba812c74f1e59408e3a88c46a043056c062501f884a40760a88a0695db1244249813d15d929ae7628a6aa037) (ReplayFast.packedGroup 6 0x221441687531d19403626380c7042e170c45a800300021f04447900d110a42443a688c50c963a1a806c0c70b864032865c4c71b7e22dc83a80c70b86085c001800108be208428d900d110941d62e188b50002000c83a88850596131c06388b104ae022410e87c1111e42443a6909f118942462e18e81842e3a0283ac4c7018e170c10b900d8ea63a0636986cf0c6a0a9a431c7190dd620b22e1c8b10006000400885c3118a1ad4459886311823a044389091110a0b743aa90fb20ea432c61a900d104221bc3718fff88aa02247ff50fb916600040019091110a0b74375886311821d5438d8e7b00223a0443888b10026003c2658f2d10de3da412d863d042a00d401c88b70aae022422f86cf0d5618642f788bd174e087a848c863118243ec45e90911fb622ea848c863118243ec45e85970c5e424287ec2a31d0543ee2e190f911894036270900ca1f340c445f4bdb97b61bf2431c8b3042a003c0088863115e0b5c11a48639162170c46280030002218c87c88388ce319c46d450f9917e097487a90f79c023a3a87ac625117d43be33190d3979236520a7c6b5060e08f40a7872c90c722c42e188c521a6218c87750858d6a0c1c057823c90c7000c00090f3098a218c319908490c7097435a8013001a000c0008011079e110446f90310cce188445e8863208943ce2888013001e000c00088bb162a149422f800b21e312fc24750efa1a6170c46288b10db6097435a8d01117a1bd401b80130072004431990ed8cb6182a875ccfd1bd543a62398d04a1a7000c00090d31109439e22b8494a1cb004c00790e38a7e438622c8494a1bf1594371872d09e20bfc07f82bea1bb21e486dcb2117d5436601080d6a1af2fac45b50d5811212dc4538bb308fa04a41fc82d385a61f5e3c187d6a1a722c412e85c3118a434c75b8e8ea1a722c412e8877143a22cc16e86eb1162170c46286b5042a2f2411d50d18002000c00584d51f9936fe22b8dbea19f34143e5823aa01b0a8c80650cb8006000400584d31f99432629686fa88eb12c400180010a2211d4804800aa01b003c006900ca0eb003c006825504b6097445588c109c240322e1d0750b85431e119834d046931765708f3a987b189c64d45c38002000c8648885187a170c4588215006a433c43a86b1218e432c3a887351d6e1afc43c8adf105a43444108ebf162a1b7c62e82bea1a3162461e50cb8b86432a867c74f2197309c45950c98b8630f4836c74b0dce41b261ec5c3116230f483a8742a16f1a8439e4c3d8002000c3a788750d62431c75b86bf10ee287461e882d20ef1bbc3a24c3d800600043a788750d6232e22e1c5c3217e30f483b50af85ae22ca83bc8af063e164c83b8740a14b1e0c3eb82d0a0ef0854007801104660d7411a4c3d9162000c00085c3217e30f443a86b1063e016412e90230b261d043a588851d6e1afc43c8adf000600e400083e31a762c5422f90b69d6f188445f4db98a4a34ea61ec31f0e9e36e25d6c6291879213602b90768b87197c458884d00b60c740f681f1217e42bc85280030002237c45885c310ea188435b803907c6431c5d68eb7074642d630690a1949221fc4f94bada18e188422986b700060004850800b1b7e12c45d645c388a6000c000874f0e8242842e1800aa14b4324001800111be1adc0068011219642d42f781d31072188c85250b5a192000c00088df0d6e004c00890b50c1543365dd86bea197000c00088df21921adc00980110c0e42d630c90a4a15f000c85f85e3215e42d4864c2150006000436e88851b2620b285ac8b10006000445e90b511bd42be10a8d20a143000c0008455215d40ae35b826714323eca426c65f116200dc009800300720004008805d087a10ec21b88df109a3adc815869f0dce4302815c0030002237c10a8037007240ac850865b1b2622ca862c6b7218a29326c9c3151b25431e10a825504ba42f2862c21504aa096485ecea1115d428600980030002004430590bd110a428438c50bd8c321adc36e90a4a0571adc00180010e961d3c44288750dba18848524eb791621adc001800108a63adc85e88750c4240ac3a8874b110a42dc6f48d3aa0573adc01a80012055430e18a8740a183196c30450bd9d6e00d4000874f2055213602e843d109a42f4460502b8e8240ac18a810ea17b1d3c85f90750e81213602e8003000222f431f88df0c3622c435b81ad086e10ec21e865f20ea213485e8741217f1bbc45950bd800600043a588850dba42d285dc2d70579213600680030002004434d84531d6e1d043a8874b110a42dc68086fb04aa099c44888ad1ad221340e750b780060004288850516293ade229800300021b9c376882108aa002c25284bd1d6d40ae22988a900060004287882108aa002c81584af0986031285ac61b21631adc852c6611595426e0f68202a0f710cc02e506384ea3fca10ac001000608548314dc18e962e4a5a3c66b168d28161a48121068908963a48d6c842b000c000822510ea1ac410a90b510ee2874502823a954b13342544a058002000c84d88c5140a2a9435182ff0e821d2c45a882d041621c4180874911761d1432f822510ea1ac410a90b510fe35a443c8b211632370435380130022429445b90b1088641ec45e86070c1218cc31e8c49107142c684d88c5140a2a9435182ff0e821d2445d90b10e96))))) (q (q (q (ReplayFast.packedGroup 6 0x36fc0054c69916a000c00084cf20ba0a948374a238b8611d401a818f032622ac45888b504ae085c01b80030002221417e82cb162231a425884cf10ea288c7444c698b8622d41658193115622c412b800f001a000c00080f5015a31a443a86b11e5208f2634c5c3116a0b2c23a88bb1162424445b85251a4d29b612b89d488eb00dc01a82170b8629b417e8c69118a2c4445884751feb1adc45f4b11842a000c00082ff1a5220b2343c2ff216d11d6000800318d223142bf85c3116a29b444282cb032622ac26488b104ae22a45888ff50db21b7c410845f163a129405680bb01c208f43e58c9318ea2b7c59087e7110608741a284750e0a1a1c39e89ff188d1a1e00180010e9a21d434386be88eb170c45a88b10a2211d42ec8e890e9a23027fac8b10b8622d412b8001000629b444282cb032622ac2648b1118d223142bf90cf015a038411e8ced0f9631d42888b21110640242ec88b70e9a3fd443a50cf85961324007800d0006000407a8ac3163a059c45b8821068e146c862c7e515be2eba634c5c3116a00040018a6d110a0b2c0c988ab099222c412b88a7001e003435a83030db631a411e80ad01ea059c1a387e3153e2c1c0a78ee298d30b2c7944a6d94da2314000800318d215d441086e3032622ac86884550b8622d445883030d6a403612b90ce9d031bac4594c698b8622d44588a6d118a0c0c35a81931156000400184c904ae31a43a988751d6e1afc43b8a1d047a02b4254845308be4034371882098d3170c45a88b114da231418186b5032622ac00080030992095c74080ad047a1f3c63a8a491106431425283a311be31a44f9887498d331a436750c5916229b446286b50b8622d412b83031d0202b411e87cb0002000c229845f10421b8c6824e81832622ac264800f001a03d407c8b1d0952059c2298e80a16f0afc41650a38cda1dba740ca6d118a000400188210dc6170c45a88b106061ad40c988ab04ae3a0443a900d1d6e1afa806c6b517753a060018001054a20e40fc900d069129b60c988ab0002000c26488b10afe1d243738d6d0e8241d40f98a6d10ea428c85b80e101763a042ee50b7899222a4007800d01ea12b40bf89fea14722c435881931156000400184c90b8622d412b800f001a03e4056823d18ea237c44189f294db000c0008a6d054a428c41c5075842a00d4001800105fe1d04416857920e9428e270874d0d9e18646b6865f218a22fa806c7910fcd3e4e16582571a3a2272794ca210f9536be16583448f370b2479445738dd61c7a0c9c8b10b8622d412b800300021e6c43a86b10ae622ec0c985111b5e22147c98ff38016004c00784bd1f9b115c2474daf8002000c2e188b51162095c3cd88750ae622ec0c985110d6236bc41686eb058e1c6c3a488c51d6e0c0c50f8e8e9b5f1ac400180011fe6002c6d790088327000400185c3116a22c412b879b10ea1ac40c988b701122aec63e4f9385963fca0c9c5731176000c000879b10ea22c435885c3116a095c009800f0326208487284590a6a221424782cb1b5f12c45118bcc832715cc45d82171b5e064c2e188b511620c0c4628001000620b437782ff018e085401b8035001e12c45618fcb20420bf415f41938b8622d44588daf060623140008003105a0bfc2b988bb0f3621d406382171f26064c44286df175e2b847444f938dde13940008215006a41d26d7c57311763e4c7e688c50afe36ba7e6c4690ae622ec00180010f3621d445886b10b8622d412b86e316c222745328b0f05961b0444284b11f993e4e2b988bb1162000c000879b10ea1ac42e188b504ae003c2b08daf118a1b8c25e84571f9622147c9909e9b5f15cc45d88b1000600043cd88750d62031c10b85c3116a064c44286df19da02b4561419388d200dc01a85491f9a1d243738daf0e3642dc17b81930e82176c19383291d0310c402e4573800600043cd887511621ac42e188b504ae12e45e68877143a08ec00080030ae620ae005878788ae428a2b9c5c3116a22c44538301000600043cd88750d623a0462f84b902ea2f3444088370b6a106c3c3882b060621e45558bd108aa15ca740c00100063a0444288b10b8622d441686eb05fe1e6c43a86b104ae0854288900d116e38ac7f9500d88ae36ba740c00300021e6c43a84b911621ac42e188b5179a21e45908b4784ae412a59bc2cb0112149425a821d0f8a1f043b8888f08f61a6c5d7479b9162170c45a800100061e6c44282cb201a095c68e888f21e634523cdc4cb11623a043a388c50d6a170c45a88b104ae403445d80010006424445b90cb1d022cac1648747118a12d404481750f3602b40578b37168e16bc2b085650952117c4104b479162170c45a8257106a1f0410f4b37914e000c00085131e32208422f84a90ac23b1c50385b3166e2d1a740c5c3018e3a02865c5c3116a22c410a80350006000417f8303105a231437587470e82162483a479ba01a22ec0008003212222dc25a80890b8622d40ba88b104ae085401a803901a61e743cd8b21143a087411e82c705fe0c0c41688c50dd60afc3a3871b0e8213e42ab5091898236fa83acebf058940362638dbf116e41d42888089018e22c42e188b504ae085c00180012196424410e8b21201a22f487d87530e9a221446286b506061b6c56350fb8da61b3c31882a6a123000c00082c70596) (ReplayFast.packedGroup 6 0x208422f84cb078e12a41d180ad11be034c78b88c2a20f00040018ea110e21e1c45b88b5045a38c459b886ea20b0bfc1265103860a289a865c037117a308c45f50af84ea22ac840805c9ddf00dc45e800300021d543a7888520622312718c05d099e4202116c0010006095411688c11d4221c485788c51c6221bc13890cb115938c602e8003000238c4446874f0472031c77750cb80060004718888d1cbf1d3c72f4e318002000c12a8ea110e209ac13688ad115618d48598e30a15f00040018255045a2304750887100ba00d4007800d002242bc86588b504d609b445688ab0c6a075412480f301f2055c270818ea197432c857c00100060954750887100ba08541269103215e20e2881c22d1182095401b88bd0006000431a88df212a40c444290ff8eaa1b4287dc74f15c942be13890fa9d430854750422d84aa08540078011215e08b4455825500ba170c87f805ca2031abc45f50ff842a3bfa116c255042a003c0018001002209ec13a822d111942be45a826f046622ba116c8af215e08b287dc0bd115543d60a281470e59433e21b83e2a197170c02e50bd851242de05e8af6963b02f42648b1c942b1b7450545c3861e22ca01bc0030002170c46088df006e004c0088661216e182c31e90bd0da21d5445a9095142a20e285ec011002642dc305863d000600042e188c111be198402e828f051620e445a8a158c4607e450a868c9cfb1d4c73e4a158002000c50a82ff11be198402e885d153e20b419288c520fb1b84359872a96f307bc0d44a1596f222d401b85c31182017400980030002004446f8661216e182c303863d0d3e41f450a828f21292856001800111be198441c81a903f2188c0f8868d10c231e46f58a15118941f60008003219e21c402e82150496094c12a8291051e02b4437883903f2188c34688610f3e42f4367875320f942f625884dd09ae22ec45b81750112034a85bc5c30c5e23025bcc03700ba170c4608215006a0a2c3aa824b049a381436981a900ae07a41b780e3098e063201bc0010006170c46090cf10e2017410a8037002600e40088885216e231437090bd0c821864318883911be1acc33390d1105a223418790c10d3e183c15e8b79109542de83280030002170c46090bd11be186485b8839110a1904867887100ba085400980112196182434f86610dba4344446828b0e9e092c879c73f21db07c40d450d183f20b2c6fc50cf80ba08540078011050a08ca865c0370072196a85ec037002600e400890eca16f01741478e050c6242ce3a790949d6f2b7c3f245c3917e000c00085c310723adc87a90998d5e41d635f8f639ec621fa837c1a904a5419602e832511653ade10a825504e642f2458c72902a22d6a2e1c0030002237c35785c3111a22c475b905d8d7a3fd67fa887e830306042eb4ff594923afa7b1ca4914493afe3308e6d8d5e183a634c6610d1922c602e82870006000425890811a4d170e0008003116221c446f86af00ba09bc2e184b118d20a34693c86f096e349a634c33b0c664252458c05d042a003c00882810465170e360887f1492000c00088df1d6e289202ec8b1000600047fa88750d6231a42588ebf0d8221dc50e823b042a01741638001000622c42e188b5105a0c0c46286ef1791017600180011fea21d44588c6909620174457882d201222143588ebf1cd91fae7b187ea9feb132c634cc691fea22c2804c215001e00446dfc2e3046931a602e88af042a003c0018001002220b46df8235058e0b8c44290f31a1636fc02e88af0002000c2e188b5042a003c008823511760b1c1198ebf111e2254587877318d2230414d829d10723bf44374e0d858e305a6dfc5c3116a22c46df8303118a0004001905d0e92221432080030002402443a8ebf18d221e456f805d115e085400780111c1a08d282ec003000236fc45885c3116a20b418188c50dde0bfc62350098002000c45885c3116a20b418188c50dde1d3483a4dbf9d7e36fa794c58320c93afe02e88af042a09547504dbf80ba22bc2e188b5042a003c0018001002242646498c750fce220c63488c1046608d414d82c71e0220e2634c215001e004402e88af0466170c45a800300021afc87a88ad053221bc63e8d269623146c36f86fe946f115428d847a88eb0c9c15e419382160b1202ec1931156133402e8193115602ec006800f01ea055c01a85c308ea416c7138153116608541624a239dc22d82454c0f520b612a2453c525213d017602e88c50dc2170c45a88b100ba231418184751176064c12b88a70b8622d4458805d118a0c0c23a86b5006a063c0c988ab04ae003c00680f5015a08f4649889d0e56231433688be914f1ad445588a70006000425884cf10ea1b0443b8a9f143a395c5838ee280bb42fc0008003115216242c8805d006a3afc10a882d064e0b12454c1931156288c6df88b11fea42fc23a8035115200e451b82c7162231a446084cf0e8e368c3a0871b13fe39c42ab4c69832622ac6df8c69116d36fe2618dbe98d311d445d88b10b8622d412b84b3216528de4588a231fea170c23a8035031e22d412b8003000231a48658875146e237a6eac4250c1931a623a8193115622c42e188b504ae003c0068003000231a411e80ad01ea12c42678dd510e931a645d88b5000600046498c750fce220c1a28c6910ea1b0425884b31a4f)) (q (ReplayFast.packedGroup 6 0x227444f8a5b161e35a42f386bd0d160e142588e0a85a7417c0008715082218f46c582d315ce010442d81e30c4e08bc12a847d978e3a3a169c70b0e2a04c4161882c845b08c411a829b033d08563a48c1a81a30b2c382405d863600de1438250806b2db423e400d81860932001c31b2045000602e8003000200342588035115e00dc14282831a4e21d201bc0351d4222ba01ac00d006e00d201cc759200d00de01b88c104aa12c40018001212238c445b886f01a209c413688bb115a22343ac8dfa806f095425890ae806b22fc01b88bd0006000401c8875001a00d425b88ab00ba12c4840828d107218ac35786bf10f22c6455c84771b2100e601a800d09620174001800101a222ec01c88ad051e237c31a90951dde1b5a068c05d096a22ac1488e30807300342588039006e22f400180010daa1b4c3a9908d110900e601b88bd006a003402e800300020a44145886f116a022446f8ab90c3e1ec43f28f131d1618f401c81f9036e03441a540398006000416382cb105a221437587530e3100d600080031055004e8748ab8802318a46ba400f87f60b4a006c8bf002608b401b88bd00ba000c000800d051e0a34140887510de21c4611887916421e1c86b400d806e22f400180010026017411680390022117c10a88c5001a22ec2ba8b1d001e0a1443a8c2310fe292441c861f0d66131425283a31679003e001800110de00dc45e88710562424426388b7094a02241d18b8e801b08544628667042a231435988b3002600dc45e805d000600043f48561001a0a148048875110a308c36d8c1e801b1fa401a85970072416c10a88c50d66004c116805d001e00342e180bd099a03d23f4c215118a1acc008805d006e22f400180011072187c01c8013045a1fa42e1828510ea286461147e99f5e01722e1c001000621c401b88bd1072187c43782b1212222dc044908e842b004445986f100ba00dc45e8003000220e430f8039116a085419285890e821d1432f90ed04a602f44378aa711761fa42e182c71a551fa61168037117a000c00087e70fd22c3c6b486c51bc22304325874711092a9e01c88b5006e22f400180010e9a1d2443a88851846192c43f8d691bc1170e00180011dfa20e2008c8b30002000c410805d00220bfc19288c50dc61acc2e19091116e1e8444d8b168f43115468245c38002000c371822d119a21d2008c00100062084009822d00ba085401a800f002241ac08887a10b8622bc142900910ea221435786df160a0b1c11a45c38006000441c8037117a170c5538e8a8f43000401a906b0222000c4108037117a20e430f8013045a017431e87a110e2170c3e28b210ee221e436288c10522424443788b70112115451b847b110a144428986eb0e2e1d4c45d47a18002000c01b88bd20121e822e1c003000200e445a8013045a017410a85c30522424443788b70112086416382cb057e1bac44245c3845a085474082c4807300dc45e8013045a017410a80350006000419d828b04fe0a24143887510e221bc41c861d18461abc849887910fe2aac56f8a490b86231401c8bf110423a04416830f20d6044444c82bf110a0b1c37f8511162a146c7f9506b80ba085402b80c320dd3a0601b88bd0006000443a86af1072424c8358e81110941ae01b906a97e3000c000801300ba0a2c43a827f10e20a244378037117a1abc1438839045a424c6118879164219140018001110a439486b45c3806e22f400180010b861e8632288848b8701745c18bf120d900e6116800300021a6c36d86e31bae221441090d5220d004e3d0805d042a000c00085c3118a0c6c12590b3219621d487c8013217e43ca009c22d006e22f4009800d000600e4000875111be06a46a1805b074611441e450f98f42170c46290b3219600dc31b50cb8006000402e82150636092c3a781a903e2309c4164e198e9e3862859c5c3118a432c460863521663882865c037117a000c00088df0c3644047b190ca8b87170c01b90f91179170e00180010b862212884c30f1039170e3d0805d0b8622cc10a881ca20f43940054e7d963217b2668c75b06d51e8645a800300021e8443a8e7d212a20e41168037117a189c362887f1ad207e401b88bd0c4e004c0068cd1006e22f400180010746350c46f4cd187921104668508b87560f22832c5750a093ca60ba80d29cfb08b400180010f4221d430c86c510f22c6401b8bf311791e8600180010f4222ec7948e7d11093ca63d088bb0002000c7508871116a00dc45e8f29118a422c846909520ca18a441c508b916a1e8445d8f29118a131c00080031d4221c436b861920cb1b6c01b908b11793ca63a688b300ba085419286ef184e092c3a081f11e511e863d08e3111551e863d088c50002000c750887100ba1e1c45b88b5045a0854832824d166e22143a386e70da6126c3a0507b89961b4a3d0c037117a1e8441a8c7910ca22fa3d0c8b500060004718886f02ea1e1c45b8ea110e2022401b88bd045a004c00691090f4216cc22084cb078e0e8c46f8b8f971e230a3d0c21500ba00040019107110a1e1c45b85131042117c3748511116a38c443781751d4221c4044822d0ac22b3c282910b0f42034c056882d049a12bc085832120f5442e52484cb006e22f40018001094a0e8c46188dea21308b401b88bd0026003400180010b5e16d42b085650882) (ReplayFast.packedGroup 6 0x443c48689110c361a943ba81d3120212341c2834d0c7e19846a6891d0e9e1d1c47e89190dba3a9c51c8b191122217c5068de111e22c2c4764d4d8cc2443c486863f0c361dd41a6806f00d2444481886b3194e246444e889f0eaa31e46b488fd1a9a37841d18d84a21f1a943ba81d31f0e2402885c5950951074e887803308d2074c88a890d00de01a41e783c70c3218d41d188ed12222f1442586612215444e488911122261acc88bca49113e329a88ac3790741444e0378069078e0e8c4618910a2231a94037806b009e00cc2b085d71212129459e837d07c5443e0e9863f12192f2e607871e967b1a9434f8bca83a717846c58033009e0f8c488834d0eea1a9434f806f00d601340258b3d123219040e989090bae1d342b0891d0d66329c44d8adf1b36146c48288f9221b043428641d3967a246431786d512221984037806d00d201342928d3b111e0f3c1e68c790bf20e8c88588ed051e06b40e9510b8c46184259ec34d0c5e1b5412a89110eea1a7c03780690eaa1d4c3a388fd12122474359910b11da188c0fc83cf079a17d41d1871f167a0b1c4288773068a23541818f38a21709543ba869f00da01a4026804b009e0a3c14d82a511ea06b47b588e90606074c59585f717a50d36367862f069943e63b5885e869b1dd434f803100660d348778918869b0d343e6c91d121a40c4488434d8d9e18bc87c89190da61b3c486864b069a23c448886610f990d36486834d21f2246436982550d9e186432588f90bd2441e42387c717aa440682588fc97ab01b40358bd4869b43e434f834d19aa1cfa462c6b711891f364868911052e0a6c14288fd11da23d46f088490f990d3648c85b712121b4c3ba86a5006200bc17f834d11fa0bf414d829d044e23b4474849103f224047d885250ed61f9287cc6cf0eea1a7c01880330e2e17bc32c50f3898e16da877c6590e2d439647e8d939b2623e286bc57f1f89435616b88f8a1a70dbc18a82faa197196438f50bf8cc61caa859cf8f0d1542be43c86e11a09425602f8a26a12309cc10f508f843e3daa846c0711b15420604f8490a0df1d5c81889188f1301b40358788a0db0c3c835812d057541ae13f8230a0c30b8c663505f8c7e18ea82dcdeb131541661278b790499415600480a4a08f08cc1178139208d414e105822f20a30b7c1708040a08f0794020501d8c4e3b02807c213110d402614d829d0049401e083813e9fe72a643464fd188ae3f427ebc4670b1604242844fd1898212327afc411027a01027a6c20b1cd13c9609581108f53207c37184ef1ffa1cb4211814902361ea2789c2e50e313bbe38d87210d421a8c24a860104693b2e52d85ec8fb30c243ec877c9d6b0c7c3a04ea191ea00140038886915f178444345a18b421bfc2ce8599115d16864478895161e1dcc36085a1068d3a0658390f5140d39a604f82309cc327c45298c069c6311648308ba09c1723a4003800510dd376e12b823a9ba705cc29385ae9ba318c4537c0310066196203bc23300ee2b92000c00114dd372600090509b1f00048294a6b800229aa695c00120a9349e0008fd6987b00048074ae780022b9a576c00115d90d6e000835a983f00046ed4c1b80023d32604c0011ebd2e260008b8897e3000479240538002014a028c00100a1005e000801695ff000457f40558002015200cc00100312e3e0008eb48037000400d4b8d80023b2a5b6c0011ba52c5e0008dd095cb00046e4465d8002197255ec0011719233e00088ce954f000455e48538002214a517c001145d01060008040844302241638220951704f409882c0918b096482348c19fa221fa45fc40507c522f626c80a291770e142f348b78002005c00d8a80916b136407a48af868e39a43f34863825e043a23ec30f10590b4e416800110c60b4c3a588730eaa21d4356875710fa0bb46c5820b0dd620bc11888af113a2c3c45a871f058604b4573847c916b0004375820b00a204ec45a8111058522d60008d8b10a614fc0cd800b187a216a457c20b0d5a1bac877486385a60bb41a9882d04163022169c00105da014c16988af0526080c0ef8862915f000416982ed00a6362c45788b50d461c640ef84110406010432c813b033208da45ac0010036014c00a8d8b045e08c40ed813b0406374c02081c303322e4420483c8915f000416982ed00a61c8438d90590d461b9c101822f10e6070c572819910ea11f623e885a85a7000417680510032005c02988af05a61c6c3518a8b11590b4e0008019002e0b4c45a8209049d22d600082ed05a60dc46c588b5115e014402988ad0e322b9c208865903c608bc11b86a9116e03b475a48b7831a152405242d380020bb4457805100a60a5c13f8875115a0b4a45ac001115e0bb4028805306a20dc414b827f10ea22b45a582d38e320b4c4398315105922b637388ac86a30bb41a8813702661c6c459c6a3046122be176836906da0a5c14a8875115e04ac452882c915f000417680511b1606344578ae710b611f443986e7169616f43a048af8002005c00d87210e3216f435084ae915b1bac19c48ab826e0632415c13102211fa612e86b11cc11e1e1498d8e8b87106c80e447d8cc61ab431e85e50c4e19542e1847d00021b843318a5d05fe1ab400c801704aa0944443830304ba20b4446887104160b7437590d28b870004313801b002a))) (q (q (ReplayFast.packedGroup 6 0x11e47fe84ef0e521cb41f6912ca26f0b2c831513585963fc2896c1491e1d2916872912d11d212dc2349135148a44e489b513b920a15d488c513997d2190448c5137858e2fa448c81d3006200bc58286fd0d5a223c48e8b0f0ea21b1417e8619213318b484c4a458eea2fa448c81d3009a012c02786d90dbe241447c857508be2914355513591d2095413a827d04f609a447888ed11fa23d40cc834f04123274572512d806200cc5f4865aa24f1aa423180a50469304e474825504ea09f447888ed0332304a6f2c41b08521a2a5f4d0e50ea624543a4806b1bca01bc5f48561223313142eb511384363daa888c1f906950dde1bb86aaa1cb13142db50d58e220af284cd04311d94236037806b1f8b15d42eb4e7d811223a26f2c539019d2fa648e8de5121a1d5c47e806d00d2318c44e8c79161e2fa412a827904de23b4478819903b218646f5891098c71ab46534be99af23a3a5dfc26318c609ec5df45f5817a03ca0e9c91117d2074c48a85f5121a187435784b10d7a30be43c8b19185d35162588b7a97d317d4486803317d244543ba8d451cfa24242bf911312393be6119807115c939f60e989150d5e2fa448085f5121a187464d887f149200cc88a806f00d2446a6c9c4551df135162fa890d03a6245430e86af17d224043ba86a500de01ac2eb84a512120e8c5798c9a82d705ac2d74cc18e921c6a5f4ccc117d1070612981c1049933060e98c8097d312fc2fa8be9070a074c48a890d00de01a466083cd0746244430e8cd58cc218fc5ae4cc18d4a1dd425f849117d20de41d8908d1501316e73e86bc97d317d43ba890d0d4a1254421848c967b14fc06745f597d22464025804d009e1a7c35280330bc20f8c2fa851118b6141448290d5113a074c48a8fc512122cf4289891d120235146c94c5b8ac2335447e85f521aa22740e9891512221abc026804b009e316c3308ca71f8a24744848589120a144c4808cc51981364e62d891103a6426448a4cd5a1aa22740e9891512221abc5f489190d4e1a7c6538d93123917d686a889d17d22464353869f0eea3f144848b3d123a439486a889d225a1dd47e28909167a247462d81d3122a2444357806f00d20134025804f0bea15842c48c5f120a23a42668d63079e24041c291188beb2444896866118b6074c48a86af0bc2362c35285f5094a12a41d180b70c1a358c4748a49120221fc63e45f5a1aa22745f48919225a1dd47e28909167a247466a869f0e8a0bfc488866118b61f9c0e989150d5e01bc03484b1099a1af4474887f04f605d452483470c1a0b1c1d1871f0bea0f2259ec1d3122a24443578033009e17841f18b3d194d3f163ba81d3122a24443578be912323f143a4891d194e13148884fc59f8a435c89351318dc21ca2896c6191222074c48a86af21aa227482e85f10bde074c48a89110d5e2fa448c86a50d3e01bc03584b10eea123438b8901096624242eb8749224f1584653891ca1ab074c48a89110d5e01bc0348c79161e435430c85f10d7a12c488dc9fd078d43565878c7903a6245448886af00de01a462d86bd096233864fe83cc98b724440e9862112292fa63ba8be8987304341614be983a62454352806f00d6446c5f485d71212435461c84b30972240447484a5012a449a61ccbe903a6245461c890119c224343138be9187224040e9891519c2243462d8a3910fe3596611891098b71a945f48c391202123462d8ce18d4a3d5261cd0d517d2446c3528c390bc2362c03884a89873446c035806f17d2175c484852508d2435404181d3122a00cc486911519c230e4447912d08f62aac43c86bd0d2e3592896c1d3122a4354041911b00d601bc5f485d7121214940198469222a24346708c39111e1a6c6b24c39902a2c3c61c847aa1ab074c48a86a7226223a4896825504ea09ec47888fd21aa08c2899cc210d8144b688d8be90d4a12941be84a900d601bc2eb8909092224040e9891509661a7c026804b009e362c03c8509225a2412898d11b00d62fa4352806901ea02dc252912786fa362a3c3c06d00d601a4026825501e602d447a81ad04ce098c12e88ed11fa1e1c4784be980960134027869f0d4a446c01991270bc20f8c2828905096213344749131225a2fa2898c1d3122a01b4034825504ea09f447888ed225f066431981d8a25b146c0e9891512221abc5f186c0a25718943075127a24e243425881d3122a19146108b7aa24f24340e991258c4e245288dd11b123a1b6c89284b1224d44a635382870499449e0e98915123a1ab42b08d7b12221ca444e8b0f13d544960e98915223624743568561224a24243318ca71af2190444e889b113e2c3c56f8d690d7a366c2d2868aa24b074c48a911b123a1584352804d0096013c2ba8905224a12347aa8385121a3f563568fd4a24b074c48a86ad1202448e28d8cf2a23b1a9c34f8e2aa237446c88e5121809a012c02785890afe241428b8908a23f146c69d4bf78c4e2fda6ccc8791632366288ecfa50afe2404484852503a624544888be3118d446e026804b009e0e142c4857f120a242436f8517223612c425f890108aa314288dc5170dbe0e140e989151af22ea448685f11ac6244448086af223312cc22a8d609753192c5d44e7d9cfa21e20e9c4cb03a531463208c50a21f1ca46c2c89d18f237aa6a6c51b0df50d3663c860c83a7) (ReplayFast.packedGroup 6 0x16dc47e87b3122a34643568b7a9a33033c484806b00d212c425c8d18a2931ecc48a80cf121212cc42189190a4a1ecc48a86ad0db62dba421c7b3122a033c4848843120212cc3568bf6908716dc47e82ed0eea453c537871f22921a841c28843092929be2f28a6ea29f16dc47e82ed0eea1c8c0e98457091a0e141c788c922921aac63dc6eb0e0e31ea8a4c775019e24243d98915009a012c027871f0dd224142b28fd497db2c642f54a4d8012028a3d9c9110b6e23f481889190eaa1ecc33686b300da01ac5268bed06e1293612a828b054223d4476861f14994516672872a9af714946cd45b79af616da639c3fd07ee16d2612c779003d16de2db8c730c3217940189145185a2454488861f11da068c6125145a24a186489cc285193d31ce63985b711f244e448a8bbf10ee2a7c8a7887915be452289cc8f9227216dc107823903a61aac8a888a1106e45128a8c20f03a61aac8a7c0cf12120134025804f2282117c8a75145819e242479c817522892cde1368b36a273033c484804d0096013c36c86eb0de2246448291390aca338a8a7c9050aca1ca28a6c4591209452e6468730a293074c8a38c11227224628a3c6eb182145160678909009a012c027845f08ae24144808565096a450e28985aea283074c026804b009e1b6437188f9120a44f622f8c10977f1afc35e84b1177d44e60678909009a012c02786f1120a44b628b8da0a1cb09e480945b791ea16dc47686631222425612f86b50c3e183c4288c752151423651686aa90ab198c42a8de096ef15945bb506f88c61aaa763c89d198b31e443245b791ea16dc35a891504c627c443b8a1d04c62fa635a90a88b6f16dc5f48c7791d20a942678b0b22752fa62db890111ea0c0c067890900be12d40ba826117d215a42b58cc50fce20d41a38a071e3216d476382c918ed331647a82610f822fac63bc63509962aa44784be984c2033c4848175096a2fa444e88a1192620dc6e985b3088a110c842909497d31ad41818d7b0e611f360d681ce8b6f1dd419d8723019e074c025802f009e135c58586350d9e1b543b082a508ae36f467d80a314ce01d42ca86e90d55033e5f489190b6e240487280cf122a1d3466e87cc819f033c2db890109a2439463b891d08ae3d54486908d198a23f48378910a11b16dc48084d1019e115c7aa890d211a0e8c6a18910a11b16dc48084d1019e01bc63b891d08ae3d544868be9123201a41e383cd070a1864747887916323a9a7e2c083043a027c4784f0f95be19047434cb3821a2e8263bc5b7120212f489647a98d5a32aa067c5b7120214d406745b78b6e1ea4037806b009a012c02784550eea24142648fc48b6f1ea426485b68cff0c3c3c445b7996644f463b88fd227224743d48be9123201bc0358069009a012c02785b70eb224543ba8fc70bae423447a8561120a146c33f847b010603f414f8f0f227f18b4476467f8d5a1b6c4088aab102a2a7c43c888f0e521af433f8d9a996744f463b88fd17d2246489c891d0db61ea4037806b00d20134025804f096216dc3ac89150d5a1dd42eb908d1f8e15844828d7911ea146c22a8f0f1966204454f8d7b0e513c3e35686db00be0134025804f04aa0a547478f6b10f221dc56f881f153e28740a786ff09de1ca41678f0e996701bc035806901fa03ec04184a3196611fa89ecc7711fa2fa448c9139123a1b6c037806b0a5a44f437d888f1112205454f87ef227e12c42db8759122a1ab43ba85d70ac2329a89fcbe9123214b489c891d0db61ea4037806b009a012c02787750992175c2b08575120a115427783ed08f144f65f48649123131de3d484c918ed447e1668d5d8a5e1bfa63bd139123a447c48a86ad17d2246419d86db0f5211a4037806b00d201340258031005e013c3ba908d0bae24142b0851b08aa31dc6ae8b610e5a23d417f80bd050623e407a82fd041e38bc15d4d5d97d224643d49139123a1b6c88f891500d601bc3ba85d700960134027908d120a146c22a8c77177e1ab444e889b161e2b7c35f8baf122218946ae4c778ac211a4037806b00d203f407d808318ee128c47a8b61113a0f1c40a838508fd447e89c891d0f52447c1818bc311e9447e89c891d0f52031c88f86b51e71447e03587a909c22fa448c9139123a1dd403785d70ac21b6c396889b15be1ea4270806b0eea01bc2eb8be912320134025804f0aea447c482513b80d601a401780fd01f601c405451398f521324896c06f00d61dd42bf85d6a23321e4879c6451789435e18d87409aa719048684d4d88ce0434378850896df192c3138d528f532fa448c806f00d60134025804f0eea1ea448a84c721e6175c3a685610aea247448286db0a36244435986671b3a1ca259fc89d1136205456f84790df60e145b74a45967e28da3d4c8e9096e291448687a904f623f486b891d1a9a21e46b250d78ea2435a6a6cadf17d2246436d8775009a012c02784c5211a24143258d4c8f5312dc5f4891900be0134025804f225a44642b0857f0aea247448286ad0a3611543608c5310f221dc54f87a90e5144663ba806f00d64462896c77517d22464037806b009a012c02786df227529165f489190dba23a42348a45182612dc3ba8be9123201bc035805f009a012c02784c50bae15842bf8575123a2414356851b08aa1b04629887910ee021c555881f153e)) (q (ReplayFast.packedGroup 6 0x2a0c4788a6f0d7a2efc68c88fc94df033c484804d0096013c5374a83819e2424026804b009e09cc35f8a6f90f22b7c37d85170f9b23e437889048f13185483c88508347003c66e890c80231d3c772400f8c7e003c4478011001e223c52d878914de18fc54188e9054a3bb436a400f809e01340258a8311d21e245d38ce71ed6003c48e87cd0e9e23f43a389190c7e068c0e98a0b01a21b648a686aa974f1e24007891d0f9a1d1c48c80cf121224042928ba717ff28e44488da0974f1e245d38a6f150623a414e86d50c322fca5d3c00f123a1e243e687471232033c48489010a4a29bc3a788fd0c7e2a0c474804d0096013c7b5913b01a20a944478011802223b23e6c04f009a012c3e68f6b181e246431f87890eea2a0c4748a6f17fe3b9436786d31f9223f430c825505962e9c7e24bff981e24643c48a6f009e013402587cd1ed618fc54188e9019e2424480913b0a4a0a8c15288fd11da03443148d7694df1e245418cb08f9b1e245418ca511d1068e60686a303461e243ba800f123a1d1c537871683471e24007891d12321f343a788fd0c96068a3e6c9190f122a0c474800f123a19140d188fd0546312a0d1c04f009a012c7b58c6d11ea179401882570596068c3e688ed04361f0c51c86290bd11f363c48a8311d201b4034804d054a1f323c4c91518421e225dac2e30e3d1f5e3eb82d48f13003c48e8bb50f121d2c47e8915224a30bc5df4789976a245454188e9019e246432587650f12095414f828911da23d435890928f132ed406787651232192c8928915150623a447c8bff178e1e225ffc6b1216e23d23c4c04f009a012c3c48f6b224a245406789090d7a27c464d914e8f132ed40678765150623a4007891d052a23e418a8788976b24543138915001e24746078919176a2ffc8ab88f897ff2a0c4748d1711fa2ffc47682791ba1345e0678909096212cc3ba8901013e3f22615c0ad152f117c54b4bff8c8a2a0c474829917fe383413188f50412359443c8adf1856345a706ca8311d22ffc6e8d1190d89345e54188e9019e242437e86fb058e14947348900976b2464322800f123a0134025804f1ed62ed468b88fd1aeb35d444785e9141628e434b887f0d7d345e007891d009e01340258f6b176a246454188e918960a2447a90f30d623fe2625c06d00d600c401790d306e130b616387e8981f003c48e86e70bca1dd4018803321dd2ffe14c80cf121201ac25884b31cce027c4804a83a0962a0c48c8645019e24246168a391122003c48e804d0096013c5ff82c7181e1bec28b914d120a312c7b582cb21d223f2625c6ed03a6312a607ca831a2d2ffe54189190c8a30b451c889103a60134025804f0e0a1bf48a686d911f21aac105820f1ed623d412d804f009a012c7b58bff001e24746168a831232412c8834bff985a28e4541891911223832541d04b185a28e443f8911019e24246078915097218745418bfe981f003c48e86e70eea412c61688470f8e0134025804f0e2e1c6c1638dd12226003c48e904b0dce1dd4607504b985a28e443f8911001e24742f280cf1212412c3a389d7122a12e435786bca09730b451c889110fe211c3e38911001e24740678909009a012c027891922b624543a788fd22ba3dac136904aa2bb23e437781d3181a1aac69d914d819e2424026804b009e149428b914d1201456e25c8c22a2b31abc30e871ca2af0b5c5ea5155862a1cfa8a9c8f9009e01340258f6b01063ddc10e82c705960afc18a88fca2a3186c5e050e997aa23e2607cc0f0e3537463a382550da243a447e82771ba223b2874c04d0096013c68d82ed11ea096c7b550cb8dce1d2c5a54c858c36183a616c9110c362fca615c69716f52f9e23184611b15210e104828511c11ece3a5832e8f0314945d445b78dda1cf2042c31b1735003e3d98915185a30ac43c8b21009e013402588431ed61ecc48a86ad019e242402f800f11d212e413a85b711da424c62d821f17d60fec04287808b6f1ecc48a80cf121230ac43b8a9f0d5a23e45f389190db616dc57dc56915f516de00788e917ce1ecc48a804f009a012c4218f6b019e242425c8275185621e456f89190db6397443b8a1d0d5a16dc47e805f0c962dbc5828529058e1d9c5f288f5210a281a5f3c5b711fa179401880330eea0b7437590ca97cb01b40358287061e0d9a007c5b711fa01b403590e90db6246447c82dd001e23b414f915317c9003e027804d0096210c7b587b3122a43a447c85b711fa1b6c48c82dd17ce45446428901185621e459086ad00be424c10d821f18b6022c00750e9809e013402588431ed632144808c2b10f22c8458c87b3122a1ab48aa88f504ba43a410f51538f662454027804d0096210c7b5825d0b6e23f46158877143a21e459086ad22a545562db88fd051202f457b88f8990b130c642515380da01ac03487e9043e0b1c04183671a5e03ca642cc2b10f22c84027804d0096210c7b587b3122a1dd46425151985621e4590804f009a012c4218f6b0f6624540678909096212cc3ba8901190b115c642821f01061242615c04f009a012c4218f6b0f66245435680cf12123d944748c2b0d7a326c35f914f896232144804c2b90861ecc48a85b711fa1794018862b11da0a7c0d18c2aa293136407e467f91ea09fc33f88f890871ecc48a86271086246432291491202) (q (ReplayFast.packedGroup 6 0x24443168cd8a183074c356891d0dce42365f386aa9c231ba4708507983a60134025804f08a6115463086e91209412e1428e829ff3095c10d4fc5810612027cbc6e70eea1d1c38b4f3988ae1aaa790c77d0ad636a26ebc26f0596375c5d74eed899e0a7436a4e0d9232374632081a29ae3083c192824a9a37375c37f4c5d841202f482c4bfd97fa2472625c3e50705308610480bd0506093a609c4571482125257dc6ad15f52a263738a88981b13341e74bd58e960b745ea4a83911e34323b6c5251b361ab462e4221911e34ea0d1c76d0442003c48681a3122a17d614b8e828347088460681a31202033c4848525001e24340e9806f00d212cc541888f102a2c3c61085f5010611ec2408699070a1af430c83cf0c0e13341158c128beb0954007890d00d601a4119819911da09f413388e90bea23d2610c0cf184224223b6c1a31202033c484876d1506223c5878c4b122a30866108f3a9897088462588f519cf0a1463bc00f1d062432625c0cf1212303447e8a8311122a7c0e9804d0096013c5f386ab19d624745bb87cc977f1d9c2e14a83819e242460681a3120214940e9804d0096013c541476d819e24241108c0d0346240429281d3009a012c027876d15071bec71186d9211a24123b6c25511fa003c486806d00d2223c587876d122a09e447681991842076430c8bbe8edb23f447888ed04ee097c79c4221809a012c0278f6b1506339c11088fd04ae09b479c422199ce09540d18901019e242429286f50442366c48e874f189508866738c7704aa013c026804b1ed6068c480822111ea096c3b688e884430954027804d00963dac68d891d0db608e44448a9f111e1f04036806b1222199c39582ff1e7208841b34ce784aa013c026804b1ed6068c48a8c8184ea23a4266913a98ef320434c804f009a012c7b581a31202033c484852518ee23a45e8826d04b6205447e88f5111e374263bc2550ed92a0e63b891511f22a0c027804d00963dac0d18901019e24242928d71096212d4474913b19ce0a8c44780d111f92a0e027804d00963dac0d18901019e242429286f5103620543e3888f01a2366c47e891d15061d3c4768bd518960b1c1518f9711d135c663b8915009e01340258f6b181a068c48080cf1212149437a81d31ae2223c06888fd1c1a366c48e874f0d56312c22982a317a223a2706c1a31202033c48485250db21bea6e8c1a31202033c48485251a36366c48e4d7191f2013c026804b1ed630340d18901019e242429281d319ce02245e88a3708a624146b2c6f10d55339e3e08c77122a013c026804b1ed6068c67388e8992323a40358069096203d46a58f3898ef068c48080cf121212cc29286dd0df631be4478b0f226530360d18901019e2424292804d0096013c6378915096630347b588f9041e23d412e8d11161131c6044825b043931be6068c77019e24240d189010a4a003c48681d3009a012c0278f6b18e2359447484b5011232443038385155a359447481a31202013c026804b18de3daa648c00f19213596027804d00963dac0d18901019e24242928d7111fa034444787c11ac935c6151876c9acb068c63b804f009a012c7b588ed18da23d412c8ce78eda0a8c8804c778346240406789090a4a0134025804f11e23dac36e86fb111e1f0463b8c6f97d6096c6374a8391e21d3c1508c4a8edb133c89d41a38dba1db448a87751b7a1db448a81a319ce23c40e9802f01462a0c22e80750d5633ae37788f899cf003c4868c0f8c62303a541c911123a1acc0d1876d122a23a4673804f009a012c4788f6b001e243431882a1051e23f447a8a8305960c0c5328b6099cf068c3b68915001e2434600c4c11cfd23c6007890d0c6201b40348c008edb24440678909009a012c017804f0d5e33ac7b5876d11d212e45e68ce704ea21e443b8adf16422a7c71189051aca028c7bb80751ae21bf450582c711f223f437888f1057e158417f83150e5a24726b8c02f014601d436c86db22a624726b2c04b009a013c067890912221abc3b688e9097233ac7b58bcd10f22b7c711890508b2003c4868ce719f70e7424a47878ad22d4a3b6ccfb0346003c4868d8b08ba02543c38d65053e1db447e4d6599f6362c04a806b00d245223b6c04f009a012c6758f6b05962444357876d111e1dd4790476d809e01340258ceb1ed61db47d14ceb99f6068c007890d033223246758d19813e0a641194ceb801e243467d89110d5e033c48488e9097234646b884570d7a21e456f8ceb091a14446b286fa99d7003c6754d6583a6359268cc0cf121223a425c8cfb1192003c48681a30332244435781d31a32120c2448233046a09541638b051acb1b646b34d19801e24340d181990dea074c0188033218133ee0d1800f121a1bd40e98031005e00cc004839708b61dd424684950986028c0cc90c099cf033c484876d111e2c3c7b2476d8a221bd46cd80d10e0a247447e88f9058e1db45ea4cb385962752600c199180132c60cc8293045d30be6de807114cd303e26d8ba7854a1b52478c6f11965068e47681a311e22442541c7750ac236f426086d519f6299a537c3031bb523c6007890d0c4a337448a41a38346245448886af11da23c447a82670d7e21dc50e887f149221e456f86dd14de1bec11d82ff1bd6183c48e865f22421d12478c4570d5e074c36e8c6d0d56) (ReplayFast.packedGroup 6 0x240425986c110f22c841c8833b00d631dc1558aad148203d2556c0b71b150aa6018804f009a012c0198f6b11ea095c48a80cf1212298c48084b30d8221e419d82a90cfe44ec73e41a3834623d247ec7a51035068e0678909001e243402f8919009e01340258cdd1202074c037806911fa068c289890511f2132c70883cf0426313a47ec04f009a012c0198f6b001e243466e89010eea00c412b8a6300d601a43e08c931ff2087c5f582c7010623a447c84e30dd603d438d80ad0e8e31620d1c1a3019e2424018800f121a013c026804b00663dac66e890104ae20d443088fd11d202240ba8c311e2216bc3ce84530ac2034c0568f4891fb00cc007890d19ba017c48c84e322760a944768911006207e4027804d009600cc7b5825714c6188c63481b11f2e1ebc48e8a1d2151068e06789090062003c486805f12323374480804f009a012c0198f6b04ae01bc03484b1096a0f3447483a31d0624447a182a50e8e23b448e86230606428a02fc031009e013402580331ed6003c48680cf1212074c0d182cb0c7a2f543018901070a149402f88fd11ea298c12b8ff90f7a1f1459087c1143a1dc443c888f1e761bfc48a869b08fe11e40418c9091fb068c31e8bd51202017c47480cf12121494027804d009600cc7b580311786245413784b318de375a3e6c2911f39017e018804f009a012c0198f6b019e2cdc484403180be24543e6804f009a012c0198f6b001e243402f891519ba240431788fd019e24240e98031054623a425a8089176224640d185250c7a180c1c28aad17d52ec602f891511fa1dd43aa88f914fb0b74746403194fa003c486805f122a18bc47e803121fe2462018c033001e243431781d30062068c31e8be694fb003c486805f122a23f4464c2a11d0501b62928f1080bf017c83c890080bf017c47688fd019e242425988c9123201b453e891d1af21ab44888bfb0d7901b647e805f11da033c48488c9123212cc03688f5050e35e44888bb117f901b6067890909661ac4360887910ee2874590804f009a012c0198f6b00da01ac618821f043623a404182c7053e38b469783669193033c48484b3009e013402580331ed601ac2928bef10f221dc56f8b21143a23245f288f5181623a414f821f010638b43588d4a98ef003c486863300da01a40268c4b835a075a5f2c04f009a012c0198f6b11f22f941638d1a9193013c026804b00663dac23488c897df033c48484b308d2013c026804b00663dac89988c984aa320202fc05f11922fbc48c4c319642302e027804d009600cc5f58f6a97df068c31e8033035e003c48681d300622f9e0ce860497ab003c48681d31689232647c88fd17aa2474488804f009a012c0198f6b0c5a09cc87b405f809e013402580331ed609cc30c89110d5e3ecc43f8a4900be37ac48e405f809e013402580331ed609cc48886af1f6621dc50e88fd119223d411f823b029a21fc524861900be1f7430748c99c1a0c6c026804f0e961b9c605467f9642013c026804b211e00ce01988c9122a2f9c476867f04f223f233fc8c9122a00cc33f8be780660954007890d00da01a4897467f91da099c33f48c980661f3612a8c768067003c48687cd11fa17d448886610066245430c8d170d8a21fc5248e6d1221126613f831b049500ce48a800f121a074c01988c9093123c63128dea8933074c0378069093100ce007890d03a61f3447e80330c060e446c590430d46345c4788be711ea1ac4361887f149224446f58ceb12392f9e3e688fd04fe2f2e060905891e31f3447e88f1006700c4019865b0dce31ea478c00f121a074c84c47cd9a2e003c4868bcb113a226c5878be718621a8c47889150d8a2fbc1c2839d12021b043e690c1123123c668b8bcb113a2c3c5f38c7911e224442658ce711ea298c037806919c130c668b8bcb113a2c3c5f3800f121a074c6188915119201bc0348f2a91e324444788ca29863345c5e5889d161e2f9c007890d03a61b145f788c9872223248464bef801e24340e98607033244fa5f3c00f121a186431786c512292f2e68b800f121a2f9c48a87751ba224646188bef0c3218cc36288ed122221fc0fc8d6918d22f2a5f7cdd1123230c40e9806f00d22fbc24cc3cf079212641d48d6697df312c47a8be7122a1ac46e889191862345c007890d070a0e741c8890111921b0443c8aab1a2e033c48481d3009a012c02786ab1c22114c5f7890497cf003c486862f189623d4067890903a601bc034804d0096013c26586cf079e0e444648be71c221d1c4828b7712392f9e007890d0c5e01bc03484cb079e0e4446486cf0676033c0e98be70d5633ac3b04d17801e243406789091a2e245466e8901096a23a4869c29d1d05312e007890d189612c468b8915050a235a68bc0cf121212e468b88e89897312c83cce0d001e24341ce8b3d1f49312e6258e0c8f9b033c4848525009a012c0278aab08f211543e64c4b99ce2454480800f121a434c30c86330d8a21e45558c4a98d318f46344c4ba0f2033c48482090676074c026804b009e00cc70889050a2611e41c28be721d20ea462550e98412074c026804b17ce362c0d48c61228e030412986e70669434e67389151202033c4848209001e24340e9806f00d20134025804f20f23844482851321821b0443c887f1556292423c83850c0e0f240cc83a311da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12003c00f000d3b3e0078ece96db003c5b64b17801e2c5a32ec00f0cb92af60078abc919f003c4674b93801e2e4a553c00f154d214e0078852804b003c01249ff801e27fa020c00f008145fe16182bd02ba20aa50fc6af0c4a287c35f4e358dd61d2c18a8e35057945f630e85e698ff0a3463f517b8b7615528bcc00f0a8214f4020517788ae45d62618492a2e7116c22e8016a2e3027c09a81371cd21aa4248516f84de27ca8b6cbbb13e529ae04f8a6aa2d71b9c37489b4a2d3115c10786ef158615fc25e80c101861d14252843b187a2c941629167825e04428b2c28d1dfd458e2f08874a2c3003c695871922bf078c11a515d801e001c43a515b801e456c2c985910009456e0078ecf10e9455e39f8bd504a5454e0078b6d0cb5410e00781992086181c2079046a29f003c2bf86ef188e1cf419489ff229b1294256914b88c60312828c00f20a129ae0078e69046629ac8a4c1e1027a0be28a0c1e503c608da89fc4a5095e1334062513b801e1194020885307ba1412897c00f000e20e202fc4b113d6265435c86f5227e2734262913b0eca44bc02f513f896227ac35686c104f61334498405f896227ac4ca8e8912e6017c3a0832d0656012a89dd12f00be12c44f589951d1225cc35c86f50b2615fc24d804b0eca0cac39f8bd504a644ce1078984a25f12c44f5912680bf12c44f5805f224f1bbc4c2405f899a017a892cd3b224337d4345405f8b2212c44f589950d721bd4498827b098a1d9402f8740a22710dc883c45f0a1e2a5c2828b098262328a4f5c6af13d5017e2588b0913e6017a880c97312de231c4ba50f7a1de12a422b8463014943be03880c4964b1bbc23a442784b21adc30f85ed107a211c5388a1d0f6e1f1c3078613047608fc0d8821b043e109c0a6833f024a36a459250e9801e151c2a58040a1831acc8a550b18a7a1432854c3030e61428e84c89d30dbe26d284cc6db0dc626ca65ec6271979425e0078005000e20b2849c00f073a3d5430186071b6a10440f18040a11f182c1e7802303390f86219837b07c142360608252a0fb084c43850798c3a12cc3338c369947056c65150698a12100c548502b82ca40aa830c51b1b3540fe370872ca05705745675021820e0b0a805c3ab09493f2e13489509f2f0fec0928dab0fea0e2a7b8c6db1dc208627adc8791e6f1b946824ebb92b63a362598bf69cfb06242ee4e6d92be279c30747a18dba1e82716c4f309de052c0814e0d80460f1a6ebc31f063a3daa05fc0bf00a137466b4868c99c71b6c6cd86b519c52e6e0d28b9a9b17131c2524d79911e359e52d8bc09ac7198c4b24d418cda4252697c31512a5346e36e8d17a0ce1bea689c983127a261447b88c512cd33ae12b826b1275339e28785050262043a670c0b7171d337601d855e995f192c4c14ca380f2043a5fdc00f0e822fec39e4c3d801e001461e4c9d934629a64af8a6913713246330895e9903186c3064c7b9c7e267c28d89aa876f02dc05480fc87670ecc1db841298ef100c1f14c6f98da143c28281310812157a636c42b07fe1142634cba30a1e1414098840d0abd316605d84a8902712d40ba881317a131460d2824a989f02241368f28989b063c0c88133004603e2618c16317a9304e0f986789817287474a4c09801e001c002888497fb0f2c1e68407074129b65368bae97f705844ff4bf1870a0f2a5f7c02303b12f9e0688be5911e296c8a84bd583e22e325e1c0c309512ec64b48b3712452e360078bf0967b38fc37d4b3181fe0b12556cff912e529a64988b371329298e30c86d68fb30b2c3ec48c58c962312516c6232161247631f903e92331acc47a48ed84f223b248ac457224d23a635a88e88eeb12e43ba46778422327233ac00f025a01022acc67500b619da2aac555007a1562488c6db1eb52436033880e8fb30b3c3ec49098dba3142480c625205523e625a8f7091eb1b8477b48ed89723aea474c257195d2236139909282ef018c0bb477584f62cc233fc6ad0e51170e31486468557115c60442a98d4a2e3210cc66d20f9074e03385c283471b8c80540cf8dd64182037c28720d101ae25e8fca80d301e4810405f92e6013e1928984809b0f2c21683ce8097003c002800711bd00ce0078005000e2232018c00f14d100be25985250d8a21e45558adf1a2611e2007c031067600cc007890d005e18643178633122a23b476a891103f227cc84b887e805f00c4027804d009600cc7b58069005e09bc1368f37122900be034805f1232013c026804b00663dac007890d019e24240e9802f122a33745e1890111d20224035891d18da38448a08911120a19b435985650cfe3bca035c02f122a017c48c87470dce033c4848031001e243402f8919005e2454027804d009600cc7b58cdd120201a45e188e901121dd4368871b051e0b1c476821903f22c84035402f809e013402580331ed600bc10d8b211a8100be03488f9041e074c02f89190dd61aac163802f145a3132035c7e511a901a6034806f12021334035406f8062013c026804b00663dac47a825703462454531806909621b0443c8b2100be2464007890d073a2cf4609406b806200cc0d188e9009e01340258f6b11ea095c48a8a6300d212c486e86c080d3068c007890d1ac601bc03483cf055223d45318031009e013402580331ed6095c48a80cf1212) (ReplayFast.packedGroup 6 0x1abc03689a308ae12fc25480c111bd3b3e25f900a9aaf1abc356804f0d5e1ab489386af0d5a355c4ca828723d23b3c0d28d71130947a6357806d13460ea49004d578d5e1ab403689a323da0ea48f491ad1372355c900c4bf1ab1355e357806d1346002422b80f312be1ab42c985891aae46847bb81150222451c2a983790929355e357893104ea355c68e88349aaf15840ba84b90b6609d49008b210fca0d2c3448d56a40309d410d51e986761abc356806d134647b449883a901e6257c35c869713960b2c90085610afe16244dc89af097205d48f452018e82356425e8764a3fb069412951f986560cb400351f5892636d405151ed817a3c2c1468ecf15ff069412847c58b8216ec24647978b060892059c6e70d5501b6079806d0d5e257a036c06d04ea09bc12a86ad01e61abc4ca8931063602f48e1867722ca47f457f406d8d5a1abc05980bd12621e5c35889cb0f8a01b44dc47c58d5e1ab405980bd126212dc3cb86b11396449c04480c10d32000c4ca82cb043a1f143b8847b146e14444d7845f0a0a13142528fd786f6005a036c69900d91e5e34c857f0b1226e48f689ae8d631abc05e8931015a261435786ad1706265425b8325235a47d44dc41bba3b6164c8fc4141800e0eb40dd40b38d5e47f446f86af0d5a118c8ff92010b2612a426289b9065a1abc3568141042206bc358869922ca19dc4988287096e26540ba8b3713961b9c05985110a263f5c4d740b381122f4440d87a501a6436405987970eed480600283ab23f147fe108832b034a42328fec6af0d5a1a6423083a9095612bc0dd8a97099a13142b0806f135e24c44dc899523f7144c40951f9a3b6164400246ad8d5a1abc4e651f785960d1a8facc4f21b61e728f9cbeb135147c68f689a8a3df32ec43c4ba58c7e2e928f6c5131e2103ce35786ad01e627328f5c005000e21ca8edc0c108c612ba8ecc3190062082413f8317187a093a079c20901e60cb4061824d0502094c02b81a881e7476c079516788c6237a079c20922ce09341408255168603cc8ec86af126226544a4857f158646b44d189cb096e47ac3a2865f0c5a07e43628dd190fe19046e851eb8d5e449a8ecc20922ce2d0c07986af23b215844988995137216244d7912702ea12e4357898523d60af28f3c591171947661049167049a0a041298b430d5e1ae48ec912723cb1d943a051d98dce43b43a251678d7247648ed91e523ce459a8f5c697058e0b8c4e591e98a2e333a8b3c6ef018208248f48589058a459c69651e98dde1d040678764a3cf1bbc10490baa3cb1abc4c243d987b210fc2038382a3c318b44a44e158dda38522e9c4b90c5a174c8cb51db8d5e013a8ecc4c50afe03048ec83ab094a118402a51d98d5e15fc1048c3d065646b48ea89cb129218b48ed899503f2478432f864123b2478e6fa868ca3c31abc8efd0771309477661e832b01822f543a280170d42357a8edc20904fe1d441258bd50e85476634b86fd058e2c944c2420583ae07540ed8204a3af0eb402a51d584120a0462851d380820e7c24651d195ca029401d819ea39f2b7c71151cd9b6612528e5c1db0405472626a90e909212c360cd90470c1106ee7678461095d03ce0798c210376118400c45d3961a1b120ddc6af23960a0c1048eff065a0cac0258591017a308407984af075a0062079d1cb23920a0c10480b501262d0c127824d065a00c482c84630b220204257843b01e606ec11945b78eca1cf2079c0f901e604ac0c781130ba616da8e5d1c90d5a262a8e4c6af0d5a27341418209064a3bfa83bc32520ed2ce659c85b0a38f07a410151c58e161d548e2836d06d204dc15182c1057a383c0a982130a7204428e2c4110e16077c5458040a3870a2457b51c1813608c28dfc4df237d46f635686bf0d7a326c12a84b1136e46f44a3826704f225c44c991bf8412308405e8eff1b8e2dc401851bd84aa008c8de899304c625c463f8c21017a05fc0d28b71171946f60118b81031202ec733809b237a07fc1008c3d00820eac2be844d078e10342eb51bd80462e0405b81891cce026c8df8723039e46f41b382d7130546fe0ca804110b6113c1d4838d078d46f60118b8101763f1c01881ef0756113419c83cd037a409a8ddc4b7179946e635f8c9b04ba09d44db8971236f2c744974f738a3613ca175c2eb05d20102740c2cb0db61f9c447889d068e3a1c5d78e8102463dca8dac46508ce237a8d9c4b308ae268a8d8c291051e00928d7c4c11ab133062a486e7198146b63738749188d46ae31a84d7051e1b528d4c6af0d6225ca8d3c2810412411a8d2d1a5124e098c49151a584f609a44b450398bbe40e42ea51a38dca25fa8d0c2c7160626128cfc7190e2e1544695519d8dd61aaa8cdc62d208946666018f8ea21f19b4887519783f23ec28cac025078d464e2a48214a2db1abc8b6519185860574088518f849e0cda8c6c2db05b201028c5c2e705ca01028c4c71b0e2e0b9c573518787a6289a8c2c30f0495460e12f8be8a30302547d14f5f9ebe251c31289c09ebf18743158948801f003c7af5009801e4022823c00f208d414e00790529b83003c6e04001801e00026e4c00f1b91363e0078d8e9a57003c6954d27801e349a573c00f15cd2bb60078aec86b7003c1ad4c1f801e307a60dc00f183536ee0078dba9713003c5c44005801e)) (q (ReplayFast.packedGroup 6 0x49ae74f92698dc2274a932d26524cf1acc35a8972a4cb1a644a789cd24c728b44bc4c5b809e15842f68c5b107a2a7c3969261a41226a25a0cb4113a1497e41e8a39153e21fc39686bf13a149760b2815d0a0f141c350850aa4b7262c4c1903113094966096810e9f0b3e148d75257930e013c35e8dc510ee261454f8218a4ab274c88789caa4a7301c4e245eb8bd6260a01ac0350d79494607c80fb026602a2927c9cf129a25dc4e5924d8cc224022dbc31b0b6d492e3748aa70e3d4926175924784fe08ba922c3c124870ec42525223a4462682920c9c31d4e273a91fc2951cd148f610c89ca9683270c4e489cf04322d04753523b94a63aa291ad2352472316c7b052398cda270291bced50d8948d6395889d14b62c3c2f686bd138548ce4e889c7009e316a446c04f111948c614d822e884f271448b89cb129a25dc2138962a45f246c4a789c7139a25944628978a45b08040f3522b90f221dc58c8a9f194e3aa25b9cb730e5948a63968b410bcd489e38f871705ba1d8a912d0311371488e29289b6a44308bc11a82990149487e4e989cf1faa271290ec9a113523f544d2521b8f26250290cc6f10a160ad438f52178dba485650586fb131a14944c85211a4222582909c04f133227141378e60a423013c4a8895d13b23982907d03110b540868289020a41b272c28d89aea14f013c853520b8dd6084c1624f3b809e3cea904c4b30aea26fa51ec46714793f760cc8293046d233e3ab8fdd119d481e2c0857d23d54816203840d0bbd1c76027871ca40707fc18b836ea4030da41b68289031936fe1058dbea39b11647188db30a193d460278495091a020c2588f51043946a629f845918361c5c573812f027238c48e6850c809f013c8d451ff80820bac8e04ce984de33a450651ed881a0baa8f3c6ab041a006a8efc4a5095a11842318016a3671a9c11951a188ae45d62619080a2cf115c899c4c317a6027c248840d16da34ac893c195046d394605d8c3c9aaf1d0c3a286e70ec90c363ef830c9a9f192c6bb8e229a1318fc4b84bd388ae027c8ba476b8b26479a358c0b701011abe05a82b08d5b1e4c31f903c8c73057c68445a98c5a251208cc73f064a0cac84b40f38d520064129406d864a0cac1969096809f1abc2d489cb0c72144408c80f312be01b44a482730d5a1a5c316804f0d6226543b589b91ef2145c36289af10f21bb422f85051c2a2b7c3c583d10cbe2f4c37c863a97a71a5c72448db8106415a358c6af01e6257c2d489cb0d2e0b2c72880f30d5e257c2d489cb059601b446d89488b531abc356804f0d5e04643568b83132a01b44a481f90c5a1b9c31c851101e6257c13991ad0e8a26e432f8f790d8a21fc4418d690ee6410434685a90c7a2f4c1a546398d621abc08c86ad1a9e272c5c189951aae26e47bc8639135e117c079895f00da2524139862d03f21b14441877311aa3eb449846b18d5e04643568d4f139618e44d7845f0dda03cc4af806d129209cc16391a1130a083c83b8b250216012c21d8437095e1414358853f1345353e35781191aae26e47bc80f312be01b44a482730c5a353a6abc6ad0d5e18e44d786ed023203cc4af806d12921a5c0018995224e355c4e5512788be1bb48d68539044a40ac1958505086e012a31cc6af0c7226e435691271396013c8d651278d5e18e44dc80f30d5e257c03689490d5a1a5c3b589951aaf0b2c5d7888f11b71f0446d47a7817a132471384ad188e1cf419689fe8ed7449c0014639823203cc357895f00da25241398f790c7221e46ab46398c72159c3b586af02321ab44e58b83132a3de4079895f00da25248ef82730c5a1b14441877310fe35a40fc865f2082168c1a582c91f1d18e635781191ef203cc4af806d129209cc35687a71262355c43c88810c7220dc4e585af170605d44ca47a78d5e046489941038efa1e9c0815133817a13342568f090752459a7bcc4b1097246cc7bc500b8dde0b1208cc0f30d5e257c036894904e61ab434b85610afe16244dc89af0232272c28b863910f2402c4989133132a47a616589d5175d44ce05e91c31309402e25c8d578c5a1b1231cc6990d2e2b7c40f86ff09e20b1c4c280ff1605046635686af0b22164c025832b0b1226bc2bf89b90ac203cc4af806d129209cc373862d02321d2c39f8bd50b5624c425c86c510f22c6440f8793138218e428888ed95121c6c1788ae68c731a6434b84f101fe22644c245ab817a0a24128411980da1abc4a486ad0b22164c025832b0c5a1b9c2c489af0afe26e4079895f132a23b4498900b0232144428989a308ae130c2468385073a236c4e087c3147217b208cc6af01e6257c35685910b26012c19586e7132a402c036894903f215fc4dc862d0b1226bc2b082730d321a5c08c8d570fca217c1a588db0b561ef48208d870fde18e4277500b858e334c4c24d578b1226bc2b086990d2e2c8440f84f101fe468446d41198c5a09cc34c86970d8a21e4440881f106e13c42d785ad0232050c7c748ed8d5e1ab42bf89b9132a16442c9804b06561584036894901e6257c35c8699018e0ac433b88df1aae23b440987751382268c30c83970bc23c0a6abc6ad0d5e16442c9804b065619dc46f857f137216244d785110a26268c22b9133049a02cc24d8379091901b635686af1aae01b42c98591009647fc46f406d9aae) (ReplayFast.packedGroup 6 0x1f628185ff251e01f437892bb065e1c5c38f82e505ce0b74020840124321cec89e432f8a060e74281862f065d4b8694b887311be4b7e51292db99120862197c5030bfe01f495d928f0be20bfc30c832f25b60c3c943926908be4b742b085750b0e47ac00380050e5a21d4005887d113a2c3c64d52dd8de228f47658504a5b717c4197928f227b44f419b52bb8de2016c0f5928b1b6644342868053056a041c1ca92baa5af001421a910ca27b17c4509510d8de2119c8864a138de244f21a7c6f1147a3b2c92f432f8b12284a03ec32f00fa1ba438b834f0e3d4afe94389d125961afa949c2eb19930834664407d8a0618bc03e52919bd6272a938d28724e1431e952929280fb4afc96b850305fe01f42b090c7254a18643199290a18f140c19792bf25ae4a3c19c928b0bfe0f041d88391171e12ac1068071218d495e11782370d464964286407da51e0ce494585f105fe01f430c83b124ad4b66937887f1492416e82d8984a4af12942589256a50f013c94389d0a5af0cbc94792c725ab0f04969c3b11ce14b463338984a59f21dc54f872b13154afe28185f125824afa964ca2513714b06232846710594afe376858900f94af676a86bea577079c020432f865e4a3c19a928b0662140c1e083b107224af4255522984123be4127432f8b120cba8c0c9d30d66272a57cc21913290cbe3768af923021194233928b00a20cba8c0c5090a0a05746d98c5b80b60cba57cc6ed0a0617fc2f8832d00fa1aa423284670032005400b8ecb049e141c92c810f025e04ac7cc8235078218cc07a82b094271bb422f807d8d561424282807d1d95140e17f83850c32140c22c928f18b61bc48e6810d056a1c7c765850514260c44187831524d215842c391eb000e3024750885b0d6a48a2509c50308b2316c37891cd021a3b2c28282b50e3e0ae4947861915f2284c19b838f00a5284e22c86f114252be63788321064a116457c86ab06f213045c74af9870a158417f8587006230f48ae824f009e2be2765cdb306ea015262dc503251e316c37491cd24b20f047d04c5b8a064a3c62d92bf25820ce495d8575251e4b0419c8ecb259236f2765c561251e4b0419c92a508b20bfc1c28619071e014c8c08eca9d83294c76052c1a5824a3c96352cd841208ca960c317251e11641e092c0a59725e412e896495f3095457c52298c8a48a2964c3b1071e2a040388052a58f0c5c2c39096a58b161c961c007000a2e3a960c4a91ab230f406091d6a57f316c281928f066a0cc41d8838f15024af60608052a51f016494752bb8a06116402d80571b66141c95cd259250b0f0424852418cda272a62dc58918b5483e4c18e61130d46d614c823098b7140c37684590a0a36cc21983c11ce1140e5d185030de2316c38f82b5236a119428651b597460f0422f86f10a1a04345c74c5b98b6140c17f9241250a46d42b083850c324a0a8dad241250a2e8c92e92b30bc6359423391b5110a483c4394d65841e3592942c6f1174628f4282846521072214439908310b5497e22f8504a4831bc45d1925d07624adc61e8a9698b7140c3788ba305fe0c9c190928b0a1a141415a871f18b54826370910e93bf277c4ba8257132d277e4ec89de98b70e1430c8c5b0c6a4a1262dd2690ac2482257cd26924be4a74396889d161e1afc920450398b6140c57c52a784122dfa57ccba324ba4a9c57c92b50b0e1412953cba3254d4ade2c68505256b11942338054a54f117c286450387624a9c1e086a10a06129257cc007000a2be41d052a798b62e8c9538506a567161c00352a782ca1a842c38007000a0f045c74c5b98b62e8c945850d254e015c65a92b190c61c7a957c12f19454ab6370898aa557271c60389d0a553013c4e486b313a14a9e5d18c5b251614142b082ff070a18642c492a7062e4a0e94b9282a413482490e529f93a248cc4b2525980e64962904c561243e19042ba8b41252e4824396889d14b62c3c2f3929ea4134a5c2b089c7241248ac80e52a797464a2c2828589254d496e92d8988a54f0cc41e08ba30a1a0ec42558079048e005c1bc86aaa54b1b744c4528b88ca119c0294c5b85fe1a8437686e918b64a2c18b9297070a1864922856125054a2e376833107621ba435083c1094a15d49454fbf9f7e2712945d28b09554a8e24d928aa543013c4d38c9b13794a7675489d298b74a7437686e90db20bfc1c2861918b62d0294fcc9b136d316e17f83850c3249ec62d9278a53b1a84922529ba37a268217cc03d007e0be294cc99305962572468c9c712ca25e44a789cd13363ac412c82cb11a14a5e93389790d6e273294ac89d161e49ba949c877153e1cb44c55291a4da4a1c3968aa124e14a3e0b2815d1b66141a946c1f913254a2e18b82451b3d48ce02789c712f209747304ecb9682013c919872d246a22747658e96a46726fc91984b9126d4a26320863f13894a1e02786b512e94a162b0928324cb49a49325283a4d249d493c872d25033b2c44e527fa34a1afa93ec87910ee2c6454f85ed24721cc2939c04f138e266c4bc82631cc148ee02789d3138e48ec939491d9386252c48e8996a4f7271c62d89d0a4f327046c2cd85043149de48e8994a4eb274c4e68ea9107a29c451252698dba49a2939c94f21ca266a938c98724df3b4c35f526d929e27444b28273129e27344e88a1f12f1))) (q (q (ReplayFast.packedGroup 6 0x4cac98f533792e23f544ba531f8ff2109c374931ea66b14944dc533384ba09d44915331a4d63c12997c8b501f20a7c0c7532d995e1c123fcc45f0ff14c7e1d08ba3076200f41e0931e8bd71af443c8b190bd5489603c80168ff34a9403e83850c324b1c912851107822ffc5b383b1009e198c971889b0ff14cae1e08206a6530654117532380e2005a912d22507820ec49915327a06225c2912c3a1174600f49128505264b143465a8eaaa44b4b1c1e083b1070a4894915c5752489489630c84a50ac23b049418f99a43e4aa412a8dc5130e48ac7474ec18ac2487490f92a91d823e644c38c9b244a26da103c207239a4b142485323a61e1242990c4371b654c7e2868ca309553b064e892611d814c760278f04a63725ec1818966a62b0db41b4829511554c3e2558071171d1abe129824b0d5e005a983c505258a1432978c01704994ba637491cd1f424b160af9258a53b1ba4282820717454a0e33b8b8ea46b26ec49984b5134948464ec89df12a12ffe4e389d317fe4a7289ec3c1077e1752760c9d11d824a727ccc8791632260c7538988968321fc5248deb1309163633690a6884f14fc5c84247800a043a103c505227a032602c8db280fb081c1c882470de2081c232923506f20dd4064807d081a0e1431a861908ca109c2c686f10a220bfc6088b41252e49d4934928924212d066088e7b05ca0cdc97681a10d55163637882ff10a60104083813d0a1e48f42b09282884f1194378858d0a1e0ae435542078192081c2f885ff1f31081e03e840d01920f0412386f10a220e1430c83b10742116429f91790c6a2d0410384269683082c6144427a5120bfc9629269252e4ba421342078de20c9c18a8207168230a40d0c20b03412d06378930718510326064839116814bb60f581e6a47b083c1614b4180fa0f041df80c906e60dd423282470de248d45a092bb0ab248f418880070b0e10fa91ec85305ca14e437887630e312d0612386f10192119491a807d07820dcc1c292ed16821636193858d000d484e4b8825d12b92d0693492f0819303241ce807d01924b1c20683c1048e0e1430c83b116820c3c29f851105fe4c3c954926925124a7c908d2e325d2226c91e4b418a7e144417f931b262a4aa49349289168248449749212a6371164962c32125894c661098b8ea62b1bc410590510586042c0868053066d4c3e8bc82d90de2082c91f82c309f201a4256523582ca48d2962c323258a39c2970c589257627fc39e52bb8b1239c21e1c20b2575032603e83c1048e0bfc30c8b910be217fc1e183b10c664b1c064930f08ce284c970530f8a724aa428882ff262a284c988930f249d4c5e98589cea62b1bc4986c20b0d5503265c886f1070a4c340644bd782c230f2064d2a90a220bfc509931117ae214c1728c1b0ec60d64188831306a649bc98a887910fe21dc44080ad1556292454f883701f612b496492fb0ac2161c25984810b5e03247055315a6223b4c954926f10fe21dc5248a9f143a4b2497d84b31ac21a6c936823d0e564c4e336897297af0bfc98892a90a2249a45eb924ea6234aa44e892df13912f5e5eb926ea61f2f8c937530d881a082c97c90530abe00041a98762a617252c4e4899712c21b7432093098cc24342983c2b303cd4c1607585dca607414416152c78b124b52932c22f046e0834052433184ce287a123c24707220cc255ec7551579431e4df89a912ca266c409893686af14ec0204331848e0e7496a807d09ee13d412385ff0be210341e08f99076218cc2c490c710a649941ab8330a18f4aa40b2856105fe186498090c7130e49c435f92c71da94c0627a85750abe4be497fc20d171d4bee97d89a8a5fb08d4117828301494bee10c89a2a5f304ec09e8234a5d7016497552f785024b32979c0c1002d0d5e55e8aa706ae079a924c20924914bbe376874b1579174e13d85d29cfb1d4473e52e585064b32969c16102ba01441088080848f4bcc969816500fa4b94123853f090a14d422c83b10a220bfc1c286190b0e12ac61e92a3252e4bba97ac2eb04614bce969856125ca01f4123853f254a144417f83850c324a2490f86fb111e222452d8a9f253a1cb40278b66a5df4a944c189890c8a4ba2975c05b06714b962c492d3848e01f424292d2a5c74a24972523580b205746d9850e96cf270c5d489ce848f01f4206838517460ec45c89115001211941e083c325c62d9c374850f02ca16241239234a4fb1d54543424789561aac1238b9f066249ee3aa8f2ca46b16240b292b30a8a14e442986190c6e158490e92a903d64ab417f923506622a9c0f3819524f649f4396889d14b617b44e192e7a372257291ac56102ca4aa495682ff062e063c63f927b194e48d444e8a5b0bda3a5c4e152659c22091c25548979a56225a5b3c07d17222e8c1c292e725de05949598561254a144417f861925e218d44c5926525d63efc5b389caa5d74a2495292eaa4cb4994359831724ef252493b89c0a5e3158490f851105fe1864954864125d14bbe03e83b117220f04976c46509494bae17f92e98df6223c4448a5b153e4a742f392390e554b9e00492e308ca1bb42c4850ea5cb2c6456f86fb1f7d4b8e098815d021d4aee8288234a573098c35f528f88be4b1290cc15d00a2119c284513d88b24ae42844503938627444e7903113910cbe4b88269125d) (ReplayFast.packedGroup 6 0x1d545c4402f8b1201f40d084f709f213d4429802f0cf64ab429c8251070a18641c88bff8ac248749548bff182e331c4e84c178ac21af464d92611faa26da5ffd2a910f221dc58c8a9f188a4aaa5b3caa706da3a8c1b4467b85ca0b0227ac02f0342158428883850c321624934839125122d9c90f8bff009e32a2128c38f005f068403e802f09f20f0427b84f526320b120d0c251001211941ba8379056e068428292dd0dda19ea48ec4db21010ade374871f0a1a3df435582b710c506862c481a08f03426c39f41a18342094433dc39124b5109e21e867a834316240d0857504a2109c03e838f072218d437883850c32305c16382bd041e4a5c75541a184a20dd423286f10a1a041c7be8427256618d448e83790d5606841c687809d8325bc292896a9d5749d493b927920624dba501c20b217524762ff83950f0346349a58040884f0944232924504a20dd423280091406109c374850d1efa4ac2213ca0304a201f41c28427072215d41c785870b16001c37685610d46186476086371f3231422f5c6a31735109e2c4825106ea11942868a0300123aac09592a51efa158403e83850c320e44944921f25ce1d741e083bf071e177c90e8587000e17ac9548781084e3b0490a8d7b23aa256a2f5d289247617ac027891c8bd7331c2f59381896626022f5c5eb198d4b9e0048eab0256218c31b85750eb6072a501c251071a0944378837508ca14340838a0300820b9438f4cc7938618fc6634a038b12280a94fc38d0081331e4e18fd30bcd280e12883790de2158403e83850c324e041c78a03058e331c90e850325124aa493492e7113a3114509929ea5cf296c58785e725cd4e061c882509d5325d4181899693cb27946b2c26304ce24fa128c45f005e4b74128845f005e1bc46ee910d1aca1c5c3638b8e9acb00bc22f8d64940749a4754866327021ca48c086b3140627029c0c89d1136296c56f8e491f7d495693492549acb16249348ddd221a1584841910d10e618642f88d6511be4a5c887537f8d66443a9bec7e9110d3aa64e38a0313a5109e447888914b62a7c6228ea884a3117c017842700fa186496e85611bba443443a887111be0944027858910e619b49bdc6e11e09094600b801904aa097412888869c4b329c3318e24a6f31e4c49d5263a4c6253a9bbc995060625ca9aec6dd132a4d6e1658e48a5c721e456f8e4aa4f325c44c9830324f13a9e10582d7247d1fe61cf83c2840f082c1034427805e082c378807d084e103410344278782109a078c23501e208ba213c02f00fa109c88686f1176a1fe41d892bb2105305e9448ea70bce28e458c889110be305c4a689cb26ba2662753d289138227144a3899324461b7433081f925c64d6a501cea71406305a9b4c9a3128226346a0896aa47748ec4e847f9805e01f410586f10736081a213c20b0de21004103d051057900be017935926d21ba421387170e3e1b1c3aa87f91b9a081c1d047f9a6d21ba49ac8427005e1c7c17a8d2b08021fe438b86c90c6a117c98388e0a6eb260c49e897b26e7198c35653718d461fe29b7c9cb138a25344cc8d4112ed4db68188982a6d74c8c82c5369a6b24b1c92d4d139a2626223c0c9c713a626a44df8e9f0f014bc633b92f0a6cf116498391cd1b664d9602c9258a6c724f44c2898b12a625ec3338d529a27344c4a9420788b2081a9b0c95317ce25ea9afca030bcd4d763308de0a6b7217c34653598c5e00ba99ac9a326034cd44e55271846a08bc14e80a48ff31aa42868f7d1b1900be30c87f90be200bc1e093010c664b1c4c392a90a7214fc4c5845f12fa24f44c089851936199c43f8a4924e24d643558211171d4d6627b9357894a4cc61d18e90a603261c963802f0ff20f042ff861907620e743199301255239c42b0898b127a26144a9866704e64cc2980c45f078210349809244a6a30a2475e90d6a6774cfc4a95339841a21d296ac051212d4a0e49e898524e324044b3525f9e0a495e2b0925e805f4ce43fc802f0dd21c5c92b871ea0cb117c83252578dd20f041d8839b154e4d0c3b1522b90fe29244c286191bd5168612580dd04a5048e091834a82132e3461e8250805f042499c87f925064a1c2ff86190c664d5433189870b423a9401792d508be15842c393311b66095492b8ed29d4b117c91545a18c3218cc4c3924f250e1d749ab8ea524e22a842d04ea588be18cc9aa92a50bfe186496a85610b0e4d447528db304aa226c92b8adf26754d5e2ba913ca6ab27444e6894f249a25e2941d33900fa4a0a9a9c2870cee00da941c45f0c320f04922928304aa4d462b092a91316198c9988986a69f19044c44ac188be2b0299ec989267a26029a6c30312f54d069688728821301646d980510212162c28345a19d3e3b544c089531316259c4bd934105960c0c2d041cb99a2072c1b6534b83fa079a01bc017003200da9a4c96504de266a9a3c209050208ba9a2c12f1b194d0e2ba92aea6833a7c752898aa55f117c28492af095900be16383850c320e74319839b05d625f44c38989127a26044a98273005d44464ca911112914cfe165897aa67301f499c85890dda1d14990928b256e19e2773cee7120d4cf6292897ca6774a9416386331c92493a99cc58924894cae01a81271ac14a3694689468ff3117c3fc4ff19fe21afa98fc2af11c11fe63fc84270dd2)) (q (ReplayFast.packedGroup 6 0x198c47b8985127a254c13989f3208a3c1443c92cf15be05447248d3b07ea1f6293bc45f18c149b622c80a12705497e139827d1241491612a820908be31842f085f326d646ca90cc45f24ea31828c7c5352341405649e826712cd17ee2fd802e9f274aa496c45ef8bde1b6c4e589771332199c85445ef8e5a1ca43339376835706ac0e385ef27293aa655088738cc629720d5c1c70bf617bc30c88730c66284c0d5488b85b20af20d5c55924d218f49549355252a198c0d5865b080a104444585050ac2311444e8c79161e49bc616ca251391222e92784530d52222c4e4894b145a25d2445d26f111621e20d5c03f05b2077c61c82bd1d461aa408583a703564e240fa915c982f1e2c31d4873838e17bc2fd863324d24aa430c8c170cc621cc32d840508224c5c76a925e90e7305c94a81df03ca0af41078872982f4aa44e8934924861afa439c55924d24aa49aa8873252a198c50f82c102164e2257cc20b0585287e75489d0915f45e45d04873a4d24aa49368a1f15f23e4a15ad2c7256d0ace1728852838f18cc15981c70bc221cc08686a7115e0ad49138a3d0aee15ec9aa924505890ad6429853905ca306c3b1889926a90ace0e389d1115e00bc30c86091d5e2594159819710a6284c38f8c2d12f10ace0e389d1115e00bc3048eaf12ca27349548619129e09cc83a41c78c32071c35382b322c604349c282c4856718cc0e385f30bc21a9c45792a9005e1864159922710a60b9460d8763056a0b4c4178871821a0d4c16242b58cc60ad417f830f1cea49ba15ac6a724ee4e2a159c6a70cc64aa429c8717176a1c7c3ab82e705ca4af40208877089e2a7c20982b30ac214049a5873085671a9451e8acf056a4e2a0e3c8af005e18240e382b3032e214c38b92270e3e0b9c020901526fa21d2159c1c7115e00bc3048eaf0ab20acc913885303c2306c61c8763182e21d2159ceaf0a721c7c172819c838f22bc01786091d5e18649cb8197037a071c4298717244e1c7c3ab82c705ce010480a8871056615d451e921900a6005c8c7487190e24df62ba8a3c90e30154028805310e204249be501588ca4e3c1ee85c520294e5e457802f0c123abc3318559033a078438f8c1b187214e43b18c1711be20e44808a13110d305e0ce81e1187211941d38c1706260c44003510f8ac2443a9a5c2ff0589491619091ea9fab37ac5258be89873084c61c4eaf976a066c4294c17833a07840ed82bd182e083c0858fd4969b119c43a48afa552186493488af13a2274c922896504162d349a585e10be621cc75788790d7e1af412a9261013208ca757c64115be1e2c69d8eaf0a220f44886534ba55227449228965005e18240cc8a1326a9490e7b189cc969b22bc954926913a2274c9228965169a1a942f092fd10e52d3645792a924d227444e9924512ca00bc30c86090336490c43c8b4d08ca119c4395245939a1984320891b0c32491456f878b1a7639249ad8eaf02520fbc3c287bb144a292463c887f10c21afc346827303f5491630c88790d7e09cc319894e969b190456f878b1a764e3475748afa4d24aa430c8b4d272e49142b0934b24d21584622889d161e17cc10586630c323c1412a882f046618cc2f0932304aa41646b2927f012622ba5b2cb650e55491635292fd24894e5e5a6939588be4c32921c45f25fa490c35e5383a2f2125297ec20b25f9490e25892430a121414083804107ba0ffc00d8015078d490e258820b248613fc9c1867a969b18cc5a652458bc21a949225393963a249a9c8c465271f1424282810707ba01029c6c51126170f442824b4d8cc6186494a930b0d4e2d349c5d1630bc21a9c0d088df003220e41298901115d4e1e5128948a617186494a802f2616042c60b8608a52b198c93492a9252a4e12985d3870c3200bc0ce866324d21564954803f03b607849c489cf26164e1475182bd021a1aa41078875074e3f560d58fd4a7134a5415e86a90426083c0d5926f03ea21fc52483a71bd6012a1d3c3a700a94e1e0178608a70b0bfc988538387520e0a94ac2ff15f21cac1879294982f305c0ce5375852a47fa8aec00522b9403e107900e86af14dc1ab53598a6a12329a5d10f13914c66105845925f94c0e0cd83c2a5fb04349218a3ca4eb476c93a52e784262d32963c3df00a94ace1ef8006a5630b1c6c15277821a0afa66ec03f19b949d60d084aea48b068400d84ae95f33b5495e8877161e2a7c57c52438a1e100c9814af995f21cac7a78219121e3a044e5523b987a0f7c00b4a1f939625344e7899912ee09e450f4f939392265c4b089751f26086260bc1e1058106862f0801680fb3a444e4402f8342103460b807d074211940179244a43f265c1658960a43b34ac97e5215931626144bd8c0512cd42ee69580f080fb01f41c89358a137013c4e486b712e913ee43083c198f2282203ed2c700f9094662385cb257501f6378802f034201f41d883bf0ab20f0421f84fb09fe09421e0c1a1005e10344658391078219ea7eac1f5000d3e661b6836903120ab25a3c7c1168d3aae8c682bc982f116401781a1090a490a545c10d0cf7006c00b84ac84a3143c16282131d9500be01781a109f213dc206807d0aea1624128862f0c6a19ec60b925a8cf72a2c33d885295172a2c2af4ea3a31a0b02663c94113421ab44c64c1789ea2e269ba898a89eb) (q (ReplayFast.packedGroup 6 0x1b8433f48299d4a158481888cd0356140c31b92a90c324efc9e686bd0d7e12dc49a8b1d12ee09747ab89628a6700b441485329eaf0a4c22f8989147a20ba752cea5269533a612e823c919b06ac2818637255218644668ce9260227044e289930cce1b6c9e2867f1e0a227412a827b04c609bc587892f12e2257402f8f56a78b26dc4e2890b097e4f1435e86bf22de4ae474b825512ba3d5c4b853c590f22b7c9c9937b8c9e4d562948d9aa603186498089cb132a26e49aa937b0d7a1afc02f92b909720954137897312623d5c4af537b8db6192c43c887715be2a7c6cd8afb0e5a14a429583051e194d564dc89cb121e15849aa86bd25723de44b953558c9621e456f8d9b0a524e4a980d0311332199c9809031137a266430c93cd0d7a1afc95c84b1097209544bb89351eaf027c0118f5699d306ac9548503119a33a2980c9d912c533a6674913ca3732a8433f513d9382272c4d189b926021b6c81cc4b316dd33a6674890b138a26dc4c989a12446199c36d88c710f221dc56f8a9f1b3619fc327939299d3186481893cd254123363ae81ab0a064aa430c88cd227a158481c8ce90c3246e44e2899312ba199c36d826f1e0946e630c90311332258c333826f26f540e6268853508b2463c7ef848d01420efc81c513d8a6a44f49a549d984de429a466c5750356140c9548619119a2764674c9c11396257c4ca86db19d12766466875d0356140c95489d90c3227144c989a112ba46e443c8adf278a427a4ecc8cd277e18640d5850325524f3435e86bf096e27649089355163a4f3e1378920a79b21fc5248864919b1d740d58503255223344e089cb132a1b6c9e693c58a224f129e6cd0104f6098c9e4c931163a25ca466c1ab119a260c46693c8a797328c1d48c32a79340c44c453c7826604d411853c5898a4f0622f85d5076a12929decd5f25fd23363ae81ab0a0618dc9de89931342271436d845f098a28f49e0905120a64d1c12a829912e224bc18184b711994ef60d586190a064aa431b875d277a4a245bd53c3820e02929dec61909624ef435f845f04aa4f0451e9052a71f0ea49914a3d8de206541ab938f147a420a9e0c537089e17529dfd031134d4ef643f8a4909621864331860d074639c29ddc6f114054ee68a0802e9e4f05947934c438dc209649dc450b8a0a310c2855035800e40d29dcc86f00272c6400953b7852606540e753b598d6084c35553b388b212329d8c26f0b194ebe3708d02a75b019c03185b48d63025435853ab85be0654105822ea75301541f153a7853e06241b853a58cf602dc25453a38016149443e50218416408402053a18a7e3e9203ec3a300f94e7e36d888f22063a029cec32306424572942d17908b249b40509284a73742f44a9512f800a44ba9ccc4190c194e5e695871e9dcf3b9c47f84b3120d4e56440883710f22c640ba84b918e616d41f9917ca5e325bc7d7892ca3b309fc10483ab0752476497853938db615a42b58a070ece14ac16686fea6b30ff42f35355a72625a26aec2cf1ab94d2e22c84d126b1328630c8385194200ba881d11f22054c4605684ac9e333c640b985b4a47b10841eb51a794323a3a887ca4910fe46f2713c08b043d2d0691690e090df212c6f541c18f162b7c6d0938d143506ae0d58dc503561bc40e089868fb30ea400d41c18c6617ec0d5869f0d461ba437887d903824d2c13f81c710de45e47d2486f838206ac37486f10fb2186495486d926962d0435f910f10de1584622889b15be389c69d89a30aea4c02887c27f129a4a8413e91bf1269389e30c92a903561b643788b41221e21be95486bd09621afc378934b0d4221bc13e91a690df12c435089411ce2389c78484b710dd469e7388e271e1221be1d480c110dd2c368ec824c838f00fc58641c183564aa40e08633038d0be68d382f9268d071e2fd86190de24d2c0e3938512f62d0435f902b84f209ec48f41c78de225ec3788b410d7e09e413d8941123e326c58e8944838318cc0d586e90de21f620d5c1c1131607040d5902b038e2b9c08388990c664d52915c09921c140ae31981c1139a19844cd894f03f240ac4c581c1133627440d585fb255218640e3863d15ce19442fe86530d1a49b41e188611352026c5878c7d126d40ae0e0899b13a22734954861912ca39367b1916e838339344c3923d1c9a06ac2fd9311041248ac140819904664d1c17a8d2b15ce150c30486a50bc24c1c99183db03822adc8158030a713066c429871ea48b1864922522b9c9a4aa4988922b24794c463199310982f305c43c53119c9a1864988537d8d1a24f40fc897aa6234aa44a9893d04e62d047d9523d9c9a261c726937ca45b130c7bb4e77954e48b2726c1ab038e2b9c08382e715f218cc0d581c715ce0b9c2a281070ca21864726923d1ced4a5642c889e9cef4c4417f8ea3143d393633192a91c9a083c44c82bf1daa0bfc73b4e4d9da649bc43b8a9f0dc2198c78288730ac20bfc7268ace835706ac94a898a894f117c2ba84c5094d4a5694a81ab130d4e1626c89eea70702d400b52958c6606ac9c19295255248ae30c922b248b491435f538383564df6319934b8cc64a0a4f7c45913dd4c5e6f2842510c231e474852d995422972967c4af077212a295bc1fb0d254a560d586330fb13e4e4ab825d12d51f6693592a90c3226247c982390c82) (ReplayFast.packedGroup 6 0x72c29f853917fd46de0e586e9035618dc95491b705da4c2c9328ecb8e3e377c1499301105e08bc11b820d26e202947658fa4a60318f430c81c91a8a4c02985c2ed25621ba401192ffa56e1c7c6ef80230526117c26691a12602409c117937125fe31b45d1837b078d4c0622f81950082102c2078405078e14341d48cb5171d4ade14982ed0a86214c0ca8201276e49240d681ef06d21c3c0f3526585260bb429f88530a8a065493252b18eae30d294dd30b20bd46de0e586e90356117c8db876310e614fc466c4bf1f4a124438d82e326cd21ce0e58763035618dc954861917fe1b8422f86e910e6307c38b871b1bbe0b8c6958a47264921ce2a188531a5606549a3927f10ee2a7c466887297ff072c3b1845f035618dc30c829900461334958854310a64a6c0ca83850762414c25292ad17fd4ac622f86e9183e1c5c38d858b1bbe0b8c695818f148e4c1c07e529b899a008c14c845f0a86214c6958195045e1a9c10692ff074e0ea490ac451078d47fe22f82091e12308477f85870b1600c28dbc45f098a15d49de8e111ce23a7e1be85e2919b4854414c2ff019d072e0d592a90c32140c0e589c713a6192c41488cd1d3e25948db893704ea32f28dbc1cb0c3206ac28189c713a620a44df8637119a3a7c89e89a908b213648db92bf1e1202f42c3858b00de47aa358c459021a084c3584e9f937e271c4e98503227a26a422c8a291d3d44f6259871c919b072c0d589c713a6192c28192a9119a3a969a48cbc919b072c41489bf0356271c4e985030c32233474fc93709721c72466c1cb105226fc0d589c713a6140c31b92a90532186422f88cd10f2326c4d48bd322ea027c89e4a3da28245e2414c1cb13a606ac4e389cd0a064aa430c84e5236e4a6c41492bf24d2192c5f286fd1b864ac44c548cd919a2732414d2a90356140c0e591b70c321af44148937096e3a944d44829a55206ac28181cb236e186435e929b0d7e12c44e98637231e498422f93bd10523a7c51e90269053095425889c713a6192c4e68be503121bec4148511032a175c22791fea537186435f899b257209ec4bc8b1d126d46de0e581ab138e3de64e989cd177f21e4466cb1922a120a637e82c7045d072e41481ab1ef226dc46685030c6e4aa430c845f039625745df86bd0d7e12c474b9213004646da5dfc9c50db62704333890b067606bc30c887910fe21dc56f8d69153e39743948afb0ad601247c787bb256d072e22f882903563de44db88cd0a064aa430c81cb0d7a326c74b8a291341072e22f81ab1ef2271436d89c10cce20a43ad88cd0a0618dc954861910fe21dc5248a9f0e523a142b082ff177e260c37882d719de383c0e54bbf8cce13347848bbea27b4ee48bc4f79905223340d585030c6e4aa430c8f79227a1af48de903123db26f425c8934a37b26e425c8930a27b44f4655929b0cce40c449a896304ea429a7bcd2a9035618dc28188cd105244f430c84cd23da3de44b191bd0d7e09744bb8f6f017a161c2c5806f181146f695481ab0c6e140c4668829227a18648f68f791396199c8de4f79a06226e44af8cab0d7a1afc12e89731ef202f42c3858b00de012a8f6c4cd08be158478491ed1396258c4bb866704ba429a8f6d0310db626e44af89730ad215ac12e91ed1a0146de7b780bd190e05642c384ab00de00143ec513d88be186414991b7227a12fc5149301139626f449a866709721af443c887716322a7c650867f091a49ac9d59178a60312fc81886db0c9626e449884b90d7a2dbc43c851115be1244246884f01420e641c782c700824bfc994513d8c3244f43339031254246f643b8a9f1ead28a62668bd314520e3c97f51b7a36e46f494dc9cb137224c436d85690ad612e45b791ed8a5214ac78651bd8c3240c44de893509724f3435e51b78ac2117c2668023277a28a489e84cd0ac2117c30c9031254221e443f8989163229243788ca1118631bc62b4a2997a645d48f6923e905323340d585030c6e4aa44148a28977f28244b84a29938a1b6c4e086670c3228a433f8f05113a2c3c35e8bbf12ba484c13a91b6977f1864752929b26022682514c4c50aea27144e086670c322efc4ae91bd125e09d435f887f10ee292454f8e8505fe4f0c5148970a78739c41d482870cee420a8dec95d098a1b6c485859709ca0a7c0c48023163a03f407d89712426020c05d86bf1fe221dc1638a9f143a3a140a782ff0ae20d9c20a81ff18792efe30c8ea513422efc44e8b0f237a1af4980c4b7125d2efe4e08667138a3a1417f8bbf13060a4c2ba845f0de20b5c51e8cef25ce4f0c11b4bbf9d0a054417f8293098a242c2cb84e50312008c07d898301761bc416b8cef0ae24c0420a8c3c905323340d585030c6e4aa441489cb0c962efc262857513961b6c30c8ea5134632ac35e84b71262062458e866312e6338c33f8511113e175c6b484410d152efe4e5864b0c322efc35e86bf04aa4f144af827504ba4f229e2c4c50ac2272c36d86191d4a268c25b89310312008c07d80bb0cc64f1444d889f15be35a437d868b0a2211042eb53c5921e165c2728e8505fe05444c285710de20b5c20a8a0f2602012a5dfc9cb0db6192c487861910f221fc43b8adf1ad22a7c37d884f0cc604a43458e8507ea2efa980c1ff0312008c07e836706224962414c1ab0a06199c4148ec71eaf))))) (q (q (q (ReplayFast.packedGroup 6 0x116437488cc80fb072c0d592a90c3201f44e089c30b46191c74b905c8c8f186495481ab00fa27044e186370396168c22f89b7099a191c4028873113a31e45878e910d7e0e8c4fa921290e71b8448593af15f615842b58f0924261afc3b4887f0ffe29248198e90900b008c37482ed25fd191e0d58619255201f44e089c3099a117c37086671326191c4ae916f04de21dc7828a9f0ac2301478489708c8f06ac31b82992552072c03e89c30b46117c89988728b47270430c85a3125e191c4ae827520e9191e32382ed2561191e4c9827b20e9168e30c8d451326168c726895c8b4718648c789a1221e289225dc8050f7501f603e86190c7e12ec4e4458d9096219203ec5a300fa4aa430c84e50b1a18f4323895f126209d435f887910ee2c643c58a9f0cc6179c82286e120be329c6ca83f3164e0f5c40181d28c8f186495481ab0c6e072c03e85a30b1a191c31e86e9183a3aec22c8bc7184612c42488bff27653aee5e392ae9adf3ddc2484c1d8c324aa40d581cb00fa168c31b858d0c8e198c60e863d178e308c35f916f096209d449387570aea4f0260ec6e91d7630742688fdf26962ffe7bb91cc8c8f139429f85390c8e257c49889a3237621e45908bfe8c8f191c7e192651bed191e33188ef12b62d344ab86e10d7a21e443f887716321e2c5248a9f0c8e417c4618c4504322bec1eb8803203d16362d1807d03964aa430c802f1ade16344af893104ea4c1a2c6c6630dd24aa42c68c1d1f4a4aa48de924b255f308c904d1b7241224a2925c66310f221fc3c58d690dc218fc82f868b07a21104209924aa37b4aa48de4c1d969a3aec35e845918391636331934b1d764adc2c6844f08260f448de82dd255a417c3c5886ea37b4f348de458da316163449251bd8d7e45bc13a89269d77255c490863f096e2dea6b7c1ab0b4601f40e586372552186429f85391ade46f45fb4d6fa55235bc75d926512f93aee4ad8ebb12ad35be9548d6f1f860d84932d3cd2376482664d892c9f873f0c2c6c2750b1946de25c84b7133d3f0e9d889269adf2d345fb4bff926209d429f8beb13452d364ad84b9124127664a982751249168e0e586e9035618dc95486190046168c14f8d451ade272433386e10c7e48242b0845f099a2d344ec821905fe261c16e8ea90a0a0f44636905f10ae296c63c8bfe9d53214c387820106d12d366b789c9035618dc954802f0c7e008c30c84cd1699384e64488c29adf06ac31b81cb0b4601f49548d6f12be13343318d4513720a7c374861908be384c7548c1d0d7e326c12e89a312e612447d290b726cd30763708c1c9d531b8429f88530e2a1c3c4d1820106d2326c17f8ea89c27117c37086e90c3200bc7098fa51346326c60ec87910ee1e2c54f905f194e0f4460e4e138a7e3a344d14d6fa55206ac31b81cb00fa168c8db863d1a8a008c0638619099a35bc7098fc3193637dc7d28ca1107a29c443251b7a55206ac31b81cb00fa168c0178d450046031c3748619099a35bc7e192b705ba3e946fb8c9b10fe21dc5248a9f1186329c1d18561255d3f0e30c853f1bee3aee9e68c9a9bef0d844be4d6f8cce18644ad863f1c26276435f93af04ba15849784d458eae062426f8fc28b47133422f85a30c7e272433181ab0c6e008c95489d9275e08642b08f09143d276630c8d6e8b47198c03e92a90c323aec1638df713b226544dc895f04de1b8431f86bf208a3c1444185610b461dcc22f84cd1e124ddc1a349d99d76186495481ab0c6e008c4ec863d03ca377c020840f1a8927666fb8763255206ac31b807d0cc6008c0e586e90c7e276438b4df78c324aa403e866309ca165c932899512be09bc370863f1bed3aee331807d2552186475d899512be09bc37086bf1e0a21dc2b08a9f08be133478493771b293aee0d58637255201f40e591b70ec63aec31e86630dd2008c38d89d98a7e4c944ec92cca64b18644ab895b193613347094ebb8e4214fc75d899512be09bc983c63f19793aee9838ebb12ad4c1e9d892cd931a3a344c851b78c324aa403e866309ca165c966863d236e26544af826f0dc237de73086bf208a3c1443c83f308361e2c223863b1bee20228dbc63d236d4b360e58539256f1ba438f52658c7e46da6b7c89d113e296c63c8d691add495e22c8fa29a8b35145a651b78356137c31b802300fa4aa430c8e130d7e2c749084e138cce186443c887f163235a45248d6f8d1611045ffc6190cce32846b74b4d8cce17a441e8b1914e2217c3068e130d1507264ca826f12bd01f60e586e9035618dc30c91b717fe01f4176829324ca1c7c6ef9257105e261a03ed1b703961ba40d586370c324adc0e4828100fa1d8c38d871705c634ac17a840524ae4b3422f930680fb06ac31b8619236e07240e592b726e206ac31b807d268d072631f89c9143e310410c407d8356072c374871f1bbe1c6c31f86370c3206540e4807d00821704202850522762d3295bc9c90cce150c4298d2b032a4d1c4ba8a1f0432409e1e0889c97ff46dc0e586e9035618dc30c802317fe0bb495b871f1bbe495c8138986a4af1b8431e92a9032a17a4020883d080a2a7c92b8c4497ff06ac31b91b703962ffc992937185c6261a992c2990dd21c6c38f876309be4c0203ec1950bd2010441e844f081e29c403e83c6a603117c8328575080a4ef4994865897ff) (ReplayFast.packedGroup 6 0x76c0ee8234a243448437d5133a6da262a718c0051c613ba62708ee89d1b48e44e34d579436260a60fc4590a7e307a584c6ed0e7a2c243a04cdb8ca2150c38b4c3584b22582584cf05182523362828b090a1d06160c289868d5f0c7418f915c8bf7214c38783b9833618220c2d2c1030a01f44318e8d0dda23344268d570772307c56785050e7210dc5ea85fb0d5e336c10485b68d5f4d140978ca304a616da2fdc8cd109a01f437683b90a0a10dc5ea818510c63a3460f8739159e355c2fd865f25de013c30c92bd10fe35a42db86af0c7a4df21dccd5700fa1bb40c288631d1a17ec466884d186a4bbc2a18545109a1bb430c8f05259e44cc92b80ad017a12c41dc927524ee48dc932c8810f46484291dc98d12aa2fac4935211930225f44a9897b189e24926abc07d030a218c3198e8c99b71c7c57385fd19b52bd6870841315ce2bd438f4cdb825a08d2548c19925ed233603e818510c63a3403e92ef10c61bb470a88cd19b62b3c28292cf1aae316c5484cdb80fa233470a92ef10c61bb42a18545259e328c2878d5718b6336a6abd2ef1aae030491d4c358a7e3a92431c6ed0e9214e4112884d2422119c61a874110c649b46095211844a14e43a486ed24c93a367469210a4db10dc2834e8d88b23a32932c505086e304c3a052579e0a336a908c18524224a747d28e8c95234b3c6518079007a2a4489f524b8cc2282262dc05918b5336e37692cf2266133466d80c49aaf0cac6ab48cd919a3852922c05900120f7c087850ea423061429f8e8d809e260c4c08e8d12f94826097804096832d049d951f392de25ac4a88bd112453dbe1fc93589ba3214c3898bbf832a4d1a0c2c18513111abe35786ab0c12363401d819c8d5f1a9c2f086ae830b06145df91f3254a01f4904804f0dda18642db8985127a3dbc330897b248a07e46e852098dda18642db8985127a254c7b786610c8243444bd5113887610dc1c18054a1e319047564f6f8ea2435a765c4c901893ad63a88eb4977f43c45df9113182647cc32f8185009e01f4376861908be4b3c919938b0d563dbc43c887f1d9629249084f6f88be013c35e84b124124ef47b7926e9d97117c9528adf0f1634ec28893350a0a1904765523380f2336c28784030a1143c65df91130cf2015c0c285fb00fa1bb48788ea4a423183c4e551f38c660612889cbbf00fa3c16376843b22253b2e1e88eac977f01f437681cb030a18cc2dbd2830cc226121dac6a70be608ba0e5c5b70e89061603e81850dda1d0439e81f30dda117c46692cf13fe444c61e41859312072c782804f0c322efc35e804f00fa18dc5df84b1130a1bb40c287450cbe4aec30c83a30c1a212c58c915113050616258807d0ea2186402786bf04aa01f4376845f119a4aec2548ecb00620ef41da81eb065606140e79211032a0d5a5dfcbbf130940e60278ea1257200ca765c04f08be12a461e80c3017649fa5dfcbbf130538360ab816101f5061628485d7194606140344c17995e1bea0e5c1cb131112ee25d81fa8397195401792a5182e3c1431b804f00fa1bb430c8ecb0cf2072c4e089a313724cd481c41cb8cbe4a94945928918de072c42b888f0df6144494d92228397013c63c8b0f0c1a1af40e583a3096238328dec0050c96216a8c7c29325e93b2e3b2807d0dda1d1418e831f187a117c9674c179e0a01f43768655005e305c55f8ecb00ae05746994c17982e2622878c53d0a82116425f9132982f19540179289254a1164782804f00fa1bb430c90f10cbe19e402b918f1742141492c83d1091e12c460b86bca31f4a249528459009e186428885410a7a1bec4478b0f0d7a12c4899c6ed259e4f2c95d50f18eca01f4878831f1c2943c63b28655005e1164782807d0dda44cc5d0925921e144ce22c86ed0a8214f4123831d1c293f0e10083669e0b3f0c782510f8f163ab2883c02318ad3f0e22f83ab1cd53c1694492a5009e01f4376861908be4b3c1d59107094a10dc25884cd0e8a1af42db887900d22b7c28485110df62fdc4e24ecb88b214d455f84d124b2123a54aca4915293aee201850e9d4b2e8492c90e09c63001c42d4d458c1e2702650d3b5227d30ce0278bb8983b368436e8993175e2572123c247000e30ca5ffd2b307c52f1e195873e919b16240b092ce900b0a7c1b74413807649b20e5c04f24121af20d5c007000a002a051c0b7002d01f603e81ab138e27440e586e92552104c4df8805119a26a422c853f178e25945ff8ddf183a24dc13a8e61070a12547bb80a31c62143400488be983b116426c9257091a0e142079367246619641078c05861e222a5ffc07d03964aa40d58413137e23344d4853f0dd2489c4c54bc7839601f495481ab0c6e104c4df8805119a26a429f89c713a21ba4176930b1d9523364e38e8d13a121ce011829f099a4942402c07d082626fc0d589c713a2072c95487630c7e3a944e389d10b463a344d44413835601f44e389d103961ba495486190a72104c6a28757169624dc4b282750d7e21e458c8b2119424d2c8f94413835601f44e389cd13a2072c31b92a90c7e104c752899b13a24aa44c589c70c7e14e437482e3100a24dc13d8cbc900b137c14c9300882718fc30c802f1d4a198429c86e9176a4e5c38f92ad089e104c1e8905f10ae31e45878cd918460e8c25893428c8f12ec1eb45a38a7e)) (q (ReplayFast.packedGroup 6 0x215631f88549d5314e47544af5841248721adc75306b517ee2fd8af4a5d314fc974528f8b164a3a31cc1650c714dfe370937e8e2b1c5473d53918de24e429d7c6f125cd459e311924a9593013c564508d8532459a7b9c4551ee541b6108908c97330b8483648cf8eae233c5cc8aa6a71709b45f5535b84b62faa881c6db22053f860338fe0958f1ad45634897a316225a621c6b7188548e63599238a65f13649974d758c5635d242ac6e110a92cae1368b2a9ee31acc7b84ea98eaa3aa290ac0152429489e37592269b5b1bbc6d650cd809e4332822c04f208911b6027846c86b7134c1ad4bcb84222f2a5a0c53f16812bd63748af49fab09ac7ea52bd809e4af29a8c6dd26b54cae18882bca4ff013c93f526f809e49ba974d2e9254d3fc60278ff086cb0d949a851c5809e4caa8cdc04f233532f60278cbc806b013c01a4ba58c522e9238ac7152389458601f916096f7013c5bd4b05809e2c12629c04f18a535860278d60a37b001c8de45fb8bf64bc295ac31114050e9e95a83a684a31bb41284207807e081a9b3c48b26cd4b8637692e0a573013c95c4ac98dc62b228dfc283237d1c76313871c9ee71b7c7b94c4f896a313a8b4c32522d138d616e8e34a1531ad48544bf7809e2fda730c04f1cc12dbe0278b6ea26f013c89b4dc98dd237227d9c04f1f65418e02790629a03013c6804bb3809e2eca62fc04f18bd4dc635493bca3ff0a0c8ff4a2988ae28a2674c04f19d14d8e35993ae9d6b161475a535984024eda942c03b250940863789020856b1bb415a52758d4a49d296bd2d71a9946ee02791baa407115c7675153850e480a3d3c57f0f4d44ee2089152a163116485850e58dd244ea836c20920d9404e027901286b3013c872435186b20d426e0c6e71b81363e3758d8e9ecb013c7b24c9b809e326a63ec04f18f92f360278bcc8d87013c36146c1809e1b0235fc04f0d7d1af602786bc93e3013c4f8533d86764d62953c53f2765336e3748cda8bd70c5c2f5523d87da48f261cc6f118712af63748abc93bf085c4ef520784fe4a9a8d4c6e9235141f62bf9206976b1bac5da4f4987da0f5a792c72324d53846105907c97df054c792400f83ca003a5ecc29f17dd2e26031806506951e260b685ae8edf19a450342438f121dbc374818527721d54121845f099e20fc25484a5054a0ea41d5938b171123a600c8017049d090e474876f267a117c5678bd91e9201e40d08e1104863a0a731c7111cc634aa99ec8e90ede1ba499e845f159e14145ec820926c638425ecc45f17b14d8e1c085e2a67b23a43b793b90eaa1ba422f8acf0a0a4b7c01d8ca31e914b7e95b871f025e0bda95bc4050cb1362e22f8c6f89964b7c2544c69854a20fa474c76f0a861ba422f84cb09524adc25247898ede1d1c584476f830a117c3c48d8b098e4cf456e83a30daa095447482850536262c331898512f6259c49e83030c461dba474cc69030a1e2426386d508be12a456e933d11d20a3c12180c103421aac36c8989130a24f4311936291d3117c3c484c7095202b40c28add267a26244c5897b12a6259c32088e88f13117c9b8825527620a2c1508c6f252e261426584a9094a02b41d1898b0cce259c49e86230f114ee60c28ad2a763117c634818509961b3c25484a507560ea43b086ed271723349198db307c606849b6537d833207640ea81ff03594dc67418c68a6db1014301536183324d1a431c30304ae218a9acd2cf04c224829a2cc931d2921a63db8868a6873e3c2da4dc5854a3e72634c98918d2117c6c584c71b8a12a299ec45f098e12a46c586ed267937164c2936d2266371499ec74d17f51b5e3ac84e105461b5a368c2850da14b3e12b825b124d31a692d8c6918df1d3c5844c6993124b3c99e900924b61bb40c2845f18d231bc795533d830a327a967c985130632bc99e93609b7726f44db89b9206226fa689d3bf13412f6626580690951218e3c88e808d8f2f6474044f580e604b40524185830a344c37484f508b236ec29f86c709224d9c24644f5830a18bc68992cf10c613d299acdcd264b079432c44f5830a18d49678d13030a368c27a865f2617260c49e86ad12f52e2e31f895c8d9b32d4983450b92ba24e46f0895489eb4b3c68986e9030a1d1c3a08da309ea2e4c5c5831f182610dc218850b10a61c540ef930b0d9a0a8c01283c717221194922530b8da60dc4271818ca60f002423390cf0a1d142e37487470e821c5c6ef850aa6031ba42a188531a56078c38c52cf830a18bc96752f18dd2306c66d8d2aa59f061431a845f030a4bc468986e9259e132c46684a506f610cc9808983131624f44b3897b1a822612980c8bf09e93aa642985450a860a3c27a8aa704023aa41b883190319497664584788a17497428552ff8dd213d43aa829717160bb45a58853194a4bd60f1914125ea08ba97bc63f13f63782689cd1313094bd603a80a49a2706143178d12a46f00bc2464d13a46e061497886351a254bc60c2845f259e132c96fc0c1259b1294960c3a90cf54ade1d583a907c62332957c1ef03594a7633389d2a537199c4e3528b80a201540298246a5070a5c6d252158036015490a526d88b214d4269848ca46f06143179236a4af082482c523995d60bfc96f5237931244cc0c286350dda117c0c284cb259e12949de83a917f61b2499188e083bb) (ReplayFast.packedGroup 6 0x28bc9448dbb1a2639c492081ab0ac2503c9fc41ab88be129425483ab075206ac46bc06911a3143c63b85088357500c94b8ca511ae234453181aa9ce3029c6c5c76114d318d43674a2f814e1d8479948bf882228ba159c0a724d21d845968f331b76344c159940d1b16158445f92890cc648ec71085251b36222454f8a690d661ca2710c9990d5a2532159c28f1c41029e378845f014e4ed426582b297e7161c2c5849b171a2f72159c0a70de2117c5f982b3252e39c42b0858b018a12ac1d1900728063c64640c6631836227444f8c791ad232047578994a00f4a5c80389cd1352266c4e389370cc2186c585860d12ca212c590938aa00f306c44e87c118f218d455490071346230c4d050078cc6185c4ca89312716257a738c45f0952505403480c50a1e2b3c02c8c7685672fcc053845f228e401c73882a909460acc45fc9cd133622fc4e3508f8c364bda159c5870ac2009422f9147211e4b3436482b327720f1c2079114a59b0f2c1bc8bfca47727044a386232059423e36a8619205a4fec331937f207f1ab44a4502da6fe2702738c45f1ce2451a803c45f228e0a3c628928f1ce339c41be8b8e98a3083c1908c509fab4b6c7484bf3814e117c9ee940d28064b345f98f19939a266c4bc93cb129d2fce2b0940d28062fcc76493fa97e7500c33192971836227c6b48bf30c363abe4a48e418c7e37825f9d403252e306c3e8c89d14b62fca0d5c66303561f44559899512aa310c49f4ab384ae097c49c48d7a52e095414e81ab139a266c45fd3e3129d06ae33187d1035626544aa893f1d92310a3e8c9690d5a24ea120c60d156602aa0d5c303095202b43e840ab84ae08f2053c6f108be3abc05386a70bc2132c5c78fd5048204344d1899f131a255c4d48e4111ae1acc37085610b0e162c39481ab113a228c6498773015622fc78c40ab8de2043446b858712ae24a431880ab0d9e25ac59a8303221a39e41f182c70ca21c7a386c1970c1502ae086845f051e030433b808106420c8c055854525ad090605385e10d4e3abc378845f171e043446b85870b16001412088bf0e1a3f5637885e108be2e3c08688d70b0e1a9c05b80811d0618bc7a180ef166a44346d98c6d1e5522fe08686f108be5034060832101020afc09c80aa84831bc405385e108be2e3c08688d70b0e15843538eaf0c6239fc3678255051e0a9459a910d117e090259ac7131871090694b810d0de21c7c16382e701560204056824112ca266c4df8979126e3fe459a8c4e8483306c120889c95b325444b4896f189e248a120c24115b1306e81f936326ed09063e08c93048248ea56cc95112e6248c9b18ad917d5235e22f84a5095248cc219850e814f132c05342b78c463f52053c0a708be451c75782b70e1b0a9c46b42b7814e1bc4757845f228e4674109870d0ac2161c15b854515ce150c2288b8f0c5e0e4484742b788be46741098b8f228e4a5c75786f1056e18f457381070a1a36cc1bd8f03095618640568c1b139a266c4bc894f0cc240b260dc6631836401c9fdd37f1329401e8548303113a227c6498d69047a312412b8938983725a49fd893a856f1bc415b871f07ba462a386c45f171e1294a0a837306f63c0c28285430e1a306c3648f9c814f3abc26580a6832315144298ae7032e1812053c63108be467410991470de239fc3678b8f054a029ca0a858b0322031425583730c062b9c388870f200d505622f84a509520deca09c0690a1d50460f681d6a81f4a5c37a8d7b11122a7c2f7540d841e02f41489058a81700c41275409826a063264bcc970e55500618a874f0e2b1c5453e4de79bce2272918c1992461163e378858ea483274c9209400a80f3784879d0f310bd37e64e08993128e271431181f90dba19846fc54058cc213ea9fcd3f91399500e4e089c7128e188c93c5401939626644e289d3129a42544bb4d139a26268a9ffc03d0076196a434c86903614ff627a8af8a7f707e471253f99336274c4bc894f0c824fde330862320594fd68b3891ea043082c82890530462066c04d80409d5f082c37892f105c6408438785451d5e30e49385021976a194432990209b4f2e340038c3d1d42403c6d353f385921d9a9f8c2c71a594fbe1658efca11f423c301860b079e07842f08c390029195e0308656a7db083c12553eb8f9a25da9f4c7cd12754f9e1658baa8b1f163c194874097d3095c5f4503d860a3e3a78cc94104d62fa44b54cdb9836336c8c541718a4e05c42d74343906a0d0c2b58569140e3c645134343913a218441a85b30e620d0c3494bdd841e2f727c0d03d1d152b36566879298d731ac7c053e58f824e2a9f1c6610d590ace378871705661c629f0c327065238c29efc327065200ca9eec4e3174f18d45d34a6194c23ab29edc3a30789218e36d8862a7b30dc40f5836aa7af4c9c4bb4d139a2626a29eac4dd11ad4f4e8188992a6730664319860720860e4499c41d5833207640ea81e903594f46117819b26e94f2e330863f09f54f2649f916712d14f1614d8e20a787066477c53c183e21cfa27dc61b09f6378257fc28d15fd37ee1508dfaa77f322c5e853bd9f1e1a4a9dcc40b08a14ede37488cea76708040cb8bd882ff137c0bf85d8a7630e6c020532f8852106c34852a3811611ea44bc32b25451c363868896a43b008c99751dd818647726bac26b1ae9))) (q (q (ReplayFast.packedGroup 6 0x2b7c69d8988a69f4a944c289eb10f21e2c9a78eac9b1b07dc6914a5fa72e377c32c8d8d29090e261c48a5f1e91522630689caa4a74a2458c8adf0df6494aa43c6dd16dd516e4eb945aa90b4e5c695915e87e70fe41f985aca907189c51dca3b13e152061e283c7004618daa3fc62712b951f631b8025079151ee4e589c50cc2230245ec459091a22f487054798dda385439e831f0ec951de22c85091eee4382a3ac6ed218551ce8b78ae126a151c617f8ddaa8df3324945546d9a221af260ec87915be3072a35c45925b9373e1078dcf1a59307e3a58c1e9847308c529917ca8d3223ca33cb0f0d81519614c9042a8c70cac57f54618e2e1c6c2d193349b1f363c38d545f944a2702a2ec9c512c622344a6545ba89a514aa2cd1a50d81515e31389c4a8ab25346248998a8a72fdc4e24d57a54a1e2c6ab905f138951463a48c1ea89f2b8435e544d97c61af2460c63f11821af2a25c2d903fa0d9aa24c2cb1fe1511e5fb899287c723341f188d1007a328aa22c173068d505610594148d631164358858918dd510e19587449faf09ac48f46b19fae1bb42c484c1235e235c1d486b10cf551061658df893ab095c16589d526a14c2636e9308a87f4a64521543d909247faa08c18f026604dc2484cd78dba198466b4fd788b21bb42c4941114ce46bc05b8fd7119950462c486ed0982235a840c629175108161028bd5282128f626d84592102027c14e8a3d09b60a744f7802f0da90f061e0888ea877135c585543989b63cbaa1bc29b275537266e492a694d3135c53454358c5e2a12a19c2a109823692a18ca0910962c64745503ba0761a2aa17c7530d9d354e4bd893d1312354c4a951d1a3a22382a16c40908a150ae64980aaa853214c7394ce58db6339439443dd87ba3a8aa13c999060625da537c96314de2662a12c6ff0c964a62a11c5bf0b8a1b3a710ce21138950864cd8ebb929e37844e348cb8de204344658d4c9ca700f472948cb9d76232a780c99b1e02253a94ac6e10c764a546ca541f8eaa29f2a0ec007251d506e35689c6a6db198c4df4db78de2353428292dd0036005463683c888031bc4200810715ce180c38f839b231510062838db708024db2382d2890e0a35dc52142b98a1e043415c93ed0d55506621b850f021a4fb48894243814e15d412186f108be15d4263911518de235aa0bd2f71269505616f82c296d72daca0651ff8c463122644d2691396274c4cc894d12ee2dac64491668f9f272c4e991ff129a4a743e7862315e1503e31190d0a81b40c44ca540b8bc2014a9aed35d12bd4fb62f08054a7c70c0c9e9c667192d4f2e27a82c29887265449f8955188625a29dac89d0431451636d914486af014c1ab9390a7171904712534d8c0e180c2028040a5ff1b6c5b252f7926240c449752d7a7a6265292ad0f5068d181e30381e30c052dae3318b6a9e4b25e49eb89729bf3095c1114abd854a39fa053c45f014e162412184cb257612a41d583a9069a30f419393af251d290e9448df890e313d411a434d909a290a053c871069a496c1a680a7099621c43aa92ff150e37ec367861912fa262c4c1898512a624f46218966869b029c43882430b0e158455e84cb1d0643f4317828b05424a5c4c2898b004a199c7929341127a05c444e862307460d325f9c95f12ca258c818895c90e34b5c2c58561099649545f986f1014e117c4388d131b764a249da92db0c321b541519006a5b749a494b8ea90a4a32a437d89cd12f2223c33083c090e3132c378845f1d0643f431790070d9e084c43852d7899649545f986f1014e117c46b84a5095243f41d583a92466420a968c90b144d4b36208865aa51f006c00b84aea4ab2fcc37880a708be1d5455e87151e5a4ed418984cb200d49468a889c6a4770a846ff4e4992c625dc9ad893497e7029c1878bf30e2a083c1458eff004a19dc57b86f108be30440d088e906f20df493482bd058e36ec68984cb18de4b341e385610c3211047548e490a4a224c41b85ad096a24dc9bf89309d53460492a47158eaa1c525f9c0a705162bdc061830f0cee4fb41078eff0de2117c5f98c51171a00dc1ef83ad0a1e14140838ea90abe10242ac843e866b02f4148940b1dfd042619a8108a3ff258c4cc8a6f12ed44562528ce189520ea4670503d818630f2803cb8f018a37c2563cadf158d2fce1478c51251e0a3c6288bf29e6724a44d389570596299246bc45f094a12a4a0a83ab11ad3c6699e82b29ce30c0c10c4689896a05d42d98689069105c61e683cb080e1142053c0a702e2262a56cc97b127a260c84a896682e3029c121856102e24a5c63b889d18f22b644c2893d22ce259a56cc171252e029c121856108be132c31a8b0b27ba262c63b889d0f3e324c63c8e7113062b6412a86d49ce3029c0b884cb16164f744c582430ac23a0c12a8e7095b325f44c288c3074612ac0568ad91d5f4d3411e4e71a52e31dc44e897d124a1f045f5895298ef4b4498d873097972634494826112d505c605382430ac2298c5e5898b130225ec4be8663255a26143598c45113e22844518d69106e1dcc49e89250c4607e48cb84b502e240f43494bcb8996117c05e8291107e2f2c1de84aa979747fc05e829117964942531c4cb145d08165c68204945f0a3c70f40a78996029a159c303192d06ae1478e04814f029c3b086f10566) (ReplayFast.packedGroup 6 0x100610582e31a210646319819108013c1e232837b19cd2ade7b58ab7225d3b3e6d390969d93231c4c24a4f8436293c3604ea586d20dbc8c682eb03ca04d417d4e3797ee26da6dbc26f28d22eba69cc9a3134e45644d04cb5961e1af260fcec9132530764638bff8c423d8a5d4c63d16f52d06064897c959f18844c24abf97ee260a52fc7b7036123565fb89a0919b26dc3c98944917b1c6c99a871691773d7c35f48b5804622d239cc8bd0a1d1b3637683290e891ac626c90188a831b7411144ff9e7e23aa247c64b1299104e11f8970874f26dc4978947251a23544c9424790fe1afa0e8c00f22bd064e4ef89db12c104ae19591fc821f4ccc7e589208193116437680c90a6a15e42688abf1f6a51442828655021e36cc0178059089a10cc2ea85d7079a1d44095818b01d23f7a087d34b019307440c98589021e1bb41ce8399019211642478541048e4c8442686cd19cd03269b384590a7e2b3c28280c914bd043e0e881930b121ac422c86ed27420e9c08781cb04121aac7d28c6b109a14f46738381219d0e9e0c2841308b21bb41d391790a7a066c303860b0bc2003ca3743a788b21bb428485a11d49043e7d2853d2742064c0e884130b1211643768247109a1b34673810f117a44fa123c6b108b21bb439e87450eca0c7418f8247248a01542f18d3883a31ac40c9898703a20e741c281930b121ac422c86ed074e13fc28889d70e72072c635884d2642339a39cd2a524a621e435f9289183a484c9af8d3a89ff07442c4848f88b21bb42828ecf1b650e9e0e8839d03261bb42c484590a7e2b3c60f85051b664b7c02c803b196a043a0e8c1930d62261c2c486ed091e0e9c29e917903260614303854108b2178494586a70d6214fc28881d103962134867930724b22334249873904a613fc87647398636262469d888f161e017a27fc74122521d920e8c5890dda123c1d3853d22f2064c0c286070a8211642f0928b0a7e1ac40e88ecf11a107462888073092612c426c8e0f1176065c305800f03be074427f825513b60dc439c836683a31cf43a2876506a60c740d681d091773b4c27fd48b0d81123e0c986b1130e1ac4247853f0a22064c2c484590dda061445d8c6d09fe22f41e284b128b522f621990689177123c29f85110326162435884590dda233445e8c6b13ae22ec25448bd8dda11640c985890d62123c29f8ce7109a51e245dc4b109b21af45f19106891f064c35889870dda162422c8509168214141e881930b42496424784b1269d1686426815d0e89121614f8e36874f116478394768327162435884590dda1684242839d2632104c45d88bd032614145d483d122c627244e789750c824d3436e949083270e7410586ed22f214f40cd82df032611d41d383c3000e121c90a4ba98b1212142d0839d082622ec45e86ed2632082c22c85050a1243840858ba9007e0b7c23a83a717fd2ea6085867507b64e44443805311be36dc3308633120244ba45dc53f15ce2ed2242c5890d6212144e188bb070a42844e7946b0dba14444eb8ba891771ac424289c30c7e26ec37684590b42162423484e51176273c4eb89c90cc2070442f868b088651b4545c5111f4922ee358820b08b21bb429f8acf05c614149158d1102164acc43a44858dda16842c488bb071e51ac8bc848515165052850c4590a7e4b7245dc6ed0b42082c7d2917905be11d40c98511117616249c284591d9e302481a8e0b1c6212e4a434d118dda11d245dc5890b421bb422c820b0a7e2b3c171850502160af419392b308b214fc5da8505245610149d445a18b121ac422c86ed0b420e74a2e851122f214fc45e88bb139e27244ba86dd0c8234ec330888f112231e442c91670c76252c1e886330a1e181c0869162917b0e7435884590dda072c10783250d56506433c92e7281522ee2c485a10dda0e7422c84bf092622ec1d3810d012a143c6368433078a0f1c3198024917716841ce85890dda517445d864111792aee30c8abb0d7d22f622c8589119612fc2d086ed073a517445d853d22f2144490a85e10c0e18643198d1124dd0e9e1ce93ed074d22ee29f9179073a116437689cb0cc222ec4a6890112ee083c19286ab25ce178444248bb832e18cc303860b0bc2003c61c88848b431624358845908d21bb427285a11376270c31f90a1139e275c4e486610382217c345844328da144428285091a9a0f440838a1b10ae296c45d88bca8db1b7469d8ba9112221641c48a1aa8bb11642848d4d020e22f2850c4590a7e2b3c96e8b4083271bb419481928b4316242d0838f08b2517476790a0a8bb016c4658052983b27144b1897704ba39822d0d4930a7e14f42c486b10dda168419287410eca463469645a18d6216844eb94930a7e4a242888459220e51748fa93af062a307493f545d896251b2883c9c512c6272c3309333214d168622c84d9092616843588589292614fc26c90a11b5a10ec2189480a1431ac4a49853f0b1219e46d645a18b12524c29f86b10dda0c9c85081cb041e07c42d050a1a926144429e853f09b21ac44eb805b08a24a248508a8314b62c3c35f85e9242542864b189771396441c12e90a0a20f4a24027945d1396441c66c549388b21bb42c48509020e353496e88bca92318cc756894b10ae31e48b3548f8c82224442c8eaca91b1784a05804b110a2f8c4f5548b90f2)) (q (ReplayFast.packedGroup 6 0xc9c0dd8fb51c2a27244478891163a083c32f87c11ad224cc59291ff058e252c8ea8bab12c1162622f80e50af21bb428487390b9612920ddc6cd1c96082c90f405f88be03943a4875100ae15e437681bb0656510c32f81f120da16240298ce71e0e0f444c480e50af2117c25292a50dda017c43c8adf0f16355c90c90f126b916260728749037615e4376832b2886197c0f88d7104aa083c465906d0dba19042c484b10fb24aea465c0e5163a117c2bc80c9134e24d44e584b70c4235441d18e6a837703943a4875103762624952804f0c82261431088cb109621e466c805f07464aea465c0e50dda2b7c8878d3b07a214448324357809e183454d92b8837703943a887490dda015c19392e70f3a0e8c402804f0376188466c884b14922b7c43f86cd13e6082c4ed41bb81ca1d443a485790dda015c19392e70f3a0e8c40289730376082c59282df06ad06ee4ca895f03764d72402c04f12ee272c4cc862115e64ae23cec45f01ca15e454b8ecb094916262c48b048d9b392c2c4c2c71a2110ce0be880483772d1c44740e58192090c0dd80e5130d1056a478db881cb03240dd89a5137603942c486ed09ca10cc192907711f21d0432f86cd139e1494465841508761d944e48a971b7202f444788911266205463c88591a5a0b5c4b0808917a2120434c8c8514c11b36376832520ee03244d2845f1ba2265c87684370876141454b8853015a02f459a89331386275c103863f12c2313c5e2879c886710cc22f85890dda36b43668059086e10ec51546cd8b1236b40728678886706ec072858911a210cc3664a2b8a1e043489f46cd8b1203940dd86cc91a3117c37688d11942117c376832902162d042c748d187561b3215ac10b11a106ee06481bb056a08123d9cce912ed0ae64d38b6f13410ad606481bb23f2117c2c482b520ee10ec25284b1166a0ae22afc9a713c2513215cd0770cbe458c69c42b58f6603240dd91f908be162437682b5062a3854973843727da141428781070abe103488942b58b121ecc0dd91f90dda479422f85890dda0ae41ef82b48f67162422f87b323f201643768ca08f6706ec8fc845f08760eb470a8315056b162406486ed00aa353466e92fd285230e20ddc58923f20ad43d98b3500b203945d18a2b03764b1a5d1c3ab23f12cd622f86ed20ee083c21b90ce8f670ad497791f90b121ecc584cf0518b638523d9c2b523f21624219c05908be336c219913f166a3532219c45f0dda10ec21982b91c290ad606491f90b12016422f80e50dda275c3d98b8325162c24635843308562e8c54b84a5037602b405e84b128fa1af415a926498d731ac673528b8b121ecc8fc845f0dda0c9483b8741086e14143898d2c8f6747e42c4805901ca4a2c7828b090f663852945d1f900b2117c2c486ed0756328293bc4cd0949494e8db8929096624b2552c0bb154947e62c480e508be48cc92291f89aa3013c6a8524588be1bb40b0815d0e722a5a919c0052839232e22f80e50b12232c8fc8329283947e633c8e14a38b013c51a5163809e275c35e887910fe2b7c524860f2031457e94489d7289e1bea880c6c10d7a39348804a618dba1904530510781262a42474c32d23f200144744dd18e9651d215acdd1056943b633c9076a1cb45bc870c6211431433e355850f021a4fb27f7c199053208ba366c6790d9a45727e5ca2512bd3a6e0838ae69b9f0e148e24c2b84c6259a5face9b1fde252a5a0c5090e260b02072c0e50803032412140e580ae016c2c480c90dda03944dd89a508be10044e78b41063a1d043a289c917aa1b746dc86411122216475683d117ea373c8368ce697eb43944c34b4181ca1004376858923ca0c9c4c3440181ca10044c34a138012433a200c0e50b12117c06489a51376015c02d86ed064e232c2008fcb0e8a25844cb8bd51f6a083c12980ad017a284c4999163189e270c4eb8bf50f390f8e4d1898d12d6268430e92b883234e044be40e581920644072820592fa26044c48ec901cf2b846dc40e580b6015c2c486ed03220394195944317aa41b41f18b090e96039c37686bd13d61b044eb81c9281649da073c5890dda064407294430cbe013c43f8a49146a2612072c58900b606441f18b090e962d04072910113d61b04131899481cb0644567858916121d2c072804f130a25ec4b382631855039643f8a4916121d2c37682ff0e8a197c0c2845f009e015c02d86ed130a259c66c8901074624f454b84a52466031407280e704090f8e22f86ed09624aec25483a907c530ae43f88771492287466c823d074630aa0c8c191064e015c02d85890dda38543a08bd50eca373c7dac32708be1bb42c492e721c1393612e89e683230c9c2c48191041e34449d78fb4832343b4726858908023f2c193804f00b6276c88384b30d8221fc524845f1c2a232c32f915f28160644307515f864e385432f89d70c1d441e4ed804f13da27cc43f8a49259143b6726858908023f2c193805700b626e44ca895f0392385425986c117aa22043d190e5041e094c05680bd189e24c2872c05b08be232c870c05700a6433e1d4913e9c9b03242c484011f96013c4d18957131a278472650a180460752834c263132540664dc8db913953f7e16587e893c7098c4f14fcb864e1bb43a5874097ff2ffc4f541918c4218b40c889489f6b0b9c17290e500a5) (q (ReplayFast.packedGroup 6 0xa7c04d80d91c2939d605b829f1cea03640c18d39071a005a73ac4cd053e399c04d8e15071a4c8a735c6df16dd01f602f807c9aaf1c7c34f86a10705092612484cd1a22355a124c4cd053e008c04d80d9264609241d483ca84934c8c1c682eb008208041244e1585d63f0c0204df998f64cb26e9ca910c664df2633cc670bc5374692889cc849336b40eb8367049206b26d6c05b00ae07fc0eb803106cd355e14f80231cce0f341e58183080e34e617591270081344605b83a9002d339e2668e6699bb1c5c20585de995b10c421e85dc9943028414e84db22e203f252ac25f14aa2822642c25f036131ae22a89b498730bb43aa871897ff15346954ba384860a6c4b289a9051e25e4152893701120a844cd8255136a2e8c4df942f13a6428c165851b1bf12e8e4d48455168f25948f88936963b082c118905301422c260f1804091f30b2c0fc90c50689230602f897e8ddb1ba49b346478a7e15244bf85fb8aca26022bcc3031cea4ae2250c05f250e15e432384a112ea273c2fd86ed0c32269402f89d1250e1584653889d18f225d4460805f13a21584653889d18f21f049db86631392459c4a5858711f24d6c49948f9899a008c0b888df8746185a376c05f250e1bb44ba48c192c20bb44e4916712960664149822f0d4e4ce2376c05f0ac227443318ca7113a31e450489c88bf715844e785fb12c2017c4e88ca7113a1f044e78f9f09b224cc12d86ec894315d42b0805f250e23e425089d3137a269c653889d161e231c4e544a191f2191c2bc84a10c5a188430c88c105da25240cc82931fba08bc03a86a716fa237a460c4a111822ade4f68a9789662782460c05f250e128431088c10ac2278465591009183017c4e644a18ac2017c94384a112f225bc460896a8943158402f9287152e2adc250807d163a46dc12a8267161212cc49490a112812c2649690a112892ade02f9287137e26a49218c9a952f158402f8a97156e2c242598f93163b198c2c74b09a6da40dc4ad825d26392ade54b856100be4a1c6564a9780be4a1c92192be93df19844e648f98c8e158402f928711f2274c9348ca7113a2c3c4bb89ef0c42272a4f7c05f13a6198c98e86bd04ba09a4258839d12c627bc49a48f98c8e23e454b45fb8a7e1ba417685fb0e3e17842fb8cc905a523e62b0805f250e23e43108973194e3e7c44e84b109b22c3c49882690d8123e602f9287195623e435e45fb8a7e1ba417685fb0e3e0e7c1cb860125260b4a54bc64700be4a1c47c805f17fe273247cc4b11f3d1f460a2823a8ddb0e7452090e28c8f15e4376857500be2744943856112ea0cec27289bb0cc6270c3708ca711361e2c82f889f1ad2227463c863f13ae27247128f230d16459c0fd84430c8d1bb62b0805f250e1bb44e989c528ae1f42376c5750dda275c2b0805f250e23e455b89c691f31bb44eb88f88ddb14fc4eb856100be4a1c54b8b090dc2329c44e8b0f0dda1af48d08e9696132a5c4eb805f0ac24a1c3e84ab7936e2684460c8c1194d1f463e88ca6952f14fc02f8979138e162496582690ff7468449b45898c7e32f22bcc5790b12273c2ba805f0ec6336c4c345898af2017c2b0858913a649a44bb89991396198c13185c18c424c722c4c56100be4a1c2c4862112e627344ca8c1b04c62274587857500be1d8c4f691a91e76268a2c4c5750ac2017c943876319b64bc42e045798ac2017c4eb857913a2287c4e48661218115e62b0805f0af215d44eb856100be4a1c2c487fb12f225bc4b58c1b11832a8464d47fb93ae158402f92870ff6306c44e8b0f07c64ae464d89908ff7158402f89cd1352246c4cd89c7137e49cc93088c70cc2354446083871102110c41b83a51ba61fea2c4c05f0ec61ba429f85890b461c6c6c7918b254e438c523922d216117064ed85c10d7d23e602f92870ac218fc6f1805f24c22fda3cecb0f1e751bb64e189c71d1a484c98e45c190ee2a7c653898a8b1f1b8498e458980be4ba42c485c10ec5162629f86e928c115e64e989cf24d225dc4cc945704c6198c98e4401858e3d4202fc40100bd0946130893281cb077c0f2836c819330f45c68ab680bf017c064805901ca15e4376845f188e23e439e40c980be03242c48251130d16262c480e50ea2017c02c8579161204343ce405f8192017c8ae8a970b1e261a54bc05f019245742c4810b130d032607285790dda032454b8b1d1e0a1cf258ec0c900be03942bc86ed08be311c9229232952f032402f80e50af21bb42c781bb08be311c39e923313fe4b8421b8a970992504a402c6491b5506ee1928740819303943a8880500be2d1c4bd858908be03943a885790dda16849198b09163a03244be86dd124a261463e81bb10f12d1e072857900be117c2c4810b24660434128879da3ae1e72128c0e50af21bb41284b418c42336259ac93f04fa249a54dc64f219129867f08d86945718847fa480580be03942bc86ed100a117c623873d248a48cc47cc9ff086e4b847828a970a1e13241928068900b017c07285790dda1d443a485890b4230244c486ed01ca15e42d0810d100a09461929077086e10ec1289064900b20141d1879c91a3013c68248cb809e376a02fc6ed01ca15e402f86cd988e07cc39e41bb8c8203942bc86ed15be1e2c69d938d1d59017e02f898701ca1d2402f89cf0c821d444cb80c9134a) (ReplayFast.packedGroup 6 0x41f433186e324ca00cc1458ea10d6a3bd2932cf8d000e12c40029039171e117c482867b20fa1b8c33185610036005402586b30e52227c6b491bd0d9e18bc31a885b225e18fc8ff51bd8d9217141e64f8d800e12c40029039171e117c48286a90cf630f45c686d3049e3a847c6875920fa1d4c01986b50cc61b8c60483030a362d9474191bc9f1b001c258800520722e3c22f867b002a30f481a8595096a36947c68e0a8b93001c258800520722e3c22f86a90cf630f45c682550da6093c75085c90b2a36940198dff04be44ba2e4c255207212c40038005002a30f43ac85c9006603ec1308e0aa07349842588007000a005461e8b8d22ba013c93286a90cf6115c22f85610016241425984b7206a382c83e86630dc61ca498e889d04aa2c3c07d824f031240e2945ccc10a92079410a52738a921242932c4b12585498602592610c424572930c6190962001c002801b002a05c41e694230cf549464f5804a819309bc0648886a42b3ee41ce8fa5097e154490a524589a215247aa522d943245ba910c04f000e00143968ac90ac2208422f928ea4331b6c2cb8005000e002c9d18f5189662dba749c3030d6a3a4c39880ad0ac20d5c1d184ac94df25dc537894d133224d44e98303137a465c7a887e694df29bc14d8d9e94df272c4cc897713a60c0c35a8a6f19264ed2203c493081a36f2160c407081a176a15dc2c10d460aea8fcc2631e7547d64d4852513a547c6104904298731b9c8658c3923cb377c1df51d7a3960d9a8e8c2ff228946e614d8dfea36f00941e751a98cce46e44f55183881a08d497c848b0aad062e2ea85dd026e062a795ce8320123caa8bec28f1cfd19be1ea866f0c7537ee3ac84dd1bf545c657186bea2c7116c1cb8495001e1822887c29327554406481805f123543c636f90ed92f2017c4b650c38dde430a871c97312f24a5c33385650dc61ca2867c6ef0585432601d855aa18b274c2b289b2a183090c4d948e191c201c48e850b19d8225da790c89b11422b7c41b911f0df616bc2da93ad07ee15a479050a185fe0af4836d31b13153ac675889d29fc326b432289b29f6b25b4181898e9eff266428d898c91fb23f406b4483890612249694f519926460a765d0a313a64a743944085834a02126c7d33f17b5335637585491b1d31de09a8153031d0fc6828839917a5047636d8d9b0dfe0fc408e90a497432d84181942b11391c363788ba08e1325bc2b2896c80f701ec1ce863514d23f445b6870f0e1901ee2608635155231a4534845700f63f4424991f50e12002403a8c2880f718d463484c115521b541478a690e8e4a5c3a98755071e0e6403d8a8114ce0e8c1d585611d961654199815f116e31dc1c289c7139a186c66a48b78dd6462c45b82be9d97130422b8ddd1d9531de94b8c77113a31e44c188c3130901ee26086350daa0a3c5548c6900f63e8429f8f8502c643ba03dc63518d2130436a828f04aa01ec5344eaf8cc63abc062d31b0e5501ee062838f00f635262608c2f88ae2e3a03dc457185e01ec3848c28818b02b43a392970ea61d5426084570ac2058c87780c50b2a124402d87130e120cdc6a4898b18ee3abe44e8c931d5e259a791c95b132225bc18180aa9e0f14447e84f05a6520102765cfa10a7e1ba47bf4e758c9a1df2735c243136938e64bc9297047d38560cd8040916f084c45b4df9873a135c71c84969acf18a46b34dd18c5e37426f9c4090d4a3e1a065c83d108e28743db87c7047e06cc065821e9aaf296c587917d0d7a0e142588d3f88ae12323fdc9bf09721fea69ccc7b136626f428989a697e31bac5f84c4b8dd61d4c5f8c7190e2e0b9458b40b7812602da363c2cb0d8d2f661d18bf095eb1bac69f487da7664ec243ac04115ce37ca3ecc6a70d520e0a00bc4cd002d0926442887510b6208458a8e6a837b0a7c0118c4a816f4b042564019a06226b200bc01700460a7c07c80930fb2005c0de80b700460a7c00b80f90126027c5c0800b10fa00644428c210a4a0924319863500fa216c43a8821096639aa124d37d17f906f623084aa816f005c242817d00460a7c07c8093013e34e45c082ed05a606f41d480b7008206541008bd915ea488431a8e150d5201f46fc8594837b06f400b8023053e03e404983a905a506f600b84ac816f0e341e3844918da4ee42048d56802f02dc05e80bb002e0ea4230913f099a092431a807d145234e40de80b7002e0ea42308df905da02ec05e80231c2a30f42ca81ff0eae4e9a70ac05b085e06b41e39359253d37e6176874b21961b9c25287190afe0efe2088556837b06f41248633016e19541df8016941f164425243bf899a34e405e82490c6a01f401183a908c2283c1df83c7071a0bac020819526b24bb40d64d39853e026c66bc1831ccd0efe1df838307fe10ac1f24a0f88c20ea405d80bd049218d403e84cd00461a9c1bc8a13078e10bc61e8031063a4d642ca844f26e906f61248635017a426c3198a29017602dc03e8619099a0a7c0118e75002e0ea423083c7088234e401e844f08920ffc0888c3d070607fc34f8a0f251206f41b382c71c2a37e44478c79161e335c6168c9b2591335e66b89a29c2b273c4d389bd096651ea0dec6a70c3203648d98231037a0b1c0fa865f1c2a2c6456f85e91bf2271270ac85f0d1534e6266829f1c2a399c0c18d389c2b))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ac02f8335120904d6084813523d5092608491eb00be241437285c9021247ac02f890508aa03cc8ae80150066098c62981250d8221e4124801b000e00143f082d302960cd62b182e1894e40d20a5c455155611e440f83ed09e638b40a58ed685a7098c62981250d8221dc50e804f0fc2376c3eb4249821247ac02f890508aa03cc8ae804f0b921b7c19a401b821247ac02f8905002a00cc079915d0b92001c00287e105fe092460486df24a221e45558adf103e006c00584550a362c4488f8db7105a1bec23c82c71ed6369c37783fb19de1df418080ff1b523ff42108f72803703cc8ae8249181204248f5805f002a00cc0038005003630f4561845715aa40d458a92331c16158462f4249800e001400d8c3d04922a040054249802a00cc079915d021247ac84b8da704c60bfc8d685c900be1b9c12486c111061dcc440883710f22c8481a89050f36144c1698341067e46642da42d3821247ac02f8015006603cc8ae90971b4e098c17f85c90dce293c124c007000a3dac70882c502220b8415e41c1809e09bc74041098d0e21dc54f80f322ba013c6cb80150066001c0028c3d171a0bfc181882d110e403c129403781e645742e492510dc221dc54f80f322ba013c00a8033006e425c0038005187a2e345b0872d110e403c17f8252806f00dc43b8a9f01e645743928727244100de00a803701e6457401985c9038222745878e89002a1c8c61e8007171a001444382490212403c127424981e645742e482550d8107060798f5722b900de00380050ac2159441c8820802b03cc8ae85c9000e00142539035002a47ac01b82d31812494443c882d1082216c12485610aca11f4410845f0de20702124c007000a00dc416884110b6085c70882d70492129c81a80f322ba00548f585c905a630249288877153e1b6c149804f0e5a486417f8ec5031a3342124c017006f03cc8ae8007000a3dac124825d006e221a124c47d000e001400a91eb049203cc8ae85c90d8221dc54f8821009e1b8439485611073117c919447d802a198c8f54037800e001423e803690571b8472b4249894e40d4079915d002a47ac2e486c110ee2a7c099c04f1b0101762b28c44802b20ac079915d0b921af443c8b21187a2e3402e8ea101e6457400a883b10721aa443c8aab00be24142539035000e0014705818d007a04cc22b918f0016413c7b5401590f22aac61e805f120a129c81a80f30b92001c002801b002a29ec7058a810016144c82784551ed611ec16982930106374c1244a7b987a21ce2668484907730f45c6805d094e059c41d4839802e3dac12e8a41000a005c0c18c3d094e20e241dc881106e017c48290350b92001c002801b187a44fc54085612286002a41cd21d10e5129e079915d0b92001c002801b187a131425384ad120a158483e86e32352012a415c0f322ba188402547eb90fe29243108dea8d0f03cc8ae85c924a10cd65dd9250826b017c372890482073b3c8f540f38996001c00280f3026a040c154cda7105904d60038005003630f425680f30afe40d41548033171e117c4828d490016144c2b086a90b9200543698747181204d42d7816702ea03ec70541358dbe144c2e488351066205456f8a3716222ebc04182c704623daa081c007000a006c61e84ad01e615fc00a81030d9205c2081c007000a006c61e84ad01e615fc81a82a900662e3c22f89051a92002c289856108a6040c797829b1c16204c7b5410384aa08e40038005003630f425680f30afe40d41548033171e117c4828d490016144c2b086a90d42172400a912f03f2040c4428335054e1a1c07a81670fd604d2343c6a1015204ec09c871a826b059c0c78bef069204d43434335855200cc002800703f2006c61e84ad01e615fc81a8b8f08be24146a4800b0a26158435085c9194a382c0ba85af10761dcc8cb834b05fe425c16388a510561c6a081c2a90066001400381f9171e1b3c30c801b187a12b4079857f206a117c4828d490016144c2b086a10b921f8436f83351ed6329470581750b5e20cc41d8adf103e1dcc54d911f1ffa300c081433583f223e45d782cb05fe0c0444882230e7e35a4045865f27790aa60038005171e117c4828d490016006c61e84ad01e615fc81a851308a61d3c7968b231b4a382c7b582551e2103ce0038005171e117c482801b187a12b42b084531a92002c2e491eb0b2a198c07980330eb23cb468f8a871c163dac75080890d6a1b8c394882d113a205451b847b110a144453e40f3800e00145c7845f120a47ac3718663003630f425685610d521a842298d49001617245c68839110e29ec079824f066a3dac17f8255051e382c397912f0112227445182a903f220543b986c9068a36bc23d82c71e622212154c007000a2e3c22f890523d61b8c00d8c3d095a165422982a91a92002c2e4942f1812420c28d8b3e9073001400391eb0cc6006c61e84ad171e117c2ca8d49002a012c617885b17fa425431a8838985f4f5431791bd0d9d17260028007096230bc2e446c78606095c363467b83f229522e4c007000a002c2e480070962001481c8b8f08be1aa4350867b24c2006c00a8f8d24ca40d42ca84b51c1605c49ee82a3066a0a74364804b225e00cc7508f6b03f21adc0d88a550f5e197c50e94710e7d49967c680070962001481c8b8f08be2414229867b0ac2) (ReplayFast.packedGroup 6 0x49a462246f39d96272a21ace2f05890f8620286a30e0e0f8421a83e500b606a41258737061e1bca21ac70700be090c3ad43e18e0e0f8402f82430ebd0f8638384050d461a841f283e100b610d40d4824b0e6e1294265875e9c631adc9644e11a78e06325dec04f1779382e28b8fe51c45001618f831d000937561c783c4830316040c04dd3a1d2474a04cc09900a136be0aa85d68a9702842a5849088bb117422d805088c7118423180509b4f2c5c2ea8717081619626a6d253246935269448cbc80ef1aa403b4cc98c4e26b2640c6fb13a5316e4e389b70aca26b262cc31305793136189804a8387070c1b84c3d82763f746ef44678082155c10093a688cb119c2328050865f25b4289896e80a7407419786c080a30144029405585263b141758f0480a70154029804a985f1aa4353805f0e960f9475c8d6c983f062426f8484981326a428d89b491a7234c69d4bff8c6e50b41e74bfd8eae2a9c1b54bef87ea361a5c7c9cf19ca2742546c74f15192e365d78eb727dd2d564d6862912852d4e4e2862912992cfe3508c58963b0a0c77f4b1589a23d5257acf37113529ee4ca8625127d293e2bf8742920b027c465c4d524e5229622a8d1683ab0a64011863303a9221e0118f09017a31fc0ac8c4c910b152438d485b858e20944498b10908718c470c483b8c662d1241cc54924e6123404183852005125e3758bf115ce153c173871a845318bc46c839d286a40241e785cf1f0e125c3528228905b1d34367482192e2186c4b94687898e50ba2e4cbab18e225a2253cc5b0e7e10f43a0447d852e2ad2116c40f09190296052822c820b199c1a040a5894e0b8c1059231004a1a1c23e80a50b921d4c231919d0fc204140398ae7046236fc5da86c90d9617e42ab8409079d1f861058af485c31bac161422d8416129c17186eb05c24f2c116473196aa11ea116c47d0b921d4c10582e30dd608b401f803b0aae5212170c2e1014a118c23e85c90e8e1d543a9820b05c61bac04c84c100f60ccc42183370586016c03c910a8e5f0a141184687814a172410582e308ba0264664823103361b2c5b6849088fb029412186cd1a9a44346ee922a85c3029410582e30dd62294039820704590296253820b05c61a1c5da82e108fa1cbc1188ddf01491cbe23e82e10d0e2ed410582e305361c946ef92708e4b078c0cf447d88fa0b8c10582e1094e1bac9e5447d84161a1c5da86eb1b7e17dc23e84610d550b862e482e10d0e2ed417186eb0e4a2c742078fd08e4b082c16186cb08ae1234248840f0ce90b863438bb50c7a17243a387550ea6129c10582e30dd600fc01d8653286e2c7406782c307da0b8401282850d921b2c0858069066e016c0b892972806299c1d18561190225e44a7940513991a1e10582e30dd61b348bf437786ee180a2e4c2e30dd61c6c34385c90d9b14fc121468785c61bac38c871b08220b4c105868700822be403991608d0f00ec09d822c8b930b8c375871b041645fa253c20b05c60a747a682310486026c04983ec88fb0154029805101e50fb610582e30dd611f21a0c7310d2e1cba170c7470eaa1d4c171899113360b8414e8f4d048626344c7856508aa1b8c4ca8f350d663bd2170c7550e8e266c3a9899105c61bac49382e10682263c1f68c1f0eaa1d1c4cd8753132215949fd447da322033a1f6c20b05c61bac14d82310132028457c811102ba033a1a0c6eb05c61d543a989910e8e266c49382e100f61bac17187550ea626443a3899b124e0b8460f853f176a1d543a3899b05c61bac2608fd1081e2c7414288d70ac24fea19acecd02e10b861058243131a263c28984b50aca115437182e10b5a110419a88110fde13c407f82c2866b11e423d8385010608c480486c90d960f3a170c4550a26082c41a88331062205440f8a9f08f6437c04186b504620a144b442d385c61bac38c871b15ce04c457c42a98afe1b32124c2f30e31052e31f89a08097001402541358a5a19246cd411f81124242003cb530ce63752002c0f322ba1724002912f0c4a1af443f8a49000e47ac002912f01e623c48ae41098bc602ca081c66123fd03263a4821517fe1c62019c8790037013c79b4015807e0672003c005225e03cc8ae85c9000e4942005c04f10fe292489540079d9e21fc5249166800b032408491eb000e0014079915d0b921b041548877143a002c079915d009e006c00a8ddb0065002e0038005023e38c4081800b026a48544424135800e001408f8e310206002c08491eb00be03cc8ae85c9187a1bd496a86ef1c222b0c79c8b152919032600a8033035e03cc8ae8007000a098c064411f8b9203cc5fb915c820704248f58007000a017c482811f0a3622143738513206a1d2428881031ed61c6c171882c820703cc8ae85c9002a00cc08182630d8221dc50e801b1195047e08491eb000e00141548007000a20b400381351c223dac00a803301e64574131811f021247ac02f890508aa013c2e4800518a61b0404188790f42221417191b51c16317c1704135821247ac02f89050dca04248f58015006603cc8ae805f120a006c22a804f2019040e0848102823f04248f58007000a0aa4079915d0b92005401982630d82220c3b98879021247ac02f890508aa314c00d8249068e047c0a38135021247ac02f89050b92001c00287e105a6052c51342d38212)) (q (ReplayFast.packedGroup 6 0x144c75b4b2b8aca05d48a147a58f4a132c8be47a58c621a1c03d90371cb226444dc8c69237225bc35b8981066e46243a389bf0cc63c62060c6310d0e030453189810182118c344479f9ad21e3a384d33d259e2552344c7091cb218c4634807b1d121d1c836925124ce090c7688dff04aa132c75790bf015a227445088a3095212ac63c88370ee615841d1898512323a4491084550d12263a384c07b12f9030603d82431cb218c46348687066e3bd402891890e8e03043cf8709131a2f2c4b5899d13521b945bb8c988f3f01ec3188687066e46243a39297014a090c72c899113f2267c4d589bf12de1e7c22a8a22818303045ee479f8c621a1c4df89b90d6601ec1218e5913221a942b08f2f201e31bc44e80ad19263c8a384c07b048602943a387090f4a2d1c481892b135e26d43cf856b0ad23dd4595479f936a1b844d786b31256022425a898f04da05d448181af188a355444e85230a4e1e7c06b8e799f5600825a3c07b0486144c8278b47124e159476547a58e8e01ec1218811153e1e9449589371262313e2b293628e13256428987088f4b206c3d28811153e1d1c052807b048639e44c789af136a313c10c80ad17ba3ed273cc5130dca2d1c2b28e78a3131bac8c44b4780f61d1c5a352519d121d1c5d14ef59dea0142826c931135e26e4826895e9deb1bac77a476b92fe25f4492904f12a5109e3b58426a30f0f548c3435b89a60d6c36952359d1a183a77dc54d154d373638c8dcd1df52abe0448aaea46726bc22a89a2a46326b422a89a0a457250c22a8940a44324a422a892a9917322c82740818102014290ec73f02ca35b2518ca3117a131ae63589a8a4330b0c97551558dde1d3c8aa43ed84160b8c3758dbf058601cc09683eca42b0b5c49e51eb863a0dba8c1c6df15be207c37f84f1058e03fc15d50d7875213344fa4dc7927209d448f8ed51da6095486b9183127902d6107836723d600ec15d82bd0de2371c8e180b5022147ae10791c70495460e1078efea1af0c3c49e4eb5a1ae3ad48c151d38312137c2ef51bd8c4629527e0c81f1f81245648a9146a33b118c8a3519985da46463ab8720a31f1864311860b0332252a407c417101d0efe38d83bf0e313c1617a8f04a307160c025517f892e254a8aec7471e853d9e04d8f66a27f0cd40b884a5095a01648a54377816a06841bb8050a25f18c461d4efb8e2e3bec38c512b8dd6254a106c20d00a1441688282f305ea2b9c89551058dce1d24882510d81364432895cb17042944361418230a217460c38f51058e321c6c3298b168b0b160c2c250df8dce233a84bc56526fd4256373874d188e131c2bf832d0da6089412289ff095939663aa8e58a1073854117507d853a4702101c36b06e207ac10145858b0a012a109c21300a141be2fc8494811f023c06b4f478c3e3d1a55cc26b15713ba63a98ee89fcb3f9437d503589ba1d82334c61b0cd24e64345500f8996403623184a895432a8435f5003911e2c3c35f4b3ba2a22cec7b94fdd850e2bda7c6c6a520a2089c248840d09253dce0fc862903613dae79889649eaf144c4da4ba3974601ec4d44ba38c6a11a46ff84cb17453cc6052898a96ef1d4c3a3899f0aca26a2384cb770682090c4ac895d12ca11547888963225a223c4498815106e4f7474489210e9e12d44aa847b0e1205d4043856726853c463a38e8896ef0d0419b8b770dd602944b2874723112dde1218dff051e0a6c4a8895912c6115436f8b769deb084c8374b779a76257c44786b70f210d0691d824316ee0d042b28e05a37225625bbc72312aa029414d89990ec2381496b4341848646e44ac86e30e1220c454f8b6114c6254219bc2430a22155437580a524763a243a38713066e255c4ad895912aa259422a86e30aca1c244198831103e2a7c2788b6101fe254410782bf05fe358c1a04709a7ba315449043378486155474487472476144419b8b77135640dc4df84551dea1584788892d01123d5c798889d102a1f0423d84b1145e4d6c3844f578d6a298c4b74f3196ee090c2aa923b1d121d1c77a89911e5f26fc81b84cb145e1c24181936d0e553c464df8991054a133c4dc86b30cce1e4444e872b05fe0c0c5ba896e9deb0cdc1218b77135611542aa8e890e8e26fc81b923b1322298c4b786b514452dde19b82430aaa3a243a3923b014a14449ee8b4716ee3c446aac98f12563bd425a81750d361a642d7883510621e7c54f8c4f1aaa1cb4056820f051e4412788c2430a221554052923b1d120cdc9ee8747168e2ddc22a86e31cf22f444938ecb88aa1b8c2658dff145e095464c91f29cf3204454f84cb145e35544b486b5194d35565b08d54968f266c4da893708aa09b45a34b778aca24ac4d78b2b811215944c7826d02ea12d42b58667099628bc3848fb516560b245bb847b17432aac419934296ef1acc34d8c96866f4f744cf8243133a15547448747135248ec4c68511066e24a44cf85650dc623fc75984cb088a110c517896b0d6a0c0c5bb8ba1114602bc3b98ecb1cf10cde121899d131a20c454f8b7714c625aa0aec2c3057a057419b4d5592da25444918455102528865e2863d1aaa2882782cddf0e313bd64ac898f1356204c4954ed786520c9c0254ecf8b26012a765c2c9144d3ade37293be9d431ad45dc4e898c6a2b4a3afc56519c5025e04b80508e6f) (ReplayFast.packedGroup 6 0x4c144924da3a12a15fc6d15095a63642544b3531b8dce1d2411c84a7055219e2749c6671d254ab639192ac918315a42b188c1131510a62148da8a633083411a530f93e62612693c46318423c8c0d28d2697cb2f948964f97931211544c0851708f228dc36f88f70dfe3e5c37d530986360a1c1b45307810e314a09ad11f026a1df4881867114b94bf613789f115c22832978c56b21ea16ba0b5c56b02d5437686e8bcca5df2fac492520b9a0a468e8d1805f2559477614684cd110d476e25f9092a31f49cc2a4916981220252886cead09d21bea7a9c86110ba31e454f8cd9194e0e8c2b08d589e47132478441a79e464f040d34f218e8e1b9c39f48fd91fa11ea5b5c6db1e411c1637a87048683165c1a048638d6e218a132c6db16d501e602f8078819709940654d53a54a354a39bc7230e6d001e35980068d8f1ad43634579809e15e264bd2672681306e9338c1a98df1bd4a1f4b1d8d6a325a572c6212415284e310918e8ff71fec4e848f984d623e22d0c15f0b4123a631193088cef1184509455f88c64c3a24dc20922190f862318c6e8423017c8b441a184122c72048c45b1ea501460488050812b0254028409381260142086c10d00a101d603a805080ff01fc02840a984220142004c009015104460048110822b002408a41418282082423183e10afe164c2c8803111d2093433b80250936128c02881a107220f1c6368382882b09dc53a43e195ca476c104824d01862f543a184630cee068463086e70db2050402888e900be3a0c1d491dd072212c426283831a720f441f086030c32105402786bd0abe21e443f8adf1492289480c4415934a27244dd8415139d476e196803091d308240cc81a51df223a41264ae58282082402d83ab23b62b940cc81a8a5d3250c28d8940a5cf146c4be51079efe263a0a0c209163a02f4610832d065605040d4910700a14b961d584cd09594b8625b808900694b7e441877310fe35a40fc8d87069211040b385d6a5bb428c4e9929d258e1caa96ac44d07560f125b2c57f0ec91e2628987889403008c50046f3a302431437948b18d66068c4588b64a5a70a2c74152cfa7a626ba963d42713a53ac67588950a587503c49d52c1937a26640ba8934950f1d3c54352bb9d32249c49f826512d14ace4a2856512854a9e496856512554a7e90689a283d70dc40f5836aa527188c4a1528f85fe0daa8fad1f5137d49c64e9929d25b227aa932c52517a149863e0935aa4a726e47b28930a44319dc028520b8c464ce44a55113852a40825b8c1891697137c2eb435f898a2dc2160c2ed16961c6409d930115ce078c208865d2276155a038d20b05d60ba41258b4306be07a48e385851d6a06e43a182c10d3e1a844268bd5222601c4119520b84960da40f4822f0372472a237c69b0df611bc2f346058076233c57381970c661a7c30251e588220dac1b4813703be01028cfc6e72196104438c41eb83d6472a8a1c6e7013e432c14a919f22822db2855c04f1775421e04f92e48ebf145c3af507f84b2187c65d500785463692706c6df08aa419c5884a6d859629b2511c20b07e30fc473443bd8a2e337a07dc457017a0a4410789f501f60ef441f418f8dc6288a07dc24d01f603e4706809d031d3f5e12b8d1c9f570b1c1114d1d9d020b2c68e4fa18d662ee27c2c07b1f4119d622c9179091a12448e683990ce93c4e04f907e9b3f135c6cf4aa98c6a2aa2748d3631e263a42554c2f70486017c5548fa080e701cc0284aa9848614d4269857518d22aa47c24fa189822a147bac6d505421d82789c561074646ba384c7091246254413689689d63255418189649797266c4b28eb114150ad637882b493f30dc41b4815711551bb601e8ddf272d0bde121853f0dda3f42115c13903c208ac17b46ed93f214fc3768dbc93f31ba429f8459098212348e6810d071e0142366c9f9048613044fc805f24d24ab4366941f1796029436c824308b212347d08385239a020c0838f1300f6295c370894f138e09ac31f8629210d3c4e1cf8ae723161c7a5e5c6e11335295e370896493f327e434bc6dd179506c60fc862304ae1b6434b81b093f327e48d180a50dca256436c8f570e8e01e44b69401131e26bc3308f131286295ca1a89ac9e271d1c53449f9a3463d5ca0086e5131e1b643a3807912da26bc4ce8e8913f11ebe16382ba8363295c0d8865f0f5e42ac39f42e7a3122db43298f1280f3083c19281bb0e7e10f442691571a5a0b141738079022127e637289430cc21b744d980a512b21a6c52b9167135a212c24b9189155627e42888bd11e8624aa7abc6e10dca26d2797c753092d3c8e0f781a69e33212c5044ef5945a24fa765c6b727c50ace35b895512ca3d3c1594eb78afe1cf2757ca0d1ace223a522cc7b148a2eba72cd2d713313556a0b893699332f744938fd712412f765ee827104da24fa5eec95504ee24e25e5c6e513652dde4b78a2d12892d1e31f89b6959722f48f28dcc8f4b1adc56546899eae26a2060c63118d2030423080091bfe132c1d4828f094a12ac0b19006837f2fac4ad40c194c603045a38723255e03046ff81bf0c621a1c5318c69099644fc1d587a500f6090c23181ad00a21a2402b920b0b2a01a48074b4794c646e43d280c100f6090c3188c69168e1d1c37381ad255e4f025a3d297135226d449b8c6b12ca))) (q (q (ReplayFast.packedGroup 6 0x4fe43318cff25d2441c94f81f91a4621246f54cff99fe25a449d89730c8243e40814cffa43a4ddc1818cff27914876331864125fd482e096815a958f1b6c1818ac714150ace4aa895f12a22acc15944eb8f1613ac75648e98c8223a28efc111042547364b6851b12d546de16382bd014d44cea0080a68e9b131c2bf874d0f2f0eac8ef474d8e9a1e5c426804b22660aa23cbc74d014e1bbc613873d064e161208cc6e70f2e487408c514d81d63372899c6ef014d42ae0448930a0b71bd494f8d3a9f2f24ac044899c9ea7090c4ab906112b13d1e2638fea9e0f2c6456f85e70df60e147834f2b8de24732767cde724062a940254eb585323c4a72ac3051ca9221e2668463110d37561d48dd49cd315f49014bc38b022f0a72fc30524a9396e1418e689c4f00bc9364df3812a03e2358c3a9071e1ac20acc1590095379e2c88ece9b9b148472d4d778a2245c25dec4551779354e22a8bb29a8f118c2574cf7841201542f586a10d3e2b1406192f300960eb41c98afc995f162c2c3804a9873022447e4c1788c612aa5bcc1a116f23082600c3170632012a586c20916192da618d81a0964716143a14ae1911e22245878a9f0d821cb44d8856513752b6e16b8b9904fe0c3c57b82bb02b748940ad811082f743d40bd4a858d7a2b846ae4a45899227d20a7c25d029d070618181c091ef15bc182872c8ed71e8443c44e1a1561b02216d1190d7d0ef60448a448363134c56d40cb89c22da2053c0cb036225f4121897f0c5e029c28d851313121a1c4c040a7899606c44be80a7124a10b44c084b5048625fc3b58835102a20cc56f8985077a25ec0ba861f1316032c31785e50d9e1d1c7cb476b930a06c4121897f077a10b44c0897d014e249425a897b02ea187c4c580cb0c5e132c2d785b50d9e159c3a38989254a1dac40a888f223e3e3a3b5c1b1048625fc2168981077a25ec053892502ea25f425a85b50882032c31784550ed611e41c28f2a8c3f15946a38e26885b0ef44bd80a7124a032c317898523461374416898b0d66199c2168b4f12ce41b40628261268a2272216c3bd12f6032c31791a3014e24940d8897d12a60224136868713124cec11143bd819618bc56e833b014e2494065862f0362090c4c288f713020ef412a828b052e0a844b3876b127a009435b88110c4629c450e823f1d2a02bc265913f0fba2cba1dece830195029e06590fd019625ec9ee83bd1302029c8698952814f24f406587cd12ce06c44be824312fe11544c280a7254a28b21dec0cb0f9a259c4bd93dd127a097c4c284e30c5e468c4168ecb131506c606583bd03620a2c46c41b1930a10b426981b10e9a262c33386b30ea626244bd8a85127a07e43118f531a4506c64c28a85127a0ef421684d30c463bac59681b11316187c3308d52836310b406583bd09a62cb44c28a85127a188c4bd86670362354a216c3bd150a032c3e684d7073a18bc0128b4f002b0f3c1e5842d073a4ee422880150c150ef606583bd1646135c46c839d0c5e4024599c3cf079610b49dc84511be62d12591c3bd01962b2e2698228877b2614542893d0c46259c0658953077a262c33382b712f62b2c01284d7286a0e743178755079e416c4c484410c8233da565d0fd01950ef6542893d12ce254c12c805f12fe2b2c3a3874f0e9a2624952898126760ef2565d43501952a16591829b12a601ec4c482a12676032c3188a85254a2b2c152892504aa2614599805f0e9a25fc1de8980966725ec4b386b7131641b43338a650e552c8e60080ca9597032c260917c907347c454888178bc20262065cacb12f6032c41c881713062c8c3a38eb52876254a591cacb12f6032c40b898300f6130475a8b330da52b2e06588392866205a30fc74d0dce0d6a065c0cb18722612065c985130624f430f8839102e1d3c008892509ae2c8c4a98a870f26259c35b80ca9073261489989891b9a26148998989159626044c288171072205c4c2807b187120e63a984d3130629cc4a98fed156a0d6c12a82a10d4220e449e4acb930626144c585650dc61acc3338de70e51205e40b898504863d1c4be4817848625fc4be88171312146c9528985130632bc60b861b1aed205e12189850e8e1b9c45e881718724f145654c398cc24c2a40bc981130630e493d876b102e28e43c98e5f12793d1e4bf845513163b444c586b31a0e260a6e6c2f712fd170e26d86d483630bdc0d889810ea650d20d8c97f130a24f431181f90cce389c44f8d690d26110431787cd09ae0e748db40a78b2e2614053897f0362262c7688e27113a170c9ee8983127a1f341358ecb12cd06c64be897f08aa085c19d86e70e8e3d046e689670c7a45744c18e33127a188c35b81b1187d389e76885650d664d022e1c97d018e261447b8a5b16921f049ee893d04d6170c7138f469d6b261430d85e513124a9465790889b47341443c89f09adb0624144836e917b1b9c45e8749055122f637388bd0e923ad42c28d6d235a1cf402c89ff0862131473e914c9adb1d244c28585000a19e43a148bd9b46261c6b687490dce482c2a48fb91179482e6d1898712f635b44a9826f261e21e402f897f12fa425622a8da7809e482a6b6c7490afe35b432f84c500be25fc373910526e2369c4c1928b04920bcc8b086270c7e25f40f1871b045e020c22a851104aa314c82284b70882) (ReplayFast.packedGroup 6 0x14044e3912d1b4226d4288852b0a521164554894f0c52135c24683850bce20f458c8a1710be286c345802d0886201c1eb477184920d444d48771286a18bc2e187608ee309244d484db06a2274c4df86cd138e19548968da1136a144422c891d091a2f2c01782a30da90d464d483510ee201ec4a747718a02273493d899b0ee203bc84789c681df18bc1ce8ad701de45da3b8c99b035e328400a941a86a326a4280807b129e00947358351002a506c4cd435192ca1d544e689a9170e115c93e897922ce212c83f9435138d055e3aa829705da0da41b8815706a20632124c2490ee22114429868988d231ac36689cd17461a244e38a8f0c7e27344a785011f02266a344c469137e1a246358ba3139a11a42658aad174a2d3c3e690c717a315841f04ba5939a1b349314aad8d9a2a3e547926290a726fc6dc89d2908b09244df8db910a51dc62348243049218bc4e3863f137e11a428086cd167a274c31a8469137e1a2463589c70c7e27347b5894f138e26fc745884516321dc442f8bd1126e49eca10424988d2092442989d318d61a1c5568b8d9e5e262a556c9c7155a3cc44b2863f13361b3431a89cd129e498c745826b1dd2211c49b87c717d52ab656e8753155a271c2638d1f1e5a1b4c4b2893705422e944a74aad8c6227343668f4724c5092632084690d9a092437d485380be0bdc4e947018c8238722e1c2a30b851b2e3a386ce8a03198c4f7865f0a02419427c45018cc627bc32f866110a61b2c28093dd0e0114062808eed19211c064a490bb0cc627bc3a6805f25be1b341658baf1d5e223c78987c10f9a2ab2365c6cb2176198c4f7805f0cc21d3452c92df0d9a24c474a8949004a2e346488701050a3acc82d845717fe2612759c6cd0cc627bc3a68a5900be4b7c4988b8d192209dc0fc81750a0222543b9834b0692261416382ff099644fc377820b19de0ea403f86aa9d2b1984498866313de017c4d7874d14b246e474a46cb8cc21b2c8dc850118d224c433189ef00be26bc3a68a591d2b47dc05346cba176198c4f7805f0e9a4b7c28086cd0d963bb441f8c9104aa47a2365c661129242ec33189ef0e9a296402f92df0d9a24c438086cb171a3242365c6cb014d1c062808c9e8d97198c4f7865f0d3e3a5485d8661126209dc0fc86a50c821d3452c805f0a021b34365828512e61c043a284a505fe0df48cb85e30fca3e3456f8b3c8e0342ec33189ef0e9a296402f92df0ac21c044498895106e1dcc7598c0302de3e3a380c6410cc627bc3a6805f25be1b3494e8700a5bf296428b8661135d4a766f386ef0d4e0b1c23a51f799221bbc28b8d3b111e224c44a8815106e1dcc82791f7253a26328fbc26d23ed4a76648850115ae095433086ef1a76224c44a88370ee626548fbc65f059605d48fb834b05fe1a0c3a285610b613e3610586ef15ae130422b8f391f1a130440b84930bf208d270cc2971c31458673582a696632cc4278514d861e1c5266ac0a706b7134c3a986d30a921bac66a888506b63f348a6918a8a03198c28050bb8cc22652280c5010cbe27bc832c7470dce3a54053504796da003c0ef89f89e2719844e0431986323842735c0a5014d353e2698a7299430a7426d8ca11e252ffe377930c8be317c42494853a2aa029a280c62f09f2198c30c8661139a270402f874d135e353c52c44f98cc2272a124c51b1cd503c694e89ca81bb017c06e926512c9037602f85e508d20e1419d86b9058e262c2728dc3041603c429c88530a861d8c12491612602411c16184f909ea42ec14c80ef01ba4b945ff40f180be0cec35c82c709ca370c38d876320ca179416384e51b861c7c02f833b0d721c6c3b184690c7e189c4c58405256e078c932896520a636fc1058af9019e095427a80f10a020bfc4f8829925be253a932c63f04de32f282fc6e10cc6417a8b1c6a909191fb602786250fd94006176870983d608ba279c0ff09e519c647b8da90ce240022f9c95522c6265c36685e10d4a12342498db50106025403987090be64994317860aa4cb1a9c34f863d001e2b9c4cc82c31b1d17ce8b189970bc21a94249809500e612346da86a70d3e17cc36a82a7032e2db417e82c3014d458e4ca862124ca26542f086a70d4a1a7c1ce9162a4cb205c9325163892636d404a932300e625a44aa89270e12020c35b921d0746184c425885114922c8463a887f043a08ec36182c705fe12e415f8991158641b2576c23303362bb42498231072e0832119c23322c608da00ac39d0c5e135c00a530f8dc619ac2b6931ca6170264248472f84121cba571cae30d7949963528f94a2c71a9c8b1820ca0df2db4179855316da2b9c0cd906f046a1a9c106910b872e1822837cb6d0336154c573848b20dd350637582e7041635045b6853f0e1e066c885823520df205c3044d4184161bac173845d176a2b9c328876301420f0c83780b2967724e459d896112be32446a04e958e7a1cfc1938de69a8324044a84b3b854e3a0c4af82a712a225545598939099625743698d4112ca1d1c59d89629497292c74a42b38e460aca7d0c2cb0676085c37a869711d2392c4a092e9111e3e8452d915118dd3e864478b0f22de2054444864111d248ac4a58fa1129e1d344a29265123e4fa4982c6b71a2d4a7e2f092f2a4ab40c47578948a43b29342af510784ca3c1c44d4849a52e)) (q (ReplayFast.packedGroup 6 0x376375899b0bca189c932896504160b8c78287190e36104402081e303a2414c1f680cf058609542d182ff0d7e398427a888301ba0a643b98f0081bb1bac16380dd135214fc38d480f88c62f0a405c0950925055e0f08139008104060ab85f5049204043b082431a72132c6528b2d14de39646898dbb151e4a5c6aa85ef096a05d45b541018b2e055c3e785f50492090c72c8d13123a198c5958729113a226c44f8c7915be207c6b4880f122e25344e289b316a652240fc8c490d26193420c84471012202c6d487670a3a04047fe480fa23e2a6c458890b135a27044a3928d2462146c3118693101e13ba595c6b3230225244e081f90c52192c8f188b0923b15842fa8d130492055c72c82430b2e1f3c48e8b2b241a25244d7890f138218a42b7856d0c9622c44488d691b0e36a44048447070e4202595c5f50492055c72c87cf2062251c1f08f2504be3b2a48ec5f50492055c1f0936e82af347c0ab48b1a062192c9068d9a82af09242fa88b10486055c6898619123a2caa547ca8f1b752cae9448dbb25b62a3e62d8565218a0a5e81889ae82af0a5c176875524f6055c54786a3155b3c141df4a8f85da40041178e1100ae472a458c297193d17d622485f51161247656d80a69163090c12286cd089222c44d389b313963a0c22a828b109122c6122844915a61d6469c82290492198c741825505164a5c48e88b112b22ab44ad491d933a25ac547899e9163198c3668d9d0e521cac95392b302a222c44d5845507ad22c60448223059e15944d78f8f0c82188c8904849929a28b44bb4449848a2b4c3b0859708920acc74182a70996009431782490d9a198c12188491162245c4a689b3134e266449a9181139607e422a80890c462cac63c891d19b2147428c83a30efa0f3433884411ad52cae4a68623133207e448b8861113a3284a2a491d902a31e423f8bd919b122c611c891d116226347d089a2923b263c7d089ae9163146c3208d3b11122a7c48e88fb1162265248ec51b1a76223c3e08fa127ce24c2424c96312aa24e44ab89590c82257c8308df502051b5e5b190608893090c124862f048a1124424891d252e1b5c6444849a52e32244a089a30c46212248ed2971912146c67f46d1889e0e6c1e744498da240d45a742b3845209161248e6b04862e940538bcb0d9a09143e682b308922524959922b123111263e6891d131a255c4b582b7134509165698e83099618bc33186cd174a00941538beb089225044d18cd518f20912224c62f174a1b3433184cb1d062b4c5f58449256624e44a1893f245647ec48f44498c5e2e94366866309963a0c569802517d60a9c595881518f20914919904c848b083c37586b30c4618341d18335095a0f340b882450892462c15e4b2b906a335449889af132a12d45954cd5913a21843f386230f0e313c9b18fcf131e2564495856b03f2040c77e8a070d260fdc9f94beb854e009448389ab128a26444cf8a51137211540fc86b30c462fac430889d0206328634981a30ce20fdc7ec4beb841e1bac40a8c790c1a0e8c19a84ad079a0f2c0b8824508920e148c5847f0a22435438f4bcb8eaa2b4e3178ad2974b18bc3434b8d88120f1a576c09f15d92e1e83f884a96ef26cc4c789430c964342565cdc90485282e15e83230642012a3e7c243214508a611484691596430487e822908d22b2c3e68dc50daf090c4249293135d08a612487cd09c618bc5bb8b870dae282c9f589a70d6a08a446c82a50f9d282e3178b77170e1b5c1248a0b11b20a9427182290c5e1b5c3e68b8d127625a44a888e912e52e361ce8229049214043178b8d174617cc7814ba38d6a0c0c9a88b631b292e3611482490d9a0aca505c5010f9a1b344b5898d0d6a19041818d9511362b7c50590d31ea52e1e344899e96ef092428087cd0b2e1a24121896b134e2a3c4ce4acb8492115456585650a262ddc48c89ca96ef1f34366926719e12b2e22a82490f9a1b34565851b1a7622249338bb89597434c12485010f9a18bc36693eb137a258c36b8999258e095c58e4aad92c62544547c6410ebd247617b82490a021b347a18755123a263c3e6826b12da3ed458e491d8f9a3d0c3aa891d0492159422a8c1b24ce2bd248ec2490a021b344c887cd04d625bc1818b1c87af2ddc4dc43519f6a4b3a124c249111e296c1eb82f71746253c3c989c70c5e1a1c1a843d7923a0f5c124888f0f82296c4e98a8f1ba22b72547c96513a6131c4cd82cb151e28bc7fc8978951f266c4e9894f11d22732539d2971a2d247648e894f0c6a3e1448e894f137e0f5c4b28249111e20544d48aa9136a413c9ee8936923b0f5c4b28249111e31e452d8793138e1a244d489bf13a624744cd8761166e3d0c49b491da5a625e4429d16713991a26a1a885321fa1d821ebc249111e296c8dc894f07ae271c3148e6b1782274a1ebc62f2372253c124888f18f227348b3913912f10d46344835084932ab412489a907ae134c539943b151e274c4cd891d138e18fc280894f1d7618a48794aad923a2a3c4e9824913520f5c269896526a2266c01c87590da60a849174a8f849226a466a83d6923b0f5c5c683d713a624744b293511fb6266a48ec24913522b2c1eb4771853639fa1ebc24913520d443b883d710a750d446c8761052e0a84422c02500290f5e124835113a619044df89a91236) (q (ReplayFast.packedGroup 6 0x9c6ff8912804f010c0228027005200dc7864a938c421984822491b897e0e7422e8db4921f13548c74067a0de12541cf83971a564c62032c6270c7e411201bc621006e019403389f310fe35a466648f38c66066411786a716fa0832443d4670fcd20e63a48bf08d2b013c3338aa313e516ce05e916515023c2c219c43918010c6614086331071018e22e8bdc806f00dc47d826311e609ec4738a9304aa017444388ea806f018c48b80370e96246c18c890f086621fc35e43558332219a18cca93120e017447584b10972387425988e711de23fc22b825d004623cc64380bd1e1227d40be806f0872012a031ca93120e095402e88eb063223bc13a825d11ce23cc4878063096212cc47f80bd08c627d401183a91be50c6654989071c3a243c031c06500ce3a5201bca93120e09542d9803711de38741768319045d00de2d980371526241c02e88eb04ea097447388f3196a243c03184b1017a45941aa8a008b671a9c35486a30d2a0bb455388ef04ba23cc05483a91dbd018e03180671b9216ca34ac6a300ba23ac01b82011526241c03280670e321c6c31e8b6d11fe12cc4878694806f2a4c483825500ba23ac01b88f304ba09a447788e71c3a0bb41b48371063208dc07492af039d0c6602e88eb008a010c014802703322fdc96840379526095401b88e704ea23bc176820906d20c641b844339ad2198c7e7403788c63eb402e88eb1526347c48d8907196a09542198eff0d4600da219c05d11d602f40378caf1206241c17f8c01159210e44508cc3106e3b9a01bc0bd00de118c1b484331dfe44a45538037015210e476f4d1f86361b9c5c1873f086610f45ea85aa996b15845c1891b0aca3ebc4814a93952623cc12e826904c623bc47388fb00ba005c4754a93952601940338d1f11ce09d413d88ef11f63aec4878693196a218275dc05d11d6082432f8ebb0cc6246a75dc751063602145914d1f952601744758d1f11de09bc47d8189121e1af443f8d691f9e197c331891b0ea20c6c8a98b22921f18844874d1f80ba349c4754cc58c6647c25eec09f1a3206548e44a9380ba23ac54988fb04f6098c13788e711e6349c4774a9380ba23ac54988f304ba09a4477801711cd2a4e02e88eb15262f744738c3980463f1a5eec4b100ba23ac13a84b711de23fc68f8b1388ae2c4a549c4b10d720174475846107522f0c4fa84a511ce15f413a90391802475447744ff81520e3c8b1405d80ba244c27f827d11ce099c47982731d7623ba485c20f2309091e3da824690cf0824176924689ff010c022802700523c3402e84ff12251a3e31286be8933082424c44ff8c4a2a4a030c06100c623fc22a8513096a30e202ec5011d96245c02e891b0e8e440434789070086011401380291e1a188c0d78fcf10c2219c5a48c79106e28244798f4111ce242c47f84d7165a2a1c5ee84fe9217018c03384b50a2616d202ec68f120e010c022802700523c3476589170c4606bc39186b30cce3f3c42e8a9f198a242c2fa84d71f3e240c366805c998b010c022802700523c3433386231f9e3314430468f89ba3b2c48b8753174a1b4c12a80290086011401392d11e1a188c3474ecb8086011401380291e1a3b2c5a48eed1dde1d347804eef9d962d247768043008a009c0148f0d1dde3c0648d90311d06242a777c9070e46440428b86df1d962d247768043008a009c0148f0d0c46019c74192d10c9614048904eed8086011401380291e1a188c032806104aa06d2765c043008a009c0148f0d0c4601940338eca97130b2c5c44ecb90c214043494ebb84aa06bc62e4eb3871e1232347c06500ce3cfc5a488610a0218fc3474e958c821a5273fc3991f99387625984b911fe28a44734df58dbe4402549cfb315263cfa6e8c38f0925372665a88349ad708248354d1f841a0152678c9bf096626a2417c293105d33561008040994312dc0448c52991304f421885da9903132459f4c5b8e7e1cf418e85848be31a942f84beb854239fa46dc51111b52f8e29091708abb00fc01d855c9777400c37d4b8d871e29342494b6b832e3d625b1cbe31f652d4e10982c2953309240ac4a8b849227421a7c4650de20d3c6ee850c8b5b110c2b185ac95070e3c9794a2389662dea0acc0dd14463de44e88627137e1af44f88c9b096212e44d489371452259495f82731e1602f4661894f0756008c63f806f02b1288e4e98641144529ae22e84bf17a63e942498db5004a026402083a91719288e51189d313a2013c93486fb111e27344f78c791469288e8fa89c714462a2a34ac6bd15321a52511ca23073a47d2511c9d313a22a0c1ce8b0f137e2eec4d440dd93a226fc06e8b53144629ac4e38b63073a26a48fa8b6b111e2c3c5ddc8c713992dae4e986dd19012d8e4e989d116c621e456f8d0d0a223e948fa4b6393d62732535c0dd16a6288c51dc9d10c4e2dea511c9d313a226fc25884b9096624dc4d4845716c6271c5b5838507320e3c51d820d22ea520c12a8a2314d528ee313934914752dae313899b17a625949a489f110f2512456f808301a214447e64b6393360e748bb8bd3139a020c4b293490c4251225a9c0dd0c82274a595c5e1012529be3908eef123b028457347898ace1e222d1c3a5083e109427740dd931626fc3b186eb13a2013c06e89c719b60b9c1698f57135231ac9a48bbb1e75) (ReplayFast.packedGroup 6 0x3a4266845f19c103a605b86b900be056451484650ac20dc436c86f101d10dc66578561016e28a423292b50d72017c0ac926b01d3325c44e8b0f0d7e2adc36040b7816e1bd426682950d7203a45bf84a126e103a635c80e9099a117c6af809281d31bd425040b7802e0bb426680e708ca0a5459f8183016e1aa410687c907522b9c255872501b208da05bcb3f05da133400b82950d722dfc11780e901b202dc1d592e51d9a10bc1e385ff0c6d02de59f829516fe03640be801714520dc42668595016d2cfe00b8a2906e20bb42668295199a2df435186eb116608bc68f8d2900ae2cfc8e5816506cd34a62ca86770125347e02d92eb23ad333614a801714520dc417684cd199a1a9c354820b041a4dc41d484ab0176165475c92eb081e0e441b381df0cb1333600b829505da2dfc117809b03c62b9c0cf4b7d802e28a417680e708ca0a5438f87c916fe08bc04d8557007e10342018b7d012617840cf4b7d96fa32d61d4809296fb118c1c180928f93133402786a9041a2df41d486bf095621dc05687c886e30bb414a86e70e960efc38c818306e1321e0498230982b0b5c10583151a512e565ca86fe97eb1ae45fa86c297b30fd422345fd8eae17f23d0d0a3136a274c4d489c70a363402384c2ff0e4e3c6c1b340e781ce1c242ba87a08e1325b438487a18f42321a384c02701ce137c384897717ba2f642328c1522e20b1c48b896b08aa1afc43c881f15be085c19d85610afe13bc278811d12f1321e073870912ee2f745ec8465182a45c41638d01195225c248bc917247d30563848977182a25b428d8a2912d5305607384df00be15d49b88c8681cf1c244bb896f01ce144428b90b122ea11644b640e78e1225dc5ee846517b245c416387a101cd2f7636d90f097b3005c565c62d1275039e4b7870912ee119491f896b01ce3cea2fec2ed002e0a540c485fd0d462b2a384c2ed08ca0a54384896d0f422dfc91f808312d62e242fe896e9713115428984b318a51c2638487a18416259a384c2ed256225bc91f8cb5096625aa232c4cd08ca099c5ee8b89002e30545ec87a112da25bc02f923f12d612cc14a86b9196a1d6c3844cb5852a2dfc117809b1b3a347a3d0cb89247e1194133896b08aa2f744b7851309662e2414a804f196a21e455587a108f625dc0418b7e97b32e2414a846504ce33344bb8b7f01062f744b78c15247e25ac259862d0d7a21e45558bd91b2625b25ecc46504ce2f744b78b89182a48fc4b584b30c5a1af443f8a4910f22c6414a8ccd12ee08bc5bf80e90306017c4bc8d8d12e636744b888c317b236426cec6e915ce4e226c6c6b900f9347e5fb8970999b30542328267171248fc5ee896f196a21e456f8db912d532d6232826717ba25bc65a896a982b005c60a4cb58c5a326a643c18909be321c17585fd19523c92643c44f0a6e175a5eec46504ce2e242fe8bdd1e4a321c5c48017182a32a626f8189052a08bc118819b01264dd423185e1071a0ea422783830806175a643c46504ce2e242fe897717ba25e436d804f0ac228a44b5857512da115428d8c8712e232a4163931319c932a614a822f0462066c9ba846301260e6c2f083a907060f443208fe4990f146c36d864b1951305616b901497bb2e2426f85fd0312005c14a805f0ea215fc73e85d9089e0bac91f848e9713005c10590148d77083435484d90d75119600b8465041624f25bec20d0d4e186470d8f5e95971c641b8c37103be080a48bc20d0d521aee04f8dd0891f15741014465802e0a5448b894108ca12c42598945031217f44a68acb15ca253c24785751292175c818844f128e0bac9e8448f802e11942588917128212cc4a2818915962b944a785fd129a1aec14a894325d21b7c5be85d70882113c175848f27a2251a247c94d091e198c8904b7d802e48540278017122e11942588941096625142fe894d03122b2c572894f12864ba42b08b7d0d760a541b381f727152df636f82ff1b3a1cb2481c189052a176448191d30afa113c02582eb27b12b963a8857f0bb12b2e2328017122e250425989450bfa062414a8acb129e017c53f87510aba113c17582029597005c2328917128212cc4a285fd129a144460a8017122e250423284b3128a17f44a692150a221aec54f90f9002e17f44a686db052a06243318a5d05fe36341b34aa38afa160402545fd8312005c14a87572001119600b846517ee251a232c017144e245c4a08295009e1ae411782310336020c04d80930bc22a8c43c887f1556292480a894915ca119403e85fd128648ac51b847b129a14445da44658722178443a934d129a28dc4a18cd908ca3e22551c9eb1291289e00b9214922f005c753893c922709ec4f949078dde0b5c10590c32656379a481c58102fd16ce66185b311ff0ea405444c7898e45f247dc141245100060cc80010c1523be7ac819716d923ae18e80e491cf090c269875315951fce2f0880a8c8b1fcc322838a80c3186430189d680bb015c02c8a0b02b901162968ed8808750ec5f94037804e39e2014ca27004f009c489805d11d600a412a829b054a23bc4738037122e01ec121890300c2241c3a98e88806f01744758027122600a414d88ef054a239c12a803711f60b2c5c487e70fca1f0456f821d1756020c47f8dbd0a221bfc84f8df4806f017447580272476244a014c05d11d6))))) (q (q (q (ReplayFast.packedGroup 6 0x45d48b980f891cb18a44724a2790060ed2119c09f0532066411941c5873a104420481c51eb1281e3ca820493a3385492443b98142205c1dc8040922306643198f5892070e347ec48f384561822462d12b0e3d22be54487190aa22a9a404c163173d1ece5da897e8e732564386c0cf12fd169625e89bc87df18841f7841f8dc2199c35993170e52227444d8c790f16183420f8eac87df1b8431086670d661c342d28ca707de215c42c878b161e224442f86bd0df61a2c2cf8bd887df188439c8151076a1b8475690eb109e1bec09483ef04051696310889d1136227c5878adf0f1635a435e86fb1d5a1a2c1f785a5088d1c3631088090e1a4dfa39cc6211b091c366f6838d02a20e947ea46738c6623bc22e8cfa8a1f097433986b3111e22246498b0f153e3d940a784a1876208fc3cc80b087bb04a424743db861e4eea1c0d23513810ad6378810b056a082c1628165282a22ba15ac10b0de20ad437a853f05ee1c3431c84a0856b042c02b86f1056a0c4e22c8caf0e7246ba15ac313021611643788057195e1ce43868511056a143c1c08c1100ae32bc02f92691582356405680bb09620f6ca2c887910ee2b7c50e8bdf12c64b1c3d943dba50e25d44e7899712c2287c676431386260ad408584590de20f6c1ee8f7c87b71bc4189810b0a7a3a8a1cacf5f17750ad6109810b00b2116415a81651c0d0d3e05e946322b501f61638cdb05c6462c16e871312c2265c03e83db19b61c44389918b0c060d3c1ca810c87b71bc402f89d10d4a1a9c2f089c925520434370866d0a1a14241ed85610e5222743e08ff912ea4e7470348b19da6252c61a8974827f04fc24848638d1217d2402c2c928891f762a88b6d154e194c38c411d9046223c278811d09dd0ade4e08993128e0adc4ae47d783ee46341b44027804e3b720e0c027038119c601386708edf009c3b747c9804e461a214c02708511e860138b5a8f1b009c7eb4785804e347209ac02702691e0e0138e748d8f009c363411d804e04723bfc02710091df60138e3a8687009c1a14769804e218a299c0270a651d9e013939e8ae3009c2b84735804e440a384c02727251bb60138e808bfb009c85245c5804e1f5a2aec027203d155601388c48a63009c817448f804e14c2232c02712210f160138ee2876b009c50343b1804e1e321c6c0271b510dc601387688093009c0244335804e1e0a11bc0270f0900b6013802c840b009c6d54203804e1d9a0fec0270ef9071e01387dc8303009c3bf4159929240c44a3413f891a0e3c04c4115a1d2415a074ca3b138d039e02f82ed0dce1d2c55640df82621bb206dc29311e502de05b8189099a036c2ba845f16fa129206dc0b70bfa119400b80db05ae05643a890a301be14442dd80e91ebe1ae407340df816e17f414a80db05ae05643a88189145213342328017009e04fc22781150302175c35f85610afa21e443b804b153e0c4406f89b513a631ac6049182827f02dc2fe829501b60b5c0ac8751214606245148465002e013c8108f5f0f42344c35f887910fe21dc56f8d69153e037c5b884410e6e04fc52e80f10d2a22c44e0413f9ebe1c2206fc5610e6d036e05b85fd01be0bac06d813f01d205643a8925a82b317f40c484cd1452005c14a848f120504fe26685b90b8a240a074c4cd26e232a206dc0b70312133400b829501d23d7c1d880da81d3119451480b70bfa468c0c48a7f01be0bac26682950d7e03a42b08b7126e2157466640df816e468c0c484cd08ca005c14a844f14fe037c2eb8561022a03a435f41159ebe0e6c06d40e990ee2a7c64b898a81bf119451480b70bfa468c0c4844f131200fc35c84cd002e0a54288840d01b645c4163820322f64dc4654863727b60dc206dc4cd0c322cfc1e240b79452119405b80e901b60b1c16b92a501be036c3168a2681bf34e48b8898881b70a5408a8237196a0a5408a823708c6037c26681590956036c55b838d078e0ffc3ec822e822b118c06f803f016e28a42668017052a067c1cd80f7075217841c183ff078e0454459930d0409045606d84aa81ef083464340e7a49e4a245dd40df88c603a4266811501ee071c0fe80e702fa165476680df0955039e0e384cd095607f40e380e9022a03dc05b8a290aaa133400b829501761654766842f01b60f1411b80e70082067c09f83912449039e14a88b3046e03a40738465002e00ec0ed914102b60d9c3e4921883fb49dc0e3c0e9022a03dc05b84cd0d720ea41d593a5052a16540be816519a103de14a81c71bce164c18e80f7030601040fe83690e6a0cd41d484a3041a11d40898093041a020219ac4cd0956037c19a40f79bce0c742c884cd002e0a541b381fd08a2010404d80f7046e128c1e2819f07630e4455b41c7899a2a9433b93a4822b039c23281150306010430c8017052a1ae435f8877143a0ed41d483b10c6e08340e343b5899a013c6a584aa838f0ed40e34159846e03642554115899a0a5459f861901d202dc51484cd01ce119400b8295009e1afc43b8a9f143a04549b884ad015a08bc9ba81db1afa0d9a08ac555052a1ae42b081591bce164c18e836703fa010404d813f0c6e444c08a8ab682b3428c02786b902b21d6c947872c999b47040204b7d899a0a5459fc3a9156f024c05180f68bff0e340514371930a350c4c140e981d20dc422f927686e3) (ReplayFast.packedGroup 6 0xd4422a89fb0f7a39224fdc9d31d4225da431c457073a21263f990928caf18bc56e8beb10c5138e5e884e313f61d3402f8ad3193e132c3a7865708ae0e748498f5513aa124c3f981c5102e0a9a32bc4e315a61d3c4cc84cb0e9a21245d391b9126a4b0432b89629093017c00c89a708aa2f444e586cd10912f4627189fb0e9a26f402f80190f9a2a3449a8999193e0a3c8d8828512c6005469c89a708aa2f444094d2995224162271c4cb09c624d44e589fb0e9a1b3c36a85010e9e09544cc92c11a520a6c147896312ee195c4e2861b08ae32ee65d8d438c363c62694c9fb1a51138e4fd84e327ba34a636785010e9e38824fdc6190c5e4a244e589c50c6a25344fd89771c12459a4fdc9fb19f71d3c145907a93f726644e5862f138a18d44a68619251227ec08148fd8a02388232bc26d035e1d344de805f003234e44d384b508aa204c04485630ace195c47e4cdf8dde0ca416244618bc211845ff48578c821b7c42b888f2219335e097815a8e5f0b1c39780a7064a2c0c9058aea83771bbc0dd4be793722514a1e92c8979f189400586c296ef3b444c54b5b813a241a5aac549027207945ad8040966739844e34a018d4a1fca483c29f19ad234e246838f012921563258d168fcf008c14c8f671d691e368f786be8f0333341d240b981722802343c9ab0e361c6458b81e306cb0fb44bf40198f1a26b400c894306ca04144c7436581a20d943c089b2877f1c646ef83be82df09dc62a816f19f63ec21b2c78d135a192c1b28019128614043439407131d1a1e068868712b2029c35cc74f120d1a1e28086cd0f1a26b432580d10e9a1bd41b289ab0e4600644a182170f262ddc51c874f1122234c7258b3d17be370c18a82c7236e135c772851105761aa46b743658f1a00645aa4343841608c457c805d09ea04b40888092852f19ac1da41058a021ab2068c249020a1e3400c80d112da1ad44d6894312fe0a5c4c78fb510a90a5e35c836481a30344082c9b304921e3414b89ac81a3132c93e898f049200644a1878d135a26bc33386ac8033006431a8687135e00647888019049226ac3f3899d27ba24ac599898f01a21e344d681051cd62562082c6670d6612d429185270c364f9444e834303fa110c2cd8105060a0e32599c01901a214443aa8a7d014d00664d787e701a234e43a6824913661e3400c47e78fce24ac1528b32973b1dec1d847e794d21f9ca1d89588fcf0344288807b1fa236f44d98385010626bc3c689ad0c9640c46b98249108e1d3c3e3898f04da2f3a34cc78d135a26ac3a6824914d21d4c34c40d181a2267453480d1133a1f9c03d89b28fcf26bc3c689ad0c961f9c4ac903104921d3c5f3898e96671ae46d88e1e93ab115c2608fd11b6a156a3f3c0d128762672068c0d127ba24aa068c0d11c09021e043802881a31e344d680d1096a26ac31a874d0d0e092434cc297136505ae23487cf17bd034631a80d1136605ac15090fe82d703444d9869910362aac3b98833131e09b431a868724a237fc4d5816b051e05d47da85b5100a3e3a34cc98f04da03444d98635011211ec34d86990d0e49446ff89ab051e4f940ba8fb50fce20d444e85b51b121caa068c6350112034423d869b1bfe095415082230596263a068c815111e1e344d6864b1b36034412490fb131d1e363c6898f24762b4c3c6898f0eb21d3c2fa475995a61e344c787590eaa1d3c3444845873a2cca3c6c845128607e43c689591d060a144b689af0a0246f2303c6070c060f3c5ce865a908b1e3470247e39a72337a3c6c35104922b4c3a389b30f1a27544b6478d86a209243a689ab15a61d1c4d987cd12561e3459b899c8f1b0d44124874d0f9a085c260917d10890d463f1872306762b4c3b0835104aa4f523c2c6b50f190d4619d87e30e461e1485187cd06a133ee10181d28f0b1e14569833b0e46009467d85cf889218bc26b839d079e173c7e84351935e1acc1a8896c9a3f115c8ed4cfb86762b4c3f187230ec11e163f189b306764f744958c0b12b209b467d896d1f6a1ad43c24cfb981625649ee892b0fc626cc14791ab27aa267459b89aa981718c414d8c9e8fc739ac391833b0fb303045d2844884c309848cb8c0b0fc51e0635c913313610d964d880a528022564124871505fe0c3c4b686cd0d6a26c493d892b04b64b3a0c6c7d9042504de3a586e70e361c6409b8315130d04de20881370a9e347445e41378e961b9c09b89610e7e1d044268de703da4c5209bc9bb0e96479402f89b10dca144420886e7031a270c57386530aa604dc4d2836d08aa0d94143878086cb27244ba909b145a33ea0c6c9c90cc218f42f2861b1bbe19640ef80e506ca25d468f818d053e50c44a54d1f909a3c9c3a14d1d8dce017c75182bd0b42477a67dd3bf12960a7c4994ced82760bd41184ce1954e464266dc4d70d421a7c317909290870a844214cd1871a1fc2666c7fd076132d601687f6995f3b1c3794ca990c2217463c8a9f1d21321e05492f320b131ae26d829d1511292e5259166986b18fc4c94ba580f62e9400a80ef00492f668d8801491df18cc4774b7d8c663ea4477c91b15ce23ba5adc40f1a7d2cfe2c8920295db115c7d14ac18cc2391255bc03f21912ab61048e5a954b0a648934a8988ba2bb251dc2ed217105760ae92ed057903be07780149453027c14c84d90046)) (q (ReplayFast.packedGroup 6 0x17c00c81ab0d6e2f944b843bd82d6017c00c81ab12be2f944ae434195361bca0a1c6df08aa14945888ccf111e222444988150fde20dc23c84f10b5a0fcc0a1828f99a20e2a0b7c16b09962a1c1a0828f00be06ac2928a2f02de2d3c30c83bc82df05ac02f8019035605bc1d3c99317ca26520b7c16b00be006422a81ab0a4a10d44478893112a205441b877302de0b2c59b83a71ace247a0b7c525124224e44ae84b502ea07e4022816f0b6910d636f94251c450ef63978704868305ac148883f099e401c14793dd02d6186402f80190dbe06ac292850117be1904447889114b635a434685e925190a3e3e6816b00be00640d5828f0c5e3a0c5468285124e25548278815111e36e2147c1ab06820a3c25884b522fa248449888e9123d0d060b58469050a05046b880a6851f06ac0b5805f0032115429284690dea029c377820f064a10d414780250c5e132c1a086a50c0e0e14484434182d6083c377805f00321b7c0d5852518220f842f0856125e6020407f8ffd10b634b2147c325041e1bbc1478463049a4a7c60841498aca2a7c3f7872d0f0e13c40a487a082d706ac12484690a4a05ac10b83bd0682029a1dec6f5020105ae0b58889153e223c40a83bd0356092437a84690f9e090c00c84550aca1e1482686b31a051e1637a8f410ec242f4053416b8356149437a816a8ea70e147e2464d92a22ebc4b443bd835611a437a87cf0a4a0ef45f0889a877b4a5c0d5824908d2090c00c85650dea1cda15bd3bf124d06ae234864d0ea6256c1de82490bea371452881ab12de1b1c15b89908357193423483bd0bea1bd43c281aa877b1d4c4ad864d206e11a402f801918f61e7c4218dc5132224b452883bd288212c4517896e8f3f017c00c84550ea6256c326862f206e25144dc83d711d22a344c84753908e1934317879f1c3226443a9889792de26e435b89450c4614043208be6908f302c326479f8c9a11a437a8101225e1e1615b87608ea7412c326411b82361bce65a838a8c9b40dc23486f5136e1d4c30c8635128a090c6dd86f30c9a25bc3c289910e5e07e452c8e028f0b0a14104874f16863d04470464d88d2090c00c8455136e26e463d864c8de711a43a98243003211544db89b90dea36ec30c864b206e1bcc4b786b7187d1d4e4db84690dea090c4dc8dbb003231ec22a875312de193635b864b0c991d4e89c86f38c9640dc4ad86f3111e283467d89908de7132c52d8e8b145e2512326d0371a2d168e8aa874f051606ec4858af7087a30c2271c3030f0911de1218018856f0adc4df835b8e9e2b4a15bc4690e4623242fa40d188f6205411040cb8e9a09240c2875309ba50bc369862f0c6a034406380cb05463ba41ad82b711c50d6e3a6824906b64a5ca17861908ee3cd4566899488ef1d3494b87530da6095447386cd014e312c28084770c7a3e021adc74d252e239c3668249127e24ec4a483030cce1cac56c889d06b648ac3c840d1830a1374a1786350c5e1d3447386cd049203444a389490d66029c1ad922b1a0d03460c280d10e9a092433184dd24fa50bc31784e3132a1ab44e044e38e9a092433184dd24fa50bc31786190d662b344c980a70e9a092426e942f0c5e198c30c88e70d9a312c1ad863d24620f6e3cf8c4881a30f6c06882ff0e2a029a068c4dd11ce1d34366942f0c5e18d43a986d304aa4a5c1ed847d08ee140430c824909c6323c26e942f0c5e18d44a3863f11ce1d3436692970c3203441248cb709ef285c5dc84ed20bd138e26e88e70e9a1b34a17862f0c6a1d4c3698255252e11f423b84e3149625c2271c4dd11ce1d34366942f0c5e18d43a986d304aa4a5c23e84770a02186406882490c7e1e4c41e8a9f14e2285c3f787330c1a417c337856f06e213b427487ff0b4511de4e0894912be1e4c5d6884708a648cc3e38a4124e50f6e3a984dd0da650bc31a9160853711543c8418589c606143e789a7053627144e9824301a211548c08d0713950d466c884771571090682a8c28830b138c14d84d707b609044a689c51396186c0788457030a00e46a7897703b6258a0c2c4e313a60a6c0c289c506a2272a1edc241129a138c8c0829b138a272c0c2899901a2186c078860f2302274c4e590a303f2186c0788a4918f2227c43086f3034623dc6f08693071a19347ec424189c60614851829b138a272c30d80f1230248ec4cc84d72356010c4bb92c725ba227444d8d05192631e4229824086a332bc4de418589c6135c64f818514d218d47ba418589c60a6c26b8459138a272c30d80f1129a06144b189890de2076c4bb820f11fa301433a41db970e28220c2cc9f137a138c4e9829b09ae27144e5861b13f606144c48ea906a2158446b41858caa135c22c8b2d050a2d3c91c8761005e4a141ed848d030a328c8bc853d09ee3af417492490626076c44b8366993f138c14d80f124da2aa432a802f036238825e8cf0913ea15841d18e130e5127ee9ee89fb1312083c4fd829109b6115c78489f5017a3bfc21cc439049e28f60b2803093f7253426d829b138a138c4e98977139627ec7f689bd10ca212c524889f0de6116451e907f12c527ee14d84e324810d4627186f1218a3aa214dc4e30c5e2b4c26586570ec20a6c22b839d2126124c3e285e12646299a14dc2430c5e327c27185f5051e0a6c4e989a71b8a132c32b87cf1332) (ReplayFast.packedGroup 6 0x17c00c83a703160adc022898d042e0a6c8be8bd911b10ade02284c113190a6e0da899b03160a6c022839d13190a6e022898d08ae017c37a8217091a17cc4ea8ab7117d06d637a8045131a062c39186891cb1062e37a874d049205ac0c581b51cb209ae269917d0e9a2364a1a91b10b9d086e35986f5149231e444f88570e6d06d60c589690e9a09240b584d30dea396405380910eb23cd44ca81b50c821acc36d8c451232338c275889a836b1acc2b081b510ad062e0c5874d049205ac36d86f50c823a1c4448a9f04d61acc14d874d049242fc181821a853709ac3a682490316085c8188c6e84d71d34124818b0db6270492a818b02d61d3412486f50cc62e8c10dd1ab1e49062e3a6824902d6134c0c5917d0cc6086c5d1897284371d3412486db02d6062c269917d252e165c3209351112222240538859153e02447568c1b0d3213b42748d16831705ac269818b1f6e1d3412486630d660b2c2698511213e33944478561036b31e446f8d588317062c0b5874d0492134c36d894903f206d4288909f0cc622443208d6921a21a4430c8f9108820e748d883ce836b05ac4a4826b05964d4444787c11bf1062e0b5874d04921b6c0c5894926ee25cc36388db11f10246269853524da3cac048810c83171d34124816b252e134c0c5851119fd062e124818b11d224ea0c5c6c70ed2020c229849082d701144d1816b031506ae271896a82d701144c6816b008a263402288e9128105ae022874d049218c4333816b0d66011436d82170dea0c0c3958c691e65062e3a680450dea344a0b7c6b311ee068c1c6416b898e25aa0a1c04b0afa062a05fc0090145011623484770a3634ec022874d04921bd423487cf028613742fa8657145e02fc28d93dd02d6115444788890f822ee435a896912460b2c2e4416b92a23ac435a8d3b11122a7c7a7872a82871bd423480450202090c00c851b09ba1d3412481431bf62fcc72c909f0596223c3e08a2f27ba3c946388d5482871bd423480450202090c00c851b08aa13743a687cf049219040a18feb14e5050e37a8bf30c82396463788e52111040626e874d017f2c2c0804045828606ac10d816f02d6017c00c84cb16164a0c022899512d224fc5f286b70c46264c869862f004a44fc1d185010c2a31e442b4045843605ac2659283161606ac02f801902de1b7c29280450dfe224444a8d690ee602fc86992bb036a24c40ba9110836b190436f84550a4a040c982893a817f06ac292816b00be006436f80450dfe223c5a4821b09964a0c585816f017e27044b8928d128e188c64240bf8a4a1b7c37f888f14b6192c27840458436050c2658b0b035605ac02f80190ace158c22a82cd017e44b4472888f112220546b480450b3e14047f34045808a00a205fc16b02de086c0a18561014e132c9b882c7164a02fc58581ab12e2251c12f81b50ac2132c9b88b25017e270458589470c464a0c946859f0a0221a434940bf89962c2c86984610c5e009489f83ab009602fc80741b58436050c2b084cb26e20b1c0b580a7164a017c00c84550356149437a81b5053611ec23c8083070a08c414e9009125e18bc303804d201e2f5c714429b859a05ac0d5805f0032050c2b385630dbe20544478a9b005106d6166816b028606ac02f80190ace14940ba8ba102d606ac0ba805f0032050c2b3856308aa149423c85251b72224c41b85b5088a0a3a0a1c1ab02d6017c00c86df08aa14940da84b5028631540ba88351066333c40a8adf059a11e48968340828706d406384cb04362c2c01281ab096a05ac05386ef0d7205bc02f80190dbe14944ca8be5132618bc89f83ab27be0a6c16381428537082c15f80ff1ffa208c63c93c8836b0adc10d816f035605ac02f8019124624c48dc891f014e1ae495d89270c8207e431186df08aa14942348b3d1c16223c44a829b16921dcc0da8c03173a007a15bc1ab02d6017c00c84cf056e0d6c896864b112235a45d385011bc22f944a4435b86b6086c65284cf014e082c0b586ef0d72017c5d383bd058e41f415e8af90e764f840ad92e4877b1bd4521435ba1a6086a15bc21b014e05ac35c805f003206ac4ca8be521a6264a14dc4170846448210dc1ab043605bc4a8895f0d6e05ac02f80190dbe115429290671a75086e1de816b06b60fcc10d83bd02de05ac02f80190dbe11540d585251d06095421a829b111e2ebc15b429b82d6017c00c86df053510d602f80190dbe3714280843512d219049614435a3d23bd21f9c16f02d6017c00c86df035614941f9421b82de05ac02f80190dbe06ac292821b07e725cc1f98a6d13290fce0b5805f0032115437a9025209a2054447901884370ef40b586b706b605bc1de816b00be006436f81ab0a4a2ec43268969099e223c1658abd0f8233ac10d43bd82de05ac02f80190dbe06ac1de83f30e9e10d4382872f0d6e2ec44b484cf1d5e2e9c49d472f82d6017c00c86df035626547578b3712924f744984705835605ac02f801902de0fcc3a7843502d6017c00c86df08aa06ac2928854886b1b7c22a8525138225c435b906708690fce74483f302de05ac02f80190dbe11543828971145a251a382c16b00be00645f281aa87e70fcc0b5805f00321b7c22a81ab0a4a21544e043f382d6017c00c81ab07e62704896864b111e296c74484f191ca17a21f9c16b02de))) (q (q (ReplayFast.packedGroup 6 0x99c495898f09ba25b2365c0190c5a26c21f8c699003226c41f8894304ce25b413e892b04aa31721f8c69907e211de367896c87e31a6436589ad033200644d889ab07e2267425986f51a7209541048a91268e020c16386d3131e09ec495847728ca186435e8ae310f21a6c51946d383324d1c1638019135626c44208b95135e223c58788c68d9700644d885e519921b2a367c0191362098c134898f002e24aa365c019136226ac1f8913d13390fc64d583f112fd1b2600b84d90fce28a21f8c69904aa082c36483f112551b2634c8019136212e413d898f10821c744d646998d32256205cc17d01711a6600c89b104ea24ac12e896d04de263c12a90b712fd1996319819908ee47c40ea465789b22a22326c301076918d62c287648c6300644d8862722324ae2314c6211d2511f68df80b6824721044a1812312563a9c26e847d1339048e00c89b1096e048c4ce88791f522b7c69e43dd803226c44f9887915be18843338d9b208a0fd41ee461f803226c425884b30972267448b892a8beb1bac3a480788be726ac00c89b109720e9c49545cf884a22e22e4c87f149223c22d3c01913621afc2cec621135d11f600c89b1096e02dc49543cb803226c435f92b904de09ec4b68959065f349c495430d80be0ade3918dc312fe0a9618a90228547273402f89ae853b26b402f89c6848b01140c2416382c636ba0dbc45d091a12441cc80970081041622e930a8123220441b835b1e7a1e82024c049061900560488977002a09142ce8978812309144bc8105036e02443a384d70da60a8c15b8245853a032c4b78723048a25b4871889d14b600544b8810526f10916122829d802a4c9c4b94015836e02440828015053a009431788d919b6135c1ce865707960a9c22b83a923ce205c7ca429d836e024408280250e9a18bc26b8844802b06dc0488105004a1bd4065801509ae0e748378d3e836f041415285f512d601144bb81b7053a25a215bc29d12f10a964b8896b008a25dc12180cb065e25b422a81051276024426581b712d211f48f98ab10f2506de4b5804512ee06dc08280911d3225ac02289230196090c197896d08aa254455791f285470a9c0dbc0a512cd04160db810512de032c3a684d30dea3c945f5877103162542082c597054604140db8457098225dc6ff86352876254415b805f0b3a3d541ce81c513a9041615081b70982041456b42a380f606de048892312d6090c022896d12ee032c22a896f065e48ec4b481b712a2204c114c56524a106de4b5824312da0114065832f247625a431a896f0122248c0ba84b512ee25cc61d80a50e8e187c4c541058c620a846d28ab51e49024611480910d9206dc08289690022136c55a88d91e49041611480910d9237fc11480910d9206dc46c8104812306dc26d80910da90416082893a845306dc772943912d224ec7a18105820a25c20dbc1b704523c7a14ed40112cd08a6114896b008a25dc065896f0e8e25e44b9824310424a5c333896d191a438a122c2f712ed08a67ce81b792d601144bb81b70e8e08a47a18970845325ac0228977054a24ec14e8951036e1b9c3a382a312d209543148f7314421ec20dbc2a5054625a449d896b008a25dc12285c881230a9449d82a312d20a744a884db0d9e169c4bb81b700be1d845ee8eaf12e2024405341b78b4e25dc5ee84db054a24ec1518969053a25447578971036e20b411441b7854a24ec14e8951054625a42d3897717ba3abc4b881f912da0b2c12a896f0a2e1bfc4478b49002a00744b98623036d169e2d382a312d20a9449d84db0d9617264bc937312e1169e2d3865315ce44ec04e8dbc8b4f136c36582a50bea2d141ce8a008b3b017c4b6874d12de25c42cccbe512e50f661d683d889e321b44d2434ba0562cd21a2c87915be37ba0a2c345028a0d2a276c0191362267413a90da883b0c0c198412384fa1a3a023c279009e1bd469c862d1f6607e443f8877110635a454f87730b32048c0238345069213b416386f90dee47346248d870cbe107487a8c0909e234b44be44f18a3625fc2bf9076808f09e40fc8fb311061dcc43f8d690c5a048c0238d2282470b3409140478c5a09e47d9887f1ad216640fc88830ee621e456f8e3f09e2011c0a2834b0df21bdc53045998c9e2fba278c665005113b613c8fb310fe35a431688830ee607e41a286f91892361c1fa8349140a21dc50e804f0fa2107620e802882f305e41a544eb8992062457244dd83120a0c16b830f0169131e1c8820c88ef2cac8d9446184c60c0c2308b610b3a1664443834688c322744518b0f0ee61b042d3834681df268c02289cb0e8e03bc4e08e3312921404356899481df03bc4d1804513961d1c56940ef932a03bc49884770e9a26e402f89af1396145c23044778dce1d1c173898481df1d346358c0f01dd11863a6805f139601144d18461096218bc22b86d51f0e0e747ca90931b6a2adc2ad8817259a07140cec19d1eb111863a689b902ea01144d190710b5e16d42b084410c5e130422b8a671baa4c8c7ca44358d46316a211c1fb00921eea20bcae7013a3da21f9c4d121d23eda1dec9cb1372388c4478b0f1ec90e9e23191dc86b7220441b8877153e4bc21a0c1b5042e0adc64c82491966427a14dd04909220a6c24942b78dea062c6c5429b881a156c0988a3e836b062c4c881b51336) (ReplayFast.packedGroup 6 0xf764d783dd12da198400c89b10c42048c4c78263199510b600c89b1131e25b413189f310ee287454f862887bb26bc4ce8123131e00644d8862108ee26b425d842d0a9200644d8897f176a256413783dc885b10b44d941b788ba3acc0db44bb89a219542a484ff097619642cec3991a7d12ee091898f03ca078c94589b51eae25fc00c89b10dd60af41f682ff12b209bc34a4477935e00644d8899d08ee18f425d865303ca26cc1f789b51a5a25fa25dc3f3133911de1f9839d135e1344091898f003226c4233894304f211dc25d86090d4e17842f89323061a416225dc4d10246263c00c89b1033611744ac92451f2a45bc4d98083226911de23389430246263c5a28f590d4a066c922895911d226ca233c63316d510b600c89b100c610b2186c09501320ac209fc45d027d011e0238d3a856f13d46df41658ac200644d8804f0afe26d40b289b31956018c00c89b105de3a3a10ac20f1416335c1624165824615fc4da8165131e00644d8804f135e1ce433390e482cb1584091898f003226c45518215136a0bbc0b2896d04c60adc7f1889c856f198c854421595460c9c4bf41f3803226c40279099176d0596190897e824700644d8804f042a197c0f98561056e26d40b281230eae26cc84c80630e52227458785a68247048c00c89b1056e26d40f98561042a197c55181ed05de0dbc1b68255263a2ddc16e90a2824700644d882b7136a08540f985610cbe048c4ac81890b7a24ac13a82ef263a2ddc53e90a285df00642ce89b083f727cc43c8b1910fe29246b4878b0c42013c3c9863f1cc218ec346866909763d220f9c1f3061a26d20f9c1fb136619040f941fb83f61d5c23b80191362048c4ac82ef031224ac13a81670a2215242e6899d1f2e46ec25b888118a61e8c22980d307eb02b425442ef803226c41fa82ef128625fc38e8fb285df0fd43ab80191362085432f812312b2013c2dc85110a922c5c233899d05de08044958f97096e0db48dd8c5305fe21dc34d8b1a8b731d5c0fd847687eb1d5c0fd8723042a048c4ac801913620974139827512da250c495915308ce33842ed844b0cf907ee00c89b10246256431e81f313661d5c0fd83f504e609d44a1892b0312119c26f85d883f718f40f989b3003226c410a865f0676013c43c887f10ee07ec58c8d69153e061c57389ad19921e4c6538d970d1a37940a8842287eb18f40f989b3003226c474786c1199212c45cb8ae683f718f40f989b30eae00644d882150cbe21fc43b8d69153e07ec2ed84410d160fd466441fb8eae00644d8804f162e21ec07241f3803226c410a865f0246256419d85970b3a1b6c031801913622eec35f887910fe21dc56f8d69153e1bf416781fa82cb07cc0b2843d009511de34c8720886b004c43c43f182a21e8210ac01913620fc44d9897f0dd6233c4d6863f197a0fc44d98757042a048c4ac8019136209cc13a89431256119c8e943dd803226c42c489ac83f71bd484c80191362018c33f8e8503f6018c29683dd135d0fc62dc83f083f705440fe8203071a1ee40e9932f233607ea1f8c3f1136a1d4421a847710f22b7c725897f1b8638aa2dcc641003226c41f789ae89db13b44954215842a26cc23b89af0b7226d400c89b1042a26cc43f8d690882199c3108dca8b730fc43a88c2712fd11de03185a6842b0fc43ab847721be1b9c3a185b90b7e171c10a90b919ba4c9223bc12312b21b4c4b68019136209741f889b508ee1a6400c89b10eae1104367836d030e174402087210ca6198c03289ac88ef11043698019136211dc091895912da09743ab8201162e1c14390863d152626ba382c44f154d11de0918959003226c44b6825d0eae0fc44bf86eb05ba233c23b8f988da71d5c00c89b102462564369892b04ea1c144a1862d023226d4747897f0e3b21e43758b19119e1e4c4d6470587e20a1c22786f78eae2a9c5fe8369030e3352369c75707e20a240c4836b0d330b744bf43f182461a641f844678eae15242a78b170a9a0bbc23343f187e226d417f86e1003226c434a89ae8d9f153420587208cbb0c4462644dd8c9e00a223bc1f7003226c46648e8f10fe35a4331869287eb233c375897e87e30c544bf432f865e25b2091c123135d0d9600c89b100c63a3c43c8adf0cc619047258d3b208a04a41fa85fc84cf37942b84123803226c418689b504ce018c3339031135a25fc4208123179e250a133c9b306ca26cc1f889ad0eae0bb400c89b108ee1c847fb899d04ce2fda23bc3f109ba1a844d6801913621c2c0f1865917ee103c2588477091a267226ec75714ee28ec0f1865c87e31d5c169897e865f2b6c4bf4267803226c425984771355055613f820918020d9c70881551619018e00c89b104aa1a641f8832f133a13744c78063128609f4133892b12da027c26a8a89210e23746b542e9889e474a031c69907e20cbc4ce84dd131e00644d886cf12da09a4495809f00c61aa48e482e915491b3e369869907e20cbc4ce84dd0d9e263a369c3f1065e12f44ce46cf84122c4c02a410588ba2ba408244dd803226c413c826304f6250c4b6892b0412018a23bc019136212dc23e892a865f25fc1f88699003226c426e8477135a21044c7826304f60cbc4b64477803226c423b892b096e45644d744778d320fc426e84770d320fc469384dd803226c44a1827d04f2)) (q (ReplayFast.packedGroup 6 0x8cc4a186cb0c260e8c147c0a315a908960318019136200d44d582ef1e7608941fc899d096212e47d4862512561f9c4a1407780ee25fa0cfcb2b27060a0c6944169834201b405e859125c901de2e58959006e26b44da8019136200d44d582ef131e0b8c6a0899d096605a458185f1135e13d4495862113d62a4443f8077128505a62e58959006e26b400c803505de0b8c6a0899d0416263c4d589b112da27748fc887f0f6a05a44958fef008e250a0b4c019136200d41778037135a172c4ac82e31a8226744c789ab12da082c4ee916b0dea05a4177898f006a26ac0ba80c7003226c44ce896d23f2220c3b9820b13ba0d1c77e82ff128633bc0cc887082d3067c8fc8175110220dc3d18879155612cc2da8443088a1714092848102d20a3a314c2e312fd00de2f280191362332431f8037003226c401a89ab144626722f8c20b05060c9424d8b0302b60932293c5110f65067e29185270b8905961d5804a811b281c0464037803226c42f285cb12b200d422e81651366018c01b8943202621e458c85f1013e18a4163897f041608d44d7819f1b222adc60c4629803226c422e81651366018c01b8943202621e456f85e51fc21bf22f8c019136200d44d5845d02ca26cc03185e5125612e42f88fe1160917c622e8165136600644d88035135612e40318037128618ac68086f916f5023e04f91b4806f11740b289b30b9606bc031895908d200644d8803513560bbc4c786c9125612e40ba86c110f2220456f87a317be14ac2948205006e1e540474165803226c42f285cb12b23324177898f006a17c4131827904f625b44a1892b0be618a452981648c53421c04f81950bda2db460c461f85c634b2304c2ef131e00d44d580191362020c04f892b09723ca22f8c63f003232f44d8440188021c7a2e5c5cb135d17462298d048b9b178488545cb85de263c00c89b104de0d922e3c62120e916fe37a8019136200d44d582ef131e267469c84b31b6d0bbe17789ae830306042b483b4830321e443b8adf153e06043944415861e083c40e43cb90ee287443c804f19d234140568b5885df00644d8803513560bbc4ce804f18390bbe00c89b10c420bbc4ac804f082a25b47b183ca882b00644d882ef12b210544d9897f0b7a26d4333862104ba332a2dec2dd0e960c5453e85510aa634722dccccd206514ce373874b0fba13b6373874b11d912ee26c81b6885b11147cd4415803226c40318365945627ca197cbc113650bbe1778035135600644d88217009e10541b282ed0c3e12ec01a89ab082a0d94176861f003226c419789b522d6379c3a58741063e1af4025887f149226bc8b38943167e036c0734365806a00644d8842d065e08e410b833b13661a5c031864106ca2eec4da85111a72379c8d08457095e01a4568897e882b00d44d580191362085c19d841513661a5c031864107f22eec43c852b0a522b7c2fe8e4a882b00d44d580191362085c02782ed0c3e105425dc4bb10ee2a7c6cb82ff0e71105602b8035136a45ac18e84148977006435e89b0882b1d2c20a81ed0e7d10b61d1832f047200d44d580191362013c05b89af05de24ac25c826915e61b1220ac2ed21961d2c98a43f9803226c403186be87db082413f81a1158a0d9c0618e1087bb09fc104824a879700644d8803513561afc64d8f6504e6267449585b31285089600c89b100c61b020b2c0191362048e4f589ae8157057c66f40778f6a1052023c62d14e900d600c89b10246263c01a8959008e0bbc13786bf10ee287443c8adf02ca013c03b896d079624ac26480ab26a226ca055d1ad044a213417f89ff262202aa1e5c03512b200644d88123131e25fc02383dd018e44dc4d98749098a453a03bc2ef003226c4091898f07ba00d44ac826f0d7e21e423481650b4e13b2023c9af00ee13144da83cb008e25b417780191362048c4c783dd006a256413786bf10fe29240b28597009e199c2d3892b0c1a0e8c252845317664b841fc853280ef00644d88123131e00d44ac82ef00ee0f721e5c2ef003226c4091898f006a256413786bf1e1e21e203bc26f0d7e21e4590879a808f0f2c4da403592fe01dc4b6801913620f74091898f006a250c13c8fb310f22b7c23483cb136a011c2cb86eb05c61d2434343cb85de00644d88123131e198c2bc4077803226c41ee8123131e00d44a182791f6621e456f846900ee011e02389b280ef00644d88123131e00d44a182791f6621fc5248d6900ee26d44bf82e316f20f2c4d682d3135e199c8ff863d176a153c58b85cb033612ec48a43cb806a250c03b89b5003226c4091898f04f23ecc43f8d690cc6390203bc0191362048c4c78035128609e47d9887f1ad244144d689af0c7e040a01ac3dd08d205941e58199006a082414085a71df201dc58f4035935e00d41e59105136a199c17780191362048c4c7857912d90f2e4d6897f006a0bbc00c89b10246263c1e5887916320fb40ca8a11162e18f45da4035935e00644d88123131e05944d98063006a26b4318903112da25fc4da90770cbe429a01ac2ef003226c409183dd1366018c35f887f149226bc0b28199098a18cc9b8897f097627a48219465070a0e6c140892b078610b425b8083136a00d42298bfe89770bbc0b280191362013c35284ba82d305a405780d28b4f118c79144bb93fa129223bc2e32345) (q (ReplayFast.packedGroup 6 0xe4344812c807304b401c826b025a00e40c5822509a609244ae899313822d3c94d86192356251c3208ca918910896112812d0032092437191ab11ca09242f2864b1e0e46ac42f81590cc63782112c12d0072503412441819fa62f02096c12d030a0604022874d0b4626344cf8a631282090c00c86df0c821c044488d690206268a0c0ca63025a06140228181067611246894181825a0614022898d051606140228e831a25054e3a381ba825b04b48a68153014a1f620a9c12d09961bd406586eb14c6090c23183e1228e18e42f183a90b2a0de44fa842f232904d602280cb1372115428988131262270435693dd129104b6375874700f1048e30d8a08811b178c79c407da3120234545856500320bdc375856100fa117c38f8e9b0a1102362768747132d01de0538986808f205c033403796da06da01ac6b10426025405188b50102054ca084019935e00644d88621135e02344d9803512b204d443f8a4900323afc4d8403585de263c01a89ab003226c4112899d006e250c13c8f3b10fe1ed4023403780ee02344d9803704120a043148230806f00dc0468233136500de04689b3006e11dc4b6897f003226c4112899d05de263c01a89ab23f2220c3b988791556098c03b84b3011a26cc10b80370d36082c6df91b5033224ac4d681751db60d1c2e281250252314a03bc0371eae020c00c89b1006a26ac112899d011a26cc01b82ef131e048c288807712da47e443c8b19025a26b40c0863d14210606041808d1366149c091412d83021b6457382f5025a2be48d14077810600644d88035135608944ce84b3006e0bbc4c78077125613d413d817518fa22043d180d3015a0b54197925685ab0a0416a432f844e2c0c4bf407780ee2de216ac209049a0c948d14123803226c401a89ab044a267425980370d3611ec55588790245089600c89b1006a26ac177898f08ba089428882d5013e121c49584b904f6317c360856111021e8c1fa860885ab00dc7ab808d1366089483789ad16da00dc00c89b105de468c31f8dbf0c3e06544f28cbc844b02344d982ef131e00644d891a1125609ec01a89ab097200dc360887f1492013c8d182e31a82332451289ae83032ed48d14067892a019c1cf8601272d023636e8037811a256411289b30b7e0bbc4c782cb003226c401b80351356060416a851108c23ea44b689ad1fc217cc6ba894285ab00d44d58019136202344ac822513660bbc4c782cb04de00dc5d791710d96250c2f9896d05aa143c4d7418184de013c6db86c10a5614a443b8a9f040639540c042d5811a2564177898f044a26cc1658019136200dc01a89ab009e25b47da84612289089600c89b1006e02344ac81350fd626ba09ac01913620bbc4c7826f006a26ac79d86bf133a1b2c4a18b7d1991023600c89b1006a26ac177898f011a24ac25c827b026a21dc360413585de263c01a89ab011a24ac0ba8019136209ec25c8037009e2a7c72a813513661b0443c8881161e2b7c41b8b29071a08946ec8f7b03f904d654f813504670bfc3864135803226c401a89ab05de263c02780371caa0234495872d14ba08cc09a89b284670bbc4c78035135605d400c89b104f612e401b804f0d822b844408837044b1c246399354826b0bbc4c78035135605d400c89b104f612e410b86f50d82220444188370ee60d241a384290fa60b5409486830b6902364bf820b006e00644d882ef131e031c046896d1f6a04d41718225011e250c20e89ae844b00644d882ef131e098c01b80351356013c4ce91f910ee2a7c50e8e55160e0f120f9c04f078904d600c89b105de263c046896d04c600dc7da80351356013c4d981f3133a34e425991f915c20d6c43b8a9f160e04d20f9c019136200d44d582ef131e00dc0468fb5136625b4131897f041646845e9840d20a2023c4a186cb07f207cc43c8adf26f61c22046c97f041600644d882ef131e0a0c03b894304f202348108225136608cc22e8e5b013e1b2c1cf82c71aee1252119c019136208944d982ef131e01dc4a18279006e00d44d5804f133a34e42598f3b06b621e443b888115be2a7c41b8f3d026908964bf808d05de006401b8723006a1d8c169408d850625fc10580370e460bbc04686eb05c6396c1a1408d80ee250c177898f003226c44d6835910f22c64315832e80ef00d417783a680c70a0c1048d2b0936420a01bc5cb12b200dc4d68077136626d403189af044a21e456f803512fe023469c93f10dfd02364bf8063136a0c946e185cb12b200dc4d68077136626bc112887915be117463085f9102e1254288911d0dfd018e2e5895912fe082c03182331b863ce2031c23300ee26cc03180191362172c4ac8037135a00d44d582ef131e267469c84b31e7621e45558adf223e1bfc37d897f1b860b1c1058613010608c411a8199055e031c690847907f60232309c9b3003226c40318035135612cc6908c52846725b403b89b300c600644d88037135a172c4ac803505de263c027869f0d4e26bc112887910fe21dc56f87b5143a08cc4ce8d39223e342c37d897f058e1dfc3bd8613165613d465c8cee8c2700644d8895905de08c411a819912860abc31280c71e8908ce4d7822510fe292443c8adf0bc21a9c352801905de205c119897f0bf212542888d0b058e34da2fcc8170bf21fe22f8c4bf1f2908ce00c89b1009e) (ReplayFast.packedGroup 6 0x32e008899b132a25a44cb89991cb21b6c34a8255234a276c3328d6481832a2c35f861d1399029e00889370986274c37584571516029c0608965259602944e380cb01ba0b742f880ef81060274573871f09161fcc55d86028197115c48740c180223a9c48280dc814f00443758457198602f460891c306fa037404a806a814b1624545409785da01ee8378a6e808b1b9c45740118022029a021c73d178e379a01cc05f003100be1069371075220245404015838607aa008c02f0982115c00885010086025c01c8015008a061411280a500f603044ca895503b624fa060c07b012e14040218045030a0294112802f0982115c01c8015207e2acc0608cbb1271030627d81db171501ee04b8501008600441128039002a264c4a389c1251a2952022c07b0022010c04b86cd00720054022805f0032032c0608947050a2702065c039112e2642060c6cd012e00bc02188e50c823c1c42f804500be006437a807b0982115c00885010072005428b8e23111e296c2f383851fa2124c55b8083025a29ac2854045812e1904017801100861b3401c801504924a5c022940280f700bc0088043012e1b3401c80150e9a032c124929728061904022c8e5220d00be0088043012e00e4017874d01960924a01804526d100be12180190022140402180970d9a00e400a807b018211540228185014a0a9c1eb907b0e8e00ba060c9a3128226844c6814b09f501ee121801900861b3401c8015051600442808043012e331c02180390d9a090c00c845507ae025c11280110a02005401787a501dd00be121801908aa010c04b8225014a004401c801504924a5ca018565031e310a008c4cb012e004437a82f7014a1bac93d82dd0eaa1c5473d80cb077e0ccc6ef845700f62e3404640118086025c01c8015030a01140088d13134625044d086b90aaa255a008c0970caa061428080430d9a00e400a80110e9a06c47138249252e186400c815902d6056c4e04011812e00446dd8039252e09249448655030a140402186cd002a04d400c80c10b863a9c11681590c3200bc5f9851104b245dc97f8d9b01060c1c4488bdb1ad20b3c85940c1856a1bc401c807b11ae19d42c382d90cba0af203dc45700720302008c45700721bbc83980110b2601ec060c213173e37c203dc6ef00220c5435c845720160af47bb80fb2319010e07980970182010c260807b1616256a03dc0c100f6061404b8aa900321404079864100720054711888f18f204f44ae812312bd04f6a1d80c0826b14040c286410d9a00e41249297030236ea079c0c100f6061404b80430c82130401c80150a022aa400c80f30542369409e824881e7025c5548019018201ec0c28039002a085c02186410982115c36681b504ae0b2c0ce8bdb0106124c37780970182010c03d84c108ae2cfc9ee838f01e6084c14d404380f606143a68dfb0316010a060c0c1012e26844d18039002a14040a5861b02032f146a140c1808a06140658337283e140405282430032025c06089b9132a257c1148134818301140c28f110072005435b8045030a032c19b941f0486006422a86cd049224646828565113639c44c84097812e040410d83610182091210dc21b0202025c12180190d9a00e4280826b08aa01140c294010e2a0f5c124929705fe159457a873284d7086c0808097048600643668039002a268c4a0916710962b7c1358bcb030909ae380899e8437040404b824300321d340658add0492011430c89a3043637aa0b5c21b1411040604b82430d9a3a0c12a8101018246e40c2804512ae26340b582cb0fc50406741826b012e090c00c86cd0072005415380a502020a2e0c28045134625044cf82858e0233f48b3426ba1fa025c2678abd21a609ac0c28045134625044ab88e9131909ae8ae82b2812f025c2f0839704d631ac607862f1e0509ae04b83970bc2115c2608db50926293466d930c833b00e494b82490982115c3668015033a2b1c0da419d9ac606044ad409788ae025c99185f0812f09ac10984c108ae299c0408099012e50d446c839d0c5e2e943e2819d00be1a220cecf55156e156c0e28153033909ae22b80730be108b622c84db246e170a0c0c565239e3bca0adc793030213dc41e4153882208b209ec75f1b7503ce194832701e504b6a2081b481f71304203403981f60a441428039041e1bc4096845909ae19d401d8b8d027a3e54086904906420c4a09ec0fb050a0a4409684d700721164378867500762e341078c2881f700e417b820f0de204b402f88d909ae1b5433a803f0caa389c6cf830f1d5502ae0ad812f1a5900e601c83250dde04b410780fb027a3c840a98b6d087a02ac172847501e504f607d8039064a168c3a6820f156e34b409e823315d6056c8054233827a0bf207dc0390dde04b41078f3901f64bcc1bc8fd081f700e4377812d041e0c94575824d052241246de40398072061406582330dd604b41078f3908ba453405284d7006e00ec2f180fb171908ce01c8185025a02945d2422591ca2704311894680730894145812d11b2089414580390dea006412486e3025a2a3c6dd851715ae18645ef8d79205908960968039044a1bd41248a8f1b761d8477584c1049209ac3598233138109ae00c82490dc619048e7889b0e523a34119c0190a2e1bd41248da111122a7c9b18d9f050a0d044af42258dea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70c02f895b02c606141d784b1093612cc4ab840724de008c1478533073a18cc5008606851f070c0b1818500be256c1d7849b0966255c4ae840724de008c4af84b1009e32445c584d30746135c74e828e89af070c02f895b075e12cc4ab8407167e00e422093b90d16011442f91cf12c5134e7048cd8875f070c0c281bb93d6257a0c2c87915be017c01c83af0309058e269805f82c61d440dd858500be254a0ddc1630ea206ec4a941638d961d440e1840702c6043c27584c9188e062426b8b23195a012a365c1c30d96043c20381628d970c742c28dd7089a137c73e416382c61afc0e144eb868e1d4418e81ff0d69134e0e1895b0636257c20384d319361af44f989570936095466180bd11fe0932269c03910f20ebc56f818592c6061469d43af875e134c43f8a490386013c7e543af80721b94299895708aa1b2a0b1cd2f235a21e456f803912c615fc69d85110a3613ac4ab9057158612f46ac8fa521de0ebc0b146cb90ee30cc0e146b98d82070a35ac255213a043a358cde701864bcc25283ad0095130610b84c084bf278c10d825f049110e635186a1017a27d421c8f0887ef1a341fb86928d5f1314551879700951ab60278b7283df30840f781a08ceb255413a892703260efc33a89950c42255413a89271daa064c1df86ad00b60d6417f806d1faa266a356c9270d332a8c2d3467587460fba142c6df050919be09e867480e309fc03842658d6a09920b9c52b02e518e63379192816b0c3c05a463789963efa31ac2d90c7100be25f802e838b18cc0e245958a9218da2c0c03b0c690ae609e82b880cf117403340458e9601120cfc5e1033d156e3a5858085cf1bac17344e589ca156a2abc4e50b29143627285568223139408843e789ca0f9a1f2c4e507c90fa627283e88227139408940198a1a0062282c505003114262848018821b043400c43df87be006229ec53d003115162a28018820f041c00c410b8216006227ec4fd003114fe29f80188a87150c00c458b8b1600622bdc57b003115de2bb80188aeb15d400c453b8a76006229cc539003114de29b80188a6b14d400c45878b0e006222fc45f0031116622c80188d2f1ba400c46898de20062343c6f5027a397233ec6f5027a340233ad27103d501c610480708ce318746ab42f78dea0bda2f7d2970bdd19be5aa8cc08ccb1b8433840798dde01e21bac375185d02d614480b48ca70c9c9084645a3464d0231cc41d259100be35d802e83031b7c0c0416f8dc605ba0e2c1c51f6d18de387904688b7116c5c6463583ca4bd2062d267018918c68e281ea85730ae40ed43e387c6076a317d45303d518ae9338ca680cf41bc0334629807e39da1fdc3fb0c89186e22e880a80bb316402e46138dc623da19bc2e3066d182692981b08c0318cc43e45f39d9201da2f8d2a103d5172e18b8b9a833f08340cf45c589b22d6a2e1c281198916fe1078a0a8b53115c76745a3897e37522c0c2ed233d155600791e48a4f131496a442783e2109a287c74b2285141e372866e8a0718cc9d945018622512a27bd1ed03d513c622b85f085330a6433244db8aa2404226bc581190104663a4811889a751fc0e144cf93da09120c8c19100ed07260e481b08997515c0f544c193b201da24dcb4d038511de909819c88eb3e4c0ed4461a02a01da224d2cb151510a69a48a8a883b16a412244119d2e0672206c9e103b5101e4f381c287f3371c12443f58722406a1f7c4631489093e8b28a3d049d0f162838018877f0f141378275077e249a1f0c63317e50f5e4aa827b12423b540c98255078a118c7918aa318a2254a1e2c95504f624841dfced5074e064a1bec64107dd0a364b181eb04de2662127c0bd051a093a1bcc1b10492188c17e435d8d7e1b044f684b1097212cc4f0839d0fe624921acc0bd15fd0d3e35f86c10c3a494c5a6401180223d82186c01106190d2600884f0832700440c94347802222c209bc011026d0d0e008931e868300441a740dd80220372074c01101d101860088060866f00446a043338022284a197c011171d0c9e0088d4c862700443fd42fd802230b217bc01122bd0bbe008939c839700440e542e580221aba16cc01121350b560088a1e857b004490f42b580224afa159c01113bd0ac600892a8855f004428142ad80224cda153c01125550a86008920e8537004492742918022489a145c0111f7509ae0088b8484b30044157425780220ac2128c0110eb90926008894a848b00444dd42438022265a116c0110ec508a600882ac843700444ba421580221d6a0f5c011139d076e00889a4838700444b041b5802224ca0d8c0111391067600889c2831f004431b418b8022275a0c2c9630a2e256a0b9c2cd02e6333a0b5c011074e3532079c0f32341056e00891a512ea09444cb412f802201fc4c34123802231e458786bf1859017e02b805b064a083c377805f042a455a055c011027a273c4e189bb1af21c0203fcd2d041e0c9437782c5025e02ac02f815b02563f742d081230222012c21e843b00fe12ba0adc0ab041e0c9437782c504a605ac0ad805b035105ae37785a082b700441078325049a094c3778bd522ae41dc1ae8b6481570c9410786ef058a017c055413d8d2e017c9344135870a2fb2096c14d038d048e0088c270c6a1d1207dc27b126d03ce5e9840d011e346484690512291) (ReplayFast.packedGroup 6 0x6c432081eb0cc215249228aef0d4a1d5c23c8242810f18f4221819d01622a2c0d8864103d61984043853304860e74115821b08f2178413084d9140111e61ce81b11076018433d824884c309140da8fa90aa223bc124826109e20bfc03b906f1eee22da115c39d0a661b9c21386331222119c47786731076182c38f84bb1eee1a9c632822a884f14cc12b434181520c349b54257873a00e422b84bf0e6236d41a0825708b6321a1a0c4bf19860ea430d433385b20d2478c42718e961b9c5c1831b0086109c2d541ef826e046e16e8076810f110c0588a8b0072190c12281db0a26115432081eb06660b6413881ef036a0c9c1a08b830486046c2b38563010e13bc23d40878072158c2b38086868300e42b0811b0e960cae03c8076823709140ed85130486180c36e8833103e046a0f7c1ef036109c619982d901622a2c0d8864103d6161c23c81ef87aa02f426686611bce0d040f7832b0492070c231862309560e8c1d480a9104e09c4308824310a207e452f4479848a00e40ed851308aa1b940da832708f2204455587ef10663ff407f8603113201da301c24518aa090a2c3c33305b2110c0588a8b007209140ed851308aa19040f585610ace158c5c1824307aa06d4193847909df206c3e38773071a1c7427782c9175513be0da81b10d6e0b645458733049201248cb4087836a021c0ed43d5899a1cba199c0b11516110c01c86e50362190c12281db0a261154330819d0c7a0d245dc869d10962044412833309620c9c1ea847f09fa020c01c85130dca3ff407f84630c06028c040821300ed0f560d8833308aa1b9434e88250a2619842c384ef07aa0e2c3f88ded074a185a2c3c4b109fb158439743338dca115434e882517722044289925d08f6046c2b18385033a0e2c3f887f71bda00b41d2808b19b20ccc0e1411b8dca046c7fe4259846208d40cc8258844f0bfc06780768433117c28240b18e76110c0ce863d043201dc05887410e4608b43a640b18c7a110c0ce873b0162086403b874105ba15cc2a285430082065c314421983621ba40ed40b1802206c439d81db0dc2110c0ce824500ee02c43a286df08be1a241078c110bc2321c08682190a12161c17782c48433117c3448c110bc20434107929f010213f411382191ce51d1639182d50e8913f6344820f09fa0b0a3a6c68923121c6410cc543231502c60d880b1043206c49b1889d18f21c8c1588378843308e419d82450ad615a43d083b104321ff444e8c79206622e2058c0770362004439182b10e76076c370824504361d1c17f83070e9a1e949bf8deb08aa15a442588510d120ec45908c750f32280c0e18347047e4d6c058474d8492188c0d8474783621c8c1588219113a31e41bc47458436090c12f8b1c8e771cec3a0c64103d51cee39d8443033a1b8439182450c7a01dc16e85730a7e15941588c45113a31e447783788e7b08b4173473b8c8207ac221819d0e4608b417380768e730a4403b47098a4a1c2462a46f18a8a1bc239bc10d01011cce0ce81c303320a0447d473188ae12fc1ce8fa51b6a41bc535803f09c9180e0d885e107220ea430189f50c32282410d472f88c644520eac19303aa097a38ec64303f917362e680988e2b12c47db83268e1b0044672439788b23ddc24a839702191c061e885048df70c3c29e8eaa89fb043427e85e10d551bc62a180408dd3091436fc56508aa24622c5c58b0b0e012a36ec4550a261cc462a427184aa09c477f81b48dab09c40da46d38dd601da366cc0124011b2e0af81128c0f141496280188ba737746d993650a11135e2618aed091a0e4c04a44438bca0a3a1ddc2e300ed046608c86e72511046600e811906564a24067863f1305046600e92891bce18f401c81190cf20eec064920303160a3c19386bd10f2052c00dc455003504666f3874500da04641ddc0bd25c904666f3811884830a04104871f268e08c4676819508c62db412041198e8a01b483b91a302320a3c0c580392406052c1938bbc875f12fc7e4428f8c7e0672123c07f1311061622a8032803b00740c281c312be257464890a6830b017c1eb81c2803b257c02f81c3080e324400e895307ae01fc4f98e4712a1007600e895b0e9245fa0b1c6330c1503560e1895512261afc49085a7032500760b184070386017c4aa818501aa24e400e8597077e091c5af40d5803a00e402f81c30b2e0efc4aa80231242126c0ba86c511021e8c06a80d7015a020c27889570a261dd42b0900c830b058c00e84070386017c4aa8597077e12c41dd828f0d8a008c44089210f4605d406a80ad00be25540e18039097e255c28987750ac2351a0b1c039080e070c02f8955030a165c1df895f009e058c25886c510fe22045248837051e18cc26684bf1242255c0ba85130b6a11044fe83c8851f017c4aa8939080e070c2cb83bf09621b14440883710fe35a401c8723099a12fc1478b3b1242255c22182390ba61e2402441638072101c0e1805f030a165c1df895f02c61afc0e1840712be013c43f8d6914920a3c220911a851f24e40e1805f12aa3244820416380be070c2cb83bf12aa00e43198f8b079e11042048fb712ae27cc2598513110220dc2da81631e9506160e18385073a255c22a84b30a2635820b1c6330386165c1df901b1f160f3c1d4803d08123edc4ab846301462e2404188a880bf)) (q (ReplayFast.packedGroup 6 0x43c1a3802303260954266848501fa002405f8fa516da3f0c17f821b002a11243338621021e00144b7804f1f4a14fc3708565191d002612a821b021e0d1c01184cd01fa064c2428015009a11dc4b980e30892013c2ff80411f860bfc004848b1a1219c467c400980120e82026c0e30436043c1a380230326095431986011b5a1334242804d1ca1038e07180150436043c002896f03260d1c2e284750966112423b901d10fe2924432897281c7086c087800512de064c1a385c508ea12cc00a8449004609543198dad12e606f4310866713d607dc43f8d690d2611042668485079a02ec0b240d18c42199c7f989ea814709541a38193021e008c3198dad0379005601c821b021e00144b7834712a203444bb80150966028c4b540158436043c002896f007203444bb8517027a064c00a8183068e25445b784770a0604ac020847507d6038c310897281c7115428b8b6f150a1bcc6b040d18326086c0878015030600144b7834700a211dc41080d112d6136468480e301db1d2c2d484db03fe0c745b340e392d6086c02789731ab6134a068c0390436144c016897280a31b9c3a581830072008c281863309da1804573804110ea10241e783c91c6a1a9435385e101da038c5c986cb0101005610d800512de00e400a808300a211d422a84b30a2611ec5558879118e25ca028c051068e064c12a85a909b607fc18e8aa706cd014601c800512de00541a3895112ee0144051c12b0b3211da028c96f007225dc28b8083043611d422a84b301a100561a3825519cd00161a380230436064c12a818909be005407e8005089e1bdc02889790ea21ad41b582010272463417d40518e460d1c011819309be2e0410d801504aa001422786f71e4a055c0514015821e00141a380230326137c5c0818904aa01442248015035a07fc1b7897301461d5c9eb815787520fd200ac01512e50146087819309d6161473e401589be008c0c480fd002a08040a393d70c661b441e683cf00820dcc02841478eae2c5c2ef401583ae0dbc319875727ad001626f8255068e008c0c9818901fa2e040b08973028e001453f83cd078e0a8c22486330afa2a8c9eb803103fe1d5c9028014800b0d1c0c98255089e1134025800503fe1124018801583ae073c319815727ae1d5c00a42a389be008c5b883cd078e04ec245863300122e420a3c3470046137c0c98d11170100b608784cd068e008c4a8804f04aa326c259887910fe22045558a49106e0a8c0a385b50882106c22282ef01162f1401686810ffe38f2177c47b090211541c28039078e3c5422441479936220441b8877153e21fc5248879155612cc087804f04aa059c0a380fd010611ec34d84550072112479e878111850a8e25985af02ce03f4041847b0d3611548d490ec851f0e744e6895f0dc218b41478fa50a2241bc1198bbb13950a3e12a827d0cae24c2139c6230c420922129c53508b22c52119c6411395071610b827307f1069692286a1119d04ae319845d073a086c25f8849266501ce5be8633073a3e942888d1f09e2205c2f084bf0abe0e8c22e932309521584039812b14020694147804f046632444f78039158607141298930838b117425f84f10c66347c2f093230952379c2af83ab073a28043538005038a47f499941c588ba12fc27886331a3e178499184a90abe0eac5be839d14023e942888083027a246c01c80051586379c2728ebd03fe07147d58366851f117425f84f10c66347c2f093230952157c1d5839d1402205c3538fa50a222df409e891b0362070c0da8a8b007200145618de709ca47f475e81ff038a086c1b3825b19e908ce5be86331a3e13c440b84bf073a28042f0855f07463e94288845d264612a42b0812b034a08cc4e682a312be24c456182538c820ef2119c6211a6106960f589cb12c624d427c804f0c4209d485a412b827a1c8c33182b10e52227444d8c7915be34ec0f58b41139501ce22e84bf09e218cc68f85e1264612a42b08b7d102e0e747d28511027a01cc391866305621ca444d8adf1a7602c609e81eb13960a342e0407396fa117425f84f10c66347c2f093230952157c1d18073073a280440b86a71f4a1444041813d123602c40958ac3151610a44e689d30c422eea095c13d01ba00e400e8de709ca04ac729815b05b2433c10f8d8f0f8607ac4e58a49168102c65be845d09e218cc68f85e1102e01cc3538083073a3e9431e808708ce43a411980dd077e0074867821f164221e41ae4087810e02c4147864103d606941d5857d24ea1a720d2c28f0c8207ac058808705de1adc3398a8b098a0ea415880a90d3a1a9494f8bc304a612a40258561034a445c1bc46b781620a3c3208087098a07ac60b929f0d3b467403b467b82462272177c2ef016119ce03691ac8c871a2428242e1903e3ff403b80ff05c1186e24b807685df0bbc03b4617861e01da29dc5370a760102277c11100e502c6043807701621a24277828f119e1d02308c65d06d5180e344810b0af6161e15f86a90a1113be10d84ef032602c401c82d51cde2a2a277c63d010e01dc0588741097714e45da40b180ee02c40ed80870c7a19040f584bb10722a2c94b82d51b2e115457a44bb80ee19040f586eb010e233c147447984b606d21bdc37b1f05110e271821a84c3197403b422ba31a01da058c21b051e021c268863d073a) (ReplayFast.packedGroup 6 0x231c09d8ce112b50ab61a3800504ba00744b28f4f080e257c02780fd06fa28644b1825b0d7a11d425880230c66231c368895a854714246ee8018837706ec130c347000a097400e825b00e62fca12dc347000a097400e8965009a064c5be84db08ee257c5c5825b0a9214fc4ad8059189d096e55388c483770d1c002825d009a03f40c9825508ea06ec4b1825b04c2326c35e895b0962062460f8e67017e04ec01e8ce084c33934002425b800a097400e8d63000a097443f8a49009e39b2115c7570a721c820ddc0fd0326001412e81bb12b606241a3801d0dea095426f8c1f1cce02fc5f983e1039f073c06841bb800a097400e89650db611d425985250dfe223c58781ba809b013407e41bd860e119207ec005021e11e40e140a382a62a9a026c0a3009a064c07e80390caa0b640c581bd03b607de26d8aa7026d06f6234834910960bf2071c18901c6195207ec4490146013423b800501fa198c0d6c63d020304040d840fd809a062a051c04d000a097400e8bf3009a001412e8347003a064c52b80a312b6062426f80e38eae04ac32c840b028d028e002825d003a2594027804d08ee18f402c8ca70aca133422f895f10ca00b44258475163214fc8028c0680b3227452d8a10809b0014051825d003a358c1a3804d00e611d2026c3470c660014051825d068e11a408780590326095406881890306257c026895a81a313340118873017603f402580bf027236b2051c0a3252e112400281c304b606d402c863d068e064c12a80e303d606b4122821501a205f402581ff0cc61d7c0de8889153e329c43d80770ac23a942aa868908be101428241bd83d604f437e8077058e19741b440d181c6028c0d6821503d604f402c863d03260954068889b15be1bf403b82c70c21034607180a3035a085412281eb252e1124002863d0326095443d836b1b2e01dc8c684050cc6329c3af856108be03420d6c0e303d6028c09e9297089200140e1825b036a016431e8347032609540c481ad009607fc0fb889b037a21ec1b341bd80ee028c07184490c7a07ac00782550326070c09e800504b606d40c48059035a012c1a381ff03ee226c94b81bd231907de56f86fd00ee0b1c1888366835b028c07184490c7a07ac0d682c7109e222454f81e5001e00140e1825b036a064c0c492970cb606f6653840b03ed06b60c98347000a01640e1825b036a028c224929701c607ac13081890c7a09547e181bd00824b34205840f0456226c56f80770c0641840d681da8457329c0fbc561169506f69ff80e380b2038c130819281c7064c00281c304b606d4573818305e201641a3825506ce07fc02580bb817621ca03ec6e10e5201f403b40a38326028c0c98347000a070c12d81b501c6140c32d40e384aa064c1a38059000a070c12d81b505ca038c9dc840f02ff008c3198c0c81c706243a8836f0aaa07fc025858502fd016631e8005068e064c02c801d04ba096c0da80a301c6160c0c48751025606f406c8742837b160c21892cd0bb504ae10081e5274d038e002801d04ba07ac09e8245000a007412e825b036a00e41a3863301c611d4289845505b2345a051cae705e204da02cc63d000a0d1c0c9825508924a5c05181c304b606d431980e302562b9c331818300b21c3c02dc02300b60eac26681bd1cce0f3476681f71c5e11042158691078a0d2442f405983060bc402d805906d60ce48c481578276339a095c6330046140c32d840b081e422a068c2ff0aaa190c03b40a38256043c0c98157068e171423a84b30306001412e84490c7a4ffc17880a303ee03444af4157800a09742248ae7045504ae2248005068e064c12a812b04ba256c0ab822b92c6075e1be895e839f008c319844d09be399c7668e4e82c3043c1a385030325055e328815682574a5c2248005068e064c12a81c3048a096c0da818902c22b9c0f58663036201cc23a81cf02560104966844b169504ae94b805b00b218f401f820103ca04ac1b392ff1ee24a5419c85110a36114c1e88642839f15848918576835b135469f4161848a064c1a38255007a00ec32d815780b6016446788ad0ded04ae17f822b06cd036618a8076813b374c04e8114802b15ac2b4872708461a4a002c00512e500261788874800b002410d810f000a25bc00a84490326199c06c8477021e0d1c0c984cd009a04e448340e389b2218a06cc5e51e4a0b744b3402d8cce18842598d51235210942b587808013086c087800512de005422483470046064c0048167030613344b986210cce013423b8f25005a038c1c2812b08ea12cc6a883a301b20f1a095c0e3070a00b410d810f068e25cc002896f032600240c180150892199c02684771e4a18842668023009e136c684845118ae134a071c0150436043c002896f032600240c189730892199c02684770c42038a06cc10f099a110422884db08ea12cc46390791102117c41b8b51094900b600a821b021e0d1c002896f032600240c189730892199c0268f2508ee18842668023075604ac1e38c6d085e12b406c917708ea41e4016845f0d2e1444282412b802a086c087800512de064c004818312e61124333804d08ee18841c280e39a120ab46038c230b3e40ea026c621021e13341a38023009e064c28186330c02406c02083cf074610247d48475153a231a004c015009a3c944b980e30436))) (q (q (ReplayFast.packedGroup 6 0x4020f0c10715cd057e1378674827f04fc3738749028f115c25e857f06b904fe22e813f09aa152446988ca827f011c2a4806b1eee011c7d48fa5071e0e1426d9297000a0a84080c6eb23162d4a01dc03b006d02ce7bb82a2811b11640804047808e136c695407b88b20e84248404780f61b9c02380b3013e136435d845d09260e3c04640b380f633040238147041204fc5b6855108ba02ca09fc07b008e051c09f820904620a0411a86e70e4a1c7a0a3c13f00f6011c373814716da00bc1a1414788ba1c7c24a8399071e19641068342827f01ec023833716da15442458487028e33045df80250775023e4c989471e2647fc4e0407b85de1bd40af80c7013e2ab426c86bb027e023c03d81e10a7e11742498385075e3d7c1b783c5014e262a1e2cf5f15924a0493c43af85fe033c83641e1a342057e0f0813f00f60ebc29f8b6d08ba12fc249838f041a0d0c9798a81095202041d5815f0aad0ebe1d781e18142136c020813f00f60cdc24581e1177e009425f83bb831e3e2a0f0c13f066e14fc03d82ef03c203740c58663039a0dba03dc22d00f50ede3758310827f152409f43a18d2e116430385d309190dbe4df899126da15e44b74343846a06541a140578072015c16181110bc50d9e2b2864486c7013c15042f397ee271a033c91d00cd0bbe177820906c615245b6855108ba41bc1798367016702cc5568bbf004a2cfc228818f18cd0d9e121808706c6152412282ef16da0bcc8378bbf044a09240fc853f151615941588e2486c70d8c09fc4d1027d0d8e1dd82ef06c634b403b4363845a1b4c38d42ef866e2db417982ef15161b9c017833900ed0d762548bfb09490ce659f8b251dae379c6994337897e04fa177c21b04860c0c9338d97113a324c0f0823a808f41bc22e86e7220a019c023833701422b9c9cb871f073e23ca0f0c4db03c1041608280990912127457e403d88ba00f410482ee862308b438d42db84f6249213bc99b04f2253a0f0c1e105b6082412a8d2b155a08c411780a1008206541a541e184860b6c188824904ee06d4843809f155a13640f08d2b16da39fa188c25505b60c445b6820908ba0ce405084db00810ce61188495073234aa18acaf900ba0442188c2f3177d0bbe24884950726488497984830226020216dc15b04aa097c16d825502b6097c03b42db985625ea12fc2e31e9907de12f89e50485073637185652639032637380c8828f0b6c2bf8b3f09b6114422b8147031e168c084414789b612fc0fb81471a56065401785a307523a740e6822e85b712fc22b84a9271e1292155c04f0d7e21e443f8b191492179c135c60d138107de01d81470752116c0118e9c828f115c084c0750211046e01f81f70312046c264814682371d5c08d86ce83ef09140fb856504d507de37081b10d66198c0fb872911360d24135c543010e00e4135889d14b601dc1488651033a062c2f4426b80722a2c15885430d2e329c2b0845f0a0a101439c41f78aa20aac0d8803f04d6154437281f705620ab444d85d109ad0ab61228c4f15150aae22c84d6854b0a2478582ab0866330a135c55109aa1d5c0c48147081609720f2c04f1b2d040634b87170e3607942828509148e482207ec40307cd036654582b10362004430740bf8a362292002c0bf000a04f40f580d9151600e407e847508aa146c16c80871a2d02ee0be80ba81fb02fc06c8a8b01fa0d1c0c9825500e604040c487510b5207fc8f54101817e03645458039000a07ac122847717ca06c206cc0bf000a1c8c15780bf0cc6021c00281eb24ce03f41a3819304aa140c319807308ea040467985250a36036412241018c66499c26681b1020209140c48e6700b6055e09d82f0820336e42b58569111e31e42dc88b881b3062429d805b80b60342026c36b05b60bc2002c193009a09ac55380d90e421d2c224815708ee02fc00280870cc6062c08040d9817e064c1a380fd009a098412280d9008a112429f8565252e055c23b818b010e378a06cc26b03260d1c07e804d017e095406c82a508910366553826100721d2c286818301b20daa152c475032602fc1a380fd009a098412a9267055a151426682f102ce13f41a3804d032603f4011815708ee02fc0d8866703161334933851104c20914152869b0e522ce444e844114b6205463c85ed08e611ac17742a5a4ce0a92156c2450dc6159422a8ef70361055e0c9826b154e02fc1a380fd009a098412a8503026e01040c181570e710a9665386e11dc109ae1568193054a00f405f834701fa01341308255062a09ac1884315817e06c41568193054a1d2c94b844901fa0d1c0268255062a1b8c77b845509b6076a18ac697007a0c4626d82f106c61c7a178c4cd00460edc43942a5854a0ab60c9834701fa013413080bf0362154423a8543009a064c03b8e350dd21122152c0bf0326013408d872084c31d5c0b08efb0e0a474a12ec4d5240a2bba12dc6ef0549074e39481d30e5506ee0dd85b1167220cc418866b15be2a7c6cd8e5709b906ee343852b197d05863ab93a70e42080458b40bf83760b1c1a3800504ba00744b2804d01fa064c12a895f02c211dc5f9826108ea4f3480e88c70962256c0c48757183e399c390813b017d05860b082ad00820d1c002825d003a25947a7840712be013c02680fd03260df450c896304b61af423a84b1120e) (ReplayFast.packedGroup 6 0xd2c01280f9133626a44e6894f13de24dc31089f303f212dc43f8d511ad20e8c82081fb0882106422a83c71b9e0722177c09500ba0294000807580ea262a127c5750b4d01d603a80f98566261203ac4c504aa0bbc05e802307de169c07c835f075201d412742579346257c8318930812b0174836809504ae262c00291a30d2a261204ad06d131607dc8d1866314ba227458789f30129095e052805d234641b401a829902b6262c09cc66314ba227458786bf0d82103425b8695126102564a4937725b23eca02ec0a5012a04e412b805d1da9095e09c80a5098a1bac04a809b009e095c2e389cc84af165c331825705671fac4f94257932a252431682568273029426286eb012a026c01a82b301ee0bbc09c89a9139a1154190c6e522d904e633186e3027226344ca82fd88aa45b209cc04f027243844f94139809e268c4af893108aa12dc8dd808910ee314c54f851d0a3219940fe40f7841e459419086988137117c2ba8c11253e12a204ac0a50136001404a81f68137013c01a809b133626a44bc89cd13de27cc310835710f20e8c43684c503f5026e331804f0b8e25cc9bb8c94812b082c17186eb006a0a649fe8258800318cc548819926c2170c09c8e630d3e2b9c000405d841e1bac12a82e3056608c41a5809b15f2017407b811101290ace171936084ef27bc51a89cc84df198c4b5840d0af107ee22f8575094907261fb834281ab0ed41c682030f060e1c6b940a5806a029403b898b0392260c313897b12fa013c262863f01a907264c1862712f6468c2cb897d0c7e016431f8663009e03146cb82ff060a068416d83b6814b165c01a81c9151626a44e3804f0c4e18fc05284290d7e2ccc43f83871ad229244f789cd0d16183433483a0814b07244cd8a8b014a09dc13d8263126e349c4bc40a5814a271a0e4c2fd0562062c33181c9010e2e2c0af86bf10fe292431f8d44839300d417e818b056213141b981c9048606740e181fb04aa09b415981b518a21a620fdc03503b60ac433d81b1083e1b8412186630562165c6ca8ca7060a15c422a8d0683930a8c331818b0392264c4e0922d12b90726370866301aa265433a81fb13e6115485740d58dc2198c2cb83bb113a2c3c35f826f05de072400280d507de127c5e843bb8dc2198c6ca8c4505fe0c142b083b704aa0bbc5ba8004876f1b848228e61164e0e1c48143af8dc2004a1b9c22506cf0d9c121819d26e609221b3c04f257a3b54151887910fe35a437086630a161a34009928c85fb1314375818b0cc60bf431e8087186a2ed45f885bb06ce15e4684436788c60dca17ec2b10cc615640c583671052365c44e8c7905f90e861d284470ffa20321b3c04f0742264c4e0857906ce25c21d0c04f105201646cb437398223a7c2524367819e0bfc1908323252a3f54551804b07a20e8c226843e85c30b8444d431585c6082c3758b170a72074418a809327f90d0e4868692867311541c38fbc866f1e2c1a48ead0d2e0f4415b43118a3a4c1a173c697056f15d429c82188547052c4d0895702be32f212bcfb303f24c3c2c7887f0ade35a41fb89032081011e02383b481df1bac5738711020e161a059c2b715f102560f084ba808f1e6c1014035812a00d40238243016606c404380730492040c4308c7922ce109c10d40b3808e02cc03b408d9516313c44e8c9304860b546ed821a808f00d40468047012a01cc12b85b6808f11741518035011a0b9c0238095077e0c442a985510e26007437384f1097e2cfc76b80ef066d0c4601a839d008e023400e86e7012a0efc20042a3806a0b9c3878fa8831b0e7426c84168167025439e8034811b011c04a83bf006a037411682e70cc626144c086210b1e07342b08647011900d60598077008e025405980351306115c1df801d17ee12c4313878c8183013c6d140b3806a136c8c58b3f0dce00e41f2833904260e3c1d4818c809312342a88f8a806b00d44c5803500ee011c04a8035077e012444e8b0f0d7e260c30e89848093025401a80491302013c1b34049897e00d429f807a806b117402380950dea00d44b28a8b133610a44e389bf0182029c05982a30a22012462f42a3812a136c8c583b68093220c3b98a8b138e159c2b189cd0c3a0dcc1d0804912f219343f482c9040500d626d918b097e025401a8245033a011c375808701661594151889d14b6324c188820f03623a2c12483a7058616fc7bb83ab09262a0c54043118386090c5f4821a85474d8c0d840b3897e1bac023853f062202ca01ac047012a0efc1518343113a2c3c36084b9008e02541df86bf0c3222ec01a834f125d00d625f803486870ebc151856515920bfc26d918b0dd6334c31542a3875e011c04a83bf009e26dc1dd82a3113a2c3c4f842a38ac2136c8c586e30dd6025439682a306850eee04a89b7097e011c1df89b90c3a1afc43f8a49136e26e430e9356875f1bac04a80470a7e0c4425f80b39f4a02cc24843118dd6135c8c58310809308e454584b9179a220c3b989c70ace27341b980490743201401443738a2a4e521a1c99116c225ba19bcf77149a22da151c20f179104fe1ce8f68812b04fc2a4845700d612f424682a313ea0dcc04a42a388ae491402384bd08ae0a8c2a4848d00ee011c1c2836305df19d413d93ce8547115c2a484d1091a0e3c9398095020312341c783991eee)) (q (ReplayFast.packedGroup 6 0x4010801d02be00e415680350002008400e815f0d8221fc524804f019d03562b387d10b5d032601087490166125c45e40b38042000401a80b30192035412281db096a0c9c0ce8243003a062c0a587b102da0e9c124828b14e905b60d8821b000a0b6442f884b0f9600e40b684a1010e19a20b6c8330fca144c2b3816d180616c43418d42829706c40ed83270486007458c814b074e0d44124414b8072050e16c834881ab03240ce8021007202cc12280350486000400e814301aa0a2c13683f9074e06d206ac035004200e4000801d0192090c0ce80b3048a076c2898455029620cc08982450072144c2d682430f1203540d8414b819206740c580871789050e0d881db0a26115400282d902260d2441987890b5a03561c681fd01aa2ac419c411381160b245ab40c98166000401a83bf0192044c1d2816b1ebe1afc43c887f0f6a08b425989a11ee62502098c6e506e503260598021007200d408983a502ea04c422a80c88263008401a80b3022605d401c86e5074a013c682887903420f8a089c02100721b940108039026200040598455022504c601a88d482270efc27040b3804202cc08980210e921b9c09880df8962037a098c021007202cc37280870002007410d8005006a076c22a819d048606c416c834917721e3c3e5881110b2029419c85070406193411d40b3804202cc2fa88bc816702cc25880210e921b9c06fc57f08c60d72059c0210e921b9c8d68eb700ba00848d682ff0e921b9c75b857f000200740af804f007200d476b818b08761b0c43c886d12d61b941e540578642268a000c0010262000403b8001043606c40008243010e015c9fb824880af008410582e3006a015c37381991fde02ca02bc0010262000403b802104160b8c37384630d560d340a18de70586037c02b41438cee178a098c26f00ed044e2fa807681034fdc0d84001804200d40008081022605a41934113896200843738749235a1e9c33982a9065a11340a140818002008401a8081220a05d40008035004244141938299018212cc4dc894514b22402060c9a3249a2502040c001010200d40ba803500020e94131802100721b940898455096603044db4113806a00041d280c984c626840a58cbc810300843738749235a3adc78280c900bb129c60940018002008402e818504de082488286e7007221e455581f708aa2604289847b0106118c63085e1253e02042d0811305ea04c411a85f70e3d018e1408199028230849144001830a0824010805d0dce1b0435e82550c3200041a5905900c619441bb41f7806a0614137897c830b01740c286c128b20a640fb4185804200e40c282a2855b061436042a3809e00d44c6896b04c61b0443f8a49019f268c2068a2480bb008401a805d04de00e44be80cf212a21e2137c61f00410176137804f004200e401a8bf7132626dc4d0886b00b909be01081d18dce1d2478280c91179033e0c586bc819303243a486e700720b8c105871b162e07440678af9065213ba116cb19133e256c4db894506a226e20eac17504c60e920d0d2b923f226dc30e89b882eb25ac259896e81f31b041b9887881af3cec0ea9458818b4f3464d408d8a461114856405d993647e4410402180ba08b406e8035018a090c12281db010e198c15881b1004205d444e889f102a35a48ff8249011a03e41d381c3036a413c06b408d818a06c402e822d0562008403b805d048a0b4c0e4808d038505d615680d7839201da010c0c5010e06740c58c41006a017406e80c50486076c1228663033a06c4043818b083e0ac437090bf0342395403b838d10521ddc0e1937306ce00841d381b5064e05d4136808901ae3c5c06c41a1a52e0b546ca40c580ba00d4062810b034226344638994834300d402e80c502160684137840d0c4218b48fc8f3b12e6252400083be84df00d402e80c50216068406e86bd0d7e326c19383bf04de00045bc410b932226e426792b913d6042c151896e818b22043d18877153e21fc52481a100ba0374331804f045a00d41b78d810d2e07248d19341018a26142b0845f0c4233641d19275095e318405680bd0ca50dbe02e804f10fe292426792c88343017401a818b03421af41b783a5931a12cc4c8436f83161afc35e80dd04f20dbc64d826f02d625021b7c36f054705ac4a241a180ba00d40d0898d132212cca2341a190ee2a7c43c878b00ba037402783af0342017406e804f075e198c43b8a9f03160a8c2598c3710ee2a7c43f8a4910f2013c3708e5515f60ed41b888030ffe0e844e083a519b10e863c58b190742301a151c03525f620a415143af90fe29240c592c88343468c57d804f0cc6365c1d780c505fe0efc13d81a112490ebe8d18e55076a200c653856513060a841d0cf4920bd0e1e6c0895a86e7013c0094343875e21e2177c879206e004a113c6eb05c61c620e4d1890e9a1514573410b84f21a3a052c4550a3a4a8a04dc10b0af6142204ac26312f1017601a80a500ba090c5458095056206c433381db098a021c37080f9038601dc375809b03921154124827307b5072637081db0dd6026c07b81b504da3ffa07cc0870cce000412482731892217454f82271b29025602e81b105aa4a5c5458035010e1b846cb833711350176177805d012a262c76a898513e621fc52488f112790256177809500ba13142cb803516f2) (q (ReplayFast.packedGroup 6 0x2446686eb009e04cc01a40579e9e24044af405380ca002402b832700a6260c43f8a490c4e013c5fc898480cb0004032829300ae0172032c00900ae01944c080c5818a25f2032c6e10012001402b83270d8200041b080e310f221dc54f8c630ad2034402780fd1ac6257403283a11006074a07ec00900ae0c9c00286c100020d84071804f03160d0c072c02d1381038e02789b712b6189c17740d1864e00143608877153e013c6c080d0818b062c4c180c51309034619380050d8221e4590899f000a06fc496405d80020bb4375820b27fa2dfa02bc00900ae12c4208802f000a27c443b8a9f01a214fc02e807a81a30024002804f0316198c1a78d8110fe2bc44dc405780ae034429f84bf00f50346068802f8002136c017805481a3015c00480050d8221dc54f80cf8bf618aa02bc00100ae443c5b684bf036d015e02b80a38a7e017202bc009000a062c02b405d88ae12fc0808fc880af198c0e68e36806b14fc0524009809e00040048035119e3ee434b89a908aa27344f78f37109628d201ac009006a12c402b89a9096e24dc02e894f000211f44b289c70c7e11b437280e523450176067800080af002400087570a9229f44c54009806a12c4000875700ae233c24b86a31f72002411582890872209a004c05700021d5c24b85b7006a12c402b8fb90002233c351875702da00240c4829f00ba177c2ec842f0c66034202ec0011df61c2c0b0400980ae000446786a302da001401a84b11f721a7c36c87570c0a18cc09c887500120bfc0c38b9706da07fc551405780ba00043ab80e300ae062414480bd06be30046b68fe90b55015e01a805d00ae038c00080a30a9e03f4000920704fe061682a8c86814700d402b84b100ba038c05186e3044a08e4000833b0cc606140a58139261e0fc498e41858002219c392919881fb10540a581a481c700d425881850146000414387570ab2038c2ea854d0dee30041d5843f094a0dfc07e418580020a1c3ab8aa3062e172c2f5806f24421bdc35386a909463b7a071c001050e113422780e281471a5c0d0405780ba00d4000854901460a94112805700021524258814b08ae01ac2468663070a0e641138ce08297497c1fc40a3806a0174258800108ae2f0c0518e690bd6012a071cc010ded03262a480010eae0624071825d19c101760c58035096200043ab804f0cc607ec064805d000a3a3c43f88771ad22a7c0a581890b1e07dc2b08efb0bb1052e0028e8f10f22c6411580f5096e24c448f89011245017606481fb00ba16da064c0350962000406780c9000a00d40fd822b0dd6052a064c1fb006a12c40008757009e0bb402e8293030a032458b81950b0208bc3518a7681930324371800105da198c0c58a3b23321a84459863d1bbe4154991855f09520e8c2b08c97113a296c63c85e904d508ae4be84b7124907ee00087570a9229f42db80350962115c2a4848d070a01ac331818b000207ec00284db154e33840c282278c7a377c90e83a3055507ee05186a30a9200048cc815300a907de3318ca71b2e158417f85dd06da110478d40f581ea2682072c00105ba06243ab853904560ba48e98659089a197407241a5809e260c150897d13e211ac85741a180021d5c29c82b70aea07ec2ea83ff06f5052e258804f00020b741b084b7029611540c2892f215e27c20c2c00101c605820a5c001056e07ec115840506f5028e2a480010eae22140518716806b00040a588cf0d2e1b643ab8497006a26144be8621177905b600082ed1961052e0278bf7031641744e040f586c2486a02ec0010eae017453e40cf81c60982064c0010d2e14e451d40b3800210544c540a5994e417c2b08700812f329c6cb856105fe141444592b680bb153c0008757062a089a01ac001034a00d400087570a9229f48d1804f08ae01ac25e8bc3091a0e1402b84ff09b639a45538ce10cb230040258ddf03be209c2e583691ff609542548bf50ac221e443b8b19153e31141534057897a01ac22b85490002466443380a102a62c2201ac001034a152422b84bd091a0e14000875714fa00d40028362806b152422b84bd091a0e14000875714fa468451d91990d46054c02a8ec306c5008604b8001814a00d400080c9032100060108057014a12c405980010dce00e401a85f5041e0c9419380bd07aa01e42c884630b7e3044255900b0e22462c38985e11c5e31dc1f483b301e9015e02b80350042090c0008005003a00e416c81b10436076c22a80870dca050c3e58bb90f1e1ef442c879b1d5a1f24180823a80af029401a80570322015c01087490dce46b402e8eb680af000400280a50166008401a80cf02ea0e9419384b10072044c25989a3081a198402b80c106ae114c31980230746283c0b841138dca267c17e89b8819f02cc0108749092d029606780770042033c0898001014a0c941078243003a0a2c13683f922ca06d2052c035004200e4000801d019e090c0ed81130296091437380a510be144c9f88325041e11545ab8089036a021c0d8810322ca0922052c1db0072144c22a8aab014a207c192820f0dca05b42b38b3082db00e4372900b0f9213ca0a5c021019e052a089c0cf0042000400e8039006a076c121800502da0b6437284550a26044c3c88823106a1e242d683b51602080c1e98e2c82db033c010824502971d2430d80b2819f) (ReplayFast.packedGroup 6 0x158422f84cd0a1214147178c6d120e18040bf4059804600d4027805880c300140118021006a002402780010a061bc44fb8877153e260402cc2910392329c6cb856105fe0192016c023006a008429f84591ed9008e02c80090046018402b81910059008e02c86e300420024027800100c2198c05c85650cfe22744508c79106e008c25980a3134610344fe40238046159437191a91346144c2d78167099a31fa05cc04f133e11542678f5b0d7a12c405c80a30e5e0eac2ab406180b2013c00280610cc636040e6889d0f3a1032030c00500b2002408940598012008402c80d1018a000403080e5838a4e6a062c04f26da256c20e80c5038a2a82068c059000a033c030c021006a06341ce84d90cc6280403081cc819f002420e926f10fe292431a40c58dc63d74394402d93023bc449e4021801200b4010866300ae2604027897d130a43842f94049925a256c6a9899e805b008401a8009000200b41aa80670e621a5a016c035018a00d4004804f005a0164012814b073a360422b84bf113a012458786190d7d00b63718021006a0024027892d26da256c13a845700e6251420e8fb3263a260443f8561228e29244dc89fd24e9008601a8009009e00b47618021064e1b0443f887714922a7c06780d10b6e036e34b800105da0b4c02e820b06a60afc083820715ce1bc414840d19b0218d2067c009004200b43318097019e014c4a840cf864e3b0c360887f149221e4590804f019e28d44b940cfa6b64fd44984097818225aa010c02d1d8600d40048097004241bc38a80670d3e1bac34b8707019e227458786c50c322d12033d06f00020bb4033871e812f00d404b80c58a7e3ea204bc457005a009401a8009012e2274587839d097e012430c926e812f198c0278d8112de251448089b8805b00d4000802d05da036a032c70f01dd00b600280350012013c0328059064e1b0443b8a9f1b02025c2b080c312a62b3c01640c388be030c06281970de100b6004806500b20c9c04b8561009e00143608877153e360422f8879164200d401681970de2030c977897c805b00240328059064e025c2b0804f000a1b0443b8a9f1b0221fc6b488791556198c0d7803500020cec062897d234604e400a84450b3618cc068860b070a00b4855848081a3000419d863d15ce1a3408b877c818b117c00081c901861c3c31486f08187000416e86970a1207842b94097800a1ea436040658012256c496800500b20c9c86e899e80b32df401ac00100b200d4032801716f1019601a800100b209fc433820905da00240278065044a025c208892f128e09f43628877153e365c17f83ed049607a48e54097801200d402c8209012e0312032c03500b2002406889b708223a344e0820900020bb443385cb012e118c0c59207186e019434b858b01860b0412092590e1e1422068c001001200d402c92070c4e156423180d101ca0c9c5fb40e58d3e082402a809919ee0e4c6008eb907b10346000846305da2efc903820904821aac31e8ddf0cb2178c5bd90550962054a062c925130212e45fb4097a212000202cc0350002025c02c90bd1305019635e8c3710fe162c5249331095d01660008035012e0a24027866300ca468c31f80590e5229742b082ff099a2dd205dc00900ae2602037c0bd014602ec03781648147133423189f4812f00d411c8009009e000419d8097014626dc497895d134246ec43b8a9f0dc202966538d9715f601ea051c009012e00d405180570189028e19386270d7a21e458c80a4812f00240278097136e1044497895d179a21dc54f8ca70ac2159422b86970a7e3e9428292031b65025e04b814b0b11025e0048065255a189c01a804f000200ec17f8c0103ca480c44e856118f22c3c356849b144a182201dc001050e12fc910803b08b501ee2b587a080cb00d402bc415000100d602b8983006a000405b8057006a002400289f110ee2a7c4c0862b0aca01944be84b3157d019629f84c300f5015e0008035016e015c4b88009136e3a3401a80c7009e0014032822524de163c43b856b0ad228742504065801226dc746800100ca025c1b086e101c9025e000829f05ba1bac027853f08b21c7c01184d909ae123432c838f0402078c10981d9012e186433d4065936e062c0e64057806a00240008057016e189c000800524de21e458c88cd00ca03d405186e101a24de2051c877153e21e40028627009e04c41c340658c4e00149378879163211a43c980a280af00d400080b70c4e0004004804f000a27c443c88770f162a7c02b806506c203f41a1895081fb00244f888791632029402b86e101a327c443c8877153e2bec72b80d080cb1bac027806480af27c443c8b1910ee2a7c09980a480a7015c49c4035806a260c004803500a63b0c4f88877153e2604315856b0aca468c57d887901a30dc440383a0806b00d437580531d860894004804f000203f474684110d8a21dc54f80d11b2903f601a80010dd6014c761804f13e221dc54f80e39b2e034617f8a02814b2d1c50840a393e221dc54f88790f16013c4a286e1194e417c7308afb0aca0e2201ac053044a49bc43c8b1916423b0c000803501ea028c497895d023e251a051c225009e0d0c5c58cbc806b014c112926f10f22c6443b8a9f0f1600d2032c53f08b2029201ac009119a089401a8e8d082230dc051403588ae))))) (q (q (q (ReplayFast.packedGroup 6 0x31e48b381b0806f003c0018249033a08943c9883d14e20362017c00f03b600bc01c84550042086c00182490dca28b40d8403580020b7409b402f8042003c0e18a8b000a076c10d80030492021c0d883790e8e09cc20f884b10a20c1c1d88b210f6e1dec9ad8f44805b002410d80390362198419940138012000417681368007004c00182b1002600d416c40038026000415882d90dce000a009c00100260bb4016802f097e2efc01b402d801200040098293002e017403b40138012000400987570c3600b2019c54914fa01da016c009006606c4009802d15161b84043819d066e1632019c18b001206c4009802d1516198c043819d0002152425e806b08ae0324246838516ba136c1d18ce11bbe4872016c0010eae00e437380032046051c002821b05fe0b940a187cb047a02b41af4013801200040f782b10042004a011d0bd00ed008600480208027004c0048a8b0cc6021c0e18001005a18cc011829f0236133428180410306241c09d805a8047002403b8009048a2a2c37081db043606d401180c30ac2329c930889c805b01cc009c2b10012004c010c05700ed004e004819d1516198c01081db0dc2070c002821b0362062c0098d4280471154645402180120004010806f0c2e00ea010c009033a2a2c33180010436062c26d8aa700421a5c29f81ad0e3d00860d89097048900260008009001e008486f81d08043003c00080092196156c01c80210a1a29e437380e708c600b435584c7004500b635385f725f1008e00080090dce003c2ad80390d5608341d4838306ea10dc1f2402180460004004800f004209fc2de85b680470004004800f0ab629e4865874b00720a4c01080230a1a0104095858080470004004800f219629e41768c3c8043000453c90cb0a1e1652007c00100121b9c3a5801d0042071400784ed21be14cc011831b170609c40218de70b260c9c45581ed0d821efc1b64023800200243a5801d0042071400784ed0a22437c2998039067600b404b8b890966115404580890d8221e443b8881143a20dc0198561004624ec3f689728067430c6d34023896616b40278022805b25bc4a289b9206e267c22a8a2c804716bc06a8176804300240078021000213b486f853309620c9c14f805102ae399a010c0010012003c86f8035000a1b040008009001e437c01a84ed000a14442998039009e21fc43b88811492287441b803308aa267c4b589a3081a035466c85ad0f01003e00480010e96008c03c88bd000200243a5802300f2468c010801d007209c40078225038a0c9c5fa887911aa11541b9802c801f0004373874b06361cfc4268b8304e210f433c81ed008a115c6ef86cd154e003c20790e7149a0422016c9b7134224bc2898bb28047002401180010dce1d2c81181470afe3adc18f802d1b82304c2588431141e12b473e914a804700240008023008a18f400e8021038a08943a586e708ae069c03084b102a60d7455386591bce1c6c0ef831d03ea15541b6865f045203840758ad522ee0e8c1c282aa80c3002400e8021038a08940278bf510fe2924a2f802100120004112802317520112010c00100121b9c0108003006b00045c186e70e960c6c39f843d109a19e41ac81ff22a650249844021800200243a586e70042008c06f802c8047062c002800100461afc43c8b19005a12cc07a897c805b0024002818b0d7e21e401c804f10da2352011c18b001200e4027896f133e26e481b84551a0a212c7184021800a0024000801d0e961b9c02780450b7a062c8d18021110a15241638aa7081e008c43c86c3096218e47e640239642341410e84531f4d008600480010b7a468c0c58005009e1afc43c8d0508a600040228ddf0e961b9c25f84db06ba19646f380ed1d7a23aa004c04f001200840168cf10046253c31692430d79008e01080350002008c420898a805b00d40008023001200848378067005a1a8c49b816d129e01844bc92070142136c4e84061862618b413e86c510fe292410b9167051d00d60048021006a33c41794035804200040118035126e0a5403040358042002401a89be80c3097c4c5402380460084059402380420014004804f004633c4360887f149209da011c0210046031c4c586f5014d008e010897912ca00244df89371eca21fc524802310a6253a011c009004226fc4b289371eca21e4590897900464d6c4d4402380e6008400489c7004633c4051402380c2008c01089c712ca000431f888d0b66253a051c63f01d101860048021137e24dc01ac4b905e5008e01089c70c4e366415a4021800200d4010802300c20d545bc40618042008c05b800080b3000414a90210ca2150c148402d80020a54176809f1166019a011c02d00460164030889d161e015c2f9897c80cb117c7d6406180b2008c11c804f00020cec02b91a30149016605d8023800a00b4011806100b222745878fb30d8212cc4a04059804616dc030802d0012008c010800106760164288806502ea12cc0604065800a1b0443f8a49012e028c03280b98c5a18844a440a392a224e48b3895e80cb1b0402786e106b62bec43f8a4910f22c840638065270d0166004805880cb01947c7808b21210196440883710f22c842da81770116048410e4061819e008e002802d00461a5c01080350012000403085030de2019444e8b0f0d822a5c35f40658c56) (ReplayFast.packedGroup 6 0x21e456f8687110220dc43b8a9f0042031c027833b00e60d8429281a1026e1192106c021096601cc1b0419192a6064400441bd82ee033a0c8c98102f20014027819112ce1b044c2887f10ee2204310866702ee35a454f8837006a10b40de4191800a00840398190840f497c36a81c28403057c1eb41758a2e267a099c9691d8205d409941ff875239920fdc51b194103063e08b0f043e1ae2006c3230019021ea348d0a802306c4070808700222854448888910b22a7c060936309d21c0a0fbc6d7226107d60708819146d07be31e817a83db21bc0f5cadf0f16343406085110e0107a6271897283cb173c2b841e3806a123a0ecc8f1123d06ae4d181d9128105360a6830a82d712cc1d2816b12ae06ac06841e181c2077c2b285170e19077e10784570d1230442f0929f06821cda048c877153e145c0488ac883a342f4187820f0d121bec0e841d98c4a172435f41d39c1e0aea0e8c3970589016e02d830f017e0eb49a940ab831600840e580ab0071072e0108108839315a41c640bf841e3f742e5903c8007000c0e940b1800602fa000c001016106ee00181ba837f000411941b7800637320d6c0010519069e00186ac82e7000c0b941a5800213da055c001015501fe000807e8197000406541a180060d6a048c0030121065e00187a4832b00041de411d800604720c6c0030729061e00085a482f7000c5dd417980022a620bbc0030d29053e001814e82df000c3c3416d80063952078c00101e1059e00084f882cb000c5714161800235520abc0010cdd054e00092c68293000472c414780020cba003c003000d05160019170828700047bf413d800646a209cc0010c6104de0018a9a8267000c6db413180060bda097c0010c5d04ae0008f24824f00046894121800236ea08fc0010395046e0018d5c822f000417c4113800217ba084c001055d04060018b3881ff000c81440fd80020a6a07cc00315f503d60018b0681df000c3c840ed80062c9a074c00104a1039e000821481c700044bb40e1800207aa06fc0011331036e000896281ab000449a40d18002269a067c0011395032600089bc818b00044e940c380022712060c0030c7502ee000894c80fb05140bc402180fa27044f980bb0182260c43b8a1d009e00845618211015a104a060c00100fa271405d8039138227cc43c8adf0c82029a05dc00100fa2714059c9c106fa271a053c001138a388c4db40a5a17a24da051c0030a2e0522050c0012521016e25e820f0b96016a04dc0031d1e21dc54f816f03fa0b345f1408b80024a2203ec0011a9101e643c887716321e2c54f8001138a18dc82f8ca71b2e108491e8151144d01ae001864f0a3e2eea02dcaa31ab1015e2b787a0809326444b783030dd900ce344809a805f013c3324021800200840ce82af000600040f581db007211540d8804305b21e3c51c9150805b000c72f4021800600040168021133e255c4d089a71a264bf43258039131a223428b8941057219f4193806f000900860018001031600b40278021138a488c4db895d0966326c542887915be2a6c4368039000621dc54f804f138e0d6c57d92d08043062c016802f006600841df8005038a015c01c84550a36016c43c8c9b00de012202dc00311a1015e000805a80430004017818b00ae008401c84b31b7500ce000802d005e062c2f8887900660efc00281c504ea01bc49a4033831600ca028c76b1e7500ce0018372805f0004001896312b614947a8402d8002000c01689571342269c97e864b131a22346fb8940805b0004001804f005e00b44e2895d13264a640af818b138245c435f852d0a3621e443f8877161e0a7456f8a49153e1bb40038734805b00bc0c5802d003a057c019402d8002000c0c58bf302be00b2017c0010006013c017803900a2271494480be80a300040178751003a014412a8005038a09d403f831b124a06246b6915306d608042c28b2305f6322433c406789be01862bf872e80bb00041234051805e00e402b8001099600ca017c0010006062c028804f00ba1afc017887910fe21dc4e289c713822b7c5248a9f1aba2a6c94d869504061ca42ae861480bb0004028800500b7071413a806f1aa900be0c5802e80b3000c0bd40578a3619f2028c00117e501162b585690f41010e000812e807724b485e8980806f000c167852f0116088a01ac003059e45c40938ff08067000c01c8455219900be001802d809e10d435f4021800603e2009c0031a09003e2ba845f095100260008988800704f4000c001009e00bc15840018002003c0018757092e00d2001c001001e1d5c0048033001206740ed8003044a0004007875700262a2c195802c8027002400182490f2620f450b800f0dc2417c1e8801308aa0b9a009c003175a0922007c00f0042004c03386eb006b002403b4013801e004c0008003006a1a5c0048225010e0674545803700ed00d6004819d010e09140018a8b0aca08946f14021801201dc004802103b60914007803515161f8407f803b00b2036a01dc6e10a2615947e08ffc804300240178009010e06740078a8b00421a5c03b8003044a000401bcc4101c5008600486e103b60914000800f05da144c2b28077194e082c170400f801e0084017c03500ed008601b800f151600bc12280030492008410d80010676198c01d8ca700fa159429f403b913a)) (q (ReplayFast.packedGroup 6 0x199c15880e70396140c03b802707d6193c02092ff03060bfc0264027800603840e18a8b048a06c415880a503b601bc10d8091006e031c19d802711122a7c10180a8804f00dc292866700f635ec0fe86850152227464980ad004e072408040ad8ad61f440dd40a9905602b2048c037035e199c19d80a910be226c04840a98cce2b7c03d80a9204e02b60b783b481530c1c64a40a580e6072a035c6bf261e21e443b8adf153e287403d814f0769017e7118d0d0a36267a02cc56b002b1a1c07c83b526f6080a005d30f00d600a2001c00300b2096c00a800b01aa033c06d8275014a27ca005c015019e036c027833b00be071405d805310ee287402c80a900fe002c07140a9802a036c02f81c500a6029643f8a49019e18846f580c480bf000c02c825b002a03c40678621000630e40028ccb01c50166004801580b2000c00a800512be071413a8c391261016602f801d00b1017e00a8005000609d402f837d04b6029202fc015000a000c0e28c390981005600a801d12be01661be8964806b199c02f9130802b011400180a9002a096c02c8973139a00d48f08003002a01640108073134600cc0568930806b3a3c035930f006a21dc54f8a1d029e3c3202cc003008a096c00a80a9009e0cec31089f300d621e443b8adf143a06dc02c8e3912f2080c11d87db029901664f9887915be06dc43b8a9f0c4201ac0278667261e44c42b78028802b02a40018597009e00e40578973139a0054029894910fe21dc3168d69153e28740a78039139a329c0df8266802b02bc01c89cd0042000c2cb804f067606bc00a82531262095c4d184b701120b3c8dd887910ee220456f8a9f0f4601ec3bc87ab00b2436200ac0450042000c14f84c9002a00ca02ec1770c42199c2c7815113e621dc54f887f14920172057c9f310f2000c2ba845f008a1a241be803913de19040f540a9808a0084001804f067608e403f90bd06ca273449880a9015a268c02d80531292198c43b862d0b1e2a7c987856f0f42365a056c45503f502a685e893100fe27342cb804f0676094c4d191bb096e022443c887711022b7c54f87a3023601ec3d5805901a602b4262800e80f704dc08d820280bf05443ed830880170cc4005812d047d0176003857080a73ecc4f98948808b0d944c2403b80e60082019c29f031218cc0e782f0802b1a2422f8575031214d404e80330bae1414280842b0095000e001803b01c6033c00a81a513d621fc52480cf0c42059c504403b8006017400180cf002a06944f5887f149218846f5817880070054027833b008a043c001803b1372133c4b78945125a27cc198887f10ee292450e823f015e071c504403b8006011401d801d12a2014c4b2403b80060054022803b007202a400a8045000600ec01c8517021e01ea001c015008a043c02780030072017c07289b9099e25bc49689f300d621fc43b8035149228741018a09047e02bc3b740e5800600e402f80150152011400180390a2e00540878d7e80070054022810f009e05e40018f4f080e469c4af400382f206bc00a8045021e013c19d80e51e3a26e4267858f13e605dc0a8887f10ee00d46b48a9f0006193c035826681cb05e40d78015008a043c19d80e5041a1b0443c887715be2a7c34380f9029625cc415937b1e19052e3608877153e21fc6b4804f0c42199c04840e582f206bc02781911eca21e443f8877130a2b7c6b48a9f0c42199c3438091885a000a022c0450122017c00a807f09810246022809100fe2602048c04500be00e400a8091015324c432081948123011401c85171afd01160bc81d702f20394054801502960084027817904720cec02289851262182425c80910d12360c16380870a4a07444d14045829609cc3338177008a163a054c179002a02a413a837d126102a60bc80a901cb0df44dc40a9804208e400a804f06760df44988609097202444c2801b861e02fc22f935307be17840ff4015802a006c06d81c5019e27cc43f8a49009e033c1398a2480370054027833b00360d1c01d87230072017c05489b9099e25bc4a289f300d60cc443b8035143a08dc11f87df029902a600a801b007600e41a3851701522d8c4a440a9802a006c1a3803b0072145c03dc273042500ee1a3817900763c744dc8945001627ca01dc04f00763d3c203895f143249ba01dc347007625cc4a48fb30c5a00d443b8a9f105603e4786864f0a5205ea01dc3470565006e00d831b0512118c77f90d70151006e00a80e5018e00ec85e8179002a08e419d8985127a188c33381770b1e230403d4015809e01bc0028021002a00e400d80cf13e621e400480730439006e00a803900de0014010817f042226e44f9887915be006c1b084c3042908764368360842b34f48b48aec842305fc00a803900de001410880050419084e320817a82ff00540378981007200140bf82118d8221e456f8e4282ff0084259807312f900560378005002a03c406780e30c42332a00ac33b018e01bc0c88179000a00840d782111e9e101c4ad895f0b1e3a3c106817710f221fc5558d69085a0054220859b02fe021c03983850bfa0494240895684230cec063806f0322039c0bc8005053e06bc02782111e3a26e426781771d1e0bfc43f8877006a35a454f800307d61f5c1fb400384061df40018692842301bc0bc833b018e0644002820d0d82) (ReplayFast.packedGroup 6 0x90c0e180050562004412940018006000400380c512ca27344cd89790c423f7a003c0030002064c00285970052015c003801b0002000c0c98057005200142cb82b103d20b2c00181930cce18848b78177002a163c0a2887f0a5a14bc52485310c19006e0018193132a25a44c6862100d60172003c4690002000c0c98057005200840028597000e00544b986c7010613c200ac2cb0006064c310916f028a21e456f801b0c9e2852003c0010006064c01180568003000c00080c512ca2734a39899a800300141588003002a001c06780f101a2000400180df01b645bc43f8a490ac2188401380d5017a132459784ac804f000c06f80db22de21fc5248d6910f22c840d681770c421e6c01383f7067e418a013c53119b1001e0018201002a009c001840712be25544ab86bf02ee21e443f887715be292454f8137000d009e00a80050562000c013805310f221fc43b8883161e2b7c6b48a9f0ee600d44ca89a312921bb4165802d026e01ec0fc862d0e6a0a5c0768692804f0054002800300761afc4f9840d132a009c63e89308077005400282b1000600d44ca8985059603dc12b403590f22b7c43b8a9f10fe292411c85970c4205dc01a8d15142a0ff400d8007800e1cd201ac177000621e456f8877153e263403d8034804f000c07b8074802b00141588003002a06b406780f113e61884000887f0ac2292425e89fd1ab1005600a81d68037188400d402386fa265200dc09b03c50056001815f004200540118026802b000c0af803a800b0ac40018179000a03840e18243057a06c4333801504360b543b486c71b2a4514229808308e2299428881db1f4606d200ac179000a06c433382450212038400182bd0486070c158801503b62cdc29281b5028e15842b28064802b09140708003057a01dc03981e0800b05e41588003077e00140148057003600540858b0f009100560bc8003077e00140148057003604cc023816b0d822c3c0e080151329015e00181530379006e00d804782f2000c1df800500520ac4029887910ee2c3c56f8a9f0226016402440298006257c7588176800b0014023832700060efc3608877153e21e459081790562015c06d80df0192033c07880d102da05bc0ab86210f360234014405780060efc19386c110f2220441b887f1ad22b7c64e8057080e256c4aa8f4f12ae2484216870880af0c9c00183bf002a26444cf9137125900560bb813d02a21b0443c8adf10ee2a7c00a404780060efc01080050036009e0018fa909e204ec52683408037000c1df803a800b006c00183bf02f20ac4011800501b6037c06480cf01e2034479d862102ee00042598879011a0c142b48b21008d001600183bf000a101c4ad8f4f00ad0016013862d00060efc35f887910fe2c3c56f8d69242e193c00289911e3a267c820858f08361d9a002c6bf10f22b7c0028057839a163c2b08064800b000c0028f34804f000c4a4893f128a250431082cb096614940b2402380063c2c2b0802301e20002011c4c30042000c7d4839d0a22280468f86190b1e051479a82cb1e9d006e00183a6800b229c6fe40038006009c01182070492015c01380050006006c052807680af000c0138005009b010c0844023804e001400180228037009c002801b0006010a00dc003036204241588003009a076c5458667004e00140e1801b048a038429280230aca11540da8a312261006e03b8027000a000c85e820700360922026c0031516009c002804d00ed009e02b82d90006010c0134057804e01bc001805680df000c013803901c2091428b806f03b6115405580e080df0224054806e8157190468d40a9800609140d880270072038403f821b050a028e03982488113000c01380ab00af096c03b40278562009a019c0b103b5009e00181b1006609cc037808903b62a2c333802701c20cec051851b015219040fb92ff083e015a054c4551516199c0cb40a38006199c070845f0aea1a2432081ec806701bc001808903b606c408480270386038401981b50c822a2c333859701c20294051821b08be15d434481eb0f96212c44d908503ca44c2051c45515160384052821b014615b42b783b500f603fc44440a58c6602fc187852707224d4a019c0030112042401980268147115447a8a8a8113000c08481b1004e2a2c07080a304e6094c04481230441028e00180730211024604483c11a7502269bf84e701de215a037c00300ed00de3208180804f000c158802700ee2a2c0d8866701ce09140e180e1006e06d403781db064e14940448091014608e41148541192a0b1c17f81d306d5028e044824501c2149410d8d83058e1502048c1f50d1101be01b8003056201dc54581b10cce072c026821b192a0bfc00181c301c213c41ce80831eee3e9428887af0a8101360018667048a0384320818103a100de00182b1004e01dc0d882731516199c0e582450386038485e821b192a0c1c01b81db0cce323433380a91bd201ea01bc003036209cc22b8003038603842788f6d010614442a082cf1f1e190489240278562000c0d881cb048a2a2c0e180e1067602940ed8027036a0c9c03b80370436006c82784550146204201bc00301c2070c1228525011200dc54581b10396179402681370182223a026c203040a02a43fa889d102a0e2c2404027853e000c12280e1014a076c2928a8b0362))) (q (q (ReplayFast.packedGroup 6 0x14c012800b002e002401c868908be037400d89e500561afc43f8097149218d4320876c8057002c004868908be006c00b803901ba014c012804f099e00c40158a7b159612cc06b852510ee068454f8a1d01ea0412029c14f00150096029800b802e002402b8131001601fc012400b80f6062c00b804f01ba049c09092d70aca12cc35e81a702e605940d0833d001504c602b8039024e048429284b3026104160638263060607ca02bc0170012024c05480050116015a000c1050001057e9fe800082b30ee40004157a6c200020aac259000105462fc8000829f0a64000414d87ba00020a5c3ed0001051e0aa8000828327a4000413f93a2000209eca03000104ee6b580008273170c000413386320002096d0210001049641780008247205c000411f95a2000208ec54b0001015602a800082372a44000411983ba000208bd4150001044e9b88000821f4eac000410b87860002080d051000103ee77c800081df2e6400040c1a0a6000205fcaf9000102f67628000816f210400040b5958a0002052c27f0001027e1048000813b08d4000409984620002049c20b0001023616f8000810b0b5c000407583360002038c199000101b6149800080cb0a0400040638506000202fc5e9136d015e000809f002e002410580a915da2794288818c804b1904012805e8023017c4478b0f00221afa024c87f1492028406240478002132404f8bd308ae02741cf9302803700040cf801a806329ec18193770c4a24ea015c9410c4a268a001c00310f22b7c8308b1108aa146c5558877153e2c3c4ca8031023a068c015856f076a1f541684031800626344ca85fd08aa068c08e81250ade11fc1fd83b4801b002400082830416308477f80bd001a00c2009c9c715be2c64320846f002501166938000804315d410c401d982a000200bc001002e002405b8001052a0b5c1878b99016a05f46c182bb0d1222cc088809280130004022801d001200841a5815b008e0664548811700c61734000404780ae01140048021017e011c313864b01820122023c047157d015e0108009008a037c13d80d48093007401c944f00e9011e2588045001200840ad834b04aa0074000845d04122cfc03691d50d620932010c0450012011c0008299008a00240108047803a01244f24021808a002401080d3003a03ec4c1864b00ce0004022800901a6007401c86c9002307540084025911e2c3c02780b107c50086024801c8013000400e80450012011c761831b093200843a881a903e2293a010c0210002011412a801d0012011c7618065004900860008045008e002412a8ec300420096000801d001201140238ec30636036c012825500ae1d44038808b044a063c1b482c705d603bc22784b123b20f3202bc001008a002402380a5003a3b0c06d80250072023428b948709620c9c8ec8b3f031e05c2023c04500120404230400980120262008c0470d790026000801d008a09541048b43020200449e180090006000400e8209010a2d0c18d84630d6212c408c818b002200e4085875100e2015a085c07b0261004600083190021015e98482c701dd0046000801d0412062c22e831b010a2d0c01c804f002233dc6f386b1023e12c435e865f10f221fc58c8adf1492015c30780ce820300045b4801c81ff02bc0a4827b02c103ee410862720d103e64a0827d125103de22b84bd1ba500861048ec513a2008400340f381b64bdc13e81588133005c04c40ef868a1af2076c12b04d20582072c0e304d2035200bc0170001036e05d827d01a9034e06f826301c5025604a899a81830b6c4c684b7124d02fe497827b132502be07d899a815b24c413d89948157037c13c80ba815303cc00040a5928e09f4497409b929e09f449b4099808a24941348966811b251413e892c8113184c005407b8a3605d203ad2e71a1901be0008d2716f101ae5af8203184901960a0849880bb148401d4059a5c61afa02bc057137245444db4057800600e408c8e2280a7000404f84d9027d012e0278c8301a101260b48000808f21e456f805e807b2b7c6f7803b800617f2018c35f006100d64d184b71261009e30c8026805b0314064866d03990076004801d131500a6000819902c5009e0008d1f102e13c200ac001073a3ea400a84f080431cc4000401d86fa261200dcc61000100561dc851103dd00460008281097a115c5e182090b960154551804b0a8e00f46ac83ad0131001e29e9010800b2de40004003842e000600180010072001416c801101c20af40038e0d03b5001e00881b1002a001c0c5401580020074002801101c2000c12182d90326190450a8123111d0046000801b019e004400a401b8036005400180050326000400e80390596009c4d1851b1a49006e00d8015019e0004008c0110039006e001800503260084013801b0c5a01cc4a4401b800200740028027003625ca013c001003a51cc00a401b9fbe00560018995000a25a4310819313e62b0443f4005800a010c0004011a2de21fc52480cf02ce04e2002c00100fe0024000807f130a000400e94730002000c03f897a8003000c00080e10386090c545844300022a2c0d882b1000a01dc10781db0cce038400182430386004444788890f8231e454f8d9505fe2fe4139916527ce06d2008c0e100060af4725400780e609ca002c001151604240708003057a) (ReplayFast.packedGroup 6 0x240388003002e0404009810a802f002434480010c320e6c0a080290d4a17840868405003100360008621001900560028001017201c4005840d0006002404984cf02f20c9c292801f0d82021c3b68879058e18f4555809d0ea600a2009c4f5002d00460008005001202dc05c400b800a009c000400583160006001800b01aa001406884b70012000403f80e5009600e2002c0050012000437780931e72048c278400b801200043778011001601fc001927f10f22b7c72582c7000a024c0af815480230024000807f0016000c0ad800900021bbc00280931e72115c0a88123092a0554288802a8017002400e80018006002c06a800101a212dc00880e500921b0a008c00b019e0314000801101be034400180d51c0231f2000c00b018a000c06a80cf0002037c13d801302a605da009c0010016000c06a80df04f6033c00280090026005400d80090047024c1f9808d00ea02740918457005e00fc73483e503fe0c3200dc065021e0fca009c00504a6002c00180d50002037c13d801301890056005802c8003002c0018005001202dc06d80bb018a0354027800101c602844288a490f6e31d443f86bd047e03340d94001800a00242348000802702840d28a948017004c00580050006005400d80ae803f000c00a801b86fa02b200ac255000600240498085016e026476180ef0309004e00580050006004c1a5813302b5004e0058469000a000c00480b71d8600061878000802300240428003061e04ec27a82ba8017002c35f887f1492013c80b400b80221afc43b8a9f10f22b7c0028009009e365c17f801b067602dc0098025002a002c5889061003e192401d4015800a002400886bf10ee2a7c0278d97003602dc43f8a4905fe004c6c0863507e600fc00a401b86fa4dda008c6bf10fe35a443c8adf000a008c23480350022266c320801b006237ba008c00508d2004401ac0030012021405b80a501de061409d40238d7e21fc524804f202e001435f8877153e013c6cb801105fe0002008c6bf10ee2a7c0278d970cc6008c43f8d6910f22b7c725833f1a4500060018009010a02dc05280ef027602d40a68011005e04fc07b8123238e051c22b800101ce27e2018c2c702ad00be01f8075018100ae1638144804b21fc5248003126e0764498401f88aa12dc18840058006001406a801f01a212dc097401f800a030c00f80cf0006035406f827b1fea27c200fc009003a00140158009018a03c400f8597030e00940498b1300a900ae00280030012013c01c80c5005e00ac05d80db00f23eca017c00500720314001804f034a01e435e402b8a6a024c02a859d096204ba012c0050006036c06790a70185007e0028003034a30dc06440178d1202fa009c0090d1204f2002c017000a000c004864100fe3b0c45d887910fe2c646b480130bd2023a009c33b0c8200140018009002e01fc76188bb10f22b7c6f780390026063200bc005009e1904059801700b2063445d812910f221fc43b8b190f1635a454f85e71ede00ec0fe88010036198c653802f247a286a00dc94f0206273200bc00301e6026a009c51f00b9004600180f9035626a2006c003006900160018009000a003401c80110c8201fc0ad927f02f621fc28d8a491346492c4b54011803a0022006c003001a190407f8cbd016500363208009000a0d84001800d0a3634344478b0f0d7a12dc0b0400d867600240028361001a021400180930d1234d4076400d8c821afc0bd88790a5e14b401e40058c820024002800d0006002403f815b0072115c93f817b10f2144428b8b1900be15fc25e811d20ae0d3487b400d81261bbc79c803900da02f408f85e30b420442002c641000a004405940058c82000c004809300aa0014076800d000d0016092830f000a06e40a6401188ae000c5bd84b1002202bc70b80ac802305ec35f851110f204d4246400d82f61afc28888790b3a2c6456f84bd0bd2029a002c085061e016c0a54003800a003400180fd029e022c00b8003001a034c35f8879178a030a006c0030012005c03f80c500c6024c77f82ff001a02ac0de400d802e01141d3400b93460df44d44005800a062a001c00b000600160a780b880070024002800b00de000c0238017002227940bd86bf0a2221e456f8def058e003428d8096801b132404980390d1215d422f800d0042142407485d9080a041c096804101d601d404e4003802202e400284c900c2002400b8005001618f4037800d018e011c00889e50026051435f887f0f6a006c3278003059a08143bd801f004a2d7c4a740258d7e21dc54f804f0111000e00b80031335006e4c68941059a193c0354013802e27940028597018e146c28f852102861be44b58941081a4ae40fc8883066a1dcc3d6807c8023053c005400d812600e434480e9001a14dc29d810100ea0572006c45f0aea1a242648093004214242ec85d5020e0ffc080812d008203ac03a811903cd002e0058057001a022c00280670316005c093812b0a360042006c00d0009002e00b80050116093c01c818b0256002c008c17b04c6052404a400b800a093c01c812b00ae049c0c5801701d215d400486890992024c0278511004217541ff81012142032c95c887910fe21dc5248a9f070209940094005802e013c0128053001600144f2809700a2005c20e86410021001602980048017)) (q (ReplayFast.packedGroup 4 0x2c6bd888f18f2036200ac003000209140d88a8b0cce0ac400980070266002c0c081df00ed004e000804c801b027c0388133029e03ea003c00d000d0046000800317ca0912007c0010085001e000800303622a2c33381090562003c003821b002209cc04840118002000c32080730065001e0018001001e001c0d88a8b0cce042415886410022076c28d906125fe223c17f8c79016a4a7c09c83788023029404f84d1017a2c4c09f400f8002001c0d8810904a613142ba845f0226002c0088071029e01b407d800e802300040018a8b0cce09cc6f5884b00ee1a240f5400b8c82000a003c003000206c454586670562091401b8001048a06c454582b1000e000c00086670c8201dc04286890015001e000800302120e741588073000e3e9427881590a2218f41bc8d0f1095003600e800480170004001809303b614945e492fe80131314032880f18a21aba002c00100ed000e07080018002004400180b90001000e0058039000a00040018009012602dc0388013081a003422a851b002a223c03f8b1102b60b1c62980830139004e03980048017000400580118c42033a005c0050002002c00880b9081a0034009851b044200560018815161e28dca2c80830235004e0058005000202e4038800300121a2400a80130a6e04040af810a8027) (q (ReplayFast.packedGroup 3 0x9143448020800b000400280a30006000432080090436001c0408242800b0004001800905b20674084864b007200cc0018001033a192c00382430012086c0d8866109f6092408480050dde024c22b834d0152002c25e857f1586047487b8069022e0452005c0010362042401c8011033900260078001000e090c0d882b11516199c006801303b6002c03b8009049247fc42f885d15be2a7c13980030002001c0d886671b2a04dc121841f0e69004e000800d0026001c0398253004601da006c001000606c454586670562004c04f8245002a076c292801704e601940ab800d058e4744126401780060004545824503b6) (ReplayFast.packedGroup 1 0x1000600140ed800905b2190400380b10071001e001800103621984320800503b6002416c800715160b5497f929500ee1444292851b07a2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465809 : (runProg 6 (evenMask 217) (s2465809,get4 s2465809 0) p2465809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h53 h56 h58 h64 h100 h107 h115 h120 h122 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465809 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1200,(R u70 Z1938 70),Z2586⟩,⟨⟨Z417,Z3863,Z417,Z417⟩,Z1403,(R Z2143 u58 58),(R u56 Z2862 56)⟩,⟨⟨Z584,Z3994,Z584,Z584⟩,Z1540,Z2317,(R Z3182 u64 64)⟩,⟨⟨Z775,(R Z4082 u29 29),Z775,Z775⟩,(R u65 Z1685 65),(R u107 Z2415 107),Z3375⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z3735,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,(R (R (R Z1294 u18 18) u25 25) u58 58),(R u7 Z1973 7),(R u56 Z2652 56)⟩,⟨⟨Z466,Z3885,Z466,Z466⟩,Z1419,(R u107 Z2209 107),(R u121 Z2940 121)⟩,⟨⟨(R u6 Z647 6),Z4016,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1571,Z2339,(R Z3210 u122 122)⟩,⟨⟨(R Z895 u81 81),Z4116,(R Z895 u81 81),(R Z895 u81 81)⟩,Z1744,Z2442,Z3436⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3778,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1347 u19 19),Z2011,(R u56 (R u53 Z2755 53) 56)⟩,⟨⟨(R u107 Z516 107),Z3934,(R u107 Z516 107),(R u107 Z516 107)⟩,(R Z1478 u85 85),(R u107 Z2252 107),(R (R Z3075 u58 58) u64 64)⟩,⟨⟨Z686,Z4037,Z686,Z686⟩,Z1590,Z2362,(R Z3260 u123 123)⟩,⟨⟨Z986,(R Z4147 u115 115),Z986,Z986⟩,(R u100 Z1839 100),Z2467,Z3566⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3828,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1381,(R u121 (R u107 Z2104 107) 121),(R u56 (R u53 Z2807 53) 56)⟩,⟨⟨Z559,Z3974,Z559,Z559⟩,Z1513,Z2268,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u71 Z729 71),Z4060,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1628,Z2382,(R Z3314 u120 120)⟩,⟨(R u70 Z1100 70),(R Z1900 u69 69),(R u121 Z2522 121),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1246 121),(R u70 Z1946 70),(R Z2592 u122 122)⟩,⟨⟨Z437,Z3873,Z437,Z437⟩,Z1407,Z2158,(R u56 Z2878 56)⟩,⟨⟨Z619,Z4000,Z619,Z619⟩,(R (R Z1555 u23 23) u29 29),Z2325,Z3187⟩,⟨⟨Z784,(R Z4088 u29 29),Z784,Z784⟩,(R (R (R Z1715 u2 2) u33 33) u36 36),(R u107 Z2420 107),Z3382⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3749,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1309,(R u7 Z1978 7),(R u56 Z2660 56)⟩,⟨⟨Z472,Z3902,Z472,Z472⟩,Z1423,(R (R u107 Z2219 107) u123 123),(R u121 Z2944 121)⟩,⟨⟨(R u6 Z653 6),Z4021,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1576,Z2343,(R Z3232 u64 64)⟩,⟨⟨(R (R Z947 u81 81) u115 115),Z4122,(R (R Z947 u81 81) u115 115),(R (R Z947 u81 81) u115 115)⟩,(R u107 (R u100 Z1774 100) 107),Z2450,Z3443⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3784,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1365,(R u100 Z2038 100),(R u53 Z2761 53)⟩,⟨⟨Z528,Z3942,Z528,Z528⟩,Z1493,(R u107 Z2256 107),Z3096⟩,⟨⟨(R u7 Z700 7),(R Z4042 u115 115),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1612 u64 64),Z2367,Z3293⟩,⟨⟨Z993,(R Z4155 u115 115),Z993,Z993⟩,(R u100 Z1848 100),Z2471,Z3572⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3832,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1385,Z2117,(R u56 Z2812 56)⟩,⟨⟨Z564,Z3980,Z564,Z564⟩,Z1518,Z2278,(R u121 Z3137 121)⟩,⟨⟨Z745,Z4064,Z745,Z745⟩,Z1635,Z2390,Z3328⟩,⟨(R u71 Z1142 71),(R (R Z1904 u69 69) u117 117),(R (R (R Z2563 u18 18) u49 49) u58 58),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3707,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u121 Z1258 121),(R u70 Z1951 70),(R (R Z2617 u19 19) u49 49)⟩,⟨⟨Z448,Z3877,Z448,Z448⟩,Z1411,(R Z2166 u122 122),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z628 u69 69),(R Z4004 u115 115),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1562,Z2329,Z3199⟩,⟨⟨Z790,Z4094,Z790,Z790⟩,(R u100 Z1722 100),(R u107 Z2425 107),Z3388⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3758,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1318 u122 122),(R u71 Z1994 71),Z2688⟩,⟨⟨(R (R (R Z496 u3 3) u9 9) u43 43),Z3910,(R (R (R Z496 u3 3) u9 9) u43 43),(R (R (R Z496 u3 3) u9 9) u43 43)⟩,Z1427,Z2223,(R u57 Z3003 57)⟩,⟨⟨(R u70 Z668 70),(R Z4026 u115 115),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1582,Z2351,(R Z3236 u64 64)⟩,⟨⟨(R (R Z973 u18 18) u19 19),Z4137,(R (R Z973 u18 18) u19 19),(R (R Z973 u18 18) u19 19)⟩,(R u100 Z1828 100),(R Z2459 u64 64),Z3509⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3792,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1373 u123 123),(R Z2061 u120 120),Z2796⟩,⟨⟨Z545,Z3950,Z545,Z545⟩,(R (R Z1502 u22 22) u29 29),(R u100 Z2260 100),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u7 Z706 7),Z4048,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1619,Z2372,Z3300⟩,⟨⟨Z999,Z4166,Z999,Z999⟩,Z1852,Z2476,Z3579⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3839,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1389,Z2124,(R u53 Z2820 53)⟩,⟨⟨Z569,Z3984,Z569,Z569⟩,Z1523,Z2299,(R u121 Z3150 121)⟩,⟨⟨Z752,Z4070,Z752,Z752⟩,Z1639,(R Z2404 u43 43),Z3337⟩,⟨(R u71 Z1155 71),(R u6 Z1915 6),Z2570,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3713,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1290 u18 18) u25 25),(R u7 Z1965 7),Z2647⟩,⟨⟨Z457,Z3881,Z457,Z457⟩,Z1415,(R u107 Z2198 107),(R u57 Z2921 57)⟩,⟨⟨(R u6 Z635 6),Z4012,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1566,Z2334,(R Z3206 u122 122)⟩,⟨⟨Z886,Z4100,Z886,Z886⟩,(R u100 Z1730 100),Z2436,Z3425⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3763,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1322,(R u71 Z2002 71),(R u53 Z2703 53)⟩,⟨⟨Z506,Z3922,Z506,Z506⟩,Z1466,Z2242,Z3052⟩,⟨⟨(R u70 Z676 70),Z4032,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1586,Z2358,Z3246⟩,⟨⟨Z978,(R Z4141 u115 115),Z978,Z978⟩,(R u100 Z1833 100),Z2463,Z3546⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3806,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1377,(R u121 Z2096 121),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z554,Z3962,Z554,Z554⟩,Z1509,(R u100 Z2264 100),Z3105⟩,⟨⟨(R u71 Z721 71),Z4054,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1623,Z2378,Z3309⟩,⟨Z1003,Z1879,Z2484,Z3606⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3859,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1393,(R Z2138 u58 58),(R (R (R Z2855 u115 115) u117 117) u120 120)⟩,⟨⟨Z577,(R Z3988 u29 29),Z577,Z577⟩,Z1531,Z2306,Z3178⟩,⟨⟨Z761,Z4076,Z761,Z761⟩,(R u65 Z1676 65),Z2411,Z3352⟩,⟨(R u56 Z1181 56),(R u6 Z1923 6),Z2577,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1212 u120 120),(R u70 Z1940 70),(R Z2588 u122 122)⟩,⟨⟨Z421,Z3864,Z421,Z421⟩,Z1404,Z2145,(R u56 Z2869 56)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z3997,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1541,Z2318,(R Z3183 u58 58)⟩,⟨⟨Z777,(R Z4083 u29 29),Z777,Z777⟩,Z1687,Z2416,Z3376⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3737,(R u100 Z187 100),(R u100 Z187 100)⟩,(R (R Z1295 u18 18) u58 58),(R u7 Z1974 7),(R u56 Z2654 56)⟩,⟨⟨Z468,Z3886,Z468,Z468⟩,Z1420,(R u107 Z2214 107),(R u121 Z2941 121)⟩,⟨⟨(R u6 Z648 6),Z4017,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1572,Z2340,Z3211⟩,⟨⟨(R Z896 u81 81),(R Z4117 u115 115),(R Z896 u81 81),(R Z896 u81 81)⟩,Z1746,Z2444,Z3437⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3780,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1351,(R u56 Z2019 56),(R u56 (R u53 Z2756 53) 56)⟩,⟨⟨(R u107 Z519 107),Z3936,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1479 u85 85),(R u107 Z2253 107),(R Z3076 u58 58)⟩,⟨⟨(R u7 Z688 7),Z4039,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1595,Z2363,(R Z3262 u123 123)⟩,⟨⟨Z990,Z4150,Z990,Z990⟩,(R u100 Z1841 100),Z2468,Z3568⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3829,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1382,(R u121 (R u107 Z2106 107) 121),(R u56 (R u53 Z2808 53) 56)⟩,⟨⟨Z560,Z3976,Z560,Z560⟩,Z1514,(R u100 Z2269 100),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z730 71),Z4061,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1629,Z2384,(R Z3315 u120 120)⟩,⟨(R u70 Z1102 70),(R (R Z1901 u69 69) u117 117),(R (R (R Z2537 u81 81) u115 115) u117 117),Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3690,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u121 Z1249 121),(R u70 Z1947 70),(R Z2593 u122 122)⟩,⟨⟨Z440,Z3874,Z440,Z440⟩,Z1408,Z2161,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z622,Z4001,Z622,Z622⟩,(R (R Z1558 u23 23) u29 29),Z2326,Z3192⟩,⟨⟨Z786,(R Z4089 u29 29),Z786,Z786⟩,(R (R (R Z1716 u2 2) u33 33) u36 36),(R u107 Z2421 107),Z3384⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3754,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1312,(R u71 Z1988 71),Z2662⟩,⟨⟨Z473,Z3904,Z473,Z473⟩,Z1424,(R (R u107 Z2220 107) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u70 Z661 70),Z4023,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1578,Z2345,(R Z3233 u64 64)⟩,⟨⟨(R (R Z948 u81 81) u115 115),Z4132,(R (R Z948 u81 81) u115 115),(R (R Z948 u81 81) u115 115)⟩,(R u107 (R u100 Z1777 100) 107),Z2453,Z3470⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3786,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1370 u123 123),Z2039,(R u56 Z2764 56)⟩,⟨⟨Z529,Z3944,Z529,Z529⟩,Z1494,(R u107 (R u100 Z2257 100) 107),Z3097⟩,⟨⟨(R u7 Z701 7),Z4045,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1613 u64 64),Z2368,Z3294⟩,⟨⟨Z995,(R Z4156 u115 115),Z995,Z995⟩,(R u100 Z1849 100),Z2473,Z3574⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3833,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1386,Z2119,(R u56 Z2814 56)⟩,⟨⟨Z565,Z3981,Z565,Z565⟩,Z1519,Z2281,(R u121 Z3138 121)⟩,⟨⟨Z746,Z4066,Z746,Z746⟩,Z1636,Z2392,Z3331⟩,⟨(R u71 Z1144 71),Z1905,(R (R Z2564 u18 18) u49 49),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3708,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u121 Z1261 121),Z1952,(R (R Z2618 u19 19) u49 49)⟩,⟨⟨Z450,Z3878,Z450,Z450⟩,Z1412,(R Z2167 u122 122),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R Z630 u69 69),Z4009,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1563,Z2330,Z3200⟩,⟨⟨Z791,Z4095,Z791,Z791⟩,Z1724,(R u107 Z2427 107),Z3390⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3759,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1319 u122 122),(R u71 Z1997 71),(R u100 Z2689 100)⟩,⟨⟨(R (R (R Z500 u3 3) u9 9) u43 43),(R Z3912 u29 29),(R (R (R Z500 u3 3) u9 9) u43 43),(R (R (R Z500 u3 3) u9 9) u43 43)⟩,Z1455,Z2235,(R u57 Z3010 57)⟩,⟨⟨(R u70 Z670 70),Z4029,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1583,Z2353,Z3237⟩,⟨⟨(R (R Z975 u18 18) u19 19),Z4138,(R (R Z975 u18 18) u19 19),(R (R Z975 u18 18) u19 19)⟩,(R u100 Z1829 100),(R Z2460 u64 64),Z3510⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3801,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1374 u123 123),Z2064,Z2797⟩,⟨⟨Z550,(R Z3952 u29 29),Z550,Z550⟩,(R (R Z1505 u22 22) u29 29),Z2261,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z714 71),(R Z4049 u29 29),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1620,Z2374,Z3302⟩,⟨⟨Z1000,Z4167,Z1000,Z1000⟩,(R u53 Z1860 53),Z2480,Z3598⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3840,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1390,Z2126,Z2823⟩,⟨⟨Z574,Z3985,Z574,Z574⟩,Z1525,Z2301,(R Z3155 u117 117)⟩,⟨⟨Z755,(R Z4071 u115 115),Z755,Z755⟩,(R u65 Z1670 65),(R Z2408 u43 43),Z3339⟩,⟨(R u71 Z1156 71),(R u6 Z1918 6),Z2571,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3715,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R Z1291 u18 18) u25 25) u58 58),(R u7 Z1967 7),(R u56 Z2648 56)⟩,⟨⟨Z459,Z3882,Z459,Z459⟩,Z1416,(R u107 Z2203 107),(R u57 Z2924 57)⟩,⟨⟨(R u6 Z638 6),Z4013,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1567,Z2335,(R Z3207 u122 122)⟩,⟨⟨Z889,Z4101,Z889,Z889⟩,(R u100 Z1731 100),Z2437,Z3432⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3764,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1344 u19 19) u25 25),(R u71 Z2003 71),(R u53 (R Z2721 u49 49) 53)⟩,⟨⟨(R u107 Z507 107),Z3924,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1475 u85 85),(R (R Z2245 u36 36) u43 43),Z3072⟩,⟨⟨(R u70 Z677 70),Z4033,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1587,Z2359,Z3247⟩,⟨⟨Z980,Z4144,Z980,Z980⟩,(R u100 Z1834 100),Z2464,Z3550⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3823,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1378,(R u121 Z2098 121),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z555,Z3964,Z555,Z555⟩,Z1510,Z2265,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z723 71),Z4055,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1625,Z2379,(R Z3311 u120 120)⟩,⟨(R u70 Z1095 70),Z1880,Z2485,Z3608⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3860,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1394,(R Z2140 u58 58),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z578,Z3989,Z578,Z578⟩,Z1532,Z2307,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z763,(R Z4077 u29 29),Z763,Z763⟩,(R u65 Z1679 65),Z2412,Z3353⟩,⟨(R (R Z1184 u22 22) u23 23),(R u6 Z1924 6),Z2579,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1213 u120 120),(R u70 Z1941 70),(R Z2589 u122 122)⟩,⟨⟨Z433,Z3866,Z433,Z433⟩,Z1405,Z2154,(R u56 Z2871 56)⟩,⟨⟨Z612,Z3998,Z612,Z612⟩,Z1544,Z2323,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z778,(R (R Z4084 u29 29) u115 115),Z778,Z778⟩,Z1693,Z2418,Z3378⟩⟩,⟨⟨⟨Z188,Z3739,Z188,Z188⟩,Z1296,(R u7 Z1976 7),Z2656⟩,⟨⟨Z469,Z3898,Z469,Z469⟩,Z1421,(R (R u107 Z2217 107) u123 123),(R u121 Z2942 121)⟩,⟨⟨(R u6 Z650 6),(R Z4018 u29 29),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1573,Z2341,Z3225⟩,⟨⟨Z929,Z4120,Z929,Z929⟩,(R (R (R (R Z1768 u3 3) u33 33) u36 36) u43 43),Z2446,Z3439⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3782,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1354,(R u56 Z2025 56),(R u53 Z2758 53)⟩,⟨⟨Z521,Z3938,Z521,Z521⟩,(R Z1480 u85 85),(R u107 (R u100 Z2254 100) 107),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4040,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1609 u64 64),Z2365,(R Z3263 u123 123)⟩,⟨⟨Z991,Z4151,Z991,Z991⟩,(R u100 Z1846 100),Z2469,Z3569⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3830,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1383,(R u121 Z2107 121),(R u56 (R u53 Z2809 53) 56)⟩,⟨⟨Z562,Z3978,Z562,Z562⟩,Z1516,Z2276,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u71 Z732 71),Z4062,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1632,Z2385,(R Z3316 u120 120)⟩,⟨(R u70 Z1103 70),(R (R Z1902 u69 69) u117 117),Z2541,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3691,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u121 Z1252 121),(R u70 Z1949 70),(R Z2615 u49 49)⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z3875,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,Z1409,(R Z2164 u122 122),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z625,Z4002,Z625,Z625⟩,(R (R Z1560 u23 23) u29 29),Z2327,Z3194⟩,⟨⟨Z787,Z4091,Z787,Z787⟩,(R u100 Z1720 100),Z2422,Z3385⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3756,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,Z1316,(R u71 Z1991 71),(R u56 Z2665 56)⟩,⟨⟨Z474,Z3906,Z474,Z474⟩,Z1425,(R (R u107 Z2221 107) u123 123),(R u57 Z3000 57)⟩,⟨⟨(R u70 Z664 70),Z4024,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1579,Z2346,(R Z3234 u64 64)⟩,⟨⟨(R (R Z950 u81 81) u115 115),Z4133,(R (R Z950 u81 81) u115 115),(R (R Z950 u81 81) u115 115)⟩,(R u107 Z1783 107),(R Z2456 u64 64),Z3472⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3787,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1371 u123 123),(R u100 Z2042 100),(R u56 Z2765 56)⟩,⟨⟨Z536,Z3946,Z536,Z536⟩,Z1497,(R u107 (R u100 Z2258 100) 107),Z3098⟩,⟨⟨(R u7 Z703 7),Z4046,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1614,Z2369,Z3296⟩,⟨⟨Z997,(R Z4157 u115 115),Z997,Z997⟩,(R u100 Z1850 100),Z2474,Z3575⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3835,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1387,Z2121,(R u53 Z2817 53)⟩,⟨⟨Z566,Z3982,Z566,Z566⟩,Z1520,Z2287,(R u121 Z3143 121)⟩,⟨⟨Z749,Z4068,Z749,Z749⟩,Z1637,Z2396,Z3333⟩,⟨(R u71 Z1146 71),(R u6 Z1912 6),(R (R (R Z2565 u18 18) u49 49) u58 58),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3710,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1263 u81 81),Z1958,(R Z2619 u19 19)⟩,⟨⟨Z451,Z3879,Z451,Z451⟩,Z1413,(R Z2168 u122 122),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R Z632 u69 69),Z4010,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1564,Z2331,Z3204⟩,⟨⟨Z882,(R Z4096 u115 115),Z882,Z882⟩,Z1725,Z2432,Z3415⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3760,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1320 u122 122),(R u71 Z1999 71),(R u100 Z2693 100)⟩,⟨⟨Z503,Z3914,Z503,Z503⟩,Z1457,Z2236,(R u57 Z3012 57)⟩,⟨⟨(R u70 Z673 70),Z4030,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1584,Z2356,Z3240⟩,⟨⟨(R Z976 u19 19),Z4139,(R Z976 u19 19),(R Z976 u19 19)⟩,(R u100 Z1831 100),(R Z2461 u64 64),Z3512⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3803,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1375,(R u57 Z2070 57),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z552,Z3954,Z552,Z552⟩,(R (R Z1506 u22 22) u29 29),Z2262,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z717 71),Z4050,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1621,Z2376,Z3303⟩,⟨Z1001,(R u53 Z1866 53),Z2482,Z3599⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3854,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1391,Z2130,(R (R (R Z2853 u115 115) u117 117) u120 120)⟩,⟨⟨Z575,Z3986,Z575,Z575⟩,Z1526,Z2303,Z3158⟩,⟨⟨Z758,Z4074,Z758,Z758⟩,(R u65 Z1673 65),(R u107 Z2409 107),Z3341⟩,⟨(R Z1158 u85 85),(R u6 Z1920 6),Z2573,Z3635⟩⟩⟩,⟨⟨⟨⟨Z141,Z3732,Z141,Z141⟩,(R (R Z1292 u25 25) u58 58),(R u7 Z1968 7),Z2649⟩,⟨⟨Z460,Z3883,Z460,Z460⟩,Z1417,(R u107 Z2205 107),(R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58)⟩,⟨⟨(R u6 Z641 6),Z4014,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1569,Z2336,Z3208⟩,⟨⟨(R Z892 u81 81),Z4114,(R Z892 u81 81),(R Z892 u81 81)⟩,(R u100 Z1733 100),Z2439,Z3433⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3775,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1345 u25 25),(R u71 Z2004 71),Z2753⟩,⟨⟨(R u107 Z510 107),Z3926,(R u107 Z510 107),(R u107 Z510 107)⟩,(R Z1476 u85 85),(R u107 Z2250 107),(R (R Z3073 u58 58) u64 64)⟩,⟨⟨(R u70 Z679 70),(R Z4034 u29 29),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1588,Z2360,(R Z3258 u123 123)⟩,⟨⟨Z981,Z4145,Z981,Z981⟩,(R u100 Z1835 100),Z2465,Z3563⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3826,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1379,(R u121 Z2100 121),(R Z2804 u117 117)⟩,⟨⟨Z556,Z3966,Z556,Z556⟩,Z1511,(R u100 Z2266 100),(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u71 Z726 71),Z4056,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1626,Z2380,(R Z3312 u120 120)⟩,⟨(R u70 Z1097 70),Z1883,Z2486,Z3610⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3861,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1395,(R Z2141 u58 58),(R (R Z2857 u115 115) u120 120)⟩,⟨⟨Z579,Z3990,Z579,Z579⟩,Z1533,Z2309,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z771,(R Z4079 u29 29),Z771,Z771⟩,(R u65 Z1682 65),(R u107 Z2413 107),Z3372⟩,⟨Z1191,(R u6 Z1925 6),Z2580,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3670,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1214 u120 120),(R u70 Z1944 70),(R Z2591 u122 122)⟩,⟨⟨Z434,Z3868,Z434,Z434⟩,Z1406,Z2156,(R u56 Z2872 56)⟩,⟨⟨Z616,Z3999,Z616,Z616⟩,Z1553,Z2324,Z3186⟩,⟨⟨Z781,(R Z4087 u29 29),Z781,Z781⟩,Z1710,(R u107 Z2419 107),Z3380⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3746,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1307,(R u7 Z1977 7),(R u56 Z2658 56)⟩,⟨⟨Z471,Z3901,Z471,Z471⟩,Z1422,(R u107 Z2218 107),(R u121 Z2943 121)⟩,⟨⟨(R u6 Z651 6),Z4019,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1575,Z2342,Z3231⟩,⟨⟨(R Z945 u81 81),Z4121,(R Z945 u81 81),(R Z945 u81 81)⟩,(R u100 Z1773 100),Z2448,Z3441⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3783,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1360,(R Z2033 u36 36),(R u53 Z2759 53)⟩,⟨⟨Z527,Z3941,Z527,Z527⟩,Z1481,(R u107 Z2255 107),Z3095⟩,⟨⟨(R u7 Z695 7),Z4041,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1610 u64 64),Z2366,Z3291⟩,⟨⟨Z992,Z4152,Z992,Z992⟩,(R u100 Z1847 100),Z2470,Z3570⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3831,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1384,(R u121 Z2109 121),(R u56 Z2811 56)⟩,⟨⟨Z563,Z3979,Z563,Z563⟩,Z1517,Z2277,(R u121 Z3132 121)⟩,⟨⟨Z739,(R Z4063 u29 29),Z739,Z739⟩,Z1634,Z2386,Z3320⟩,⟨(R Z1105 u85 85),(R (R Z1903 u69 69) u117 117),(R (R Z2562 u49 49) u58 58),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3696,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u121 Z1255 121),(R u70 Z1950 70),(R (R Z2616 u19 19) u49 49)⟩,⟨⟨(R (R Z446 u2 2) u9 9),Z3876,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,Z1410,Z2165,(R u56 Z2882 56)⟩,⟨⟨(R Z627 u69 69),(R Z4003 u115 115),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1561,Z2328,Z3198⟩,⟨⟨Z789,Z4093,Z789,Z789⟩,(R u100 Z1721 100),Z2424,Z3386⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3757,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1317 u122 122),(R u71 Z1993 71),(R u100 Z2687 100)⟩,⟨⟨Z480,Z3908,Z480,Z480⟩,Z1426,(R (R u107 Z2222 107) u123 123),(R u57 Z3001 57)⟩,⟨⟨(R u70 Z667 70),Z4025,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1581,Z2348,(R Z3235 u64 64)⟩,⟨⟨Z951,(R Z4134 u115 115),Z951,Z951⟩,(R u100 Z1826 100),(R Z2458 u64 64),Z3508⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3789,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1372 u123 123),(R u100 Z2048 100),(R u56 Z2767 56)⟩,⟨⟨Z542,Z3948,Z542,Z542⟩,Z1500,(R u107 Z2259 107),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u7 Z704 7),Z4047,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1617,Z2371,Z3297⟩,⟨⟨Z998,Z4165,Z998,Z998⟩,(R u100 Z1851 100),Z2475,Z3577⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3837,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1388,Z2122,(R u53 Z2818 53)⟩,⟨⟨Z567,Z3983,Z567,Z567⟩,Z1522,Z2297,(R u121 Z3144 121)⟩,⟨⟨Z751,Z4069,Z751,Z751⟩,Z1638,Z2398,Z3335⟩,⟨(R u71 Z1153 71),(R u6 Z1914 6),Z2568,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3712,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1269,(R u7 Z1962 7),(R (R Z2620 u19 19) u49 49)⟩,⟨⟨Z454,Z3880,Z454,Z454⟩,Z1414,(R Z2169 u122 122),(R u57 Z2919 57)⟩,⟨⟨Z633,Z4011,Z633,Z633⟩,Z1565,Z2332,(R Z3205 u122 122)⟩,⟨⟨Z884,Z4099,Z884,Z884⟩,Z1727,Z2435,Z3422⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3762,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1321 u122 122),(R u71 Z2000 71),(R (R Z2695 u115 115) u120 120)⟩,⟨⟨(R u107 Z504 107),Z3918,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1460,Z2239,(R u57 Z3014 57)⟩,⟨⟨(R u70 Z674 70),Z4031,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1585,Z2357,Z3241⟩,⟨⟨(R Z977 u18 18),Z4140,(R Z977 u18 18),(R Z977 u18 18)⟩,(R u100 Z1832 100),Z2462,Z3515⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3805,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1376,(R u121 (R u107 Z2093 107) 121),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z553,Z3958,Z553,Z553⟩,Z1508,(R u100 Z2263 100),(R Z3103 u123 123)⟩,⟨⟨(R u71 Z720 71),Z4052,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1622,Z2377,Z3306⟩,⟨Z1002,(R (R Z1874 u5 5) u33 33),Z2483,Z3602⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3858,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1392,Z2132,(R (R (R Z2854 u115 115) u117 117) u120 120)⟩,⟨⟨Z576,(R Z3987 u29 29),Z576,Z576⟩,Z1528,Z2305,Z3168⟩,⟨⟨Z760,Z4075,Z760,Z760⟩,(R u65 Z1675 65),Z2410,Z3351⟩,⟨Z1163,(R u6 Z1921 6),Z2574,Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z3733,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,(R (R (R Z1293 u18 18) u25 25) u58 58),(R u7 Z1971 7),Z2651⟩,⟨⟨Z463,Z3884,Z463,Z463⟩,Z1418,(R u107 Z2207 107),(R u121 Z2939 121)⟩,⟨⟨(R u6 Z644 6),Z4015,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1570,Z2337,(R Z3209 u122 122)⟩,⟨⟨(R Z894 u81 81),Z4115,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1736,Z2440,Z3434⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3776,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1346 u19 19) u25 25),Z2005,(R u56 (R u53 Z2754 53) 56)⟩,⟨⟨(R u107 Z513 107),(R Z3928 u115 115),(R u107 Z513 107),(R u107 Z513 107)⟩,Z1477,(R u107 (R u100 Z2251 100) 107),(R (R Z3074 u58 58) u64 64)⟩,⟨⟨Z682,Z4035,Z682,Z682⟩,Z1589,Z2361,(R Z3259 u123 123)⟩,⟨⟨Z985,Z4146,Z985,Z985⟩,(R u100 Z1837 100),Z2466,Z3564⟩⟩,⟨⟨⟨Z315,Z3827,Z315,Z315⟩,Z1380,(R u121 (R u107 Z2102 107) 121),Z2806⟩,⟨⟨Z558,(R Z3968 u115 115),Z558,Z558⟩,Z1512,(R u100 Z2267 100),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z727 71),(R Z4057 u115 115),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1627,Z2381,Z3313⟩,⟨(R u70 Z1099 70),Z1889,Z2487,Z3611⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3862,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1402,(R Z2142 u58 58),(R u56 Z2860 56)⟩,⟨⟨Z580,Z3993,Z580,Z580⟩,Z1534,Z2311,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z772,(R Z4081 u29 29),Z772,Z772⟩,(R u65 Z1684 65),(R u107 Z2414 107),Z3373⟩,⟨Z1194,(R u70 Z1935 70),Z2583,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465809 ok2465809)
