import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2268766 : Store4 := (node (node (node (node (node (lf 17314365458) (lf 4362592303) (lf 140202699579599) (lf 3490073)) (node (lf 4093911069) (lf 1468220762757857351) (lf 15638257833) (lf 3408231)) (node (lf 127005338443943) (lf 6376005711) (lf 69826438291535) (lf 138549740404776)) (node (lf 16040452263) (lf 119311307448473) (lf 208915598639164) (lf 139654889193596))) (node (node (lf 1695903) (lf 35738356260921) (lf 6778806307) (lf 3178813)) (node (lf 2214846487) (lf 119311039013063) (lf 61030211084387) (lf 3424627)) (node (lf 8560081976655523119240) (lf 8781650092566125297862) (lf 140203773485231) (lf 119859653066816)) (node (lf 864788446912544936) (lf 122060556427466) (lf 141304358756543) (lf 864788446912544936))) (node (node (lf 10256777031044749778962) (lf 141300197695649) (lf 127558718357668) (lf 3195211)) (node (lf 8191210140627843104918) (lf 1486246156383649867) (lf 129758144315562) (lf 3473789)) (node (lf 7315267629) (lf 51132995625029) (lf 15906513073) (lf 125358553464916)) (node (lf 106115288604825) (lf 68725718556749) (lf 1157564759124410560) (lf 106115288604825))) (node (node (lf 119309428007061) (lf 1459212463857270853) (lf 66527500755045) (lf 3359067)) (node (lf 2886000675) (lf 7315529805) (lf 130307900350637) (lf 125354526933016)) (node (lf 3288719399) (lf 1540282755446358038) (lf 206716307046456) (lf 138553095848026)) (node (lf 1400987) (lf 6376087631) (lf 3178765) (lf 1400987)))) (node (node (node (lf 110512261243017) (lf 69823350956063) (lf 1144036915530088606) (lf 3277089)) (node (lf 10805813403) (lf 127007486189767) (lf 16712016101) (lf 3539303)) (node (lf 1384489) (lf 6375989319) (lf 16040943847) (lf 1736788)) (node (lf 35737416622121) (lf 977398781112287384) (lf 140754468831452) (lf 35737416622121))) (node (node (lf 1220629) (lf 35738356162593) (lf 1876069) (lf 3522881)) (node (lf 4228112407) (lf 119311039013061) (lf 13355938164705535475786) (lf 3408249)) (node (lf 1400875) (lf 1513254010252525640) (lf 16040960233) (lf 136352327729216)) (node (lf 170428463513622) (lf 1810525) (lf 1153061708313116862) (lf 170428463513622))) (node (node (lf 14362591383) (lf 9445602264933595480224) (lf 13208364209916567371846) (lf 3244369)) (node (lf 4362346525) (lf 14698537163) (lf 59930565189709) (lf 3383707)) (node (lf 11879686315) (lf 121510599237829) (lf 17248690353) (lf 138552693194836)) (node (lf 105565532782744) (lf 121510733455517) (lf 3219847) (lf 105565532782744))) (node (node (lf 7969822190145161560200) (lf 15369576645) (lf 66527500754985) (lf 3318163)) (node (lf 1315075283132653602) (lf 14027432139) (lf 15906676941) (lf 138548666662936)) (node (lf 7449468971) (lf 122609976533143) (lf 141303956054201) (lf 136354743648356)) (node (lf 68723839311901) (lf 6376054815) (lf 3293453) (lf 68723839311901)))) (node (node (node (lf 630813) (lf 12953575583) (lf 193520355475536) (lf 3195179)) (node (lf 10805813397) (lf 15503909063) (lf 136904835899561) (lf 3195245)) (node (lf 92919941079177) (lf 14027448519) (lf 17114718439) (lf 1884262)) (node (lf 11879702701) (lf 12765570287955625001034) (lf 1153060608667254972) (lf 11879702701))) (node (node (lf 10470228117) (lf 11806208975238779502624) (lf 13134568226422340206628) (lf 3227973)) (node (lf 12819112095) (lf 128106595131529) (lf 13355938164155175485482) (lf 3506553)) (node (lf 15772016811) (lf 114912791199944) (lf 17248936169) (lf 125357748158536)) (node (lf 4362543145) (lf 51133398294557) (lf 17249067261) (lf 4362543145))) (node (node (lf 10330428896601853558792) (lf 1663173) (lf 128108608413863) (lf 3424597)) (node (lf 106113677910173) (lf 1053962173398221003) (lf 68726792429645) (lf 3506559)) (node (lf 12685025453) (lf 120960776315076) (lf 1153052362329948336) (lf 126458199326806)) (node (lf 1564861) (lf 139103053717661) (lf 3350935) (lf 1564861))) (node (node (lf 120407194837147) (lf 117111747322053) (lf 57731139051561) (lf 3490145)) (node (lf 15302230181) (lf 14832771277) (lf 139104127590605) (lf 109962437656616)) (node (lf 11879702699) (lf 122060220711062) (lf 140754200232120) (lf 136354877866086)) (node (lf 12953559197) (lf 69825364451407) (lf 3244303) (lf 12953559197)))) (node (node (node (lf 1679533) (lf 17114325167) (lf 193520355377184) (lf 3359031)) (node (lf 14832607389) (lf 44535120437257) (lf 15638012073) (lf 3309935)) (node (lf 128104447402121) (lf 14966972619) (lf 17114718383) (lf 2080894)) (node (lf 106114751766697) (lf 122610379350219) (lf 210015244632126) (lf 106114751766697))) (node (node (lf 47830836387863) (lf 106115691389105) (lf 128108474179749) (lf 3375433)) (node (lf 14966579355) (lf 8560262142083443753096) (lf 131407411765419) (lf 3375485)) (node (lf 4094009387) (lf 6107619411) (lf 15906709713) (lf 138551887888456)) (node (lf 8120639529) (lf 8389369941) (lf 17249050873) (lf 8120639529))) (node (node (lf 119307817394327) (lf 46734412161093) (lf 1071984270166769830) (lf 3424599)) (node (lf 105563922088092) (lf 6241755211) (lf 16980484331) (lf 105563317338136)) (node (lf 15906349229) (lf 1761367) (lf 24831082578) (lf 139652339056726)) (node (lf 12684976283) (lf 1135028616763637916) (lf 3514795) (lf 12684976283))) (node (node (lf 1286173) (lf 1026937276964864197) (lf 128108608659657) (lf 3424613)) (node (lf 56628003282983) (lf 15906611405) (lf 61030076833871) (lf 125355600674856)) (node (lf 11745452199) (lf 136903762043081) (lf 2072701) (lf 138554169589866)) (node (lf 139101174472877) (lf 140202699612375) (lf 3178773) (lf 139101174472877))))) (node (node (node (node (lf 1122313) (lf 4362592287) (lf 140202699579551) (lf 3522841)) (node (lf 6241394717) (lf 14430052551) (lf 136904835915977) (lf 3424615)) (node (lf 11678318759) (lf 7449747535) (lf 69826438291503) (lf 139649252048936)) (node (lf 16040583343) (lf 136903762026649) (lf 141304224653533) (lf 16040583343))) (node (node (lf 1695919) (lf 35738356260913) (lf 7181492323) (lf 3277117)) (node (lf 4228128799) (lf 114912455614601) (lf 61030211084363) (lf 3506547)) (node (lf 8560118005452542083208) (lf 1712209) (lf 140203773452495) (lf 125357211287616)) (node (lf 4228325415) (lf 122060556427418) (lf 140754603065566) (lf 4228325415))) (node (node (lf 118208171548823) (lf 7121298999747529801888) (lf 129757741613220) (lf 3342667)) (node (lf 1318945) (lf 14698520779) (lf 130857655943338) (lf 3506557)) (node (lf 4094009381) (lf 1531274456545771588) (lf 17248886993) (lf 126458065109076)) (node (lf 136902151184553) (lf 68725718556701) (lf 3162371) (lf 136902151184553))) (node (node (lf 6789122479188201341064) (lf 1459221259950293061) (lf 57731273498697) (lf 3391835)) (node (lf 1351717) (lf 6241755205) (lf 139104127639757) (lf 126454038577176)) (node (lf 4228259887) (lf 1540278906820018198) (lf 206716307046456) (lf 139652607492186)) (node (lf 104466222497946) (lf 8523604059) (lf 3195149) (lf 104466222497946)))) (node (node (node (lf 11275534473) (lf 8523341871) (lf 1144036915530023070) (lf 3227941)) (node (lf 10537361557) (lf 127008023060679) (lf 15638241481) (lf 3391851)) (node (lf 89464347826477860678582308) (lf 7449731143) (lf 17114718443) (lf 1753174)) (node (lf 1369121227842879528) (lf 1117012018962432152) (lf 140754468831420) (lf 1369121227842879528))) (node (node (lf 46731190509587) (lf 35738222010401) (lf 59930430972003) (lf 3547567)) (node (lf 6375858207) (lf 128107132035269) (lf 13355938164705535475754) (lf 3424633)) (node (lf 1342097980676988962) (lf 14027448525) (lf 17248936173) (lf 138551351017536)) (node (lf 170428060712982) (lf 6241869909) (lf 1153061708313116862) (lf 170428060712982))) (node (node (lf 1253401) (lf 9445602264933327044768) (lf 13208364209916567371814) (lf 3342673)) (node (lf 4362346521) (lf 15772278987) (lf 59930565189677) (lf 3408255)) (node (lf 11611234469) (lf 121510599237781) (lf 1153052362330144976) (lf 139652204838996)) (node (lf 136352328261800) (lf 139103053766861) (lf 3227907) (lf 136352328261800))) (node (node (lf 1269787) (lf 14295867589) (lf 57731273269289) (lf 3375457)) (node (lf 125905692598437) (lf 14832738507) (lf 15906676909) (lf 139648178307096)) (node (lf 4228243495) (lf 122060287959238) (lf 136904835801273) (lf 138553766936676)) (node (lf 1423172670715166748) (lf 8523604047) (lf 3326221) (lf 1423172670715166748)))) (node (node (node (lf 147339658756124) (lf 17114341567) (lf 1585318752055590944) (lf 3309867)) (node (lf 14832378013) (lf 127008023109831) (lf 128108474212521) (lf 3342701)) (node (lf 128104447402149) (lf 14966989007) (lf 16040911055) (lf 1917034)) (node (lf 106114751783081) (lf 12765570287955625000986) (lf 2089087) (lf 106114751783081))) (node (node (lf 14228357269) (lf 11806208975238511067168) (lf 13134550210374361710628) (lf 3342661)) (node (lf 14966595743) (lf 8560262142083443769540) (lf 131407546245323) (lf 3539321)) (node (lf 128654538801323) (lf 5839167571) (lf 17248936145) (lf 126457259802696)) (node (lf 4362543129) (lf 68725718605901) (lf 17249067257) (lf 4362543129))) (node (node (lf 10330428900450345598984) (lf 1663175) (lf 131407143297191) (lf 3490133)) (node (lf 106113677910169) (lf 1679437) (lf 68726792429613) (lf 3539327)) (node (lf 15906250925) (lf 120960776315028) (lf 1153052362061512880) (lf 128657222615126)) (node (lf 12819341467) (lf 1135028616763703500) (lf 3416479) (lf 12819341467))) (node (node (lf 14698127515) (lf 125907840344261) (lf 66527500509225) (lf 3514795)) (node (lf 1368103) (lf 15906513101) (lf 139104127590573) (lf 116559507521576)) (node (lf 11879702695) (lf 119311441764553) (lf 136904768684216) (lf 138553901154406)) (node (lf 16980123837) (lf 69825364451359) (lf 3260687) (lf 16980123837)))) (node (node (node (lf 13691617436) (lf 17114325151) (lf 193520221159456) (lf 3408183)) (node (lf 8117414157133615939732) (lf 57729796874249) (lf 136904835670185) (lf 3482023)) (node (lf 97318121808009) (lf 14966972615) (lf 140203773485287) (lf 109964048269376)) (node (lf 11879686313) (lf 122610379350171) (lf 210015244501054) (lf 11879686313))) (node (node (lf 5838675991) (lf 106115557171377) (lf 129757943210180) (lf 3457353)) (node (lf 12819095703) (lf 1663051) (lf 130857723322570) (lf 3391869)) (node (lf 7315234859) (lf 5839151123) (lf 15906709681) (lf 139651399532616)) (node (lf 8120639513) (lf 6241820701) (lf 141304224751809) (lf 8120639513))) (node (node (lf 119309428007063) (lf 55530505183301) (lf 127558852591782) (lf 3473751)) (node (lf 105563922071704) (lf 7315497035) (lf 15906726093) (lf 109961363914776)) (node (lf 8707709976289488486564) (lf 52232641470535) (lf 25233924200) (lf 125358956118106)) (node (lf 1564843) (lf 1135028616360984732) (lf 3547567) (lf 1564843))) (node (node (lf 1946378261) (lf 1630279) (lf 128108608659625) (lf 3457381)) (node (lf 6912548903) (lf 8707854109071898132676) (lf 61030076833839) (lf 126455112319016)) (node (lf 12819226795) (lf 119311441666201) (lf 68726792364093) (lf 139653681234026)) (node (lf 139101174472861) (lf 122610245099679) (lf 3277077) (lf 139101174472861))))) (node (node (node (node (lf 40134926082057) (lf 8523358271) (lf 1144036915530088654) (lf 3195163)) (node (lf 4093878293) (lf 15503794375) (lf 136904835915945) (lf 3457383)) (node (lf 15436415143) (lf 5302214727) (lf 13503516619794991923246) (lf 1572928)) (node (lf 8781505959783715651750) (lf 136903761928345) (lf 141304224522429) (lf 8781505959783715651750))) (node (node (lf 13825851550) (lf 35738356260897) (lf 6913024035) (lf 3350935)) (node (lf 6375612447) (lf 128107668906183) (lf 59930565173323) (lf 3252619)) (node (lf 8560118009301034123400) (lf 5436465225) (lf 140203773452463) (lf 126456722931776)) (node (lf 4228325399) (lf 120960977551514) (lf 140754603065534) (lf 4228325399))) (node (node (lf 10604445847) (lf 9445602264933595545776) (lf 1892455) (lf 3178833)) (node (lf 4362346527) (lf 15772262603) (lf 1941613) (lf 3539325)) (node (lf 7315234853) (lf 1531274456545771540) (lf 17248886961) (lf 128657088397396)) (node (lf 136902151184537) (lf 121510733455565) (lf 3187075) (lf 136902151184537))) (node (node (lf 7969714099905612644488) (lf 13758963909) (lf 57731273498665) (lf 3440987)) (node (lf 55528088969251) (lf 7315497029) (lf 139104127639725) (lf 128653061865496)) (node (lf 7449485359) (lf 1540282755446259734) (lf 141303956185305) (lf 126459138850916)) (node (lf 1548349) (lf 6376054863) (lf 3244301) (lf 1548349)))) (node (node (node (lf 13423018121) (lf 8523341855) (lf 1144036915261587614) (lf 3457321)) (node (lf 12684861595) (lf 14430101703) (lf 15638241449) (lf 3457387)) (node (lf 89464347826477860678582280) (lf 7449862223) (lf 16040943823) (lf 1785946)) (node (lf 97318524526761) (lf 1117012018828214424) (lf 140754468700348) (lf 97318524526761))) (node (node (lf 1243008891927830546) (lf 11806208975238779568176) (lf 59930162520133) (lf 3178821)) (node (lf 10805829787) (lf 128107668906181) (lf 13355938164705535279146) (lf 3449251)) (node (lf 11745468587) (lf 14027448521) (lf 16040960209) (lf 139650862661696)) (node (lf 1396149973103722518) (lf 8389369947) (lf 140203706269886) (lf 1396149973103722518))) (node (node (lf 18143619768341) (lf 9445602263833815416992) (lf 13208337187768711561254) (lf 3375445)) (node (lf 10625612834976808796184) (lf 129207314800843) (lf 68726792478797) (lf 3441023)) (node (lf 15906218155) (lf 119311307415701) (lf 1153052362330144944) (lf 119861129461846)) (node (lf 136352328261784) (lf 139103053766813) (lf 3293443) (lf 136352328261784))) (node (node (lf 1270031589472165906) (lf 15369609413) (lf 66527500738633) (lf 3408225)) (node (lf 11544101029) (lf 15906480331) (lf 16980484301) (lf 1376296)) (node (lf 7449468967) (lf 122060287959190) (lf 140754200363224) (lf 139653278580836)) (node (lf 1423205656064000028) (lf 8523603999) (lf 3162383) (lf 1423205656064000028)))) (node (node (node (lf 1417373) (lf 140200686117039) (lf 193520355475488) (lf 3178801)) (node (lf 12684861589) (lf 1035945575865450695) (lf 16712016073) (lf 3162479)) (node (lf 101716705222823) (lf 16040730831) (lf 16040911023) (lf 2031736)) (node (lf 11879702697) (lf 12765570287955624935450) (lf 69826438225983) (lf 11879702697))) (node (node (lf 1237015) (lf 11806208974138999439392) (lf 13134568224772871192612) (lf 3227975)) (node (lf 10671579287) (lf 8560226109437932765320) (lf 131407546245291) (lf 3187075)) (node (lf 1417261) (lf 6107603027) (lf 17248936113) (lf 128656283091016)) (node (lf 8120705081) (lf 68725718605853) (lf 141304358969537) (lf 8120705081))) (node (node (lf 10330428900450345582600) (lf 13557612740) (lf 130857454854342) (lf 3359063)) (node (lf 106113677893785) (lf 5436448843) (lf 13429720636300764741676) (lf 92369177608216)) (node (lf 12684992677) (lf 118761551593620) (lf 1153051262549885104) (lf 136353804124246)) (node (lf 1548459) (lf 995415378645057692) (lf 3449251) (lf 1548459))) (node (node (lf 14698143899) (lf 125908377215173) (lf 15638257893) (lf 3375461)) (node (lf 2751782947) (lf 14832738501) (lf 1957999) (lf 117659019165736)) (node (lf 12819243183) (lf 136903762043093) (lf 1153058409375531192) (lf 139653412798566)) (node (lf 16980091053) (lf 69825364418639) (lf 3293455) (lf 16980091053)))) (node (node (node (lf 148439304618014) (lf 1144019871287591070) (lf 6913040483) (lf 3424567)) (node (lf 1302559) (lf 12101532530700077023300) (lf 9150634525732254580904) (lf 3359091)) (node (lf 128105521160357) (lf 16040714439) (lf 131407411994799) (lf 116561118134336)) (node (lf 12953460909) (lf 121510733373595) (lf 1720444884026638398) (lf 12953460909))) (node (node (lf 5838659603) (lf 141300197728417) (lf 129757943210148) (lf 3490121)) (node (lf 14966579351) (lf 58829979639883) (lf 130857723322538) (lf 3416479)) (node (lf 3288703013) (lf 6107586579) (lf 17248919761) (lf 117661971955796)) (node (lf 66524816023593) (lf 8389369933) (lf 17249050817) (lf 66524816023593))) (node (node (lf 119307817394325) (lf 55531042054213) (lf 130857387475110) (lf 3490135)) (node (lf 2617548835) (lf 5436448837) (lf 15906726061) (lf 116558433779736)) (node (lf 1433647) (lf 47834326425623) (lf 206716307046456) (lf 126458467762266)) (node (lf 1564827) (lf 1826911) (lf 3383707) (lf 1564827))) (node (node (lf 4093878299) (lf 56630687899719) (lf 16712016103) (lf 3506533)) (node (lf 6912532515) (lf 1695823) (lf 69826438324303) (lf 128654135607336)) (node (lf 16040452267) (lf 136903762043033) (lf 208915598770268) (lf 138555109113976)) (node (lf 1135012671898615964) (lf 140202699612367) (lf 3227927) (lf 1135012671898615964))))) (node (node (node (node (lf 145140367032329) (lf 69823350956079) (lf 1004422578034032798) (lf 3178785)) (node (lf 6241624093) (lf 118211393167559) (lf 128108608430249) (lf 3506535)) (node (lf 15436464295) (lf 7449731147) (lf 13503584176538449985582) (lf 1638472)) (node (lf 1450033) (lf 1117012018962530504) (lf 139104127525053) (lf 1450033))) (node (node (lf 1812111379) (lf 35738356228129) (lf 7181459491) (lf 3375425)) (node (lf 4228112411) (lf 119310502125705) (lf 61030076801099) (lf 3375481)) (node (lf 8560118009301034107016) (lf 5436448841) (lf 9372022478413690945710) (lf 128655746220096)) (node (lf 170428463513638) (lf 122060489179290) (lf 140754602934462) (lf 170428463513638))) (node (node (lf 14362542231) (lf 9445602264933595545760) (lf 61029942616135) (lf 3211601)) (node (lf 2214830105) (lf 129207314784459) (lf 68726792478821) (lf 3359103)) (node (lf 7315365933) (lf 1531274456545656852) (lf 15638077617) (lf 136353669906516)) (node (lf 136901614182553) (lf 139103053766869) (lf 3195139) (lf 136901614182553))) (node (node (lf 7969822190145161576584) (lf 14295834821) (lf 66527500755017) (lf 3490139)) (node (lf 55528357437477) (lf 7315628109) (lf 16980484325) (lf 136349643374616)) (node (lf 3154468903) (lf 12617996332616565440534) (lf 141303956185273) (lf 128658162139236)) (node (lf 68723839311917) (lf 8523604055) (lf 3260685) (lf 68723839311917)))) (node (node (node (lf 13423149193) (lf 12953575599) (lf 6376104017) (lf 3162411)) (node (lf 14832345243) (lf 15503843527) (lf 136904835899593) (lf 3178861)) (node (lf 101716168335525) (lf 14027448523) (lf 16040943791) (lf 1867876)) (node (lf 106114751783085) (lf 1794139) (lf 139104060407996) (lf 106114751783085))) (node (node (lf 117108525703317) (lf 11806208975238779568160) (lf 13134568226422340206660) (lf 3195205)) (node (lf 10805829783) (lf 119310502109321) (lf 13355929156955920744490) (lf 3473785)) (node (lf 15772000427) (lf 14027432137) (lf 16040960177) (lf 116561655005256)) (node (lf 1515577) (lf 68725718605909) (lf 141304359002361) (lf 1515577))) (node (node (lf 10330428900450345598996) (lf 1630405) (lf 13208364209366475784230) (lf 3391829)) (node (lf 88521357631641) (lf 15772377291) (lf 68726792478765) (lf 3473791)) (node (lf 11879686309) (lf 121510330671253) (lf 1071986469257216176) (lf 125358687682646)) (node (lf 136351858360472) (lf 139103053717709) (lf 3326211) (lf 136351858360472))) (node (node (lf 10671595675) (lf 15369674949) (lf 66527500738601) (lf 3440993)) (node (lf 15302197413) (lf 14027432133) (lf 16980484269) (lf 105564391079976)) (node (lf 7449600047) (lf 118761685827734) (lf 140754200363192) (lf 128658296356966)) (node (lf 12953559213) (lf 69825364451415) (lf 3211535) (lf 12953559213)))) (node (node (node (lf 1679517) (lf 140200686117023) (lf 1585318752055590944) (lf 3309873)) (node (lf 14832345237) (lf 1646665) (lf 16712016041) (lf 3285391)) (node (lf 128105521160359) (lf 13893198023) (lf 17114718415) (lf 2064508)) (node (lf 12953460911) (lf 12765561280206010400794) (lf 210015244632158) (lf 12953460911))) (node (node (lf 1677910035) (lf 141300197744829) (lf 13134568226422339960868) (lf 3342663)) (node (lf 12819095707) (lf 8560262142083443769480) (lf 130307900137643) (lf 3219847)) (node (lf 3020251173) (lf 5704933395) (lf 17248919785) (lf 136352864600136)) (node (lf 3825541145) (lf 6241820749) (lf 17249067201) (lf 3825541145))) (node (node (lf 101715094462613) (lf 1613893) (lf 130857454854310) (lf 3408215)) (node (lf 88521290514584) (lf 5167996997) (lf 15906726117) (lf 1245208)) (node (lf 15906218149) (lf 120960574849172) (lf 811091) (lf 138552827412566)) (node (lf 1548443) (lf 1135028616763703452) (lf 3482023) (lf 1548443))) (node (node (lf 119857371906203) (lf 125908377247941) (lf 136904835916005) (lf 3391845)) (node (lf 56627600613411) (lf 15906480325) (lf 69826438324327) (lf 119858042454056)) (node (lf 16040468655) (lf 119311441764505) (lf 1153058409375531192) (lf 136355146301546)) (node (lf 16980091037) (lf 122610245099727) (lf 3326223) (lf 16980091037)))) (node (node (node (lf 1433759) (lf 1581121) (lf 7181475939) (lf 3522871)) (node (lf 2214846491) (lf 12101532526851584983048) (lf 1925227) (lf 3391859)) (node (lf 8560118009301034123428) (lf 16040845519) (lf 140203773485263) (lf 117660629778496)) (node (lf 12953460905) (lf 122610245001371) (lf 141304358887647) (lf 12953460905))) (node (node (lf 5838725143) (lf 106115288670369) (lf 1062977070777794724) (lf 3162443)) (node (lf 14966841503) (lf 1486237360290627659) (lf 1071986469458493610) (lf 3441021)) (node (lf 4094042157) (lf 1744981) (lf 17248919729) (lf 119860995244116)) (node (lf 66524816023577) (lf 8389369885) (lf 17249018049) (lf 66524816023577))) (node (node (lf 119307280490633) (lf 55531042086981) (lf 1908841) (lf 3539287)) (node (lf 2885984291) (lf 6241787981) (lf 130307900350669) (lf 119856968712216)) (node (lf 3288719403) (lf 1540282755446358086) (lf 25233924152) (lf 136354072559706)) (node (lf 12819194011) (lf 6376087639) (lf 3227913) (lf 12819194011))) (node (node (lf 2214830101) (lf 56630687948871) (lf 15638257865) (lf 3359079)) (node (lf 6912598055) (lf 5436465223) (lf 69826438324271) (lf 136350717116456)) (node (lf 12819226791) (lf 136903762026697) (lf 208915598770236) (lf 139654620758136)) (node (lf 1564735) (lf 140202699612319) (lf 3424537) (lf 1564735))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x165a272c4e50039249609781e29247052c078492185060dba48fc269087502b61fc85ac811302b404480d6923b12442b7491b8596095248cc3390e7d20ce275883285db0e840ac808d05da006a48bc0bb017e1f5248ac46704fa156c451836492271afc33783bf0b02020420a491187a20f3c00d490f88c215743f2844c921b108c2ac490785e60cc23f7c9070b661fbc48387be92171464484c2190b49241e20087bc8f5f0cd43d7490586f22052481c37506a52406178855091ff107420f876e8bdb1ad42f64839889220e421748fd812a1a1a453c559114e0d7a34ac6b50d2923ee0ee83a691f316bc2d148f78b6615b247ac4c70af923ce28484548ca31ab432846798d5a19e22ffc6ad0bfd23c61b987908d571ab4355855e9117222c2af461f8c56187a477c1c1048517260b785c891db16c43f848eb84fa0d7c22488e98d0a196a473c7e70b2d2396429859691c722c42cb48e19002157246fc55b109b21341a148dd891620b246dc257068523660d487b9034d17c62f8801c80db01ec03648d788ea10ea46ac2130b4d2086410841491a7106c338c6730ce1234616787a103c20e9a335c0cb114219ac20a48cf8c3a15f2335c83b0cd522b622f855a8d7703ec0d5461d915a1aea2e9c5d30d3e15622eac5d50c3a06aa466c8430b01232e2be88c99086165a463c7ff0cd923162118448913709ec44d48c389ea1692460c225082922fe10985a4917b1314217481d903a156a45dc3790ae522e60658414916f03ec22548b58d9a22ce356861c91631b34341c6ad0d0522be36885d90685193e1a2864f115b174c455c6a90abd22a6273843c914f195c35e869e8f570ccc13e825d06be1eac1a141bf837e032c452c55f082a207640e86aa914720ec35348a180760d8244fc4f50a9d22761998342913713d4224469d89ea168a2eec5dd0d3a156244cc3330689215642a84308f0f15643c38560912f16c42c546298b6216222edc5db0c51225627b844891270f9c2cb47898f1219e2448c4610ab5223e27b844a84b7096c217488d898e15fa445c79b0351132620f84c904be10ba444c5b90b11221e0d3861d0baa1b342cc45c78d6e171a442c0c90f471e8c00e488380760d8a440c03b035521fe0f9858a90fb12c425582db057d21ee27b884890f316c42d2487787560d0a2f0c5e100251716236825d085d170e2e285c290eb09f41af478b8f1619e2439c01d0a0a17d433486988c7f1ad431f48718b7a21bc3f5880589da2012437c58d0b1621b61e8868690d7107420f87710a121dda3f5c1fb0fd521a617982ef08752146149885090cf0a44432c45508b6145408148618a2a154a0fcc1f909e213cc430486383f213bc27688618f4e006c42fc1fb0b1907e62c4858b03f21e9a42ec85b0e6611c437d485b88c6119437847a7879a1e9a2d5c2150a3216aa42cc517065a154a3e6c5150f99215e23f8456902f024c17c881690ab1eec2ad48538d9a20442ad463b8d3618ea428c51308a9213e262843a909b1fa4354484b82aa006a424c2050b3118f631e84488cab177432a835e908f0df42b948458afa210e36386b890830f9c41fc2050b3520f63ef835e8cb31ab432c483b8d92195241cc67f0ce917de13e844886070c0418145d1803a17442fb483783e6163241ac5010b2d20ce274801a90631b1c33a482f85160dba416c27508751a1e27688168c7b18f4343482b883a1122414c3e70b35209e20088258a46168a411c28b08a92086363866a8fdf16943f785a6903f05fc012481d8baa19ba40dc3ad0829206623e856c86070c0c2cb46778d7a19da40bc4ef003518063398600902b12542b6444f89ee113a409c27106a120462ea86aa901f02fc10e430d8b360c342cc460d840a069a302c6b70c09175e2eb860c901b0b341d3480b89e6006a404c5b5090a070c2b748078a221692402c3cf0b11200e2c088018d521ffe35e86ba8ffb0dd42b947fb86ea15b23fcc3e30b351fde1fd83708feb13d422b47f3859e0e9a3f8c5110b451fbe20187ed8a3200923f5c1f90035194e3f3855e8bb3176432947e98d7a193a3f3c6a70d8f1b2436347e58cfe1a9a3eec3ad0b0117be14587dc8b9300742f785c90c0a01b231ec29f0bb218f23f1c27f06be0c3422447e186be16743efc6590d5a1b3231ac6a50c691f761b9836e8cff1b2433f47db84ba10ca3ecc41d08611f5e04c83d905d60be426042ed85d60bb23eac37506d91f4e220843d05ee13ac00d47c7863a1f1a3e8c5250f9f0c7401247cd8a2600923e5c50909851f2620f84c709511f1e0c180248f8b16cc2d142ed85da16223e1c1d707451f0609681e28f7f086c10c80248f7b145c2d885a28f7719dc35e86a88f7300fc01e87b68d0b1a6c34247b781fa03fc3c7c78f00011ed610d84030b591ece0ea858e8cf7175c33d47b1807606a23d7c25d06851eb607d81a68f5719542ee864c8f53110c21d849101d91e9e1e5801a8f4b07dc27147a38bde178e00985c90bc5170e2e180008f430b3c260479f8002004c2e186b50bc11e760d3879b8d4e1866364861889cb13942f647998b5e16923cbc6550bba1a9c2ad44e58d6a1912271c4e509c6006a3cac2cd0f270ff41d0479185160daa3c7c01d0b8e1adc2f7478d8bde00723c5c57d0f13175435f47878d3a1b24353478584a212ea3c1c1b50e09) (ReplayFast.packedGroup 6 0xd441ab83810061290e048824881af024c06b4a418a36117251fc3e70821039607380e50f3d28f601d804e8aeb125c2ba4a3b8a3a27da1fac3f5106928e61238545048528de19c83ef06c128d610487a294670fbc2cd4a318b62169a517c3b9113928b61d08a2b863e12ea052c0a3014a166a514c5ad0a62169a513c3370ba50c0620d8301065128961d7858094470cd41d78344827b04f41164a218612112250fc131098528760c1821c943712142b94a19900222ea50bc3df1141285624b81c8942716fc24a85749423040c22e4a0f89fa17b2506c2e30af9282e20e88a69413187c0d549a387d2268a503c03f06c1281630c81aa9407173c31181ea9403177435349ff86ee011216fc2dd05be22724fec9fd045e020c03f889893fb021c042889893f712dc0f149f9841625142cc49f7826212f2216c7ff085a15f24fac4d910fd27ce28489a0885b1fa42e9842d0685031e19480c7083527c60bc810693df144c22b49ed817e02e40f149eb8842170a4f4c37d038e15c24f3c509097a115c0bc810293cb084c2da85a68073113401c898891d3177435c488386320e92270c0b301b1137e27084df0035172e01e85ca8cb723a4226422981f600ec13e846b000a220c32d865f0bae180c30f810d00a608a40d649e384fe1e3a425c58b0b1210f404c884a93c301cc1d2416782ce038409549df85ae09824eec37506d5276e05a804493b30c24055878c835306a40b581aa93af11bc2ae43f187e220d24eac50908ad09de13b88d693a70fbc3a749d1866a0e4a4e7c19d0aa1273635c862b0721272e2ec8558901713c440549c98026192a4e3c4490aae0d7a4e2c47d0ae5270e3378913064e1782463c8c70af927060658232937f109407b844a937b26a41ab49bb84ea26e61b98350936f0ddc1a949b58672174a4d9c33306bd1e461bc8790936326a448145e78bce0e824d7c4d7087526b633384c0915311d445446098eee107c3b4429f800a0a7a2f3c0b90749033606685e70c1126ae20c82df082926a604580309317022c1ab481d89a6198a303c81d0c0d25ae17483308c0f266c2f683030c0e0b844c5493d877224f2193c3bd064d0c0e2f1878d07d6266c18183bd12d6106221fc275087d269e1818416934b09d41a849a38146105241ec3f5107a20d24cdc3eb1335171e20f871289e716342c584f30f4d00ae2f6878d131e20bc327834304be178401585c6934311fc411499f8c821e324cec3e7132920be19b85c68bfb0ccc3ac416d86f620ba0b2c16502da042a020c1a9128a17f4020499b860610424b9c37912e5266620f8752926b071449a4997870a25ca4cac33306c1264e0598248932311d421e42ed8b1a162417683a2931f0eec1db85e2931b0f7401a87d4867b0cf42e5447388e61cc24c5c0cd0835262607c80f70f1d261e473855c864f0c9c208498591e217bc411831f017a102a4c1c4410876055c076498189ce152a434c869066125fe07d86d492fb18fc2f046558caa1a9a3efc7df0b2d15de0e2857692f7108c27b85d30d96165a4bcc26f04a925de188833092eb11f42b74971870625c24b9c4830ad925be4b783d1079e138c3f5858a8003098c000863292e307142b8496f8b1216340fd84e28bfb17f42f8496d8ba61b2a4b5c0cd0b9e18224b4c70d07be1c2a4b3c705037a1bb24b2c1b90dd91d8e3b183e307ce1d323b1c75907be1d8a4b1c35512c3093c1b7495f8802100e2018024911f2004446481780760d923ecc94b09751b7e23f84548dab108c44746bd8d7a1b263bd84c70ed91af63bd84090ed91ade47f86b5898e10ba204c41f085d1016204802108091ab605e80488d4b06c40d986d48d4700ec36f46a18d2e0f641a8469786aa025c1a84691883a19ce07d85d3089a0d761ae81aa8cd312ec0a684c28ccf052c076466381ce1f62312c5bd102d004e312801280031894000401d8cd200722e6c6690b99179e34b85e68b9f1a5c2e745cb8d4a172a305c6a50c1517f635285fc8bbf1a942ef46618d6e1a42320c6b70c81184635b86108c1f1ad430745eb8d5a17aa32ec6bd0cc518ae36486608c0718ac30145f58ce6199a2f9c6730cb9156635185588bd71a842ac401d8bea00722f3c5f30039004e2f580128bcb179400945cf8bce004a000c5cf000117362e680008b97172c000488b8376222a41cc41d1071218e2de8862921f1074487444f8846113a2d5c5b70b5522ee0da855e891f123c45d495d8b7621fa445c03b111507f604c83db003207f2486c00900cd1a7e35e869f1219205e0f988170499256e06a824c92b30c7c189855292af153418a85548f371e6c2af4955850e0daa4a9c12f09811a6e0e185bf12391a3634d868c92a30a2c1b8411182220ad230ec61d0afd253e32988928d171af4345494d85e6154c198831108a9205e2c588170b19252e26d84dd00352526271858a8bdb17b400e48c584fa23124a3c4f507ba16a24a2c16f02da069a4a1c20d12830fb42cd45e9802619a42f4493f87de0ce41af493d875a1cfa179c54d05e6154a49dc0b3049524e63ff8656926f070c2df84970add24d61be8570926712442b9491f852211522e3c5c70001191e26b891e8c631a94318416182c605840d3462f8c8e1adc3174931875a15f2497c28508a924b628d85ac925704cc0f1492981fa1094225492789ee)) (q (ReplayFast.packedGroup 6 0x1eee3dd86b696972d2c35e859b0d9a20442ae86b4914f09f44534b5b87ba2cfc2cd86cd0d9620443ff855b0e8e1da43bb8ae10ef92d663b6874b0e761e043ba86c9138d1af635e878096af0aac177827896ab0bbc2a84b538cf210ba5a7c6cd10222c4a59ec7810eda2cf45a74b518df21d943b38ab3116225fa5a7c70314fe1cb25a6c18302f612f25a5c6750cf61b1c357859b0aba1dfa471c7810ef2238c3b9444b8846112a5a4c74508461d0a5a3c3b90e812816381877b0f021db43ac87750dd61adc07d803b036e281433a4b458cf21a0c5a08b438ece1d3c3b2873104fa22525a0c6b70e251ad63bb87690d6a1df2418c7770ed21dc43be8ab310621ada59fc77f0f02156c59ec7bb0d792cee3b384f70ec92ce64b3856296531dfc3c08b290e952cde2ad8770966b298c3b64b3381f6238a598c78107ce1d5a597c3e70e9d2cb61f38750965723fc3b384230ec92ca61dc88de964f0f9c3aa4b2590a6166a591c01b058e1f62024c0b500912c860cf848102490d7632b861b06b92c7e12883a4963b0e941288356963714342878024963315442a58171029212340d049ff93fe0daa58bc51b10452c5622e845508f6040a589c9650ac52c4623d8456961f257c47848798a3221e24aac37312a92c361aa869700612c2e16784ba8b231fac2c84a0f82ea15420a9c5530a96054c0d0460b8c161792453c333114d230617c85bb118209241228093038a006c0a6808903c5230617c8153003629240b884d9026508ae27f8a0e84430f9c1dc8b0b0b0208842af86a70d621b1c33888c1105108861f38221045620844144b0b87720f9c35f86b90d86204436386710abe20a41138414872f0ebc1cb4b098a8a14dc0ad4b079206296c04a82f700352c161d183a100e60b1c00d49058b7e2412581c1bb036a1b62580c37f092a23da471c4f711c61b524b7c5bb12dd2bfe29285a495fb07c40f7801a95f707dc57cc1f50035202e2c6858903ee202a57bcaf510de07d44884af58b62295a579c599061a21ca09ec143027903d60d880f50c192bc657886f908d21d92578c46108de1bea577c76b08de1c02576c147140528061998a010abd1ede19b87b68f3b11a407d879d0ab9215e288885708aa0a2440f4aeb883a11842174ae987920f1400d4ae786720f7c43a4a61883e2982572c3fd15c70ffc0124ae1877223d2005c483056a0acc1c2800a95bf0dac1b8837b00892b761e283a491b306d446c42df8d9a19bc1f388930772250c1fa85030822244c2c0857d0f1a0b7c0a385e2934b09d44d2843b08821a5c17c815700352b6e07d846b089915d60e185bf0ae92b66165813295af14942d6429d88da097414e4ad5883e223426388f509fe10c412d80870286178c1f6878c95a704bc25e4ad188c21c42567c4f70e252ae624c8ab8959b145c2d14a3f832215424e4c217042a00924b5c3b907ce1eac19986cd0d961b4432886590ffe19c444e889906be15f42c08a3f04be021413f84d31391231e2a9854d064613144638410861f0c3c4b54acb8afa210c41f4ac9829206822cec5d30d961672464c8c911e92b1e2f0860f025520e613e84f710712b1627b8a7c95871b1c315859b0b2e0e440b7830710e51ad620f86b495830ccc474c8e90af92afe00a83da957b09441d383a1011e0bd41ed4abb8012049a55cc00902492ade0c08024956b24f42be469188ca1a423c5c4630f15271e23189c68f6306cc3d846b7893e1ada1ebc08b00350f4e1e9801707ad1e2e20e878a845306c4114427789d209da331c4650cc522562118894903b119440e4ab389ee166252ac51514a92ac64018562955f03b42214aad820e0492442c0c511092aae1f183ad08212aa633384bc954f0ee44674aa594d2224a551c49115392a861f58834953f0e0c0184a9d87062a6e0e38572941311d422b435d86ba2282344ca090d1115de2df8576938f10744e34a998a1616dc45f479b8f3606aa2eac5d50d7d2a5e0f3857e952b108406e843090af144442b4a938a0616640b58a84952324d40224a8f919a1662546c3b90af92a2e1f3833307720d7c544c9390af908d60a0814704692a1e17382e1083504fe09f818a950b10742254a8387c6165a540c3ad11e929fe0de89d694fb06c420e846501f6112c344861f0c1929ee366865913291ece3d984bc831306242f64a79875a211453a4a7781e2049a53ac3e3107d29ce26c858894e3196436688408107020c1174a6f8666237a1e1c1e90786160212cc3c104b20d0a535c3910afa18e615d8a6a807309f401c863894db140c2cc4a6b898a12ea534c6cd0d9619443ff867f06851ec610287b094cf0b3c1d04a6588da0974531c55b0f7610ca530c4c70861128e1c884a30b2d01fe03f89c993920ca2475c33311d5297e0658820938f0ee43c5c25d0f1610ba427c33912da28ca33fc257109e15f21b2c19f0a9900e633f883b138e0d7c1b285010aae0cec01c49c78cfe20ec4e34a5d8bea1b4252dc37506a1296617c80990035172632e839113a2166c18380a7004e01ec2e44a578b1a16240fb868694ab1204529c10108ad096e268825a864f16fc193824701a2006a193c5bf033a0912192c3270822105419280810f45294610b85a6949f08542d24a4d817a0112525c0130d261352441c8830745292604c808f03c5291e04a8030948b) (q (ReplayFast.packedGroup 6 0x20e43a141d385de1514298817b04ae117c0e98499166e009459e801b04d62ddc59f47978e6a1e5c5d6c7450ede1d4c5d5c33310e92dde1ee8b770e112ea626389c696ef1c3c3898b670e2e131c1dc88ca96971c3c38b8b770e252cf60968bab02b52cde1ee825708be0fdc59f8b65139f156c35386c710632d9c2cb41d385de0f7412b845f093a03bc38c826504ce006c584812d004a0fdc0e942ef84ae117c21c826904de09b459b801b004a04b4584411d967a259c5a5855d0d4e1b1c5d4883f0e55044e08982510bce0e940398a2d178e12040eb80ef049e047400d82ef037a0aae28a855102e6117208ec1bd032204740ad41bd804a040c5d6411384a20e942f38a2d178e01cc1ee825708be044c15582650932006c38c8bcb01de06f4012812d0322056a0dec3dd063e273c0de8830822709441d285e7145a2f1c03983dd04ae117c24e8b3f022607945dd8bc9004a2d840ca855109ea23925e4c257166e2f34135819b0035044e22f8257178e2cfc24e807307ba05ec089801b05de09ac59b8025032a154427a860b1791044e1ee819b179a0094096811302b52f36189831f0aa12f2e0f28afd037a2eea5cccb9917761e0c2ae8b4b130e1a9c14f84f70d8e2d5641f8726823b04b40be8b550035044e22f8113023a061412284f5179320c43c18986978f01cc12b845f087209a4137847504da006c59b8025178b04b45e1c19103ae056a5e0c6cd08461a0c2fb4a2d8bce28b45b48024977f16cc4854bbd96ce2ed237dc6fb09ee1bf24d1cb2b0ab61aa435786a70d6219dc34286c70ce22d0c2cb842f0d6e05bc269857b0ea6268c39a4b998eda1dec5bb878083a72de45cc871703a6156c35f877715c21d1a0decb390d5219dc0de8b410e2d0c5628c85b706292eee3bb877d16ee1da259bc3dd07ee2cdc5944bb980e6006a5dbc2050e4d2ed64b3898696b711fc2408b5a976707842604bb18ab61aa433b870f175f10242638716975b0c6c18f845c9757044c0c2429f840a1c9201cc7350ede1b9437e8039053d2d46391820516a12ea630e82050e46131c3934b9b8efa1e043b987570ef21ce42ad842317352e9e1dc8744974b1aa43f48b9696ef1adc3c4888c837b1da437c8723167606f2219cb790866298c5bb874707721df25bcc76b0e9e2d1c5bc4ac58ea21bd438f8ac50ea52e8e3a186f30e3a2b143a248318e5208144184b3d967a1dfa0dec1bd130d2c8e2858b22974322dc3764b9f973a1d0a5b5cb6b0ead2e761dc87729347268c1924b8d8e9229bc3ab4989931211322b0c77f0ef61dd4381873b0eb2108c0dc827d171a15825cdc4f70fca17da59bcb99166e156c3bb87370e8e1d54475c4f7084623aa5ccc6a90d4e1fa43638597172e13dc3b98751145e1d0a5cbc7790ea628bc3a24b298bfa2ca2593cb270efd17f62fe874a945b0b34516418f831e056a515c2cd14552e4e3a888a10dc52e3e3858a2f0e112e36357868515b52dce0e58062948702545214b6b87721cf2305c2450492070404440e98c1603a24f1c03d13c52da625d817d09812d6e128849d0a1212ea35ec7570ee621d439c45478eda1dec3c086bd0f1223d218ac1970aa10876044824883a719e440886b70ab61dda0e8c76b0e721dcc3be875704fa2c0c487417b82f612240bd849701de2da42a38ae902f62dec128824f062a074c10e819d03a1074e24b817503a50c5610c8b93104a1f1418a80248a8f05ec5b482f5092a09e20efcb8f13b9074e07781d082f72dec0e9843916d2077c3d381f502f6218c44b821c82f705ec0ba815a83bf074c23a8b6905ea094412781df16f609bc5ad848d04d207fc22f83db00e60e9c1ee85470e32083c2cd80250d9a0fdc4088b1316d52d6e10c8b93004a0c4c59ac3a7011e0f6a0efc25109822d343c281df074e02fc5b9482584320ff401241d384a22da459a8ae912a62cd45b48ae9078e093c12881ff04ae117c5bd81d30d6a23ea2a3c5c1171a08720e9c45f04322e4c01285470a860c4c41283a71656077c0e9815b01c61c54531870e966b09445b48b5b0f4e254c5ad8b690f4e0bd413c849908fe2d5c127825104ae2dec43181f51726117c10e81ff02f605d40ad80e3166a1da43bf87770dfe1dc45628728966b2cac59a8a6316a12d6e1288b5b11f52e56190802496b709441278b571726095c05f8b5b169a1e14286802496b707fc22f8b5a9727086410d802507fa145c1904b9187ce1d4a5c7c3f700492dee05f8b7a933326643a7479d8f3a1dba5c6c02316c2283a5c5c12f16bd2e2633b8b40970f04bc5c2c50b09792e0e1fc836a97031e9c0fa84f283a3076c0e8815a8f3b1e7437e4b7f83721e720fcc5bb03f11a964b386a50e51283e0c18a0e96fb11745954b7b816e09441d34b798e8229bc3b44b778cfa19ec2ec86af16eb156c3a3889d0ea92dce18f802496e306d43ce46e783ba0e8a31ec8b1156500163bb87370ee21bfc3aa86e7084613dc13e80050c790a7e39a86fd0ede1d4c14f86e496df1de43b9897f0e012db61b8836b06fa276a14fc27d053d2dae3bf87770e6e1d543b88ab304fa22c444a4b6983ba2c7a35ac3dd04ae1ad25b3cacf0e212d963b487770efa1cdc3aa87711073131c41c46b5967e166c36686791022156c35a4b638ef213dc3b94b6185560bbc1984b5f81de056a5aec6c70b35) (ReplayFast.packedGroup 6 0x12407182f5031a093c1a4836b02f62ba41d4825708be2d6c2408b3f01de0ab457e819d031e009428983210646150c12480c30e2a156c46986b0855b1c542ad86a90d4e19dc3638bb1165e2f1a0c6c4750093012421c825101c60bd40028547074e01d43d381f504f22d5c12784990b1614c4156818c8acf003c5b940d981b21d4a21cc439000a038c17a8251049e0e9c04780750036151c0fa84f30a8614c41568b088a8f01241c3c0e305ea09440028b34862b1a143578b390e29099607d86f281b31ddc537874480930014024817b14510126132800501c60bd4244824f13ba125424b8251078e2ba41a783c9069205ec12b845f074e2224007807500920c5406c8065140a2d4456283e715f10c562df819d15fa092412281c501110bbe285878484cb05ec1328005145109960718349000a0994127836a8563044c5aa42ad825a2e52132c0e3078e09bc57483a904ae117c1338265055709444a942658a8e2e6c5b2855b0d521abc35387ff0d0a1b1c2be8b43098e1d4c1f389a31051077e09780ef033a2bf40ad41d195fa078a08ec1331491046612485670485001600280e307360e6417a817b04ae117c244849508fa093c13c8ae9078e047408c83fb03be2da409681e303ca2d2a08ec5b305dd0466071800509120bd424a8279078e11f412b845f02320f741d48af90a8d0466071800509120bd424a86c104f1026609787a0800b05ec071839b01321e9c00285d9007307d43e040058072038c04c83cd023228ac17a80048073038c04c87a707fa0ffc2d88b61004a146451f400587ba117c002827908fe126438c8863177a1c52002c3dd04ae117c134848d08ea218c1c384e1001e00cc0e580690e321a94002811300721d4a04cc0e305ea04641ed8093012e28ac12783dd0752095c22f811d07f20fec04c82790a8e0ab4158847f09320ea41b780450e2e01a40d781d10eee1dc43b484f71191074658989870d522e2459d4099823a0fdc5b08a2b0bb2038c17a811907b60264049807907360ea40bd845f091a11d41fc815d07ba078c0b8817d0aa2170410f8243039e012c0e887770efe1dc459986fe83a32c4c357868503a22dbc3c041d196261aa43ff85810afa051c35386c703a21c62051c0a3064907464a18606823b038c08c83a904ae117c54887150ab61aa43f48b8e823305ec071839b15d20bd41e3834904de28ac12783dd04ae117c08c8b830bb204b40f181e515fa2e642e082aa823305ec071839b15d20f1c137834f07920d241338a2b0752095c22f86ad023a0ff45728b610a320c540c8812d09c206140f180f303ca0994240811702322eec034855b10060742132c00f0e26019435282650e2904760bd80e30d5a0bd41e3834f0692099c1378a2b049e0f741d4825708be2cfc35a8839003e02cc4d1848102062cdc22e81e515fa13d4389811d16521df24d1cb3f17362d944d188030ab52cde22f800f093a040c032845d039e13d42988247176a1df43bb8b2991921da241cc0e3078e2ba417a840d1072054457e85c1179920e607183c702f60e6c57483c904ce09bc51582f508be078c0a48b37088a120441c4a2b81c60e6412b845f0f0a1e845158b6909ea1764012888907fe0f741d4812f0f4e2ca42cb86cd0ca220445ba4a91971a1df2444c0e30d831e8433ec12f15d119ee2cb877e81c7094407183a08bb30fdc1fd80248acb102438942ef87fa0ffc3f685a481c7038c44480e308fa125c24a848907ba09440bd8257074a179c5168b7916be17640eb87170ad6159422f8b5905de0df404482470cf517660718489092a2d7c12885e716f228b423e849707ba095c5ac85d908be19ee5a88ba308be2d4438b8b410cea19ec1dc86c70d8223d45aa45d981c611f424a848904a228b45af85e716f2093c12b845f0b7e1764548836e8bb32d641ee871705df2d1435f86cd0b2e2cec1778b410cfa17645708b9696bf09441d2807304d6006c07185e716f228b424b8489049e095c5af8b770e312de61fe8bbf00492d7e0ef8191025a075c5af4b7788fa125424483dd08be2be638b8b450d9a20c2177c2ef0e89229e39887410e9e229c3b248818b2e13dc5aa40e384a2038c1d047bb883e1de2155c24f07ee0fec5b082ab00491e5e1248197004910ce2c7826b15f1038e12883a503ae038a0e9cbad0e69038e2c780e28227157435386c7130e166c27b829e81c709441d28073145a044c1fc85e707fa00945b081d3049e05ec12b845f062a146427080e308fe120422e80f302f201242198387001e00cc03286a50e2a156c1328ba4886712044038251074a01cc135801b03ae0632132c55b0d521a9c33b8619175e1d3c44086e0831b03bc58440e383a60f7412b845f1656063421980e316ee09943cb877d0eae1d242ad83330d4e20ec35e479796f21e5c3bb87710e6e2ea43a347978ab61eec3cb4b77978a006a0c6c1d30a32099c135849d031a006a0e9c26d003604b421c8bc2831f04b40c7418d831a075c59e411384a228b42f383a50226074c240847508be2dda5e4c2050e512f1e41f872296ef095c38a8b130d5219dc5bb8bb1975e1c4a5bbcbb10ecd20e607783dd04ae006c09a815b025a009417e86b5167e1c542ad86a90d4e204433b86c70b2e05bc3878baf0ef21cd428286951385074e03981d703a50bbe3a4873d0e5e)))) (q (q (ReplayFast.packedGroup 6 0x10742cb88350a0605941d483b70776192c09a801b03ee163a07bc4d9000a117c12f87c301ed097e2c882970f86156c35386c70b2e140c2ad86a90d6219dc338825e8f8729fc35386c7107d164626c82c7065e0f2c17d425f906a107426c816507521c142de859082cb105420880a50bda1914194825f05c210ba0b1c02b00b2127414b845f02c61d043b58b470ab61aa435386b11022244c3ff86c70ce22a342c08597106a10440a3850305c2192a0b1c02b00b2127414b845f02c61bcc380855b0d521abc35386b11022244c3ff88390d0a1b1c3388a8d152620d4269864a82c71c240dc845f0056058c2ae87170d521ffc40888390f81058e0158059093a0a5c22f8a7f0d521abc35386b10ffe1a14363867101f2058c3a48141107220d42cd82090f1a17b432287c282c729fc354867702ca058a331ca010e3d059640e871682c71abc34280f90d521a9c36388350b361c5c085c7ff10721e72015c68d07ba026401540f790c61c72015c02b0e21031e0b2859902c605ac085402b905e016424e829708be00ac379870107d60fb42ad83b90d521abc35386b10ffe20e434286c70ce22a3454984d30f1a17b444480f70bc61914063414189a62a5a015c45f0ab620bc02c849d037200aa07bc3eb07da0ee42f683030b0219140408329083500ae22f86af0d5219dc2eb829701ee1d24015866301ce050407d810a81ef1aa433b881d1072117c357868501f21ac433887ff052e0fac1f6878d0bda178c32283bf06521604040841a80571abc34280f9083a1aa43f483e707d60fb401580f70be122261f583ed0f1a178c1df81e90b0121162be83a9160903e607c850315090b9e173842e81071acc2ed86a90ffe07a4041858090731ffc33b84d1141a2baa417c0590e1d026626c80990f4e2c1207bc63501ed192e00985e30c961e3419480a50831200e22f8257117a01223e1c5e306520efc06484168f832a341dc891315da16023cec3c3146900ae1f6802a81ef03dc140844c8e8f097c268842e8d9f173c31185e10b2e166c115820903d50c162cb86cb0d161ffc36686791192298435b888d0f920b8c0a18087060a25f415f435b86120d6c140468d8e261c44346886309ee1a3402c849d08be2ed41ee86cf078e0bb41d18537000a0d441ab838113511b3e59c86af0d0a1b5435386c7156605ac27b8bb5112a1aa459586ed0e1227644df882f0ba51a3638b805908be1c4c3888b130d5e1a143548965165613dc4c383dd0a1a22dc37c450d8d161ffc47a850d0f91167e15d84a881531a3436740598152139c02c417b811e0e9a070c2cf074902a602c84c508be135c24684e9106614dc29d80e101522bf403983a30752024c12681af0e3205ec2ae871482f71aa435787ff0d0a15f45b740e188be03841ee817b0b3e2ef438c459f97921dfa054c3dd08be02a438c43f595d20e8a0bdc71902f61c52070c07308be0e8c03983c901c20e9a164c73907721cba089c0050886044c24680ed091a01640a782c90f7e28a43a3859f07e91e4e10d802485930b243c94747831a28a405c8bcd0d83242c012460787fa2b32089c059000a110c303848d0226168410c821b0d6b0094333c1dd05920e9a303c00508861234076848d00b2053c15881130432086c0128517059215441888978822706341cd8a2880b3001402c8113088613cc2468531155113ce5c0858882271c640898714855b1b1c5ae8b2d15662e42089c48d00b20014221886312ce117c07681550b1e0ab41ee839b031a07fc089879c855b001402c844310c6123422f80ed02aa13cc2a1853116721abc3428967055a0fd40ff817a87eb03b40a78667031a01d41fa42ad85920c8413d828d055a1dbc5968112855b22545db82ac8b9b21142cc4561850609522a3c3a3074201cc161801a8a1b0ea415d83a087eb04140c28024831b199c0c680ec871b00941c3c0750fe5016602c848d000a110c33387a0862b143c4fb418f84a60dc209dc2cd0a1a12ea02cc0590e31028e1d48ae90b02105409a80a280b301641ee845f0153273c38a40598e32122c246805908be02a43b887370eee1d5427b8bc1112502a622f87110ab61a9c41d86c70d5e1a1409d87350ea61bf441483e704fa0fd448a88750152155c19d898880b31c5402c848d000a117c388855b0e261a9c36386af0d0a2254559827b03fe110c333818f070e0ddc1b5418f8746078c0aa8ae880b3122c246845f00b21584388818f0ab61a9c41d813b0ea60f9c0e9413b8ab61a9c36384f711261c2a02cc13b09161234002831507420e8c12981dd0f860dac1b8838d00b2016c51c44398592009218acaaf0563006455f418f8e8e1cdc3bb8755164e23aa09dc48d08be063c1d080e185761c6438a8967167205ec35486af0d4e0a7c34586850d8e0ac42ca8bb708461b5425884a904ca05ac070813b0256184c51385cc831f1234002845f031e1c620bdcb390d4e1b1c0bd418f831e1dc437f8777062a25fa0c7cb390d5e1a9c34286c70e26063c13d844301da09541618abe870f276c1b842ad855a1bf45b88726855b214c55942798ee61c043be8b710e55063e44a829f02f506360aa81e282f72d9c2cc40e38ee222543bb4005809211f40bd80051452038a077c02500ea0e9a071c0e301de0f1c02482f5031a11fc13c40ef84a20e1c00283a700ea) (ReplayFast.packedGroup 6 0x1741d482bb05f60e945dc849d111a079459e802482d31ffc47a83a9111a19dc22f8a610286021c263868b0a1a0e8415d84af01be05a456340e384b6126401585310b620eec22f87130be20a1c37382ed00560eec2d8853104b6126422f828701c61c4a3c4cae10e110a1e3da80ad0f7e0a1c56f45f18e262ce435386190d5e1a143548967165617c407187718eca1be4339874e81c71b9c59c86a70c321abc34286a912ce18441d483a105762ce4354868b0ffe19dc5958b410e2222342638a610a1a0b8c04384af028613ec07146e796721a9c30c86af0d0a1aa44b3870f0ffe23d4308c7730eae1a4438045f1815a25543df425b8c2200ac29885b107762cac22f87830aba1aa412d85f10d9e1b9c1d082bb00ba0bb2373c6e701591b3e5d3877884b700ac2d8845f0f0618441dd8b2b07460e8403a82bb04a61b3c389870f00bb157435786850d521a2c3ff86770c6a1c4438387170e0a1c2c12d888d098e0efc13e81e7095e178402e844c8d9f27fc0c7468d8be21aa2325c8f50e921ce412e8a908be31c3c2f887128c230ea401583bb0c2222b22c8c72b0eae164437445c58b8a1d4a308c6a90ffe184231ac6a90be31ffc2f846118b62182e389870f0be323d438b433787f20cdc3038a290a3200941fc80b7817602dc0c783a68b8b1c9c3728591819628f2125c1c104950eee01583bb0a6e242c2858ae50b4511261678a2c87770eec0158b2300e600ac285844907fa0ffc25e8131004911260158a29101a1efa1ddcb8700550cde1fc85a285db2d1c3b5429f85da0a7c2c44309883a17aa176c4e3079a1e942c6429f87962bec2c5420d879616220fbc41d10a90766271858e82d719a407c413795fa090a085c3370059038e06f8ac6805700ac38c40a3817e264a046c3c710de162434388fd011a2c7204ccafd041e0922015c02b0e290176307816680570174015845f0ab61c441ee86a70d8e028a02cc733124e1cd2015c02b08be016402e809905da14dc2c781f50a8d02661c787a7026a156c35386c70d5e1a14354868b165602643b28b3b0ece16642258449124e0fac0b589d90c2219040b3887c81331a9c36387110132028e493871281331c4c27b813680bb00ac02e8099014614c453940a389b21eca04cc4d90f4e0e644a9405d813200aa024c35106ae0ddc4d4402b80b2117c1c78309009200ac3b480e30ef900ae02483090056126402c845f00ba2cec472405d88be016402e8b2b02161ccc3b7855b0d521a9c40886770ffe1b1c489825b01461b3c446410b88be016402e8b2b10a6165c2cd883509ee140c39a855b0d5220443ff80a3138608342f640a389a621540a1857e80bb2d8c472404980b2042c02480a308be1dc43b4841d0d9a1a0c33c880300b9028e08583090b2e13d40fb8b0a80930164387845f10a6012422f855b02161dcc20e86a90cee200c357868500bb0b3c1dd807307920e92024c59102160c24015845f0b2e166c27a81ff0ab61aa435786b10d0a19c407b80490b8a017414f85970b361ffc0b780a280bb12640cf81d906a20e2c0e08afd048601741ab45c58b2e13d407b82cf14ce287c2ec40a3883a028a0ecc4db058e2b7417d84bf03b2150c30540f795d2137407b40a381460b3c4f083ba8093012412889e11295164601584990e0d042e38a830900b200ac388870f0e2e107424c845f0ab61aa435786a70d62204433b86850d8e19c454988350b221c24363859b106a20e43ff8677083a29942e2814502161f022c8c72f059205921adc3bd09a215f2184c71500b2117c1c7835b165616443b28b3b0ece1dac2ad86a90d5e1a9c34586850d8e1b5444a8ab302d60c244ec86110c8221f40d18167099e04e430e459186b60164595845f071e16443b9877916c6156c09bc6a90d5e1a9c33b868b0d0a1b1c36a8895156605ac18489d90c22190443e8167099604dc218459186b600ac22f855b0932117c35487130ffe19dc1ee850d09ee13f456a87328ac323d438943bb859e095444d87d886b70f7402c802b0932117c1ad84c509ba03e42ad86a90cee1ffc2b083bb0ed51586262884487771dcc39c874904ba2baa1adc3dd11a10c1603983a681c71dc43bb84f7060a165c45880e2805700ac38a4271840e1e7212fc4d10e8e1e24546402b80b200ac38740ab859e1582015c059093a1a3401580ab078e1364002858f06a20d5c1c08a4681571a3401580ab03ef13744a58ae900e60382055c45f0d1a02ac58986a70d8e165c27a8b0a83bf20fc38240ab80b21274346802b03be02ac38841df89b60b1c1978271078a0bea055c68d00560f7405584dd01f32ba458240ab80b21a34015845f01561c0407c86ef16721aa435786a70ffe20e434286c702822a4c44440ab88be2d3c22f80ab0372157207ccafd07ba03e4582819d171503e60ef8ae88157117c357868501f210743538059093a0a5c0fb85950156112418485f10c6a0d6c2ee41f78d1a00ac1ee859909ea299c07bcad315d100ae02c849d08be00ac07b876503ee156c35386c70b36218c14f41f78ee61d0c14b845f0ab62e7435486a70d6220443ff86c70ce2244c54685970b36266c26884d302de192a0b1c29f0b3503de01580590d1a127422f816301ee156c35386c710c62f1a07bc4d9000a164414b845f01ee1bcc2ad86a90d4e1ac433b86c70ce2)) (q (ReplayFast.packedGroup 6 0x166385830500b2111c431818b165605943a187650ede1dcc263825a831701642238863093e05943a187650eea1dcc5cf8333085a186c32b866d0d9626744cd8893128620a40d2894510e505963848059088e218c38b870f02ca0f9c38c416587721eac0b286e70e32170c32b86590fd21ffc16f416587721cec4b58165112504ee16683a480b30c1422381f90276113438487110552122402c86e70e321c4c36b83e70076062a298c1c5071101661dc83330f3a29a432b868100b20f9c3bd87030e76108c412405990ea016439d444d8d36111a154c3330ee62cc43bc84230ab217cc22688a10f2904ee244813b103a135c29885bf0912067c15488690aa9185e27a8364831729ec49340c9840a16641868943107e140c444878d003a1b142f186170bb603240f4818a908b1e045b187730e561dac3c08a7d0e0120f619983b90cd5209613e8ada888f1c2c412844709ea2efc2d987c50c0e2b8a223c447104a1c6427a8b6709ae2c2a417c1c90add05460a88a56904b1c241998447060a1c64244820d0e2e0ee4552481d891226ba406c4891305200e33887e391721b5a3e4c3ff0f87086c2d347c1803e0ffc1c6449b870a126c54d47b98a4219d60988663859e130a223c4470bbb16e452b83cb079a2bec343858a888f0c14388870b0e121c1438787170e3225ac420416590520f9c3d583330cc6107450585eb0bba111c105866f0cea0592182c5b30c0e1ee41ff8b7880ff0b34182807e8bfb1d2c2fe87810d920ee447447b98b662efc3d9c7930b4d00fe01f89e28f3b0ee43f487ff0cfe28ba34ec5b70f3a181c57289c90d391e762db85a70c0e2722091c127024605cc08347958dce1ba23c4c5bf0386067c4ac840d017e24ea3b8c5530e8f241c2a646e7838a0e1450946b78b661a7628c85a48d23071c48e420d8b721224106450d8b72125c2864673892a0e1447b4669833203ac27d45c9866a17222c3c58712b90e5e19a83968c6317dc318466384fe20f22c3c5871181192e2308a9282d70ff40b5463b88fe215a31ac0bf104918c60ac8b068c23008c56c42d785ae0afa2fbc15914b113ee0e08aba818b0fa40628414846313ec07f844a8317062c118413b89ae04ea2f8c6630e51170e36b803b133905461e583cd0f4e1a1c2c581510b4315544ab8330841b0834273884a816f168c2d386070a3202da2bacab702490cee19d85c28a8716d42b742a98b7e15d40cf82a90aa914c626b843b087a09444d641b383661b5a0a7c14f0aa914360e3856e89f3024c06044f384f60c8c15940b7816e0092278c7410f921d12275c2f905e2155224ec46b0df1113659886bc881f272c1a143bb87460e841298b6c868322d40d6433796ce1c62173c73509ee1cea143c74509ee1d2a106c4f10419096e1dc8ac083a70b8c17341b98e1e10743884113859a19a202ec0b10176019a015c05d005606e412d83fd07fe074c089852904c3242401241d38056074c0dcc4e70371096e02e802b03a6044c29485a283a714dc08941b98b6213ca0bdc4eb106601cc1fa416b859a01fc0bd879481c70b340b540d983621eb202ec05d0e2901fe4a5813a80bb00ac22f83bb00ba16dc19b81d300fe1d943a0874f0ece0ccc2ad869f0d5101fe02e886300ba00ac10981d308be16dc2ad86a71076186435786850d521ffc33b833707762cac03f80e301b2096c3b9870103721a4212dc6b711ea1c241a085dc81b3038c10985b708be1264384864b173a0b245d58947118901fe22f855b0d6219c4353883b0d5e1a1431d86a90fd219dc2db8b2b0ede1d143a987790d9e2e5c06c874706660d1412e84990fc61bf440e849d07ba105403f841083a700ac02e85b7066e0eec59581d304b61d943a7845f0ab61aa435786a70d0a186410982610e62126437c81b90ce509862ad86af0d0a16dc462827d09ea13e422685a907ba098212dc45f04b60a1c3548b12850f0174015821304b6074c2db808d07762cac22f840f0ee61c042ad86af0d0a0a1c24ec5a909ea22da207c02b042616dc24e83fd07fe103c012449d8a1a13d42d4440f80560bb62db829d8a32293a12dc1d3005601742db808d066e0eec595845f0932067c2ad86a90d5e19dc3ff86851006084c12d87730e721d5c46188c484c31ee448a425b91ea22341d481e5048a0d440e0838a83a70eec38940e38e7a2b843ab405d83a601741dd845f01c5074e015816995ea1e9c27781f5112d03663b3876f0e8a1cd43a981d304fa097414e840f01b10176015845f02d2126459c86a70c321abc34286a9052e017419b808d067e0eec12d82610ed5096e22f83bb02d2126419f82970e261c3c59c86a90ffe096c47a4169805601740b4828787fe0ff4360416988be0174046855b07761c4c38b86af0d0a00ac02e833707762cac22f871102d21cc43a7869d0bed05a635487ff0cee117c47a86b705c605a202ec02b0b620eec22f805d01c71c4c38b855b0d521ffc3c4870e80bb00ac07185a107f20ffc1fe83dd0b6214dc2a285310a860eec595845f067e22b435486af0d4e1a1430c805d052e12644b3877104c31c4c37389670c22096e3ff86771682223417180870ffe223433b8a6102862d042f2863104c1017635786851656117c389871100ba1cc43a785f704fa245427c87b90899017622f87170f061aa43ff80050c6a) (q (ReplayFast.packedGroup 6 0x1ddc3b4877d0dfe23d4238838d0d7d181e06988ee84c30c141ee83fd07fe181c2888261004a16dc2d8845702ee2954079810d098a153c19182230f061c3c31e8727098e1caa111c7770ed2131c3be410d8e0a1c543c1855f0d521abc35386770ffe175c30c870f0c7a19d438b85650e0e1c4c3768299034e2234111810c8c7b18f433ac46d08de1bc231ecb130e2e1ac433884190d4e186435487ff0e26069c112888c85cf2ba41e2839b025a064419882e703c5181e1ff83fd0112110413680ed15ca1f442fec10116210e364088b130e29038e3dc80e315ca0e32077c31501dd17ce1fe83ff049e09b22e1c5b312e9167e28887c481c70ff428f80e286bb1afc3ff865906ba205a2c3c3830391156612884c28a63291c0f14523948600c2158c27d01f606dc01d868915b501fe02c807f0a460ffc10d87c913ca24b42d7828780ea086c1ff801f07460a1c158892a8a4701fc2d98bbf0c0e009228ec525125d13c610c8ad6862b148c18a42e78bee153a054c0a9096101fe02c81fd05ce007c03f83fb08fa1e242df847d0206116c14288190a6215ba173c05908fa0b9a21ec8cd0b2d0b9e28e807e83fb016403f847d0aaa17741ee81fd0a1223cc13d82e707f60b3c2f384bb0752131438c843d0e11137e102872a887b10f436584dd8ffe15f438b443d907e1c5c545871e85cf137401241fd80b2177403f8587003e0b9c12985e7056207f409989ec85cf016403f8587003e01d405f83fb0bba11f42aa83dd08aa116c17384f502060e9415d825109be15642cb86cb0ffe1a2c38b843d09e1161e23e851d8a3a155618d831f08a91476206829104d9137628e867482ef05dc0b9845688a704bc26e84bc86db114c2a7428783fa0e8a03fc05908fa0db42ee828700b211f424e80bb00ea01fc0ff8b7b074e0e8c1d4825308aa219422d87f709ea1c2426f85550ab31dec3b6841f0bf915562cc870b0e1e1b3436583330bd610b43dd44df88fa110421d810f0a5615ba03fc05908fa01fc02c8387093b09b440f87c708ad0eee25480a90b310a1e02c847d050e0db62898315851e1152143c36d0b7e177402c847d050e0c54158855504da009414281970a2a1dc21b6c5dd00b211f4143831505ce094c07783a70a2a01cc22b83db02e60be4178854e862b0e841d1807504a609b2143c287062a252a173c5dd0562016423e845b08aa145455b813300ea07f40f14287870e28ec012426d88b62adc22a425f85ce1cca10ec4230955063e19988a0820b2174082873082fb1d3c3988765104a1be2082c49d0ec902de01d86d8815704bc26f84c0811311040ab843a80b3016404483f90b6602da044c0590112241405540d78ee61c0407d88e281930a1c3a1408980b202ac2ac858704be063c1ee85bf126a0fec044804507ee1c5c08285d9041e065c06481850ee205f406b809905f224020bec20f03aa078412283a50ad6094c1b740c9841e13d40be80c903ca08740f140c996b203242cb408980b202ac2ac818f0b7e24d41fb84890bb2083c0cb898310d2154c136817d013202240e8418f8156161c02c83bb0562097c2df8935031e084410786b4831f16fc2aa80d7008a063c1b883a7051a075c3cb425f8b0e016412f836d09b623421b6c05906da0eea2c3c8630155156649b80aa8aab008400f807501de04cc17581d086db0f6c18ac0730fe505462dd8587106d039624b836c8193210c0a840ab81ca01642ee80c901560a7c4228719062a0f740b186cb0ffe10f429acba30e8110f61dc82de862b0de4141836a853f125413489828157016407285dd0156097e16785d90a1e287a055cabd0155061e2aa854b02ee06820b2c7310e660b9c53e86f081cb1c6407280c90e0a081438886ed0e0e0cdc38980fb08d6166445886d481cb03243848059062a059438b80e507ba1c3c388870704be271a072c705077220fc56586cd0d9619e43ff83c30e221bb438781b90e0e216c2688a2701ca1f6a0b2c5b9053d032602c849701920de41b6816507f6011449040c981921c620a8c5810afe1b3c2638b468193061c24b8151087a1c4438481090b861c5c06486cb089b1ffc16f443d8e221c2402c849706da0544084843d07ba1c5c1dc80c90da219c429a443d80b20eec1d4871701921b2c3ff857d04bf131446840c981921c12091c0f102450326387841d0e0e118c3c5825f09a603220a8c5b902a10b7e2be820d8e26131c38741878e32016424b836d041a061c1bc82df02ca0f7421e81639102058a21ec7050da219c438485c30fc50b7e134881c830f1c4402c849706da083421e82df0d961b4436987ff0d1619c42ed85f3035e0c5410683bb075205942b48705089a081420d82330646061c2aa8553098a20cc27a857d00e61de41d384230b3d0b7e02c82df062b207426b8251062a2ecc2ec83a6887b016421e849706da0b7c36985db0ab117ce1ee85350e12170e1dc87168ab32b3c0068705089a06cc1028233030e049407988868a6b1054382844d81961b5a16fc88107ba083402c83bb056207f416f8371031e0e9c1278073088f20cc21d443d923a125c1b6800d103a135c12883150976041c29a812486db071c42342df93b6011400f80bb12550aa631e889484b71dbc53e86fc83f306c437641a58876163c1368afa831703ac21e416586d60db412989db074d) (ReplayFast.packedGroup 6 0x2363858169018a00ac0c2808d0e4a1c9c21187830be102360468123036a157c3ce86a8824700e43b98123028a07fc0da855f0d4e20ec0be861911b10236046815f0e561c9c3918ae1100222420afcb2b02f5051628b85ac8247000c08680e3850e0092062c70b007214442d68169030a03140718a0901e61e0c2af86a70c3207fc0d340e3821a144401c85ad0436117c01281ff0246038c39387671176222c237846d0d521b9437e87350fd200240a240e3821a144401c85ad0436117c01281ff01c61c8c4458ae108de11b436c86bf0dde1c6c0048651028b0a2419682b504ae28ba071c511021a00e42d6821b004a0bf419981ff036a22ec44580830d521a9c3f487ff0c3220ec1dc80e30b0222642be81e7099a173c3d185fb005a00f40d4412388be00e428885ad03fe000c3b58aef111611b4374873900120a241968abd056903160b48713030a156c35487e90ffe031439583b90b0222642be8085099a2bb2062c55b0d52061406284750f3a1c5a062c55b0d521fa435886710d4e18643ff80390a2216b410d81ff021a0e3c09183b9145e0f0c2c08899018a15f43df81e7099a06d417e80130b9e17943d186430bf60b5c0a2815f084e172c0d4415f8d66176c354868b144e12c4016815f138105160da817e8247156c35487e90d66176c353883b0c3219dc19981ff02461dac01281b501c6132417e89fd0322237c5318409028a263c2e7878d0c4605840f6822c8323097431d8738830b000c384417d84fe05f207fc0ff0402069a0bfc4a1140105f61f289b2821b00e4086417b836a2802046c08d14321c92046c08d0ee505c63e980eb0035038e1f48a0680732b943dc8038809b0ee435486a70d6220443f4883b0ce2244c44c89b3132a104420a82ff009900fe19986a90d4e174c41d8425136600fc4ca403985da00e2050cafd048900e61fe80030a3200e402c86b70b6611f40bf8175103211643b882a110c10136050804d019900e638a83f900721c2a046cb9d073d00e606e800307ba1c24046829702ba1aa435386b10fd220ec33889b3132a00e41dc8a2f0822105417182ff06520284272403980721c5a046c71507f21c2c04680dd8f06157a046c0dd000600e4046870900561aa4353883b07f20f74199879d0d79037638a8003007202341ee83f90e120cec3c182c916d62e742af88a3175500e610c803915e902361fe83ff011a11d4136824f14aa260a046c08d00ce1472046c003011a086443c87090e261c5c38784c70772111c1c6408d8902088a01cc7a7073600e2001c0e30005022e12983a68007000c04682610115023618280dd00ce05ec416408b80060c1404581710752023419d871482f31a342af417182fa0e82045c0030219019e23f802a800703741338ae501ba019c24589a5088202241c08ae906ae291c0768195000616dc10a852280072ba41ab8195135200a418283f901ba08640f181cd02f2000c38a40678a32019c2db8a4e80cf022c1e484e101162ba40c88399073614641fc808d01ba0c1410c812d0d5a078c0c280f904aa07942fb80f3005609ec2a782a105462c3403381af0e1e1c54487876f0ee6131c30e877281170fe406e8a4506ae005404583a504a603c41d282bb06ae00a406e835107021464182808d043211442d2812902e205e42db86df16fa0734015811f0d4a1c540cc86a90d621a2c300870f0b22171426384ae8a631e0c38a44dd83761b5a238c479011101460e0890c8007066435886010f06124c09280030e161b5c01d805088a30d441ab8381089b26a4298444792ca157c26e86a885c70b8c16e841082471de420f876a81f30a1412a40dd81ba048c285845301f110e64de83a2824703743dc8ae481bb0374182871481df0c8c44f40dd81ba098409180ef078e0ea4137833a81df048c1e38ae9075203ba1cfc76f11ea1d92077c0ef060a00ac044833b8e2e1e0c173c55f089a1aa2130c5b711a9048e06e83a1024605f61d180750871048e06e810d8a3208642d640dd81de0c1401580dd15ca0ff428c821905cd0376182871507fe0ff406e85b70d81037606e8b1f04de01cc12b80ef060a00ac1ff83fd0f06157c35486770fda09ac198801b15ca06442a784c50e222bac38740dd81de0c1401583f901ba0d5c1a8838b005e111a06ec3f9060a03bc015808d07fe0ff41ee835706a20e2c017806100be1c5c091833100360374578819b0aea0cea06ec13502460cc43c1855f0d5e1a1435487ff0cee2cac3f6833b02fa0c54130888d098e1c4453081d3010e0374086433b8336049c0ab854e82471e0c2af86af0d0a1aa43ff8677165600641698123020a05f41308315111a131c3888a61010e04340a180dd81ba174c2f080fb06761bd218ac76f0ea61cd441286fc84c32cac2b0817c83332c0c2af410f8332090c087815a811b16c404642238a4a294a077c0e30a22088c0778a29043613c4240802504c20c5c5084261844603bc47d8a28844703bc1118ae90732144431a8ae5100e04b40c88537030a0014228825484472bd4077848108ea1444182863515ca201c2db85450a6e00141ee845f04c20e7c129845d01e605e408681e3044607942ad87130d521c5c38787ff1119098612a83a508a207840c240ef84c20c54278825101dd0c562f9826184c213c428885ad04360c54012438d8e6e))))) (q (q (q (ReplayFast.packedGroup 6 0x147c290802484930dd41378b0c836706cc382417784fa196c43a4007800e05dc384423985621c2a003c00708fa1c4411c841d0bba1c341d58007092a0924207823904ba1c1a124c1770bba026211dca4d06dd08e61b4870e834329d438241778b720af44374175875609ca04cc70d066a1c22003c5b9000e295a047c021003e149a022ca330e15001e11d84ef0b722444022852f011e16942b7823902ea001c0d0408f847613bc488800706d208ec26c84ef0f4e023c48880990e322cac02a85d30d021c3c38986ed0e2211944bf4099847613bc02285b912ea02640bb81a082a3171c387408f808a16e42b7808f013308e40a8408f847613bc48880070b7215b41be882e808b08ec2778911000e16e42b7823b008a1fbc04780990ce6092401281610a321f12124c687012617dc0e48217049102662dc8045011e08ec27784d90d0e1dc428c80250b721f0c05f811c811f25643de4045847613641b4808f0b7215b42b784ef12221a1c04987a70bee0ea427683cf008a07141be80550ec61c6429a8099040a1c1204ccb2b0b3a229c207825d04bd01162b781c90ada0e24124809907fa00944ac804506e20c443e38552879f13641b48b2b0b7215b42b784ef12221a1c04987a70bee13b41bc838500aa1d8c38c81c9049202641fe81ff004a0cb42a984f50b39023e2dc856f0ada08ec3438093011e13bc48887a706d213642fb83cf039209242528379094621443b844a58712128c2a982a10dbd128e10887cc879f15b42b7837d132e016c02a886504f60a3c3b884f50a221f343b18405018207fc38c859d0fc22662178c9d30eb508ee2dc85890b162bec2dc856f003213ac1e782f10476001c0c3436989ce12242dc836882e706040b9854c89430de4241828b0f220c7c20444918b6a22fa228c70b12d20f9c0018718888f02fc0b04427863e0582209c26f13050f5624a8572855f1c3438287190e161c241f783af15950a9e0e38121001a0a9c157825487a725b441f43638b461694485835f817e009216ac35f06c60f7c35142bd95f616e44024299852615544ee424d870615da029c3090e65001e03f83d30b721c2403f83a907a609341ea8427092e042422387050e1601fc1e981b300aa0ea436b870d053200ec09180cb0e32195c32f865911ee1974301866f0712014c209829708a2001c38985df0c920e4416a82bd0651114626c850b0b16152c1978afa888f01fc28683d2885b297c53a44278fde27a43828719107e200c3684403904e1efc41385a715fe100a1eac3dd00fe0f4c1ea85a30b4e060c10d87bd00490f5638c807f07c61c32126c07f07a6070c0f9895d0b760be41ea8093033e0932212c3e3119510361d689cd12610ace1428267056510261b7822306d509b62aa826c880f084401243ff84a61152174c50909b6153c17484ba87fb2bf4108824887f30a2436f43e98d4e1b1c354865d09450f9628889a087af1cb40018720878311b42ad439f894a0e421cbc015006105be2cb816f0b350db6248854286d3162421d82f510950bde17b835086770d441a982f707ad0c161e082ff899a15f217ec2e306850bb62ab8469116e16545bf42c989ea1662066c99b019a105215ac47b08b50a8e51b83ef0fbd0a6e1d58286853300ec538899c84530ac42ab8228850f0f7c3354273866a22bc53a4269871215b2130c47d10c9052e1bf814a8497139c314423586aa0bd4481420184021d5a10cc7710432054a116c04f02ee14543a3422386d202f4136416d8b92165a016c16d1342010c3e640138ffe1fa419a8a250afa0d0c0a3808505ca173c00985fb0c661a4c016842d04c500b63f4833506860b9432e825d09aa00b401385d3094a0e5a10cc33100320682100c6e904021caa10ac3a90eae0eb42a3874c83bf077c42042018f022cc40ef883e83db1b1c53a41df8d9a22cc3d841cd849e21920c4c6cb0da21b4c3ff86710bb60f0c2be8415083608cc170823507c60fac1f685e103121bda0dac3ef13650496081845880ab0154092873c83531b243c04191840a1c8202ac1251231013e0bb886080530dd40148355049e06444b1402986ea00a41ee89dd006f093c586402982f60dd42b981af038606a401487190e1e1c1c38b87050dae032c102883f045e1b3436881e703d219e42ff867100aa013c20c841513560a6401b829b0af617844f5842e8353189c363819583be1c620c9c36f032329341b541858752296a0bec17d02ff0dd44b0417d808a02f412789dc82f7125c2dc87fa82d7125c2b9414b8b7e2052087c93d0ec20eac3a44101884e174a031c4850add005e00481c10202067c59084fb004a034c00b815702960554108810e802f00240cf81c1164213ec00b80d30202006c078828504d20ad40b58039049a02ec04a806282d714cc58a4017802e006419780f104e620cc1b682b482d307040048aac82c3101c001840c824b0cd4199874c820304040c9812482bf008c00f8193024a207c1214145838e286a091c339142d02b6056883e81c70ccc4b640ad8d9a06d4355408d899a133c2f2403981a6092a001c00300fe023407180390a2e02b201cc0390ccd043623a845481c7043401287c1021a00e400187930b4e048c2db80e2824700e4518408d811a05ac091810d0f25048e01c808d0a1616b2046c69d011a1c52062c6a91175) (ReplayFast.packedGroup 6 0x30c0d7824100b60dfc2b585a080b7016c16f86bf0d862044338855f07be105202dc77d16622292006c21100ba01d401583a3078a074449183f5029202c41e383a704a207bc1d480c107fa090c01a81af00ae128402383730ad200340e784f3024203cc02d879b0ef9016e2ea82de80af016c02b8354805702c41088075016600ac2f38b1f05860d5c1a880bf15fa074400a814900620184121402b80060fec05880b307ba084403a801f00ba00841d483c715d20f241e2839903de07440a6814907fa090c0d7808f0056040c08b81c30c0e15c4198854f09ea02ec16f86bf0d722044363855f0cf502ee3be878111ce157a047c3a9069215a412a80bb01f20a94150808f0a9d02ee0d7838b038204ca015c0b3048606bc00180bd07ba00ac2df80bb08fe13cc099c179071902ee0d7845b08ae0a1412784f506aa00c40e0838d08e6261c38c402b835e0084001808f0b7e000c015854f066215c402880bb041a1c54578857281771df457780d68163084403a82cf0bce2b74574812f03a102a63bf87770c1202a42cb405d80ba135c044c7a10cfa112202ec26f0162017403a8089017e0fd2044c0890a8602ea05fc01f15d204cc2f3835713da0b0c27240b180ea007c0588ae907ea179c137835705860b3c00d8133012a27b2058c26f016102ee0c6844302b216ea058c4890111017603a80bf07ea09bc044802b017e01d41fa805d04de02242a1835504220e8c05d80b10ac211c42b3834908e20e2a02ec075042202fc1d183f506960d3c044802b08f218042a1800f03960172300c07507460f2401845ff899e13342f043df8eaa2c9c1ef80030ebd17ee4b28714894719c425140cd8cde03322d5c20d0afa1c2c35c86c707ce058a0c4c1890e3d11ce33a84730df10ac62db82b10b5501de03b836e819b05bc48980cc8be70cd41d5864e8b5716ac01245f188ea10222f4c2910219177e1d689310b020e441c9814705b601f45254341825e01bc162801a853712641b241c78536071c2e1429b890a146c14d871700061c3440487050dae12142ef83ad050e1c2a14dc45505360d022efc51b123d145e1b985168bbb067c0e08ab88b5f16bc1e845cf84ce0d422e5c6ab0cdd1726447855a876b1ffc4984301860210521d9c5c9076a0ecc2f445c98b0215f40f484d10bd1155626b8408893b155424e45c7838624ca2e2c48106c915ce470857c8ae3099c01883548a6f0cfc03f44f3890200aa272c095003506462cb81910b310bc617886e1031e1d3a0c8c4e50321128e44e8257082213cc4d9440984de10ea1ebc35306a200bc271843284770dd411d89dc87ab164c388870b0e1a06a4376840914650d0647c849d0f310a6e18d88f884531b0c3388aaa83f311dc21d419386ea2c320c4c3df07ce0f5a0bfc26f088505d623a88668133083449840058392001404c870b02ea1c3403f83750522064a0bac705039200140fc80990e16170c38c81a90dae0e3c00389c50e2e0dd449e8709019605d204cc5c30dae1c140ef8718800b1b5c38280050e12026402c870d039207e406583ab000e122438b856f0b661c640d48175831229d204cc00500b21c3438486ed0e221b5c382870f01321c1c114825d0e1605d42d387188133072404c870b06f20f5204cc00500b2026438687090dae0a6c38240058392128c376870503f2072438880fb0dae1c1c114870b06ea2c340bf85730ae200d429b85b3000a1c640d4870d068229d22ddc14d03c508e638386d704721bb21d7c3ad0672103425388e8830b19dc3ff842f0afa095c0c24013875e004a104c209128116e60f483bf1561149e28185268b4f16cc5df84ed856213b2014c49701ca00a22cec55b0b2326d4354458d86721e1a2bdc383103115de0e489748aeb16cc3f8831306c5158614887f68aaf267c160431786360c5c1d0454d86de0dac021826c8a8f1f342a741738b6e144445f40b582e6040a03bc0b500ed151641a85011441150e23d802a8a6b12040cf8447861e153a1f9c3f30412166a18cc319088d0c161ee88f0850f0ce4143426384c618bc194427187860c142f0827104561662299c8390c961e8a293c2070b3102961f680a50829148e042834680271fa40098a228a3f0dcc4d241658b2605921b0c35906c1147628d84ba8a2f09d434b4515927224c226fc4df0f0114364af836a89db257c3d94065805e0e0c032436197260d8443a803b0db513961f782050e3d138619986550abd12c6199884d0abd0136353804d0d8e05ba252c02f07920d4a212c3830ae5104e1d68424881322d43d643d187a207d43d289110b110f462c683d112910e2623b84128533120c1c441fd83fa0a641488408893b02fc24e44a386fe0f52200c927112a0f7413d89dc86bb24dc1ae43cf8f9a11621aec03700fe05141ba800305671c1405c871883531c14102871881731b5c0ef870a806f0f3c27a807f090a286c0d78145000e1c5c3e682b3080202e401b845a8173000c07984a307ba02e41ae81a90752103a1aec6b90d8e165c375835d0eb106a62be87130352232438744a380ea12861d3825116190ace242807f079e15b429982b2881f2c7c1a84401828a12140018028879f01fc2428145006e11520a2c38302890e262508822824b008c0924063838e018a1b4c48911ed0af62b68a150ae10ac62008acc84e7)) (q (ReplayFast.packedGroup 6 0x1b6121853f048d018e075843e80a70ef417f404f8d021b2c200403b897a2b242a84005809e169c002400b921613b2002c70b0016012c002804f00061c34388803b0ce61c1a01dcae70026195a005c00508a2013c36b87110e1620f40c7803b0e0a197c30f800b01761bb40db86ba8017013c001870d08a20cd436b870b031e195c00281b90ba50016029806d000a013c2da809f00f611f402781cb041a01b4029833f00c61144001870d066a0ee455a86bf0d86194432c86710686104412b8323001609ec16a870a813f11f40318053067e09a203dc06308ee014c22881de80db014c0318451090a077c02781c700a6018c22883b900da1c1416f88030d8501b6404804e80c7013c03185b50805018e02781c30b6625ca029c04f0b66018c4cb804f08fa23dc4ba837d038a02ca027c33f013e014c36686510d960cd402783b9068612241dc87ff0cfd014e38c83e3066a013c1dc805300da0d0c12b881d106101b60278053066a0ee403684c511b607e2036c71907c605bc2cb859b066a0ee4498840d0d720c1c3158393014e1e34302834500b3009c03640538e320f8c19a83b90c9a194431586bf0afa16040a3839300fa0e4416d859b0b2e05bc05383070f45013e02c85370e1a013c38c83e3066a0ee403d86cd0d9619443ff865d0afa0b7c2c0839107260b6c24f807d028e014c525407b8e320f8c19a83b90b2e13d403d864d0ca218ac35f83910afa18e416f407b8e320f8c2cb84f5066a0ee403d80b50cca1afc53540b587721c641f1859700f6127c4a1816f066a02d4398876504b22a843c686410cc20b041c8840d0bea135436181470b0102d619a80538f5e014a03dc25f0f5e2cea027c7190a6e1c341f1833500f601641dc8445016a1afc35c86c70c560e4415d804f041a250c2098ac3094e17aa027c5bf08fa24dc28488f313aa12ec26d8977009e040a05ac5bf08fa15f416f84c5126e02d44ea407b80b20cfc03d809f80fe1c3203dc07b0e320ee419a83e3178e045c3d7864d0fd21944315866d0d7e0e4c20a857d0b02027c0a3816f0649045e53a871a80f714dc38683b90e321b2c3ff82df093e16042be81470cba1b34328833507c60e441c982db00fa292c3d7870680b301ec0e7816d092a1c6419f80590e1a0f8c1dc81b5070a065408b870a836b1c6403d81cf011d01ee0da833f02da01640e78405092a1c6438683e30772087c2df86e700f6165c2cd84f503fe231c0ce8197042e15f451284c503ca152c100832f065a08fc1938024842f0cd435f86590e220c2417842018afa13142a5832f065a006c012806f03df011c060407b87c60cd41dc86cd0d9601ec32c87ff05e215f4512835b15d9073e100816d092a1c6419f80590e1a0f8c1bc81ef0852073c24781af042e191c0b1421787c60cd436686cb11661ffc32e82170e4a25ec2ef4217840a1bb43d6871083df05b410b816d0e320cfc02c870d120a07ba10bc719067e016438686e70e221c3c20e83e300560cd44b6416d82da241422881b50906080438c833f077201fc386821711e6083416f870b0d721b1c38983af0b2d085e13d8217098a279c106421795161c2a0dac201053d05b6100829f0532120c2288719067e0ee4385833300fe1c340b681b504f623cc10682ae84030cfc03f89370e1a126c38c81ef87720f8c36b842d0e09077e36b870b0f3a195c0c740db8122036a0b6c6570cb21fa4366816d0689045e36681170da101ee365865d0d9a19441d8834500f60e4a0c9c3f302de1e320bec17d0325073e2e3829e8397146c49740b38a22167c00f80b2838716cc23e85110b86214422b822d0ee2045410c41998b66201a0bcc251087505ae0cf84811299053610b803882930a3448d413391e20a2c1fd826c8253126419782b882430a2419682b6823f0efc3d141178ca2196425140f9892e2a7206bc2eb0975034e2d283190975007e011801f02c102fe4d088f10bde11fc28982228177070c1b640b38b661f1410c831302a502c60978910815f008c08189ee811f02e4382408b852225e2033c1df0cd61c641d6805d80061c3202dc6e30eba0eb4143405784ea260a01bc02f013500360338075001a0f1c2f383a3163e0b0c05f8afb09de163a006c067001a017403a801f00b600dc1ee805701161b2c3ff840f0752182a045c0030e32022c0b1405780ce01d400f80370006016c04783dd0e32003402e802106fe0e0c10080570bce0ea41a482df04aa1ae414a86c701170d742cb810308fa1fd202bc067073209441ab8397017d00de00f807500ce016c04780030e32003402e83a3074e022c1d483c904a2015c38b820d05be1ae401b838301b603040ff85cd055a13d423e8454806f000c16f86b90d8e1c6401b818901532104385403780061c640b1803704c1015e38c80470706015c212816b08be27142d58b3101ad023e2ec808b13b9016e033800d00ba01d400f805b0bb20e8c04583a90fee010c38a868d0331019e1c382cf0bce2ba4097895302b227b202dc00300ba003438a853100ea016c1ee8b3107460ea4173405b8e2a14c43298194805706a42cd400d80ba01d40018211016200ac1d183f5074e022c1d483c7078a07bc15d81d1025205340a48923001a030c06980af09420dc404782450b7e0e2c02d80670bf6047c4f8845509ea13741ef80a8811f) (q (ReplayFast.packedGroup 6 0x3c0708031096a12cc0f181590bee00f4135826f0036074407880950f96143c295852f0a520d4c083856f054e161a01ec35706a2025454f403181c20194018804706aa0d5c03b8383007901de04883d0808f09ac155801a807b0dfc044801908a2011c00784f501c20ea41a483d9058a095418e82950a361c6403b80c31042165a018c0e1001e02243868065003200c41c1809708a2026c052812f0972006c169826b04aa0d443d483a90a1609ec27a871906721c5c2cb86cd0d96232c21e86590bd619740a3870f06ce0e4c210803d00fa1e7a052c1e309821f5c128835081370064385409787a20f5c048c585124a2442032c0e1001e00640328097005e024422480470149024e30681ab016e1c7a032c0e1001e019412884b914920d5a032c00f0a160064070800f00ca0e0c02384c102761c340ea8b6909ea1c6420287630126163c04d87170186165c10d86d081270d24049825501821f3a032c0e1001e130409d801906a6024c03280a58a1601de20280c1163501963868019001e00d428584f50e320a8c3854019801e019400c83750d2e0944127823b16d20dbc1b584a50a1a010c18f840a8033019400c801b0226003c27a826b058a09540a487a916d200c413d82830522009402187d507ba029438c859701ca1b3408286830e1e20ac388401980ca0dd400c82ab06a10066070837500ca01dc0fa812f00321e841ec4077825e078c4a987a104a601da032c375001e038425a863103c6252c00a8a490675003e07b812f026204ec386800f06ea019426280cf00361a5c133826f049e0dbc1b5823b017a00bc4db891104ae1c5c0728931037a1c4435f870f020a10745a940cf85f20bda032c4bb0f0a0b1434b801a801f03dc0f080e1027604c4097800f09761e1416282cb0036009434b8383008e077420280c1012602441ab400f81ee0784070813b02620464012800f049e01943cc80b109c610141ab8191012207ba032c00f049e03dc0988119004a03440f080e10276033c1ab835106fe0e0c14a804701b60192067c00f049e03dc0988119004a0784070813b025e0be406b801b06fe0e0c0498295008e019606081990809003e07b81310232009425b84c501a207840ea80e1027604bc12a826704d6006c0038717019e025c1a48093001e011c15e80c10b661012007c0f90206003c22e806500d202f40d785ad07aa1c62067c229019e00da114c70d008e08a415e83530b66024420280c084530d34228809b018624c4361821b8ce2206a0c8c38307ad046608c84c501a203dc09780e10322093c18d83570b5a0ea448887190e2e114410acacb0e09064607b84b701c204ec10b819103bb16cc2d241918e321c342628405064224c419182288233001c07b84b701a2038409d8717098a1c343ec802f03220464385419184aa0d3415e85b30a7a1014190411984f60c6c2d687190a2a24fa068c0f703c20754070813b0e1a04c4097896f09221c5c228840502320dfc1c1804701a20d3401880910182009416584bb04aa1314147870b03070eb40c140d181c203dc097813b03aa04641c18047092210140f0813101a20d5c0c884bb058a0b2c00d84f90049064607080d106ae0ea407b812f0276075408c8383008e0dfc248840512de1c5c22881e10e1a04c426284b705f2095400d809301820094147870b03070ce4544836081a3038407b812f0276075408c838306fe1244202896f0e2e114438c81e10e1a04c4135834904a2093c3c2801b126e16fc04d810301a2117401283210646150429c818306720d8432c866f1555060e10a88c6823325bc06b826b0f0a060c00d85bf06a6024c2b6853b0231035e1a886a105f2035a0c1c26b0f0a006c2df8a430a7615b209dc131025e0034574802503c2220a07bc663027603dc07084c304a20d441c1844c827703845248183097a138c1ec40f7827603dc0c1c2f905d612fa07bc0e10276292407b413b8ab20d5a07bc453003503860ee80e10276076c0c1891701ee130c12982cb13ba1efc2054183800e076c09d80e10e1a1c5c0c184c3098213d407b84c504361c640c883b50d95060e09d80e1058a094416587bf0d421c641c1808e80cf019c36b413b84261c644b78717036a038438682cb03b6130c26084f5098a104a089c375046903de1398a1c81c303840da813b059a2ba41d38183022503860068003143a03dc070404f88ca0614027419387e2064a111c005042f001c38b420f86a22a7c1ab419b9222173a0adc19b02b504ae307863f02560b5c256420189ae12f446e84bb061e2c620f5c5b115ed02c61e88583016212f205ac5b10169028e2de81f3042628c42d28427014614bc43f41df888e12ea0e7c20b14d900460a386210c8a1a3c0f58011010a020426a834704ba0c020e3c3bd099a15ca0e2c5b7038a0a744af41c58b6e294415840638926018a0c1c31f03060d7a0e1c46912fd06de098812f0682184401241b5841e101a0cac4670ab5044654a81a680af0a1402b847904ea1104416810d056a14b4088405788f2015a0c7c5090a9d0336408807b019905b6354865d0ffe0eb4498839f0b2105ae288816a81a712342aa40bb8cde1afc48984110afa16041708aec816b002c26c850b01a6168a059c51108ea2602053c95900490296290895e813f07044ad407b8d6219c435386c70149) (ReplayFast.packedGroup 6 0x1a7c19e80ff01fa069c10182250f1a0f8420a40978852007c01485b1049607ac002800b07521c2438584510abe138413f827d09621ac433880970821041602e801f00521c5c002806b119d040e03585728113007c0024001804e000200fc1030052157c00f81050b6e00a40d784dd00de067c004849910b213ec53b89c902aa091200fc1050916040c014801f0abe13740378089033e14640b44089891616dc0d7806f033e216417989c90141007e082848b0b6e040c014851107ca02244e4855f003e16a2082c5b7020600a438381950abe1c440b5806e8207071402e80030e2603ec051871681f71c2c22880fa814f157c014401f8052001400f85b709ba01bc0cf814d014d03ee19c816c809b0f9c02640f9802a0472051c1c5014502ae00a80aa81ef0e3c16840f1874a1c32072c3a10e1903861d1870c81bf0f1438640db87921c3206cc3cd0e19035e1ce870c80e301c438640d187361c32039c0730e1901d603a870c819f0f1c38640c985861c32062c3cb0e1902f61fd870c81730b3438640b787ee1c3205ac2cf0e1902ce163870c815f008c11640a58266261204dc48d02e1025e16e8262812711840fb4017890e005a048c5b10165023e23f81208113144c1fc407f892619a203ec3a70e1901de46e8706800b0014298406f800a17ea033c00507bd0196002860880b7001413c4055800a21aa027c0050e51011e00285c0807b00141c54019800a1d52006c0050ed1000e0028029007a02d400c821f001a14c438b88ab000a087c298871100061c343ff89310fba1ffc001870d0b26127c38781e903ce06e426883b30bca1a64230855d0d4e186435786850ba603fc19e80fd1252243c1858506807b00f42858a3b0a3a0ffc12984810206290201ec4c50032000c3868029007a02d438b403d876a0312018c851004900a6002871480332a64382400f8b3a1c7a006c00d03b6003428584d7097606dc00789af088612340c6400f89ae0bba006c4d71709001e25e81b7097500160038717000a003400c800f005224dc2df87130e221c24211814b12e208e2014c705000e003c01484290e2e0834018800d11fe1c5c00c807f00aa043c4744031807a00c407c8019000e1c5c228800f005210a4106800d008e1c64001870d1602060a023c0f9003202e2018c019000e1c5c228800f005210a4106800d0062011c38c816515960dfc1d485ce808f2c0438340318032001c38b800f005210a41068047001a23fc14b803100061c3419c804f0d3e0192027c315076a1a02018c04704fa00a42318297001e003447f80190e32081442082a90d9a1a0c18a4029803200340148719000600c402787650ea20da4003838300b61c5a027c03100521c64001870d0032003c0038b010e2e013c3a7820d0e620ed4032c65715cd013e0038717003200a438c84510062000c3868369070600f419c8066807b00643854031801a00a438c80310032000c02a870d001e001c2d98717021e114400287410e7a2d241b482870dba1a441c286f304ca1cbc23581768063088c3a14029842e0814002800d0032003c014870f043e00c436688b3040a087c00c800d0e2203640478aa30dd900c60068019001e11440b1402980fe1cfc39e8b49109d0066014870f001a1c4400c800f0b4e1c64006804f0df600c401e8029000e1c5c1068b2b09ee03ec2328727176e06140d8861b0d9606b44c68b54809f00c401e800f0052001c38b820d0b4e1c6400c800d1656011c0328727009e1bba032c047000e1c5c01e800f0052083400685a70e320064595820514fa096c2e6859907760ea436686cb05b2296c33c87ff0d16095c2bf8141095610d404380df01d1011e0068710806300f42df8030807b003c01480070e2e0834002800d0b4e1c6403f80c908261cfa018c93502f9006600680290062003c0bd8717041a2cac49b80f90b4e1c4c19b8719035200642e683bb0e1a0ea415d89b1074900a6018826f04922a8c4064019801a1c6400783370825003600684c5003200c413781f880330034007820d042d00360148031071200c400c803d0e1a0034014847d00ca02bc03787fd02c2001c38b84250f9a073422b843901e60ea4023857c80df00c4014806500de006438c80070e2e11f42b48867039a11441a883a9042901be2bd857680cb00c400687cd08fa00a40a585bf00ca154c3b8831102490196018800d08fa00a40cb819d020600945748317079d00f603b80070e2e01bc2be86bf00321c6423e803d043e019201ec0290062003c0e4870f0ffa00f4385401982e60062032c077000e1c5c037857d0d7e196423e803100fa16fc3fd806480fb001c38b841307c601dc23e80290062003c0e487270ffa0ebc3854077800e1c5c037857d0d721b1c23e80310706093447b81a10e3101be003806b875a1c5a014c937000e01ac00c8299006212141ba802904ee07f413786a080d700c40a280190565019638581230dad00f632c803c808f1afc45981b301261c6201ec339024617ac20f86e48063088c384401988fa14442cf85b3177e0d8c2ba81530b86154c18d811508b1003e0038717000a1c2401880e103c200f42608251001e29244c5400f8062078401e84c104a20b1415d808900d6083c3868019001e13d41d483d90b5e1c643b1839514ba165a01ec94b001e00c40378b1a8063)))) (q (q (ReplayFast.packedGroup 6 0x153c191832b0042090c06180d50832006c33788110ab602440294021806e01bc002819f00121204289854f0622005c22880010e3207fc592810d00a5005e004806f000a005c10881b5052612043e68454802f01bc004800b03ca010c00280170c0e120442880fe802f01bc0cf80048023005c01080f280131c4400581e5006e010c0378005035e067c008845f08ce1184383870f001203ec03f816902be153c06a832f0035004600087190e22004438983370ab61abc35386850d8e01c4225401180de000438c800b035e001401b821f093e008c387848d005a1c5c2ad86a90d4e1ac43f487ff0d8e19c45508943039e00442048708802317b41dc80111519008e24f806f00021c6400581af000a087c01187090ab600b435486af0d4e1ac438b87e90ffe1a14363867107722a343258aa1128600e62f680108047000438c800b0086001401b804b043e21c42ad87170d521abc35386b1019a1ffc41c86850d8e19c43258aa1128617b401c802309ea2a14038c1a30b3100e62be8093077e050c181402389a6178403c84bb08a602cc00d400b80021c6400280230072023c04a870f00161c44281850110e2156c38b86a90d4e1ffc41c86c70afe16044a184d3023d002e04a870f00de00140218037004600e4047807109ea002c29a87170b92041204ac06f091a008c01b8408811f00e427a8023006e117c204805388be00dc021806f000a1c3c2368461033e153c3838711065a005a01cc03908be008c0008719006e014c2cb86cd10221024021806f000a1c3c23688910e0e1c44038c0090702023c00b40538046117c01b804308a20ddc204870f08c203f438840398ab61a9c363802300021c6401b800500721c5c0f9858f1506033a01cc55b0d4e1b1c00087190d521ffc01b85790afe16042cc859712860ea403583bf04160f741f585ed0bfe0384389803380ea2c6c00340238e1201bc01b8043000a06bc0cf8023005a1c5c1dc85810d7e1b0c40886710ab6117c01982430c0e030c20d83230a9e03ec3e68707032a1c42019c06f00021c64002819f006e010c0ff81b504222a3c07984f50e0e153c0ca831108aa1c42016c19f0c49008e002802303e61c5a011c70900de000438c8005033e00dc02181af0772160435f86b90d86204436386710ab6117c036845100721c1c01680fb02d20a6c011823d006500e603780010e321afc408855b08be00dc0218005032a1c4401c823d046e2144029406d8b2e03bc208405387ba0f8c0604039833e014c1b281ff00721f32029c6bf0d722044363855b0b32117c30b4037805201bc002804300a61c5c01b870f035e067c034870708da1314084821f07821aa433b87ff0afa15fc1ad8a8d07520efc384806d04ae01c44a5871314c2050c5014071805e0d5a036c42f086e10840a180e880a7067c34385bd00a501a6004849914ee055c093404389ba00a201bc02909ba00dc00281af036a20cc06a81f100d900ce1bd8009008601a40128033012a057a028c07101c1010e021837b00a1027e05c80e480a707ec04f4037898a01bc002819f09ce20cc27484d701421c64389807900de1234002819f0046087c01484dd03761c5c01b885102d2014c3834037800a035438c81af0e16041c36587ff0afa15fc54683a903ca1c2401b83b500e5041e083882880a71c445b38467032a1aa435786a70d621ffc34586850d8e19c4029857f043a08c44a181390605041e0ff8136814306bc2db82130141041625d871281ff295401240c194aa009402180750181033635386c707c60eb406640fd8522153207dc5dd0932067c0c081690a26005a079c499033e008c196854702d103ae03980f081a311d40a78990813311d40e6843a812f025c24680990062029c06880d9018a161400d80eb025a056a068c17901e1029e06881a48133123404c807302f210ec04d82f501c90266246817900f9025e405858b018a2bea048c47b0315023626285f080bb036402e40898b3213fc01a405d818a006a01ac209061a1e32018c0bd016e009200fc58b0b1203143f5400b8b7a1712001c3811025000604480030e0e11fc000801f0052001402e80310e160ce42af86a9001605442e94031800202240018707003e001402e8b170516054405386a90ba60cd43848b0f0a4a1152005c0890006072c383400180ba0224014801f00061c1c23c80570e1200142af83ab0d6219c400583350d521fa41a182e30cba17cc21481cb0e26040400083928017000c383808908f200a400f80050abe1a9c30c83dd08a20a2c22d80f3035600d44a840038062131402e80030052007c002855f0d521ffc498871709ce16c4387815108da1634005870a806301740018029003e00140448511011a0f7422888ed0e2e157c35487ff01321ed4278847500610236014801f000a172c04680890a22017400187130052007c00284110646024438b855f01f61aa43ff85e901310246044851100ba000c00f8029000a23b42d88091100e152c0a88a0f08be16344af870a811b01741d4862900d5022600180290e220234387846100ba022404b8717041a040a04bc05d012e0cd40f58708812f00a4388808d0e1e1184044855d0d521a7c389408d8e22000c389801f0e0a00a402e80970e2e001408284cd099e01ac45d86a90d4e1ac43ff86190ce216040f4808d0bc6) (q (ReplayFast.packedGroup 6 0x6a40a0883f01ea1664186808307ba13d402e857307520384039800703a6178c01a845100660574007400782a2252c003405d8c321b1c22284c709a2178434a89f90a0900f600180590e1e1bb44eb86a70d8e1abc2eb86a90ffe19dc23787190e2e111410f80530ae615fc1d481e5010e0ef44a18a03028600f4063871315e614240ff800b129601cc4fd80ea80a7000c38b84c500a6083202cc70f0dda11bc38c844500b200bc382405980061c3c376846f0e2e040c001821f0e1e1bb44eb881108de1c6438b84d100722ac4576805587c6244a01cc00300d500de098800e8067000c38b855d0d521ffc0a0835b0ae60efc2f085e30d4e1b1c104868b0cee1c4c2b28055011208ac103812a805f000c2ae86a70d8e082435886710d521ffc38b806b07c600dc3fc8a81156205bc4398225134d00360068028802300cc008400d8e120024387800d0006000438b87190e0e0ee42af8aa708da097435486a70d6201ec26984d115621fa436386190ce20d1c4cd80850bc627e43c6400d80121c2400180010e2e1c3c38c8aa70772157c03d820d09a61aa435786a70d621ffc34286c70ce216044cd802f03d20884299800d0e1500be00187170772000438c86b10ce21a9c363899b0d521ffc2c086af0d0a1fa438784c7041a01ec026870b13e600bc3888a93007100ce0cf81c100d1009e039894b0065007e20e85450a65000e014800310e2009c00f405587d613f44c340278006028c38c80030b7a27d4004855f004e00143a2402780121c241f1855f0d4e1b1c2cb84fd02de1aa432e83ab066a17cc4e8807b0202009c3c7401f800616f400f84ef0d0e017442f4041817a09b2010c021017202aa01dc5910abd003e018809f001d00ae24380a480070004001400587560f8c19a86a90d4e1ac403d87e90cba1b1c561867100820e440b783f10aad000e01487190e0a001402a849f000600242af86a70d8e00ec1f9833507c60eac0158ac280ab001426c8059000a1364019805f00aa2d34407405595f6078c09780550b1d017e26c803300850166062804880ab036400d40538a12002a020c3b705f90016002802880570eac1f187f903260fcc302802b0cda1aa420a82270abd00ae19a87e90081001600280dd0d4e1b1c015877b14ea1c9a015c0dd0d521fa4002800300a61d2c19a802b0d3e1dd2029c00501ba1a9c36386a90fd2000c01d802b07c6058a015c3350056139c46b825710ed00ee53a871c800b1c4c38c802b007600142af86a70d8e014c211871108ea06a4164891e80a71c6400280458abe1a9c363804e80771c64022802b09ce014c01d80050abe1aa435786a70d0a1b1c0b180550e4a174c04b82ed0ddd015602980050abe1a9c363887b0e2100ee01d81890e3e038c0b1403b80aa00ec0b14055965a22ec3f3887a80a700ac27388a908ea235c002855f0d4e1b1c027825100a602f4018849d0f9a17f4053818c80a7139c07280d9018a026c04c404f81521c12022c0030e1100ae0158028807b107c265803c805700ac38c40418cba0d1402c89d0805700ac382403d81ce10c2015c0ad0e0a1c3c01580050abe1a9c36388488057000c00287090e26157c35386c70b2a0fb41f583e709fe08ac0448615083e157c35985db0d6219c435386190d521fa433b803d08de00ac0658a27008100f632284c9008a263c2f0803d110a0ca4117825d0a450116265813d0861010e05a807c807b22144c7841a80771b3440880dc805f2b44387402d890200ea015c233027e08ba00ac7b70ba5003e012807501c1000e01481eb0e0a000c2738015000a003c03b87190e22119c2b1801983da1a9a007c00309ce00543888005001e0cdc03b871908ce158c35386c70352166200ac00308ea139c204400383d6000a006c9f30e21000e38c8029000a194c00183e3001a00641b9859709ea00ac0588014805702fc0b14019808a000e00680cf000600641b989b900de0d4a00cc0050abe1a9c363801880070e04001835315f600bc0214023861621ca007c0cf09b2003c2c740198e1606a4414400f80922bea006c71900520034002855f0d4e1b1c015400d87c61c64014800d019e00b41ee870f0e0e11b403f400d801e014c38c8911025e21b40678055009e00640068067004600f202ac0cf000a194c54184f50161014e38c800f019e014c027801900ca019c01e4053801e0114067400f801e13642c78afb00520124002855f0d4e20ec02a873b0eb22b9c3ba850900a50156002855f0d4e1b1c024805515050126059803301e100f619c83d2801f00a438c803d000a157c35386c70ff22a0c2ca8b55178e107c08b846d107e003a022c0050abe1a9c3638044807b01e4021803d06ae075c024403d80f2010c57d81f50d0e295c219803d06a2018402f845100fe117c2398a770a92032417d407f83522c9201ec03d135201241a8407980e601241ab8351005e00f2038c84f0e1501160d48044802b00540fa819a802b076400a819a80df26a4024405589ea014e16284ba8097277c257404984a203c2021c6870b1d00de1f18986805b038407282510091008e02a84bc801300240144021825e254c0da80d703a1005e05c81b4801702d425d40098012002c0f2806f008600140cf8017036a181c07f401780de00242408005033e005c228800b03ca00dc02181af0a26) (ReplayFast.packedGroup 5 0x1bb400f84690e262d9c2ae84230fca2e8200fc01f000e194c016c3e309ae165c27a845301da05fa00ec007003a00e401687190e16253c27a820116cd012601a803d124e00ea016c01d0072001c246802d0e0e1c643888705032a1a9c363826f10f626bc389402d891a09d41b989bb0a2e20cc031843f003604a408d84ea803b001c246819f0e320074385894f09ea2d9c26b88dd03bd007638880230e32067c003848d005a1c1c233819500221aa435786a70d161a143638aa1039e250c00e85d10c26190c00f871316ce108c36a81c7057e21f425484cf02cd00b6003848d0a3d00664f98509147612ec00c830f0059010e1ee83e3004f009c0214007800e00a2001c00309bd011e001805a807b000c598403b80061de201cc003008d00d60018772805f000c3ab402b80060f6a00fc01f004e06d405b8034802f009c00f801701e1007e019802703a204bc00d80b501b603c2003c70f0002001c388802f0e32000c230855d0d4e1b1c35786850d521ffc33b841d0e2e1c1401582090b72007a019c0df09b60122017c023005e11842ae86a90ffe204410f871900660efc16f8055004e02ec05a83dd00f900d605c807c80671c64230841d0aba1aa433b87ff00561a9c36386af0d0a11844a1801e805f001c388402b89a615fc0a18430800f000400340198032152a011c0030e2d006618784ba80231a9c3638a830ff2165435886710d4e1b1c35487ff12620eb4262806c801f157c00180190e550036353833907de0fa45614007801e042438c870f001a00ac00881a9000e11b438386530e0a20fc182804e800f000c382870f0e2e157435486a7010619dc3ff86c70c32050441f8599061a0f7427a805d0ae604441d480e100e6001c0e980e90861004600184810e1e1c5c0cf802f08da014c46780030e0e004436b821f0e2e11141de83bf0abe187435486a70cee1a2c363883b128600cc24f89f30e16114440b894f02de008a019c70f001a0cfc3898151006608ac31685e1028604e40258434806712ac09c8a02805f000c10f870f0e2e11142ae86a90d4e19dc3ff86c70c32014c2be857f0752021c1de8943140604d40a18a610e26142417489f90016006c579807301d607fc25b81d08057000c38c870f0e2e00ac382802f14f2000c387846d0e0e00ac0d487190e2e083421589f300e100be3828719088a00ba015c0030e2e00ac01c88ce8057000c007819f043e120438c870f0e2e0034262820d09a2063c191806b07c600cc236842b0e0e00ac01d870a8067157455886b10ce2105c0408aec801f000c38786ed13ae1a9c30c86c70d521ffc33b846f0e321c5c02c803d0e0a))) (q (ReplayFast.packedGroup 4 0x21440da802500ea01f407080f905d600aa005c50909ae002a002c19f000e000c13b809b0e32157c003805708ea004406d807301d601e407082530081000e0148719002e001400e8709002a000c023401d8e32008c00b80050e12157c35786851022087c1dc87110dda02ec0e183dd07c6009c389400580521c6400b80050e12008c00ac55f0d6219c435386c70d521ffc3f4800708520ee4553807b0b02266c0a387110e0a0f0c29382710bda292c2fc82e5150e0d0c1a380cb0215001600b80150abe1a9c3638709033e087c003848d000a006c02440058abe1ac433886a70d8e127c26b8005003a00d4017803d02de00fa00ec3b9004201b200ac0170e120d640cf8007091a157c35486af0d4e1a143638619003a00d4550801f0076108c49383ed13f2005200fc6b10ce21a9c363849f09ae001400f802187ba009a00fc59700da13d41d480370979007635886710d4e1b1c35786850d521ffc1ac819f00222a341dc84c500f6266c03683dd004e1c4c3888423039e005600a85d10daa113c31b84670501006e026870a802f00a438c8017000e157c01c86a70d8e006c38987110d4e1b1c0d48ab28037080427a80430b2d005e38c801d003e001c2af86a70d8e005c3858b67129d005e26b802d002e00cc01080db0035007e00e87190e22) (q (ReplayFast.packedGroup 3 0xe400880230abe001c23a80170e121c14110870a802f1ac433886a70d8e1aa43ff885114aa00c4012809d00ea03841d4857d0b02266c26281470e121c1413880190e250046003800304ee026c06d805700f2001c13b809b01b611d4008401584ee11d442880d301ee022a002c005004500464288a5500620144012400b8abe004438c4005800e000c002800b08ea219c38c855f043e006c384400b800a001c001855f0d521ffc005808d126100461d6881107c602ea005c05702ea17c441980db00f1001600180050e32001c2af86b10ce21a9c363819f043e11d4008800b0e120ee4553804d098a295403683dd0e16) (ReplayFast.packedGroup 2 0x9000200a400880030e32008c1f183ad0abe002c35481bf00261c22001c7190022001400780070006015c13b8011000a00e423a8445001a21440578331002a086427a8413098a03440c3400d875a157c03d86a9076a003438540118e3200140228007000605d438c8003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268766 : (runProg 6 (evenMask 217) (s2268766,get4 s2268766 0) p2268766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h44 h48 h56 h58 h59 h61 h64 h89 h93 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u29 := (R u93 Z1428 93)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R u121 (R u93 (R u89 Z1249 89) 93) 121)
  have u91 := (R u121 (R u93 (R u89 Z1255 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have u27 := (R (R (R Z4048 u26 26) u90 90) u91 91)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1640 97)
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R u27 Z1539 27),Z2425,Z3437⟩,⟨(R u6 Z647 6),(R (R Z1768 u3 3) u33 33),(R u120 Z2680 120),Z3786⟩,⟨Z931,(R u7 Z1967 7),Z2823,Z4046⟩,⟨(R u71 Z1155 71),Z2264,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4167⟩⟩,⟨⟨(R u71 Z312 71),Z1588,(R u57 Z2497 57),Z3598⟩,⟨(R u7 Z691 7),Z1830,Z2701,Z3837⟩,⟨Z1000,Z2005,Z2847,Z4093⟩,⟨(R Z1210 u72 72),(R (R Z2323 u105 105) u125 125),Z3247,(R Z1210 u72 72)⟩⟩,⟨⟨(R Z496 u3 3),Z1632,(R (R Z2591 u113 113) u122 122),Z3663⟩,⟨Z735,(R (R Z1875 u5 5) u33 33),(R (R Z2751 u113 113) u125 125),Z3877⟩,⟨(R u6 Z1073 6),Z2122,(R u120 Z2901 120),Z4116⟩,⟨Z1418,Z2346,(R Z3313 u112 112),Z1418⟩⟩,⟨⟨Z569,(R (R Z1715 u2 2) u33 33),Z2649,Z3733⟩,⟨(R u1 Z804 1),(R u6 Z1921 6),Z2786,Z4025⟩,⟨(R u7 Z1116 7),(R (R Z2193 u44 44) u59 59),(R (R (R Z3076 u44 44) u58 58) u59 59),Z4138⟩,⟨(R u93 (R u89 Z1471 89) 93),(R u48 Z2384 48),Z3372,(R u93 (R u89 Z1471 89) 93)⟩⟩⟩,⟨⟨⟨Z187,Z1544,(R Z2431 u112 112),Z3472⟩,⟨(R u70 Z661 70),Z1778,(R u120 Z2684 120),Z3792⟩,⟨Z951,(R u7 Z1976 7),(R u120 Z2833 120),(R (R Z4052 u26 26) u90 90)⟩,⟨Z1168,(R Z2271 u112 112),(R (R Z3205 u122 122) u125 125),Z1168⟩⟩,⟨⟨Z421,Z1595,Z2541,Z3619⟩,⟨(R u7 Z703 7),Z1836,(R Z2721 u61 61),Z3859⟩,⟨Z1004,(R (R Z2034 u8 8) u56 56),(R u120 Z2886 120),Z4099⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),Z2329,(R Z3261 u125 125),(R (R u27 (R Z1345 u25 25) 27) u59 59)⟩⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u91 91),Z1637,(R Z2615 u59 59),Z3691⟩,⟨(R u48 Z755 48),(R u97 Z1889 97),Z2759,Z3881⟩,⟨(R u70 Z1086 70),Z2154,(R u120 Z2905 120),Z4121⟩,⟨(R (R Z1422 u90 90) u91 91),Z2362,Z3320,(R (R Z1422 u90 90) u91 91)⟩⟩,⟨⟨Z579,(R u97 Z1722 97),Z2656,Z3756⟩,⟨(R (R Z866 u2 2) u26 26),(R u70 Z1935 70),(R u120 Z2791 120),Z4030⟩,⟨(R u7 Z1126 7),Z2214,Z3097,Z4150⟩,⟨Z1497,(R u48 Z2389 48),Z3378,Z1497⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u93 Z1563 93),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3519⟩,⟨(R u70 Z670 70),(R u97 Z1786 97),Z2688,Z3811⟩,⟨Z980,(R u71 Z1991 71),(R u120 Z2837 120),(R (R Z4057 u26 26) u90 90)⟩,⟨(R u120 Z1193 120),(R Z2297 u61 61),(R Z3210 u122 122),(R u120 Z1193 120)⟩⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),(R Z1611 u64 64),(R Z2563 u58 58),Z3635⟩,⟨(R u71 Z720 71),Z1841,(R Z2726 u61 61),Z3863⟩,⟨(R u93 Z1045 93),(R (R Z2059 u72 72) u112 112),(R u120 Z2890 120),Z4106⟩,⟨(R u27 Z1380 27),Z2336,(R u120 Z3292 120),(R u27 Z1380 27)⟩⟩,⟨⟨(R Z551 u44 44),(R u97 (R u65 Z1673 65) 97),Z2630,Z3710⟩,⟨Z768,(R Z1902 u69 69),Z2770,Z3885⟩,⟨(R u70 Z1097 70),(R (R Z2164 u105 105) u122 122),(R u120 Z2909 120),Z4126⟩,⟨(R u93 (R u89 Z1455 89) 93),Z2374,Z3328,(R u93 (R u89 Z1455 89) 93)⟩⟩,⟨⟨Z610,Z1730,Z2663,Z3762⟩,⟨(R (R (R Z896 u66 66) u81 81) u90 90),(R u70 Z1946 70),Z2796,Z4036⟩,⟨(R u71 Z1139 71),(R (R Z2222 u105 105) u123 123),(R (R Z3101 u122 122) u123 123),Z4155⟩,⟨(R u93 Z1510 93),Z2396,Z3385,(R u93 Z1510 93)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u93 Z1575 93),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3572⟩,⟨(R u70 Z679 70),Z1812,(R u120 Z2692 120),Z3824⟩,⟨Z987,(R u71 Z1999 71),(R u120 Z2841 120),(R (R Z4062 u26 26) u90 90)⟩,⟨Z1200,Z2304,(R (R (R Z3233 u59 59) u61 61) u64 64),Z1200⟩⟩,⟨⟨Z481,Z1618,Z2583,Z3652⟩,⟨(R u71 Z727 71),Z1851,Z2742,Z3873⟩,⟨(R u6 Z1065 6),(R u57 Z2076 57),(R u120 Z2897 120),Z4111⟩,⟨(R u27 Z1384 27),(R u48 Z2341 48),(R u120 Z3301 120),(R u27 Z1384 27)⟩⟩,⟨⟨Z560,Z1704,(R Z2643 u113 113),Z3719⟩,⟨(R (R Z789 u72 72) u112 112),(R u6 Z1914 6),(R u120 Z2781 120),Z4019⟩,⟨(R u70 Z1103 70),Z2170,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z4131⟩,⟨(R u93 Z1462 93),(R Z2379 u112 112),Z3337,(R u93 Z1462 93)⟩⟩,⟨⟨Z633,(R Z1745 u66 66),Z2676,Z3778⟩,⟨Z905,(R u70 Z1951 70),Z2818,Z4041⟩,⟨(R u71 Z1148 71),Z2257,Z3158,Z4160⟩,⟨Z1522,Z2420,Z3412,Z1522⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R u27 Z1540 27),Z2427,Z3439⟩,⟨(R u6 Z648 6),(R u97 Z1774 97),Z2681,Z3787⟩,⟨(R (R (R Z945 u67 67) u81 81) u91 91),(R u7 Z1968 7),Z2824,Z4047⟩,⟨(R u71 Z1156 71),Z2265,Z3198,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 Z313 71),Z1589,(R u57 Z2499 57),Z3602⟩,⟨(R u7 Z694 7),Z1832,Z2703,Z3840⟩,⟨Z1001,Z2011,Z2849,Z4095⟩,⟨(R u27 Z1327 27),(R (R Z2325 u105 105) u125 125),(R (R Z3258 u123 123) u125 125),(R u27 Z1327 27)⟩⟩,⟨⟨Z507,Z1634,(R (R Z2592 u113 113) u122 122),Z3670⟩,⟨Z739,(R u97 Z1883 97),(R (R Z2752 u113 113) u125 125),Z3878⟩,⟨(R u6 Z1074 6),(R (R Z2138 u44 44) u58 58),(R u120 Z2902 120),Z4117⟩,⟨Z1419,Z2348,Z3317,Z1419⟩⟩,⟨⟨Z574,(R (R Z1716 u2 2) u33 33),Z2650,Z3735⟩,⟨Z845,(R u6 Z1923 6),Z2787,Z4026⟩,⟨(R u7 Z1118 7),(R (R Z2194 u44 44) u59 59),(R (R (R Z3078 u44 44) u58 58) u64 64),Z4139⟩,⟨(R (R u93 Z1478 93) u125 125),(R u48 Z2385 48),Z3373,(R (R u93 Z1478 93) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u27 Z1552 27),(R Z2432 u112 112),Z3491⟩,⟨(R u70 Z664 70),Z1780,(R u120 Z2685 120),Z3803⟩,⟨Z973,(R u7 Z1977 7),(R u120 Z2834 120),(R (R Z4053 u26 26) u90 90)⟩,⟨(R (R Z1186 u8 8) u56 56),(R Z2274 u112 112),(R (R Z3206 u122 122) u125 125),(R (R Z1186 u8 8) u56 56)⟩⟩,⟨⟨Z428,Z1599,Z2542,Z3620⟩,⟨(R u7 Z706 7),Z1837,(R Z2722 u61 61),Z3860⟩,⟨(R (R Z1025 u5 5) u29 29),(R u120 Z2040 120),(R u120 Z2887 120),Z4100⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),(R u48 Z2330 48),(R Z3262 u123 123),(R (R u27 (R Z1346 u25 25) 27) u59 59)⟩⟩,⟨⟨Z527,Z1638,(R Z2616 u59 59),Z3696⟩,⟨(R u48 Z758 48),(R u97 Z1890 97),Z2760,Z3882⟩,⟨(R u70 Z1089 70),Z2156,(R u120 Z2906 120),Z4122⟩,⟨(R (R Z1423 u90 90) u91 91),Z2363,Z3321,(R (R Z1423 u90 90) u91 91)⟩⟩,⟨⟨Z580,(R u97 Z1724 97),Z2657,Z3758⟩,⟨Z884,(R u70 Z1940 70),(R u120 Z2792 120),Z4031⟩,⟨(R u7 Z1127 7),(R (R Z2217 u105 105) u123 123),Z3098,Z4151⟩,⟨(R (R Z1502 u26 26) u29 29),(R u48 Z2390 48),Z3380,(R (R Z1502 u26 26) u29 29)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u93 Z1564 93),(R u48 (R Z2457 u44 44) 48),Z3524⟩,⟨(R u70 Z674 70),Z1789,Z2689,Z3817⟩,⟨Z981,(R u71 Z1993 71),(R u120 Z2838 120),(R (R Z4058 u26 26) u90 90)⟩,⟨Z1194,(R Z2299 u61 61),Z3211,Z1194⟩⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),(R Z1612 u64 64),(R Z2565 u58 58),Z3641⟩,⟨(R u71 Z721 71),Z1846,Z2729,Z3864⟩,⟨(R (R Z1053 u69 69) u81 81),(R u57 Z2067 57),(R u120 Z2893 120),Z4107⟩,⟨(R u27 Z1381 27),Z2337,(R u120 Z3295 120),(R u27 Z1381 27)⟩⟩,⟨⟨(R Z552 u44 44),(R u97 (R u65 Z1679 65) 97),Z2639,Z3713⟩,⟨Z771,Z1905,Z2771,Z3886⟩,⟨(R u70 Z1099 70),(R (R Z2166 u105 105) u122 122),(R u120 Z2910 120),Z4127⟩,⟨(R u93 Z1457 93),(R Z2376 u112 112),Z3331,(R u93 Z1457 93)⟩⟩,⟨⟨(R u93 Z616 93),Z1731,Z2667,Z3763⟩,⟨Z898,(R u70 Z1947 70),Z2797,Z4037⟩,⟨(R u71 Z1142 71),Z2251,(R (R Z3102 u122 122) u123 123),Z4156⟩,⟨(R u93 Z1511 93),Z2398,Z3386,(R u93 Z1511 93)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u93 Z1576 93),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3574⟩,⟨Z682,Z1818,Z2693,Z3830⟩,⟨Z989,(R u71 Z2002 71),Z2843,Z4090⟩,⟨(R u120 Z1202 120),Z2306,(R (R (R Z3234 u59 59) u61 61) u64 64),(R u120 Z1202 120)⟩⟩,⟨⟨(R u27 Z484 27),Z1624,(R (R Z2588 u113 113) u122 122),Z3656⟩,⟨(R u71 Z729 71),Z1852,(R (R Z2747 u113 113) u125 125),Z3874⟩,⟨(R u6 Z1067 6),(R u57 Z2080 57),(R u120 Z2898 120),Z4112⟩,⟨(R u27 Z1385 27),(R u48 Z2342 48),Z3303,(R u27 Z1385 27)⟩⟩,⟨⟨Z563,Z1705,(R (R Z2644 u113 113) u123 123),Z3721⟩,⟨(R (R Z791 u72 72) u112 112),(R u6 Z1915 6),(R u120 Z2782 120),Z4020⟩,⟨Z1105,Z2181,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4133⟩,⟨(R u93 (R u89 Z1465 89) 93),(R Z2381 u112 112),Z3339,(R u93 (R u89 Z1465 89) 93)⟩⟩,⟨⟨(R u6 Z638 6),Z1746,Z2677,Z3780⟩,⟨(R u27 Z907 27),Z1952,Z2819,Z4042⟩,⟨(R u71 Z1150 71),Z2258,Z3178,Z4161⟩,⟨Z1523,Z2421,Z3417,Z1523⟩⟩⟩⟩,⟨⟨⟨⟨Z161,(R u27 Z1541 27),(R Z2429 u112 112),Z3443⟩,⟨(R u6 Z650 6),(R u97 Z1775 97),Z2682,Z3789⟩,⟨(R (R (R Z948 u67 67) u81 81) u91 91),(R u7 Z1971 7),(R Z2829 u56 56),(R (R Z4050 u26 26) u90 90)⟩,⟨Z1158,Z2269,Z3200,Z1158⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1590,(R u57 Z2503 57),Z3613⟩,⟨(R u7 Z695 7),Z1833,Z2706,Z3854⟩,⟨Z1002,(R u48 Z2016 48),Z2850,Z4096⟩,⟨(R u27 Z1328 27),(R (R Z2327 u105 105) u125 125),(R (R Z3259 u123 123) u125 125),(R u27 Z1328 27)⟩⟩,⟨⟨(R (R (R Z521 u67 67) u73 73) u91 91),Z1635,Z2594,Z3689⟩,⟨(R u48 Z749 48),(R u97 Z1884 97),Z2753,Z3879⟩,⟨(R u6 Z1076 6),(R (R Z2140 u44 44) u58 58),(R u120 Z2903 120),Z4118⟩,⟨Z1420,Z2360,Z3318,Z1420⟩⟩,⟨⟨Z575,(R u97 Z1720 97),Z2651,Z3737⟩,⟨Z849,(R u6 Z1924 6),Z2788,Z4027⟩,⟨(R u7 Z1120 7),(R (R Z2195 u44 44) u59 59),Z3095,Z4147⟩,⟨Z1481,(R u48 Z2387 48),Z3375,Z1481⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u27 Z1553 27),(R Z2433 u112 112),Z3512⟩,⟨(R u70 Z667 70),(R u97 Z1783 97),(R u120 Z2686 120),Z3806⟩,⟨Z976,(R u7 Z1978 7),(R u120 Z2835 120),(R (R Z4054 u26 26) u90 90)⟩,⟨Z1190,(R Z2275 u112 112),(R (R Z3207 u122 122) u125 125),Z1190⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),(R Z1609 u64 64),Z2547,Z3632⟩,⟨(R u71 Z714 71),Z1839,(R Z2724 u61 61),Z3861⟩,⟨(R u93 Z1032 93),(R u120 Z2043 120),(R u120 Z2888 120),Z4101⟩,⟨(R (R u27 Z1347 27) u59 59),(R u48 Z2332 48),(R (R Z3263 u123 123) u125 125),(R (R u27 Z1347 27) u59 59)⟩⟩,⟨⟨Z528,Z1639,(R Z2618 u59 59),Z3707⟩,⟨(R Z760 u8 8),Z1892,Z2761,Z3883⟩,⟨(R u70 Z1093 70),Z2158,(R u120 Z2907 120),Z4123⟩,⟨(R (R Z1424 u90 90) u91 91),Z2365,Z3325,(R (R Z1424 u90 90) u91 91)⟩⟩,⟨⟨(R (R Z601 u5 5) u29 29),(R u97 Z1725 97),Z2661,Z3759⟩,⟨(R (R (R Z892 u66 66) u81 81) u90 90),(R u70 Z1941 70),(R u120 Z2793 120),(R (R Z4032 u26 26) u90 90)⟩,⟨(R u7 Z1129 7),(R (R Z2219 u105 105) u123 123),(R (R Z3099 u122 122) u123 123),Z4152⟩,⟨(R (R Z1506 u26 26) u29 29),(R u48 Z2392 48),Z3382,(R (R Z1506 u26 26) u29 29)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1569,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3545⟩,⟨(R u70 Z676 70),(R Z1797 u67 67),(R u120 Z2690 120),Z3818⟩,⟨Z982,(R u71 Z1994 71),(R u120 Z2839 120),(R (R Z4060 u26 26) u90 90)⟩,⟨(R u120 Z1196 120),(R Z2300 u61 61),Z3231,(R u120 Z1196 120)⟩⟩,⟨⟨Z474,(R Z1613 u64 64),(R Z2566 u58 58),Z3645⟩,⟨(R u71 Z723 71),Z1848,Z2730,Z3866⟩,⟨Z1057,(R u57 Z2070 57),(R u120 Z2894 120),Z4108⟩,⟨(R u27 Z1382 27),Z2339,Z3297,(R u27 Z1382 27)⟩⟩,⟨⟨(R Z553 u44 44),(R (R (R u97 Z1687 97) u105 105) u113 113),(R (R Z2641 u113 113) u123 123),Z3716⟩,⟨Z777,(R u6 Z1909 6),(R Z2776 u56 56),Z4015⟩,⟨(R u70 Z1100 70),(R (R Z2167 u105 105) u122 122),(R u120 Z2911 120),Z4129⟩,⟨(R u93 (R u89 Z1459 89) 93),(R Z2377 u112 112),Z3333,(R u93 (R u89 Z1459 89) 93)⟩⟩,⟨⟨(R u93 Z622 93),Z1733,(R u120 Z2674 120),Z3775⟩,⟨(R u27 Z900 27),(R u70 Z1949 70),Z2806,Z4038⟩,⟨(R u71 Z1144 71),Z2252,(R Z3103 u123 123),Z4157⟩,⟨(R u93 Z1516 93),Z2399,Z3388,(R u93 Z1516 93)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1585 u91 91),(R u57 Z2490 57),Z3575⟩,⟨Z686,(R Z1820 u44 44),Z2697,Z3833⟩,⟨Z992,(R u71 Z2003 71),Z2845,Z4091⟩,⟨(R u120 Z1204 120),Z2311,(R (R Z3237 u59 59) u61 61),(R u120 Z1204 120)⟩⟩,⟨⟨(R u27 Z490 27),Z1629,(R (R Z2589 u113 113) u122 122),Z3658⟩,⟨(R u71 Z730 71),Z1866,(R (R Z2748 u113 113) u125 125),Z3875⟩,⟨(R u6 Z1069 6),(R u57 Z2083 57),(R u120 Z2899 120),Z4113⟩,⟨Z1393,(R u48 Z2343 48),(R u120 Z3305 120),Z1393⟩⟩,⟨⟨Z566,Z1707,(R (R Z2646 u113 113) u123 123),Z3722⟩,⟨(R u1 Z795 1),(R u6 Z1918 6),(R u120 Z2783 120),Z4021⟩,⟨Z1110,Z2185,(R (R (R Z3074 u58 58) u59 59) u64 64),Z4134⟩,⟨(R u93 (R u89 Z1466 89) 93),Z2382,Z3341,(R u93 (R u89 Z1466 89) 93)⟩⟩,⟨⟨(R u6 Z641 6),Z1754,(R u120 Z2678 120),Z3782⟩,⟨(R u27 Z913 27),Z1958,Z2820,Z4043⟩,⟨(R u71 Z1152 71),Z2259,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4165⟩,⟨(R Z1533 u90 90),Z2422,Z3425,(R Z1533 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1543,(R Z2430 u112 112),Z3469⟩,⟨(R u6 Z653 6),Z1777,Z2683,Z3791⟩,⟨(R (R (R Z950 u67 67) u81 81) u91 91),(R u7 Z1974 7),(R Z2830 u56 56),(R (R Z4051 u26 26) u90 90)⟩,⟨Z1163,(R Z2270 u112 112),Z3204,Z1163⟩⟩,⟨⟨(R u1 Z373 1),Z1593,(R u57 Z2506 57),Z3614⟩,⟨(R u7 Z700 7),Z1834,Z2712,Z3858⟩,⟨Z1003,(R u48 Z2022 48),Z2858,Z4097⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),(R (R Z2328 u105 105) u125 125),(R (R Z3260 u123 123) u125 125),(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u91 91),Z1636,Z2600,Z3690⟩,⟨(R u48 Z752 48),Z1886,Z2758,Z3880⟩,⟨(R u6 Z1077 6),(R (R Z2143 u44 44) u58 58),(R u120 Z2904 120),Z4120⟩,⟨Z1421,Z2361,Z3319,Z1421⟩⟩,⟨⟨Z578,(R u97 Z1721 97),Z2655,Z3739⟩,⟨Z858,(R u6 Z1925 6),(R u120 Z2790 120),Z4029⟩,⟨(R u7 Z1122 7),(R Z2196 u59 59),Z3096,Z4148⟩,⟨Z1496,(R u48 Z2388 48),Z3376,Z1496⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u93 Z1562 93),(R u48 Z2437 48),Z3517⟩,⟨(R u70 Z668 70),(R u97 Z1784 97),Z2687,Z3810⟩,⟨Z979,(R u71 Z1988 71),(R u120 Z2836 120),(R (R Z4056 u26 26) u90 90)⟩,⟨Z1191,Z2276,(R (R Z3209 u122 122) u125 125),Z1191⟩⟩,⟨⟨Z460,(R Z1610 u64 64),(R Z2562 u58 58),Z3633⟩,⟨(R u71 Z717 71),Z1840,(R Z2725 u61 61),Z3862⟩,⟨(R u93 Z1039 93),(R u120 Z2049 120),(R u120 Z2889 120),Z4102⟩,⟨Z1375,Z2335,Z3291,Z1375⟩⟩,⟨⟨(R Z550 u44 44),(R u97 (R u65 Z1670 65) 97),(R Z2620 u59 59),Z3708⟩,⟨Z766,(R u97 Z1895 97),Z2762,Z3884⟩,⟨(R u70 Z1095 70),Z2161,(R u120 Z2908 120),Z4125⟩,⟨(R (R Z1425 u90 90) u91 91),Z2372,Z3327,(R (R Z1425 u90 90) u91 91)⟩⟩,⟨⟨(R u93 Z609 93),(R u97 Z1727 97),Z2662,Z3760⟩,⟨(R (R (R Z895 u66 66) u81 81) u90 90),(R u70 Z1944 70),(R u120 Z2794 120),Z4035⟩,⟨(R u7 Z1130 7),(R (R Z2220 u105 105) u123 123),(R (R Z3100 u122 122) u123 123),Z4153⟩,⟨(R u93 Z1509 93),Z2394,Z3384,(R u93 Z1509 93)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1570,(R (R u48 Z2459 48) u64 64),Z3550⟩,⟨(R u70 Z677 70),Z1799,(R u120 Z2691 120),Z3823⟩,⟨Z986,(R u71 Z1997 71),(R u120 Z2840 120),(R (R Z4061 u26 26) u90 90)⟩,⟨(R u120 Z1198 120),(R Z2301 u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u120 Z1198 120)⟩⟩,⟨⟨(R u27 Z477 27),Z1617,(R Z2567 u58 58),Z3651⟩,⟨(R u71 Z726 71),Z1850,Z2736,Z3868⟩,⟨(R u6 Z1063 6),(R u57 Z2074 57),(R u120 Z2896 120),Z4110⟩,⟨(R u27 Z1383 27),(R u48 Z2340 48),(R u120 Z3299 120),(R u27 Z1383 27)⟩⟩,⟨⟨Z556,Z1693,(R (R Z2642 u113 113) u123 123),Z3718⟩,⟨(R (R Z787 u72 72) u112 112),(R u6 Z1912 6),(R u120 Z2780 120),(R (R Z4016 u26 26) u90 90)⟩,⟨(R u70 Z1102 70),(R (R Z2168 u105 105) u122 122),(R u57 Z2926 57),Z4130⟩,⟨(R u93 (R u89 Z1460 89) 93),(R Z2378 u112 112),Z3335,(R u93 (R u89 Z1460 89) 93)⟩⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z1736,Z2675,Z3776⟩,⟨Z902,(R u70 Z1950 70),Z2817,Z4039⟩,⟨(R u71 Z1146 71),Z2253,(R Z3104 u122 122),Z4159⟩,⟨(R u93 Z1517 93),Z2419,Z3390,(R u93 Z1517 93)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1587,(R u57 Z2493 57),Z3579⟩,⟨(R u7 Z688 7),(R Z1823 u44 44),Z2700,Z3835⟩,⟨Z999,(R u71 Z2004 71),Z2846,Z4092⟩,⟨(R u120 Z1207 120),Z2317,Z3245,(R u120 Z1207 120)⟩⟩,⟨⟨(R u27 Z493 27),Z1630,(R Z2590 u113 113),Z3661⟩,⟨(R u71 Z732 71),(R (R Z1874 u5 5) u33 33),(R Z2750 u125 125),Z3876⟩,⟨(R u6 Z1071 6),Z2117,(R u120 Z2900 120),Z4114⟩,⟨Z1394,(R u48 Z2345 48),(R u120 Z3308 120),Z1394⟩⟩,⟨⟨Z568,Z1710,Z2647,Z3724⟩,⟨(R u1 Z798 1),(R u6 Z1920 6),Z2785,Z4023⟩,⟨(R u7 Z1113 7),(R (R Z2191 u44 44) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4137⟩,⟨(R u93 Z1468 93),(R u48 Z2383 48),Z3353,(R u93 Z1468 93)⟩⟩,⟨⟨(R u6 Z644 6),Z1763,(R u120 Z2679 120),Z3784⟩,⟨(R u27 Z916 27),(R u7 Z1965 7),Z2821,Z4045⟩,⟨(R u71 Z1153 71),Z2263,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4166⟩,⟨Z1534,Z2424,Z3434,Z1534⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)
