import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16040943847) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 3457353) (lf 55528894275619) (lf 55528894275619)) (node (lf 105015911211163) (lf 128655343566906) (lf 105015911211163) (lf 105015911211163)) (lf 52233044189211)) (node (node (lf 1302673) (lf 70926621024313) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 3285391) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 17248542909) (lf 15101321435)) (node (node (lf 10268893331) (lf 17249067257) (lf 10268893331) (lf 10268893331)) (node (lf 16040452267) (lf 15436128358) (lf 16040452267) (lf 16040452267)) (lf 7047028807) (lf 13134568226422340206628)) (node (node (lf 12684894365) (lf 3424547) (lf 12684894365) (lf 12684894365)) (node (lf 135802505339063) (lf 15704342545) (lf 135802505339063) (lf 135802505339063)) (lf 16040730831) (lf 61030211084363))) (node (node (node (lf 1597587) (lf 9372022478413690945710) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 3277139) (lf 125906229469349) (lf 125906229469349)) (node (lf 11658900734477227884572) (lf 126458065109076) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 122060556427418)) (node (node (lf 1319057) (lf 8523833403) (lf 1319057) (lf 1319057)) (node (lf 102816082649251) (lf 3506553) (lf 102816082649251) (lf 102816082649251)) (lf 1153025970829394080) (lf 9371954918371161129118)) (node (node (lf 88520954929301) (lf 3162371) (lf 88520954929301) (lf 88520954929301)) (node (lf 1450153) (lf 12080021511) (lf 1450153) (lf 1450153)) (lf 120410416455883) (lf 1062975421309026468)) (node (node (lf 10805829783) (lf 3162411) (lf 10805829783) (lf 10805829783)) (node (lf 31339772715033) (lf 125354526933016) (lf 31339772715033) (lf 31339772715033)) (lf 15101206733) (lf 130307900334283))) (node (node (node (lf 581639) (lf 15906513073) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 3211615) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139100905971869) (lf 138553498501216) (lf 139100905971869) (lf 139100905971869)) (lf 68725987057693)) (node (node (lf 12013723795) (lf 140754468700348) (lf 12013723795) (lf 12013723795)) (node (lf 4094009381) (lf 3506559) (lf 4094009381) (lf 4094009381)) (lf 15235342531) (lf 1153045214564941984)) (node (node (lf 50031738740763) (lf 3227913) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282388643) (lf 15435874311) (lf 12282388643) (lf 12282388643)) (lf 6241755211) (lf 135805324288167)) (node (node (lf 10805829785) (lf 3359031) (lf 10805829785) (lf 10805829785)) (node (lf 101717107875993) (lf 136350717116456) (lf 101717107875993) (lf 101717107875993)) (lf 6241820693) (lf 68726792478797))) (node (node (node (lf 1286289) (lf 1666398938913718322) (lf 1286289) (lf 1286289)) (node (lf 8486322024707295297670) (lf 3506533) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292335) (lf 139654889193596) (lf 12819292335) (lf 12819292335)) (lf 139103322218701)) (node (node (lf 117108525670547) (lf 141304358756543) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719403) (lf 12080685108) (lf 3288719403) (lf 3288719403)) (lf 1026932878448541828) (lf 15772459235)) (node (node (lf 981886983952629915) (lf 3227925) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103915996881045) (lf 12214255633) (lf 103915996881045) (lf 103915996881045)) (lf 15906611405) (lf 66527500738601)) (node (node (lf 6644129827) (lf 3162431) (lf 6644129827) (lf 6644129827)) (node (lf 34638710399003) (lf 12214403126) (lf 34638710399003) (lf 34638710399003)) (lf 135254830006422) (lf 15906676909)))) (node (node (node (node (lf 548871) (lf 17114718439) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 3260747) (lf 55528894341157) (lf 55528894341157)) (node (lf 855787295844155546) (lf 14227767368) (lf 855787295844155546) (lf 855787295844155546)) (lf 52232909905947)) (node (node (lf 1433735) (lf 141303956185273) (lf 1433735) (lf 1433735)) (node (lf 58827026554915) (lf 3359091) (lf 58827026554915) (lf 58827026554915)) (lf 12819243169) (lf 15101321423)) (node (node (lf 100615985488019) (lf 2105599) (lf 100615985488019) (lf 100615985488019)) (node (lf 8781505959783715651750) (lf 16644087928) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7047028745) (lf 130307766132963)) (node (node (lf 14832607389) (lf 3227941) (lf 14832607389) (lf 14832607389)) (node (lf 105015642742935) (lf 16912449553) (lf 105015642742935) (lf 105015642742935)) (lf 14966972615) (lf 59930564976683))) (node (node (node (lf 73733) (lf 16040960177) (lf 73733) (lf 73733)) (node (lf 8412526037914533249156) (lf 3424597) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16980091067) (lf 139652204838996) (lf 16980091067) (lf 16980091067)) (lf 1810525)) (node (node (lf 1543675923) (lf 2072701) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 3375485) (lf 837765199746654370) (lf 837765199746654370)) (lf 4765294659) (lf 6510321745)) (node (node (lf 101715631349909) (lf 3227907) (lf 101715631349909) (lf 101715631349909)) (node (lf 3557187619) (lf 12482723847) (lf 3557187619) (lf 3557187619)) (lf 129207314784459) (lf 61029942616103)) (node (node (lf 12819095707) (lf 3309867) (lf 12819095707) (lf 12819095707)) (node (lf 66524279119913) (lf 138548666662936) (lf 66524279119913) (lf 66524279119913)) (lf 5704933395) (lf 131407411765419))) (node (node (node (lf 1630343) (lf 1153052362330144976) (lf 1630343) (lf 1630343)) (node (lf 127004935774371) (lf 3375457) (lf 127004935774371) (lf 127004935774371)) (node (lf 34638576148511) (lf 136354743648356) (lf 34638576148511) (lf 34638576148511)) (lf 123709890978005)) (node (node (lf 29138736029715) (lf 70927023726655) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686315) (lf 57349) (lf 11879686315) (lf 11879686315)) (lf 55530505150531) (lf 1859683)) (node (node (lf 87421711769747) (lf 3244301) (lf 87421711769747) (lf 87421711769747)) (node (lf 6863008549520194945170) (lf 16643981319) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7315497029) (lf 8781695141208057757862)) (node (node (lf 123705863938201) (lf 3522871) (lf 123705863938201) (lf 123705863938201)) (node (lf 12416622745) (lf 102266661453876) (lf 12416622745) (lf 12416622745)) (lf 14765695172) (lf 13429720636300764741676))) (node (node (node (lf 1679517) (lf 16510632114) (lf 1679517) (lf 1679517)) (node (lf 89464347790445215167578120) (lf 3424615) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 17114325151) (lf 8265136760400524181660)) (node (node (lf 117110136316053) (lf 1153061708849987774) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154468903) (lf 12483338298) (lf 3154468903) (lf 3154468903)) (lf 1630279) (lf 15504007363)) (node (node (lf 6241361947) (lf 3277079) (lf 6241361947) (lf 6241361947)) (node (lf 846776247694688404) (lf 589841) (lf 846776247694688404) (lf 846776247694688404)) (lf 6376005711) (lf 136904835916005)) (node (node (lf 12013838499) (lf 3350935) (lf 12013838499) (lf 12013838499)) (node (lf 94905178124558541550665770) (lf 125356540198966) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8120868937) (lf 139104127590573)))) (node (node (node (node (lf 9518817198302440767492) (lf 17114718383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 3490125) (lf 95119098552483) (lf 95119098552483)) (node (lf 33539064504365) (lf 15435874376) (lf 33539064504365) (lf 33539064504365)) (lf 104576584816600607743361050)) (node (node (lf 1695919) (lf 136905708339384) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 3506547) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12685090977) (lf 140202833862815)) (node (node (lf 6715326495144419672198) (lf 17249050873) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879702701) (lf 17046741118) (lf 11879702701) (lf 11879702701)) (lf 50032947060803) (lf 125909316706469)) (node (node (lf 6375612447) (lf 3309863) (lf 6375612447) (lf 6375612447)) (node (lf 9076653869361651925142) (lf 92369177608216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1712209) (lf 109412288176133265261609034))) (node (node (node (lf 1122437) (lf 17248936145) (lf 1122437) (lf 1122437)) (node (lf 30239321546787) (lf 3342681) (lf 30239321546787) (lf 30239321546787)) (node (lf 139100906021037) (lf 128657491050586) (lf 139100906021037) (lf 139100906021037)) (lf 53332555816989)) (node (node (lf 1812127763) (lf 14020102025499227553884) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 3473789) (lf 1417261) (lf 1417261)) (lf 5570617411) (lf 141302345490653)) (node (node (lf 828746454143238280) (lf 3350935) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3691405331) (lf 14227767303) (lf 3691405331) (lf 3691405331)) (lf 129207314768067) (lf 13208364209916567371814)) (node (node (lf 14966841503) (lf 3244337) (lf 14966841503) (lf 14966841503)) (node (lf 11511308765289616048152) (lf 102265856147496) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1744981) (lf 8781713157805590528170))) (node (node (node (lf 684626317392527492) (lf 1153052362061512880) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 100617059360931) (lf 3195235) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216672815) (lf 136354877866086) (lf 69823216672815) (lf 69823216672815)) (lf 121510733455565)) (node (node (lf 46732801155093) (lf 14093889002893577404478) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 139269) (lf 11879686309) (lf 11879686309)) (lf 55531042086981) (lf 6778806307)) (node (node (lf 120407060603027) (lf 3162383) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538930286629) (lf 17046683655) (lf 33538930286629) (lf 33538930286629)) (lf 13758980293) (lf 1908841)) (node (node (lf 1335331) (lf 3359035) (lf 1335331) (lf 1335331)) (node (lf 136901614280857) (lf 123157382692916) (lf 136901614280857) (lf 136901614280857)) (lf 120960574849172) (lf 15906726093))) (node (node (node (lf 385041) (lf 16712130743) (lf 385041) (lf 385041)) (node (lf 128104447402149) (lf 3391851) (lf 128104447402149) (lf 128104447402149)) (lf 140200551866543) (lf 1826911)) (node (node (lf 7822230220957683957892) (lf 70927023841401) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468967) (lf 14228168788) (lf 7449468967) (lf 7449468967)) (lf 12027736542807803314182) (lf 8634112179769926238370)) (node (node (lf 6241361941) (lf 3244315) (lf 6241361941) (lf 6241361941)) (node (lf 34638307581975) (lf 14630469649) (lf 34638307581975) (lf 34638307581975)) (lf 7449731147) (lf 136904835915945)) (node (node (lf 15235080355) (lf 3457347) (lf 15235080355) (lf 15235080355)) (node (lf 105016045559987) (lf 138550679928886) (lf 105016045559987) (lf 105016045559987)) (lf 6510157849) (lf 61030076833871)))) (node (node (node (node (lf 1204359) (lf 140203773485263) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 3211601) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723570860061) (lf 17046683720) (lf 68723570860061) (lf 68723570860061)) (lf 121510733373595)) (node (node (lf 270353) (lf 8389615707) (lf 270353) (lf 270353)) (node (lf 129204361732267) (lf 3408249) (lf 129204361732267) (lf 129204361732267)) (lf 12416589985) (lf 140202699612367)) (node (node (lf 3825410071) (lf 17249018081) (lf 3825410071) (lf 3825410071)) (node (lf 1450159) (lf 10200743943) (lf 1450159) (lf 1450159)) (lf 58829979607107) (lf 130307497435301)) (node (node (lf 4228112407) (lf 3424553) (lf 4228112407) (lf 4228112407)) (node (lf 1515577) (lf 10201137176) (lf 1515577) (lf 1515577)) (lf 12396644407632502292496) (lf 109412288167125515646877738))) (node (node (node (lf 1105927) (lf 15906709713) (lf 1105927) (lf 1105927)) (node (lf 56628540153895) (lf 3490139) (lf 56628540153895) (lf 56628540153895)) (node (lf 16980091061) (lf 125359358771296) (lf 16980091061) (lf 16980091061)) (lf 68725718605901)) (node (node (lf 10134659219) (lf 141304224653533) (lf 10134659219) (lf 10134659219)) (node (lf 7315234859) (lf 3383707) (lf 7315234859) (lf 7315234859)) (lf 13356277955) (lf 141302345490593)) (node (node (lf 32437673631771) (lf 3514795) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550840499) (lf 15033171975) (lf 12550840499) (lf 12550840499)) (lf 1053962173263995074) (lf 128108608643271)) (node (node (lf 53328528777241) (lf 3424565) (lf 53328528777241) (lf 53328528777241)) (node (lf 136901614297269) (lf 123156577386536) (lf 136901614297269) (lf 136901614297269)) (lf 51132995625029) (lf 1941613))) (node (node (node (lf 630801) (lf 1007667) (lf 630801) (lf 630801)) (node (lf 6715398561535624495238) (lf 3375461) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819325111) (lf 138554169589866) (lf 12819325111) (lf 12819325111)) (lf 139103053766813)) (node (node (lf 86321931657363) (lf 141304358953183) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218149) (lf 10201636888) (lf 15906218149) (lf 15906218149)) (lf 125907840311491) (lf 7181459523)) (node (node (lf 120409073901723) (lf 3293455) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464594523139899412) (lf 11274616849) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832771277) (lf 66527500755017)) (node (node (lf 6644080675) (lf 3522875) (lf 6644080675) (lf 6644080675)) (node (lf 136901614182553) (lf 136351522422836) (lf 136901614182553) (lf 136901614182553)) (lf 16510599366) (lf 139104127639757))) (node (node (node (lf 647175) (lf 2023655) (lf 647175) (lf 647175)) (node (lf 6789194545579406164104) (lf 3178861) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371806279240076607646) (lf 69825364451407)) (node (node (lf 30238650327059) (lf 1729453183732744288) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819243183) (lf 15033475168) (lf 12819243183) (lf 12819243183)) (lf 15503843527) (lf 59930162520101)) (node (node (lf 10537361557) (lf 3211553) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579666835849238) (lf 15301640209) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 100949364644900102929465414) (lf 16712016041)) (node (node (lf 1351717) (lf 3211591) (lf 1351717) (lf 1351717)) (node (lf 103916399648923) (lf 119859250413626) (lf 103916399648923) (lf 103916399648923)) (lf 1549304248150851608) (lf 69826438291535))))) (node (node (node (node (node (lf 548869) (lf 17114718443) (lf 548869) (lf 548869)) (node (lf 29140078370853) (lf 3162443) (lf 29140078370853) (lf 29140078370853)) (node (lf 102816351084699) (lf 136351925076026) (lf 102816351084699) (lf 102816351084699)) (lf 51133398278219)) (node (node (lf 1433745) (lf 1693423836756508728) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 3309935) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12819308721) (lf 123710025195727)) (node (node (lf 100615985504407) (lf 141304358969569) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819226791) (lf 15704342533) (lf 12819226791) (lf 12819226791)) (lf 4899528713) (lf 13134550210374361710628)) (node (node (lf 14832378013) (lf 3457315) (lf 14832378013) (lf 14832378013)) (node (lf 101717107859607) (lf 15704662122) (lf 101717107859607) (lf 101717107859607)) (lf 13893198023) (lf 61030211084331))) (node (node (node (lf 1597603) (lf 16040960233) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 3342675) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685107381) (lf 128657088397396) (lf 12685107381) (lf 12685107381)) (lf 999920078253801626)) (node (node (lf 1450129) (lf 8255266907) (lf 1450129) (lf 1450129)) (node (lf 129204361715875) (lf 3539321) (lf 129204361715875) (lf 129204361715875)) (lf 1153025970560958624) (lf 1843297)) (node (node (lf 101715094462613) (lf 3187075) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466419) (lf 12080701492) (lf 1466419) (lf 1466419)) (lf 129206509478091) (lf 1062977070777794724)) (node (node (lf 12819112095) (lf 3195179) (lf 12819112095) (lf 12819112095)) (node (lf 66524279136297) (lf 126454038577176) (lf 66524279136297) (lf 66524279136297)) (lf 1008921229322190992) (lf 130307900334251))) (node (node (node (lf 1122439) (lf 17248886993) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 3277151) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9298010295745849426076) (lf 139653010145376) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 68725718556749)) (node (node (lf 12013756563) (lf 139104060407996) (lf 12013756563) (lf 12013756563)) (node (lf 7315234853) (lf 3539327) (lf 7315234853) (lf 7315234853)) (lf 1017924579749298371) (lf 9445746397716005126304)) (node (node (lf 50031738707987) (lf 3293449) (lf 50031738707987) (lf 50031738707987)) (node (lf 12282388627) (lf 15436144742) (lf 12282388627) (lf 12282388627)) (lf 7315497035) (lf 131407143297191)) (node (node (lf 123705863954585) (lf 3408183) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614297257) (lf 138549740404776) (lf 136901614297257) (lf 136901614297257)) (lf 5704818709) (lf 68726792478765))) (node (node (node (lf 1417361) (lf 2023651) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 3539301) (lf 1384489) (lf 1384489)) (lf 12819292319) (lf 139103322218653)) (node (node (lf 117110136283283) (lf 140203773386943) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719399) (lf 12214255621) (lf 3288719399) (lf 3288719399)) (lf 1026937276495052932) (lf 15369789635)) (node (node (lf 1286173) (lf 3277077) (lf 1286173) (lf 1286173)) (node (lf 846777897163571364) (lf 12215001142) (lf 846777897163571364) (lf 846777897163571364)) (lf 8707854109071898132676) (lf 57731139051561)) (node (node (lf 87650737709102135901454371) (lf 3211583) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 34638576115755) (lf 116560447045686) (lf 34638576115755) (lf 34638576115755)) (lf 6510256201) (lf 16980484301)))) (node (node (node (node (lf 286739) (lf 16040911055) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 3293515) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 846779546229620890) (lf 14630469704) (lf 846779546229620890) (lf 846779546229620890)) (lf 104576584825608357357961290)) (node (node (lf 1695879) (lf 140754200477928) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 3391859) (lf 58827831894059) (lf 58827831894059)) (lf 17248542897) (lf 17114603743)) (node (node (lf 10671546515) (lf 17249067233) (lf 10671546515) (lf 10671546515)) (node (lf 1450033) (lf 16912449541) (lf 1450033) (lf 1450033)) (lf 99135754491495030974873608) (lf 128108474425541)) (node (node (lf 8117414157133615939732) (lf 3309861) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 135802505322663) (lf 16912621692) (lf 135802505322663) (lf 135802505322663)) (lf 16040714439) (lf 61030076801099))) (node (node (node (lf 172037) (lf 17248936169) (lf 172037) (lf 172037)) (node (lf 8412526040113556504708) (lf 3473749) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 103916399665325) (lf 123159932829786) (lf 103916399665325) (lf 103916399665325)) (lf 53332555817045)) (node (node (lf 1812111379) (lf 70926889492573) (lf 1812111379) (lf 1812111379)) (node (lf 1053937981860438178) (lf 3391869) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033730115) (lf 6510321697)) (node (node (lf 6789122479188201341064) (lf 3260675) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187603) (lf 12483354682) (lf 3557187603) (lf 3557187603)) (lf 120410416439491) (lf 61029808365607)) (node (node (lf 14966579355) (lf 3522861) (lf 14966579355) (lf 14966579355)) (node (lf 66524279119897) (lf 139648178307096) (lf 66524279119897) (lf 66524279119897)) (lf 6107586627) (lf 129207851638955))) (node (node (node (lf 40134926082057) (lf 1153052362330144944) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059377319) (lf 3408225) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216705591) (lf 138553766936676) (lf 69823216705591) (lf 69823216705591)) (lf 123709890977997)) (node (node (lf 29139004465171) (lf 70927023595583) (lf 29139004465171) (lf 29139004465171)) (node (lf 11611234469) (lf 1105925) (lf 11611234469) (lf 11611234469)) (lf 55531042021443) (lf 6913040483)) (node (node (lf 102815008792731) (lf 3260685) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482805) (lf 16644104312) (lf 1482805) (lf 1482805)) (lf 7315628109) (lf 9076843046387410583718)) (node (node (lf 15100813469) (lf 3178809) (lf 15100813469) (lf 15100813469)) (node (lf 16711622837) (lf 12080185396) (lf 16711622837) (lf 16711622837)) (lf 120960574849172) (lf 13429788191944845393964))) (node (node (node (lf 1679533) (lf 17114800375) (lf 1679533) (lf 1679533)) (node (lf 89464347826474012186542088) (lf 3457383) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 105015911309487) (lf 9298167940976811278492)) (node (node (lf 117110136348821) (lf 1153061708313116862) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243499) (lf 589829) (lf 4228243499) (lf 4228243499)) (lf 56629748359235) (lf 15504007331)) (node (node (lf 2214830101) (lf 3490073) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163456660) (lf 1187912) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449747535) (lf 128108608659625)) (node (node (lf 15235063971) (lf 3547567) (lf 15235063971) (lf 15235063971)) (node (lf 94905178124558541550665754) (lf 126456051843126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 5704851481) (lf 9298226494919463764140)))) (node (node (node (node (lf 1204357) (lf 140203773485287) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 3359055) (lf 99517145063587) (lf 99517145063587)) (node (lf 33539064504349) (lf 15704342600) (lf 33539064504349) (lf 33539064504349)) (lf 104576584825607806998102042)) (node (node (lf 927837191354318982) (lf 140754200363192) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736881380318609451) (lf 3539315) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 17248526521) (lf 14967070927)) (node (node (lf 1253401) (lf 17249050849) (lf 1253401) (lf 1253401)) (node (lf 11879702701) (lf 139271) (lf 11879702701) (lf 11879702701)) (lf 58829040083011) (lf 130307766132933)) (node (node (lf 2080595991) (lf 3326247) (lf 2080595991) (lf 2080595991)) (node (lf 9076626847213796245654) (lf 98966247473176) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53331750412365) (lf 109412288176133265261609002))) (node (node (node (lf 1220741) (lf 17248936113) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 3359067) (lf 56627600613411) (lf 56627600613411)) (node (lf 139100906021021) (lf 136354072559706) (lf 139100906021021) (lf 139100906021021)) (lf 51133398294605)) (node (node (lf 5570224147) (lf 14020102025499227553852) (lf 5570224147) (lf 5570224147)) (node (lf 3288703019) (lf 3506557) (lf 3288703019) (lf 3288703019)) (lf 5570650179) (lf 123710025212065)) (node (node (lf 828750302635278472) (lf 3416479) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3959840803) (lf 14228185172) (lf 3959840803) (lf 3959840803)) (lf 981897982156300482) (lf 13208337187768711561254)) (node (node (lf 8191210140627843104918) (lf 3309873) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416639157) (lf 11274879016) (lf 12416639157) (lf 12416639157)) (lf 6241820755) (lf 1071986469458493610))) (node (node (node (lf 756683911430455428) (lf 1153051262549885104) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127005338427555) (lf 3260771) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823216672799) (lf 138553901154406) (lf 69823216672799) (lf 69823216672799)) (lf 139103053766869)) (node (node (lf 46732801187861) (lf 14093889002893577273406) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685025453) (lf 1089553) (lf 12685025453) (lf 12685025453)) (lf 97926090784102505085681668) (lf 7181492323)) (node (node (lf 120409073885339) (lf 3211535) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608782372) (lf 17046757502) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832738507) (lf 66527500755045)) (node (node (lf 2617548835) (lf 3391803) (lf 2617548835) (lf 2617548835)) (node (lf 12416524441) (lf 125356405981236) (lf 12416524441) (lf 12416524441)) (lf 120960574849172) (lf 15906726061))) (node (node (node (lf 647185) (lf 17114783975) (lf 647185) (lf 647185)) (node (lf 128104447402121) (lf 3441003) (lf 128104447402121) (lf 128104447402121)) (lf 140200551866527) (lf 69825498701915)) (node (node (lf 1237015) (lf 70927023841377) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 14630469637) (lf 7449600047) (lf 7449600047)) (lf 13893165251) (lf 1876069)) (node (node (lf 6241624093) (lf 3277083) (lf 6241624093) (lf 6241624093)) (node (lf 11437260579666835947558) (lf 14630920282) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6375989319) (lf 16712016101)) (node (node (lf 12013887651) (lf 3195205) (lf 12013887651) (lf 12013887651)) (node (lf 105016045559979) (lf 139650191573046) (lf 105016045559979) (lf 105016045559979)) (lf 8120967193) (lf 61030076833839)))) (node (node (node (node (lf 1335431) (lf 140203773485231) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 3162451) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723570810925) (lf 119860995244116) (lf 68723570810925) (lf 68723570810925)) (lf 122610245001371)) (node (node (lf 401425) (lf 8389615675) (lf 401425) (lf 401425)) (node (lf 102815948431523) (lf 3424633) (lf 102815948431523) (lf 102815948431523)) (lf 855787295642878112) (lf 140202699612319)) (node (node (lf 2214797333) (lf 2105593) (lf 2214797333) (lf 2214797333)) (node (lf 11879686313) (lf 10201653272) (lf 11879686313) (lf 11879686313)) (lf 12175256455500821782594) (lf 1062977070778040516)) (node (node (lf 6375596055) (lf 3457321) (lf 6375596055) (lf 6375596055)) (node (lf 31339772813353) (lf 116558433779736) (lf 31339772813353) (lf 31339772813353)) (lf 123709085573325) (lf 109412288176132714901618730))) (node (node (node (lf 73735) (lf 15906709681) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 3178845) (lf 56628540137507) (lf 56628540137507)) (node (lf 16980091053) (lf 126458870415456) (lf 16980091053) (lf 16980091053)) (lf 68725718605853)) (node (node (lf 10403094675) (lf 139104127525053) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 3408255) (lf 3288703013) (lf 3288703013)) (lf 13624713411) (lf 123709890896033)) (node (node (lf 50029859676187) (lf 3547567) (lf 50029859676187) (lf 50029859676187)) (node (lf 12148170915) (lf 15033491552) (lf 12148170915) (lf 12148170915)) (lf 1679437) (lf 128108608643239)) (node (node (lf 10625473221738958618640) (lf 3473717) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12416639145) (lf 125355600674856) (lf 12416639145) (lf 12416639145)) (lf 51132995624981) (lf 68726792478821))) (node (node (node (lf 368669) (lf 811091) (lf 368669) (lf 368669)) (node (lf 8486285992611741450374) (lf 3391845) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819325103) (lf 139653681234026) (lf 12819325103) (lf 12819325103)) (lf 123709890928845)) (node (node (lf 99516071190675) (lf 141304358953151) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906349229) (lf 11274616837) (lf 15906349229) (lf 15906349229)) (lf 125908377182403) (lf 7181459491)) (node (node (lf 120409073868947) (lf 3326223) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464596172608667668) (lf 11275477032) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906513101) (lf 66527500754985)) (node (node (lf 2886000675) (lf 3178813) (lf 2886000675) (lf 2886000675)) (node (lf 9150418326558640242840) (lf 138550545711156) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 14899789974) (lf 139104127639725))) (node (node (node (lf 385055) (lf 16577781943) (lf 385055) (lf 385055)) (node (lf 8560118009301034123428) (lf 3309933) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12819341497) (lf 69825364451359)) (node (node (lf 10256524826167014998022) (lf 17249067261) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040468655) (lf 15301640197) (lf 16040468655) (lf 16040468655)) (lf 1035941177349128326) (lf 59930430971973)) (node (node (lf 12684861595) (lf 3277089) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579116744491030) (lf 15302008932) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14027448523) (lf 1117020816129425576)) (node (node (lf 24741763391523) (lf 3227975) (lf 24741763391523) (lf 24741763391523)) (node (lf 103916399583387) (lf 123157785346106) (lf 103916399583387) (lf 103916399583387)) (lf 1794139) (lf 69826438291503))))) (node (node (node (node (node (lf 155655) (lf 16040943823) (lf 155655) (lf 155655)) (node (lf 55528357437477) (lf 3195211) (lf 55528357437477) (lf 55528357437477)) (node (lf 855787295844221098) (lf 138550948364346) (lf 855787295844221098) (lf 855787295844221098)) (lf 51133398278171)) (node (node (lf 1695889) (lf 141303956300009) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 3342703) (lf 1400875) (lf 1400875)) (lf 12819308705) (lf 140202833862875)) (node (node (lf 10671562903) (lf 17249067257) (lf 10671562903) (lf 10671562903)) (node (lf 16040452263) (lf 15704563818) (lf 16040452263) (lf 16040452263)) (lf 7047028805) (lf 13134568224772871192612)) (node (node (lf 12684861589) (lf 3178789) (lf 12684861589) (lf 12684861589)) (node (lf 135802102669479) (lf 16643981329) (lf 135802102669479) (lf 135802102669479)) (lf 14966972619) (lf 59930565173323))) (node (node (node (lf 873787397950718084) (lf 17248936173) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 3375445) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685107373) (lf 136353669906516) (lf 12685107373) (lf 12685107373)) (lf 120960977551514)) (node (node (lf 1712273) (lf 8255266875) (lf 1712273) (lf 1712273)) (node (lf 129205167055019) (lf 3187075) (lf 129205167055019) (lf 129205167055019)) (lf 1153024871049330848) (lf 6510338141)) (node (node (lf 88520954929289) (lf 3195139) (lf 88520954929289) (lf 88520954929289)) (node (lf 3691421747) (lf 12214255623) (lf 3691421747) (lf 3691421747)) (lf 120410282221763) (lf 1892455)) (node (node (lf 14966595743) (lf 3244331) (lf 14966595743) (lf 14966595743)) (node (lf 66524279136281) (lf 128653061865496) (lf 66524279136281) (lf 66524279136281)) (lf 6107603027) (lf 130307900137643))) (node (node (node (lf 1237127) (lf 17248886961) (lf 1237127) (lf 1237127)) (node (lf 96218610196643) (lf 3318163) (lf 96218610196643) (lf 96218610196643)) (node (lf 1564735) (lf 126459138850916) (lf 1564735) (lf 1564735)) (lf 68725718556701)) (node (node (lf 801725406134829203) (lf 1153060608667254972) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7315365933) (lf 3178881) (lf 7315365933) (lf 7315365933)) (lf 1613893) (lf 1153045214564843680)) (node (node (lf 10404224882845128286226) (lf 3178765) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550824099) (lf 15704342535) (lf 12550824099) (lf 12550824099)) (lf 7315529805) (lf 9076870068535266394310)) (node (node (lf 15100813471) (lf 3424567) (lf 15100813471) (lf 15100813471)) (node (lf 136901614297241) (lf 139649252048936) (lf 136901614297241) (lf 136901614297241)) (lf 12544200348022960848916) (lf 68726792429645))) (node (node (node (lf 1679505) (lf 2023603) (lf 1679505) (lf 1679505)) (node (lf 89462576903014139050622984) (lf 3359079) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 17114325175) (lf 139103053717709)) (node (node (lf 99516339658901) (lf 1153061708850118878) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 12214902838) (lf 4228259887) (lf 4228259887)) (lf 8412670172895966150788) (lf 15369789603)) (node (node (lf 1946378261) (lf 3211543) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163571348) (lf 12482723857) (lf 846777897163571348) (lf 846777897163571348)) (lf 1695823) (lf 66527500509225)) (node (node (lf 11208532131) (lf 3277119) (lf 11208532131) (lf 11208532131)) (node (lf 34638576115739) (lf 119858981978166) (lf 34638576115739) (lf 34638576115739)) (lf 8120967253) (lf 16980484269)))) (node (node (node (node (lf 548883) (lf 16040911023) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 3342667) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 855786745484361882) (lf 15033172040) (lf 855786745484361882) (lf 855786745484361882)) (lf 104576584825608357357961242)) (node (node (lf 1433759) (lf 1153058410315186360) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 3424627) (lf 58827831861283) (lf 58827831861283)) (lf 17248542881) (lf 15101321375)) (node (node (lf 12282159251) (lf 17249050873) (lf 12282159251) (lf 12282159251)) (node (lf 26941189365801) (lf 16912523388) (lf 26941189365801) (lf 26941189365801)) (lf 1663051) (lf 128108474425509)) (node (node (lf 1302559) (lf 3211559) (lf 1302559) (lf 1302559)) (node (lf 7010591510958326464662) (lf 17046683665) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040845519) (lf 61030076801067))) (node (node (node (lf 303109) (lf 16040927441) (lf 303109) (lf 303109)) (node (lf 8412526040113757855876) (lf 3490133) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 103916399665309) (lf 125358956118106) (lf 103916399665309) (lf 103916399665309)) (lf 53332555817037)) (node (node (lf 3422724115) (lf 70926889492541) (lf 3422724115) (lf 3422724115)) (node (lf 1053944578930204834) (lf 3416479) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5570601027) (lf 106390194929471084095471648)) (node (node (lf 720660063086346376) (lf 3293443) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3959873587) (lf 589831) (lf 3959873587) (lf 3959873587)) (lf 129206509461699) (lf 56631493189671)) (node (node (lf 12819095703) (lf 3178801) (lf 12819095703) (lf 12819095703)) (node (lf 66524279021593) (lf 98967321215016) (lf 66524279021593) (lf 66524279021593)) (lf 6107586579) (lf 1071986469458690250))) (node (node (node (lf 79790579942186610048679940) (lf 1071986469257216176) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 3490145) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216705583) (lf 139653278580836) (lf 69823216705583) (lf 69823216705583)) (lf 139103322218715)) (node (node (lf 46732801122323) (lf 69826438225983) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 1089543) (lf 12684992683) (lf 12684992683)) (lf 55530505183301) (lf 7181475939)) (node (node (lf 120407194837147) (lf 3293453) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834789) (lf 16912449543) (lf 33538661834789) (lf 33538661834789)) (lf 100344827939109294114947140) (lf 9076870068535266164902)) (node (node (lf 15100813465) (lf 3211577) (lf 15100813465) (lf 15100813465)) (node (lf 101716973658265) (lf 116560312827956) (lf 101716973658265) (lf 101716973658265)) (lf 14765695124) (lf 15906726117))) (node (node (node (lf 918828892453732484) (lf 16712130791) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826477860678582280) (lf 3539303) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 105015911309471) (lf 9298154428528259072156)) (node (node (lf 6641530511650192507012) (lf 1148553160883421374) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468971) (lf 1089608) (lf 7449468971) (lf 7449468971)) (lf 56630151028807) (lf 15772442819)) (node (node (lf 4093911069) (lf 3162395) (lf 4093911069) (lf 4093911069)) (node (lf 1499191) (lf 14227767313) (lf 1499191) (lf 1499191)) (lf 5302214727) (lf 16712016103)) (node (node (lf 11476983971) (lf 3391811) (lf 11476983971) (lf 11476983971)) (node (lf 94905178115550791936065562) (lf 128655075131446) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8120868889) (lf 1957999)))) (node (node (node (node (lf 1335429) (lf 131407411994831) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 3490127) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723570860085) (lf 16643981384) (lf 68723570860085) (lf 68723570860085)) (lf 122610379350219)) (node (node (lf 1187857) (lf 8523849851) (lf 1187857) (lf 1187857)) (node (lf 96218878664867) (lf 3252619) (lf 96218878664867) (lf 96218878664867)) (lf 12685025441) (lf 17114587355)) (node (node (lf 13745439023113) (lf 2105597) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879702697) (lf 1105937) (lf 11879702697) (lf 11879702697)) (lf 58829979623499) (lf 130307766132901)) (node (node (lf 4228112411) (lf 3375401) (lf 4228112411) (lf 4228112411)) (node (lf 9076653869361651826838) (lf 100065759117336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 53331750395977) (lf 109411845445267746617638954))) (node (node (node (lf 1351813) (lf 16040730801) (lf 1351813) (lf 1351813)) (node (lf 30239724216359) (lf 3391835) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685058221) (lf 138553095848026) (lf 12685058221) (lf 12685058221)) (lf 68725718605909)) (node (node (lf 3422773267) (lf 14020102025499227422780) (lf 3422773267) (lf 3422773267)) (node (lf 3020251173) (lf 3539325) (lf 3020251173) (lf 3020251173)) (lf 6644392003) (lf 141302345490641)) (node (node (lf 828750302635262088) (lf 3449251) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3959840787) (lf 14630469639) (lf 3959840787) (lf 3959840787)) (lf 1053955576194228418) (lf 13208364209916567142438)) (node (node (lf 53328528793629) (lf 3375413) (lf 53328528793629) (lf 53328528793629)) (node (lf 101717107974313) (lf 116559507521576) (lf 101717107974313) (lf 101717107974313)) (lf 5704933445) (lf 1062978719843958954))) (node (node (node (lf 237585) (lf 1007715) (lf 237585) (lf 237585)) (node (lf 127005875298467) (lf 3309923) (lf 127005875298467) (lf 127005875298467)) (node (lf 11732412989545260630046) (lf 139653412798566) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 121510733455517)) (node (node (lf 83418980732527781374738436) (lf 14093884496544365527102) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906250925) (lf 1187973) (lf 15906250925) (lf 15906250925)) (lf 97926681115941660810297348) (lf 6913024067)) (node (node (lf 102815008776339) (lf 3244303) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608782356) (lf 10200743953) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906480331) (lf 57731273498697)) (node (node (lf 2885984291) (lf 3440955) (lf 2885984291) (lf 2885984291)) (node (lf 16711622825) (lf 126455917625396) (lf 16711622825) (lf 16711622825)) (lf 14966907031) (lf 139104127639781))) (node (node (node (lf 253959) (lf 2089207) (lf 253959) (lf 253959)) (node (lf 128105521160357) (lf 3457387) (lf 128105521160357) (lf 128105521160357)) (lf 140200551833775) (lf 69825498701903)) (node (node (lf 30238247673875) (lf 70927023808609) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702699) (lf 14630821978) (lf 11879702699) (lf 11879702699)) (lf 127007486173379) (lf 59930430972003)) (node (node (lf 85837127663781805736280084) (lf 3522845) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11437260579666835947542) (lf 15033171985) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7449731143) (lf 15638241449)) (node (node (lf 15235113123) (lf 3227973) (lf 15235113123) (lf 15235113123)) (node (lf 105016045559963) (lf 12482838586) (lf 105016045559963) (lf 105016045559963)) (lf 8120770585) (lf 69826438324303)))) (node (node (node (node (lf 1597575) (lf 140203773452495) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 3195219) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570810909) (lf 123159530176596) (lf 68723570810909) (lf 68723570810909)) (lf 122060556427466)) (node (node (lf 663569) (lf 8523833451) (lf 663569) (lf 663569)) (node (lf 129204227498147) (lf 3449251) (lf 129204227498147) (lf 129204227498147)) (lf 1153025970829459632) (lf 17114587343)) (node (node (lf 3825410069) (lf 17249018081) (lf 3825410069) (lf 3825410069)) (node (lf 11879686313) (lf 11274616839) (lf 11879686313) (lf 11879686313)) (lf 12175328513094859710530) (lf 1062977070778040484)) (node (node (lf 6375858207) (lf 3506473) (lf 6375858207) (lf 6375858207)) (node (lf 31339772813337) (lf 119856968712216) (lf 31339772813337) (lf 31339772813337)) (lf 14027448525) (lf 131407546245323))) (node (node (node (lf 188423) (lf 17248919761) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 3277149) (lf 56628540203047) (lf 56628540203047)) (node (lf 16980091037) (lf 128657893703776) (lf 16980091037) (lf 16980091037)) (lf 68725987057749)) (node (node (lf 12013707411) (lf 140754468831452) (lf 12013707411) (lf 12013707411)) (node (lf 4094042157) (lf 3441023) (lf 4094042157) (lf 4094042157)) (lf 15235326147) (lf 1153045214564942032)) (node (node (lf 32437539397651) (lf 3383707) (lf 32437539397651) (lf 32437539397651)) (node (lf 12148170899) (lf 15301640199) (lf 12148170899) (lf 12148170899)) (lf 5436448843) (lf 131407277777095)) (node (node (lf 10805829789) (lf 3506485) (lf 10805829789) (lf 10805829789)) (node (lf 12416639129) (lf 126455112319016) (lf 12416639129) (lf 12416639129)) (lf 46734814781461) (lf 59930565189709))) (node (node (node (lf 630813) (lf 811059) (lf 630813) (lf 630813)) (node (lf 8486322021408760414342) (lf 3424613) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819325087) (lf 138555109113976) (lf 12819325087) (lf 12819325087)) (lf 139103322218709)) (node (node (lf 117108257235091) (lf 141304358887647) (lf 117108257235091) (lf 117108257235091)) (node (lf 8707709976289488486564) (lf 11275378728) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377247941) (lf 106993846205060452603936802)) (node (node (lf 837756402579759250) (lf 3178773) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 99517816152213) (lf 12080021521) (lf 99517816152213) (lf 99517816152213)) (lf 14832738501) (lf 57731273269289)) (node (node (lf 3422871587) (lf 3277117) (lf 3422871587) (lf 3422871587)) (node (lf 1531963) (lf 139650057355316) (lf 1531963) (lf 1531963)) (lf 16510599318) (lf 16980484325))) (node (node (node (lf 647199) (lf 2023607) (lf 647199) (lf 647199)) (node (lf 8560081976655523119240) (lf 3342701) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12819341489) (lf 12913153249393756454942)) (node (node (lf 87421443301523) (lf 141304359002337) (lf 87421443301523) (lf 87421443301523)) (node (lf 11745452199) (lf 15301910628) (lf 11745452199) (lf 11745452199)) (lf 4899528773) (lf 59930162274341)) (node (node (lf 14832345243) (lf 3359011) (lf 14832345243) (lf 14832345243)) (node (lf 101717107957927) (lf 15435874321) (lf 101717107957927) (lf 101717107957927)) (lf 14027448519) (lf 1925227)) (node (node (lf 29139809902627) (lf 3375433) (lf 29139809902627) (lf 29139809902627)) (node (lf 105015911276715) (lf 125356808634426) (lf 105015911276715) (lf 105015911276715)) (lf 52233044189267) (lf 13503516619794991923246))))) (node (node (node (node (node (lf 286727) (lf 16040943791) (lf 286727) (lf 286727)) (node (lf 55528894308389) (lf 3244363) (lf 55528894308389) (lf 55528894308389)) (node (lf 855787295844221082) (lf 139650460008506) (lf 855787295844221082) (lf 855787295844221082)) (lf 52232909905995)) (node (node (lf 1302663) (lf 136905775456441) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 3482023) (lf 58827831877675) (lf 58827831877675)) (lf 17248542905) (lf 123710025195679)) (node (node (lf 12282175639) (lf 17249067233) (lf 12282175639) (lf 12282175639)) (node (lf 16040583343) (lf 16643981317) (lf 16040583343) (lf 16040583343)) (lf 4899512329) (lf 13134568226422339960868)) (node (node (lf 14832345237) (lf 3195173) (lf 14832345237) (lf 14832345237)) (node (lf 105015642841239) (lf 16644186232) (lf 105015642841239) (lf 105015642841239)) (lf 16040714443) (lf 59930565173291))) (node (node (node (lf 1089541) (lf 16040960209) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 3391829) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685107357) (lf 138552693194836) (lf 12685107357) (lf 12685107357)) (lf 122060489179290)) (node (node (lf 1204243) (lf 8255135803) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 3219847) (lf 129205167022243) (lf 129205167022243)) (lf 1597507) (lf 6510338129)) (node (node (lf 88520954912905) (lf 3219847) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959857203) (lf 12214919222) (lf 3959857203) (lf 3959857203)) (lf 129206375243971) (lf 61029942616163)) (node (node (lf 10671579287) (lf 3260715) (lf 10671579287) (lf 10671579287)) (node (lf 31339638497305) (lf 136349643374616) (lf 31339638497305) (lf 31339638497305)) (lf 5704933443) (lf 131407411962027))) (node (node (node (lf 1368199) (lf 15638077617) (lf 1368199) (lf 1368199)) (node (lf 100616656707747) (lf 3342687) (lf 100616656707747) (lf 100616656707747)) (node (lf 34638576148527) (lf 128658162139236) (lf 34638576148527) (lf 34638576148527)) (lf 105180088500219139439820828)) (node (node (lf 1220629) (lf 2089087) (lf 1220629) (lf 1220629)) (node (lf 90673421238059478307651620) (lf 3211649) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55530236715075) (lf 1153045214430625952)) (node (node (lf 10404368998033204142098) (lf 3195149) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550824083) (lf 15704580202) (lf 12550824083) (lf 12550824083)) (lf 6241755205) (lf 9076870068535266394278)) (node (node (lf 10805813401) (lf 3473719) (lf 10805813401) (lf 10805813401)) (node (lf 12416622761) (lf 100067638165556) (lf 12416622761) (lf 12416622761)) (lf 121510330671253) (lf 68726792429613))) (node (node (node (lf 1417373) (lf 1859763) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678582308) (lf 3408231) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 17114325167) (lf 139103053717661)) (node (node (lf 117108525703317) (lf 1153061708850118846) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 12482723845) (lf 7449485359) (lf 7449485359)) (lf 1026937276964839556) (lf 15772475619)) (node (node (lf 4093878299) (lf 3227927) (lf 4093878299) (lf 4093878299)) (node (lf 828761849185206420) (lf 12483436602) (lf 828761849185206420) (lf 828761849185206420)) (lf 5436465227) (lf 15638257893)) (node (node (lf 11476967587) (lf 3309887) (lf 11476967587) (lf 11476967587)) (node (lf 34638576050203) (lf 123157516910646) (lf 34638576050203) (lf 34638576050203)) (lf 6510256153) (lf 139104127590605)))) (node (node (node (node (lf 548899) (lf 17114718415) (lf 548899) (lf 548899)) (node (lf 88255274414894044026257412) (lf 3457357) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548349) (lf 15301640264) (lf 1548349) (lf 1548349)) (lf 104576584825608357357895706)) (node (node (lf 1695903) (lf 140754200477880) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 3473779) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12685090993) (lf 140202833862863)) (node (node (lf 12282224791) (lf 141304224751841) (lf 12282224791) (lf 12282224791)) (node (lf 1369121227842879504) (lf 17046683653) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 58829174317131) (lf 130307497681093)) (node (node (lf 4228128799) (lf 3227943) (lf 4228128799) (lf 4228128799)) (node (lf 9076653869361651925158) (lf 17046839422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8781650092566125297862) (lf 58830516477995))) (node (node (node (lf 565253) (lf 16040927409) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 3178841) (lf 1368103) (lf 1368103)) (node (lf 139100906021045) (lf 126458467762266) (lf 139100906021045) (lf 139100906021045)) (lf 68725987057755)) (node (node (lf 5570207763) (lf 68726792364093) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064422562) (lf 3441021) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6644342851) (lf 123710025212113)) (node (node (lf 828750302635278484) (lf 3326211) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3691405347) (lf 1105992) (lf 3691405347) (lf 3691405347)) (lf 129207314800843) (lf 13208364209916567371846)) (node (node (lf 14966579351) (lf 3211569) (lf 14966579351) (lf 14966579351)) (node (lf 11511308765289750265880) (lf 100066832859176) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 12470404363979179180050) (lf 1071986469458690218))) (node (node (node (lf 79791760533807327459983364) (lf 1153052362329948336) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875314855) (lf 3514795) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216705567) (lf 128658296356966) (lf 69823216705567) (lf 69823216705567)) (lf 123709890977949)) (node (node (lf 29139004497941) (lf 14093889002893577404510) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 1106053) (lf 15906218155) (lf 15906218155)) (lf 55531042054213) (lf 6778806339)) (node (node (lf 102814874558611) (lf 3326221) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661834773) (lf 16912539772) (lf 33538661834773) (lf 33538661834773)) (lf 14027432139) (lf 9076870067985174806694)) (node (node (lf 8264866511433774596240) (lf 3277113) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 136901614280873) (lf 119858847760436) (lf 136901614280873) (lf 136901614280873)) (lf 14295793812) (lf 16980484331))) (node (node (node (lf 253969) (lf 2040055) (lf 253969) (lf 253969)) (node (lf 89464347826477860678565896) (lf 3359083) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551866551) (lf 9298167940976408625308)) (node (node (lf 7822122132367603810436) (lf 2105473) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 14227767301) (lf 4228243495) (lf 4228243495)) (lf 12027628456416746422278) (lf 15772442787)) (node (node (lf 4093878293) (lf 3195163) (lf 4093878293) (lf 4093878293)) (node (lf 34638441930791) (lf 14228267092) (lf 34638441930791) (lf 34638441930791)) (lf 6375989323) (lf 15638257833)) (node (node (lf 12013854883) (lf 3424579) (lf 12013854883) (lf 12013854883)) (node (lf 94905178124557991190806554) (lf 136351656640566) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8120967241) (lf 69826438324327)))) (node (node (node (node (lf 1597573) (lf 131407411994799) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 3178833) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723570860077) (lf 16912449608) (lf 68723570860077) (lf 68723570860077)) (lf 122610379350171)) (node (node (lf 139273) (lf 8389615723) (lf 139273) (lf 139273)) (node (lf 102816082665643) (lf 3375481) (lf 102816082665643) (lf 102816082665643)) (lf 17248526497) (lf 14967070879)) (node (node (lf 1677910025) (lf 17249050849) (lf 1677910025) (lf 1677910025)) (node (lf 11879702697) (lf 1187975) (lf 11879702697) (lf 11879702697)) (lf 58829979639883) (lf 128108474179749)) (node (node (lf 6375596059) (lf 3408169) (lf 6375596059) (lf 6375596059)) (node (lf 9076653868811560468630) (lf 102264782405656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 12396576851988690042896) (lf 109412288176133265261412394))) (node (node (node (lf 1613957) (lf 17248919785) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 3440987) (lf 56628003282983) (lf 56628003282983)) (node (lf 12685058205) (lf 139652607492186) (lf 12685058205) (lf 12685058205)) (lf 51133398294557)) (node (node (lf 5570256915) (lf 14020088513050138345532) (lf 5570256915) (lf 5570256915)) (node (lf 4094009387) (lf 3359103) (lf 4094009387) (lf 4094009387)) (lf 97322144410151951708749891) (lf 123710025113761)) (node (node (lf 1269787) (lf 3482023) (lf 1269787) (lf 1269787)) (node (lf 12282405043) (lf 14630838362) (lf 12282405043) (lf 12282405043)) (lf 1053962173398221003) (lf 13208364209366475784230)) (node (node (lf 53328528793625) (lf 3391797) (lf 53328528793625) (lf 53328528793625)) (node (lf 101717107974297) (lf 119858042454056) (lf 101717107974297) (lf 101717107974297)) (lf 5704933397) (lf 1071985919098699946))) (node (node (node (lf 368657) (lf 1007699) (lf 368657) (lf 368657)) (node (lf 127005875364007) (lf 3342691) (lf 127005875364007) (lf 127005875364007)) (node (lf 11732696719070832476190) (lf 136355146301546) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 139103053766861)) (node (node (lf 83418980840616371656237060) (lf 141304358953199) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12684992677) (lf 10200743941) (lf 12684992677) (lf 12684992677)) (lf 117111747289283) (lf 6913024035)) (node (node (lf 120407194820755) (lf 3260687) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363446580124630417428) (lf 10201735192) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432133) (lf 57731273498665)) (node (node (lf 3422855203) (lf 3506491) (lf 3422855203) (lf 3422855203)) (node (lf 16711622809) (lf 128654940913716) (lf 16711622809) (lf 16711622809)) (lf 16577716375) (lf 130307900350637))) (node (node (node (lf 385031) (lf 17114783927) (lf 385031) (lf 385031)) (node (lf 128104447385737) (lf 3539307) (lf 128104447385737) (lf 128104447385737)) (lf 140200551833759) (lf 69825498701855)) (node (node (lf 30238650343447) (lf 70926889590881) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702695) (lf 15033171973) (lf 11879702695) (lf 11879702695)) (lf 15503777987) (lf 59930162520133)) (node (node (lf 10805813403) (lf 3178785) (lf 10805813403) (lf 10805813403)) (node (lf 11437233557518980268054) (lf 15033573472) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7449862223) (lf 136904835899561)) (node (node (lf 8338730055520019054755) (lf 3342661) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103916399648939) (lf 116560715481146) (lf 103916399648939) (lf 103916399648939)) (lf 1549291054011318296) (lf 69826438324271)))) (node (node (node (node (lf 1335443) (lf 140203773452463) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 3227987) (lf 125905692598437) (lf 125905692598437)) (node (lf 11658617006051033448476) (lf 125358553464916) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 999920078253801626)) (node (node (lf 1187977) (lf 8523833435) (lf 1187977) (lf 1187977)) (node (lf 129205167038635) (lf 3473785) (lf 129205167038635) (lf 129205167038635)) (lf 1153025970829459616) (lf 17114587295)) (node (node (lf 84626873552489231146975240) (lf 2105569) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1450157) (lf 11275395112) (lf 1450157) (lf 1450157)) (lf 12175328519692063703115) (lf 1044961022799544484)) (node (node (lf 10805829787) (lf 3522857) (lf 10805829787) (lf 10805829787)) (node (lf 66524279136309) (lf 123155503644696) (lf 66524279136309) (lf 66524279136309)) (lf 15101206735) (lf 131407546245291))) (node (node (node (lf 319495) (lf 17248919729) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 3342685) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139100905971885) (lf 136354475212896) (lf 139100905971885) (lf 139100905971885)) (lf 68725987057741)) (node (node (lf 10403111059) (lf 140754468831420) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 3473791) (lf 7315267629) (lf 7315267629)) (lf 13624729795) (lf 1013431976714698912)) (node (node (lf 50031738724379) (lf 3211529) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550856883) (lf 15301927012) (lf 12550856883) (lf 12550856883)) (lf 5167996997) (lf 131407277777063)) (node (node (lf 123705863954589) (lf 3522869) (lf 123705863954589) (lf 123705863954589)) (node (lf 16711622839) (lf 128654135607336) (lf 16711622839) (lf 16711622839)) (lf 6241820741) (lf 59930565189677))) (node (node (node (lf 9887797121271134814212) (lf 679987) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322024707362447494) (lf 3457381) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 17114325179) (lf 139654620758136) (lf 17114325179) (lf 17114325179)) (lf 123709890928797)) (node (node (lf 99516339626131) (lf 141304358887615) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 12080021509) (lf 1433647) (lf 1433647)) (lf 954875284410613892) (lf 15504023779)) (node (node (lf 981871590655615122) (lf 3195157) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447573) (lf 12080783412) (lf 103916265447573) (lf 103916265447573)) (lf 15906480325) (lf 66527500738633)) (node (node (lf 6644097059) (lf 3309885) (lf 6644097059) (lf 6644097059)) (node (lf 34638710399019) (lf 102266795671606) (lf 34638710399019) (lf 34638710399019)) (lf 16510402710) (lf 15906676941))) (node (node (node (lf 9961593105864873607174) (lf 2039929) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 3211631) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12819341473) (lf 12913288357932668928030)) (node (node (lf 100615582834835) (lf 17249067261) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226795) (lf 15435874309) (lf 12819226795) (lf 12819226795)) (lf 40136939708425) (lf 13134568226422340206660)) (node (node (lf 10805813397) (lf 3391779) (lf 10805813397) (lf 10805813397)) (node (lf 101717107957911) (lf 15436226662) (lf 101717107957911) (lf 101717107957911)) (lf 14966989007) (lf 61030211084387)) (node (node (lf 55528088969251) (lf 3424585) (lf 55528088969251) (lf 55528088969251)) (node (lf 105015911276699) (lf 126456320278586) (lf 105015911276699) (lf 105015911276699)) (lf 52233044189259) (lf 13503584176538449985582))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x29ba641c307012531f6435890111c9236e375802491af323461e8897113a310462188db18fa320c46d8c8d187a228c6158621191a30f444b8c411906235c44e8c4307ea23ec4754c83991a30f44518c2b196e054c5bb88db112e310457c8c83086201b46678cd38fc622f265bcc8d187a225c620889d18862be45bb88a31856236c46b8b3b196e11c447d8cb5117a10cc218806d0aaa1892668ca65199b2ae44ca48d7991a30f444e8c4311ae2cec5bb88a31856204465b48d791b6323461e889d1886225c62088a318562ddc59d88d711be33442c3862307ea230246bc8db191a30f444e8c43112e31044518c2b16ee2be46668c83086601b466988d70c3a33562aa88bc99a7323461e889d1886225c6648c40999b323461e8897188210c4641c8db191a30f444b8c831881236e6468c3d113a310c44b8c41114630ac5bb8b3b15f2195c32c806d0862236c4328ccd19a2334c66788e899a732dc30b82970811334623984710125333e6468c3d112e310444e88fb1885333646d834716762be41a2802510ca323461e88a31856225c620889d18861a64295862707fe332647d88e891b7323461e88971882228c615865716ee2be432c806d0862227462188db080a0b3c65248db991a30f444b8c41114630ac32b8b7715f219640368431113a310c59d847308e2024c65b8cc911b61f9445f4ccb8dca21a2664c897188222746218cc791f6203c4724cc594b6330e5568a9899832e7c0688bd0997f0dcc3988cbd938e32e65438a6a993b08ec11e8c7198e20042649c1f90e41323664e8c43192632343d487ab054a0a9c5bb8b3b15f221d465c80930b0614b42c285e1004a03044344cb990ea11cc34f88ec993b32e46208c8d19260a94153829f16ee2cec57c889f193a30ac298852f0a520094049806d02b60d1c32c8cba9973323464982a5054e0a7c5bb8b3b15f2225444c8c43185614c42978529004a024c0368cb902b60d1c2398189080d32ee20381b10c4132e66468c93054a0a9c5bb8b3b15f2225444c8c43185614c465b80251963056c3104ca788ba101a64dc93714bd326611c8372991b324c152829f16ee2cec57c8c9b1932310c44a889f188230ac0ac815b02a6024c64687d900da1eb432b858d0c39326664d8c93054a0a7c5bb8b3b15f2329c6208899185605640ad8153196e3264646806d0c3a32b62b087ac994f329c6568c9b19262ddc57c817d08021f646584c9b9936189c615889918821f3c6538c9b0c4e30ac44f8c43113232946204c9b994e324c152829f193630ac44f88991886310465c8cbb0f9e1eb265dc79f11ba22fa65cc8670f4622fc4708406996b101c43288e699372ddc59d8af90c4a32dc62188951882326c32c806c994f324c1528b7716760fec6538c43196a310444c8c2b0c4e32de34d8699012532d66538c4319260fcc5bb8af9195e32c2659c6e710d132c647d880311ce218c3d64ca9924a0042653cc9307f60a7c5bb8af9112a227c6208c2b086632c264dc6570c49324e5bb8af91926326c433840b194e32a46218895113e31046158433086232c63128cab8cae01b2654cca71926326c433840b081a2ddc59d8af908e611c464c80930f6632bc620889918561a643134ca79926326c433840b081a2ddc59d8af9193a310c23984710126148c2978ca69937324c5bb8b3b15f2326c6218cb119321edc654840b08120d141a38cab004932a659d8b771936310c6588c990f6e1ebc6498af9195e32a46208899185614bc0498471193e1032658cc9b1886324c5bb8b3b15f211cc204840d068a0d1c0128ca90f6a32bc620889918561a6c3134caf88661f62654cb7715f214c42938ca7985622646208433086201b264dcc9316ee2cec57c8895113e31046158c9b0a6232742058c9f868a0d1c0124c9d912a31042198c9e99371ed43ec86590c49324e5bb8b3b15f2326c0bd8c9302b2056c6468ca31932310c44a8c9f18821f6464e4ca38f5e1edc16d855500d9324e64d817b16ee2be46158ca31132324a64dcb7715f2326c0ad814f1856227c44c8c4318821f64652c8fb117d326e5bb8b3b15f23234652815902a6326c0128345080a329c3d787b70fb214bc6208093112a32a2652cca502be05f46158899188232b63e788c2994b30ac44c8c41113e310c57c8b3b191a2ddc0a587d91949326e5bb8b3b15f205640a98c8f0a621f643db8c41112a326a655cb77167614c42968c2b0126227c654c4711885329e0d48b7716762be418380931032161c6218c9d112a227c6208c2b02a61f62651cc2b1132310464e8b7715f205ec218806d0aa6328a652c8030f5d328e61588991882227c6218ca191f622f264fcb7715f2225444f8c41185610c4294806c993b2ddc59d8af90f6a1ecc37686ef004a056c0aa8c2b113e326e6218c99903620640494c9792a6325602f8927128d324e3ec8c40992324840084c8f8dda14c43da4c8d8dda1bbc0124c8b8022017c4908aa5128932261b98c87952e321655c89c098ff31fc4a84c83913a31f46214c81940631fe5528a1698fb23ec46047d98fb61f640364c7b8a5e31e634c861c98ef0ce4211840698eb112c4684c738a56130a638c07f124a2a9c4a94c6f92a601fa636c935155d31ae25e84bb0f5931a608385de98cf093c3a54c6581d2173a631c033017605e40ae808100d9) (ReplayFast.packedGroup 6 0x28404f8399075639ba73ac6e70f5939ce5b78e718bd22daa737cb57020e04ca736c01f00421bc246dcb1715aa1ba446d4e6b866e1b7c4344e69840e0d6a6c6c8711b19399e23d888e9ccb029405188030f9e213a731c7ed0e5d39861df8b629cbf0f3c446494580be146c5018944998b33143804e5d84aa1d3a72dc64d1181396629a86269a3f21d468f4e578146027c3a8876105062d6a72ac7ef0e5d394e196837498db31b452e4e51888a112c250842916cd393e3f787309c9b0ecc2524e4b8c521742724c4cd0dfd391e3dd88b69c8b244c4624e43912e1eec4594e4184721cca71fc5a70b52322a654c6cd0f7a134437f4925954e2492493c927099632a264bcc9700fd38f619283749c771e6c3c985430a3538e606783549c6f19c43104e35928a017a719c67111a932463af84cf0dfd248e4918c909c6303441aa4e2f80fe1ff44ac8a45150538b6143828d0c1a182c09f81430a3214546454a03954a280a715c4bb0aa213926a8c9151c5234b43f18d509c53230445f86671b49389e36586cd18a2200462b4e25912a22d4554893d156e31d26d4c5a11b51388e06081109c430eec70fc24f050134b621e8d2c9c3b156c2ab871a9c37203412987469c330eec1c74e139c26385e33087e71179384e6ac8e129c2b072c33186c09c2722f445f86631a59384666a85329c1f239447484691905378e27c8de29c1b157426f4e0b90f213dc70487450bc22034405810f0125382601184f70e8a1d2c40682589c0f15742724e05901a2142701c0a1014a1b145bb4e0180c6019405287eb10a537e66fa87e70fd237e26ffc751006a00dc576875d0ec62c0457e8dfd8dbe1c7a6fdcdf50fca1f8c6fcccab00da37de21e88c09beb22f445f843b195537ce6f98c110ec62ef26f9c7550eae2eca6f8c673186537be0d081ad094132ae32c8caa94df161c2bd88508c0f22dc554893d14de2a243c8860710c137b623288e89bd707340994de988720d926e5cdcb136d379e34486bc99bb203466e499b933624dc69cca9f110526fe0e68d38927726fc49d88829b07060c2b08d829bcb0c6c1414a01950e28026f1c80b0e89378612a83929bbf2c0c3dd8afa9bbb0b5c0364ddb87a2223a6ecc86f1baf0e644474dd58732224a6e9c8b11ba3348c5544dcf900631f26e6cd49119d372e55689969b932ae452c4dc794ca29626e2caff1a322bea4f2c07f08aa255c54089e49b87218c6e0c2210eea1c726dfc7e5087e22fa2b5c6e110d115a62b4856a9b7b0f1c6b74dbb878e34e249dc93b154536e619c842306c5256e1e38321093524c603f893112b536de20a83ea9b6b219c3d74db382b6189a6d8c86f111d36be25c84fa9b0b1fe44674d77864a0d5a6b5c42f11850dc61b88d849a0f1f7c036499f9276267a1b8c11910de246c6c58adf1b022b8c1928d7706e235ac4cb8933136e341a6c0c3bf1b2935de08c891b1aee36026c7c86f1b1d266654e89989b5b348c52c4dab9b4222d2668ccd10e653466017802d1a3136a63ef88529b4f1f7445f4da58fc6360a6d1c87708ca34f26d0cc6d1371367e365872e9b3b1b2c3994d6d88b235b26cdc24f0e8d366652d89969b2f1a7440e88e49b2b21f44474d938606024a6c8c7731115363e3b6888a9b1b0ee4447456b8ad6233a4edc9db084135ae437802d00522bac2f88af71a5e223c3a883d51ad5362e1e5888e9b132ab44db4d878d021772683c02d0056341c4474d779aee361658385f515d5296e5568a5a9b071f940364d81805a00a4437888f11160f2c1ea875115be2b6c192826b06e635fe642899492d7293c4b54d7d90de17726bdc7ef0e6d35e649a8a9a92db2a944b64d7790de222c3b6877915fe08e456d4d7591a615dc4684d7380fe051c4a9896f954e25ba6b8c8cf05e611526b7c321094535b619f83909ad709ac56d4d6989ba01b26b3c871066e0ee41c84d65937609ac6b1c9371335358643089b515722a226afc6930a5e189a6aec6810c41356e26b85c89ab31fa40364d3b90ea34ea6abc7711aab0f544464d539012239a6a8c6651179353e45a8d4d9532352e5568aaa9a93348c4da4d478d1a17726a2c9011115350e4998a669a8323d433988d29a7f19c42ee4d3d866e0ecc1c84d3b8d16177268bcd17133534e619084a49a6f1fb43a34d358a62189a699c6490c4134c649d89be9a5f21bc67c4d2d887601b2516ca99155a26dc1ab4939927228b2695c911111d289e5568a269a530f3c4484d27993626ea692ca971a472ae455b4d2194ca2a5a68fc6950bc1347631788b49a3713b43974d198d961c0a68bca87153d34562cf86c29a272b2c0138d1186860d04012498f952a263a687c3bf111934361f489d1927a2742685c02d00560d5a684c3bf111d341e1e5835715bd34163ea88be9a072a7455e4d018796246c44649fb952a27ea67fc6d310c1330e66189b699fb16945774cfb8872129267cc919111533de21c88be934f2a044d34cf5864e10541a94cf391e2220a678c325073608e41ab873319df26d4532cab914c933b6267870299d71b2c3804ce990d6240c4474ce7886a01b266ac55319a93396170828e99c71c7c38e855f0fc201b2670c71f0e3a157c26f4c838b16320a66fc2a70f6d3376405809299b720043db4cd990da21a266bc8f111a1333e36687bb0f2132de5548c8d9572)) (q (ReplayFast.packedGroup 6 0x12e431385cf07f20ffc769849a91b7340c7398b871a2224cc43785dd1dd2176458b80851e12040443488db1cc93c2e48d8d8e9e1321bc2ee808115aa2c5c0428065022202e42e7886f0bba00844348e590dc21382783ce73170e3c164378eeb9236362a774c9331ce62e1c05280a100c20194774866e9a2339cc5c389331dd639cc5c3886f12660184032866f0bba17640868d109e071dcc4484d119d6e21bc0308ad5162e021468884fb1b5e13042e78edd01d93a7636587571d39344627b88db1a2221a2780c86f077e3bfe48d888e93ff2a744ff4e739ce6340c3248ea29dfb1b4c3f78a5e939327ac4e44efb99721cba72cc021017e396277cc89d11a13b9e061815c9a232b5458b8d109dbb0cdc4344ebf87a6126a75dcaad1dcd340e49980a5014201840328d030cd23b7c3364e9f8b8e04b274ac80910e62392749cd25119d398627485d89a07340c5c38ebf0cba3a8a681cebf12663be46818b8f10d623a4447888b11ca208c23d88be9a073afc77c865d16ee363c5c18b730ce6227c4638e5111aa340c7494e51814602842228e511cc2128a749ca5d1df23afc67d8b5f1dba2dec05280a316fe1b2c74988bf10a6103c2148b67064e3a7c6d84e9399f62d7c05180a10106021445d87cf094a20841ea8e9516b6221c75d4b83814a028c3f6884f1d261f3c5bf87ef1705394605180a11ca13be64868ebe9def3a044674ef584921d1a779c87919653bc66a688829dbb3b7475fc06100ca19ac4998ebe9ddf08e4025826a9d7f0294050891f0d8939be75f8e6f16c53bb624083629dd702940508ee992321b12773caab11613b9669288829d9b02940518ecc9dc721d42ec4ee1867a21a276ec933014a028476e8b871d463b7e48986c49dbb1f7405280a3121a1dcc4294edb8dbe08843b5871e9db321d44724cfb814602841e58cfa9daf1b34380495592aa01fa76ac7670e353b463f6884e9d9b1f7442748ff91fe37b2526ca4f14993b1e06385ce9d6b00840ad8e589d6721d44344cb7996e1e4a742c8750bb939e643a88ec9b931ee438e4cd1920a028c0508465199b0efc2514ab796ae03a41e4813494d3226c20a88b4927b2e0c401884e926f376c5ab493590c209ac6668a88926724dc6e48b8f1d6a2e2c73c8b63126623bc4788b8710de222c3bc876d1b16223c3a8877316b62dfc5b58b5f07320f5c5bd82390d96081c5ab8eb30096177c13584e919a124ce7668935126636c45c349339d9a39e45b18dc91d6a2e2c5c789370ce218a475f8932926b3b3473c8dc91d6a2e2c5c789370ce218a41cc8935170e24ce44a80a5014629a43a88883152e2a6449e8933156e2aac46788b10fda1ee44274a69912a02940518ec6926b2d8c437888b1daa177c2748e85126a3b441e58b5e926b1d4455e893514d21de43b68b5b16fe39063658e409dab21bc445877307ae3aca769c081162e048c05c81109da30c941cc889501460284469844509420f542078b5b116a081c55a8d3106a53b36766891b170d3b3e19c84069d9b1ac47514ecb888a103c24d4ebf8142027c1cc839f074a2d7c5ab8e9781d204d273ccdc9171e3ad45c586710c523afc5c388f11d2e0e6473c88950146028425184a5088a103c4698ec99ba222d274bce971b923ad45c58ebf170e2e3c47888950ce218a405280a319e61d4473c8ec790a621443dc87ed1d8b22c4761cdd1119d39e675f8b870d622ddc73c8ec18be62d5a74bcdc91d6a2e2c75f8b87171e23c444a86710c52029405180a1010a020454b8a99127a24cc55b8aab119e234c45a88b10fda111420787b9109e1ac4350849b0c2e0ecc5af84151d2e2d9a75fc87d1d6e2d5c1df888f0d623af65bb85f116d53aee05280a311161d443b6884f0ee62dfc3dc8ea516f53ae64cf826e9d6f028404f8107078a04ca75ac937010a0204329865d0d413ace0408b1700ca2b540888021017213842e74eb1867e1012757c44511cd398e2748e629d5b031c7544eab81c60da2751cea316ed3aa626285ce9d4f39b44344ea5840e33aa732c4c109f53726032869500c21a2c33588fb1cca2e0c5bb8875014a028c0508ea71d2a213c47387b911761f74222846508be12945b18b671b922dfc7498ea49b930cb45bd86cd07321d447518b870ef20f2c5ad8b5f0472081c1b98701138337244e04ea78d2a0184032868b0cd623ec7328b8316ee029405180a10fda238c40484a309422dfc20788bb085210e4369885316ce2d7c1938e9f1d4b2e1c751c5ef16d53a862f88b569d3f1d441cc87790ee60efc5ad8b7b16c6081c11c835319de1cc249bc06500c224dc34586950cd124de5b789371d333a645bb4e9d840e1c0a74dc7a708193a662f18b6a9d2f0cfc2034e95814a028c42888b910993a4e05280a3121a3a463b688509d1f21bc4454e8d8f721bfa741c0d106ad297e11c8730926f2e3c5b786290d621a045b985a5113e39cc5c3886f111e222c6c78e8316be1dcc49b877916b524de5bf8b7b0d961d441038b6b099e33b452c8a5f127a24dc5448a2b10c2171419280d116c60f145ab4d43847221843988d4315153a2e1b98e89957a3a1e54e89c49d07376c7418b569d0b1dcc5bd4e838bd62daa740cabd1cff2a745344e7d840e0d4c6938cec9cf72184544893d136a29641ab85c30e0539e6050809f1cef041c1de81329cdf) (ReplayFast.packedGroup 6 0x30742cf86891dbd2a2e5568a8b19fd3cfe7a683211f1a26dc22f8c2916de2bc479f8c1d1f5a3edc61288f1184e10a46d288be9e7f23d479f8c249e9b30847c689b716662dbc22d845d01263d3460e859f1f5a309454d84851e6b1a243624a9b9e6a2ccc5b789b708b61174049859f0642117c61484451f6e3ee47dd888315362a7455e88d1112a309c2148fa69f772dbc57887510ea63ea46838c1e9e6b26dc22c8be31e6a0e945e68b9b084607346dd4fb996de2bc43f687ef109e29ac6114fb7884e3ed60e584a49f5b0f5479f4f4d9f5a0f541e98f4d18493ece3e788be9f6310a455584a49f5b3eb47c94faf838e12927d6cf8d1e7d3eae2c6857f10a13ea6425858110a53e9e468889f1cb6306a7d0c52f0dce20543d64f9b9f2230724dbc321181226dc610887918123e9c6128f9b1f4230244db8c2116de2ccc66e8f8d094606940d085dc9f4f3e3460489b71aae30824dbc9b70ea22dbc57887590eaa309460f832107aa246c79e849d10c6109c212806d1a0e38744294a75950e29d27d2c21f05053e864db875116de2bc47c68c091f4230847d18c250ebe307c190884b0dbe214468384270942072c78d8de390f2378a7d1c86d1aad3e864db875116de2bc43ac8755184a307c190884b07aa341c213849c9f331e943124f8d92363e324dcca9d13713e5643c886894e32ab45384f8f82ee127a7c3c87311cd3dc643588e692a717d46044947912a3e2c3fa807f12a62a9c4a38f870f861f0402f4f4d8be62e6a79dc1ab080d26de5b78af11eee30947c78f99136e23c447a8c27183a0c847b84d838b421b0a555c8bf1b0623024dbcf77184a30247cd89b694d71f443e9806c936f3e647c78f3b17c63ddc6128b3316de2bc47ca8c1d06421274251840f084610a42138425039a2f34613806d00a20c941cf889519e6168454c8a9f155a2a1c55589b714d622cc1a98f4d0f7207e43ba876f109e09e460f8c210fda08bc37c873092a3254403f4f9f8a461eb27cec2cf05553e667cc8c289f370f4c2fa8b9a9f333e3c7ca8c1d1f2f21d434588e89f2b3ddc7c9cc251f2317bc6044f8f9eee3e366128c09123e17bc60e4f8b8c823e2620e88b49f0f22cc458841d083618fc02f4f8585e60bc41b94f8388a63e0633b88d29eff033c20e83549efb114464b4f7b82e20d524a6c05f148a25327bcc62f18353dde48d8f758ef20f54449455b9096156c4284f7188523dc445f4f7389621cba7b8c4291b4a3dbe0e584a09edb22544594f6b8d96307a7b4c6810bb1249649280109b6b36d42024f6780be134c4a489f5952a27d27b2c0c706a93d3624e8f4d050527ce55389f29ec710a445f4f61817605e40784f5f83ce08aa7aec1ef03da10127adc8990c5e22c27acc40f155a2aac4594f57859610127aac2fd08193d4e11d86d70e613d463f788ce98ff165c63f807e9e9f0a9c2024f4d881e07e41a94f4b90de22427a4c2211b713d1e34a88ec9e8b067c0bb81ce9e8707140ac81b29e7721f41dd8f3b184a3d0648d8f3f8ef2223279ec77711193cee1dd833f071e091c1258d6d16662dbc5788107021e04345cd8093004a17cc2798c1d0d12176279cc52d09853cde206840502f6328a683c7e11a0d3cd61cf845917c53cce38087070d9e134a798c24f071d3cbe196844b07d53cb612a83969e57194c46083958c42187416d817b19aa01b21c6c39510ca0e326cdc87b1b353ca666183529e4f199c332806c9e4b1984331806c9e471d4c4418d210e653c861b38363030a03ba78fc46302060e42670cce11e3b00dc38f4f1b8ab6168a72fc7791cbd3c6654588609e2f08e465fc6d3197d3c5610a871c9e1f08e465f4d93808e364a650c81108e2239a567c901159e3294650886f1116208c76c88e70d161a7434f8e2908ce024c5978f0f167538a67148f0d806600dc2e74acf92023284567880f10223c3443780931e271a7c788c8e9035a1772786c86f1e193c3e2f18b32959f2404650886f11ce3b6434e869f159d3c3602280490bbd3c1e193832517bd2b3e233843b087a11f40498acf1b4a01b445e8e678ab2213a650c90110de236c6508f0711ce236c460886f1ccd3c1e480886f1e0d3c2621488c09e0f208c4454efb840e39cc7524ee99696024a769c6cb0d9a313a75bcd9904d5254655289509ce7349c1a94e59897614d26e3c72f1b8e1bfa701c033030a36926a2c033006e1742688c1850b99340e193835299f732f41b94cd190d6351264fc8970f7622c25b3c895116128a654e8a28962f0cfc4344a5d98da1c024e2ca9d14b9236e6818e73170e236c3298b6f0c9a2ddc4e28eb70bce2d5a56acefb157d27164998d031ce62e1c43788db0ca62dbc2ee85d909d22d8c0408b17010a01944888cfb111e222c5af83d707aa1d445ab81111c462d6c0688e5910d21b2437086e716f62dfc1038cf091b739cc5c3886f1a0624cc0408b17010a01945c585dd11b623bc70188f3171e3b64668888f10060f5c72c811091b734445b18b8b1ce62e1c437893300c6018431485dd01e63ba47838b5f11b62b545b3844314d22abc54e89c5193e2e3c7698445120a23a2769c32506ea0e64732c905111d327e5b38a69155e2a744e28b63064a028c05080830102231c225847906ea0e6424d4ad59a0639cc5c3893310de17742ec80a301422b5458b8c9f097e))) (q (q (ReplayFast.packedGroup 6 0x3f246264fcd9da63f2e3dd86fe9f931b3437f4f1d806a3c727e3c44b11a539066268bc518aa39045f94fc58dde0cec4344fc3905620dc3d64fc1913622546034fbf8dda21a27ddcfbb1f7b3ef42f785f5173d3ef660685f317313eee61f8ba70be230527dcc6e90e893ede19d886903d60d8a7afc36506d60cec1134f2d813e014a78cc15d0c493bee61c85f31741384e61c862f18592d2e5f48b27178d2ab65a38aad169622c2705cb530cd61722704c03709b62cfa5a9c5cf030e172258fc9330ca22c7a5a7c10d07212d2e459841517a218bc5e74b479132226c5fc4b4385921eba58dc01f067a2c6a59fc349008a011c1c64b3b80d2057259bc049008e1d3a599c7af165f1c8455cc1e715712cae37087af0e3a07cc55c4b27840e33d2591cbe9078a2e8258fc6150caa2b2c0364b1b81c62c561b3836505ae089a574c5310a52185427085c8955b2ab45fc889911612b365f083410686295a565c7ad059e1eda55cc2cb04492ab65fd862f17f12a9e1028cea954b1d5c77d4a9d8dd2382a54ac9171c252a4e3748e08804b2bc40124a9195ca2a42547cb0d151d2a3657c8a8c95132c245444a8796222a1a540cb051501295e5768a5694ab2b8452a4a5395b2294a528cb0114a1293e57e8a4e948b2b745224a3995d228e251acaf5146928ce43d8f2c93d32b4c51940438062010a01ccacd0071009e01389e8812700d47af40538062014a028c03100a1013e04b804e809b025c026404f8076013a026c03b0099007600e80928037006c04940198032024a012cb3300492a465938024951f2d3c0124a8d96760092544cb4b00492a1e5a9802495032d1c0124a57965e009252acb230049294e58d802494a32d0c0124a4f967e0092522cb1f004928e65958024946b2cdc0124a33962a0092044c0890049021e0438024809301240124047808e0092021c043004900e601c802493d32b2c012408b81160092022c0450049017e4f4805e802327a4008499393d2264a03fca4500fd24b6522892c941729145054943948a250a507ca81141d252e540894a925f2a04497492b950224aa504ca811411260e54a898292532a544944989952a26224b3ca9512cd258654a896092832a544a046dd954e1b724f7caa713dd28165538a0493472a9c4d14987954e261a4afcaa712bd27b655289ec93c32a944f049a1954a268250dca9d143525d654e897492af2a744ab4a23955a3c624becaad12f92566556895894432ab451a49d3955a274a50acab91429260655c8980929f2ae44a749eb957228ca163c9eb058d05d64f5817493b327ac4ec4579949e15e24bfca4f12fd287e5278a388a9b2a1c2a644b7950e12da0f1ca8703c521865498860943b2a444304a1b951a218250aca8910c1284e54788608dbb294436e4a1194ae1b72507ca530db927c652a86dc8b5f28842d749ef943a16ba4f6ca1b0b5d26ae51185ae9307287c2d74579942a15e24c0ca130af11536507854c92ff28442a644b793e212da4bec9ed096d25d64f784b6858f26ac16341e39306078a4acc97f03c5255e4c081e2929f25f40f1417592ea05d203fc95900fd252e4ab807e80bf253c02f49499292017a497c94b00bd00464978010925b24b4008492b92560042494c9290021337e3778cde8c0f225c3034e2d914a38b273ec7631cf9371e3658dc69c1700747054e09803a382264ec03f19392aae0508aaa9d4f030c7534e0f8092383a6fdc9151bf5248601689209e471b2c7914e01814638026bdc6d31af5354e4398d529aab1ddc6aa4f2d86823cb254dc87b15353cc643d8f309e3f0ef478f4e6b90f639aa752c7571d49386e3758e1a9c2b245c70a40fb807a03ea187c09b061d336e3738cda837702640dd40d58056035263ac8a118e9083e016820e841700b4105420d805a0832120c03f048108fe01f823e848700fc12144ef808213ba278c04109e1134e01784d289ab00bc26a404f8052013a026c0290099035e01580d68b3302742cc4597813a165a66bc89519ad333e44b8cce9ebf0b2c7af4fb192223d8a7d6c3cb1b713d261e38f489e37029478d4daf809236ba706c0371c1923fe43b88fe9c0f00dc7034e23808a388a27dc04909f5138e01b84e280a7010c02945a3814a168a076c03301d903be01980ee81e300cc078405180860142672c2b319c9073e05081ce990701246414111808a044212fc04704bd0966023825889bf00dc26f422d806a08b212ec04704b90986023826084b7011c12d44e5806e1392270c03709c1139e01b84e6845700d41154227806a089a114c0350451089601a82249e8b02847a24f6180663d8272cc5511cb138ae01b8e2a9f1b1ddc44849218d961b5436b8011041a2484552898495370cfc79849b796de2bc44db845f18522a6c47783211f1a309c21488c1117e3ec46d283d50cc6309447a8c1c9f1b23bc4788f7518492a6e4db8f77184a2a6c1e98b9b090a121c5998b6f08b6117404985f3183a3cd62cf8f3499bb24547d84a9b99ba2a6c43c8c2095373ddc6128f8d15363e4c60e4fa78a5e18727a6c52f0f69355e349861c99ff1de44494cdd936e2ccc5b7845b08ba024c7c68cff064233743b788510b3e302460e8d570bde309279fc4f90e9d3b7e0e686c699ff26dc22f8c2916662dbc22d845d01263d3479f83d5090a309447888f5184e) (ReplayFast.packedGroup 6 0x13a42ef80f320b60efc5d75067851a2562591ce1103c6408c5918c35189619cc821d0430ea21d84824ce8f18b9410e5858b89169a3ab462e886f1b1e223c62983bf20cd3ab610386cd0752220c54c8a9714b6362469187012092340a591c3271d5a2c8c3388673185a30cc366820710de3a3c2ec888f0ea213a41cc8ea914ce39546c78c2e96473ab45918751207f3a3c8214b239d5a408c59190a31576408c46787ef0fea234c226844f040e1b3485389bb136a326c4f587010e061ef43df8781005e131482185c90c5240fc3078d8f027e42ae5be8b41192d429e8539023119e1fb41938357018e410c43785cd1e1a173c333866511b63c9c27084b9201617640d786a10afe3694854c31f109d428e8118ead1646428c853c3991b62410a851c2070d9a0c9c754508d9b022f92591cc4910de303c4478b231b1e3112591d0650be22c8a756c3270b62408c1d48ead0ce630b45798b710d9a081c3b088831532296c6c48a230e021c0c1a98357015e1ef43df84ad082627b471a4eada0463ab2819c2071d513ab675687611ddf1d946074ead87520c9c2d8888315322a5c52d8d891a46234c467844f089a1fd47568c2d166a2dc460586cd040e252c50a870306ae02bc26385ae9d5b0ea44418a991b12288452d8ead0bde303a756c3a9064e1b34103870106a61ee43c0840f07c22314314860e9c23078c5ee8c61178a31347088c5f20663064437888b1d5a1db462a4ead840e0c9c4458751111e0e643668ea9132e0efc8138bf31dde2eaa754ca5b1b121c0c75683569c230c9c6268bc5040e3fbc1d488831532296c6c483572066031c3668b059d521c0a0f1d02320f22c148518c4318822be45bb8bb918562f4470886790cf630f461f83a916ee2dd457b8b39181a1d944418a99153e078c61d87672119429608385dca1472c1483c909b0ce6428684e8c32a13f21f42ec509d8bde302a84dd079213341fc62f50979532078c54f50958db2424e2d58a2283c732e419386d3144616b42d590910e621fcc4aa8929051a07f40f15091846e08cc6384b05a0f22c14843cc5f2107310c83fc5ef18312c1683c9023160a310457c8b77177230fc5e88e11075230f483f8c3b0eb61fbc749ce93110541fe3b3907ea1031d94606507f96ee4232582d079160a413662e8f1d8bde305a582cb051d9a2f62634c87d18d13b362f78bca960b408c840904d160a2af473f8d791d9a2f048328bef10fa41043f786d3182a1d748484ecd9ff21d6c8434b05919e1fb43f787dd1d9a2124425831f160a3c7483f504da102413455e8d791cfe1d448119083178241948208bef0fde1b4c43e90918e5e13a4847c5df020e3eea841c751210d413681183dd119e1fbc82685ef20ad2c163708b051aa142068409083211e17bc5b5908ca11f2e1c846c6df1e3a1f746f1871b211213744298d2d063e3c9c462508b8e3e1c6c16c8224a11338742d1508396022dfc6a8507f9e4e387483f50818ea2408c8408abd1af21d9c8415087910642161d48ff8a10731445de83a9110542061ee904d0bde1d9c608507f9a5a231283ec107072141ee208820306a541e64378d909c231f547088f27117941de2d685ab028231c283ac3bf17c138463f486e1117e0b5c16687210f5e1ed426d85871c2141ce50d860b0c1a416436a853d0ace04fc28e9071940638d2837c6df17c621ec3ee884b0e8e1c7418f8255044941a637087d50f5a22f445f8cd520d141b67e38d0f178d41ae37087d5117a22fc38d855d20d30624334506797e241967e3844b073608e4744900ea0c71dcc38e50618ed221b4445505f8896326282ec3d71125343e4388d0ea0b7112c1ba50598da61fbc5118abb119d415e6098aed16d640b282acb0116fe40b462750538dbe1da44368744a0a3039c2e9504f89b6130a826c8cf0fda3f9c82087ef18a21f743b386df10f61c6c424874509ba15f62be85a2a0971c0463787bd1929412646988cf0fea1ef43df8413208f113c2268c96a08b219c1c85043970e2c246a8504196122e1c8168c56a07f3f1c4678be50fde21c41df8c2f207b1db4446503b9b1e30ea81cc871078a223a81bc143191540d64b08948a0672c445c7902d18b540be225902f17d940c654187fca05f2b945b1902da042199c33287d91a5a22fa51acb73003a006400d8a34a05727241b95029864e288a813c3d7111d409643588e8a02b40540a250239142229c61b5021917a230421e87d8a03f259c4aa501d8682096a80dcfc714462aea80cc1bb125e25ea80bc979037535266a488d2a02b25bc6375013a0260e8c1d48bc6a0272eb41cf8baea023228444f8bf8a01f0cb41b9500d85321eca805c5cf0972177a804cc3f0c5e30ca803c69d0d3e0072802cfdb0982177a801c2a71e6d4006075843706c93ffe7ec8baa9ffb3ff45d783ad17293ff61d283a317213fee5f687bb17d13fe65dc85ef17653fde0d5815e9feb0eb4025826e9fe72f847e38bf49fe3310c3178c369fdf31343b08bc49fdb341c03684dd0e413fae180830503ed3fa6129874e9fcf2fbc6018fc718bd3f961538a6b0f5d3f8e53587ac9fc302442c28fdf8f6e2b2c1544fdd9136225c6004fdb809201142ef4fd9972e3f1c5ca4fd79132225c6184e4f8da6393a7eacc3d0c5e30c27e7cfcf1fa7316c3dd8c4c9fa306ac0ae4fcf98b6)) (q (ReplayFast.packedGroup 6 0x439e1eb8db0a1c7439c87150e5917e22f421d90e19956360457250659a8a233c55e89b9064e41942078d0306aa081c068886f215941966a288cf157a26e419388c1117e236c32c90e106ae034487287511a1e439c8748035006e2bf45728dfd20ca2c02874c7511bf241745d050e78eae37ec6c78b00a1cb1ee455e89c521ba438e2e18706a1c3081c86e50df97d22b946fc50dd9b4a436e3ee8afca177169c36c8a1aa1731bbc14e87aea09b0c9c20980d306a9351656e90ba858f078c1ee82c711422e3c85c8c60858f078c1638d45209943660d284a0a1af007400c8046a1ab0d540b283eaa1a721e42ee50d1809609b2867c7930a861e6a866c96f13460a441f680ab028d432e11782669c6f1b7c3e68e36a1931fb458687ef2192314c07086df0ece21ec3a3871f04aa136c02347d78dc21f5c39050c997162c343f78c53218f341c861c6df1c6f1d9c38e4d459a8a38da85ec6cd0f7a1e4a859c2070d963a943fd90b2a0971b343fb904a9a8b194c6a290bd218a0ea486150c5a17a194c460840f117a431449d87dd0ca635145bd8dfa9277081c3b0893b1a0543163298d4521872e1c6fd50c1840e1c1a85fd043157942f63298d4521772d6c6fd5043937240be1aa8ea9818e1732163c1e3058e309c5e18c61205e19c44378e8f1afa03cc754877318953aa63a8888f20860c9c10383bf17e2112c1ba89c31d521b2c85d502fa05e41e462550438736429a817cbc3184e21fc74790430ea240bc85dc76d18a50b1e1ee82c7171e42e67958c28858f0b1c71b50b785da35ca1cac8c1072a22f2857ced7184538de5788b6f1bf5318e3ec88be858f0c9c1ee8653118222f416d8f2b00ca17341638c631c6d428e2c28e589e57194c46088bd05b635147958d49030a01b466a862501763f426a4c6530b990b1e16d840f1a8a21bc2e685c9111e031c0c2855f073201b41aa8e511a91078e0f182c717a22f3450bc5e317950c3650b8596858f078c163830d20f730fc60e90698bd23032811c8010e890c360f182c7183a30ac2d29023061a40ee83c8c38861b2ee4193830d136a2854365903a861b081c6ec886f064e0d5c0689027173d0b1e0f182c718520c342f28c5e861b0c346144fffa0f23132591c5e717550c3643785e7204e2eaa163c1e320462c8c163830d0ce6179460d4fe787523ab6193907a861b179418645bd86ae159e42d85bd0e050c3659183a91836309c1868a99152e296c6c48a211a46234c7e388cf1d5a159c60f4ead8fda41a461187ef18421d9c837456796622db45778af116de0ea410387611a063ab420783e11846408445f86290f72183442d8700861b220c3b28c08858f408c1638c27186a3174339886f061a3f1c6848bf0861b21bc339862b0b4a2c2c5a68327157a2aec5608a1b144229342f3860b0c1a04fc0a181410ace364462542c7a0460b1c186867318363f9c6194e3f83fa080c71f4fe790de19cc8514dd79a4e0d5a186d02311a611141ee830d184a2c247f385e710fa2e9c08383bd07220e341a08343008e2b0e2ef85dd09ee13cc350808d04b50c3681183dd061a21bc44785e71b020f5c7ff430d90de3f1c6848be2858f2b045268abb14422af419383dd1bae30945838b49170a30cc2d2862b0ce6286c2f3860d0c161b2409f8143028214342b38c49058e315c83487d5117e22f43da8189059a0c0433482a90aba079c39042c7896a2aec5108ac31c5a1b6c28a85170f0a24944918e3518de1044101830d058d159e25a86cd0da224940088979141a06ec356853d0ace14726ebcdd70ce642ba6ebcdd7215f42bc60d50b5a0f230b2858c5a70b52248a857c86f2147179c8138b9ca0d71d8c6764dd790de375c851906b0bce42b6445888f1b020f5c5d08b950ed241945d1506b983e308c3b9906aa14721bc193888b111e428c2d290590bce0f5c5d087691745428e60f8769077e30848328be29baf21bc6eb820710de2af44dc8d03081e42b48518751111542b643786cb157a26e41938357111e42b406883d70bc62e62856cd8f1841428e55e89c5215a1c02591cbb5164641262f28bc0a07f041c0974b23976a21bc44783d70bce2e42570c0d11721078e81181e315c2310457c8b77177230e45e88207064e2c8c61f83a90ec2220c54c902d187a1b347544b2396ee2be4437888f1d1e2c8c8168c3c96471d441cc83271772081c62186cd1d52270c55d83bf17ce3f1c22583750ce203cc6be4ae196462f6c5af8ae11aa138462d6892896e70efc5e3844b201e08e46c78bd4964738440f190231646428c81f904916e6081c1d483270ec2220c54c8d8906a62a5c69188d307c242bc8588c34a1671c0c6378549192942c66c48357018e28842e68ea90c52216c30650af840e0ea46c48353081e1d846c48357018e296c2e784c50e0e42b63dc88bea0ab1f2c02f8a7ca07f40fc824cc4b20832dec57e902d188d40fe5b990410ea240fc8244b738ce62bd45b98c35205a30c2820d023205e410462e8d8f18a541068208d8f20a940be832902f18ba429e6c08bf0a05f41043658207064e21bc44783991d522aec46983bf205d428e5918bc316b62b748168bbe964738440f1902316462eec5db90a30ea23a3c5e0875f1765428e3398ff9178221bc44790a31b1e2ef2851c39910de1b3419387ef119e2af47438e7f0e5e) (ReplayFast.packedGroup 6 0x340c0fc8b27156629345548d231af21134225844f0bf613c467985ef09aa1d6c02e81630c8205ac596854d8bde1534356856918fd15366bc8cf30ea219c42a68b831f7915365b18ae517d22fac36f8ce289e32fbc7968fbb077a041c09844d58bde2cb420a8aaf1372340c0fe8b27064e0d547568d0b156629345548d2313a22ac4226844f09aa18fc3529105192a38d446783ed18de26843fa829089ab17cc226844f09aa32544bc8c6f037619d42b486ac89ab17cc226844f064e105426a88cf09e2164c3fa86ad219a405a278c94b18de258c86680d5015e02ac50d878d07d913562f785f3089a113c19384150cea1a9c4a5893118de258c4fb90cd01aa1f0400680af0156135450d83ed0f1e15320efc44d089e0c9c20a8a691f1622cc314863f1422077c4dc8d791a16340c7568355164e07f464a894d125e031c4fc89630d4a1aa42bc85f301aa00340578a1b000a13c463745798b9a3092278ccf30bde1d6c27889f1128e1e144678579158128465c289938bde2da20efc1df1287044c7dd4941957a2754534863f1f1611342278327082a340c756910503fa32544a683ed18de26a433a8291128e233a0efc1df1f7a2e9a37acd031d5a14260fe8c8a83bf29a4314844b088a10541ee850903be2d245988b2512760ef443e8107167a0e441a083431c121722284cb0715de2b8c49d83bd10fa041c57d83911a26099626d85c883bf2af44ea8a690c7e10544598f8b089a113c2fd83270a121a94467894703be0fb415c894d135229ec14887c903c2358459341df919e1134225844f064e105488289bb136a358c50a86f504061f1c15f81df028e002c00689411b0a27c450889431326090c132494180fe25544f889410e5609920efc97112e625044c7894b1b0a09940ef82428deb32544a6892f131a26bc6378a7b12e636140a3830f0f92002c10386f50486099a882c3271d5a0d5449780ab12e6051a284cabd13aa29a431f841511663e2c226844f064e1a9446789470a120fb415c894d125e26a414890df8016003c2d74509889a112c22780b7028e25c44b98941131e260c4a5892f001e36141018ead057e090c4dd8d6304cb099c1328509009d3ffe0f190df18862f147ff90f187520e9c8788c5e9fff18f45348aaf137217945938fff18bd437e0f183dd1f82437c8848bb9221a44148898327082a44444698abd157626e46a583550b8229a2888c327082a065c1f589d5137240ee593903aa20b44345dc85fb2222444c5ba8af7064e10546e4910511a1372619384150fee1fec1768c3d18760fa4373876d13aa27644dc8ab51a062c9c45981f91b9230e2888d10d17722dd457b8b390bf64444889c3a721ce2e7a888c327082a443c6ba9105957a2aec4dc8d4b13a641347568a6907d6190c882896d1c69443e1938415129625444b9910f14d222cc32186451c6a343675682b91a1a26d2887c327155e2aa44dc89d1220a0faa886cbb9064e105461f83a9127630e48858a99152e352c4e98d2311660fa446887b90f060a143f690fb0f5e30f2885cc3f177242068408cf2a2130c9c20a863d14d22aa44e88d2307d60fa446888d305da19dc6a285e30bce2ecc55785fb082a44241cd9102a2130bb44dc83271a063ab41aa910503fa16dc4b98a1b134e441e3c68290a14b034c1ac504990e242926a2c6750cee19c4824863d14d22abc4dc85fb082a17942f38b49170a2e9c637896f220a0e6c6a25105864e41341aa80cd028d437e0f1844b21be44146c08be6a20b112c8828d81175d441688283a70bc6439c5cc51058c7a29a455789b908960c9c20a835501a2440e87390e59b022e5286fc2c721c9285e1d48327082a2a6454b8d4b1b12274c53488b31fce340c82683550a9607f406685bb1c6a25244948a1512da268436c814705220fb2163c5e521bd078e1ee81e3058e2d7c5ed8a171e562f3250bca1717a144063668bd6a1ff230445f87e9195543f65028c6e924f22ec50a87030666249a45dc6d10d9e2492163c1e3058e22ec62050fb8dbe1b8461d87ef187943e64988a470cf943968348c3e91772ddc57c8dfa858f0b1c45d90e521ef179c5d450f58b4e16a449250f38dc21c72877c1ed055143962f290e718b934fe4e18abb06ea234c588c0f31a7d22ee16381e3117622844528c5b171e2c443ecd0ef0fb237d245dc8bb21c943c68738baaa1db0d5c3668d60a1cb2e3c5888dfaa1c3095427c90d6a1bf178c60a48bb9176179486d50dd812e026c13750db970e2c246fd506585ce0bc413344af895e288a80fc3751f0a407c07d4d4597de2e0e43e90a4917722ec6a2839b170636045b14b839a8a0e9c8758dfa917722ec5c18dfb21ce179c56c4e51826e1882580c4cf0e0d22ee6a290650ce2436c86e88d118ea111472890df21ca1ee487089bb19363a9445d8ae516021db468748bba1ca0e5445d8cab05aa12742f390e2a1c30c9c6818357081e034446090e3093a0b5487050e387ae0efc5ca50dd957a26e4681840f118222fc46d865921ba2af44dc8d03081e22fc3dc88c111b6271419390e306ad436e6a2820721b6234463a8e5121bf360486f50db9a8a081c8328671064e2af455d89b913a643b486d90ef1b4a236c460840f0c4204dc72883eaa1df19646fb50ed917e22f4207843b11b60d5465580d121d7439c56c50e99742)))) (q (q (q (ReplayFast.packedGroup 6 0xd5467981f909aa1d6c02e81630c8205ac2a64df188962f9457a844514d218a42f98b9d077a164a289c327082a144c4f88af3166a2dc460d863d14d22aa44e88d2307d223444698d7505da19dc88749f18c5e19cc534878b9ba2234a29ec63d14d22aa469185e51be2234a289c44b202e144c60d8be30c5e29a455789b9164e27c2289c44d089e0c9c20a863d14d22abc5548ab3137227ac6918a4d1a16340c8268ead06aa2c9c0fe80cd01a2144c33985a5119e182c50d85710f1612d429e90758a3a283402f8b13002114f602c853d0d5a178c0dd8977165a2542289c0d1019a18f45348aa913a22ac453a844b166a2dc45f2851310e242b280bcf93089a113c19384150c7a29a42f28aaf155230cc5838b49170a26e44f58d230ce616946818355119e182c50d81fd019a15c425a8c708327064c05881469fff10541938355018e29a46e5c6290b9900260048c4320fe317c8738bab0be230626e4c6cb0eae1c0a6b9c327205d28fe05580af07da288c175872a80133ffc2fd83dd03c63f040048bb9147e34341cd83a9074e2b5e56b8be69a1b2dd457b8b39064e10546e58c3f1a1a2abc55489b913a2348c1aa83eb11a2234c6ba8165015637240cb8d729a1b0c9c20a8a691166152c6868a3b02d205c41f58355137227526e5cc1d16ea2bdc1938415001a372c55489d11a460fac0cb88d29b970c9c20a8a69116618a42a58d0d208628ec4ea816907d528fe2258be7147e0ea41d38ad7987e40e45cf4a3f88962f9c227800d1b0230fa51dc647125e28f2507c2031d5a0afc6e5826e801b00341b8caaf1af24202006cc1d082a24ec5ba8af7064e29a4459862920862754006817106aa00a66988aa3210100362a58327082a191c51d8a3f147a25b402f8ead05721f0c4da8d3107da2a8c0a38cf30016003405b875b141e2852004cfff0bf6078c1ee8fc10052002456b839906e2234c55d8d4b14d218a480b8399176a2b745ad901307562e445c185930d2e1a4c230801d003240d600d8a4486e30e641b890179b622f021b8d01307560dc45c84ad795b62d64193841514222b5c4698abd157626e46a589d31a060d5453483eb07d20ad40ea80ab0c7e25244a6892f131226a44b9820d028e390c03d829095af284458e8b59064e105433b8675202e2abc55489b913a2348c1aa83eb07d2234405590b680130f747e08ad700120e641cd83a9074e40d44698abb1a9629a43148db11dd32fbc5d38b8716122e0c2c986970d261184774506180362a2281acdb11c132fbc1b88ba680132b5c2fd8327082a28442789035155e2aa44dc89d11a46342c6818ead06aa2c9c1f583e911a2234c0fe80ab05da19dc0a3897112e625844d380d505221fbc3c68a1b130600247048b7920c22df281ac327082a29a43149017217e234a508c327082a40d2278c5fb064e105427890750bf60c9c20a8a69116618fc6868a11202e234c55e8abb13723a1c4e98d0b06aa0fac4a480ab220a25840c980d506ea17cc5f744f18bf60c9c20a84f120eb2abc55489b913a2348c6858d031d5a0d541f583e911a2234c0fe80ab05da19dc0a3897112e625844d380d505221e3450d8983001238242f98b8489e30db4193841514d222cc31f8d0d1422405c4698abd157626e44e98d0b06aa0fac49780c70156258c06a85f309e1405e3528a6895af3e4c80b83a715ad405e19384151b022f8c80b90359f162abc55489b913a2435280bcb6d15de17ec1938415202e234c55e8abb13723a1c6a589d306ea29a41f581930c7e441280bcb3116da2bbc2fd83271a26352c4378d3e9c1319d433b8327082a344c5578aa913722744691835507d60fa446880c9216d344e33a8677064e105453488b30c7e343464a894d18de29ec68988d1157a2aec4dc89d3220a0faa689c327082a1fdc17683e90f9227544dc8b269a1b0c9c6864c7fa06a0352014c44b00521a9e5d78ff91b022f02014cfff07ba078c7e08029073236c43534ad7a1ce2e6a4fcc7c713e3307c4bcc7731a1d1a9e0f183dd1f823ffc01483a707520e642258445184a2fbc5d383710d4e2aa469188cf0d571aac5f78b090b251aae3f68b09170621f408385df071a0e44433834106862c7c0238c5709ee1aa63f78c508d4f30942258bef174e2c242228a690c52164e43e81070722177c1c683410686172425c804686e319c45c140298896077c0148d8116c100a60ef844d0896113c2fd8327082a00a44dc8d0b1a063ab41aa81fd018e0dc47bf85f10236032460485cd0c5229a45588aa9156629d44e88d23149a2cb428986ad119e15a463789410fde43321b8c44b220500a62fd89d5155e2af42c98a69137626d44de86290d4a1aac6b1896b0d5217c401486a7007a00ec5988ea9023d00a6015802906e2047a353c8cf089617ec3538d85128325044389075111d1aa622586a908961b7446785fb0d4e36146c089419b1e2faa289c44d089e0c9c20a8675119a25546378929192a433428987c10db21e42395c78705211c9e29485a28d4f1134227894b18de25cc35346dd964a40e458c46a995ae40e457146a794d218fc20a88b31f1611342278327192a251c10182b90f8e0afc1f68147016e002c0068a150dba1c9c39582668b272abc5348629082a0c9c68583551282031c2e68b3083bf284420a832703be2abc4dc8355018e) (ReplayFast.packedGroup 6 0x23043268af4a1f700d43ea88db11794086810866321f5445e346868921ad445664d8a12a22300ec01f8b3d221f081c1354d59982617a461147e78fce3562886d0dd040e2de2878cb9b21c707341de849e806b438c37087d5006a00dc3904933926643c2885c033006e2bc432e85d29267028405289330d8d442632e85cca20b073473b51038c9a0e5287dd02118c610ec79250f18142029436250e58cba2302171c26f04d60b8c18750a5864e104c85250e39a0a435621e8a94955b076c14840098012246c55650cd90da1db444850c98c82106445a505b8682416a84ec2c31165421618782bf082e22ca83fc26d04d60aec18750738472403a80bc6d704661cc27c9c5c91dd312ec718c55109c12ab65568009001a420c48d8c5e9a8b2934356405380a604d2686c6d912512b5606385d08e5707843954a179b4229a2508c3a71c61250e6d083548d571fe42768ad51b0914f66d785ce8a27216c38144f18ed23d2a1b8c3c51e950036004891b00190b1e2c18534805341cc30e400d801a00a40b5cc25013b0b1c61f4029801a2f0404e802907362fbc1d38ba707322c2461f88a107ba05ac2898c3283bf1f3438d416b801a2f0404e802907360e9c1cc816b1576352c53486291dd105ae0068bc1013a00a41cd83a71c122fbc5d383991142234c46784450d5500a661f8bc1082a2284193802903be309429e863d14d22aa44e88d2307d60fa44688a1111a500a661f8bc1082a22a4450832709e230cc80489f114d2112c5578bef13720d54063894320fd003604e88a102d62ce457b8b7517720ea401485fb001a3074885910d089e113450b4029914200a41b8400d8b620ea445085fb1a1a113c0064a1185da35120b5d08502d5144e4f884450a2505ae7fc85e51f2602740b58abb1a9629a43178a1082d73fe42f2816b1f2537c66a68a6883bf228480b82c703bd05ae04e816b0ce6284684e84f18b6222840ef8a110b6222840ef84f082d716c420a893b11420c9c1ee8fc711a611140ef816b0c5e29a455789b906aa031c6f850bf8e4242de55c87b4a16b1d9c36f87dd0e394236318908c9fe7315c3668c48813b02747f98c40a15b1bbc434509ba0961732665c3411995423609f860ca10318342a086129ef31fd47bc507b818e0d5c0fc82072192312a839c1ab0c4925ee0dd894b12f541b612b874ea0b709441c7504b82f202ec076409d801202742f78ff3182d40ee2258c878eb608e44418c87201d3fce48a80089a130c9c6844f79840e1d848254e39864e0d541f583e9019a065c85b4d138faa230a684c4131ef52b762f28b8495af07f41ab4ac3864e104c71c41e3850a1eba04ec91518b900261ee81e31f8200245ee8bad013a2ab456e8bd1179e19cc56b409d80122f745d68ac3013a2b7655e8e8715b92dce20b88b305720fa259fc44f089a31ba56ec86f111e0e645b9409d8012078c1ee8fc117ba2b0c5e8809d0d4a2b5a04ec09d155e3a1c56e8ad79f8e2b5a595c7c7154d2b76338886f1afa223c0798399077e2f1c300c32d20b502765ae8b2115be22d44588417083202747e388d320da2f1c227844d0c023254637876d1b0a2f5204ec09d18ea2b5e4378d09178d2b0e0048aad97b228fe7668bd092831d6c11c8c8919e5027645a88b1082e106404e47278a9e168a353cb5f0032007400d8a54813b2f4443786750cee1ee45ae8b2115be1fb404e8c6f192a1f143e08bd317ae1dcc3708b2b10d102763f687fb0fee2f545eb86e70eda0272300c7c512f22f4a04ec7ad1092378c393400983c6002404e8bc521e22f147f88a69155e26e46218b272136313204ec00907ba078c7e0809d073218045dc8bb713e211142258baf0d4e36545e046a795ba0e641d585131721180604e800903c60e6c1d483a70c022b5c1ee8fc113e21a9c6194601813a0e646d886008d4f2f9481c8b9c8c0302741cc839b07520e9c004844507ba2c245f78ba70a2721f4083838d07220d041a18ac3167d046e31e8f78813b00240f183dd1f8202745dc8bb713e2112c353409d80120c9c0f1841507ba3f0404e8c2b0236144c4da8d3113a2348c55a83eb11a618045344513823640ec1b8cc2b064e10541ee8fc1187e41ec1b88a691ffe26d44e885128deb2a6454b89d30a27348c1f5860111a5046e1ee8fc108962f9c6c08029987e00a461f8371082a340c0fe81f9064e0d547568c3f127630e4615844d089e2dd457b8b3907ba2ab453487b90a9618ec64a894d18de26a453d86790a26046c37a90950f91144e54c8abb19e6233c3a890fb0e39046e4e98a3e813b00241ee81e31f82027450889f115e62cd45b8909d1866046c4da8d311a462ad468988d2823727c459390b4813b112c840809d1a622ad4534862f211902762899081089a112c2278327082a342c6818ead06aa07f4856862f0ce629a45578aa9156627ac6918a4d1fe603242f8811b165a1ab404e856918de250449285ab20e53fce06388a921ca438c7f950ad88964232840c44b088a144c193841511520f740b5862f0ce629a45578aa91372348c1aa8b27018e37c44a18bef20ff2e9c1de8ff38b9a173c2ae866b1e5a060c09a4df18bde303c2e784db1f763fcc566854d877a1356083887d072105ae226844b089e16c41938415166a2dc4619893b1be22abc5548ab3137235e46918a4d1a06)) (q (ReplayFast.packedGroup 6 0x105445987b9154626d469183a70de6112c19386a30f6228543648acd009617342e4904b09b613746ae8dd90ea233cc5078b0716922e14619863b2101376602586c9114210546988ab511661ee453489b51a460e9c379871d157217d45838b49170a30cc31d90810f86283c62b8dd90eba31426eccde30a663762840c54b114225348958a7b119e1dfc3e44acd9a4e1d9c38d84db15991ec61f38d31156a29a431488a1082a22cc55189b51a460e9c08980090b9a172482584db09ba1ec43a8876719e6349c6288b0716922e140258a0f1aba30cc2fe8d85224937362cf86bc8f63044c82583e7114210546988ab511661ee45348629154626d469189d1074e112c19380091b9a2ae43888acd0bea1ec46f3c59f1bcd1ec63dc8629114235742998c330bfa181446783ed0fda1e0c3d88c56959b2f845668d2720b321ec4344dd990021ec26e6d0c30e3a218c3728fdb017217746a6c5df0b1236ba693cc1518221d6c67945f78012247c4998113074e0f9c20a8445064e33d41aa81f9018e2b942fb90c30b9a173c32f865b00da0c7c24e84a107b61acc35d884f10fa17642c58dae95fb353467945f7923e24cc683865f0bed2b964a98c2495af1b8441043e7801200c41f389190896429a1f3c3e70896442c56b912c95c713142e44ad792322b5a319c3571a4e37221f3c9191b1e24cc22588a1064e36045728b2515c62d845f58dfb204244c45f685a50da61fbc82c8a15143619e44da8a3714e62cfc6ec8ead209a32543198515219e0f9c3084ad989ba3b5201ac7b90f9e42ba018c44b088a22841938009006a00c45848b8718ba244c56c840f1a5a19842d087e30d7a1b1c3388495039a213c5d387ed1b9a284256ccbef1226438c5d380d1074e2e1c5848dfb204230cc62b85a5152a312410390ec924f17ac5d34031889611141ee89270bda00c45c58bf11752247c029c1cd077a128c1698443030a014a018c3a9081e17b449d844b15b2244c4998afd174210ec01881cd1e4a415e2d086c695b3244c49985ed0896415c33080319a5a00c40198ae515b241ee0e683bd0269415e3ee8f79922622f257ac4950d8d249e1d4844b088a249c49d85ed15ea244c54a8b0d97d2438c5d049278896111449385ed15e917de48f85f71a0d249e450844b089a10444938b0c8bef072c2fb492787520c9c37982070ec2220c54c8a9f152e296c6c48d631a160d5c88880cd0ace249c511898d135e1b44365913e9c2b17b45d04da7863e1282586c5e9181e2a564898da6950b16943064035806a2c245c38c5d1aa2309204ac0b901d900d600483a9012a19c45428c2716de2bc470a8da5006a24ec54a8c1e95a7168435e4035984e0ea4207841308220f7c01a8c1f0ec2220c54c8a7112262bc45b78aef16622db446688a11bf6408460d8c230cf242f4823403592262bc45b78aef16622db41d4844f088a228401a8df91846306c46286791e4a0c7c25086bb10a61d443b38883212e3082542cf7908962fc43388b8307c32a145d4409587c22b4c04a8b891aa22db2518ca9911050f861d48445114200241f0893b1462309c5b78af1183e1f7486a8913118a3c9418f84a10d76213c42987ed0ea23a4a518c44b088a00241ee8a311ef22c345f8891f150a2ea40e683bd09460b4c221865f0b253de6489910b15af24cc6a84a318896111456b8a3115eb2fc45d4891f21c52b5e5188a858bea305a1f0c3a9064e103c5428ad707c235e4441876518122bd432e8c1695eb44ec60b4ad787522c2c5778d0b1226197469888c515461f74441876115f52a165a68b311463244c87245f78942210436343e191422af4467840f07521134225844f088a1a8c542914107c2220c3b29057126228c42fb43e1888a112c2078a852282228455e88cf146e0f84208841307520c9c54c8d8915ea3de459f904712be42042d685ab01aa2b5c4924f7987521fd42b8860f0c523de4820c207226d3de67969103122623143ee904095eb2a646c48a5b088a112c2078a852282228455e88cf0822104c1d4844f064e44e457a8f79227a431483d8bf095eb103c57a5141984e2e6c5f1891321c52bd62258af51e5a440e5f8906fa20a2ea2542c8a1157a233c3f68a73146e0f7c1f084110826103c1d4844d0896113c8a088830bea1d443ad8761220641bc82b904712624204542885b228d415e3fa9056a0df309c6108c1f122641ba881d1032272450a8a0c8a1157a233c5398a3707be0f842088413089a113c1938a972282451459f904712622a14840885b0b5a16ac49281fd129e42448a3c7fd0a2a1e642a5860ea28b228455e88cf0fea17d46049057982e244c82b5141881e440c8a0910322722a646c4840f07520c9c1ab82070bea450e60b90c59226231486287dd18594506063913ca207309c5b78af11836244c3409102a27f090c187826695eb244c4998af4a27b44e472d8c352277244c46051398cba192461a51379d520d5a661ccc306a944d60ea82b5052144ce0ec820ca26344a45f2512f923a409a896d12917c544ae51d8679208d449e45089d5157a449a894c91d1b01449e1f4878311a140fe0e6903ea24b18e431d9046a2472aa44f5860aa243276455a511f828604fc06a503f877a40fa88ec1cd0d81446e2e685cf0cb6446625c84e09cb719242e64af595ea396c6184af5a042) (ReplayFast.packedGroup 6 0x29ae0098a6a9e43004c7904da5802636926a8c0131aa137e60098df89a5b004c6964dfb802637ea655c0131955338e0098ce280db004c0364ca38026328a657c013195d47560c4817d08113d9e6a58a2311623e2c256863f0c7a3d9a8e9c55f09c147462a88532a39f05ec0ae4f798cba3de28e0c0132381473616582a8a39705fc25051c98306073a8e3c17d02bd3ca61cf83251e52220a8e2c0250bca2a328e1c36506d20f3c11351c190ca3f6a8dfc8790e9d4086009902091fb23f445e51bd8dce20043a451bb846e41943985021922e40828dcc20503fe322a54dc3bb08b22a6a8dbc20106520d5a8dac3bb071946ce1e18cfe942f285c67a51b18dce205c00a51af9026239a8d6c8fb11cd46ae41386c2a3531dbc6cd51a789f617828d2c67b11a5468e087839686b71074067835aa3431fbc77c519f898e1b3c381519d8b3e21222ccc5690b312ab63b88aaca33718742c687ac8323063c0c888d2a33323b441588e8a32f0ef48cac1071ad9464e0838d86a3230c0c12d4f598d921cc42028f5914cd4636484918ca31f071435f518d88ca239a8c5c1dd03a60d4a8c4c3310b52288a8c3c1590c4146162f38a52a307225c54551818c6a226445a517f9232363a8bec2a5081945ee2b9872ea05708e48155179854a1eda8bbc2a508e210328bac6290d8114261018508a2e71dc4448517191a635d487c516f81e634ea8b6c863111545ae2c185e0a2d3250c45951678fea25428b2c5710c25458e48a88bea2c3114c1ba819b11a5457e3e290c10a8e22c28aec0ab0289456e22980f706e945662f78a56a2af19cc44f88d30c1a111409b8406a2ab108449789dca2a703cc0964e399c7228ea8a8c36708f60da28a7c4ab0a35453643a88e6a29727241bb441f925e277420f51498d3618728a3c42308093e06450844f1f0145161269143862a0c22786c24b08c20e32578c20906a5005e2288f8511a1005615287ae8027005c00a801315e23c328a0c1cd094533163b08207198a220a89fc1b103561022663c68f198d04ae0d6812a95e3005c00a801315e22a2489ec5e914ad3c367868024a2771d14875c74b101a096257cc6cf0da2248a319c2070c652bc600b80150026295c7868af121d624642f18af8a1d73c3457885eb21d544e673990c09c1f21943458e0ea26f24746c5513189a2132c645512d942a2aa2895c5850c493b5e1048ed6a24b03a41b2444180d2019c3f5443f887e11040364ddd917e22f438e81891bb9440e21884332205442e4e48860a2073c9c036855f11793cae7958653118222f421884330abe01b2878c1530c4943b620382cd0819439617481db051d438e767840b05fe3e7286ac2210e39433e4e289b9218f1c04862c85d06a52ba672d8649209618845748624a17b11bc20250af8a7e134a853c4cf0b4a425e88a86fea10b2ddc00d80191519408e3739022a103106c3e388b29fff1b441948a229fbf010464a8b089c1f383c2ec4dd9879236e26b4c90521cd349e4858f9699cf069c0884b098ae606746374ae586ea0bbc1bb4aad849e0f0c13f4aa381920cac1aa4979923625e24bac5cd0b9e06246b44511a002339a1f3c8671fbd014e3b08882806f006c00e8044806700241ee83e7115200cc48f841508961114499851100a624ec01b8bee80a7144400483dd07ce22a4019891f12661054225844517d200de01b8053155900de01b851180120f741f388a90066247c499844b088a14444ba8bef00a62e9a4bac51100120f741f388a90066247c225844512ea3cb42f48be115462e624bac3a90a2200241ee83e7115200cc48f8415089611141938f2d15ca25d455789b91af20d5456680c717c241ec5cc4aed839a04d2572cbe317362a8e1de81cd094604d41698ae492eb228420a88b30f720ea41ee88a9089625d46988aa3159a2f845cc8d27077a0734861813505ae2b960c2844292eb29a420a8629075235ca288cdd900120f9c019891f12660e9c20a88a1064e2bb45838b0916922e146128c1515ca2abc55489b91a462b0c67a8ead06aa07e40fe80c70192396c61985cd0b9e197c2628d07218631446ff8b3f208e24942d5851109d61b544ba4dff8cf23612572c113184a112c5f788a110fa2b92576c3a7022600241f38033123e24cc20a844b11420c9c2fa8aed17c2302443e8ae5155e26e46bc904319ea349c32f81f9218d2b9620a88a907ba29a445986290f7217342e4818501da110c05c82d70bba177c86185f78d1236ba019c033089611140048dff0bee247c57245f78896111400485e9123e17da6ffc0331bb317b46aec5eb18292c3626f8722955b2e9c5d0893b875224ea507c8010e8d00ce004891f07ce10542258445006600dc5868a0f12762b9201bc3e7089a00dc1d3841511420c9c4dd89b51a62358c4e88ab5154629a4459854b1aba2c1c5c28c151892012c1038e430ec61f1c135826f210a26b44d789a1192a05a455683ec9abb105449d8acd181d00de1d38b27189217d460740338012247c1f3844b088a00cc01b85f7141e2b945668a9915fb352c6c48ffe95cb2fbc8718ba6959b1d946794a0f87320ea424f81cd174d1ec61938415205d17de5f090e3173100de8788be280670f9c1d385f7006600dc5848af10ba618a46ff8afd14d117de5728009123e044c1f385f71a622ad453486291142))) (q (q (ReplayFast.packedGroup 6 0x206c473524f80c2006c00e8019151d49360d68c82a4470c147a5521d821e17727a5c0611e95486e030869f200e006c00c91e5008e01141cb4031869600c2019c34b006527c647989f0801b0d2c0064fcd8efa3f3276bc7bf1dad40164319004969f0d0c5a7474d80c205e403647498e9a1d22018c8c7006147a620e91e88067098c01946f591421bd28dcc02d23712dce44d8b729c7f00b471f49f1913627c2006c8c70019424601f9090998b0ea4662497b813225ea855caff2155432644d90c895b31f7c56c508d914e4232553c757154d425645190949fc316347f04ff58eca3fd272ac6d31ca92a4e43c8a92927b226c49e4b2b8eae2caa6cbc8751b2d47b640691ec9bff227c6ff4b0980822c227f4c6eb1fd13f1e4508fc6969f21f45a74f2f91423cba903c6ef240d464e43e91929e1b0eec78650af895642ba85ec33f21791cae15c872aa09f1b8c82750ef85fa43ba8e6c5832499452e387921aa1af079c8e64ce7817e339a863c0610036006400e8a50966f018400c801d00362cda820cbc1049e31426c9c0611b253d2e00d90d69d970cb41bb4ec1876611941c74ea38896403a750c01f04363c82700c34510d1359619b887d020e0edc1c94cd190fa041c1de901c971f007c0764b8b809635947414b7f866e3c84919801f24152dee3b98cd096ef23cc5b34b6b913610548b44b6381a20e741aa4b5b8cea36125abc3cd06cd2ade31485c8927b10544594937878e0d8a499c3d91e95236e439886881470b0415e826680c3018475140858ece1d1a041c1ef04b101864998b7716d601847504081a29629b2030c06116f61dcc031c91b20b901860308b8f1d4624045b5893316ee488c03180850106020449b86a7127a028c751877916b601845c78ab716fe3a945318d31040e21ac46d8e0116ae40e42e6888f16c6031c1cc8d76926f01845c78ea310d6380449b493d97163a8a031c8db0f723b0449e80629d833a8c0308901171d3af60f382269d33041c6d14e91854e1eba69ccc9b1a7139c6123838e9cdf007c0784e5794b636248634e0192663af249ec061127a2e3a5c5c06124392e1e4018909014b117c47340a380c22e3c37980a5014621444018e0096df007c0f28f2096bf0c941bb4ab792023a42050c6d103a61c02031c8bd171501860308b8712662ddc0318ec0813f1fec66b82ef24b1018e0318a97190a2a646c480850106020455b86a700c22e1c4998b770142027c2f288db16de39dc7378b63064a2d7c1e9904116b52d7e05180a1013e04cc09a80f316be3b2c1ba4063810a020c0408ab70d4e01845c3893316ee23d42f98b5700c617944418e6f16dd018e55b8061170e1bcc03187510ec22d6c1e9924f1cad2ade0308b871ce22dbc4998b770142027c2f98ab69ce301847384d7f94b61bfa032c3771afe09aa030ce9916de1bcc48d88db00c2019443785cd0b92439c6c584e124c30084076525f9b02439c088525d9d92234274cc9331d31496e31e8b669d472e1c4998ea2a49f493c11552598d961cc292bc87d10d149561dc90cca4a71eec3668e430e02103c0fc8362a4a318bc64f524f8146027c14181e50501493625f84faa4971f3c45e4b5f818e0d540748b5ea49321f458b4933923e24ca923c645116939c67388b86a03b0e4480e838ca48b031c8a94ded90ee37b2748c0a50146202474852438ed22232920c3bb1e6148fe10d8368a47b1fec66b523b83f209aa91cc895119d48de0778368a46b14c430e4c678ed6319a919c36701723c82918c4c109f548be0ad840aa45b1eec380522b90ce218c1dd8390a45328642cb5227897a1392912c15b0c49488e2f18b6e927b029405187b90f7624f2910c4bd09c1487e1cd8aa4a43b2b3c5c7521b897a474a90ccf5d04b11d36431874ca42f03a42e652158e0621741ab521388b248440bc8c76a4230ecc1b2520f8642212a8d7c873235d38c66358e30a41b2f7c6038efd1801482e1c991910721482601080eea40f0a9c3da51ff86ce0d8c0c291fea40b0ce41b19203885610b4036520186761b941b383630e3a1c7c0c2855f23ff0b6c03651fd868a0d1c54851fb91da218c3d751f990ca101c2068189059a01b28fbc6e50e4147d62b0818900d938462d58e10a3e7202c344858ea3df47bc3318f251b4a47c621888bea02b184c305819502d240528f7c8c1117a10cc6d251ed8ede47ae12687469c931f1472451e9882a106c22a89e11c69479e23388e6a3cb2d8c00d8019003a2a428f1c86f226d478648a91df8642214a53bc9d914ed477619d833d2381476e19e86e710ca0cec59b833706720f9c25f87450e9e1dbc12c51d9805e00b438351d780be29f43e4512b8df24312795d12b0c41294e5ab801b003a0064529401380263caa881c013220514460098510887f004c21f51178026445a01bc013006d1f9e00987e698c7004c631502d802640b26eec0131bb925d60098974872b004c1ca50ff802643fa2c9c0130b251f6600987d89beb004c6fa50e18026438286bc01321ad3fb60098fec9fcb004c7f250038026400a044c01301113f8e0098fe2963f004c58f40878026021a022c0130089022e009808a808f004c0234fdb80263f6a024c01300912cde0098b36a00b004c8024aab80262aaa66ec01319b93c9e0098f269a0f004c6834f2580263c9279bc0131e6d) (ReplayFast.packedGroup 6 0x4bb600f935f25da11d423b934aa5db4d7c1a188ed0e864aa246fc8df11da207c51993770bc1237e23a847711be20749a592ed01161ba499c83890e9d4bb601b92eca713105449e912107d54e1e1a08086a70b041c1de838ca35b20448d6538384960e5a9c0c5cf16a603b29bfc24b07194df635885c8a67300742799338a6f7040c1c653798a621eb29bbc4f70091207e087881ea347468c1cb92a9103e4d0c9b88044a6cb17b42f48b98a34711dc8d15361a6c24d92633c6df18cd4dd6375874f1016203400d5373821e118c1cb535989f2118c2309358a6e313dc3a7536f88b2101a9b6cd2d11894dae0869342a6d30be44275367909e1ee464853658362163418393638032007454353618b1a06c4183801aa6bf04342f0535d88c6364c19b83b308c249b41c9535b89f24d6600d934aa6af205c40a926ca6ab202c406926ca6a726244a45351901239e29a7c53125714d3619b83b51e614d2e27b84f90032012240ec2550dd6006c40e8f3ea5db4bb459b87390bc14d2621b81cea68f01b49a2c4dd0b914d0e37586e900893c8679080ef00ce089a9a0cd4b1eb54cfe96185cca67b086c1b3481f903a207c936533b9e5a04ca99cd0070bc14cde23788eca5571a1c955533587a607340975333867a0cec54353318f661eb40fa82a8a2cf1fdc8b3532f8ede4782996c8f500194cae65088e7101e49b2994c0e506c94c9e127887b07254c9631a8610a647211441b82dca64310dc21a806ca63f17342e481850abe01b298ec6210c3a054c294806ca63721bc2ec5311914a228c5fc443f9c524c4445f88bd0cca10fa98cc3cb19d13bde3f78ef71c9d4c5e488902ca62b084c1b15313918222f4988c7e3087d4c3e2cf8edea61b0a8c00d530b8d7e210c3605309884e10940364433886610c40365307918222f421987e6a60b145464b51ef922647ba65bc6cd1c861eec65b530388b20e3a980c8d11aea38ba97fc29b08094bf61cc836720254bee402880700314be697c86ed0dde291297cc7ad0f6a0c0440290349a3b17ec5a38d1ca5ef03742e652f5a5ea2eec3ad8c44a5eb1d4c3b08bbca3eb312c3b08bc280c301848fa51f980c247e2902c061240947be03091eea4030184900502180c24082009c0610025440e03091028a230184288443f80c210fa88bc061222d00de03080368fcf01843f34c6380c2318a816c0612059383e0308e0e9bbb01846ee497580c225d21cac061072943fe03090fe9beb01846fa50e180c243827f6c0611fd93f960308fe4a00701848014fe380c23f8a00dc061003500660308018803b018400e500780c2401a66ec06119b93c9e0308f269a0f01846834f2580c23c9279bc0611e6d29ae0308a6a9c0701847014a9d80c22a72714c0611c5136960308da49aa301846a84df980c237e2696c0611a5937ee0308dfa995701846554ce380c2338a028c06100a1320e0308c8280db01840364ca380c2328a657c061195d4bce162841ea38f102c20281a9238d4bc63ad82391913322444152ef8ea6082467582c506a54bb60308f4b0032007400d80490e914bae36587530dfd4ba603086550ca201b2973c0e903061732916c6cd24594b9616b822aa5c70f0483e52e18dc61b9454452df80c210fc45f82d906d14186030801d20c14b6e03092db0d3e1a7400c52dd90ea23a296dc0610d3e1a7400d900715114b664739223072d4b5e2af85610ba147fe030822121aa1c7c2af91fea5ab299464292b110ba0dda969cbe7047230ea901c06124054b46030851122494b3e16d82d906d54b3607283c91ebd46ae41291aaa4b723cc92d503580c2007481a524d80c221ec1c9874b249a1d1a965c5870c4e347c30e92c982fa49c2963c5dd258b02e40884f3b83623cea75bceb71b91276e1cd82390eae1b2c103870314b2298c5328c85133e34c492c873306e60ddc8dd826706a60d5c2ba8199057a05bc4a889daa587018432d865f00d94b067409258a57f194431252bda576318444c8c36a577225444f8c34903321d440c52b98f6a1eb418082a8a56f018400d8019003a28e295ac7ad0f661bbc959c2ff05511f6603089110fb145ce43691729ccb21ac73252b184721d7439952af8b0612fc29952ad804614b415552ab80c214a4036864f029a1882954c10d072d4a9e10a8feaa4e3069c938483d8d8220f435f51f389f2167c8f952a583624a9251ec63516cd191e3668e430f76327c3fb87011c9205cc160892f192a28f463786770cf6191a952c1a90c414a8e0a9840aa5431fbc5eb529f874a2f1a94ec91f241d4a6e0e686c4a533268471a515d8c22182c0cb915ca52f08bc92c5295863e1292949c0611096212418f85a11e4a34b446252918216021a393c57b0e4d4a3e55d8c74a51b112c196837a81fb03f4043528b838a1b02762c8951d894a260048bc8a50f018435b81cb14d6213a942c24b1c3102d605a81449b8f133c6e3528384ae1d1a940ca2315762352761c8971d86327a93fc5891b2549f669189eb11a6233c30582f30ae238ba7e5c6cd1f95371e3aa8dc6a4f72f241968bc6a4f3154c29a5277a25a22c293acbfd040e2ec25a5cb4b175d49ce033866ea4e302fc0ae526f80c223a492688e4a4db018400c8036a4d7046c60e8635185549a608285dca4cf092c1c75265878610340f6825a90331a7440c88e4a4c7)) (q (ReplayFast.packedGroup 6 0x648e28a88a8f732c4a2f861ca833024417f82f91cb24894312808907ea054c26c946ca7c700642c29224a5ef4f8ca0c4fbda5ee3ef2a3bcc5f28aa220a755d321067a3aaa288c337076614441b15471a3422ffc1938415224e24f2a0ccb3b0ee65062a31cc5917e2314c77e8bc2a85b0c9c9c45419a8e2519ca3b84790122396459d8717088a50b4432861d0c4a50148a89418a85b51c4a3b8b3b07161114a31942d283319c47ee87510eea1d9c34093f1283200247838bc8a85b0e2c59d946328e2519ca3b8479012239641838b3b0e2e50b4a3d93e70d0250faa3dc36b280a1892906cbff241a2ec2a3bc87d28ed50ee9f8868326c6007400c943b249d51dea33838b28ae51daa3cc5510976137aa3bcb3b0716518e3859462a8eb49c4311547196760e2c385887528e151ce9908368a8e31a54a31546f98062f6419383eaa8db0b74036546b9cb21872a34ce811ca9519e0478e59280d51960048c06a8c721a4310861d0186517a59dc38b088a13143a892a516764e740ad83f51186517c30e845b08be4f36a0786710d021a4c9b1801d249e2a345408a4f11e64f32a30c7ef11a9517e72c84bb0115517609385cca8b70cdc1b35459a4ea2f22a2bc46128994a869508bd4a8ab2fcc1cf8bdca79b1b343dd93cca8a70ecc58a5451981e513e2f78c38a89b1a4c43e801d00323f6aa25c87d0bba1764936810d09e60122a24d4450b99511ea028e5aa88b50149ce54438be2305a9ebc8f127ad510662c87ef18a550fe2ab85a296772cec9ce81a9287b50142e653c784520b7258bc871162d2cee59d93c6a87723c454453c79c56501c9e38693003a138aa17d26d1a3d2cee22d8b3aa7d7503ca04943111a62af46bc888327d522164428868967750bc59d4d57866e37a259dce2b280e2cec6ab84e4967738ac31244e5803a006459d84e4a87324544275437a86e228444e8c00a86f301c4528c5aa85f38aca178624a80b02eca024db79b6e27644304fdd9fba30144528c58a85f0234a175435985230642f18c42a867309c2f28c40a8633f3c630542f89c6139c0108b3aa85b0be4183932109023c662ab884e87173c641c592a508b6006aa15c21705b950a6427855709c1509e6248c5f18ae234c6d6922c9e330e2c9528f1900355066a0988d31a4a5062a12cc430be62eaaa11c1cb00d9507e60b8c4127ff17c45d44f199e321bbca0a4f19811a3c6400f93ff27393c661c580231e32507c37287172846006c0ac81b10c46396429484dea8470d141819421854207daa0fc02309c550768d08e811df9503e9e7940ea83706b42ed541980124fb460154179f8222846025415860e0bfc3d75413978a317c5ee83a9178a315462f92f117e550464e98db6a81f4fa4630540d923e213a9d7d3af1851502e9f08c5ea813296464d8d23153e234c4418c5e9e33008c26f80690aa23c64a03c1b10352188a78cc01f1e3150160bc815ca807002460253f1a7b2317c9f88c60a803348c8d053f397a223cc5ee438ba7e60e2c047801f1e564ffe0ae81790b994ff61938db6a7f721a40fb887704bd4fce1c58091011e4fcc2c185851dc6427c23c53f98da61cc2969d2d317714fce1c5869327e54fde99093f587660d8a9f9c08f0c3f008c00f861f02ba01a426f53f191ee310a9e5d3cb183d4f8e461848111790e2e04883451e5610049f186e50e2e1dd43b381f710d20e2c12f53ef9da61c0c7e68bd7040e2efa9f1c69327c54fb68098882a7d7315c6248fcb18b94fa644a889d18b14f9e2438483109d4f669f393d918b94f9e47888f518814f961e49124a7c7008c30e852109c14f8662b8c4918a231748d08dad1f991aa63548c56a7bf311c3f78c44a7bb160c77153dba76230a29ecc8f3187d4f5e62b8fcd18914f5611c8ef6a7a7312c5a68b8918a62f0c5f88bdb13b70c944ed53d1913a3bda769ced3188e1b4c62253cf912a225c62d53cd91a636b437f53cb8c7a30e29e4c36306d20f3407747418e8221a29e3ce2b0c394f1619292f0a787155c26f53c190f2177a9dfc06d0a523f8a951d20325454ef60d681a708194eee6298635185d4ee6034806b08854ede09a8f8d1e594ed648f929aa7671d4c92c8d2111054ec62f28c42a75f17943408c42a75b111c2248c6ea75708841e3836aa7531b7c2ef85dd0b1248c29d3c2370fe61cc29b0c91f039a0f249b084a51b760c6418f93a50d821b142d08f2d00da061c09a53a58d1a1a249b153618792073448f9321086a168482b86c500c21a3434493630632128c9b0884ea6c7006c9b15057923e415a9d1c31527431184251539f86421dbc140539d9e563964312539ba6660da29cccf2b0c4a39642e85397900a201c936532980da4c849944335866a28529cac81311d94e4e434833b067a01229c8c86706cd4e3e36f876b042a33829c6c21d06d54e2e77185dd09f24ce6082926ca5db31945f151a38202178281bc6df0ed61d1a7f4c13f206d3a56181825891bb1a7c46e48e182424b1246fc1010189237634e8f4a903b0d0c1a091c0806f237c34f869d006e238446e881d2436219c59b481d8d3e1a7440e82571d2a219c1a093770e9d3a5612b8397234617547f4481d8686006412b92a8806f237c34e869f006e04341a1801908ea4b6201bc8df0d3a1a7c40488e708ea207401b9005166d237e97688df1d29) (q (ReplayFast.packedGroup 6 0x8413b855d098a1d44a41900d26aa1dec18e92e9084a116422d84450ca619249f8940b1da6503ca4d93cd0c4e100416e81f9210652c455e88d127be4a843818c9b153e220c1cf94b597c252ce2f78be6a96327146bc8703110652be5f4839f17a552b62f78c42a6ab0e2c13b8511290612f4011855d0ede52ac22d825926a952ae19f9058a9530a7c3da54a7a6460b749b4882f294b163c00e45118716157428894998eea1382a43c69324d9520e0d89482a83b21a41a383451fb514461c594990ca6192428893f125d20ac42e382770aba18a42228751290e1c5c3b383f108b2109418f82dd053e503ca0993c518ae2f04628941d17dd4f1680993ed15322a7c54b8d4b1972348ca3188d111a635d445888b5254210749e291a1294a19dc61d53c5989e2efc9e28beca94b46843e087f72155504e5f98bdd064a504aa4fc091287e4da2a4dd2e9084a0ce41f893e50596102c30b945b99ce176aa17c34504513f8600d944c9bf31a548068c831db1144622f827687e30ce4a174387835a49b21c0c3fd07e20b7213bc38b04ee1c2c1c394150a221dcc1c04511804614447f081b100390e061c58df9070e09dc3859415293219249748381036211e47a6944c870337e41c382770e16505438b838b1c1a171c32992e90702523c23c81ad0346516c3b584fb0bb5516e796812d1f750e06a0a83810eea4fc42228009180a300c5d88c0717922fd47e083a9159a2a5c69188d10fda118c85c944a87033b741c0945a9bf30e1c13b870b071637e430a88e30f5950666018a6917b14ede1d192f09bf30e1c13b870b282a0e2c43a88690a22383497485dd035a03047a680448a2300842988510870f09dc3b9838689cb1a0c35886af26d200721c3d41904ee0e1c25c84e503620e2c38b870b0aba37e4272868128324edc13b8445293e1dd4a4d549f871609dc1c384db0aba1394340866f0312061c0d88693003a0c1ca1f871727ce0daa9dbc277070e12e4272870b276d515e327806ca76f06c443c86931b260074183874e870f13941c582770e1652642e394570ed206c4437869310d213ec2ef83871c460f5c873848d276d515ea0c949f0716526432486530b8e09dc27287170aba515aa51cc17294317bc620508f90fa423aa2bc1b1088a1dd4a4d94571d56454419d808908f1527e3b38276a8331a542724df99956506423c8df91a5a122c17f82dca8af515c23094898d26006a272c38b29121392a4ecbc7254231d2a49c18703120da2a47c08f291d3ace1da945a89cb3acc1c594990ca6171c13b86490e2e157422287750ece1dcca4d8eab22a2139419d9492a9374fc47ee8009180230145ff8c031762301c5e48bf50fde0ea44688d2515993ace1c582770e165264a4186550ece3b8c8e68eb31dce189aa4cce0d0715525e24284870d894fde19b93f6a537242c94d5495876e516aa49d45f0c4d52462c6801c9e9b0a7400d86ef1e99514e19b9452a44f06b40d4808706860312643cc0517e2314c62e8c87178541ce7438d791106300c5e08c5120e62fba13bc38b0aba446413b900d90ea1a542ec427784ee0e2c2ae9119244e06c430a8693201a11e4936948b90fa177a913c2770716157488c85d9213e176c43181ad282a11e2240d32106c909dea48869303620e2c2ae911927c609dc43785df24da0c1c324943f29264ba213bc751098a1114a45838b27c6194ca4886710c924fc42ae81b10d26364c9aa93eb0732502c769943f25d2171c270877b00460074a2b830705fe42a4240848d264607e410e8277026a489a9aad11927824d5491091bea6d30c1c9b45493923642a2a48c38b27c6157488c86552916523484f85db1cb206b4a47c09108f152362ed92710c4d522e34a838b290e522601084bb0a21521e1c594858aba1382a41c08f0352396431354819222439aa3fc31f2871506643e9257070e177a9f1c38b0aba139a59dc6930039144631384e582fa06a40ae438b87162cec27294190e161c5ca0a851109b64a94a4093e328fd520698e8621053e0fd43d79409905e0b72288d4670362139459d94190e1650549f1838b28f214442c6801d2811519ea3c861ca85f480c1b4541989ca5064a178b3b07164a949f18ee90a2218942c68401003a1ed44318fdaa85f139459d83071dd21442a0cc4e516760e2c91a8cb1238b011402485da8a231ecc200862489cb13948e284db07164a9459d870b282a1c5c26e85111fc20064a04ca570ee64ace00c947c8a23505422286210c3a3e9c09b815d0a5e28e4033817b2566230c3d78a8f0fda226c4018479150e144435393fd13a62aec66b87731511471659d84e50e1650541c591c503623f8400e8e30a38b2cec272870b071648d47184fa79f4e0062718d479238a137a272c38b1676139495292f71c620e2c9529409289a11e2a04c38b16764a947188c7b003a0064024942ea5ef50f43104e3196760c1c718900ca44f4bdc55e9227282e234a913cc0718c2226c91352f7938a35e43818883256b2fa41d28ba0a44f3134a2a94090e0513967159407201a139430e8fe10b1a489c03592b489cb38ac2728624a38b01ac95c500d860e403495a4b3b87162cec38b92f72832519c8e284db273a51ec0ad947f94ae1dcca3ec08b151217bc3409084a38b2cec3b9838b16761c5c97b941928ce51ec3408693003a) (ReplayFast.packedGroup 6 0x1d4471890350ece1dd430f907d270e4fc484390432989495ea318e81293d410e9c393f124ae002482193eca0fb187c06187750ece38c463d875128f2539c9f8907d28ce53166018c57178231445f787ef296f3bf47408c74a8cf41f4a3c94e727e23f74a3386710c39519ea338bff17d62ef4a6d844b07465332a33d4451dee4b4c7c8c5e51f2151166008bbf298a2fb283ecc5f275e519a30fcc7b01861d9c3ba90351c621c5c13b861f270e4fc4a5b8c7b1c62030c3b3877504ee1c5c81a94450c3f1d4430f86710d024fc483e800928ca300c6008bb117fe2f241d487ef29b141f61d98ee7866e21f483e8b7e8c3f137c034947910fa187c31192711dce17841cb84fb0122096aa88c6710d8153d63f78e551c9e233c02082ef0ae6067487c43f587ea1fbc61085e5187553867a5926d071952e62c484faa88b495c9c3d4451cb5495e90b8fba926f4c8449b4fcb839a3f2a05fc0bf0089410e690920ca06b38c481a503b835e069c3115035811e39640144e3198f6030c38b870b04ee1d9c3ba8e3109ba466c821925712821ebca6193870c4240d4a1f919b128240ec3d75035923e53824a0c80725f6479400d90c7256e4d8c927903515120e8c196844b1281495e82180c30e1638c426e87670eea1c5c92b938329e9495e046825f0052466c27d87a929ea055c0d3808703ee21942ef504381861c2c718919b09ba31ec3ba871704ee495ca8893f127ee002482192b70f5e530ca5c8089270e0d0c31088690bae0312a88d19b123e4fdc82187af29864e1c31094e1a9c242a4166831f2a1f1adc25050438fda201c97d801b256e4d8c92790350d4e2a2444d832707521054478803320862af446852b380324acc52b5387a9e23fb414c8ea6a4af030c385938724ad543634386212706067c415882d0d8538c6061870b28f238c43d687b5100a00a4986550b82ee3b9aa84c41518ea2f1aa83c0e70b995416036950381ce4cfa8cdc52f2335540614c94ff86220b72a62c32d07465312a7ec045008e46d2a7dc337076a0d8aa7cc2d3088553de1cf8cc2a9eb1a5c31054f38d02427aa76c52f0d061872a64c6210c4a1a6472c546b832a051aa23c3ed07d60bac14853959136532263dcc7b0d36188413b9447034e4e5404784fb1a3d511e34d808f28d5452634d808f229218842a88e5910064e0a63dd4ed18f61a14a238620a9ab200c47554499a162b7a63dd4ed289231eca1f80c30e2e1c2c40194c30f5e53cca6a862111b2213c18f83190551535640187af298653c4a6a8feca9e7512440182771e8d5126a2494ec9f1f05ec7c751cb830a472aa6ad4d51d4d53c6033815101120aa2a77c49d09420f4c7a254ed8d2a519aa75d353041553a61968bee9987330c44154e78d021872a72c0b9008952e6a71852929861ebc14c94b8a9c71eb418087b4a9c352e42e654df873e0eac5ca54dd97fa31d45f454db97fe3f1c5f554d9a82e3a4aa6bc21103ed535640d94d385321eba9c3c343270d4e564399394a9a308741b154cf927a2f4239dc73b273a35242e654cda0e62af2a65d3f10011532620a83eca98f177c05c8fdaa07717349f5852f298652e414c82c9059650ec00c9363218e4adca068a45151200249fb921715223ff481d54c588964bc2a61c6ef29834c343d740c3a90a030ca4c855109c652fe9f585cca70705340ab938300d9030e73a80c2a97b49c42ed54b980da0aa40708088a81721f4a458869021a1bbc02253eb8c3a35243124e759dd21dec4008e74a70742e4043527b9e0e49ea128c391071e0114128926c9f970f240994fbd88962f8a703d3af18bd35260d594048187030c70394831dd21384271862500d23f4405d8d48818750bc34080c29b5b203418c940c9637300c6248c5718ba2fbc3dd8fc71b5a3f221c5d3eb1106521c54c8a5b1f95030ea17838b04ee4fc426287511dd21384271908700d2157495f8fd124e206ac0618b1b0ede1a4c75393831f7a502a9c1c87d27052c6e7dd94b907922c6aa5dcef718a152e69f894b78012300ca53cbf50bde2feaa43cc0508962fc27e5d48708963f2aa4fcc0518a631645f894918fde31d27e5cfcb17f9521ea438be89f973f2c600548797da3fec7e454838c3a1cec715542f9dd213842ae861ca817300c5f7844b28154f8e1038bda9c0f194c70352f78632213a753c01902b922167a284a08e77187497b808f1cb10fd661185e518790e2e13b838b1dd21384271877b00d2155c2ae92bf18f2452430e815d0032204418b884f11b23a9a1c5c87310123ba427084e311ce23b4034806b257e211434d869902ba3b9c00f8019055a0c2439d886884ef0fd43b9827687030f2c1b2427787164f8c974827707ea50bc25e9491290612e432493550ef20be4a4f88850a220e022c7c6830b1d50be1fa838b0aba13929aad31b10de521c2ef4511867250ba272c77309c10fd628882772922520c9aa87170716139465584312936007425c84bb0d260fd2a4dc2ff05f20b72272d3550e2e09dc2889491290612e425d838b0aba526c327806d09ca0fd6313840107ea0b7442394a6a9374d541c5855d04ee144425d94912906136c33781530c4e116c59d5491897a12ec3da941518d6100431381b129214f3643c85d8a6ab144425e84bb04ee0e2c9f192e9295214449f1838b25d2171c25c84bb0046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa433887a7068a450a3d3c76d0ef21dcc91287510de22a045438a51148a2c5c9ea8a908027009c00983f58c3a1544272401384ee030c01c87a7004e030c3b98ee909c618941fd87b3100620ac00983f493d3100c3da47a784ee030c7a7802711860fd443589011006239a1fac0270ee6030c7749225149e1de4522876d14a213141288a55040e3724531899f14b2348c547808b01120114023942f0ce200a4272806b00d209dc3a88a87112a47ec467886310ce1fb41cb8a9104720e6c48d8267061650a2013c02707ea030c13b87a718f209dc06183f5004e1e9c477803913d24894312802901120fec3d988bd100650ea4f4c55126111e9e4778f4f118a1e9c658931d15122a3c14f88f122922a1a3d3cf4f0f4e48940148a89151e022447b943b0d0a2a323d3cf4f11de186c2038409068e0a943d48087196a50ea013c27701860fd488180390ce209443a880271a2652642a892250c4a2a2452a83fb2a3a1ecc3f6880310562a1c45e8e93112a2a3a01cd2070c36221a013cd11220619c41fa8e750186094413b84c50ea23d3c689949900d201ac29d85510aae489401488c31512295402380450112294452b8a8f149e022ca8e86cb11062a6454f8a9714b6352c65c8d23190a1bfc3e391fb10c6219c1cb840515221e9c0138695150d009e19286cb13d2009c01c88950d56027c8b089511c6a0c847c5940d151947eea5f93bf26c61fb491c4f4f868a3d3a689ce750ef634463ba87170e16440c1fa80c304a209dc3a88d111a2647ec1a282a71eba07da8fdc6950ce247ec30d840708120d1c152808728fa295a8fdd22500521eb497c8a8914aa2a1c54787ed2a4d3446385910307ea030c12882770ea247eca0485510c3651e444384330ce23444a2ec347067e0fdc5448a87151e404c3d788952a293446a04861b081a0a7c688806ca81318941fd87b4a3f71c2c06188030f5e0a7c21393be910f0d1444351038c3a1544a4c910307ea030c98e829f04ee10942028db50a2250228a4c80323f5440e06183f5263a0a7c38587af0e2e50241fa80c318f3109498e43f587ea23bc45e914907ea31e4715c68127e10fd6a9583f5018609dc8a490a30c4a00a4a2e8e2b09c6230c88183fb10562114a448245848a0c22a2ec0c32292428c014952b068a09dc8a18e2b07ea138c63c940f04a2030c8a490a30c4a054c01486711cea54ac7698277098a1d4420783fb06424bf42eb94e70d26006c12283090fda20ac4678e93157a0e6425181cf270a52c40fc945d04f14bf66268c5b1fd631828a4c3f5285d450e20282a1291131e6a9583f5018609dca6481591c563ba463c801b10220a8412291429c570fd473a877a91b3204448492f68baf315c62e8feb18910fd66fd8e750e161c5ca95877511b2030c1a2886904a209dc3a891492146189401483f50536109420243f582a6428c1a28fed00da155c1fa88ef1c564fc21fac671281e0d143499237045e3d741fa8c572976317a1facf611e5a4924338940f068a4bf4a7385d70d26359c24b8493026654b41fa8e92aa5b30a49fdc5ed175545261a2861d2a5e3964a8d80912a592366061834510d245249fd86990d0a2364a1f8d66a7f70d1430e952f1cb20a6c04893faaa5f1874310855102a601b2a96d24904bd54ae73a80c304a209dc3a8947b0ce2428c9128029151229540448a511502547434a8a870fde227474988ef117a50eaa8ec045008e0e641cf838d152139d6a8e87670ede39d2a94c34710d1549e44a952187523a4aa8ec767018650bc77480290ea209443b784e3244a1a54a9084e100d608b4a8e55258f764f8aa91cc57188e2f5c5df8bed040e3ca2a90c4c5151229540448a4f15022914366820707521c0c64d8a9f110623bca1d91031189547e2c4858d0e9d547634983450dd648dc129801aaa370a6c0fb551984e20c229f1d3e317853d5e48f86bc9c571a0c6b34d6b94e21e4a443c2a7081909460618277067238ac128855d0b8e4ba49018f5707e109466b5876d1c5617340719217018635ac443833904ee3ba4270942f257e21bc34984fb04a2339c2ef488786721c2c38b84dd10d2221c90255178672108c9f255158fda3a4aa10c4dd07e135ae71592171f7638ac0618d6b04ee1734a108ee929cd544e19c821300360a841228317080a0d7c13c542181c603ac19c87510e2e1374902920300da0e642028ecf053e0a5c14d815915122a3c540947b112e19c4342943b150e3a4c3f7876714a138ae7068e2b09c540ee31e8c229fd73f346368e429acf006c91b8feb05ee213a1dcc09f192d09466b383b92076094291bd421003538ae38b80c304ee38ac91284df00d2376619c84231bb248daa5fc803277d38ae19c85511c56480c38b84051d9e0fc40ad874d053e0a6ca2f549f921a22f2061c0c3293e38c4272855d1dd252faa6cc257071d5336a72920aa93f38c42715475975a297c5e35467a7d64e7472c808f28094e1ea3a85dca0fb31b437f4e318ee6030a30fc36906c60f4407740c38c3e030c3298e0c8187030c3b38e30a06b47744344e318c3e38c481a93f10c92383281ace310c3e157406187170eea38342e38649206a300ca6590439d5651cc19d8a88a06b192481a8009294d40d68ee94729e8f3f0445a4e3184ee21d48068f470b1613ea63dc10324d9187e6fd8c7b0186) (ReplayFast.packedGroup 6 0x139a718cc27108717a460b427784ee38c425d82ad002612e44214df5905a1b12421c62702fa52f225ec6bb094109de3b9871701860ab4009855d28f2137c01084b90c4e05f40ac806d1bea09dc21890ff108620ac25e93229beb1c5c1f8920501de048c2ed42778186004c2ae9479055a189c0be866f0e1601b43ba827724921442444cbb504722f8a288c91f063e4c24250849d039a0f6a061c0c3055a004c2ae877322324c6a1c5c80318d5030e009864925d21954156855d04ee0e2c88c85d910ca030c25d8627291a1dec0ac85108c2b304c2f78c3c8a230c7498494ef080a210c41584bd852e5292061c2ad002615741c591190bb221949748277018647e40ad91c505364c24202438b80264ba4156855d04ee1c5c26d80c30716189c0ad91c505360dfa1c5c619239a47e42ec437f863e4c2416e4349922237d2189c4a11112126a156c2ad002615743b9877909ca446491084e70042008c32a85c710de1a5c9aa900b10d20c4c775834906fe3bfa189c51101050ab66fd80130aba0e2c27386810c2a39f473a80130aba0e2c33781890306019c25e80230c2e09dc3a887750ece3e6c15683129f371a54a0793f10ce2102492482f509360e647cd8c5718be2fbc62893d517813e6ea0793f10ce24ebc6ac8e930fde3c6660885e918410e2e78c80130c92194c97485c71cfa136c30a84bd0972008c01086710aba18a4262900d1f360e2c58dc87d1db90e2e9f88751210e2c6c1c583991fa21dbc81dcff9074652d27e8c77b043a4c841b54f9b8ce213143a8908f27e2421c1a48b1b10d20e2c43c94af294e528c7cd92a11d862f5a7cdc415073e3fac5f645d797b2317460184150bad3c6613b80130c2e4ba42ae8e7d1cea0a5c76fd3090811185673e84bd00261854a718e749cfb004c13b80c30aba137c2ae861723f24ba473e90ed068e3f6a73ec3450536103273ac6930d2e0072715c6830d0e0072703c33910d1359e61390f71881211681d8c3c8e830ce421183cb0e77101417a849c81074c24041806c8d330a5c036403986321282009c039002612ec01484b90042246c437925f0bbd138e6078c1f0bd62e8201cc013097600e430e43fb86420eec24d43f98f7630021becd111f3500e613b8013007212ec25e80270c4a00847e8837d00d21cec273438590f641b21bec023004212ec3128fd100ce0ab40bb8029239e1a4c00e83138eea1d9c18c84a1093620ac184825d070a0df452a409d979a081c5da4039807210a44618039802612ec01480391c561a64342801d287e236201cc6950071020e14b94fe8073004c25d84bd004e00a431280390106027425d862507f212f47ca409d81061dbc3b388451056054c25e84b9004609dc3a8809d06721014271806b05560bf48df409da81e19c425e84c5013a14ec26b8e0729560c4c5838b49170a2f6462e8c57189230546128bc117de081c19286cd073648b4a138e7d14b2114c20d841d1a4638d48b388ce86271a049f68a9914b60c4c6ac86cd1f9254943814313981e1d0460f409d804608a4036831305b9020e0a9808307f6108c3a884c5081e4bf425e930909ae02743bd4d1384960c221fdc4d92611020e13b84c50ea2020c1fd8339080a344c62f943119362a7c44193af0732135c1b182cb00d9344e19c8405050a020c769940f098a1d446898c5d18ae31446248fcd0f761fbc52c8c8d0f25344e19c84050106138c26b877b123e26dc688c5e520d11d062f18c3889c70c4c03643fb8106211441584bd04ee13143a883fb0d260074271806d09ae381c04ed40f0ce2247c4db92490e82027259dc5e3187d1d063a094af16762f5c9508bd117b61eec31e8ec496770e7c574c5e917c11d064418e9315324f7c52d94411f9a3562271c2972a320b721fdc0830ef50c4e14b8b3a84a3081c5e040838e2e1364349806d003a0a5c9914039802612ec25e80270c4a054c014827709c61dbc01c8339084612f4202808305ea0942041c02301060aaa01cc4e3002612ec0148693003a203401c855725ed00e62718013097600a43128153097a009c01c876f04ee0c4c349801d101a0fec1fc806d05a61d041844313804608a425e84b9062601b42ab94ab15d2203442782f505ee1014432874e95d3008c00e82ab04b21014432951e862712f4041831304a20b72041c01d07ea0b242028865067e020ca8f44e38d02004c25d8625005212f40138039281e19c426287510ef6421c271840f0bae1a4c00e943f062e213c3f688cf1576352c98484d72866356445a8feb2795138e01c877b04ee1a4c00e831729dd0fd62bf858d109d094614b83011e3201b201cc1530e2e13640368693003a0a5c189842505b9009e014919b29c60072009c02707ea1a54061802704a2004c47788bd0072428c91284e3068a18940a980291a21138e5478a8711e61a04546403984ee004c47780270072200c7b8403984ee030c01c8013004e0944477877309ca3ba42718557244a2a3c54388f3151a3b7c5744013804e0fd4013949f0025295638588688f4f21ac4808ca08027004c0618251004e29543d390a30c4a0fe40a98029244a34463b9877909ca138c0358557045a1a4c48d8d6710c6409c63cc0ed0b991e9e34a90a3244a2a0454788970ce21e9a52ac013004e030c13b88c314aa51eca97834525fd295634a940f2146)) (q (ReplayFast.packedGroup 6 0x2a7c54b8cb91a46428a71ccebb1c7233cc1d483ab1ff2464c5c84e399d763f742fd8a99153e2a5c6bc8d4b1b12274c65c8d232802532c534893d0d46152c8348e3916b2428c5df4e39882a0c9c0198fe70752468466b88d31aea342c6848b81168a38e2a00ca9f19722ffc5d88c0107521fbc72a8e9309d219c484f4ebba7da2a6454f8a971af2352c65c8d23241a3aec5eb8bd5178e3bf45d64ebb9d7641a65de943f189d3aeea2287ef28e231d40198bae9be337c475d93f10c9250ec83491e991e22f045ec8c03184a105419391e914ce39f427494f2a3d336245089193174d3aee3148ebb18be301c6308bc517ba29a41d48ef09d773aec6298c5d180a31645e18bdb00620ea477291a09d7718a475d8c5118ae50645e08bd918062aa401994009d7737c41b686291fba17eca2e8a9923d23aeaa2eccf328ba0ea45d98ff90bd219245da545d97922f2ca6585e90c922f328f4ca99153e2a5c6bc8d4b1972348c7a391e9177a313c5ea8bff287f00cca3851e99fba47a45ae8bc917ae532c35190a2a3d310545738b65176230041d487ef21461b4c3e093a723423a4c33b91e89be318a46f893f10c9233eca1dcc5f28273064815c5e9185133ee93d8cfb2026423c4788a6d18a62f0c5f89487205533ee93d8c5118ae2f045ec8bef18060e6c77e8239089633ea6f8d413180e31845ee8df128ed504e92b941327da314462b8bd917de300c3f784151c49504e54c8a9f152e352c65c8d231e8e4834a848415254143fe984936e9f333e642054f7d8d020df238ac425059e1012384ca710f21144628887150e121ee43a887cd0eea1f843ef8d07106e20ec0a993091efa4dbc87f833918ee43dc79d845b29114dbe19f936ea1ff4c240a9943f0362116c87f92e90c4a3cac00e85349efb4c240a9943b02a650c43109249287e1114a07862903064b8425293f10732504ca2b8883160e2d245c28c5118ba315c5e08bd917de30947be8c3ea8af2a6454f8d4b197222c4a31543f893a12840e383daa8770ce4a498620a8634ba43105429981218f460643ff803a0ffc2958626a84f203c42745119bf61442a04c65306f948be1a3922e9ba7374c46853d5a5d2174297ec6210c3a054c292806ca5ef18a4286861ca567056c65890ed080e189c97492e10312154c3374fd1884a3d74a8d461b8d7a125c35f451184ee1dd428886e11dee005430d93630d2e1b8477b801526c605647e883390e42088c10d86210ad6189c294853100da47e497e8a869fa31b8477b801526c6056422e88871fa1186e28886e1002a3bdc97b861b0d2e41827e8c72115723f44112461ba5ee1444370877504ee1d4430d872104361a5c37080151dee00749594b2f87924ca230dc6e1002a3bdc5978671191e1ebc3da87ed0c364f540d88687227e221c20693f128b94f56338801b249e0064353943b112a548452252f78a221b8400a8ef70eea09dc97b906102b24f5419c87210446086c31086270ad64aac97485290a6247e43378a8925fb06b497e53d58dc23bdc00a90610e4205643708ab9191e1ed49ea8529263a2ae49ea822500da0d140c4840aa7ab0b5c10c840b068e2a22830c01920c14bde28886e104ee4bdc3908223278b4c7497fd2e925c20df297ec18701894bde97b8510a5f34b8498e51fd867e47f297bc6e10eea09dc5978ef7191e1ebc27d85d90bb621949de9396802b201c00a52e18c96515a8d3c01d24da469a77bc52f100a1eb2288cef71832144462f8681295900e622d8038a2d7233c3f78d589def1444338940f0eea09dc3a886810d261a5c9f88ef71f36144487fc68122d53bde87f8c511782315c77b822f04722fbc19f887d24924b84954846b003143fe939916b1f7618542e487ef0c523a4c87f9197202547ee20d88b48a2347ec28890869b671fec4a84511a3f6144413b8db31f3731947dd4db39b6647ec9f8940f0eea1d447cd8b49170a31445e08c1518ae2f6461f8bef0da60e6c19282391dfa3bdc5338a6d0cea19dc51189c916be0dcc059845112aa259c2f880fa9f3747ec9f887750ea23e6c939cc110bde30ea7cdcdb327da2a7c65c91031ff218542f78efd17c136ce92486e30dca36cc43e935f1f35497e87692e8a47325444d6830ea3f7144413b91cf8c9217228b5c37d02d545260fe83290466253a288c511229205aa7bec39b064a08e477e8ef714ce29b433a86771a9627247c5925b06e61f043e18f7ca29314441be514380d649ca881cbb9187a3bf45f350ff90c6219443e872127da2ae454c8a9f1a9632e4a3188b51162103c1628405088a4f127cdc8631f36178287bcecf08160bfc155508f91e2518a288c511201a539c8e6908f0bb1428ea7a91a0a11f18840ac94e7239a32c443e81110bb541b61cd832504722e2a806c1cd26153766854806c8c331f0c64b45118c96193c036877504ee376432593090c9e01b4431886510fa1c8410c822315721444205845b02b6186480691c49d6b167ca4b4dd9a0da0ce411194731bb2056c75a80b922d6189a836c64b0c9e01b43ba85d91b0e4734313815b1f36492443483ff0a21403680684c2a0d3309c4218c5c9b6747346d98048a01b13cc1564fd185ae10227cdc6e30dca011273ecc511caa315a156c01d02b2189a13bc2770026157488c80c3055a4f3213bc7670187004c2ae80c304ee) (ReplayFast.packedGroup 6 0x2d9aa32c041007e1ccaa24c6cb152e348c54f8cb9013e23340ce92590e5e00fca24545d8c9a244c9255247883a491aa2bc6bd0fa64b82a24c57321f13a363a884c51d1a030a75ec2cb1d79134626887c50dfd51162b7914ea0e322744678abb14e2352c55e89c51d8648b47e68e43199e151c16081730ada41c48a7543f95322a7c54b8a5b1a9632e4691922d1f9a327c7218e55013e4684160854702e63f7a929ca5b1a96494aa1dc429118932a672a85731c9e22744418a99152e296c6c48d231dae32a48d0819d05de3f7c03f8c6f209a034c4f391b708aa43d41928a22a80309dc2e453eda1ca1e6a9eac9f709a54d8697086bca1671fe4859535f840e48b2999ca711a96327c97b8cce92a74d944a98b9aa6534d741c852f1923e4bfc36086bd0396168403652ed97ea17a45fb525797fe1fbc60051e981c61742851ca75157d004e6fd8012a11f248451140ff81fe0112839c0e506d541a63408e3990fa427c5c185dd239a3eec30e86270c9e49c267dc8830a2217bc2f480310b9219244a0cbd1073e2f9a288cbcb073e2f82018cbcd073e2f8a009c5110e261d443ba80130dc21f340188c07178a30644a0872103f2088c10d92b90a5214c40369333150e054406f80c5163603cc62f8c5517e60cb411c83a3020201940258baa9283301c60c87750f9a1b8438994cb0e42317c77b8ab90f5e20b440393630d0e17d49da8baa8063004c3e686e10eea1444389875100621c840fc822304364ae4294853100da25045e08c1518062a2419e815101be031458d80f318a22fbc196823902022e9c02583a100c92506389803100261f3437087210446144410d877516361d4495c852900da3f744a08c93976a17a45d94941a57214c4294894107323ff41d18a91067a4ca24a0d2b90a5201b42988e3903f225046498cfa9fbb03ac9ea4e39a7e223c49708681151e37ae0a8862099f74ae4294806d0a62505c8398abd11a2234c3f686710f5e53c497f8620992701b4225932117c22a4419e80df06ca0f242fa8b94928330145fa8bff176228e45ef8cfb067a054406f823919e6031454f8d63020209ac0258b968063144400987cd0dc21dd43898751006230544a0887d0dc21c844348ab903d20d0c6478a889283300ca6586a317b20c9c62e8415178231445a48b07282e3bdc2fd8bef0472112c1cd900f1386271c7438d8913a632e455e8cf506aa51bc1f481fd01560a1464787af0fda250439a88d5031a13b4275867d1256290a018c51100261f343708ef70eea1c4c3a88031190f4fc44788c170bea17a45d48c27148f1a04386c649201907ee20a832707d100c60fd8c051786305c5ed940300620ea48348c8683f707ec43e94170dc21c34a6586812326324c52387ed0f5a14c48e6935f0bc2043ca61804499272eb45c88415064e0eac66185ed018e396c5da4a47966633cc54b8d2311a200cc5238bca96670ea41d68b92948f00cc2fa8b928e1b2fd4a539193088f17d45cb41fba82e4fb454b8d23088e07ec5ff44478dc2111c4688c75175e00cc5e341fba4f6404c9f68a991b12512454b8c85153e32e43708b2916ca2ec45e48bdf04724bc41bb845103f6111e3f68b3283f73a4c39890170e6a2c2436a89250152324c1ab40138a22004c0fd93f1088e306462f93611d75111e3ba8751088e317471c8bc3180a314c8478bf1290e29b41d182391392403a223c7751e5a1d444788e3918062f0462b8c5117de0cb477e8239089629b44e4837306f60e641d080f31bd62e9a0fdc0130a221dd43a88a4718be301c0fd8c190eea1c341db8eba83f7315462d86d318322f146308c5f16a22c3c5c68bf3065a0e8c11c92f1110611242238a99153e2a5c8c18d63197232149fc92b106ee1fc427580b3275a01fc4aa89251366259c146894f03f603ec18790d0948f004c28887750ea2291c62e8c1724ae1c341db85f51751291e00985110eea1c4c3798751148e38e61d9870c9be314ec036470d866e21f476e86e30dca1c34a669390940b281459f4a47a98a291c6798ffd1be20e8c5d98ff90bd22ed432492169be32f842f492ec99f72ec41d18bde948f0d2c7ee85fb15322a7c54b8d791a96274c65c8d23190a48346f88a4716fa2d046088c4f17d60cb41d1844b22c231d41b98b7322ce08c44c2820f19f6449c7b64cfb989e2a5c6918beb18ea2d045be832d1be20e8c642916122ce26b43fb8a9913a6352c2258b7315fe2a7c6b18419061e33ec71a8ff528ae190c5d18629242e3082523d4451dfa1fbc3698e5523422c945b08be1119e4e9c276844f1262291c2f7867c8e271c4c0614df1977a2efca488bae99f72df45a08aff189e2fac3e0832d22c231d48b38e3480271dd428887511be233ec389801299f71d4428887751c724fc46f88cfb1832317c3a88e3927e237c4340900d1d7717d45d54cfb99f63aec62e8c1720d317d48c98ba89d7717248f44e398bf638e45c68b0f18aa317c603946518c2316c5e28bdd064e105435183a91986220c54c8d4b1b12460c534893d1fce16ec684854b147538e67ee85fb1c722e246298c5d18b22f0c5ed940307521a8c83488829c7337c47ee8e3918a2315c5e08bd9180600cca65841523421a0455d862113a604dca374e399fba17ec75d8e3916ba2f245eb8bd5175a532c351906919e60eb48c98b92a0d3))) (q (q (ReplayFast.packedGroup 6 0x19dc86494bf1c6a36cc468470d853e48bcaa28a8887735224036882b1bd62a22085d321077103b63388013195203b460785ef0bea30e43868ba081db32a433880ed182e17bc2fa8c410e1a2ea2076cca90216004ca8e80ed19f64ba42e480c30abe1faa67dc0131da619c4035806719f6030c8e991191d1a3ba43dc802319362ac45b3862928f6523267dc7510ce232c42e4864919f63eea658d1cf1f35172e60986150bea19248068ba481db503c76986710ea22a6452d8d4b1d1a172c3dc8b670c5203b43f585550c3903b654c8d4b0f723db452d870103f232c432380ed17ae10546004cb180d62a647c883f101d2191c97845cb9532296c74687510b962a643a886471532352c6008cb125ef1f1c20b8f6c99631d446584f9185622a643238cb1952e348c54f8cb91532352c5c08b451606313c6009471013e473c7c886750cee432464b45cb952e348c54f8cb91532352c338864717022d145818c4f28e2027c65892e9286218740a9806d0a9e4bdc5eb90810b9619c47ab52f78ba203a49784cb19532191c18e92f701d9191e6a58a5b0b6219c43dd933323b21fbc3fa8b7d1682191c60840ed85622a5c6918a9f19722a646a58b81168a2c0c6278bd728e2027c07685cb9f2219d433b94f481db0c7403386710c9232c4212891f2a8e03b42e552f780d62a645388d4b0ce210ac10e83f105ba03a414292f10f76327c97b8798a5e3304c2fa8ba49953004caa086712a3a32a441b883b10720df435e92e105b6552c1be4ca98026042c338951d0ea209dc6549205a5e20df27c8cc3b187a2bdc5ba943e99533e44718837d1da619c42fd86a3240a4f2454c8a9f2892296c6a58cb92aaa1c048ec893d1eda0d446008bf716522d946548bfea40b0c740358953123e4c84aa34f919f22503c71882b11da619c42fd920527922a6452d8d4b263a5124aaa8f6d0e02476437f8173069a151c51185b916da28eaaaac7bb1ab1512654b8d2317aa2f5c5ae944923414f264a98cfb970633ea902c0670ce20ce4215821d240a2a6498e862919624f22902c06b11060e64902531d9a96327c6ac410b821629ac3e98839106e19c4009931d25d250c430e817926c33ba42e8531d8ce24d841be410b821609dc338931d25d250c430e85290e9a1742aa9d0811c6954ee3778ef722b3456400d534f80461bb49a7531d82160df413b867129124b840368deb0ce24b8491a8277291201b4a9d882b90561bbc77b94c3037e4c2a8acc807298531e648f8dba821731e433880130216303ca278c0f278a45621dcc3c7123e36ecaa3836b2a9203ba085cc790ce2042c9e283b92945398e37685310986398c7f143b9821609dc2e4867118f2042c9e282b1282e1d44314943d29da2a6454f8a971a9632e46918f4716ce1f14a8686750cee4c74534841917aa2d7456f8b2107714c76573931caa1b2fec5348bd0a63b2f245948b65263a2ffaa76c8831c72250628885ef128150f69e282771f354f1603586491a6648d4a86943c8217042c1be415d843a01ac99095452789042e0858c7900ce19c40ae86210c3a53b493881571d4e473497d82990f5e554643185e082bb19c491a8067123e057437790b91dee20b440386c3038a006a0aec08702ba1882aa7cbcb2a9b17a45e6554584220a7416e482b905620b435e4fa7843a0c74033806b078e247c99095452a8e54041b58fa701dd042e13b8c792a3a1d440858e312a9a2abc6bc906919f55536314831d1e8e247c207954baa8e254aaa4c1c50d764beca06554787a6073425254bd8dda14c45654b57a38a477406d8b568217547410e831d00ce01ac338932102160b74376853105323bdc7e186271fc60074416819f0d89042e10e831d00d619c499082dd053a0a649e294bd0c4e14bc8e680190216176aaa2c91f038a36eaa5ec33d29794f160218047078e09e263cc67118f21f4c9e2554383021b0aaa0cc0f22b317a460f513d8a52061c0364c79aa3a44f463c86712a360a7c035915904220dfa8acc6712a360a7ca9f9159084a48ba8acd15915194c767c583b898f319c43248d3319624c740a986492a6e0c7414f82772912247c212837f04ea12940e68c78a27b44f41be553f8dda14c477b8015055954f60a98626a5470ce4951806ca52f42e4a6b87ed252d44f613b86712a3a44f497c553b94ae17a4012513da9120a7c18e8c8f261244f44db553999f6464c4a9513d85ba48bc108913ca9131684a44553788560c7414f821d05b9063e0c786ac9f330ce49018f988b8736242e18356aa6b194c2e4553398a2315c3f78895170a2c1c83888cf1d0239f29bcd00315121bb49bc52b382b60d1c9598d5f081a1a5c1528018a0071bbc1a29002aa63481c7a7952b8a524c22a93c3472565549643e838eaa43116c22e9060aa3b004c3bd551ba5d24c72a15c29d2855546607585ccaa2b17cc5d155099fba01b28cbc87d232d53fe7df8fdaa9eb3e2c64b54f38be62d52a78c5f3172d533684f8bf0a99300245fd54c59b0a411c46954bfa192411aa5ec0bb06d137665358dd8a977201c18c845b250e1282a5ad20306725246203840502a65242172d06519ae0b941778266a9631f4413b9488a95b2db42f28b74a94b08dc3fd9258a93f152c37f54998bda2ea2a48c29f00d952263e8852928fb192c2b154719a96296c3e292eb0a8e) (ReplayFast.packedGroup 6 0x2adca864b1f802632da50cca1912fa505c02688cf11a611143f6824501da54742f794a71f763f1c5f383d3126e38e42c98867163d28664be9417009a09140768649143132de32494e71dd2473a50cc5f520d21a048068fd892fb09143a8867d12fa286455e8d79110617bc7dd839917a20e7c4ff8be6943319f41228a19294132c6443882302b254ea5abc6ef054e337c1a28fe50f5e14bc03387b92a3633ac34b81f91b2648da520c5311cc6054c32a8624943319f412280ed009a225446788d30fda111480185ef25662a3437685310f6e2b2c1528e752a3525f6076951d002632a4061d2e9018519f607680130c92030e2e480c31dd2139e8788a6a848b03b4026951d0ea2305c2738bf5048a2f2c4be867d157a2aec6bc8d4b110653b449e8fbb0a221a5c3dc81072a763c34a26467d97962fd444a8c1116d22cb4575877d1b0a234c7e3867d088a2f84a7683bb1f761a4c34b94e104964e124bec89518221b2c324897d157a271474685c892fb2fd446788d31f8e1fb4222882b17c109165fa889518221b2c2eb8abd11a63f1c2228be1078e091419b89368baf27147468cb089cf547460b8895182203b4026875109ce2f2c2eb8c0d140a2a6454b8d4b28e2348c8408f8b12f928164418fbb073214444ffc87d232925f65758b691c6a305c44a8b2d1b0a233c46987fb088a25442298be1067e0eec49bc4d51f75175e60886cb0ea20a8c2eb88831532296c46fce8d239d175e288833f08b2147e984949089cf32a497484e70fa25002273d2e9296a4a8c03684011fba3e6406140ed8efa0134009951d0ea217ec0768b0716922e146288c49182a317461286cb112a1aac2738bd90a3e2aec46788d30fda11142eb8c031f8e2fbc59d882b87760c84151891f094612740e581c5039a01b46ec805105ae167c13c824b1e95175e6128c151676309460a84450bd62e9c959868126f220e49da451f899e1b2c52d8d4b19da13448409247040238d44a48a032162147c511832b125213ac4be44e7984a30542f585e3174e30fc1519321039a31e2076c04d002654743a880ed1e32139caa08f191c621b2ca0b877d0bae1aac2f48b3116da2bbc5fb8bcd0cfa220c1be9069006119f6193841515322a5c6a58d8913a651c46918a6925ee234c59f9047134605c40b483590c8f0804a2345d795d62cb45b48bf518122f2c2eb88831a2241a428845d795322a5c6a594711a464bdc92394c489cf5504718837d112a1d4415184e72a722a6454f8a971972348c04f8d8511a6175c2f489b68baf30245e5844516d22cb457588951a9651c484092471c6a2544984845329220cfc5f040ed802655040768f18848b0a8c2cc40ed81da0df2085d2f7297d03b6076804d002654743a882a309ce175c36580670fa60c7410e810b157a39fc4a986811cc60912085d4170215175e34092048b330c841e3891f26421272151c5a1296109165ab84352a89042e18e88d3088a0f1c21a891f093903b67be951d19524812026c0132a3a1d442fd80ed16922e146288c49182a31743658895009a315c3dd87ef021630941228bd90546300c2eb893d099a131c5578ab1155239fc53a8d231cfa1e444688573140a146a151c89518ae0ee462887ef0d9630545c28b49160e0f743238a67157639f472788d10ae60bbc0ce807f12a226a415143b99dae31b484042a38f76439465b8793083a29cc71a89c51c91091662887ef18ba2254338824518060f1c9998a671576393c4688c75045e11145f783372a49091662887ef18ba22543388647157623442229527048a4ba4a1892fd2a5e18742e88159151231943a680510a42544a122c33900d6087449b410b98a2315c3f78c4918ba1eec5c28b49099e178c6e393e11f9a15cc0ce8a5921f229941778e4e809b03b462e88950ce25474026810b17b20ee460183270b324ba4a1892350c3a04dc294852f00da05340a890611512201c18b82a3048a54ec22287b9271116666018bd90026312462886cb0ce21d4415880670fa64f1413b8c3f0b322abc73f8e630d4a2aa44e88c3f082a225460a85f11f7638242258e251e5e07ec3f68137050a42e43d78a8910ce037446f45998cea2f646018327112a2e145a48b070ce25064314863f0c4252fc415813728222aea1dcc6712a361f4c18e953f19f5042e02686710026042c97492350c3a50bc294950882175474338804d02161f4ca1e41398c7e1f145b3410b9952546a026c0ed18ba22540098c4918a21b2ca8e8c1504c61d4461284cf1b66042c5ec804d21021f1c83e404d960e2d245c285e318060c9c20a84cf0efa225436585fb07722abc55489c513fe286c69189d11c9233b42d485a7040224944968929127e286452089a912921664a2381390bd619f402684ed0a150ee66018327082a133c3658f470c52190c1dc870314b2298c50a8d310b760d621dccb85248e2c1c71a89a1064e10543be86cb169219c410090b1143627547289446821703b46128c150ce2178c61f8f9101da30546128db30bc630fc338810b269e09dc97083b8821736cc33880670216450c310861d24e23e6e8e685da82175474338821d063a019c035810b1f4d36ce0768c25182a19c42f18c3f1b663e4641b883928ad36ce6d992f89bd7496417788d09b6754fca8e831d19f710943864ca98fa654da415c8950cea)) (q (ReplayFast.packedGroup 6 0x2f729f0cc130fde30629ebd3df18994f2661187ef18514f1616882d709414e665f888f717cd4e2661d88f718a54de61cd8bd8a59318749648626a69f119c2349060a66f088c39053338b0e14d2991c2211d654c7643b847511d94bf60bd806ca5f701142ee52f98a8e527a96ccbd30d962f52788c90b1e214b3e97092ab0c394b2e2c592caa56f087c3eb52a3834606b40995297a6721772240c3c7090132b62948caca50f226ca164ea79022119c47541778d86067c0bb8ea6a4e71a9c20a92b683f7226c0fd52578abe1722712c42b1c49004e92b8012a43f0cb420a921e9def29ac77b4945914a251292fc4672359495e4848e84a40b0cfc902518d90ee463291bc3a9164d4816237887726564b62742c6951d0947a63df8aa6a333185c92f519590ea461e30e91cd0bb121164228c58a2d721dc99b50f188ea239a86dd26f0bb93a1643a91991bf21a540d68e84a1b3072c36150b987a6128a013c6ed0a62009a842c86506c941f634a8ed8a0e304040225069a38a04042ee5029920e200c3428ed89f4f0a7c7d38c8f150d3f76825939c9fb32f241d58b969f4f0a7c91748b9995622e418d849c9f330bf40f682609f2322848144f7d9cfe393a7b3c2d705a609e27abc0e71cb53d4607281c702693aae6a588b3069a3d9a746d2cf25d138f61cf8e3c9cfb0a9c0fb4cb782fe06041b24335815e0352026d0b1066a248a009c04d002639b46148cb7210d39c61d58baa9cdb380c62f4e639756394662f8e398bea3062718c8c1106e230a712c29b042e4c8a701c5e9183137661a2840a9b67133c60c4c87889e2352026cdfb00992c7e41c95431b492a260d890d894830c9444e86cb040e0e6c77e85bd14cd0a8e17f8406809b01349f88681054525161938a1485472c7c2078a4118ba01349f88013189231445c28b070ea217ec60a82a318ae2a246018945196e3092544c42526124b842d08f56928b1fbc3dd88950d96133c6e393d709da13ac52c8c9b191a2ac43c88793116e0a1c32286431289249e212930925c2360a151c04d002629049f88b1f0ef60c841518927039a072c0e2849108fe29ac036953b059a323c544954925f62d3ca7386211946339c8e69550924f013447793f1163e0a8c98489270d86539c310882d239a05ec938806d0bc2286616688631945249e5208013009a23bc9f88b1f182a321c61282a326121dec32792e114d60b344938c8f06420f4c50c84a299f70c644039286963f01349f88b1f1482004c612804d27e223bc67d4d11852e101267dc77b182a0c84aa389269963194c714924b117a3694701817b2731321e1518d3326124c840bd844314d64f125abc01d2109291e984845b094129066fd8c87009928668c993b5291e20b427d87af10c617622deca5b1b1216f45114a05803e03ba4bec3c7043a09e2061ce6d2a51013602680c321b51c364d090e4818701340618d511ef90e562f48b6c818701343868395018625f4009804d0e1a520c2e4439586fa244c1ca497d809a004c386897d1f2618724bec37d12263c2246fc89d1ea1030e02680c321b51c3632694088187030c02645d78bd2303a2e5c87d077609164158b4f29f9030e3e78277018505765fd832717a103b638185490f95030ea2e953506f9013600987510bf6013406180ed189254cc62e40ed802603b460785e90bde307c65b8c3881db004c02680c3281e3b4c07694411c62528c46f88ce81db03b460885e90bde17d46108c3b148e2e8a076c5fb0ea20134061940f048a004c0ae85f50bae2af44e28e7f01da172c7e6867d89fa39522e5c6150d02172a2ebc8cf11a61fbc92b844b0c2a2e948c98bec848b2bac5b48c130fde233c838946882bb030c026801301da32dca288013196e49cc3a88013281e32dca518ed30bf6057455e89c51cfe35e42eb8d19140a18542f787ef1caa2dd4838415d919e1fbc30a40edaa82503c7188f1922d62aec1be8d590d021fbc99940c3848a030c601867d187e1d44a8e8c15009a317444a8c510026312436586ab170a2d2458380ed0b621df42fd815d12fa2af455d89c51cfe352c4e9870d1d1a392497b90c9129a24bc4d48a1917b217448f480eb27d6398c294806d14d62a2414e86ef06764a5a50cc973064e4ff40fd8a1b016e051c2d7807b001e0a424bec89511a63f1c2228bef0776164c7dd482b868239c2386ca5b1a963924085415d980622543a8862925d2194432a87d3063a09dc3868abd157639fc6a58e6328320874755815c8e1b1f4c46788d31f8e1fb42228bef21720eec5a78a890dda14c47f140c38ea203b41228c510026312436580c3157a39fc4e28e8d14821c349598a89196220aa386d51d002603b41228c5d112a030c55d8d4b0ea2314462486cb157a39fc4e28e8d14821c344be8805100e41840d8918692fb004c076824501861d446288c490d962af473f89c51d1a29045ab8a8902b6357ca90470d8c524ba445a87d3063a103c38640c3848a317444a80ed009a004c46788d30fda1114415815b068e43b4061482ba0064de454487d314d614c497490f08cfb5474122804d18ba2254628801318921b2c076867d180620ac46fcabd138a237a415c8cf11a63f1c3f6844510562fba122c0ed002609146078cb7289d0916076824512fa286455e8abb138a352c2f78b1f188230ec3658e8d0bae) (q (ReplayFast.packedGroup 6 0xc2452b91c9148e15847334a5790de295c2018625239a177a52bc86f01864014434488588b61fb41808a57081e221420441f1868a006c434845b06320a840f88309080a1fb42078a56950f53144798b2294af503ca1a956d119d294648d9078948b2a1c52b8a4515022a3c5288a91151a23cc3ae955099e32c0c5a28b81192d0ffe57d8b3d16f2325a0fac91b1bf60d248c391431fc23ddc43790e722f2030c1ff8023068a21a40f581f51f5a33c422e957299e30f74ab3891b281e1014207930900c24c6c2ac84e909f6162c424875119e23084a628c232792222460f87bb1eb133c65208cf1188a31546278c1111e6520a678ca41230a4fcc4798cf0a30b3b4ca0794352ac255745578e7f0e66395411c8bbe87ff246c873886f25f655ac434952f08ba116c1ff51799236439c8c3886f0ee62234a93848308ba116ca2791a70cde29bca9e4fe19bf6246c7f09179256621bc85690e723094ace34b86932566116c00c5185a30a00927f0c86f29fa42b47f087d1263654fc0244fe19fc2461aabac39d1d053d061ea8f40aa4f21bc70091432a4e54bea979573822235f2a97c08f011a056404382ad0556154c76f54fda566056c22e845b1abe469a7f0c66f02a6189c6be853100890d2622c8349067e0efc26a952f162e07c412d82f705fa10347a2891b09450d2643783bf1ada043c22c8b4f2a5e0cfc26a8fe124ce20ac7a594fd0a56189c30e8153069219bc2ac856112360c843bc8852aa8b21bc08383c52a8a1352ab8c31704960a02a46c773291955be3bc8932a9935564a64556d9ba25582700c6e51c010a8e151840aa2f31bb42988e75100e45e2ab5c4c12635440e61d8bb90eba440aab4d559173e17ac6065567984e312c60b84cf27a555963dd8bd6aac7043c9365561916a3db442287bb2795557e18b8280aabb2f9c2f18be0a15b0d148564fe190de0f0c9338fe0aab721bc1e18f40aab3556460485e7173155662f185f11735552e2ec85dd239a552aaabcd070e3555562db83549e7b0f0c79e52798c4e49e431046f19cea1bc27f0c6930d2e3f82933c33f08d6499aaa8c23927a1552e6738626aa930b5c11655459b260e4aaa1c4a3093a06040e74e8b9d1623424a1c9431169544e48d9512aa730cc44944cad995a01b2a9bc0670446338a912d225150d54d639082770e3954ce87682aaaa5f21c419f838e8d371a6ca94c47311d14996438833f072249941cb552591a6233c22287ed20055486535940caa3b226c4508c60a0372284196901a83bf1b840ef55138ee6224aa0ac7b9109511d643584752829543648f83190f9a201c425537f87824dfaa48c77929213c6e4288f1b1095542e2f38a52a4c7119c931547190d6119ca0a532580320074992541592022044473532d8032007400d8a56a64b006c012531f94ea284a755c02d1d5542ce3ab90b2928f1fdc4a3403790f200da1a4c64d06912c7e41b8b1ea62723c4a3852a98d464cb290dc8752435438e21b90e2a42716949924e5d80c24c7a70bc87b1cb9365e1a192a8885b10b49094b37902641f437391af1b2e21d4472869f166e0bfc3db94150aaa364c957874e9b7f244c6df8f2526252a5648b8a951c2e34b293ec89f24f93d664338f58821723cc085494791e6251a799d1d91e650d264888348a7df1bcc9f74b8b874e2e2a75bc7571d6d00ce4638032924f247c4934b1f80c22c7a91cc09b24714e2e27b93cc8e77116c39d50f7867243da7e8c3451fa14b7e43c938aa5ab01ac96f521b8d3a486a966c23925a9438e03392cc813f1d4c04f4cfb8672438a35cc6b919f50ee644b83b88e83116c3a054a58eae52921bfc06b06fd519e2e39466a71f008c9c753a78da64e9a6a0c89f1a814c9644c9324a527247c9494b6b864e2daaa83c6552a0d3c463488f1092fb0c6c4be54d990f653628a4c6d7229151fe3f2947ea72b0c9c9ca53fd91364ff298fc2db263d4ea643193a89cbb1bac72e53a387764e8a9b9c87d26e54a9e37292a6a5c721f497152a990fa4aa2909c3372425383e4858e0ea1c3095c8704fe58dde3f92753c9091d4d511629f94449aaf0ecc6ab4c6790f6319a9d2c68b27494cf619d933ca55b0244956514f8a7e453a56cc6df15b143ee48b90faa82f231ca0b5509833e542a8e8c4bb23a1018616d8060a9eb1fcc11e93f8a9db02aca2354898e36522438e54e7a4e21772520ca41187553864298fa90b4553761aa89451369531660e88f318513a267448600a97f4804110828304fe0c5413054b5851a38eaa58c91d1125480610d9200a93f1fbc8c18abb1df142de37087cd0e361c74a3c90b6a9230f64449548d8dc21f3438d871d28f2088c10d92b8a91351e4937d4e321ae1ed28c2d1851519240e2ee85d9120649baa41c4cf1fd551ee48e905ca8d3214c42887d3104103be05d817901dd51763ab922ca8af2f143008bae99e331345e28bab17e61b2c3ab8cf0948330e460e8c4317a22ee461e8be70eae2902a27c5610ab2214a655c75d177522e616c88be869332ac32c865707860d24696831b1172129423181cea89b0e6c1d38b94a30f21bc8c3544986060982a1fc1e910d133c610380d119e150f6a6e8c4c9d430cec7504e6587963992a17c8f3001150b643792c9a5921772a08caaf1ed9502601081109f7b3ef45fb52c98bb247349645401a542) (ReplayFast.packedGroup 6 0x30c2af1cc17099e312aaf0cb5300d9577e6a68daf011e4b127fbc6811fed577644a8b67116a150c0b392f2abb706bc2ec55d997962e4c2f88bd0abaf06bc9624111ab9e04446a655d5a9a201b26a6c86f1a9a35f2088c1112ba7023c0d78daf2635044696281110b9a008433284e0aba3243474755cf90de173c9c080b9004257366be94b90bbd572e48d90e6ab931db4a3d47db91821f6c79255c797e6315411c8b5eab8b088c0365551868e5542ae1c4eb09da31c208ac32514b2298c642899f1a622d7c135811506ad570625484ee95c72b8c975526ba4d630d4620862b184d10c645f88bd08623c92adfcaf90db21f22adec6db144556ee7088954ab7321b43b8888c83eb43bc0fa55b78dbe366c6338463190519a62b08668ab6b25f4036555f849a557aad9c9091b754e36990938d00d956c60d68478ab5f0eac19580c906ad56b652d922d04023b5c6a586cd193e390c97c834d083a288c4a48e11147556ae0fc926f0d921c0aad4c5810b1a1b12ad3c0ad02de322aad2c5f11885564e0c485ccab2303ac1e892e702694e4e2d28c36922310e448888bea59704049a19377237d48be1ea91730185240e3458902a29f2fe449e8bcea1ab300c5b58bd8a1731b7c7ca5029888a073485c4f97a29e0a3c3cc4db3985236cc6264695ab263092342c68520521a525a1c7d31686212a16ac2d505b612826fcc147288d347e3b590d48d37064c1f746858d2a1a149c9869b1a3e4b2c76c4d1fa726564434a868510ea3e5c68f922e8d374e4c34a869b1bf23e5aad1c7c10f862522546c87708de23a2540c01d0032006c540469b8d2a1a1423981590d362a343258620ab231a5434293931f2e0c1c76c5393920e1a52878c6df27253a160e090b898fb204487846958d2a56447428c7d0185187ea49861ea4f3056493c55a18fc221328fbc6df0ece1d1268fc1ad035247dc68f522f803248baa6ac90929a9567e0f68258ab3b08e4136559b924624a471a8971050e1044accc14707d9565e3758b14ab2b0b2c1555037849e40daac9cc15099e3122ac8d5911d0a05aa042c6df01095646742837cab1f338cac6c21f00d9562e0f5822aab131274251930926420b6cac3c181088543c643b90f0ab0b30ec3ac8c0cab0755b460895818ebe3112abfcc3911ee312a094c4a102521272abed2f5110547de8fb8626a21b2d748868b589a270c5c689557b9b2644643a75579989637245e1529f9896367c62951c1a9be4a7c5c940bd817a4702ab9c21f04f547de2c184bf24f1344610d91f688e311c4688556790c623a2a35c6df11b51e5eab38bfe8f2b1e543cb538398b21b3462552c985ea435a40dc467103623aa91ad2350c3a1884294814d14d64e0a3ebc2230fad46563dc87b2a0fb51ac1f64f6990be0faa742c69520fa3a14324861d239a21d47b44e8590ea1a5483e8e8525913e9618d8fa49d0b3a148ca865125d21a5483e9572aaef0c7410e8282aae7117c0098909063e23ac474880f10ca168c38a885284331b9410c871caadb1d4c3ac8c0ea32b41f434a919491871f9c03688c305ae1c72ab5c0e906d5559e5ea841518a553e624f94f9094541f6404890920f955766258bdb198a2f0a0abc15724f11e5642a8794a99f533c5fd4c738dd231cc00e5551868a4702aa1c6df09b638044348347008d3afe0e08ebeaa7f315c62487bb18b954f63af8761176554ce9ce85c898fb202463e4e8592023a12a97c33f23313a3690b80e907a23a341e88c6504ee22428a5cee90f663ba48a587b69d0b3a147475527a29609da8f5c81723d5542e12783c3249a3cc28a1d143097e45e2790cf21162953f640b87b69a1f246c68754c99e16030aa48d17f0185523670d801aa9071adc5234ec9912a3b24467542d85920aaa9f9c7b921854f862c4858d0e894f26a99840c85f70bec17b8746a72f0bf41808746a64b0a7c3e987aea5f7161c2c18e16a56745e46c98c830e8d428e44e879121463be2023c04700921d2a639c4f518e549765208b9ea45f007400d92faa3f313e49e651c98dd21bac97d51a797a60c945f45187985230648c2c5eb175545e63a592230e89450e2c385830e8942de3a3858b0e953f869f08c109f6f2464a4840c3818621bc340891d21ce44a4aa54f8d8b3e1b127acd39714d61eca78dc6d30f2539d6151922f068a02226f9c59f0d06214418f848925c21b0a655cdf31956303a733cf6f1a0d37460e586c6995732ac6224d67912a234c6e88f6c9717309c60b85eb17512d8e44a925c96470b641154a8da3f21882188c311148d2a1e0bf84a494af01441414a45912a374a520c32516c51f66030840a8de30f647c640c390de030c4808e8511150d2622f88e881870d24061886f123637ec7a090e714a21bc47758d6714822a1ca6443498fb2030ca1686970d2621bc3788a4512363d048738eeb24f60d246b3880706323c6c3a894c927e653145438b9f25a62ee46068c39040e2e2a522c0c310de3d04a468773216d22161ea8f8c8e8303441ac46f1818650b434b8693077e246c873834906321184aa1434996ae542c99241f5860a1eda0f8d3c91841030e7f081f5123621bc52880c30672108c1e5874110d23edc37840c386923ddc6fd8fe103ea19c448d90e70d2e21bc52880c302221a4c1ee956714822a1c0f8825d148a39d422d8319110a))))) (q (q (q (ReplayFast.packedGroup 6 0x6412c951ea0a74f848bc4de5a0a637922aac6e70aaa4abc9554d2990da1dc4694537d8ce630729a6cc4d187219cc616532da3b22bea96bc86506c54b5622e8404a4e7205440b8018a37f117400c4d5d835a04ba240d377237e12046c9495392a62e9c6ae8c249bcb21e419d93770bbd011e023827f0abf157c6f24edb8ede0c8413d433d90f64d749a6427f878e400499095d4808f0f1c433886506760cf43b7804704fe354476d84db0abe11049c680e906ba49ca76dc76f078e0c8476d85610ba203a41ae8a569db735443b7827f1db611041e3938d00da03a402895769bcb15842e444818362176213fc48106ba0cec43280eb01d2038c37383c7008e49cc13f8de4a5571e743a252738abe379603680511bc909fe43286e723d615548ed84c30e86014413f44818dce1dbc240886523d64b5c9394481878e0d94240806124c549ce240880123b5498e2af85d2a10f06fc843524f90021b9c3e8884d0a9e1eb20dfc91f037d47f60a68624837f1dbc373924f062e06fc6f18018837f20043b786e7037e494288bc7d10b4221220dfd24f062e0c743b7824910021b9c0df87ad1092153c8fe41bf94d621040df91170d89493e3b788011096156c428859f24c6006492787d310021b9c3db91fda3fa21e4811524f8ede2004428859f109629ac93180190fa6156c3739251037e092492752638dce21e48f6525190f21d1a927c08d0552492e984845d094147f695592aea3cb21ec127876f0969471e406880b003147165e38bad202608e47914ef7922e34b424f4a0f9abe14bc349861d02fa1b9c77b44b58dce283a0f0c89913aa28dc55783eb07d2182c45b81e1096a150c15c8fe8a3871b9c7f151bd98ba3b2462f5155876e1352470c9071a761a2c36081a111c1431e483868b11d52c466918c851f8e2c4430050bf8b4a49da65ecefd197a3d2a63fc201001646dc1a9816f18fd418634f869d0031409601e803f16be2c926b7c8cf05e6234a67dc3d31add318e4d189250fcf050ca2347d58dc21f54329c8bd0e3615746ee447788ee006230fc4cf173102264868088885f474c2e9408b8b9217342af874c811310bc460808b0112194ca64408b885e22fc46085610fce0ce400f808b18c601b467d80bb25a9022e03381872385022621788bf118215843f38339238e0b3c793806d0c3e061c0f391c2810f022c044808700311f9e19c842f117e230468287e70fd205f4a49821b21ed4016437890524c6206400c84690d3e40927fbc76126bd3f6e3e1841b1ed93ece1ab835302de0b148aa4f4b874608e47514e9f9b0a1fe42b98734995f11648fe83969523217c42d875b14be23349db4a8b91462a2a547c7d50dc242fa218c2011c22288a0e4c1c908612a0630885431161294e3f68ef894730b2413e47db8fda1eca3a5c8f724a11a9e3b791bc839332bc3ed404988ca0e3200dc65d2495006600e8019003600944378fda8087039c0e4812c804b418400d801d0032010c01285e92659010e00d801d0032012493693c10e96418400e801b0032004c02191c51fb621d43504043946a431c547801b003a0064024926d00864cb42fa9005238a3f6ca458a530ce24e948f28c651472227c2e485cf0d4e4b0c32e80c7064a0e7c9278cc31d2649cc3f687ef264a2a02021c04314a617d499648c38f724baa021d0c71186006c00e80190092010c9368e9f0bb5230e8e88a35242e1a9c547801b003a0064024926d200a47142ef948b0ce24e948f28a39113e17341cf80e71d261fb43f78fe315011d2e8308a8f0036007400c8049008649b47a5932d0bd217bc2fa9005238a1d2c0128b5714a64e9434590c70bbe31a451c886523ca3ecc54884dd1d3e173490b80c701ce1a9c461806d1fee338c1cf8325249e0b2c16b8cc3081649ca74fc6b31d3d3ece2e4937d25861abc18f94689523007400d8019265a17bc5ab91c5274a1a0451a889f0bd2009402485f514a631a48f2926d0bbe28e43389005151e474427091d30cb6485c353839f1d261fb43f787ad15012a3e54890c71f662a3c8304fb38036007400c804924da21bc2ef4a918ea2006c00e8019009249b47a5874ba00a21e43a54a8f8eb24cb2527c9151f6528e600c801d003623d44788b57151e40845408a390fde21e48634a3991ea2d5c00d801d003223c45478dbf2bfe37ec51a80250b4a1a9c8f78a39064e40448108a81152a293c3668a1b157a580443e8a90ac03006400e801b009249b422588d50ce2176aaffc01d003600644788d51151d57f627485daabf735342e7554b8b12552aaf6d5ed0b9d57e667c9443188157de2ab855d0d8557d6614863d18c1576e19b91fea3930414080948d0089468e43c874523464722953c8790baa06bc8bc50eba7c245e40d793c0a16f21bc6ed5053866e0cec71193772bb540de43686df21d6414a6cbc85f07560d52633cc6709ee093c3b588790dbe42dc81b8d97008e0d0451992a72ac5458e21c87dd22c557ce28b87f10f21353e6a78882abe3136c2e880610e4148960139224abdf2dc43428b8cab2317342e784dd0cd53a3643795911d1a319490b855d0cd557b62ae85cca823433ca084d018eda21b468055eb8be2302a7f8c28b07d13c867f88c6081732c5405c8f20abd31ba425c913aabcf55a460e4ffb9ff62fc27e9cfd318c157966168c350f76) (ReplayFast.packedGroup 6 0x16945da5609973616945ce4fbd9f7a30a2a30ced32622288a658d5d10eda243465880c29c532f8c5ca85eb17c110ce48684331c51505e6058b9d0bd6306a8d6cbcf0b4a2f32663c08f011a208223bccc7199231f423b51438dd2450a062c0c5010d33268d6924d199144068808bd2a72711a425041f382fa475420381f305550426603832717b901160848044a6234c4460088a718614cee9c98c28a2db112ca30488d921a1dcc3ee916d2676218c446848f117d4cee3ee8773121a194a8b6c90d0ee645b43ee890d0ee6214c70e8ddca4bf0c1417b884a814b21ac48280a4941715bc14789a9141601fc33d9444a2c7073448f84a499a7158416c8a6b1a0e1faa668c33708ca21dc1c788ff249a23ac9a8880f2446096c0e281e509464fdc5bf88350cb61b0a47fc68b1d4d1a3e63e868e91bb0c6423384a28093458c8718da4806f0e645d6901307562e446698bb9006e23dc47a810710fa2f0c5e2804911fe497c46e403799a62eb41d58b91073e404c99d8bb1001224242328c7d006e334299dcbad07562e44809839913fd4c3e5df87bb17754a5626d872099a72eb41d5901307324a5448f8b91039a4c3c6698ef79dee3c92669cb91039a4e8466980190b3e4c3c3148bad17864cec24f844508ca11645e28bb1282e29a45548d2311a619c49da533b97862e440e693a119a600642cf930f0c52103c030933b088a119423e8bc5281a501e3f68b62a67706245c881cd2676128a669cb91261e07342318cd3093e128c0c4933b85a6110c19f84d4a61f07349d0930f0032040c0e6933aa52b2eb41d58b91039a404c1cc88ef280e2f144788bc32742334c00c859f1dee3c943634ef788764a52669c1cd08c63bdc3308cd2a7430c649d05407839a23bc23284a306321a3e43b8ded1e221a3a9b5c1cd122a0f2421c8dbb094a438c18f8da51e4a4daa30fc61f173541ce32e8e44a0b31b9c82c43cd879a41ca9bdc3ef1cea18429b5c4391c89230609f83ea8cd3230433488be8d1f1a3c00c4e819d02297a7afc4f721e12a1e21c8da50fca20ec5438f5e9dab1b7c76a48fd9e4a23f206fc0df010d4936347924ca06f12e481b52c990de381a93ac6e10f9a418a547c55d151d493634880189ceb287c4eb43479cea0a8c0f98347010d3cc6127876f1e624c9c9b5924ca43f0f049bd503d9092212c2cf91d125921eca787c805100e0062772c86d207927061cd89c0904724942648c948f2f1f343e887cf0f721fb4403879f100a200441288290f3a200c00c81a90346208c23187971896314c7728bdb17e2314c62581a3088a12941cc89c117863c3c1ea8c5c9e1f11146258c5317e22f6c1cc89c117860f4c1f049c1864a3a944e08c989dcb1b2c5f88c611ba630146dd8bc30eae297c65c84a50796271c7a58c5c9ba70ce42054797900620043e787cd0f3a201c40280190fa2208c23181a30362209c41488250fda1ee42228797189a31545f986cb094a0e646e98c07065a3b946dd8bc50eae3c3a772cc0717e63154626844517ba487c5e283d51dca525c9f84ee59f82582449e4dd3900e20148df4797900620043e78a6b0fa61f343ce8807100a00643e8882308c61e5c44a81a3036206a441488250fda1ee4222845d094a0e646e9927b24ea3b945578aa913723a1c69189d111aa335ca0386cb1436189cb0783d517b25834619560f969632645d68bb72c1b18249fe540787322fa46248c9907aa2eea772c8950f723b945e98415127a22dc4798629235630e2772c399112a209c3f687b91dca501c1ea8bd9082a24f445b93d90c52424aa03c7ed0f7258343ab9406ac1b22543dc8bad082a24f445b88f30c5246ac5dc54078d96501ca3a954b882a2a92a03ca6714da36244e48c99169549d61cc8bfd17be2f247728c0307aa0f5c93a8bb1172e1d5c752823902293b9647887531dc9374e4148825034612941cc845d112a06c441387ed0f7211146dd83cb280e374c47893d917822fbc849823925864b846128c331892389c2d28c0322170cb4885900ea80f068c0d881a90c52062ca0391ab01d649aa3cbc1a3036220a441287ed088a311422e84a517fe0e64aa587971b760f2c5de8c510ec223c4772cee519ad1e5e5ff88950f722f543cb893d116e23cc31491ab1875552e1cc8aaf155226e46918cd718a20f2c1ea8bd5164e2ef2411c1a30362209441187ed0f720184a0391ab08c63a3caa5560b985623cc61b554ba57a103c22293f126424c24b0488b318c230d462e8c411896314c5f88bdb0ce60e7caa55609955e2aa46bc8d2311a250f462f8c550ea651daaa5c7531d253cfe40a8f3e941f21bc19c8fad08460f2c75e8365080a4b54205845908b6006405d817919ce057c2ef8a0f2a95581e0d88018ac0b412c2035603877635b2ac9d20306be57b28bec55d0b9d3c26235917c8ccb039cac94433886624343328f08ac030f5c6954f3d90e23cf2762c8f30ce63b12affc17d00d955d60708086a9af4c242034cb7864a55d20e7ccb7039d37661538dd8a2471fec22688d0a1b318bc8918f5aa127247c86c4a398daa424a40bc46908ce0062108c2111472535a129c01904a64c3440b8308a31f1a348c755d58dd213dc953d3cd0d124f0495393cca68f4b0c9a3551f8e3a1c6c11184dd00d951a607593a58cbe17326f2c8790dbe42e47708de4a557)) (q (ReplayFast.packedGroup 6 0x2ea41d383ad17b654fc48d8d8cac87590c5e183a11751590e98783a12c832e943dd8ba0ac7f247c990849f093a072cb1ec31f00d958ee92688ea9f0f2424404845f1f0d4e4e9c981a7003d4e4e05f81a702bd41164319044a2f707149c949139b0a1fe48bd401b9226006ab1cc76b002553de5e4811118062f7c93d94f6ac6f08043815635873e0c948b056338ff2346a7bdc325073e10747bd8d4eac6312d45a190eeaa171dbc190920f109a247c39354b1839a247c67d4d8b8f8e2522556c3bf29610dc63b8950b06e20d0419b805115590446b188d8b22fe0442b18cd8b10da246c813562fa586174ab16cfc5010d58ae25d85c89d733ae45315629839649c2b13c86f2c4b1dcc67c4d8b94a2362a991d5db26464804b11c6e3010d516675b84c52b9d362e7808bfd17fe3ddc5d8875717fe2f7c11c962310de2ff46c580f30bbe13a46ce8a6720663bac5e44d8b97fe2f7c11c8bf504c621bc48d90e71b16223c5cb927b28b20e640258064ac47572c5cb8bf70bd62fd2396c85d0e5a0dda42bc20110ae3ffaa1bc1cd077a128a988d43726214d2660293430d0a2d1a6d1c321121211946d196211b7a06849a4562188ca0eec24e561fa126072c2c6906d951241b4250561d9b521f7469690c3118a087c792561b99c610dc1e6447790ee11da64bd313013e325a920c76b2b6e4902a1bc685286d586619580cd06ad215e42b885b10be16f245dc9910481208e45d87010dfe08044115617832e0674a375615a5861722b08c93d224344840fd55f3838a1b0a7f8c32d125224944aa93ad1fe156fe9a3821901b94d5e0d79356ab3701140a4c149018955862e6826501b90c4632d92c30d621acc18848a5914a566a001c0032b7d04561d08114a7d34fa4ab055a78056569a912c68524493e9e3428fa6a8172074a05516d913a45b2af4c87f0065517e01195e8a24722848914cbd8eb632f29d7c6d32be532be1b68cae9e871a1c7a152cf8d0e4b3a8e1c33b28bd455640091c29e131a149d7415b867e3c22071c33722a9021e0718086829f053c04341498292021a0aac155010d0436086808681b3036404340dd81ba021a06dc0db010d03c60ad80868183030404340bb8176021a053c0a7010d008601080f082bf00840af401f803e057ab07cb9b173a46045d455f5976e18d45da55e78bda2e8aab4c2152a93014413c5545aaa215aa803d0070bb154a6435951da0c253fea948018a92b043c80e4181830205fc1b4545f843607da770cee129fd4eee9dd8c20a70357d462140e1810e03842e6411182222fd2122c87d048905460a88086a6ef480406f8364a68754747e08c04a487216c42b88b10b721bfa481c86b120548be07494949d8b18bc7625033864a1b2c1cd87572065443e3ab8239132e270c5338abb04ce4584a528e9f24713aa611c839b0eae443a70fc8ef21cd36ae0a08c96990701ec03e87fc969f21b4921410182024d0a2eacdab06a512063148ea8868721b41e28b8318d213e424081b10686219caa24481969e17521a1cc6909f22e0c0d8954519060d041a184808bab4ddc2ea8a3287b306c495943cf8ef22464449922f07b20f3c70f51cf91be395433884e926353f765cf839d17cd2ab63b883c31559055e0ab862728be4e0270fce5b239e19247ee4aad955a387c168822a82af00840478156a90313dc7dc51f1a3e21a1401a940ea60f2f5c44e8bdca3e300d4658cfd719623162793c40b05460aaa3f4d3071e4e1fa48f854618606097a76cc68b1db145ce1ea9172a60b112c4f848b9845a552445c506d860e00627dec69d101e3b62658c8a318692b3e08785da926b5564af3490d973a30bc60d8c0b179e2f948368bb6911b24146c0443f8d424c6a219c67311bd0f2e28b9304806b24346c0803482232e5c2f88bfa806b520401a95d10eda243408883cb087e308201ac111121a10fc01a40898896442a01ac11101120f2c01a8cb12ba21de44468c1f18362ed45f18b9b17ee222436583a1114e442c5678fbc82230f2c01a8cb12ba21db43bc875128c204442198c0918362ed46108be317362f3404e88890d960e9c025832504d6265c5118acf113e461a088c3cb2ba21db444689350222308249ad27b28c20f2c01a8cb12ba21de43a886cb2ad2302460d8bb517362f345fb809d11120e9c02588a7126955a6ae8876d111a0442a30c3cb2ba21db44468111183d0f2e01a8cb12ba21db43bc8751111a16c45679615079655a48f7902124f651844e18a67241a52048c38fb110de34ac1cc85b11c52112c64c8a87950e2ecaab4c5b1121a439cab443cbaba21de4446890d07953ec67d88c10ac13198469654178032040c231901ca65706bc99551ad8b6255a27d8c5eb17452a1e2f58b90922317ac5c94035a90200d42d28cb11aa2505a01ad5d119623544446960f0ef2243401a809d07970f2c21c8a87117d00d66a895d10ef21db465896132c2a22245f18aef2c222234b07960d0ea2243487396090742012c135899714b63ec401a8911235958564868d809f6332c46a88c1b16622db4ae887792c1a2234b078207074e1db4b09961110be216c3a888a914b63624752870306a60d5c2668035058a033c7d88bf710be216c82a89491c22419e1199066a6fb4df460d5613985e1694610561198161694604560f985a169460f560d976e) (ReplayFast.packedGroup 6 0x4c3c43894a107f2066c54b8d23153228841a18ffb0e86247cb1d8fd311e214e46b788d308a651f431d8d4f02ce183c28691f28a73167c338938b23e614e42a986bc81f31d443b7930f115221c4a5083f903362a5c69187b9088a03e47c3845d1fa64f3c8e3801911e2234c33890750f763bb49a6891f0b3e4e2c8f9884f0a7212242a986c29ddb1d443b7930f115221c4a5083f9033603e47c393cf1fa623c422e8019152e348c8e3844511a619c43dc827720a6163e2cf858f0b063bb283ac7510ede4c3c454887129420fe40cd8a971a4603e47c38fd3279e11748e3801911e2111446988c119ae321454f8d6306863fec3928b8105ce351a460c8a906863fec3dc867b1f065794b2184f90b1d0b9e47894a1002e08d4173832504da559402596412a2e356207cc4450ea21dbc98788a910e252841fc819b152e32146918a9913a60d0c7fd872526224d641969255168a2e0407c900f046a23047e988f12601230662387c7088a1d0c454868508d2579400c856519e21064460419b9152220c56696511fa617d492692df2c8103e662387c716064d64988844511523fec3a1818d003211e434295e501f2220cb27965081f3050403e832d15322a5c4e98a21190a0fac1f7900f06ea22bc20c81db01f2066c307860d096641d292ac8a91ff64d641969311088a1d0c3dd92551fa61a1423495e500321594b368a99152e4e1c4e98a21190a05041ba83eb07de066c45787890c1d59b645488832afe593e2fa924d0b3e4ed4b2053878f762de457d8b3d0f860cb454c8a9713a64254642900f046a08c46ca8fe908320faa92ac32d088a231c4788cf308f22a5c6bc818d1a4632148938d75002e10646ca43f991521dbc438875106863fec392874305be0fe4222845b08ce4c447e988f119e62a5c6bc8d23190a35d49ac832d22c251f402a8419224e351a1fcc8a924aa0fe47e95255901a5284863905287f30c6404888a90ede21c43a883431ff61ee444a88f119e62a5c6918c8510f20fe47c184532c6a590c4699565123e36b4338867b0b424e2caf293210a6a128492a86bb03964e1a1fcd4a107f2414a9accc010f762ff292ac3391d9e101443482a10dd203c26a3cb4526010fe6454876f10e21d446798a991b1223c444a82df29420d0c7fd87430f7236b42d083f928fa3decab2963f079259721fcc7b91b5a168448f88a90ede21c43a88cf3152e348c4788895118e0c6404894a106863fec6ba8d470896233433886792716579429a83f9148e1aec30e43f987f250f26a3c91f19e62a5c69188f1112a0c647e38e930bea1fd4b208c01039a291a3a1c7c50f82311a236c5890b0618721a1c46d09ee21ec3a1810f294249541a18d472c8217c4b215255903a22a4a9f85f51e3e59023a1c74308da13dc40e94a110f622a487083972c9e041c3b6873d2c812b3e43d85dc8e874d6423646b18d121a3400c446d88da385ca50887b11521ac4083810d2c8252043b6873d8bea54fa358c87b0bbd11b635884f7103a11b2358d1c724aa590c3468ace88db22a44048fd308da54fc47891c7021e1fb4a50887b0e7a1d0c1c983970732111466b8abd1af2220c56685f50ebe1ac45dd5255915211b4b34953e88db471c087887b24aa55946a39643285e044419f846d072e1d0c2ef539f80a24e7ab35c7bb0f8a2d145c08b0302163002ac0d56d2b0159a62f794a0a84f2424a1356678d2e1a4c00c566190963ea4410542facc20d2c35188a92cca59046b4942eaccb17c4a505663988a1eec6275661a94255bc2f89640a85f590ca178fd2acbf178ca504081a2fe597c8f188a92cc23f4c77f8f77261e21c48948ffb188a246c62391a704723a3cae787511a9a3bf40798080acc344a477f93190d164c6cae795df2232196c2e6565f9dfe138a8efc75123be4bd277fc87f115254fc1eb88a92a7e21bc77f5655863e4b0a095c3c926420394095849ea33b247c8e3919d2ca9596648f88a910f25964445953eacb31ee448f965909f25954b2b94a121a60414b2ec5f52c81596e2349350acb31ee49e69657923e1a243469655a38e0064b29c3191095593e27b84f910f2043ca46810cab7b0cbcade493384263b6a358d64111521ac4499953e8d63590408094a109ee13e43dc887921a617a42f7964b18721a348e38019291a0c5c06e884b0d621732829c5ef2c85040643c93c10bb204140809052ac9b15642d151c989ee13e443c91c885130a2471d5643ac9e30e2a3ecd95188e1f1c6784d958f861eec1ff458f923e167c2c78683215214846ca4eed923e51f48548d9580da4b848494871ac8621c49878d952c9a54fc1d18ffb1dda038a8c8c5e92c953bb64389643261e5934a9f83a31ff63bb4083935927813bb66ca8871261e5934a9f83a31ff60cdcb2183990f72038c6b2919103ca3bb46b280e323220794b2283372ca611f41b156538ef63ea2b28d57f11ee593e3dd8c3cac9b572cb214d9590e24c3cab283a92a7e246c1cc839b1b2a3feab25cc230f76307aa50cc130f76303a438c399178652845ed839b07523feca9f88711dfd52865e1964329423fec1d1953f2c93246c85b564788c2118c00c5329866e4ca2b22c87d26ba038aa50cc171e5a590cb22953f220a5282b22c91b2071590eb218ffb2c8a590498783ad1e0254faab2d56517a55916b218ffb1786))) (q (q (ReplayFast.packedGroup 6 0x23fc07c8ed31bbe1d0c3dc8f771b024c3c4388cab1ff608e41928e8f21ce5904ae7804b04ee3534af280f316be01944e182071b12288c51c8b3d16f23dfc2d685088e7b22a44718f052a7d1a7e435891b0f4e49341a4458f92361a7a040d64b0102597cb2140818b1e22a4471953f01021eecb2580f90186579431a891b1182528229cc8a911c654fc48d80f918e63f4c39e964b0186579433986352c8602043dd94a1118214e239ec8a918e63f4c471953f23e21cf447f8e652c86020489487bb0f8e3fec7bb8b45261e21c47158325040e40cc8874e659152238ca9f8c731fa6246c07c87b90ce65794873886f1d1e09dc77595ce98e719c445488e32a7e246c435834902223bb47898c732c8650bc732956498e722a44718c732a7d3c4e2c78eed9152238c6b4953e91c7238c77648e9902e23a2717c7c311be46847ef8e5491c75284471965c924f18ec7c448ff81f2598a471c91f0e7a03e445481cd11fe592c4718eff223a4ed4a50806b063e18a4324859f2b0232c47178f1319f6551cb23840f26423fec4938d4e9e2703e4a50958110fe1cf43dc88a910e21dec6a7884b2cc2103c18384a09c5f22a447f964b123e238c88e8649196203e4a509581276a167c3148eff063e073439e8ea7003211a48bd8cfb081e21c46a748e3839a247c43f80f90f72238c926831908ce33ec71748e38f7203e448f81cd11c619c447f964b10fe1cf44548fd3279e3c4c4388e930fda3d0c36390a925853d0e48f85a10b3e1dec796884b063e0c640368019035e010a789d3cf11523f4c3dc80f9123e073447186710e7a0c8467d83f52a8e1114b2381b111a63fec00c8abd26d235e42d08cf32642249e1cf956491c71d4497a91df19f6483c2c0830711c6208247fc5e929411cf645488ef124e54fc47896511fa623fc18f8319249a528439e964123223bfe961911c8e7b528445489270e7923fe47788a9124e54fcb2887b901f223c47e988ff1c5e28ac00c84691a4d38be408877b109523fe45489272a7e23c47e9965111fe1ee445489272a7e59444788fd3064228ac477801908d23a14b2085f5294128ae2cf9426924f22b407c8ed31152249c70f8a2b225202047fd8f770f764c3c4388c4f18e63f4c6a38e2ba3c655926a3c757064a081c1a989bb136a32e46428a5f11923262639cf77261e22a48948ffb01f202043dd8c4f047221c4b20931929425594025820728b128ae70f96412cca590a493ceff0b1d23066278755099e0f5c2d28fb71e5a2bb406385c51456326c85b93ee8b1f163cb20469f90d651c47de8f130031163eb2585eb2941158e1928d61148103e645480f92a7e246c45480f91b1e54fa29cc5eb2c810fe648383439942493447240f99dda03e4b2c42e78d8a0ab60e2891f106a1684925419b8d22596a07cc8a906863fec39287430f721d443b7930f10e252841fc819b15322a7c54b8d4b1b12358c6918c8501f214e434282771fa64f3c47882e7055a19c434f8b81188e249c8e3801918e61594460858f28fa351cb218f7b2cd6559443c84f90ac5249e34f8c4717020ab445483431ff61d443b7930f10e252841fc819b153e358c54b8d23190a14e434293cf1fa60b9c47880f91532362443f87250e8606346a3844b26b22c0cab29523064a1074103947d06ae19d42f480c72c86396cb25469f855a19c445483431ff61d443b7930f10e252841fc819b153e358c54b8d23190a14e434293cf1fa60b9c47880f9153236246bc887f0e861eec34f818d1c5651f433a87f52c8650f448f81c51e86249c581849f020a0f6a715c8a90d0a3f4c47893cf1ef65594581935908960cb420c91269607056463b469f855a19c445483431ff61d443b7930f10e252841fc819b153e358c54b8d23190a14e434293cf1fa60b9c47887b904ee03e454c8d891a961d0c8e3801918e61594460858f28fa590c7bd90c910f213e4ab293590ac7108c19c840724324dd407842ad91520d0c7fd87510ede4c3c43894a107f2066c54f8d63152e348c64285390d0a4f3c7e982e711e21ee413b80f9153236243a18e9311a63f1c2299359055a1f0c3dd87f507fe058c7bd956508460ce463b840502b23af400c8c7301e21bac7e8806d0b3a148497f8562855b22a41a18ffb0a721a147e988f1279e1d443b7930f10e252841fc819b152e348c46984531d262a7c6b18c8505ce1c945a28b81055a00642b28e2e855b14e445486851fa60d0c7fd88f10ea21dbc987887129420fe40cd8a971a463f1c9ac93cf1d261fb407c887f011e056463b9523081e101c90c85ef10ce2194aa8874f2c8612fc71582ac8a7303e445483f90a7200645818fd30d3e4d42581d05307f214e400c818d1152579465887510ede4c3c43894a103362a5c6918a991442362443f83431ff61c943a188f11ade3a4c7e3935920ea51f403980790bea1fd4b208b03188e1f1c2f489492c96545cab29523064a31fc4578e1124f941d602a863b1a9e059c307860d096615c43c0851d168a43f2829c3f90a7200640c688a92bca32c407c87510ede4c3c43894a103362a5c6428d23153e358c1a18ffb0e8619c49a88fd311e219cc33c9643123e0714173947d0c76353c20784a1108e1b12173c8f1002e11441968cd726b21fdc17345398a723bb6b3496428a73202c2b288a92bca32c407c87510ede) (ReplayFast.packedGroup 6 0x22dc534808111e22e341c584e08f931dbc907477190fe0dc45b68d891a96226c20a832707ba1dc45b895ef11e224f445a87b90c521f2400696390b9a031c1ac81f92a6a1c8c37094668f93352c44d84150ee257bc47888b50c5224f43dc837116da2dc443f87c907520eac5ac8b552c7209947ab95bf1cb51f261b88b6d0ee2352c44d84152bde23c445a86291b1235ca3b8cd4b082a0f743d8877116e91ec647b8d1c8ee31dc41b88b6d1b12352c20a83270f621f2406385cd0b9e18a49618a69063e23c45c68d3b0d1621d45158ea70bb249b4b2d8dae8f930d546cb83a9073e2d545ac85bf16c11ec63dc87e11a0e24f496181cb11e220f43458b8c8ee30dc45b68d891a96226c20a83270ee224f445b88ef11e223dc3148b8d16ea0f3c81747718f721dc4314862f16ea1ec41d4839f07562d645b08b550eea0c8448f94371f52591a3d8c37116da36243d847718f72226c1938a230de62c4c039807100de0164568805500ae274c6c48d4b082a29a447788f111ee2e345ba83cf19ea07e40ec90c3215628e454587c914f226843f38922879f0ea41cf83ab16b22d845aa832108ca50da1b8c371170a17a45b4437186e22dd42f18b6886e30dc45b885a5113601cc038806f00b2015402b8327079e42ac51186cb2c4e2de21e7cd89082a0c9c3b6947b16aa28448b98b5886e3352c1e78a690b6236242fd80c32bde23cc5ba83710eda0344a3d8b54879f16c46c4863d0c6a2dd45b889a7170a030c4368371018e03445aa83cf2c4a2de21e7cd891f6e2d64593839915d90dc62d880c300e601c4037805900aa015c20a832706aa0d641cc837116aa13c41ff820716b21dc4a3d43718b62030c43683a723be2d645b08d55079e1b9c1b849a78c6a2dc431e8b751b12105419385ed16aa269c2dd9192934f269c19384150c6a17b45aa8b710c7a2dd43148d8916fa03348c9c355073e464c5b04b7d91360c9c5118d4b2bde23c449e8b7100e201bc02a89d316fa25c44d281470e564e525bec89b064e288c5ac87b916262b4402b8d89082a26248998d03073e2d84af289290db61b5c7ff8b8116fa2de4013881d2481579625386cf0daa20745bc924116f944ce37c9132934f352c31a95ef11e224f443f807100de01544e98d891136105419383a900660d540fd93fd019a16ec0a38a2312e6269c39544af895a12ba2a3c5490a8e22daaefc63b1a9d575e18c891f039a458c251806126d1484619b92109de33bc445855a587321292ac9d2e9233243b46738d7caacb1a14aa5cf771b6554a67df8086aa471d9460c54ff9b662f141d48c5ea9db2fcc1d18bc4a943171c4ba547d8ece004a653c159194d51c63b78012a8b3104ca2353f5866e4fd2a26c45b29c614a428f542f8da20cce1998a14a7df093c13d53ed925e25244b9892909564572790d2bd1e4222d463051fd831206148fe8531018931ee43d94d918f60e429c5c0dd0b9d4b1601186ef258938be3e08e2ea70f0b5c0c2806c88db21f41dd8f0d0722599cb23846d0bc14dd640387af05324efa9acd4c925794b2637092c882934a440a4534da44a52a4974533b81d225d26d9d5cb1b6549560918d4c9b6730645d58db32b4946167858f052b9d3f46437931b0bbe06bc7e84db39e0a2f145ee8db31a5e1dcc626820722fe315448c8c1910de223c1cc91851756573c02584c51d6e08e48948bf2a30b21bc8974db39232363c8c28bdd01864cec01a92bd18aa24645e2886f2c4a31346d99187040e1b2c6e48a59207249545f951859852246460c90b723094c6606e85cca61f071492552ff8352007a96fc3390dde564c043836885a70f5c0e684a3093e4ee4169806d030a2bb67968aeca58b1ebc3da85870a6549561928a149aab24746aa521d810e0d928fdc8670dd61ba404395968f4f17343d385cea3e71ba43758086921f1c2c2e741c9921e07228efc4151481473eb3392350031464640087aea2431bcc43f8fef0ea6421c62a4cbb99760a8c31086250b0a006265dc1591975427620d909d218916fe08388e317063c3434480188b6716fc2d9909692eb448411189750b9e0d9426d91dca2430d9c890836aa24b035400594eca243219caf891dca1fb1b94b1150db8c5e47ea83ac6eb10d1414e92694fea0672e4c2fa8bca9ff72e4c2f58bca9fbf49845c794c69fa34b14a0484e10b9d3e2631d89489e8701b496186bd0aae172247ec43b11f90e1e18383869e27071400c4eeda89a2e4c1d08bc69ccb2e740688c1a9bbf44845344ce991e62abc55e8f83128d1a7e78095cb23e202045f48bed1bbe1a7c5f98e6517c11a7e7bb8baf22fe2fac98c869f1dda33a2732cb951bbe3ddc5d7804b22fe2fac3ab891b0fde21bc782888f178e573c1cc820726be131452c8a631d6e32344cf8d31046e3c6c1378b270566439418789a3135d377e48d8d8f17d6377c3aa8be09bbf377c7bb8bae9bbf2fac5f38e651e262fcc4798dde9e27246c43582771e0a223c776c11124f62f1c1cc954a9ccb2fac52d8ea51e0a2f1a715ca5b26bd377e55d8a67239d36062628ab698e7412c2e748ffa7da35ea471c87d0d1a4872460c68b10ea241c438d0db1dc51e9e2ae922085e31ccc178872e8e870edc892473d8b9a1724aef8d4d2bae4c6a13bc9010f4e3ef4a944081a9421cf4ab288a911c654fc040891b23e2)) (q (ReplayFast.packedGroup 6 0x1ee44e9832710d620641e744318de6352c44d8415086223bc3f388f70c5e22dc0408803229a22061698fbd269d21ae3d987ad050a218c75783e88fcf22a4169843111de1a146c48d4b14b6226c20a8c3f0fce22dc43582091a060e7c44093991dae33ac2328fd5235e4e22435cd4b082a226c3f388b70c7218ec57b8b390d0a0dc45388327129221ac7ea86cd1446180c708828d0f3121ae57b8d4b082a226c3f388b70c7218ec1b8894912c225344d48e350c6a0b4c61f8b39115210c44e98d89064e1df4401918d27320e7c67a8355040244947088aa315a11f9e45482d30862362461f923717720c8457b8b3911de1bcc1b889d31136105419387b901021f1c3e28803231a483c42793990ede1c9c1cf8c3b0f6633d451c828504021da67f483ec88631a1437982d306e236246a5889b082a0c9c1ee893d116a420468e80810a96402431d8af7100648dc4a48bb912122bdc59c87b91b1246349078be70ea20e7c794912b08610b4e44d87e71a960b4c3b48415116e401404047e7864e10546c489a705a621ac4bc88ef0c5217343f3888e92f30b4c3b48d4b127a02044e989a71136105445a862912f12b4657c8a2294f30b0c9a9913292f321ac480880311ce11140fd828522961722169c97905a6352c20a88a91b6629e41748f2094f329e46d949a792f20b4c6a58415134e36cc61b8c29230229e64778f74934f25e43b489d31a96226c20a88a9120621ac93588b714d21ee404088ef1b9e200c4738445036207ec14287af0f661bb42c280190a66153c9b4497985a655923bbc4dd29c10f669f083d88ed336246a5889b082a22a419387690ee63a3c44888ef073224f445a8cf506aa1ee431481f9018e1c7436f85cd01862464935476985a636246a5889b082a22a4193886310d636cc3bb8e8f11de24f445a87b90c521c740fc8359018e173448e938085d324647ba42d38ed20b4c8bf891906e2274c6c4889b082a0c9c1a591291eee439c3b88cf506aa07e40638e5b12f22c9c53c8c2d134e2cf45a58f2f08960ba40fd4a798ee6589443193a519c5269e51c9095188a49d462742e99b1244a47bb891921ce1dc41aa80ab02ca07f406381f91a16352c28489290a7618e44d288b70f721f0489a82e905da0dcc7438abd11aa182451186c920c6246489490e722363f424bccd89082a0c9c3b8835519ea342c1b889d31a96226c5d78b91163a2ef45db8f2f0896032451c81fb056a07547f489230c72261445b87c504191dc61a58eed175e0e745c847699b1210543b8891b14a230e43b48d0322262ee43bc91b300c63f723b4c2071eee2ee22b3c39d1d123f1a278c07b028d0b4e6c48d4b082a0b4c061856709e21da44bc863d11e629a24bcc91b187225e45a78be707ae49723b4c91b1a96159c37982d30186362420a88a90ed21b9c4d388f327d11da66c482d30186352c3b686f30ace21b43b488f3134f21b47728f4107322c9c5dc4769882a22a41ee893d27d21ee4400876889e3159c16980c310da231c6a5841511520f74a62893d0f7213c437993e90dce200448d876d0ed358c43d744f19a96105449e87b90186362460f87690dbe1c740fc8d03073213c22b3c2d30186159c4d38c1f0ed234ba4d3c56705a6030c6c4876d28f63ddc37ccb9b15c20e9c5da456785a6030c6c48aed082a0c9c1cc83d507ae0efc67a835515c207e40688b7d17410b4e16988c71a96226c20a88a914f249ac4d388b714d223cca628b3915ee16942b38c390dbe1be253cc2d31b1210541938ad12b922c4c1cc83d5077e33d40fc8ae114f22df63b486df1bfa3384011903695c31054193835519ea0d2c5938ae101392c4e1698aed923a3b9253cca79183d2b4648e8d892b92306c20a8327173a39945088355176e0e64adc42d3918e36246a58415064e0b4c5688c1b185a269c48e8aed173a477c5088be51e7a2eda576c77328f5269e454926b134d2b461698ad1183e1dcc4bc8be3260a34bc60e4ad18b4a3e4436486f9882a352c8c088ef0c6a0c9c37c8a799a9646044778d891eee2eec50890e88df3352c20a889b116e1ee46c487730e3a07e46ea8d0285a7352c44d841511520b4c57f8c21168230bc9dd9613116e159e3dd87c50f8e0dc44e98d89113610541938f911ffe1b3c37c8fe9288e429494c42d3918e226c20a83270d96288c1698c1b0ace3ddcb0649a7ac1629a22b3cd8914b6081c3ab856706b10b4e6c48d4b082a0c9c1a585a505a629a4a628f77013a2ed4681835907360e9c0638be3207e2e6a169c91b0b4a274c6c4889b082a22a4193834b07ba49ac30283eb1eee111404e95f505a6340c1d38b9a8fcf0e647b243cfa3a217221c5c6e723210dc61b88b851b12246c1c58cf51eee2d64103907916f10e2e1c58b8d079e2dd43b8c8f31eee00321e7c91b22522d84873839d16a90e2e4358d691e822d541d38b5886e3362420a83270716031c1aa837111de23c447b8b8d079e2dd21b8cd89082a0c9c1c580c706aa0eac5aa839f16c2016402a807100e6015c037877107fe0d6410081f9073248dc5ac887f06e22db45898ad113a6352c44d893d116a390c3dc80810df218a451183210fce2dc43028e11134a511a3f3c02728e20374123827a87170dc45b68d4b113610541c587b91b9622da1c5c4151a961dc41b88b6d113617342e786290aba) (q (ReplayFast.packedGroup 6 0xf7463883a9073e0eac511803701aa1b244ae896d028e17ec68e80451b572f9ca5894de808b01145cd926b1b2f0c846b9c91f286d01163ba83dd0e3a1c6c10a84db103a031407f8045173e2e94787891f207931c66c48327082a0d6444d89d31a9624f415c83ed01562dcc45a81711a06046c1698c5f184a112c63880d512be273401983ae98e3352c49e87b9023a0b4c3e18c570dc20c9c4e98b730236317c2258bef089a362420a835911360ae41f680ab026e065427880c71a060e641b88113074e01445e087e70eea479410a871b2ae2314426d8a230dae1b5440e8ad1018a1594022801889e33624193841506b2352c44d88b502e218a449e80c71a060b4c1b889d30b7602bc63882b916e60fb40ca8605028e25c44b084f098e302bc2dd81710c52152c063802b125e258c278c0d5075615e208ecd89064e10541ac8d4b113622d40b8802b1a0613c42dd80af18e2047406a4c719a96226c20a88b5127a152c08d837113a60c9c4ae896312da24bc84082b916e631341f6844f0c0a051a278cd89064e10541ac8d4b113622d40b8893d0a9600ac68182d306e2288c27883ab01922d246248af92aa513c644d83271446352c49e80810efa362420a8359116a05c42a5802b1a06046c169837113a60d2c2788c49167a31348eb83a9295e0ae45b9803723ca0fb462280ab0dae1b54495892d12e6258c4d48c711aab460406a44f19a96226c20a88b502e224f42a5802b06e2274c19390811ffe24bc4a6897312c626a489294470c6a13c2697c6a314753436370953489e3352c44d9247082a22d449e89d3064e16ec0668a23028e06542784c71889a113c395959889e307ec9fe84f10e550f3e6a5889b082a22d431d893d0a960dc44e98327079e31c2685d13503f531c653c8a2290371a2c485881b18e13306485887310261da2638c90b10ea2064788801896af0dc46a5889b082a24f445a863b16ae568a5becd0d14452d5e2a5837113a6226c20a832708620f3c511443191361b6c3e1843091cb12749dc958890d73a9c4078f1323551a4643989070d22239208dc86b101e046c5ab83871a752d5e693811a824b241c408924d2ace203c00c81250e392d3e6058b4b8bea2e72589c9070d1d2b465a48b0718e128d653889d311362d245838c3317de314484a814102863fa47f887c1275d21ae08d89071db11e3e48388eb102e28ac2cf831f09124b0c361476991ce2394233924c8c33066c8ce41d989121b12092c907038a37d208dc68505a6274c6c4889b082a0c9c08d81d911de186461f8c3915a21e3c0928c3d0dc2200c43587af050a0fa42228a3529a904963c78d89082a0c9c1698619187e04945dc83a906aa031c67a81fd1d5a076408d8c3915a22bdc59c86850ed223bc1b88a2113a6352c44d9095162622dc3e084311fd2288c1f593950b4a11143c48c1d0c1e19c486188eb0b9e203c6d78ee296272bdc59c837113a60c9c31c863b1292430c1e7918318751e3e30c8125177236241698c3f075233d40fe8ead023630e457b8b390d0a07643b488a906e228844e98d4b1136105419387b90f9a341c45b8fd502c618e484a89491fd20f3c1f593952306288c22293890f1e4d443388612824b0b4c30c8c3f023630e457b8b390d0a07643b488a911de0dc44e98d891a96226c20a83270eea0c84092844508d2119423381fb27fa4e645ab814102860e7c2b28fa919ea1ee43e681d5116e3f5484a8ff0824b22a416981d90642046c30c8c390eea362461f8ad10d0a1da4477837114e2274c6a5889b082a0c9c1a5812506aa2c4c3dc87cd0fbe22dc7ea9589212a0f4c1dd8b9f27322a8c5a588eb10a23eac2d14b4b95ee2ce43f68809101e204461d8b57275e3c6c0c6828d1fe12c4e1908775241e3ea44d3881116ae30747428cc0824b0c843ba88ef07320e7c1d5828309464e645cf8125038e48ac6714ad191de1054454834b07ba07e468183a9073e0eac01b9399173e0c8410f84652c42561c67d461985a61a140ec876911de046c6a5889b082a0d2c47b862f189222dc3dc861915a2315c37088030f5e2ae4570c775241d2b466a5841511360b4c34281d90ed218bc45b88f711de1f043e18ae105a61a140ec876911de1594440844515a122061698b0716920dc44e981fb27fa0a2c09f8daa8c33352c20a889b05a61a140ec87690c5e22dc47b8b07169223bc1b889d31102315c3e08ae10aca2bb422281fb27fa0a2c09f81410c312bb6407869d11d52b869a78ad1a5ba453440892da9103352c20a889b05a61a140ec87690c5e22dc3dc811b11ee312447786e11102200ca6a87ad146b16148e88720934f1dd419087770e4525e68c18c508fcf1dd419083bb05051da661988f71855076608d868505a636246a5889b082a22a4193893d116a1ee4314926b1c26402448481d9205e1a141a583a9073e0eac01b8be5173a1dd41908465241e3ea474288111469076634282d31a96226c20a88b5201222a4935862907ba34740ec8399073e0eac5f38b9f08ca164a0ecc41507ba352c68e8af71672226c45a863b0b6224f42a5837113a636241938cf506aa0b0c4a68949135225841e78a2303b2303421885f5224910c64e990950f0e1da21e7c6051c2207549ca411b92121a143798d4b05a610c46198c2b11ee24f404088031136105445a811b0c52) (ReplayFast.packedGroup 6 0x24f4161889b082a22d42a5802d06e20f3c7c44079808a352c478893d0586226c20a88b50a9600b41b88d89064e0eac2f68f7f0dea28ec4a48079079d0b863a884f1008a00b4169837113a6352c52d889b082a0c9c5a48ba704a230cc1708bc10eea1dbc6248c1518a208241008a390d96288c7248e111fd226944a494470c76391a170c2d3008a0944619875106e236246a5889b082a0c9c10383a718923dfc55187671196305462885470c72012c45b85450a860b8427686790ff226044fe850a85c30b4c02282511b120c9c20a82071892352c44d8c3306e20e9c7bf8aa3119618e445b87b903f21f0462b86e10e424744101802d169207f43b38c51147224a44d289d3288e05044928c1500961d4448f8b3f21222b440fd82df05c21fec142801904da1ecc0e28995105a348c46a86710d8913c6351804505a6352c44d84150aca13c45be8881116e362c6198251a8fa51c41288c489b170b4c5a48045005a0dc44e9889b082a0c9c31d863914de0fac9ca82b5208d29be31c863b05a62d24022837111360c9c302814311962f043ba876f18923144104908e91972d2401682070a1231243b38a3918a1220648f859f09e21a8c5be8d8b05a62e9c5a48565011e362420a83270f7222ac5378c33119604fc44087c10f8a315c6248f0f0eea42a45e083a714220d5461280c7267d232e022802d06e228844e9889b082a0c9c1f593951196113c22681d52b761832440c04505861ee41698b49005a0dc44404d8b85a62d242b2808f008a00b41b88d4b1136105449e88b50f72152c1618a6f186618ec440d0471102315c8eb8f0f040e213c1908bc096fb1d442b28045005a0b4c1b88d4b11361054478893d116a152c1618a6f16fa16c437a8b19173a2d5c31d91d71292081c1e746f5808a352c478893d0586226c20a88b50a961d4401682d306e2362419383ab1efe33cc51d8a9f0dea32e42278033208e113453c9465163a1dbc8554b7d808a352c478893d0586226c20a88b50a9600b41b88d8911520c9cb0783ab0bda3dfc6798b311836411c37a4a6f8f7251f40098fa1010113c62cf891f1a96226c20a84f111e224f445a87b90c52212451ac58d0d7925e605f85e089e301140fc82d31b1210541938ba709e230940688a1106aa2f041cc832114ad13c61698ba70b3e023c48f804503f20dc44e98d891a96226c20a832709e22fbc797844b073a04dc0fd81d5056a1a244bc8c49164e2f041908a6f10a621443dc8805238e22dc62b86290c4628d2278c1f909e22f041038c490d1225e62cf891f16fa3ea4391831f09ba4b0c849806c89e30c84217c3bb14ad011608d82d31b12105445483271a060d641cc80c7008a23bc9f884f1085e25e45d3839d01a20e9c5f78c2517820c843ba8d551f523eac2cf8b7d8fc2341c961909292f3046c1698327082a36246818359018e011427888a927e225e45e0839b207e2fba4bcc8a902360b4c02293f1039a10bc193889b082a36246818359018e13c45a488ef07320dc44e98d4b06421dd467d88e5088a07ec9fe81650156170400c8d93060e5434ab9884b18ae1ee4143828d116e1a9c99f8c248d4f00ac32185bb16fa25222e0c1cd0d4e33ea217c11b05a60c9c20a8d891a060d64063804509e2317c45493f111de0e641b889d314b60d2c1ee85c117de3cbc1cd839d02ca02ac5e08ba706420734251948f085e1a9e0d69334885f2e9c0e683210946458c06380191b260c1c21786a7266910be60a8c49018e00ac4bc85b101aa258421787510e0239246c5442f84f6212c5918061004610ba4bccc151892309434a8ced0e0a1d44a0a46a798921b343658c5718a21a9c3b791c88b830c9c169811b082a36246818359018e01142788c4911524fc42e08bc1074e40fc5d348e5839a04748b145c182360b4c193889b082a36246818359018e011427888a927e21a8c477802b07320dc44e98d4b14b60d2c1ee83210b822e9c06880cf184a25e46aa859f1f5221443dc88e5100a389c45b8705088a315c511854703f64ff41438dab8c0a28ea6aac3212c8e128c0e28019160b0144ab8497994b61d443b78c510d962c122e0c2d302360114190826306da0c9c20a8d891a060d6406384f1169222a49f888ef00560e644e98a5b0226365c0e69163075e1114b2389cb139a4ff408e895f02ca02ac3a880d515f233b460a44f191524fc41a583ab11e2515481f8baa823b167c7d488511f5601848d540459b120c9c20a83590056340c1b889d31a96226c49e88b50a9605c408e86f309e2011449791d712e6258c2e083ab14461e1c1f483ed032a02ac6aa81468b830dc46a5889b082a22d449e854b1b120c9c1ac802b023a1bcc0b8804523ae13c408d82d313a6317c4bc8bef1446112c2e04979864e0b4c27883711a96226c20a88b5127a152c6c48359005604743798171008a475c4bc87251a060e646d58ba7074e2f04820939e9b57044c1b6811b05a6317c6a5889b082a22d449e854b1b120c9c1ac802b02e20dc40228c95139a047437991d709e2340c1d78c719a9624f416989d311360c9c51180330b831e1c0fd40459b120c9c20a83591a96226c45a85c100890ae61a583a9006e0e7c6d540459b120c9c20a83591136274c6a5893d05720fb4055813716e6065422287c309e2047445a81710f72031c68188a90696))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dd44c2898b11ca09ec6c981b1027a25342a38273016e050c6198389184a190c2e243898c924472139c1cd19f60c841e9877504f623946c9818d12da2d2449184f1028d04f65a48163027a04fc683892318661c8c25384df0c924a92128c9d305a607345e08cfb088a4ff409b83d30642458c02281f91a96226c20a88a906960f74379838904e6058c0b4813f088622dc61982db2a7e0944472827b1096591c6c9838710024cd40d894491a6639ba1c4c9d3088a07ec14293fd05a601140fc832111360c9c05b8143144630cc36486cd1c4e094462b8df30f5e09ec6c982db259d09ce02289d305a607345e08cfb088a07ec15a81d527fa046c5a483711a96226c20a832707ba15e4139818d03620e248ba88b687131f144c04273839a2f0467d830307a60c846c9847911ca0e2413981328acf01144e982d3039a2f0467d844503f60ad40ea93fd023607e41ee80c702ca02ac2b38c490af20c0c99a83892b6115e61698bc107a601140fc832116920dc46a58a5b11361054193827b1db630543a8825118a230cc490814114de39244c088b68acf031c0e68cfb07a60c843ba85c111ca364c13d442f84c610541b882d3008a01e400282e11152046c9f882071b120c9c217839906aa031c4e983bd17de3cbc0b2844b03f63cb414280ab1892073444d812d0ace315c3e686e1020a3c3c3d74567818e07f41018b491a96159c45b86290d4e15e22b3cb490f821e1c57e8e3f144510be169811b00f2001445482e127e207346c48415064e10bc5f7839b06aa031c1318f2d026910be169811b00f222a417093f104c60f3e796910485c30b4c0028b4900f20114016837113a6352c44d8415127a22d4161854b05c210bc0fd81d5079e098c10391d70f0e01140168d4b127a226c20a88b50a960b0c1b88e3502360b4c454832706962d5c51194cb216234ba1e7cd4b127a226c20a88b50a960114161802d06e225241698b49064e29e41e7846d144510be022802d1a9624f444d8415116a152c161837100f20014170892f139e258c16981131b120c9c225803314f20ebc1aa8a230b760cd2170c2d313a6362444d841511520c9c1a583dd02c619040b48d09187e0fac1cc891f039a1114a7c400580f2274c6c48d4b11361054193834b11e222d431480050c82491c0b48d0905c20fac1cc8037088a0c8415c8d730b263072002cd4b11e224f444d8415116a152c02282c3005a0dc44e98327125e25244a68973131226a4217800d04c629e451180050dea11b400581d507d20fb4227814688db01146a5893d0586226c20a88b50a960dc4016894d135225244c4892f12e6274c193820d1c86511c05b814700f60654685400591360f740028075000e2ce410687b11c8637e2217c045005a352c478893d1136105445a854b05860dc449789731c6a01e44e9832706961a8c48f81cd05c229e44408a23006e33ec22281fb27fa075405b86051476051c03a90b080f30b4c6a5841511520f7403c93d9085e0034131846d0ace347459c86f48acf2e74240c5f3185511b603c82d311524f64217800d0642352c44d8415116a18a449e87b9008a07e42fd947108da1c8c2b3848116fa269c26d84dd0e3a430c02886e504fa0a0c3f3939d092609840a882fd28d9120616988a927b21202236c5fb085e352c44d841505a622a403c93d9116a11b424085678c7a17b45cf448189022e6a236cd4b05a622a403c93d9127a02043be85fb085e226c20a88b50a960114161802d06e2274c6c483270b6211b4a6f83551a1224bc4a6896313521204892446d9a960b4c454807927b224f43dc889b082a22d43148081004e0034a388321008a07e41dd881d04f6091c086846c8903352c49e889b082a22d42a58045058600b41b88d89064e0eac7bf85f3147510be6a582d3115201e49ec893d1136105445a854b008a00b40fc811b06e20c9c5d39009187e17ec1288f8b09022f0453c83211446159c2178bee8acf01140168d4b127a226c20a88b50a960b0c1b8892f12e60b4c4e9834b07ba3cbc05b81470326585c2b348cb87764fba240c34b04c6532a03cc2d300f2232c5d389fd09012df63e68d0c93fb0b4c20a889b1a9601140fc8207189236241938a11074e0d540638aa31efe0dc457e8b7d186618e445b87b90f8227f25becc250c9215e257ecc25040e31245a4802d03f214242788e5b186513c651c909518a238dc62b448185a6232c5d3807909e22f0457e8bef073a120257ec91f07763552240cd4b082a226c193837105a601142788079119636245d38f7f15460d540688c2513a62fbc797844b03f6075415a8afd090222da57ecbc106422d2448f81f90f72483c028827d244606344c087c50f8231244fed0f318ad2606016892f129229e44b98929144616ac0a348cb80f213c43518d891a96226c20a88f1116a0b844658d091101232e48f834b0732537c6aa80369103226c1938371008a00b46a58415116a24f42a58a7914460b0c3518d8906aa16ec51d86f515fa2cc2170c0451a9623c449e82c31136105445a854b005a0dc44e98d89064e48dcaf483a927fa0d5468491d718e216ec6d540798d46011401683711b12352c44d8415064e1d4417088f1127a22d42a582c300f248dcaf483a91a1233cc8eb8d79224d01e647882d300f22c645c886f528e22e7237ac0451a96) (ReplayFast.packedGroup 6 0x9ec0f687b5055314a41c48146853347741d9935d1a7a0dac1c781ed29c9004e5e28079027a301caa58c5f00261b9c40087af05322f7455c846d0ea21c747f7429980261b9c03c88010f5e3e841f982a90532473a154c0130dce20041f993bf2a32051a009cbc507e601e409e8c072a96317c62a80130eb611b45ee843105ea14a49f582a885eb009c8ee954b18be2cbc17042a9804e4774014953b1e1e4ae43d986e105520bd475e8b151096124c9cd4431aa96317c09e8c07178a31543ad846d17ba01e41f9831f0862051a236c003075228c2218c06b004e4c84a158401810e17321f9c1470c92310caa590988713477413f42d3838a1aec787940c84e70f248b141479852552c736407980f2552c62f8a6b0c9e19549ed40798f9a31343dc813d180e01e4aa58c5f14d644840a38bdd02121054001893d12762a645578aa9178a220c4e29087075631545d586cb25d6285426285b520a230a20a3ca6b0f9a3134aa58c5f22421ee409e8c070efa17ec0a382730f3a14bc16993631e1248d2169cc29086e552c62f831905a617944418c430732247c7da42d386320b7c614843702c601e44548b0f171a2a6454b8a5b1a96274c6429243116222cca1786432702105c4a6892f123e072c4d489731c9a1284ad2829117e61114196869b06e909ce0a3954b18be3c2430e4147aa3229aa09ec0792a96317c09e87b90f9a31340a3833f06725544a2a853104e618a42734273aa96317c8908ef0828f04f40a386ed0dde1e843d180f10fb218920a3c147054a116c4038f36828f04f40a387d10a3d051eaa58c5f08ba4d8c297814715961edc1f984011976189c0ead2e91e11051e3cb813d827a0d143779531240e513422e852f26c504f60a38c292a96317c9d8838905a64b84aa880f1027a54ac65d407991523f049e792bd04e601e421882d32aa20754903813d07124b82218c8a91f824f3c139807914d510be14f840a80f34af43278078871310947d342d38dda14c401394a925c109ce139943483ab14a40ea930900da51346538f4d1f4d09ce45492bd279e3f040a38a6b0caa01e60a9842700f109461e38db8828f051c37686ef01e2075409e92bf25d24c247d341d58dda1bbc07888670f5614a4984840a828f051ca2681d50a5214bc9848ca700310756903934c828f55441a28531269904f6903922480f3189465d85312aa1011668387e12a05000e44d841511520c9c1a58d4b1b12274c1b882d3023601140fc802d000a317c5a88079178a53fca65923703fa0d5462680c70006058c6848ac3209a05940658d07116e2eac61483eb272a548c0e682eb1cb6306479690c3186e04b483d8c5501e62fcc51c95c70472112449489c72b86269465c872b0e65000e6c48415064e046c002807929fe0d5406382d318be2f1491b8c4d008a07f47f3834b1152532c5a8802d03f20dc46a5889b000604f44a48e111446051c45b86290c6a173461441478862475a09ec5fb29fe0d540638639116e1ee43e08c5b28261b8460c8f2d0e42136c2fa8bab039a04b42e69071020a4cfc32f829d1e1e0c7c7ac940d0af64742001cd89082a0c9c08d800500f253fc1aa80c705a6317c5e29237189a0d2c45494cb008a07e46a5889b186e000c09e88b70c86051a09ec7c116fa316a001c11b000a36241698c5f00f22f1461b8415064e53fc1aa80c7008a3f9c1a588a929962d441b88d4b113604f445b8003028f396c6144003805a253453d8e3503fa42c40668a230006142209ec045005a362408d82d3000a317c03c8bc51fce0dc44978973129a26a471a9237189a30dca3e834b1152532c3518415064e53fc1aa81fd16a2274c44d8a3b2162033451185090d4e1b5462d944718aa1f340a3818d233901e6128813d04c6046c169800518be0114016837113a6352c44d841511520c9c1ee8c4327e21ec449e88b50586152c4978a7912e6288c03c846d0016075483e425182360014190813d05a6317c022837113a6226c193834b123e09cc1cc83ab28aa2eac6cb9647088a23940fd93fd28e2075415a8c3702860942139c11b000a0c8402281f91b1210541938355018e09cc626877507122eac02880d104fa30a42e68775123e0c84961865f0fc2338c907925f1f52430c56b4389823600141398c4d0eea105402281f91b120c9c1aa80c7123e0c8421742738236001420a889b008a07e41698d89064e0d5413980ab018e247c190813d06e20824100825107122eac217c1cd07a652c4472827b1aba364a1c4c2d3023600147284273882a0c9c08d800505a6274c44d83eb088a09ca170ce39175509461318b51005a296c3a894710eea1dbc61b8c4d04a23062139d4b11cc5094662a892114723924645413d8236001416989d31b12226c20a88a9064e04f447793f1064209441aa8ac302ca2eac81483ea84a3046c00282d3027a0c8445493f111de317c4e9834b07320eaca2a8bab1b2e1114b2393fd11ca04fca388c36827b046c00282d318be274c6c48d4b11361054193834b116a43240b48d0918860fac1d59455088a365c5d540799a96226c20a88b5008a274c0fd93fd03aa18142364005808a00b40fc811b05a60dc44e98d4b144e226c20a88a9064e0d2c1ee8079000a0b8447793f1039a10bc5e0832107a633ec8b18445277207ec9fe81d5056a159c1288c49041a)) (q (ReplayFast.packedGroup 6 0x139c432886704c6430c0fc81e9044a07dc03588ef09e237745c440498dea16d437a84e710ca098c17a88ef09e22e2421c804889e323bc47b88f10cd10bd637a83c904c60bd43958b8885eb0b6437a801b09ce0ce498885090646015c039805900e201540378cf103ee220c0fc8a9914b6352c2d990c307fe365427886cd0dfe390c511840f0b720bd41b545b391062a646a5807300e201bc02c805500ae1ee477888b3081e0dac07480e516da341c1ff86cd0b651cae21c89150093012445f46f59a0216ec5aa466996ea2e3440487688b77147c5c2450989ce14242dd8b848a130ea41d18b5d066e2d82273c4e71712015c02c806f00e201cc02a86f507fe3c2c5c287610a1207e4131866916ba0ea40fb88ef117119a62738b8900ae0164037807100e6015437a83ff1e162e143b0801b19e21b3428481f90e5623bc21c866921ba265c52d87010f72264c4628b7526d619744a946699bf610e44778399075a37a45aa80e901ca4dac334472b80ae0164037807100e601541ff876103ee0e8c5b0857b1aad139e02b805900de01c403980550dea0ffc7858b850ec214240fc801b19e2026c04b86a7245a2d74531899f21ba09a41d183ad045e139c5b046f58dea2e1436f8cd88deb1bd45b485e916da2b64395946b17191cae47788f511e22dd45c4865d0fba4db237acb690eca142436f81f903ee0ea41d18b5d16c21a6e43d8edc8c874f14112450980ae01cc02c807100aa01bc00d8cf10a122d747858b850c862e24353869b16f11a9e1d482070ec23fdc6cc90dc8d37430c7858b8516d217d45aa85e90bde2db40228b748c8714245ae8f0b170a17961d4805700e60164038805500de006c67890b507fe081c3b086cd03ee4374477899714b61c043dc8f6300ae01cc02c807100aa01bc67886cd14b61c0c2628d8916ca4c4419385bd06ae3b1c5b645c1806a2e222ddc399219914262848d01170916d65c283d12199142628483990af60d9a284c5090af70a645b444f180ae01cc02c807100aa01bc678889709e20ffa14cc5e90bea0a622bcc19b0d163a9c9ad8ee28aab2d5428fc5f516d1142628485550a3d159e6df8b748aab21fc47b8b7506ce0da4a3983c9086a124482b92c312a5142616c801b0a12147e5c4843906d1142602b807300b201c402a806f19e2225c4418a991a960da42078e4311664fcc5bc44f181021d84778401b84c6006c6808b85027a2e145b48f2d0bd217d45b68b550792073474b42d98eca2da20fbc5091105006e16c801b1c6e2de200dc1f716ba13c45c482630de6006c4368873170a2e343b083a90a8e345c886401b80361b9c13184b5272e07b412c84f11712006c25a822f0a3e265c1b88b65067e358c54f86e71f0e2e342a38cd91709153e7c793928a8f0ea4478805283ef20045ae84f11712006c373807300e201bc02c805500ae0e2c1ff82070a8e07dc207854f0a3e08bc25a886d10e621ec5c28b8d16c21d844788f288a9f265c1b88b65084e328a2a3c05700b201bc038807300aa006c1c583ff09e22e244329023096a336c25f822f2aa2147c5b28003132d07de02b805900de01c4039805500360e2c1ff880116ba13c45c486e703ee08bc28f899706e22d942058cdb0f5e21e453581530aa9147e103809b012e09a43b18b6883ef015c02c806f00e201cc02a801b07160ffc40082d909e22e245ae86e704c612d43a481f710da21cc43d87af19b62e145c690130f721f4453592af097e1d8444a88f11de20544236862919762d9216cc6e704c62ae428f822d05b246421c5c7cd0715147e1318ab90036077c38c838a8a13345c86e44f18036245437388010f9e1eb4424854f1a5a293a00dc01b0a1204f64c98b748037006c43c876704c61db45c283ad07460ea45aa8b6116ba438c19b8f1f09e229ac796813d20f5006e00d85098eda2e12249cb750bc617c45b68e8d16a9006e00d8a9f1ac6124a278cb690bea139e6b28b548037015c02c806f00e201cc02a876707fe014c4778b690bd217bc5b68b75166e006c5c688f11711124e3b388790ea2098c04d8097221a09b41178cb323ba10c637383f389ee1d3c2ec93570bbd0bd60748b6c85332db40748b54827b1b9c39f825504ae036c00c852d0f5901e66309441253d004eaa58c5f00f20fcc013801310c61bbc09e8bab053217cc62185cd29ca361a154c5d1098a56aa14cd187027b004c377807907e6009c98c81468027004c03c83f3004e04f4603954b18be0a645ee800315320aa417a8c4d2242220ca3b8399075620745d5919b2c8e135217ac2152a690aa609e8c0705322f740018a9900f2552c62f82a908622eac1d582f5110510c61f98079233604f4603829917ba000c54c8013004e552c62f8431189a4484a3b881d2c8e4b8a218c079055254d217ad1211a1a3132154c079027a49bc29483f32336301c14c8bdd00062a64009954b18be0c841548067043e0b5c9ba8c4d003244849528ebf1ce2220a154c07907e6009c03682a90b9a051a154d54b18be55d406c952c8533004c03c83f3004e04f4aa58c5f05ea0a6410e926f0a520e2403681511e12188214cc3f300f20bd48cd8013078e009caa594710642421c13d82a9086a540496b82dd05320982154c07900260bd41f98027027a0aa495c42f580260f1c03c83f3004e552c10994710642) (ReplayFast.packedGroup 6 0x296474e4539806a34b448a902d184a168459d443b803600d42148c031a5a37ec1fc88a7122a40b461285a50f9e33dc5ec83270a76103c6288755099e1b2c3be8b07169210eca1c8c5f0fda3e4450a886114ce29644ec96330e5e1cc438184eb03a608247f48c63167e0faa21dc43b1a5a10a448a87cf1006236466a933087f300d4619439594d2105455789b90e81009638f84b919c1006e00d8b59004a3ddc5c2437190e6015a09ec91f094221440e2807280b3209c36340558fba34b4839402596d20e546a88b8900aa00941b88b7511e22e3402b8b6516d204f45b0801b16b234ec70780f307f2196c13f8b5d0236270c2fa8e3d00b22d521fcc8e10b990dc647b8d5117110a66375938a80df55cc77f402580de2da42fa8b550bd22db44c98b7500aa00943458d3b25363a9c08280738b3e0062012c01b16b20f4c0e6813d16c200945c6832122c601c4696930926422e249a18b6516ba49ec0018d3e80e3196c82b406f96d217d45aa899316ea0166222856680af241c1fc8ca1101e414a02ac53916ca21e42bd8b6900de01c402b807300aa0164855886510c621d45c6839506e22d7409e8b6108961d64012801b16b20f1c13f8d5120022e246798a971a4631d48d087ed17023f8c2a882990b9d0dc63ac802511062a641b885548af72da443a8b8d11e215565c48d51072914e629c845b08ba00644c98b750d12167c9da85548acf006ca588b588a73006c5ac8b690bde17d45ba94b116a9147e0a7806c89cf4cfc0739346827b04f42aa801b0b7e2d6221cc3bb1e610bd62c4964685b322744694025804a04f2114c90908722aacad941f78c5215847688b62823f168448f88dd08d2493400c86c30ac2509a04dc80b0679026644a891f06422a6454b8d4b1a46234446784451b7a58fc24e81c5081e3c3c7b68539012f1dd46d440258732006c5ac8b690bea17a45aa8b6d0b7e2d841cf8b5d0532485ca34865b2719006e1148b8500360eb45aa83a316c20ea45ae857b132640fc5ba401b804a01bc038805700e6015402c801b21560bd43f78b810fda026c04b8229170a1d6c16c8b8919e62a7c6b1826d04722d8411788f104c621f404c83b316ba443423687cd0dc22d9419f845920063cdc3d69373072e0434152852d003102662738b5500de01c402b807300aa016400d90ab0136025c1148b850eb6009416c8b8919e62a7c6b1826d04722d841178aa112d623c40fb81f9013214245b2846d16ba0cdc1c7839301e6047c06391508a130cfc98144e780de01c402b807300aa016400d90ab0136025c1148b850eb6009416c8b8919e62a7c6b1826d04722d8411788f1077a35944ff8b5d08da2d9217ac06f00e2015c039805500b2006c855809b012e08a45c2875b004a0b645c48cf3153e358c136823916c222544788e930ce22e0c5aa82290b750b6616c8b5d0ace0094037807100ae01cc02a8059003642ac1148b850eb623d44cd82d916ba10e4037807100ae01cc02a8059003642ac04d809704522e143ad826d04722d8419b90dd03f20d8c1db94f285b301bc038805700e6015402c801b215608a45c2875b04c60d2c16c8a9f1ac6437488682f503f22d8448a802504522e1413184e716ea4aa45b287e92959139e1148b850a3e2d543ee801b020e4ea43908b830bee31a216cc229170a0d2c012806f00e2015c039805500b2006c855875b04c6220c47a8b751bf640848f78b7119e22d941938cbd16c20b6454a910c85b30094037807100ae01cc02a8059003642ac1148b850eb6025c04c8997132a26745458a6512d6169472a8b6d09d221f48848c690bbe031c5aa80f3023d00960128b891aa22db416c8b7504522b7216cc02517122e346a88b6d11f601bc038805700e6015402c801b215608a45c2875b04c6025c6df8477152a2d745b0901307fe443411c8325040e265c2e18eb6804b08a42dd8b5504522e142738b5d05b223dc5ba8b8d00de01c402b807300aa016400d90ab0eb600941de8b6105ea265c08d8b6509e3117c693402584522e1416c88f716ea07344778b8d04c6237492693b51e5a167c09981050049139e11485bb16aa0f241148b8504c60b6447b8b75039a2da479682990269124e1d98cd1092637b216cc229170a2e34037807100ae01cc02a8059003642ac3ad82d911060e641d183ad16c22d5448489931bda2dd4249d24d039a4e8216ccb8d04522e1416c8b5d09260e8c1d68b611d322d52249c2d916ba2a7c6b18b8d00de01c402b807300aa016400d90ab04522e143ad809b012e09b4117823916c221dc19b8ec085b32a7c6b18b8d00de01c402b807300aa016400d90ab04522e143ad809b012e0ea423682f504da2d945b0822f08de0cfc43b839712124cac1a442298b8208a416c42f580de01c402b807300aa016400d90ab0136025c1cd959c85b301bc038805700e6015402c801b21563c045b0823916ba0c941cd891b0136025c5b4875d04da26545328c8506ee03cc43785df111613a43b98d9d07fd08a6454826316d23cb48f18492809307946b2401b80922d74273805700e60164038805500de006c67882631e162e1416c83ff0d4e2e242f281e904510b667858b8505b21d9c0248b5d1e162e1428484e710ca219c13182f50fba2e24278846d03ee2d940fc94ab2aa2517c6fe42f58ece01247858b850a12))) (q (q (ReplayFast.packedGroup 6 0xbdc0f48b21165a08a45a4922f0b8507a62e08b4d00ae2d042dc8b1d03d2085459682291692170c17b8057168208a45a48b2d03d217943af8b3d15b216e458e83210b822d341e98349204a270c0018b292612458c35341e98b722c74190805716821dbc1a5804104522d241cf83ab164a2c641a488cb087207a459145e58b722c741148b490b822d342fb8cf311ee17922dccb2d04522d242e08b4d075216e436ecacd0bde17965a885e5167116e62dc8b1904522d241d48b2d0eca01042e08b4d05ee015c5a0803f00762a6454f8a970006358c6428b2904da4444812830b15b2341c22c83bd2612071c24d45f784522d242e08b4d00ae2d04441821595322a5c0018c8516522a6c8124041965a08a45a485c1169a1cac59c804111e217945a84041965a08543958b39123e0bdc02b8b4110f201040e2868d0d8201c42ee85d92586197c08281ad09ee0c7c25084e125224c845c785ce80832cb43958b390bee010400c45f780ae2d04285c68923f1010602b8b41165a08543958b39233a1dbc58e91c70bca2d4417b891f04522d2459e875f007601046d685910b4217dc35785c9098a488488c850b0bea0e14500873f163117de17b8057168221e41148b49167a1d7c2e08b4d007e00ec02085d90dba446402985c915322a7c3148d4b1ac628045b3826b0dfa142a2f2c0570af22d0210acb2d04522d2410a86a6878747749bb421580ae2d043b383c305ee1b7c38d84db21862b64596919d03362d442f2806d042a55d499f421583f2085410d8b1d164217045a68229169200fc01d8765075209ac68b8acc8bcb0714047891f00ae2d043b386df04520c7c16b9537043e4f142528a892c8e44741ed43c380ae2d0417b90c3078623bc2fb86f505ae4b0a1e1c2f700ae2d0436f87670e36171c1e1862909b6430c0fc8ad9165a17045a68229169217945948a17164254dc8ee8b2f0b85179617b805716822b6459693090dea247c2f243c385ee08a45a4839912ea2c841d483ab163a0f0c58c472b845217bc5a446f58c52015c5a082f7218607e43b38ad90dbe17045a68229169217dc8ce92c30336071418f953716a212949258b2111e20e6450b8b288bef2cb42f2c2290d4e2d222e0cd5105ed16ee3458d3b23f2207c087931d003116e611486f5169116ce190876f2c390bde598822905ee2d221e1c05716821b7c3b7822916920d24592839f16420884b0d43498dbe1dbc12791a92b6e487c8e342f78bd22cb2114c0571e162d0202bc0570b8208a43a88e8e8453015c43785c104521b2c6c88b3c8453015c2e0946514da267c11482f706922c742d99111074e417458c434985ee519453689c900ae170467f83990786409217bc05710de17045908e5f00ae2c84a328a6d0b822c7417b8d8d16490bde2e08057216e2c644e4899f007e00ec01e83a106ee09ac19681f91f5a0442114c0570b8241e202bcb490b8200fc02082f716a2015c58c85b9168a1b4c1148493164a16ec58e83d30692271c65c85f686932c942e0803f007a40941bb8b21065a0d2459445bb80ee00fc01d8075007a1d6ca328a6d133e2724136826b05760c3c4d689e106f20ddc1968456892737b463e9060845308a458e83a307522c9474c8b2084530e642e085b9168a1b4c3428b3511461c942498b25073e2c841a48229024e2ca45968b4d167a0204ab6832d214e51945988a6718ca296c2628fcc8927041c2dd8dec80af2d242e082f716a2179439580571f7a205a02bc87500ae2ca43458ea70b8216e45a286d3007e00f40208aed218e332400c87ed169a071439b8a6714da000c4e48b211b7a124c7658b248e5717cc59c45b990ea200c2dc45e582260e941d583ad164a2c8458e868f1b4516ee78690608b73206440b88e6869321d4211833906921cec83042f78bca16ec17b8b250e5616e42e0803f007a1cd44e38a9f251a2ca43a08399073e0e8c5908b1d084626fa3a0c03d007e33cc5af8b4d1b7e2c8239ac5c1007e00ec0208d63197235ec6ce8735168a2cf43f687cd109e21241858775163a0e8c136472b85ee2c942e0803f007601042c885a1165a1d6439f8d63140232e4395850b1af6367439985e9098a2d1459e86c916621f3463292c30e422c8495b81f9073e09ac58e473f964a00fc01e89c7153e4a34594873f11e247bc5a6473f91060e7c1d181cd26122c846dd8b1c8e571d6401d80411402142c2f484c50b922cc217bc5e5165a17bc59c8b8311c61a242e080192c8e4e1417b94368deb17d459646dd875a0e8c58c8b83164916ee2dd8b388d4f17bc59c412784420f1c190877524020a0c13d8437275653eca248051024e256a21bc3c70eea08841908283240210dc67186e32722036c02846698dc63b722fbc5b90e65179659685c38bea2c622e0c91f1672246c5a485bb8bde2cb22dcc759165916d600d889911e618bc7ad88b50c161834162854302ce475a2d9cb3d0ea200ec3bc8b1d22220e9c754891b0db915ee37286e32715159e19795388aab2d1c4538c348a730a9c14f81550296149c036443b8a7210ec3e78915117e20043e786e70f5a245466a8d2c8a731f3c48a8cf7006a312445e8d050faa34b43ba8553151d10ee01a87cf122a305445f8035122a40b461284cf18a21b2c3e78cf717b210a46018dfb064e0fe42d288a70a7210ec1908a151782) (ReplayFast.packedGroup 6 0x2a946a38d890f8e25ea417c91d105e224a447c7d10b422d5448e82e9176e29446168bcf040e50344478f0f038a333425183d700e224324e0d3090fa2117422d847d1e1e2d722dec3d1179e2d3461582e9176e29446168a0f17ca2d643dc85bd088a27045a845bd941e2d34615891916ae2d6453581cb00721f4c174886f24321284185883b0b7a2d8625a8c2e96b30f445ab82e914a22d645b28b6108b60a946da4b65969a30ac48c8b571e1e200422e81c5185e128418585bc96c329441748b5707a22d645a68c2b12322d741858b510b7b0f445e782e9176e283c5f2839b064a2d346158b5514a230b410381c90d9608e4133899714b616f46e48c1b098a58525aed40d0b3e1684987801896b301ac18f829f258a4f1a507cb4d185624642a7488f8eda2004425454f90de0efc6b684590a9e4dba1e8cb5714a20ba444783d1141d223e5a68c2b10de24644474b57969a30ac4378b57226e2f3a5abcc3114a230b459f8c3505d22edc5a68c2b16aa4d7c52c8a652a9621bc8bf8c2f1dfa393c5f2822f077e14225aac2e9176e2944616875716a345fc61741c9aa9647c495e81c920212d36437891b204e57ac5ce413991e604e2174c2e92ade2e72174d5eb05d230aa5a4d2c111a12d163fd88d08e1f1b8c3728d070e1e55d40a785d100c2101a5a0c6e1162d11d62378f710b1a11d490281af0356499259fc87f07f12cf6454887525792cee19c914696731bd44c7823e81fb070c07e812c966f0e8464c4b359a5a3912598c28b050e0f2a596c08f011a13ec01182609653103417e93c8964b2074086920a9643574c6a64b1d8aba2c6688c8fd0962b0f4499d4b09940615da186c6dd06192c0e19d907495fb084c7594743866e1d0a57cc28d11c12bb627b904e94d313745344add8dc21eb2168c0672b420b446714ad792c21702568c87b0e8d25d607483b712e92b263ba83b526452b0eae293f69537349463a4a8f81d643f499b806c9513378c8e39283003129ee0d78e2294f31b040d092c694df2f2c49e8bf494d31f7c39142038406106c7944a01842609420abc2c1024705cc3d140299402008c0ac845d160600a434b81230382055a164cc5717ae0e7c5f6412388ba2c0c0ac86970c42194476f9431059200a404786271cb2109450080230366126c0ab81230b9d293e97a8ef08053117450081590a6200a495f92e9053e3b7a51dc081116128c662f8c4d27663152500c159140250c4aa8845d21d928065189551036206bc8cc8a01005128c6aa8808f24f206c48cc81592a65282e62e8e43189128060ac840721da14a444391fd00d927fe07886248c631f0c3e085768c27184c307886d0c6217024fed01317824de45f7418190ca370c1108d0729260604361429d853a01b24f2c865242e03a48be92d093c33af43d7435f86c20d7c14149db9ed63082498ca37155e2af4306860b1f8e24c24e7c72b0aed26fe01a8c168acf1b742bb4007800e159a00dc01b15a1269e00d91d6933b006c80c499b800e006c9f64993803638ba4c5c007003645c24c0c007003633a21e5c01b000e0f2a411c01b000e208a4bdc007221d25ae003801b13c9255600d8007192d2546003801b1415253600d8c7e9297001c00d95c283c3001c00d81e09293001c00d95a6928f001c00d91309263006caee492f8036001cad6492d80363eca452c01b000e2292495c01b29d524a600d9054809b001c026410b8036001c085441f8036107a492c01b1d55248e00392389243006c00390f891ef006c003930091cf006c00393ac91c3001c00d8fe891bb001c57c48b9800e006c8b3489b8036001c4ed488180364bca43bc007003649f2439c00700364052436c0071c21207e003801b2371206600d8b088fd3001c87a47e1800e42c23ecc01b000e42ca3eac00700362cfa3e7c01b000e411a3d1c01b14751e86003897a8f3b001c00d901e8f2f001c4964011800e00423bcc00712551d0600389248e7f001c00d90768e6b001c494472b800e248a37ec007003631ba37ac0070036255236ec01b000e2542353c007003624c22fbc0070036252a03fc007003601fa2f2c01b125d170e00d894c80bf006c02f45c1803625222dcc01b192915de00d8e348aab006c84844398036001c4a34379800e006c71643498036327217bc42325a90aeea9e8eef177503e607c8ef12a7a5502114c03517e10856a748c0283d3536c62a419398be300c6288c4917de1b2c80d40778aaa4d2203ac1c1020a04ba02bc45b081101069c985de807f41c4097403d8036001c4e9832d18ea3f1c2258601002e45842bb901f00fe02cc05889a914463cbc1f782b7220d00ee1f483ef02ce064a003c229169217045a682f700ae2d04596804103d22c840238b1d000e1b741148b4900ae2d0402082f703d22c840238b1d0b820e641d683a316322c940748337245e1d0c8008cd324c64c82003c22916922cb402b8b4100820bdc0f48b21008e2c743b285c1169a2a6452d800707320eb41d18b19164a0cdc917900103f2341c5358b3d245a2d12003c01b152e321454f8d631532352c52d822916922cb402b8b4100820bdc0f48b21008e2c743b287b90b822d3403b803f0076001c03a803d159209ac13681f905760c3c4d689af13c2261c1078215164a0de41bb885d065a392422b8c9511e22d9c0b98f6c842b)) (q (ReplayFast.packedGroup 6 0xd0c68483d11866349c6798a991a9604ac6318273169d34be6178efd1861318e2079321116616843dc940c825734bc1908f2d06320c7c1e88c331a2e34246938cf3152e247c1a186a30b3e168400c932100da07140958c63029611747674d2f86321ac460583d118664ed45a54d298f8a16e2693c3d1186634641908d25976e34763b28c0a9a331d4448f83d1186621442ad9321181609cc3b2805118fa2eda0abcc9102ad345e6df8c3498c72fe46428d2307a230cc631832d002d342e2078d4e80930124240ccd1183501261d98481173a4cec024448187a230cc68584809a1b0f446868c329a170ecc1e88c331a162d3a686c5f51815342e0e68f2d1d2d34266788b4719a2306c1cc83d1186633fc5ce83a5075a2f945db8d01866e09fc32d8a87123e415c35e8d0108fe341443e882a9a0b356c200436186c21732680c33704fe0c8424e964724ae0fd267fc1cd00e23a5c9908c791e5902663f6809880932e74074922f0092514a67ecf4507f533de365891312a933c65e78b4707a230cc1d58b9d073e2f941d485bf176d0d463808351116533a63588b8299c30c848b14cd989e230da615c0a1065e0dca5a3cc2b07a242821a1c343168d33563a98c2c99a30f4461985e918153336616868518990d161a28e7c99931184250471f878e1c7a659c8011099068e190849d1b76483c0d191c6994f47747704a818d9636741788b3894a318e454042299e16294411495cb16d1328626386fe84532f8c12f8228993b0cdc82c4c97a69e23bc7de4c9590ea3ef4650951c991730942d28a8a9503226451b8aaf150131fe67e886c868722a495e8fd7120e200c1a14c7d8b3e168448f8599264236ec0d181cb1b2656d2638c96701f531be1d690d0876f07341db842308b2247c24f4c63973a2fe41d2844b065a456c4c5471f8442576c8ff871f23ba136c02894bf1a52254a5c8c907063220a4b1d4b8d8bea30425c5c46708d2006423e8061284d1da64328768970b0c7c9254ae5864a2b925c0cd3119e92ab61e98fae950f0ecc2d0859f2c8e58fa488d47f1e49221e1909546907f2a5c6428d2315323a8c118803c8ee3126c41f849e8c3f247c3ba83211cce483a271cbbd11be2efa267c63f0f822dda12fc5b129922cfc8f1877111de097c5e590e71221097e1e886350b4a2cfc26788870102240c3b888ef115216c49ac84e31f461db4a3d8aad17022e147148325142a296451289b5150e097c30f44e39eee3b4c1e888ef0b62240c9ac90e71f62138c19291291c51138e2d285b1142a29642718ea5150d133e4438b3f10de44dc3b888ef21ce3fec59f8903171622a43b88b8d0b623ec4477935909c616c406183d10b4a1b2c2678b9917660e9c1038b911ac23a0a5c8c0c318c5133e36585b101860f442d284cf0bd62e441038dc914b22854631c323064e0c94088854f1c512e368bf8b3e97170f543b888ef1b612e2637586e901b6565a054c0a906e91dc6782877096fb061c3634b798386040c0994b758032167c34493b4937b008483846f786ae26d44de8a1512721bdc2e2461f840e2dd42d88b990c3e1d8c86085c519da467c3e387c50da203323b8c77122522cfa51ec4cf0ec63f223b8cb3f10de24748138f77147a3bb43b88bac947b2de41e888870b622cfc48188a926b228f45578b7d0b4a16c450d8e29064a3fea51ec887167e3ddc5bc83d10b4a22a42d8890326b2552c51e9181058a2e048bf8ffb0b62491c5c28e29064a286c50a8a1310c22af452c8cb9139245845438cab1f6234643ec8a5e970b16c42714b81967e16c44438b7da2fe3ec436584e296f316c4a488b3e910f1dcc4378cf9167d097e1038cb684bb097412f9461060a400a2a7c86f077e11642a78391071e109c9c9888702b6096a3bcc77912c52dd6017802b0b892a364808d5288eb240423a8a8c96e319cc69189eb11a635bc5ad860d032a25aa5b6d55f00312d9655c840896b30c343564b559a4627ac8ab4b3fab9646b244dc4190f9d0f1601a806285d31cd44d2408982aa101a031c0632c922db2031cb7100c6022419f8b6d16aa40e2044c06316da0f144378b711e5a041c26a8c6917060e4c951927e80c72d945b68bf100c62d6461395e3182e2cfc9ac8c4b18c221bc62980c305d216942f18c4116e22f0c0448bdb1232376a044c2390d960e6c044889a96e3305c5ac8c270bc631047db8b6d97162d665ac8b652b96018c5b4c73d163a46125accb59225231025b2d17f18822d66ae5944317510c362b4830c96af23743814b55967e23bc48c940296a313542c483930362364a031c77300c62ea443787732bf10bf617e959e969b079412d4b3f9206305c4808c4121ce4ffa19dc33b247d2cf67bb800881a7268c37e40cd819a034c4e74a2d8dba18c245dc7971175283e2348e8493830f24ab5490d89e63ce2447c85d06520cac381801127a9199e3338da4905f0ea41038a2d00a516f61308f99100e1eba2c7c19f034e04ca1fcc5590b910d0e95e8b3d06850f462c782e990fe0fe461a83d102222d3461581c92a960ba45db8a51185a21bc8bf9137225230bc5e78be5082a224a1e8c5bd084e4c245a68c2b123a103c1e88bcf16ae2cfc61a81c92a960ba45db8a51185a21bc4e0888f091e20bc88b8fe50eda30bc449831904b614245f248938d96081c192839b06a6) (ReplayFast.packedGroup 6 0xab45fc80031576335c2fa844519f62e7204dc3d11866026c61a8d510235025e190809688d318048ad80f50691046e2f48c1a8137046c618891f01321fb41e88c3300922f3c6848343033630bc4048767233a30dc0e288f101350b9e19280168337342448f809907a230cc0cd8cf3186e1a2c407887511d1066e36983431a1202643f683d1186601245e786a315322a7c54b80031972348c5fc93f90e5e13b466c88f11d263be40ce82ef1241046e48f80990fda0f446198049179e43ec40188011e1e30d461b92bd185e071468488f10eb2026e4418e93153219c400182e717f102660248bcf07a230cc08d8469186a066c04d861f176e11c461887cd0dc21204617875b01322a640018bf91e9e36d43d68ab905f2101caa88c6b0e4111c608d819b0136187c5db8469186a0f446198471090230bc3ad809908e21204617811b0336026c30f8bb708d230d41a1891f00922f3c1e88c3315322a7c54b80031972348c5fc851f186e23acb1d88d90d6e00e228fc75b274e1b4c47889131dfa468446f819d12d5120608d819b0136187c5db8469186a247c0248bcf07a230cc3b3919d1092212c34885a1063e30dc605806d11e21d942368bf902962d9486144718236066c04d861f176e0f446198d1d08e104ae46882eb025511c61e88c3308d230d408d891f0336026c68381cb09422e4461b88f110821ee41a18d0909023bc204dc19b08d230d41a1891f023601245e786a307a230cc616851f1816026454c8a5b00062fe42a08c3101021b347fb809b19222edc4788c1b064230dc250876911d658ec65a84710d6e1acc04588d88a8301245e78469186a046c616851f01322a640018bf9153e358c0cd8d09123e15046da868f054a0a7c2cf85a116ba0064036830b0642211c0a58bb726de101c103826717ca0bf4432823916c11a3e6da8f4f185a0f44424884f06160c845db877b040e099c373822f0f5a0be420388652aa212fc3a7454180922f3c08d8469186a147c60580991532352c1a183d11866066c0018bf90a7230dc478908114b6247c3518af30f7229ac45988b1039612841908bb7040e457c58081228a73247c47594bb2c75147e1e88c330ebe302a0cdc469186a046c0248bcf033616849848bf900062a6428f80999a120f446198cf30131147e605811b07a230cc3b28bb7091752c45a5419b881e247c24587b900c2066c6168dd11a0d066e08d83d11866066c5db94b1169d066e2348c350686342408d83d1186601245e78761040e433c557819b1165122e2078469186a0d0c684891f02360f446198849109e1d4424a83192c7630dc4788d4f090318a436344698236120448f851f08d2122c35b8841094111a628f891f122211a4462451f923e34b433085a10fc62bd44274481923e120469686610b421f8c3618495109d120648f8481091636944208f6e8917168448f9293166a211c25e4481923e244446290931b490be6152829f0a72006429192ad0a3d04ae3c987950db215042b78b090a35046e0248cf1088a01245e786a307a230cc08d8c3705f230d495e88f10256167cb2381d917ca2fe4783800313862aecb1a8017131504ae48f83d11866046c61b82f9186a23c495e812b088a01245e786a3281a21443dc875119e62a6454b8d4b1a4632148a78cd708b22f9419291611f0a262a234cdd11b490be66a8848083b3116c8df411b82561114232845f08d2119c9268bf90032046c485859f145621444888b1f1c61046e5f283d1186601245e78c350236270c8b78e3c82570be409581d908d201ca0ecc12b186e0be40248bcf07a230cc190859f108e21045db801918164a4c22e8765186a2fe4478846c825704ac17c86b08257122424586c48093247c1e88c331a2e01244788c3702562044407924d0032071436285a1106a4c848bd412b923e0f446198d17009223c461b868f08d2119c095924d03b20f446198d17009223c461b8467249a11a4095891f0ed222a4a068cd10d7a525c60d865f00c2334c1b1468f87a230cc68b8049033723c404cd0c7186d012648f8d0907a230cc0248c370d1e2f9404c8bb7033630bc3ad823911062a7c54b8cb9190a318c34588eb29aa1fb49fc8c3098c7111422f900f17f1066e48f8049186e20240cd812b18c60c6492681d92c75318e0248c37033604ac6608c311012247c68b83430d4634644288767181630b40abc6cd013504ae48f859f0b4200649908ea708ce0c64a874099809230dc04c8579185d02666058d1706860f4461986a30e4a1d640938c2d0d96026404dc3d1186634244418a9914b630b47248d4b15e630c40408a3b1c86055c91640998092206c61b4049923e345c1a18d0907a230cc0958be5150e026c6798a99152e352c691804906420264a06885118c61dbc6998c79185e11140e591a114d630c2024c12b00922f9204dc3d1186634941e88c330642346404d8c2f024e3352095cd171a120f44619812b157a35e46798cd1183634345db83c719fe2d3a697cc2d0ea630ba686c3d11a3a30ca095c91f1a2e0d0c09587ed11a231d42228bf9084634cc6978d0c9a670c841e3849c9a5f0f446928c329a4f053c2034d0d82561fb463a8bf908460f446198d1706862344222891f1a1233cc54f8cb901322edc6938d0d038a2e741e4849e81330f1c04c4d279e1e471c697412b9a2e)))) (q (q (q (ReplayFast.packedGroup 6 0xa4a6483bf00ca3084373886f100224643b691170e8a05e43a34065814a0f1412f89032a9600a448c8c1f176a1d5c1df888915de08a4a6481c923c62f34873809d18120c941cd88931736107420d804b022a3aa4032899501ee29943ec9258814b00a4a648049077e08a4437803500c6097c44c8aef183a26dc5da80a50306307c06d86cb179a0274192839b170e552ca628893083a106c4bd8a5b1a96362451c8a231b9204e42d6857700be1cac4fb894d0be2134a0c1c77310de380401a806304be00a44db87cd0dc21c6c38e886f259215ac1fb822482f30bf495787b6814b00a4a64803500c6097c61080a52a964df4a628c1d00922264400817910e254943dc93411575029640980a482f300a401a806304be30841df89b702f2023412c86e710de0fcca0e41798dce00d4031825f005226dca6483bf10de4014a0e84f7087e4c6c04892aa81b700d4031825f005226dca64833908463eb41c08ebd1ba6101417b80ef02f2057c97f80da80830bf474a8408805300a41fe83bf10de42b40c180410806053c2a7440396a6019c034886f0dda136c25d84b91fa2538c2ef85d92a0e039c99f9007020a16343504041830621bc856802907fa010403695ed080614b42a7d5511d365072296c86f0306010403695ed1f7e1bb426b852706722434a719261003204146be81a52ade3cb41eb8132880702ec7df86ed0a4e27a21fbc8672aa212eca54404190de0ff40c18425053e101420488672aa252a464784bf0081060e01483fd0f3e39742048a6b00ce4754045402987fa21bc801852d053e0a94014840310ce55441fb83130abe01b45a984b90bb21ac40c143138f5a31ac29395e083074c5c437856109ae31ac2a7806d123617340c1888b10760c4a2b0c5c91c1615842a987ac8a9f21bc26b8c6b00da246c8e5883b1115100e43783fd20060efc7df88690dce100c98c873c88070ff420184070a5a0a7c0c4806d0aba173c296886f07fa400c14f8403080e0624036855d10d21b9c7df962d01ba573a201c52d10de0ff48018fbf053e053c05d806d22fa21bc1fe90031f7e02ec2e64029854a0a7c014951b25d200642c28f2b13fe100c7df452d87fa400c437854f0a5a3efc05d840c8a5b14b443395512c561eda296c3fd23aa1a7c2964739a61236d22a7c5cd0a9e1a7e2b085530f65153e1fe85cd23aa14b69848a6b1b69130629991d10aa617421fec86f215a13040ec886f1f7e1bb429683fd100a1eda260c1d910de5514a0e87a729ca35f42c4886f298d11d66af8018877f0efcaad833f0a9e11d44378869112236c4a9385c90b9e2d4c974869f09821ce49188589164a41247128b8e8d3f11d42a7802926aa4c6c235952e8a9f153c1e243458dde0d122a7c54f168221bc1df8d6d0a12116419f869f10d21b8c05f8b288d3f07b47ae840d277a109c00f454f95ea11d419f836d10de3d0434f891b0a9d2c2619f8fbf215a043257ac3bf21992a3619f905888eb11d4aad833f10de0efc58b905915e911d6584846f151a11d2584c03500c62c24aa5825f184653244379129077e14249be822f1a1e43343a893d118412c2612f912929892c067cf806c95eb42b43768b2481ab03541ac4af38222300a521d54b18bd273e28c8515139d25e618e82dc91d30cdc1c98b6f241521d62dc922890e31bbc74840ad847e076c0078e3a815302b4054479d9aea0cb401e800b0f3921ae87e871128412106148803a905300444d548278dc64a523d5c32b0e691e5634886750df91da633b8c83119d1ad610382e48d4b21e43a2469195322a5c6a58d230872233a347c8790dce11140ec881509f23cfc3a2822f0ea23222331c5f71485187e177896a8b67114491e458388460ce41b48365078e089a2a0c6ef0dda1eac2c2858312f2374a245c8b918e9120643a89090902418440891e68903242443a8870839f0cdc1d9887d01c634f424d810f039d0e3e1d98337071d11ee85e916b07a30a9483043438d4a2d9a0cdc01711ed01260248b4682373f7c2e6409baaa242e204cc84b0d6a213202cc3bd067e31ea024c099123e0124413819b186a046c31486bd013219c402c8c371022493202cc0990092066c61a811b0c520d0c684891f0fda0f4461988f100b2026c749419b904e20a448f87e31b4a34b4331961e823f0c1c0d8858d0031046e04c80491052247c1e88c33023623c461b8811101e493400c886b00c245ea08dc3431a120264024882710521ee448f83d118663bc404d86c72b521b14030906c8137012404c83d11866072c0e28d07238e34ba024cc0b07a230cc024809b186a046c024811f09020f443bd809b186a247c4628b350b42214c24a9056823f0f44619848b0092026c61a891f033623142148b350642026418385410b66055c23d811f036211e22d9c049013630d448f847f033623122a0c049013630d448f80992c8e16340cd88c508fe055a240c099238e0714024809b186a066c238d0571669066e1e88c330237197408d4157923e360c59a409b87a230cc616875f01321fb43518d090686026c61b88f119e63a4c54f8a971972348c0cd8c2f1002055c618419b99ae0674478875f0d96027c4898920813702644048803185e066c6184049923e02643f683d1186601245e7809b0ea21d943ac8bb7185e0c8440485b3238e214c61b8c35038a) (ReplayFast.packedGroup 6 0xa451846f18052282a10ac0290429006e014801a832700a40c946ab80523fca34fc0292c2d1a7601490868d2b00a48de46858052254a316c02921a9185e01486948c2700a4a9f4585805224da2b0c029269d153e01490428a7300a49f8452d805251ba272c029299513060149418897700a49ec447b80524102019c029006511d60148e0888e700a45e0446f805230fa235c029160d117e0148c5687b700a41ed443f80522fba205c02918b910060148c1487af00a461243d580522f621e8c029174d0f160148c5086e300a4624434780521dea17cca5b15c50bce9db8bde84bf09f41e9805084533c342308d3d0011075643e810f1bc102d63058611032e02d20e4cbdb0c5e2f420bcc087080252142e7416b84763d4c79185750ffd0576014816a828b039c80540c3828a183a05dc04b05c502260148fba804f3b4cabe8a9914e21e4c5df8c47198a2f5a009c01319621a14a07401380264af4401802680ef13146bf4065aaa20222013c013257a01dc0618065004e1bb41e887ae804f009c061801300ee4af4aa8917720c1009e01480c30026012444c8065004e317403b92bd02221bb405d869d20c21a2c15287b3098250ca088c7af05f21eb2061c013257a01dc061886308be23b2061c013257a39e400980650f5a01dc3d782a5257a11cc9ee8018814b036406240658f9a004c03b92bd00ca23bc64a40658fa2004c02488990f7201dc95e885500ca0db419f846f22d60294031921a814b00a462e955d240611ea032c0290026012444c8c5d00ee4af403283711e3a235a032c0290026012444c8bf11896317495d877d10b2314c052806504c60e8c11c957d1e464ecc54b857505e61ffc6428a8306ee066403f40658026012444c8a6b00ee019495e40a58052004c024889918ba314c5f88a6b00ee4af442c93b700cb2f0c484845f084e0c8429c94ef1969009e0098077257a117c801401d920e1b0a009c6852686004c00e955101e20a9c37780270f6e3cdc29781d8804f1a149a1801302b23c3a00ec6852686004c0ac81530a62007430e8f0f0dda52f4656401d8d0a4d0c00981530c2e29ac01340138d0a4d0c00985311a6a029431288951486075469a85310039004e34293432aa2004c1a384070816376414f8cbb08ea06c40d68627227a0312009c0c30d0a4d0c032889500521a1498480130a524fc466f864b13fd0196061868526861094984852919be01944ff40db8ebe305a061c68526865544061852f0f52076420640c38c4e1a149a19551023e10341529666814b1a149a185311a6a1894032801d803a52f2032c02918ba4b849749432803b1634376829f29520b6c204913f060e0072031c2a508d6344a01ac811003100a64378eeb1e1600a4061886f1236409c8c28db11d1e3c043898b1d039100a603280352ab20f5ca8980650d4600d4437955907ae34ac9358063014a2f3461080290222036c80294c51679036e60f80290222105421f8081116e2abc7bb89c51d4a2ed201acf0100ca1a8c06d954b009200a4088886f045200d4b008e1f00c64c147bb9288806b00a403286a301b6552c1148049022221bcae7873d1a9a2c842ae940909c2221401a8063260a23cc94440db9ad22234ae7873d16f62c72032c0a510fe019460e80db148605e4446822881b7572c7808029022208a4225815d17a2097c4378b9f2b9e1cf41ce8d4d0b8e03cc06d8375110a270c4e380031972018c98b910280cb029403283d51841019648e886f07aa58947bb90e7195602945cd802902220f145e68003132e105419389032a962474024825f087e21bcb128f7713b6307c5da86f9013a012c1d38893136a09ac5528229142a08cc4fc8c7f00c90f5648e886f1b62409c74791290392573c32d8b1d09b6139212fc3d51812097c4df43d587aa223448282291b1e05e21ead54b1e0a246c0148111179612ec6068db107aa26fc479800c897700a4088886f078a44a48f1891d225e08a493d8bcb1b622e64225800307aa270c5d98b3722fe304221fc029022221fc45388a100921a1452144038d0a01221fec35d2a510fde309862d0c1d0fce9e68a7b27810efe3c98b310f210e064338b8884ef19d435541c98b9a172492a873c82f30db45bd890102f1060e025907e81ef079caca40d381a60a3a014c0291236060a014c1c9005203dc01a80630102097c78583bf04ee552c7bb8ed323e208a4a6481f118362bbc6118c21176a307c762875714be307453391e3125e2f320e4c03500c6097c7bb80f71e1607246108bb5183e1d5c01a806304ee552c12f8f771e1600a41df82290392308c6108bb5298a3bf48f18a671c562f320e4c8ef030703dc78583bf02f3439c5b440f781ee05e405289b682f303dca648f0b00520efcb13803504ee018caa58b3f298a4df46118c21176a3024444875d27a1045683893a881ef21bc07b80230dc6136c08a8b150de21dcc845411581ee136c2e78b530dc621bc703926081ef21bc70080f72aa200a408a94e50b9a05e403381891e4d05e608a94e502f2173caa8886f14aa21bcae88cf92b2105e608a907129ca17342e795511e160efc43787131e06564c2438e8e822b3c2c43795cc81ef3c2c07b80bb017e57ea07bc86f1c01036eaf68b190b9d029612f83c480cb26c41714029814a589c1e2825f005226dc05283c504be)) (q (ReplayFast.packedGroup 6 0x1db40aac08d02aa03dc204476da38e1db49a5429baaa21d9c36f8a7b05d6349a144cd5109762d1c1b8858508de117c0148bb7078a102c3e087c30f720a6c239828908010a6e1e286d307ba16c444e846b0f72049c3ba83d51782554414d82eb014e03c44f78abd157623fc50d49ef913a233c8d08671088a18842038651261123fe36987c10f8622746a58a71129a18c42f289a10b5e12cc25888fe85d71b9478a429b87aa1f043e185b108d61ee45338d4b2306253414d86310016003c4f642898da6102c44e875d05d632e450985b108d60a6c005800f05110a6e44e8cb9157e233c33b8b5b2342299c53886d307ba0a6c06984b30f350bae3698e4f14be08bc21f8459067e21f4564924885371b4c1ee889d08d6299c65c8d4b14e22afc46791a116b619c433b80d30f3638ec2868a0d0c3a017c14d894d07a9034e17580d285131b4c44e85af105227bc5048233202e4f4453386770cea29c414486fc976f0f1436984bb081622742378433157a2aec73f9183147216b45db847308021d7452f8b9d087d2ede1e284331576352c1b8846b0f72049c3ba83d5129a18c439581d1176e2f04aa88bcf080217c49d483d10e36037426e85cd2bfe03125e7d07107a217c42004bc18dc6136c38d4bb780d6019c10f8a7b0802209c9d490710be20f42564c77b072d21ae3ba82211b8221ac391465995e608541938ac907a9195e32c8656974f03c420645858b0a05725ced197011116160448b4706e216145798215064e0ef499d83d48b0b0224191951707aa0c9421f83bd08b2161214dc6510caa01b4111837f05360fc4413808696f71d443b38b7a97230ecc56494a10cd33444735887d0cd2282a5c7c3b320024d145614b898a1a1872165c4590ca2195498490ff00da1014165829b104e03c239dc459080a142439d849d1eba50b232bc65700d92e1e835840096f73bf41e24b6f8eaa10025b4c91528752d3e48a8429169e4cbc462880b2c992d9634b869300312d863669280917f22fc45e86571a592d3e48a87c8968f25e45a34b4b874e0f425a3c6f30c2635441eb4b3d913a1fd43c18b3d1cea0fb41f4813f0f9d2be644e88d525022aec2d589d307d62be41f44b418c3a35240244b3f90da170259ec89d0fea1fdc3c0860f028204fc2b34a8b9442274c846813f1ed125e623785e30801241e483963a863b1b4c3f88d1a855f1dd418e821910960abc10f8978855f0c0415749cf9442228cade8a8b0662273c05a4b3198d62432594c6ed09852c965e88ecd07a9242e8e094b10e250c56389890b08ce0c541cc914123812c861a583ab1122000c5d44b1f8b4a44b48c049f787a612940c2812e912b0c9ca6e43818dbe0e02071cd650606038a0f0c85d03c10c4e376831291272254449439b8736351a000c329000102d642f80b483471dbc0d149b78dda4b7a4cdc539280507ce03381f2822321c408842998dd20a62218c879086124de43389f68d4321e44db466b90f224da2fdc5fb0cd519b62fd86a08c4b17ec336401f8bf6007a0afc5fb02bd14de2fd85368a6717ec29941618bf60582024c6250091187630e80488c43188402440f181e201220a8c151009114ae29580488ca3194402446558caa012232cc659009105360a6804882a7054c024415982b20122292c5250091195e32b80488d2f1a5c02446878d0e0122341c68300911a0634080488c9f193c024464d8c9a0122325c64b0091192632480488a5f14bc02446938d260122290c521009114c629880488a5314a4024494d9152004c7c5492f9152004c45a48a58056266a0fbc55903ed225e19388a490b3225c49743bf91460efa000c001129902d642c80b485cf0e7c17341a3878e068a42ac8552139260644a898090474764411489991324362085c1390215226e20b889a963b0f1c680470f90ce1c3a1cac3270729239648f88e49633226486d4b17877a505a58ac3e1081507ce0c481f2960f47141ea4af5aaba102a571c8131c812a2643c8f5e94f71dd4ac74a318eca31ba4f2c3c913c9282e43e8b24819b00ac06649ff90f62a224fec81d2b3527e648b8ef6928f00bc4a349f78dbe565a495c02d125527a6358944a8683118494241d58682075202cd64700b126fe1e48cfe921b1bb448649b78dd24dc2249c90909250bde19c82f6932b242c8bd497b87664ca24a9c6df23f524de3738f3e923b228c9d7491b878e4e3248cc6e723d5241637394fc87830f0408f4903858644ca480c6e5238523ee43c948088ef23ec23b48ed9b4a334a34ec4810d39235e36f8d1e914f561423748a1aafe0dc2448cfd915e514462888400911b52bc1b8403180620f5a30ac61508bd222e9768af29113515452148859ab2117a43fd4a715e521be8fa840a90273fbc52148039df60dc23eccff908e51ea625c93c2806f00dc239479fa38e1e7a08fc107023d188e31180488f4f348c6a0411f90fa093c993838d10ce207427b9371023e1782313c62700910e4e0838b8318d21ac4125937f07260bfc1838867103a12fc3db479f8ede366c4338f30872721f408383c107251aa6433887d0dd6095c37486a88ef71b8c372810c8ee72284469476d863221323a3c81d0d5304341cb40a5a0e20292352c6e70d4900167e38005157500a601486a88e8b00a464b473d8052322a164c02905911c4e01489fc8df3) (ReplayFast.packedGroup 6 0x1fdc33d86dc82f70f0c309805502aa1ee40bd8767233a1a1c43c92690d0905ee0bd8af3087e290c225845f0786102c3e087c30c260854988805507ae055435183c500521b4ca4f9183250228545098861115a22ac5338a2513b23cbc1f481970f120a3414589210ae61cdc72a823908e6049c20083d50a0a171425b80cc83034c842d093b482f7055402a83d70d02216c579843f1486112c1e1840b0c260854988845f08d61ee40bd818110c621e41e2802905ae1874310850d026e153c16381630c621f8414683ef14ee1e6a163d271058d153e2d08551276a1c6c1e887510eea11cc1d0876c858f0b1c2ed42d78896192c327806d14f60c7c23982d719322cdc1cc916307a10b5e4e189c7000632e41ea8b7b2a6d060634081810c4e188432582c70bb10606340891f29ce072c32786c082f71a04579844b123e4c4422f840f0d1604dc0bd927107d6275473f85dd0d02218c16b85a10c964ee40c0861d28f211cc5bd871a85af01b453d82d70a9d1a2e3408af30816117c31386210c96062499082c708860f5416b800314ce17644318a7b0a9f338c25fcb7b08e5122e1ce83d0858f12fc16343c382aa247c10a8af3262201541eb843f08be1ee42a783710d5622fc3dc848b0b4a0f0a245c44b148623f465243c394362af443089d90f7e1ef445486a308d61ee41e183ef07d2059c0a0840f0aee16e456388f9194a122c52143c391521a8c5d3878314364a0455e867b0cf20f0a2a7ca9502a90f0e3c1828b18ea1b7456288f8824b169485d8a1b0db61e1c3c288e126f501be4ea8abd07d60fa40a0813f0f060a2c2bb88d50cf21b7202acbb702aa0154034806b268d01563dc8bb700aa05540378125104e1c8439186e5121e53949d4412585ae4e1cb17406f9daa0f1448f843f00de0f442bd89bf110e1c841ea84730e26038619281f9039a17242e792c3018e4f141ab8445136a321464c406f9daa0f1422f81130b9e2d4c0638a8f012a0f5469d93a9064a0e7452187210e3629ec0fc875108e60d5c6778efc80ab2edc26e8155123e1ee4037805514860494515899501c2006438b88111095049648f831f06324b0c036924d01fb072c36040e1923e28ac4ca85610032049425088eb0d6e236202ac4dd00aa03f41e2801309b6247c200843f08be231c01483c307da11cc3ae82391dfa29b465c89c9157e0384385868b0e2201b416e86d90b8e153c1ea8713064a32643bfc445094212740e683da8db3247c36c81c5039a0f441d08ea315e60a5c5ae8019105a0fd435e47118396197c36cc4a10d821114719468b923e0c7c42392c31ba23fb2070c4dd09b61c74372868b063e4b0c070806c8d17247c4259661060e0c0425082dd28450fb648f88870eea0c8457080512cc20c1413e43c3918e137448f87170e220f0c1908ae114f659841838f6e87871c4438b81f9118e0f1426e84db123e10fc22f84730eba08e477e8a6d133e0f0c4259661060e128424e81cb039a547c1ed43c386160c7c133806d07320f0c38940fd89ba136c48f86df0ece46740e283ed0cbe4b0c2e38a7b2a3e0c7c10c8f2d094a03f41ed43eda33a071448f96570d8101be22f8155176e137402a840b0f821f0c009843f08d61ee4207930926422bcc10a83d500062aec345806f10b61b4c36c86db0efe1e1c3c283c511c218641f68a4313ae31d450f88ab0c211a2e26e805508164c841ea930915e6000c55d891f08be100c3248a430b9a4e1c86183c522da19c430d911d0b3e412c72c862280df1ee40378a430d1618643c78ee28c331d9c30c478f9b5e203c3c7406f89ba0154205932107aa4c2457980031576299c4e18215081e247c200843f08d61ee459e867100de03cc2ee85db10f213a41e28daf2562162c570847280df0f5448f843f251a180411783990e260e743ba832100de0f4259ec44b0f821f0c57c8fc711562cf25dbc1550f723de430947778eea0c843bb871a945b04fc0a08a2c82ab05545d3c48114852e4663494b917052d1e20085e307ad05560aa815c9593554400c948d272e2e9a549ca93153a1a5c4ff476baaa2349a12fc32104be3b6a329c3710ed61b7c20589150ca51d263b586df101a093418b8749109a1ea438d4a098eea0baa47fc77510a65984425830706021024202815310ce387453d45858d4e006c50694b485131dec43441e788e60f1421f845f23422af473f89ef1df905564638585168e0dc422f87b91aa2102c25d87c30f82055457981e7078a00a447f82890ea21dd423984e5296e2c6c21f48ff878a12ec20588ff024e0f540018abb234231d4222843f0ef648aa47fc4bb118e11cc27288ff13fb10fca5b89ef8eba100247fc86717222e3a144cbc1118e0f1425d840b08de1c6c20084dd051211cc272875d23ba547c80083990eda0ecc21f476d88963c5a144c3c5113a11ac0938a7b07aa058c00185b9157646845ad87d483cf2bcc25d840b0dbe2b643b38bc103ce0e241908a7b05d60f54aba800315761d9c17586df10f2378c8f69089003221344fe87ed18ea10fa0f3d0c315e6231c0f3821b09c9079e57988c70ece2f040f387670dbe21e45e0913b21e213920f3c81d217105565a383710f720a2436f8ad90ece430c9848bc110f2378c0ec90890536079c3b6815513fd079e86187670432079ca46806d029610223b6c8792276))) (q (q (ReplayFast.packedGroup 6 0x11c200fc155152a055402a801f0106118418c8d73123e1ee443e8685035e1abc0d38098835f015413285c9103a295204cc6b310fa118496193c5104e332c3a340838d62055200fc155123e015422f87b901060f140d79647003e1fb43f7809914860c64483401f80aa1ee40aa891f035e591c22f840b01060f1436987c10f86004c338846b0d1a006418c8d7310a6212c1e88a870d5e1adc408840107aa007c9d193a10942290c57984730732103c001875d14ce2aec9fc8e55063a2354275844f0f9e1a042aa80cf0b5a22520d7c59f0b1a2122041c91f0dbe467443d83d9038a06bc69e8a330106190c38e4083849e46d200fc155123e01543dc833f08b2007c04182d726de10140a981d300da0c7c14b8b5d003216341fa41d388b20cfc041840505ae247c2d080bf00321a0c35e408388b20cfc48f93090b4221f4041840d02b21a04092861d034e148400c4097923e025a00fc7b900aa055400f887d2612168448f8125034e1ac435e41a786320c144274125a6121424248905681ef1d9c8ce4083a612168448f8083017f0c64180884e8107109415586b103da1b0c2488508803f055402a87b908b20cfc48f936f080a007c18f831905563d7443e873b072e12640d380190d62345200fc459123e12840e581c5003e21f422c891f093a12840e281cb010602fca0685a100da0a5c18483830d6e177205fc091067e488c18083970812057c05f4083923e2d7400c8581146901560aa87b9087e015409280f70806290c25b8a9508160f0c0e98423010612f42b18368897b192c327963d05d10da61e880830a9e46741b443f58b0e18721b4cf4908e60f1411c845f08021d749fc8a6d133e13c418583f481073d2423984230672100c521845f0ea21d9c25f83c5080229b411c899f010612f4034806b0ac60f4402583a104d607e41b480ef140a43da2b1c423123e07341e481e703b2127a278c04b074209b225ec7670106247c1fa831f063201b42a781cb03ce00621fac42304e61a12041c4230672247c201864b0c9e01b418f822304e651cc04180ef24122d74999882107ea189a0e9c155024a03dc25b8a950816247c2018a43078610fc22f87b907aa0c9434581d30c96193c984806d063e0ba43a887670eea0f1423982390efe32fa174c91f1f52214c0ec84bc83a710fc1ea80f70806290c0aa8125096e2a5420583c308be1f0c44e83dd00aa0f5c23587b903a613c41e88a41137632e453a854f097e46741e286d30ac61a0431082e919ce57f46bd44bf8eea12fa2a7c91f0d0e4a2a278c91f039a079c27881cd123e0c6482b8a4683cf167c34186c283a703dc2018a43087e074c2298451088a0f540aa8125096e2a54205891f00aa117c23587b9081e107431886dd0aca079c0e6803909e3006416bc1590d0e18820f3c91f03ce006416b81c507b6127a0f3c403063212741ed874911fd074e3dc8155024a12dc07b8a9508161a2c21f83d5064a100c52183c308be1f0c44e805507ae11ac2a7864d081e22b420e8ef91d1618c455e8e871cfe42ec1ba80f303ce0f4465b80f503a61caa0f3c91f0806290c21f845f039a221c23981e716f646740ac868709e11a2e1ea891f087e1c4c1ce877506420f447d481d929611936192891f152a102c3e187b90a9e29041e88619839a15ce34086c08a9f100c521889d07ba11ac4dd89b514ea348c64288d506e60dd433880f305d2285436983c50ece46740ac81c509e311740d942e990b616a42d3861d0a1a1e6c87281db05d112de07b812502aa1ee4309864d16d10b1e16f828e81ef049407b840b23de05520bdc039003103de02a83d70b4a04941ee843f02aa117c23587b901021f0c31a817b14860b1c23980f70c6225b425b854f038a4674278454f88be10fc02a812507ba0f5c2d280810f8618d40bd8a43058e11cc07b846b0c6225b425b81550f72153c30c83d1233a22a4b2b85728c330f5c2f5c5eb080115ce22e808d123e4ed42d086c103e618922a8c4510db9153e22f843f07ba169431a8a4308e611ac278c3c50472273c53389ef1c9d12de235876716f60f144e78a6681ef05ec52183c302aa247c163847300aa0f5c22f88a90b4a228c092843f0f72058c07b83c50da612dc03685a109e2153c3a88d4308020c941ea85eb08460f4401c86b12769153e2d0891f10a6212418c8cc70032163420093b50bd60f4225bc16300d60c7c31284b709e3073434244b7923e291c925966116ba006441683f50d8503de0b18155123e020409287b90ece46740e280f7170a01b207bc15501021ee40928767233a11740e2808d123e430c76a80f709b257dcaa881ab08190f0e0aa891f0102117c23587b90fda00a43b3919d109621240c6831f0b4222e403681630c610b1e040877500aa04940aa87b9058e1b7c3a48de300320b5e3ba891f064207146d4924a858f02043ba817b024a05543dc891f064236a4b30930900720fb40e5958c82f704942788154824b01541eb843f02aa117c23587b926222bcc10a83c30c26102c09284030c3216941e286d3142a28744da8a1f02f60b1c190812714560f542b091df29620f42163c3d70806169423989ef1a8505ee3f887f30f0228b4909412588be0f0c20587c10f860854579931100aa0f5c21f846b1486112c0bd8635024a2af403788ad083231d47e38d750c62) (ReplayFast.packedGroup 6 0x2f2468381c7084e1dc20cbc713003a03541cf8481260e47041cc848117ba1ee419087dd17b623c466b8a45157618f46a58bd11166103c8b140d5806a1bcc00e871307320f54192839d07a2158444483210fba341c3ef87cd0026102c0e382b90592035447784bb110e01840cb87dd0816158444483990e261bcc01a83d5003a0c941ce8d070fbe1f34009832107a2071c15c82c901aa23bc67d81d915e6000c55d877511aa1fb401486df24a233ec6c981ad0362434a0cbc671107903560b183d108d61ee413182db03b22bcc0018415127a4a1cb088abb1ace2abc0cb8287051a0a2c77c8d7513721b7437e878d12ba261450d820d0fd202dc06a42db838e0c843dc849b0946103c21388251eda359c5798aa90ce2584469182db050a3be400c9145005116360a686208ac31f7401a85610e260e6419087df1212562216dc1c11d7e041416d92fd0365162e18d82db2a8d14f63d086ac88cf019ca81443d887a2ab201ac7b9003a1c4c1cc83210eea1f7468387df0f9a120401a846707aa11bc1ce88e507a1119e3898321003a0e648e0839f11ca2f4201ac88905921c4c3ba8321003a0f6435184bb07320f54205839d07a2071c01a82b90d2612dc1e2802923421b4c5228abb214618a4001850d0c46054c57942b9888a112c24d930915e500d676284b7005100763898399087e4704288801d06421dd415c8bf31212283c01a87dd0fbe562423380190a7a23945f3403592120c849078fa90069161e29787ac896f1b7c6f142b9887e0f6421f858717e223c4389801d0eea0c845e391c107322f9c15c81cd123e458c04b8445261212dc5ef8003157654443b94587918e1c4c1908511087e2f1c8e083990a7a2f9c15c81cd02ae458a2b1c06d02a61882214c1d3081b14bc341861c862b10942139346803b0074288843f23821c4c1cc832122c652ca08ec5290c39007621f888d178e4704389840f023a0c843b78beb0d96158c5f382b9039a247c222801d1112055c0098bf111e20c5431481f7116a2d8c9848aa90ff649ec5ef8d2313a228543b983eb032e18244c54315923e07345e383150ce24c2a18ac43f11e2111446984991576116c2064157923e34b421e84291b4a58242d0948f26d2581c0ab401da382073418a924d102e167c5c5801c8b03178c01843d98bde144208ec511087e4704389811d07b234b42d094b2823b1c4c190843f178e47041cc801317e2158c5f382b9039a247c08e8445102e07644448bdf11e212dc0018abb2a22234a2b1c5110a7b17bc21f44bd811a024443c92b2896f103c21f862913f201845f8884b11e2501a24cc6b10d8106460c887a088e304140e092a30b1e1a5c0d944659cde26f2206c00317bd0fd60e091c687b3245419091e10fc636946968aac8787054c02443a986960ea401b4391811209945c84383810e51a44808295268d0da643e94d92ac60e42199c68910fa17342e482651b5e332ca6343178eea0c5c425430581e21882180c7a91da907b64718098831300648e3838482ab47bc579404d8666013204cc6df0ece27fa02ac4fb1b5e209c2e7822324c1007e02a81550f72007c0c483d703da19749618613063e02646b9830101ef197c32d8ac310fa177484f88e3012a03dc29e430182aa06241eb81ed2586015400f891f0f72167c85482ab8b16427a04cc18907ae05540f6865d0c26100402a865f0cb62b0c1ea845f08161f04961831f05621924451891f08d61ee4222846508b2591c5218af301323ea41e18003082a0c9c1e287510eea299c03786d315f211cc3979017274e286c33d85ad129507b60aa818907ae1ee47bc815503da071448f818907ae007c02a87b90c2603dc43e85d90d7a09942cf84fa83db007c0aa891f0d81062600f8155123e06243608155039a17ac1e84189831205540f682ab123e2aaa155c15503da3c9418f80550312007c48f84a11f1a591a127c91f10a63ea435d81ae83db06242d8801f02aa247c02a87b90c2607b404c8767233a591c0e283fb093e0ecc0e28767123e043c54e8a331c1a190c39141ed8c2606240aa891f00aa1ee458981ed049e214cb3086bb1991093e2d88321060107b62d8836883a7192c327806c8313007c0aa805503a65824309818903da16c418041ed97060eec3ba809700a23e9403641d380aa21f42d8801f02aa247c3dc81d3070607b436f89ff08c607140878c670d8634f45198a9d0b42190c58641ed8706007c0aa891f00aa1ee4589824f03da2e0c1dd832100a255c4b30424f88c211f4b3041ed8706015443e8155123e1ee40f688491096167c18c848f292a00620f6c7b902aa01542d881d305560d2c2398b13148600a422f889d078a0e0c43e840f123e331c1278319060a35cc6d4812507a22cd457980d1074e1004205832706aa1d7400189b503da2aec4e8869f190d093e00f8155049e00621c1c1d30b62055402a83698eea0c0679691050d0907b62398327142226ec53a8cb908be0f14369840103da16942d485a709020c749d38a4300521612155c87d123e0f541d98a871dce0e3c0d38b4c849f247c6e641ed81a20e9c44a41d3803e055448f861315a634b204cc1550b3e247c3dc880b122221243b38612803f055448f80550f72007c3098099123e231479286b30d5e244418f858d035f591c25040999a5a198445e408393f2)) (q (ReplayFast.packedGroup 6 0x8ec4ab4317827231b472442c98ce63b1446782c915790b1e19082c710990b2673f86cb0eaa1f1450d8f53167d00fe3ba803e838310ec29c846f08161fb47878805035a07040828af303b2126c20782c90366056431786730d290b2629c846f081619c434b862f0d290b1e21d840b06420f5439382c700d201ac2ce831715e606b43f682c8862f0c840ec82c91e1e20c474242c98f663f8c7cc86e12b1609ea163c72729c220c43d98f9904f62b74049415786421dbc43c818b2046493c2be8cb28063222406a803506a21c4c1cc801f02ae062c2378031169e102c16382c90fda471c4068ec5020a11745b2858685930e643898351006a055c0c580d508de1dbc2008321109a0b242d185590aae17242c042db8dd63bd2164c4f907b10b1e0c588790ede0c840e091c70f92213447d8497091a5544163857f291a19b40788406858f1dbc21e403187321c4c1a8803502ae062c06a801f1112007457982c70f920fd401842c7889611bc3b7832107aa23bc48a840b035a105494393051ace1fb409b8671109a542c8d186230ab215f2018c01d11120354579844b07321c4c1a8803502ae062c237876f0592227419083d5064a1f2442994e119f612943f691c70e4e155c9dc8559036206a42e488a90c4600c432986730b4a2d820c5c76f064252c494e88e5238e0e1c34690d282af2224164889d01aa007c00e83d5064a0d441e280290da6062c5798157115206b4001841511de12ec4798abb039a45b433886c10c5222dc3038ab1155229d44e887910f261a7c145c56f051624820abc0d5006a0d44389840b058e073418d815729610b1e06a840b122a2bcc3898321006a0d441cc82db094a12740e082c685b70354237840b122a0b241e288890052007c00e846b006a103c45f844b0da62274339916d1576274c5388a8b1e5e05041df42c7922a11fca478479118a59349b4418b81aa1c4c190839903163374205418b91121c4c190803506a222a40c588ef09760734a5881d908b656a45ae418b9112035401483c5003e0b2420083d5006a0074389818b06e21dd4163868b08dd0b1e0c5837107ba1b4c44e832508d63b1418b8abd1576286c6a58a711fb625342678b6724b61e4c2f285c305b6437c4d482c716c90c5e762889d11a2237c1b7867105b62d9c6a58a6727f214046bd42db8c5218f416d83d683171b4c44e87550316299c55d831727f106b6001928e83570e7c29492b9009218740d581ac8c633d4c30986d50e69184e7a987310e5e08f44a545eba3620d0a2c7c6b12baa21e4834458782b206ca2b0d1b10dce21c43d6852f0a6214a40ec80190a234c24032448baaa2535a01fcbc105d6037401f43d98afe468a1cfc6e7102a161a1cec76f1f510c6e48b9547118a0c6c79240d58e260354207839906a20c848b18940862f0dbc46842cd9fca0ae443186ed20d10ae63d693250a5201b206ac9410e2600d415c87ed253a00741cf85110bde2f4406a835105721c4c00e839f09022f743b792a106420c5c3f6803507320734a06916300e2167c332806d059a1ecc77485c90c9214cc3768ca286871ac494b43178e261dd401a871305721fb4190884b123e250216dcbc105d60c1215cc0d51aa21c4c00e839f09022f745ed88f1002600d41a8839906422504485891f039a458c222807126122d8c66b8629157619942e486c11a96110c35888b3059a0c1c18b80811dd21eca06ac0310bd2144201ac351003a1c4c01a8511073e03545e8891f0b16119c16d40d587b200d6240848b08de10042c0871306a2100c2458539111211bc20583d500260e6401a83210f7200741a187d114d6071c07382b9073a359c469840f082a2aec57993410caa03521cec6710ce619549b0861c86871c4c1a88403091614e4444846f073a102c1cc8035064210041ea846b002622343dc801d05921aac2b08a59193627146918ab113020d0c46745619f921c143a8875503f20f1413d81010492093427b934b097b037403a448b873a1c4c1a8801d07aa0c941cc8035111a247c2c58467006207ae190916300c2247c2c594b1039a100420180130f72415c41e86c70fd64c240d8859f1072206c23c8d9304f64b940f584bd0d020f142d286cb0eaa425a233c1cd00e254121cec3990e260d4401a8321098a185c1ce891f039a458c2c5807100c24144036443d90f204048e485dc85331dbc43c82991bc64aca201c3211b4a245421e439d806a0e6438983210c2e13141ce840311de14e43a2855f2b11100e1a884c5006a0e6438983210c2e0e74205801308de1ee400e840309021f445358889038e039c15c85d30c52195445886730f15100e26280350802185c28284fd073a110423384030abe17ec2e4446786a20e7420580350d560b241ea888d0f721c4c1cc8889113a062c5338abb1caa0f143b78879053204046f191ed09ee472400c85dd00ea19c406e88cf049234da1cec6670b910d4600e91c109160f520d6c019261a24120cbc20112a1062e52d8d4b06a103560a98dd9031603642988048806b1f340cb8713003a03541cf848117ba470401a8399254214440d682db8bd200c20d6cd0701ce071c097866516a61dc438c81ad1b263b6a0cbc511032e00c400e80d5073e470468385ef08ce2f42143c6550b99065e3e6819701aa00741cf848117ba0e648e084450896) (q (ReplayFast.packedGroup 6 0x33145d9876f078204045f091c9064a03543c3c6810bb9195e00e8499075117b604194988a9f109c3c34499923e0c841dd87890f3d100e0ac854f21da074a1fcc3210ede3882009c0130107100c54a84031b7e354420190210105055616984a081070fe41b886ab0cae0f5c1ea845f0b4a020c239840302aa081c4a28a59170d0fe632b80830f6a12641fc8481178912663da848118990fe63da87dd07f212642408c5a89330c9404183a911461e6c23bc48118510fe604187dd0752100c24c847707f22fb224ccc2916262f8a23bc8a3080617b423b91ef093111de5ca847717551f762408bdc8f6b020c64987b52a811f260ec8019038a127a3dac40323de1ed4442836d24f6100c34281cd02261d8400e889f01061b34aa782070f362bbc5fb8f2d18121f043e1899713863a8c300823101e631fc09689b1018e35dc4dd8c9b005a1c0c28382e28f87081c3668a5b1b1200b43818d0306ae13342098ad706691f065118a15138626d4300924506ad1ed60418c932a82100c8f788850d0a227c04184990752553a24cc403039a245caa787b517c60ef49d089f909311ed63cd85e9064e2fd23d5c0f5103d1ea60ff826686f30de422f47a191ea19d43fa8e928f37169410387610d9a39ea1bcc3c500521b4c1bc478d8f1a2f723c7c5c3009626cc17144039aa20df4201478d979223d4004478b90fa24d45c18c69020e0ef45a8440388de35445a340839aa2020c1be815d0107020c6a886848107073420183d301051d363a68bd68f13071423184a28caf245445f87e51b4a195c6fb478783b212823c2c1531dbd1e0e1e48f508f034824505477fac8e0da23b6c6f510da2482071c0e3169a35923a6c3ab17491d260c6896a8e8f2d941ec462b8b4a18ac5aa4745a3e63e5239bc6290c410f661ec862102b20062398c61d0c424734a2d4723a39a187238ec86907e713dc1f9471b966600da01ecea31176180407a803c8e3353fc1d58bab039a4e8c6744713a63e1e4a377c74112ca1bf407d8ae48dcb08ec14989588db73ae438045978dc24922102cc810b2d00be1c5874921ad00b636687bf040a1c02015c02f005600b490a8ade8db33624aaa8a228d6f2ffc3ac8bf48d1717a45e5467f95d22f8a333c681170514d629a86228adb227c33c856d0c15187e0ce861e8ccb1a042ec41dd83ba08fa331c2072195198634380188cbb0544310465397660e4c5f0464d854e0192321c3290f5518de193886d11c22694a2c85c08c27198c33f460590fa39822c3c07f2061160661c875f181915feac08ca08ab31bb429387ac8aaf14a402480318062056478745559dd248843da450190f22c0a24dcd390e0d058643686f4818b1d8c200406980d20cdc57e85d109ae043412280c5244e058224bcd0500d911ee117847b0eaa4f42246c1cd00e111fe22c81cd286e41ec038831f0e9a43fa21dc89f0ce63a4a1fcc47718b50f9623586f5003615544fd90170e6e1d7427743bf90be0f94306437987ae1694451877d003e11ac5098a1b250229d451b844f0f260efc31b837885eb2e0c2c982f518d10fd67c9861c87b314bc30e439f80463f9466f80690a650e1e43c90eb0bb10dbe0368b7d06c90d460e584892a410c6e32581d326420c7c3e982d309490b1e3cc87930fea146a13dd1dd262a021a0abc8670dde1bb490e413f86c6219c39094791681035631a90be8197044463b403589ae0c843b783f9109900c60a982cd1fca03c2010d50b0f59007624087130642007406a803506a20e6444480310876004c2058157078a032c0e68ce1123e52c42078021111a0704a0685a10b3e4c2403d82cd0d0213ec36085d903a6193c50c407b88021d5436583d515e6000c533963313861114192846b022609dc13d89d513ae27644e28a1b143e2ad472485a507ae04fc03d87fb0c2504fe2d58113027e0b1c0c6867b00320bfc3d9850d1dd22adc30742c786921bd4638928c827f050409f86050dfa22dc3e385b884f70f54579800314ce58cc4e1846b0a5a07ec0a082850c261ecc3fd85330dea129c4b3834901f64a3213bc5ad028636da0e0d4b119c20c847878805070e1a3422e80750bb64ed49dc9387165a20b413d4021a962247c0e6815706421dd4570803f2a1a239478783870d6201d42ed89f7004213ea065c0d507321c4c1a880350062055c1e2843b0816004c3be888908020c841ea846b003a11bc29c81c1058e1d443ba888d0d9609dc18b805b01960ae418d8f830dfa16e484087c70412297218dc035059a035421d840b08020f541a88abb00062bcc438955120e203c406280dd0b010b3629886ed0f590b266cf8f5309d213ac39580a70a6231ac59442b988a21fec11e8b48819725345548d23019611445a240cb929a2aa46918f83064a1b2c5578a1b1cfe26e44e28641083a058c13b86fd0dea17dc15c86710592467c1ac8ced019616ba164c9a30efa44d41668af30896377a15cc6cb08d63f1c4698af306de21c415c8d9d0dda13ac27e80a72c6e1cd202dc0130d9609dc205832508d618bc33993050592016c20e89270d2a2abc55487fb1436348c2d685ab1f06006c37e83490402253c4d18292859319cc365831704ee0b245578abd16323e0c6b7856685931b2c18b89c505921f1c104870085930c943658a1b260a170c2e082c9135221b43fd82930402) (ReplayFast.packedGroup 6 0x2a5c52d8d4b1b12358c691802b045a249c04087bb0f8e1f1400185c30b8226444d989e7150627d40078369177219cc6a087691ae1003e10382e5061e099c121800f00021b447fa84d30e050da648f88010dce2ec419f8459022246c43d6936f21fe2d74291848f06d108b6041815309ca30140f5d197283d054e0418c171e5a17d483740d78106004c6c48a5b0b6224a42e185c10d9a26cc1718c17233e012c321892d0f862852016c02d03d62f7406b876f04c62f4c190878d02a5066e0098c750f260adc20f41538106004c5e38bd315be2f6c392888315322a5c52d8d4b1a4632140cd88b1116618a40b9842917a218fc7c1822d05620b0497b922d0e022f245eb885d1002493c00b856100da23dc0a983c3088a1e9476f44298106004c5ed88831532352c459840f11622a5c6428d2314b62f4c56f8725006216c4351891f0f3e1b2442e91010d9a458400b8801249e23dc5a1806d088a3dba06bc02d0ede098c0f58bc717ba2f4c19080d70f1a020c0098adf17b61c944418ef11532072431c863b14b6352c48f88b3045a0ac416092f7245a2f245eb8801249e2144036859f057b072c2a7422d8026220c54b8c851a462a6452d85b9083e2634196844b1d46005c615824081af020c01683210ede07ac5e38bdd17a62b7c5ed87b901021f1465988010b224a745e881c90ce61e3400988831a9e2a5c5508d23149a3f1c356816d110100b6041801301ae2f4c5d68053152e348c54f8d631532352c52d876103d62f1c5ee8adf17b61c940cd8ef1116618a42078173045a13945e88bc90c7e3e0c20f82c1005a0b945eb88f7100211142b08a6b02a60f0c3d28408845b020c0098bdb17a6014c54c8d4b1166103c3b08ef10c522a5c6428d2314b62b7c39280310b621a8c48f879f0d92217488086cd22c2005c40088f708962f242b0932505ae29ac2148019039600e20cdc083002632146918bc717a62f6c39287b901021eec4008561179249ec22591610335035e009808317a62eb40298a9f1ac62a646a58a5b0ec207ac5e38bdd15be2f6c01880d71de222cc31486390c762f2c3da82b105824bdc01680a3057a08b43838bc917ae08bc7fa8345098a20043508b9301ba174a3dac0130f6a107a06bc08300262f4c5d680531542293454b8d230ec207ac5e38bdd15be2f6c01880810f8e1f1406b8d4f0fba13945e888810ce63e0c0b68d6f0bde2d623eec0830f722b7c5ed8bcb10f2142c3ee8419179217d42f58b928fbb004c44087b58bea20fa06bc08300261ee45d68bc715be2f6c2d888af039218ec2e08bcb12c221e428585f51726035c41f85eb29ed1e363af8bca83d72f4c08f8bad0ec2020c00988831532352c52d8bdd17a62b7c5ed8bad0e6e13945e8878d02720cfc22c87b51de222cc7ad8641081e107c203802d02a607ac5eb47b58106004c5ed87b901021b9c400856102220724685936e8f3f05cc38092f905821e8a3cdc31900311cde796910520651bde20d8209219d1b668cb8ba08d17004c67b44778402006a018c47707ae00c44bc411f8776047a32bd19707a118ce67e936e88ef00c41be4465973e465c5fd411f87f2047c028437590021582018c03107320074342809d923e07349d08ce8806300c41b8809d0c2e004c1eb83c50d0a1b2c1ea891f0bae11dc23994b1110e111420786d913860dd40638f61030a0d5423289b5142a16943408f9b0c4d0dd699a903f01e60dd421f45d7864e0c945799197087d16de20288651c4617722b9c01306aa368445b447780261b2c1038dc90c6629642db8a148497106c1049410819b004c3fd8dea806302740668c1f13b611dc6108bcd0d0a092c0418013184e23c43a98aef0d4633cc54c8a9f152e352c00188591972348c642908117ee308c489803112aa58d48cb8be28063004c0b18927083a29ac3408d4f00621cda0b8c013083a353c0b88cc2819b120406685d68a8f054c0f5ca6b0061033606a80cd11e2380a066c09d0d16560c06a80cd03d6220c342824b803a16fc1d441eb95322a7c54b80031972348c64286850bd2222c60c80131a96491c840958314b63714365891312aa58d48cb8be0819b17a46084073923e0c841dd87892a923c3c12580732819027604e83d707aa0dc434286170cae007421f8325019a0f4c0f5818a819b0dc432b843f064a10042398207019a216c2db8dd720d503361b88473040e0c94200879b0d56020c200832508e6081c3cd87631e5a102c48f81cd019a18a431a8572819b020c36786d108160c942a38207019a430452c8a6114c6321449c8d310b8a431459380c7081e2bcc096803901e604145af8019045e19aa066c0130f8a033437b479b80264454835465787820f3a2a3c2070f8e106c89c409d8af2027206ac0831085027604180130d0a1a8c06a8aef179a307c6148c270cae23c4604875f19e62a6454f8a9714b6352c6c488590006358c6918c852102308c5fb879b151a2ed404e8f2d17c61ad48af8d771e523decb1a80c7081e15dc36e891f039a1594096803926710356041868501aa1a2c32b85e90f36305c6078c1915d62ecc00988f10ec2081c2a38a9914b6352c6c488572102491c8af96190aee251c5ab479b90f220043b7891905b6163a35ac01305ce1ad45d740d58106004c342868b0bd221e460b8c0f110a306404086cd11e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fa21bac7b906ea020201ec08300262eec6258649123e303c15d8acd08da2a645fe8d4b007a22cc20785f51742073488e81e70072198201ec7b9007a02021ecc08301ae1394018802b005a0fbc20882bb002616c44418ef11532296c6a591d9210222cc1ec841d0fb21e8c2e082070bde27d4799443186ea1d1c3e88a6b08b60a943c244118f7202041ba887e87df020c2728031005600b44378bc327c630144418a9914b60fbc57a90c110ba4e0c262882f06ea031c53586550ba10fbe0418883153236246028b0b0f720dd462c87bd125a0c940f5c1eb17e10afe0418b0b064a190c5f889b1232e2ea40258ff5057e0b8a1ecc0130272457c5dc40d7806200ac324891f10f2014e34093cd0bba1af488e86c109ee16840e584e1012a174a01ec561236249cc34383d88057014c01594510ede00c4aea8c0f0bea2e8424694b1087a13840d882988057014c0159083010600b434e8c5b161e318401885b10d4630643af888310b22a62015c02b11061d7c3a8803d00a600b401880d710f20c84606842901123b141e9843d02021fb42c484f705b612f433640d791061d7c3a8801301060c8448f80db0a1606fc06b8aa9116629bc20781d9094207148e3919d0032156c8a282970fd5035e00981bf18261b3408f8be1064a2bac43c80db1a4632346428a1505ce58d406b8aaf1a9626e469f8445089652c45fa8b991efe04f430183cb083608242ea413d80261b3448f8321199e1e643f682850ab64514984813c81af004c6428d2321021042015c03d005a014c1f78a991a961dbc190802b0b0210a47ad402b80260c8408f876f07de2a646a59081124e2a5c6428d231b12296c01885b1005621e421488b111663d6ca678639081e2f9c42c85b9064a0b9cb1a8c3d0dfa1a3c40089192006159447d80d688531ee40408cb31002493c2be86a487df004c54c8d4b21022a5c6428d2307de1d443af84118026249c08f8321123e036c45888b30c72103c5758a6f17c216e42bb82e72c6a1bf42b2867903b2233c25087ed1172072c94e8a6b18250fbe0098a991a9642044938a971b12296c01580131a460c8448f80db116222cc31c840f0b7221e428583ef0ce219e433d85dd0dfa37bc16f801887df004c190876f1d26234c3f68445253a0b6c09e8b23049a097a06dc76f0f720204400929c807b020c01e80db110500f604180db0106014c08f8bf1005a0fbc018803d2945035e0328018807b020c0098a97190a348c1739635153229c452d83251616098c39280d708224b0c15887d3270631643808a23212a0804436803d134a1bd414785170f3110463b795d523a617221f7c05301061ee408f8bf12946035e04183210ede247c94e8853182e1fb48e3875f055a220c54d8c0480a700b40298c4d01ae0aec04180131776312c441846d1de22a645fe862f1a9630e4459840f181e21e4285825906d317d45d04259923e073401c834281af0aec01880830026312c04086e70f7220045dd846d17fa1eb428687af11062a646a58927264a04448d88a971a4628843be8afb0e4a035c61c862f0ce610ec58c8d411a9e183c6b789a7081e06542c3853b26de159429982fd0861035e961891f0a161ac4945801880a7020c009802d0062035c6308bc51026081c0298cc51de2126c42e8629098a2b5441740538026020c6308bc500a62a6452d935f18b61b9c40087b90f5a14346a5915f21022c3c49385c313662a7c6b182070b620b8c60c801300a62a6452d8d4b22be420449385e512e617045108d8908da081c8cf804b0c860004417835310da22bc8ae40d7805a00c406b82590576004c39285b111063bc454c86290c5e296c6a5800323b222cc42c840f058a2ee45d88bbf1002247c43c850b073e0bb49e685dd0d7a13dca7285a109c2174a176c91f29761ac2162c0131de218ec4418a9914b6476431c8d4b210217044fa85c3136626442bb85b9152e32146918a9f1ac628846c48207198a003c172885b11ba58d46bb86fd015619e48b28e9284b3020c06b802d10de2f0c9f18af51106126c42d885d27061b3436886cf153213144178e5705da020c063886f11062a5c6918a9913a62f0c162825885db020c2668c16858b020c009886f11062a5c6428d230e4a00c41588411180a58bc6208673151a2fc4b1a8e4b10ed0966041801302de2c2c2e185771352277c3958421015657a41f788d105da0a42116c01300ba15242a585430e06485442d86d10d9e4574308897101561cd206bc0130f7200b439280310b620aec441822d15322a7c54b8aa114b6352c6c48d631a463214526802b01ae02043dd87c70f8a000c49386b50dce16e41218baf17622004b1a91b110e2044447b86fd04b211142b285690cf200641628bb90c5e1ab42f9899c858b1a8435881c5252206ca121c0130f8e220c54c8d4b124e1f142e189b3061e17044fa89910b721eec54b8c851a462a7c6b18d8914b6081c00782671e5258d411888af0dfa21b433c887681af004c04188831532296c6c4802b152e3214691872527c62fc4192963501ae1394620892d0ce61ef42a4854b0a2621da06bc01301062fc44418a991b1235dc794816f058a2a5c6918c852c6a0b9c5e18a9f1ac61ee439280d7182e1ef462c88f70bea521c5d488790a1617aa116c01306da1ee40168725006216c44418a99153e) (ReplayFast.packedGroup 6 0x67437a89210bb221f45f883251ea6035a013c02b0062010c013806f014623c462a8bc502a6265c5338f2d183217d45d5910517e62b8c2818ea882a7004c4788bc5040e31544778a5b1b1228840018ea51656372460387b9115622b43e2815306a639a442f832506520cac5f988a506b62eac796847e814701bc0138043005600c405180132afa2a6452d8c55178a081c75287b91b924bd46a5915f0006301c8408dc5153e32e46b18153124e16e44d782e3068e306407e84ff11c62b8a0a9c64905ae046e1a380fc8147010c0378027005600c4009957d1532352c84092f514b6371454b8d23153e32e435185b1123e028c36589132626046c1a380fd0f7229ac7788ceb1eda058c3d18201069a035c2e0411b8026352c840818d038a1a344aa86c1124e192207ec91f1e1e2124425859f0f35028e97a957d1532296c6e28a971a462a7c6b185b1177a081c172812104860b12037c027008600ac97a8bdd11e233cc0378bc900622a7c65c802b17aa4b6497a891f0e6e0d1c583947509d21fb488b930905da17644319325258603f47a1406f80862f7401592f517aa33cc54b8bad190a3d2c39b8bc6804f010c01592f50d4600c42d88ed3004e01bc4788c5b178a3fdc1038a5914c62994642899f1a6248dc60380a3232e0b82051cc5523762fccae383250472326452f819906a6099c05187f1124501be0408ed325ea55f46628a9915b621645df40278026020401592f517ba2f545eb8bad254223c467993b31d26009c54c8a97046e08cc52d8d4b14e2348c9758aa71eda333c77c83df12a1010e041802b17b6314c5e193e318c21b2c02188ef00de046c15f8a67182e054c5f893d309fa4ac215fc083180a2f0c6298b0b14b636247528dc90f721524496832517e2238c787887113d20d1cb29411b81061df45e1811b13863d2c0a98bf08237020c5858a5b1b123a946e48fe71a061524209892880df020c0098c61008623bc9f1802b18a62f6c97a8031288201bc60282bf14ce2aec03c946324b213a443e9197045e1764358831106320494388811a857f020c0378c0518b22f0c6298b0b14b6362475287bd125a0c945f8919707c108b60418c5918a63a943de8dc91616358c65c807909520afc447406f810631646308c5317862c2c97a8cbd17e201bc533807909d231a41f0406f864e1b2c52d8d891f223a946e491e91a060d5c25687bd082602bc2e090670e69010e041802b18a61b2c5e18bdb25ea00c4abe8af515322a7c54b8a5b1b1232e4691804301062f6c5e18c5327c637242a4877d00de301426287b9161624b41928bf1232e238c787887113d231cc0ad406f81062c2c2188fe71251010e041801318a61b2c6308913019a510474988d114be0674af4896a8057020c01580431896228447885791899010e041802b0086120429c404380de06fc037802b090200c415d8f2d008623c45ee8bc51832119c24088f1161e1df447785f51756073473b88790a162fcc1a182df045a216c368839d0c9218621cec0130902081c59389bb1936467c4dc8aaf136a27ac4e88415161e1a8c1ce90c11b0222da1cec01311561f1c3e288e127fa183430884490ade184a116c013040e2c9c4dd8c9b233e26d44e88003132e105419387010e0628543e3850704d60b8c11889ad13421cac05b94468087020c015806f090200c45ed93e3010623bc6308c171e5a21e42858043180a17d45d4848d073903760418c0516160afc116892c8087020c285887910021b9c19385f5175207342468e7706862fc404683190086270c6c48d0306ae103c06384a12af6173a021c50b10f20d0c04688011d46180411780f30d421e1c09680430a660374535930d0f6501be240806e853308bc12f406f810600ac47780310a7201bc4788bdd08da1dbc60c85f5175657540e68cfb087a1234270868d053111b662d8bc510264d7c5318d31183248dc233c5f5180e2eac24688790a160e76984825880df020c9c18c5900de020c015853911de00c41ce8c170bea2ea42c58466873b020c190876f253a0e744068c170bea2ea443c834280df020c6308bdb005614e4477803127c621bc037870114b2298c6428d31182e3cb42fa8ba910f2142c88281cd091a0d0c5f88319148e35dc60280c722a61802037c08300262f0c58585b10f7a1efc60b8f2d0bea2ea40e6848d10f2142c882834317e20c645238325180a521c3e087c313863a8c300823101e61e1c096886d018e17041ab8413137201ba015c481005510c6209893a88231ac42ec40d790da288a015c02b01ae420a1fac22f01662d7a1f7c0831e390dd601881218d0219241fa403d82424c2a016c083162900ae015803d005a0dd4a28402d807a00ac01683ef06ea1dbc190811f10f210a420885ef01122f8421e81010ce22d9427b8005049a47b470d887f04be219c07892e50545104600980310b622bdc2c088831de22a643148d4b10b2533c2188c3c87df020c015803d06ea528a1ecc5310f6d0dd601886490ede047c48f88790d02142c0df95d50f0e10f435e8ce70b4214d201ec083006200ac01683d9007a13945fe82bb0106004c62583751872220c7788a970c52348c6428c0f0862311c1f7812b8106004c62588831532352c459841b152e348c5388ef10c8218fc57d87a10d2210e409583fe87df004cb1a85f50db2)) (q (ReplayFast.packedGroup 6 0x437c50689a9051e01e43be854700ba4bac25685af015e02cc6618e3d081e11146ec8409014e0a942988b650c4d0176009875311062a5c69186cb153e32e448980cd190a217c8b086a714fa17dc4ee89631532296c6c492ef0f9601742108355045b17cc19a40798106004c6308c59288201e42588e3a83d7020c62983bb10fa14246b6822f27662c24a2040738026020c3a9888315322a7c65c8a971a4603343658913188210cc0398f8303d50676041801318a61d4c4418a9914b6362406e885f25de2a7c65c8a971a4603343658913190a274c6208c051f0217dc03f8973135206745f894871d4618048d08d41047621020cec0830026314c3a98883152e348c3658a9f1972244c0668c411f0217dc54c80dd04c629c42d8836d015a1df403990df150213a4634941e80e716ac03940ad8106004c62989130dea263c3538a0d18b2510421980ad1c9d0376009808318a61d4c4418a9914b61b2c7c88a23180a0c945f883bb08b221f412292670a1235b4117810f276600643f6944100df243426288c318d5010e009808318c200ac6298753004e14e44418a9f19722a5c69180cd0d96244c6b18a991442362452d8c4117b62c2c01885b117864f8c57a84e5133655e43dc8549125a0c945f8822d0086151c87f86510aad010e041801316161524496832b10be19cc6a08873095603744474027918200ac018891f01da004c15f8bdd161e08dc365875300de1df40138321123e010c018819d138630642fa8bab0b7e221c0e6848d2962054c5f9927b081e11146038e3d06e603cc11d933513ee031c0368355056226ec4da8c9b13a2285472485ab0c6d0afe11b875300de009c48f8043005600c46798a9914b6371415f80ec858b0eecb238f6709390afe00987530d9623c46798a9914b6352c13a8a971a462a7c65c89130642247c13882bf124e25540c6867b1e1e234c22282c504660b5ea068b5d0b420a9439c42c5a9620b062238bf4857f09c45e48153206509d600987c711660b04380427180261d4c6798a971a462a7c65c8a9911e2090c20c95de8487004c6a588f125ee1d4c3658913262625543e791a4846f010c0158c5511e2090c11b8a98848700ac0544237808600ac5ea80270062000c5ff8153171a2e8a119ca6b0cbe072c21382ed107901be48f802b006203b4018802b008601bc4788c5518b62f7458780811da6009c190891f033a270c60c85f5175616fc44381cd091a52c40a98bf3081e111460381091c7a0dcc079823b266a27dc063806d112a15cc158886d0c7218ec2e0419d8006301c1708153923e054a0ccc87d067e0d042084153910e1234984406f8026010c040803100de1d4c77888830c520be454c406f8056313c5ea8aff0062010c2d8806f153202a6ac1888280df1a8cac188588087020c0138bdb18c2010c477806f182e02a45338a6d1b1227242fa8ba90b7e221ca588bf1081e11141928e3d06aa03cc06393348153020c018802b11de03b462986cb0ea602a43fd82f124b213a411e80a117e103b632486810e46035a054c0830062305c0158c530ea61b2cb1988ef17b603b404180130d962c2c4e185f5175216fc443848d29622fc42079309088a0c9471e8c0506e603cc11d9335018e0d544da89d101522852076c083002600c460b802b18a61d4c365963311de2f6c5858d8913a617d45d485bf110e12345f8840f26120c941a98c0514460804054c73f1e5d028e19083bb0b7e0284aa491cd03f2024c8ca8cea814321f42ec86b10d724e8a039c0830026362452d86cb0ea62c2c35386f514fa190c51192ef10da08040768cea80df020c02188ef00562f6c013803100de299c65c8abf00e6020c3248681223a0f82039c0830026274c630944118a61b2c60b85f5175216fc443848d29622fc42079309088a0c9460288d507d61824511406f810631640158c612882010c4778c530d961d4c5ed8b0b004e00c403c925909d2035c05080a300e62af455d89c500de3b5c33d8c170bea13f45d486ff0b7e221c24694b10f7a2fc42079309088a0c9457c8c048147020c16f94f50d625332039c75324b208bc03980a10146270c05440a181061d4c05040a981061d4c92c86cb16161bd460b85f509d62ea42df8887091a52c45f8840f261211147a98349180a21b4054889481af19243408665223a21f439840a381064964117807300de028618e8c1680e7004c041867b11aa11142278453180a2fc419f887d1c3101be041801314b63b5c6c486cb16161bd437e8c1709d6190c511886d236e02848c587bd02de16e2021c08300562f6c013803101061a8c62987530d96220c54b8d2318c22a7c65c80cd0086020c60b81210026020c3be8c530d961d4c4418a971a462a7c65c8913019a321454c8d8914b6028c6758703233e1ee42a4806f031a58d433d807301fa2fc4469827504e221f42278509180901be0418b0b0d4e1bd453e864300dd028e04180130efa288452d8c530d961d4c58581f9040201cc2fb86f5014625cc436805d099a4be45118f91016a150c37f40738026020c190891f2c6a19ec5f888d307260eec03984450fa25622051c083002608241008a5b18a61b2c58586a70dea29f443687cb144615fc321406fa5de1f2a021c0830026314c6308883152e348c54f8cb912262a64585944100f23a4c46884e90ce2) (ReplayFast.packedGroup 6 0x1a0436086bd223a072c2cf8daf09f649842e9404f840a151c9848edf080e0a7caa8806d0a6219540244043801e30e40158c452ada020c009800f18963134478802b188a2f4c57d8cf315322a5c5508d4b1a4629344a68b5b008610ec339862f1eb62c6421987fb134e151435685f30321010e0418013001e313462588f1005631146798a971a462d6c5e98a9900062ff4642803115f601bc1028547009e4c246ec8be9234e010c2d991610d921b5436b86fd0e82029c0e4807280df020c0098c4b189a23c49eb8c4701023a4c33b812a809f08142a390fe8087020c0078c4b19e62a646a588f1005631145e980310b622fa48d3804308363db41618f288087004c0418c4b19e62a6451188f1152e348c5ad85b3190a45842fb90df0dba25dc37e898712be352c4a68aa1149a2a7c65c8d631b120ffc491863f16ee1514021820d045a35da021ca91047209b43568377022e06ea013c3250d9617042e1886d13520804372400f8902020c0138539005600c4021800f009e030c621875311062a640018c0714b6371454b8c85153e32e46b181eb02b608dc5e2823f17e6116443e833f00de386462d822f0fe64eca11fcf85047a1be211bc6cb040e46ea0adc08300261b2c3a988831532288c52d8d4b04ea25340b8805f141a170c54189e7135217044fa857700062a7c65c8a710b62056c7e98c5b1f9e1c047ad84ad09a6080418e8f9682b7004c365875311062a645118961180e2a5c6428a9f1972362452d85b10efa0a4c0ad8bc500de2fcc11b844503b20dcc71e8565047602cc3ff8f730e6908de3a9823708ae0dcc71e823b016621b439a8547040a129c24542378efa27ec365818d00fa3c3c3ff90030e5e3d4c25884ef10da1cac16480a714d614c432a83c280df116443e9603021e3c3c03741eb864a2fcc2f99197175505c600987c50c7e3bc2061c0130ea6220c54c80030d96296c6a582750056371454b8d23153e32e45108d89004e00c42d893131226027c061894d0d1617042e1805f0bca15dc33b8f8312c2263c4fd89a9141a234c46f8293032a05c40ad81dd21be08fc79184b10bde13ba0eec0130b5618bc28e860e82b7217c417815b066905c60098031004e1d4c441802b1532296c6e286cb1a9609d40019313152e348c54f8cb91226027c061894d0d1619dc7c188d3088a17044fd898f14460c8c32184a7033a05c413181dd1e4613a427595c125d6020411b940b24f505c600983230062234c222817103d608de2a394d7040b19443e8855683d7020466284e2833b004c3178b7082e30c8c93d854d29e1030e009875311062a7c65c8a971a46027c54c931300061b2c52d8d4b04ea32146c485b110b22fec61e80c302e2288c34585c30aee0634b1a89a91e1e2f9c149846508b2056c5dc806f8776018c122806f0031056e10391491b9256bc256872a8187004c3a988831532000c5fd86cb14b6352c13a8a971a462a7c65c8d63064a2f9c061841d124e353c2a3862902b61d1a061c32517ce21f40018bfb08b20c8c04f93130ea61a2c2e085c3031a190c4d98f0f094e0c3c801810d2c060e5c3318bb8809f020c0098043001e1d4c36580270a72220c54c8a5b1a9609d40158dc51542293454b8c851a462a7c65c8a21006216c45ee8bd12626244c04f80c310be013c86486411792327c51d88b5081e059c0b680dd0a8e4dbc5e391610dfa17dc0ce898713e6437c131820b0e0612b42f784d2839314c43388626833b2f1c42f8bad160e08e41bb84b1016616ba06ec0130c8219cc2d5860f0d5a14742f782048187020c009802717a22f740078753005614e44418a9914b6371454b8d4b0d96010c5118323009e43243208bc9147622d42078b5500f3151c20382a303b22d9402ec52f0c4d013e041801317a22f743a986cb0a72220c54c8a5b1a9609d454b8d23153e32e434586771f023a4c5e494010026020c9898bd10ea61a2c20f8f831a9e2f1c31481c90e8e151c0ad400f8106010c0138539005631540078a992b0633ca007c00f006216c4015802717aa30ecac1801300062ffc6798a971a46321402782e717d6465ca8a404f8026352c8408aff027225342f28a21000616e453f857712da017486f8cf3152e348c50189a114e2296c42d828f009e1da43dd8fcd245a0b1c2bf8924809f004c6a5908115fe04e44a685e51442000c2dc8a7f0aee25b402e90df131a17044b0804f048233cc54b8c851a46278c4b2885f0f2a23dc22a8377016617cc07d405d802633cc54b8d230ce610ec3a585ad0c5e35bc3fe85711906030a027c85f045a20ba007c0310b6200ac0138bd51876560c0098aff19e62a6454b8d4b0006348c6428139129a42045ff85b90aee170453f800f177a013c02e8a230d923b4c36688dd0a8e1da403986710cea189c855852905ce43fc5f5407380263a4ca9287ed014e14c43db8627054a2d9202ecaff064a190c5f584a707761164122404f8026348c339874b0c5e1da443b400f802633cc54c8d4b027242044a685c113ea16e44d7898d127e15dc54b8d23153e358c6c48a5b040e003c1718d77064a288c46e80c90bde013a021c0830026009c29c802b006216c45ed8c53188231843a986cb11062a6454f8a9714b636245388cb91a46321448980cd0086037442f92ef033a0f7403981eb17e245842fb86a700fe))) (q (q (ReplayFast.packedGroup 6 0x4e464f894d1eb6170c02f862913662834136922d14b2298c4e28d23191a267c20080bb087e0c944c082c90526333c33a84b30a3502ee007811f232e11cc05d83d084db21e40fc820708e61dbc12f824d04922d94310861d060a05648a141958816003c521846f07aa0dc4102846b006216c4579862d064e105449e9411155e08044e282e307d23f2405784ad023e00444d59305087d0196007803106e2010c1e2840b148611bc1ea8205096a013c317867300ca3d6c9a08aaf15522aec37b89c508020f14400877d040a11ac116819510b61c0412d820702c611cc8aa8a6b2a1506564f58877032a09b212dc9c51c921c0437f85c10402131c436864305c5019623782050c5e200437383710f7210a443891b102221eb4239850d040e0104207849b125e217c55489eb04b50106373887926de01043a7866b0d424d2c0ec8064896b003c018837100860f1443c8a4307aa0814579800313860fa43b7811f096a10fc1178ea288530c843b784288027004c3d0453980261c4a15cc01305710efe00983be8a6b004c31b404d8026013213bc01304ed0706009858480f7004c03d408381060702296c013124d147e0098b1e8a3b020c2fd451781061892289c08316410f8604183e08a13004c3ce430d80260c32281c013107d13fe0098d4289df004c28f44e5802624c2271c0830de1134e0098a4e8993004c51d44bd80263bc2257c013095d00ee009803a81f3004c07c40178026005a25dc013122512ae0098b5a8953020c9c0449b80261752247c0130d3d122e0098a3888ff004c885446d81061a52233c0131d3d11960098d4e88af004c6b7445581065622223c0131285110e0098f1a8883004c745443180265492210c0831089104e041899a8823020ca20440b810614e21fbc0130a590fae041946287d3020c27243df8106521a1e1c013288d0e7604193b88727004c47b434f810612ea1a6c01324ed0d2600991888687004c8b4433580264582195c01321010ca60098a84861f004c84b42f981061102177c0131ae90b9e0098d3e85cb004c50942e38026286a16bc01310c10b260098a14858f004c51142c380263e0a15fc0131b090a8e0418b0a8527004c467428f80262342136c0130c19096e009860a8483020c62c423780262352116c01311a508360418bf0840b020c20541eb81062f6a0eec083175107260418c268377020c62941b5810631020cec08318c1065e0418c168323020c337418f8106110a0bac01307d1059604187ea82b7020c625413b802622c2095c0130f25045e009879081af004c45940b5802622da02ec0831785016e0418c048087020c0098539148611bc1ea840b08d61c943658043003e117c01483b900b601745578ab11552271473f8a751a463f343808ccf1e3603340cb88ce80bb3b141dc86cb0272327c4a686290b8616e44d4805d0ce219d433b861d0dfa14348518ccf05de3df4539405d8026237c9e88abb21ca35aa02dc0130d960c9c0018415035a2a945338abb2822244c72780cd1f02080459c40438026020c52186cb0a7211bc1ea840b0b621df402183dd009e19cc02e93411eb63b145258abb155e2aa455a87f90ff6234c4e286f70e021bfc10080d700b602d206bc0830026102c7ad8aa913d611ac29f84c911320fdc2d68195003502d60418013081611ac2e085b910da1bf47c1819c80bb004c041846f148619cc1ee877d0d9614e4205846b0f8a01745578aa915662ad473f8d23149a244c06688d3016a016e06b86dd12d628bc02d8083002619cc205862f061a1ab40dc85f881af020c009840b083a18bc0da813b1f0605d421f80cf0cad02d600986731a46234c4f587c50f8e18bc02f8073141a1bf47c1819503ba2dc202ec0130106102c3e287c70f7211bc31783dd0efa290c392853908d6253445a8073081e017402d843f08b20cfc8cb936f10fa3d3c2028f45054a0fec12d839726e604347878b310031017600985e512e6170433986cb00ba292c5338abb122603344698875031e1bf202ec01313ea1b2c52d805d1472288c269963710d901765108d8914b602d41a7834d215e4852027c04f0a8e0764349805c8087020c00986cb07aa102c2358af3064e000c20a8a671576244c0668f810dea01fc37e89611352010c06b88b30c5a50445578aa9226a286c4e8939502ca0cd206bc013082a0c9c3e38073129a190455489430baa27440b286468087020c009840b07aa2bcc20a846b008601cc459862d28222abc0648209138a208a039c7c71a51010e0098415064e190406789428057020c6258c3911423d6a007c481010601cc0078c4b189a00ac622804327ae3b4c62380812ada02ae00988f119e63a4c7788a990bfe1c22021c02b001e3114ab68083002601cc021800f18963134478802b188a2f4c57d803119e62a6454f8a971af2352c6c480031972348c642892717fa37fc60780d70cf6018c5f491a70b6628e437e86f5130e045c2d68a2310aa0ffc31c8a5116ce02ac05883570e5a4b344814117869218c4466837280c708cc4718f0f10e2018a06bc0830026247c6078233189633cc54b8d23153e358c4788c451d26549446987ed088a018c5f480c306160c64190831f0d622eec961911d047228c45d040c3923e0b5a031c23311c627a407e8063068d01ce021802b006201be324891f01ae) (ReplayFast.packedGroup 6 0x30e167842505aa1acc2db40bf8086379c0ec80430062054c00783d5019e10fc192832108be0dc410281010d621a3409e86c7017e072c061815524ae05920aac2cf0e2a055420440c3818600c209ec5a1290502fe0a980cf02021ac436380bf034e04f4057415582be554209ec321081e1244aa481f91ce648b2080cde70d821af40e581c50b420064984806d052e16da067c19908b201f427985ca8187157c98440afa1361022048c00f040a0f540018a671caa13a4727822f1576270c19383710d96010c2358401063a13ac03d843f0896033c7a9916d04ee19ec377407b864216fc43e83bb00a21764aa486b10d12118482d82c5045501be0078a430002010c1ea803100de23bc03d8af304660d1c07e81c50d1a117401386c080f711cc1b883c50d960814193841507362a9421f87b911c6046a037c001064223bc021803100de08cc03d81d901863c3c1568027231d01ee048880516b901be0078031008600042008321078a290c03188ef07aa0dc4102846b15e61054037843f019e0f4424683d32a8e52c40578083291e018403d40cf8006270c751823d0d96299cb19832722b611a437e85ab098e0b2418789b51efe01ca057c00f15e608141ea8003138610fc30080f3082a00c40218321078a0dc40e6848d07a64474a5889f701061a24535807a80df003c10283d50006299c021832106e20f1436585bf01420eec47184e91e1e1ccc1179549014607e45c08a6280c70dd4021405388b23ac2013c91f25860c7c21281548003003c5218001006216c400783d508d6010c3518371040a117c42c8997003e092c355801b0a1621e4013805315e6018c239820726be1004a088c9b081e10745588259193e0f4431c878e80c700c4021850b001e014c57981d9004e21e42d883d508d61a8c1b8820510b22aec4e1824b02a6047c1e88401087e0c94173833508a2018c20e80cf0685018e3b783cb04b629cc09e405390f2003c1ea8371040a105449e94111552081c58880af08e5009e43c891f00621924029401b8b620f5423586a3040a117c42c8abb14ce007c1e2806f0052468472784bb1caa033446f84e90ce219ec40c85d90dea268c43e843f064a112c7a990e510da14e2000c00f148600040188043001e0f541b8891f036e006c5798233004e142c0df86e710020afa013c37100362bcc102824b078a018c365843f064a0ae4013813b069a2abc55485ad0b5627147438e7f1a461c0419a84bb08ed009e579877d040a11ac31486390c76040401383d080371df4102846b082a006ca0883c5040e06fc2394101923e123488e930905d9006e36583270006105449e8a67157650445578aa9097603341048201138a0b8c4e8810125f20b62000c0310086003c1ea8371040a11ac3dc891f036e000428581bf0dce2004239801b15e60afe8d8839f02224c943588b5d00824b0c24a86c08037081c0018a170066265c55d863b0ee60a3c17780730cf6419437e40018062010c007820506e206dc3e287c70f721df41ea846b0b620f1436582bf05ca018c21f832505720b5c5578aa913723a1c73f82e31a4612ec2d685ab066a1b7400d857704020d6c00042d780c610fc48f83dd078a1df41b8820508d614b4497840f05da009c1e88153223a3bfc1a3831f05d1009e2bb82b9064a1b2c16b80271386299c19542e587aa08142358af309820c9c50b8aaf1552080417189d105b316ac29a42bf86e20f1436582050f8a1f1c3be846b115e18ec039857705b22bcc031843f064a0ae4449847302a60f4416b80270bfa270c55d82bf22b61bf216bc2d705ca0b1c4e48cb906572aec8ad84bb0db90b66365800314ce2aec25d80cd0f9e1bf4126c67b0ee506de48f864900de1a0402786c110f21884b1485dc82030c9c1a6886d0e7e26941e140438902010a078cb6f078900162058a4307aa081400283e9015f047c21f4043801e0dc402180af018b031423940af801e00c41b8804316de0f142378a4308161d440db842915e6115c355845f07aa081408f843f064a1004057862f1eb63b141a69341155e1fdc3fa85ad0b56270c55d89c5066a006c10085050e0902be2008325040a11ac0578aaf15522acc4e289b91d0e0b8c691833505b20404078841b15e10406102841d0c823dfc2b9849b07a2031c0fc83d304be01d4080824d04924d2a078c0f10aee19d413642d98c7e13342ca870512fe07e410084b307e909b645c86dd08a20a3a078c87905b20a4c22287ed117223ec16d85772aa203c429d94d6815f0c94102846b0b620cac09c8c9f129a18a42bb826d08722af455d89c513720b8c3828357015e12bc4f64439858610e4149828f0cea154222bc8790ea21b9c4009023009e378c06288fb03b20e7c23983211232493c288934a8853003c1ea8371040a000c4e1893d155e26e467a8b2703f211cc08f8299887e0a6475141b786e20814062842908e5065600189c3035a1ca475140bb840a000c55d8773000a11142e5843e80fb0cfc43e96030682558a032c07d036e21d435640438816003c521846f06e200c402183c500ca007c22f86ab032a003c1ea8371040a11ac01880bb155e2aa44e28e871a464d7c9168fc908e607e4100811f087e0c9419a82c9095a0fd43398ec50b5a115c3fa801a87eb1dbc2d8882907ea097a05dc00f06e20f5410283b908d6)) (q (ReplayFast.packedGroup 6 0xb4403680bf05fa10240a7814b291902fe1b687490131026e23783d5040a047c21f930502022bca017c05f0136290c000800f0ece1b7c205802f00122bcc07d80d2805f081423783d70c7a00043b386df005e007c92d8aaf1d0e02fc19083d5040a00043b38af3142e07e446582988137000402f800f08160454004809b15e504560008ad90dbe29ec32a876710f2378c8f68b650b1a0062080cad926121b7c53d83210ece21e46f1810123da14dc0ec801915da04540de829b104a492a08acad90dbe29ec3b3887911f60b6c3b540bf90f247b45b280be80bf017c1be40d390f2378c54981d91592023434b80be80bf102c02f80090002034c007409b8ece1b7c549809a81f70e2c55c8e3681a71d9c044887f10f2550c052405f80be0df205fcde303b200640ac86270c4207cc2a98190805f20043e68561005e38da02fc001001e1d9c36f8ad914f602241c383d3038e039c8e4812e801f003c02f815c817707240018bf680fb21f4b01807d0176172c3bd93090a5613cc26c84c2817711648cb863280bf003c1be403f8f9e4682007c03f081600041ea800f0012290c5798473078a11bc1ea846b040a10043ae805f08be007c01486d301762af455d8e7f1a9629c49fc8fdb017e1c3409540bb95e611bc1028ec507aa11ac00085b12342034c22280fb087d017e239800108021d741ea846b040a1bcc3be86e1009e4924339862f087e0c9402f8abd15762b042f88e871cfe352c5109341149a32644a68b190b6a114c22889a710b61514b19853c80bf1f343708293022a08b2007ca43081602ec1ee83c508de11ac10285b1016210fc007832508be007c01486d31d8a034c55e8abb1d0e0b8c6a58a71129a133c7ed80bf0256045c02f89a1096643944d580b306ed034e76286d3064a12ac16191a104da11442fb80bf155e2ac44dc82e314ea437c09580d3056a106c1a940bf929a133c05f40bb88de2bcc102800315763e041e284ab082a19642d880a708be007c01486d311be10cc8d0893d035a11142268aaf087e11d435389b905c6172c55184a71355029e3ba86e10f9a077c1758bc109ba02ec53d86710ce6195432e403f881600fc00480a717ba2f445ea8bad179204943ad8bd72542220c5ce86d31a4251d2053d083081600fc00480a7082606d40dd805d027a1d6c54f8a971972348c255812504823bf40214125824a013a053c87f014e050461d88a7187a2ee44418a9f152e32e469184ee828321fc053813d152e348c54f8cb90c2a17bc3ec84ef182103ee07d870f249103ee8cb8459067e21f49248ccb05961b8c3bd8305213632bc7aa8b64814f000437087cd009e492412e81251876229c6068be717724b4c441832504062a7c54b93b71ac632e46918c8508a2114c2338377124617dc13384f112d207e407d8345104e029a092c001024a2af46bc813d910617bc3ec875b1821049633987cd0dc235041498115886211143f69325022208944138fed2aa2109c20341018eea1f342b58bc12aa100fe51f803f01e30fbc0da40918be6077201fc001012203c408084dd09b64c24044840b07a6045407381c7024a173401f8c55183218a43dc8759097904563ba8d0714f60bac08a412587a6039c0e385cd007e1dc431486550f72111409d84bd15521e9c453410180021dd404480a58af62d4caab400f86421dd437087cd03be003c1758bc109ba16f4aa8930914f6053c052840700a2121c14040f1a94e102c0018a991106229c2f78c19182203160ca8be0817f3f6c2bb409180020244058c33f08b20eec3ba887d232e0914933882b0ad62f047ce8d07084e0fec7a284088123102c05886b7012102c6193841510fa02241c88107172218a480580c7088d024620588831532000c43f4043a342237c30f8e4e801f1b843e68776800300044608042800302c4000800f1486010c0078371123e031404880bf15e502c6000800f01e20dc2037c8310d7d018e9928b00804f21f432486810e461992000c00f14860004477806300de010c00783d506e20814018850b10f202c457981d9017e11cc1038401024a10fc1928027003e117c355935f14c634c41a9840f04b20f441ed804b093a0c2c36d40278a1604940ec8879046617ac01391b10d620402092c1d910f2238c8e380190d520c641c28257061213dc65782a1021902fe018850b03b221e43b7811f02a6575405f81010bba196c32f84e1012a173a05fc76f06421ac409e8e048163010c285800f07aa0dc4102846b064e000c20a8997138602442398207164e10044dd89b519362744916919f08be02fc21f844b0c023a8c7978175016208c411a81410e821e5c4b289a901f60a4402582b304dd02fe373887911c6591c0c4801909ee438418c881d072e094c0864091801e08141ea8003138621e4021876f023e10fc3008ea301e608bc2ee825f0d62595c70d8b2280df003c521804307aa0dc41028031078a01bc00f845f00520244239820726be29645318a65191a34c47278e551dfa110c67a822f09d210fc1428af308b231a443e85d90d620c4409280ae8123003c521806f0052117c00f8371078a1b2c000806311de010c1ea820508d600c40488af302a60f44067843f064a02fc31492c3056210040aa8a73155e24742218117016a145420e85771342439465f84530aa105564dc8f7f04b5) (q (ReplayFast.packedGroup 6 0x2fc3ba800e817f11cc796905f220a10fa05dc009123e000401383d5080208140018abb14ce105419383c5148602ec31480a50ea21dd423980bf08be007c01486d3274e0c7472a8607016a13ac11b8aaf089e0b8c2d683e4817f197c68392c3123e1b8478790a90b3e534c00c40bb840a105419383c50b9a17241328de7018e1374299835501fa26ec4da89b908be007c0148a75155e1b4c4a281170c0602d2007c00f08be007c01483790da6181a04dc0bf032e043c0008009004e026c05f819d03d602ec961831f0cbe341c4778197037602943ba8f2d00ba0424207810d039a4414250820d08f2526c38b80e082131dd402e85b100b60674080c10d064e0a8c0899105041a3d2c4e18d8913a6122c68183551e5e07f40a18779223d0296961831f0cbe341c0078bc110a6212c7d49661014a1aec357922309f60c1c028909f09464f1413e83da817706ec0cb875911062a6408085e90175040648f81bb032e1d644418a97190a348c54f8cb900b6197c9618d070202103c08487751e5a01747a595e9041a0a3c3b991050fda19c4854909f0b3e0152084c31f123e003c12782af07d5040632f8d070376065c3ac8883152e348c54c89d31b120c9c6618d03018e07e42e781250e161dd402e95e9051e05d43f681e3082102fe04d86290012000405f8adf17ba2f545e48bcb11e21d6425e888302021ee454b8bd7190a247c78785e915c22f345d692c31e9617d48548bc717261abc5c140bf813618a40048001017e315460381091832000c20a8759138611942fa85e911de2eac61481cd2586011418f80a50eea3cb45e28e772b8e2fcc0798c99275204b422285c7278a1c82052d2c3014a08645e088531f5241c43578daf0bb502fe04d80bf0011031632f8ce2817f23c43148001017e0c9c20a8a17088e11940fc80c70ea204943428f19207e1d640624125923e197c9618ce30b9e341c18f886310a63ea43578daf0bb102fe48f88f10c5200045ff8bf511161d6432d865f258633cc2328d07063e103c08a80bf0dc23c3c1698a7b281a1294250859f2c8e0f6a05fc2af017d045648f81cd2a8e458c2508bb1077a111493d82f2820323c467984bd08ca2a7c54b84191972348c891899281ab000c54c8cf30eb21d6c0ca86528137009c0048001123e026c5ee81eb17aa2f245e588f10eb2220c54b8d232a9a17241328de71b5e137429980fd293a21f419985d88137002448f80270002035462a819d161e301c0848c19000610543ac89c314ce17d42f48bab185209946f38b91091a1734299801917e6026cab080c701fa0b7c5e281d118b632643698895063a11240b040d5804e002400080d500b6065c080810f8bd20722080c197123e17241328de709ba14cc07e8241020204362fa81dc820309940dd8b910136083465e805c81ab002448f8027000223c406a888b00061a1454c8abb039a33cc36087510ce2003c1498fe10bd207c206ac8f1123e00042e685c904ca379c0638daf09ba0064299831901aa0b041938003082a2dac55d8cc30f721d4442587ed060e0a4c8e58671012a176a07ec0190dc21f34a7140d5923e01140e684e7013655843638219052a20b43a887b3017e33ca068c91f0c9e109c0f3817a8107247c04b9309110d009e004802700021b7c3b3805f0d0221e40f686850f0e1924673862080bf21e495391c90f0d00ce3ae86d30066299c55d8efd2c66010a019cd4b14e204ec08b86291711009e019802700121a1401ec681123e07349da86c10b42167c0e9930903b2369a019c027028e009c0048033040a0f5457980031576299c4e18415064e0f5c1e286a3000200f422f801f00521b4c02f823701060f440688355137626d453a89d10256045c247828a81071a0448f81cd17061b0421f81d319323a8c25f831f08e608bc1e9957280bf1a041028415064e11ac226844b089e10fc5c183d101a20d5444a89bb136a26e42d385a914ea274455781c10256045c05a850f051a191444b403d8d022bcc00087cd123e08141ea800313860c9c1e28685170610fc2258c9908e61dd490783d3010500ce013954f004e034c0008009007a247c340802711e2017c79680bf11061d44342888b110a2e0c0e683270006105436089c3157618a432781d3088e0c7c063812d01e6515c0198d0714a6212a05fca99153e2a5c0018cb91a462ffc5d884ef1801017e004800100be341c32781cb1079017e19080010eea002448f920f2cc20c1ca588684807b00240138001017e07ac5ea8bc9179623c43ac8cf315322a5c6a58c8501aa2eb47a58bc700be00f207dc87d0d02103430e91cd0a62178408791590219017e43e87cd0dc2247c02f88690c52074c40e8f47063e0b3420782d3100a06ba06ac775007902fe01380bf01a703540e440bf800200f43a88cf31532000c445405f8eea1f343708681081a187431094790e422ae43d78807105a05da01ec7cd0dc25222013c009004e0002017c75b0eb22eca013c649004e173434080bf005e187402f84e7239a086401e85da817f192401386810e61026e0228a092ac1017e683817f107900be32486812ac21cc2007c7cd01f9002602f815d00be00bc000800f15b211bc5218673040a102c04d800901f62bcc22f801f26123b149a087ed0fea1fdc55d822d088a2b643b386df10f2378c47d80850b46) (ReplayFast.packedGroup 6 0x1d54533800f08be395472784e9045e01ea007c00f000200741cc809d07aa0f441d3847308020f141b887550d96081406788910006299cb198415064e0dd448f83210f1211ac78780a109d20bc46cf8d9d119208bc0518a5913a20b241fb81fb03b61cfa007c3c506e2000400e8399013a0f541e883a708e600c420087550d960814007845f0772006a007c0010732007404e80cf1122000c5338051001d009e006802700020e6400e809d2065009e0008399001a247c00e809d0e360c843c48027008b01543ba8b0513d1009e000800d003a247c38c8399013a0eac0ee88f117461c6c5d080cf0ea62244289841514ce2e64013874d0cfa3faa013c0010732007404e80510e36033c2898a6711220eac5d18ba10ea60774007c91f06421e2478780a109d247346ce822f014609e464d809315621ecc3dc893c801b000400e800f07aa016400683d1074e11cc013833f01621e2a013c00f148611bc20583c500b200340138673040a18bc1ea800107a20e9c2398891082a11b401485e7014e0f5a013c001073200741ea83d1074e11cc190877508de08140228891004e0f5c31e839503f2295a013c20500062aec7c084ab082a0c9c1e885b1014e117c00f80510da6468406b87e7088a113455781f90b961bd44dc82e306b2129c0648982801b003c1e28a4307aa102c000801d004e044c237820506da465c579800d13e2000c131844d089e2aec1d784ab0dba272a02cc00f0002007401883710112290c205887d06da0e640898107170631a423a8589004e19b404681a5036204bc2c984d5071a411480e80e7067e07bc1318401239a147423d806b0abe4ae422f402797062d94083840b10fa465c1148af2801f003c01395d880ab091cab44027801e009a022c45900f9009e00083ab173e17bc5cc400f801e0df2012cd4b21923e04345400f8002007443e8399020e2e0c8cb82f518d21624b2384d5103a05140078b65162e006428e8321073a3afa007c40b003a3c3411483a91791000624080008013247c0e683bd27420024047846302061e2424f812f063e061402c818e801321ec3b386df238e006456891f70b3e095427a884901fe341c06c812e800300040078009004e0114342868d011a1d9c43c86df038604142c785db271e009479681e5025a0214737818700de1b02022c0010ece12dc43c86df238e00648bc948d11f647b417d80010ece1b7c02287df09be422a022c0010ece0c0442640278ece21e436f95d5004e1a342ee81a1252250fc3b386df2186031441e4027a1721d9c43c84b7291a471caea86df017a030499f85cd0bba1abc168400f801201141e28a4307aa003c013800100aa1a141eb85a50bae020c39e82c708be1b243e6801516ea117406a408394ce270c20085d7232e020c21f847319321d7477e844508be035437087cd002a2dd202ac0010012009c007891f008a0f1452183d508d6081405f831500aa117c00f80290da602bc314865f258602946838097063e1d4404a809b0d6602ec53384bf0e5e181421f40bb85621b4c6a58d8914e202d42218117083a0a1428a851905ba170432181f90e2e3b1c1ab40af862a02fc48f85cd1bce172400c81d909ba0c6409482bd0d3202ba02ac7cd1e1e0154438933f268e0c4caba40558dc23c3c99240458176003c0138009008a117405f80d52a59011605d80010012003c60c902b1832011402a831525860c7c04a8eba812f025c683806d043e0fb205dc00f004e002405d845d017e1a1406ac68d038a247c08293b50d8206cc2d0817d0a2d02fe34681c5123e01c43609655249502ee0078009000202ec0cb810f032e011418a805525860c7c04a810c8177003c004800111e202ec342891f039a2dd418c8039148e103c6d490570ea218a423240bb8012247c0008315008a015432f92c3014a341c18f875119e62a5c691809501361acc35d940d0fda335c222849d07b60aac07b409b894a128422c83da812b247c0e691630072128400c86b11d69015618a891f1bce09942e6801903b213ec18c8129093a0af404a948b07b5011618a891f0eea054c0528de704ca17340ec95512c09003e0228af307aa003c01380090002071448f82050006270c19383c514861a3402a8685276a041405f86c10b420c844fb851680ab1a340e2891f078a290c04688e300e21b0421f865f2586417c18f80fd08e50116007808f0012000448f805518aa2f7460c85e90bea30a45d5848d0d1a041447184e7008a4ea42ed8bf300ce13ec6d78a7b104e03845e24055801e002402a8bc92a9e07ac4788bd5038a247c0008bcb0eb233cc54b868d11c6348c64280710d8252745e3865f0dc23d2c53d8bac80ab003c00480270002015404d80d3064e23c40018415153233cc3428f1901aa1d644428c090da6147a04dc1c5123e023404785b1013606ec346807111c61b04106865f2586341c18f80fd00ba02ec65e840f048237bc37085db239a13ec937882681fb341c3ba8a7b0dc2598205dc1971e5a040402e409b91e2000c54c8cf30ea2105419381c5123e1a343608629142e111c0fc80c702490156445805b11e22ffc0e2891f011e000435b8cf30d1a2a643608d4b0c52197c961892f1a0e0c7c20781151bde01542ed400f81362bcc0008009004e0f5410280031386105419383c5148602ec1eb86350d0a))))) (q (q (q (ReplayFast.packedGroup 6 0x9c48918dff17762e8436e891f150e26b402b84452c8e335c34487ed27be0d44362405780020e3c117907f0096303a020c001152e348c54f8cb928d22ffc5d884ef180200fe535811a8017192400585cc803b00040019469004e00740dd819d007e23bc1e389bf0642009458e8040807f056c365875300b60a8c351888315322a7c54b8cb91a46321489184bb007e08341968fc71d460cd4163823b0ed900fe58e8000803b00040019469004e00fc00e88ef078e26fc19080250083523caa483031b261ac4596941a804f000410e82132586125a012c001064226fc1e385991a6636f42d0865b0abe0d840e28de7281a488caa4401dab0600fc001801d18aa313400088831532352c4df8321004900764418a9914b6371454b8c851a4600fc0018027003a010402ac00504e237fc5f4943d065a112c7518509091611a2020c0011a4651a45f581e9078e247c58886711e86219421a94d0807f000c00e8001076a238c43e8337068209fc35880190cb601a42ec859b09e6186c13d402780022ffc6038bfd11e21d4c44189bf06422c7454c8d4b004b00942e48629258612f426484350f720b4c63c402580021d4c4418a9914b60c841e386cb098a4bac38187b9010207e4aa48ee9045e3e643ed93b2803b0484001400b8d02238ca0286208007003c205801d0036000cabe92f515322a7c54b8aa11af2296c6a58a211972348c5268dc5004a002c5ff8bdf180e2ec45fd8bfd1bfe4c4c77e8b2b05861ec4317867312aa05b40b3803e804b4bd4205957d1532296c6e28a97190a2a7c65c8d4b004e009462a8bf3188633345e28ae30d960cb40b890c91656297c64c85b90aea239a012d2f5081655f454c8a5b1b8a2a5c6428d23153e32e40128c4517763d2c5f440259a96102c97b802518762fac0f4817121923e0419680170cea159a012cd4b25ee00945dc8f4b17cd009e00092f5081655f454c8a5b1b8a2a5c6918a9f19722ffc5ef8c0717622fec5fe920d04722cac16184ab276625543f681630c8229ac23282cd081e47749f294f08037102c0dd805b033a056c0da820d07be1d4c4418a99152e348c642828f1f0217cc2844003803a010400195830017102c4418a971a46002c6268c3917d2112c6a0400b8816220c54c8a5b1b8a2a5c6428d23153e32e46a5801b082e10640058c5517e6310c365832d02e21d2c11f82c70b82170c4368a8302d5002e2058271187619cc0f44003ab06000402283c704c60074205888315322a7c54b8cb90016000c431886504fe01ac3288529006e012404594e28017296c6e28d4b0816020476984c91006003c6a5840b01ae105c20c8d2314b616c401386ff0e024be419184af125615dc164800b13d9000e000800f0816220c54c8a5b1b8a274c6a58a97078e098c2d8877d000631545f98c43199a1b2c1968171219209d416485e50b82170c2bb90df131226a41058ceb0e061ee4257803b13da103c05b83c280071df420588831532296c6e28a97190a348c4e98d4b00aa311461c8be9224612ac7c0832d1d46180422586fd04762dcc4b789a300050156000877d0816220c54b8c851a462a646a585b125ee0154207841902ae21a41918057187607a45f581711f0219d400b90aa80af220c54c8d4b25ee2a5c6428d23153e32e4012868b066a2f9a02ac40b11062a646a592f7152e32146918a9f1972274c23280d70a96015486480250b8607a45f58a830cea0cb400b87fd18e901565f387a302d23cba022c00101d2485c32a865112350106007840b17fe2b9c5ef8c0717f62ff43658753110605c454c8a9f152e2a846bc8a5b1a96288465c8d23149a09d425d82c312aa058c32084650992327c207816d02ce29ac01d8673007f0374272403b80020f1c0ab803b10ca4b5c13f852924dd00ee00083c702ae0c844348fc523ba16f4298926f1382552200ec40b003a06ec0ce815b036a1b2c3a98883153e2a5c65c8d23019a00ec01580908077067402d8883152e348c7c08a9f19722a64538836d04c602b400083b511062a5c691819d10fa0cdc13f9001068200dc21d8d410fda111453585590b9500de3288b650239007600e8031811200ae00080e3245d007600095830816220c54c8a5b1b8a2a5c6918a9f1972352c1da8337003a21fc00d840f29f60d9401880811da6009c01540318002084c43e83fc803b102c00e800114b637146a583b510fa0cdc205827f068214ec3288b65023a0204769802701ae31146268c470832105c25d803e804f00046a58a5b0816494c6278c5b187a09d4012401d80020ed443e833717fa09fc1a092530ca22d9408e8c008037102c441846515322a7c54b862f0c7632e46918c3b15ee310c1218c38801f0d2c000400d8d02074c08e8562801301041528056800b113c1264003852200ea000c0050006000400e8499006e00245998b4b07a90026000801d0006001424c891f073200240e6803127421234796813516f2039c8e3801900da167c18f90a90d8e01848b1400580020074001800510124632002c00d0002000c00e811f006e0f541d383d106da11d4002919715e500360018001003a047c1d48b248007000c00084930039000e006802714860f54000801d0732247c04e83d1074e11cc1908789008a0f540008399003a02741e883a708e6247c1e2820506e2033c44884010006) (ReplayFast.packedGroup 6 0x19b202bc0010e8602ca00bc001000621e400b88ef081626fc00e86810c92173453c8786802f000400b8aaf1af2220c3a882bb0642011402880a501120d7c32485cc802f00042d880a10102132406b8629081e485c05282bb11062a6452d808501660b8420b80a10102220c54c8a5b265a2a5c6428d2302e6000c392801701762fa4a1e805705861fd43fb863f07fd02ee4418a9914b61b343cf86a30111005e00b8bec8167000415d93f503f24bc491680b186d2303a042c081265a132406b817318022ff436692f9010902960008003008e068c48f80888143000c24080a50efa02cc05087b9016202ec15d801b110612f454b86351a46321405e40bb800229ac43c88010dce1dbc8f68de305b623ec8ed801901be0522058c00101421f449908a6b0166000c37383b306fa247c0e5963f1c9a118c41d89fe814302cc240801b014a000c24080b301620aec05d877d11062a5c6918c85017a222c0508e02817b000c3928c2917ee005c5f140bb8002000c05880b310f2200419b83b306fa247c543809d2152213c6d680bb06c648cc23e8d3c81773af411387b303aa4bec00c40b38002000c0598a6b0fa6011c07590e3016f4cfc04440b380062004058800110f21b9c2808c9d0f5e329c17e86a081631b9c3b78321037e378c659924f0b4502be166814d29860542052c0a90005021e00086e7014a1ebc1668ebd23ba51cc075829d010d008600088010dce011c01040ada1c6000200bc32d0896005c19a83928153000443c88010dce02a47e28ca70d4223ec298876f05fa336a054cc9d0001029e00086210c3a03bc0a6852912350296373806b0ca206aa051c0010dbe54da001c481000502160078bfd04ea107a017c0010f9a1b841669034800700bc001808501a501663708058810b065c03e85ef036900be0179413005e000c02a807d2849016e7e58000809b00041d9833700b500be000804d0006049c0178c110eca2ef2034c5bf079d01360428069009a000c1be809f01430014342409180021f3448f932100da088c18f87d72a0250aca3c84df09721ac4904947310ca0f9c2f08def1e1d00164788cf3152e348c0028113012219fa04fc001024e0cdc43e83b3013a0a24474408599e62a5c478804d010a1a8c02b80690006025c33f409b8c4214c40a840978002049c340887d0766199c54388e916fe3a84505822303a6424c56192710a4a188a04ac0010046086c19d91dd292603bc31040938a624ae2048ca97190a348c54c844b0a1231d2046c00100d61b8429494e325722d940118d111c1a1872045c001264201b40c88223000204fc1b5408580d20df2041c001066e1e2a034c00300d201f60009469268e01ac56184350446247c683831f104e0b748ee8f9928e60e0c87e8a8f0d62338c2e38de71e264c2a03dc001024e0cdc1d990011586341c26e866880d3000c02a808880b740045618651171d0136026888a80b32c6c000404d809a000a02ac00107924cea026c00110fe51a49a38223086a27041604043800219442948b4105520d9a005c645083224ba001c00301a6002c001801b91e2504a005c00b0086000c0dd805b033a056c00d81c9041a1b2c3a986a3065a220c54c8a97058e169402b400b8086002c351804d188a31345fe8afb17d202a454c8a971a46321402a805788960cb46918c8500b23f1a026c00b0d46010c001804d18aa30a45878c0717e61b2c3a98057065a220c0408a99058e1694037404d8006013478c4059802e0bbc02c404d8016000c03486a30ea633cc54c8a5b1b8a4c4c138804d010201be030868480d3000c445406180021a0448f81cd07920c6c3604059866a2482021c043000607240058001076602742f640438016000c0218c1f00020ecc04e8e148087000c00580610002000c00583b3008623c402c4061984200041d9809d2bcd010e00083b30016000c0218059985202749fd40578d961d4c4418a9914b6134425e86350099010e3a988831532296c6e2800b0d46000c989804300ae000436583b310fa2fdc04e8b7f03f233b45fa40438ea6220c54c931314b6371400586a30006010c02bc27100ae01363a988831532296c3658d4b04ea2a5c25e80d725d6106409184cb0aee490c02640578002247c1d987b901020c6c07d404380022a5c69186cb153e32e43a984bb1532296c1d9836d17ee010c48f8a87064230043c48f0f26ce2fd2005c37d00070004001800b137e0f8200ec91f0039002e0008003001623c4020c9bf05c10076000946911c60074b2384610d12379ca258f430cb6085c9fb401d80022a1c1d9887d28d20e3cb1f806b0abe3d0c0d386b08017007497a888315322a7c54b8a5b1ac632e46428dc50016010462a8bf3180e31345e28ae3065a1b2c11c8b2b193208fc1bb8a5f058e11242ba84b10166248c37a87a90e690106005801d25ea220c54c8a5b1b8a2a5c6428d23000600fc020800500aa2ef45f581e90a060cb463a8ea30c0219e400b8587046203d437e90950e810106000803f152e348c54f8cb91ac62a6452d92f517fe2ec45fe804117be26fc04f8dff04722cac0c68b97124613c45fa403f923e03b2005c01d00560b8400080030016238c19b801d25ea220c54c94690766010402b8c4524a600fc627405780024bd44418a971a46001454c8a5b1b8a00ac43e8a9f1ac6)) (q (ReplayFast.packedGroup 6 0x57c0ec891f027a101a055c003002a03547794077a64a032c43881d902c203ac0314015890204ec01c801511e20b8200ac1491da6020400a8039015631340698076815705cc0a48ed30102005401c8169003a3ff403b8c4727be02aa0b4c1491da6020400a8039000605a40298ffc82e704ec00181491da6020400a803900a63ff401f81698072102c03b880282cb01cc37e41498276000c00a81490816046e119811a828702cc0a1845d0c99052600180150072014c7fe81490c52134c3dc815b023702fc08d415b80720222029c0b300a63af40a24149800617242e680eb14d605247f282a702863c3a0a4c16900da0a7c2aa414788b60a940a74015802a04ee01c8684824719440b440158902000c06a80150816043e042814701f2009a03bc4bd110618a454c80770b91033e6a580d702e6296c380827525f2048c2f290df03ae0b1a00ac10f0072000c06a832102a604a40a381f9002a3b4c0678149256a1c0464d8169156218a409d4149897a18a40b440cf81661164067815a802b000c06a81290fa2005209ecf4501e1043e04087b9002b000c087803901aa02cc042832102a604a40b0815702ea492400a84d70a4e098448681d900a205947e1828081fb04f40a480fd0782095411340018f060002007c00f033505f61b7800082f721ac000417986360002065c0cb0001055e0ab800082ef1404000417584f600020b8c179000105ae2a0800082d3341400041659a6600020b1cc7d000105862c1800082bf068c000415b839e00020acc3b7000105564df800082a728040004151960600020a7cb3b00010536908800082972704000414992ea0002093c1270001051e1288000828b4fd4000414385ee00020a0c9b7000104fe3a18000827b48bc0004133a3ba0002097d4690001011e0238000825b3794000412984fe0002092c9370001048e007892a824355dc000411f801e107a08ad0850001044e4be8000821f32a4000410daa2e0002084c3f10001041e99e800082074c84000410198ca000207fcea1000103f66b2800081f710b400040f9a002000207bcfc5000103c64ad800081db0ecc00040eb81d60002074c0e900010396072800081cf31dc00040e3866e0002070c3630001037e00783b081bb003c10740d586720002064c42b000102ce2118000816310d400040a184420002042c3c7000101e61e4800080e3485c000405d8d02187201cc05d1e5a0004001951708460df40e6891f00b600e40828b7480bb000400195170792108c670837c80af0004211833900f1000e2408002806b0004042802102f2020401a87ed1d8a0284000827f00da0d74143403580021dbc0238321109a00d42be827f10ca3ee2001c0010192000c1cc80571ffa53b4796805d016223c448f81cd01a9017602e83a30419015e000805700060e643b78085064201c4059891f00a231f4aaf828310a2214c3588801238e0be447695f2816701c404440418082000204cc80b0b3a2132038c0570192000c1cc80cd00e20df2047c001049224ca038c0850166011200bc001066e027400e811f00e2023c40584f90d12026470b801680e3000419b877e80af01c40cb805700e203c206cc001150e247c0e693a101b21b0c32581d326420c7c13940d98d061982038c0010162247c001839900e203247fe94ed039a23c479680d5826604145ba8319094a128c2079321088a07dc82b40d3978a0eb45d540718162000c1cc80c9019a00949b28be3074a2e6a012c001019a0c8448f9469004e0094aa4948f2892364c01181c500e20e22066c001039a52c467080cd036211e499085a12bae415a066c00103023382064c02d016101a60348684818b43bcaa440c180022cbc033808a817b00047968055242e319487184710c521944774922100da13247878aca817700048ee853110ce0c841f383d90f5a2b2c0fa82ff0fa2115441b82808173000413f92170aba319205bc00110fa558c4bd40b1800602c481d800106fa000c1cc808913ca011490b80e918ca01d42ae93210712147425c92e70bb2256ca47866c8163000443e8089020e59145c185890bbd015e00085e90bea07244df81dc805b01a400e86848007000c069800300ae00044df802c80af000c07840138aee1f3c02b400580020ecc4a980128007001400180a58ece000436f8a89070d02863288d0480bf0214796805e810b00043b386df11ae1c7c1108437079a341a02fc0010f063792020c8fb02f10016240800480370aec2e484c51f9202c200bc0b9159d004e34d8000800b005c00d80a100820aec4418a991a96296c0428003002e1a1400080f905763cb41e4838100260df431a9105000a30a2009c6290026017c340900c802702044418a991a96035c20b841914b64cb454b8d2309524f2ca1484210d9a32443cf92f900263e042bb889b00af22e414740418002005c00183c70ede0c841be804107f20cf447280508083000448f832100061dbc1e3804100024c841be8685123e07342d0944f0d8d01066708c791a6601440e2948f16d9005e000801711e201042054017802e0aec0508081110612f454c8a5b1a96035c2078057000218a40018501242e17340bc83f30e89005e000832100061dbc1e3801701660144052957706be02da059c00110f21dbc02383c718ca485c0c580e90aba10f403a922127c2) (ReplayFast.packedGroup 6 0xcc200400f8036000c006812708e610fc1d083c50472290c57982150896403c22089c3138e3a1c3fc87fb1a96274c6b18abd16e63e0449184010eba13c2006c003003a0f5c1e28371001e003400884730eae290c200802508be007c51e868514b201e404e8a651dfa10fa012c68501660bb40a3891f00f24ed42cf87c8803b000c007800d0022290c001801b02aa0f141b884730eae02cc06a891f0d96046c00e80bf08be007c014843f1dfa299c52d8a7128ba3f3409581f9098a0a1407085c925860dfc06181d9090a3cd2008c0b3123e221c0238684801b000c0128473001a00441eb85a515e6003c1e283710d96290c034843f042a112c11c82c708fe270c1d0928d07a203cc796805a804b0044007808500d2033434240118006003c0aa83d115e6247c1e283710d96290c00e843f042a04bc225801108e61d5c11c8b37138e358c65c8efd14be117c3f68a6b08020d1c278830b1095004600e80850049003e00d8027000600341b88a43078a11bc205862f0ce6004400783dd01aa02cc01583d70b4a178c3158a251552292492d813923021f1c08f816d02de059c49a86ad0b8a0ca48cb86fb144210fc15c8abb05860c32015c00308de19cc1b886cb006e10fc01584730eae010c3f680390061010e74082928073006c33987b914d61f4c9a080eb157610c40b04031805602cc0a3807710c61bb40ab814102863af400c816b0f6500ae059808502a6055c04c8f0f08ba039c0cf80f0801f003c00ac00302b9003e0018af314860034237840b078a003c2398015087e085401c83d1020201c4056855d0a3900560018473148611bc20583c5002a00ac1e840158006006c01383710eae2bcc339862f0d96005476282931d921f1c3e28abd1576103c20c89c51cfe28840a285c1294a405c39781f910da15b46e484fd00610056001801b15e619cc31787f90ff600542f88030802b000c00d80270ff61fe41b887570ce618bc3658f5b26822abc5548abb138a27ac7c0822d19d60efc00a86f48063000c00d802706e21f1c3e2803115762b046a58a4d219201940b240318036009c3e287c71f0208b4186810b0f9e2acc0dc8d44801f006c013800315e60dc4205800d08de18bc521867300220f14131800f087e08540c9844b1f8e16b42d58abd15763a1c6a593410272432497b80730aee2734395823b201e0dec08c80de8023000c00d8a4308be00a4761400f81c604a43e8806b010a0c8443e80b9068202dc40285230f66435c062400d8006006c01383c506e21b2c521800f00620f5c021800d08be007c0148049087e014c23987571dfa299c65c8a5b14e20d2455f945d1f9a045c09581ff09960a14008814f141a1114a22823680a7000c0068029003e117c059891f110e000c00d83c506e21b2c200861700a21d547e68a5914ca32347278117045e1434089804f83a60172024c00d0166035448f80ed26de036439d80ef0229010e0018031001e290c021843f009211cc00183c506e21d5c1eb806f08be007c77e8a6714b628f420040498006006c0138a43009200a400f845f010a010c10a843f00620f5c00783c506e21b2c06686810802185c02887551b8e058c1878fcd09da13ac2d48a5914ca32347278f53022e08bc39a8113140e074c28d90931be101260218031001e247c0428179019a1a04310811d014e339ca028103022a1772021c03100d2003a018c03f001f000c00d8a4308de102c018800f07ae18f40218abb1a96015c26440438166015c001801b01aa0f1422f801f005213248d08ab1088a29d420282850885003e0018031081611bc1b88a43078a00dc21f804308e61d5c027845f1dfa39fc55e8003004e006c1b88aaf027229cc1e286cb08be007c01484c909c619040074043810200c201bc10d016611649b7813d00a500c6001846f0062000c5a34031800600c410a843f15e6102c2378a43078a00dc239823900720f4401dc003003603a403c8af3017a3cb40988aaf01e63a1c94640398006006c01383710eae0ae411c844b07422cdc22089c31d0e1fe452d8d4b157a2cac09c90c91f02159a01bc0310816000c00d802704c616c45218af3087e112c1e283710d9610043aa803708be007c01491a1148a033c55d403780060f141b884010eaa011402880850072219409980f70a6202ec78788070d2e00dc31381032a1206a407840398006021421f8af306e204a432885290fa2012401d8043026e103c52c89d11e5d00c6041803101c604a4328887d06822d9405b85210c39009e001846a80370814001c01b007204b401382bb0005009e013801b007204b2013c0390d0a009c00dc01b027503260e580d08037006cac18003800600e409680c881a7053407f8780814302843ba817b14d2341c07581088193000c01c8685003700e403e8088801b003406480d50a8e10bc006401583fe21b41644003800600e41f04003803600547c380028037006c478803905c102ae22e840281334c9403b816101d629aa040c0d502a6048c094404781aa043a013c039000603540ad80510ede21e4aea812f02e2009c12486eb05b6386c108827d0d624b0c41988350d79006e01c801b0d09002637380b3022221c4004401b8156056c00a8047010200e400e8ffd110612f454c862914b6006c9784047800602cc01c80d50ede04a419080470132))) (q (q (ReplayFast.packedGroup 5 0x120400180270036290c0058015003e00a4762846f078a117c369800d024e11cc00883d70c6a169400783dd0de610043ae801d087e08e427f8efd065e0cc45338a6d144e352c538899f016a04ac08b82b70a2a14644a480070e5617144d289850a0e339406e8268803b02cc07680fb02b2034a00ac00f0166004406a800d002a247c00e8f0f038a0ab479d86c4803b247c0a387cd0dc202cc06a87ad264a032c5ae81d90912120c2cf852302f9004600d8003001a002c5218011003e00a4762807d08dd0046001800f001a0284239810d07a21b843e6840100960f143ae800b148601f42cb846f081610fc3398239074200443f68f0f0526050c55e8827133248ea008c0d50f5a032c39381d927ce03e4031400f8006003409384730016003c5798a43078a005404f843f042a3cb411c86850003000c00d891f07ae18d42d281cd0002004433886c1276a168428b40118036009c225891f00f2073402d80f3020a4a345ba89c31d0e0c6416384a5081e0782007c00315e6003403d807d00aa10fc10a846f081600741e8400b8006003452183c5024e11cc007800b069e10043ae801101aa015c024803d08be007c014843f07a202ac3698efd04720e8402580c914ce29b46838a71133e04ac08b826b050a14340fc837f009d004600183c5001a049c2398a4300160d3c200875d1e5a003c5798097087e085411c844b0022117c0148efd197e29b41d089c907a24a34079805a80231a043e68061011a040c048864f012a026c02e400b8036000c007800d024e11cc52183c500160f74059805708be007c01486d3004a11bc3408010804b000c00d80d507ae18f492d8a451562111453a80250809002e001800f001a049c2398a43078a2bcc005845f003e00a4015846f012e27f2015c003004e006c36983d70c7a496c5228ab1155229d4691812b09560a341f187d50fd20d32005c0030036009c579800f07ae003409384730de6290c1e2877d0dc21f3402c843f042a08e4225802f18ea110455d83990742352c4e983d100162dcc030846f24b6269c29d808b0056019c0728133020e024a017c00d0f9a1b8400787ed005e1eb4432852f0a5200c434080610122193c0578620806324d4015c0790181003e001800d007e0154237840b001e0f4200ec003001a049c23983a1078a08e4521844b201e11044e38e870ff21fec6b18abd1f0201fc20089b30eba060a007c00300360034026812708e6290c1e2800f00ae117c00f80290da600745228b77088a2ac40a78a75004b0a14095401d8036009c36983dd0c8218fc00e8abb1a9629c406b812b056e047a00ec01b00060f7446f86710023) (ReplayFast.packedGroup 4 0x16003800515b21d9c051805f00d9001600380050016008c375813311b5002e00680050016001c2dd8088801b0034005800710f205c427b800f0d1a1762002c00d000e0014005802d0a1602fc0ec8019001e05c4150814e801f13dca0493c0801b002c0444005800a001c005887902ee05c4374871c800b00b4001800d08e6102c2378af31486002c1e88371000a10fc10a800f0036009c1d0844b0ce63f1c55e8abb1d0e352c1b98e5302724bdc864823101ea15dc2e0886d11ba406a007c0030036009c00583d108e610fc1d08af3089608541b885b1000e003c054845f0d5610043b1831700222abc4e28e8705c63f247298c2b095a03d4414401180360e8422592f72192004455e89c51d0e0b8c9168fc91ca612b43d54011804e112c17782c3002500160068005000d003600580030036001c3b7846f14860214190808f00a2048401a828280171204001801b001610fc0868af302aa11bc03c80e9000e290c205800d024a004431786731f8e2aec6a593411e8e13243dc840f100227840a5401180060034005843f1486055420580e9000e01e4086887900ea00ec796813102a2471c11792ca801f000c00387b9003e2004043400d8006006c0aa8007148611bc03c876f011e008400f80451d8a1fb4020400b800e04fc05880fc800f)) (q (ReplayFast.packedGroup 2 0x1d47968b752962116c0664001800a1a1400d8003001e007c003800b01b620043dc8009042a2bcc796848114861b9c21f800d000a016c0008105045e19aca6092ca801f000c200800301da00141eb80070bc6005c237400d801600143428681123e01e40e693b50d8216840e98103063e458a005c00302ba) (q (ReplayFast.packedGroup 1 0x4007800507ae003431a85a50d0a01e4005891f0902073430b8009018e17145148aaf016a103c8b1849f19c20c6479692a316e900260e68079026a) (ReplayFast.packedGroup 0 0x1c05280030036))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h56 h58 h59 h96 h100 h105 h107 h120 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2833 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z854,Z3656,Z854,Z854⟩,⟨Z1468,Z4085,Z1468,Z1468⟩,Z2280⟩,⟨⟨(R u71 Z301 71),Z3070,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z3823,Z1002,Z1002⟩,(R u96 Z1617 96),(R u107 Z2409 107)⟩,⟨⟨(R u107 Z504 107),(R u120 Z3295 120),(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1152 71),Z3928,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u44 Z1807 44),(R Z2563 u58 58)⟩,⟨⟨(R u70 Z673 70),Z3481,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1355,Z4005,Z1355,Z1355⟩,(R u71 Z1994 71),Z2703⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z886,Z3703,Z886,Z886⟩,⟨(R Z1505 u32 32),Z4117,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z3118 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1041,Z3863,Z1041,Z1041⟩,(R u96 Z1637 96),Z2432⟩,⟨⟨Z554,Z3317,Z554,Z554⟩,⟨(R u120 (R u96 Z1207 96) 120),Z3947,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,Z1880,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z717 71),Z3517,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1383,Z4025,Z1383,Z1383⟩,(R u120 Z2051 120),Z2732⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2901 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z921,Z3752,Z921,Z921⟩,⟨Z1526,Z4145,Z1526,Z1526⟩,Z2345⟩,⟨⟨(R u65 Z408 65),(R (R Z3207 u122 122) u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1074 6),Z3885,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1682 65),(R Z2484 u108 108)⟩,⟨⟨Z596,Z3353,Z596,Z596⟩,⟨(R u121 Z1257 121),Z3967,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u6 Z1914 6),Z2629⟩,⟨⟨(R u96 Z771 96),Z3572,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1409,Z4045,Z1409,Z1409⟩,(R u44 Z2130 44),Z2761⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z950,Z3782,Z950,Z950⟩,⟨(R u96 Z1565 96),Z4167,(R u96 Z1565 96),(R u96 Z1565 96)⟩,Z2369⟩,⟨⟨Z454,Z3247,Z454,Z454⟩,⟨(R u7 Z1113 7),Z3908,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1742 u100 100),(R u121 Z2519 121)⟩,⟨⟨(R Z630 u69 69),Z3415,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1312,Z3985,Z1312,Z1312⟩,(R u70 Z1951 70),Z2662⟩,⟨⟨(R u1 Z811 1),Z3606,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1431,(R Z4065 u100 100),Z1431,Z1431⟩,(R u107 (R Z2222 u105 105) 107),(R u120 Z2792 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z2837 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z863,Z3666,Z863,Z863⟩,⟨(R Z1478 u125 125),(R Z4102 u100 100),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2289⟩,⟨⟨(R u71 Z309 71),Z3096,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1017,Z3833,Z1017,Z1017⟩,(R u96 Z1621 96),(R u107 Z2413 107)⟩,⟨⟨Z512,(R u120 (R u96 Z3299 96) 120),Z512,Z512⟩,⟨Z1158,Z3934,Z1158,Z1158⟩,(R u44 Z1819 44),Z2568⟩,⟨⟨(R u70 Z679 70),Z3491,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1365,Z4011,Z1365,Z1365⟩,(R u71 Z2002 71),Z2710⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2889 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z895,Z3710,Z895,Z895⟩,⟨(R u96 Z1511 96),Z4122,(R u96 Z1511 96),(R u96 Z1511 96)⟩,Z2329⟩,⟨⟨(R u1 Z370 1),Z3158,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1051 u69 69),Z3873,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1644 1),(R u44 Z2446 44)⟩,⟨⟨Z565,Z3321,Z565,Z565⟩,⟨(R u57 Z1225 57),Z3951,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1886,Z2601⟩,⟨⟨(R u71 Z726 71),Z3524,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1390,Z4030,Z1390,Z1390⟩,(R u57 Z2074 57),Z2742⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2906 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z928,Z3758,Z928,Z928⟩,⟨Z1546,Z4150,Z1546,Z1546⟩,Z2356⟩,⟨⟨Z424,Z3220,Z424,Z424⟩,⟨(R u70 Z1086 70),Z3895,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1699,Z2488⟩,⟨⟨Z607,Z3375,Z607,Z607⟩,⟨Z1263,Z3973,Z1263,Z1263⟩,(R u6 Z1924 6),Z2643⟩,⟨⟨Z778,Z3579,Z778,Z778⟩,⟨(R u96 Z1413 96),Z4049,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z974,Z3787,Z974,Z974⟩,(R u96 Z1570 96),Z2377⟩,⟨⟨Z463,(R Z3260 u125 125),Z463,Z463⟩,⟨(R u7 Z1122 7),Z3912,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1746,(R u121 Z2528 121)⟩,⟨⟨(R u6 Z642 6),Z3427,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1320 u122 122),(R Z3991 u100 100),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1967 7),Z2675⟩,⟨⟨(R u65 Z826 65),Z3613,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1450,Z4070,Z1450,Z1450⟩,(R u44 Z2237 44),Z2797⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2841 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z872,Z3677,Z872,Z872⟩,⟨Z1486,(R Z4107 u100 100),Z1486,Z1486⟩,Z2301⟩,⟨⟨(R u71 Z313 71),(R (R Z3102 u108 108) u122 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z3840,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u96 Z1625 96),Z2418⟩,⟨⟨Z521,(R u96 Z3303 96),Z521,Z521⟩,⟨(R u96 Z1191 96),Z3938,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1857,Z2577⟩,⟨⟨(R u7 Z695 7),Z3505,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1371,Z4015,Z1371,Z1371⟩,Z2011,Z2721⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2893 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z900,Z3732,Z900,Z900⟩,⟨Z1516,Z4135,Z1516,Z1516⟩,Z2333⟩,⟨⟨(R u1 Z379 1),(R Z3179 u58 58),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z3877,Z1057,Z1057⟩,(R u1 Z1655 1),Z2464⟩,⟨⟨(R Z577 u108 108),Z3328,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1232 57),Z3957,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1895,(R Z2616 u59 59)⟩,⟨⟨(R u71 Z732 71),Z3547,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1401 u32 32),Z4034,(R Z1401 u32 32),(R Z1401 u32 32)⟩,Z2117,Z2749⟩⟩,⟨⟨⟨(R Z189 u100 100),(R u120 Z2910 120),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z935,Z3767,Z935,Z935⟩,⟨Z1552,Z4155,Z1552,Z1552⟩,Z2360⟩,⟨⟨Z437,(R Z3233 u59 59),Z437,Z437⟩,⟨(R u70 Z1095 70),Z3899,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1710,(R u57 Z2497 57)⟩,⟨⟨Z613,Z3382,Z613,Z613⟩,⟨Z1280,Z3977,Z1280,Z1280⟩,(R u70 Z1938 70),Z2647⟩,⟨⟨Z792,Z3589,Z792,Z792⟩,⟨Z1417,Z4055,Z1417,Z1417⟩,(R (R Z2168 u105 105) u122 122),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z3029 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z981,Z3803,Z981,Z981⟩,Z1575,Z2382⟩,⟨⟨Z472,Z3265,Z472,Z472⟩,⟨(R u7 Z1129 7),Z3918,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1770 u43 43),Z2537⟩,⟨⟨(R u6 Z651 6),Z3445,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1339,Z3997,Z1339,Z1339⟩,(R u7 Z1974 7),Z2682⟩,⟨⟨(R u65 Z834 65),Z3627,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1455,Z4075,Z1455,Z1455⟩,(R u44 Z2241 44),Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2846,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,Z3690,Z878,Z878⟩,⟨Z1491,(R Z4112 u100 100),Z1491,Z1491⟩,Z2311⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z3111 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1034,Z3859,Z1034,Z1034⟩,(R u96 Z1630 96),Z2422⟩,⟨⟨(R u44 Z537 44),(R u120 Z3307 120),(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R u120 (R u96 Z1198 96) 120),Z3943,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,Z1869,Z2586⟩,⟨⟨(R u7 Z703 7),Z3510,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1375,(R Z4020 u100 100),Z1375,Z1375⟩,(R Z2035 u56 56),Z2725⟩⟩,⟨⟨⟨Z88,(R u120 Z2897 120),Z88,Z88⟩,⟨Z907,Z3739,Z907,Z907⟩,⟨(R u96 Z1520 96),Z4140,(R u96 Z1520 96),(R u96 Z1520 96)⟩,Z2337⟩,⟨⟨(R u65 Z396 65),Z3198,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1067 6),Z3881,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1670 65),Z2471⟩,⟨⟨Z583,Z3337,Z583,Z583⟩,⟨(R u121 Z1249 121),Z3963,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1903 u69 69),Z2623⟩,⟨⟨Z752,Z3566,Z752,Z752⟩,⟨Z1405,Z4040,Z1405,Z1405⟩,Z2122,Z2753⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z2925 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z945,Z3775,Z945,Z945⟩,⟨(R u96 Z1561 96),Z4160,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2365⟩,⟨⟨Z448,Z3243,Z448,Z448⟩,⟨(R u70 Z1102 70),Z3904,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1725,(R u57 Z2505 57)⟩,⟨⟨Z622,Z3388,Z622,Z622⟩,⟨(R Z1294 u58 58),Z3981,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1946 70),Z2655⟩,⟨⟨(R u1 Z802 1),Z3596,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1421,Z4060,Z1421,Z1421⟩,(R (R u107 (R Z2217 u105 105) 107) u108 108),Z2787⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u121 (R u107 Z3039 107) 121),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z998,Z3810,Z998,Z998⟩,Z1586,Z2396⟩,⟨⟨Z486,(R (R Z3290 u32 32) u56 56),Z486,Z486⟩,⟨(R u71 Z1144 71),Z3924,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u107 Z1789 107),Z2548⟩,⟨⟨(R u70 Z664 70),Z3470,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1347 u59 59),Z4001,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1979,(R u120 Z2691 120)⟩,⟨⟨Z845,Z3644,Z845,Z845⟩,⟨Z1460,Z4081,Z1460,Z1460⟩,(R u44 (R Z2247 u43 43) 44),Z2823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z2834 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z856,Z3661,Z856,Z856⟩,⟨Z1471,Z4087,Z1471,Z1471⟩,Z2281⟩,⟨⟨(R u71 Z302 71),(R (R Z3074 u58 58) u59 59),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z3824,Z1003,Z1003⟩,(R u96 Z1618 96),Z2410⟩,⟨⟨Z506,Z3296,Z506,Z506⟩,⟨(R u71 Z1153 71),Z3929,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u44 Z1808 44),(R Z2565 u58 58)⟩,⟨⟨(R u70 Z674 70),Z3483,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1356,Z4006,Z1356,Z1356⟩,(R u71 Z1997 71),Z2704⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z2886 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z889,Z3706,Z889,Z889⟩,⟨(R u96 Z1508 96),Z4118,(R u96 Z1508 96),(R u96 Z1508 96)⟩,(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z3122 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1043,Z3864,Z1043,Z1043⟩,(R u96 Z1638 96),Z2435⟩,⟨⟨Z556,Z3318,Z556,Z556⟩,⟨Z1216,Z3948,Z1216,Z1216⟩,Z1881,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z720 71),Z3519,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1384,Z4026,Z1384,Z1384⟩,(R Z2059 u100 100),Z2733⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2902 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z924,Z3754,Z924,Z924⟩,⟨Z1532,Z4146,Z1532,Z1532⟩,Z2346⟩,⟨⟨(R u65 Z411 65),(R (R Z3209 u122 122) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1076 6),Z3886,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1687 u105 105),Z2485⟩,⟨⟨Z599,Z3357,Z599,Z599⟩,⟨(R u121 Z1258 121),Z3968,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u6 Z1915 6),Z2639⟩,⟨⟨Z772,Z3574,Z772,Z772⟩,⟨Z1410,Z4046,Z1410,Z1410⟩,(R u44 Z2132 44),Z2762⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u121 Z2936 121),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,Z3783,Z951,Z951⟩,(R u96 Z1566 96),Z2371⟩,⟨⟨Z457,Z3257,Z457,Z457⟩,⟨(R u7 Z1116 7),Z3909,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1743 u100 100),(R u121 Z2522 121)⟩,⟨⟨Z633,Z3417,Z633,Z633⟩,⟨(R Z1317 u122 122),Z3986,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1952,Z2663⟩,⟨⟨Z814,Z3608,Z814,Z814⟩,⟨Z1439,Z4066,Z1439,Z1439⟩,(R u44 Z2234 44),(R u120 Z2793 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2838 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,Z3668,Z866,Z866⟩,⟨(R Z1479 u125 125),(R Z4104 u100 100),(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2297⟩,⟨⟨(R u71 Z310 71),(R (R Z3099 u108 108) u122 122),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z3835,Z1019,Z1019⟩,(R u96 Z1622 96),(R u107 Z2414 107)⟩,⟨⟨(R u107 Z513 107),(R u96 Z3300 96),(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1163,Z3935,Z1163,Z1163⟩,Z1822,Z2570⟩,⟨⟨Z682,Z3495,Z682,Z682⟩,⟨Z1366,Z4012,Z1366,Z1366⟩,(R u71 Z2003 71),Z2712⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2890 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z896,Z3712,Z896,Z896⟩,⟨Z1512,Z4132,Z1512,Z1512⟩,Z2330⟩,⟨⟨(R u1 Z373 1),Z3172,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1053 u69 69),Z3874,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1647 1),(R u44 Z2448 44)⟩,⟨⟨Z574,Z3323,Z574,Z574⟩,⟨(R u57 Z1226 57),Z3952,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1889,Z2607⟩,⟨⟨(R u71 Z727 71),Z3534,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1391,Z4031,Z1391,Z1391⟩,(R u57 Z2081 57),Z2745⟩⟩,⟨⟨⟨Z161,(R u120 Z2907 120),Z161,Z161⟩,⟨Z929,Z3759,Z929,Z929⟩,⟨Z1547,Z4151,Z1547,Z1547⟩,Z2357⟩,⟨⟨Z427,Z3221,Z427,Z427⟩,⟨(R u70 Z1089 70),Z3896,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1701,(R u57 Z2490 57)⟩,⟨⟨Z609,Z3376,Z609,Z609⟩,⟨Z1269,Z3974,Z1269,Z1269⟩,(R u6 Z1925 6),Z2644⟩,⟨⟨(R u96 Z781 96),Z3581,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨(R u96 Z1414 96),(R Z4051 u100 100),(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R (R Z2165 u105 105) u108 108),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z3026 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z975,Z3789,Z975,Z975⟩,Z1571,Z2379⟩,⟨⟨Z466,(R Z3261 u125 125),Z466,Z466⟩,⟨(R u7 Z1124 7),(R Z3915 u100 100),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1749,(R u121 Z2529 121)⟩,⟨⟨(R u6 Z644 6),Z3437,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1321 u122 122),(R Z3992 u100 100),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1968 7),Z2677⟩,⟨⟨(R u65 Z828 65),Z3620,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1451,Z4071,Z1451,Z1451⟩,(R u44 Z2238 44),Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2843,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,Z3680,Z873,Z873⟩,⟨Z1487,(R Z4108 u100 100),Z1487,Z1487⟩,Z2302⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3104 u108 108) u122 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1028 u5 5),Z3841,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u96 Z1626 96),(R u107 Z2419 107)⟩,⟨⟨Z527,(R u120 Z3304 120),Z527,Z527⟩,⟨(R u120 Z1193 120),Z3939,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1858,Z2579⟩,⟨⟨(R u7 Z697 7),Z3506,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1372,Z4016,Z1372,Z1372⟩,Z2013,Z2722⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2894 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,Z3733,Z902,Z902⟩,⟨Z1517,Z4137,Z1517,Z1517⟩,Z2334⟩,⟨⟨(R u1 Z383 1),(R Z3180 u58 58),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1060 6),Z3878,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1658 1),Z2465⟩,⟨⟨(R Z578 u108 108),Z3331,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1234 57),Z3958,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1900 u69 69),(R Z2618 u59 59)⟩,⟨⟨Z735,Z3550,Z735,Z735⟩,⟨(R u96 Z1402 96),(R Z4036 u100 100),(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u44 Z2118 44),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R u120 Z2911 120),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z937,Z3771,Z937,Z937⟩,⟨Z1553,Z4156,Z1553,Z1553⟩,Z2361⟩,⟨⟨Z440,(R Z3234 u59 59),Z440,Z440⟩,⟨(R u70 Z1097 70),Z3901,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1715,(R u57 Z2499 57)⟩,⟨⟨Z616,Z3384,Z616,Z616⟩,⟨(R Z1291 u58 58),Z3978,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1940 70),Z2649⟩,⟨⟨(R u1 Z795 1),Z3591,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u96 Z1418 96),Z4056,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R (R Z2169 u108 108) u122 122),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u121 Z3036 121),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z987,Z3805,Z987,Z987⟩,Z1576,Z2385⟩,⟨⟨Z474,Z3267,Z474,Z474⟩,⟨(R u7 Z1130 7),Z3921,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u107 Z1783 107),Z2541⟩,⟨⟨(R u6 Z653 6),Z3446,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1344 u59 59),Z3998,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1976 7),(R u120 Z2684 120)⟩,⟨⟨(R u65 Z835 65),Z3633,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1456,Z4076,Z1456,Z1456⟩,(R u44 Z2242 44),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2847,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z880,Z3697,Z880,Z880⟩,⟨Z1499,Z4114,Z1499,Z1499⟩,Z2317⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z3112 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1035,Z3860,Z1035,Z1035⟩,(R u96 Z1634 96),Z2424⟩,⟨⟨(R u44 Z540 44),(R u120 (R u96 Z3308 96) 120),(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u96 Z1200 96),Z3944,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R Z1874 u5 5),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z704 7),Z3512,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1377,Z4021,Z1377,Z1377⟩,Z2039,Z2726⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2898 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z913,Z3742,Z913,Z913⟩,⟨(R u96 Z1522 96),Z4141,(R u96 Z1522 96),(R u96 Z1522 96)⟩,Z2339⟩,⟨⟨(R u65 Z399 65),Z3204,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z3882,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1673 65),Z2476⟩,⟨⟨Z584,Z3339,Z584,Z584⟩,⟨(R u121 Z1251 121),Z3964,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1905,Z2624⟩,⟨⟨(R Z760 u32 32),Z3568,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨(R u96 Z1406 96),Z4041,(R u96 Z1406 96),(R u96 Z1406 96)⟩,Z2124,Z2758⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z2926 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z947,Z3776,Z947,Z947⟩,⟨(R u96 Z1562 96),Z4161,(R u96 Z1562 96),(R u96 Z1562 96)⟩,Z2366⟩,⟨⟨Z450,Z3244,Z450,Z450⟩,⟨(R u70 Z1103 70),Z3905,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1727,(R u57 Z2506 57)⟩,⟨⟨Z625,Z3390,Z625,Z625⟩,⟨(R Z1295 u58 58),Z3982,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1947 70),Z2656⟩,⟨⟨(R u1 Z804 1),Z3598,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1425,Z4061,Z1425,Z1425⟩,(R (R u107 (R Z2218 u105 105) 107) u108 108),Z2788⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u121 Z3040 121),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z999,Z3816,Z999,Z999⟩,(R u96 Z1614 96),Z2398⟩,⟨⟨(R Z496 u43 43),(R u120 Z3292 120),(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1146 71),Z3925,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1795 u100 100),Z2553⟩,⟨⟨(R u70 Z667 70),Z3472,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1348 u59 59),Z4002,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1988 71),(R Z2697 u100 100)⟩,⟨⟨Z846,Z3645,Z846,Z846⟩,⟨Z1462,Z4082,Z1462,Z1462⟩,Z2276,Z2824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z2835 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z858,Z3663,Z858,Z858⟩,⟨(R Z1476 u125 125),Z4088,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2283⟩,⟨⟨(R u71 Z303 71),Z3083,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z3825,Z1004,Z1004⟩,(R u96 Z1619 96),Z2411⟩,⟨⟨(R u107 Z507 107),(R u96 Z3297 96),(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1155 71),Z3930,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u44 Z1813 44),(R Z2566 u58 58)⟩,⟨⟨(R u70 Z676 70),Z3488,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1357,Z4009,Z1357,Z1357⟩,(R u71 Z1999 71),Z2706⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2887 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,Z3707,Z892,Z892⟩,⟨(R u96 Z1509 96),Z4120,(R u96 Z1509 96),(R u96 Z1509 96)⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z3123 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1045,Z3866,Z1045,Z1045⟩,(R u96 Z1639 96),(R u44 Z2436 44)⟩,⟨⟨Z558,Z3319,Z558,Z558⟩,⟨(R u57 Z1220 57),Z3949,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1883,Z2594⟩,⟨⟨(R u71 Z721 71),Z3521,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1385,Z4027,Z1385,Z1385⟩,(R u57 Z2070 57),Z2736⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2903 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z925,Z3756,Z925,Z925⟩,⟨Z1534,Z4147,Z1534,Z1534⟩,Z2348⟩,⟨⟨(R Z417 u105 105),(R Z3210 u122 122),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1077 6),Z3887,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1693,(R Z2486 u108 108)⟩,⟨⟨(R Z601 u5 5),Z3372,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1260 121),Z3969,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1921 6),Z2641⟩,⟨⟨(R u96 Z775 96),Z3575,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨Z1411,Z4047,Z1411,Z1411⟩,(R Z2142 u58 58),Z2770⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 Z2938 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z972,Z3784,Z972,Z972⟩,(R u96 Z1567 96),Z2372⟩,⟨⟨Z459,(R Z3258 u125 125),Z459,Z459⟩,⟨(R u7 Z1118 7),Z3910,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1744,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z638 6),Z3424,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1318 u122 122),Z3987,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1958,Z2667⟩,⟨⟨(R u65 Z821 65),Z3610,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1440,Z4068,Z1440,Z1440⟩,(R u44 Z2235 44),(R u120 Z2794 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2839 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z3670,Z868,Z868⟩,⟨(R Z1480 u125 125),(R Z4105 u100 100),(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2299⟩,⟨⟨(R u71 Z311 71),(R Z3100 u122 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z3837,Z1022,Z1022⟩,(R u96 Z1623 96),(R u107 Z2415 107)⟩,⟨⟨(R u107 Z516 107),(R u120 Z3301 120),(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1164,Z3936,Z1164,Z1164⟩,Z1852,Z2571⟩,⟨⟨Z686,Z3500,Z686,Z686⟩,⟨Z1369,Z4013,Z1369,Z1369⟩,(R u71 Z2004 71),Z2713⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2891 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z897,Z3713,Z897,Z897⟩,⟨Z1513,Z4133,Z1513,Z1513⟩,Z2331⟩,⟨⟨(R u1 Z376 1),Z3173,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1055 u69 69),Z3875,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1649 1),Z2459⟩,⟨⟨(R Z575 u108 108),Z3325,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1229 57),(R Z3955 u100 100),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1890,Z2610⟩,⟨⟨(R u71 Z729 71),Z3545,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1395,Z4032,Z1395,Z1395⟩,(R u57 Z2083 57),(R Z2747 u125 125)⟩⟩,⟨⟨⟨Z162,(R u120 Z2908 120),Z162,Z162⟩,⟨Z931,Z3762,Z931,Z931⟩,⟨Z1549,Z4152,Z1549,Z1549⟩,Z2358⟩,⟨⟨Z431,Z3231,Z431,Z431⟩,⟨(R u70 Z1091 70),Z3897,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1705,(R u57 Z2493 57)⟩,⟨⟨Z610,Z3378,Z610,Z610⟩,⟨Z1274,Z3975,Z1274,Z1274⟩,Z1926,Z2645⟩,⟨⟨(R u96 Z784 96),Z3582,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨Z1415,Z4052,Z1415,Z1415⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z3027 121),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z976,Z3792,Z976,Z976⟩,Z1572,Z2380⟩,⟨⟨Z468,(R Z3263 u125 125),Z468,Z468⟩,⟨(R u7 Z1126 7),(R Z3916 u100 100),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1752,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z647 6),Z3441,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1322,Z3993,Z1322,Z1322⟩,(R u7 Z1971 7),(R u120 Z2678 120)⟩,⟨⟨(R u65 Z830 65),Z3623,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1453,Z4072,Z1453,Z1453⟩,(R u44 Z2239 44),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2844,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,Z3686,Z875,Z875⟩,⟨Z1488,(R Z4110 u100 100),Z1488,Z1488⟩,Z2304⟩,⟨⟨Z315,(R u57 Z3106 57),Z315,Z315⟩,⟨Z1031,Z3854,Z1031,Z1031⟩,(R u96 Z1627 96),(R u107 Z2420 107)⟩,⟨⟨Z529,(R u120 (R u96 Z3305 96) 120),Z529,Z529⟩,⟨(R u96 Z1194 96),Z3941,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1860,Z2580⟩,⟨⟨(R u7 Z700 7),Z3508,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1373,Z4017,Z1373,Z1373⟩,Z2022,Z2723⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2895 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z903,Z3735,Z903,Z903⟩,⟨(R u96 Z1518 96),Z4138,(R u96 Z1518 96),(R u96 Z1518 96)⟩,Z2335⟩,⟨⟨(R u1 Z385 1),(R Z3181 u58 58),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1063 6),Z3879,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1659 1),Z2469⟩,⟨⟨(R Z579 u108 108),Z3333,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1235 57),Z3961,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1901 u69 69),(R Z2619 u59 59)⟩,⟨⟨Z743,Z3563,Z743,Z743⟩,⟨Z1403,Z4037,Z1403,Z1403⟩,(R u44 Z2119 44),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z2923 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z939,Z3773,Z939,Z939⟩,⟨(R Z1555 u32 32),Z4157,(R Z1555 u32 32),(R Z1555 u32 32)⟩,Z2362⟩,⟨⟨Z443,(R Z3237 u59 59),Z443,Z443⟩,⟨(R u70 Z1099 70),Z3902,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1717,(R u57 Z2502 57)⟩,⟨⟨Z618,Z3385,Z618,Z618⟩,⟨(R Z1292 u58 58),Z3979,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1941 70),Z2650⟩,⟨⟨(R u1 Z798 1),Z3593,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u96 Z1419 96),Z4057,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u107 Z2214 107),Z2784⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u121 (R u107 Z3037 107) 121),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z992,Z3806,Z992,Z992⟩,Z1578,Z2390⟩,⟨⟨Z477,Z3270,Z477,Z477⟩,⟨(R u71 Z1139 71),Z3922,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1784,Z2542⟩,⟨⟨Z656,Z3458,Z656,Z656⟩,⟨(R Z1345 u59 59),Z3999,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1977 7),(R u120 Z2686 120)⟩,⟨⟨(R u65 Z837 65),Z3635,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1457,(R Z4078 u100 100),Z1457,Z1457⟩,(R u44 Z2243 44),Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2849,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z3699,Z882,Z882⟩,⟨Z1500,Z4115,Z1500,Z1500⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z3116 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1037,Z3861,Z1037,Z1037⟩,(R u96 Z1635 96),(R u107 Z2425 107)⟩,⟨⟨(R u44 Z543 44),(R u96 Z3309 96),(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u120 Z1202 120),Z3945,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1875 u5 5),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z706 7),Z3514,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1378,Z4023,Z1378,Z1378⟩,(R u120 Z2040 120),Z2729⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2899 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z916,Z3746,Z916,Z916⟩,⟨(R u96 Z1523 96),Z4142,(R u96 Z1523 96),(R u96 Z1523 96)⟩,Z2341⟩,⟨⟨(R u65 Z402 65),(R (R Z3205 u122 122) u125 125),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1071 6),Z3883,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1676 65),(R Z2482 u108 108)⟩,⟨⟨Z586,Z3341,Z586,Z586⟩,⟨(R u121 Z1252 121),Z3965,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1909 6),Z2626⟩,⟨⟨(R u96 Z768 96),Z3569,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨(R u96 Z1407 96),Z4042,(R u96 Z1407 96),(R u96 Z1407 96)⟩,Z2126,Z2759⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z2927 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z948,Z3778,Z948,Z948⟩,⟨(R u96 Z1563 96),Z4165,(R u96 Z1563 96),(R u96 Z1563 96)⟩,Z2367⟩,⟨⟨Z451,Z3245,Z451,Z451⟩,⟨Z1105,Z3906,Z1105,Z1105⟩,Z1736,Z2511⟩,⟨⟨(R Z627 u69 69),Z3412,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1303,Z3983,Z1303,Z1303⟩,(R u70 Z1949 70),Z2657⟩,⟨⟨(R u1 Z806 1),Z3602,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1428,Z4062,Z1428,Z1428⟩,(R (R u107 (R Z2219 u105 105) 107) u108 108),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u121 (R u107 Z3041 107) 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1000,Z3817,Z1000,Z1000⟩,(R u96 Z1615 96),(R Z2404 u43 43)⟩,⟨⟨Z501,Z3293,Z501,Z501⟩,⟨(R u71 Z1148 71),Z3926,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u44 Z1801 44),Z2560⟩,⟨⟨(R u70 Z668 70),Z3477,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1350,Z4003,Z1350,Z1350⟩,(R u71 Z1991 71),Z2700⟩,⟨⟨Z847,Z3652,Z847,Z847⟩,⟨Z1465,Z4083,Z1465,Z1465⟩,Z2277,(R Z2829 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z2836 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z860,Z3665,Z860,Z860⟩,⟨(R Z1477 u125 125),Z4089,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2287⟩,⟨⟨(R u71 Z308 71),Z3087,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1013,Z3830,Z1013,Z1013⟩,(R u96 Z1620 96),Z2412⟩,⟨⟨(R u107 Z510 107),(R u120 Z3298 120),(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u71 Z1156 71),Z3933,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u44 Z1814 44),(R Z2567 u58 58)⟩,⟨⟨(R u70 Z677 70),Z3489,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1360,Z4010,Z1360,Z1360⟩,(R u71 Z2000 71),Z2707⟩⟩,⟨⟨⟨Z35,(R u120 Z2888 120),Z35,Z35⟩,⟨Z894,Z3708,Z894,Z894⟩,⟨(R u96 Z1510 96),Z4121,(R u96 Z1510 96),(R u96 Z1510 96)⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z368,(R u57 Z3124 57),Z368,Z368⟩,⟨Z1048,Z3868,Z1048,Z1048⟩,Z1640,(R u44 Z2440 44)⟩,⟨⟨Z564,Z3320,Z564,Z564⟩,⟨(R u57 Z1223 57),Z3950,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1884,Z2595⟩,⟨⟨(R u71 Z723 71),Z3522,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1389,Z4029,Z1389,Z1389⟩,(R u57 Z2072 57),Z2739⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2904 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z926,Z3757,Z926,Z926⟩,⟨Z1545,Z4148,Z1545,Z1545⟩,Z2351⟩,⟨⟨Z421,Z3211,Z421,Z421⟩,⟨Z1079,Z3888,Z1079,Z1079⟩,Z1696,(R Z2487 u108 108)⟩,⟨⟨(R Z602 u5 5),Z3373,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1261 121),Z3970,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1923 6),Z2642⟩,⟨⟨(R u96 Z777 96),Z3577,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨(R u96 Z1412 96),Z4048,(R u96 Z1412 96),(R u96 Z1412 96)⟩,Z2161,Z2771⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z2943 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z973,Z3786,Z973,Z973⟩,(R u96 Z1569 96),Z2374⟩,⟨⟨Z460,(R Z3259 u125 125),Z460,Z460⟩,⟨(R u7 Z1120 7),Z3911,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1745 u100 100),(R u121 Z2525 121)⟩,⟨⟨(R u6 Z641 6),Z3425,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1319 u122 122),Z3988,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1962 7),(R u120 Z2674 120)⟩,⟨⟨(R u65 Z824 65),Z3611,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1442,Z4069,Z1442,Z1442⟩,(R u44 Z2236 44),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2840 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z870,Z3675,Z870,Z870⟩,⟨Z1481,(R Z4106 u100 100),Z1481,Z1481⟩,Z2300⟩,⟨⟨(R u71 Z312 71),(R (R Z3101 u108 108) u122 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z3839,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u96 Z1624 96),Z2416⟩,⟨⟨(R u107 Z519 107),Z3302,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R (R Z1187 u32 32) u56 56),Z3937,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1855,Z2573⟩,⟨⟨(R u7 Z694 7),Z3501,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1370,Z4014,Z1370,Z1370⟩,Z2005,Z2719⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2892 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3725,Z898,Z898⟩,⟨Z1514,Z4134,Z1514,Z1514⟩,Z2332⟩,⟨⟨(R u1 Z377 1),Z3178,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1056 u69 69),Z3876,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1650 1),Z2463⟩,⟨⟨(R Z576 u108 108),Z3327,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1231 57),(R Z3956 u100 100),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1892,(R Z2615 u59 59)⟩,⟨⟨(R u71 Z730 71),Z3546,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1400 u32 32),Z4033,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R Z2086 u43 43),(R Z2748 u125 125)⟩⟩,⟨⟨⟨Z163,(R u120 Z2909 120),Z163,Z163⟩,⟨Z933,Z3763,Z933,Z933⟩,⟨Z1550,Z4153,Z1550,Z1550⟩,Z2359⟩,⟨⟨Z433,(R Z3232 u59 59),Z433,Z433⟩,⟨(R u70 Z1093 70),Z3898,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1707,(R u57 Z2496 57)⟩,⟨⟨Z612,Z3380,Z612,Z612⟩,⟨Z1275,Z3976,Z1275,Z1275⟩,(R u70 Z1935 70),Z2646⟩,⟨⟨Z787,Z3585,Z787,Z787⟩,⟨Z1416,Z4054,Z1416,Z1416⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u121 (R u107 Z3028 107) 121),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z977,Z3801,Z977,Z977⟩,Z1573,Z2381⟩,⟨⟨Z469,Z3264,Z469,Z469⟩,⟨(R u7 Z1127 7),Z3917,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1768 u43 43),(R u121 Z2532 121)⟩,⟨⟨(R u6 Z650 6),Z3443,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1327,Z3994,Z1327,Z1327⟩,(R u7 Z1973 7),(R u120 Z2680 120)⟩,⟨⟨(R u65 Z832 65),Z3625,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1454,Z4074,Z1454,Z1454⟩,(R u44 Z2240 44),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2845,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z876,Z3689,Z876,Z876⟩,⟨Z1490,(R Z4111 u100 100),Z1490,Z1490⟩,Z2306⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z3110 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1032,Z3858,Z1032,Z1032⟩,(R u96 Z1629 96),(R u107 Z2421 107)⟩,⟨⟨(R u44 Z536 44),(R u96 Z3306 96),(R u44 Z536 44),(R u44 Z536 44)⟩,⟨(R u120 Z1196 120),Z3942,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1866,Z2583⟩,⟨⟨(R u7 Z701 7),Z3509,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1374,Z4018,Z1374,Z1374⟩,(R Z2034 u56 56),Z2724⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2896 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z3737,Z905,Z905⟩,⟨(R u96 Z1519 96),Z4139,(R u96 Z1519 96),(R u96 Z1519 96)⟩,Z2336⟩,⟨⟨(R u1 Z386 1),(R Z3183 u58 58),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1065 6),Z3880,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1661,Z2470⟩,⟨⟨Z580,Z3335,Z580,Z580⟩,⟨(R u121 Z1246 121),Z3962,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1902 u69 69),(R Z2620 u59 59)⟩,⟨⟨Z746,Z3564,Z746,Z746⟩,⟨Z1404,Z4039,Z1404,Z1404⟩,(R u44 Z2121 44),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z2924 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z942,Z3774,Z942,Z942⟩,⟨(R Z1558 u32 32),Z4159,(R Z1558 u32 32),(R Z1558 u32 32)⟩,Z2363⟩,⟨⟨Z447,Z3242,Z447,Z447⟩,⟨(R u70 Z1100 70),Z3903,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1724,(R u57 Z2503 57)⟩,⟨⟨Z619,Z3386,Z619,Z619⟩,⟨(R Z1293 u58 58),Z3980,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1944 70),Z2651⟩,⟨⟨(R u1 Z800 1),Z3595,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R u96 Z1420 96),Z4058,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u107 Z2215 107),Z2786⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u121 Z3038 121),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z993,Z3809,Z993,Z993⟩,Z1579,Z2392⟩,⟨⟨Z480,Z3276,Z480,Z480⟩,⟨(R u71 Z1142 71),Z3923,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u107 Z1786 107),Z2547⟩,⟨⟨(R u70 Z661 70),Z3469,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1346 u59 59),Z4000,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1978 7),Z2688⟩,⟨⟨Z840,Z3641,Z840,Z840⟩,⟨Z1459,Z4079,Z1459,Z1459⟩,(R u44 (R Z2245 u43 43) 44),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2850,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z3701,Z884,Z884⟩,⟨(R Z1502 u32 32),Z4116,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R Z2324 u105 105)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z3117 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1039,Z3862,Z1039,Z1039⟩,(R u96 Z1636 96),(R u107 Z2427 107)⟩,⟨⟨Z548,(R u120 (R u96 Z3310 96) 120),Z548,Z548⟩,⟨(R u120 (R u96 Z1204 96) 120),Z3946,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,(R Z1876 u5 5),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z714 71),Z3515,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1379,Z4024,Z1379,Z1379⟩,(R u120 Z2045 120),Z2730⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2900 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z919,Z3749,Z919,Z919⟩,⟨Z1525,Z4144,Z1525,Z1525⟩,Z2343⟩,⟨⟨(R u65 Z405 65),(R (R Z3206 u122 122) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z3884,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1679 65),(R Z2483 u108 108)⟩,⟨⟨Z590,Z3352,Z590,Z590⟩,⟨(R u121 Z1255 121),Z3966,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u6 Z1912 6),Z2627⟩,⟨⟨Z769,Z3570,Z769,Z769⟩,⟨(R u96 Z1408 96),Z4043,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R u44 Z2128 44),Z2760⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z2928 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z949,Z3780,Z949,Z949⟩,⟨(R u96 Z1564 96),Z4166,(R u96 Z1564 96),(R u96 Z1564 96)⟩,Z2368⟩,⟨⟨Z453,Z3246,Z453,Z453⟩,⟨Z1110,Z3907,Z1110,Z1110⟩,(R Z1741 u100 100),(R u121 Z2516 121)⟩,⟨⟨(R Z628 u69 69),Z3413,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1307,Z3984,Z1307,Z1307⟩,(R u70 Z1950 70),Z2661⟩,⟨⟨(R u1 Z808 1),Z3603,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1430,Z4063,Z1430,Z1430⟩,(R (R u107 (R Z2220 u105 105) 107) u108 108),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3052,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z3820,Z1001,Z1001⟩,(R u96 Z1616 96),(R Z2407 u43 43)⟩,⟨⟨Z503,(R u96 Z3294 96),Z503,Z503⟩,⟨(R u71 Z1150 71),Z3927,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1803,(R Z2562 u58 58)⟩,⟨⟨(R u70 Z670 70),Z3479,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1351,Z4004,Z1351,Z1351⟩,(R u71 Z1993 71),Z2701⟩,⟨⟨Z849,Z3654,Z849,Z849⟩,⟨Z1466,Z4084,Z1466,Z1466⟩,Z2278,(R Z2830 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
